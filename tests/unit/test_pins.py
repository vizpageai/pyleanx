"""Pins (``thm.pin()``): a searched step rendered with the alternatives Lean found to work.

No Lean here: the tracing run's messages are simulated. The real run is in
``tests/integration/test_pins_lean.py``.
"""

from __future__ import annotations

import pyleanx as pl
from pyleanx.backend.interface import Diagnostic, Status, VerificationResult
from pyleanx.justify import PIN_MARK, tracing_pins
from pyleanx.pins import PinReport, pins_from
from pyleanx.serialize import theorem_from_canonical


def _thm() -> pl.Theorem:
    a, b = pl.symbols("a b", pl.Real)
    return pl.Theorem(
        "two_steps", [a, b], assumptions={"ha": a >= 0, "hb": b >= 0},
        conclusion=a * b >= 0,
        proof=pl.proof(pl.claim(a + b >= 0, because=["ha", "hb"], name="hs"),
                       pl.conclude(because=["ha", "hb"])))


def _trace(thm: pl.Theorem) -> tuple[str, dict[str, list[str]]]:
    with tracing_pins() as traced:
        source = thm.to_lean()
    return source, traced[thm.name]


def _steps(seen: dict[str, list[str]]) -> dict[str, list[str]]:
    """The steps' own searches (a tag with ``/`` is a search repeated inside one)."""
    return {tag: alts for tag, alts in seen.items() if "/" not in tag}


def test_unpinned_source_is_unchanged_by_the_feature() -> None:
    thm = _thm()
    assert PIN_MARK not in thm.to_lean()
    assert "pins" not in thm.canonical()


def test_tracing_run_marks_every_alternative() -> None:
    thm = _thm()
    plain = thm.to_lean()
    source, seen = _trace(thm)
    assert len(_steps(seen)) == 2              # the claim and the conclusion
    for tag, alts in seen.items():             # and the searches repeated inside them
        for i in range(len(alts)):
            assert f'trace "{PIN_MARK} {tag} {i}")' in source
    assert thm.to_lean() == plain              # tracing does not stick to the theorem


def test_pinned_step_is_written_with_the_chosen_alternative_only() -> None:
    thm = _thm()
    plain = thm.to_lean()
    _, seen = _trace(thm)
    (tag1, alts1), (tag2, alts2) = _steps(seen).items()
    i1 = alts1.index("linarith [ha, hb]") if "linarith [ha, hb]" in alts1 else 1
    thm.pins = {tag1: (i1,), tag2: (0, 2)}
    pinned = thm.to_lean()
    assert len(pinned) < len(plain) / 3
    assert f"have hs : a + b ≥ 0 := by {alts1[i1]}\n" in pinned     # no search left
    # two alternatives were used (a repeated block): both are kept, in order
    assert f"  first\n    | {alts2[0]}\n    | {alts2[2]}\n" in pinned
    assert "macro" not in pinned               # the closer macro is no longer called
    assert thm.canonical()["pins"] == sorted([[tag1, [i1]], [tag2, [0, 2]]])


def test_the_search_repeated_inside_an_alternative_is_pinned_too() -> None:
    thm = _thm()
    _, seen = _trace(thm)
    sub = next(tag for tag in seen if "/" in tag)
    tag, j = sub.split("/")
    core = seen[sub]
    again = "first | " + " | ".join(core)
    assert seen[tag][:len(core)] == core and again in seen[tag][int(j)]
    thm.pins = {tag: (int(j),)}
    searching = thm.to_lean()
    thm.pins = {tag: (int(j),), sub: (2,)}
    direct = thm.to_lean()
    assert len(direct) < len(searching)
    assert seen[tag][int(j)].replace(again, core[2]) in direct
    assert again not in direct


def test_a_pin_for_other_alternatives_does_not_apply() -> None:
    thm = _thm()
    plain = thm.to_lean()
    thm.pins = {"0123456789.0": (0,)}
    assert thm.to_lean() == plain
    _, seen = _trace(thm)
    tag = next(iter(seen))
    thm.pins = {tag: (10_000,)}                # out of range: ignored
    assert thm.to_lean() == plain


def test_a_new_proof_drops_the_pins() -> None:
    thm = _thm()
    _, seen = _trace(thm)
    thm.pins = {next(iter(seen)): (0,)}
    thm.prove(pl.positivity())
    assert thm.pins == {}
    thm.pins = {"x.0": (1,)}
    thm.unpin()
    assert thm.pins == {}


def test_pins_survive_serialization_and_change_the_fingerprinted_form() -> None:
    thm = _thm()
    before = thm.canonical()
    _, seen = _trace(thm)
    thm.pins = {tag: (0,) for tag in seen}
    again = theorem_from_canonical(thm.canonical())
    assert again.pins == thm.pins
    assert again.to_lean() == thm.to_lean()
    assert thm.canonical() != before


def test_pins_are_read_from_the_tracing_runs_messages() -> None:
    thm = _thm()
    _, seen = _trace(thm)
    (tag1, alts1), (tag2, _) = _steps(seen).items()
    diags = [
        Diagnostic("information", f"{PIN_MARK} {tag1} 3", 9, 6, span_label="step 1: have hs"),
        Diagnostic("information", f"{PIN_MARK} {tag2} 0", 20, 4, span_label="step 2: first"),
        Diagnostic("information", f"{PIN_MARK} {tag2} 2", 20, 4, span_label="step 2: first"),
        Diagnostic("information", f"{PIN_MARK} unknown.0 1", 30, 4),
        Diagnostic("information", f"{PIN_MARK} {tag1} 99999", 9, 6),     # not an alternative
        Diagnostic("warning", "unused variable", 3, 1),
    ]
    result = VerificationResult(thm.name, Status.VERIFIED, diags, axioms=("propext",))
    pins, steps = pins_from(result, seen)
    assert pins == {tag1: (3,), tag2: (0, 2)}
    assert steps[0].chosen == (alts1[3],) and steps[0].alternatives == len(alts1)
    report = PinReport(thm.name, True, steps, result)
    assert report.skipped == 3
    text = str(report)
    assert "2 searched steps pinned" in text and "alternative 4 of" in text
    assert report.to_dict()["steps"][1]["indices"] == [0, 2]


def test_report_of_a_rejected_proof() -> None:
    result = VerificationResult("t", Status.REJECTED,
                                [Diagnostic("error", "linarith failed", 5, 2)])
    text = str(PinReport("t", False, trace_result=result))
    assert "not pinned" in text and "linarith failed" in text


# --- the store, and "check and remember" (Lean replaced by a fake checker) ----------------

def _fake_lean(monkeypatch, *, reject_pinned: bool = False) -> list[int]:
    """A checker that accepts everything and lets alternative 1 of each traced search
    report itself. Returns the list of how many searches each run traced."""
    import re

    from pyleanx.backend import interface

    traced_per_run: list[int] = []

    def checker(theorems, project=None, **_):
        out, total = [], 0
        for t in theorems:
            source = t.to_lean()
            tags = list(dict.fromkeys(re.findall(PIN_MARK + r" (\S+) \d+", source)))
            total += len(tags)
            if reject_pinned and t.pins:
                out.append(VerificationResult(t.name, Status.REJECTED,
                                              [Diagnostic("error", "stale pin", 1, 1)]))
                continue
            diags = [Diagnostic("information", f"{PIN_MARK} {tag} 1", 5, 2,
                                span_label="step") for tag in tags]
            out.append(VerificationResult(t.name, Status.VERIFIED, diags, axioms=("propext",)))
        traced_per_run.append(total)
        return out

    monkeypatch.setattr(interface, "get_checker", lambda name: checker)
    return traced_per_run


def test_store_round_trip_and_pins_that_do_not_fit(tmp_path) -> None:
    from pyleanx.pins import load_pins, save_pins, searched

    thm = _thm()
    steps = searched(thm)
    assert thm.pins == {} and len(_steps(steps)) == 2
    tag = next(iter(steps))
    thm.pins = {tag: (1,)}
    path = tmp_path / "deep" / "pins.json"
    save_pins([thm], path)
    fresh = _thm()
    assert load_pins([fresh], path) == 1 and fresh.pins == {tag: (1,)}
    # a pin for a step the proof does not have, or an index out of range, is not loaded
    import json

    path.write_text(json.dumps({"version": 1, "theorems": {
        "two_steps": {"gone.0": [0], tag: [9999]}}}), encoding="utf-8")
    other = _thm()
    assert load_pins([other], path) == 0 and other.pins == {}
    path.write_text("not json", encoding="utf-8")
    assert load_pins([_thm()], path) == 0
    assert load_pins([_thm()], tmp_path / "missing.json") == 0
    # saving a theorem without pins removes its entry
    save_pins([thm], path)
    thm.unpin()
    save_pins([thm], path)
    assert load_pins([_thm()], path) == 0


def test_check_and_pin_searches_a_step_only_once(tmp_path, monkeypatch) -> None:
    from pyleanx.pins import check_and_pin

    runs = _fake_lean(monkeypatch)
    store = tmp_path / "pins.json"
    first = check_and_pin([_thm()], store=store)
    assert first[0].pinned and len(first[0].steps) == runs[0] > 0
    # a new session: the same proof, loaded again
    again = _thm()
    second = check_and_pin([again], store=store)
    assert second[0].pinned and second[0].steps == [] and runs[1] == 0
    assert again.pins and PIN_MARK not in again.to_lean()
    # a step that cites something else has other alternatives: only that step searches
    a, b = pl.symbols("a b", pl.Real)
    edited = pl.Theorem(
        "two_steps", [a, b], assumptions={"ha": a >= 0, "hb": b >= 0},
        conclusion=a * b >= 0,
        proof=pl.proof(pl.claim(a + 1 >= 0, because=["ha"], name="hs"),
                       pl.conclude(because=["ha", "hb"])))
    third = check_and_pin([edited], store=store)
    assert third[0].pinned and 0 < runs[2] < runs[0]


def test_a_stale_pin_costs_a_second_run_not_the_proof(tmp_path, monkeypatch) -> None:
    from pyleanx.pins import check_and_pin, save_pins, searched

    thm = _thm()
    thm.pins = {next(iter(searched(thm))): (0,)}
    store = tmp_path / "pins.json"
    save_pins([thm], store)
    runs = _fake_lean(monkeypatch, reject_pinned=True)
    fresh = _thm()
    reports = check_and_pin([fresh], store=store)
    assert len(runs) == 2 and reports[0].pinned and fresh.pins


def test_command_line_pin_stores_and_clears(tmp_path, monkeypatch, capsys) -> None:
    from pyleanx import pins
    from pyleanx.cli import main

    script = tmp_path / "proof.py"
    script.write_text(
        "import pyleanx as pl\n"
        "a, b = pl.symbols('a b', pl.Real)\n"
        "THEOREMS = [pl.Theorem('two_steps', [a, b], assumptions={'ha': a >= 0, 'hb': b >= 0},\n"
        "    conclusion=a * b >= 0,\n"
        "    proof=pl.proof(pl.claim(a + b >= 0, because=['ha', 'hb'], name='hs'),\n"
        "                   pl.conclude(because=['ha', 'hb'])))]\n",
        encoding="utf-8")
    store = tmp_path / "store" / "pins.json"
    monkeypatch.setattr(pins, "store_path", lambda project, script: store)
    runs = _fake_lean(monkeypatch)
    assert main(["pin", str(script)]) == 0
    out = capsys.readouterr().out
    assert "1/1 accepted by Lean" in out and "not the verification" in out
    assert store.exists() and runs[0] > 0
    assert main(["pin", str(script)]) == 0 and runs[1] == 0      # nothing left to search
    assert main(["pin", str(script), "--clear"]) == 0 and not store.exists()
