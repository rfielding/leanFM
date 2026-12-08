#!/usr/bin/env python3
"""scripts/scenario_check.py on the counter fixture, examples/handler-scenarios
(clause selfhost.requirements.openspec.handler-scenarios): the stated scenarios pass; a wrong state
after, a wrong reply, an outgoing message the handler does not send and a GIVEN with no state and a field the message lacks each fail naming the scenario; a scenario with a GIVEN
over an unbound message is left to CTL; a path outside the project is refused before anything runs.
A file's import of another file in the join (`import spec.Board` for spec/Board.lean) is dropped, since
that file's text is in the join; every other import is kept."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "examples" / "handler-scenarios"
SPEC = "openspec/specs/counter-p/spec.md"

WRONG = """
### Requirement: Wrong cases

The system SHALL get these wrong.

#### Scenario: The count after is wrong
- **GIVEN** the counter:
      count 1
- **WHEN** the person sends `Add` with amount 1
- **THEN** the server SHALL send `Added`
- **AND** the counter is:
      count 7

#### Scenario: The reply is wrong
- **GIVEN** the counter:
      count 1
- **WHEN** the person sends `Add` with amount 1
- **THEN** the server SHALL send `AddRefused`

#### Scenario: The GIVEN gives no state
- **GIVEN** a counter somewhere
- **WHEN** the person sends `Add` with amount 1
- **THEN** the server SHALL send `Added`

#### Scenario: The WHEN names a field the message lacks
- **GIVEN** the counter:
      count 1
- **WHEN** the person sends `Add` with amount 1, colour red
- **THEN** the server SHALL send `Added`

#### Scenario: A refusal tells the watcher
- **GIVEN** the counter:
      count 1
- **WHEN** the person sends `Add` with amount 9
- **THEN** the server SHALL send `AddRefused`
- **AND** the server SHALL send `Changed` to the watcher

#### Scenario: The THEN names no reply
- **GIVEN** the counter:
      count 1
- **WHEN** the person sends `Add` with amount 1
- **THEN** the server SHALL answer
"""


class ScenarioCheck(unittest.TestCase):
    def setUp(self):
        (ROOT / ".cache").mkdir(exist_ok=True)
        self.tmp = tempfile.TemporaryDirectory(prefix="scenario-check-test-", dir=ROOT / ".cache")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name) / "project"
        shutil.copytree(FIXTURE, self.root)

    def run_check(self, *paths):
        return subprocess.run([sys.executable, str(ROOT / "scripts" / "scenario_check.py"), str(self.root), *paths],
                              cwd=ROOT, capture_output=True, text=True, timeout=300)

    def test_stated_scenarios_pass(self):
        r = self.run_check("spec/Protocol.lean", "spec/Counter.lean")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("ok   counter-p / A small amount is added / Two is added to three", r.stdout)
        self.assertIn("ok   counter-p / A large amount is refused / Nine is refused", r.stdout)
        self.assertIn("scenarios: 2 with a state, 2 decided as stated, 0 failing", r.stdout)
        self.assertNotIn("Add answered", r.stdout)
        self.assertTrue((self.root / ".cache" / "scenario-check" / "Check.lean").is_file())

    def test_mismatch_and_undecidable_fail_by_name(self):
        spec = self.root / SPEC
        spec.write_text(spec.read_text() + WRONG)
        r = self.run_check("spec/Protocol.lean", "spec/Counter.lean")
        out = r.stdout
        self.assertNotEqual(r.returncode, 0, out)
        self.assertIn("ok   counter-p / A small amount is added / Two is added to three", out)
        self.assertIn("FAIL counter-p / Wrong cases / The count after is wrong: what it sends or the state after differs", out)
        self.assertIn("count 2", out)
        self.assertIn("FAIL counter-p / Wrong cases / The reply is wrong: what it sends or the state after differs", out)
        self.assertIn("FAIL counter-p / Wrong cases / The GIVEN gives no state: its GIVEN gives no state scenarioState reads", out)
        self.assertIn("UNDECIDED counter-p / Wrong cases / The THEN names no reply: its THEN names no message", out)
        self.assertIn("FAIL counter-p / Wrong cases / The WHEN names a field the message lacks: Lean refuses it", out)
        self.assertIn("FAIL counter-p / Wrong cases / A refusal tells the watcher: what it sends or the state after differs", out)
        self.assertIn("([true, false], [count 1])", out)
        self.assertIn("6 failing", out)

    def test_import_of_a_joined_file_dropped(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        from handler_check import split_imports
        text = "import LeanFM.Session.HandlerCtl\nimport spec.Board\nimport spec.Boards\nimport Board\n\ndef x := 1\n"
        imports, body = split_imports(text, ["/p/spec/Board.lean", "/p/spec/BoardChecks.lean"], "/p")
        self.assertEqual(imports, ["import LeanFM.Session.HandlerCtl", "import spec.Boards", "import Board"])
        self.assertIn("def x := 1", body)
        # negative: with nothing joined, no import is dropped
        self.assertEqual(split_imports(text)[0], ["import LeanFM.Session.HandlerCtl", "import spec.Board", "import spec.Boards", "import Board"])

    def test_outside_root_refused(self):
        outside = Path(self.tmp.name) / "Outside.lean"
        outside.write_text("def x := 1\n")
        r = self.run_check("spec/Protocol.lean", "../Outside.lean")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("is outside the project", r.stderr)
        self.assertFalse((self.root / ".cache").exists())
        # a spec file that is a link out of the project is refused too
        spec = self.root / SPEC
        spec.unlink()
        os.symlink(outside, spec)
        r = self.run_check("spec/Protocol.lean", "spec/Counter.lean")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("is outside the project", r.stderr)
        self.assertFalse((self.root / ".cache").exists())


if __name__ == "__main__":
    unittest.main()
