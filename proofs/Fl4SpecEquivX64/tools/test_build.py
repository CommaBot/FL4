"""Exercise the X64 audit gate with synthetic Lean diagnostics."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import build


class ManifestGateTests(unittest.TestCase):
    def setUp(self):
        self.names = sorted(build.REQUIRED_MANIFEST_THEOREMS)
        self.names += [
            f"L4vRefX64.Example.theorem{index}"
            for index in range(build.MIN_MANIFEST_AXIOMS - len(self.names))
        ]

    def audit(self, axiom="propext", stderr=""):
        source = "\n".join(f"#print axioms {name}" for name in self.names)
        output = "\n".join(f"'{name}' depends on axioms: [{axiom}]" for name in self.names)
        return build.audit_manifest_output(output, stderr, source)

    def test_standard_axioms(self):
        self.assertTrue(self.audit()[0])

    def test_sorry_ax(self):
        passed, message = self.audit(axiom="sorryAx")
        self.assertFalse(passed)
        self.assertIn("disallowed axioms", message)

    def test_manifest_warning(self):
        passed, message = self.audit(stderr="Manifest.lean:1:1: warning: test diagnostic")
        self.assertFalse(passed)
        self.assertIn("compiler warning", message)

    def test_missing_required_theorem_even_at_manifest_floor(self):
        name = "L4vRefX64.Equiv.Syscall.patched_callKernel_equiv"
        self.names.remove(name)
        self.names.append("L4vRefX64.Example.replacement")
        passed, message = self.audit()
        self.assertFalse(passed)
        self.assertIn("missing required Manifest theorems", message)
        self.assertIn(name, message)


class ModuleGateTests(unittest.TestCase):
    def test_module_warning_removes_output_and_fails_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "L4vRefX64" / "Sample.lean"
            source.parent.mkdir()
            source.touch()
            build_dir = root / "out"

            def lean(args, **_):
                Path(args[args.index("-o") + 1]).touch()
                return subprocess.CompletedProcess(args, 0, "", "Sample.lean:1:1: warning: test diagnostic")

            argv = ["build.py", str(root), str(build_dir), "L4vRefX64.Sample"]
            with patch.object(build.sys, "argv", argv), patch.object(build.subprocess, "run", lean):
                with patch("sys.stderr") as stderr:
                    self.assertEqual(build.main(), 1)
                self.assertIn("warnings disallowed", "".join(call.args[0] for call in stderr.write.call_args_list))
            self.assertFalse((build_dir / "L4vRefX64" / "Sample.olean").exists())


if __name__ == "__main__":
    unittest.main()
