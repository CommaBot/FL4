#!/usr/bin/env python3
"""Incremental parallel builder & axiom/warning gate for L4vRefX64 against prebuilt proofs/ (.olean)."""

import concurrent.futures
import os
import re
import subprocess
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^import\s+(L4vRefX64(?:\.[A-Za-z0-9_']+)*)", re.M)
WARNING_RE = re.compile(r"(?:^|:)\s*warning:", re.M)
AXIOM_RE = re.compile(
    r"^'([^\n]+?)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$",
    re.M,
)
MANIFEST_RE = re.compile(r"^#print axioms (\S+)$", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MIN_MANIFEST_AXIOMS = 1043
REQUIRED_MANIFEST_THEOREMS = {
    "L4vRefX64.Equiv.Syscall.patched_callKernel_equiv",
    "L4vRefX64.Equiv.Witness.pc99Config_exists",
    "L4vRefX64.Equiv.Witness.liveOneTickInterruptWitness",
    "L4vRefX64.Equiv.Witness.liveNbWaitWitness",
}


def discover(root: Path):
    mods = {}
    for p in sorted(root.rglob("*.lean")):
        rel = p.relative_to(root).with_suffix("")
        mod = ".".join(rel.parts)
        if not mod.startswith("L4vRefX64"):
            continue
        deps = IMPORT_RE.findall(p.read_text())
        mods[mod] = (p, deps)
    return mods


def build_one(mod, path, root, build_dir, env):
    olean = build_dir / Path(*mod.split(".")).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "-R", str(root), "-o", str(olean), str(path)]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if proc.returncode or WARNING_RE.search(proc.stdout) or WARNING_RE.search(proc.stderr):
        olean.unlink(missing_ok=True)
    return mod, proc.returncode, proc.stdout, proc.stderr


def needs_build(mod, path, deps, build_dir, built_set):
    # Always re-run L4vRefX64.Manifest so the axiom & warning audit gate always executes.
    if mod == "L4vRefX64.Manifest":
        return True
    olean = build_dir / Path(*mod.split(".")).with_suffix(".olean")
    if not olean.exists():
        return True
    omtime = olean.stat().st_mtime
    if path.stat().st_mtime > omtime:
        return True
    for d in deps:
        if d in built_set:
            return True
        do = build_dir / Path(*d.split(".")).with_suffix(".olean")
        if not do.exists() or do.stat().st_mtime > omtime:
            return True
    return False


def audit_manifest_output(out: str, err: str, manifest_source: str):
    combined = "\n".join(s for s in (out, err) if s)
    if WARNING_RE.search(combined):
        return False, "unexpected compiler warning(s) in L4vRefX64.Manifest"
    matches = list(AXIOM_RE.finditer(combined))
    leftover = AXIOM_RE.sub("", combined).strip()
    if leftover:
        return False, f"unexpected non-axiom output in L4vRefX64.Manifest:\n{leftover}"
    names = {match.group(1) for match in matches}
    expected = MANIFEST_RE.findall(manifest_source)
    if len(names) != len(matches) or len(set(expected)) != len(expected):
        return False, "duplicate theorem in L4vRefX64.Manifest"
    if names != set(expected):
        missing = sorted(set(expected) - names)
        unexpected = sorted(names - set(expected))
        return False, f"Manifest theorem list mismatch: missing {missing}, unexpected {unexpected}"
    missing_required = sorted(REQUIRED_MANIFEST_THEOREMS - names)
    if missing_required:
        return False, f"missing required Manifest theorems: {missing_required}"
    bad = []
    for m in matches:
        name = m.group(1)
        if m.group(2) is None:
            axs = set()
        else:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = sorted(axs - ALLOWED_AXIOMS)
        if extra:
            bad.append((name, extra))
    if bad:
        details = "\n".join(f"  {n}: disallowed axioms {a}" for n, a in bad)
        return False, f"disallowed axioms detected:\n{details}"
    if len(matches) < MIN_MANIFEST_AXIOMS:
        return False, f"expected >= {MIN_MANIFEST_AXIOMS} audited theorems, got {len(matches)}"
    return True, f"AXIOM_AUDIT PASS: {len(matches)}/{len(matches)} theorems strictly standard"


def main():
    root = Path(sys.argv[1]).resolve()
    build_dir = Path(sys.argv[2]).resolve()
    targets = sys.argv[3:] if len(sys.argv) > 3 else None
    jobs = int(os.environ.get("L4V_REF_JOBS", "8"))

    mods = discover(root)
    if not targets and "L4vRefX64.Manifest" not in mods:
        print("ERROR: full builds require L4vRefX64.Manifest", file=sys.stderr)
        return 1
    # Filter to transitive closure of targets if given
    if targets:
        wanted = set()
        stack = list(targets)
        while stack:
            m = stack.pop()
            if m in wanted:
                continue
            if m not in mods:
                print(f"ERROR: unknown module {m}", file=sys.stderr)
                return 1
            wanted.add(m)
            for d in mods[m][1]:
                if d in mods:
                    stack.append(d)
        mods = {k: v for k, v in mods.items() if k in wanted}

    env = os.environ.copy()
    lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{build_dir}:{lp}" if lp else str(build_dir)

    remaining = {m: set(d for d in deps if d in mods) for m, (_, deps) in mods.items()}
    done = set()
    rebuilt = set()
    failed = False
    manifest_summary = None

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        while remaining and not failed:
            ready = sorted(m for m, ds in remaining.items() if not (ds - done))
            if not ready:
                print("ERROR: cyclic imports:", remaining, file=sys.stderr)
                return 1
            to_run = []
            for m in ready:
                del remaining[m]
                p, deps = mods[m]
                if needs_build(m, p, deps, build_dir, rebuilt):
                    to_run.append((m, p))
                else:
                    done.add(m)
            if not to_run:
                continue
            futs = [ex.submit(build_one, m, p, root, build_dir, env) for m, p in to_run]
            for fut in concurrent.futures.as_completed(futs):
                m, rc, out, err = fut.result()
                combined = "\n".join(s for s in (out, err) if s)
                if rc != 0:
                    failed = True
                    print(f"FAIL {m} (rc={rc}):", file=sys.stderr)
                    if out:
                        print(out, file=sys.stderr)
                    if err:
                        print(err, file=sys.stderr)
                elif m == "L4vRefX64.Manifest":
                    ok, msg = audit_manifest_output(out, err, mods[m][0].read_text())
                    if not ok:
                        failed = True
                        print(f"FAIL {m} (audit failed): {msg}", file=sys.stderr)
                        if out:
                            print(out, file=sys.stderr)
                        if err:
                            print(err, file=sys.stderr)
                    else:
                        rebuilt.add(m)
                        done.add(m)
                        manifest_summary = msg
                        print(f"OK   {m}")
                        if out.strip():
                            print(out.strip())
                elif WARNING_RE.search(combined):
                    failed = True
                    print(f"FAIL {m} (warnings disallowed):", file=sys.stderr)
                    if out:
                        print(out, file=sys.stderr)
                    if err:
                        print(err, file=sys.stderr)
                else:
                    rebuilt.add(m)
                    done.add(m)
                    if out.strip() or err.strip():
                        print(f"OK   {m} (spec output):")
                        if out.strip():
                            print(out.strip())
                        if err.strip():
                            print(err.strip())
                    else:
                        print(f"OK   {m}")
    if failed:
        return 1
    if manifest_summary:
        print(manifest_summary)
    print(f"BUILD OK: {len(rebuilt)} rebuilt, {len(done)} total")
    return 0


if __name__ == "__main__":
    sys.exit(main())
