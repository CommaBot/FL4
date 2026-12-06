# `Fl4SpecEquivA64` — Machine-Checked Equivalence of `Fl4SpecA64` and `l4v` AArch64 MCS `ASpec`

This directory contains a standalone Lean 4 equivalence suite proving **single-step equivalence, conditional on `CallKernelSafe`**, between `proofs/Fl4SpecA64` (`losfair/FL4@ed6b92799`) and upstream Isabelle/HOL `l4v` AArch64 MCS `ASpec` (`call_kernel`), modulo the six documented `proofs/Fl4SpecA64/PORTING.md` deltas plus one `init_kheap` high-IRQ difference (all seven proven as explicit `*_delta` theorems against unmodified `L4vRefA64.Spec`).

It is intentionally **not** imported from `proofs/Fl4Proofs.lean` or `proofs/Fl4ProofsA64.lean`, so it adds zero overhead to existing P0–P3 Lake builds or CI.

See [`REPORT.md`](./REPORT.md) for the complete divergence inventory, blind-validation summary, non-vacuity witnesses, and axiom audit.

---

## Pinned Upstream Inputs & Trusted Computing Base (TCB)

- **Target `Fl4SpecA64`**: `proofs/Fl4SpecA64/` at `losfair/FL4@ed6b92799`
- **`seL4/l4v`** (branch `rt`): `f44de69e426184f5edff14aeb8d8e03385f33c01` (`L4V_ARCH=AARCH64`, `L4V_FEATURES=MCS`)
- **`seL4/seL4`**: `c98d70adf15e8be7d3b99085c28d057069ba7155`
- **Isabelle version**: Isabelle2025-2 (`ASpec` heap built with `isabelle build -b -o document=false -d . ASpec`)
- **TCB boundary**: `tools/ExportASpec.ML` (Isabelle ML exporter) and `tools/emit_l4v_ref.py` (syntax-directed HOL→Lean emitter) are part of the TCB connecting Isabelle `ASpec` to `L4vRefA64/Spec/*.lean`, alongside `L4vRefA64/Prim.lean`. Reproducing the 0-diff idempotency check of `L4vRefA64/Spec/*.lean` from scratch requires running Isabelle2025-2 on pinned `seL4/l4v@f44de69e`.
- **Exported Isabelle JSONL checksums (SHA-256)** (not committed due to size):
  - `aspec-full.jsonl`: `5b45f4611d1987a6a6f5257530805dc1f3cbbe8efd02d8e1aedbb7b16a245665`
  - `hol-declarations.jsonl`: `b76e00eea0560e470900ea72dac274abf0dd54f42cf2a7d06c8e442e1df96eb9`
  - `phase1-coverage.jsonl`: `5f0dd798aa0b4febc00e9e397e68847b3bc4afb45374e68f803642c6ec7ca3b4`

---

## Directory Layout

- `L4vRefA64/Prim.lean` — frozen HOL/monad primitive definitions (`507` lines).
- `L4vRefA64/Spec/*.lean` + `L4vRefA64/Spec.lean` — `62` frozen files mechanically emitted from Isabelle `ASpec` by `tools/emit_l4v_ref.py`.
- `L4vRefA64/Rel/` + `L4vRefA64/Rel.lean` — monadic refinement (`MRelStep`), state/value embeddings (`StateRel`, `ConfigRel`, `OpaqueRel`).
- `L4vRefA64/Patched.lean` — minimal explicit overlay isolating the documented `PORTING.md` deltas.
- `L4vRefA64/Equiv/*.lean` — `24` equivalence and divergence proof modules, including top-level `Equiv/Syscall.lean` (`patched_callKernel_equiv`) and mechanized concrete non-vacuity witnesses in `Equiv/Witness.lean` (`11` witness theorems). Note that the 11 concrete non-vacuity witnesses are conditional on `ConfigRel` (consistent: all 8 `Fl4SpecA64` config fields come from `opaque kernelConfig` in `proofs/Fl4SpecA64/Machine.lean:198`) and `OpaqueRel RestRel` (opaque machine ops).
- `L4vRefA64/Manifest.lean` — imports the entire suite and audits `#print axioms` across all `65` key theorems (`⊆ {propext, Classical.choice, Quot.sound}`).
- `tools/` — minimal-TCB Isabelle exporter (`ExportASpec.ML`), syntax-directed HOL→Lean emitter (`emit_l4v_ref.py`), and incremental parallel Lean builder + strict warning/axiom gate (`build.py`).

---

## Reproducing the Pipeline

### 1. Export `ASpec` from Isabelle2025-2

With `l4v` checked out at `f44de69e426184f5edff14aeb8d8e03385f33c01` (and sibling `seL4` at `c98d70adf15e8be7d3b99085c28d057069ba7155`):

```bash
export L4V_ARCH=AARCH64 L4V_FEATURES=MCS
cd /path/to/l4v
make -C spec ASpec-files design-spec TOOLPREFIX=/usr/bin/ ISABELLE_OUTPUT=
isabelle build -v -b -o document=false -o document_variants= -d . ASpec
```

Then run `tools/ExportASpec.ML` inside the built `ASpec` session to export `aspec-full.jsonl`:

```bash
export ASPEC_EXPORT_ML=/path/to/FL4/proofs/Fl4SpecEquivA64/tools/ExportASpec.ML
export ASPEC_THEORY_LIST=/path/to/phase1-theories.txt
export ASPEC_EXPORT_OUTPUT=/path/to/export/aspec-full.jsonl
isabelle ML_process -l ASpec -d . -e '
  Context.setmp_generic_context
    (SOME (Context.Theory (Thy_Info.get_theory "ASpec.Syscall_A")))
    (fn () => (
      ML_Context.eval_file ML_Compiler.flags (Path.explode (getenv "ASPEC_EXPORT_ML"));
      ML_command (Input.string
        "Export_ASpec.run_audit \"ASpec.Syscall_A\" (split_lines (File.read (Path.explode (getenv \"ASPEC_THEORY_LIST\"))) |> filter_out (fn s => s = \"\")) (getenv \"ASPEC_EXPORT_OUTPUT\");"))) ()
'
```

### 2. Re-emit and Verify Frozen `L4vRefA64/Spec/*.lean`

```bash
python3 proofs/Fl4SpecEquivA64/tools/emit_l4v_ref.py /path/to/export /tmp/l4v-ref-check
diff -rq proofs/Fl4SpecEquivA64/L4vRefA64/Spec /tmp/l4v-ref-check/L4vRefA64/Spec
```

### 3. Build and Audit the Lean 4 Equivalence Suite

Requires prebuilt `Fl4SpecA64` `.olean`s in `proofs/.lake` (e.g., `cd proofs && lake build Fl4SpecA64`).

> **Note on incremental caching:** `tools/build.py` tracks file mtimes only inside its `build_dir` (not `Fl4SpecA64` `.olean`s in `proofs/.lake`). When auditing after any change to `proofs/Fl4SpecA64/`, always use a fresh `build_dir`.

```bash
cd proofs
L4V_REF_JOBS=12 lake env python3 Fl4SpecEquivA64/tools/build.py \
  Fl4SpecEquivA64 /tmp/l4v-ref-a64-build L4vRefA64.Manifest
```

`tools/build.py` fails hard on any compiler warning in non-frozen modules and parses every `#print axioms` line emitted by `L4vRefA64.Manifest` (rejecting `sorryAx`, any non-standard axiom, or `< 65` audited theorems). Expected result:

```text
AXIOM_AUDIT PASS: 65/65 theorems strictly standard
BUILD OK: ... 92 total
```
