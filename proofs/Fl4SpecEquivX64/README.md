# FL4 and l4v X64 MCS abstract specification equivalence

This standalone Lean suite proves single-step equivalence between
`Fl4Spec.callKernel` and the hand-patched Isabelle/HOL X64 MCS reference. The main
theorem, [`patched_callKernel_equiv`](L4vRefX64/Equiv/Syscall.lean), assumes
`CallKernelSafe` and a related input pair. Its `MRelStep` conclusion matches
the failure indicators and relates every result and post-state in both
directions.

`CallKernelSafe` admits the native base carriers and applies continuation
guards to the runs that reach them. Each subsequent step requires its own
admission. `ConfigRel` relates the fixed FL4 configuration to the generated
PC99 MCS configuration. `OpaqueRel RestRel` relates the opaque machine
operations, time constants, and oracles. The configuration witness constructs
a matching 16-domain configuration value, and the concrete execution witnesses
instantiate the guarded routes under these residual premises.

Run this suite explicitly. It sits outside the default P0–P3 Lake and CI build
graph. See the [proof report](PHASE2_REPORT.md) for the witness branches,
specification deltas, and scope.

## Pinned inputs

| Input | Revision |
| --- | --- |
| [FL4 base abstract spec](../Fl4Spec) | `ed6b927999d462bc217cfcd44a5b02b8bab7c4ff` |
| seL4/l4v `rt` | `f44de69e426184f5edff14aeb8d8e03385f33c01` |
| seL4/seL4 | `c98d70adf15e8be7d3b99085c28d057069ba7155` |
| Isabelle | Isabelle2025-2 |

The [X64 MCS build overlay](overlay/x64-mcs-overlay.patch) has SHA-256
`a4d0d1fedd485661a71e95dd2b3123387146417c9e068d4f1cc40445b61f6021`.
Its [provenance](overlay/overlay-provenance.md) traces each hunk to the pinned
upstream inputs. The overlay addresses the X64 MCS build.

## Trusted Computing Base (TCB)

The Isabelle-to-Lean boundary comprises [`tools/ExportASpec.ML`](tools/ExportASpec.ML),
[`tools/emit_l4v_ref.py`](tools/emit_l4v_ref.py), the [X64 MCS Isabelle overlay](overlay/x64-mcs-overlay.patch),
[`L4vRefX64/Prim.lean`](L4vRefX64/Prim.lean), and
[`L4vRefX64/PrimX64.lean`](L4vRefX64/PrimX64.lean).

The left side of `patched_callKernel_equiv` is `call_kernel_p` and its
hand-patched call tree. The suite contains 129 definitions with the `_p`
suffix. Of these, 128 are in 12 `Equiv/` modules and
`free_asid_select_p` is in `Patched.lean`. The wrappers propagate the
explicit deltas up to the kernel entry and include factored helpers and
specialized entries used by the witnesses. Lean checks the stated
point-delta theorems against the generated `Spec/` definitions and the
equivalence of the patched tree to FL4. Correspondence of the wrapper
transcriptions to their generated originals is established by inspection
and review. The suite has no per-wrapper Lean equality claims over that
boundary. The [patched-definition inventory](PATCHED_INVENTORY.md) names
the original operation and reason for every wrapper.

Root repository pointers are planned for a follow-up after
[#157](https://github.com/losfair/FL4/pull/157) and
[#158](https://github.com/losfair/FL4/pull/158) merge.

## Build and check axioms

Set up the pinned `proofs/` Lake dependencies using the repository’s Lean
toolchain. From the FL4 root, run:

```bash
cd proofs
lake build Fl4Spec
build_dir=$(mktemp -d)
lake env python3 Fl4SpecEquivX64/tools/build.py Fl4SpecEquivX64 "$build_dir"
```

Use a **fresh `build_dir`** for a full audit, and whenever the frozen
`Fl4Spec` dependencies change. The incremental builder tracks files and Lean
outputs inside this suite. It does not track modification times of the
external `Fl4Spec` outputs. A full run rebuilds every standalone module,
rejects warnings and unexpected manifest output, and checks the exact theorem
list against the allowlist of `propext`, `Classical.choice`, and `Quot.sound`.
Expected final lines:

```text
AXIOM_AUDIT PASS: 1043/1043 theorems strictly standard
BUILD OK: 100 rebuilt, 100 total
```

From `proofs/`, run `python3 Fl4SpecEquivX64/tools/test_build.py -v` to test
the gate with synthetic success, missing required theorems, disallowed
axioms, and compiler warnings.

## Reproduce the Isabelle reference

Use a disposable l4v checkout at the pin with seL4 at the pin in a sibling
directory named `seL4`. Use Isabelle2025-2 and the pinned l4v checkout’s
build prerequisites. Set `suite` to the absolute path to this directory,
`l4v` to the disposable checkout, and `export_dir` to the absolute path of an
empty directory.
From any starting directory:

```bash
export L4V_ARCH=X64 L4V_FEATURES=MCS
sel4=$(cd "$l4v/../seL4" && pwd)
test "$(git -C "$l4v" rev-parse HEAD)" = f44de69e426184f5edff14aeb8d8e03385f33c01
test "$(git -C "$sel4" rev-parse HEAD)" = c98d70adf15e8be7d3b99085c28d057069ba7155
git -C "$l4v" apply "$suite/overlay/x64-mcs-overlay.patch"
cd "$l4v"
l4v=$PWD
make -C spec ASpec-files design-spec TOOLPREFIX=/usr/bin/ ISABELLE_OUTPUT= \
  CONFIG="$sel4/configs/X64_verified.cmake" \
  'KERNEL_CMAKE_EXTRA_OPTIONS=-DKernelIsMCS=ON -DKernelStaticMaxPeriodUs=3600000000'

# Generate the X64 templates directly where the pinned design target lacks them.
mkdir -p "$export_dir/common" spec/design/X64 spec/machine/X64
{
  for src in "$l4v"/spec/design/skel/*.thy; do
    printf '%s --> %s\n' "$src" "$export_dir/common/${src##*/}"
  done
  for src in "$l4v"/spec/design/skel/X64/*.thy; do
    printf '%s --> %s\n' "$src" "$l4v/spec/design/X64/${src##*/}"
  done
  for src in "$l4v"/spec/design/m-skel/X64/*.thy; do
    printf '%s --> %s\n' "$src" "$l4v/spec/machine/X64/${src##*/}"
  done
} > "$export_dir/filenames.txt"
(
  cd tools/haskell-translator
  L4CAP="$l4v/spec/haskell" L4CPP=-Wno-unicode python3 pars_skl.py "$export_dir/filenames.txt"
)
isabelle build -b -o document=false -o document_variants= -d . ASpec
```

From the l4v root, export from `ASpec.Syscall_A` with the committed
[`tools/phase1-theories.txt`](tools/phase1-theories.txt) list. It includes the
71 exported theories, including support theories. The emitter selects
definitions from this export and produces 59 generated Lean theory files.

```bash
export ASPEC_EXPORT_ML="$suite/tools/ExportASpec.ML"
export ASPEC_RUN_EXPORT_ML="$suite/tools/Run_X64_Export.ML"
export ASPEC_THEORY_LIST="$suite/tools/phase1-theories.txt"
export ASPEC_EXPORT_OUTPUT="$export_dir/aspec-full.jsonl"
isabelle ML_process -l ASpec -d . -e '
  Context.setmp_generic_context
    (SOME (Context.Theory (Thy_Info.get_theory "ASpec.Syscall_A")))
    (fn () => (
      ML_Context.eval_file ML_Compiler.flags (Path.explode (getenv "ASPEC_EXPORT_ML"));
      ML_Context.eval_file ML_Compiler.flags (Path.explode (getenv "ASPEC_RUN_EXPORT_ML")))) ()
' </dev/null
sha256sum "$ASPEC_EXPORT_OUTPUT"
```

The original audit export has SHA-256
`6a7c95f90baa25c23052a4333769df2e3eaea3cb0fd99ab1a64a5b2b4358daf1`.
The command reproduces that digest on the original audit checkout. The
raw export records source paths, so a re-export elsewhere can have a
different digest. The emitter indexes declarations directly from that
export using [`tools/phase1-symbols.txt`](tools/phase1-symbols.txt) as the
reviewed declaration selection. The byte-for-byte Lean comparison below
also works from a relocated checkout.

```bash
generated=$(mktemp -d)
python3 "$suite/tools/emit_l4v_ref.py" "$export_dir" "$generated" X64
diff -qr "$suite/L4vRefX64/Spec" "$generated/L4vRefX64/Spec"
cmp "$suite/L4vRefX64/Spec.lean" "$generated/L4vRefX64/Spec.lean"
```
