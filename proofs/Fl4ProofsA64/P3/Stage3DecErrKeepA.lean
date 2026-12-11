/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **the arch part of `DecErrKeepA`**, from the generated arch `errKA` modules.

* `ArchKCapA`, `syscall.decode_invocation.errKArchA`: an arch cap's decode `Err` other than `Preempted` keeps the store and
  the arch relation (`VKeepA`; `Stage3ErrKeepVsA` / `VsDecA` / `VcpuA`).
* `VcpuStallA` [J]: the VCPU stall keeps the store and the arch relation (the VCPU decoders stall before `DeleteFirst`).
* `DecErrKeepA.arch`: the arch part of `DecErrKeepA`, from the record (the x86-only caps are excluded by `CapWfA`).

Named premises: [J] `VcpuStallA`; P0's `ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyErrTopA
import Fl4ProofsA64.P3.Stage3ErrKeepVsDecA
import Fl4ProofsA64.P3.Stage3ErrKeepVcpuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The arch part of `DecErrKeepA` -/

/-- [J] **The VCPU stall is a no-op on the store and keeps the arch relation**: `vcpu::stall_vcpu` stalls the VCPU's
bound thread and its run caller (no-ops on one node, by `JSyscallA.stallTA`) and flushes the VCPU's hardware state
(`vcpu_flush`, keeps `AR`). The VCPU decoders stall before they can return `DeleteFirst`, so an `Err` of those carries
the stalled state. Open: its discharge needs the VCPU's bound thread in `Z.T` and `VcpuArchKeepsA`'s flush. -/
def VcpuStallA {S A Hw : Type} (st : machine.Store S) (ar : machine.Arch A) (AR : A → Hw → Prop) (hw : Hw)
    (s : S) (a : A) : Prop :=
  ∀ vc : U64, vcpu.stall_vcpu st ar s a vc ⦃ r => r.1 = s ∧ AR r.2 hw ⦄

/-- The arch caps whose decoders are `vspace.decode`, `vcpu.decode` and `ept.decode` (every other arch kind is
excluded by `CapWfA`). -/
def ArchKCapA : capability.Cap → Prop
  | .Frame .. | .PageTable .. | .Pml4 .. | .HighVSpace .. | .AsidControl | .AsidPool .. | .Vcpu _ | .Ept .. => True
  | _ => False

section
variable {S A Hw : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → Hw → Prop} {hw : Hw}

set_option maxHeartbeats 8000000 in
/-- **An arch decoder's `Err` other than `Preempted` keeps the store and the arch relation** (`VKeepA`). -/
theorem syscall.decode_invocation.errKArchA (hA : P0.ArchTotal ar) (s : S) (a : A) (hAR0 : AR a hw)
    (lbl len : U64) (slot : obj.Slot)
    (cap : capability.Cap) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hst : ∀ vc', cap = .Vcpu vc' → vcpu.stall_vcpu st ar s a vc' ⦃ r => r.1 = s ∧ AR r.2 hw ⦄)
    (hcap : ArchKCapA cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ VKeepA AR hw s ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h_vs := fun lbl len slot cap call buf ex => WP.spec_mono
    (@vspace.decode.errKA S A st ar L hA s a lbl len slot cap call buf ex) (fun _ h => VKeepA.of_keep hAR0 h)
  have h_ep := fun lbl len cap slot buf ex => WP.spec_mono
    (@ept.decode.errKA S A st ar L hA s a lbl len cap slot buf ex) (fun _ h => VKeepA.of_keep hAR0 h)
  unfold syscall.decode_invocation
  cases cap
  case Vcpu w =>
    have h_vc := @vcpu.decode.vkA S A st ar L Hw AR hw hA s a hAR0 w (hst w rfl)
    errk_steps <;> vk_close
  all_goals (simp only [ArchKCapA] at hcap <;> (try exact hcap.elim) <;> errk_steps <;> vk_close)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The arch part of `DecErrKeepA`** (module docstring). -/
theorem DecErrKeepA.arch (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hSt : VcpuStallA st ar AR Z.hw s a) {blocking calling donate : Bool} {cptr : U64} :
    DecErrKeepA st ar AR Z s a blocking calling donate cptr (fun c => ¬ NonArchA c ∧ c ≠ .IrqControl) := by
  intro info buf r1 e x s' a' einfo ebuf elr eex hd hne ⟨hn, hi⟩
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have wf : CapWfA (capA st s r1.slot) := Q.F.cap.1
  have hk : ArchKCapA (capA st s r1.slot) := by
    generalize capA st s r1.slot = c at hn hi wf
    cases c <;> simp_all [NonArchA, CapWfA, ArchKCapA]
  have k := syscall.decode_invocation.errKArchA hA s a J.j.1.ar info.label (msgLenA info buf) r1.slot
    (capA st s r1.slot) blocking calling donate false buf e (fun vc _ => hSt vc) hk
  rw [hd, WP.spec_ok] at k
  exact k x rfl hne

/-- **`DecErrKeepA` for every cap**: the non-arch caps and IRQ control (`DecErrKeepA.of_arch`) and the arch caps
(`DecErrKeepA.arch`). Named premises: [J] `VcpuStallA`, [P] `MsiKeepA`, [S] `hCs`, `numNodes = 1`. -/
theorem DecErrKeepA.allA (hA : P0.ArchTotal ar) (hM : MsiKeepA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hSt : VcpuStallA st ar AR Z.hw s a) {blocking calling donate : Bool} {cptr : U64} :
    DecErrKeepA st ar AR Z s a blocking calling donate cptr (fun _ => True) :=
  DecErrKeepA.of_arch hA hM J hCs h1 (DecErrKeepA.arch hA J hSt)

end

end

end Fl4ProofsA64.P3.ReplyErr
