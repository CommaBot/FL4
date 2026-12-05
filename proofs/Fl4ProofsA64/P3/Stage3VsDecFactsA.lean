/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the Stage-1 map arms' arch decode from the run.** `frameMapS1_scopeA` and
`ptMapS1_scopeA` ask `vspace.decode_frame` / `vspace.decode_page_table` to succeed; here that comes from FL4's
`decode_invocation`. The other hypotheses of those theorems are case selectors or record facts.

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3ScopeArmsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
  {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}

theorem decodeFrame_programA {lbl len fp rt asid va : U64} {sz : capability.FrameSize} {dev mp ept : Bool}
    {block call cd fi : Bool} :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp sz rt dev mp ept asid va) block call cd fi buf extra =
      vspace.decode_frame st ar s a lbl len slot (.Frame fp sz rt dev mp ept asid va) call buf extra := by
  simp only [syscall.decode_invocation, vspace.decode, cur_thread_ok, bind_ok]

theorem decodePt_programA {lbl len ptr asid va : U64} {mp : Bool} {block call cd fi : Bool} :
    syscall.decode_invocation st ar s a lbl len slot (.PageTable ptr mp asid va) block call cd fi buf extra =
      vspace.decode_page_table st ar s a lbl len slot (.PageTable ptr mp asid va) buf extra := by
  simp only [syscall.decode_invocation, vspace.decode, cur_thread_ok, bind_ok]

/-- **The Stage-1 frame map's member from FL4's successful decode** (module docstring). -/
theorem JSyscallA.frameMapS1_runA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageMap) {fp asid0 va0 rt : U64} {sz : capability.FrameSize}
    {dev mp bB call bD : Bool} {s3 : S} {a3 : A} (K : ArchKeepsA ar AR)
    (hcap : capA st s slot = .Frame fp sz rt dev mp false asid0 va0) (FP : FrPlA sz fp mp asid0) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capA st s x0 ≠ .HighVSpace p mp' asid)
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB call bD false
      buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB call bD false buf extra Out := by
  rw [hcap, decodeFrame_programA, hlab] at hdec
  exact J.frameMapS1_scopeA hA hM hPl hfm Q hlab (K := K) (hcap := (capAtA_eq _ _).trans hcap) (FP := FP)
    (call := call) (x0 := x0) (hx0 := hx0) (hS1 := fun _ _ _ _ _ => by rw [capAtA_eq]; exact hS1 _ _ _ _ _)
    (hHi := fun _ _ _ => by rw [capAtA_eq]; exact hHi _ _ _) (hdec := hdec) (bB := bB) (bD := bD) (bF := false)

/-- **The Stage-1 table map's member from FL4's successful decode** (module docstring). -/
theorem JSyscallA.ptMapS1_runA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageTableMap) {ptr asid0 va0 : U64} {bB bC bD : Bool} {s3 : S} {a3 : A}
    (hcap : capA st s slot = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) {x0 : U64}
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capA st s x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capA st s x0 ≠ .HighVSpace p mp' asid)
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  rw [hcap, decodePt_programA, hlab] at hdec
  exact J.ptMapS1_scopeA hA hM hPl hfm Q hlab (hcap := (capAtA_eq _ _).trans hcap) (UP := UP) (hS2 := hS2)
    (hY := hY) (x0 := x0) (hx0 := hx0) (hS1 := fun _ _ _ _ _ => by rw [capAtA_eq]; exact hS1 _ _ _ _ _)
    (hHi := fun _ _ _ => by rw [capAtA_eq]; exact hHi _ _ _) (hdec := hdec) (bB := bB) (bC := bC) (bD := bD)
    (bF := false)

end

end

end Fl4ProofsA64.P3
