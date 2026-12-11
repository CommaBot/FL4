/-
P1 (aarch64, A64-P1 Wave-18 slot 2, T3): **the real TCB `Resume` arm of `decode_invocation` with the VCPU typing** (prefix `tcrs_`).

`Resume` (the stall, the caller's restart, `sched.restart t`: no `cancel_run`) keeps the VCPU words, so its post is an `ArmVPost` (S1aCReplyVC; `VKeep`),
hence an `ArmTPost` (S1aCTcbSusV `ArmTPost.ofV`) with `XV` (which carries `L.ksb s' = L.ksb s`).

* **`VKeep.ofDmW`**: a `DmW` footprint (`DfW` words and `K8.KW` words with the heap's SCs and endpoints) keeps the `VcTy` words (S1aCSched's `VKeep.ofDfW` with the third `K8.KW` disjunct).
* **`ArmVPost.ofK`**: `ArmQIAt ∧ TabKeep ∧ OSKeep ∧ ArmVsK` with `BlkOK` and `VKeep` is an `ArmVPost` (shared by the Resume / SetPriority / SetMCPriority arms).
* **`tcb.decode.resumeV`**, **`syscall.decode_invocation.resume_armT`**: S1aCRestart's `resume_armS` walk with `ArmVPost.ofK`.

Named premises: [P] `P0.ArchTotal`. No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbSusV
import Fl4ProofsA64.P1.S1aCRestart
import Fl4ProofsA64.P1.S1aCSched

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **A `DmW` footprint keeps the `VcTy` words** (module docstring). -/
theorem VKeep.ofDmW {OS Vc Ub : Set U64} {s s' : S} (h : BK s)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (w : WritesIn st s s' (DmW st H Cs s)) : VKeep st H.tcbs Vc s s' := by
  obtain ⟨Q, R, q⟩ := h.1
  have hob := h.2.2.1.1
  have hsub := h.2.2.2.2.sub
  have hE : ∀ e ∈ (∅ : Set U64), H e = some .ep ∨ H e = some .ntfn := fun _ he => he.elim
  have hE' : ∀ e ∈ EH H, H e = some .ep ∨ H e = some .ntfn := fun _ he => he
  have ksΩ : ∀ o : U64, o.val < 224 → o.val % 8 = 0 → OutsideObjs st H.tcbs Cs s (wa (L.ksb s) o) :=
    fun o ho h8 => q.omega _ (ks_lo h ho h8).1
  have lk : ∀ t ∈ H.tcbs, ∀ K' : U64, (K'.val = 3664 ∨ K'.val = 3672) → L.mem s' (wa t K') = L.mem s (wa t K') :=
    fun t ht K' hK => by
      have hn := lnk_not_kw8 (Scs := H.scs) (Es := ∅) q hob hsub hE ht hK
      have hn' := lnk_not_kw8 (Scs := H.scs) (Es := EH H) q hob hsub hE' ht hK
      refine WritesIn.mem_eq w (field_aligned (q.tcbs t ht) (by omega) (by omega)) fun hF => ?_
      rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hk
      · exact hn.1 (kw8_scsE hk)
      · have hK1 : K'.val < 4096 := by omega
        exact out_ne_field (ksΩ o ho h8) ht (q.tcbs t ht) hK1 (by rw [e])
      · exact hn'.1 hk
  have cw : ∀ y ∈ OS, ∀ b, W7.CapW H.tcbs H.omega H.frame b → y.val ≤ b.val → b.val < y.val + 32 → Aligned b →
      L.mem s' b = L.mem s b := fun y hy b hb h1 h2 hal =>
    WritesIn.mem_eq w hal fun hF => by
      rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hk
      · exact kw7_not_os (Es := ∅) q hsub hA hE hy hb h1 h2 (K8.KW.to7 (kw8_scsE hk))
      · subst e; exact kslo o ho y hy ⟨h1, h2⟩
      · exact kw7_not_os (Es := EH H) q hsub hA hE' hy hb h1 h2 (K8.KW.to7 hk)
  refine { ksb := w.1, vc := (fun b hb => ?_), bnd := (fun t ht => lk t ht _ (Or.inl (by simp))),
           run := (fun t ht => lk t ht 3672#u64 (Or.inr (by simp))), cap := (fun t ht => Or.inl ?_) }
  · obtain ⟨hal, hΩ, hS⟩ := hv.w hb
    have hn := vcw_not_kw8 (Scs := H.scs) (Es := ∅) q hV hE ⟨hΩ, hS⟩ hb
    have hn' := vcw_not_kw8 (Scs := H.scs) (Es := EH H) q hV hE' ⟨hΩ, hS⟩ hb
    refine WritesIn.mem_eq w hal fun hF => ?_
    rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hk
    · exact hn.1 (kw8_scsE hk)
    · exact hv.ks b hb o (by omega) e.symm
    · exact hn'.1 hk
  · have hy := hV.bcov t ht
    obtain ⟨v8, -, -⟩ := vals hO hy
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, cw _ hy _ (hO.cw0 hy) (by omega) (by omega) (hO.al0 hy),
      cw _ hy _ (hO.cw hy (k := 8#u64) (by simp) (by simp)) (by omega) (by omega)
        (hO.al hy (k := 8#u64) (by simp) (by simp))]

/-- **`ArmQIAt ∧ TabKeep ∧ OSKeep ∧ ArmVsK` with `BlkOK` and `VKeep` is an `ArmVPost`** (module docstring). -/
theorem ArmVPost.ofK {s q : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (x : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeep st s q ∧ OSKeep st OS s q ∧ ArmVsK st H OS Vc s q)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q)
    (vk : VKeep st H.tcbs Vc s q) : ArmVPost st H Cs OS Vc ia ie Ac s q :=
  have xv : XV st H OS Vc s q := XV.keep x.2.2.2 x.2.2.1
  ⟨⟨x.1, x.2.1.toDel, x.2.2.2, s, XferSlots.refl s, XV.refl s, Or.inl fun z hz => x.2.2.1.capA hz, xv⟩,
    hb, XC.keep x.2.2.1 x.2.1, xv, vk, IrqN.ofK I rfl vk.ksb I.irq x.2.2.1⟩

local macro "lbl_neR" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace,
    fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- **TCB Resume to `ArmVPost`** (S1aCRestart's `resume_armS` walk, module docstring). -/
theorem tcb.decode.resumeV (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBResume) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmVPost st H Cs OS Vc ia ie Ac s r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 7
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neR
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
  refine WP.spec_bind (sched.restart.dm hA a1 t R.blk ht B.ly.h0 R.sys.vr R.sym) ?_
  rintro ⟨s3, a3⟩ hh
  simp only [WP.uncurry'_pair] at hh
  try simp only [uncurry_apply_pair]
  obtain ⟨h3, f3, d3⟩ := hh
  have w : WritesIn st s s3 (DmW st H Cs s) := DmW.trans (DmW.ofDF d2) (WritesIn.mono f3 fun _ hb => Or.inr hb)
  have S3 := SysL.dfM R.pl R.blk.bxi hSA (R.namedT hcap ht) R.sys d3
  exact (WP.spec_ok _).2 (ArmVPost.ofK I (ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA w S3 h3) h3
    (VKeep.ofDmW D.bxi.blk I.del.os I.del.vc I.del.sca I.vty B.ly.kslo w))

/-- **The Thread arm of `decode_invocation` at Resume posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.resume_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBResume)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => WP.spec_mono (tcb.decode.resumeV hA I D P B Y hks hcap (e.trans hl)) fun _ h => ArmTPost.ofV h

end Fl4ProofsA64.P1.W7.R.ST
