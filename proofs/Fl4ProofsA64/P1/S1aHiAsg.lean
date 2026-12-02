/-
P1 (aarch64, A64-S1A gen 41): HighVSpace entry 511 across ASIDPool Assign and MakePool.
-/
import Fl4ProofsA64.P1.S1aHiMap
import Fl4ProofsA64.P1.S1aHvPt
import Fl4ProofsA64.P1.S1aR2Ept

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {s s' : S}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Ac U : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

theorem AsgPost.hiCap511 (P : AsgPost st H OS s s') (keep : HrW st (HvRt st OS s) s s') (Hi : HiCap511 st OS s) :
    HiCap511 st OS s' := by
  intro y hy p m a e
  obtain ⟨m', a', hcap⟩ : ∃ m' a', capA st s y = .HighVSpace p m' a' := by
    rcases P.al y hy with h | h
    · exact ⟨m, a, h.symm.trans e⟩
    · rw [e] at h
      exact al_hv h
  rw [keep p ⟨y, hy, m', a', hcap⟩]
  exact Hi y hy p m' a' hcap

set_option hygiene false in
local macro "assignError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (fun _ _ => rfl)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok]
     exact (WP.spec_ok _).2 (fun _ _ => rfl)))

private theorem assignOffset {asid offset : U64}
    (h : offset.val = (asid &&& 511#u64).val * 8) : offset.val < 4096 ∧ offset.val % 8 = 0 := by
  have hmax : (asid &&& 511#u64).val ≤ 511 := by rw [UScalar.val_and]; exact Nat.and_le_right
  omega

set_option hygiene false in
local macro "assignWords" : tactic => `(tactic| (
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_auto) fun i _ => ?_
  rw [vspace.asid_table.eq, bind_ok]
  refine spec_ite (fun _ => by assignError) (fun notZero => ?_)
  have p0 : L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64 := by simpa using notZero
  have facts := AtOff.v i
  have inPool := W.ty.1.tbl _ facts.1 facts.2.1 facts.2.2 p0
  refine spec_ite (fun _ => by assignError) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun _ => True) (by first
    | exact P0.vspace.decode_loop1.p0 st s _ _ _ hS
    | exact P0.vspace.decode_loop2.p0 st s _ _ _ hS
    | exact P0.vspace.decode_loop3.p0 st s _ _ _ hS) fun idx _ => ?_
  refine spec_ite (fun _ => by assignError) (fun _ => ?_)
  try simp only [lift, bind_ok]
  refine WP.spec_bind (restart) fun q hq => ?_
  refine WP.spec_bind (Pₘ := HrW st Hr s) ?_ fun q' keep => ?_
  · repeat' (first | exact hq _ | split)
  try simp only [lift, bind_ok]
  step as ⟨offset, hOffset⟩
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec q' _ _) fun q'' e => ?_
  subst e
  obtain ⟨hVal, hEight⟩ := assignOffset hOffset
  have hal := I.del.vr.al _ (Or.inl (ptw_mono W.pools ⟨_, inPool, _, hVal, hEight, rfl⟩))
  refine (WP.spec_ok _).2 fun R hR => Eq.trans ?_ (keep R hR)
  exact W.keepWrite I (writesIn_wr hal) (fun R hR e => W.high.pp _ inPool _ hVal hEight R hR e.symm) R hR))

set_option maxHeartbeats 4000000 in
theorem vspace.decode.assignHr {pptr base : U64}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr base) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (a : A) (len buf : U64) (call : Bool) :
    vspace.decode st ar s a fl4_abi.label.ARMASIDPoolAssign len slot (.AsidPool pptr base) call buf extra
      ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  try dsimp only
  refine spec_ite (fun h => by simp at h) (fun _ => ?_)
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o ho => ?_
  rcases o with _ | x
  · assignError
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hx : x ∈ OS := P.ext x hxm hx0
  have restart := W.restartCap (slot := x) I D hx
  try dsimp only
  rw [capA_eq, bind_ok]
  cases capA st s x <;> try assignError
  case Pml4 ptr m ad =>
    try dsimp only
    refine spec_ite (fun _ => by assignError) (fun _ => ?_)
    assignWords
  case HighVSpace ptr m ad =>
    try dsimp only
    refine spec_ite (fun _ => by assignError) (fun _ => ?_)
    assignWords
  case Ept ptr lv m ad va =>
    try dsimp only
    split
    · try dsimp only
      refine spec_ite (fun _ => by assignError) (fun _ => ?_)
      assignWords
    · assignError

/-- The cap and memory posts for Assign, at the same returned state. -/
theorem syscall.decode_invocation.assignHi {pptr base : U64}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr base) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool pptr base) blk call don fp buf extra ⦃ r s' _ =>
      (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧ AsgPost st H OS s s' ∧
        (HiCap511 st OS s → HiCap511 st OS s') ⦄ := by
  subst lbl
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact WP.spec_mono (WP.spec_and (vspace.decode.assignLW D P B Y hPO a rfl len call buf)
    (vspace.decode.assignHr W I D P a len buf call)) fun _ h =>
    ⟨h.1.1, h.1.2.2, h.1.2.2.hiCap511 (fun R hR => h.2 R (W.roots hR))⟩

/-- A surviving HighVSpace cap is outside the MakePool clear and the ASID-table write. -/
theorem PoolPost.hiCap511 {x v p sb fi i base : U64}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hx : x ∈ OS) (hcx : capA st s x = .Untyped p sb fi false)
    (he : cdt.ensure_no_children st s x = ok (core.result.Result.Ok ())) (hG : PtHG H Pt)
    (post : PoolPost st H OS s s' x v p sb i base)
    (hk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (Hi : HiCap511 st OS s) : HiCap511 st (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
  have caps := CapInv.poolEnd post hk
    (Q := HiCap511P st (HvRt st OS s) s)
    (fun _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ e => by cases e) Hi.capP
  exact HiCap511.ofRt caps fun R hR => by
    have hRh := W.roots hR
    have hpt := W.tables (W.high.sub hRh)
    obtain ⟨y, hy, m, a, hcap⟩ := hR
    have hOff := PtHG.keyOffNC P B hx hcx he hG hy (hcap ▸ RngKeyA.hv R m a) (by rw [hcap, ptrA_hv]) hpt
    obtain ⟨-, q, z, hq, -, hfit⟩ := hG R hpt
    have hFit := le_trans hfit (P.heap.fits q _ hq)
    have h88 : (4088#u64 : U64).val = 4088 := rfl
    have hval : (wa R 4088#u64).val = R.val + 4088 := by rw [wadd_val (by rw [h88]; omega), h88]
    rcases post.vs Vc Ub Pt I.del.vr _ (W.word hRh) with h | h | h
    · rw [h]
    · exfalso
      rw [hval] at h
      rcases hOff with lo | hi <;> omega
    · exfalso
      apply W.high.asw R hRh
      rw [h]
      exact asW_at (L.ksb s) i

/-- MakePool's ordinary S1A post with entry 511 carried on the same slots. -/
theorem syscall.decode_invocation.makePool_s1aHi
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {User : Set U64} (C : S1aArmCol st H Cs OS Vc User s) (Kc : S1aCapCol st H OS User s)
    (hal : ∀ b ∈ User, Aligned b) (Cp : PtCap st Pt OS s ∧ PtHG H Pt)
    (Df : DevFrAl st OS s) (Hv : HvPt st Pt OS s) (Hi : HiCap511 st OS s)
    (Ep : EptPlaced st H OS Pt s) (objects : PtObjects st H OS s)
    (highObjects : HvObjects st H OS s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      s' = s ∨ ∃ (H' : Heap) (OS' : Set U64), ArmQIEnd st H Cs OS Vc ia ie s H' OS' s' ∧
        S1aArmCol st H' Cs OS' Vc User s' ∧ (PtCap st Pt OS' s' ∧ PtHG H' Pt) ∧ HvPt st Pt OS' s' ∧
        DevFrAl st OS' s' ∧ HiCap511 st OS' s' ∧ EptPlaced st H' OS' Pt s' ∧ PtObjects st H' OS' s' ∧ HvObjects st H' OS' s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.makePoolLIEAt D P B Y I.del.vr hSC a hl len blk call don fp buf)
    fun _ h => by
      rcases h with ⟨e, -⟩ | ⟨x, hx, -, p, sb, fi, hcx, hsb, he, v, i, base, post, E, hk⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, _, E, S1aArmCol.poolEnd P B I.del.vr C Kc hal hx hcx hsb he post E,
          ⟨PtCap.poolEnd post hk Cp.1, PtHG.poolEnd B hx hcx hsb Cp.2⟩, HvPt.poolEnd post hk Hv,
          DevFrAl.poolEnd post hk Df, post.hiCap511 W I P B hx hcx he Cp.2 hk Hi,
          EptPlaced.poolEnd B hx hcx hsb post hk Ep, PtObjects.poolEnd P B hx hcx he post hk objects,
          HvObjects.poolEnd B hx hcx hsb post hk highObjects⟩

end Fl4ProofsA64.P1.W7.R.ST
