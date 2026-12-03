/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c1 part 1): **`update_timestamp` keeps every capability**.

`update_timestamp` writes the current core's `CUR_TIME` and `CONSUMED` node words and the state block's `WORK_UNITS`
word (QueueKeeps's `PPW`). The node words are `K8.KW` words; the `WORK_UNITS` word is an `Ω \ Sg` word of the state
block (QueueKeeps's `ks_work_units`), off every `OS` slot (`WuApart`), and a `DfW` word at `Ko = {40}`.

* **`sched.update_timestamp.keepS`**: `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` and `BlkOK` at the end
  (`SysL` by MdbXferL's `SysL.dfN`, `OSKeep` by `DFB.oskX`, `TabKeep.ofW` / `ArmVsK.ofFoot` over `DfW {40}`).
* **`sched.update_timestamp.s1a`**: the S1a step post (S1aCAll's `S1aStepR2K.ofKeep'`).

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCStepD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 4000000 in
/-- **`update_timestamp` keeps every capability** (module docstring). -/
theorem sched.update_timestamp.keepS (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S} (a : A)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hW : WuApart OS (L.ksb s)) :
    sched.update_timestamp st ar s a ⦃ s' _ =>
      (ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s') ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  obtain ⟨Q, R, q⟩ := id h.1
  have C := LvC.of_blk h
  obtain ⟨-, wΩ, wnS⟩ := ks_work_units h
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw hc0
  have e40 : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.w hA s a (q.nodes _ q.cur))
    (sched.update_timestamp.bxc hA s a (BlkOK.bxi h))) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨w, ⟨hb, -, -⟩, -, -⟩ := hh
  have b' := hb.blk
  have Dw : ∀ b, PPW st s b → DfW st H.tcbs Cs H.frame H.scBits {40} s b := by
    rintro b (rfl | rfl | rfl)
    · exact Or.inr ⟨layout.ks.WORK_UNITS, by rw [e40]; rfl, by rw [e40]; omega, by rw [e40], rfl⟩
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME],
        by simp [layout.node.CUR_TIME], rfl⟩))
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED],
        by simp [layout.node.CONSUMED], rfl⟩))
  have w' : WritesIn st s s' (DfW st H.tcbs Cs H.frame H.scBits {40} s) := w.mono Dw
  have nA : ∀ b, DfW st H.tcbs Cs H.frame H.scBits {40} s b → ¬ AsW (L.ksb s) b :=
    fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd
  have t : TabKeep st s s' := TabKeep.ofW hvr w' nA
  have v : ArmVsK st H OS Vc s s' := ArmVsK.ofFoot hH q w' (fun b hd => Or.inl hd) nA
  have f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' := LvF.ofCwN C w fun b _ hb' => by
    rcases hb' with rfl | rfl | rfl
    · exact Or.inl (Or.inr ⟨wΩ, wnS⟩)
    · unfold LawfulStore.nodeA
      exact Or.inr ⟨_, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME], by simp [layout.node.CUR_TIME],
        by simp [layout.node.CUR_TIME], s, rfl, rfl⟩
    · unfold LawfulStore.nodeA
      exact Or.inr ⟨_, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED], by simp [layout.node.CONSUMED],
        by simp [layout.node.CONSUMED], s, rfl, rfl⟩
  have d : DFB st H Cs (L.curW s) ∅ (fun b => b = wa (L.ksb s) layout.ks.WORK_UNITS) s s' :=
    ⟨w.mono fun b hb => by
      rcases hb with rfl | rfl | rfl
      · exact Or.inr rfl
      · unfold LawfulStore.nodeA
        exact Or.inl (Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME],
          by simp [layout.node.CUR_TIME], rfl⟩)))
      · unfold LawfulStore.nodeA
        exact Or.inl (Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED],
          by simp [layout.node.CONSUMED], rfl⟩))),
      f.mono (LvF.none_le _)⟩
  have hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ (b = wa (L.ksb s) layout.ks.WORK_UNITS) :=
    fun x hx b h1 h2 e => hW x hx ⟨e ▸ h1, e ▸ h2⟩
  have k : OSKeep st OS s s' := DFB.oskX (Xq := ∅) hO h hBo d
  obtain ⟨S', Y'⟩ := SysL.dfN hH hO h (fun b (e : b = wa (L.ksb s) layout.ks.WORK_UNITS) => by rw [e]; exact ⟨wΩ, wnS⟩) hBo B Y d f
  have A2 := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) ⟨S', Y'⟩ ⟨Ac, b'⟩ (XC.keep k t) v.toVs
  exact ⟨⟨A2.1, A2.2, v, k⟩, b'⟩

/-- **`update_timestamp` keeps the S1a step post** (module docstring). -/
theorem sched.update_timestamp.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {s : S}
    (a : A) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hc0 : 0#u64 ∈ Cs)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.update_timestamp st ar s a ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.update_timestamp.keepS (Vc := Vc) hA a B Y h I.del.heap I.del.os hc0 I.del.vr I.del.wu)
    fun r d => by
      obtain ⟨_, _⟩ := r
      exact S1aStepR2K.ofKeep' d.1 I.del.vr I.fu I.vcc C Kc Df R sep KC

set_option maxHeartbeats 4000000 in
/-- **`commit_time` keeps every capability**: its ring, `CONSUMED` and node words are a `DMD` step (S1aCNScW's
`DMD.ofNSc`, as S1aCSchedCtlA's `cfA.dm`), closed by S1aCStepD's `S1aKeep.ofDMD`. -/
theorem sched.commit_time.keepS (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S} (a : A)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s)) :
    sched.commit_time st ar s a ⦃ s' =>
      (ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s') ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have h0 := B.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hO' := hX.1
  have hc : L.cscW s ∈ H.scs := hX.2.2.cur
  have hN' := q.nodes _ q.cur
  obtain ⟨hP, hz⟩ := hO'.sc _ hc
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have aC : Aligned (L.nodeA s layout.node.CONSUMED) := nodeAt_aligned hN' (by rw [cnv]; omega) (by rw [cnv])
  have oC : Outside (L.nodeA s layout.node.CONSUMED) (L.cscW s) (H.scBits (L.cscW s)) :=
    node_out_place (fun b hb hin => hO'.scW _ hc b hb hin) q.omega q.cur hN' (by rw [cnv]; omega) (by rw [cnv])
  refine WP.spec_mono (WP.spec_and (sched.commit_time.fr hA a (hS.all _ hc).1 rfl aC oC)
    (sched.commit_time.blk hA a h)) fun s' ⟨hw, hb⟩ => ⟨?_, hb.1⟩
  refine S1aKeep.ofDMD (p := 0#u64) B Y h hH hO hSA hc0 hvr hks (fun k hk => by rw [h0] at hk; cases hk)
    (DMD.ofNSc h h0 Y B.vr (hw.1.mono fun b hb => ?_)) hb.1
  rcases hb with (hr | e) | e
  · have hv80 := hr.1
    exact NScW.ofSC hc hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
  · rw [e]
    exact NScW.ofSCo hc hP hz (by simp [layout.sc.CONSUMED])
      ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
        by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
  · exact Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by rw [cnv]; omega, by rw [cnv], by rw [cnv]; omega,
      fun _ => by rw [cnv]; omega, e⟩

/-- **`commit_time` keeps the S1a step post.** -/
theorem sched.commit_time.s1a (hA : P0.ArchTotal ar) {K : capability.Cap → Prop} {Ty : S → Prop} {s : S}
    (a : A) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s))
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.commit_time st ar s a ⦃ s' => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.commit_time.keepS (Vc := Vc) hA a B Y h I.del.heap I.del.os I.del.sca hc0 I.del.vr hks)
    fun _ d => S1aStepR2K.ofKeep' d.1 I.del.vr I.fu I.vcc C Kc Df R sep KC

/-- **`postpone` of a thread's SC keeps the S1a step post** (S1aCReplyTl's `sched.postpone.dmd`; per-state facts:
the thread's `RTail`, runnable, with an SC). -/
theorem sched.postpone.s1a {K : capability.Cap → Prop} {Ty : S → Prop} {s : S} {i : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s)) (r : RTail st H.tcbs Ac s i) (hrun : Runnable (L.mem s (stA i)))
    (hi0 : L.mem s (scA i) ≠ 0#u64)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    sched.postpone st s (L.mem s (scA i)) ⦃ s' => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (sched.postpone.dmd 0#u64 i h B.ly.h0 Y B.vr r hrun hi0) fun _ hh =>
    S1aStepR2K.ofKeep' (S1aKeep.ofDMD (Vc := Vc) B Y h I.del.heap I.del.os I.del.sca hc0 I.del.vr hks
      (fun k hk => by rw [B.ly.h0] at hk; cases hk) hh.1 hh.2) I.del.vr I.fu I.vcc C Kc Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST
