/-
P3 (AArch64): SetTimer's Store order and earliest-deadline flag.
[S] An armed target being replaced is owned by the current CPU. The
Store-only attach lemmas reuse the P1 red-black tree and its descent.
The resulting ordered projection is the input for the MCS timer step.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P1.QueueTimerSet
import Fl4ProofsA64.P3.TcbInvokeTimerAttachA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}

private theorem attachReprogramA {s1 s8 : S} {c t d : U64} {ctx : TRB.Ctx}
    (hm : InsMid st T s1 s8 c t d ctx) (hN : NodePlaced st T s1 c) (hT : TcbPlaced T) :
    L.mem s8 (L.nodeAt s8 c layout.node.REPROGRAM) =
      L.mem s1 (L.nodeAt s1 c layout.node.REPROGRAM) := by
  rw [nodeAt_of_ksb hm.wi.1]
  refine hm.wi.mem_eq (nodeAt_aligned hN (by simp) (by simp)) ?_
  have hpar : Tz T ctx.par := by
    obtain ⟨-, -, mpk, -, -, -, -⟩ := TRB.mid_facts hm.old.rep hm.old.nodup
    by_cases hh : ctx = .top
    · subst ctx; exact Tz.zero
    · exact Tz.of_mem (hm.old.inT _ (mpk hh))
  rintro (⟨K, ha, hb, e⟩ | e | e | e)
  · exact node_ne_tz hT hN (by simp) (Tz.of_mem hm.tT) (by omega) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by simp) hpar (K := 3544#u64) (by simp) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by simp) hpar (K := 3552#u64) (by simp) (congrArg UScalar.val e)
  · exact nodeAt_ne hN (by simp) (by rw [timer_root_val]; simp)
      (by rw [timer_root_val]; simp) e

private theorem fixupReprogramA {s8 s9 : S} {c : U64} {keys : List U64}
    (w : WritesIn st s8 s9 (FixFoot st s8 c keys)) (hT : TcbPlaced T) (hN : NodePlaced st T s8 c)
    (hin : ∀ y ∈ keys, y ∈ T) :
    L.mem s9 (L.nodeAt s9 c layout.node.REPROGRAM) =
      L.mem s8 (L.nodeAt s8 c layout.node.REPROGRAM) := by
  rw [nodeAt_of_ksb w.1]
  refine w.mem_eq (nodeAt_aligned hN (by simp) (by simp)) ?_
  rintro (⟨y, hy, e | e | e | e⟩ | e)
  · exact node_ne_tz hT hN (by simp) (hy.imp_right (hin y)) (K := 3544#u64) (by simp) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by simp) (hy.imp_right (hin y)) (K := 3552#u64) (by simp) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by simp) (hy.imp_right (hin y)) (K := 3560#u64) (by simp) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by simp) (hy.imp_right (hin y)) (K := 3568#u64) (by simp) (congrArg UScalar.val e)
  · exact nodeAt_ne hN (by simp) (by rw [timer_root_val]; simp) (by rw [timer_root_val]; simp) e

private theorem fixupBadgeA {s0 s : S} {c y : U64} {keys : List U64}
    (hT : TcbPlaced T) (hk : ∀ u ∈ keys, u ∈ T) (hN : NodePlaced st T s0 c)
    (w : WritesIn st s0 s (FixFoot st s0 c keys)) (hy : y ∈ T) :
    L.mem s (tbA y) = L.mem s0 (tbA y) := by
  refine w.mem_eq (tz_aligned hT (Tz.of_mem hy) (K := 3536#u64) (by simp) (by simp)) ?_
  rintro (⟨z, hz, e | e | e | e⟩ | e)
  · exact tz_ne hT (Tz.of_mem hy) (hz.imp_right (hk z)) (K1 := 3536#u64) (K2 := 3544#u64)
      (by simp) (by simp) (by simp) (congrArg UScalar.val e)
  · exact tz_ne hT (Tz.of_mem hy) (hz.imp_right (hk z)) (K1 := 3536#u64) (K2 := 3552#u64)
      (by simp) (by simp) (by simp) (congrArg UScalar.val e)
  · exact tz_ne hT (Tz.of_mem hy) (hz.imp_right (hk z)) (K1 := 3536#u64) (K2 := 3560#u64)
      (by simp) (by simp) (by simp) (congrArg UScalar.val e)
  · exact tz_ne hT (Tz.of_mem hy) (hz.imp_right (hk z)) (K1 := 3536#u64) (K2 := 3568#u64)
      (by simp) (by simp) (by simp) (congrArg UScalar.val e)
  · exact node_ne_tz hT hN (by rw [timer_root_val]; simp) (Tz.of_mem hy) (K := 3536#u64)
      (by simp) (congrArg UScalar.val e).symm

/-- The Store's update of REPROGRAM is exactly at an empty prefix of the
remaining tree. Prefix deadlines include ties, suffix deadlines are strict. -/
theorem tcbTimerInsert_orderA (s : S) (t d bd : U64) {P : S → Prop}
    (hT : TcbPlaced T) (ht : t ∈ T)
    (hrem : timer.remove st s t ⦃ s1 => P s1 ⦄)
    (hP : ∀ s1, P s1 → NodePlaced st T s1 (L.cpu s1) ∧
      ∃ W, CoreTree st T s1 (L.cpu s1) W ∧ t ∉ W.keys) :
    timer.insert st s t d bd ⦃ s' =>
      (d = 0#u64 ∧ P s') ∨
      (d ≠ 0#u64 ∧ ∃ (s1 : S) (ctx : TRB.Ctx) (W : TRB.RBT), P s1 ∧
        CoreTree st T s1 (L.cpu s1) (ctx.plug .leaf) ∧
        (∀ y ∈ ctx.pre, (L.mem s1 (tdA y)).val ≤ d.val) ∧
        (∀ y ∈ ctx.post, d.val < (L.mem s1 (tdA y)).val) ∧
        CoreTree st T s' (L.cpu s1) W ∧
        (∀ y ∈ W.keys, L.mem s' (tdA y) = if y = t then d else L.mem s1 (tdA y)) ∧
        (∀ y ∈ W.keys, L.mem s' (tbA y) = if y = t then bd else L.mem s1 (tbA y)) ∧
        W.keys = ctx.pre ++ t :: ctx.post ∧
        L.mem s' (L.nodeAt s' (L.cpu s1) layout.node.REPROGRAM) =
          (if ctx.pre = [] then 1#u64 else L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM))) ⦄ := by
  let Q (s8 s9 : S) :=
    ∃ W0 W n c, TRB.Rep (lk st s8) 0#u64 (L.mem s8 (L.nodeAt s8 c layout.node.TIMER_ROOT)) W0 ∧
      FB st T s8 c W0.keys s9 W ∧ TRB.Bal W n ∧ W.isRed = false ∧ c = L.cpu s8
  have hfix : ∀ s1 s8 ctx, P s1 → InsMid st T s1 s8 (L.cpu s1) t d ctx → L.mem s8 (tbA t) = bd →
      timer.insert_fixup st s8 (L.cpu s1) t ⦃ s9 => Q s8 s9 ⦄ := by
    intro s1 s8 ctx _ hm _
    obtain ⟨n, hb⟩ := hm.old.bal
    refine WP.spec_mono (timer.insert_fixup.rb s8 (L.cpu s1) t hT hm.np hm.rep hb hm.old.black
      hm.nodup hm.inT) fun s9 ⟨W, k, hF, hbal, hblack⟩ => ?_
    exact ⟨_, W, k, L.cpu s1, hm.rep, hF, hbal, hblack, hm.wi.2.1.symm⟩
  refine WP.spec_mono (tcbTimerInsert_attachBadgeA s t d bd hT ht hrem hP hfix) fun s' hs => ?_
  rcases hs with h0 | ⟨hd, s1, s8, ctx, s9, hs1, hm, hbd, ⟨W0, W, n, c, hr, hF, hb, hblack, hc⟩, hfirst, hlater⟩
  · exact Or.inl h0
  rw [hm.wi.2.1] at hc
  subst c
  have e := TRB.Rep.det hm.rep hr
  subst e
  have hkeys : W.keys = ctx.pre ++ t :: ctx.post := by rw [hF.keys, TRB.attach_keys]
  have hN := (hP s1 hs1).1
  have hrep := (fixupReprogramA hF.wi hT hm.np hm.inT).trans (attachReprogramA hm hN hT)
  have hmin := (hF.min hT hm.inT hm.np).trans (hm.min_old hT)
  have hm0 : layout.node.TIMER_MIN.val < 4288 := by rw [timer_min_val]; decide
  have hm8 : layout.node.TIMER_MIN.val % 8 = 0 := by rw [timer_min_val]
  have hr0 : layout.node.TIMER_ROOT.val < 4288 := by rw [timer_root_val]; decide
  have hr8 : layout.node.TIMER_ROOT.val % 8 = 0 := by rw [timer_root_val]
  have emk : W.minKey = (ctx.plug (.node true .leaf t .leaf)).minKey := by
    unfold TRB.RBT.minKey
    rw [hF.keys]
  have htd (y : U64) (hy : y ∈ W.keys) :
      L.mem s9 (tdA y) = if y = t then d else L.mem s1 (tdA y) := by
    have hyT := hm.inT y (hF.keys ▸ hy)
    rw [wi_fix_td hT hm.inT hm.np hF.wi hyT]
    by_cases he : y = t
    · subst y; rw [if_pos rfl]; exact hm.td
    · rw [if_neg he]
      exact hm.tdo y hyT he
  have htb (y : U64) (hy : y ∈ W.keys) :
      L.mem s9 (tbA y) = if y = t then bd else L.mem s1 (tbA y) := by
    have hyT := hm.inT y (hF.keys ▸ hy)
    rw [fixupBadgeA hT hm.inT hm.np hF.wi hyT]
    by_cases he : y = t
    · subst y; rw [if_pos rfl]; exact hbd
    · rw [if_neg he]
      have hpar : Tz T ctx.par := by
        obtain ⟨-, -, mpk, -, -, -, -⟩ := TRB.mid_facts hm.old.rep hm.old.nodup
        by_cases h0 : ctx = .top
        · subst ctx; exact Tz.zero
        · exact Tz.of_mem (hm.old.inT _ (mpk h0))
      exact hm.wi.mem_eq (field_aligned (hT y hyT) (K := 3536#u64) (by simp) (by simp))
        (insFoot_not (K' := 3536#u64) hT hN ht hpar hyT (by simp) he (Or.inr ⟨by simp, by simp⟩))
  refine Or.inr ⟨hd, s1, ctx, W, hs1, hm.old, hm.pre, hm.post, ?_, ?_, ?_, hkeys, ?_⟩
  · by_cases hp : ctx.pre = []
    · rw [hfirst hp]
      refine CoreTree.of_fix hT hm hd hF hb hblack (fun K hK h8 y hy => ?_) ?_ ?_
      · rw [trb_fld_wr_node hT hF.np.wr (by simp) (by simp) hy hK h8,
          trb_fld_wr_node hT hF.np hm0 hm8 hy hK h8]
      · rw [node_wr_ne hF.np.wr (by simp) (by simp) hr0 hr8 (by rw [timer_root_val]; simp),
          node_wr_ne hF.np hm0 hm8 hr0 hr8 (by rw [timer_min_val, timer_root_val]; simp)]
      · rw [node_wr_ne hF.np.wr (by simp) (by simp) hm0 hm8 (by rw [timer_min_val]; simp),
          node_wr_eq hF.np hm0 hm8, emk, TRB.attach_min, if_pos hp]
    · rw [hlater hp]
      refine CoreTree.of_fix hT hm hd hF hb hblack (fun _ _ _ _ _ => rfl) rfl ?_
      rw [hmin, hm.old.min, emk, TRB.attach_min, if_neg hp]
  · intro y hy
    by_cases hp : ctx.pre = []
    · have hyT := hm.inT y (hF.keys ▸ hy)
      rw [hfirst hp, show tdA y = core.num.U64.wrapping_add y 3528#u64 from rfl,
        trb_fld_wr_node hT hF.np.wr (by simp) (by simp) hyT (by simp) (by simp),
        trb_fld_wr_node hT hF.np hm0 hm8 hyT (by simp) (by simp)]
      exact htd y hy
    · rw [hlater hp]
      exact htd y hy
  · intro y hy
    by_cases hp : ctx.pre = []
    · have hyT := hm.inT y (hF.keys ▸ hy)
      rw [hfirst hp, show tbA y = core.num.U64.wrapping_add y 3536#u64 from rfl,
        trb_fld_wr_node hT hF.np.wr (by simp) (by simp) hyT (by simp) (by simp),
        trb_fld_wr_node hT hF.np hm0 hm8 hyT (by simp) (by simp)]
      exact htb y hy
    · rw [hlater hp]
      exact htb y hy
  · by_cases hp : ctx.pre = []
    · rw [hfirst hp, if_pos hp]
      exact node_wr_eq (o := layout.node.REPROGRAM) (v := 1#u64) hF.np.wr (by simp) (by simp)
    · simpa only [hlater hp, if_neg hp] using hrep

/-- Removing the old local timer erases its key in order and leaves the
retained raw deadline, badge and REPROGRAM words intact. -/
theorem tcbTimerRemove_orderA {Cs : Set U64} (s : S) (t : U64) {W : TRB.RBT}
    (hT : TcbPlaced T) (ht : t ∈ T) (hR : TimerRB st T Cs s)
    (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hcpu : L.cpu s ∈ Cs)
    (hW : CoreTree st T s (L.cpu s) W)
    (hlocal : L.mem s (tdA t) ≠ 0#u64 → (L.mem s (thA t)).val >>> 8 = (L.cpu s).val) :
    timer.remove st s t ⦃ s' =>
      L.cpu s' = L.cpu s ∧ L.mem s' (tdA t) = 0#u64 ∧ NodePlaced st T s' (L.cpu s) ∧
      ∃ W', CoreTree st T s' (L.cpu s) W' ∧ W'.keys = W.keys.filter (· != t) ∧
        (∀ y ∈ W'.keys, L.mem s' (tdA y) = L.mem s (tdA y) ∧ L.mem s' (tbA y) = L.mem s (tbA y)) ∧
        L.mem s' (L.nodeAt s' (L.cpu s) layout.node.REPROGRAM) =
          L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ⦄ := by
  have hoM : layout.node.TIMER_MIN.val < 4288 := by rw [timer_min_val]; simp
  have hoR : layout.node.TIMER_ROOT.val < 4288 := by rw [timer_root_val]; simp
  have hoR8 : layout.node.TIMER_ROOT.val % 8 = 0 := by rw [timer_root_val]
  refine WP.spec_mono (WP.spec_and (timer.remove.rb s t hT ht hR hN)
      (timer.remove.struct s t (Q := RmQ st T s t) hT ht hR hN ?_)) fun s' hs => ?_
  · intro c ctx ct a b s1 ctxX tx rr s7 hc ct0 sh m hrr
    subst hrr
    have htW : t ∈ (ctx.plug (.node ct a t b)).keys := TRB.Ctx.keys_sub ctx _ t (by simp [TRB.RBT.keys])
    obtain ⟨mb, hb⟩ := ct0.bal
    obtain ⟨n, hcx, hdb, hRB, hdep⟩ := rf_init hb ct0.black ct0.height_le sh
    have ek := sh.keys
    have hsub := delKeys_sub ctx ct a b t
    have hd7 : (ctxX.plug tx).keys.Nodup := by rw [ek]; exact ct0.nodup.sublist hsub
    have hk7 : ∀ y ∈ (ctxX.plug tx).keys, y ∈ T := fun y hy => by
      rw [ek] at hy; exact ct0.inT y (hsub.subset hy)
    refine WP.spec_mono (timer.remove_fixup.rb s7 c hT m.np m.rep hd7 hk7 hcx hdb hRB (by omega))
      fun s8 ⟨W', m', hF, hb', hbl'⟩ => ?_
    intro c' W0 hc' hr0
    have ec : c' = c := UScalar.eq_of_val_eq (hc'.symm.trans (ct0.core t htW))
    subst ec
    have e0 := TRB.Rep.det m.rep hr0
    subst e0
    exact ⟨W', m', hF, hb', hbl'⟩
  obtain ⟨⟨hR', htd, hN', _⟩, hs⟩ := hs
  rcases hs with ⟨h0, rfl⟩ | ⟨c, hc, ctx, ct, a, b, ct0, s1, ctxX, tx, rr, s7, s8, w1, hm1, sh, m, h1, h2, rfl⟩
  · have hn : t ∉ W.keys := fun ht' => hW.armed _ ht' h0
    have hf : W.keys.filter (· != t) = W.keys := by
      apply List.filter_eq_self.mpr
      exact fun y hy => bne_iff_ne.mpr (fun e => hn (e ▸ hy))
    exact ⟨rfl, htd, hN' _ hcpu, W, hW, hf.symm, (fun _ _ => ⟨rfl, rfl⟩), rfl⟩
  have hNc := hN c hc
  have htW : t ∈ (ctx.plug (.node ct a t b)).keys := TRB.Ctx.keys_sub ctx _ t (by simp [TRB.RBT.keys])
  have hsub := delKeys_sub ctx ct a b t
  have hkW : ∀ y ∈ (ctx.plug (.node ct a t b)).keys, y ∈ T := ct0.inT
  -- the state `s1` (after the `TIMER_MIN` write)
  have eb1 : L.nodeBase s1 c = L.nodeBase s c := by simp [LawfulStore.nodeBase, w1.1]
  have hN1 : NodePlaced st T s1 c := ⟨by rw [eb1]; exact hNc.align, by rw [eb1]; exact hNc.fits, by rw [eb1]; exact hNc.disj⟩
  have k1 := KeepOut.of_wi (X := fun _ => False) hT hNc (w1.mono fun b hb => Or.inr ⟨_, hoM, hb⟩)
  -- the tree `W8` before the clearing
  have A : ∃ W8, TRB.Rep (lk st s8) 0#u64 (L.mem s8 (L.nodeAt s8 c layout.node.TIMER_ROOT)) W8 ∧
      W8.keys = TRB.delKeys ctx a b ∧ (∃ m8, TRB.Bal W8 m8) ∧ W8.isRed = false ∧
      WritesIn st s1 s8 (FixFoot st s1 c (ctx.plug (.node ct a t b)).keys) ∧
      (∀ y ∈ T, (L.mem s8 (thA y)).val >>> 8 = (L.mem s1 (thA y)).val >>> 8) ∧ NodePlaced st T s8 c := by
    obtain ⟨mb, hb⟩ := ct0.bal
    cases rr with
    | true =>
      have e8 := h1 rfl
      subst e8
      obtain ⟨m', hb', hbl'⟩ := del_red_bal hb ct0.black sh
      exact ⟨_, m.rep, sh.keys, ⟨m', hb'⟩, hbl', m.wi, m.core, m.np⟩
    | false =>
      obtain ⟨W', m', hF, hb', hbl'⟩ := h2 rfl c _ (ct0.core t htW) m.rep
      refine ⟨W', hF.rep, hF.keys.trans sh.keys, ⟨m', hb'⟩, hbl', ?_, fun y hy => (hF.core y hy).trans (m.core y hy),
        hF.np⟩
      refine (m.wi.trans hF.wi).mono fun w hw => hw.elim id fun hw => ?_
      rcases hw with ⟨z, hz, e⟩ | e
      · refine Or.inl ⟨z, hz.imp_right fun hz => ?_, e⟩
        rw [sh.keys] at hz; exact hsub.subset hz
      · exact Or.inr (by rw [e, nodeAt_of_ksb m.wi.1])
  obtain ⟨W8, rep8, keys8, ⟨m8, bal8⟩, black8, wi18, core18, np8⟩ := A
  -- the clearing
  have wc := clrT_wi (st := st) s8 hT ht
  have kc := KeepOut.of_wi (X := (· = t)) hT np8 (wc.mono fun w ⟨K, hK, e⟩ => (Or.inl ⟨t, Or.inr ⟨ht, rfl⟩, K, hK, e⟩ : XFoot st T s8 (· = t) c w))
  have nodec : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (clrT st s8 t) (L.nodeAt (clrT st s8 t) c o) = L.mem s8 (L.nodeAt s8 c o) := fun o ho ho8 => by
    rw [nodeAt_of_ksb wc.1]
    exact wc.mem_eq (nodeAt_aligned np8 ho ho8) fun ⟨K, hK, e⟩ =>
      node_ne_tz hT np8 ho (Tz.of_mem ht) hK (congrArg UScalar.val e)

  have hc0 : c = L.cpu s := UScalar.eq_of_val_eq ((ct0.core t htW).symm.trans (hlocal (ct0.armed t htW)))
  have eW : (ctx.plug (.node ct a t b)) = W := ct0.uniq (hc0.symm ▸ hW)
  have keyfilter : W8.keys = W.keys.filter (· != t) := by
    rw [keys8, ← eW, TRB.plug_t_keys, TRB.delKeys_eq]
    have hn := delKeys_not ct0.nodup
    rw [TRB.delKeys_eq] at hn
    have ha : (ctx.pre ++ a.keys).filter (· != t) = ctx.pre ++ a.keys :=
      List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => hn (e ▸ List.mem_append_left _ hy)
    have hb : (b.keys ++ ctx.post).filter (· != t) = b.keys ++ ctx.post :=
      List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => hn (e ▸ List.mem_append_right _ hy)
    rw [List.filter_append, ha, List.filter_cons]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hb]
  have hkeep (y : U64) (hy : y ∈ W8.keys) :
      L.mem (clrT st s8 t) (tdA y) = L.mem s (tdA y) ∧ L.mem (clrT st s8 t) (tbA y) = L.mem s (tbA y) := by
    have hmem : y ∈ (ctx.plug (.node ct a t b)).keys := hsub.subset (keys8 ▸ hy)
    have hyT := hkW y hmem
    have hne : y ≠ t := fun e => delKeys_not ct0.nodup (e ▸ keys8 ▸ hy)
    constructor
    · exact (kc.fld y hyT hne 3528#u64 (by simp) (by simp)).trans
        ((wi_fix_td hT hkW hN1 wi18 hyT).trans (k1.fld y hyT id 3528#u64 (by simp) (by simp)))
    · exact (kc.fld y hyT hne 3536#u64 (by simp) (by simp)).trans
        ((fixupBadgeA hT hkW hN1 wi18 hyT).trans (k1.fld y hyT id 3536#u64 (by simp) (by simp)))
  have hrep : TRB.Rep (lk st (clrT st s8 t)) 0#u64
      (L.mem (clrT st s8 t) (L.nodeAt (clrT st s8 t) c layout.node.TIMER_ROOT)) W8 := by
    rw [nodec _ hoR hoR8]
    refine rep8.congr fun y hy => ?_
    have hyT := hkW y (hsub.subset (keys8 ▸ hy))
    have hne : y ≠ t := fun e => delKeys_not ct0.nodup (e ▸ keys8 ▸ hy)
    have f := kc.fld y hyT hne
    refine ⟨f 3544#u64 (by simp) (by simp), f 3552#u64 (by simp) (by simp),
      f 3560#u64 (by simp) (by simp), ?_⟩
    show ((L.mem (clrT st s8 t) (thA y) &&& 1#u64) != 0#u64) = ((L.mem s8 (thA y) &&& 1#u64) != 0#u64)
    rw [show thA y = core.num.U64.wrapping_add y 3568#u64 from rfl, f 3568#u64 (by simp) (by simp)]
  obtain ⟨W', hW'⟩ := hR'.tree c hc
  have e := TRB.Rep.det hW'.rep hrep
  subst W'
  have hprog1 : L.mem s1 (L.nodeAt s1 c layout.node.REPROGRAM) =
      L.mem s (L.nodeAt s c layout.node.REPROGRAM) := by
    rw [nodeAt_of_ksb w1.1]
    exact w1.mem_eq (nodeAt_aligned hNc (by simp) (by simp))
      (nodeAt_ne hNc (by simp) hoM (by rw [timer_min_val]; simp))
  have hprog := (nodec layout.node.REPROGRAM (by simp) (by simp)).trans
    ((fixupReprogramA wi18 hT hN1 hkW).trans hprog1)
  have ecpu := wc.2.1.trans (wi18.2.1.trans w1.2.1)
  rw [hc0] at hW' hprog
  exact ⟨ecpu, htd, hN' _ hcpu, W8, hW', keyfilter, hkeep, hprog⟩


end

private theorem timerSplitA {α : Type} {p : α → Bool} (pre post : List α)
    (hpre : ∀ x ∈ pre, p x = true) (hpost : ∀ x ∈ post, p x = false) :
    (pre ++ post).takeWhile p = pre ∧ (pre ++ post).dropWhile p = post := by
  induction pre with
  | nil =>
    cases post with
    | nil => simp
    | cons y ys => simp [hpost y (by simp)]
  | cons x xs ih =>
    obtain ⟨ht, hd⟩ := ih (fun y hy => hpre y (by simp [hy]))
    simp [hpre x (by simp), ht, hd]

/-- The Ext selector uses the same prefix as the concrete descent,
so equal deadlines precede the new entry. The queue is after removing
the previous entry for this target. -/
theorem fl4SetTcbTimer_placementA {target : ObjRef} {deadline : Time} {badge : Data}
    (pre post : List (ObjRef × Fl4TcbTimer)) (hd : deadline ≠ 0)
    (hn : ∀ e ∈ pre ++ post, e.1 ≠ target)
    (hpre : ∀ e ∈ pre, e.2.deadline ≤ deadline)
    (hpost : ∀ e ∈ post, deadline < e.2.deadline) :
    fl4SetTcbTimer (pre ++ post) target deadline badge =
      (pre ++ (target, ⟨deadline, badge⟩) :: post, pre.isEmpty) := by
  have hfilter : (pre ++ post).filter (fun e => e.1 != target) = pre ++ post := by
    apply List.filter_eq_self.mpr
    intro e he
    simpa using hn e he
  have hle (e : ObjRef × Fl4TcbTimer) (he : e ∈ pre) : decide (e.2.deadline ≤ deadline) = true :=
    decide_eq_true (hpre e he)
  have hgt (e : ObjRef × Fl4TcbTimer) (he : e ∈ post) : decide (e.2.deadline ≤ deadline) = false :=
    decide_eq_false (by
      intro h
      have h' := hpost e he
      change e.2.deadline.toNat ≤ deadline.toNat at h
      change deadline.toNat < e.2.deadline.toNat at h'
      omega)
  obtain ⟨ht, hdrop⟩ := timerSplitA pre post hle hgt
  simp only [fl4SetTcbTimer, hfilter, if_neg hd, ht, hdrop, List.append_assoc, List.singleton_append]

end Fl4ProofsA64.P3
