/-
A64-S1A gen 41: Retype frames the reserved words of existing HighVSpace roots.
The placement, untyped range, and cap-tree invariants provide the exclusions.
Named premises: none new.
-/
import Fl4ProofsA64.P1.S1aHvPt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {OS Cs Rp Nt Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **Retype keeps any word set `X` off the decode's write frame** (the generalisation of `keepVsWords`: its facts about `X`
as direct hypotheses). `X` is aligned, meets no `OS` slot, no TCB low word, `STATE` or `DP` word, no node word, no state-block word,
and lies outside the free part of the source region and, under a RAM reset, outside the whole region. -/
theorem untyped.decode.keepWords (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s) {X : Set U64}
    (hal : ∀ b ∈ X, Aligned b)
    (osOff : ∀ x ∈ OS, ∀ o : U64, o.val < 32 → wa x o ∉ X)
    (tcb : ∀ {t k b : U64}, H t = some .tcb → (k.val < 224 ∨ k.val = 3328 ∨ k.val = 3584) → b ∈ X → wa t k ≠ b)
    (node : ∀ {s1 : S} {c o b : U64}, L.ksb s1 = L.ksb s → c ∈ Cs → o.val < 4288 → b ∈ X → L.nodeAt s1 c o ≠ b)
    (ksOff : ∀ b ∈ X, ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b)
    (freeOff : dev = false → ∀ b ∈ X, ¬ (p.val + fi.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val))
    (resetOff : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ b ∈ X, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val))
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ b ∈ X, L.mem s' b = L.mem s b ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have slotOff : ∀ b ∈ X, ¬ (b = slot ∨ b = wa slot 8#u64) := by
    intro b hb
    rintro (e | e)
    · rw [e] at hb
      have hfit := R.os.fit slot R.src
      have hzero : (0#u64 : U64).val = 0 := rfl
      have eq : wa slot 0#u64 = slot := UScalar.eq_of_val_eq (by
        rw [wadd_val (by rw [hzero]; omega), hzero, Nat.add_zero])
      exact osOff slot R.src 0#u64 (by simp) (eq.symm ▸ hb)
    · exact osOff slot R.src 8#u64 (by simp) (e ▸ hb)
  have decoded : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r =>
      WritesIn st s r.2.1 (fun b => b ∉ X) ⦄ := by
    refine untyped.decode.decG (P := fun _ s' => WritesIn st s s' fun b => b ∉ X) hA a lbl len slot
      buf p sb fi dev (fun _ => WritesIn.refl _ _) (fun h => (mask.noShare h).elim) ?_
    intro s2 reset aligned nt us dest off win e args
    have w := (restart_frame R.os q e).2
    have restart : WritesIn st s s2 (fun b => b ∉ X) := w.mono fun b h hb => by
      rcases h with eq | eq
      · rw [stA_eq] at eq
        exact tcb q.curT (by simp) hb eq.symm
      · exact node rfl q.cur (by simp) hb eq.symm
    have arith := UtArgs.arithA R.ty R.ext R.cap R.utv args
    have finish {s1 s' : S} {H1 : Heap}
        (sub : ∀ t, H1 t = some .tcb → H t = some .tcb)
        (pre : WritesIn st s s1 (fun b => b ∉ X))
        (offWindow : ∀ b ∈ X, WKA nt → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val))
        (wr : WritesIn st s1 s' (RFw st H1 (H.frame ∪ X) s1 (WKA nt) aligned (zA nt.val us) win.val)) :
        WritesIn st s s' (fun b => b ∉ X) :=
      (pre.trans wr).mono fun b h hb => by
        rcases h with out | (⟨t, ht, k, hk, eq⟩ | ⟨_, out⟩) | ⟨wk, lo, hi⟩ | eq | ⟨t, ht, eq⟩
        · exact out hb
        · exact tcb (sub t ht) (by omega) hb eq.symm
        · exact out (Set.mem_union_right _ hb)
        · exact offWindow b hb wk ⟨lo, hi⟩
        · exact node pre.1 R.core0 (by simp) hb eq.symm
        · exact tcb (sub t ht) (by simp) hb eq.symm
    have excludeDev (hd : dev = true) : ∀ b ∈ X, WKA nt →
        ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
      intro _ _ wk
      obtain ⟨h1, h12, h14⟩ := arith.1 hd
      unfold WKA at wk
      omega
    have excludeRam {lo : Nat} (low : lo ≤ aligned.val)
        (offRange : ∀ b ∈ X, ¬ (lo ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)) :
        ∀ b ∈ X, WKA nt → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
      fun b hb _ ⟨l, u⟩ => offRange b hb ⟨le_trans low l, lt_of_lt_of_le u arith.2.2.2.2.1⟩
    have positive (hd : dev = false) : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi (hd ▸ R.cap)) (CrtA.of_args R args).pa
    cases reset
    · have C := (CrtP.of0 R e args).widen (X := X) (fun x hx o ho _ => osOff x hx o ho)
      cases dev
      · refine WP.spec_mono (untyped.retype.liveR hA C (positive rfl) a) ?_
        rintro _ ⟨E, _⟩
        exact finish (fun _ ht => ht) restart (excludeRam (by simpa using arith.2.2.2.1) (freeOff rfl)) E.fr
      · exact WP.spec_mono (untyped.retype.liveD C a) fun _ ⟨E, _⟩ =>
          finish (fun _ ht => ht) restart (excludeDev rfl) E.fr
    cases dev
    · have resetArgs := args
      obtain ⟨_, _, _, _, _, _, _, _, _, _, resetEq, _⟩ := resetArgs
      obtain ⟨v, nc⟩ := resetEq.1 rfl
      cases v
      have skipReset : ∀ b ∈ X, ¬ RstW st s2 slot p sb b := by
        intro b hb
        rintro (h | h | h)
        · exact resetOff rfl nc b hb h
        · exact slotOff b hb h
        · rcases PPW.of w.1 w.2.1 h with h | h | h
          · exact ksOff b hb _ (by simp) h.symm
          · exact node rfl q.cur (by simp) hb h.symm
          · exact node rfl q.cur (by simp) hb h.symm
      have afterReset {s1 : S} (wr : WritesIn st s2 s1 (RstW st s2 slot p sb)) :
          WritesIn st s s1 (fun b => b ∉ X) :=
        restart.trans (wr.mono fun b h hb => skipReset b hb h) |>.mono fun _ h => h.elim id id
      refine WP.spec_mono (untyped.retype.stZFCRUG hA R e a args
        (fun _ _ s' => WritesIn st s s' fun b => b ∉ X)
        (fun _ _ _ wr _ => afterReset wr) ?_) ?_
      · intro s1 a1 wr _ C H' _ _ _ _
        have C' := C.widen (X := X) (fun x hx o ho _ => osOff x hx.1 o ho)
        exact WP.spec_mono (untyped.retype.liveR hA C' (positive rfl) a1) fun _ ⟨E, _⟩ =>
          finish (fun _ ht => (Heap.drop_eq_some.1 ht).2) (afterReset wr)
            (excludeRam (CrtA.of_args R args).pa (resetOff rfl nc)) E.fr
      · rintro _ ⟨_, _, _, _, _, _, h⟩
        exact h
    · refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a args
        (fun _ _ s' => WritesIn st s s' fun b => b ∉ X) ?_) ?_
      · intro s1 a1 wr _ C H' _ _ _ _
        have beforeCreate : WritesIn st s s1 (fun b => b ∉ X) := (restart.trans (wr.mono fun b hw hb => slotOff b hb hw)).mono fun _ h => h.elim id id
        have C' := C.widen (X := X) (fun x hx o ho _ => osOff x hx o ho)
        exact WP.spec_mono (untyped.retype.liveD C' a1) fun _ ⟨E, _⟩ =>
          finish (fun _ ht => ht) beforeCreate (excludeDev rfl) E.fr
      · rintro _ ⟨_, _, _, _, _, _, h⟩
        exact h
  refine WP.spec_mono decoded ?_
  rintro ⟨_, s', _⟩ wr b hb
  exact wr.mem_eq (hal b hb) (fun h => h hb)

set_option maxHeartbeats 4000000 in
/-- Retype frames placed VSpace words outside the allocation window and any RAM reset. -/
theorem untyped.decode.keepVsWords (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) {X : Set U64}
    (pt : ∀ b ∈ X, VsR (L.ksb s) Pt b)
    (freeOff : dev = false → ∀ b ∈ X, ¬ (p.val + fi.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val))
    (resetOff : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ b ∈ X, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val))
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ b ∈ X, L.mem s' b = L.mem s b ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have osOff : ∀ x ∈ OS, ∀ o : U64, o.val < 32 → wa x o ∉ X := by
    intro x hx o ho hin
    have value := wv (R.os.fit x hx) ho
    exact vr.os _ (pt _ hin) ⟨x, hx, by rw [value]; omega, by rw [value]; omega⟩
  have outside : ∀ b ∈ X, OutsideObjs st H.tcbs Cs s b :=
    fun b hb => q.omega b (vr.om b (pt b hb))
  refine untyped.decode.keepWords hA D P B cap mask (X := X) (fun b hb => vr.al b (pt b hb)) osOff ?_ ?_
    (fun b hb o ho => vr.ks b (pt b hb) o ho) freeOff resetOff a lbl len buf
  · intro t k b ht hk hb eq
    exact out_ne_field (outside _ hb) ht (q.tcbs _ ht) (by rcases hk with h | h | h <;> omega) (congrArg UScalar.val eq)
  · intro s1 c o b hks hc ho hb eq
    rw [nodeAt_of_ksb hks] at eq
    exact out_ne_node (outside b hb) hc (q.nodes c hc) ho (congrArg UScalar.val eq)

set_option maxHeartbeats 4000000 in
/-- Retype preserves the reserved word of every root named before the decode. -/
theorem untyped.decode.keepOldHi (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub : Set U64} {Z : U64 → Nat}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt) (hg : PtHG H Pt) (hv : HvPt st Pt OS s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      HrW st (HvRt st OS s) s s' ⦄ := by
  let X : Set U64 := {b | ∃ t ∈ HvRt st OS s, b = wa t 4088#u64}
  have pt : ∀ b ∈ X, VsR (L.ksb s) Pt b := by
    rintro _ ⟨t, ht, rfl⟩
    exact Or.inl ⟨t, hv.rt ht, 4088#u64, by simp, by simp, rfl⟩
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have val : ∀ t ∈ HvRt st OS s, (wa t 4088#u64).val = t.val + 4088 := by
    intro t ht
    have hf := hg.fit R.heap t (hv.rt ht)
    exact wadd_val (by change t.val + 4088 < 2 ^ 64; omega)
  have freeOff (hd : dev = false) : ∀ b ∈ X, ¬ (p.val + fi.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
    rintro b ⟨t, ht, rfl⟩ bounds
    obtain ⟨_, obj, z, he, hlo, hhi⟩ := hg t (hv.rt ht)
    have hc : capA st s slot = .Untyped p sb fi false := hd ▸ R.cap
    obtain ⟨⟨_, _, hvalid, _, _⟩, _, _⟩ := R.stz
    have hoff := hvalid slot R.src p sb fi hc obj (.other z) he
    simp only [HKind.bits] at hoff
    rw [val t ht] at bounds
    omega
  have resetOff (hd : dev = false) (he : cdt.ensure_no_children st s slot = ok (.Ok ())) :
      ∀ b ∈ X, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
    rintro b ⟨t, ht, rfl⟩ bounds
    have named := ht
    obtain ⟨x, hx, m, asid, hc⟩ := named
    have hoff := PtHG.keyOffNC P B R.src (hd ▸ R.cap) he hg hx
      (by rw [hc]; exact RngKeyA.hv t m asid) (by rw [hc, ptrA_hv]) (hv.rt ht)
    rw [val t ht] at bounds
    omega
  exact WP.spec_mono (untyped.decode.keepVsWords hA D P B cap mask vr pt freeOff resetOff a lbl len buf)
    fun _ keep t ht => keep _ ⟨t, ht, rfl⟩

/-- The creation's end has either the old reserved word or the initialized word of a new root. -/
theorem UtEnd.hiCap511 {s s1 s' : S} {slot p sb : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
    {lo hi : Nat} {base nt us dest off win : U64}
    (U : UtEnd st H Cs OS s slot p sb dev H1 H' OS1 s1 s' lo hi base nt us dest off win)
    (X : UtX H H1 lo hi us) (fit : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (init : WinHi st s' base nt us win.val) (keep : HrW st (HvRt st OS s) s s')
    (Hi : HiCap511 st OS s) : HiCap511 st (OS1 ∪ NewSl dev nt us base win) s' := by
  have fit' : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by
    rw [U.E.fr.1.trans U.w1.1]
    exact fit
  have kept : CapInv st (HiCap511P st (HvRt st (OS1 ∪ NewSl dev nt us base win) s') s') OS1 s' := by
    intro y hy
    have liftTag : ∀ t m a, capA st s' y = .HighVSpace t m a →
        (L.mem s' (wa t 4088#u64) &&& 3#u64) = 3#u64 := by
      by_cases hsrc : y = slot
      · subst y
        obtain ⟨_, hc⟩ := U.E.src
        rw [hc]
        intro _ _ _ e
        cases e
      by_cases hdest : ∃ j, j < win.val ∧ y = djA dest off j
      · obtain ⟨j, hj, rfl⟩ := hdest
        rw [U.E.new j hj]
        intro t m a hc
        obtain ⟨hn, rfl⟩ := newCapA_hv U.A.hn hc
        exact init hn j hj
      · have old := (U.E.keep y hy hsrc (fun j hj e => hdest ⟨j, hj, e⟩)).trans (U.k1 y hy hsrc)
        intro t m a hc
        have hyOld := U.os y hy
        have hOld := old.symm.trans hc
        rw [keep t ⟨y, hyOld, m, a, hOld⟩]
        exact Hi y hyOld t m a hOld
    intro t m a hc
    exact ⟨⟨y, Set.mem_union_left _ hy, m, a, hc⟩, liftTag t m a hc⟩
  have grown := CapInv.growN kept (fun _ _ _ e => by cases e) (U.freshN X fit')
  exact fun y hy t m a hc => (grown y hy t m a hc).2

/-- Retype carries the reserved-entry invariant at the same end as the page-table and slot columns. -/
theorem syscall.decode_invocation.untyped_s1aRtVHi {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Vc Ub : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pt) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (Cp : PtCap st Pt OS s0 ∧ PtHG H Pt) (Df : DevFrAl st OS s0)
    (Hv : HvPt st Pt OS s0) (Hi : HiCap511 st OS s0) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' Pt' : Set U64), ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' ∧
        PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ∧ HiCap511 st OS' s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  refine WP.spec_mono (WP.spec_and (untyped.decode.s1aRtVJH hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf
    (fun H' O s' => (∃ Pt' : Set U64, (PtCap st Pt' O s' ∧ PtHG H' Pt') ∧ HvPt st Pt' O s' ∧ DevFrAl st O s') ∧
      (HrW st (HvRt st OS s0) s0 s' → HiCap511 st O s'))
    ⟨⟨Pt, Cp, Hv, Df⟩, fun _ => Hi⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X hw hp init =>
      ⟨⟨_, UtEnd.ptCapHG D P B hcap E X hw hp Cp.1 Cp.2, UtEnd.hvPtN D P B hcap E X hp Cp.2 Hv,
        UtEnd.devFrN D P B hcap E X hw Df⟩, fun keep => E.hiCap511 X B.ly.ksw init keep Hi⟩)
    (untyped.decode.keepOldHi hA D P B hcap hfm hvr Cp.2 Hv a lbl len buf)) ?_
  rintro _ ⟨⟨H', OS', Vn, Vc'', ⟨h1, h2, h3, h4, h5, h6⟩, ⟨Pt', ⟨h7, h8⟩, h9, h10⟩, hh⟩, keep⟩
  exact ⟨H', OS', Vn, Vc'', Pt', h1, h2, h3, h4, h5, h6, h7, h9, h8, h10, hh keep⟩

end Fl4ProofsA64.P1.W7.R.ST
