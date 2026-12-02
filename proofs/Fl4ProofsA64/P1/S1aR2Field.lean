/-
P1 (aarch64): R2 as a field of the deletion loops (A64-S1A gen 41).

`LoopMP.r2M` adds R2 to a `LoopMP` field whose invariant gives `MdbS`: `M` gains `S1aDelM`, `Pn` gains
`S1aDelPn`, `Zr` gains that the slot's capability is not read by R2. The finalisation of a VSpace
capability is the one obligation left to the caller (`S1aFinVs`); every other step is proved here.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Loop
import Fl4ProofsA64.P1.QueueZombieQ
import Fl4ProofsA64.P1.QueueVsKeep
import Fl4ProofsA64.P1.MdbDelIn
import Fl4ProofsA64.P1.MdbCapI

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {Cs Ac OS D Vc Ub Pt Pp Tb Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {K : capability.Cap → Prop} {Ty : S → Prop} {s0 : S}

/-- The capability kinds of the VSpace layer, whose finalisation may write translation state. -/
def S1aVsCap : capability.Cap → Prop
  | .PageTable .. | .PageDirectory .. | .Pdpt .. | .Pml4 .. | .HighVSpace .. | .Ept .. | .Frame ..
  | .AsidPool .. => True
  | _ => False

theorem S1aVsCap.unread {c : capability.Cap} (h : ¬ S1aVsCap c) : ¬ S1aR2Reads c := fun reads => by
  cases c <;> first | exact h trivial | exact reads

/-- The remaining obligation: finalising a VSpace capability leaves R2 over the other slots. -/
def S1aFinVs (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS : Set U64)
    (C M0 : S → Prop) (X : S → U64 → capability.Cap → Prop) (H : Heap) (Pt Pp Tb Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) : Prop :=
  ∀ (s : S) (a : A) (x : U64) (c : capability.Cap) (f : Bool), C s → M0 s →
    S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s → x ∈ OS → obj.Slot.cap st x s = ok c → X s x c →
    cdt.is_final_capability_with_cap st s x c = ok f → S1aVsCap c →
    objects.finalise_cap st ar s a c f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.2.1 x ⦄

/-- A write set of slot words keeps every VSpace word. -/
private theorem vsKeepSlots {Omega Sg Scs : Set U64} {Z : U64 → Nat} {kb : U64}
    (vr : VrOK Omega Sg Scs Z OS Vc Ub kb Pt) {s s' : S}
    (w : WritesIn st s s' (W7.CapW ∅ {b | InOS OS b} ∅)) : VsKeep st kb Pt s s' := fun b hb => by
  have hA : VsR kb Pt b := hb
  exact w.mem_eq (vr.al _ hA) fun hc => by
    rcases hc with ⟨t, ht, -⟩ | ⟨hin, -⟩
    · exact absurd ht (Set.notMem_empty t)
    · exact vr.os _ hA hin

/-- The in-place `Zombie` write: its slot and the other capabilities. -/
theorem obj.Slot.set_cap.zombieCaps {T Omega Sg : Set U64} (hO : OSOK T Omega Sg OS) {s : S} {x p t n : U64}
    (hx : x ∈ OS) (hp : Canon p) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => L.ksb s' = L.ksb s ∧ (∃ t', capA st s' x = .Zombie p t' n) ∧
      ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  exact ⟨by simp, ⟨_, capA_wr2_self hO hx (decode_zw p t n hp)⟩, fun _ hy e => capA_wr2_other hO hx hy e⟩

set_option maxHeartbeats 2000000 in
/-- R2 added to a `LoopMP` field of the deletion loops. -/
theorem LoopMP.r2M {M0 : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Pn : S → U64 → Prop}
    (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (vsK : ∀ c, K c → S1aVsCap c)
    (hM : LoopMP st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Pn M0)
    (hMS : ∀ s, M0 s → MdbS st OS s)
    (hFin : S1aFinVs st ar OS (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      M0 (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) H Pt Pp Tb Te Kt Lv Re bits n) :
    LoopMP st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n' => Zr s x p t n' ∧ ¬ S1aR2Reads (capA st s x))
      (fun s x => Pn s x ∧ S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x)
      (fun s => M0 s ∧ S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) where
  fin s a x c f hC m hx hc hX hf := by
    have base := hM.fin s a x c f hC m.1 hx hc hX hf
    have capx : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
    by_cases vs : S1aVsCap c
    · refine WP.spec_mono (WP.spec_and base (hFin s a x c f hC m.1 m.2 hx hc hX hf vs)) ?_
      rintro r ⟨⟨z, p, q⟩, null, pending⟩
      have removable : cdt.cap_removable r.1.1 x = ok true := by rw [null]; rfl
      exact ⟨fun p' t n' e => (by rw [null] at e; cases e),
        fun h => ⟨p h, pending⟩, fun h => (h removable).elim⟩
    · obtain ⟨zq, _, irq⟩ := hX
      have zs : ZS Vc D H.scs (L.idleW s) (L.mem s (scA (L.idleW s))) c :=
        zq.elim (fun h => h.1) (fun h => (vs (vsK c h)).elim)
      have words := finVK E.arch E.os E.sca E.vc E.vr hC E.irq irq hx hc zs a f
      have slots := finXS (ar := ar) E.arch E.os E.sca E.vc hC E.irq irq hx hc zs a f
      refine WP.spec_mono (WP.spec_and base (WP.spec_and slots words)) ?_
      rintro r ⟨⟨z, p, q⟩, ⟨_, after, kept, _⟩, mem⟩
      have ksb : L.ksb r.2.1 = L.ksb s := after.ksb.trans hC.ksb.symm
      have memHere : VsKeep st (L.ksb s) Pt s r.2.1 := by rw [hC.ksb]; exact mem
      have caps : ∀ y ∈ OS, S1aCapSame st s r.2.1 y := by
        intro y hy
        rcases kept y hy with same | ⟨node, empty⟩
        · exact Or.inl (okinj ((capA_eq _ _).symm.trans (same.trans (capA_eq _ _))))
        · refine Or.inr ⟨?_, ?_⟩
          · obtain ⟨i, hi, rfl⟩ := node
            rcases irq i hi _ (capA_eq s _) with ⟨_, _, _, _, e⟩ | e <;> (rw [e]; exact id)
          · rw [okinj ((capA_eq _ _).symm.trans empty)]
            exact id
      have next := S1aDelM.keep m.2 ksb memHere caps
      have unread : ¬ S1aR2Reads (capA st r.2.1 x) := by
        rcases kept x hx with same | ⟨_, empty⟩
        · rw [okinj ((capA_eq _ _).symm.trans (same.trans hc))]
          exact S1aVsCap.unread vs
        · rw [okinj ((capA_eq _ _).symm.trans empty)]
          exact id
      exact ⟨fun p' t n' e => ⟨z p' t n' e, unread⟩, fun h => ⟨p h, next.drop unread⟩,
        fun h => ⟨q h, next⟩⟩
  en s x m hc := ⟨hM.en s x m.1 hc, m.2.drop (by rw [okinj ((capA_eq s x).symm.trans hc)]; exact id)⟩
  setz s x p t n' hC m hx hp hz := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    refine WP.spec_mono (WP.spec_and (hM.setz s x p t n' hC m.1 hx hp hz.1)
      (WP.spec_and (W7.obj.Slot.set_cap.capw (osw E.os hx)) (obj.Slot.set_cap.zombieCaps E.os hx hp))) ?_
    rintro s' ⟨m0, w, base, ⟨t', here⟩, other⟩
    refine ⟨m0, ?_⟩
    have mem : VsKeep st (L.ksb s) Pt s s' := by rw [hC.ksb]; exact vsk_cw q E.vr w
    refine S1aDelM.keep m.2 base mem fun y hy => ?_
    by_cases e : y = x
    · subst e
      exact Or.inr ⟨hz.2, by rw [here]; exact id⟩
    · exact Or.inl (other y hy e)
  setd s x p t n' hC m hx hp hz he hn := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    refine WP.spec_mono (WP.spec_and (hM.setd s x p t n' hC m.1 hx hp hz he hn)
      (WP.spec_and (W7.obj.Slot.set_cap.capw (osw E.os hx)) (obj.Slot.set_cap.zombieCaps E.os hx hp))) ?_
    rintro s' ⟨m0, w, base, ⟨t', here⟩, other⟩
    refine ⟨m0, ?_⟩
    have mem : VsKeep st (L.ksb s) Pt s s' := by rw [hC.ksb]; exact vsk_cw q E.vr w
    refine S1aDelM.keep m.2 base mem fun y hy => ?_
    by_cases e : y = x
    · subst e
      refine Or.inr ⟨?_, by rw [here]; exact id⟩
      rw [okinj ((capA_eq s y).symm.trans hz)]
      exact id
    · exact Or.inl (other y hy e)
  swap s p y hC m hp hy hne hz := by
    have words := cdt.cap_swap_for_delete.capxW E.os (hMS s m.1) (E.dom hp) (E.dom hy) (E.dcan p hp) (E.dcan y hy)
    refine WP.spec_mono (WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz) words) ?_
    rintro s' ⟨m0, w, first, second, other⟩
    have mem : VsKeep st (L.ksb s) Pt s s' := by rw [hC.ksb]; exact vsKeepSlots E.vr w
    exact ⟨m0, m.2.swap (E.dom hp) (E.dom hy) w.1 mem first second other⟩
  pre s a hC m := by
    refine WP.spec_mono (WP.spec_and (hM.pre s a hC m.1) (WP.spec_and
      (sched.preemption_point.jv E.arch E.os E.vc hC (by rw [hC.ksb]; exact E.wu))
      (sched.preemption_point.vk E.arch E.vr hC hC.ksb))) ?_
    rintro r ⟨m0, ⟨after, kept, _⟩, mem⟩
    refine ⟨m0, S1aDelM.keep m.2 (after.ksb.trans hC.ksb.symm) (by rw [hC.ksb]; exact mem)
      fun y hy => Or.inl ?_⟩
    have same := kept y hy
    have words : obj.Slot.cap st y r.2.1 = obj.Slot.cap st y s := by
      rw [DPF.slot_cap_dec, DPF.slot_cap_dec, same.1, same.2.1]
    exact okinj ((capA_eq _ _).symm.trans (words.trans (capA_eq _ _)))
  emp s a x cl hC m hx hcl := by
    refine WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl) (WP.spec_and
      (cdt.empty_slot.zs E.arch E.os E.vc hC hx hcl E.irqSt)
      (cdt.empty_slot.vk E.arch E.os E.vr hC hx hcl hC.ksb))) ?_
    rintro r ⟨m0, ⟨after, kept, empty, _⟩, mem⟩
    refine ⟨m0, ?_⟩
    refine S1aDelPn.restore m.2 (after.ksb.trans hC.ksb.symm) (by rw [hC.ksb]; exact mem)
      (fun y hy e => Or.inl ?_) (by rw [okinj ((capA_eq _ _).symm.trans empty)]; exact id)
    have same := kept y hy e
    have words : obj.Slot.cap st y r.1 = obj.Slot.cap st y s := by
      rw [DPF.slot_cap_dec, DPF.slot_cap_dec, same.1, same.2]
    exact okinj ((capA_eq _ _).symm.trans (words.trans (capA_eq _ _)))

end Fl4ProofsA64.P1.W7.R.ST
