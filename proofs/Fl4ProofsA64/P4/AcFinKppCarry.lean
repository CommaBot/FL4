/-
P4 (DESIGN.md §9), S3b, AArch64: **`FinK''` at the consumers**: it carries from the decode state to the perform state
(`FinK''.carry`) and is kept by the `capInsert` of a TCB-cap install (`FinK''.ofCapInsert`). No premises. New module.
-/
import Fl4ProofsA64.P4.AcFinKpp
import Fl4ProofsA64.P4.AcIpcCarry
import Fl4ProofsA64.P4.AcTcbInstK
import Fl4ProofsA64.P4.AcFinBlkArms

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem BlkQ.carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) (h : BlkQ σ) : BlkQ σp where
  ep u x e hx he := by
    obtain ⟨x0, h0, st, rfl, hst⟩ := C.tcbB u x hx
    have es : st = x0.tcbState := not_idle_back hst fun i => by
      rcases i with i | i | i <;> (change epBlocked st = some e at he; rw [i] at he; cases he)
    obtain ⟨y, hy, hq⟩ := h.ep u x0 e h0 (es ▸ he)
    exact ⟨y, (C.ep e y).2 hy, hq⟩
  ntfn u x n hx he := by
    obtain ⟨x0, h0, st, rfl, hst⟩ := C.tcbB u x hx
    have es : st = x0.tcbState := not_idle_back hst fun i => by
      rcases i with i | i | i <;> (change st = .blockedOnNotification n at he; rw [i] at he; cases he)
    obtain ⟨y, q, hy, hq, hm⟩ := h.ntfn u x0 n h0 (es ▸ he)
    exact ⟨y, q, (C.ntfn n y).2 hy, hq, hm⟩

theorem Links.carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) (h : Links σ) : Links σp := by
  have av : ∀ c, Avail σp c → Avail σ c := fun c ⟨sl, h1, h2⟩ => ⟨sl, C.holder h1, by rwa [C.caps] at h2⟩
  have yk : YK σ σp :=
    { scY := fun p y' k' hy => by
        obtain ⟨y, h0, e⟩ := C.scB p y' k' hy
        exact ⟨y, k', h0, e.2.2.2.2.2.1⟩
      scYF := fun p y k hy => by
        obtain ⟨y', h1, e⟩ := C.scF p y k hy
        exact ⟨y', k, h1, e.2.2.2.2.2.1⟩
      tcY := fun p x' hx => by
        obtain ⟨x, h0, st, rfl, -⟩ := C.tcbB p x' hx
        exact ⟨x, h0, rfl⟩
      tcYF := fun p x hx => by
        obtain ⟨st, h1, -⟩ := C.tcbF p x hx
        exact ⟨_, h1, rfl⟩ }
  refine ⟨fun sc y' k' n h1 hne h2 => ?_, fun p ⟨b, r, a⟩ z sc y' k' h1 h2 h3 => ?_,
    fun sc n a => h.noIdleSc sc n (av _ a), h.yl.keep yk⟩
  · obtain ⟨y, h0, e⟩ := C.scB sc y' k' h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc y k' n h0 hne (e.2.2.2.1.symm.trans h2)
    exact ⟨z, (C.ntfn n z).2 hz, hs⟩
  · obtain ⟨y, h0, e⟩ := C.scB sc y' k' h3
    exact e.2.2.2.1.trans (h.ntfnSc p ⟨b, r, av _ a⟩ z sc y k' ((C.ntfn p z).1 h1) h2 h0)

theorem FinK''.carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) (h : FinK'' σ) : FinK'' σp :=
  ⟨⟨C.k h.k, h.blk.carry C⟩, h.links.carry C⟩

theorem KBb.capInsert (newCap : Cap) (src dest : CslotPtr) : KBb (capInsert newCap src dest : SMonad Unit Unit) := by
  unfold Fl4SpecA64.capInsert Fl4SpecA64.setUntypedCapAsFull Fl4SpecA64.updateCdt
  refine KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.bind (KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KB.toB (KB.getCap _)) fun _ => KBb.bind (KB.toB (KB.assert _)) fun _ =>
    KBb.bind (by split <;> first | exact KBb.setCap _ _ | exact KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KBb.setCap _ _) fun _ => KBb.bind (KB.toB (KB.gets _)) fun _ => KBb.bind (KB.toB (KB.pure _)) fun _ =>
    KBb.bind (KB.toB (KB.gets _)) fun _ => KBb.bind (KB.toB (KB.gets _)) fun _ =>
    KBb.bind (KBb.bind (KB.toB (KB.gets _)) fun _ => KB.toB (KB.setCdt _)) fun _ =>
    KBb.bind (KB.toB (KB.ofKH (KH.doExtendedOp _))) fun _ => KB.toB (KB.setOriginal _ _)

/-- `m` keeps every object but CNodes and TCBs, keeps the yield fields, and adds at most `new` to the SC / queue caps. -/
def CIns (new : Cap) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1,
  (∀ q ko, (∀ sz cn, ko ≠ KernelObject.cnode sz cn) → (∀ t, ko ≠ KernelObject.tcb t) →
    (x.2.kheap q = some ko ↔ σ.kheap q = some ko)) ∧ YK σ x.2 ∧ ∀ c, NamesQS c → Avail x.2 c → c = new ∨ Avail σ c

theorem CIns.bind {new : Cap} {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : CIns new m)
    (h2 : ∀ a, CIns new (f a)) : CIns new (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨o1, k1, c1⟩ := h1 σ y hy
  obtain ⟨o2, k2, c2⟩ := h2 y.1 y.2 x hx'
  exact ⟨fun q ko a b => (o2 q ko a b).trans (o1 q ko a b), k1.trans k2,
    fun c hn hav => (c2 c hn hav).elim Or.inl (c1 c hn)⟩

theorem CIns.ofKH {new : Cap} {α : Type} {m : SMonad Unit α} (h : KH m) : CIns new m := fun σ x hx =>
  have e := (h σ x hx).1
  ⟨fun q ko _ _ => by rw [e], YK.of_kheap e, fun c _ hav => Or.inr ((avail_kh e c).1 hav)⟩

theorem CIns.setCap {new c : Cap} (slot : CslotPtr) (hc : NamesQS c → c = new) :
    CIns new (Fl4SpecA64.setCap c slot : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨-, a⟩ := setCap_keep hx
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  have kinds : ((∃ sz cn, ko = .cnode sz cn) ∧ ∃ sz cn, ko' = .cnode sz cn) ∨
      ∃ t t', ko = .tcb t ∧ ko' = .tcb t' ∧ t'.tcbYieldTo = t.tcbYieldTo := by
    cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hup
    · exact Or.inl ⟨⟨_, _, rfl⟩, _, _, rfl⟩
    · obtain ⟨i, hi, -, rfl⟩ := hup
      exact Or.inr ⟨_, _, rfl, rfl, by interval_cases i <;> rfl⟩
  refine ⟨fun q o n1 n2 => ?_, ?_, fun c' hn hav => ?_⟩
  · rw [e]
    by_cases hq : q = p
    · subst hq
      rw [upd_eq, hk]
      rcases kinds with ⟨⟨sz, cn, rfl⟩, sz', cn', rfl⟩ | ⟨t, t', rfl, rfl, -⟩
      · exact ⟨fun h => absurd (Option.some.inj h).symm (n1 _ _), fun h => absurd (Option.some.inj h).symm (n1 _ _)⟩
      · exact ⟨fun h => absurd (Option.some.inj h).symm (n2 _), fun h => absurd (Option.some.inj h).symm (n2 _)⟩
    · rw [upd_ne hq]
  · rw [e]
    rcases kinds with ⟨⟨sz, cn, rfl⟩, sz', cn', rfl⟩ | ⟨t, t', rfl, rfl, ht⟩
    · exact YK.write hk (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)
    · exact YK.write hk (fun _ h => by cases h; exact ⟨t, rfl, ht⟩) (fun _ h => by cases h; exact ⟨t', rfl, ht⟩)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · exact (a c' hav).imp (fun h => by rw [h] at hn ⊢; exact hc hn) id

theorem capInsert_cins (new : Cap) (src dest : CslotPtr) : CIns new (capInsert new src dest : SMonad Unit Unit) := by
  unfold Fl4SpecA64.capInsert Fl4SpecA64.setUntypedCapAsFull Fl4SpecA64.updateCdt
  have ro : ∀ {α : Type} {m : SMonad Unit α}, KH m → CIns new m := fun h => CIns.ofKH h
  refine CIns.bind (ro fun σ x hx => by rw [(getCap_memC hx).2]; exact HeapSame.refl _) fun srcCap =>
    CIns.bind (ro (KH.pure _)) fun _ =>
    CIns.bind (ro fun σ x hx => by rw [(getCap_memC hx).2]; exact HeapSame.refl _) fun _ =>
    CIns.bind (ro fun σ x hx => by rw [hx.2]; exact HeapSame.refl _) fun _ =>
    CIns.bind ?_ fun _ => CIns.bind (CIns.setCap _ fun _ => rfl) fun _ => CIns.bind (ro (KH.gets _)) fun _ =>
    CIns.bind (ro (KH.pure _)) fun _ => CIns.bind (ro (KH.gets _)) fun _ => CIns.bind (ro (KH.gets _)) fun _ =>
    CIns.bind (CIns.bind (ro (KH.gets _)) fun _ => ro fun σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩) fun _ =>
    CIns.bind (ro (KH.doExtendedOp _)) fun _ => ro fun σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩
  split
  · rename_i h
    refine CIns.setCap _ fun hn => ?_
    rcases hn with hq | ⟨sc, n, e⟩
    · exact absurd hq (not_namesQ_maxFree h.1)
    · have := h.1
      cases srcCap <;> simp [isUntypedCap, maxFreeIndexUpdate, freeIndexUpdate] at this e
  · exact ro (KH.pure _)

theorem keyIn_sc {σ : State Unit} {sc : ObjRef} {n : Nat} {live : Cap} (hav : Avail σ live)
    (hs : fl4TcbSameObject (.schedContextCap sc n) live) : ∃ n', Avail σ (.schedContextCap sc n') := by
  unfold fl4TcbSameObject at hs
  simp only [fl4TcbFrame, sameObjectAs, sameRegionAs] at hs
  cases live <;> simp [isSchedContextCap, objRefOf, fl4TcbFrame] at hs
  rename_i p' n'
  obtain rfl := hs.1
  exact ⟨n', hav⟩

/-- **The install's `capInsert` keeps `FinK''`** (the new cap names what the live source cap names). -/
theorem FinK''.ofCapInsert {σ : State Unit} (h : FinK'' σ) {new live : Cap} {src dest : CslotPtr} (hav : Avail σ live)
    (hs : fl4TcbSameObject new live) (hfb : FrameBound new) {x : Unit × State Unit}
    (hx : x ∈ ((capInsert new src dest : SMonad Unit Unit) σ).1) : FinK'' x.2 := by
  refine ⟨⟨h.k.ofCapInsert (KeyIn.of_same hav hs hfb) hx, h.blk.of_BR (KBb.capInsert new src dest σ x hx)⟩, ?_⟩
  obtain ⟨o, yk, a⟩ := capInsert_cins new src dest σ x hx
  have nt : ∀ q z, x.2.kheap q = some (.notification z) ↔ σ.kheap q = some (.notification z) :=
    fun q z => o q _ (by simp) (by simp)
  have sch : ∀ q y k, x.2.kheap q = some (.schedContext y k) ↔ σ.kheap q = some (.schedContext y k) :=
    fun q y k => o q _ (by simp) (by simp)
  have L := h.links
  refine ⟨fun sc y k n h1 hne h2 => ?_, fun p ⟨b, r, av⟩ z sc y k h1 h2 h3 => ?_, fun sc n av => ?_, L.yl.keep yk⟩
  · obtain ⟨z, hz, e⟩ := L.scNtfn sc y k n ((sch _ _ _).1 h1) hne h2
    exact ⟨z, (nt _ _).2 hz, e⟩
  · have nm : NamedNtfn σ p := by
      rcases a _ (Or.inl (Or.inr (Or.inl ⟨p, b, r, rfl⟩))) av with e | h0
      · subst e; exact keyIn_ntfn hav hs
      · exact ⟨b, r, h0⟩
    exact L.ntfnSc p nm z sc y k ((nt _ _).1 h1) h2 ((sch _ _ _).1 h3)
  · rcases a _ (Or.inr ⟨sc, n, rfl⟩) av with e | h0
    · subst e
      obtain ⟨n', h'⟩ := keyIn_sc hav hs
      exact L.noIdleSc sc n' h'
    · exact L.noIdleSc sc n h0

end

end Fl4ProofsA64.P4
