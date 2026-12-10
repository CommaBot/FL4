import Fl4ProofsA64.P1.S1aActUtS2Dec

/-!
P1 (aarch64, Wave 33 slot 4, kernel-table chain 1): **the facts the Retype chain needs, over the heap with the kernel tables added** (`KtH H Kt`).

`SysL`, `SymL`, `DelIn`, `HeapOK`, `OSOK` already have `addKt` lemmas (`S1aKTab`). This file adds the ones missing for a chain and for the premises of `untyped.decode.growChain`:
`SysPlace.addKt`, `S1aArmCol.addKt`, `S1aCapCol.addKt`, `DFB.addKt`, `CapOK.addKt` (and the underlying `CapTyped.addKt`, `SlotW.addKt`).

Premises: `KtOut` (the placement of the tables), and in `SysPlace.addKt` that each table lies in the kernel window. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Kt : Set U64} {s : S}

theorem CapTyped.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {c : capability.Cap}
    (h : CapTyped H H.replies H.ntfns c) : CapTyped (KtH H Kt) (KtH H Kt).replies (KtH H Kt).ntfns c := by
  have A := X.addOKP
  rw [A.replies_eq (by simp), A.ntfns_eq (by simp)]
  exact ⟨fun p b x y z w e => X.hg _ _ (h.1 p b x y z w e),
    fun p b x y e => ⟨(h.2.1 p b x y e).1, X.hg _ _ (h.2.1 p b x y e).2⟩, h.2.2⟩

theorem SlotW.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {x : U64} (h : W7.SlotW H.tcbs H.omega H.frame x) :
    W7.SlotW (KtH H Kt).tcbs (KtH H Kt).omega (KtH H Kt).frame x := by
  have A := X.addOKP
  rw [A.tcbs_eq (by simp), A.frame_eq_other]
  exact ⟨h.1, fun o h1 h2 => (h.2 o h1 h2).imp id fun g => ⟨A.omega_sub g.1, g.2⟩⟩

theorem CapOK.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {q : S} {c : capability.Cap}
    (h : CapOK st H.tcbs H.replies H.scs H.ntfns H q c) :
    CapOK st (KtH H Kt).tcbs (KtH H Kt).replies (KtH H Kt).scs (KtH H Kt).ntfns (KtH H Kt) q c := by
  have A := X.addOKP
  refine ⟨CapTyped.addKt X h.1, ?_⟩
  rw [A.tcbs_eq (by simp), A.scs_eq (by simp)]
  exact h.2

theorem SysPlace.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hwin : ∀ q ∈ Kt, layout.PPTR_BASE.val ≤ q.val ∧ q.val + 4096 ≤ layout.PPTR_TOP.val) :
    SysPlace st (KtH H Kt) Cs (KtH H Kt).frame (KtH H Kt).replies (KtH H Kt).ntfns OS s extra slot where
  heap := X.heapOK P.heap
  os := X.osok P.os
  win := by
    have A := X.addOKP
    refine ⟨fun t ht => P.win.tcb t (by rw [A.tcbs_eq (by simp)] at ht; exact ht), fun b hb => ?_⟩
    rcases A.omega_other hb with h | ⟨-, q, hq, h1, h2⟩
    · exact P.win.omega b h
    · have := hwin q hq
      have e : (2 : Nat) ^ 12 = 4096 := by norm_num
      omega
  ty := fun x hx => by
    have A := X.addOKP
    obtain ⟨hc, hl, hn⟩ := P.ty x hx
    refine ⟨fun c e => ?_, hl, hn⟩
    obtain ⟨⟨ht, hirq, hio, hcn, hz, hth⟩, hin⟩ := hc c e  -- audit:anon-ok `A5.I.DelCapOK` is a `def` of conjunctions
    refine ⟨⟨CapTyped.addKt X ht, hirq, hio, fun p r g b e' => ?_, fun p t n e' => ?_, fun p e' => ?_⟩, hin⟩  -- audit:anon-ok `A5.I.DelCapOK` is a `def` of conjunctions
    · exact ⟨SlotW.addKt X (hcn p r g b e').1, fun i hi => SlotW.addKt X ((hcn p r g b e').2 i hi)⟩
    · exact ⟨SlotW.addKt X (hz p t n e').1, fun i hi => SlotW.addKt X ((hz p t n e').2 i hi)⟩
    · rw [A.tcbs_eq (by simp)]; exact hth p e'
  core0 := P.core0
  ext := P.ext
  src := P.src
  slotw := by
    have A := X.addOKP
    rw [A.tcbs_eq (by simp), A.frame_eq_other]
    exact ⟨P.slotw.1, fun o h1 h2 => (P.slotw.2 o h1 h2).imp id fun g => ⟨A.omega_sub g.1, g.2⟩⟩
  wu := P.wu

theorem S1aArmCol.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {Uw : Set U64} (C : S1aArmCol st H Cs OS Vc Uw s) :
    S1aArmCol st (KtH H Kt) Cs OS Vc Uw s := by
  have A := X.addOKP
  refine
    { «case» := { slot := ?slot, ts := ?ts, po := ?po, pobj := ?pobj }
      kb := { ks := ?ks, ksIn := ?ksIn, slotKs := C.kb.slotKs, ksU := C.kb.ksU
              hT := fun i hi => A.omega_sub (C.kb.hT i hi) }
      nt := ?nt, pool := C.pool, vh := fun v hv => X.hg _ _ (C.vh v hv) }
  case slot =>
    intro x hx
    obtain ⟨h1, q, k, hq, rest⟩ := C.case.slot x hx
    exact ⟨h1, q, k, X.hg _ _ hq, rest⟩  -- audit:anon-ok `SlotPlaced` is a `def` (∧ / ∃)
  case ts => rw [A.tcbs_eq (by simp)]; exact C.case.ts
  case po =>
    intro i
    refine WP.spec_mono (C.case.po i) fun pool h hne asid => ?_
    have w := h hne asid
    exact { al := w.al, om := A.omega_sub w.om, sg := by rw [A.frame_eq_other]; exact w.sg, os := w.os, ks := w.ks }
  case pobj =>
    intro i
    exact WP.spec_mono (C.case.pobj i) fun pool h hne => X.hg _ _ (h hne)
  case ks =>
    intro p k hp hk
    rcases Heap.add_eq_some.1 hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
    · exact absurd rfl (hk 12)
    · exact C.kb.ks p k hp' hk
  case ksIn =>
    intro p z hp
    rcases Heap.add_eq_some.1 hp with ⟨hn, e⟩ | ⟨-, hp'⟩
    · cases e
      have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
      rw [e12]
      rcases X.ks p hn with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact C.kb.ksIn p z hp'
  case nt =>
    intro b hb p hp
    exact C.nt b hb p ((A.some_ne (by simp)).1 hp)

theorem S1aCapCol.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {Uw : Set U64} (C : S1aCapCol st H OS Uw s) :
    S1aCapCol st (KtH H Kt) OS Uw s :=
  ⟨C.uf, C.uo, fun y hy ptr size r x1 x2 x3 x4 hc bits hbt =>
    FrAt.mono X.hg (C.fo y hy ptr size r x1 x2 x3 x4 hc bits hbt)⟩

theorem DFB.addKt (X : KtOut st H Cs OS Vc Ub Kt s) {c : U64} {Ko : Set Nat} {Bw : U64 → Prop} {s0 q : S}
    (d : DFB st H Cs c Ko Bw s0 q) : DFB st (KtH H Kt) Cs c Ko Bw s0 q := by
  have A := X.addOKP
  refine ⟨?_, ?_⟩
  · rw [A.tcbs_eq (by simp), A.frame_eq_other, A.scBits_eq (by simp)]; exact d.w
  · rw [A.tcbs_eq (by simp), A.replies_eq (by simp), A.scs_eq (by simp), A.ntfns_eq (by simp)]; exact d.lv

end Fl4ProofsA64.P1.W7.R.ST
