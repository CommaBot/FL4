/-
P4 (DESIGN.md §9), x86: **`BndSym` clause 3 (SC → notification back-link) at every `JAtZ` state**, from P1's carried
`ScExtra0` (`scn`, `bs.sn`) through the state relation (`ScRelW.ntfn`, `NtfnRel1.sc`).  No new premise, P3 unchanged.
`JAtZ.scNtfnBack J`: an SC whose `scNtfn` is `n` has `n` a notification whose `ntfnSc` is that SC.
-/
import Fl4Proofs.P3.UnrefBnd

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

theorem JAtZ.scNtfnBack (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ c y k n, σ.kheap c = some (.schedContext y k) → y.scNtfn = some n →
      ∃ xn, σ.kheap n = some (.notification xn) ∧ xn.ntfnSc = some c := by
  intro c y k n hk hn
  obtain ⟨cu, hcC, rfl⟩ := J.obj.sc c y k hk
  have hc0 : cu ≠ 0#u64 := J.c0 cu hcC
  obtain ⟨⟨⟨hSch, -, -, -⟩, -⟩, -⟩ := id J.xtop.fin
  obtain ⟨Q, R, -, hS⟩ := hSch.lists
  obtain ⟨y', k', hk', hrel⟩ := hS.scs cu hcC
  rw [hk] at hk'
  cases hk'
  have e40 : scW cu 40#u64 = P1.scNtfnA cu := by unfold P1.scNtfnA scW layout.sc.NTFN; rfl
  have hn' := hrel.ntfn
  rw [hn, e40] at hn'
  have w0 : L.mem s (P1.scNtfnA cu) ≠ 0#u64 := by
    intro e
    simp [Notif.optRef, e] at hn'
  have hnb : (L.mem s (P1.scNtfnA cu)).bv = n := by
    have h1 : Notif.optRef (L.mem s (P1.scNtfnA cu)) = some n := hn'.symm
    unfold Notif.optRef at h1
    rw [if_neg w0] at h1
    exact Option.some.inj h1
  have hE := J.blk.2.2.1.2.2
  have hH : H cu = some (.sc _) := (J.jpl.choose_spec.choose_spec.sc cu _ _ hc0 hk).2
  have hsc : cu ∈ P1.Heap.scs H := ⟨_, hH⟩
  have hwN : L.mem s (P1.scNtfnA cu) ∈ P1.Heap.ntfns H := hE.scn cu hsc w0
  have hNZ : L.mem s (P1.scNtfnA cu) ∈ Z.N := J.hset.2.1 _ hwN
  obtain ⟨xn, hkn, hrelN⟩ := J.xtop.ipc.ntfn _ hNZ
  have sn : L.mem s (P1.ntfnScA (L.mem s (P1.scNtfnA cu))) = cu := hE.bs.sn cu hsc hc0 w0
  refine ⟨xn, by rw [← hnb]; exact hkn, ?_⟩
  rw [hrelN.sc]
  have e32 : ∀ m, Notif.nScA m = P1.ntfnScA m := fun m => by unfold Notif.nScA P1.ntfnScA layout.ntfn.SC; rfl
  have : L.mem s (Notif.nScA (L.mem s (P1.scNtfnA cu))) = cu := by rw [e32]; exact sn
  rw [this]
  simp [Notif.optRef, hc0]

/-- **`BndSym` clause 2**: a notification's bound TCB is bound to that notification. -/
theorem JAtZ.ntfnBoundBack (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ n xn t, σ.kheap n = some (.notification xn) → xn.ntfnBoundTcb = some t →
      ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some n := by
  intro n xn t hk hb
  obtain ⟨nu, hNu, rfl⟩ := J.obj.ntfn n xn hk
  have hE := J.blk.2.2.1.2.2
  obtain ⟨xn', hk', hrelN⟩ := J.xtop.ipc.ntfn nu hNu
  rw [hk] at hk'
  cases hk'
  have e : P1.ntfnBtA nu = Notif.nBoundA nu := by unfold P1.ntfnBtA Notif.nBoundA; rfl
  have hb' := hrelN.bound
  rw [hb, ← e] at hb'
  have w0 : L.mem s (P1.ntfnBtA nu) ≠ 0#u64 := by
    intro h0
    simp [Notif.optRef, h0] at hb'
  have hnb : (L.mem s (P1.ntfnBtA nu)).bv = t := by
    have h1 : Notif.optRef (L.mem s (P1.ntfnBtA nu)) = some t := hb'.symm
    unfold Notif.optRef at h1
    rw [if_neg w0] at h1
    exact Option.some.inj h1
  have hNH : nu ∈ P1.Heap.ntfns H := J.zH.2.2.2 nu hNu
  have hwT : L.mem s (P1.ntfnBtA nu) ∈ P1.Heap.tcbs H := (hE.ntb nu hNH).ne0 w0
  have hwZ : L.mem s (P1.ntfnBtA nu) ∈ Z.T := by rw [J.tcbs_eq.1]; exact hwT
  have nt : L.mem s (P1.boundA (L.mem s (P1.ntfnBtA nu))) = nu := hE.bs.nt nu hNH w0
  obtain ⟨x, hx, hrelT⟩ := J.xtop.ipc.tcb _ hwZ
  refine ⟨x, by rw [← hnb]; exact hx, ?_⟩
  have eT : Endp.tBoundA (L.mem s (P1.ntfnBtA nu)) = P1.boundA (L.mem s (P1.ntfnBtA nu)) := by
    unfold Endp.tBoundA P1.boundA; rfl
  rw [hrelT.bound, eT, nt]
  have : nu ≠ 0#u64 := fun e => by
    have h0 := J.kern.h0
    have h1 : H nu = some .ntfn := hNH
    rw [e, h0] at h1
    cases h1
  simp [Notif.optRef, this]

/-- **Reply stacks have no repeats** (`CallRel.stack`). -/
theorem JAtZ.replyNodup (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ sc y k, σ.kheap sc = some (.schedContext y k) → y.scReplies.Nodup := by
  intro c y k hk
  obtain ⟨cu, hcC, rfl⟩ := J.obj.sc c y k hk
  obtain ⟨⟨y', k', hk', e⟩, -, hnd, -⟩ := J.call.stack cu hcC
  rw [hk] at hk'
  cases hk'
  rw [e]
  exact hnd.map fun a b h => (UScalar.eq_equiv_bv_eq _ _).2 h

/-- **A reply is in the stack of at most one SC** (`CallRel.excl`). -/
theorem JAtZ.replyUniq (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ sc y k sc' y' k' r, σ.kheap sc = some (.schedContext y k) → σ.kheap sc' = some (.schedContext y' k') →
      r ∈ y.scReplies → r ∈ y'.scReplies → sc = sc' := by
  intro c y k c' y' k' r hk hk' hr hr'
  obtain ⟨cu, hcC, rfl⟩ := J.obj.sc c y k hk
  obtain ⟨cu', hcC', rfl⟩ := J.obj.sc c' y' k' hk'
  obtain ⟨⟨y1, k1, hk1, e1⟩, -, -, -⟩ := J.call.stack cu hcC
  obtain ⟨⟨y2, k2, hk2, e2⟩, -, -, -⟩ := J.call.stack cu' hcC'
  rw [hk] at hk1
  rw [hk'] at hk2
  cases hk1
  cases hk2
  rw [e1] at hr
  rw [e2] at hr'
  obtain ⟨ru, hru, rfl⟩ := List.mem_map.1 hr
  obtain ⟨ru', hru', e⟩ := List.mem_map.1 hr'
  have : ru' = ru := (UScalar.eq_equiv_bv_eq _ _).2 e
  subst this
  rw [J.call.excl cu hcC cu' hcC' ru' hru hru']

/-- **A reply's SC has it at the head of its stack** (`CallRel.reply`, `CallRel.stack`). -/
theorem JAtZ.replyScHead (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ r z p, σ.kheap r = some (.reply z) → z.replySc = some p →
      ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scReplies.head? = some r := by
  intro r z p hk hp
  obtain ⟨ru, hrR, rfl⟩ := J.obj.reply r z hk
  obtain ⟨x, hk', hx⟩ := J.call.reply ru hrR
  rw [hk] at hk'
  cases hk'
  obtain ⟨cu, hcC, rfl, hh⟩ := (hx p).1 hp
  obtain ⟨⟨y, k, hky, e⟩, -, -, -⟩ := J.call.stack cu hcC
  refine ⟨y, k, hky, ?_⟩
  rw [e]
  cases hl : Lst cu with
  | nil => rw [hl] at hh; simp at hh
  | cons a t => rw [hl] at hh; simp at hh; simp [hh]

end

end

end Fl4Proofs.P3
