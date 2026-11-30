/-
P3 (DESIGN.md §9), CSpace: **the loop's readiness `RdLO` at `WJL`**
(XTopJointWJLEmpty): `LiveOther` from `LiveJ` as XTopJointLive's
`JAtZ.readyLive` gives `ReadyLive` (a cap at `x` naming a container, or
being a thread cap, has another such cap elsewhere), in the same three cases
(`x`'s cap naming nothing, another cap of its key, a removable zombie), and
`rdTrivJLO`: `RdTrivHyp` at `WJL` with `RdLO` (XTopJointDelR's `rdTrivJ` and
`rdTrivJL` with `LiveJ` from `WJL` in place of `LiveJHyp`; a zombie's TCB
dead by `LiveJ.zdead`).

(mmuAD gen 42b59) **`JAtZB.rdTrivB`**: `rdTrivJLO`'s proof at `JAtZB` (for the
record); `JAtZ.cnode_tcbReady` / `zombie_tcbReady` (and XTopJointDelR's
`cnode_ready`, XTopJointZombie's `obj_ready` / `zombie_ready`, XTopJointLive's
`readyLive_zombie`) generalised in place to `JAtZB`, the `JAtZ` names
projections via `JAtZ.toB`.
-/
import Fl4Proofs.P3.XTopJointWJLEmpty
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}

/-- **`LiveOther` from `LiveJ`** (module docstring). -/
theorem LiveJ.liveOther {th : TypedHeap} {H : P1.Heap} {G : MdbGhost} {s : S} {σ : Fl4Spec.State Unit}
    (hL : LiveJ (L := L) th H G s σ) {x : U64}
    (hc1 : ∀ q i, IsSlotAt th q i → slotOf q i ≠ x → InUse (L.mem s) σ (slotOf q i) →
      RefsObj q (capV (L.mem s) x) → ∃ y ∈ G.chains.flatten, y ≠ x ∧ RefsObj q (capV (L.mem s) y))
    (hc2 : ∀ w, capV (L.mem s) x = .Thread w → ∃ y ∈ G.chains.flatten, y ≠ x ∧ capV (L.mem s) y = .Thread w) :
    LiveOther (L := L) th s σ G x := by
  refine ⟨fun q i hqi hne hu => ?_, fun k hk hki => ?_⟩
  · rcases hL.slots q i hqi hu with ⟨y', hy', hr⟩ | hb
    rotate_left
    · exact Or.inr hb
    refine Or.inl ?_
    by_cases e : y' = x
    · subst e; exact hc1 q i hqi hne hu hr
    · exact ⟨y', hy', e, hr⟩
  · obtain ⟨y', hy', hT⟩ := hL.dbg k hk hki
    by_cases e : y' = x
    · subst e; exact hc2 _ hT
    · exact ⟨y', hy', e, hT⟩

/-- `LiveOther` when `x`'s cap names no container and is no thread cap. -/
theorem LiveJ.liveOther_noRef {th : TypedHeap} {H : P1.Heap} {G : MdbGhost} {s : S} {σ : Fl4Spec.State Unit}
    (hL : LiveJ (L := L) th H G s σ) {x : U64} (hn : ∀ q, ¬ RefsObj q (capV (L.mem s) x)) :
    LiveOther (L := L) th s σ G x :=
  hL.liveOther (fun q _ _ _ _ h => absurd h (hn q)) (fun w h => absurd (by rw [h]; rfl) (hn w))

/-- `LiveOther` when another cap of the MDB has `x`'s cap's key. -/
theorem LiveJ.liveOther_key {th : TypedHeap} {H : P1.Heap} {G : MdbGhost} {s : S} {σ : Fl4Spec.State Unit}
    (hL : LiveJ (L := L) th H G s σ) {x y : U64} (hy : y ∈ G.chains.flatten) (hne : y ≠ x)
    (hk : okey (capV (L.mem s) y) = okey (capV (L.mem s) x)) (hkn : okey (capV (L.mem s) x) ≠ none) :
    LiveOther (L := L) th s σ G x := by
  refine hL.liveOther (fun q _ _ _ _ hr => ⟨y, hy, hne, ?_⟩) (fun w hw => ⟨y, hy, hne, ?_⟩)
  · generalize capV (L.mem s) x = c at hr hk hkn
    generalize capV (L.mem s) y = d at hk ⊢
    cases c <;> simp only [RefsObj] at hr <;> subst hr <;> cases d <;> simp_all [okey, RefsObj]
  · rw [hw] at hk
    generalize capV (L.mem s) y = d at hk ⊢
    cases d <;> simp_all [okey]

/-- `LiveOther` at a removable zombie: its object's slots unused but its own. -/
theorem LiveJ.liveOther_zombie {th : TypedHeap} {H : P1.Heap} {G : MdbGhost} {s : S} {σ : Fl4Spec.State Unit}
    (hP : Placed th) (hL : LiveJ (L := L) th H G s σ) {x : U64} (hx : IsSlot th x) {p zt n : U64}
    (hz : capV (L.mem s) x = .Zombie p zt n) (hrm : n.val = 0 ∨ (n.val = 1 ∧ p = x)) :
    LiveOther (L := L) th s σ G x := by
  refine hL.liveOther (fun q i hqi hne hu hr => ?_) (fun w h => by rw [hz] at h; cases h)
  rw [hz] at hr
  simp only [RefsObj] at hr
  subst hr
  exfalso
  have hlt : ¬ n.val ≤ i := fun h => hL.zslots x hx p zt n hz i hqi h hu
  rcases hrm with h0 | ⟨h1, hpx⟩
  · omega
  · have hi : i = 0 := by omega
    subst hi
    apply hne
    have hv := hqi.val hP
    apply UScalar.eq_of_val_eq
    rw [hv, ← hpx]; simp

variable (arI : machine.Arch A) {AR : A → Fl4Spec.Cr3 → Prop} {th : TypedHeap}

/-- **A CNode cap's range holds no TCB** (`TcbReady`; as XTopJointDelR's
`JAtZ.cnode_ready`: the only object of `H` in it is the CNode). -/
theorem JAtZB.cnode_tcbReady {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {G : MdbGhost} {x : U64} {q r gs g : U64}
    (hcv : capV (L.mem s) x = .CNode q r gs g) (hth : Z.th q = some (.cnode r.val)) :
    TcbReady (L := L) Z.th H G s x := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hHq : H q = some (.other (r.val + 5)) := hJ.cnode q r.val hth
  have e5 : 2 ^ (r.val + 5) = 32 * 2 ^ r.val := by rw [pow_add]; ring
  have hfit : q.val + 32 * 2 ^ r.val ≤ 2 ^ 64 := by
    have := J.kern.heap.fits q _ hHq; rw [← e5]; exact this
  have hlt : r.val + 5 < 64 := J.kern.heap.lt64 q _ hHq
  obtain ⟨r1, r2⟩ := range_cnodeR q r gs g hlt hfit
  exact TcbReady.of_obj (sz := 2 ^ (r.val + 5)) (fun h => by rw [hHq] at h; cases h)
    (fun q' hq' hne => J.kern.heap.disj q' _ q _ hq' hHq hne) Nat.one_le_two_pow
    (by rw [hcv]; exact r1) (by rw [hcv, r2, e5])

/-- `JAtZB.cnode_tcbReady` at `JAtZ` (via `JAtZ.toB`; gen 42b59). -/
theorem JAtZ.cnode_tcbReady {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {G : MdbGhost} {x : U64} {q r gs g : U64}
    (hcv : capV (L.mem s) x = .CNode q r gs g) (hth : Z.th q = some (.cnode r.val)) :
    TcbReady (L := L) Z.th H G s x :=
  JAtZB.cnode_tcbReady (arI := arI) (J := J.toB) (hcv := hcv) (hth := hth)

/-- **A zombie's range holds no live TCB** (`TcbReady`; as XTopJointZombie's
`JAtZ.zombie_ready`): a TCB zombie's range is its TCB, a TCB zombie's
(`ZTcb`); a CNode zombie's is its CNode. -/
theorem JAtZB.zombie_tcbReady {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {G : MdbGhost} {x : U64} (hx : IsSlot Z.th x) {p zt n : U64} (hcv : capV (L.mem s) x = .Zombie p zt n) :
    TcbReady (L := L) Z.th H G s x := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  rcases J.del.zwf x hx p zt n hcv with ⟨h65, hth, -⟩ | ⟨h65, hth, -⟩
  · have hz : zt = capability.ZOMBIE_TCB := UScalar.eq_of_val_eq (by rw [zombie_tcb_val]; exact h65)
    subst hz
    have hHp : H p = some .tcb := (hJ.tcb p).1 hth
    obtain ⟨r1, r2⟩ := range_thread p (J.kern.heap.fits p _ hHp)
    have al : CapAlike (.Zombie p capability.ZOMBIE_TCB n) (.Thread p) := capAlike_zombie_thread
    have e1 : baseF (capV (L.mem s) x) = p.val := by rw [hcv]; exact al.base.trans r1
    have e2 : topF (capV (L.mem s) x) = p.val + 2 ^ 12 - 1 := by rw [hcv]; exact al.top.trans r2
    intro _ _ lo hi hlh h1 h2
    refine Or.inr fun q hq hHq => ?_
    by_cases e : q = p
    · rw [e]; exact ⟨x, hx, capability.ZOMBIE_TCB, n, hcv, h65⟩
    · exfalso
      have hout : q.val + 2 ^ 12 ≤ p.val ∨ p.val + 2 ^ 12 ≤ q.val := J.kern.heap.disj q _ p _ hHq hHp e
      rw [e1] at h1
      rw [e2] at h2
      have h12 : (2 : Nat) ^ 12 = 4096 := by norm_num
      rcases hout with h | h <;> omega
  · have hne : zt ≠ capability.ZOMBIE_TCB := fun e => h65 (by rw [e, zombie_tcb_val])
    have hHp : H p = some (.other (zt.val + 5)) := hJ.cnode p zt.val hth
    have hlt : zt.val + 5 < 64 := J.kern.heap.lt64 p _ hHp
    obtain ⟨r1, r2⟩ := range_zombieCn p zt n hne hlt (J.kern.heap.fits p _ hHp)
    exact TcbReady.of_obj (sz := 2 ^ (zt.val + 5)) (fun h => by rw [hHp] at h; cases h)
      (fun q hq hne' => J.kern.heap.disj q _ p _ hq hHp hne') Nat.one_le_two_pow
      (by rw [hcv]; exact r1) (by rw [hcv]; exact r2)

/-- `JAtZB.zombie_tcbReady` at `JAtZ` (via `JAtZ.toB`; gen 42b59). -/
theorem JAtZ.zombie_tcbReady {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {G : MdbGhost} {x : U64} (hx : IsSlot Z.th x) {p zt n : U64} (hcv : capV (L.mem s) x = .Zombie p zt n) :
    TcbReady (L := L) Z.th H G s x :=
  JAtZB.zombie_tcbReady (arI := arI) (J := J.toB) (hx := hx) (hcv := hcv)

set_option maxHeartbeats 4000000 in
/-- **The readiness at `JAtZB` of a cap finalised without effect** (gen 42b59: `rdTrivJLO`'s proof at `JAtZB` with
`LiveJ`, for the record P3/VmDelHyps' `rdTrivVE`). -/
theorem JAtZB.rdTrivB [Fl4Proofs.P1.PlainStore st] {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {G : MdbGhost} {V : XVs}
    (J : JAtZB (L := L) arI AR (Z.mv G V) H Cs Ac Lst D s a σ) (hL : LiveJ (L := L) Z.th H G s σ)
    {sl : Fl4Spec.CslotPtr} {c : capability.Cap} (hDS : DState (L := L) Z.th s σ G) (hA : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hcn : c ≠ .Null) (hnk : ¬ FinObjKind c)
    (hCN : ∀ p r gs g, c = .CNode p r gs g → Fl4Spec.isFinalCap' (absCap c) σ → r.val = 0 ∧ p = cslotAddr sl)
    (hZ : ∀ p zt n, c = .Zombie p zt n → n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddr sl)) :
    RdLO (L := L) (A := A) Z.th H s a σ G (cslotAddr sl) := by
  have hcv := capV_of_capAt hc
  rcases cap_cases c hcn with ht | ⟨q, r, gs, g, rfl⟩ | ⟨p, zt, n, rfl⟩ | ho
  · have hn : ∀ q, ¬ RefsObj q (capV (L.mem s) (cslotAddr sl)) := fun q h => by
      rw [hcv] at h; cases c <;> simp [TrivFin] at ht <;> simp [RefsObj] at h
    refine ⟨⟨?_, J.readyLive_noRef hL hn⟩, hL.liveOther_noRef hn, ?_⟩
    · intro hp hu
      rw [hcv] at hp hu
      rw [physF_triv c ht hu] at hp
      cases hp
    · intro hp hu
      rw [hcv] at hp hu
      rw [physF_triv c ht hu] at hp
      cases hp
  · have hcvd : CapValid Z.th (.CNode q r gs g) := hDS.1.2.1.abs hA hc
    have hfin : ¬ Fl4Spec.isFinalCap' (absCap (.CNode q r gs g)) σ := fun hf =>
      (show Z.th q = some (.cnode r.val) ∧ r.val ≠ 0 from hcvd).2 (hCN q r gs g rfl hf).1
    obtain ⟨y, hy, hne, hky⟩ := other_keyN J.xtop.rel.1 hDS hA hcv (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)) rfl hfin
    refine ⟨⟨JAtZB.cnode_ready arI J hcv (show Z.th q = some (.cnode r.val) ∧ r.val ≠ 0 from hcvd).1,
      J.readyLive_key hL hy hne (by rw [hky, hcv]) (by rw [hcv]; simp [okey])⟩,
      hL.liveOther_key hy hne (by rw [hky, hcv]) (by rw [hcv]; simp [okey]),
      JAtZB.cnode_tcbReady arI J hcv (show Z.th q = some (.cnode r.val) ∧ r.val ≠ 0 from hcvd).1⟩
  · exact ⟨⟨J.zombie_ready hA.isSlot hcv (hL.zdead _ hA.isSlot p zt n hcv),
      J.readyLive_zombie hL hA.isSlot hcv (hZ p zt n rfl)⟩,
      hL.liveOther_zombie J.xtop.rel.1 hA.isSlot hcv (hZ p zt n rfl),
      JAtZB.zombie_tcbReady arI J hA.isSlot hcv⟩
  · exact absurd ho hnk


/-- **The readiness at `WJL` of a cap finalised without effect** (module
docstring; gen 42b59: `JAtZB.rdTrivB` via `JAtZ.toB`). -/
theorem rdTrivJLO [Fl4Proofs.P1.PlainStore st] (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (kb : U64) (hth : Z.th = th) :
    RdTrivHyp (L := L) (WJL (L := L) arI AR Z H Cs kb) (RdLO (L := L) (A := A) th H) th := by
  intro s a σ G sl c hDS hW hA hc hcn hnk hCN hZ
  subst hth
  obtain ⟨⟨V, Ac, Lst, D, J, -, -, -, -⟩, hL, -, -⟩ := hW
  exact J.toB.rdTrivB arI hL hDS hA hc hcn hnk hCN hZ
end

end

end Fl4Proofs.P3
