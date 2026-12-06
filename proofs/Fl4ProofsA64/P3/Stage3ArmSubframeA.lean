/-
P3 (AArch64, E0.5c): **the `DeriveSubframe` insertions across `JStage3A`** — `vspace::insert_subframes` (the `count`
`cdt::insert`s of 4 KiB frame caps derived from the Large frame cap in `ss`, into the consecutive slots of a CNode),
against the spec's `mapMx` of `cap_insert`s, keeps `JStage3A`, with **one** `of_capDerivA` application at the final state
(`of_capDerivCnA`: every written slot is a CNode slot).

* `JStage3A.subframesA`: the arm after its Restart. The pieces come from `insert_subframes_j5A` (J5 slot, `FrLamA`, the
  window slots' caps and the slots kept, `WritesIn`, the transitive spec side `SubQA`, `SInvXA`, the `DerivA` of each
  window cap from the source); `CapsFromA` is built directly from them. The final-state `SymL` / `SysL` / J7 are
  hypotheses (as in the other arms, Option A/X).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapDerivCnA
import Fl4ProofsA64.P3.FrSubframeJ5A
import Fl4ProofsA64.P3.Stage3DelInA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across `vspace::insert_subframes`** (module docstring). -/
theorem JStage3A.subframesA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {ss : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss)
    {dest : U64} {r : Nat} (hth : Z.th dest = some (.cnode r)) (hr : 1 ≤ r ∧ r ≤ 58)
    {fp rt asid va offset first count vm : U64} {mp e : Bool}
    (hfpC : CapRt.Canonical fp) (hfpAl : fp.val % 2 ^ 21 = 0) (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3)
    (hoff : offset.val + count.val * 4096 ≤ 2 ^ 21) (hfc : first.val + count.val ≤ 2 ^ r)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y) (hoff4 : offset.val % 4096 = 0)
    (hsrc : capAtA (L.mem s) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va)
    (hall : ∀ j < count.val,
      capAtA (L.mem s) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null)
    (symL : ∀ s2, vspace.insert_subframes st s (cslotAddrA ss) dest first (wa fp offset) count vm = ok s2 →
      SymL st H Z.Cs s2)
    (sysl : ∀ s2, vspace.insert_subframes st s (cslotAddrA ss) dest first (wa fp offset) count vm = ok s2 →
      SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2 G2, vspace.insert_subframes st s (cslotAddrA ss) dest first (wa fp offset) count vm = ok s2 →
      JAtZAX (L := L) AR { Z with G := G2 } s2 a σ2 m →
      J7A st (J7R2A st ar nA) { Z with G := G2 } H OS s2 σ2 m) :
    ∃ s2 σ2 G2, vspace.insert_subframes st s (cslotAddrA ss) dest first (wa fp offset) count vm = ok s2 ∧
      ((), σ2) ∈ (Fl4Spec.NonDet.mapMx (fun d : Nat × Fl4SpecA64.CslotPtr =>
          Fl4SpecA64.capInsert (Z := Unit) (.archObjectCap (.frameCap
            (specPtr fp + offset.bv + BitVec.ofNat 64 (d.1 * 4096)) (vmRightsOfA vm) .armSmallPage false none))
            ss d.2)
        ((List.range' 0 count.val).zip ((List.range' first.val count.val).map fun j =>
          (specPtr dest, Fl4SpecA64.natToCref r j))) σ).1 ∧
      Sched.BodyKeepA σ σ2 ∧
      JStage3A st AR { Z with G := G2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s2 a σ2 m := by
  have hsub := J.j5.2.1
  have hnul := J.j5.2.2
  have E1 := J.toJEntA
  have hT0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hLam0 : FrLamA st OS s := J.frBase.2.2
  have hdo : ¬ IrqNodeA (L.ksb s) dest := fun ⟨i, hi, e⟩ => by
    have h0 := J.j.1.place.irq i hi
    rw [← e, hth] at h0
    cases h0
    omega
  have mB := insert_subframes_j5A (s := s) (n := n) E1 hsub hAs hth hr hfpC hfpAl hvm hoff hfc hcO
    (σ0 := σ) (s0 := s) J.j hT0 rfl rfl hnul0 hsrc hall J.j5 hLam0 hoff4 J.sinv hdo
  obtain ⟨s2, hs2, σ2, G2, hm, hjx, hT2, j5, hLam2, hKeep, hWin, hWr, hQ, hSI, hDer⟩ := spec_existsA mB
  refine ⟨s2, σ2, G2, hs2, hm, ?_, ?_⟩
  · exact Sched.BodyKeepA.ofSlot hQ.hs hQ.ms
  -- the window slots
  have hAdj : ∀ j < count.val, AbsSlotA Z.th (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) :=
    fun j hj => ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
  have hzex : ∀ j < count.val, ∃ z : U64, z.val = j * 4096 := fun j hj =>
    ⟨⟨BitVec.ofNat 64 (j * 4096)⟩, by
      show (BitVec.ofNat 64 (j * 4096)).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hwinN : ∀ j < count.val, capA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) ≠ .Null :=
    fun j hj h => by
      obtain ⟨z, hz⟩ := hzex j hj
      rw [(hWin j hj z hz).1] at h; cases h
  have hwinS : ∀ j < count.val, capA st s (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null :=
    fun j hj => hall j hj
  have hnotW : ∀ y, (¬ ∃ sl : Fl4SpecA64.CslotPtr, y = cslotAddrA sl ∧ ∃ ps, sl.1 = specPtr ps ∧
      Z.th ps = some (.cnode sl.2.length)) → ∀ j < count.val,
      y ≠ cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) := fun y hy j hj e =>
    hy ⟨_, e, dest, rfl, by rw [natToCref_lengthA r _ (by omega)]; exact hth⟩
  have hsOS : cslotAddrA ss ∈ OS := hsub _ (hAs.isSlot J.j.1.place)
  have hcsS : capA st s (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va := by
    exact hsrc
  have hkeepC : ∀ y ∈ OS, (¬ ∃ sl : Fl4SpecA64.CslotPtr, y = cslotAddrA sl ∧ ∃ ps, sl.1 = specPtr ps ∧
      Z.th ps = some (.cnode sl.2.length)) → capA st s2 y = capA st s y := fun y hy hn =>
    (hKeep y hy (hnotW y hn)).1
  -- caps derived both ways
  have F : CapsFromA st OS s s2 := by
    refine ⟨fun u hu => ?_, fun v hv => ?_, fun u hu hfr => ?_⟩
    · by_cases hw : ∃ j < count.val, u = cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))
      · obtain ⟨j, hj, rfl⟩ := hw
        exact Or.inr ⟨_, hsOS, by rw [hcsS]; exact hDer j hj⟩
      · have hk := (hKeep u hu (fun j hj e => hw ⟨j, hj, e⟩)).1
        exact Or.inr ⟨u, hu, by rw [hk]; exact DerivA.refl _⟩
    · by_cases hw : ∃ j < count.val, v = cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))
      · obtain ⟨j, hj, rfl⟩ := hw
        exact Or.inl (hwinS j hj)
      · have hk := (hKeep v hv (fun j hj e => hw ⟨j, hj, e⟩)).1
        exact Or.inr ⟨v, hv, by rw [hk]; exact DerivA.refl _⟩
    · by_cases hw : ∃ j < count.val, u = cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))
      · obtain ⟨j, hj, rfl⟩ := hw
        obtain ⟨z, hz⟩ := hzex j hj
        exact Or.inl (hWin j hj z hz).2
      · obtain ⟨hk, hkr⟩ := hKeep u hu (fun j hj e => hw ⟨j, hj, e⟩)
        refine Or.inr ⟨u, hu, ?_, ?_, ?_, ?_⟩
        · rw [hk] at hfr; exact hfr
        · rw [hk]
        · rw [hk]
        · rw [hkr]
  have hcn : ∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ sl = some c ∨ ∃ r cs, σ.kheap sl.1 = some (.cnode r cs) := fun sl c h => by
    rcases hQ.cap sl c h with e | ⟨⟨j, hj, rfl⟩, -⟩
    · exact Or.inl e
    · obtain ⟨cs, hk1, -⟩ := J.j.1.st.cnode dest r hth
      exact Or.inr ⟨_, cs, hk1⟩
  have origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl := fun sl h =>
    (hQ.origD sl h).elim (J.origLive sl) fun ⟨j, hj, e⟩ => by rw [e]; exact hAdj j hj
  have nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := fun sl h => by
    by_cases hD : SubDmA dest r first.val count.val sl
    · obtain ⟨j, hj, rfl⟩ := hD
      exact absurd h (specCap_nnA hjx.1.st (hAdj j hj) (fun h' => hwinN j hj h'))
    · rcases hQ.cap sl _ h with h0 | ⟨hD', -⟩
      · have h1 := J.nullOrig sl h0
        cases hc : σ2.isOriginalCap sl
        · rfl
        · rcases hQ.origD sl hc with o | d
          · rw [h1] at o; cases o
          · exact absurd d hD
      · exact absurd hD' hD
  have hsc : ∀ sl c, specCapAtA σ2 sl = some c → (∃ sl0, specCapAtA σ sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => (hQ.cap sl c h).elim (fun e => Or.inl ⟨sl, e⟩) fun ⟨_, p, rr, hc⟩ =>
      Or.inr (by
        rw [hc]
        exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩)
  exact JStage3A.of_capDerivCnA J hWr F hQ.hs hQ.wf hQ.ms hkeepC hQ.cdt hQ.orig origLive nullOrig hsc hcn
    (symL s2 hs2) (sysl s2 hs2) hjx hSI j5 (j7 s2 σ2 G2 hs2 hjx)


/-- **A large RAM frame cap of an `OS` slot is 2 MiB aligned and canonical** (`FrAt.al` of the `J7` frame-object
record; the cap decoder's `EncWf`). -/
theorem JStage3A.largeFrAlCanA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {y : U64} (hy : y ∈ OS) {fp rt asid va : U64} {mp e : Bool}
    (hc : capAtA (L.mem s) y = .Frame fp .Large rt false mp e asid va) :
    fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hc' : capA st s y = .Frame fp .Large rt false mp e asid va := hc
  have hH : FrAt H fp 21#u64 := W.cc.fo y hy fp .Large rt mp e asid va hc' 21#u64 rfl
  have hal := hH.al J.sys.ent.heap
  have hw : CapRt.EncWf (capAtA (L.mem s) y) := CapRt.decodeF_encWf _ _
  rw [hc] at hw
  refine ⟨by simpa using hal, ?_⟩
  cases e <;> exact hw.1

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `DeriveSubframe` arm's body**: the caller's restart, then `subframesA` at the restarted
state; the 2 MiB alignment and canonicality of the source frame are derived (`FrAt.al`, `decodeF_encWf`). -/
theorem JStage3A.deriveSubframeA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {ss : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss)
    {dest : U64} {r : Nat} (hth : Z.th dest = some (.cnode r)) (hr : 1 ≤ r ∧ r ≤ 58)
    {fp rt asid va offset first count vm : U64} {mp e : Bool}
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3)
    (hoff : offset.val + count.val * 4096 ≤ 2 ^ 21) (hfc : first.val + count.val ≤ 2 ^ r)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y) (hoff4 : offset.val % 4096 = 0)
    (hsrc : capAtA (L.mem s) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va)
    (hall : ∀ j < count.val,
      capAtA (L.mem s) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null)
    (symL : ∀ s2, vspace.insert_subframes st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA ss) dest first
      (wa fp offset) count vm = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, vspace.insert_subframes st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA ss) dest first
      (wa fp offset) count vm = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2 G2, vspace.insert_subframes st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA ss) dest
      first (wa fp offset) count vm = ok s2 →
      JAtZAX (L := L) AR { Z with G := G2 } s2 a σ2 m →
      J7A st (J7R2A st ar nA) { Z with G := G2 } H OS s2 σ2 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s2 : S) (σ2 : Fl4SpecA64.State Unit) (G2 : MdbGhostA), σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.insert_subframes st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA ss) dest first
        (wa fp offset) count vm = ok s2 ∧
      ((), σ2) ∈ (Fl4Spec.NonDet.mapMx (fun d : Nat × Fl4SpecA64.CslotPtr =>
          Fl4SpecA64.capInsert (Z := Unit) (.archObjectCap (.frameCap
            (specPtr fp + offset.bv + BitVec.ofNat 64 (d.1 * 4096)) (vmRightsOfA vm) .armSmallPage false none))
            ss d.2)
        ((List.range' 0 count.val).zip ((List.range' first.val count.val).map fun j =>
          (specPtr dest, Fl4SpecA64.natToCref r j))) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := G2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  -- the source frame's alignment and canonicality
  have hsOS : cslotAddrA ss ∈ OS := RS.sub _ (hAs.isSlot J.j.1.place)
  have hfp := J.largeFrAlCanA hsOS hsrc
  obtain ⟨x, hk0, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hsrc1 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA ss) =
      .Frame fp .Large rt false mp e asid va := by
    have h' := hOS1 _ hsOS
    unfold capAtA; rw [h'.1, h'.2.1]; exact hsrc
  have hall1 : ∀ j < count.val, capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART))
      (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null := fun j hj => by
    have hAd : AbsSlotA Z.th (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) :=
      ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
    have h' := hOS1 _ (RS.sub _ (hAd.isSlot J.j.1.place))
    unfold capAtA; rw [h'.1, h'.2.1]
    exact hall j hj
  obtain ⟨s2, σ2, G2, hs2, hm, hbk, J3⟩ := JStage3A.subframesA (J := J1) hAs hth hr hfp.2 hfp.1 hvm hoff hfc hcO hoff4
    hsrc1 hall1 symL sysl j7
  exact ⟨x, s2, σ2, G2, hk0, heq, hset, hs2, hm, J3, hbk⟩

end

end

end Fl4ProofsA64.P3
