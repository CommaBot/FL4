/-
The native PML4 assignment route in an ASID pool shared with EPT.
Its write carries the native tag, so guest-tagged entries and EPT paths
are preserved. The proof uses the selected first extra cap's source slot.
-/
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.FrontEndLabel

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched
open Fl4Proofs.P1
noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable (arI : machine.Arch A) {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- Assign the actual unmapped PML4 extra cap in a combined native and EPT pool.
This specializes the shared native VSpace correctness theorem, with no native
kernel-state restriction. -/
theorem JAtZB.nativePoolAssignX (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ)
    (ptr base : U64) {slot : U64} (hsl : IsSlot Z.th slot) (hcap : capAt (L.mem s) slot = ok (.AsidPool ptr base))
    (length : U64) (call : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hex : vspace.extra ex 0#usize = ok (some (cslotAddr (pc.bv, idx))))
    {ptr1 asid0 : U64} (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Pml4 ptr1 false asid0))
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) :
    let dec := (Fl4Spec.archDecodeInvocation (Z := Unit) fl4_abi.label.X86ASIDPoolAssign.bv args ci sl
      (.asidPoolCap ptr.bv base.bv) ((.archObjectCap (.pml4Cap ptr1.bv none), (pc.bv, idx)) :: rest)).run σ
    vspace.decode st arI s a fl4_abi.label.X86ASIDPoolAssign length slot (.AsidPool ptr base) call buf ex ⦃ res =>
      (∃ e e', res.1 = .Err e ∧ VsErrRel e e' ∧ dec = ({(.error e', σ)}, False) ∧ res.2.1 = s ∧ res.2.2 = a) ∨
      (res.1 = .Ok () ∧ ¬ dec.2 ∧
        ∃ asid σ', (.ok (.invokeASIDPool (.assign asid ptr.bv (pc.bv, idx))), σ) ∈ dec.1 ∧
          AssignSpec σ asid ptr.bv (pc.bv, idx) σ' ∧
          XTopAt (L := L) AR Z res.2.1 res.2.2 σ' ∧
          P1.WritesIn st s res.2.1 (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s) ∧
          SlotFoot Z.th (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)) ∧ KFoot σ σ' ∧
          VsLike (capV (L.mem res.2.1) (cslotAddr (pc.bv, idx))) (.Pml4 ptr1 false asid0) ∧
          AssignF (L.mem res.2.1) (cslotAddr (pc.bv, idx)) (.Pml4 ptr1 false asid0) σ σ') ⦄ := by
  dsimp only
  have hX := J.xtop
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := hX.fin
  obtain ⟨-, hCR, hFI, hDR, hMO, hIA, -⟩ := hX.rel
  obtain ⟨hcur, xct, hkt, hrun⟩ := J.curRunnable hni (P1.cur_thread_ok (L := L) s)
  have htcb : Z.th (L.curW s) = some .tcb := (hX.curTcb hcur).1
  obtain ⟨hSt, hSV, -, -, -⟩ := id hCR
  have hw := J.vsc slot hsl
  rw [capV_of_capAt hcap] at hw
  simp only [VCapW, VCapOK] at hw
  have hcan : Canonical ptr1 := by
    have h := hcx
    rw [capAt_words] at h
    exact decode_encWf h
  have hxs : IsSlot Z.th (cslotAddr (pc.bv, idx)) :=
    AbsSlot.isSlot (th := Z.th) (sl := (pc.bv, idx)) ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hw1 := J.vsc _ hxs
  rw [capV_of_capAt hcx] at hw1
  have hL4 : ptr1 ∈ Z.L4 := hw1.1 rfl
  have hkt' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have hst1 : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), stsAct (updK σ (L.curW s).bv (.tcb { xct with tcbState := .restart })) (L.curW s).bv)}, False) := by
    rw [hcur]; exact Notif.setThreadState_eq .restart hkt
  have hH := VsInvHyps.ptTop (L1 := Z.L1) (L2 := Z.L2) (L3 := Z.L3) (L4 := Z.L4) (A := A) (N := Z.N) (T := Z.T)
    (C := Z.C) (E := Z.E) (R := Z.R) (B := Z.B) (c := Z.c) (AR := AR)
    (Vs.VsInvHyps.foot (s0 := s) (W := VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h.toW) hS.2.pl
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (vsInvHyps_top curT_top))
  refine WP.spec_mono (assign_rel (ar := arI) hH s a σ hS.2.pl hS.2.vs hS.2.sd hSt hSV hR
    ⟨⟨hS, P1.WritesIn.refl _ _⟩, hPt⟩ hkt' hrun ptr base hw.2.1 hw.2.2
    ((pool_label fl4_abi.label.X86ASIDPoolAssign).1 rfl) args ci sl rest length slot call buf
    ex hpc hidx hex hcx hcan hw1.2.1
    (fun ct' h => by rw [show ct' = L.curW s from P1.eq_of_bv (h.trans hcur)]; exact htcb) J.kern.act hS.2.vo) ?_
  rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ |
    ⟨h1, hnf, asid, σ', hmem, hAS, hSt', hSV', hR', hSRq, hF, hL, hK, hAW, hAF⟩)
  · exact Or.inl ⟨e, e', h1, he, hdec, h2, h2a⟩
  refine Or.inr ⟨h1, hnf, asid, σ', hmem, hAS, ?_, hSRq.1.2, hF, hK, hL, hAF⟩
  obtain ⟨hCR', hFI', hMO'⟩ := crelM_after hCR hFI hMO hcx hSt' hSV' hF hL hK rfl
  have hks' : L.ksb res.2.1 = L.ksb s := hSRq.1.2.1
  have hPI' : PoolsIn Z.P Z.L4 (L.mem res.2.1) := by
    intro p hp lo hlo hne
    by_cases e : L.mem res.2.1 (peA p lo) = L.mem s (peA p lo)
    · rw [e] at hne ⊢
      exact hPI p hp lo hlo hne
    · rw [hAW _ (Or.inr ⟨p, hp, lo, hlo, rfl⟩) e]
      exact fun _ => hL4
  have hFin : FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR (L.ksb s) σ res.2.1 res.2.2 σ' :=
    ⟨⟨hSRq.1.1, hR', hSRq.2, hPI', CurOK.of_inv hCur hK hCR'.2.2.1 hMO'.2.2⟩,
      ⟨Z.G, hCR', hFI', by rw [hks']; exact hMO'⟩, hks', KFoot.szKeep hK⟩
  obtain ⟨-, hdw⟩ := dom_of_foot hS (Or.inr hSRq.1.2)
  have hF1 := vsSFr_of_post hst1 (Or.inr ⟨_, _, _, hAS⟩)
  have hd1 := setThreadState_dom hkt' hst1
  have hD' : DomRel (L.mem res.2.1) (L.ksb res.2.1) σ' := by
    rw [hks']
    exact hDR.frame hdw (hF1.dl.trans hd1.1) (hF1.dsi.trans hd1.2)
  have hXR := FinXT.toXR Z.G hX.esa hIA.dom hFin hD'
  obtain ⟨hFin2, ⟨G0, hPl2, -, -, hD2, -, hIA2, hSA2⟩, hE⟩ := hXR
  obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFin2
  exact ⟨hFin2, ⟨hPl2, hCR', hFI', hD2, by rw [hks']; exact hMO', hIA2, hSA2⟩, IpcRel.of hNt hEp (sched_sc hSch), hE⟩


private theorem nativeAssignAfterRestart {m : U64 → U64} {x : U64} {c : capability.Cap}
    {σ1 σ' : Fl4Spec.State Unit} {ct : Fl4Spec.ObjRef} {y y1 : Fl4Spec.Tcb}
    (hA : AssignF m x c σ σ') (hk : ∀ o, o ≠ ct → σ1.kheap o = σ.kheap o)
    (hct : σ.kheap ct = some (.tcb y)) (hct1 : σ1.kheap ct = some (.tcb y1))
    (har : σ1.archState = σ.archState) : AssignF m x c σ1 σ' := by
  obtain ⟨ptr, a0, asid, pool, hi, lo, f, hcv, hcv', hhi, htab, hlo, hval, hnz, hkp, hkp', hAK, htab'⟩ := hA
  have hpc : pool.bv ≠ ct := fun e => by rw [e, hct] at hkp; cases hkp
  refine ⟨ptr, a0, asid, pool, hi, lo, f, hcv, hcv', hhi, by rw [har]; exact htab,
    hlo, hval, hnz, by rw [hk _ hpc]; exact hkp, hkp', ?_, by rw [har]; exact htab'⟩
  rintro q ⟨ao, hq⟩ hne
  have hqc : q.bv ≠ ct := fun e => by rw [e, hct1] at hq; cases hq
  rw [hk _ hqc] at hq ⊢
  exact hAK q ⟨ao, hq⟩ hne

private theorem nativeAssignSize {m : U64 → U64} {x : U64} {c : capability.Cap}
    {σ' : Fl4Spec.State Unit} (hA : AssignF m x c σ σ') (hK : KFoot σ σ')
    (o : Fl4Spec.ObjRef) (ko' : Fl4Spec.KernelObject) (h' : σ'.kheap o = some ko') :
    ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko := by
  obtain ⟨_, _, _, pool, _, _, _, -, -, -, -, -, -, -, hkp, hkp', hAK, -⟩ := hA
  by_cases e : σ'.kheap o = σ.kheap o
  · exact ⟨ko', by rw [← e]; exact h', rfl⟩
  rcases hK.2.2.1 o e with ⟨a0, a1, h0, h1⟩ | ⟨r, cs, cs', h0, -, h1⟩ | ⟨t, t', h0, h1⟩
  · by_cases hop : o = pool.bv
    · subst hop
      rw [hkp'] at h'; cases h'
      exact ⟨_, hkp, rfl⟩
    · exact absurd (hAK ⟨o⟩ ⟨a0, h0⟩ (fun h => hop (by rw [← h]))) e
  · rw [h1] at h'; cases h'; exact ⟨_, h0, rfl⟩
  · rw [h1] at h'; cases h'; exact ⟨_, h0, rfl⟩

private theorem nativeAssignCap {m : U64 → U64} {x ptr asid0 : U64}
    {σ' : Fl4Spec.State Unit} (hA : AssignF m x (.Pml4 ptr false asid0) σ σ') :
    ∃ asid, capV m x = .Pml4 ptr true asid := by
  obtain ⟨q, a, asid, _, _, _, _, hc, hc', -⟩ := hA
  cases hc
  exact ⟨asid, hc'⟩

private theorem nativeAssignPoolAt {m : U64 → U64} {x ptr asid0 : U64}
    {σ' : Fl4Spec.State Unit} (hA : AssignF m x (.Pml4 ptr false asid0) σ σ')
    (hK : KFoot σ σ') (hTag : ptr.bv &&& 1 = 0)
    {hi : Fl4Spec.AsidHighIndex} {lo : Fl4Spec.AsidLowIndex} {e : Fl4Spec.ObjRef}
    (hp : PoolAt σ' hi lo e) (he : e &&& 1 = 1) : PoolAt σ hi lo e := by
  obtain ⟨q, a, _, pool, _, lo0, f, hc, -, -, -, -, -, -, hk, hk', hAK, htab⟩ := hA
  cases hc
  obtain ⟨p, g, ht, hkg, hge⟩ := hp
  rw [htab] at ht
  by_cases hpp : p = pool.bv
  · subst p
    rw [hk'] at hkg
    injection hkg with hkg
    injection hkg with hkg
    injection hkg with hkg
    subst g
    by_cases hl : lo = Fl4Spec.ucast 9 lo0.bv
    · subst lo
      rw [Function.update_self] at hge
      injection hge with hh
      rw [← hh, hTag] at he
      cases he
    · rw [Function.update_of_ne hl] at hge
      exact ⟨pool.bv, f, ht, hk, hge⟩
  · exact ⟨p, g, ht, archKept_of hAK hK hpp hkg, hge⟩

/-- Frame the EPT state across a native ASID-pool write. Only the set of
guest-tagged entries matters to the guest walk and unmapped EPT bounds. -/
private theorem EptCore.frameNativePool {th : TypedHeap}
    (C : EptCore (L := L) X XL th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {W : U64 → Prop} {x ptr asid0 : U64}
    (hw : P1.WritesIn st s s' W)
    (hW : ∀ b, W b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hcap : ∀ y, IsSlot th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y)
    (hcx : capV (L.mem s) x = .Pml4 ptr false asid0)
    (hA : AssignF (L.mem s') x (.Pml4 ptr false asid0) σ σ') (hK : KFoot σ σ')
    (hTag : ptr.bv &&& 1 = 0) (h5 : EptSlotStep th th (L.mem s) (L.mem s')) :
    EptCore (L := L) X XL th s' σ' := by
  obtain ⟨asid, hcx'⟩ := nativeAssignCap hA
  obtain ⟨_, _, _, pool, _, _, _, -, -, -, -, -, -, -, hkp, hkp', hAK, htab⟩ := id hA
  have hxk : ∀ t ∈ X, σ'.kheap t.bv = σ.kheap t.bv := by
    intro t ht
    obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    have hne : t ≠ pool := fun e => by subst e; rw [hk] at hkp; cases hkp
    exact hAK t ⟨_, hk⟩ hne
  have hkBack : ∀ o l es, σ'.kheap o = some (.archObj (.ept l es)) →
      σ.kheap o = some (.archObj (.ept l es)) := by
    intro o l es ho
    exact archKept_of hAK hK (fun e => by subst o; rw [hkp'] at ho; cases ho) ho
  have hpool : ∀ hi lo e, PoolAt σ' hi lo e → e &&& 1 = 1 → PoolAt σ hi lo e :=
    fun _ _ _ => nativeAssignPoolAt hA hK hTag
  have hge : ∀ e, GuestEntry σ' e → e &&& 1 = 1 → GuestEntry σ e := by
    rintro e ⟨hi, p, f, lo, ht, hk, he⟩ htag
    exact (hpool hi lo e ⟨p, f, ht, hk, he⟩ htag).guest
  have hcb : ∀ y p l (mm : Bool) a v, IsSlot th y → capV (L.mem s') y = .Ept p l mm a v →
      capV (L.mem s) y = .Ept p l mm a v := by
    intro y p l mm a v hy hc
    by_cases h : y = x
    · subst y; rw [hcx'] at hc; cases hc
    · rwa [← hcap y hy h]
  have hck : ∀ y p l (mm : Bool) a v, IsSlot th y → capV (L.mem s) y = .Ept p l mm a v →
      capV (L.mem s') y = .Ept p l mm a v := by
    intro y p l mm a v hy hc
    by_cases h : y = x
    · subst y; rw [hcx] at hc; cases hc
    · rwa [hcap y hy h]
  have hmem : ∀ t ∈ X, ∀ i : BitVec 9, L.mem s' (eptA t i) = L.mem s (eptA t i) := by
    intro t ht i
    have hp := C.rel.place t ht
    have ha := hp.1
    have e := eptA_val hp.2 i
    have hi := i.isLt
    exact hw.mem_eq (b := eptA t i) (by unfold P1.Aligned; rw [e]; omega)
      (fun hb => by rcases hW _ hb t ht with h | h <;> omega)
  have hX' : JExtEpt (L := L) X th s' :=
    ⟨fun y hy => by
        by_cases h : y = x
        · rw [h, hcx']; trivial
        · rw [hcap y hy h]; exact C.exte.cap y hy,
      ⟨fun y hy p l a v hc => C.exte.vtop.1 y hy p l a v (hcb y p l true a v hy hc),
        fun y hy p sz r d a v hc => by
          by_cases h : y = x
          · subst y; rw [hcx'] at hc; cases hc
          · exact C.exte.vtop.2 y hy p sz r d a v (by rw [← hcap y hy h]; exact hc)⟩,
      fun y hy p l a v hc => C.exte.anz y hy p l a v (hcb y p l true a v hy hc)⟩
  refine
    { rel := ⟨fun t ht => ?_, fun r l es hk => C.rel.spec r l es (hkBack r l es hk), C.rel.place⟩
      capL := fun y hy p l a v mm hc => C.capL y hy p l a v mm (hcb y p l mm a v hy hc)
      exte := hX'
      tag := fun e he ht => C.tag e (hge e he ht) ht
      ks := fun t ht => by rw [hw.1]; exact C.ks t ht
      sep := fun t ht o ko ho hne => ?_
      ue := ?_
      eslot := C.eslot.step h5
      walk := C.walkZ (Z0 := ∅) (fun t ht _ => hxk t ht) (fun _ h => h.elim)
        (fun r l es hk => Or.inr ⟨l, es, hkBack r l es hk⟩) (fun e he ht => Or.inl (hge e he ht))
      named := C.named.frameA htab hpool hkBack
        (fun y p l a v hy hc _ => ⟨y, hy, hck y p l true a v hy hc⟩)
        (fun y p l mm a v hy hc => ⟨y, hy, hcb y p l mm a v hy hc⟩)
        (fun _ _ _ _ _ _ y p l a v hy _ hl hc => ⟨y, l, a, v, hy, hl, hck y p l true a v hy hc⟩)
      tbl := C.tbl }
  · obtain ⟨es, hk, hf⟩ := C.rel.obj t ht
    exact ⟨es, (hxk t ht).trans hk, fun i hi => by rw [hmem t ht i]; exact hf i hi⟩
  · obtain ⟨old, hk, hb⟩ := nativeAssignSize hA hK o ko ho
    unfold EptApart
    rw [hb]
    exact C.sep t ht o old hk hne
  · intro y hy p l a v hc
    have hc0 := hcb y p l false a v hy hc
    have hp := C.exte.cap y hy
    rw [hc0] at hp
    obtain ⟨hm, hk, huniq, hroot⟩ := C.ue y hy p l a v hc0
    exact ⟨fun i => by rw [hmem p hp i]; exact hm i, (hxk p hp).trans hk,
      fun y' hy' hne l' mm a' v' hc' => huniq y' hy' hne l' mm a' v' (hcb y' p l' mm a' v' hy' hc'),
      fun e he ht => hroot e (hge e he ht) ht⟩


set_option maxHeartbeats 8000000 in
/-- The matched PML4 assignment leaves the VM relation after its single
restart and native pool update. The pool's native tag follows from PML4
placement. There is no condition on other EPT or VCPU objects. -/
theorem VmEptState.nativePoolAssign (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ)
    (ptr base : U64) {slot : U64} (hsl : IsSlot Z.th slot) (hcap : capAt (L.mem s) slot = ok (.AsidPool ptr base))
    (length : U64) (call : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hex : vspace.extra ex 0#usize = ok (some (cslotAddr (pc.bv, idx))))
    {ptr1 asid0 : U64} (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Pml4 ptr1 false asid0))
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) :
    let dec := (Fl4Spec.archDecodeInvocation (Z := Unit) fl4_abi.label.X86ASIDPoolAssign.bv args ci sl
      (.asidPoolCap ptr.bv base.bv) ((.archObjectCap (.pml4Cap ptr1.bv none), (pc.bv, idx)) :: rest)).run σ
    vspace.decode st arI s a fl4_abi.label.X86ASIDPoolAssign length slot (.AsidPool ptr base) call buf ex ⦃ res =>
      (∃ e e', res.1 = .Err e ∧ VsErrRel e e' ∧ dec = ({(.error e', σ)}, False) ∧ res.2.1 = s ∧ res.2.2 = a) ∨
      (res.1 = .Ok () ∧ ¬ dec.2 ∧
        ∃ asid σ', (.ok (.invokeASIDPool (.assign asid ptr.bv (pc.bv, idx))), σ) ∈ dec.1 ∧
          AssignSpec σ asid ptr.bv (pc.bv, idx) σ' ∧
          ∃ Lst' : U64 → List U64, VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D res.2.1 res.2.2 σ') ⦄ := by
  dsimp only
  have B := J.1.1
  refine WP.spec_mono (JAtZB.nativePoolAssignX arI B hni ptr base hsl hcap length call buf ex
    hpc hidx hex hcx args ci sl rest) ?_
  rintro ⟨res1, s', a'⟩ (⟨e, e', h1, he, hdec, h2, h2a⟩ |
    ⟨h1, hnf, asid, σ', hmem, hAS, hX', hW0, hSF, hK, hLike, hAF⟩)
  · exact Or.inl ⟨e, e', h1, he, hdec, h2, h2a⟩
  refine Or.inr ⟨h1, hnf, asid, σ', hmem, hAS, ?_⟩
  simp only at hX' hW0 hSF hAF hLike ⊢
  set x := cslotAddr (pc.bv, idx) with hxdef
  -- 1. the restart
  obtain ⟨s1, σ1, Lst1, hs1, hst1, J1⟩ := VmEptState.restart (arI := arI) J hni
  have B1 := J1.1.1
  have Cv1 := J1.1.2
  have C1 := J1.2
  have hct := P1.cur_thread_ok (L := L) s
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have htcb : Z.th (L.curW s) = some .tcb := (B.xtop.curTcb hcur).1
  have e1 : σ1 = stsAct (updK σ (L.curW s).bv (.tcb { xct with tcbState := .restart })) (L.curW s).bv := by
    have hst := hst1
    rw [hcur, Notif.setThreadState_eq .restart hkt] at hst
    have := congrArg (fun q => ((), σ1) ∈ q.1) hst
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at this
    exact of_eq_true this
  have hk1 : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := by
    intro o ho; rw [e1, stsAct_kheap]; simp [updK, ho]
  have hct1 : σ1.kheap (L.curW s).bv = some (.tcb { xct with tcbState := .restart }) := by
    rw [e1, stsAct_kheap]; simp [updK]
  have har1 : σ1.archState = σ.archState := by rw [e1]; unfold stsAct; split <;> rfl
  have F : VsSFr σ1 σ' := vsSFr_of_post hst1 (Or.inr ⟨_, _, _, hAS⟩)
  have hAF1 : AssignF (L.mem s') x (.Pml4 ptr1 false asid0) σ1 σ' :=
    nativeAssignAfterRestart hAF hk1 hkt hct1 har1
  have hK1 : KFoot σ1 σ' := KFoot.ofTcb hK hk1 hkt hct1 F.cdt F.orig F.ct
  -- 2. FL4's writes after the restart (`JAtZ.vsPostJ`'s pins)
  have hP := B.xtop.rel.1
  have hact := B.kern.act
  have hF2 : Frame2 (L := L) s s1 (P1.stA (L.curW s)) (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have h := set_thread_state_frame (L := L) s (L.curW s) sched.TS_RESTART (stA_al hP htcb) hact.1
    rw [hs1, WP.spec_ok] at h; exact h
  have hSS1 : SlotsSame Z.th (L.mem s) (L.mem s1) := by
    have h := set_thread_state_slots (L := L) Z.th hP s (L.curW s) sched.TS_RESTART htcb hact
    rw [hs1, WP.spec_ok] at h; exact h
  have hkc1 : L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s := by
    have h := set_thread_state_cases (L := L) s (L.curW s) sched.TS_RESTART
    rw [hs1, WP.spec_ok] at h
    rcases h with rfl | rfl <;> simp
  have hks' : L.ksb s' = L.ksb s := hW0.1
  have pinS : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s1 (P1.stA t) := by
    intro t ht
    have htT := B.thT t ht
    obtain ⟨y1, hy1, hR1⟩ := B1.xtop.ipc.tcb t htT
    obtain ⟨y, hky, hRy⟩ := hX'.ipc.tcb t htT
    obtain ⟨y', hy', hc⟩ := F.tcbF hy1
    rw [hky] at hy'; cases hy'
    have h1 : (L.mem s' (tStA t)).val = (L.mem s1 (tStA t)).val := by rw [hRy.st, hR1.st, hc.st]
    rw [stA_tStA]; exact UScalar.eq_of_val_eq h1
  have pinA : L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) =
      L.mem s1 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have a1 := B1.xtop.fin.1.1.1.act
    have a2 := hX'.fin.1.1.1.act
    rw [F.act] at a2
    have e := Sched.ActRel.det a2 a1
    obtain ⟨Q, R, hc, -⟩ := B.xtop.fin.1.1.1.lists
    unfold nodeW at e
    rw [P1.nodeAt_of_ksb hks', P1.nodeAt_of_ksb hkc1.1, ← hc.cur] at e
    exact e
  have hSlot : ∀ y, IsSlot Z.th y → L.mem s' (wordOf y 16#u64) = L.mem s1 (wordOf y 16#u64) ∧
      L.mem s' (wordOf y 24#u64) = L.mem s1 (wordOf y 24#u64) ∧
      (y ≠ x → L.mem s' y = L.mem s1 y ∧ L.mem s' (wordOf y 8#u64) = L.mem s1 (wordOf y 8#u64)) := by
    intro y hy
    obtain ⟨a0, a8, a16, a24⟩ := hSS1 y hy
    obtain ⟨b16, b24, bx⟩ := hSF y hy
    exact ⟨by rw [b16, a16], by rw [b24, a24], fun hne => ⟨by rw [(bx hne).1, a0], by rw [(bx hne).2, a8]⟩⟩
  have hW : P1.WritesIn st s1 s' (VsXW Z (L.ksb s1) x) := by
    refine ⟨hks'.trans hkc1.1.symm, hW0.2.1.trans hkc1.2.symm, fun b hb hn => ?_⟩
    have hslw : ∀ y, IsSlot Z.th y → ∀ k : U64, Off k → b = wordOf y k → L.mem s' b = L.mem s1 b := by
      intro y hy k hk e
      subst e
      obtain ⟨h16, h24, hne⟩ := hSlot y hy
      rcases hk with rfl | rfl | rfl | rfl
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inl (by rw [wordOf_zero, ex])))).elim
        · rw [wordOf_zero]; exact (hne ex).1
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inr (by rw [ex])))).elim
        · exact (hne ex).2
      · exact h16
      · exact h24
    by_cases hb0 : VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b
    · rcases hb0 with ⟨y, hy, e | e⟩ | ⟨y, k, hy, hk, e⟩ | hpt | hvw | ⟨t, ht, e⟩ | e
      · exact hslw y hy 0#u64 (Or.inl rfl) (by rw [wordOf_zero]; exact e)
      · exact hslw y hy 8#u64 (Or.inr (Or.inl rfl)) e
      · exact hslw y hy k hk e
      · exact (hn (Or.inl (Or.inl hpt))).elim
      · exact (hn (Or.inl (Or.inr (by rw [hkc1.1]; exact hvw)))).elim
      · subst e; exact pinS t ht
      · subst e; exact pinA
    · have e0 : L.mem s' b = L.mem s b := hW0.2.2 b hb hb0
      have e1 : L.mem s1 b = L.mem s b := hF2 b hb (fun e => hb0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨L.curW s, htcb, UScalar.eq_of_val_eq e⟩)))))) (fun e => hb0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (UScalar.eq_of_val_eq e)))))))
      rw [e0, e1]
  have hcv0 : capV (L.mem s) x = .Pml4 ptr1 false asid0 := capV_of_capAt hcx
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hxs : IsSlot Z.th x := hA.isSlot
  have hcv1 : capV (L.mem s1) x = .Pml4 ptr1 false asid0 := by rw [hSS1.capV hxs]; exact hcv0
  obtain ⟨a1, hcvN⟩ := nativeAssignCap hAF1
  have hcap' : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s1) y := by
    intro y hy hne
    obtain ⟨-, -, h⟩ := hSlot y hy
    unfold capV; rw [(h hne).1, (h hne).2]
  have Ap : VsApart (L := L) Z H Cs s1 := ⟨B1.scOut⟩
  have hw1 := B.vsc x hxs
  rw [hcv0] at hw1
  have hL4 : ptr1 ∈ Z.L4 := hw1.1 rfl
  have hvc : VsSlotsW Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') := by
    intro y hy
    by_cases e : y = x
    · rw [e]
      exact (hLike.2 _ _ _ _ _ (hw1.okTab rfl)).toW
    · rw [hcap' y hy e]; exact B1.vsc y hy
  have hvn : Z.vx = ∅ → VsNamed Z.th (L.mem s') (L.ksb s') := fun hvx => by
    have hR' : VsRel Z.P (L.mem s') (L.ksb s) σ' := by rw [← hks']; exact hX'.fin.2.1
    rw [hks']
    exact (B.carry.vsNamed hvx).ofAssignF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1
      B.xtop.fin.2.2.2.1 B.xtop.fin.1.2.pt hR' hX'.fin.2.2.1 hxs hcv0 hSF hAF
  have hsh : shape (capV (L.mem s') x) = shape (capV (L.mem s1) x) := by
    rw [hcv1]; exact hLike.1.1
  have B' : JAtZB (L := L) arI AR Z H Cs Ac Lst1 D s' a' σ' :=
    B1.vsStepJXB Ap hpc hidx (TabsArch.empty σ1) (L3' := Z.L3) (L2' := Z.L2) (L1' := Z.L1) hX' F
      (hW.mono fun _ h => Or.inl h) hcap' hsh (by rw [hcv1]; exact hLike.1.2.1)
      (by rw [hcv1]; rfl) (fun y hy => ⟨(hSlot y hy).1, (hSlot y hy).2.1⟩) hvc
      ⟨subset_rfl, subset_rfl, subset_rfl⟩ hvn
  have sw : ∀ b, (b = x ∨ b = wordOf x 8#u64) → SlotWd Z.th b := by
    rintro b (rfl | rfl)
    · exact ⟨x, hxs, 0#u64, Or.inl rfl, by rw [wordOf_zero]⟩
    · exact ⟨x, hxs, 8#u64, Or.inr (Or.inl rfl), rfl⟩
  obtain ⟨_, _, _, pool, _, _, _, -, -, -, -, -, -, -, hkp1, hkp1', hAK1, -⟩ := id hAF1
  have nV : ∀ u ∈ V, ∀ b, VsXW Z (L.ksb s1) x b → b.val < u.val ∨ u.val + 32768 ≤ b.val := by
    intro u hu b hb
    rcases hb with hb | hb
    · obtain ⟨vx, hvx⟩ := Cv1.vm.spec u hu
      have := B1.vsW_apart (t := u) (n := 32768) (fun o ko hk hne => Cv1.vm.sep u hu o ko hk hne) (Cv1.vm.ks u hu)
        (fun q hq e => by
          obtain ⟨ao, hk, -, -, hnv⟩ := B1.vsFrSpec hq
          rw [e, hvx] at hk; cases hk; exact hnv vx rfl) hb
      omega
    · exact B1.slotWd_vcpu Cv1.vm (sw b hb) u hu
  have nX : ∀ b, VsXW Z (L.ksb s1) x b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    rcases hb with hb | hb
    · obtain ⟨es, hxe, -⟩ := C1.rel.obj t ht
      have := B1.vsW_apart (t := t) (n := 4096) (fun o ko hk hne => C1.sep t ht o ko hk hne) (C1.ks t ht)
        (fun q hq e => by
          obtain ⟨ao, hk, -, hne, -⟩ := B1.vsFrSpec hq
          rw [e, hxe] at hk; cases hk; exact hne _ es rfl) hb
      omega
    · exact JAtZB.slotWd_ept B1 C1 b (sw b hb) t ht
  have hv : VKeep (L := L) Z.th s1 s' := by
    intro t ht
    have htT := B1.thT t ht
    obtain ⟨Q, R0, hcq, -⟩ := B1.xtop.fin.1.1.1.lists
    have hT := hcq.tcbs
    have ev := tVcpuA_val hT htT
    refine hW.mem_eq (tVcpuA_aligned hT htT) fun hb => ?_
    rcases hb with hb | hb
    · have hP1 := B1.xtop.fin.1.2
      have hO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s1 σ1 (tVcpuA t) :=
        Or.inr (Or.inr (Or.inl ⟨t, htT, by omega, by omega⟩))
      have hvo : VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s1) (tVcpuA t) := by
        rcases hb with ⟨q, hq, i, hi, e⟩ | h
        · rw [e]; exact table_vobj hP1.pt hq hi _
        · exact vsWrite_vobj hP1.vs h
      exact hP1.disj _ hO hvo
    · exact B1.slotWd_tcb (sw _ hb) ht (by omega) (by omega) rfl
  have hvk : ∀ u ∈ V, σ'.kheap u.bv = σ1.kheap u.bv := fun u hu => by
    obtain ⟨vx, hvx⟩ := Cv1.vm.spec u hu
    have hne : u ≠ pool := fun e => by subst e; rw [hkp1] at hvx; cases hvx
    exact hAK1 u ⟨_, hvx⟩ hne
  have hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ1.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM := fun o x' ho hx => by
    rcases F.kh o with e | ⟨a0, a1, -, h1, -⟩ | ⟨r', cs0, cs1, -, h1⟩ | ⟨y0, y1, h0, h1, hco⟩
    · exact ⟨x', by rw [← e]; exact ho, hx⟩
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho; exact ⟨y0, h0, by rw [← hco.1]; exact hx⟩
  have hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ1.kheap p = some (.archObj (.vcpu vs)) := fun p vs hp =>
    archKept_of hAK1 hK1 (fun e => by subst e; rw [hkp1'] at hp; cases hp) hp
  have hcs' : ∀ y, IsSlot Z.th y → capV (L.mem s') y = capV (L.mem s1) y ∨
      (shape (capV (L.mem s') y) = shape (capV (L.mem s1) y) ∧ VcpuCapV V (capV (L.mem s') y) ∧
        ∀ f l o, capV (L.mem s') y ≠ .IoPort f l o) := by
    intro y hy
    by_cases e : y = x
    · subst y
      refine Or.inr ⟨hsh, ?_⟩
      rw [hcvN]
      exact ⟨trivial, fun _ _ _ e => by cases e⟩
    · exact Or.inl (hcap' y hy e)
  have Cv' : VcpuCore (L := L) V Z H s' σ' :=
    Cv1.ofWG B1 B' hW hcs' nV (fun b hb => by
      rcases hb with hb | hb
      · exact B1.vsW_head hb
      · exact B1.slotWd_head (sw b hb)) hv hvk (nativeAssignSize hAF1 hK1) hrv hnv
  have hEptSlot : EptSlotStep Z.th Z.th (L.mem s1) (L.mem s') := by
    intro t ht
    have h := cnode_slot_ne_tcb B1.xtop.rel.1 hpc hidx ht 5 (by decide)
    exact Or.inr (Or.inr ⟨ht, hcap' _ (isSlot_eptSlot ht) h.symm⟩)
  have hTagVal : ptr1 &&& 1#u64 = 0#u64 := by
    have ha := B.xtop.fin.1.2.pt ptr1 (Or.inl hL4)
    apply UScalar.eq_of_val_eq
    have he : (ptr1 &&& 1#u64).val = ptr1.val % 2 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod ptr1.val 1
    rw [he]
    show ptr1.val % 2 = 0
    omega
  have hTag : ptr1.bv &&& 1 = 0 := (u_and_zero ptr1 1#u64).mp hTagVal
  exact ⟨Lst1, ⟨B', Cv'⟩, C1.frameNativePool hW nX hcap' hcv1 hAF1 hK1 hTag hEptSlot⟩


/-- The native PML4 route of the shared ASID-pool dispatcher. The source
slot was selected by the first extra-cap read. -/
theorem VmEptState.nativePoolDecode
    {MR : A → Fl4Spec.MachineState → Prop}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (ptr base : U64) {slot : U64} (hsl : IsSlot Z.th slot) (hcap : capAt (L.mem s) slot = ok (.AsidPool ptr base))
    (len : U64) (blk call don fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hex : vspace.extra ex 0#usize = ok (some (cslotAddr (pc.bv, idx))))
    {ptr1 asid0 : U64} (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Pml4 ptr1 false asid0))
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef)
    (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86ASIDPoolAssign len slot (.AsidPool ptr base)
      blk call don fp buf ex ⦃ res =>
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86ASIDPoolAssign.bv args ci sl (.AsidPool ptr base)
            ((.archObjectCap (.pml4Cap ptr1.bv none), (pc.bv, idx)) :: rest) buffer) s res ⦄ := by
  have hd : syscall.decode_invocation st arI s a fl4_abi.label.X86ASIDPoolAssign len slot (.AsidPool ptr base)
      blk call don fp buf ex = vspace.decode st arI s a fl4_abi.label.X86ASIDPoolAssign len slot
        (.AsidPool ptr base) call buf ex := by
    unfold syscall.decode_invocation
    rw [cur_thread_eq s]
    simp only [bind_ok]
  rw [hd]
  let label := fl4_abi.label.X86ASIDPoolAssign.bv
  let exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr) :=
    ((.archObjectCap (.pml4Cap ptr1.bv none), (pc.bv, idx)) :: rest)
  have hr : ¬ Fl4Spec.VirtRoute fp label args (absCap (.AsidPool ptr base)) exs := by
    show ¬ (_ ∧ false = true)
    simp
  have hs : specDecV fp label args ci sl (.AsidPool ptr base) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
            (Fl4Spec.archDecodeInvocation (Z := Unit) label args ci sl (.asidPoolCap ptr.bv base.bv) exs))) := by
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base fp label args ci sl
      (absCap (.AsidPool ptr base)) exs buffer hr] <;> rfl
  change _ ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
    (specDecV fp label args ci sl (.AsidPool ptr base) exs buffer) s res ⦄
  rw [hs]
  refine WP.spec_mono (J.nativePoolAssign arI hni ptr base hsl hcap len call buf ex hpc hidx hex hcx args ci sl rest) ?_
  rintro res (⟨e, e', he, hr, hdec, hS, hAr⟩ | ⟨hok, hnf, asid, σ', hmem, hAS, Lst', J'⟩)
  · exact Or.inl ⟨e, he, hS, ⟨e', run_liftME_err (run_liftME_err (run_liftME_err hdec)), hr⟩,
      hS.symm ▸ hAr.symm ▸ J.anyX arI⟩
  · obtain ⟨-, σ1, -, -, -, -, -, hst, -⟩ := J.restartK hni
    unfold AssignSpec at hAS
    rw [nd_bind_one hst] at hAS
    have hdec := DecOut.liftME (f := Fl4Spec.Fl4InvocationV.base)
      (DecOut.liftME (f := Fl4Spec.Fl4Invocation.invokeArchObject)
        (DecOut.liftME (f := Fl4Spec.Fl4ArchInvocation.spec) ⟨hmem, hnf⟩))
    refine Or.inr ⟨_, hdec, σ1, hst, (.ok [], σ'), ?_, Or.inl ⟨hok, rfl, J'.anyX arI⟩⟩
    have hp : ([], σ') ∈
        (Fl4Spec.archNoReturn (Fl4Spec.performAsidPoolInvocation (Z := Unit) (.assign asid ptr.bv (pc.bv, idx))) σ1).1 := by
      unfold Fl4Spec.archNoReturn
      rw [nd_bind_one hAS]
      exact Set.mem_singleton _
    exact mem_liftE (ε := Unit) (x := ([], σ')) hp

end
end
end Fl4Proofs.P3
