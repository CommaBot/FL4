/-
Native PageTable, PageDirectory, and PDPT invocation refinement at a VM
entry. The tracked decoder retains its selected slot in the frame.
An off-set Unmap empties the selected native table, grows only its native
level set, and does not touch any VCPU or EPT memory.
-/
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.XTopJointKEntryU20
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.SpecNoPre
import Fl4Proofs.P3.VmEntryS3Decode

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched Fl4Proofs.P1

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets}
variable {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- **A table off its set, at the shared record: a spec table of its level, its
frame `OffFrame`** (`OffK` carried; the rest from `H`). -/
theorem JAtZB.stage3OffFrame (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {k : Nat} {q : U64}
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (hq : q ∉ tabSet Z k) (hO : OffR (L := L) Z s σ k q) :
    (∃ ao, σ.kheap q.bv = some (.archObj ao) ∧ Fl4Spec.aaType ao = tabT k) ∧ OffFrame (L := L) Z s σ q := by
  obtain ⟨⟨ao, h1, h2⟩, hK⟩ := hO hq
  refine ⟨⟨ao, h1, h2⟩, ?_⟩
  -- the table is a 4 KiB `other` object of `H`
  obtain ⟨n, hn, hH⟩ := J.cover.arch _ ao h1
  have hn' : n ≤ 12 := by have := J.carry.archFit q.bv ao n h1 hH; rwa [objBits_tabT h2] at this
  have hHq : H q = some (.other 12) := by
    have e : n = 12 := by omega
    subst e; exact hH
  have hHO := J.kern.heap
  have hqa : q.val % 4096 = 0 := by have := hHO.align q _ hHq; simpa [P1.HKind.bits] using this
  have h4096 : (2 : Nat) ^ 12 = 4096 := by norm_num
  -- apart from every other `H` object
  have hap : ∀ p k', H p = some k' → p ≠ q → q.val + 4096 ≤ p.val ∨ p.val + 2 ^ k'.bits ≤ q.val := by
    intro p k' hp hne
    rcases hHO.disj q _ p k' hHq hp (Ne.symm hne) with h | h
    · left; simpa [P1.HKind.bits, h4096] using h
    · right; exact h
  have hneK : ∀ p k', H p = some k' → (∀ z, k' ≠ .other z) → p ≠ q := fun p k' hp hk' e => by
    subst e; rw [hHq] at hp; exact hk' 12 (Option.some.inj hp).symm
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hR := J.xtop.rel.2.1.1
  -- a typed-heap CNode is a spec CNode, so not at `q`
  have hcn : ∀ p r, Z.th p = some (.cnode r) → q.val + 4096 ≤ p.val ∨ p.val + 32 * 2 ^ r ≤ q.val := by
    intro p r hp
    have hne : p ≠ q := fun e => by
      subst e; obtain ⟨cs, hc, -⟩ := hR.cnode p r hp; rw [hc] at h1; cases h1
    have e32 : 2 ^ (r + 5) = 32 * 2 ^ r := by rw [pow_add]; norm_num; ring
    have := hap p _ (hJ.cnode p r hp) hne
    simp only [P1.HKind.bits] at this; rw [e32] at this; exact this
  have htc : ∀ t, Z.th t = some .tcb → q.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ q.val := by
    intro t ht
    have hHt := (hJ.tcb t).1 ht
    have := hap t _ hHt (hneK t _ hHt fun _ e => by cases e)
    simpa [P1.HKind.bits, h4096] using this
  -- the sets' tables are other spec tables
  have hF := J.xtop.fin
  have hnv : ¬ (q ∈ Z.P ∨ q ∈ Z.L4 ∨ q ∈ Z.L3 ∨ q ∈ Z.L2 ∨ q ∈ Z.L1) := by
    intro hv
    rcases hv with hv | hv | hv | hv | hv
    · obtain ⟨f, hf, -⟩ := hF.2.1.pool q hv; rw [hf] at h1; cases h1
      rcases hk with rfl | rfl | rfl <;> simp [Fl4Spec.aaType, tabT] at h2
    · obtain ⟨f, hf, -⟩ := hF.2.2.1.l4 q hv; rw [hf] at h1; cases h1
      rcases hk with rfl | rfl | rfl <;> simp [Fl4Spec.aaType, tabT] at h2
    · obtain ⟨f, hf, -⟩ := hF.2.2.1.l3 q hv; rw [hf] at h1; cases h1
      rcases hk with rfl | rfl | rfl <;> simp [Fl4Spec.aaType, tabT] at h2
      exact hq (by simpa [tabSet] using hv)
    · obtain ⟨f, hf, -⟩ := hF.2.2.1.l2 q hv; rw [hf] at h1; cases h1
      rcases hk with rfl | rfl | rfl <;> simp [Fl4Spec.aaType, tabT] at h2
      exact hq (by simpa [tabSet] using hv)
    · obtain ⟨f, hf, -⟩ := hF.2.2.1.l1 q hv; rw [hf] at h1; cases h1
      rcases hk with rfl | rfl | rfl <;> simp [Fl4Spec.aaType, tabT] at h2
      exact hq (by simpa [tabSet] using hv)
  have hvs : ∀ q', (q' ∈ Z.P ∨ q' ∈ Z.L4 ∨ q' ∈ Z.L3 ∨ q' ∈ Z.L2 ∨ q' ∈ Z.L1) →
      q.val + 4096 ≤ q'.val ∨ q'.val + 4096 ≤ q.val := by
    intro q' hq'
    obtain ⟨n', hn', hH'⟩ := J.vsFr_other hq'
    have hne : q' ≠ q := fun e => hnv (e ▸ hq')
    have h4 : 2 ^ 12 ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) hn'
    rcases hap q' _ hH' hne with h | h
    · exact Or.inl h
    · simp only [P1.HKind.bits] at h; right; omega
  refine ⟨hqa, fun b g1 g2 => ⟨fun ho => ?_, fun hv => ?_, fun p k' hp g => ?_⟩⟩
  · obtain ⟨a1, a2, -, a4⟩ := hK b g1 g2
    rcases ho with h | h | ⟨t, ht, c1, c2⟩ | ⟨e, he, c1, c2⟩ | ⟨r, hr, c1, c2⟩ | ⟨m, hm, c1, c2⟩ |
        ⟨sc, hsc, x, nn, hkx, c1, c2⟩ | ⟨wp, hw, c1, c2⟩
    · exact a1 h
    · exact a2 h
    · have hHt := J.zH.1 t ht
      have := hap t _ hHt (hneK t _ hHt fun _ e => by cases e)
      simp only [P1.HKind.bits, h4096] at this; omega
    · have hHe := J.zH.2.1 e he
      have := hap e _ hHe (hneK e _ hHe fun _ e => by cases e)
      simp only [P1.HKind.bits] at this; omega
    · have hHr := J.zH.2.2.1 r hr
      have := hap r _ hHr (hneK r _ hHr fun _ e => by cases e)
      simp only [P1.HKind.bits] at this; omega
    · have hHm := J.zH.2.2.2 m hm
      have := hap m _ hHm (hneK m _ hHm fun _ e => by cases e)
      simp only [P1.HKind.bits] at this; omega
    · have hHs := (hJ.sc sc x nn (J.c0 sc hsc) hkx).2
      have := hap sc _ hHs (hneK sc _ hHs fun _ e => by cases e)
      simp only [P1.HKind.bits] at this; omega
    · exact a4 wp hw ⟨c1, c2⟩
  · obtain ⟨-, -, a3, -⟩ := hK b g1 g2
    rcases hv with ⟨p, r, hp, c1, c2⟩ | ⟨t, ht, c1, c2⟩ | ⟨q', hq', c1, c2⟩ | h
    · have := hcn p r hp; omega
    · have := htc t ht; omega
    · have := hvs q' hq'; omega
    · exact a3 h
  · rcases J.thk p k' hp with rfl | ⟨r, rfl⟩
    · have := htc p hp; simp only [objSize] at g; omega
    · have := hcn p r hp; simp only [objSize] at g; omega

/-- **XTopJointVsOff's `OffTabOK` at every slot of a `JAtZ` state** (C4, from
`JAtZB.carry.vsTyp`, jc3). -/
theorem JAtZB.stage3OffTabOK (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ y, IsSlot Z.th y → OffTabOK (L := L) Z s σ (capV (L.mem s) y) := by
  intro y hy
  have hO := J.carry.vsTyp y hy
  cases hc : capV (L.mem s) y with
  | PageTable q mp a v =>
    rw [hc] at hO
    cases mp
    · trivial
    · intro hq
      obtain ⟨⟨ao, h1, h2⟩, hF⟩ := J.stage3OffFrame (Or.inl rfl) (by simpa [tabSet] using hq) hO
      obtain ⟨f, rfl⟩ := tabT_pt h2
      exact ⟨⟨f, h1⟩, hF⟩
  | PageDirectory q mp a v =>
    rw [hc] at hO
    cases mp
    · trivial
    · intro hq
      obtain ⟨⟨ao, h1, h2⟩, hF⟩ := J.stage3OffFrame (Or.inr (Or.inl rfl)) (by simpa [tabSet] using hq) hO
      obtain ⟨f, rfl⟩ := tabT_pd h2
      exact ⟨⟨f, h1⟩, hF⟩
  | Pdpt q mp a v =>
    rw [hc] at hO
    cases mp
    · trivial
    · intro hq
      obtain ⟨⟨ao, h1, h2⟩, hF⟩ := J.stage3OffFrame (Or.inr (Or.inr rfl)) (by simpa [tabSet] using hq) hO
      obtain ⟨f, rfl⟩ := tabT_pdpt h2
      exact ⟨⟨f, h1⟩, hF⟩
  | _ => trivial


/-- Grow the native table sets while preserving the VCPU relation.
The relation reads the same typed heap and MDB ghost. -/
private theorem VcpuCore.ofNativeTableWrites (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    {L3' L2' L1' : Set U64}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G (Z.P, Z.L4, L3', L2', L1')) H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hcs : ∀ y, IsSlot Z.th y → capV (L.mem s') y = capV (L.mem s) y ∨
      (shape (capV (L.mem s') y) = shape (capV (L.mem s) y) ∧ VcpuCapV V (capV (L.mem s') y) ∧
        ∀ f l o, capV (L.mem s') y ≠ .IoPort f l o))
    (nV : ∀ u ∈ V, ∀ b, W b → b.val < u.val ∨ u.val + 32768 ≤ b.val) (hh : ∀ b, W b → b ≠ P1.vHeadA st s)
    (hv : VKeep (L := L) Z.th s s')
    (hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv)
    (hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko)
    (hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM)
    (hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ.kheap p = some (.archObj (.vcpu vs))) :
    VcpuCore (L := L) V (Z.mv Z.G (Z.P, Z.L4, L3', L2', L1')) H s' σ' := by
  have Ly := B.jvLay C.vm
  have kV : ∀ u ∈ V, L.mem s' (vTcbA u) = L.mem s (vTcbA u) := by
    intro u hu
    have hf := Ly.vfit u hu
    have e := lay_vTcb_val hf.2
    exact hw.mem_eq (by unfold P1.Aligned; rw [e]; omega) fun hb => by
      rcases nV u hu _ hb with h | h <;> omega
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := B.xtop.rel
  have hsl : ∀ x ∈ Z.G.chains.flatten, IsSlot Z.th x := fun x h => ((hM.members x).1 h).1
  have kTV : ∀ t, Z.th t = some .tcb → L.mem s' (tVcpuA t) = L.mem s (tVcpuA t) := hv
  have E0 := C.extv
  have E' : JExtVcpu (L := L) V Z.th s' :=
    { cap := fun y hy => by
        rcases hcs y hy with e | ⟨-, hv, -⟩
        · rw [e]; exact E0.cap y hy
        · exact hv
      bnd := fun t ht => by
        rcases E0.bnd t ht with h | ⟨h1, h2⟩
        · left; rw [kTV t ht]; exact h
        · right; rw [kTV t ht]; exact ⟨h1, by rw [kV _ h1]; exact h2⟩
      back := fun v hv => by
        rcases E0.back v hv with h | ⟨h1, h2⟩
        · left; rw [kV v hv]; exact h
        · right; rw [kV v hv]; exact ⟨h1, by rw [kTV _ h1]; exact h2⟩
      nz := E0.nz }
  have R' : RunVmB (L := L) Z.th s' := by
    intro t ht h8
    rw [hv t ht]
    refine C.rvm t ht ?_
    obtain ⟨x', hk', -⟩ := B'.xtop.rel.2.1.1.tcb t ht
    have w' := (B'.xtop.fin.1.1.2.2.1.at_tcb (B'.thT t ht) hk').st
    rw [Sched.stA_tStA] at h8 ⊢
    rw [h8] at w'
    have hx' : x'.tcbState = .runningVM := by
      cases hx : x'.tcbState <;> rw [hx] at w' <;> simp_all [tsCode]
    obtain ⟨x, hk, hx⟩ := hrv _ x' hk' hx'
    have w0 := (B.xtop.fin.1.1.2.2.1.at_tcb (B.thT t ht) hk).st
    rw [hx] at w0
    apply UScalar.eq_of_val_eq
    rw [w0]; simp [tsCode]
  have Jv' : JVm (L := L) V H s' σ' :=
    C.vm.step (fun _ h => h) (fun _ _ => rfl) hw.1 (fun u hu => by rw [hvk u hu]; exact C.vm.spec u hu)
      (fun o ko' ho => Or.inl (hsz o ko' ho))
  have Vl' : VList st V Z.th s' := C.vl.writes hw fun b hb => by
    refine ⟨C.vl.lw_al Ly.vfit hb, fun hW => ?_⟩
    rcases hb with rfl | ⟨u, hu, rfl | rfl⟩
    · exact hh _ hW rfl
    · have := lay_next_val (Ly.vfit u hu).2
      rcases nV u hu _ hW with h | h <;> omega
    · have := lay_prev_val (Ly.vfit u hu).2
      rcases nV u hu _ hW with h | h <;> omega
  exact ⟨E', C.vo.frame hnv,
    C.vr.frame (fun u _ vs hu => hnv _ vs hu) (v3_agreeW (L := L) hw (fun u hu => (Ly.vfit u hu).2) nV),
    VirtRngOne.rngOne_congr C.rngOne fun z hz _ => by
      rcases hcs z (hsl z hz) with e | ⟨e, -⟩
      · rw [e]; exact NoA.refl _
      · exact NoA.of_shape e,
    R', Jv', Vl', C.vb.ofV hvk kV, fun v hv => by
      obtain ⟨y, hy, hc⟩ := C.vcap v hv
      refine ⟨y, hy, ?_⟩
      rcases hcs y hy with e | ⟨e, -⟩
      · rw [e]; exact hc
      · rw [hc] at e; exact shape_vcpu e,
    C.tcap.of_caps (fun v hv _ => ⟨hv, kV v hv⟩) fun y hy t hc => ⟨y, hy, by
      rcases hcs y hy with e | ⟨e, -⟩
      · rw [e]; exact hc
      · rw [hc] at e; exact (shape_thread _ t).1 e⟩⟩

end

/- Retain the selected slot in the three native decoder callbacks. -/
section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}
variable (arI : machine.Arch A)

set_option maxHeartbeats 8000000 in
private theorem selected_page_table_core (th : TypedHeap) (hP : Placed th) (s : S) (ar : A) (σ : Fl4Spec.State Unit)
    (G : MdbGhost) (hCR : CRel th (L.mem s) σ G) (hFI : FinInv th (L.mem s) σ G)
    (hMO : MdbOKV (L.ksb s) (L.mem s) G)
    {P L4 L3 L2 L1 : Set U64} {SR : S → A → Fl4Spec.State Unit → Prop}
    {Q : S → Prop} (hQ : ∀ s' a' σ', SR s' a' σ' → Q s')
    {X : S → A → Fl4Spec.State Unit → Prop} (hX0 : X s ar σ)
    (hHM : VsPtMapHyps st A arI th P L4 L3 L2 L1 SR) (hHU : VsPtUnmapHyps st A arI th P L4 L3 L2 L1 SR) (hS : SR s ar σ)
    (hVP : VsPlaced P (L.ksb s)) (hD : VsSlotsDisj th P (L.ksb s)) (hPP : PtPlaced L4 L3 L2 L1)
    (hPS : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ SlotW th b) (hPV : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ VsWrite P (L.ksb s) b)
    (hPO : ∀ b, PtWAll L4 L3 L2 L1 b → OutsideObjects th b) (hPI : PoolsIn P L4 (L.mem s))
    (hR : VsRel P (L.mem s) (L.ksb s) σ) (hPt : PtRel L4 L3 L2 L1 (L.mem s) σ)
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlM : lbl = fl4_abi.label.X86PageTableMap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PageTableMap)
    (hlU : lbl = fl4_abi.label.X86PageTableUnmap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PageTableUnmap)
    (hlO : lbl ≠ fl4_abi.label.X86PageTableMap → lbl ≠ fl4_abi.label.X86PageTableUnmap →
      Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PageTableMap ∧ Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PageTableUnmap)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : σ.curThread = ct.bv)
    (htcb : th ct = some .tcb) (hact : OutsideObjects th (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hrun : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.runnable x.tcbState = true)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pc : U64} {r : Nat} (hpc : th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.PageTable ptr mp asid0 va0)) (hpL : ptr ∈ L1)
    (hpa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE &&& 4503599627366400#u64) =
      core.num.U64.wrapping_sub ptr layout.PPTR_BASE)
    (hm0 : mp = true → asid0 ≠ 0#u64 ∧ va0.bv &&& Fl4Spec.mask (Fl4Spec.ptTranslationBits + Fl4Spec.pageBits) = 0)
    (hmu : mp = true → Vs.UserV va0)
    (hXs : ∀ s' a' σ', SR s' a' σ' → VsRel P (L.mem s') (L.ksb s') σ' → PtRel L4 L3 L2 L1 (L.mem s') σ' →
      CRel th (L.mem s') σ' G → FinInv th (L.mem s') σ' G → MdbOKV (L.ksb s) (L.mem s') G → KFoot σ σ' →
      VsPostJ th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) (.PageTable ptr mp asid0 va0) σ σ' →
      X s' a' σ')
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hext : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
      ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
        CapRel vc vc' ∧ excaps = (vc', xsl) :: rest ∧
        ∀ p' asid', vc = .Pml4 p' true asid' → asid' ≠ 0#u64 ∧ asid'.val < 2 ^ 20)
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    DecOKMQX (L := L) arI Q X s ar σ lbl length (cslotAddr (pc.bv, idx)) (.PageTable ptr mp asid0 va0) blk call don fp
      buf extra slbl (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
  have hCR0 := hCR
  obtain ⟨hSt, hSV, -, -, -⟩ := hCR0
  have hfe : EncWf (.PageTable ptr mp asid0 va0) := by
    have h := hcap; rw [capAt_words] at h; exact decode_encWf h
  obtain ⟨xct, hkt0, -⟩ := hSt.tcb ct htcb
  have hkt : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt0
  have hcur' : ct.bv = σ.curThread := hcur.symm
  have hst1 : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), Notif.stsAct (Notif.updK σ ct.bv (.tcb { xct with tcbState := .restart })) ct.bv)}, False) := by
    rw [hcur]; exact Notif.setThreadState_eq .restart hkt0
  have hAs : AbsSlot th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  unfold DecOKMQX syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  have hspec : specDec fp slbl (args.map UScalar.bv) ci (pc.bv, idx) (.PageTable ptr mp asid0 va0) excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec (Fl4Spec.archDecodeInvocation (Z := Unit) slbl
          (args.map UScalar.bv) ci (pc.bv, idx) (.pageTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none))
          excaps)) := rfl
  rw [hspec]
  unfold vspace.decode
  rw [hct]; simp only [bind_ok]
  have hne : ¬ fl4_abi.label.X86PageTableMap = fl4_abi.label.X86PageTableUnmap := by
    unfold fl4_abi.label.X86PageTableMap fl4_abi.label.X86PageTableUnmap; decide
  by_cases hm : lbl = fl4_abi.label.X86PageTableMap
  · subst hm
    have hl := hlM rfl
    rcases hext with ⟨hex, rfl⟩ | ⟨x, vc, vc', xsl, rest, hex, hcx, hvr, rfl, hvc⟩
    · unfold vspace.decode_table
      simp only [vspace.as_table, bind_ok, hne, ↓reduceIte]
      have htr : ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl (args.map UScalar.bv) ci (pc.bv, idx)
          (.pageTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) []) σ =
          ({(.error .truncatedMessage, σ)}, False) := ptDecode_trunc hl _ _ _ _ _ (by simp) σ
      cases mp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold vspace.decode_table_map
        rw [hct, hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
      · simp only [↓reduceIte]
        rw [hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
    refine WP.spec_mono (pt_map_rel hHM s ar σ hP hVP hD hPP hPS (fun b hb => hPV b (let ⟨q, hq, i, hi, e⟩ := hb; ⟨q, Or.inr (Or.inr (Or.inl hq)), i, hi, e⟩)) hSt hSV hR hPt hS
      ct hct hcur' hkt (hrun _ hkt) htcb hact hPO ptr asid0 va0 mp hpL hfe hpa hpc hidx hl length buf args hlen hargs ci extra
      hex hcx hvr xsl rest hvc hPI) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, hSt', hSV', hR', hPt', hSRq, hF, hL, hK, hMF⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 (Or.inl hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inl hms)⟩, Or.inr (Or.inr (Or.inl hMF))⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  by_cases hu : lbl = fl4_abi.label.X86PageTableUnmap
  · subst hu
    have hl := hlU rfl
    have hfinR := fin_iff_of hP hCR hFI hAs hcap (Or.inl ⟨trivial, rfl⟩) rfl (by simp)
      (fun h => by
        have : Fl4Spec.GenObjRef.objRef ptr.bv ∈ Fl4Spec.genObjRefs (absCap (.PageTable ptr mp asid0 va0)) :=
          Set.mem_union_left _ (Set.mem_union_left _ ⟨ptr.bv, by simp [absCap, Fl4Spec.objRefs, Fl4Spec.aobjRef], rfl⟩)
        rw [h] at this; exact this)
    refine WP.spec_mono (pt_unmap_rel hHU s ar σ hP hVP hD hPP hPS (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inr (Or.inr (Or.inl hq)), i, hi, e⟩) (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inr (Or.inr (Or.inr hq)), i, hi, e⟩) hPI hSt hSV hR hPt hS ct hct hcur' hkt (hrun _ hkt) htcb
      hact hPO ptr asid0 va0 mp hpL hfe hm0 hmu hpc hidx hcap hl length buf (args.map UScalar.bv) ci extra excaps
      (is_final_eq s _) hfinR) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, ⟨hSRq, hSt', hSV', hR', hPt'⟩, hF, hL, hK, hfn, hUT⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 (Or.inl hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inl hms)⟩, VsOpF.unmapTab ⟨hUT, hfn⟩⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  obtain ⟨o1, o2⟩ := hlO hm hu
  unfold vspace.decode_table
  simp only [vspace.as_table, bind_ok, hm, hu, ↓reduceIte, error.illegal, WP.spec_ok]
  refine topMQX_err (⟨_, rfl, rfl, .illegalOperation, ?_, Or.inl trivial⟩) hX0
  show ExceptT.run (Fl4Spec.decodePageTableInvocation (Z := Unit) slbl (args.map UScalar.bv) (pc.bv, idx)
    (.pageTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) excaps) σ = _
  unfold Fl4Spec.decodePageTableInvocation; dsimp only
  rw [if_neg o1, if_neg o2]; rfl

set_option maxHeartbeats 8000000 in
private theorem selected_page_directory_core (th : TypedHeap) (hP : Placed th) (s : S) (ar : A) (σ : Fl4Spec.State Unit)
    (G : MdbGhost) (hCR : CRel th (L.mem s) σ G) (hFI : FinInv th (L.mem s) σ G)
    (hMO : MdbOKV (L.ksb s) (L.mem s) G)
    {P L4 L3 L2 L1 : Set U64} {SR : S → A → Fl4Spec.State Unit → Prop}
    {Q : S → Prop} (hQ : ∀ s' a' σ', SR s' a' σ' → Q s')
    {X : S → A → Fl4Spec.State Unit → Prop} (hX0 : X s ar σ)
    (hHM : VsPdMapHyps st A arI th P L4 L3 L2 L1 SR) (hHU : VsPdUnmapHyps st A arI th P L4 L3 L2 L1 SR) (hS : SR s ar σ)
    (hVP : VsPlaced P (L.ksb s)) (hD : VsSlotsDisj th P (L.ksb s)) (hPP : PtPlaced L4 L3 L2 L1)
    (hPS : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ SlotW th b) (hPV : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ VsWrite P (L.ksb s) b)
    (hPO : ∀ b, PtWAll L4 L3 L2 L1 b → OutsideObjects th b) (hPI : PoolsIn P L4 (L.mem s))
    (hR : VsRel P (L.mem s) (L.ksb s) σ) (hPt : PtRel L4 L3 L2 L1 (L.mem s) σ)
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlM : lbl = fl4_abi.label.X86PageDirectoryMap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PageDirectoryMap)
    (hlU : lbl = fl4_abi.label.X86PageDirectoryUnmap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PageDirectoryUnmap)
    (hlO : lbl ≠ fl4_abi.label.X86PageDirectoryMap → lbl ≠ fl4_abi.label.X86PageDirectoryUnmap →
      Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PageDirectoryMap ∧ Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PageDirectoryUnmap)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : σ.curThread = ct.bv)
    (htcb : th ct = some .tcb) (hact : OutsideObjects th (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hrun : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.runnable x.tcbState = true)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pc : U64} {r : Nat} (hpc : th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.PageDirectory ptr mp asid0 va0)) (hpL : ptr ∈ L2)
    (hpa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE &&& 4503599627366400#u64) =
      core.num.U64.wrapping_sub ptr layout.PPTR_BASE)
    (hm0 : mp = true → asid0 ≠ 0#u64) (hmu : mp = true → Vs.UserV va0)
    (hXs : ∀ s' a' σ', SR s' a' σ' → VsRel P (L.mem s') (L.ksb s') σ' → PtRel L4 L3 L2 L1 (L.mem s') σ' →
      CRel th (L.mem s') σ' G → FinInv th (L.mem s') σ' G → MdbOKV (L.ksb s) (L.mem s') G → KFoot σ σ' →
      VsPostJ th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) (.PageDirectory ptr mp asid0 va0) σ σ' →
      X s' a' σ')
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hext : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
      ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
        CapRel vc vc' ∧ excaps = (vc', xsl) :: rest ∧
        ∀ p' asid', vc = .Pml4 p' true asid' → asid' ≠ 0#u64 ∧ asid'.val < 2 ^ 20)
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    DecOKMQX (L := L) arI Q X s ar σ lbl length (cslotAddr (pc.bv, idx)) (.PageDirectory ptr mp asid0 va0) blk call don fp
      buf extra slbl (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
  have hCR0 := hCR
  obtain ⟨hSt, hSV, -, -, -⟩ := hCR0
  have hfe : EncWf (.PageDirectory ptr mp asid0 va0) := by
    have h := hcap; rw [capAt_words] at h; exact decode_encWf h
  obtain ⟨xct, hkt0, -⟩ := hSt.tcb ct htcb
  have hkt : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt0
  have hcur' : ct.bv = σ.curThread := hcur.symm
  have hst1 : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), Notif.stsAct (Notif.updK σ ct.bv (.tcb { xct with tcbState := .restart })) ct.bv)}, False) := by
    rw [hcur]; exact Notif.setThreadState_eq .restart hkt0
  have hAs : AbsSlot th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  unfold DecOKMQX syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  have hspec : specDec fp slbl (args.map UScalar.bv) ci (pc.bv, idx) (.PageDirectory ptr mp asid0 va0) excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec (Fl4Spec.archDecodeInvocation (Z := Unit) slbl
          (args.map UScalar.bv) ci (pc.bv, idx) (.pageDirectoryCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none))
          excaps)) := rfl
  rw [hspec]
  unfold vspace.decode
  rw [hct]; simp only [bind_ok]
  have hne : ¬ fl4_abi.label.X86PageDirectoryMap = fl4_abi.label.X86PageDirectoryUnmap := by
    unfold fl4_abi.label.X86PageDirectoryMap fl4_abi.label.X86PageDirectoryUnmap; decide
  by_cases hm : lbl = fl4_abi.label.X86PageDirectoryMap
  · subst hm
    have hl := hlM rfl
    rcases hext with ⟨hex, rfl⟩ | ⟨x, vc, vc', xsl, rest, hex, hcx, hvr, rfl, hvc⟩
    · unfold vspace.decode_table
      simp only [vspace.as_table, bind_ok, hne, ↓reduceIte]
      have htr : ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl (args.map UScalar.bv) ci (pc.bv, idx)
          (.pageDirectoryCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) []) σ =
          ({(.error .truncatedMessage, σ)}, False) := pdDecode_trunc hl _ _ _ _ _ (by simp) σ
      cases mp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold vspace.decode_table_map
        rw [hct, hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
      · simp only [↓reduceIte]
        rw [hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
    refine WP.spec_mono (pd_map_rel hHM s ar σ hP hVP hD hPP hPS (fun b hb => hPV b (let ⟨q, hq, i, hi, e⟩ := hb; ⟨q, Or.inr (Or.inl hq), i, hi, e⟩)) hSt hSV hR hPt hS
      ct hct hcur' hkt (hrun _ hkt) htcb hact hPO ptr asid0 va0 mp hpL hfe hpa hpc hidx hl length buf args hlen hargs ci extra
      hex hcx hvr xsl rest hvc hPI) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, hSt', hSV', hR', hPt', hSRq, hF, hL, hK, hMF⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 ((Or.inr ∘ Or.inl) hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inr (Or.inl hms))⟩, Or.inr (Or.inl hMF)⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  by_cases hu : lbl = fl4_abi.label.X86PageDirectoryUnmap
  · subst hu
    have hl := hlU rfl
    have hfinR := fin_iff_of hP hCR hFI hAs hcap (Or.inl ⟨trivial, rfl⟩) rfl (by simp)
      (fun h => by
        have : Fl4Spec.GenObjRef.objRef ptr.bv ∈ Fl4Spec.genObjRefs (absCap (.PageDirectory ptr mp asid0 va0)) :=
          Set.mem_union_left _ (Set.mem_union_left _ ⟨ptr.bv, by simp [absCap, Fl4Spec.objRefs, Fl4Spec.aobjRef], rfl⟩)
        rw [h] at this; exact this)
    refine WP.spec_mono (pd_unmap_rel hHU s ar σ hP hVP hD hPP hPS (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inr (Or.inl hq), i, hi, e⟩) (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inr (Or.inr (Or.inl hq)), i, hi, e⟩) hPI hSt hSV hR hPt hS ct hct hcur' hkt (hrun _ hkt) htcb
      hact hPO ptr asid0 va0 mp hpL hfe hm0 hmu hpc hidx hcap hl length buf (args.map UScalar.bv) ci extra excaps
      (is_final_eq s _) hfinR) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, ⟨hSRq, hSt', hSV', hR', hPt'⟩, hF, hL, hK, hfn, hUT⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 ((Or.inr ∘ Or.inl) hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inr (Or.inl hms))⟩, VsOpF.unmapTab ⟨hUT, hfn⟩⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  obtain ⟨o1, o2⟩ := hlO hm hu
  unfold vspace.decode_table
  simp only [vspace.as_table, bind_ok, hm, hu, ↓reduceIte, error.illegal, WP.spec_ok]
  refine topMQX_err (⟨_, rfl, rfl, .illegalOperation, ?_, Or.inl trivial⟩) hX0
  show ExceptT.run (Fl4Spec.decodePageDirectoryInvocation (Z := Unit) slbl (args.map UScalar.bv) (pc.bv, idx)
    (.pageDirectoryCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) excaps) σ = _
  unfold Fl4Spec.decodePageDirectoryInvocation; dsimp only
  rw [if_neg o1, if_neg o2]; rfl

set_option maxHeartbeats 8000000 in
private theorem selected_pdpt_core (th : TypedHeap) (hP : Placed th) (s : S) (ar : A) (σ : Fl4Spec.State Unit)
    (G : MdbGhost) (hCR : CRel th (L.mem s) σ G) (hFI : FinInv th (L.mem s) σ G)
    (hMO : MdbOKV (L.ksb s) (L.mem s) G)
    {P L4 L3 L2 L1 : Set U64} {SR : S → A → Fl4Spec.State Unit → Prop}
    {Q : S → Prop} (hQ : ∀ s' a' σ', SR s' a' σ' → Q s')
    {X : S → A → Fl4Spec.State Unit → Prop} (hX0 : X s ar σ)
    (hHM : VsPdptMapHyps st A arI th P L4 L3 L2 L1 SR) (hHU : VsPdptUnmapHyps st A arI th P L4 L3 L2 L1 SR) (hS : SR s ar σ)
    (hVP : VsPlaced P (L.ksb s)) (hD : VsSlotsDisj th P (L.ksb s)) (hPP : PtPlaced L4 L3 L2 L1)
    (hPS : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ SlotW th b) (hPV : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ VsWrite P (L.ksb s) b)
    (hPO : ∀ b, PtWAll L4 L3 L2 L1 b → OutsideObjects th b) (hPI : PoolsIn P L4 (L.mem s))
    (hR : VsRel P (L.mem s) (L.ksb s) σ) (hPt : PtRel L4 L3 L2 L1 (L.mem s) σ)
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlM : lbl = fl4_abi.label.X86PDPTMap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PDPTMap)
    (hlU : lbl = fl4_abi.label.X86PDPTUnmap → Fl4Spec.invocationType slbl = .archInvocationLabel .x64PDPTUnmap)
    (hlO : lbl ≠ fl4_abi.label.X86PDPTMap → lbl ≠ fl4_abi.label.X86PDPTUnmap →
      Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PDPTMap ∧ Fl4Spec.invocationType slbl ≠ .archInvocationLabel .x64PDPTUnmap)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : σ.curThread = ct.bv)
    (htcb : th ct = some .tcb) (hact : OutsideObjects th (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hrun : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.runnable x.tcbState = true)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pc : U64} {r : Nat} (hpc : th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Pdpt ptr mp asid0 va0)) (hpL : ptr ∈ L3)
    (hpa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE &&& 4503599627366400#u64) =
      core.num.U64.wrapping_sub ptr layout.PPTR_BASE)
    (hm0 : mp = true → asid0 ≠ 0#u64) (hmu : mp = true → Vs.UserV va0)
    (hXs : ∀ s' a' σ', SR s' a' σ' → VsRel P (L.mem s') (L.ksb s') σ' → PtRel L4 L3 L2 L1 (L.mem s') σ' →
      CRel th (L.mem s') σ' G → FinInv th (L.mem s') σ' G → MdbOKV (L.ksb s) (L.mem s') G → KFoot σ σ' →
      VsPostJ th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) (.Pdpt ptr mp asid0 va0) σ σ' →
      X s' a' σ')
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hext : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
      ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
        CapRel vc vc' ∧ excaps = (vc', xsl) :: rest ∧
        ∀ p' asid', vc = .Pml4 p' true asid' → asid' ≠ 0#u64 ∧ asid'.val < 2 ^ 20)
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    DecOKMQX (L := L) arI Q X s ar σ lbl length (cslotAddr (pc.bv, idx)) (.Pdpt ptr mp asid0 va0) blk call don fp
      buf extra slbl (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
  have hCR0 := hCR
  obtain ⟨hSt, hSV, -, -, -⟩ := hCR0
  have hfe : EncWf (.Pdpt ptr mp asid0 va0) := by
    have h := hcap; rw [capAt_words] at h; exact decode_encWf h
  obtain ⟨xct, hkt0, -⟩ := hSt.tcb ct htcb
  have hkt : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt0
  have hcur' : ct.bv = σ.curThread := hcur.symm
  have hst1 : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), Notif.stsAct (Notif.updK σ ct.bv (.tcb { xct with tcbState := .restart })) ct.bv)}, False) := by
    rw [hcur]; exact Notif.setThreadState_eq .restart hkt0
  have hAs : AbsSlot th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  unfold DecOKMQX syscall.decode_invocation
  rw [hct]; simp only [bind_ok]
  have hspec : specDec fp slbl (args.map UScalar.bv) ci (pc.bv, idx) (.Pdpt ptr mp asid0 va0) excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec (Fl4Spec.archDecodeInvocation (Z := Unit) slbl
          (args.map UScalar.bv) ci (pc.bv, idx) (.pdPointerTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none))
          excaps)) := rfl
  rw [hspec]
  unfold vspace.decode
  rw [hct]; simp only [bind_ok]
  have hne : ¬ fl4_abi.label.X86PDPTMap = fl4_abi.label.X86PDPTUnmap := by
    unfold fl4_abi.label.X86PDPTMap fl4_abi.label.X86PDPTUnmap; decide
  by_cases hm : lbl = fl4_abi.label.X86PDPTMap
  · subst hm
    have hl := hlM rfl
    rcases hext with ⟨hex, rfl⟩ | ⟨x, vc, vc', xsl, rest, hex, hcx, hvr, rfl, hvc⟩
    · unfold vspace.decode_table
      simp only [vspace.as_table, bind_ok, hne, ↓reduceIte]
      have htr : ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl (args.map UScalar.bv) ci (pc.bv, idx)
          (.pdPointerTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) []) σ =
          ({(.error .truncatedMessage, σ)}, False) := pdptDecode_trunc hl _ _ _ _ _ (by simp) σ
      cases mp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold vspace.decode_table_map
        rw [hct, hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
      · simp only [↓reduceIte]
        rw [hex]
        simp only [bind_ok, error.truncated, WP.spec_ok]
        exact topMQX_err (⟨_, rfl, rfl, .truncatedMessage, htr, Or.inl trivial⟩) hX0
    refine WP.spec_mono (pdpt_map_rel hHM s ar σ hP hVP hD hPP hPS (fun b hb => hPV b (let ⟨q, hq, i, hi, e⟩ := hb; ⟨q, Or.inl hq, i, hi, e⟩)) hSt hSV hR hPt hS
      ct hct hcur' hkt (hrun _ hkt) htcb hact hPO ptr asid0 va0 mp hpL hfe hpa hpc hidx hl length buf args hlen hargs ci extra
      hex hcx hvr xsl rest hvc hPI) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, hSt', hSV', hR', hPt', hSRq, hF, hL, hK, hMF⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 ((Or.inr ∘ Or.inr) hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inr (Or.inr hms))⟩, Or.inl hMF⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  by_cases hu : lbl = fl4_abi.label.X86PDPTUnmap
  · subst hu
    have hl := hlU rfl
    have hfinR := fin_iff_of hP hCR hFI hAs hcap (Or.inl ⟨trivial, rfl⟩) rfl (by simp)
      (fun h => by
        have : Fl4Spec.GenObjRef.objRef ptr.bv ∈ Fl4Spec.genObjRefs (absCap (.Pdpt ptr mp asid0 va0)) :=
          Set.mem_union_left _ (Set.mem_union_left _ ⟨ptr.bv, by simp [absCap, Fl4Spec.objRefs, Fl4Spec.aobjRef], rfl⟩)
        rw [h] at this; exact this)
    refine WP.spec_mono (pdpt_unmap_rel hHU s ar σ hP hVP hD hPP hPS (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inl hq, i, hi, e⟩) (fun b ⟨q, hq, i, hi, e⟩ => hPV b ⟨q, Or.inr (Or.inl hq), i, hi, e⟩) hPI hSt hSV hR hPt hS ct hct hcur' hkt (hrun _ hkt) htcb
      hact hPO ptr asid0 va0 mp hpL hfe hm0 hmu hpc hidx hcap hl length buf (args.map UScalar.bv) ci extra excaps
      (is_final_eq s _) hfinR) ?_
    rintro res (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, iv, σ', hdec, hms, ⟨hSRq, hSt', hSV', hR', hPt'⟩, hF, hL, hK, hfn, hUT⟩)
    · exact topMQX_err (⟨e, h1, h2, e', hdec, he⟩) (by rw [h2, h2a]; exact hX0)
    · exact ⟨topMX_of_lift2 ⟨iv, hdec, _, hst1, _, perf_tbl_mem blk call don hst1 ((Or.inr ∘ Or.inr) hms),
        (fun h3 => ⟨⟨th, G, Or.inl ⟨h1, [], rfl⟩, hP, h3⟩, hXs _ _ _ hSRq hR' hPt' h3.1 h3.2.1 h3.2.2 hK ⟨hF, hL, Or.inl ⟨iv, Or.inr (Or.inr (Or.inr hms))⟩, VsOpF.unmapTab ⟨hUT, hfn⟩⟩⟩)
        (crelM_after hCR hFI hMO hcap hSt' hSV' hF hL hK rfl)⟩, Or.inr (hQ _ _ _ hSRq)⟩
  obtain ⟨o1, o2⟩ := hlO hm hu
  unfold vspace.decode_table
  simp only [vspace.as_table, bind_ok, hm, hu, ↓reduceIte, error.illegal, WP.spec_ok]
  refine topMQX_err (⟨_, rfl, rfl, .illegalOperation, ?_, Or.inl trivial⟩) hX0
  show ExceptT.run (Fl4Spec.decodePdptInvocation (Z := Unit) slbl (args.map UScalar.bv) (pc.bv, idx)
    (.pdPointerTableCap ptr.bv (if mp then some (asid0.bv, va0.bv) else none)) excaps) σ = _
  unfold Fl4Spec.decodePdptInvocation; dsimp only
  rw [if_neg o1, if_neg o2]; rfl

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets}
variable {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- A native table cap that is operated on through the native table decoder. -/
private def NativeTableCap : capability.Cap → Prop
  | .PageTable .. | .PageDirectory .. | .Pdpt .. => True
  | _ => False

private theorem tableCapOfShape {c c' : capability.Cap} (hc : NativeTableCap c)
    (h : shape c' = shape c) : NativeTableCap c' := by
  cases c <;> try exact False.elim hc
  all_goals cases c' <;> first | exact True.intro | cases h

/-- The architecture objects a native table operation keeps exactly. -/
private def TableGuestObject : Fl4Spec.ArchKernelObj → Prop
  | .vcpu _ | .ept _ _ | .asidPool _ => True
  | _ => False

private theorem tableArchKeepAt {σ' : Fl4Spec.State Unit} {q : U64}
    {old new : Fl4Spec.ArchKernelObj}
    (hOld : σ.kheap q.bv = some (.archObj old))
    (hNew : σ'.kheap q.bv = some (.archObj new))
    (hnO : ¬ TableGuestObject old) (hnN : ¬ TableGuestObject new)
    (hKeep : ArchKeepBut q σ σ')
    (hBack : ∀ o ao, σ'.kheap o = some (.archObj ao) → ∃ ao0, σ.kheap o = some (.archObj ao0)) :
    ∀ o ao, TableGuestObject ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
  intro o ao ha
  by_cases hq : o = q.bv
  · subst o
    rw [hOld, hNew]
    constructor
    · intro e
      cases e
      exact (hnO ha).elim
    · intro e
      cases e
      exact (hnN ha).elim
  · constructor
    · intro hk
      have hu : (⟨o⟩ : U64) ≠ q := fun e => hq (congrArg (fun x : U64 => x.bv) e)
      exact (hKeep ⟨o⟩ ⟨ao, hk⟩ hu).trans hk
    · intro hk
      obtain ⟨ao0, hko⟩ := hBack o ao hk
      have hu : (⟨o⟩ : U64) ≠ q := fun e => hq (congrArg (fun x : U64 => x.bv) e)
      rw [← hKeep ⟨o⟩ ⟨ao0, hko⟩ hu]
      exact hk

private theorem tableArchShrink {σ' : Fl4Spec.State Unit} (hShrink : ArchShr σ σ')
    (hBack : ∀ o ao, σ'.kheap o = some (.archObj ao) → ∃ ao0, σ.kheap o = some (.archObj ao0)) :
    ∀ o ao, TableGuestObject ao →
      (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
  have heq : ∀ x y, EntShr x y → (TableGuestObject x ∨ TableGuestObject y) → y = x := by
    rintro x y (rfl | ⟨_, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩ |
      ⟨_, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl, -⟩) h
    · rfl
    all_goals exact False.elim (h.elim id id)
  intro o ao ha
  constructor
  · intro hk
    obtain ⟨ao', hk', hq⟩ := hShrink.2 o ao hk
    rw [heq _ _ hq (Or.inl ha)] at hk'
    exact hk'
  · intro hk
    obtain ⟨ao0, hk0⟩ := hBack o ao hk
    obtain ⟨ao1, hk1, hq⟩ := hShrink.2 o ao0 hk0
    rw [hk] at hk1
    have e : ao = ao1 := by cases hk1; rfl
    subst ao1
    rw [← heq _ _ hq (Or.inr ha)] at hk0
    exact hk0

private theorem tableSpecFrame {m m' : U64 → U64} {x : U64} {c : capability.Cap}
    {σ' : Fl4Spec.State Unit} (hc : NativeTableCap c) (h : VsOpF m m' x c σ σ')
    (hBack : ∀ o ao, σ'.kheap o = some (.archObj ao) → ∃ ao0, σ.kheap o = some (.archObj ao0)) :
    σ'.archState.x64AsidTable = σ.archState.x64AsidTable ∧
      ∀ o ao, TableGuestObject ao →
        (σ.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
  rcases h with hp3 | hp2 | hp1 | hpA | hpM | hpU | ⟨hU, _⟩
  · obtain ⟨q0, as0, va0, asid, va, pm, j, f, ta, tr, h0, h1, h2, h3, h4, h5, h6,
      hOld, hNew, hKeep, hAt⟩ := hp3
    exact ⟨hAt, tableArchKeepAt hOld hNew id id hKeep hBack⟩
  · obtain ⟨q0, as0, va0, asid, va, pm, i, pd, j, f, ta, tr, h0, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, hOld, hNew, hKeep, hAt⟩ := hp2
    exact ⟨hAt, tableArchKeepAt hOld hNew id id hKeep hBack⟩
  · obtain ⟨q0, as0, va0, asid, va, pm, i, pt3, k, pd, j, f, ta, tr, h0, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, hOld, hNew, hKeep, hAt⟩ := hp1
    exact ⟨hAt, tableArchKeepAt hOld hNew id id hKeep hBack⟩
  · obtain ⟨_, _, _, _, _, _, _, e, -⟩ := hpA
    rw [e] at hc
    exact hc.elim
  · have hF := hpM.1
    cases c <;> first | exact False.elim hF | exact False.elim hc
  · have hF := hpU.1
    cases c <;> first | exact False.elim hF | exact False.elim hc
  · exact ⟨hU.1.1, tableArchShrink hU.1 hBack⟩

/-- The optional additional write region is a native page-table object that
was outside its level set at the selected decode. -/
private def NativeOffTable (Z : XSets) (s : S) (σ : Fl4Spec.State Unit) (q : U64) : Prop :=
  OffFrame (L := L) Z s σ q ∧ ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧
    ∃ ao, σ.kheap q.bv = some (.archObj ao) ∧ Fl4Spec.aaType ao = tabT k

private theorem nativeOff_notGuest {k : Nat} {ao : Fl4Spec.ArchKernelObj}
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (ho : Fl4Spec.aaType ao = tabT k) : ¬ TableGuestObject ao := by
  rcases hk with rfl | rfl | rfl
  · obtain ⟨f, rfl⟩ := tabT_pt ho
    exact id
  · obtain ⟨f, rfl⟩ := tabT_pd ho
    exact id
  · obtain ⟨f, rfl⟩ := tabT_pdpt ho
    exact id

set_option maxHeartbeats 12000000 in
/-- Reconstruct the VM state after the selected table operation, including
the additional table frame on the off-set Unmap path. -/
private theorem VmEptState.nativeTablePost
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {c : capability.Cap} (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c)
    (hTable : NativeTableCap c)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {O L3' L2' L1' : Set U64}
    (hOld : XTopAt (L := L) AR Z s' a' σ')
    (hX' : XTopAt (L := L) AR (Z.mv Z.G (Z.P, Z.L4, L3', L2', L1')) s' a' σ')
    (hW0 : P1.WritesIn st s s' (fun b => VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW O b))
    (hS : ∀ q ∈ O, NativeOffTable (L := L) Z s σ q)
    (hGr : Z.L3 ⊆ L3' ∧ Z.L2 ⊆ L2' ∧ Z.L1 ⊆ L1')
    (hC : VCapOK Z.P Z.L4 L3' L2' L1' c)
    (hPost : VsPostJ Z.th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) c σ σ') :
    VEAnyX (L := L) arI AR s' a' σ' := by
  obtain ⟨hSF, hLike, hOpSpec, hOp⟩ := hPost
  have B := J.1.1
  set x := cslotAddr (pc.bv, idx) with hxdef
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
    intro o ho
    rw [e1, stsAct_kheap]
    simp [updK, ho]
  have hct1 : σ1.kheap (L.curW s).bv = some (.tcb { xct with tcbState := .restart }) := by
    rw [e1, stsAct_kheap]
    simp [updK]
  have har1 : σ1.archState = σ.archState := by rw [e1]; unfold stsAct; split <;> rfl
  have F : VsSFr σ1 σ' := vsSFr_of_post hst1 hOpSpec
  have hBack : ∀ o ao, σ'.kheap o = some (.archObj ao) → ∃ ao0, σ.kheap o = some (.archObj ao0) := by
    intro o ao ho
    obtain ⟨ko, hk, -, -, -, -, -, ha⟩ := F.kback o _ ho
    obtain ⟨ao0, rfl⟩ := ha ⟨ao, rfl⟩
    have hne : o ≠ (L.curW s).bv := fun e => by rw [e, hct1] at hk; cases hk
    exact ⟨ao0, by rw [← hk1 _ hne]; exact hk⟩
  obtain ⟨hat, hKeep⟩ := tableSpecFrame hTable hOp hBack
  have harch : ∀ o ao, TableGuestObject ao →
      (σ1.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
    intro o ao ho
    by_cases e : o = (L.curW s).bv
    · rw [e, hct1]
      constructor
      · intro h; cases h
      · intro h
        have hk := (hKeep _ _ ho).mpr h
        rw [hkt] at hk
        cases hk
    · rw [hk1 _ e]
      exact hKeep _ _ ho
  have hat1 : σ'.archState.x64AsidTable = σ1.archState.x64AsidTable := by rw [har1]; exact hat
  have hTable1 : ∀ q ∈ O, ∃ ao, σ1.kheap q.bv = some (.archObj ao) ∧
      Fl4Spec.objBits (.archObj ao) = 12 ∧ ¬ TableGuestObject ao := by
    intro q hq
    obtain ⟨-, k, hk, ao, ho, ht⟩ := hS q hq
    have hne : q.bv ≠ (L.curW s).bv := fun e => by rw [e, hkt] at ho; cases ho
    exact ⟨ao, by rw [hk1 _ hne]; exact ho, objBits_tabT ht, nativeOff_notGuest hk ht⟩
  have hXa : TabsArch O σ1 := by
    intro q hq
    obtain ⟨ao, ho, hb, -⟩ := hTable1 q hq
    exact ⟨(hS q hq).1.1, ao, ho, hb⟩
  have hP := B.xtop.rel.1
  have hact := B.kern.act
  have hF2 : Frame2 (L := L) s s1 (P1.stA (L.curW s)) (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have h := set_thread_state_frame (L := L) s (L.curW s) sched.TS_RESTART (stA_al hP htcb) hact.1
    rw [hs1, WP.spec_ok] at h
    exact h
  have hSS1 : SlotsSame Z.th (L.mem s) (L.mem s1) := by
    have h := set_thread_state_slots (L := L) Z.th hP s (L.curW s) sched.TS_RESTART htcb hact
    rw [hs1, WP.spec_ok] at h
    exact h
  have hkc1 : L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s := by
    have h := set_thread_state_cases (L := L) s (L.curW s) sched.TS_RESTART
    rw [hs1, WP.spec_ok] at h
    rcases h with rfl | rfl <;> simp
  have hks' : L.ksb s' = L.ksb s := hW0.1
  -- the TCBs' state words and the action word, pinned
  have pinS : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s1 (P1.stA t) := by
    intro t ht
    have htT := B.thT t ht
    obtain ⟨y1, hk1, hR1⟩ := B1.xtop.ipc.tcb t htT
    obtain ⟨y, hky, hRy⟩ := hOld.ipc.tcb t htT
    obtain ⟨y', hy', hc⟩ := F.tcbF hk1
    rw [hky] at hy'; cases hy'
    have h1 : (L.mem s' (tStA t)).val = (L.mem s1 (tStA t)).val := by rw [hRy.st, hR1.st, hc.st]
    rw [stA_tStA]; exact UScalar.eq_of_val_eq h1
  have pinA : L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) =
      L.mem s1 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have a1 := B1.xtop.fin.1.1.1.act
    have a2 := hOld.fin.1.1.1.act
    rw [F.act] at a2
    have e := Sched.ActRel.det a2 a1
    obtain ⟨Q, R, hc, -⟩ := B.xtop.fin.1.1.1.lists
    unfold nodeW at e
    rw [P1.nodeAt_of_ksb hks', P1.nodeAt_of_ksb hkc1.1, ← hc.cur] at e
    exact e
  -- the slots
  have hSlot : ∀ y, IsSlot Z.th y → L.mem s' (wordOf y 16#u64) = L.mem s1 (wordOf y 16#u64) ∧
      L.mem s' (wordOf y 24#u64) = L.mem s1 (wordOf y 24#u64) ∧
      (y ≠ cslotAddr (pc.bv, idx) → L.mem s' y = L.mem s1 y ∧ L.mem s' (wordOf y 8#u64) = L.mem s1 (wordOf y 8#u64)) := by
    intro y hy
    obtain ⟨a0, a8, a16, a24⟩ := hSS1 y hy
    obtain ⟨b16, b24, bx⟩ := hSF y hy
    exact ⟨by rw [b16, a16], by rw [b24, a24], fun hne => ⟨by rw [(bx hne).1, a0], by rw [(bx hne).2, a8]⟩⟩
  -- FL4's writes after the restart
  have hW : P1.WritesIn st s1 s' (fun b => VsXW Z (L.ksb s1) (cslotAddr (pc.bv, idx)) b ∨ PtW O b) := by
    refine ⟨hks'.trans hkc1.1.symm, hW0.2.1.trans hkc1.2.symm, fun b hb hn => ?_⟩
    have hslw : ∀ y, IsSlot Z.th y → ∀ k : U64, Off k → b = wordOf y k → L.mem s' b = L.mem s1 b := by
      intro y hy k hk e
      subst e
      obtain ⟨h16, h24, hne⟩ := hSlot y hy
      rcases hk with rfl | rfl | rfl | rfl
      · by_cases ex : y = cslotAddr (pc.bv, idx)
        · exact (hn (Or.inl (Or.inr (Or.inl (by rw [wordOf_zero, ex]))))).elim
        · rw [wordOf_zero]; exact (hne ex).1
      · by_cases ex : y = cslotAddr (pc.bv, idx)
        · exact (hn (Or.inl (Or.inr (Or.inr (by rw [ex]))))).elim
        · exact (hne ex).2
      · exact h16
      · exact h24
    by_cases hb0 : VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW O b
    · rcases hb0 with (⟨y, hy, e | e⟩ | ⟨y, k, hy, hk, e⟩ | hpt | hvw | ⟨t, ht, e⟩ | e) | hqw
      · exact hslw y hy 0#u64 (Or.inl rfl) (by rw [wordOf_zero]; exact e)
      · exact hslw y hy 8#u64 (Or.inr (Or.inl rfl)) e
      · exact hslw y hy k hk e
      · exact (hn (Or.inl (Or.inl (Or.inl hpt)))).elim
      · exact (hn (Or.inl (Or.inl (Or.inr (by rw [hkc1.1]; exact hvw))))).elim
      · subst e; exact pinS t ht
      · subst e; exact pinA
      · exact (hn (Or.inr hqw)).elim
    · have e0 : L.mem s' b = L.mem s b := hW0.2.2 b hb hb0
      have e1 : L.mem s1 b = L.mem s b := hF2 b hb (fun e => hb0 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨L.curW s, htcb, UScalar.eq_of_val_eq e⟩))))))) (fun e => hb0 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (UScalar.eq_of_val_eq e))))))))
      rw [e0, e1]
  -- the invoked slot's cap
  have hcv0 : capV (L.mem s) (cslotAddr (pc.bv, idx)) = c := capV_of_capAt hc
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hcv1 : capV (L.mem s1) (cslotAddr (pc.bv, idx)) = c := by rw [hSS1.capV hA.isSlot]; exact hcv0
  have hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pc.bv, idx) → capV (L.mem s') y = capV (L.mem s1) y := by
    intro y hy hne
    obtain ⟨-, -, h⟩ := hSlot y hy
    unfold capV; rw [(h hne).1, (h hne).2]
  have Ap : VsApart (L := L) Z H Cs s1 := ⟨B1.scOut⟩
  have hvc : VsSlotsW Z.th Z.P Z.L4 L3' L2' L1' (L.mem s') := by
    intro y hy
    by_cases e : y = x
    · rw [e]
      exact (hLike.2 _ _ _ _ _ hC).toW
    · rw [hcap y hy e]
      exact (B1.vsc y hy).mono subset_rfl subset_rfl hGr.1 hGr.2.1 hGr.2.2
  have hvn : Z.vx = ∅ → VsNamed Z.th (L.mem s') (L.ksb s') := fun hvx => by
    obtain ⟨hPl, ⟨-, -, hML, -, hMI⟩, hFI0, -⟩ := B.xtop.rel
    have hR' : VsRel Z.P (L.mem s') (L.ksb s) σ' := by rw [← hks']; exact hOld.fin.2.1
    have h := (B.carry.vsNamed hvx).ofOpF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1 B.xtop.fin.2.2.2.1 B.xtop.fin.1.2.pt
      hR' hOld.fin.2.2.1 hA.isSlot hcv0 hSF hOp (fun hf hk => by
        have hk' : Vs.VKey c ≠ none := by rw [← hcv0]; exact hk
        have hnz : NeedsFin c ∧ isZb c = false := by
          cases c <;> first | exact absurd rfl hk' | exact ⟨Or.inl ⟨trivial, rfl⟩, rfl⟩
        have hx0 : capV (L.mem s) x ≠ .Null := fun e => hk (by rw [e]; rfl)
        exact Vs.huq_of_finF hPl hML hMI hFI0 ((hML.members _).2 ⟨hA.isSlot, _, capAt_capV _ _, hx0⟩)
          (by rw [hcv0]; exact hnz.1) (by rw [hcv0]; exact hnz.2) hf hk)
    rw [hks']
    exact h
  have hShape : shape (capV (L.mem s') x) = shape (capV (L.mem s1) x) := by
    rw [hcv1]; exact hLike.1.1
  have hPostC : NativeTableCap (capV (L.mem s') x) := tableCapOfShape hTable hLike.1.1
  have hNu : isUt c = false := by cases c <;> (first | rfl | exact hTable.elim)
  have B' := B1.vsStepJXB Ap hpc hidx hXa hX' F hW hcap hShape (by rw [hcv1]; exact hLike.1.2.1)
    (by rw [hcv1]; exact hNu) (fun y hy => ⟨(hSlot y hy).1, (hSlot y hy).2.1⟩) hvc hGr hvn
  have sw : ∀ b, (b = x ∨ b = wordOf x 8#u64) → SlotWd Z.th b := by
    rintro b (rfl | rfl)
    · exact ⟨x, hA.isSlot, 0#u64, Or.inl rfl, by rw [wordOf_zero]⟩
    · exact ⟨x, hA.isSlot, 8#u64, Or.inr (Or.inl rfl), rfl⟩
  let W := fun b => VsXW Z (L.ksb s1) x b ∨ PtW O b
  have hOffW : ∀ b, PtW O b → ∃ q ∈ O, q.val ≤ b.val ∧ b.val + 8 ≤ q.val + 4096 :=
    fun b hb => by
      obtain ⟨q, hq, -, -, -, -, h1, h2, -⟩ := tabW_val hXa hb
      exact ⟨q, hq, h1, h2⟩
  have nV : ∀ u ∈ V, ∀ b, W b → b.val < u.val ∨ u.val + 32768 ≤ b.val := by
    intro u hu b hb
    rcases hb with (hb | hb) | hb
    · obtain ⟨vx, hvx⟩ := Cv1.vm.spec u hu
      have := B1.vsW_apart (t := u) (n := 32768) (fun o ko hk hne => Cv1.vm.sep u hu o ko hk hne) (Cv1.vm.ks u hu)
        (fun q hq e => by
          obtain ⟨ao, hk, -, -, hnv⟩ := B1.vsFrSpec hq
          rw [e, hvx] at hk; cases hk; exact hnv vx rfl) hb
      omega
    · exact B1.slotWd_vcpu Cv1.vm (sw b hb) u hu
    · obtain ⟨q, hq, hb1, hb2⟩ := hOffW b hb
      obtain ⟨ao, hqk, hb12, hnq⟩ := hTable1 q hq
      obtain ⟨vx, hvx⟩ := Cv1.vm.spec u hu
      have hne : q.bv ≠ u.bv := fun e => by
        rw [e, hvx] at hqk
        cases hqk
        exact hnq trivial
      have e := Cv1.vm.sep u hu q.bv (.archObj ao) hqk hne
      unfold VcpuApart at e
      rw [hb12] at e
      have hval : q.bv.toNat = q.val := rfl
      rw [hval] at e
      omega
  have nX : ∀ b, W b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht
    rcases hb with (hb | hb) | hb
    · obtain ⟨es, hxe, -⟩ := C1.rel.obj t ht
      have := B1.vsW_apart (t := t) (n := 4096) (fun o ko hk hne => C1.sep t ht o ko hk hne) (C1.ks t ht)
        (fun q hq e => by
          obtain ⟨ao, hk, -, hne, -⟩ := B1.vsFrSpec hq
          rw [e, hxe] at hk; cases hk; exact hne _ es rfl) hb
      omega
    · exact JAtZB.slotWd_ept B1 C1 b (sw b hb) t ht
    · obtain ⟨q, hq, hb1, hb2⟩ := hOffW b hb
      obtain ⟨ao, hqk, hb12, hnq⟩ := hTable1 q hq
      obtain ⟨es, hqe, -⟩ := C1.rel.obj t ht
      have hne : q.bv ≠ t.bv := fun e => by
        rw [e, hqe] at hqk
        cases hqk
        exact hnq trivial
      have e := C1.sep t ht q.bv (.archObj ao) hqk hne
      unfold EptApart at e
      rw [hb12] at e
      have hval : q.bv.toNat = q.val := rfl
      rw [hval] at e
      omega
  have hv : VKeep (L := L) Z.th s1 s' := by
    intro t ht
    have htT := B1.thT t ht
    obtain ⟨Q, R0, hcq, -⟩ := B1.xtop.fin.1.1.1.lists
    have hT := hcq.tcbs
    have ev := tVcpuA_val hT htT
    refine hW.mem_eq (tVcpuA_aligned hT htT) fun hb => ?_
    rcases hb with (hb | hb) | hb
    · have hP1 := B1.xtop.fin.1.2
      have hO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s1 σ1 (tVcpuA t) :=
        Or.inr (Or.inr (Or.inl ⟨t, htT, by omega, by omega⟩))
      have hvo : VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s1) (tVcpuA t) := by
        rcases hb with ⟨q, hq, i, hi, e⟩ | h
        · rw [e]; exact table_vobj hP1.pt hq hi _
        · exact vsWrite_vobj hP1.vs h
      exact hP1.disj _ hO hvo
    · exact B1.slotWd_tcb (sw _ hb) ht (by omega) (by omega) rfl
    · have h := B1.tabObjW hXa hb (B1.zH.1 t htT) (fun _ e => by cases e)
      simp only [P1.HKind.bits] at h
      omega
  have hh : ∀ b, W b → b ≠ P1.vHeadA st s1 := by
    intro b hb
    rcases hb with (hb | hb) | hb
    · exact B1.vsW_head hb
    · exact B1.slotWd_head (sw b hb)
    · intro e
      obtain ⟨q, hq, hb1, hb2⟩ := hOffW b hb
      have hhead : b.val = (L.ksb s).val + 80 := by
        rw [e, P1.vHeadA, vHead_val B1.kern.ksbFit, hkc1.1]
      exact ((hS q hq).1.2 b hb1 (by omega)).1
        (Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩))
  have hvk : ∀ u ∈ V, σ'.kheap u.bv = σ1.kheap u.bv := by
    intro u hu
    obtain ⟨v, h⟩ := Cv1.vm.spec u hu
    exact ((harch u.bv (.vcpu v) trivial).mp h).trans h.symm
  have hrv : ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ1.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM := fun o x' ho hx => by
    rcases F.kh o with e | ⟨a0, a1, -, h1, -⟩ | ⟨r', cs0, cs1, -, h1⟩ | ⟨y0, y1, h0, h1, hco⟩
    · exact ⟨x', by rw [← e]; exact ho, hx⟩
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho
    · rw [h1] at ho; cases ho; exact ⟨y0, h0, by rw [← hco.1]; exact hx⟩
  have hnv : ∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
      σ1.kheap p = some (.archObj (.vcpu vs)) := fun o v => (harch o (.vcpu v) trivial).mpr
  have hsz : ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ1.kheap o = some ko ∧
      Fl4Spec.objBits ko' = Fl4Spec.objBits ko := by
    intro o ko' ho
    obtain ⟨ko, hk, ht⟩ := F.ksz o ko' ho
    exact ⟨ko, hk, (objBits_of_aType ht).symm⟩
  have hcs' : ∀ y, IsSlot Z.th y → capV (L.mem s') y = capV (L.mem s1) y ∨
      (shape (capV (L.mem s') y) = shape (capV (L.mem s1) y) ∧ VcpuCapV V (capV (L.mem s') y) ∧
        ∀ f l o, capV (L.mem s') y ≠ .IoPort f l o) := by
    intro y hy
    by_cases e : y = x
    · subst y
      refine Or.inr ⟨hShape, ?_⟩
      generalize e' : capV (L.mem s') x = cx at hPostC ⊢
      cases cx <;> first | exact False.elim hPostC | exact ⟨trivial, fun _ _ _ e => by cases e⟩
    · exact Or.inl (hcap y hy e)
  have Cv' := Cv1.ofNativeTableWrites B1 B' hW hcs' nV hh hv hvk hsz hrv hnv
  have hEptSlot : EptSlotStep Z.th Z.th (L.mem s1) (L.mem s') := by
    intro t ht
    have h := cnode_slot_ne_tcb B1.xtop.rel.1 hpc hidx ht 5 (by decide)
    exact Or.inr (Or.inr ⟨ht, hcap _ (isSlot_eptSlot ht) h.symm⟩)
  have hck : ∀ y, IsSlot Z.th y → ∀ p l a v mm, capV (L.mem s1) y = .Ept p l mm a v →
      capV (L.mem s') y = .Ept p l mm a v := by
    intro y hy p l a v mm h
    have hne : y ≠ x := by
      intro e
      rw [e, hcv1] at h
      rw [h] at hTable
      exact hTable.elim
    exact (hcap y hy hne).trans h
  have hcb : ∀ y, IsSlot Z.th y → ∀ p l a v mm, capV (L.mem s') y = .Ept p l mm a v →
      capV (L.mem s1) y = .Ept p l mm a v := by
    intro y hy p l a v mm h
    have hne : y ≠ x := by
      intro e
      rw [← e, h] at hPostC
      exact hPostC.elim
    exact (hcap y hy hne).symm.trans h
  have hpools : ∀ hi lo e, PoolAt σ' hi lo e → PoolAt σ1 hi lo e := by
    rintro hi lo e ⟨pool, f, htab, hpool, hent⟩
    exact ⟨pool, f, by rw [← hat1]; exact htab, (harch pool (.asidPool f) trivial).mpr hpool, hent⟩
  have hepts : ∀ o l es, σ'.kheap o = some (.archObj (.ept l es)) →
      σ1.kheap o = some (.archObj (.ept l es)) := fun o l es => (harch o (.ept l es) trivial).mpr
  have hnm := C1.named.frameA hat1 (fun hi lo e he _ => hpools hi lo e he) hepts
    (fun y p l a v hy h _ => ⟨y, hy, hck y hy p l a v true h⟩)
    (fun y p l mm a v hy h => ⟨y, hy, hcb y hy p l a v mm h⟩)
    (fun _ _ _ _ _ _ y p l a v hy _ hl h => ⟨y, l, a, v, hy, hl, hck y hy p l a v true h⟩)
  have hEx : JExtEpt (L := L) X Z.th s' := by
    refine ⟨fun y hy => ?_, ⟨fun y hy p l a v h => C1.exte.vtop.1 y hy p l a v (hcb y hy p l a v true h), ?_⟩,
      fun y hy p l a v h => C1.exte.anz y hy p l a v (hcb y hy p l a v true h)⟩
    · by_cases e : y = x
      · rw [e]
        generalize e' : capV (L.mem s') x = cx at hPostC ⊢
        cases cx <;> first | exact False.elim hPostC | trivial
      · rw [hcap y hy e]; exact C1.exte.cap y hy
    · intro y hy p sz r d a v h
      by_cases e : y = x
      · rw [← e, h] at hPostC
        exact hPostC.elim
      · rw [hcap y hy e] at h
        exact C1.exte.vtop.2 y hy p sz r d a v h
  have J' : VmEptState (L := L) arI V X XL AR (Z.mv Z.G (Z.P, Z.L4, L3', L2', L1')) H Cs Ac Lst1 D s' a' σ' := by
    refine ⟨⟨B', Cv'⟩, C1.frame hW nX
      (fun y hy p l a v mm h => ⟨hy, hcb y hy p l a v mm h⟩) hEx
      (fun t ht => ?_) (fun o l es h => ⟨l, es, hepts o l es h⟩)
      (fun e ⟨hi, p, f, lo, htab, hk, hl⟩ => (hpools hi lo e ⟨p, f, htab, hk, hl⟩).guest)
      hsz hEptSlot hnm⟩
    obtain ⟨es, hk, -⟩ := C1.rel.obj t ht
    exact ((harch t.bv (.ept (XL t) es) trivial).mp hk).trans hk.symm
  exact J'.anyX arI


private theorem nativeTableTop {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hFin : FinXR (L := L) AR Z s' a' σ') (hkb : L.ksb s' = L.ksb s)
    (hCR : CRel Z.th (L.mem s') σ' Z.G) (hFI : FinInv Z.th (L.mem s') σ' Z.G)
    (hMO : MdbOKV (L.ksb s) (L.mem s') Z.G) :
    XTopAt (L := L) AR Z s' a' σ' := by
  obtain ⟨hFin, ⟨_, hPl, -, -, hDR, -, hIA, hSA⟩, hE⟩ := hFin
  obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFin
  exact ⟨hFin, ⟨hPl, hCR, hFI, hDR, by rw [hkb]; exact hMO, hIA, hSA⟩,
    IpcRel.of hNt hEp (sched_sc hSch), hE⟩

private def SelectedTablePost (Z : XSets) (slot : U64) (c : capability.Cap)
    (s0 : S) (a0 : A) (σ0 : Fl4Spec.State Unit) (s' : S) (a' : A) (σ' : Fl4Spec.State Unit) : Prop :=
  (s' = s0 ∧ a' = a0 ∧ σ' = σ0) ∨
  (P1.WritesIn st s0 s' (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s0) ∧
    VsPostJ Z.th (L.mem s0) (L.mem s') slot c σ0 σ' ∧
    CRel Z.th (L.mem s') σ' Z.G ∧ FinInv Z.th (L.mem s') σ' Z.G ∧
    MdbOKV (L.ksb s0) (L.mem s') Z.G)

private theorem VmEptState.nativeTableTracked
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {c : capability.Cap} (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c)
    (hTable : NativeTableCap c) (hC : VCapOK Z.P Z.L4 Z.L3 Z.L2 Z.L1 c)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hF : FinXR (L := L) AR Z s' a' σ' ∧
      SelectedTablePost (L := L) Z (cslotAddr (pc.bv, idx)) c s a σ s' a' σ') :
    VEAnyX (L := L) arI AR s' a' σ' := by
  obtain ⟨hFin, hF⟩ := hF
  rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨hW, hPost, hCR, hFI, hMO⟩
  · exact J.anyX arI
  have hX := nativeTableTop hFin hW.1 hCR hFI hMO
  exact J.nativeTablePost hni hpc hidx hc hTable hX hX
    (O := ∅) (hW.mono fun _ hb => Or.inl hb) (fun _ he => he.elim)
    ⟨subset_rfl, subset_rfl, subset_rfl⟩ hC hPost

private theorem VmEptState.nativeTableOff
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} {c : capability.Cap} {q : U64}
    (hTable : NativeTableCap c) (hOff : NativeOffTable (L := L) Z s σ q)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hF : FinXR (L := L) AR Z s' a' σ' ∧
      VsJPostO (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.G pc r idx c q s a σ s' a' σ') :
    VEAnyX (L := L) arI AR s' a' σ' := by
  obtain ⟨hFin, hF⟩ := hF
  rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨hW, hpc, hidx, hc, _, hPost, hCR, hFI, hMO, hz, he⟩
  · exact J.anyX arI
  have B := J.1.1
  have hX := nativeTableTop hFin hW.1 hCR hFI hMO
  obtain ⟨W3, W2, W1, hk3, hk2, hk1, hqW, hok⟩ := TabEmptied.split he
  obtain ⟨s1, σ1, Lst1, hs1, hst1, J1⟩ := J.restart hni
  have hct := P1.cur_thread_ok (L := L) s
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have hσ1 : σ1 = stsAct (updK σ (L.curW s).bv (.tcb {xct with tcbState := .restart})) (L.curW s).bv := by
    have h := hst1
    rw [hcur, Notif.setThreadState_eq .restart hkt] at h
    have e := congrArg (fun z => ((), σ1) ∈ z.1) h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at e
    exact of_eq_true e
  have F := vsSFr_of_post hst1 hPost.2.2.1
  have hscB : ∀ p y n, σ'.kheap p = some (.schedContext y n) → σ.kheap p = some (.schedContext y n) := by
    intro p y n hk
    have h1 : σ1.kheap p = some (.schedContext y n) :=
      (F.look (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)).1 hk
    rw [hσ1, stsAct_kheap] at h1
    by_cases e : p = (L.curW s).bv
    · subst p; simp [updK] at h1
    · simpa [updK, e] using h1
  have hfr' : ∀ q', (q' ∈ W3 ∨ q' ∈ W2 ∨ q' ∈ W1) → ∀ b : U64, q'.val ≤ b.val → b.val < q'.val + 4096 →
      ¬ OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s' σ' b ∧
      ¬ VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s') b ∧
      ∀ p k, Z.th p = some k → ¬ (p.val ≤ b.val ∧ b.val < p.val + objSize k) := by
    intro q' hq' b h1 h2
    obtain rfl := hqW q' hq'
    obtain ⟨n1, n2, n3⟩ := hOff.1.2 b h1 h2
    exact ⟨fun e => n1 (Vs.OObj.back hW.1 hscB e), by rw [hW.1]; exact n2, n3⟩
  have hX' := hX.addTab hk3 hk2 hk1 (fun q' h => by rw [hqW q' h]; exact hOff.1.1)
    (fun q' h i hi => by rw [hqW q' h]; exact hz i hi) hfr'
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hC := B.vsc _ hA.isSlot
  rw [capV_of_capAt hc] at hC
  refine J.nativeTablePost hni hpc hidx hc hTable hX hX' hW ?_
    ⟨Set.subset_union_left, Set.subset_union_left, Set.subset_union_left⟩ (hok _ _ _ _ _ hC) hPost
  intro q' hq'
  rwa [Set.mem_singleton_iff.1 hq']

private theorem nativeTableExtra
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {extra : Array obj.Slot 3#usize} {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (hE : ExtraOK Z.th (L.mem s) extra exs) :
    (vspace.extra extra 0#usize = ok none ∧ exs = []) ∨
      ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
        CapRel vc vc' ∧ exs = (vc', xsl) :: rest ∧
        ∀ p' asid', vc = .Pml4 p' true asid' → asid' ≠ 0#u64 ∧ asid'.val < 2 ^ 20 := by
  rcases ExtraOK.relS J.xtop.rel.1 hE with ⟨hz, he⟩ | ⟨hnz, p, r, i, rest, hp, hi, he, hex⟩
  · left
    exact ⟨by rw [vsExtra_at extra 0#usize (by decide) _ (exAt_idx0 extra), hz, if_pos rfl], he⟩
  · right
    have hA : AbsSlot Z.th (p.bv, i) := ⟨p, rfl, Or.inl (by simpa [hi] using hp)⟩
    obtain ⟨vc, vc', hc, hRel, hAbs⟩ := J.xtop.rel.2.1.1.abs_cap hA
    rw [← he] at hc
    rw [capV_of_capAt hc] at hex
    refine ⟨_, vc, vc', (p.bv, i), rest, ?_, hc, hRel, ?_, ?_⟩
    · rw [vsExtra_at extra 0#usize (by decide) _ (exAt_idx0 extra), if_neg hnz]
    · rw [hRel.2] at hex
      exact hex
    · intro p' asid' h
      have hS : IsSlot Z.th (exAt extra 0) := by rw [he]; exact hA.isSlot
      have hV := J.vsc _ hS
      rw [capV_of_capAt hc, h] at hV
      exact hV.2.2 rfl

private theorem nativeTableToDisp {MR : A → Fl4Spec.MachineState → Prop}
    {on rc : Fl4Spec.ObjRef → Bool} {blk call don fp : Bool} {lbl : U64}
    {args : List Fl4Spec.Data} {ci : Fl4Spec.CapRef} {sl : Fl4Spec.CslotPtr} {c : capability.Cap}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)} {buffer : Option Fl4Spec.ObjRef}
    {Y : S → A → Fl4Spec.State Unit → Prop} {res : core.result.Result Unit error.Exc × S × A}
    (hTable : NativeTableCap c)
    (frame : ∀ s' a' σ', Y s' a' σ' → VEAnyX (L := L) arI AR s' a' σ')
    (h : TopPostDMX (L := L) Y σ blk call don (specDec fp lbl.bv args ci sl c exs buffer) s res) :
    VDispPostVEX (L := L) arI AR MR on rc σ blk call don (specDecV fp lbl.bv args ci sl c exs buffer) s res := by
  have hEq : specDecV fp lbl.bv args ci sl c exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base (specDec fp lbl.bv args ci sl c exs buffer) := by
    cases c <;> first | exact False.elim hTable | rfl
  have hc : ∃ ac, absCap c = .archObjectCap ac := by
    cases c <;> first | exact False.elim hTable | exact ⟨_, rfl⟩
  rw [hEq]
  rcases h with ⟨e, he, hs, ⟨e', hm, hRel⟩, hY⟩ | ⟨i, hi, σ1, hst, y, hy, ⟨_, _, hr, -⟩, hY⟩
  · exact Or.inl ⟨e, he, hs, ⟨e', run_liftME_err hm, hRel⟩, frame _ _ _ hY⟩
  · obtain ⟨ac, hac⟩ := hc
    have he : specDec fp lbl.bv args ci sl c exs buffer =
        Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args ci sl ac exs) := by
      unfold specDec Fl4Spec.fl4DecodeInvocation; rw [hac]
    have hspec : Fl4Spec.fl4ArchDecodeInvocation (Z := Unit) lbl.bv args ci sl ac exs =
        Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
          (Fl4Spec.archDecodeInvocation (Z := Unit) lbl.bv args ci sl ac exs) := by
      cases c <;> (try exact False.elim hTable) <;> (simp only [absCap] at hac; cases hac; rfl)
    have hi' := hi
    rw [he] at hi'
    obtain ⟨iv, rfl⟩ := decOut_liftME_inv hi'
    -- a table cap decodes to a ported invocation, which the VM perform does not substitute
    have hns : ¬ Fl4Spec.PerformSubst (.invokeArchObject iv) := by
      have h3 := hi'
      rw [hspec] at h3
      obtain ⟨j, hj⟩ := DecOut.liftME2_inv h3
      cases hj
      exact id
    have hy' : y ∈ ((Fl4Spec.fl4PerformInvocationVF (Z := Unit) on rc blk call don
        (.base (.invokeArchObject iv))).run σ1).1 := by
      rw [VirtF13.fl4PerformInvocationVF_base on rc blk call don _ hns]; exact hy
    refine Or.inr ⟨.base (.invokeArchObject iv), ?_, σ1, hst, y, hy', Or.inl ?_⟩
    · exact hi.liftME
    · rcases hr with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact ⟨h1, h2, frame _ _ _ hY⟩
      · exact (NoPre.perform_noErr blk call don (.invokeArchObject iv) (fun h => h) σ1 y hy () h2).elim

set_option maxHeartbeats 12000000 in
/-- The selected native page table decoder on a VM state, for every label.
A mapped table outside its tracking set enters that set only after the checked
Unmap empties the concrete and abstract tables.
[J] The selected cap read, entered current thread and matched syscall arguments.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativePageTable
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.PageTable ptr mp asid0 va0))
    {lbl ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) extra excaps)
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.PageTable ptr mp asid0 va0)
      blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) (.PageTable ptr mp asid0 va0) excaps buffer) s res ⦄ := by
  have B := J.1.1
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have hrun := B.curRun.run hni
  have hkt' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have htcb := (B.xtop.curTcb hcur).1
  have hact := B.kern.act
  obtain ⟨hlM, hlU, hlO⟩ := pt_label lbl
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hw := B.vsc _ hA.isSlot
  rw [capV_of_capAt hcap] at hw
  have hext := nativeTableExtra B hE
  by_cases hIn : ptr ∈ Z.L1
  · have hok := hw.okTab hIn
    let tPost := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR
      (L.ksb s) σ s' a' σ' ∧
      SelectedTablePost (L := L) Z (cslotAddr (pc.bv, idx)) (.PageTable ptr mp asid0 va0) s a σ s' a' σ'
    have hD := selected_page_table_core arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
      (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
        (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s))
      (Q := fun s' => P1.WritesIn st s s' (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s))
      (fun _ _ _ h => h.2.mono fun _ hw => hw.toW) (X := tPost)
      ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
      ((vsPtMapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ((vsPtUnmapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ⟨hS, P1.WritesIn.refl _ _⟩ hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt
      lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact hrun args hlen hargs hpc hidx hcap
      hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
      (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hPost =>
        ⟨vs_x_afterT hS hPI hCur hSR hR' hPt' hCR' hFI' hMO' hK,
          Or.inr ⟨hSR.2.mono fun _ h => h.toW, hPost, hCR', hFI', hMO'⟩⟩)
      extra excaps hext blk call don fp ci buffer
    have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
        (.PageTable ptr mp asid0 va0) blk call don fp buf extra lbl.bv
        (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
      refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
      exact WP.spec_mono hD fun _ hr => dom_of_foot hS hr.2
    have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
      (okAll_specDec_pageTable fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr mp asid0 va0 excaps buffer) hDR
      (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
    exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .PageTable ptr mp asid0 va0) trivial
      (fun _ _ _ h => J.nativeTableTracked hni hpc hidx hcap trivial hok h) hp
  · cases mp with
    | false => exact (hIn (hw.1 rfl)).elim
    | true =>
      have hOff := B.stage3OffTabOK _ hA.isSlot
      rw [capV_of_capAt hcap] at hOff
      obtain ⟨hTy, hOff⟩ := hOff hIn
      have hNative : NativeOffTable (L := L) Z s σ ptr := by
        obtain ⟨f, hf⟩ := hTy
        exact ⟨hOff, 1, Or.inl rfl, .pageTable f, hf, rfl⟩
      have hext0 : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
          ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
            CapRel vc vc' ∧ excaps = (vc', xsl) :: rest := by
        rcases hext with h | ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList⟩
      have hm0 := hw.2.2.1
      have hmu := hw.2.2.2
      obtain ⟨hoff, hnS, hno, hWV, hWO⟩ := offFr_of hS hOff.1 hOff.2
      have hD := decode_invocation_page_tableXO arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
        (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
          (fun b => VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (Q := fun s' => P1.WritesIn st s s' (fun b => VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (fun _ _ _ h => h.2.mono fun _ hb => hb.imp_left fun h => h.toW)
        (X := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR (L.ksb s) σ s' a' σ' ∧
          VsJPostO (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.G pc r idx (.PageTable ptr true asid0 va0) ptr s a σ s' a' σ')
        ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
        (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hJ hz1 hz2 =>
          ⟨vs_x_afterTO hS hPI hCur (fun b hb => hb.elim (foot0_not_vs hS) (hWV b)) hSR hR' hPt' hCR' hFI' hMO' hK,
            Or.inr ⟨hSR.2.mono fun _ hb => hb.imp_left fun h => h.toW, hpc, hidx, hcap, rfl, hJ, hCR', hFI', hMO',
              hz1, by simp only [TabEmptied, true_and]; first | exact hz2 | exact ⟨rfl, hz2⟩⟩⟩)
        ((vsPtUnmapHyps_top hRef).foot (s0 := s) (fun _ h => Or.inl h) hS.2.pl) ⟨hS, P1.WritesIn.refl _ _⟩
        hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact
        hrun args hlen hargs hpc hidx hcap rfl hTy hOff.1 hoff hnS (offStable_footPT (fun b h => Or.inr h) hno) hm0 hmu
        extra excaps hext0 blk call don fp ci buffer
      have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
          (.PageTable ptr true asid0 va0) blk call don fp buf extra lbl.bv
          (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
        refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
        exact WP.spec_mono hD fun _ hr => dom_of_footO hS hWO hr.2
      have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
        (okAll_specDec_pageTable fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr true asid0 va0 excaps buffer) hDR
        (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
      exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .PageTable ptr true asid0 va0) trivial
        (fun _ _ _ h => J.nativeTableOff (pc := pc) (r := r) (idx := idx)
          (c := .PageTable ptr true asid0 va0) hni trivial hNative h) hp

set_option maxHeartbeats 12000000 in
/-- The selected native page directory decoder on a VM state, for every label.
A mapped table outside its tracking set enters that set only after the checked
Unmap empties the concrete and abstract tables.
[J] The selected cap read, entered current thread and matched syscall arguments.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativePageDirectory
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.PageDirectory ptr mp asid0 va0))
    {lbl ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) extra excaps)
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.PageDirectory ptr mp asid0 va0)
      blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) (.PageDirectory ptr mp asid0 va0) excaps buffer) s res ⦄ := by
  have B := J.1.1
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have hrun := B.curRun.run hni
  have hkt' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have htcb := (B.xtop.curTcb hcur).1
  have hact := B.kern.act
  obtain ⟨hlM, hlU, hlO⟩ := pd_label lbl
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hw := B.vsc _ hA.isSlot
  rw [capV_of_capAt hcap] at hw
  have hext := nativeTableExtra B hE
  by_cases hIn : ptr ∈ Z.L2
  · have hok := hw.okTab hIn
    let tPost := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR
      (L.ksb s) σ s' a' σ' ∧
      SelectedTablePost (L := L) Z (cslotAddr (pc.bv, idx)) (.PageDirectory ptr mp asid0 va0) s a σ s' a' σ'
    have hD := selected_page_directory_core arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
      (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
        (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s))
      (Q := fun s' => P1.WritesIn st s s' (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s))
      (fun _ _ _ h => h.2.mono fun _ hw => hw.toW) (X := tPost)
      ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
      ((vsPdMapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ((vsPdUnmapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ⟨hS, P1.WritesIn.refl _ _⟩ hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt
      lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact hrun args hlen hargs hpc hidx hcap
      hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
      (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hPost =>
        ⟨vs_x_afterT hS hPI hCur hSR hR' hPt' hCR' hFI' hMO' hK,
          Or.inr ⟨hSR.2.mono fun _ h => h.toW, hPost, hCR', hFI', hMO'⟩⟩)
      extra excaps hext blk call don fp ci buffer
    have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
        (.PageDirectory ptr mp asid0 va0) blk call don fp buf extra lbl.bv
        (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
      refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
      exact WP.spec_mono hD fun _ hr => dom_of_foot hS hr.2
    have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
      (okAll_specDec_pageDirectory fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr mp asid0 va0 excaps buffer) hDR
      (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
    exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .PageDirectory ptr mp asid0 va0) trivial
      (fun _ _ _ h => J.nativeTableTracked hni hpc hidx hcap trivial hok h) hp
  · cases mp with
    | false => exact (hIn (hw.1 rfl)).elim
    | true =>
      have hOff := B.stage3OffTabOK _ hA.isSlot
      rw [capV_of_capAt hcap] at hOff
      obtain ⟨hTy, hOff⟩ := hOff hIn
      have hNative : NativeOffTable (L := L) Z s σ ptr := by
        obtain ⟨f, hf⟩ := hTy
        exact ⟨hOff, 2, Or.inr (Or.inl rfl), .pageDirectory f, hf, rfl⟩
      have hext0 : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
          ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
            CapRel vc vc' ∧ excaps = (vc', xsl) :: rest := by
        rcases hext with h | ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList⟩
      have hm0 := hw.2.2.1
      have hmu := hw.2.2.2
      obtain ⟨hoff, hnS, hno, hWV, hWO⟩ := offFr_of hS hOff.1 hOff.2
      have hD := decode_invocation_page_directoryXO arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
        (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
          (fun b => VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (Q := fun s' => P1.WritesIn st s s' (fun b => VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (fun _ _ _ h => h.2.mono fun _ hb => hb.imp_left fun h => h.toW)
        (X := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR (L.ksb s) σ s' a' σ' ∧
          VsJPostO (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.G pc r idx (.PageDirectory ptr true asid0 va0) ptr s a σ s' a' σ')
        ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
        (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hJ hz1 hz2 =>
          ⟨vs_x_afterTO hS hPI hCur (fun b hb => hb.elim (foot0_not_vs hS) (hWV b)) hSR hR' hPt' hCR' hFI' hMO' hK,
            Or.inr ⟨hSR.2.mono fun _ hb => hb.imp_left fun h => h.toW, hpc, hidx, hcap, rfl, hJ, hCR', hFI', hMO',
              hz1, by simp only [TabEmptied, true_and]; first | exact hz2 | exact ⟨rfl, hz2⟩⟩⟩)
        ((vsPdUnmapHyps_top hRef).foot (s0 := s) (fun _ h => Or.inl h) hS.2.pl) ⟨hS, P1.WritesIn.refl _ _⟩
        hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact
        hrun args hlen hargs hpc hidx hcap rfl hTy hOff.1 hoff hnS (offStable_footPD (fun b h => Or.inr h) hno) hm0 hmu
        extra excaps hext0 blk call don fp ci buffer
      have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
          (.PageDirectory ptr true asid0 va0) blk call don fp buf extra lbl.bv
          (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
        refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
        exact WP.spec_mono hD fun _ hr => dom_of_footO hS hWO hr.2
      have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
        (okAll_specDec_pageDirectory fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr true asid0 va0 excaps buffer) hDR
        (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
      exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .PageDirectory ptr true asid0 va0) trivial
        (fun _ _ _ h => J.nativeTableOff (pc := pc) (r := r) (idx := idx)
          (c := .PageDirectory ptr true asid0 va0) hni trivial hNative h) hp

set_option maxHeartbeats 12000000 in
/-- The selected native PDPT decoder on a VM state, for every label.
A mapped table outside its tracking set enters that set only after the checked
Unmap empties the concrete and abstract tables.
[J] The selected cap read, entered current thread and matched syscall arguments.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativePdpt
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {ptr asid0 va0 : U64} {mp : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Pdpt ptr mp asid0 va0))
    {lbl ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) extra excaps)
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Pdpt ptr mp asid0 va0)
      blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) (.Pdpt ptr mp asid0 va0) excaps buffer) s res ⦄ := by
  have B := J.1.1
  obtain ⟨hS, hR, hPt, hPI, hCur⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have hrun := B.curRun.run hni
  have hkt' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have htcb := (B.xtop.curTcb hcur).1
  have hact := B.kern.act
  obtain ⟨hlM, hlU, hlO⟩ := pdpt_label lbl
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hw := B.vsc _ hA.isSlot
  rw [capV_of_capAt hcap] at hw
  have hext := nativeTableExtra B hE
  by_cases hIn : ptr ∈ Z.L3
  · have hok := hw.okTab hIn
    let tPost := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR
      (L.ksb s) σ s' a' σ' ∧
      SelectedTablePost (L := L) Z (cslotAddr (pc.bv, idx)) (.Pdpt ptr mp asid0 va0) s a σ s' a' σ'
    have hD := selected_pdpt_core arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
      (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
        (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s))
      (Q := fun s' => P1.WritesIn st s s' (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s))
      (fun _ _ _ h => h.2.mono fun _ hw => hw.toW) (X := tPost)
      ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
      ((vsPdptMapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ((vsPdptUnmapHyps_top hRef).foot (s0 := s) (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
      ⟨hS, P1.WritesIn.refl _ _⟩ hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt
      lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact hrun args hlen hargs hpc hidx hcap
      hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
      (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hPost =>
        ⟨vs_x_afterT hS hPI hCur hSR hR' hPt' hCR' hFI' hMO' hK,
          Or.inr ⟨hSR.2.mono fun _ h => h.toW, hPost, hCR', hFI', hMO'⟩⟩)
      extra excaps hext blk call don fp ci buffer
    have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
        (.Pdpt ptr mp asid0 va0) blk call don fp buf extra lbl.bv
        (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
      refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
      exact WP.spec_mono hD fun _ hr => dom_of_foot hS hr.2
    have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
      (okAll_specDec_pdpt fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr mp asid0 va0 excaps buffer) hDR
      (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
    exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .Pdpt ptr mp asid0 va0) trivial
      (fun _ _ _ h => J.nativeTableTracked hni hpc hidx hcap trivial hok h) hp
  · cases mp with
    | false => exact (hIn (hw.1 rfl)).elim
    | true =>
      have hOff := B.stage3OffTabOK _ hA.isSlot
      rw [capV_of_capAt hcap] at hOff
      obtain ⟨hTy, hOff⟩ := hOff hIn
      have hNative : NativeOffTable (L := L) Z s σ ptr := by
        obtain ⟨f, hf⟩ := hTy
        exact ⟨hOff, 3, Or.inr (Or.inr rfl), .pdPointerTable f, hf, rfl⟩
      have hext0 : (vspace.extra extra 0#usize = ok none ∧ excaps = []) ∨
          ∃ x vc vc' xsl rest, vspace.extra extra 0#usize = ok (some x) ∧ capAt (L.mem s) x = ok vc ∧
            CapRel vc vc' ∧ excaps = (vc', xsl) :: rest := by
        rcases hext with h | ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, vc, vc', xsl, rest, hEx, hAt, hRel, hList⟩
      have hm0 := hw.2.2.1
      have hmu := hw.2.2.2
      obtain ⟨hoff, hnS, hno, hWV, hWO⟩ := offFr_of hS hOff.1 hOff.2
      have hD := decode_invocation_pdptXO arI Z.th hS.2.pl s a σ Z.G hCR hFI hMO
        (SR := FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR) s
          (fun b => VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (Q := fun s' => P1.WritesIn st s s' (fun b => VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨ PtW {ptr} b))
        (fun _ _ _ h => h.2.mono fun _ hb => hb.imp_left fun h => h.toW)
        (X := fun s' a' σ' => FinXT (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR (L.ksb s) σ s' a' σ' ∧
          VsJPostO (L := L) Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.G pc r idx (.Pdpt ptr true asid0 va0) ptr s a σ s' a' σ')
        ⟨vs_x0T hS hR hPt hPI hCur hCR hFI hMO, Or.inl ⟨rfl, rfl, rfl⟩⟩
        (fun _ _ _ hSR hR' hPt' hCR' hFI' hMO' hK hJ hz1 hz2 =>
          ⟨vs_x_afterTO hS hPI hCur (fun b hb => hb.elim (foot0_not_vs hS) (hWV b)) hSR hR' hPt' hCR' hFI' hMO' hK,
            Or.inr ⟨hSR.2.mono fun _ hb => hb.imp_left fun h => h.toW, hpc, hidx, hcap, rfl, hJ, hCR', hFI', hMO',
              hz1, by simp only [TabEmptied, true_and]; first | exact hz2 | exact ⟨rfl, hz2⟩⟩⟩)
        ((vsPdptUnmapHyps_top hRef).foot (s0 := s) (fun _ h => Or.inl h) hS.2.pl) ⟨hS, P1.WritesIn.refl _ _⟩
        hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hPI hR hPt lbl lbl.bv hlM hlU hlO len buf ct hct hcur htcb hact
        hrun args hlen hargs hpc hidx hcap rfl hTy hOff.1 hoff hnS (offStable_footPDPT (fun b h => Or.inr h) hno) hm0 hmu
        extra excaps hext0 blk call don fp ci buffer
      have hFrame : DomFrame (L := L) arI s a σ lbl len (cslotAddr (pc.bv, idx))
          (.Pdpt ptr true asid0 va0) blk call don fp buf extra lbl.bv
          (args.map UScalar.bv) ci (pc.bv, idx) excaps buffer := by
        refine ⟨?_, dk_spec_arch ⟨_, rfl⟩ hkt'⟩
        exact WP.spec_mono hD fun _ hr => dom_of_footO hS hWO hr.2
      have hD' := DecOKMX.toXD arI (DecOKMQX.toX arI hD fun _ _ _ h => h) hFrame
        (okAll_specDec_pdpt fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx) ptr true asid0 va0 excaps buffer) hDR
        (fun _ _ _ hx hd => And.intro (FinXT.toXR Z.G B.xtop.esa hIA.dom hx.1 hd) hx.2)
      exact WP.spec_mono hD' fun _ hp => nativeTableToDisp (c := .Pdpt ptr true asid0 va0) trivial
        (fun _ _ _ h => J.nativeTableOff (pc := pc) (r := r) (idx := idx)
          (c := .Pdpt ptr true asid0 va0) hni trivial hNative h) hp


/-- The selected PageTable decode in the ordinary or first-phase syscall prefix. -/
theorem VmEptState.selectedNativePageTableS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {lbl ct cptr len buf p asid va : U64} {mapped : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.PageTable p mapped asid va) ex args exs)
    {MR : A → Fl4Spec.MachineState → Prop}
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.PageTable p mapped asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.PageTable p mapped asid va) exs buffer) s res ⦄ := by
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  have hs := J.selectedNativePageTable hni hRef hpc rfl q.capAt (lbl := lbl) q.current len buf
    (args.map fun x => (⟨x⟩ : U64)) q.length q.words ex exs q.extra (Fl4Spec.toBl cptr.bv) buffer
    (MR := MR) on rc blk call don fp
  rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args] at hs
  exact hs

/-- The selected PageDirectory decode in the ordinary or first-phase syscall prefix. -/
theorem VmEptState.selectedNativePageDirectoryS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {lbl ct cptr len buf p asid va : U64} {mapped : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.PageDirectory p mapped asid va) ex args exs)
    {MR : A → Fl4Spec.MachineState → Prop}
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.PageDirectory p mapped asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.PageDirectory p mapped asid va) exs buffer) s res ⦄ := by
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  have hs := J.selectedNativePageDirectory hni hRef hpc rfl q.capAt (lbl := lbl) q.current len buf
    (args.map fun x => (⟨x⟩ : U64)) q.length q.words ex exs q.extra (Fl4Spec.toBl cptr.bv) buffer
    (MR := MR) on rc blk call don fp
  rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args] at hs
  exact hs

/-- The selected Pdpt decode in the ordinary or first-phase syscall prefix. -/
theorem VmEptState.selectedNativePdptS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {lbl ct cptr len buf p asid va : U64} {mapped : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Pdpt p mapped asid va) ex args exs)
    {MR : A → Fl4Spec.MachineState → Prop}
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Pdpt p mapped asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Pdpt p mapped asid va) exs buffer) s res ⦄ := by
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  have hs := J.selectedNativePdpt hni hRef hpc rfl q.capAt (lbl := lbl) q.current len buf
    (args.map fun x => (⟨x⟩ : U64)) q.length q.words ex exs q.extra (Fl4Spec.toBl cptr.bv) buffer
    (MR := MR) on rc blk call don fp
  rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args] at hs
  exact hs

end

end

end Fl4Proofs.P3
