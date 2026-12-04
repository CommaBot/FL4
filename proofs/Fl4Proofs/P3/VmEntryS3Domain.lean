import Fl4Proofs.P3.DomSched
import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.XTopJointCopyRegs
import Fl4Proofs.P3.JEntryKs

/-! The Domain decoder at the actual selected capability. The shared Domain
trace records only restart and scheduler steps. Replay preserves the VM state
using the paired native footprints. [P] The spec uses one domain. -/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Endp Ipc
noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}

section
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs : Set U64} {a : A}

private theorem JAtZB.domainSchedHead {Ac D : Set U64} {Lst : U64 → List U64}
    {s : S} {σ : Fl4Spec.State Unit} (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {b : U64} (hw : SchW (L := L) Z.T Z.c s b) : b ≠ P1.vHeadA st s := by
  intro e
  subst b
  have hhead : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  rcases hw with ⟨t, ht, hw⟩ | ⟨hb, -, -⟩ | ⟨k, hk, hv⟩
  · have hd := B.kern.hks t _ (B.zH.1 t ht) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at hd
    have hf := tfield3_val (B.ip.e.tcb t ht) hw
    rw [hhead] at hf
    rcases hf with h | h | h <;> omega
  · have hbase : L.nodeBase s Z.c = (L.ksb s).val + 13568 + Z.c.val * 4288 := rfl
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Replay only the selected Domain steps through the VM-compatible shared
base. The native footprint preserves the VM extensions at each actual pair. -/
theorem DomainTrace.replay {s s' : S} {σ σ' : Fl4Spec.State Unit}
    (tr : DomainTrace (L := L) Z.th s σ s' σ') :
    ∀ {Ac D : Set U64} {Lst : U64 → List U64},
      JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ →
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a σ' ∧ NatFoot (L := L) Z s σ s' σ' := by
  induction tr with
  | @restart s s1 σ σ1 ct x hcur hk ht hs hm hr =>
    intro Ac D Lst B
    have hct : sched.cur_thread st s = ok ct := by
      have hc := P1.cur_thread_ok (L := L) s
      have he := (B.curEq hc).1
      rwa [P1.eq_of_bv (he.symm.trans hcur)] at hc
    have hrun := hr x (by rw [hcur]; exact hk)
    obtain ⟨sr, σr, hm', -, hs', Ac', Lst', D', B', F⟩ := B.restartRunJ hct hk hrun
    have es : s1 = sr := ok_inj (hs.symm.trans hs')
    have em : σ1 = σr :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hm.symm.trans hm')))).2
    subst s1
    subst σ1
    exact ⟨Ac', Lst', D', B', F⟩
  | sched h =>
    intro Ac D Lst B
    have hX := B.xtop
    have hw := (h.2.1 Z.N Z.T Z.C Z.c B.thT hX.fin.1.1.1 hX.fin.1.1.2.2.1).2.1
    obtain ⟨Ac', Lst', D', B'⟩ := B.schedJ h
    exact ⟨Ac', Lst', D', B', NatFoot.ofW hX hw
      (fun _ hb => schW_oobj hX.fin.1.1.1.placed.tcb hb)
      (fun _ hb => B.schW_nv hb) (fun _ hb => B.domainSchedHead hb) (NatK.of_kheap h.1.kh)⟩
  | trans _ _ hi hj =>
    intro Ac D Lst B
    obtain ⟨_, _, _, B1, F1⟩ := hi B
    obtain ⟨Ac', Lst', D', B2, F2⟩ := hj B1
    exact ⟨Ac', Lst', D', B2, B.natTrans F1 F2⟩

variable {Ac D V X : Set U64} {Lst : U64 → List U64} {XL : U64 → Nat}
variable {s : S} {σ : Fl4Spec.State Unit}

private theorem JAtZB.domainWordsOut (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ o : U64, o.val < 256 → o.val % 8 = 0 → OutsideObjects Z.th (ksW (L.ksb s) o) := by
  intro o ho h8
  have hf := B.kern.ksbFit
  have hal := B.kern.ksbAl
  have hv : (ksW (L.ksb s) o).val = (L.ksb s).val + o.val := ksW_val (by omega)
  refine ⟨?_, fun p k hp => ?_⟩
  · change (ksW (L.ksb s) o).val % 8 = 0
    change (L.ksb s).val % 8 = 0 at hal
    rw [hv]
    omega
  · have hout : p.val + objSize k ≤ (L.ksb s).val ∨ (L.ksb s).val + 256 ≤ p.val := by
      obtain ⟨Tr, Cq, hJ⟩ := B.jpl
      have hIA := B.xtop.rel.2.2.2.2.2.1
      rcases B.thk p k hp with rfl | ⟨r, rfl⟩
      · have h := B.kern.hks p .tcb ((hJ.tcb p).1 hp) (fun z h => by cases h)
        simp only [P1.HKind.bits] at h
        simp only [objSize]
        omega
      · by_contra hc
        simp only [objSize, not_or, not_le] at hc
        obtain ⟨h1, h2⟩ := hc
        by_cases hle : p.val ≤ (L.ksb s).val
        · have hi : ((L.ksb s).val - p.val) / 32 < 2 ^ r := by omega
          have hAt : IsSlotAt Z.th p (((L.ksb s).val - p.val) / 32) := Or.inl ⟨r, hp, hi⟩
          have hval := hAt.val B.xtop.rel.1
          exact hIA.ks (L.ksb s) le_rfl (by omega) (Or.inl (by omega)) _
            ⟨p, _, hAt, rfl⟩ ⟨by omega, by omega⟩
        · have hAt : IsSlotAt Z.th p 0 := Or.inl ⟨r, hp, by positivity⟩
          have hval := hAt.val B.xtop.rel.1
          exact hIA.ks (slotOf p 0) (by omega) (by omega) (Or.inl (by omega)) _
            ⟨p, _, hAt, rfl⟩ ⟨le_rfl, by omega⟩
    rw [hv]
    rcases hout with h | h <;> omega

private theorem JAtZB.domainActionOut (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    ∀ o : U64, o.val < 256 → (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val ≠ (ksW (L.ksb s) o).val := by
  intro o ho h
  have ha : layout.node.SCHED_ACTION.val = 16 := P1.act_val
  have hf := B.kern.ksbFit
  have hn : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val =
      (L.ksb s).val + 13568 + (L.cpu s).val * 4288 + layout.node.SCHED_ACTION.val :=
    Sched.nodeAt_val' B.kern.nodeFit (by omega)
  rw [hn, ha, ksW_val (by omega)] at h
  omega

set_option maxHeartbeats 8000000 in
/-- The Domain branch at the actual selected slot. First phase is rejected
before a write. All three normal labels use the paired domain steps. -/
theorem VmEptState.selectedDomainS3 {MR : A → Fl4Spec.MachineState → Prop}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnd : Fl4Spec.numDomains = 1)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .Domain ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .Domain blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .Domain exs buffer) s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases fp
  case true =>
    simp only [↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
    exact run_liftME_err rfl
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let words : List U64 := args.map fun x => ⟨x⟩
    have ew : words.map UScalar.bv = args := zv_map_mk args
    obtain ⟨label, hlabel, hDecode⟩ := dom_canon lbl
    have hd : specDecV false lbl.bv args (Fl4Spec.toBl cptr.bv) sl .Domain exs buffer =
        Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeDomain
            (Fl4Spec.decodeDomainInvocation (Z := Unit) label (words.map UScalar.bv) exs)) := by
      unfold specDecV
      rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
      simp only [Fl4Spec.fl4DecodeInvocation, absCap, ew, hDecode, Bool.false_eq_true, ↓reduceIte]
    rw [hd]
    have B := J.1.1
    have hX := B.xtop
    have hC := B.curRun.run hni
    obtain ⟨hcur, -, -⟩ := B.curEq q.current
    have hAct := B.inv.actReady
    have hex := ExtraOK.relS hX.rel.1 q.extra
    refine WP.spec_mono (domain_decode_trace arI ⟨hnd⟩ Z.th hX.rel.1 s a σ Z.G hX.rel.2.1
      hX.rel.2.2.1 hX.rel.2.2.2.1 ct q.current hcur (hX.curTcb hcur).1 B.kern.act B.kern.ksbFit
      B.kern.ksbAl B.domainWordsOut B.domainActionOut lbl label hlabel len buf words q.length q.words ex _
      (exAt_idx0 ex) exs hex (domSetTraceHyp_of hX B.thT hC hAct hcur)
      (domResTraceHyp_of hX B.ks B.thT hC hAct hcur)
      (domStallHyp_of arI hX.fin.1.1.1 B.thT)) ?_
    rintro ⟨r, s', a'⟩ ⟨ha, hp⟩
    subst a'
    rcases hp with ⟨e, hr, hs, e', hErr, hRel⟩ | ⟨hr, i, hi, σ1, h1, y, hy, -, -, -, -, -, ht⟩
    · dsimp only at hs
      subst s'
      exact Or.inl ⟨e, hr, rfl, ⟨e', run_liftME_err (run_liftME_err hErr), Or.inl hRel⟩, J.anyX arI⟩
    · obtain ⟨_, _, _, B', F⟩ := (ht hC).replay B
      refine Or.inr ⟨.base (.invokeDomain i), (DecOut.of_eq hi).liftME.liftME, σ1, h1,
        (.ok [], y.2), ?_, Or.inl ⟨hr, rfl, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩⟩
      change ((.ok [], y.2) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.NonDetE.liftE (do Fl4Spec.invokeDomain (Z := Unit) i; return ([] : List Fl4Spec.Data))).run σ1).1
      exact mem_liftE (x := ([], y.2)) (mem_bind_nd hy rfl)

end
end
end Fl4Proofs.P3
