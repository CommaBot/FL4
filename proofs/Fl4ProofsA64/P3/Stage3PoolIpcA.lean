/-
P3 (aarch64, Stage 4, line vsx-D, record step R_b): **the spec, IPC and scheduler fields of the record after the pool
page is materialised**, the pool twins of `P3/UtAsmIpcA` and `P3/UtAsmSchedA` (the spec side is `Stage3PoolSpecA`).

The step: FL4 writes the parent untyped's cap words and zeroes the pool page; the spec zeroes the page, updates the
parent's CNode and creates the empty ASID pool. `PoolStepA` states it on the record before (the dropped record: no
joint object meets the page). From it:

* `poolRt_keepRdA` / `poolRt_keepFootA`: no relation word is written.
* `poolRt_asmIpcSchedA`: `UtAsmSpecOutA`, `UtAsmIpcOutA`, `UtAsmSchedOutA` and `BlkQueuedA` after the step. The Retype
  bundles are applied with no new thread, SC or IPC object, at the spec state with the old machine state
  (`UtNewObjA` needs equal `underlyingMemory`); the fields that read user memory or the spec state's identity
  (`ep`, `sr`, `sidle`, `blkQ`) are then restated at the real state.

No named premise: hypotheses only. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolSpecA
import Fl4ProofsA64.P3.UtAsmIpcA
import Fl4ProofsA64.P3.UtAsmSchedA
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P3.UtClrA
import Fl4ProofsA64.P3.UtZeroSpecA
import Fl4ProofsA64.P3.Stage3CapSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {x v frame base fi : U64}
  {ms' : MachineState} {pp : ObjRef} {r : Nat} {cs cs' : CnodeContents}

/-- **The step, on the record before it**: `x` is the parent untyped's slot, `frame` its 4 KiB block. -/
structure PoolStepA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (H : Heap) (OS : Set U64) (s s' : S)
    (σ σ' : State Unit) (m : McState) (n : Nat) (x frame fi : U64) (ms' : MachineState) (pp : ObjRef) (r : Nat)
    (cs cs' : CnodeContents) : Prop where
  mem : x ∈ OS
  cap : capA st s x = .Untyped frame 12#u64 fi false
  slot : IsSlotA Z.th x
  /-- no joint object meets the pool page (the dead-object drop). -/
  disj : ∀ q bytes, JointObjectA Z H q bytes → q.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ q.val
  w : WritesIn st s s' (fun b => b = x ∨ b = wa x 8#u64 ∨ (frame.val ≤ b.val ∧ b.val < frame.val + 4096))
  fresh : σ.kheap (specPtr frame) = none
  pcn : σ.kheap pp = some (.cnode r cs)
  pwf : wellFormedCnodeN r cs
  out : σ' = poolRetA (setObjA { σ with machineState := ms' } pp (.cnode r cs')) frame
  /-- the spec's memory changes only by zeroing bytes of the page. -/
  um : ∀ w, ms'.underlyingMemory w = σ.machineState.underlyingMemory w ∨ (ms'.underlyingMemory w = 0 ∧
    ∃ q : U64, w = specPtr q ∧ frame.val ≤ q.val ∧ q.val < frame.val + 4096)
  irq : SpecIrqA σ'
  nul : ∀ sl, specCapAtA σ' sl = some .nullCap → specCapAtA σ sl = some .nullCap
  newCap : ∀ sl, (∃ sl0, specCapAtA σ' sl = specCapAtA σ sl0) ∨ ∀ c, specCapAtA σ' sl = some c → NoIdleCapV m n c

/-- The pool page holds no object, node or kernel-state word. -/
theorem poolRt_clrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x frame fi ms' pp r cs cs') :
    UtClrA st Z H s frame.val (frame.val + 4096) := by
  obtain ⟨hnodes, hks⟩ := J.sys.sysl.sys.stz.2.2 x P.mem frame 12#u64 fi P.cap
  have h12 : (12#u64 : U64).val = 12 := rfl
  rw [h12] at hnodes hks
  refine ⟨P.disj, fun c hc => ?_, ?_⟩
  · rcases hnodes c hc with g | g <;> omega
  · rcases hks with g | g <;> omega

/-- **No word the relations read is written** (`UtRdA`). -/
theorem poolRt_keepRdA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x frame fi ms' pp r cs cs') {b : U64} (al : Aligned b)
    (h : UtRdA st Z N E Rp Bf m s σ b) : L.mem s' b = L.mem s b := by
  refine ut_rd_keepA P.w (fun c hc g => ?_) al h
  rcases hc with e | e | e
  · exact ut_rd_slotA J P.mem P.cap P.slot (Or.inl e) g
  · exact ut_rd_slotA J P.mem P.cap P.slot (Or.inr e) g
  · exact ut_rd_regionA J (poolRt_clrA J P) g e

/-- **No node, TCB, SC or VCPU word of the footprint is written** (`FootNA`). -/
theorem poolRt_keepFootA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x frame fi ms' pp r cs cs') {b : U64} (h : FootNA (L := L) Z s b) :
    L.mem s' b = L.mem s b := by
  have al := FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl b h
  have hfit := J.sys.ent.os.fit x P.mem
  have h8 : (wa x 8#u64).val = x.val + 8 := by
    rw [wa_valP, show (8#u64 : U64).val = 8 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have off := footN_offA J.toJEntA b h
  refine P.w.mem_eq al fun hw => ?_
  rcases hw with e | e | e
  · exact off (Or.inr ⟨⟨x, P.mem, by rw [e], by rw [e]; omega⟩, fun g => g.elim⟩)
  · exact off (Or.inr ⟨⟨x, P.mem, by rw [e, h8]; omega, by rw [e, h8]; omega⟩, fun g => g.elim⟩)
  · exact ut_foot_regionA J (poolRt_clrA J P) (.nslot _ h) e

/-- **The spec, IPC and scheduler fields after the step.** `th'` / `H'` are the grown typed heap and heap (the pool
is a ghost `other` object); `OS'` the slot set with its cap split `F` and `hoth` as in `Stage3PoolCapsA`. -/
theorem poolRt_asmIpcSchedA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x frame fi ms' pp r cs cs')
    (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val))
    {th' : TypedHeapA} {Pp' : Set U64} {G' : MdbGhostA} (hth : ∀ q k, Z.th q = some k → th' q = some k)
    (hthN : ∀ q k, th' q = some k → Z.th q = some k ∨ (frame.val ≤ q.val ∧ q.val + k.size ≤ frame.val + 4096))
    (hthT : ∀ t, th' t = some .tcb ↔ t ∈ Z.T) (hpl : PlaceA th' (L.ksb s'))
    (hN : ∀ q, H' q = some .ntfn → H q = some .ntfn) (hE : ∀ q, H' q = some .ep → H q = some .ep)
    (hR : ∀ q, H' q = some .reply → H q = some .reply) :
    UtAsmSpecOutA st { Z with th := th', Pp := Pp', G := G' } OS' ia ie s' σ' m ∧
    UtAsmIpcOutA st Z.T Z.C th' H' N E Rp Bf stack n s' σ' m ∧
    UtAsmSchedOutA st { Z with th := th', Pp := Pp', G := G' } κ s' σ' m n ∧
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have keepR : ∀ b, Aligned b → UtRdA st Z N E Rp Bf m s σ b → L.mem s' b = L.mem s b :=
    fun _ al h => poolRt_keepRdA J P al h
  have keepF : ∀ b, FootNA (L := L) Z s b → L.mem s' b = L.mem s b := fun _ h => poolRt_keepFootA J P h
  have hks : L.ksb s' = L.ksb s := P.w.1
  have hcpu : L.cpu s' = L.cpu s := P.w.2.1
  have clr := poolRt_clrA J P
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := fun c hc o ho => by
    rw [nodeAt_ksb hks]
    exact keepF _ (.node c _ hc (ho.elim (fun e => by rw [e]; exact Or.inr (Or.inl rfl))
      fun e => by rw [e]; exact Or.inr (Or.inr (Or.inr rfl))))
  -- the spec side
  have FS := poolRt_specFactsA P.fresh P.pcn P.pwf P.out
  have spec : UtAsmSpecOutA st { Z with th := th', Pp := Pp', G := G' } OS' ia ie s' σ' m := by
    refine poolRt_asmSpecA J F hoth
      { th := hth, cs := rfl, idleW := nodeK, kheapNone := FS.1, um := fun w e => ?_, cdt := FS.2.1,
        orig := FS.2.2.1, nul := P.nul, cnode := FS.2.2.2.1, tcb := FS.2.2.2.2.1, asid := FS.2.2.2.2.2 }
    have em : σ'.machineState = ms' := by rw [P.out]; rfl
    rw [em]
    rcases P.um w with g | ⟨g, -⟩
    · rw [g]; exact e
    · exact g
  -- the creation, from the state with the old machine state
  let σo : State Unit := { σ' with machineState := σ.machineState }
  have O : UtNewObjA σ σo (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) :=
    poolRt_specObjA (ms' := σ.machineState) P.fresh P.pcn (by simp only [σo, P.out]; rfl)
  have kt : ∀ p y, σ.kheap p = some (.tcb y) → σo.kheap p = some (.tcb y) := fun p y h =>
    O.keep p _ h (fun _ _ e => by cases e)
  have irqo : SpecIrqA σo := ⟨P.irq.node, P.irq.slot, P.irq.ref⟩
  have tf : ∀ u ∈ Z.T, u.val + 4096 ≤ 2 ^ 64 := fun u hu => (ut_tcbThA J hu).2
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → UtRdA st Z N E Rp Bf m s σ (wa u K) →
      L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K k1 k8 g
    have fu := tf u hu
    have e : (wa u K).val = u.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa u K) := by
      have := J.j.1.place.align u _ (ut_tcbThA J hu).1
      simp only [ObjKindA.size] at this
      show _ % 8 = 0
      omega
    exact keepR _ al g
  have tW : ∀ u ∈ Z.T, ∀ b, (b = mcpA u ∨ b = yieldA u ∨ b = sbWordA u ∨ b = wa (sbWordA u) 8#u64 ∨
      b = wa u 3512#u64 ∨ b = wa u 3664#u64 ∨ b = flagsA u) → UtRdA st Z N E Rp Bf m s σ b :=
    fun u hu b h => Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩)))
  have linkW : ∀ rp ∈ Rp, ∀ K : U64, K = 8#u64 ∨ K = 16#u64 → (wa rp K = rNextA rp ∨ wa rp K = rPrevA rp) →
      L.mem s' (wa rp K) = L.mem s (wa rp K) := by
    intro rp hrp K hK hw
    have R := J.iplaced.e.rep rp hrp
    have K8 : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have e : (wa rp K).val = rp.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa rp K) := by show _ % 8 = 0; omega
    exact keepR _ al (Or.inr (Or.inr (Or.inr (Or.inl ⟨rp, hrp, hw⟩))))
  have sbv : ∀ u ∈ Z.T, (sbWordA u).val = u.val + 64 := by
    intro u hu
    rw [← bufSlot_eqA]
    exact slotAddrA_valN (by have := tf u hu; omega)
  have sbCap : ∀ u ∈ Z.T, capA st s' (sbWordA u) = capA st s (sbWordA u) := by
    intro u hu
    have fu := tf u hu
    have a8 := J.j.1.place.align u _ (ut_tcbThA J hu).1
    simp only [ObjKindA.size] at a8
    have v0 := sbv u hu
    have v8 : (wa (sbWordA u) 8#u64).val = u.val + 72 := by
      rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, v0]; exact Nat.mod_eq_of_lt (by omega)
    have e0 := keepR (sbWordA u) (by show _ % 8 = 0; omega) (tW u hu _ (Or.inr (Or.inr (Or.inl rfl))))
    have e8 := keepR (wa (sbWordA u) 8#u64) (by show _ % 8 = 0; omega)
      (tW u hu _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    unfold capA
    rw [e0, e8]
  have footN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := fun b al h => keepR b al (Or.inr (Or.inr (Or.inl h)))
  have Ki : UtAsmIpcInA st Z th' H H' N E Rp Bf ∅ ∅ ∅ ∅ ∅ (fun _ => False) s s' σ σo m m
      (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) :=
    { spec := O
      grow := ⟨hth, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
        fun _ h => h.elim, fun t ht => (J.sr.thT t).2 ht⟩
      place := hks ▸ hpl
      footE := fun b al h => keepR b al (Or.inr (Or.inl h))
      footN := footN
      newN := fun _ h => h.elim
      newE := fun _ h => h.elim
      newR := fun _ h => h.elim
      newT := fun _ h => h.elim
      newTslot := fun _ h => h.elim
      newC := fun _ h => h.elim
      newRfresh := fun _ h => h.elim
      newCfresh := fun _ h => h.elim
      oldReply := fun rr h => by
        obtain ⟨y, e, -⟩ := J.ep.reply rr h
        exact ⟨y, e⟩
      link := fun rr h => by
        have e16 : rNextA rr = wa rr 16#u64 := by unfold rNextA layout.reply.NEXT; rfl
        have e8 : rPrevA rr = wa rr 8#u64 := by unfold rPrevA layout.reply.PREV; rfl
        rw [e16, e8]
        exact ⟨linkW rr h _ (Or.inr rfl) (Or.inl e16.symm), linkW rr h _ (Or.inl rfl) (Or.inr e8.symm)⟩
      mcpW := fun u h => ⟨tcbW u h 3440#u64 (by simp) (by simp) (tW u h _ (Or.inl rfl)),
        tcbW u h 3456#u64 (by simp) (by simp) (tW u h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))⟩
      yieldW := fun u h => tcbW u h 3472#u64 (by simp) (by simp) (tW u h _ (Or.inr (Or.inl rfl)))
      bufW := fun u h => ⟨tcbW u h 3512#u64 (by simp) (by simp)
        (tW u h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), sbCap u h⟩
      bufSlot := fun u h => by
        rw [bufSlot_eqA, capAtA_eq, capAtA_eq]
        exact sbCap u h
      scOld := fun c h => by
        obtain ⟨y, k, e, -⟩ := J.j.1.sch.sc c h
        exact ⟨y, k, e⟩
      optSc := fun _ => rfl
      scName := fun _ => rfl
      curCore := rfl
      idleThreadOf := rfl
      idleScOf := rfl
      affinity := fun _ _ h => Or.inl h
      newTcbState := fun _ e => by cases e
      newTcbFault := fun _ e => by cases e
      newScInactive := fun _ _ e => by cases e
      newScNoRep := fun _ _ e => by cases e
      newScName := fun _ _ _ _ e => by cases e
      irq := irqo
      heapN := fun q h => Or.inl (hN q h)
      heapE := fun q h => Or.inl (hE q h)
      heapR := fun q h => Or.inl (hR q h) }
  have ipc := utRt_asmIpcA J Ki
  simp only [Set.union_empty, Set.mem_empty_iff_false, if_false] at ipc
  -- the buffers' bytes are off the page
  have epo : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine ⟨ipc.ep.ep, ipc.ep.reply, ipc.ep.tcb, fun bp hbp k hk => ?_⟩
    obtain ⟨h1, h2⟩ := ipc.ep.buf bp hbp k hk
    refine ⟨h1.trans ?_, h2⟩
    have em : σ'.machineState = ms' := by rw [P.out]; rfl
    show loadWordAt σ.machineState.underlyingMemory _ = loadWordAt σ'.machineState.underlyingMemory _
    rw [em]
    symm
    refine ut_loadWordAt_congrA fun j hj => ?_
    rcases P.um (bufAddr bp.2 k.val + BitVec.ofNat 64 j) with g | ⟨-, q, e, q1, q2⟩
    · exact g
    exfalso
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have ba : (bufW bp.1 k).val % 8 = 0 := J.iplaced.e.balign _ hbw
    have off : ¬ (frame.val ≤ (bufW bp.1 k).val ∧ (bufW bp.1 k).val < frame.val + 4096) :=
      ut_rd_regionA J clr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hbw)))) :
        UtRdA st Z N E Rp Bf m s σ (bufW bp.1 k))
    have eb : bufAddr bp.2 k.val = specPtr (bufW bp.1 k) := by
      rw [J.bfSpec bp hbp]; exact bufAddr_specPtrWrapA _ _ hk
    have fa := (J.sys.sysl.sys.ur x P.mem frame 12#u64 fi false P.cap).1.1
    rw [show (12#u64 : U64).val = 12 from rfl] at fa
    rw [eb, specPtr_def, specPtr_def] at e
    have e' : (bufW bp.1 k).bv + BitVec.ofNat 64 j = q.bv := by
      have : (bufW bp.1 k).bv + BitVec.ofNat 64 j + pptrShiftA = q.bv + pptrShiftA := by
        rw [← e]; ac_rfl
      exact (BitVec.add_left_inj _).1 this
    have en := congrArg BitVec.toNat e'
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at en
    change ((bufW bp.1 k).val + j % 2 ^ 64) % 2 ^ 64 = q.val at en
    have hub : (bufW bp.1 k).val < 2 ^ 64 := by simpa using (bufW bp.1 k).hBounds
    omega
  -- the scheduler side
  have hT : TcbKeepA Z.T σ σo := fun t _ y e => ⟨y, kt _ _ e, rfl⟩
  have hC : ∀ c ∈ Z.C, σo.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    obtain ⟨y, k, e, -⟩ := J.j.1.sch.sc c hc
    exact (O.keep _ _ e (fun _ _ g => by cases g)).trans e.symm
  have same : SameNA (L := L) Z s s' := ⟨hks, hcpu, fun b h => keepF b h⟩
  have rest := (J.sr.rest.of_spec hT hC O.glob).of_mem same
  have Ks : UtAsmSchedInA st Z { Z with th := th', Pp := Pp', G := G' } s s' σ σo m m ∅ ∅
      (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) n :=
    { spec := O
      eT := (Set.union_empty _).symm
      eC := (Set.union_empty _).symm
      eCs := rfl
      eQ := rfl
      eR := rfl
      subV := Set.Subset.rfl
      hks := hks
      hcpu := hcpu
      hids := rfl
      hidt := rfl
      hcc := rfl
      sch := (J.j.1.sch.of_spec hT hC O.glob).of_mem same
      rest := { rest with }
      thT := hthT
      place := hpl
      hm := fun b al h _ => keepR b al (Or.inl h)
      hnode := fun c hc o ho o8 _ => by
        have nc := J.sq.nodes c hc
        have al : Aligned (L.nodeAt s c o) := by
          show _ % 8 = 0
          rw [nodeAt_val nc ho]
          have := nc.align
          omega
        exact keepR _ al (Or.inl (Or.inl ⟨c, hc, o, ho, rfl⟩))
      hTd := fun _ h => h.elim
      hTa := fun _ h => h.elim
      hTnode := fun _ _ _ h => h.elim
      hTw := fun _ h => h.elim
      newSc :=
        { fresh := fun _ h => h.elim, nameEq := fun _ h => h.elim, notIdle := fun _ h => h.elim,
          notIdlePtr := fun _ h => h.elim, obj := fun _ h => h.elim, core := fun _ h => h.elim,
          apart := fun _ h => h.elim, off := fun _ h => h.elim,
          oldOff := fun c hc y k e b hb q kd hq => by
            rcases hthN q kd hq with old | ⟨b1, b2⟩
            · exact (J.sr.scp.out c hc y k e b hb).1 q kd old
            · have off : ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) :=
                ut_rd_regionA J clr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, y, k, e, hb⟩)))) :
                  UtRdA st Z N E Rp Bf m s σ b)
              omega }
      hdt := fun _ e => by cases e
      hds := fun _ _ e => by cases e
      hdn := fun _ e => by cases e
      scNe := fun _ h => h.elim
      tvk := fun u hu => keepF _ (.tcb u _ hu (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      tvn := fun _ h => h.elim
      vcw := fun w hw => Or.inl ⟨hw, keepF _ (.vcpu w _ hw (Or.inr rfl))⟩
      vcw0 := fun _ hw => Or.inl hw
      idle := O.glob.idle
      idleSc := fun e => by
        have g : fl4Ptr Fl4SpecA64.idleScPtr = frame := by rw [e, fl4Ptr_specPtr]
        have := P.disj (fl4Ptr Fl4SpecA64.idleScPtr) 4096
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
        rw [g] at this
        omega
      newCap := P.newCap
      vk := fun w hw => keepF _ (.vcpu w _ hw (Or.inl rfl))
      runk := fun u hu => keepF _ (.tcb u _ hu (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      runn := fun _ h => h.elim
      stk := fun u hu => keepF _ (.tcb u _ hu (Or.inl rfl))
      tbk := fun u hu => by
        have f := foot_blk J.iplaced.n hu
        exact footN _ f.1 f.2
      newT := fun _ h => h.elim }
  obtain ⟨out, blk⟩ := utRt_asmSchedA (En := ∅) (Nn := ∅) J Ks
  simp only [Set.mem_empty_iff_false, if_false] at out
  simp only [Set.union_empty] at blk
  have step : SStepA σo σ' :=
    ⟨by constructor <;> rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩,
      fun _ _ _ _ => rfl, fun _ y h => ⟨y, h⟩, fun _ y h => ⟨y, h, rfl⟩⟩
  have sr := SchedSRA.stableR out.sr (W := fun _ => False) (WritesIn.refl _ _) (fun _ h => h.elim) step
    out.sr.run out.sr.rd
  exact ⟨spec,
    { ipc with
      ep := epo
      ntfn := by cases ipc.ntfn; constructor <;> assumption
      reply := by cases ipc.reply; constructor <;> assumption
      yieldRel := by cases ipc.yieldRel; constructor <;> assumption
      sinv := by
        cases ipc.sinv
        constructor <;> first | exact P.irq | assumption },
    { out with
      sr := sr
      sidle := ⟨out.sidle.f3, out.sidle.f4, out.sidle.f5, out.sidle.f6, out.sidle.f7, out.sidle.idleSlot,
        out.sidle.idleBound⟩ },
    ⟨blk.ep, blk.ntfn⟩⟩

end

end Fl4ProofsA64.P3
