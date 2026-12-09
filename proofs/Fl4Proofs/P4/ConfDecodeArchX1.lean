/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, the x86_64 arch decoders without a page-table walk**: I/O port,
I/O port control, ASID control (`makePool`) and ASID pool assign (l4v `arch_decode_invocation_reads_respects`, these arms).

Reads beyond owned slots: the port allocation table (`ioPorts_eq`), the whole ASID table (`asidTable_eq`), and for assign the table entry of
the pool cap's ASID range and the pool object (derived from the held pool cap). The deterministic ASID selection (`selectExt`) takes its
choice from those. Premises: `PasRefined`, the invoked cap and extra caps held in subject slots (`HeldEx`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeCnUtX
import Fl4Proofs.P4.ConfVsInvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The extra caps were read from slots of the subject. -/
def HeldEx (aag : PASX L) (s : State DetExt) (ex : List (Cap × CslotPtr)) : Prop :=
  ∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState s c.2 = some c.1

theorem HeldEx.cnode {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ex : List (Cap × CslotPtr)} (h : HeldEx aag s ex)
    {c : Cap × CslotPtr} (hc : c ∈ ex) : ∀ o r g, c.1 = .cnodeCap o r g → aag.objAbs o = aag.subject := fun o r g e => by
  obtain ⟨hown, hcs⟩ := h c hc
  rw [e] at hcs
  exact hp.cnodeCap_owned hown hcs

/-- `NdSim` looks only at the two runs. -/
theorem xda_congr {S α : Type} {m m' : NonDet S α} {s t : S} (e1 : m s = m' s) (e2 : m t = m' t) (h : NdSim m' s t) :
    NdSim m s t := by
  unfold NdSim NdDet at *
  rw [e1, e2]
  exact h

/-- The deterministic selection is an assertion about the chosen value. -/
theorem xda_selectExt {α : Type} {s t : State DetExt} (v : α) (A : Set α) :
    NdSim (selectExt (fun _ => v) A : SMonad DetExt α) s t := by
  have run : ∀ σ : State DetExt, (selectExt (fun _ => v) A : SMonad DetExt α) σ =
      ((NonDet.assert (v ∈ A) : SMonad DetExt Unit) >>= fun _ => (pure v : SMonad DetExt α)) σ := fun σ => by
    unfold selectExt
    show NonDet.bind NonDet.get _ σ = _
    rw [nd_bind_one' (show (NonDet.get : SMonad DetExt (State DetExt)) σ = ({(σ, σ)}, False) from rfl)]
    have sw : StateExt.selectSwitch σ.exst = true := rfl
    simp only [sw, if_true]
    show NonDet.bind (NonDet.pure v) _ σ = _
    rw [nd_bind_one' (show (NonDet.pure v : SMonad DetExt α) σ = ({(v, σ)}, False) from rfl)]
  exact xda_congr (run s) (run t) (NdSim.bind (NdSim.assert _ s t) (fun _ _ => NdSim.pure _ s t))

theorem xda_throwBind {ε α β : Type} {s t : State DetExt} (e : ε) (f : α → NonDetE (State DetExt) ε β) :
    NdSimE (NonDetE.throwError e >>= f : NonDetE (State DetExt) ε β) s t :=
  NdSimE.bind (NdSimE.throwError _ s t) (fun _ h => by have := throwE_mem h; simp at this)

theorem ensurePortOperationAllowed_sim {s t : State DetExt} (cap : ArchCap) (p : Word32) (sz : Nat) :
    NdSimE (ensurePortOperationAllowed cap p sz : SEMonad DetExt Unit) s t := by
  unfold ensurePortOperationAllowed
  cases cap <;> first
    | exact NdSimE.liftE (NdSim.fail s t)
    | skip
  xnd_sub
  refine NdSimE.bind (NdSimE.liftE (NdSim.assert _ s t)) (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.liftE (NdSim.assert _ s t)) (fun _ _ => ?_)
  exact NdSimE.whenE fun _ => NdSimE.throwError _ s t

theorem decodePortInvocation_sim {s t : State DetExt} (label : Data) (args : List Data) (cap : ArchCap) :
    NdSimE (decodePortInvocation label args cap : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePortInvocation
  split <;> repeat' (first
    | xnd_fin
    | refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ _ => ?_)
    | refine NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => ?_)
    | refine NdSimE.bind (ensurePortOperationAllowed_sim _ _ _) (fun _ _ => ?_))

theorem isIoportRangeFree_sim {s t : State DetExt} (e : s.archState.x64AllocatedIoPorts = t.archState.x64AllocatedIoPorts)
    (f l : IoPort) : NdSim (isIoportRangeFree f l : SMonad DetExt Bool) s t := by
  have run : ∀ σ : State DetExt, (isIoportRangeFree f l : SMonad DetExt Bool) σ =
      (NonDet.pure (decide ({x | f ≤ x ∧ x ≤ l} ∩ {x | σ.archState.x64AllocatedIoPorts x = true} = ∅)) : SMonad DetExt Bool) σ :=
    fun σ => by
      unfold isIoportRangeFree
      rw [nd_gets_bind]
      rfl
  refine xda_congr (run s) ?_ (NdSim.pure _ s t)
  rw [run t, e]

theorem decodeIoportControlInvocation_sim (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap)
    {cps : List Cap} (hown : aag.objAbs cte.1 = aag.subject) (hcs : capsOfState s cte = some (.archObjectCap .ioPortControlCap))
    (hcps : ∀ c ∈ cps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    NdSimE (decodeIoportControlInvocation label args cte cap cps : SEMonad DetExt ArchInvocation) s t := by
  unfold decodeIoportControlInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ => NdSimE.throwError _ s t)
  have hc0 : ∀ o r g, (the cps[0]? : Cap) = .cnodeCap o r g → aag.objAbs o = aag.subject := hcps _ (the_getElem_mem cps 0 hbig.2)
  xnd_when
  refine NdSimE.bind (NdSimE.liftE (isIoportRangeFree_sim (ioPorts_eq hp hI hown hcs) _ _)) (fun _ _ => ?_)
  xnd_when
  unfold lookupTargetSlot
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hc0 _ _) (fun dest hd => ?_)
  refine NdSimE.bind (ensureEmpty_sim aag l hI hA (lookupSlotForCnodeOp_owned' hp hc0 hd).2) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s t

theorem decodeAsidControl_sim (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hpt : PasRefined aag t)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data) (args : List Data) (xs : CapRef) (cte : CslotPtr)
    {ex : List (Cap × CslotPtr)} (hown : aag.objAbs cte.1 = aag.subject)
    (hcs : capsOfState s cte = some (.archObjectCap .asidControlCap)) (hex : HeldEx aag s ex) :
    NdSimE (archDecodeInvocation label args xs cte .asidControlCap ex : SEMonad DetExt ArchInvocation) s t := by
  unfold archDecodeInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ => NdSimE.throwError _ s t)
  have m0 : (the ex[0]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 0 (by have := hbig.2; omega)
  have m1 : (the ex[1]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 1 hbig.2
  have hpar := (hex _ m0).1
  have hroot := hex.cnode hp m1
  rcases he : (the ex[0]? : Cap × CslotPtr) with ⟨untyped, parentSlot⟩
  rw [he] at hpar
  dsimp only
  refine NdSimE.bind (NdSimE.liftE (xdb_gets (asidTable_eq hp hI hown hcs))) (fun tbl _ => ?_)
  xnd_ret
  xnd_when
  refine NdSimE.bind (NdSimE.liftE (xda_selectExt _ _)) (fun _ _ => ?_)
  xnd_ret
  cases untyped <;> first | exact xda_throwBind _ _ | skip
  rename_i dev p n fi
  cases dev <;> first | exact xda_throwBind _ _ | skip
  xnd_ret
  refine NdSimE.bind ?_ (fun frame _ => ?_)
  · refine NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)
    exact NdSimE.bind (ensureNoChildren_sim aag hp hpt hI hpar) (fun _ _ => NdSimE.returnOk _ s t)
  unfold lookupTargetSlot
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hroot _ _) (fun dest hd => ?_)
  refine NdSimE.bind (ensureEmpty_sim aag l hI hA (lookupSlotForCnodeOp_owned' hp hroot hd).2) (fun _ _ => ?_)
  exact NdSimE.returnOk _ s t

/-- Setting the lowest bit keeps the table index and gives a nonzero ASID. -/
theorem xda_low (base : Asid) : (base ||| 1) ≠ 0 ∧ asidHighBitsOf (base ||| 1) = asidHighBitsOf base := by
  constructor
  · intro h
    have := congrArg (fun x : Asid => x.getLsbD 0) h
    simp [asidLen, asidRepLen, asidHighLen, asidLowLen, asidBits, asidHighBits, asidLowBits] at this
  · have e : (base ||| 1) >>> asidLowBits = base >>> asidLowBits := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have h9 : asidLowBits + i ≠ 0 := by
        have : 0 < asidLowBits := by decide
        omega
      have one : (1 : Asid).getLsbD (asidLowBits + i) = false := by
        have e1 : Nat.testBit 1 (asidLowBits + i) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h9)
        show (BitVec.ofNat _ 1).getLsbD (asidLowBits + i) = false
        rw [BitVec.getLsbD_ofNat, e1, Bool.and_false]
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, one, Bool.or_false]
    unfold asidHighBitsOf
    rw [e]

theorem decodeAsidPool_sim (aag : PASX L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag aag.subject s t) (label : Data) (args : List Data) (xs : CapRef) (cte : CslotPtr) {p : ObjRef}
    {base : Asid} (ex : List (Cap × CslotPtr)) (hown : aag.objAbs cte.1 = aag.subject)
    (hcs : capsOfState s cte = some (.archObjectCap (.asidPoolCap p base))) :
    NdSimE (archDecodeInvocation label args xs cte (.asidPoolCap p base) ex : SEMonad DetExt ArchInvocation) s t := by
  have hpool : aag.canRead p := controlRead hp (heldCap_edge hp hown hcs
    (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred]))
  have htbl : s.archState.x64AsidTable (asidHighBitsOf base) = t.archState.x64AsidTable (asidHighBitsOf base) := by
    obtain ⟨ne, hb⟩ := xda_low base
    have e := (CapPolicyOk.of_slot hp hcs).asid (.asidPoolCap p base) (base ||| 1) rfl ⟨hb, ne⟩
    rw [hown] at e
    have rd : SubjectReads aag.policy aag.subject (aag.asidAbs (base ||| 1)) := by
      rw [← hp.wf.1 _ e]; exact SubjectReads.lrefl
    have h := ((hI.states _ rd).asids _ ne rfl).1
    rwa [hb] at h
  unfold archDecodeInvocation
  refine NdSimE.ite (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ => NdSimE.throwError _ s t)
  rcases (the ex[0]? : Cap × CslotPtr) with ⟨pdCap, pdSlot⟩
  dsimp only
  split
  · have run : ∀ (k : (AsidHighIndex → Option ObjRef) → SEMonad DetExt ArchInvocation)
        (k' : Option ObjRef → SEMonad DetExt ArchInvocation), (∀ f, k f = k' (f (asidHighBitsOf base))) →
        NdSimE (k' (s.archState.x64AsidTable (asidHighBitsOf base))) s t →
        NdSimE (NonDetE.liftE (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) >>= k) s t := by
      intro k k' hk h
      have r : ∀ σ : State DetExt, σ.archState.x64AsidTable (asidHighBitsOf base) =
          s.archState.x64AsidTable (asidHighBitsOf base) →
          ExceptT.run (NonDetE.liftE (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) >>= k) σ =
            ExceptT.run (k' (s.archState.x64AsidTable (asidHighBitsOf base))) σ := fun σ hσ => by
        rw [Fl4Proofs.P3.Endp.runE_liftE_bind (show (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) σ =
          ({(σ.archState.x64AsidTable, σ)}, False) from rfl), hk, hσ]
      exact xda_congr (r s rfl) (r t htbl.symm) h
    refine run _ (fun o => do
      let poolPtr ← NonDetE.returnOk o
      NonDetE.whenE (poolPtr = none) <| NonDetE.throwError (.failedLookup false .invalidRoot)
      NonDetE.whenE (p ≠ the poolPtr) <| NonDetE.throwError (.invalidCapability 0)
      let pool ← NonDetE.liftE <| getAsidPool p
      let freeSet ← NonDetE.returnOk ((dom pool)ᶜ ∩ {x | ucast asidRepLen x + base ≠ 0})
      NonDetE.whenE (freeSet = ∅) <| NonDetE.throwError .deleteFirst
      let offset ← NonDetE.liftE <| selectExt (fun _ => freeAsidPoolSelect pool base) freeSet
      NonDetE.returnOk <| .invokeASIDPool <| .assign (ucast asidRepLen offset + base) p pdSlot) (fun _ => rfl) ?_
    xnd_ret
    xnd_when
    xnd_when
    have hk : s.kheap p = t.kheap p := xcl_kheap hI hA (Or.inl hpool)
    refine NdSimE.bind (NdSimE.liftE ?_) (fun pool _ => ?_)
    · unfold getAsidPool
      refine NdSim.bind (NdSim.ofGetObject p hk) (fun ko _ => ?_)
      cases ko with
      | archObj a => cases a <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t
      | _ => exact NdSim.fail s t
    xnd_ret
    xnd_when
    refine NdSimE.bind (NdSimE.liftE (xda_selectExt _ _)) (fun _ _ => ?_)
    exact NdSimE.returnOk _ s t
  · exact NdSimE.throwError _ s t

end

end Fl4Proofs.P4
