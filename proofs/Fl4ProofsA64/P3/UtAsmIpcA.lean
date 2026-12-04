/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the IPC, buffer and linkage fields**: `ep`, `ntfn`,
`reply`, `bufCover`, `bufNative`, `bufAl`, `iplaced`, `ipcPlace`, `ipcTh`, `ipcHeapCov`, `scCov`, `idleNoFault`,
`mcp`, `yieldRel`, `sinv`, from the record before the creation. `UtAsmIpcInA` is the creation's side: the new IPC
objects, TCBs and SCs (`Nn`, `En`, `Rn`, `Tn`, `Cn`), the spec outcome and the kept words.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullPlaceA
import Fl4ProofsA64.P3.Stage3A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m m' : McState}

/-- The creation's side of these fields. -/
structure UtAsmIpcInA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (th' : TypedHeapA) (H H' : Heap)
    (N E Rp : Set U64) (Bf : Set (U64 × Word)) (Nn En Rn Tn Cn : Set U64) (Q : U64 → Prop) (s s' : S)
    (σ σ' : State Unit) (m m' : McState) (P : ObjRef → Prop) (d : KernelObject) : Prop where
  spec : UtNewObjA σ σ' P d
  grow : UtIpcGrowA Z.th th' N E Rp Z.T Nn En Rn Tn Q
  place : PlaceA th' (L.ksb s)
  footE : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s')
  footN : Notif.FootEq N Z.T (L.mem s) (L.mem s')
  newN : ∀ r ∈ Nn, σ'.kheap (specPtr r) = some (.notification defaultNotification) ∧
    L.mem s' (epHeadA r) = 0#u64 ∧ L.mem s' (epTSA r) = 0#u64 ∧ L.mem s' (nBoundA r) = 0#u64 ∧
    L.mem s' (nScA r) = 0#u64
  newE : ∀ e ∈ En, σ'.kheap (specPtr e) = some (.endpoint defaultEp) ∧ L.mem s' (epHeadA e) = 0#u64 ∧
    L.mem s' (epTSA e) = 0#u64
  newR : ∀ r ∈ Rn, σ'.kheap (specPtr r) = some (.reply defaultReply) ∧ L.mem s' (Endp.rTcbA r) = 0#u64 ∧
    L.mem s' (rNextA r) = 0#u64 ∧ L.mem s' (rPrevA r) = 0#u64
  newT : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ TcbRelE (Rp ∪ Rn) (L.mem s') t y ∧
    TcbRel1 (L.mem s') t y ∧ y.tcbMcpriority = 0 ∧ L.mem s' (mcpA t) = 0#u64 ∧ y.tcbYieldTo = none ∧
    L.mem s' (yieldA t) = 0#u64 ∧ y.tcbIpcframe = .nullCap ∧ y.tcbIpcBuffer = 0 ∧
    L.mem s' (flagsA t) = 0#u64 ∧ y.tcbFlags = ∅
  newTslot : ∀ t ∈ Tn, capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) = .Null
  newC : ∀ c ∈ Cn, ∃ k, σ'.kheap (scNameA m c) = some (.schedContext defaultSchedContext k)
  newRfresh : ∀ r ∈ Rn, r ∉ Rp
  newCfresh : ∀ c ∈ Cn, c ∉ Z.C
  /-- old reply and old words. -/
  oldReply : ∀ r ∈ Rp, ∃ x, σ.kheap (specPtr r) = some (.reply x)
  link : ∀ r ∈ Rp, L.mem s' (rNextA r) = L.mem s (rNextA r) ∧ L.mem s' (rPrevA r) = L.mem s (rPrevA r)
  mcpW : ∀ t ∈ Z.T, L.mem s' (mcpA t) = L.mem s (mcpA t) ∧ L.mem s' (flagsA t) = L.mem s (flagsA t)
  yieldW : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t)
  bufW : ∀ t ∈ Z.T, L.mem s' (wa t 3512#u64) = L.mem s (wa t 3512#u64) ∧ capA st s' (sbWordA t) = capA st s (sbWordA t)
  bufSlot : ∀ t ∈ Z.T, capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
    capAtA (L.mem s) (slotAddrA (specPtr t) (BitVec.ofNat 64 2))
  scOld : ∀ c ∈ Z.C, ∃ y k, σ.kheap (scNameA m c) = some (.schedContext y k)
  optSc : ∀ w, optScA m' w = optScA m w
  scName : ∀ c, scNameA m' c = scNameA m c
  curCore : m'.curCore = m.curCore
  idleThreadOf : m'.idleThreadOf = m.idleThreadOf
  idleScOf : m'.idleScOf = m.idleScOf
  affinity : ∀ t c, m'.tcbAffinity t = some c → m.tcbAffinity t = some c ∨ c = 0
  newTcbState : ∀ x, d = .tcb x → x.tcbState ≠ .idleThreadState
  /-- (record edit #8b-D (b)) a new TCB has no fault. -/
  newTcbFault : ∀ x, d = .tcb x → x.tcbFault = none
  newScInactive : ∀ y k, d = .schedContext y k → Fl4SpecA64.scActive y = false
  newScNoRep : ∀ y k, d = .schedContext y k → y.scReplies = []
  newScName : ∀ p, P p → ∀ x k, d = .schedContext x k → ∃ c ∈ Cn, p = scNameA m c
  irq : SpecIrqA σ'
  heapN : ∀ q, H' q = some .ntfn → H q = some .ntfn ∨ q ∈ Nn
  heapE : ∀ q, H' q = some .ep → H q = some .ep ∨ q ∈ En
  heapR : ∀ q, H' q = some .reply → H q = some .reply ∨ q ∈ Rn

/-- The IPC, buffer and linkage fields of the grown record. -/
structure UtAsmIpcOutA (st : machine.Store S) [L : LawfulStore st] (T C : Set U64) (th' : TypedHeapA) (H' : Heap)
    (N E Rp : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (n : Nat) (s' : S) (σ' : State Unit)
    (m' : McState) : Prop where
  ep : EpStateRel T E Rp Bf (L.mem s') σ'
  ntfn : NtfnStateRel N T (L.mem s') σ'
  reply : ReplyStackRelA (L.mem s') Rp C σ' (scNameA m') stack
  bufCover : BufCover st T Bf s' σ'
  bufNative : BufNativeA T (L.mem s')
  bufAl : UtBufAlA T σ'
  iplaced : IPlacedA N T E Rp Bf
  ipcPlace : IpcSchedPlacementA th' N E Rp Bf
  ipcTh : IpcThA th' N E Rp
  ipcHeapCov : IpcHeapCovA H' N E Rp
  scCov : ScCovA C m' σ'
  idleNoFault : IdleNoFaultA m' σ'
  mcp : McpRelA T m' (L.mem s') σ'
  yieldRel : YieldRelA T C m' (L.mem s') σ'
  sinv : SInvXA σ' m' n
  ipcSorted : IpcSortedA (specPtr '' E) (specPtr '' N) σ'
  activeReplyScs : ActRepA σ'

/-- **`ipcSorted` across a creation**: the old queues hold old threads, the new endpoints and notifications are
idle. -/
theorem utRt_ipcSortedA {T : Set U64} (O : UtNewObjA σ σ' P d) (h : IpcSortedA (specPtr '' E) (specPtr '' N) σ)
    (He : EpStateRel T E Rp Bf (L.mem s) σ) (Hn : NtfnStateRel N T (L.mem s) σ) {En Nn : Set U64}
    (nE : ∀ e ∈ En, σ'.kheap (specPtr e) = some (.endpoint defaultEp))
    (nN : ∀ r ∈ Nn, σ'.kheap (specPtr r) = some (.notification defaultNotification)) :
    IpcSortedA (specPtr '' (E ∪ En)) (specPtr '' (N ∪ Nn)) σ' := by
  have mono : ∀ q : List ObjRef, (∀ a ∈ q, ∃ t ∈ T, a = specPtr t) → PrioSortedA σ q → PrioSortedA σ' q := by
    intro q hm hq
    refine hq.imp_of_mem fun {a b} ha hb hab x y hx hy => ?_
    have old : ∀ c ∈ q, ∀ w, σ'.kheap c = some (.tcb w) → σ.kheap c = some (.tcb w) := fun c hc w hw => by
      obtain ⟨t, ht, rfl⟩ := hm c hc
      obtain ⟨z, hz, -⟩ := He.tcb t ht
      rw [(O.keep _ _ hz (fun _ _ e => by cases e)).symm.trans hw] at hz
      exact hz
    exact hab x y (old a ha x hx) (old b hb y hy)
  have mm : ∀ xs : List U64, (∀ t ∈ xs, t ∈ T) → ∀ a ∈ xs.map specPtr, ∃ t ∈ T, a = specPtr t := fun xs h a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact ⟨t, h t ht, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro p ⟨e, he | he, rfl⟩ x' hx'
    · obtain ⟨x, hx, rel⟩ := He.ep e he
      have := (O.keep _ _ hx (fun _ _ e => by cases e)).symm.trans hx'
      cases this
      refine mono _ ?_ (h.1 _ ⟨e, he, rfl⟩ _ hx)
      cases x' with
      | idleEP => exact fun _ ha => absurd ha (by simp [Endpoint.epQueue])
      | sendEP q =>
        obtain ⟨-, xs, -, rfl, hq, -⟩ := rel
        exact mm xs hq.mem
      | recvEP q =>
        obtain ⟨-, xs, -, rfl, hq, -⟩ := rel
        exact mm xs hq.mem
    · rw [nE e he] at hx'
      cases hx'
      exact List.Pairwise.nil
  · rintro p ⟨r, hr | hr, rfl⟩ x' hx'
    · obtain ⟨x, hx, rel⟩ := Hn.ntfn r hr
      have := (O.keep _ _ hx (fun _ _ e => by cases e)).symm.trans hx'
      cases this
      refine mono _ ?_ (h.2 _ ⟨r, hr, rfl⟩ _ hx)
      have o := rel.obj
      cases ho : x'.ntfnObj with
      | idleNtfn => exact fun _ ha => absurd ha (by simp [Ntfn.ntfnQueue])
      | activeNtfn b => exact fun _ ha => absurd ha (by simp [Ntfn.ntfnQueue])
      | waitingNtfn q =>
        rw [ho] at o
        obtain ⟨-, xs, -, rfl, hq, -⟩ := o
        exact mm xs hq.mem
    · rw [nN r hr] at hx'
      cases hx'
      exact List.Pairwise.nil

theorem utRt_asmIpcA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {th' : TypedHeapA} {Nn En Rn Tn Cn : Set U64} {Q : U64 → Prop} {P : ObjRef → Prop} {d : KernelObject}
    (K : UtAsmIpcInA st Z th' H H' N E Rp Bf Nn En Rn Tn Cn Q s s' σ σ' m m' P d) :
    UtAsmIpcOutA st (Z.T ∪ Tn) (Z.C ∪ Cn) th' H' (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) Bf
      (fun c => if c ∈ Cn then [] else stack c) n s' σ' m' := by
  have O := K.spec
  have kt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have ks : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k) := fun p y k g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have kr : ∀ p x, σ.kheap p = some (.reply x) → σ'.kheap p = some (.reply x) := fun p x g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have tb : ∀ t ∈ Z.T, ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → σ.kheap (specPtr t) = some (.tcb x) := by
    intro t ht x g
    obtain ⟨y, e, -⟩ := J.j.1.sch.tcb t ht
    have := (kt _ _ e).symm.trans g
    cases this
    exact e
  have hname : scNameA m' = scNameA m := funext K.scName
  have yR : YieldRelA (Z.T ∪ Tn) (Z.C ∪ Cn) m' (L.mem s') σ' :=
    utRt_yieldA J.yieldRel K.optSc K.scName K.yieldW kt ks K.scOld
      (fun t ht => by
        obtain ⟨y, g, -, -, -, -, a1, a2, -⟩ := K.newT t ht
        exact ⟨y, g, a1, a2⟩) K.newC
  have rep : ReplyStackRelA (L.mem s') (Rp ∪ Rn) (Z.C ∪ Cn) σ' (scNameA m)
      (fun c => if c ∈ Cn then [] else stack c) :=
    utRt_replyStackA J.reply K.link (fun c _ x k g => ks _ _ _ g) (fun r _ x g => kr _ _ g) K.newRfresh K.newCfresh
      K.oldReply (fun r hr => by
        obtain ⟨a, -, b, c⟩ := K.newR r hr
        exact ⟨a, b, c⟩) K.newC
  exact
    { ep := utRt_epStateA J.ep J.iplaced.e K.footE O.epView K.newE
        (fun r hr => ⟨(K.newR r hr).1, (K.newR r hr).2.1⟩)
        (fun t ht => by
          obtain ⟨y, g, a, -⟩ := K.newT t ht
          exact ⟨y, g, a⟩)
      ntfn := utRt_ntfnStateA J.ntfn J.iplaced.n K.footN O.ntfnView K.newN
        (fun t ht => by
          obtain ⟨y, g, -, a, -⟩ := K.newT t ht
          exact ⟨y, g, a⟩)
      reply := by rw [hname]; exact rep
      bufCover := utRt_bufCoverA J.bufCover tb (fun t ht => (K.bufW t ht).1) (fun t ht => (K.bufW t ht).2)
        (fun t ht => by
          obtain ⟨y, g, -, -, -, -, -, -, a, -⟩ := K.newT t ht
          exact ⟨y, g, a⟩)
      bufNative := utRt_bufNativeA J.bufNative K.bufSlot K.newTslot
      bufAl := utRt_bufAlA J.bufAl tb (fun t ht => by
        obtain ⟨y, g, -, -, -, -, -, -, -, a, -⟩ := K.newT t ht
        exact ⟨y, g, a⟩)
      iplaced := utRt_iplacedA K.grow J.ipcPlace K.place J.iplaced
      ipcPlace := utRt_ipcPlaceA K.grow J.ipcPlace
      ipcTh := utRt_ipcThA K.grow J.ipcPlace
      ipcHeapCov := utRt_ipcHeapCovA J.ipcHeapCov K.heapN K.heapE K.heapR
      scCov := utRt_scCovA J.scCov O K.scName K.newScName
      idleNoFault := utRt_idleNoFaultA J.idleNoFault (fun c => by rw [K.idleThreadOf]) kt
      mcp := utRt_mcpA J.mcp K.idleThreadOf K.mcpW O.epView kt (fun t ht => by
        obtain ⟨y, g, -, -, a, b, -, -, -, -, c, d⟩ := K.newT t ht
        exact ⟨y, g, a, b, c, d⟩)
      yieldRel := yR
      sinv := utRt_sinvA J.sinv O K.curCore K.idleThreadOf K.idleScOf K.affinity K.newTcbState K.newScInactive K.newTcbFault K.irq
      ipcSorted := utRt_ipcSortedA O J.ipcSorted J.ep J.ntfn (fun e he => (K.newE e he).1)
        (fun r hr => (K.newN r hr).1)
      activeReplyScs := fun p y k h hr => by
        rcases O.back p _ h (fun _ _ e => by cases e) with g | ⟨-, e⟩
        · exact J.activeReplyScs p y k g hr
        · exact absurd (K.newScNoRep y k e.symm) hr }

end

end

end Fl4ProofsA64.P3
