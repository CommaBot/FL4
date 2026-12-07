/-
P4 (DESIGN.md §9), S3a, AArch64: **the IPC tops from the entry invariants.** `IpcInvA` bundles what the tops use of the
`AcInv*` records, all derived from `JStage3EntryA` (`IpcInvA.ofEntry`, `w1_ipcInv`; no premise added): the queue and
link facts, the reply stacks, IPC-buffer alignment and frame bounds, and the current thread's facts. The `_inv` forms
discharge the link and buffer hypotheses of the tops with it.

The send, fault and receive tops are the dispatchers (`AcIpcDisp`, `AcIpcEntry`, `AcIpcRecvDisp`). The reply here
is without grant and with no timeout fault. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcReply
import Fl4ProofsA64.P4.AcIpcCn
import Fl4ProofsA64.P4.AcInvBufA
import Fl4ProofsA64.P4.AcInvCurA
import Fl4ProofsA64.P4.AcFinInv
import Fl4ProofsA64.P4.AcIrqSignal

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

structure IpcInvA (σ : State Unit) : Prop where
  q : AcInvQA σ
  qr : AcInvQrA σ
  k : FinK σ
  al : IpcBufAlignA σ
  cur : AcInvCurA σ
  cn : CnWfA σ

/-- `IpcInvA` without the current thread's facts (`cur`): what the receive and fault paths of a current thread with no
scheduling context (a passive server after its reply) still have. -/
structure IpcCoreA (σ : State Unit) : Prop where
  q : AcInvQA σ
  qr : AcInvQrA σ
  k : FinK σ
  al : IpcBufAlignA σ
  cn : CnWfA σ

theorem IpcInvA.core (I : IpcInvA σ) : IpcCoreA σ := ⟨I.q, I.qr, I.k, I.al, I.cn⟩

theorem IpcCoreA.donOk (I : IpcCoreA σ) {c sc : ObjRef} {t : Tcb} (htc : σ.kheap c = some (.tcb t))
    (hsc : t.tcbSchedContext = some sc) : DonOk σ c sc := by
  obtain ⟨y, n, hk, hh⟩ := I.q.tcbSc c t sc htc hsc
  refine ⟨⟨t, htc, hsc⟩, y, n, hk, hh, fun r0 rs e => ?_⟩
  obtain ⟨_, hall⟩ := I.qr.scStack sc y n hk
  obtain ⟨z, hz, hzs⟩ := hall r0 (by rw [e]; simp)
  refine ⟨z, hz, ?_⟩
  rw [hzs, e]
  simp

theorem IpcInvA.removeHyp (I : IpcInvA σ) (r sc : ObjRef) : RemoveHyp σ r sc where
  next y n hk r' rs e := by
    obtain ⟨hnd, hall⟩ := I.qr.scStack sc y n hk
    rw [e] at hnd
    refine ⟨fun h => ?_, ?_⟩
    · rw [h] at hnd
      exact (List.nodup_cons.1 hnd).1 (by simp)
    · obtain ⟨z, hz, _⟩ := hall r' (by rw [e]; simp)
      exact ⟨z, hz⟩
  holder y n hk f hf := I.q.scTcb sc y n f hk hf

/-- The IPC buffer facts of a thread. -/
theorem IpcCoreA.buf (I : IpcCoreA σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      ∀ p R sz dev md, x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := by
  refine ⟨I.al t x hk, fun p R sz dev md e => ?_⟩
  refine I.k.frame (t, tcbCnodeIndex 2) p R sz dev md (Or.inl ⟨x, hk⟩) ?_
  unfold capsOfState
  simp only [hk]
  show tcbCnodeMap x (tcbCnodeIndex 2) = _
  rw [tcbCnodeMap_ipcframe, e]

/-- The head of a receive queue named by a cap is blocked receiving on it. -/
theorem IpcCoreA.recvHead (I : IpcCoreA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {dest : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q)))) :
    ∃ td reply pl, σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep reply pl := by
  obtain ⟨y, hy, hq⟩ := I.k.epCap sl ep b R hh hc
  rw [hep] at hy
  cases hy
  obtain ⟨x, hx, r, d, hst⟩ := hq dest (by simp [Endpoint.epQueue])
  exact ⟨x, r, d, hx, hst⟩

theorem IpcCoreA.sendHead (I : IpcCoreA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {s : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.sendEP (s :: q)))) :
    ∃ ts data, σ.kheap s = some (.tcb ts) ∧ ts.tcbState = .blockedOnSend ep data := by
  obtain ⟨y, hy, hq⟩ := I.k.epCap sl ep b R hh hc
  rw [hep] at hy
  cases hy
  obtain ⟨x, hx, d, hst⟩ := hq s (by simp [Endpoint.epQueue])
  exact ⟨x, d, hx, hst⟩

theorem IpcInvA.donOk (I : IpcInvA σ) {c sc : ObjRef} {t : Tcb} (htc : σ.kheap c = some (.tcb t))
    (hsc : t.tcbSchedContext = some sc) : DonOk σ c sc := I.core.donOk htc hsc

theorem IpcInvA.buf (I : IpcInvA σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      ∀ p R sz dev md, x.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := I.core.buf hk

theorem IpcInvA.recvHead (I : IpcInvA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {dest : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q)))) :
    ∃ td reply pl, σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep reply pl :=
  I.core.recvHead hh hc hep

theorem IpcInvA.sendHead (I : IpcInvA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {s : ObjRef} {q : List ObjRef}
    (hep : σ.kheap ep = some (.endpoint (.sendEP (s :: q)))) :
    ∃ ts data, σ.kheap s = some (.tcb ts) ∧ ts.tcbState = .blockedOnSend ep data := I.core.sendHead hh hc hep

/-- **Reply by the current thread through a Reply cap it holds**, without grant or timeout fault. -/
theorem fl4DoReplyTransfer_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {x : Unit × State Unit} (h : x ∈ ((fl4DoReplyTransfer σ.curThread r false : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have hrep : (aag.subject, .reply, aag.objAbs c) ∈ aag.policy := by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c .reply ⟨rr, hcap, Or.inl rfl, ro, hr, hrt⟩)
  refine fl4DoReplyTransfer_noGrant hm hp (c := c) (tc := tc) ?_ hnt h
  exact
  { own := hown
    rOwn := (hp.replyCapLabel rsl r rr hcap).symm.trans hholder
    reply := hrep
    rcv := htc
    link := ⟨ro, hr, hrt⟩
    remove := fun sc _ => I.removeHyp r sc
    al := hal
    nw := hnw }

end

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64

/-- **`JStage3EntryA ⇒ IpcInvA`**, 0 new premises. -/
theorem IpcInvA.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : IpcInvA σ :=
  { q := AcInvQA.ofEntry X.toJStage3A
    qr := AcInvQrA.ofEntry X.toJStage3A
    k := FinK.ofEntry X.toJStage3A
    al := IpcBufAlignA.ofEntry X.toJStage3A
    cur := AcInvCurA.ofEntry X
    cn := CnWfA.ofEntry X }

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`IpcInvA` at the `w1` boot state on a one-node platform**. -/
theorem w1_ipcInv {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    IpcInvA (w1SUA KB IB 1 now mt sl uw) :=
  IpcInvA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end Fl4ProofsA64.P4
