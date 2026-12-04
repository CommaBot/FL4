/-
P3 (aarch64, A64-P3 Stage 3, Integration round 2): **the IPC arms in the dispatch top's shape** (`DispPostA` with
`Sched.BodyOKA`), one wrapper per arm of lift 2b whose spec step changes nothing past the caller's `Restart`.

* `JSyscallA.sendNoblockDispA`: `sendNoblockA`; `JSyscallA.replyDetachedDispA`: `replyDetachedA`. Both end at the
  caller's `Restart`, so `BodyEndA` is `BodyEndA.ofKeep` with `BodyKeepA.refl`.

* `JSyscallA.sendBlockDispA`: `sendBlockA` (blocking send / call with no receiver; its body end is the arm's).

* The woken-receiver sends (`JSyscallA.sendRecvDispA`, `sendDonateDispA`, `sendNoDonDispA`,
  `faultNoDonRelA` for the fault delivery) and the waking Replies (`replyLiveDispA`, `replyFaultDispA`): the arm exports `Sched.WakeEndA` and `BodyEndA.ofWakeA` closes the body
  end from the end record.

No named premise beyond those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3SendNoblockA
import Fl4ProofsA64.P3.Stage3ReplyDetachedA
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
import Fl4ProofsA64.P3.Stage3SendDonateArmA
import Fl4ProofsA64.P3.Stage3SendNoDonArmA
import Fl4ProofsA64.P3.Stage3FaultNoDonArmA
import Fl4ProofsA64.P3.Stage3ReplyArmA
import Fl4ProofsA64.P3.Stage3ReplyFaultArmA
import Fl4ProofsA64.P3.Stage3SendBlkArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **Non-blocking send with no receiver in the dispatch top's shape.** -/
theorem JSyscallA.sendNoblockDispA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot false call don fp buf extra (fun σ' =>
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
      sendIpc (Z := Unit) false call badge.bv grant grantReply don σ.curThread (specPtr p) σ' =
        ({((), σ')}, False)) := by
  obtain ⟨xc, σ1, s1, hkc, e1, hsp, hspec, hdec, J1⟩ :=
    J.sendNoblockA (lbl := lbl) (len := len) (buf := buf) (call := call) (don := don) (fp := fp) hslot hcov hcap hext
      hp hk hc
  have B : BodyEndA σ σ1 m := BodyEndA.ofKeep J hkc (e1 ▸ BodyKeepA.refl _)
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, curW_keptA J.toJStage3A J1 B.2, A64RelS3.ofJ J1 B.1⟩

/-- **Reply on a detached reply object in the dispatch top's shape.** -/
theorem JSyscallA.replyDetachedDispA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hr : r ∈ Rp) {x : Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) (hdet : x.replyTcb = none) :
    DispPostA st AR ar nA n Z.Cs s a m lbl len slot blk call don fp buf extra (fun σ' =>
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ')}, False) ∧
      doReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ' = ({((), σ')}, False)) := by
  obtain ⟨xc, σ1, s1, hkc, e1, hsp, hspec, hdec, J1⟩ :=
    J.replyDetachedA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hslot
      hcov hcap hext hr hk hdet
  have B : BodyEndA σ σ1 m := BodyEndA.ofKeep J hkc (e1 ▸ BodyKeepA.refl _)
  exact ⟨.Ok (), s1, a, σ1, hdec, ⟨hsp, hspec⟩, curW_keptA J.toJStage3A J1 B.2, A64RelS3.ofJ J1 B.1⟩

/-- **Blocking send / call with no receiver waiting, in the dispatch top's shape.** -/
theorem JSyscallA.sendBlockDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot true call don fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (sendIpc (Z := Unit) true call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, Q, Rl, J2, B⟩ :=
    J.sendBlockA (lbl := lbl) (len := len) (buf := buf) (call := call) (don := don) (fp := fp) hA hM hPl hfm hCs h1
      hmb hmax htu hslot hcov hcap hext hSC hp hk hc
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, by rw [hspec]; exact Set.mem_singleton _⟩, curW_keptA J.toJStage3A J2 B.2,
    A64RelS3.ofJ J2 B.1⟩

/-- **Send to a waiting receiver (plain, or a call without grant) in the dispatch top's shape.** -/
theorem JSyscallA.sendRecvDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hbr0 : (call = false ∧ don = false) ∨ (call = true ∧ grant = false ∧ grantReply = false)) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, W, Q, Rl, J2⟩ :=
    J.sendRecvA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (fp := fp) hA hM hPl hfm hCs h1 hmb hmax htu hslot
      hcov hcap hext hSC hp hk hsnd hbr0
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

/-- **The donating call to a waiting receiver in the dispatch top's shape.** -/
theorem JSyscallA.sendDonateDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply blk fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hg : grant = true ∨ grantReply = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk true true fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (sendIpc (Z := Unit) blk true badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, W, Q, Rl, r, -, J2⟩ :=
    J.sendDonateA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (fp := fp) hA hM hPl hfm hCs h1 hmb hmax htu
      hslot hcov hcap hext hSC hp hk hsnd hg hrcv hV
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

/-- **The non-donating call to a waiting receiver in the dispatch top's shape.** -/
theorem JSyscallA.sendNoDonDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply blk fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hg : grant = true ∨ grantReply = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk true true fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (sendIpc (Z := Unit) blk true badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, W, Q, Rl, J2⟩ :=
    J.sendNoDonA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (fp := fp) hA hM hPl hfm hCs h1 hmb hmax htu
      hslot hcov hcap hext hSC hp hk hsnd hg hrcv
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

/-- **The fault delivery to a receiver with its own SC, with the body end** (`A64RelS3`). -/
theorem JSyscallA.faultNoDonRelA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fl4SpecA64.Fault} (F : UsrFaultA st (L.curW s) fe ty w0 w1 w2 f)
    (hOk : ∀ (rbo : Option ObjRef) (x : Tcb),
      FaultOKA (L := L) (faultWordsA st s (L.curW s) ty w0 w1 w2) (L.curW s) rbo x f)
    {p badge : U64} {sd rv g gr : Bool}
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False))
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hg : g = true ∨ gr = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      L.curW s2 = L.curW s ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s2 a σ2 m := by
  obtain ⟨σ2, s2, hm, hf, W, Q, Rl, J2⟩ :=
    J.faultNoDonA hA hPl hCs h1 hmb hmax htu F hOk hcap hgc hp hk hg hrcv
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨σ2, s2, hm, hf, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

/-- **The live Reply in the dispatch top's shape.** -/
theorem JSyscallA.replyLiveDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hte : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → ∀ p b rs, y.tcbTimeoutHandler = .endpointCap p b rs →
      ∃ ep ∈ E, p = specPtr ep) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, W, Q, Rl, stack', J2⟩ :=
    J.replyLiveA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hA hM hPl
      hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hte
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

/-- **The Reply to a faulted caller in the dispatch top's shape.** -/
theorem JSyscallA.replyFaultDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    {f : Fault}
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = some f)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hte : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → ∀ p b rs, y.tcbTimeoutHandler = .endpointCap p b rs →
      ∃ ep ∈ E, p = specPtr ep)
    (hok : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      FaultReplyOKA (L := L) s d
        (unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ((), σ') ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, W, Q, Rl, stack', J2⟩ :=
    J.replyFaultA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp) hA hM hPl
      hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hrcv hmax htu hconv hte hok
  have B := Sched.BodyEndA.ofWakeA J J2 W
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, curW_keptA J.toJStage3A J2 B.2, A64RelS3.ofJ J2 B.1⟩

end

end

end Fl4ProofsA64.P3
