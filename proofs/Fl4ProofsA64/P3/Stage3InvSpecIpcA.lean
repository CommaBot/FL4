/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the IPC group's spec side** (`InvSpecA`): for each arm of `IpcScopeA`, the
spec decode at the looked-up cap and the perform, from the arm's own outcome.

The shape every group follows: `<Group>.invSpecA` takes the group's scope, FL4's decode at the invoked slot, the
outcome `Out σ'`, and the front-end facts (message info, the looked-up slot and cap, the message words), and gives
`InvSpecA`. `done = false` (preemption) is excluded by the arm's own decode result.

Named premises: those of `IpcScopeA`'s arms. New module.
-/
import Fl4ProofsA64.P3.Stage3DispIpcA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.CnodeCancelA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.UtDecodeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A detached Reply executes no transfer (FL4's `fl4DoReplyTransfer`). -/
theorem fl4ReplyTransfer_detached_specA {σ : State Unit} {t r : ObjRef} {grant : Bool} {x : Reply}
    (hk : σ.kheap r = some (.reply x)) (h : x.replyTcb = none) :
    fl4DoReplyTransfer (Z := Unit) t r grant σ = ({((), σ)}, False) := by
  unfold fl4DoReplyTransfer
  rw [Sched.nd_bind_oneSc (Endp.getReplyTcb_eq hk), h]
  rfl

theorem single_fstA_pair {σ σ' : State Unit}
    (h : (({((), σ)} : Set (Unit × State Unit)), False) = ({((), σ')}, False)) : σ = σ' :=
  (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (Prod.mk.inj h).1)).2

set_option maxHeartbeats 4000000 in
/-- **The IPC group's `InvSpecA`** (module docstring). -/
theorem IpcScopeA.invSpecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {slot buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : State Unit → Prop}
    (h : IpcScopeA st Z OS N E Rp ar s σ m info.label (msgLenA info buf) slot blk call don fp buf extra Out)
    (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {buffer : Option ObjRef} (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) blk call don fp buf
      extra = ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {args : List Data}
    (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hmi := F.hmi
  have hsl := F.hslot
  have hab := F.habs
  have hmrs := F.hargs
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have done_of : r = .Ok () → done = true := fun e => by
    rcases hdone with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · rw [e] at h; cases h
  have sigTail : ∀ (p badge : U64) (recv : Bool) (σ1' : State Unit),
      capA st s slot = .Notification p badge true recv → r = .Ok () →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) →
      ((), σ') ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1').1 →
      InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
    intro p badge recv σ1' hcap hr hsp hspec
    rw [done_of hr]
    have hc2 : CapEqA (.Notification p badge true recv) c := hcap ▸ hc.2
    have e : absCapA (.Notification p badge true recv) = c := hc2
    refine ⟨.invokeNotification (specPtr p) badge.bv, σ1', ?_, hsp, ?_, fun h => by first | cases h | simp_all⟩
    · rw [← e, decodeNotification_specA, if_pos rfl]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeNotification (specPtr p) badge.bv) =
          (do withoutPreemption <| sendSignal (specPtr p) badge.bv
              Fl4Spec.NonDetE.returnOk []) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run, ExceptT.run_bind]
      exact mem_bindA.2 ⟨(.ok (), σ'), liftE_memA hspec, Set.mem_singleton _⟩
  have ctk : ∀ σ1', setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) →
      σ1'.curThread = σ.curThread := fun σ1' h =>
    ((KPresBInst.pres : KPresB (setThreadState (Z := Unit) σ.curThread .restart)) σ ((), σ1')
      (by rw [h]; exact Set.mem_singleton _)).ct
  have one : ∀ σ1 σ1' : State Unit, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) → σ1' = σ1 := fun _ _ h h' =>
    (single_fstA_pair (h'.symm.trans h))
  have epTail : ∀ (p badge : U64) (recv g gr : Bool) (σ1' : State Unit),
      capA st s slot = .Endpoint p badge true recv g gr → r = .Ok () →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) →
      ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv g gr don σ.curThread (specPtr p) σ1').1 →
      InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
    intro p badge recv g gr σ1' hcap hr hsp hspec
    rw [done_of hr]
    have hc2 : CapEqA (.Endpoint p badge true recv g gr) c := hcap ▸ hc.2
    have e : absCapA (.Endpoint p badge true recv g gr) = c := hc2
    refine ⟨.invokeEndpoint (specPtr p) badge.bv g gr, σ1', ?_, hsp, ?_, fun h => by first | cases h | simp_all⟩
    · rw [← e, decodeEndpoint_specA, if_pos rfl]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeEndpoint (specPtr p) badge.bv g gr) =
          withoutPreemption (do
            let thread ← Fl4Spec.NonDet.gets fun s : State Unit => s.curThread
            sendIpc blk call badge.bv g gr don thread (specPtr p)
            return []) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run]
      refine liftE_memA ?_
      rw [nd_gets_bindSc, ctk _ hsp]
      exact mem_bindA.2 ⟨((), σ'), hspec, Set.mem_singleton _⟩
  have repTail : ∀ (q : U64) (g : Bool) (σ1' : State Unit),
      capA st s slot = .Reply q g → r = .Ok () →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) →
      ((), σ') ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr q) g σ1').1 →
      InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
    intro q g σ1' hcap hr hsp hspec
    rw [done_of hr]
    have hc2 : CapEqA (.Reply q g) c := hcap ▸ hc.2
    have e : absCapA (.Reply q g) = c := hc2
    refine ⟨.invokeReply (specPtr q) g, σ1', ?_, hsp, ?_, fun h => by first | cases h | simp_all⟩
    · rw [← e, decodeReply_specA]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeReply (specPtr q) g) =
          Fl4Spec.NonDetE.liftE (do
            let sender ← Fl4Spec.NonDet.gets fun s : State Unit => s.curThread
            fl4DoReplyTransfer sender (specPtr q) g
            return []) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run]
      refine liftE_memA ?_
      rw [nd_gets_bindSc, ctk _ hsp]
      exact mem_bindA.2 ⟨((), σ'), hspec, Set.mem_singleton _⟩
  have hn : fl4A64Platform.numNodes = 1 → fl4A64Platform.numNodes ≤ n := fun h1 =>
    h1.symm ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) J.sinv.mc.curCore_lt)
  cases h with
  | @sendNoblock p badge _ _ _ _ recv g gr _ _ _ _ x hslot hcov hcap hext hp hk hc0 =>
    obtain ⟨xc, σ1, s1, -, -, -, -, hdec, -⟩ :=
      J.sendNoblockA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (call := call) (don := don) (fp := fp)
        hslot hcov hcap hext hp hk hc0
    obtain ⟨hsp, hspec⟩ := hOut
    exact epTail p badge recv g gr σ' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp
      (by rw [hspec]; exact Set.mem_singleton _)
  | @sendBlock p badge _ _ _ _ recv g gr _ _ _ _ x hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hc0 =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.sendBlockA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (call := call) (don := don) (fp := fp)
        hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hc0
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact epTail p badge recv g gr σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @sendRecv p badge _ _ _ _ recv g gr _ _ _ _ _ d q hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hbr0 =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.sendRecvA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (fp := fp)
        hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hbr0
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact epTail p badge recv g gr σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @sendDonate p badge _ _ _ _ recv g gr _ _ _ d q hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv hV =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.sendDonateA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (fp := fp)
        hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv hV
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact epTail p badge recv g gr σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @sendNoDon p badge _ _ _ _ recv g gr _ _ _ d q hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.sendNoDonA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (fp := fp)
        hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hg hrcv
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact epTail p badge recv g gr σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @replyDetached q _ _ _ _ g _ _ _ _ _ x hslot hcov hcap hext hr hk hdet =>
    obtain ⟨xc, σ1, s1, hkc, e1, -, -, hdec, -⟩ :=
      J.replyDetachedA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (call := call)
        (don := don) (fp := fp) hslot hcov hcap hext hr hk hdet
    obtain ⟨hsp, -⟩ := hOut
    have ne : specPtr q ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
    obtain ⟨xc2, σ12, s12, hkc2, e2, hsp2, -⟩ :=
      J.replyDetachedA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (call := call)
        (don := don) (fp := fp) hslot hcov hcap hext hr hk hdet
    have es : σ' = σ12 := one _ _ hsp2 hsp
    have hk1 : σ'.kheap (specPtr q) = some (.reply x) := by
      rw [es, e2]; simp only [stUpdA, setObjA, Function.update_of_ne ne]; exact hk
    refine repTail q g σ' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp ?_
    rw [fl4ReplyTransfer_detached_specA (grant := g) (t := σ.curThread) hk1 hdet]
    exact Set.mem_singleton _
  | @replyLive q _ _ _ _ _ g _ _ _ _ _ _ hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.replyLiveA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (call := call)
        (don := don) (fp := fp) hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu
        hconv
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact repTail q g σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @replyFault q _ _ _ _ _ g _ _ _ _ _ _ _ hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hrcv hmax htu hconv hok =>
    obtain ⟨_, _, _, _, _, _, _, _, hdec, -⟩ :=
      J.replyFaultA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := blk) (call := call)
        (don := don) (fp := fp) hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hrcv hmax htu
        hconv hok
    obtain ⟨σ1', hsp, hspec⟩ := hOut
    exact repTail q g σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @signalWaiting p badge _ _ _ _ recv _ _ _ _ _ x q hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hw =>
    obtain ⟨xc, σ1, σ2, s2, -, -, -, -, hdec, -⟩ :=
      J.signalWaitingA hA hM hPl hfm hCs h1 (hn h1) hmb hmax htu (blk := blk) (call := call) (don := don) (fp := fp)
        (lbl := info.label) (len := msgLenA info buf) (buf := buf) hslot hcov hcap hext hSC hp hk hw
    obtain ⟨xc', σ1', -, -, hsp, hspec⟩ := hOut
    exact sigTail p badge recv σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @signalBoundRecv p badge _ _ _ _ recv _ _ _ _ _ x t e' xt ro d0 hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk
      hidle hb hkt hs =>
    obtain ⟨xc, σ1, σ2, s2, -, -, -, -, hdec, -⟩ :=
      J.signalBoundRecvA hA hM hPl hfm hCs h1 (hn h1) hmb hmax htu (blk := blk) (call := call) (don := don) (fp := fp)
        (lbl := info.label) (len := msgLenA info buf) (buf := buf) hslot hcov hcap hext hSC hp hk hidle hb hkt hs
    obtain ⟨xc', σ1', -, -, hsp, hspec⟩ := hOut
    exact sigTail p badge recv σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @signalRunningVm p badge _ _ _ _ recv _ _ _ _ _ x t xt hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk
      hidle hb hkt hs =>
    have hc : m.curCore < fl4A64Platform.numNodes := by
      rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
    obtain ⟨xc, σ1, σ2, s2, -, -, -, -, hdec, -⟩ :=
      J.signalRunningVmA hA hM hPl hfm hc hmb hmax htu hCs h1 (blk := blk) (call := call) (don := don) (fp := fp)
        (lbl := info.label) (len := msgLenA info buf) (buf := buf) hslot hcov hcap hext hSC hp hk hidle hb hkt hs
    obtain ⟨xc', σ1', -, -, hsp, hspec⟩ := hOut
    exact sigTail p badge recv σ1' hcap (Prod.mk.inj (okinj (hd.symm.trans hdec))).1 hsp hspec
  | @signalQuiet p badge _ _ _ _ recv _ _ _ _ _ x hcc hmb hmax htu hslot hcov hcap hext hSC hp hk hq =>
    obtain ⟨xc, σ1, σ2, s2, -, -, -, -, hdec, -⟩ :=
      J.signalQuietA hA hM hPl hfm hcc hmb hmax htu (blk := blk) (call := call) (don := don) (fp := fp)
        (lbl := info.label) (len := msgLenA info buf) (buf := buf) hslot hcov hcap hext hSC hp hk hq
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    obtain ⟨xc', σ1', -, -, hsp, hspec⟩ := hOut
    rw [done_of hr]
    have hc2 : CapEqA (.Notification p badge true recv) c := hcap ▸ hc.2
    have e : absCapA (.Notification p badge true recv) = c := hc2
    refine ⟨.invokeNotification (specPtr p) badge.bv, σ1', ?_, hsp, ?_, fun h => by first | cases h | simp_all⟩
    · rw [← e, decodeNotification_specA, if_pos rfl]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeNotification (specPtr p) badge.bv) =
          (do withoutPreemption <| sendSignal (specPtr p) badge.bv
              Fl4Spec.NonDetE.returnOk []) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run, ExceptT.run_bind]
      refine mem_bindA.2 ⟨(.ok (), σ'), liftE_memA ?_, Set.mem_singleton _⟩
      rw [hspec]
      exact Set.mem_singleton _
  | @cancelBadged _ _ _ _ index depth dest p b c0 cr cgs cg _ _ _ _ hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl
      hl2 hi hdp hres hdc hdOS =>
    obtain ⟨xc, σ1, σ2, s2, -, -, -, -, hdec, -⟩ :=
      J.cancelBadgedA hA hM hPl hfm hCs h1 hmb hmax htu (blk := blk) (call := call) (don := don)
        (lbl := info.label) (length := msgLenA info buf) (buf := buf) hslot hcov hcap hext hSC hlbl hl2 hi hdp hres hdc
        hdOS
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    obtain ⟨xc', σ1', -, -, hsp, hspec⟩ := hOut
    rw [done_of hr]
    -- the message words
    have hT : L.curW s ∈ Z.T := J.sr.curT
    have hRV : RegViewA (L.mem s) σ (L.curW s) := fun xs h => (J.ep.at_tcb hT h).regView
    have hmi' : getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False) := ct ▸ hmi
    have hmrs' : getMrs (Z := Unit) (specPtr (L.curW s)) buffer mi σ =
        ({((args.map fun w => (⟨w⟩ : U64)).map UScalar.bv, σ)}, False) := by
      have e : (args.map fun w => (⟨w⟩ : U64)).map UScalar.bv = args := by
        rw [List.map_map]; exact List.map_id _
      rw [e, ← ct]; exact hmrs
    obtain ⟨hlen, hargs, -⟩ := J.j.1.argsJ hRV hinfo hmi' hBV hmrs'
    obtain ⟨xs, hks, -, hmw, -⟩ := J.j.1.curViewA hRV
    have hlab : mi.miLabel = info.label.bv := by
      have e := single_fstA (hmi'.symm.trans (getMessageInfo_eqA hks))
      have hm := msg_info_specA (L := L) s (L.curW s)
      rw [hinfo, WP.spec_ok] at hm
      rw [e, hm.1, hmw]
      exact label_maskA _
    have h2 : 2 ≤ args.length := by
      have : (2#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
      rw [hlen, List.length_map] at this
      simpa using this
    obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
      match args, h2 with
      | y0 :: y1 :: rest, _ => exact ⟨y0, y1, rest, rfl⟩
    have e0 : (⟨y0⟩ : U64) = index := okinj ((hargs 0#u64 ⟨y0⟩ rfl).symm.trans hi)
    have e1 : (⟨y1⟩ : U64) = depth := okinj ((hargs 1#u64 ⟨y1⟩ rfl).symm.trans hdp)
    -- the target lookup
    have hP := J.j.1.place
    have hca : CapRelA (.CNode c0 cr cgs cg) c := hcap ▸ hc
    have hcv : CapValidA Z.th (.CNode c0 cr cgs cg) := by
      have h := J.j.1.cv _ (hab.isSlot hP)
      rw [capAtA_eq, ← hsl, hcap] at h
      exact h
    obtain ⟨r1, hr1, e2, he1, hrel1⟩ := spec_existsA
      (lookup_slot_for_cnode_op_refinesA Z.th s σ J.j.1.st J.j.1.cv false _ c hca hcv index depth)
    unfold cspace.lookup_target_slot at hres
    rw [hr1] at hres
    have er : r1 = .Ok dest := okinj hres
    subst er
    cases e2 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨hdsl, pd, hpd1, hpd, -⟩ := hrel1
      obtain ⟨ad, hcad, hgd⟩ := J.j.1.st.slot_capA hpd1 hpd
      have hcdest : capA st s (cslotAddrA dsl) = .Endpoint p b true true true true := by
        rw [← hdsl]; exact hdc
      have hadE : ad = .endpointCap (specPtr p) b.bv Fl4SpecA64.allRights := by
        have hcad' : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
        rw [hcdest] at hcad'
        have h : absCapA (.Endpoint p b true true true true) = ad := hcad'.2
        rw [← h]
        show Fl4SpecA64.Cap.endpointCap _ _ _ = _
        rw [(rightsOfA_all _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩]
      have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .cnodeCancelBadgedSends := by
        rw [hlab, hlbl, fl4LabelOf_bvA]
        have e : labNA (fl4_abi.label.CNodeCancelBadgedSends).val =
            .spec (.genInvocationLabel .cnodeCancelBadgedSends) := by
          rw [show (fl4_abi.label.CNodeCancelBadgedSends).val = 23 by simp [fl4_abi.label.CNodeCancelBadgedSends]]
          decide
        rw [e]
        have e' : invocationType (specLabelWord (.spec (.genInvocationLabel .cnodeCancelBadgedSends))) =
            .genInvocationLabel .cnodeCancelBadgedSends := invocationType_fromEnumA _
        unfold genInvocationType
        rw [e']
      have hlk : (lookupTargetSlot (Z := Unit) c (dataToCptr y0) (dataToNat y1)).run σ = ({(.ok dsl, σ)}, False) := by
        rw [← e0, ← e1] at he1
        exact he1
      have hrun := (dec_cancel_okA (excaps := excaps.map Prod.fst) (rest := rest) hg hlk).trans
        (cancelArm_runA (σ := σ) dsl hgd)
      have hy : hasCancelSendRights ad := by rw [hadE]; rfl
      rw [if_pos hy, hadE] at hrun
      have ec : c = .cnodeCap (specPtr c0) cr.val (bitsOfA cg.val cgs.val) := by
        have h : absCapA (.CNode c0 cr cgs cg) = c := hca.2
        exact h.symm
      refine ⟨.invokeCNode (.cancelBadgedSendsCall (.endpointCap (specPtr p) b.bv Fl4SpecA64.allRights)), σ1',
        ?_, hsp, ?_, fun h => by first | cases h | simp_all⟩
      · have dec : fl4DecodeInvocation (Z := Unit) call false mi.miLabel (y0 :: y1 :: rest) cptr sl c excaps buffer =
            Fl4Spec.NonDetE.liftME Fl4Invocation.invokeCNode
              (decodeCnodeInvocation (specLabelWord (fl4LabelOf mi.miLabel)) (y0 :: y1 :: rest) c
                (excaps.map Prod.fst)) := by
          rw [ec]; rfl
        rw [dec, run_liftME_okA hrun]
        exact rfl
      · unfold PerfSpecA
        rw [if_pos rfl]
        refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
        have run : fl4PerformInvocation (Z := Unit) blk call don
            (.invokeCNode (.cancelBadgedSendsCall (.endpointCap (specPtr p) b.bv Fl4SpecA64.allRights))) =
            (do invokeCnode (.cancelBadgedSendsCall (.endpointCap (specPtr p) b.bv Fl4SpecA64.allRights))
                Fl4Spec.NonDetE.returnOk []) := by
          cases blk <;> cases call <;> cases don <;> rfl
        rw [run, ExceptT.run_bind]
        exact mem_bindA.2 ⟨(.ok (), σ'), hspec, Set.mem_singleton _⟩

end

end

end Fl4ProofsA64.P3
