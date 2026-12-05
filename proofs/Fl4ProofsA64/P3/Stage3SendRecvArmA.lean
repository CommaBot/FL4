/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2b): **Endpoint send to a waiting receiver, at the record**: the plain send
(`call = false`, no donation) and the call without grant (`call = true`, no grant and no grant-reply) of a sender
without a fault and without extra caps.

* `sendIpc_noGrant_cdA`, `sendIpc_noGrant_senderA`: a call without grant ignores `can_donate`, and leaves the sender
  `Inactive`.
* **`JStage3A.slotOffEwA`**: the cap slots of the typed heap are off the endpoint code's write set (the transfer's
  `hoff`).
* **`JSyscallA.sndRunA`**: the sender's scheduler facts after its Restart.
* **`JSyscallA.sendRecvA`**: `decode_invocation` on an Endpoint send cap whose endpoint holds waiting receivers: the
  receiver gets the message (registers and IPC buffer) and runs.
* **`JSyscallA.sendRecvDispA`**: the same arm in the dispatch top's shape (`DispPostA`).

[S] (scope selectors, `hbr`) `call = don = false`, or `call` with no grant and no grant-reply (any `don`); the sender
has no fault and no extra caps.
[P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `h1` (`numNodes = 1`: the receiver is on the current
core), `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3SendDonIrrelA
import Fl4ProofsA64.P3.Stage3SendNarrowA
import Fl4ProofsA64.P3.Stage3SendRecvFactsA
import Fl4ProofsA64.P3.Stage3RecvBufA
import Fl4ProofsA64.P3.Stage3RqDomPrioA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.Stage3SignalFootA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3IpcWakeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A call without grant does not read `can_donate`. -/
theorem sendIpc_noGrant_cdA (blk : Bool) (badge : Badge) (cd : Bool) (t e : ObjRef) :
    sendIpc (Z := Unit) blk true badge false false cd t e = sendIpc blk true badge false false false t e := by
  unfold sendIpc
  simp

/-- **A call without grant leaves the sender `Inactive`** (every outcome). -/
theorem sendIpc_noGrant_senderA {σ : State Unit} {t d e : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) (htd : t ≠ d) (blk : Bool) (badge : Badge) (cd : Bool) :
    ∀ x ∈ (sendIpc (Z := Unit) blk true badge false false cd t e σ).1, StIs t .inactive x.2 := by
  have skip : ∀ {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {Q : β → State Unit → Prop},
      (∀ a, HT (fun _ => True) (f a) Q) → HT (fun _ => True) (m >>= f) Q :=
    fun h => HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) h
  have tail : HT (StIs t .inactive) (do
      setThreadState (Z := Unit) d .running
      let destSc ← getTcbObjRef Tcb.tcbSchedContext d
      ifSporadicCurScTestRefillUnblockCheck destSc
      possibleSwitchTo d) (fun _ σ => StIs t .inactive σ) := by
    refine HT.bind (Q := fun _ σ => StIs t .inactive σ) ?_ fun _ => ?_
    · unfold Fl4SpecA64.setThreadState
      refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ h r hr y hy => ?_) fun _ σ h r hr => ?_
      · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
        rw [e] at hy
        exact h y (by simpa only [Function.update_of_ne htd] using hy)
      · rw [setThreadStateAct_eq] at hr
        have e : r = ((), stsAct σ d) := hr
        rw [e]
        exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
    refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ h r hr => by
      have e : r.2 = σ := ((threadGet_eqPres _ _) σ r hr).symm
      rw [e]; exact h) fun sc => ?_
    refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ h r hr =>
      (StIs.frame t .inactive).keep σ _ ((by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres :
        TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)) σ r hr) h) fun _ => ?_
    intro σ h r hr y hy
    exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)
  have block : HT (fun _ => True) (setThreadState (Z := Unit) t .inactive) (fun _ σ => StIs t .inactive σ) := by
    unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => StIs t .inactive σ) (fun σ _ r hr y hy => ?_) fun _ σ h r hr => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ t hr
      rw [e] at hy
      have : ({ x with tcbState := .inactive } : Tcb) = y := by simpa using hy
      rw [← this]
    · rw [setThreadStateAct_eq] at hr
      have e : r = ((), stsAct σ t) := hr
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  rw [sendIpc_noGrant_cdA]
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk true badge false false false t e)
      (fun _ s => StIs t .inactive s) from fun x hx => H σ rfl x hx
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    intro x hx
    refine (?_ : HT (fun _ => True) _ (fun _ s => StIs t .inactive s)) s trivial x hx
    refine skip fun _ => skip fun rs => ?_
    cases rs
    case blockedOnReceive a r dd =>
      dsimp only
      refine skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun fault => ?_
      simp only [Bool.false_eq_true, or_self, false_and, true_or, ↓reduceIte]
      exact HT.bind block fun _ => tail
    all_goals
      dsimp only
      intro s _ r hr
      obtain ⟨z, hz, -⟩ := mem_bindA.1 hr
      exact absurd hz (Set.notMem_empty _)

/-- **The slots are off the endpoint code's write set** (module docstring). -/
theorem JStage3A.slotOffEwA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E Rp Bf y ∧ ¬ EWrite Z.T E Rp Bf (wa y 8#u64) := by
  intro y hy
  have hP := J.sr.place
  obtain ⟨q, kq, off, hq, hsz, hyv, hk⟩ : ∃ q kq off, Z.th q = some kq ∧ off + 32 ≤ kq.size ∧
      y.val = q.val + off ∧ ((∃ r, kq = .cnode r) ∨ (kq = .tcb ∧ off + 32 ≤ 224)) := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, h1, h2⟩ := slotVA_of hP hr (j := i) (by rw [cnode_size]; omega)
      rw [hr] at hk
      cases hk
      exact ⟨p, _, 32 * i, hr, by omega, h2, Or.inl ⟨r, rfl⟩⟩
    · obtain ⟨k, hk, h1, h2⟩ := tcb_slotV hP ht hi
      rw [ht] at hk
      cases hk
      unfold tcbSlotsA at hi
      exact ⟨p, _, 32 * i, ht, by omega, h2, Or.inr ⟨rfl, by omega⟩⟩
  have hfit := hP.fit q kq hq
  have key : ∀ b : U64, y.val ≤ b.val → b.val < y.val + 16 → ¬ EWrite Z.T E Rp Bf b := by
    intro b b1 b2 c
    have oth : ∀ o z, Z.th o = some (.other z) → o.val ≤ b.val → b.val < o.val + z → False := by
      intro o z ho o1 o2
      by_cases e : q = o
      · subst e
        rw [hq] at ho
        cases ho
        rcases hk with ⟨r, h⟩ | ⟨h, -⟩ <;> cases h
      · have := hP.apart q o kq (.other z) hq ho e
        have hz : ObjKindA.size (.other z) = z := rfl
        omega
    have tcbk : ∀ u ∈ Z.T, u.val + 256 ≤ b.val → b.val < u.val + 4096 → False := by
      intro u hu u1 u2
      have hu' := (J.sr.thT u).2 hu
      have hz : ObjKindA.size .tcb = 4096 := rfl
      by_cases e : q = u
      · subst e
        rw [hq] at hu'
        cases hu'
        rcases hk with ⟨r, h⟩ | ⟨-, h224⟩
        · cases h
        · omega
      · have := hP.apart q u kq .tcb hq hu' e
        omega
    rcases c with ⟨e, he, c⟩ | ⟨r, hr, c⟩ | ⟨u, hu, c⟩ | c
    · exact oth e 16 (J.ipcPlace.endpoint e he) (by omega) (by omega)
    · exact oth r 32 (J.ipcPlace.reply r hr) (by omega) (by omega)
    · have hfu := (J.sr.core.tcbs u hu).fits
      rcases c with ⟨c1, c2⟩ | c
      · unfold TWOffN at c2
        exact tcbk u hu (by omega) (by omega)
      · unfold TL at c
        exact tcbk u hu (by omega) (by omega)
    · obtain ⟨p, len, hp, h1, h2⟩ := J.ipcPlace.buffer b c
      exact oth p len hp h1 h2
  have h8 : (wa y 8#u64).val = y.val + 8 := by
    rw [wa_valm]
    have : (8#u64 : U64).val = 8 := rfl
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨key y (le_refl _) (by omega), key _ (by omega) (by omega)⟩

/-- **The sender's scheduler facts after its Restart** (the blocking branch's `SndRunA`). -/
theorem JSyscallA.sndRunA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {σ1 : State Unit} {x : Tcb} (hr : runnable x.tcbState = true)
    (hq : ∀ d p, specPtr (L.curW s) ∉ σ1.readyQueues d p) (hrel : σ1.releaseQueue = σ.releaseQueue)
    (hact : σ1.schedulerAction = σ.schedulerAction) (hni : specPtr (L.curW s) ≠ σ1.idleThread) :
    SndRunA σ1 (specPtr (L.curW s)) x := by
  refine ⟨hr, ⟨hq, fun h => ?_⟩, fun u hu => absurd (hact ▸ hu) (J.noSwitch u), hni⟩
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  rw [hrel, J.sr.rest.rel] at h
  obtain ⟨u, hu, e⟩ := List.mem_map.1 h
  rw [specPtr_inj e] at hu
  have on : L.mem s (affA (L.curW s)) = L.cpu s := by
    have x := hCs _ (J.sr.core.aff _ htZ)
    have y := hCs _ J.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  exact (J.sr.core.released _ htZ).2 (on ▸ hu) J.cur.1

set_option maxHeartbeats 2000000 in
/-- **Send to a waiting receiver, at a syscall entry** (module docstring). -/
theorem JSyscallA.sendRecvGA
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
    (hbrG : (call = false ∧ don = false) ∨ (call = true ∧ grant = false ∧ grantReply = false) ∨
      (call = false ∧ don = true ∧ ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      SIKA σ.idleThread (fun o => o = σ.curThread ∨ o = specPtr d) (fun o => o = specPtr d) false σ1 σ2 ∧
      (call = false → ∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hws : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (fun b => b = stA (L.curW s)) := by
    refine writesIn_wr ?_
    rw [stA_eq]
    exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp)
  have hst1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA (L.curW s)) = sched.TS_RESTART :=
    rd_wr_eq (by rw [stA_eq]; exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp))
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1 hOS1 hws hst1
  set t := L.curW s with ht_def
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have kb1 : L.ksb s1 = L.ksb s := hws.1
  have cpu1 : L.cpu s1 = L.cpu s := hws.2.1
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have htZ : t ∈ Z.T := J.sr.curT
  set xt : Tcb := { xc with tcbState := .restart } with hxt
  have hkt : σ1.kheap (specPtr t) = some (.tcb xt) := by
    rw [hσ1, ← ct]; simp [stUpdA, setObjA, hxt]
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  -- the receiver
  obtain ⟨hep2, xs, -, hq, hQ, hB⟩ := J1.ep.at_ep hp hk1
  have hdx : d ∈ xs := by
    have : specPtr d ∈ xs.map specPtr := by rw [← hq]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hd : d ∈ Z.T := hQ.mem d hdx
  have hdst : (L.mem s1 (stA d)).val = 3 := (hB d hdx).1
  have hdb : L.mem s1 (Notif.tBlockA d) = p := (hB d hdx).2
  obtain ⟨xd, hkd, rd⟩ := J1.ep.tcb d hd
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (rd.st.symm.trans hdst)
  have htd : t ≠ d := fun h => by
    have : (L.mem s1 (stA t)).val = 3 := h ▸ hdst
    rw [hst1] at this
    unfold sched.TS_RESTART at this
    simp at this
  have hdt : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hkdσ : σ.kheap (specPtr d) = some (.tcb xd) := by
    rw [← hkd, hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne hdt]
  -- the sender and the receiver in the spec
  obtain ⟨hft, hcaps⟩ : xt.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) := hsnd xc hkc
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J1.j.1.sch.core]; exact hCs _ J1.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J1.iplaced J1.ipcPlace hc hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s1 σ1 := ⟨Z.Q, Z.R, J1.sr⟩
  have hdth : Z.th d = some .tcb := (J1.sr.thT d).2 hd
  have hon : L.mem s1 (affA d) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff d hd)
    have y := hCs _ J1.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnb : tsCode xt.tcbState ≠ 3 := by simp [hxt, tsCode]
  have hu := J1.bufFrameA hd hkd true
  have hrep := J1.repOKA hd
  have hoff := J1.slotOffEwA
  have hidle : specPtr t ≠ σ1.idleThread ∧ specPtr d ≠ σ1.idleThread := by
    obtain ⟨x, hx, hs⟩ := J1.sinv.idleTcb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hkt] at hx; cases hx; cases hs
    · rw [← h, hkd] at hx; cases hx; rw [hstd] at hs; cases hs
  obtain ⟨don0, hbr0, hdon⟩ : ∃ don0 : Bool,
      ((call = false ∧ don0 = false) ∨ (call = true ∧ grant = false ∧ grantReply = false)) ∧
      (don0 = don ∨ (call = false ∧ don = true ∧ don0 = false ∧ xd.tcbSchedContext ≠ none)) := by
    rcases hbrG with h | h | ⟨hc, hd, hs⟩
    · exact ⟨don, Or.inl h, Or.inl rfl⟩
    · exact ⟨don, Or.inr h, Or.inl rfl⟩
    · exact ⟨false, Or.inl ⟨hc, rfl⟩, Or.inr ⟨hc, hd, rfl, hs xd hkdσ⟩⟩
  have hbr : (call = false ∧ xt.tcbFault = none ∧ don0 = false) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧
        ((grant = false ∧ grantReply = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
        SndRunA σ1 (specPtr t) xt) := by
    rcases hbr0 with ⟨hc0, hd0⟩ | ⟨hc1, hg, hgr⟩
    · exact Or.inl ⟨hc0, hft, hd0⟩
    · refine Or.inr ⟨Or.inl hc1, Or.inl ⟨hg, hgr⟩, J.sndRunA hCs h1 (by rw [hxt]; rfl) (fun dm pr hm => ?_) rfl rfl
        hidle.1⟩
      refine J1.sinv.ctQ (by show σ.schedulerAction = .resumeCurThread; rw [J.sr.sch.act]; unfold actOfA; rw [if_pos J.actW]) dm pr ?_
      rw [show σ1.curThread = specPtr t from ct]
      exact hm
  have body0 := send_ipc_recvA (st := st) (ar := ar) hO hF J1.iplaced.e J1.sr.place s1 a σ1 J1.ep hSR J1.j.1.st
    J1.j.1.cv J1.bufCover J1.bufNative hoff htZ ((J1.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge grant
    grantReply blk call don0 (Or.inl ⟨hft, hcaps⟩) hbr
  have fpw0 := send_ipc_recv_fpA (st := st) (ar := ar) hO hF J1.iplaced.e J1.sr.place s1 a σ1 J1.ep hSR J1.j.1.st
    J1.j.1.cv J1.bufCover J1.bufNative hoff htZ ((J1.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge grant
    grantReply blk call don0 (Or.inl ⟨hft, hcaps⟩) hbr
  obtain ⟨body, fpw, hflip⟩ :
      (endpoint.send_ipc st ar s1 a blk call badge grant grantReply don t p ⦃ r => r.2 = a ∧
        ¬ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don (specPtr t) (specPtr p) σ1).2 ∧
        ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don (specPtr t) (specPtr p) σ1).1 ∧
          EpStateRel Z.T E Rp Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
          FpA st Z.T E Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ1 s1 r.1 ⦄) ∧
      (endpoint.send_ipc st ar s1 a blk call badge grant grantReply don t p ⦃ r => WritesIn st s1 r.1
        (SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ1 s1 t p d (call = true ∨ xt.tcbFault ≠ none)) ⦄) ∧
      sendIpc (Z := Unit) blk call badge.bv grant grantReply don (specPtr t) (specPtr p) σ1 =
        sendIpc (Z := Unit) blk call badge.bv grant grantReply don0 (specPtr t) (specPtr p) σ1 := by
    rcases hdon with e | ⟨hc, hdt', hd0, hdsc⟩
    · subst e
      exact ⟨body0, fpw0, rfl⟩
    · have hscw : ∀ s' σ', IpcSchedRelA st Z m κ s' σ' → ∀ y : Tcb, σ'.kheap (specPtr d) = some (.tcb y) →
          y.tcbSchedContext ≠ none → L.mem s' (scA d) ≠ 0#u64 := by
        rintro s' σ' ⟨Q', R', sr'⟩ y hy hne h0
        obtain ⟨z, hz, hzs⟩ := sr'.sch.tcb _ hd
        rw [hy] at hz
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
        rw [hzs, optScA, if_pos h0] at hne
        exact hne rfl
      have bD := send_ipc_recvDonA (st := st) (ar := ar) hO hF J1.iplaced.e J1.sr.place s1 a σ1 J1.ep hSR J1.j.1.st
        J1.j.1.cv J1.bufCover J1.bufNative hoff htZ ((J1.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge
        grant grantReply blk (Or.inl ⟨hft, hcaps⟩) hft hdsc (J1.bufAlign0A hd hkd true) hscw
      have fD := send_ipc_recv_fpDonA (st := st) (ar := ar) hO hF J1.iplaced.e J1.sr.place s1 a σ1 J1.ep hSR J1.j.1.st
        J1.j.1.cv J1.bufCover J1.bufNative hoff htZ ((J1.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge
        grant grantReply blk (Or.inl ⟨hft, hcaps⟩) hft hdsc (J1.bufAlign0A hd hkd true) hscw
      obtain ⟨-, eb, -, -, heq, -⟩ := exists_of_specA bD
      subst hc hdt' hd0
      refine ⟨WP.spec_mono bD fun r h => ⟨h.1, h.2.1, h.2.2.2⟩,
        WP.spec_mono fD fun r h => h.mono fun b hb => ?_, heq⟩
      rcases hb with hb | hb | hb | hb | hb
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
      · exact hb.1.elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
  -- P1's invariants after the send
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J1.j7.unp
  have I := J1.delIn hA hPl W
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have kt := spec_at (sched.set_thread_state.restart_blk (Es := ∅) s t (BXI.blk J.sys.ent.bxi)
    htH (runnable_ok J.running).1 (runnable_ok J.running).2) hst
  have D := J.decPreA hslot hext
  have kt1 := kt.2.2.2
  have hc1 := D.cb.restart (BXI.blk J.sys.ent.bxi).1.choose_spec.choose_spec.tcbs kt1 kt.2.2.1
  have hH : H p = some .ep := J.utIpc.ep p hp
  have P := (J.toJStage3A.sysPlace hext hslot hcov).keepO hOS1 kb1
  have hnames : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s1 x) p k := fun k hk' => by
    rw [hH] at hk'
    cases hk'
    exact ⟨slot, hslot, by rw [hOS1.capA hslot, hcap]; exact names_ep⟩
  have hsc1 : L.mem s1 (scA t) ≠ 0#u64 := by rw [kt1.scf htH]; exact J.cur.2
  have p1 := Fl4ProofsA64.P1.W7.R.ST.endpoint.send_ipc.recvS (st := st) (ar := ar) (Vc' := Z.V) (Vc := Z.V)
    (Ub := Ub) (Pt := Pt) hA a blk call badge grant grantReply don t p P (BXI.blk J1.sys.ent.bxi) I.del.sca I.ts
    J1.sys.sysl J1.symL hH (by rw [epState_eq]; exact hep2) hnames hc1
    (by rw [hst1]; unfold sched.TS_RESTART sched.TS_INACTIVE; decide) (fun _ => hsc1)
    (D.rv.restart kt1 (D.rv.zero htH D.nvm))
  obtain ⟨⟨s2, a2⟩, eb, ⟨⟨ha2, -, σ2, hmem, E2, ⟨Q, Rl, sr2⟩, w⟩, wn⟩, p1post⟩ :=
    exists_of_specA (WP.spec_and (WP.spec_and body fpw) p1)
  simp only at ha2 eb E2 sr2 w wn p1post
  subst ha2
  have blk2 := p1post.2.2.1
  have hdec : syscall.decode_invocation st ar s a2 lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a2) := by
    rw [hcap, decodeEndpoint_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, ← ht_def, hst]
    rw [show endpoint.send_ipc st ar s1 a2 blk call badge grant grantReply don t p = ok (s2, a2) from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  -- the spec outcome's record facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr d with hNdef
  have hmem0 : ((), σ2) ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don0 (specPtr t) (specPtr p) σ1).1 :=
    hflip ▸ hmem
  have hDon : DonA σ1 (specPtr t) xt := by
    intro sc hsc
    obtain ⟨y, k, hy, hb⟩ := J1.sr.inv.back (specPtr t) xt sc hkt hsc
    refine ⟨fun h => ?_, fun y' k' hy' => by rw [hy] at hy'; cases hy'; exact hb⟩
    obtain ⟨x, yi, ki, -, -, hyi, hti⟩ := J1.sinv.idleSc
    rw [h, hyi] at hy
    cases hy
    exact hidle.1 (Option.some.inj (hb.symm.trans hti))
  have hal := J1.bufAlign0A hd hkd true
  have K : SIKA σ1.idleThread M Nq false σ1 σ2 := by
    have key : ∀ cd : Bool, cd = false →
        ((), σ2) ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply cd (specPtr t) (specPtr p) σ1).1 →
        SIKA σ1.idleThread M Nq false σ1 σ2 := fun cd hcd h =>
      sendIpc_recv_sikA (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal blk call
        badge.bv grant grantReply cd hcaps (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
        (fun c => by rw [hcd] at c; cases c)
        (fun _ => ⟨hcd, hbr0.imp And.left (fun h => Or.inl h.2) |>.elim Or.inl Or.inr⟩) _ h
    rcases hbr0 with ⟨-, hd0⟩ | ⟨hc1, hg, hgr⟩
    · exact key don0 hd0 hmem0
    · refine key false rfl ?_
      rw [hc1, hg, hgr] at hmem0 ⊢
      rwa [sendIpc_noGrant_cdA] at hmem0
  have hact : ActTcbA σ1 (specPtr t) := by
    have h := (J1.schedValid.act J.act (fun c => hidle.1 (ct ▸ c))).1
    obtain ⟨x, sc', ex, es, a'⟩ := h
    exact ⟨x, sc', ct ▸ ex, es, a'⟩
  have Qs : QSendA σ1 σ2 := by
    have key : ∀ cd : Bool, (cd = true → xt.tcbSchedContext ≠ none) →
        ((), σ2) ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply cd (specPtr t) (specPtr p) σ1).1 →
        QSendA σ1 σ2 := fun cd hcd h =>
      sendIpc_recv_qsA (i := σ1.idleThread) (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd
        hal blk call badge.bv grant grantReply cd (Or.inl ⟨hft, hcaps⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1
        hidle.2 hDon hcd (fun _ => scActive_of_actTcbA hact hkt)
        (fun e' r dd h => by
          obtain ⟨xr, k, b⟩ := J1.repOKA hd xd hkd e' r dd h
          exact ⟨xr, k, by rw [b]; simp⟩) _ h
    rcases hbr0 with ⟨-, hd0⟩ | ⟨hc1, hg, hgr⟩
    · exact key don0 (fun c => by rw [hd0] at c; cases c) hmem0
    · refine key false (fun c => by cases c) ?_
      rw [hc1, hg, hgr] at hmem0 ⊢
      rwa [sendIpc_noGrant_cdA] at hmem0
  have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σ1 σ2 :=
    sendIpc_recv_ufrA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal blk call badge.bv grant grantReply
      don0 hcaps _ hmem0
  have sv : SchedValidA σ2 :=
    sendIpc_recv_schedValidA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal blk call badge.bv grant
      grantReply don0 hcaps hstd
      (hbr0.elim Or.inl fun h => Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩)) J1.schedValid J1.rqDomPrioA _ hmem0
  have run : StIs (specPtr d) .running σ2 := sendIpc_recv_runningA hk1 blk call badge.bv grant grantReply don0 _ hmem0
  -- the senders and receivers before and after
  have hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ1.kheap (specPtr u) = some (.tcb x) →
      (x = xt ∨ x = xd) := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [h, hkt] at hx; cases hx; exact Or.inl rfl
    · rw [h, hkd] at hx; cases hx; exact Or.inr rfl
  have hst2 : call = false → L.mem s2 (stA t) = L.mem s1 (stA t) := fun hc0 => by
    have hta := J1.sr.core.tcbs t htZ
    refine wn.mem_eq (a_st hta).1 ?_
    have hv := Endp.val_st hta
    rintro (c | ⟨r, hr, c⟩ | ⟨c, -⟩ | c | c)
    · have apart : ∀ u ∈ Z.T, u ≠ t → u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := fun u hu ne => by
        have := J1.sr.place.apart u t .tcb .tcb ((J1.sr.thT u).2 hu) ((J1.sr.thT t).2 htZ) ne
        have hsz : ObjKindA.size .tcb = 4096 := rfl
        omega
      rcases c with c | ⟨u, hu, -, c⟩ | ⟨r, c⟩ | c
      · have := J1.iplaced.e.et p hp t htZ; unfold Endp.EW at c; omega
      · have := (J1.iplaced.e.tcb u hu).fits
        unfold TL at c
        by_cases e : u = t
        · subst e; omega
        · have := apart u hu e; omega
      · rw [Endp.regA_val (J1.iplaced.e.tcb d hd) (regIdxA_lt r)] at c
        have := regIdxA_lt r
        have := apart d hd htd.symm
        omega
      · have := J1.iplaced.e.bt _ c t htZ; omega
    · have := J1.iplaced.e.rt r hr t htZ
      rw [c, Endp.rTcbA_val] at hv
      omega
    · rcases c with c | c
      · rw [hc0] at c; cases c
      · exact c hft
    · have h' := congrArg (fun w : U64 => w.val) c
      simp only [hv, Endp.val_st (J1.iplaced.e.tcb d hd)] at h'
      exact htd (UScalar.eq_of_val_eq (by omega))
    · rw [stA_eq] at c
      exact J1.tcbWord_offMwrA htZ (by simp) (by simp) c
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ2.kheap (specPtr u) = some (.tcb x) →
      epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [specPtr_inj h] at hx
      rcases hbr0 with ⟨hc0, -⟩ | ⟨hc1, hg, hgr⟩
      swap
      · rw [hc1, hg, hgr] at hmem0
        rw [sendIpc_noGrant_senderA hk1 (fun e => hdt e.symm) blk badge.bv don0 _ hmem0 x hx]
        exact ⟨rfl, fun _ h => by cases h⟩
      obtain ⟨y, hy, r⟩ := E2.tcb t htZ
      rw [hx] at hy
      cases hy
      have h2 : tsCode x.tcbState = 2 := by rw [← r.st, hst2 hc0, hst1]; unfold sched.TS_RESTART; rfl
      cases hs : x.tcbState with
      | blockedOnNotification p => rw [hs] at h2; simp [tsCode] at h2
      | ext e => exact ⟨rfl, fun _ h => by cases h⟩
      | blockedOnReceive _ _ _ => rw [hs] at h2; simp [tsCode] at h2
      | blockedOnSend _ _ => rw [hs] at h2; simp [tsCode] at h2
      | blockedOnReply _ => rw [hs] at h2; simp [tsCode] at h2
      | _ => exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx
      rw [run x hx]
      exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s1) (L.mem s2) :=
    J1.ntfnWait_sendA htZ hp hd hdb (wn.mono fun _ h => Or.inl h)
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) := WritesIn.mono w fun _ => Or.inl
  have wN : WritesIn st s1 s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) :=
    w.mono fun _ h => h.elim (ewrite_stepNA_buf J1.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkt] at hy; cases hy; cases hs
    · rw [h, hkd] at hy; cases hy; rw [hstd] at hs; cases hs
  have sinv : SInvXA σ2 m n := by
    refine K.sinv J1.sinv notM (fun h => h.elim (fun h => hidle.1 h.symm) fun h => hidle.2 h.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy dm pr hm
      rcases hy with rfl | rfl
      · refine J1.sinv.ctQ (by show σ.schedulerAction = .resumeCurThread; rw [J.sr.sch.act]; unfold actOfA; rw [if_pos J.actW]) dm pr ?_
        rw [show σ1.curThread = specPtr t from ct]
        exact hm
      · obtain ⟨x, hx, hr⟩ := J1.sinv.rq dm pr _ hm
        rw [hkd] at hx; cases hx; rw [hstd] at hr; cases hr
    · intro y hy
      cases hy
      refine ⟨fun h => hdt (h.trans (show σ1.curThread = specPtr t from ct)), hidle.2, fun c hc' h =>
        notM c hc' (Or.inr h), fun z hz => by rw [run z hz]; rfl⟩
    · intro y hy
      cases hy
      exact ⟨xd, hkd⟩
    · exact J.noSwitch
    · intro y hy hr
      rcases hy with rfl | rfl
      · have hnr : σ1.curThread ∉ σ1.releaseQueue := J.toJStage3EntryA.curInv.notRel
        exact hnr (by rw [show σ1.curThread = specPtr t from ct]; exact hr)
      · obtain ⟨x, hx, hrn⟩ := J1.sinv.rlsRun _ hr
        rw [hkd] at hx; cases hx; rw [hstd] at hrn; cases hrn
    · exact J1.sidle.rdyA J1.sinv
    · refine K.mfA J1.sinv fun p hp x hx => ?_
      rcases hp with rfl | rfl
      · rw [hkt] at hx; cases hx; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> simp only [hxt] at h <;> cases h
      · rw [hkd] at hx; cases hx; rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s1 (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · rw [hst1] at h; revert h; unfold sched.TS_RESTART sched.TS_RUNNING_VM; decide
    · rw [h] at hdst; revert hdst; unfold sched.TS_RUNNING_VM; decide
  have ntfn := J1.ntfn_ipcA wI K E2 wk (fun u hu hm x hx p h => by
    rcases hMs u hu hm x hx with rfl | rfl
    · cases h
    · rw [hstd] at h; cases h) (fun u hu hm x hx => (after u hu hm x hx).2)
  have hwake : Sched.WakeEndA σ σ2 := by
    have E3 := Sched.sendIpc_recv_endA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal blk call badge.bv
      grant grantReply don0 (Or.inl ⟨hft, hcaps⟩) hstd
      (hbr0.elim (fun h => Or.inl ⟨h.1, h.2, hft⟩) fun h => Or.inr (Or.inl ⟨Or.inl h.1, Or.inl h.2⟩))
      J1.schedValid J1.rqDomPrioA J.noSwitch hDon hidle.1 hidle.2 _ hmem0
    have B : Sched.BLA σ1 σ2 := Sched.sendIpc_recv_blA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal
      blk call badge.bv grant grantReply don0 hcaps _ hmem0
    have B0 : Sched.BLA σ σ1 := Sched.BLA.tcbW hkc
    refine ⟨PreO.trans B0 B, E3.1, fun hres x hx => ?_⟩
    cases call with
    | true => exact absurd hres (E3.2 ⟨show σ1.curThread = specPtr t from ct, Or.inl rfl⟩)
    | false =>
      rw [ct] at hx
      obtain ⟨y, hy, r⟩ := E2.tcb t htZ
      rw [hx] at hy
      cases hy
      have h2 : tsCode x.tcbState = 2 := by rw [← r.st, hst2 rfl, hst1]; unfold sched.TS_RESTART; rfl
      right
      revert h2
      cases x.tcbState <;> intro h2 <;> first | rfl | (simp [tsCode] at h2) | (rename_i e; cases e; simp [tsCode] at h2)
  have hK : SIKA σ.idleThread (fun o => o = σ.curThread ∨ o = specPtr d) (fun o => o = specPtr d) false σ1 σ2 := by
    rw [ct]; exact K
  have hres : call = false → ∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart := by
    intro hc0 x hx
    rw [ct] at hx
    obtain ⟨y, hy, r⟩ := E2.tcb t htZ
    rw [hx] at hy
    cases hy
    have h2 : tsCode x.tcbState = 2 := by rw [← r.st, hst2 hc0, hst1]; unfold sched.TS_RESTART; rfl
    revert h2
    cases x.tcbState <;> intro h2 <;> first | rfl | (simp [tsCode] at h2) | (rename_i e; cases e; simp [tsCode] at h2)
  refine ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, by rw [ct]; exact hmem, hdec, hwake, hK, hres, Q, Rl, ?_⟩
  exact J1.of_ipcStepUA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN U2.1 U2.2.1 Qs
    (J1.specZero_of_recvBufA hd hkd U2.2.2) (fun _ _ => rfl) (BlkOK.bxi blk2) sysl symL
    userOK j7 sr2 E2 ntfn (J1.reply_ipcA (WritesIn.mono w fun _ h => h) K) J1.deadExt.reply K.ipcKeep (J1.tw_ipcA wI) sinv (K.sidle J1.sidle notM (J1.sidle.rdyA J1.sinv))
    (J1.runVcpu_ipcA wI K E2 hMv) (J1.blkQ_ipcA K E2 wk after) sv

/-- **`sendRecvGA` without the donating plain send.** -/
theorem JSyscallA.sendRecvA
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
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendIpc (Z := Unit) blk call badge.bv grant grantReply don σ.curThread (specPtr p) σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  obtain ⟨xc, σ1, σ2, s2, h1', h2', h3, h4, h5, h6, -, -, h7⟩ :=
    J.sendRecvGA (lbl := lbl) (len := len) (buf := buf) (fp := fp) hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap
      hext hSC hp hk hsnd (hbr0.imp id Or.inl)
  exact ⟨xc, σ1, σ2, s2, h1', h2', h3, h4, h5, h6, h7⟩

end

end

end Fl4ProofsA64.P3
