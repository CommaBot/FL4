/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`Recv` with a call or faulted sender waiting and a reply object, at the record**
(the reply-push arm): `handle_recv` with `can_reply = true` on an endpoint whose head sender is a call or faulted
sender with grant or grant-reply, with an unlinked reply object named by the REPLY register and a receiver holding its own SC. The
message is transferred, the reply is pushed (nothing is donated), and the sender becomes `BlockedOnReply`. P1's facts
come from `receive_ipc.rpw`.

* `recvPushFp_subA`: `RecvPushFpA`'s words are endpoint-code words, scheduler words or reply-object words.
* `JStage3A.ntfnWait_recvPushA`: the notification waiters across the push write set.
* **`JSyscallA.recvPushA`**: `HRecvPostA`.

[S] the endpoint holds waiting senders; its head sender has no fault and transfers no extra caps, or has a fault in
`FaultOKA`, or a timeout fault (`hsndF`; the timeout sender holds an SC, nothing is donated: `can_donate = false`),
holds an SC and is a call or faulted sender with grant or grant-reply (`hsnd`); the REPLY register names a reply object `rr` linked to no thread
(`hcapR`, `hunl`); `can_reply = true`; no bound notification, or one that is not
active and (when blocking) whose SC is not the receiver's (`BndOKA`); `numNodes = 1`.
The receiver holds an SC unless the sender has a timeout fault (`htsc0`; a timeout push never donates, so a passive
receiver is covered there). At a syscall entry it always does (`CurInvA.tcb`).
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendA
import Fl4ProofsA64.P3.Stage3RecvPushFpA
import Fl4ProofsA64.P3.Stage3RecvTmoPushFpA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3IpcGlueUA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 J7 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **`RecvPushFpA`'s words** (module docstring). -/
theorem recvPushFp_subA (PE : EPlaced Z.T E Rp Bf) {t e sd b : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hsd : sd ∈ Z.T)
    (h : RecvPushFpA st Z m Rp Bf σ s t e sd b) :
    EWrite Z.T E Rp Bf b ∨ MWrA (st := st) Z m σ s b ∨ RepWA Rp b := by
  have fld : ∀ u ∈ Z.T, ∀ k, TWOffN k → b.val = u.val + k → EWrite Z.T E Rp Bf b := fun u hu k hk hb =>
    Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl ⟨by omega, by rw [hb, Nat.add_sub_cancel_left]; exact hk⟩⟩))
  have st_ : ∀ u ∈ Z.T, b = stA u → EWrite Z.T E Rp Bf b := fun u hu c =>
    fld u hu 3328 (by unfold TWOffN; omega) (by rw [c]; exact Endp.val_st (PE.tcb u hu))
  rcases h with (c | c | c) | c | c
  · rcases c with c | ⟨u, hu, -, c⟩ | ⟨r, c⟩ | c
    · exact Or.inl (Or.inl ⟨e, he, c⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr c⟩)))
    · have h1 := regIdxA_lt r
      rw [Endp.regA_val (PE.tcb t ht) h1] at c
      exact Or.inl (fld t ht (256 + 8 * (regIdxA r).val) (by unfold TWOffN; omega) (by omega))
    · exact Or.inl (Or.inr (Or.inr (Or.inr c)))
  · exact Or.inl (st_ sd hsd c)
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)
  · exact Or.inl (fld sd hsd 3360 (by unfold TWOffN; omega) (by rw [c]; exact Endp.val_reply (PE.tcb sd hsd)))

variable (J0 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m) in
include J0 in
/-- **`NtfnWaitKeepA`** across the push write set (module docstring). -/
theorem JStage3A.ntfnWait_recvPushA {t e sd : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hsd : sd ∈ Z.T)
    (hsb : L.mem s (Notif.tBlockA sd) = e)
    (w : WritesIn st s s' (RecvPushFpA st Z m Rp Bf σ s t e sd)) :
    NtfnWaitKeepA Z.T N (L.mem s) (L.mem s') := by
  intro y hy hN
  have hP := J0.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have notE : ∀ u ∈ Z.T, L.mem s (Notif.tBlockA u) = e → u ≠ y := fun u _ hu c => by
    subst c
    rw [hu] at hN
    have := hP.ne e hN e he
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
      have := J0.sr.place.apart u y .tcb .tcb ((J0.sr.thT u).2 hu) ((J0.sr.thT y).2 hy) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    refine w.mem_eq hal ?_
    rintro ((c | c | c) | ⟨q', hq', c1, c2⟩ | c)
    · rcases c with c | ⟨u, hu, hub, c⟩ | ⟨r, c⟩ | c
      · have := hP.e.et e he y hy; unfold EW at c; omega
      · have := apart u hu (notE u hu hub)
        have := (hP.e.tcb u hu).fits
        unfold TL at c; omega
      · have hft := (hP.e.tcb t ht).fits
        have h1 := regIdxA_lt r
        rw [Endp.regA_val (hP.e.tcb t ht) h1] at c
        by_cases ety : t = y
        · subst ety; omega
        · have := apart t ht ety; omega
      · have := hP.e.bt _ c y hy; omega
    · have h1 : b.val = sd.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb sd hsd)
      have := apart sd hsd (notE sd hsd hsb)
      omega
    · rw [hb] at c
      exact J0.tcbWord_offMwrA hy (by omega) (by omega) c
    · have := hP.e.rt q' hq' y hy
      omega
    · have h1 : b.val = sd.val + 3360 := by rw [c]; exact Endp.val_reply (hP.e.tcb sd hsd)
      have := apart sd hsd (notE sd hsd hsb)
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

set_option maxHeartbeats 4000000 in
/-- **`Recv` with a call sender waiting, pushing the reply** (module docstring). -/
theorem RecvPreA.recvPushA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hunl : L.mem s (Endp.rTcbA rr) = 0#u64)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
      ∃ b, y.tcbFault = some (.timeout b))
    (htsc0 : ∀ x y, σ.kheap σ.curThread = some (.tcb x) → σ.kheap (specPtr sd) = some (.tcb y) →
      ¬ (y.tcbFault.elim false isTimeoutFault = true) → x.tcbSchedContext ≠ none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hbnd := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩
  -- the sender
  obtain ⟨hst1, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
  have hsdx : sd ∈ xs0 := by
    have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd hsdx).1
  have hsb : L.mem s (Notif.tBlockA sd) = p := (hB sd hsdx).2
  obtain ⟨xs, hks, rs⟩ := J.ep.tcb sd hsdT
  obtain ⟨e', dd, hsst⟩ := tsCode_four (rs.st.symm.trans hs4)
  obtain ⟨hssc, hsnd'⟩ := hsnd xs xt hks hkc
  obtain ⟨hcall, hgr⟩ := hsnd' e' dd hsst
  have hX : XferCaseA xs dd.senderCanGrant := by
    rcases hsndF xs xt hks hkc with g | ⟨f, hf, -⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨g.1, g.2 e' dd hsst⟩
    · exact Or.inr ⟨f, hf⟩
    · exact Or.inr ⟨_, hb⟩
  have htsc : ¬ (xs.tcbFault.elim false isTimeoutFault = true) → xt.tcbSchedContext ≠ none := htsc0 xt xs hkc hks
  have hr0 : rr ≠ 0#u64 := fun eq => (J.iplaced.e.rep rr hrr).2.1 (by rw [eq]; rfl)
  obtain ⟨xr, hkr, hxr⟩ := J.ep.reply rr hrr
  have hxr0 : xr.replyTcb = none := by rw [hxr, hunl, optRef_zero]
  have hts : specPtr t ≠ specPtr sd := fun h => by
    rw [h, hks] at hkt
    cases hkt
    rcases hrunS with e | e <;> rw [e] at hsst <;> cases hsst
  have hsdi : specPtr sd ≠ σ.idleThread := by
    obtain ⟨x, hx, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hks] at hx
    cases hx
    rw [hsst] at hs
    cases hs
  have hsdth : Z.th sd = some .tcb := (J.sr.thT sd).2 hsdT
  have hnb : tsCode xt.tcbState ≠ 4 := by rcases hrunS with e | e <;> rw [e] <;> simp [tsCode]
  have hu := J.toJStage3A.bufFrameA htZ hkt true
  have hal := J.toJStage3A.bufAlign0A htZ hkt true
  have hoff := J.toJStage3A.slotOffEwA
  -- FL4 and the spec: `receive_from_sender`
  have push : endpoint.receive_from_sender st ar s a t p rr ⦃ out => out.2 = a ∧
      ∃ σ', specRecvSendA (specPtr t) (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E Rp Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) Rp Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (RecvPushFpA st Z m Rp Bf σ s t p sd) ⦄ := by
    by_cases htm : ∃ b, xs.tcbFault = some (.timeout b)
    · -- a timeout fault of a sender with an SC: `update_consumed` writes the SC, nothing is donated
      obtain ⟨bd, hf⟩ := htm
      have hTO : TimeoutScOpA st ar Z.T E Rp Bf (IpcSchedRelA st Z m κ)
          (fun u => ∀ c < fl4A64Platform.numNodes, specPtr u ≠ m.idleThreadOf c) :=
        (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.2.1
      have hni := J.toJStage3A.idleNoFault.notIdle hks hf
      obtain ⟨x0, hx0, hp0⟩ := J.sr.sch.tcb sd hsdT
      have hscT : xs.tcbSchedContext = optScA m (L.mem s (scA sd)) :=
        (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hks.symm.trans hx0)))).trans hp0
      have hsc0 : L.mem s (scA sd) ≠ 0#u64 := fun h => hssc (by rw [hscT, h, optScA, if_pos rfl])
      have hname := J.sr.scName_of_notIdle hsdT hsc0 hni
      have hsc' : xs.tcbSchedContext = some (specPtr (L.mem s (scA sd))) := by
        rw [hscT, optScA, if_neg hsc0]
        exact congrArg some hname
      obtain ⟨y, k, hy, -⟩ := J.sr.inv.back _ xs _ hks hsc'
      have hscW : ∀ b : U64, (L.mem s (scA sd)).val ≤ b.val ∧
          b.val < (L.mem s (scA sd)).val + 2 ^ (k + minSchedContextBits) → MWrA (st := st) Z m σ s b :=
        fun b hb => Or.inl ⟨_, J.sr.rest.scMem sd hsdT hsc0, y, k, by rw [hname]; exact hy, hb⟩
      exact receive_from_sender_pushTmoFpA (st := st) (ar := ar) a J.sr J.ipcPlace J.iplaced.e J.ep J.reply
        J.sr.place J.j.1.st J.j.1.cv J.bufCover J.bufNative hoff htZ hkt hnb hal hp hk hsdT hks hf hTO hni hsc0
        hsc' hy hscW hrr (fun e'' dd' h => (hsnd' e'' dd' h).2)
    · have hcaseF : ∀ e'' dd', xs.tcbState = .blockedOnSend e'' dd' →
          (xs.tcbFault = none ∧ (dd'.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
            unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
          ∃ f, xs.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f :=
        fun e'' dd' h => by
          rcases hsndF xs xt hks hkc with g | g | g
          · exact Or.inl ⟨g.1, g.2 e'' dd' h⟩
          · exact Or.inr g
          · exact absurd g htm
      exact receive_from_sender_pushNoDon_fpA (st := st) (ar := ar) a J.sr J.ipcPlace J.iplaced.e J.ep J.reply
        J.sr.place J.j.1.st J.j.1.cv J.bufCover J.bufNative hoff htZ hkt hnb (htsc fun h => htm (by
          cases hf : xs.tcbFault with
          | none => rw [hf] at h; cases h
          | some f =>
            cases f with
            | timeout b => exact ⟨b, rfl⟩
            | _ => rw [hf] at h; simp [isTimeoutFault] at h))
        hp hk hsdT hks hssc hu
        hcaseF hrr hsnd' (fun u hu => J.swBlocked hks (by rw [hsst]; rfl) u hu) hsdi
  obtain ⟨⟨s2, a2⟩, eb, ha2, σ2, heq, E2, ⟨Q, Rl, sr2⟩, reply2, wn⟩ := exists_of_specA push
  simp only at ha2 E2 sr2 reply2 wn
  subst ha2
  have hmem : ((), σ2) ∈ (specRecvSendA (specPtr t) (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1 := by
    rw [heq]; exact Set.mem_singleton _
  -- FL4: `receive_ipc`, `handle_recv`
  have hdisp : rcvDispA st ar s a2 t p blk rr ⦃ q' => q' = (s2, a2) ⦄ := by
    unfold rcvDispA
    step with obj.Ep.state.spec as ⟨st0, hst0⟩
    rw [epState_eq, hst1] at hst0
    subst hst0
    rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.2]; decide)]
    rw [eb]
    exact (WP.spec_ok _).2 rfl
  have hipc : endpoint.receive_ipc st ar s a2 t (.Endpoint p badge send true grant grantReply) blk (.Reply rr rg) =
      ok (s2, a2) := by
    have h : endpoint.receive_ipc st ar s a2 t (.Endpoint p badge send true grant grantReply) blk (.Reply rr rg) ⦃ q =>
        q = (s2, a2) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .replyCap (specPtr rr) (replyRightsA rg))
        (Or.inr ⟨rg, _, rfl, rfl, hrr⟩ : ReplyCapA Rp (.Reply rr rg) (.replyCap (specPtr rr) (replyRightsA rg)) rr)
        (fun _ _ => Or.inl hunl)) ?_
      rintro q rfl
      exact rcv_body_dispFlA J.ntfn J.ep htZ hkt hbnd hdisp
    obtain ⟨q', hq', e⟩ := spec_existsA h
    rw [hq', e]
  have hfl : syscall.handle_recv st ar s a2 blk true = ok (s2, a2) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    rw [tcb_reg_eqA, bind_ok, hcapR]
    simp only [bind_ok]
    exact hipc
  -- the spec: `handle_recv`
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have hrecv : ((), σ2) ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) blk (.replyCap (specPtr rr) (replyRightsA rg)) σ).1 := by
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ blk (Or.inr ⟨specPtr rr, _, xr, rfl, rfl, hkr, Or.inl hxr0⟩ :
        SpecReplyPlainA σ (specPtr t) (.replyCap (specPtr rr) (replyRightsA rg)) (some (specPtr rr))),
      bndOK_specA hkt hk J.ntfn hbnd (some (specPtr rr))]
    exact hmem
  have hmemH : ((), σ2) ∈ (handleRecv (Z := Unit) blk true σ).1 := by
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 : (lookupCap (Z := Unit) (specPtr t)
        (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
        (L.mem s (regWA t layout.reg.CAP))) hcap
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : ac = absCapA (.Endpoint p badge send true grant grantReply) :=
          (show absCapA (.Endpoint p badge send true grant grantReply) = ac from hrel.2).symm
        exact he
    have replyReg : (L.mem s (regWA t layout.reg.REPLY)).bv = xt.tcbArch.tcbContext.userRegs replyRegister := by
      rw [← r.regs replyRegister, regIdxA_replyA]; rfl
    have replyRead : getCapReg (Z := Unit) replyRegister σ =
        ({(toBl (L.mem s (regWA t layout.reg.REPLY)).bv, σ)}, False) := by
      unfold getCapReg NonDet.liftM
      rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← replyReg]
      rfl
    have hcR : (lookupCap (Z := Unit) (specPtr t)
        (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)).run σ =
        ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
        (L.mem s (regWA t layout.reg.REPLY))) hcapR
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : ac = .replyCap (specPtr rr) (replyRightsA rg) :=
          (show absCapA (.Reply rr rg) = ac from hrel.2).symm
        exact he
    have hlr : (lookupReply (Z := Unit)).run σ = ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
      have gt : (NonDet.gets fun s : State Unit => s.curThread) σ = ({(specPtr t, σ)}, False) := by
        change ({(σ.curThread, σ)}, False) = _
        rw [ct]
      have hc2 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.REPLY)).bv))).run σ =
          ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := run_handleE_okA hcR
      unfold lookupReply
      rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA gt), run_bind_okA hc2]
      rw [if_pos (by rfl)]
      exact run_returnOkA _ _
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ2), ?_, rfl⟩
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    simp only [↓reduceIte]
    rw [run_bind_okA hlr]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ2), hrecv, rfl⟩
  -- P1's walk
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have hext : ∀ z ∈ (Aeneas.Std.Array.repeat 3#usize 0#u64).val, z ≠ 0#u64 → z ∈ OS := fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot hext
  have Pz := J.toJStage3A.sysPlace hext hslot hcov
  have hH : H p = some .ep := J.utIpc.ep p hp
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_ipc.rpw (st := st) (ar := ar) hA a2 t
      (.Endpoint p badge send true grant grantReply) blk (.Reply rr rg) p I J.core0 J.ko Pz (SW.start J.sys.sysl J.symL h)
      D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hH
      (fun k hk' => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun _ _ c => by cases c; exact ⟨J.utIpc.reply rr hrr, rslot, hrslot, rg, hrsc⟩)
      (J.tcbs ▸ J.runVcpu) hnvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ2
  -- the spec outcome's facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr sd with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr sd ∧ dd.senderIsCall = false ∧ xs.tcbFault = none with hNdef
  have K : SIKA σ.idleThread M Nq false σ σ2 :=
    recvSend_run_sikA (M := M) (N := Nq) J.sr.place s hSt hV hthT hk hkt hks hal (some (specPtr rr)) hsst
      (fun _ _ _ h => htsc h) hX (Or.inl rfl) (Or.inr rfl) (fun h h' => ⟨rfl, h, h'⟩) _ hmem
  have Qr : QBlkRA (specPtr '' E) (specPtr '' N) σ σ2 ∧ QStepA (some (specPtr rr)) none σ σ2 :=
    recvSend_run_qbRA (i := σ.idleThread) (M := M) (N := Nq) J.sr.place s hSt hV hthT hk hkt hks hal
      (some (specPtr rr)) hsst (fun _ _ _ h => htsc h) hX (Or.inl rfl) (Or.inr rfl) (fun h h' => ⟨rfl, h, h'⟩) J.ipcSorted _ hmem
  obtain ⟨U2, -, run''⟩ := recvSend_run_frA J.sr.place s hSt hV hthT hkt hks hal (some (specPtr rr)) hsst
    (fun _ _ _ h => htsc h) hX _ hmem
  have run' : ∀ z, σ2.kheap (specPtr sd) = some (.tcb z) → z.tcbState = .blockedOnReply (specPtr rr) :=
    (run'' hcall).1 ⟨hgr, Option.some_ne_none _⟩ _ rfl
  have hBt : BoundActive (specPtr t) σ :=
    J.boundActive
  have sv : SchedValidA σ2 :=
    recvSend_run_schedValidA J.sr.place s hSt hV hthT hk hkt hks hal (some (specPtr rr)) hsst (fun _ _ _ h => htsc h)
      (fun _ _ _ => Option.ne_none_iff_exists'.1 hssc) hBt hts hX J.schedValid J.toJStage3A.rqDomPrioA _ hmem
  obtain ⟨sw2, lmt2⟩ := recvSend_run_swA J.sr.place s hSt hV hthT hk hkt hks hal (some (specPtr rr)) hsst
    (fun _ _ _ h => htsc h) hX J.schedValid J.toJStage3A.rqDomPrioA J.body.sw (fun u hu => ⟨J.swCur u hu, J.swBlocked hks (by rw [hsst]; rfl) u hu⟩) _ hmem
  have C2 : CscKA σ σ2 := recvSend_run_cscA J.sr.place s hSt hV hthT hkt hks hal (some (specPtr rr)) hsst hX _ hmem
  have hrt : ∀ r' ∈ Rp, DeadA st OS .reply s r' → ∀ y, σ2.kheap (specPtr r') = some (.reply y) → y.replyTcb = none := by
    intro r' hr' hd y hy
    obtain ⟨x, hx, keep⟩ := Qr.2.rt (specPtr r') y hy
    refine keep (fun h => ?_) (J.deadExt.replyTcb r' hr' hd x hx)
    have e : r' = rr := specPtr_inj (Option.some.inj h)
    exact hd rslot hrslot (e ▸ ⟨rg, hrsc⟩)
  -- the receiver's state word is kept
  have hst2 : L.mem s2 (stA t) = L.mem s (stA t) := by
    have hta := J.sr.core.tcbs t htZ
    refine wn.mem_eq (a_st hta).1 ?_
    have hv := Endp.val_st hta
    have apart : ∀ u ∈ Z.T, u ≠ t → u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := fun u hu ne => by
      have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT t).2 htZ) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    rintro ((c | c | c) | ⟨q', hq', c1, c2⟩ | c)
    rotate_left 3
    · have := J.iplaced.e.rt q' hq' t htZ
      omega
    · have h' := congrArg (fun w : U64 => w.val) c
      simp only [hv, val_reply (J.iplaced.e.tcb sd hsdT)] at h'
      have := apart sd hsdT (fun e => hts (by rw [e]))
      omega
    · rcases c with c | ⟨u, hu, -, c⟩ | ⟨r', c⟩ | c
      · have := J.iplaced.e.et p hp t htZ; unfold Endp.EW at c; omega
      · have := (J.iplaced.e.tcb u hu).fits
        unfold TL at c
        by_cases e : u = t
        · subst e; omega
        · have := apart u hu e; omega
      · rw [Endp.regA_val (J.iplaced.e.tcb t htZ) (regIdxA_lt r')] at c
        have := regIdxA_lt r'
        omega
      · have := J.iplaced.e.bt _ c t htZ; omega
    · have h' := congrArg (fun w : U64 => w.val) c
      simp only [hv, Endp.val_st (J.iplaced.e.tcb sd hsdT)] at h'
      exact hts (congrArg specPtr (UScalar.eq_of_val_eq (by omega)))
    · rw [stA_eq] at c
      exact J.toJStage3A.tcbWord_offMwrA htZ (by simp) (by simp) c
  have hxst : ∀ x, σ2.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .restart := by
    intro x hx
    obtain ⟨y, hy, r2⟩ := E2.tcb t htZ
    rw [hx] at hy
    cases hy
    have h2 : tsCode x.tcbState = tsCode xt.tcbState := by rw [← r2.st, hst2, r.st]
    rcases hrunS with e | e <;> rw [e] at h2 <;>
      (rcases hs : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rw [hs] at h2 <;>
        simp [tsCode] at h2 ⊢)
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ2.kheap (specPtr u) = some (.tcb x) →
      epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [specPtr_inj h] at hx
      rcases hxst x hx with e | e <;> rw [e] <;> exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx
      · rw [run' x hx]; exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s2) := J.toJStage3A.ntfnWait_recvPushA htZ hp hsdT hsb wn
  have hsub : ∀ b, RecvPushFpA st Z m Rp Bf σ s t p sd b →
      EWrite Z.T E Rp Bf b ∨ MWrA (st := st) Z m σ s b ∨ RepWA Rp b :=
    fun b h => recvPushFp_subA J.iplaced.e htZ hp hsdT h
  have wI : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wn.mono fun b h => by
    rcases hsub b h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) := wn.mono fun b h => by
    rcases hsub b h with h | h | h
    · exact ewrite_stepNA_buf J.sr.core.tcbs h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkt] at hy; cases hy; rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
    · rw [h, hks] at hy; cases hy; rw [hsst] at hs; cases hs
  have sinv : SInvXA σ2 m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => h.elim (J.swCur u hu) (J.swBlocked hks (by rw [hsst]; rfl) u hu)) notM (fun h => h.elim (fun h => hidle h.symm) fun h => hsdi h.symm) ?_ ?_ ?_
      (fun y hy hr => by
        rcases hy with rfl | rfl
        · exact J.notRel (by rw [ct]; exact hr)
        · obtain ⟨x, hx, hrn⟩ := J.sinv.rlsRun _ hr; rw [hks] at hx; cases hx; rw [hsst] at hrn; cases hrn)
      (J.sidle.rdyA J.sinv)
      (fun q hq x y hx hy hf => by
        rcases hq with rfl | rfl
        · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
          rw [hkt] at hx0; cases hx0
          exact absurd (g.fault.trans (FaultStOkA.none J.sinv.faultSt hkt (by
            rcases hrunS with e | e <;> rw [e] <;> rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf
        · rw [run' y hy]; exact Or.inr (Or.inl ⟨_, rfl⟩))
    · intro y hy dm pr hm
      rcases hy with rfl | rfl
      · exact J.noQ dm pr (by rw [ct]; exact hm)
      · obtain ⟨x, hx, hr⟩ := J.sinv.rq dm pr _ hm
        rw [hks] at hx; cases hx; rw [hsst] at hr; cases hr
    · intro y hy
      obtain ⟨-, hcl, hfn⟩ := hy
      rcases hcall with h | h
      · rw [h] at hcl; cases hcl
      · exact absurd hfn h
    · intro y hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨xs, hks⟩
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · exact hnvm h
    · rw [h] at hs4; revert hs4; unfold sched.TS_RUNNING_VM; decide
  have ntfn := J.toJStage3A.ntfn_ipcA wI K E2 wk (fun u hu hm x hx p' h => by
    rcases hm with hm | hm
    · rw [hm, hkt] at hx; cases hx; rcases hrunS with e | e <;> rw [e] at h <;> cases h
    · rw [hm, hks] at hx; cases hx; rw [hsst] at h; cases h) (fun u hu hm x hx => (after u hu hm x hx).2)
  have J2 := J.toJStage3A.of_ipcStepURSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN U2.1 U2.2.1
    Qr.1 hrt (J.toJStage3A.specZero_of_recvBufA htZ hkt U2.2.2) (fun _ _ => rfl) bxi sysl symL userOK j7 sr2 E2 ntfn
    reply2 J.deadExt.reply K.ipcKeep (J.toJStage3A.tw_ipcA wI) sinv
    (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.toJStage3A.runVcpu_ipcA wI K E2 hMv) (J.toJStage3A.blkQ_ipcA K E2 wk after) sv
  have hcur : σ2.curThread = σ.curThread := by rw [K.frame]
  refine ⟨s2, a2, σ2, hfl, hmemH, by rw [ct]; exact hmem, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 hcur, ?bo⟩
  refine J.body.step (σ' := σ2) sw2 (by rw [K.frame]) lmt2 hcur (by rw [K.frame]) (by rw [K.frame]) (fun _ _ _ _ _ h => K.rls _ h)
    (fun y' k hz => ?_) (fun _ z hz => ?_)
  · obtain ⟨y, hy, e1, e2⟩ := C2.sc y' k hz
    refine ⟨y, hy, e1, e2, Or.inl ?_⟩
    have o := K.obj σ.curSc
    rw [hy, hz] at o
    cases o with
    | same => rfl
    | sc _ _ _ g => exact g.th.resolve_right (fun c => by cases c.1)
  · rw [ct] at hz
    exact hxst z hz

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvPushA` at a syscall entry.** -/
theorem JSyscallA.recvPushA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hunl : L.mem s (Endp.rTcbA rr) = 0#u64)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
      ∃ b, y.tcbFault = some (.timeout b)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1) :=
  RecvPreA.recvPushA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hunl hp hk hbn hsnd hsndF (fun x _ hx _ _ => by obtain ⟨y, hy, e, -⟩ := J.curInv.tcb; rw [hx] at hy; cases hy; rw [e]; exact Option.some_ne_none _)

end

end

end Fl4ProofsA64.P3
