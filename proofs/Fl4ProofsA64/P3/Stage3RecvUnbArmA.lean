/-
P3 (aarch64, A64-P3 Stage 3, line e2): **the reply-push arms after `maybe_return_sc`** (E2 items 2 and 3).

A blocking receive whose bound notification holds the receiver's SC (`BndUnbA`) against a waiting call / faulted sender with a
reply object: `maybe_return_sched_context` runs first (`RecvPreA.maybeReturnScA`), the receiver is then passive, and
`receive_from_sender` runs on the post-state. This module reuses the existing `_core` arms at the post-state:

* `maybeReturn_noopA`: `maybe_return_sched_context` is the identity when the notification's SC word is null or not the TCB's.
* `receive_ipc_unbA`: `receive_ipc` at the entry state equals `receive_ipc` at the post-state `s1` (the same trick as e5's
  cancel: the second `take_reply` is plain, the second `maybe_return_sched_context` a no-op).
* **`RecvPreA.unbCoreA`** (arm-agnostic): given an arm's core at `(s1, UW)`, the core at `(s, σ)`; the arm receives the
  post-state record, `BndOKA .. true` at `s1`, the passive receiver, the unchanged heap and the written words.
* **`RecvPreA.recvSendUnbA_core`** / **`recvSendUnbA`**: the send arm (no reply push, any reply argument) at the post-state
  (`recvSendA_core`); `unbCoreA` is generic in the reply argument (`ReplyArgA`).
* **`RecvPreA.recvPushUnbA_core`**: the donating push (`recvPushDonA_core`, sender with an SC and no timeout fault, [S] `hV`)
  or the timeout push (`recvPushA_core`, the receiver is passive; nothing is donated) after the SC return.

[S] `BndUnbA`; the sender selectors of `push`; `hV` for a non-timeout sender (the E4 selector, an existing kind).
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvUnbRecA
import Fl4ProofsA64.P3.Stage3RecvFrontA
import Fl4ProofsA64.P3.Stage3RecvCancelA
import Fl4ProofsA64.P3.Stage3RecvPushDonA
import Fl4ProofsA64.P3.Stage3RecvSendA
import Fl4ProofsA64.P3.Stage3RecvPushCancelA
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
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`maybe_return_sched_context` is the identity** when the notification's SC word is null or not the TCB's. -/
theorem maybeReturn_noopA {s : S} {nn t : U64}
    (h : L.mem s (nScA nn) = 0#u64 ∨ L.mem s (nScA nn) ≠ L.mem s (scA t)) :
    notification.maybe_return_sched_context st s nn t = ok s := by
  have hn : obj.Ntfn.sc st nn s = ok (L.mem s (nScA nn)) := eq_of_spec_fd (Notif.obj.Ntfn.sc.spec s nn)
  have ht : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec s t)
  unfold notification.maybe_return_sched_context
  rw [hn, bind_ok]
  rcases h with h0 | hne
  · have hb : obj.Sc.is_null (L.mem s (nScA nn)) = ok true := by
      have := eq_of_spec_fd (obj.Sc.is_null.spec (L.mem s (nScA nn)))
      simpa [h0] using this
    rw [hb, bind_ok]
    rfl
  · by_cases h0 : L.mem s (nScA nn) = 0#u64
    · have hb : obj.Sc.is_null (L.mem s (nScA nn)) = ok true := by
        have := eq_of_spec_fd (obj.Sc.is_null.spec (L.mem s (nScA nn)))
        simpa [h0] using this
      rw [hb, bind_ok]
      rfl
    · have hb : obj.Sc.is_null (L.mem s (nScA nn)) = ok false := by
        have := eq_of_spec_fd (obj.Sc.is_null.spec (L.mem s (nScA nn)))
        simpa [h0] using this
      rw [hb, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ht, bind_ok, if_neg hne]

/-- A `ReplyArgA` reply argument's reply object is unlinked. -/
theorem ReplyArgA.unlA {R : Set U64} {m : U64 → U64} {rc : capability.Cap} {rc' : Cap} {rv : U64}
    (h : ReplyArgA R m rc rc' rv) : ∀ b, rc = .Reply rv b → m (Endp.rTcbA rv) = 0#u64 := fun b hb => by
  rcases h with ⟨h0, -⟩ | ⟨b', r', h', -, -, h0⟩
  · rw [h0] at hb; cases hb
  · rw [h'] at hb; exact h0

/-- The spec's reply argument of a `ReplyArgA` is plain (unlinked). -/
theorem plainOfArgA {T E : Set U64} {Bf : Set (U64 × Word)} {R : Set U64} {s : S} {σ : State Unit} {t : ObjRef}
    (hP : EPlaced T E R Bf) (hR : EpStateRel T E R Bf (L.mem s) σ) {rc : capability.Cap} {rc' : Cap} {rv : U64}
    (h : ReplyArgA R (L.mem s) rc rc' rv) : SpecReplyPlainA σ t rc' (optRef rv) := by
  obtain ⟨hsr, -⟩ := replyArg_specA hP hR h
  rcases hsr with h | ⟨r1, rr, xr, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨r1, rr, xr, h1, h2, h3, Or.inl h4⟩

/-- **`receive_ipc` at the entry state is `receive_ipc` at the state after the SC return** (module docstring). -/
theorem receive_ipc_unbA {s s1 : S} (a : A) {t e cb nn rr : U64} {c1 c2 c3 c4 : Bool} {rc : capability.Cap} {rc' : Cap}
    (hrc : ReplyCapA Rp rc rc' rr) (hfree : ∀ b, rc = .Reply rr b → L.mem s (Endp.rTcbA rr) = 0#u64)
    (hfree1 : ∀ b, rc = .Reply rr b → L.mem s1 (Endp.rTcbA rr) = 0#u64) (hnz : nn ≠ 0#u64)
    (hb : L.mem s (tBoundA t) = nn) (hb1 : L.mem s1 (tBoundA t) = nn)
    (hs : stOf (L.mem s) nn ≠ obj.NTFN_ACTIVE) (hs1 : stOf (L.mem s1) nn ≠ obj.NTFN_ACTIVE)
    (ew : notification.maybe_return_sched_context st s nn t = ok s1)
    (hno : notification.maybe_return_sched_context st s1 nn t = ok s1) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) true rc =
      endpoint.receive_ipc st ar s1 a t (.Endpoint e cb c1 c2 c3 c4) true rc := by
  obtain ⟨q0, ht0, e0⟩ := spec_existsA (take_reply_plainA (st := st) (ar := ar) (s := s) (a := a) (t := t) (R := Rp)
    hrc (fun b h => Or.inl (hfree b h)))
  obtain ⟨q1, ht1, e1⟩ := spec_existsA (take_reply_plainA (st := st) (ar := ar) (s := s1) (a := a) (t := t) (R := Rp)
    hrc (fun b h => Or.inl (hfree1 b h)))
  subst e0
  subst e1
  rw [receive_ipc_eqA, receive_ipc_eqA, ht0, ht1, bind_ok, bind_ok]
  show rcvBodyA st ar s a t e true rr = rcvBodyA st ar s1 a t e true rr
  rw [rcvReturningA s a t e nn rr hnz hb hs, rcvReturningA s1 a t e nn rr hnz hb1 hs1, ew, hno]

set_option maxHeartbeats 8000000 in
/-- **The receive core across `maybe_return_sc`** (arm-agnostic, module docstring): given the arm's core at the state after
the SC return, the core at the entry state. -/
theorem RecvPreA.unbCoreA
    (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hA : P0.ArchTotal ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot : U64} (hslot : slot ∈ OS)
    {rv p badge : U64} {send grant grantReply : Bool} {rc : capability.Cap}
    (hra : ReplyArgA Rp (L.mem s) rc (absCapA rc) rv) (hrcA : ReplyCapA Rp rc (absCapA rc) rv)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
    {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x))
    {Out1 : State Unit → State Unit → Prop}
    (arm : ∀ (s1 : S) (UW : State Unit) (Q : U64 → U64 → List U64)
      (J1 : RecvPreA st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a UW m),
      L.curW s1 = L.curW s → OSKeep st OS s s1 → ReplyArgA Rp (L.mem s1) rc (absCapA rc) rv →
      WritesIn st s s1 (IpcFpA st Z E Rp Bf m σ s) →
      (∀ q ob, σ.kheap q = some ob → q ≠ specPtr (L.curW s) → (∀ xs ns, ob ≠ .schedContext xs ns) →
        UW.kheap q = some ob) →
      (∀ y, UW.kheap UW.curThread = some (.tcb y) → BndOKA N (L.mem s1) UW (L.curW s1) y true) →
      (∀ y, UW.kheap UW.curThread = some (.tcb y) → y.tcbSchedContext = none) →
      UW.curThread = σ.curThread →
      (∀ xt', σ.kheap σ.curThread = some (.tcb xt') →
        UW.kheap UW.curThread = some (.tcb { xt' with tcbSchedContext := none })) →
      RecvCoreA st AR ar hPl.ipa n Z.Cs s1 a m (.Endpoint p badge send true grant grantReply) true rc
        (absCapA (.Endpoint p badge send true grant grantReply)) (absCapA rc) UW
        (Out1 UW)) :
    RecvCoreA st AR ar hPl.ipa n Z.Cs s a m (.Endpoint p badge send true grant grantReply) true rc
      (absCapA (.Endpoint p badge send true grant grantReply)) (absCapA rc) σ
      (fun σ' => ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), UW)}, False)) ∧ Out1 UW σ') := by
  obtain ⟨nn, xt, sc, xs, ns, s1, Q, hnn, hnw, hkc, hst0, hks0, hbd, ⟨xn, hkn, hna⟩, ew, eU, F, wI, hcw, J1⟩ :=
    J.maybeReturnScA hA hPl hCs hmb hmax htu hslot hbn
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have hkt : σ.kheap (specPtr t) = some (.tcb xt) := by rw [← ct]; exact hkc
  have hNT : sc ≠ specPtr t := fun e => by rw [e, hkt] at hks0; cases hks0
  have P := preschedA_keepA σ
  set UW : State Unit := unbWaitA (preschedA σ) (specPtr t) sc xs ns { xt with tcbSchedContext := none } with hUW
  have hkt1 : UW.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := none }) := unbWait_atTA hNT
  have hkeep : ∀ q ob, σ.kheap q = some ob → q ≠ specPtr t → (∀ xs' ns', ob ≠ .schedContext xs' ns') →
      UW.kheap q = some ob := fun q ob h hq hne => by
    have h2 : q ≠ sc := fun e => by
      rw [e, hks0] at h
      exact hne xs ns (Option.some.inj h.symm)
    rw [unbWait_keepA hNT hq h2, congrFun P.kh q]; exact h
  have hkn1 : UW.kheap (specPtr nn) = some (.notification xn) :=
    hkeep _ _ hkn (fun e => by rw [e, hkt] at hkn; cases hkn) (fun _ _ e => by cases e)
  have hcm1 : m.curCore < fl4A64Platform.numNodes := by rw [J1.j.1.sch.core]; exact hCs _ J1.j.1.sch.cpuCs
  have hbf : BndOKA N (L.mem s1) UW t { xt with tcbSchedContext := none } false :=
    Or.inr ⟨nn, hnn, hbd, fun xn' hk' => by
      rw [hkn1] at hk'
      obtain rfl : xn' = xn := (KernelObject.notification.inj (Option.some.inj hk')).symm
      exact ⟨hna, fun h => by cases h⟩⟩
  have hb1 : BndOKA N (L.mem s1) UW t { xt with tcbSchedContext := none } true := by
    rcases J1.toJStage3A.bndOK_blockA hcm1 htZ hkt1 hbf with h | ⟨n3, hn3, xn3, sc3, hb3, hk3, ha3, hs3, hst3⟩
    · exact h
    · exact absurd hst3 (by simp)
  have hword : L.mem s1 (nScA nn) = 0#u64 ∨ L.mem s1 (nScA nn) ≠ L.mem s1 (scA t) := by
    rcases hb1 with h | ⟨n3, hn3, hb3, hx3⟩
    · exact absurd (hbd.symm.trans h) (by simp)
    · obtain rfl : n3 = nn := specPtr_inj (Option.some.inj (hb3.symm.trans hbd))
      exact ((hx3 xn hkn1).2 rfl).2
  have hno := maybeReturn_noopA (st := st) (s := s1) (nn := nn) (t := t) hword
  have bw0 := bound_wordA (J.ep.at_tcb htZ hkt) hbd
  have bw1 := bound_wordA (J1.ep.at_tcb htZ hkt1) hbd
  have hs0 : stOf (L.mem s) nn ≠ obj.NTFN_ACTIVE :=
    stOf_not_activeA (J.ntfn.at_ntfn hnn hkn).obj (fun b e => by simp [isActive, e] at hna)
  have hs1 : stOf (L.mem s1) nn ≠ obj.NTFN_ACTIVE :=
    stOf_not_activeA (J1.ntfn.at_ntfn hnn hkn1).obj (fun b e => by simp [isActive, e] at hna)
  -- the reply object stays unlinked
  have hra1 : ReplyArgA Rp (L.mem s1) rc (absCapA rc) rv := by
    rcases hra with h | ⟨b, r', hrc, hrc', hrr, hfree⟩
    · exact Or.inl h
    · refine Or.inr ⟨b, r', hrc, hrc', hrr, ?_⟩
      obtain ⟨xr0, hkr0, hxr0⟩ := J.ep.reply rv hrr
      have hnone : xr0.replyTcb = none := by rw [hxr0, hfree]; exact optRef_zero
      have hkr1 : UW.kheap (specPtr rv) = some (.reply xr0) := hkeep _ _ hkr0
        (fun e => by rw [e, hkt] at hkr0; cases hkr0) (fun _ _ e => by cases e)
      obtain ⟨xr1, hkr1', hxr1⟩ := J1.ep.reply rv hrr
      rw [hkr1] at hkr1'
      obtain rfl := KernelObject.reply.inj (Option.some.inj hkr1')
      by_contra hne
      rw [optRef_ne hne, hnone] at hxr1
      cases hxr1
  have hcur1 : UW.curThread = specPtr t := P.cur.trans ct
  have osk : OSKeep st OS s s1 := J.toJStage3A.osKeep_stepNA (F.wr.mono fun _ h => Or.inl (Or.inl h))
  have hpas1 : ∀ y, UW.kheap UW.curThread = some (.tcb y) → y.tcbSchedContext = none := by
    intro y hy
    rw [hcur1, hkt1] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    rfl
  have hb1' : ∀ y, UW.kheap UW.curThread = some (.tcb y) → BndOKA N (L.mem s1) UW (L.curW s1) y true := by
    intro y hy
    rw [hcur1, hkt1] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    rw [hcw]; exact hb1
  obtain ⟨s2, σ', hipc, hrecv, hout, hrel, hcur, hbody⟩ :=
    arm s1 UW Q J1 hcw osk hra1 wI hkeep hb1' hpas1 (hcur1.trans ct.symm) (fun xt' h => by
      rw [hkc] at h
      obtain rfl := KernelObject.tcb.inj (Option.some.inj h)
      rw [hcur1]; exact hkt1)
  have hFL : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true rc =
      endpoint.receive_ipc st ar s1 a t (.Endpoint p badge send true grant grantReply) true rc :=
    receive_ipc_unbA a hrcA (ReplyArgA.unlA hra) (ReplyArgA.unlA hra1) bw0.1 bw0.2 bw1.2 hs0 hs1 ew hno
  rw [hcw] at hipc
  have hk1 : UW.kheap (specPtr p) = some (.endpoint x) := hkeep _ _ hk
    (fun e => by rw [e, hkt] at hk; cases hk) (fun _ _ e => by cases e)
  have hs1' : receiveIpc (Z := Unit) (specPtr t) (absCapA (.Endpoint p badge send true grant grantReply)) true
      (absCapA rc) σ =
      receiveIpc (Z := Unit) (specPtr t) (absCapA (.Endpoint p badge send true grant grantReply)) true
      (absCapA rc) UW := by
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ true (plainOfArgA J.iplaced.e J.ep hra),
      receiveIpc_bodyA _ _ true (plainOfArgA J1.iplaced.e J1.ep hra1),
      specBodyReturningA' hkt hk hkn hbd hna eU, bndOK_specA hkt1 hk1 J1.ntfn hb1 (optRef rv)]
  refine ⟨s2, σ', ?_, ?_, ⟨UW, ⟨nn, eU⟩, hout⟩, hrel, hcur.trans hcw, hbody⟩
  · rw [hFL]; exact hipc
  · rw [hs1']; rw [hcw] at hrecv; exact hrecv

/-- `FaultOKA` of a non-timeout fault across the SC return: only the sender's flags word is read. -/
theorem FaultOKA.unbA {s s1 : S} {sd : U64} {rbo : Option ObjRef} {y : Tcb} {f : Fault}
    (hf : ∀ b, f ≠ .timeout b) (h1 : L.mem s1 (tTflA sd) = L.mem s (tTflA sd))
    (h : Endp.FaultOKA (L := L) s sd rbo y f) : Endp.FaultOKA (L := L) s1 sd rbo y f := by
  cases f with
  | timeout b => exact absurd rfl (hf b)
  | unknownSyscallException n => unfold Endp.FaultOKA at h ⊢; rw [h1]; exact h
  | archFault af => cases af <;> first | exact h | (rename_i o; cases o <;> exact h)
  | _ => exact h

set_option maxHeartbeats 8000000 in
/-- **The reply-push arms after `maybe_return_sc`** (module docstring): a waiting call / faulted sender with a reply
object against a `BndUnbA` receiver. A timeout sender is the timeout push (`recvPushA_core` at the post-state); any other
sender donates its SC (`recvPushDonA_core`, [S] `hV`). -/
theorem RecvPreA.recvPushUnbA_core
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply rg : Bool}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hfree : L.mem s (Endp.rTcbA rr) = 0#u64)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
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
    (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64) :
    RecvCoreA st AR ar hPl.ipa n Z.Cs s a m (.Endpoint p badge send true grant grantReply) true (.Reply rr rg)
      (absCapA (.Endpoint p badge send true grant grantReply)) (.replyCap (specPtr rr) (replyRightsA rg)) σ
      (fun σ' => ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), UW)}, False)) ∧
        ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) UW).1) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  obtain ⟨hst1, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
  have hsdx : sd ∈ xs0 := by
    have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd hsdx).1
  obtain ⟨xs, hks, rs⟩ := J.ep.tcb sd hsdT
  obtain ⟨e', dd, hsst⟩ := tsCode_four (rs.st.symm.trans hs4)
  have hts : specPtr t ≠ specPtr sd := fun h => by
    rw [h, hks] at hkt
    cases hkt
    rcases hrunS with e | e <;> rw [e] at hsst <;> cases hsst
  refine RecvPreA.unbCoreA (Out1 := fun UW σ' =>
      ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) UW).1)
    hPl J hA hCs hmb hmax htu hslot (Or.inr ⟨rg, _, rfl, rfl, hrr, hfree⟩) (Or.inr ⟨rg, _, rfl, rfl, hrr⟩) hbn hk ?_
  intro s1 UW Q J1 hcw osk hra1 wI hkeep hb1' hpas1 hcurUW hkt1
  have hkt1' := hkt1 xt hkc
  have hfree1 : L.mem s1 (Endp.rTcbA rr) = 0#u64 := ReplyArgA.unlA hra1 rg rfl
  have hks1 : UW.kheap (specPtr sd) = some (.tcb xs) := hkeep _ _ hks (fun e => hts e.symm) (fun _ _ e => by cases e)
  have hk1 : UW.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))) := hkeep _ _ hk
    (fun e => by rw [e, hkt] at hk; cases hk) (fun _ _ e => by cases e)
  have hcov1 := SlotCov.keepA osk hcov
  have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := (osk.capA hslot).trans hsc
  have hrsc1 : capA st s1 rslot = .Reply rr rg := (osk.capA hrslot).trans hrsc
  have hfl : L.mem s1 (tTflA sd) = L.mem s (tTflA sd) :=
    wI.2.2 _ (field_aligned (J.iplaced.e.tcb sd hsdT) (by simp) (by simp))
      (J.toJStage3A.tcbWord_offIpcA hsdT (K := 3456#u64) (by simp) (by unfold TWOffN; simp) (by simp))
  have hxt : ∀ xt', UW.kheap UW.curThread = some (.tcb xt') → xt' = { xt with tcbSchedContext := none } := by
    intro xt' h
    rw [hkt1'] at h
    exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  have hys : ∀ y, UW.kheap (specPtr sd) = some (.tcb y) → y = xs := fun y h => by
    rw [hks1] at h; exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  have hbuf : ipcBufOfA true { xt with tcbSchedContext := none } = ipcBufOfA true xt := rfl
  by_cases tmo : xs.tcbFault.elim false isTimeoutFault = true
  · -- the timeout push, the receiver passive
    obtain ⟨b, hb⟩ : ∃ b, xs.tcbFault = some (.timeout b) := by
      rcases hf : xs.tcbFault with _ | f
      · simp [hf] at tmo
      · cases f <;> simp [isTimeoutFault, hf] at tmo ⊢
    have core := RecvPreA.recvPushA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr hfree1 hp hk1
      hb1'
      (fun y xt' hy hx => by
        rw [hys y hy]
        exact hsnd xs xt hks hkc)
      (fun y xt' hy hx => by
        rw [hys y hy]
        exact Or.inr (Or.inr ⟨b, hb⟩))
      (fun x y hx hy hn => by rw [hys y hy] at hn; exact absurd tmo hn)
    exact core
  · -- the donating push
    have core := RecvPreA.recvPushDonA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr hfree1 hp hk1
      hb1'
      (fun y xt' hy hx => by
        rw [hys y hy]
        exact hsnd xs xt hks hkc)
      (fun y xt' hy hx => by
        rw [hys y hy]
        rw [hxt xt' hx]
        rcases hsndF xs xt hks hkc with g | ⟨f, hf, hok⟩ | ⟨b, hb⟩
        · exact Or.inl g
        · refine Or.inr ⟨f, hf, ?_⟩
          rw [hbuf]
          exact FaultOKA.unbA (fun b e => tmo (show xs.tcbFault.elim false isTimeoutFault = true by rw [hf, e]; rfl)) hfl hok
        · exact absurd (show xs.tcbFault.elim false isTimeoutFault = true by rw [hb]; rfl) tmo)
      hpas1
      (by
        have h2 : L.mem s1 (core.num.U64.wrapping_add sd 3664#u64) = L.mem s (core.num.U64.wrapping_add sd 3664#u64) :=
          wI.2.2 _ (field_aligned (J.iplaced.e.tcb sd hsdT) (by simp) (by simp))
            (J.toJStage3A.tcbWord_offIpcA hsdT (K := 3664#u64) (by simp) (by unfold TWOffN; simp) (by simp))
        rw [h2]; exact hV)
    exact core

set_option maxHeartbeats 8000000 in
/-- **`handle_recv` (blocking, with a reply object) by a `BndUnbA` receiver against a waiting call / faulted sender**
(module docstring): `recvPushUnbA_core` behind the two capability lookups; the reply object may be linked to any thread
(its cancel first: `RecvPreA.cancelCoreXA`). -/
theorem RecvPreA.recvPushUnbA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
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
    (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true true σ
      (fun σ' => (∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), UW)}, False)) ∧
        ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) UW).1) ∨
        ∃ i σ1, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ1 = ({((), UW)}, False)) ∧
          ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) UW).1) := by
  by_cases h0 : L.mem s (Endp.rTcbA rr) = 0#u64
  · exact (RecvPreA.recvFrontA J hcap hcapR
      (RecvPreA.recvPushUnbA_core hA hPl J hCs h1 hmb hmax htu hslot hcov hsc hrslot hrsc hrr h0 hp hk hbn hsnd hsndF
        hV)).monoA (fun _ h => Or.inl h)
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have hcT : L.curW s ∈ Z.T := J.sr.curT
    obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
    have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
    have core := RecvPreA.cancelCoreXA J hA hPl rfl hCs hmb hmax htu (p := p) (badge := badge) (send := send)
      (grant := grant) (grantReply := grantReply) (blk := true) (rg := rg) hrr h0
      (Out1 := fun σ1 σ' => ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ1 =
        ({((), UW)}, False)) ∧
        ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) UW).1)
      (fun i hi hi0 hit hiT hi4 s1 σ1 stk Q Rl J1 hcw hcan X => ?_)
    · refine (RecvPreA.recvFrontA J hcap hcapR core).monoA (fun σ' h => Or.inr ?_)
      obtain ⟨i, σ1, hcan, hh⟩ := h
      exact ⟨i, σ1, hcan, hh⟩
    · obtain ⟨-, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
      have hsdx : sd ∈ xs0 := by
        have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        rwa [specPtr_inj e] at hy
      have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
      have hne_sd : specPtr sd ≠ specPtr i := fun e => hi4 (by rw [← specPtr_inj e]; exact (hB sd hsdx).1)
      obtain ⟨xs, hks, -⟩ := J.ep.tcb sd hsdT
      have hk1 : σ1.kheap (specPtr p) = σ.kheap (specPtr p) := X.epS p hp _ hk
      have hsd1 : σ1.kheap (specPtr sd) = σ.kheap (specPtr sd) := by rw [X.tcb _ xs hne_sd hks, hks]
      have hct1 : σ1.curThread = σ.curThread := by
        have h := congrArg (fun τ : State Unit => τ.curThread) X.fr
        exact h
      have hcur1 : σ1.kheap σ.curThread = σ.kheap σ.curThread := by
        rw [X.tcb _ xc (fun e => hit (specPtr_inj (ct.symm.trans e)).symm) hkc, hkc]
      have hcov1 := SlotCov.keepA X.osk hcov
      have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := by
        rw [X.osk.capA hslot]; exact hsc
      have hrsc1 : capA st s1 rslot = .Reply rr rg := by rw [X.osk.capA hrslot]; exact hrsc
      have hbn1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) → BndUnbA N σ1 y := by
        intro y hy
        rw [hct1, hcur1, hkc] at hy
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hy.symm)
        obtain ⟨nn, hn, xn, sc, hb, hkn, hia, hsc', hts⟩ := hbn y hkc
        exact ⟨nn, hn, xn, sc, hb, by rw [X.ntfn nn hn]; exact hkn, hia, hsc', hts⟩
      have hsnd1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          y.tcbSchedContext ≠ none ∧ ∀ e' dd,
          y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
            (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        exact hsnd y xt hy hxt
      have e1 : L.mem s1 (tTflA sd) = L.mem s (tTflA sd) :=
        X.tw sd hsdT 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e2 : L.mem s1 (scA sd) = L.mem s (scA sd) := by
        rw [scA_eq]
        exact X.tw sd hsdT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hsndF1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
            ipcBufOfA false y = none ∨
            unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
          (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s1 sd (ipcBufOfA true xt) y f) ∨
          ∃ b, y.tcbFault = some (.timeout b) := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        rcases hsndF y xt hy hxt with g | ⟨f, hf, hok⟩ | b
        · exact Or.inl g
        · exact Or.inr (Or.inl ⟨f, hf, Endp.FaultOKA.xport e1 e2 hok⟩)
        · exact Or.inr (Or.inr b)
      have hV1 : L.mem s1 (core.num.U64.wrapping_add sd 3664#u64) = 0#u64 := by
        rw [X.tw sd hsdT 3664#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hV
      have core1 := RecvPreA.recvPushUnbA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr X.unl hp
        (by rw [hk1]; exact hk) hbn1 hsnd1 hsndF1 hV1
      rw [hcw] at core1
      exact core1

set_option maxHeartbeats 8000000 in
/-- **The send arm after `maybe_return_sc`** (module docstring): a waiting sender, no reply push, against a `BndUnbA`
receiver, any reply argument: `recvSendA_core` at the post-state. -/
theorem RecvPreA.recvSendUnbA_core
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rv : U64} {send grant grantReply : Bool} {rc : capability.Cap}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hra : ReplyArgA Rp (L.mem s) rc (absCapA rc) rv) (hrcA : ReplyCapA Rp rc (absCapA rc) rv)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
    (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
    (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
    RecvCoreA st AR ar hPl.ipa n Z.Cs s a m (.Endpoint p badge send true grant grantReply) true rc
      (absCapA (.Endpoint p badge send true grant grantReply)) (absCapA rc) σ
      (fun σ' => ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), UW)}, False)) ∧
        ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (optRef rv) (specPtr sd :: q) UW).1) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  obtain ⟨hst1, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
  have hsdx : sd ∈ xs0 := by
    have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd hsdx).1
  obtain ⟨xs, hks, rs⟩ := J.ep.tcb sd hsdT
  obtain ⟨e', dd, hsst⟩ := tsCode_four (rs.st.symm.trans hs4)
  have hts : specPtr t ≠ specPtr sd := fun h => by
    rw [h, hks] at hkt
    cases hkt
    rcases hrunS with e | e <;> rw [e] at hsst <;> cases hsst
  refine RecvPreA.unbCoreA (Out1 := fun UW σ' =>
      ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (optRef rv) (specPtr sd :: q) UW).1)
    hPl J hA hCs hmb hmax htu hslot hra hrcA hbn hk ?_
  intro s1 UW Q J1 hcw osk hra1 wI hkeep hb1' hpas1 hcurUW hkt1
  have hkt1' := hkt1 xt hkc
  have hks1 : UW.kheap (specPtr sd) = some (.tcb xs) := hkeep _ _ hks (fun e => hts e.symm) (fun _ _ e => by cases e)
  have hk1 : UW.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))) := hkeep _ _ hk
    (fun e => by rw [e, hkt] at hk; cases hk) (fun _ _ e => by cases e)
  have hfl : L.mem s1 (tTflA sd) = L.mem s (tTflA sd) :=
    wI.2.2 _ (field_aligned (J.iplaced.e.tcb sd hsdT) (by simp) (by simp))
      (J.toJStage3A.tcbWord_offIpcA hsdT (K := 3456#u64) (by simp) (by unfold TWOffN; simp) (by simp))
  have hxt : ∀ xt', UW.kheap UW.curThread = some (.tcb xt') → xt' = { xt with tcbSchedContext := none } := by
    intro xt' h
    rw [hkt1'] at h
    exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  have hys : ∀ y, UW.kheap (specPtr sd) = some (.tcb y) → y = xs := fun y h => by
    rw [hks1] at h; exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  exact RecvPreA.recvSendA_core hA hPl J1 hCs h1 hmb hmax htu hslot (SlotCov.keepA osk hcov)
    ((osk.capA hslot).trans hsc) hra1 hrcA hrv
    (fun r' g' c => by
      obtain ⟨rs', h1', h2'⟩ := hrcap r' g' c
      exact ⟨rs', h1', (osk.capA h1').trans h2'⟩)
    hp hk1 hb1'
    (fun y xt' hy hx => by
      rw [hys y hy, hxt xt' hx]
      rcases hsnd xs xt hks hkc with g | ⟨f, hf, hok⟩
      · exact Or.inl g
      · exact Or.inr ⟨f, hf, fun hn => FaultOKA.unbA hn hfl (hok hn)⟩)
    (fun hne y hy => by rw [hys y hy]; exact hng hne xs hks)

set_option maxHeartbeats 1000000 in
/-- **`handle_recv` (blocking) by a `BndUnbA` receiver against a waiting sender, no reply push** (module docstring):
`recvSendUnbA_core` behind the capability lookups. -/
theorem RecvPreA.recvSendUnbA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rv : U64} {send grant grantReply canReply : Bool} {rc : capability.Cap}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
    (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
    (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true canReply σ
      (fun σ' => ∃ UW, (∃ nn, maybeReturnSc (Z := Unit) (specPtr nn) (specPtr (L.curW s)) σ =
        ({((), UW)}, False)) ∧
        ((), σ') ∈ (specRecvSendA UW.curThread (specPtr p) (optRef rv) (specPtr sd :: q) UW).1) := by
  obtain ⟨hra, hrcA, -, -⟩ := RecvReplyPinA.data hrp hrv
  exact RecvPreA.recvFrontRpA J hcap hrp
    (RecvPreA.recvSendUnbA_core hA hPl J hCs h1 hmb hmax htu hslot hcov hsc hra hrcA hrv hrcap hp hk hbn hsnd hng)

end

end

end Fl4ProofsA64.P3
