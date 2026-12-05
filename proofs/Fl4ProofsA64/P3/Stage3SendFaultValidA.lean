/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **`SchedValidA` across `send_ipc` from a faulted sender to a waiting
receiver**, the sibling of `sendIpc_recv_schedValidA`.

* `doIpcTransfer_any_tkA`: `do_ipc_transfer` with or without a fault keeps the scheduler's data and `RqDomPrio`.
* `replyPushNoDon_fia`: a reply push without donation keeps `FIA` (the caller, with an active SC, blocks).
* **`sendIpc_recv_schedValidFA`**: every outcome keeps `SchedValidA` (no donation, an inactive sender, a reply push to a
  receiver without SC, or a reply push to a receiver that has its own SC).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- The thread's TCB (if any) has the fault `f`. -/
def FaultIsA (t : ObjRef) (f : Option Fault) (σ : State Unit) : Prop :=
  ∀ x, σ.kheap t = some (.tcb x) → x.tcbFault = f

theorem FaultIsA.sik {t i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {f : Option Fault} {σ σ' : State Unit}
    (h : FaultIsA t f σ) (R : SIKA i M N don σ σ') : FaultIsA t f σ' := fun y hy => by
  obtain ⟨x, hx, g⟩ := R.tcbB hy
  rw [g.fault]; exact h x hx

/-- Two triples with one precondition (`HT.and` lives downstream). -/
theorem htAnd {α : Type} {m : SMonad Unit α} {P : State Unit → Prop} {Q1 Q2 : α → State Unit → Prop}
    (h1 : HT P m Q1) (h2 : HT P m Q2) : HT P m (fun a σ => Q1 a σ ∧ Q2 a σ) :=
  fun σ hσ r hr => ⟨h1 σ hσ r hr, h2 σ hσ r hr⟩

/-- **A reply push without donation** keeps `FIA`. -/
theorem replyPushNoDon_fia {t d r : ObjRef} (htd : d ≠ t) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ BAs [d] σ)
      (replyPush (Z := Unit) t d r false) (fun _ σ => FIA σ ∧ BAs [d] σ) := by
  unfold replyPush
  let P : State Unit → Prop := fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ BAs [d] σ
  have keep : ∀ σ σ', TKeepA σ σ' → CellsEq σ σ' → P σ → P σ' := fun σ σ' k c h => by
    obtain ⟨h1, h2, ⟨x, sc, e, es, y, n, ey, ea⟩, h4⟩ := h
    obtain ⟨y', ey', ea'⟩ := k.2.2.2.2.2.2.2.1 sc y n ey
    exact ⟨h1.ofTKeep k, h2.ofCells c, ⟨x, sc, (c.2 _ _).1 e, es, y', n, ey', ea'.trans ea⟩, h4.ofTKeep k⟩
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m → HT P m (fun _ σ => P σ) :=
    fun h1 h2 σ h z hz => keep σ _ (h1 σ z hz) (h2 σ z hz) h
  refine HT.bind (T (by unfold getTcbObjRef; tpres) (by unfold getTcbObjRef; cpres)) fun _ => ?_
  refine HT.bind (T (by unfold getTcbObjRef; tpres) (by unfold getTcbObjRef; cpres)) fun _ => ?_
  refine HT.bind (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ BAs [d] σ) (fun σ h z hz => ?_) fun _ => ?_
  · have := setThreadStateB t (.blockedOnReply r) (BAs [d]) (fun σ x hx h => h.tcbUpd hx rfl)
      (fun σ a h => h.act a) σ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩ z hz
    exact ⟨this.1, this.2.2⟩
  intro σ h z hz
  unfold NonDet.when at hz
  rw [if_neg (by simp)] at hz
  have e : z = ((), σ) := hz
  rw [e]; exact h

/-- The donating `when` branch of a plain send: the sender's SC goes to the receiver. -/
theorem scActive_onlyFrameA (p : ObjRef) : TFrame (fun σ => ScActiveAtA σ p) :=
  ⟨fun σ σ' k h => by
      obtain ⟨y, n, e, a⟩ := h
      obtain ⟨y', e', a'⟩ := k.2.2.2.2.2.2.2.1 p y n e
      exact ⟨y', n, e', a'.trans a⟩,
   fun σ σ' hk _ h => by
      obtain ⟨y, n, e, a⟩ := h
      exact ⟨y, n, by rw [hk]; exact e, a⟩,
   fun σ q x x' hx _ h => by
      obtain ⟨y, n, e, a⟩ := h
      have ne : p ≠ q := fun h => by rw [h, hx] at e; cases e
      exact ⟨y, n, by simpa [Function.update_of_ne ne] using e, a⟩⟩

def donPlainM (t d : ObjRef) : SMonad Unit Unit := do
  let c ← getTcbObjRef Tcb.tcbSchedContext t
  schedContextDonate (Z := Unit) (the c) d

/-- **A plain send's donation** (`can_donate`, a receiver without SC, a sender with an active SC) keeps `FIA` and
leaves the receiver's bound SC active. -/
theorem donPlain_fia {t d sc : ObjRef} :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs t (some sc) σ ∧ ScIs d none σ)
      (donPlainM t d) (fun _ σ => FIA σ ∧ BAs [d] σ) := by
  unfold donPlainM
  refine HT.bind (Q := fun a σ => (FIA σ ∧ RqDomPrio σ ∧ (ScIs d none σ ∧ ScActiveAtA σ sc)) ∧
      a = some sc) (fun σ h z hz => ?_) fun a => ?_
  · unfold getTcbObjRef at hz
    obtain ⟨x, sc', e, es, act⟩ := h.2.2.1
    have ez := threadGet_valA Tcb.tcbSchedContext e hz
    have h3 := h.2.2.2.1 x e
    obtain rfl : sc' = sc := Option.some.inj (es.symm.trans h3)
    rw [ez]
    exact ⟨⟨h.1, h.2.1, h.2.2.2.2, act⟩, h3⟩
  intro σ ⟨h, ha⟩ z hz
  subst ha
  have a1 := donateR_fia sc d _ (scActive_onlyFrameA sc) σ ⟨h.1, h.2.2.1, Or.inl h.2.1, h.2.2.2⟩ z hz
  have a2 := donate_bindsA sc d σ trivial z hz
  have fia : FIA z.2 := by
    refine ⟨⟨a1.1.1.rq, fun e1 e2 => a1.1.1.act e1 e2 id, fun u x sc' e1 e2 e3 => ?_⟩, a1.1.2⟩
    by_cases hu : u = d
    · subst u
      rw [a2 x e1] at e3
      cases e3
      exact a1.2
    · exact a1.1.1.blk u x sc' e1 e2 e3 hu
  refine ⟨fia, fun u hu x sc' e es => ?_⟩
  obtain rfl := List.mem_singleton.1 hu
  rw [a2 x e] at es; cases es
  exact ⟨x, sc, e, a2 x e, a1.2⟩

/-- **A plain send's donation is `SIKA`** (the donating `when` branch of `send_ipc`). -/
theorem donPlain_sikA {i : ObjRef} {M N : ObjRef → Prop} {σ : State Unit} {t d : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hD : DonA σ t x) (hMd : M d) (hti : t ≠ i) (hdi : d ≠ i)
    (hsc : x.tcbSchedContext ≠ none) :
    PresRC (SIKA i M N true) (SIKA i M N false σ) (donPlainM t d) := by
  unfold donPlainM
  intro s hs z hz
  obtain ⟨⟨c, s1⟩, h1, hx⟩ := mem_bindA.1 hz
  unfold getTcbObjRef at h1
  obtain ⟨y, hy, ey⟩ := SIKA.tcbScA hs hk
  obtain ⟨ec, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hy h1)
  subst es
  rw [ey] at ec
  subst ec
  cases hsc' : x.tcbSchedContext with
  | none => exact absurd hsc' hsc
  | some sc =>
    rw [hsc'] at hx
    exact schedContextDonate_sikA sc d t (hD sc hsc').1 hdi hti hMd s1 (hD.keep hsc' hs) z hx

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `do_ipc_transfer` (both cases) keeps the scheduler's data and `RqDomPrio`. -/
theorem doIpcTransfer_any_tkA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool) (hcase : XferCaseA xs grant) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv) σ).1,
      TKeepA σ x.2 ∧ (RqDomPrio σ → RqDomPrio x.2) := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  · exact doIpcTransfer_tkA hPl sf hR hV htr hks hkr hf hal ep badge grant hcaps
  let R : State Unit → State Unit → Prop := fun a b => TKeepA a b ∧ (RqDomPrio a → RqDomPrio b)
  haveI : PreO R := ⟨fun s => ⟨PreO.refl s, id⟩, fun h1 h2 => ⟨PreO.trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩⟩
  have hM : ∀ {α : Type} (m : NonDet MachineState α), PresR R (doMachineOp (Z := Unit) m) := fun m s y hy => by
    refine ⟨doMachineOp_tpres _ s y hy, fun h => ?_⟩
    have q : y.2.readyQueues = s.readyQueues ∧ y.2.kheap = s.kheap := by
      obtain ⟨y1, hy1, hy⟩ := hy
      have e1 : y1 = (s.machineState, s) := hy1
      subst e1
      obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hy⟩ := hy
      have e2 : s2 = s := hy2.2
      subst e2
      obtain ⟨y3, hy3, hy⟩ := hy
      have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
      subst e3
      have e4 : y = (a, { s2 with machineState := ms' }) := hy
      rw [e4]; exact ⟨rfl, rfl⟩
    intro g d p x hx hm
    rw [q.2] at hx; rw [q.1] at hm
    exact h g d p x hx hm
  have key : PresRC R (· = σ) (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
    refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
    refine doFaultTransfer_genA (fun a b e => e ▸ PreO.refl a) (fun t g s y hy => ⟨asUser_tpres t g s y hy, fun h => by
        obtain ⟨x, uc, hx, e⟩ := asUser_spec hy
        rw [e]; exact h.ofTcbRepl hx rfl rfl⟩) (fun p s y hy => ?_) _ _ _ _
      (fun s x regs hx => ⟨setObjTcb_tkeep hx rfl rfl, fun h => h.ofTcbRepl hx rfl rfl⟩) (fun rb _ k _ v => ?_)
    · refine ⟨?_, fun h => h.ofCells ((by unfold schedContextUpdateConsumed; cpres :
        CPres (schedContextUpdateConsumed (Z := Unit) p)) s y hy)⟩
      have w : ∀ c, PresR TKeepA (setScObjRef scConsumedUpdate p c) := fun c s r hr => by
        obtain ⟨z, n, hk, e⟩ := updateSchedContext_memA p _ hr
        rw [e]; exact setObjSc_tkeep hk rfl
      have : PresR TKeepA (schedContextUpdateConsumed (Z := Unit) p) := by
        unfold schedContextUpdateConsumed
        refine PresR.bind (fun s x hx => by rw [← getSchedContext_eqPres p s x hx]; exact PreO.refl s) fun _ =>
          PresR.bind (PresR.pure _) fun _ => ?_
        exact PresR.ite' (PresR.bind (w _) fun _ => PresR.pure _) (PresR.bind (w _) fun _ => PresR.pure _)
      exact this s y hy
    · unfold storeWordOffs
      exact PresR.bind (R := R) PresR.get fun _ => PresR.bind (PresR.assert _) fun _ => hM _
  exact fun x hx => key σ rfl x hx

/-- **`send_ipc` to a waiting receiver from a possibly faulted sender, generically** (as `sendIpc_recv_gA`). -/
theorem sendIpc_recv_gFA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcase : XferCaseA xt g)
    {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (hbr : (call = false ∧ cd = false ∧ xt.tcbFault = none) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ specPtr t ≠ specPtr d ∧
        ActTcbA σ (specPtr t) ∧ (cd = true → xd.tcbSchedContext = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ cd = true ∧
        specPtr t ≠ specPtr d ∧ xd.tcbSchedContext ≠ none ∧ ActTcbA σ (specPtr t)) ∨
      (call = false ∧ cd = true ∧ xt.tcbFault = none ∧ xd.tcbSchedContext = none ∧
        ActTcbA σ (specPtr t)))
    (hI : SchedValidA σ) (hD : RqDomPrio σ)
    {Mid Post : State Unit → Prop}
    (htail : HT (fun σ => (FIA σ ∧ BAs [specPtr d] σ) ∧ Mid σ)
      (do setThreadState (Z := Unit) (specPtr d) .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo (specPtr d))
      (fun _ σ => Post σ))
    (hmid1 : ∀ s1, SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 →
      (call = true ∨ xt.tcbFault ≠ none) → ¬ ((g = true ∨ gr = true) ∧ rep ≠ none) →
      ∀ x ∈ (setThreadState (Z := Unit) (specPtr t) .inactive s1).1, Mid x.2)
    (hmid2 : ∀ s1, SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 →
      (call = true ∨ xt.tcbFault ≠ none) → (g = true ∨ gr = true) → rep ≠ none →
      ∀ x ∈ (replyPush (Z := Unit) (specPtr t) (specPtr d) (the rep) cd s1).1, Mid x.2)
    (hmid3 : ∀ s1, SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 →
      ¬ (call = true ∨ xt.tcbFault ≠ none) → Mid s1)
    (hmid4 : ∀ s1, SIKA σ.idleThread (fun _ => True) (fun _ => False) false σ s1 →
      (call = false ∧ cd = true ∧ xt.tcbFault = none ∧ xd.tcbSchedContext = none ∧
        ActTcbA σ (specPtr t)) →
      ∀ x ∈ (donPlainM (specPtr t) (specPtr d) s1).1, Mid x.2) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, Post x.2 := by
  suffices H : HT (fun s => s = σ) (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) (fun _ s => Post s) from
    fun x hx => H σ rfl x hx
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr d] σ := fun u hu x sc ex hs => by
    obtain rfl := List.mem_singleton.1 hu
    have : x = xd := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkd))
    subst this
    exact ⟨x, sc, ex, hs, hFI.1.blk _ x sc ex (by rw [hst]; rfl) hs⟩
  unfold sendIpc
  intro s hs x hx
  subst hs
  obtain ⟨y, hy, hx'⟩ := mem_bindA.1 hx
  clear hx
  rw [getEndpoint_eq hk] at hy
  have ey : y = (.recvEP (specPtr d :: q), s) := hy
  subst ey
  revert x hx'
  cases blk <;> dsimp only
  all_goals
    refine HT.atA (P := fun σ' => σ' = s) ?_ rfl
    refine HT.bind (Q := fun _ s1 => FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1 ∧ TcbKeepA s s1 ∧ SchedFrameA s s1 ∧
        SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1) (fun σ' h z hz => ?_) fun _ => ?_
    · subst h
      have h1 := (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr d])
        (fun _ _ k h => h.ofTKeep k) :
        HT _ (tcbEpDequeue (Z := Unit) (specPtr d) e) _) σ' ⟨hFI, hD, hBA⟩ z hz
      exact ⟨h1.1, h1.2.1, h1.2.2, TKInst.pres σ' z hz, SPresInst.pres σ' z hz, tcbEpDequeue_sikA _ _ trivial σ' z hz⟩
    refine HT.bind (Q := fun rs s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1 ∧ TcbKeepA s s1 ∧
        SchedFrameA s s1 ∧ SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1) ∧
        rs = .blockedOnReceive e' rep dd) (fun σ' h z hz => ?_) fun rs => ?_
    · have hz' : z = (xd.tcbState, σ') := by
        unfold getThreadState at hz
        exact threadGet_valA _ (h.2.2.2.1 _ _ hkd) hz
      subst hz'
      exact ⟨h, hst⟩
    intro σ' ⟨h, ers⟩ z hz
    subst ers
    dsimp only at hz
    obtain ⟨w, hw, hz1⟩ := mem_bindA.1 hz
    clear hz
    have ew : w = (rep, σ') := hw
    subst ew
    obtain ⟨u, hu, hz2⟩ := mem_bindA.1 hz1
    clear hz1
    have hT := doIpcTransfer_any_tkA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hkt)
      (h.2.2.2.1 _ _ hkd) hal _ _ _ hcase u hu
    have hS : SIKA s.idleThread (fun _ => True) (fun _ => False) false σ' u.2 :=
      doIpcTransfer_any_sikA hPl sf (hR.specSchedA h.2.2.2.2.1.1) hV htr (h.2.2.2.1 _ _ hkt)
        (h.2.2.2.1 _ _ hkd) hal _ _ _ hcase σ' rfl u hu
    have hNF : FaultIsA (specPtr t) xt.tcbFault u.2 := FaultIsA.sik (fun x hx => by
      rw [h.2.2.2.1 _ _ hkt] at hx
      have : xt = x := KernelObject.tcb.inj (Option.some.inj hx)
      rw [← this]) hS
    revert z hz2
    let K : State Unit → Prop := fun s1 => (FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr d] s1) ∧
      SIKA s.idleThread (fun _ => True) (fun _ => False) false s s1
    refine HT.atA (P := fun s1 => K s1 ∧ FaultIsA (specPtr t) xt.tcbFault s1) ?_
      ⟨⟨⟨h.1.ofTKeep hT.1, hT.2 h.2.1, h.2.2.1.ofTKeep hT.1⟩, h.2.2.2.2.2.trans hS⟩, hNF⟩
    refine HT.bind (Q := fun _ s1 => (K s1 ∧ FaultIsA (specPtr t) xt.tcbFault s1) ∧
      (rep ≠ none → StIs (specPtr d) .inactive s1)) ?_ fun _ => ?_
    · cases rep with
      | none => exact HT.pure () (fun _ h => ⟨h, fun c => absurd rfl c⟩)
      | some r =>
        intro s1 h z hz
        have a := replyUnlinkTcbD (specPtr d) r s1 s1 ⟨h.1.1.1, h.1.1.2.1, KI.refl _ s1, h.1.1.2.2⟩ z hz
        have b := replyUnlinkTcb_sikA (i := s.idleThread) (M := fun _ => True) (N := fun _ => False) (don := false)
          (specPtr d) r trivial s1 z hz
        exact ⟨⟨⟨⟨a.1, a.2.1, a.2.2.2⟩, h.1.2.trans b⟩, h.2.sik b⟩,
          fun _ => replyUnlinkTcb_stA (specPtr d) r s1 trivial z hz⟩
    refine HT.bind (Q := fun _ s1 => (K s1 ∧ FaultIsA (specPtr t) xt.tcbFault s1) ∧
        (rep ≠ none → StIs (specPtr d) .inactive s1))
      (fun s1 h z hz => by
        have e : z.2 = s1 := ((threadGet_eqPres _ _) s1 z hz).symm
        rw [e]; exact h) fun scOpt => ?_
    refine HT.bind (Q := fun fault s1 => (K s1 ∧ (rep ≠ none → StIs (specPtr d) .inactive s1)) ∧ fault = xt.tcbFault)
      (HT.threadGet _ (specPtr t) fun s1 h x hx => ⟨⟨h.1.1, h.2⟩, h.1.2 x hx⟩) fun fault => ?_
    intro s1 ⟨⟨⟨h1, hk⟩, hin⟩, ef⟩ z hz
    subst ef
    revert z hz
    refine HT.atA (P := fun s2 => s2 = s1) ?_ rfl
    refine HT.mono (P := fun s2 => (FIA s2 ∧ RqDomPrio s2 ∧ BAs [specPtr d] s2) ∧ s2 = s1) ?_
      (fun s2 e => ⟨e ▸ h1, e⟩) (fun _ _ h => h)
    have inact : HT (fun s2 => (FIA s2 ∧ RqDomPrio s2 ∧ BAs [specPtr d] s2) ∧ s2 = s1)
        (setThreadState (Z := Unit) (specPtr t) .inactive) (fun _ s2 => FIA s2 ∧ BAs [specPtr d] s2) :=
      HT.mono (setThreadStateD (specPtr t) .inactive rfl (BAs [specPtr d]) (fun σ x hx h => h.tcbUpd hx rfl)
        (fun σ a h => h.act a)) (fun _ h => h.1) (fun _ _ h => ⟨h.1, h.2.2.1⟩)
    have mid : ∀ {m : SMonad Unit Unit}, (∀ x ∈ (m s1).1, Mid x.2) →
        HT (fun s2 => (FIA s2 ∧ RqDomPrio s2 ∧ BAs [specPtr d] s2) ∧ s2 = s1) m (fun _ s2 => Mid s2) :=
      fun h s2 e x hx => h x (e.2 ▸ hx)
    split_ifs with c1 c2
    · refine HT.bind (Q := fun _ s2 => (FIA s2 ∧ BAs [specPtr d] s2) ∧ Mid s2)
        (htAnd ?_ (mid (hmid2 s1 hk c1 c2.1 c2.2))) fun _ => htail
      rcases hbr with ⟨rfl, -, hf⟩ | ⟨-, hn⟩ | ⟨-, -, hr, htd, hact, hd0⟩ | ⟨-, -, -, rfl, htd, hdc, hact⟩ |
        ⟨rfl, -, hf, -⟩
      · simp [hf] at c1
      · refine absurd c2 (fun c => ?_)
        rcases hn with ⟨rfl, rfl⟩ | rfl
        · simp at c
        · exact c.2 rfl
      · obtain ⟨x, sc, ex, es, y, n, ey, ea⟩ := hact
        have hx : x = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
        subst hx
        obtain ⟨xt', hxt', exs⟩ : ∃ y, s1.kheap (specPtr t) = some (.tcb y) ∧ (cd = true → y.tcbSchedContext = some sc) := by
          obtain ⟨y, hy, e⟩ := hk.tcbScA ex
          exact ⟨y, hy, fun _ => e.trans es⟩
        have act : ActTcbA s1 (specPtr t) := by
          obtain ⟨z, hz, ez⟩ := hk.tcbScA ex
          obtain ⟨y', ey', gy⟩ := hk.scF ey
          exact ⟨z, sc, hz, ez.trans es, y', n, ey', by unfold scActive at ea ⊢; rw [gy.rm]; exact ea⟩
        cases cd with
        | false =>
          refine HT.mono (replyPushNoDon_fia (Ne.symm htd)) (fun s2 e => ?_) (fun _ _ h => h)
          rw [e.2]
          exact ⟨h1.1, h1.2.1, act, h1.2.2⟩
        | true =>
          refine HT.mono (replyPushDon_fia (sc := sc) (Ne.symm htd)) (fun s2 h => ?_) (fun _ _ h => h)
          obtain ⟨⟨f, rq, -⟩, e⟩ := h
          subst e
          obtain ⟨xd', hxd', exd⟩ := hk.tcbScA hkd
          refine ⟨f, rq, act, fun w hw => ?_, fun w hw => ?_, hin hr⟩
          · rw [hxt'] at hw
            obtain rfl : xt' = w := KernelObject.tcb.inj (Option.some.inj hw)
            exact exs rfl
          · rw [hxd'] at hw
            obtain rfl : xd' = w := KernelObject.tcb.inj (Option.some.inj hw)
            exact exd.trans (hd0 rfl)
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hdc
        obtain ⟨x, sc, ex, es, y, n, ey, ea⟩ := hact
        have hx : x = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
        subst hx
        refine HT.mono (replyPushCalleeSc_fia (c := c) (Ne.symm htd)) (fun s2 h => ?_) (fun _ _ h => h)
        obtain ⟨⟨f, rq, hba⟩, e⟩ := h
        subst e
        obtain ⟨xt', hxt', exs⟩ := hk.tcbScA ex
        obtain ⟨xd', hxd', exd⟩ := hk.tcbScA hkd
        obtain ⟨y', ey', gy⟩ := hk.scF ey
        refine ⟨f, rq, ⟨xt', sc, hxt', exs.trans es, y', n, ey', by unfold scActive at ea ⊢; rw [gy.rm]; exact ea⟩,
          fun w hw => ?_, hba⟩
        rw [hxd'] at hw
        obtain rfl : xd' = w := KernelObject.tcb.inj (Option.some.inj hw)
        exact exd.trans hc
      · simp [hf] at c1
    · exact HT.bind (htAnd inact (mid (hmid1 s1 hk c1 c2))) fun _ => htail
    · refine HT.bind (Q := fun _ s2 => (FIA s2 ∧ BAs [specPtr d] s2) ∧ Mid s2)
        (HT.when (fun hg => ?_) (fun _ _ h => ⟨⟨h.1.1, h.1.2.2⟩, h.2 ▸ hmid3 s1 hk c1⟩)) fun _ => htail
      rcases hbr with ⟨-, rfl, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨hcl, hcdt, hf, hd0, hact⟩
      · exact absurd hg.1 (by simp)
      · exact absurd c c1
      · exact absurd c c1
      · exact absurd c c1
      · obtain ⟨x, sc, ex, es, y, n, ey, ea⟩ := hact
        have hx : x = xt := KernelObject.tcb.inj (Option.some.inj (ex.symm.trans hkt))
        subst hx
        obtain ⟨xt', hxt', exs⟩ := hk.tcbScA ex
        obtain ⟨xd', hxd', exd⟩ := hk.tcbScA hkd
        obtain ⟨y', ey', gy⟩ := hk.scF ey
        have act : ActTcbA s1 (specPtr t) :=
          ⟨xt', sc, hxt', exs.trans es, y', n, ey', by unfold scActive at ea ⊢; rw [gy.rm]; exact ea⟩
        refine htAnd (HT.mono (donPlain_fia (t := specPtr t) (d := specPtr d) (sc := sc)) (fun s2 h => ?_)
          (fun _ _ h => h))
          (mid (hmid4 s1 hk ⟨hcl, hcdt, hf, hd0, ⟨x, sc, ex, es, y, n, ey, ea⟩⟩))
        obtain ⟨⟨f, rq, -⟩, e⟩ := h
        subst e
        refine ⟨f, rq, act, fun w hw => ?_, fun w hw => ?_⟩
        · rw [hxt'] at hw
          obtain rfl : xt' = w := KernelObject.tcb.inj (Option.some.inj hw)
          exact exs.trans es
        · rw [hxd'] at hw
          obtain rfl : xd' = w := KernelObject.tcb.inj (Option.some.inj hw)
          exact exd.trans hd0

/-- **`SchedValidA` across `send_ipc` to a waiting receiver**, faulted senders included (module docstring): no
donation, an inactive sender, or a reply push (`cd = true`: donating, to a receiver without SC). -/
theorem sendIpc_recv_schedValidFA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcase : XferCaseA xt g)
    {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (hbr : (call = false ∧ cd = false ∧ xt.tcbFault = none) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ specPtr t ≠ specPtr d ∧
        ActTcbA σ (specPtr t) ∧ (cd = true → xd.tcbSchedContext = none)) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ cd = true ∧
        specPtr t ≠ specPtr d ∧ xd.tcbSchedContext ≠ none ∧ ActTcbA σ (specPtr t)) ∨
      (call = false ∧ cd = true ∧ xt.tcbFault = none ∧ xd.tcbSchedContext = none ∧
        ActTcbA σ (specPtr t)))
    (hI : SchedValidA σ) (hD : RqDomPrio σ) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, SchedValidA x.2 := by
  have H := sendIpc_recv_gFA hPl sf hR hV htr hk hkt hkd hal blk call badge g gr cd hcase hst hbr hI hD
    (Mid := fun _ => True) (Post := FIA) (HT.mono (sendTail_fia (specPtr d)) (fun _ h => h.1) (fun _ _ h => h))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
  exact fun x hx => SchedValidB.toA (H x hx).1 (H x hx).2

end

end

end Fl4ProofsA64.P3.Sched
