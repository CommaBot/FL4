/-
P3 (aarch64, Stage-3 `hcaps` drop, ruling (b), contract §13.4): **`send_ipc` to a waiting receiver with an
extra-cap transfer** (a granting, fault-free sender whose message carries extra caps). `EpSendRecvA.send_ipc_recvA`
excludes this case (`hcase`); `do_ipc_transfer_capsA` lives downstream of `EpSendRecvA`
(`IpcXferCapsDoA → IpcXferOrthA → IpcExtraCapTransferDischA → … → EpSendRecvA`), so the caps joint is this new
downstream module. No existing statement changed.

* Spec: **`sendIpc_recv_runMemA`** / **`sendIpc_recv_blockMemA`** (`sendIpc_recv_runA` / `sendIpc_recv_blockA` from
  a transfer outcome by membership: `cap_insert` makes `do_ipc_transfer` nondeterministic).
* `XcKhFrA.tcbA` / `.keepA` / `.backA`: what the non-receiver heap frame of the transfer keeps.
* **`XcJointFootA`**: the footprint export of a joint with a cap transfer: endpoint writes up to the cap loop, the
  joint relation `JAtZAX` at a new CDT ghost right after `transfer_caps`, then `FpA` (endpoint or scheduler words).
* **`send_ipc_recvCapsA`**: dequeue, `do_ipc_transfer_capsA`, then the unchanged tails of `send_ipc_recvA`
  (`send_recv_replyA` rebased at the transfer's post-state, `send_tail_fromA`, `send_block_tailA`).

Case hypotheses (no named premise): those of `send_ipc_recvA` (without `hcase`) and those of
`do_ipc_transfer_capsA`, stated at the entry state (`hJ` over every endpoint-write / `EpStep` successor; `hRd` over
states with the entry's `ksb`). The post gives an outcome by membership (no spec non-failure, which the dispatch
consumers drop).
-/
import Fl4ProofsA64.P3.IpcXferCapsDoA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Spec
open Fl4Spec

/-- `sendIpc_recv_runA` by membership: the transfer's outcome is one of several. -/
theorem sendIpc_recv_runMemA {σ : State Unit} {t e d : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk : Bool) (badge : Badge) (g gr : Bool)
    {σ2 σ3 σ' : State Unit}
    (hT : ((), σ2) ∈ (doIpcTransfer (Z := Unit) t (some e) badge g d
      (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d)))).1)
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hf3 : xt3.tcbFault = none)
    (hkd3 : σ3.kheap d = some (.tcb x3))
    (hτ : ((), σ') ∈ (specSendTailA d (stsAct (updK σ3 d (.tcb { x3 with tcbState := .running })) d)).1) :
    ((), σ') ∈ (sendIpc (Z := Unit) blk false badge g gr false t e σ).1 := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind']
    refine mem_bindA.2 ⟨((), σ2), hT, ?_⟩
    try dsimp only
    rw [nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3), nd_bind_one (threadGet_eq _ hkt3), hf3]
    simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte, false_and]
    rw [nd_when_false_bindA (by simp), nd_bind_one (setThreadState_eq _ hkd3)]
    exact hτ

/-- `sendIpc_recv_blockA` by membership. -/
theorem sendIpc_recv_blockMemA {σ : State Unit} {t e d : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    {σ2 σ3 σ' : State Unit}
    (hT : ((), σ2) ∈ (doIpcTransfer (Z := Unit) t (some e) badge g d
      (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d)))).1)
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3)) (htd : t ≠ d)
    (hcf : call = true ∨ xt3.tcbFault ≠ none) (hnp : (g = false ∧ gr = false) ∨ rep = none)
    (hτ : ((), σ') ∈ (specSendTailA d (stsAct (updK (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t) d
        (.tcb { x3 with tcbState := .running })) d)).1) :
    ((), σ') ∈ (sendIpc (Z := Unit) blk call badge g gr cd t e σ).1 := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  have hkd4 : (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t).kheap d = some (.tcb x3) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne (Ne.symm htd), hkd3]
  have hn : ¬ ((g = true ∨ gr = true) ∧ rep ≠ none) := by
    rintro ⟨h1, h2⟩
    rcases hnp with ⟨rfl, rfl⟩ | rfl
    · simp at h1
    · exact h2 rfl
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind']
    refine mem_bindA.2 ⟨((), σ2), hT, ?_⟩
    try dsimp only
    rw [nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3), if_pos hcf, if_neg hn, nd_bind_one (setThreadState_eq _ hkt3),
      nd_bind_one (setThreadState_eq _ hkd4)]
    exact hτ

end Spec

/-! ## The non-receiver heap frame -/

/-- A TCB other than `r` stays a TCB with the same non-cap fields. -/
theorem XcKhFrA.tcbA {r p : ObjRef} {σ σ' : State Unit} (h : XcKhFrA r σ σ') (hp : p ≠ r) {x : Tcb}
    (hx : σ.kheap p = some (.tcb x)) : ∃ y, σ'.kheap p = some (.tcb y) ∧ tcbNcA y = tcbNcA x := by
  rcases h p hp with e | ⟨n, cs, cs', e1, -⟩ | ⟨z, z', e1, e2, e3⟩
  · exact ⟨x, e.trans hx, rfl⟩
  · rw [hx] at e1; cases e1
  · rw [hx] at e1; cases e1; exact ⟨z', e2, e3⟩

/-- An object other than `r` that is no CNode and no TCB is kept. -/
theorem XcKhFrA.keepA {r p : ObjRef} {σ σ' : State Unit} (h : XcKhFrA r σ σ') (hp : p ≠ r) {o : KernelObject}
    (ho : σ.kheap p = some o) (hc : ∀ n cs, o ≠ .cnode n cs) (ht : ∀ x, o ≠ .tcb x) : σ'.kheap p = some o := by
  rcases h p hp with e | ⟨n, cs, cs', e1, -⟩ | ⟨z, z', e1, -, -⟩
  · exact e.trans ho
  · rw [ho] at e1; cases e1; exact absurd rfl (hc n cs)
  · rw [ho] at e1; cases e1; exact absurd rfl (ht z)

/-- An object other than `r` that is no CNode and no TCB after the step was there before. -/
theorem XcKhFrA.backA {r p : ObjRef} {σ σ' : State Unit} (h : XcKhFrA r σ σ') (hp : p ≠ r) {o : KernelObject}
    (ho : σ'.kheap p = some o) (hc : ∀ n cs, o ≠ .cnode n cs) (ht : ∀ x, o ≠ .tcb x) : σ.kheap p = some o := by
  rcases h p hp with e | ⟨n, cs, cs', -, e2⟩ | ⟨z, z', -, e2, -⟩
  · exact e.symm.trans ho
  · rw [ho] at e2; cases e2; exact absurd rfl (hc n cs')
  · rw [ho] at e2; cases e2; exact absurd rfl (ht z')

section Fl4
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}
variable {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
variable {Wr : State Unit → S → U64 → Prop}

variable (st AR Z OS E R Bf Wr m) in
/-- **The footprint of a joint with a cap transfer** from `(s, σ)` to `s'`: endpoint writes (an `EpStep`) up to the
cap loop, the joint relation at a new CDT ghost `G'` right after `transfer_caps` (the MDB tree, `SInvXA` kept), then
endpoint or scheduler words (`FpA`) from there. -/
def XcJointFootA (s : S) (a : A) (σ : State Unit) (s' : S) : Prop :=
  ∃ s1 σ1 s2 σ2 G', WritesIn st s s1 (EWrite Z.T E R Bf) ∧ EpStep σ σ1 ∧
    JAtZAX (L := L) AR { Z with G := G' } s2 a σ2 m ∧ TreeA st OS G'.chains G'.par s2 ∧
    (∀ n, SInvXA σ1 m n → SInvXA σ2 m n) ∧ FpA st Z.T E R Bf Wr σ2 s2 s'

/-- **`send_ipc` to a waiting receiver with an extra-cap transfer** (module docstring). -/
theorem send_ipc_recvCapsA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (hF : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) Wr)
    {s : S} {a : A} {σ : State Unit} (hPl : PlaceA Z.th (L.ksb s))
    (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hC : BufCover st Z.T Bf s σ)
    (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) (hth : Z.th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3) (hft : xt.tcbFault = none)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : Z.th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk call cd : Bool)
    (hbr : (call = false ∧ cd = false) ∨
      (call = true ∧ ((g = false ∧ gr = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
        SndRunA σ (specPtr t) xt))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (EWrite Z.T E R Bf) → EpStep σ σ1 →
      InsBaseA (L := L) AR Z H OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA e (capA st s1 x) ↔ SUnwA (some (specPtr e)) c))
    (hE : ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    endpoint.send_ipc st ar s a blk call badge g gr cd t e ⦃ r => r.2 = a ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv g gr cd (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
        XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1 ⦄ := by
  have hO := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  obtain ⟨hst2, xs, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨d', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : d = d' := specPtr_inj hd'
  subst hdd
  have hdT : d ∈ Z.T := hQ.mem d (by simp)
  have hda := PE.tcb d hdT
  have hxd := hR.at_tcb hdT hkd
  have hxt := hR.at_tcb ht hkt
  have hd3 : (L.mem s (stA d)).val = 3 := (hB d (by simp)).1
  have hdb : L.mem s (tBlockA d) = e := (hB d (by simp)).2
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (hxd.st.symm.trans hd3)
  have he' : e' = specPtr e := by
    have := hxd.blk e' (by rw [hstd]; rfl); rw [hdb] at this; exact this.symm
  subst he'
  have htd : t ≠ d := by intro h; subst h; exact hnb (hxt.st.symm.trans hd3)
  have hde : specPtr d ≠ specPtr e := kheap_ne hkd hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  -- FL4: the endpoint's state and queue
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq, hst2] at hst0
  subst hst0
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.1]; decide)]
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = d := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  -- the dequeue
  have hd : specPtr d ∈ (Endpoint.recvEP (specPtr d :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (ep_dequeue_raw PE s σ hR he hk hd) ?_
  rintro s1 ⟨-, hR1, hW1, hE1, hA1⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  have hkt1 : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr t) =
      some (.tcb xt) := by rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkd1 : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr d) =
      some (.tcb xd) := by rw [updK_kheap, Function.update_of_ne hde, hkd]
  have hmem : ∀ y, IsSlotA Z.th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hW1.2.2 y hal (hoff y hy).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff y hy).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.recvEP (specPtr d :: q)) (specPtr d))
  have hV1 : SlotsValidA Z.th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st Z.T Bf s1 (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) :=
    BufCover.ewA PE hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, updK_kheap, Function.update_self] at hx; cases hx
      rwa [updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  have hPl1 : PlaceA Z.th (L.ksb s1) := by rw [hW1.1]; exact hPl
  -- the transfer with extra caps
  refine WP.spec_bind (do_ipc_transfer_capsA (AR := AR) (H := H) (OS := OS) P PE hPl1 hR1 hS1 hSt1 hV1 hC1
    (hNative.ewA PE hW1) ht hdT htd hth hdh hkt1 hkd1 hft hu1 hoff e badge g hsub
    (fun s2 σ2 hR2 hS2 hW2 hE2 => hJ s2 σ2 hR2 hS2 (WritesIn.ew hW1 hW2) (hE1.trans hE2)) hep hE
    (fun s2 σ2 h hS => hRd s2 σ2 (h.trans hW1.1) hS)) ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨sa, σa, sb, σb, G', hWa, hEa, J, Tr, SI, hWb, hEb⟩, hfr, hK, x2, hkd2, hx2⟩
  obtain ⟨xt2, hkt2, hxt2⟩ := XcKhFrA.tcbA hfr htd' hkt1
  have hft2 : xt2.tcbFault = none := by
    have := congrArg Tcb.tcbFault hxt2; exact this.trans hft
  have hst2' : x2.tcbState = .blockedOnReceive (specPtr e) rep dd := by
    have := congrArg Tcb.tcbState hx2; exact this.trans hstd
  have hk1e : (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr e) =
      some (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d))) := by rw [updK_kheap, Function.update_self]
  have hdb1 : L.mem s1 (tBlockA d) = e := by rw [hA1 _ (a_blk hda).1 ⟨d, hdT, (a_blk hda).2⟩, hdb]
  have hq1 := dequeued_not_queued hR1 he hdb1 hk1e
    (epDeq_not_mem (z := .recvEP (specPtr d :: q)) (xs := d :: xs') (by rw [hq']; rfl) hQ.nodup d)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr d := by intro h; rw [h, hkd2] at hz; cases hz
    exact hq1 e'' he'' z (hfr.backA hne hz (fun _ _ h => by cases h) (fun _ h => by cases h))
  have hrr : ∀ r, rep = some r → ∃ xr, σ2.kheap r = some (.reply xr) ∧ xr.replyTcb = some (specPtr d) := by
    intro r hr
    obtain ⟨xr, hkr, hb⟩ := hrep xd hkd _ _ _ (by rw [hstd, hr])
    have hre : r ≠ specPtr e := fun h => by rw [h, hk] at hkr; cases hkr
    have hrd : r ≠ specPtr d := fun h => by rw [h, hkd] at hkr; cases hkr
    refine ⟨xr, hfr.keepA hrd ?_ (fun _ _ h => by cases h) (fun _ h => by cases h), hb⟩
    rw [updK_kheap, Function.update_of_ne hre, hkr]
  have hK2 : SchedKeepA σ σ2 := (SchedKeepA.step hE1).trans hK
  have hpre : ∀ s', FpA st Z.T E R Bf Wr σ2 s2 s' →
      XcJointFootA st AR Z OS m E R Bf Wr s a σ s' := fun s' hfp =>
    ⟨sa, σa, sb, σb, G', WritesIn.ew hW1 hWa, hE1.trans hEa, J, Tr, SI,
      FpA.trans hF (FpA.of_ew hWb) (ssz_of_epStep hEb) hfp⟩
  -- the tails of `send_ipc_recvA`, rebased at the transfer's post-state
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hdT hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (send_recv_replyA hO.to0 hF.to0 PE hS2 hR2 hS2 (WritesIn.refl _ _) (EpStep.refl _) hdT
    (fun _ _ => rfl) htd' hkt2 hkd2 hkd2 hst2' hst2' hrr hq2 i hi) ?_
  rintro s3 ⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, hfp3⟩
  have hxt3 := hR3.at_tcb ht hkt3
  rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, hnp, hsr⟩
  · -- no call, no donation: the receiver runs
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
    have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
      rw [hi1, hxt3.fault0.2 hft2]; unfold fl4_abi.consts.fault.NullFault; rfl
    simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply ok_bind_specA
    refine WP.spec_bind (set_thread_state_relF hO hF PE s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
      sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) (NoBlockE.updT hkd3 _ (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩))))
      ?_
    rintro s5 ⟨hR5, hS5, hfp5⟩
    refine WP.spec_mono (send_tail_fromA hO hF PE a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5
      (FpA.trans hF hfp3 hz3 hfp5) (hz3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))) ?_
    rintro r ⟨ha, -, σ', hm, hR', hS', hfp'⟩
    exact ⟨ha, σ', sendIpc_recv_runMemA hk hkd hde hstd blk badge.bv g gr hT hU hkt3 hft2 hkd3 hm, hR', hS',
      hpre _ hfp'⟩
  · -- a call without a reply push: the sender becomes inactive
    have hsr3 : SndRunA σ3 (specPtr t) xt2 := by
      obtain ⟨h1, h2, h3, h4⟩ := hsr.keep (hK2.trans hK3)
      refine ⟨?_, h2, h3, h4⟩
      have := congrArg Tcb.tcbState hxt2; rw [show xt2.tcbState = xt.tcbState from this]; exact h1
    have hnp' : (g = false ∧ gr = false) ∨ rep = none := hnp.imp id fun h => by
      cases rep with
      | none => rfl
      | some r => exact absurd hstd (h _ r dd)
    have htail := send_block_tailA hO hF PE a hSR ht hdT htd hon hR3 hS3 hkt3 hsr3 hkd3 hnr3 hni3 hcls3 hq3 rfl
      hfp3 hz3
    have hfin : ∀ (x : Result (S × A)), x ⦃ r => r.2 = a ∧
        ¬ (specSendTailA (specPtr d) (stsAct (updK (stsAct (updK σ3 (specPtr t)
          (.tcb { xt2 with tcbState := .inactive })) (specPtr t)) (specPtr d) (.tcb { x3 with tcbState := .running }))
          (specPtr d))).2 ∧
        ∃ σ', ((), σ') ∈ (specSendTailA (specPtr d) (stsAct (updK (stsAct (updK σ3 (specPtr t)
          (.tcb { xt2 with tcbState := .inactive })) (specPtr t)) (specPtr d)
          (.tcb { x3 with tcbState := .running })) (specPtr d))).1 ∧
          EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
          FpA st Z.T E R Bf Wr σ2 s2 r.1 ⦄ →
        x ⦃ r => r.2 = a ∧
          ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk true badge.bv g gr cd (specPtr t) (specPtr e) σ).1 ∧
          EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
          XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1 ⦄ := by
      intro x hx
      refine WP.spec_mono hx ?_
      rintro r ⟨ha, -, σ', hm, hR', hS', hfp'⟩
      exact ⟨ha, σ', sendIpc_recv_blockMemA hk hkd hde hstd blk true badge.bv g gr cd hT hU hkt3 hkd3 htd'
        (Or.inl rfl) hnp' hm, hR', hS', hpre _ hfp'⟩
    simp only [↓reduceIte]
    rcases hnp' with ⟨rfl, rfl⟩ | hrn
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
      exact hfin _ htail
    · simp only [hi0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hfin _ htail

end Fl4

end

end Fl4ProofsA64.P3.Endp
