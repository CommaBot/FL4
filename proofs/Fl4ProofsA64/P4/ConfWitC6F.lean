/-
P4 (DESIGN.md §9), confidentiality **C6 witnesses, stage 2: `handleFault` to a waiting receiver** (policy `gD`, `PolicyWfNI`).

The pair `sW r o` (`o ∈ {nIdle, nAct}` the hidden notification `0`): the subject's thread `1` with the fault handler `endpointCap 2 0 rwF` (no Grant, no GrantReply), the endpoint `2` holds the waiting receiver `5`, blocked on `2` with Reply
object `r` (`none`: `PartA`; `some 3`: `PartB`, the Reply object `3` links `5`). `FhWait` holds in both runs; `handleFault 1 fU` has exactly one outcome in each (`hf_eval`: `sendIpc_fault_out` and the fault transfer), related by
`handleFault_ep_wait_rr` and different. No premises.
-/
import Fl4ProofsA64.P4.ConfHandleFaultWait
import Fl4ProofsA64.P4.ConfWitC6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev fU : Fault := .unknownSyscallException 0
def t1H : Tcb := { tcbF .running none with tcbFaultHandler := .endpointCap 2 0 rwF }
def sW (r : Option ObjRef) (o : Notification) : State DetExt := emb (updK (jS (fSend r o)) 1 (.tcb t1H))
def sF (r : Option ObjRef) (o : Notification) : State DetExt := updK (sW r o) 1 (.tcb { t1H with tcbFault := some fU })

theorem sF_k (r : Option ObjRef) (o : Notification) :
    (sF r o).kheap 0 = some (.notification o) ∧ (sF r o).kheap 2 = some (.endpoint (.recvEP [5])) ∧
      (sF r o).kheap 5 = some (.tcb (tcbF (rcvSt r) none)) ∧ (sF r o).kheap 3 = some (.reply { replyTcb := some 5, replySc := none }) ∧
      (sF r o).kheap 1 = some (.tcb { t1H with tcbFault := some fU }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sF, sW, emb_kheap, updK_kheap, jS_kheap, jK, fSend, fBase]

theorem fr_pre (r : Option ObjRef) (o : Notification) : FRecv 1 2 5 r (sF r o) := by
  obtain ⟨-, k2, k5, -, k1⟩ := sF_k r o
  have d1 : (deqStep (sF r o) 2 5).kheap 1 = some (.tcb { t1H with tcbFault := some fU }) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne (by decide)]; exact k1
  have d5 : (deqStep (sF r o) 2 5).kheap 5 = some (.tcb (tcbF (rcvSt r) none)) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne (by decide)]; exact k5
  refine ⟨⟨[], k2⟩, ⟨by decide, { t1H with tcbFault := some fU }, tcbF (rcvSt r) none, fU, d1, d5, rfl, fun b h => by simp [fU] at h, fun p hp => ?_⟩, fun x hx => ?_⟩
  · simp [ipcBufOfA, tcbF, defaultTcb] at hp
  · rw [k5] at hx; simp only [Option.some.injEq, KernelObject.tcb.injEq] at hx; subst hx; exact ⟨⟨_, rfl⟩, rfl⟩

theorem fw_pre (r : Option ObjRef) (o : Notification) (hr : (FRecv 1 2 5 none (sF r o) ∨ ∃ r', FRecvL 1 2 5 r' (sF r o))) :
    FhWait aagC 1 2 fU (sW r o) :=
  ⟨canRead_of_owned (by simp [aagC, wAag]), t1H, 0, rwF, 5, by simp [sW, emb_kheap, updK_kheap, jS_kheap, jK], rfl, by simp [rwF], by simp [rwF], hr,
    ⟨.syncSend, Or.inl rfl, by show aagC.objAbs 5 = aagC.objAbs 2; simp [aagC, wAag]⟩⟩

/-- **`PasRefined` of the handler state**: `sW r o` is the `WitSt` state `jS (fSend r o)` with one TCB slot written (`PasRefined.of_setCap`): the cap `endpointCap 2 0 rwF` is already in the CNode `4` (same label), so `CapPolicyOk`. -/
theorem sW_refined (r : Option ObjRef) (hr : ∀ r', r = some r' → r' ≠ 0) (o : Notification) (ho : o = nIdle ∨ o = nAct) : PasRefined aagC (sW r o) := by
  have hp : PasRefined aagC (emb (jS (fSend r o))) := pasRefined_emb.2 (wit_refinedD (jS_witSt (fSend_ok r hr o (ntfn_ok ho))))
  have hcap : capsOfState (emb (jS (fSend r o))) (4, [false]) = some (.endpointCap 2 0 rwF) := by
    unfold capsOfState; dsimp only; rw [show (emb (jS (fSend r o))).kheap 4 = some (.cnode 1 csF) by simp [emb_kheap, jS_kheap, jK]]; simp [capOf, csF]
  have hc := (CapPolicyOk.of_slot hp hcap).relabel (x' := 1) (by simp [aagC, wAag])
  exact PasRefined.of_setCap hp (cref := tcbCnodeIndex 3) (ko := .tcb (tcbF .running none)) (ko' := .tcb t1H)
    (by simp [emb_kheap, jS_kheap, jK, fSend, fBase]) ⟨3, by decide, rfl, rfl⟩ hc

theorem hf_eval {σ z : State DetExt} {t e : ObjRef} {b : Badge} {r : CapRights} {x : Tcb} {f : Fault} (hk : σ.kheap t = some (.tcb x))
    (hep : x.tcbFaultHandler = .endpointCap e b r) (hs : sendIpc (Z := DetExt) true false b (decide (Rights.allowGrant ∈ r))
      (decide (Rights.allowGrantReply ∈ r)) (decide (x.tcbSchedContext ≠ none)) t e (updK σ t (.tcb { x with tcbFault := some f })) = ({((), z)}, False)) :
    handleFault (Z := DetExt) t f σ = ({((), z)}, False) := by
  have hc : tcbCnodeMap x (tcbCnodeIndex 3) = some (Cap.endpointCap e b r) := by rw [tcbCnodeMap_fh, hep]
  have hsf : sendFaultIpc (Z := DetExt) t (.endpointCap e b r) f (decide (x.tcbSchedContext ≠ none)) σ = ({(true, z)}, False) := by
    unfold sendFaultIpc
    dsimp only
    rw [nd_bind_one (threadSet_eq _ hk)]
    refine (nd_bind_one hs _).trans ?_
    rfl
  unfold handleFault
  rw [nd_pure_bind']
  unfold getTcbFaultHandlerPtr
  rw [nd_bind_one (getCap_tcb_eqAD hk hc), nd_bind_one (threadGet_eqAD _ hk), nd_bind_one hsf]
  unfold NonDet.unless
  rw [if_pos rfl]
  exact (nd_pure_bind' () _ _).trans rfl

theorem z0A (σ : State DetExt) (b : Badge) : (inactStep (fxStep σ 1 2 5 b) 1 5).kheap 0 = σ.kheap 0 := by
  have h2 : (fxStep σ 1 2 5 b).kheap 0 = σ.kheap 0 := by
    unfold fxStep; dsimp only
    rw [fStepD_kheap _ _ _ _ _ _ _ (by decide)]
    unfold deqStep; rw [updK_kheap, Function.update_of_ne (by decide)]
  unfold inactStep runStep
  rw [blockStep_kheap, Function.update_of_ne (by decide), blockStep_kheap, Function.update_of_ne (by decide), h2]

theorem z0B (σ : State DetExt) (b : Badge) : (inactStep (unlinkStep (fxStep σ 1 2 5 b) 5 3) 1 5).kheap 0 = σ.kheap 0 := by
  have h2 : (fxStep σ 1 2 5 b).kheap 0 = σ.kheap 0 := by
    unfold fxStep; dsimp only
    rw [fStepD_kheap _ _ _ _ _ _ _ (by decide)]
    unfold deqStep; rw [updK_kheap, Function.update_of_ne (by decide)]
  unfold inactStep runStep unlinkStep
  rw [blockStep_kheap, Function.update_of_ne (by decide), blockStep_kheap, Function.update_of_ne (by decide), blockStep_kheap,
    Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), h2]

theorem hf_sF (r : Option ObjRef) (o : Notification) (z : State DetExt) (hs : sendIpc (Z := DetExt) true false 0 false false false 1 2 (sF r o) = ({((), z)}, False)) :
    handleFault (Z := DetExt) 1 fU (sW r o) = ({((), z)}, False) :=
  hf_eval (t := 1) (e := 2) (b := 0) (r := rwF) (x := t1H) (by simp [sW, emb_kheap, updK_kheap, jS_kheap, jK]) rfl
    (by rw [decide_eq_false (show Rights.allowGrant ∉ rwF by simp [rwF]), decide_eq_false (show Rights.allowGrantReply ∉ rwF by simp [rwF]),
      decide_eq_false (show ¬ (t1H.tcbSchedContext ≠ none) by simp [t1H, tcbF, defaultTcb])]; exact hs)

theorem hfA_eval (o : Notification) : ∃ z, handleFault (Z := DetExt) 1 fU (sW none o) = ({((), z)}, False) ∧ z.kheap 0 = some (.notification o) := by
  obtain ⟨⟨-, -, ha, y, hy, hfy⟩, -⟩ := ffacts (fr_pre none o) 0
  obtain ⟨x4, hx4, -, hsc⟩ := ha.dest
  exact ⟨_, hf_sF none o _ (sendIpc_fault_out true false 0 (fr_pre none o) rfl hy hfy hx4 hsc), by rw [z0A]; exact (sF_k none o).1⟩

theorem frl (o : Notification) : FRecvL 1 2 5 3 (sF (some 3) o) := ⟨fr_pre _ o, _, (sF_k _ o).2.2.2.1, rfl⟩

theorem hfB_eval (o : Notification) : ∃ z, handleFault (Z := DetExt) 1 fU (sW (some 3) o) = ({((), z)}, False) ∧ z.kheap 0 = some (.notification o) := by
  obtain ⟨hul, ⟨y, hy, hfy⟩, ⟨x4, hx4, hsc⟩, -⟩ := lfacts (frl o) 0
  exact ⟨_, hf_sF _ o _ (sendIpc_fault_out true false 0 (frl o).1 hul hy hfy hx4 hsc), by rw [z0B]; exact (sF_k _ o).1⟩

theorem wit_gen (r : Option ObjRef) {z1 z2 : State DetExt} (hp1 : FhWait aagC 1 2 fU (sW r nIdle)) (hp2 : FhWait aagC 1 2 fU (sW r nAct))
    (e1 : handleFault (Z := DetExt) 1 fU (sW r nIdle) = ({((), z1)}, False)) (e2 : handleFault (Z := DetExt) 1 fU (sW r nAct) = ({((), z2)}, False))
    (n1 : z1.kheap 0 = some (.notification nIdle)) (n2 : z2.kheap 0 = some (.notification nAct)) :
    FhWait aagC 1 2 fU (sW r nIdle) ∧ FhWait aagC 1 2 fU (sW r nAct) ∧ ReadsEquiv aagC (sW r nIdle) (sW r nAct) ∧
      AffectsEquiv aagC ExL.lo (sW r nIdle) (sW r nAct) ∧ sW r nIdle ≠ sW r nAct ∧
      ∃ x y : Unit × State DetExt, x ∈ (handleFault (Z := DetExt) 1 fU (sW r nIdle)).1 ∧ y ∈ (handleFault (Z := DetExt) 1 fU (sW r nAct)).1 ∧
        x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fSend r nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hR' : ReadsEquiv aagC (sW r nIdle) (sW r nAct) := ReadsEquiv.emb (hR.write_same 1 (NonArch.tcb t1H))
  have hA' : AffectsEquiv aagC ExL.lo (sW r nIdle) (sW r nAct) := AffectsEquiv.emb (hA.write_same 1 (NonArch.tcb t1H))
  have m1 : ((), z1) ∈ (handleFault (Z := DetExt) 1 fU (sW r nIdle)).1 := by rw [e1]; exact Set.mem_singleton _
  have m2 : ((), z2) ∈ (handleFault (Z := DetExt) 1 fU (sW r nAct)).1 := by rw [e2]; exact Set.mem_singleton _
  have rr := handleFault_ep_wait_rr aagC ExL.lo (t := 1) (e := 2) (by simp [aagC, wAag]) fU _ _ hR' hA' hp1 hp2 _ m1 _ m2
  have k0 : ∀ o, (sW r o).kheap 0 = some (.notification o) := fun o => (sF_k r o).1.symm ▸ by simp [sF, updK_kheap, Function.update_of_ne]
  exact ⟨hp1, hp2, hR', hA', k0_ne pair_ne _ _ (k0 _) (k0 _), _, _, m1, m2, rr.1, rr.2.1, rr.2.2, k0_ne pair_ne _ _ n1 n2⟩

/-- **`handleFault_ep_wait_rr`, `PartA`** (the waiting receiver has no Reply object). -/
theorem faultwait_witnessA : PasRefined aagC (sW none nIdle) ∧ PasRefined aagC (sW none nAct) ∧ ∃ z1 z2 : State DetExt, handleFault (Z := DetExt) 1 fU (sW none nIdle) = ({((), z1)}, False) ∧
    handleFault (Z := DetExt) 1 fU (sW none nAct) = ({((), z2)}, False) ∧ z1 ≠ z2 ∧ ReadsEquiv aagC z1 z2 ∧ AffectsEquiv aagC ExL.lo z1 z2 := by
  obtain ⟨z1, e1, n1⟩ := hfA_eval nIdle
  obtain ⟨z2, e2, n2⟩ := hfA_eval nAct
  obtain ⟨-, -, -, -, -, x, y, hx, hy, -, h1, h2, h3⟩ := wit_gen none (fw_pre none nIdle (Or.inl (fr_pre _ _))) (fw_pre none nAct (Or.inl (fr_pre _ _))) e1 e2 n1 n2
  rw [e1] at hx; rw [e2] at hy
  obtain rfl := Prod.mk.inj (Set.mem_singleton_iff.mp hx) |>.2
  obtain rfl := Prod.mk.inj (Set.mem_singleton_iff.mp hy) |>.2
  exact ⟨sW_refined none (fun _ h => nomatch h) _ (Or.inl rfl), sW_refined none (fun _ h => nomatch h) _ (Or.inr rfl), _, _, e1, e2, h3, h1, h2⟩

/-- **`handleFault_ep_wait_rr`, `PartB`** (the receiver is linked to the Reply object `3`: a real `ReplyRecv` handler). -/
theorem faultwait_witnessB : PasRefined aagC (sW (some 3) nIdle) ∧ PasRefined aagC (sW (some 3) nAct) ∧ ∃ z1 z2 : State DetExt, handleFault (Z := DetExt) 1 fU (sW (some 3) nIdle) = ({((), z1)}, False) ∧
    handleFault (Z := DetExt) 1 fU (sW (some 3) nAct) = ({((), z2)}, False) ∧ z1 ≠ z2 ∧ ReadsEquiv aagC z1 z2 ∧ AffectsEquiv aagC ExL.lo z1 z2 := by
  obtain ⟨z1, e1, n1⟩ := hfB_eval nIdle
  obtain ⟨z2, e2, n2⟩ := hfB_eval nAct
  obtain ⟨-, -, -, -, -, x, y, hx, hy, -, h1, h2, h3⟩ := wit_gen (some 3) (fw_pre _ nIdle (Or.inr ⟨3, frl _⟩)) (fw_pre _ nAct (Or.inr ⟨3, frl _⟩)) e1 e2 n1 n2
  rw [e1] at hx; rw [e2] at hy
  obtain rfl := Prod.mk.inj (Set.mem_singleton_iff.mp hx) |>.2
  obtain rfl := Prod.mk.inj (Set.mem_singleton_iff.mp hy) |>.2
  exact ⟨sW_refined _ (fun r' h => by cases h; decide) _ (Or.inl rfl), sW_refined _ (fun r' h => by cases h; decide) _ (Or.inr rfl), _, _, e1, e2, h3, h1, h2⟩

end

end Fl4ProofsA64.P4
