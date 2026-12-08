/-
P4 (DESIGN.md §9), confidentiality **C8-A2-3: an end-to-end witness of the top over `handleInvocation_rr7`**: `callKernel (.syscallEvent .sysNBSend)` on the live pair of `ConfWitTopLive`
(policy `wAagS`, `PolicyWfNI`), with `syscallEvent_rr7` as the event theorem and the `RdCtx` of `K = RdK ∘ trunc`.

Premise: `hcb3` [P] (`3 ≤ resetChunkBits`; the kernel configuration is opaque). **Scope:** the invocation run is `invokeEndpoint`, an arm `rr7` shares with the older layers; none of the C7 arms is run.
`hKe` holds only **vacuously**: `K` allows no endpoint cap, so the badged-send cancel arm is not exercised.
-/
import Fl4ProofsA64.P4.ConfTopSysC7
import Fl4ProofsA64.P4.ConfWitTopLive

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

abbrev Wbot : Invocation → State DetExt → Prop := fun _ _ => False

/-- `hKe` for `Kd'`: vacuous, since `RdK` allows only null caps and Zombies. -/
theorem hKe_Kd : ∀ σ : State DetExt, Kd' σ → ∀ (q : CslotPtr) (r : ObjRef) (b : Badge) (g : CapRights), capsOfState σ q = some (.endpointCap r b g) →
    wAagS.objAbs q.1 = wAagS.subject → wAagS.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv wAagS r σ z.epQueue := fun σ hK q r b g hc _ => by
  rcases hK.1 q (.endpointCap r b g) hc with h | ⟨⟨_, _, _, h⟩, -⟩ <;> cases h

/-- `handleInvocation_rr7`'s precondition on a live state: `hiTop_L`'s, since the decoded invocation is an endpoint send, whose arm precondition is the same. -/
theorem hiTop7_L {σ : State DetExt} (L : LiveS σ) : Q7 wAagS ExL.lo Kd' Wbot false false false false cp0 σ := by
  obtain ⟨info, h⟩ := hiTop_L L
  refine ⟨info, { h with fin := fun a oper hf hd => ?_ }⟩
  have old := h.fin a oper hf hd
  obtain ⟨x1, hk1, hinf, -⟩ := h.tcb
  rw [L.tm.cur] at hk1 hf hd
  obtain rfl : x1 = tLc cU := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans L.tm.k1))
  obtain rfl : info = mL := hinf
  have hf2 : (Except.ok a, σ) ∈ ((frontM 1 cp0 mL : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
  rw [front_L L.tm.k1 L.k4] at hf2
  obtain rfl : a = aL := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1
  have hd2 : (Except.ok oper, σ) ∈ ((decStep false cp0 1 mL aL : SEMonad DetExt Invocation).run σ).1 := hd
  rw [dec_L L.tm.k1] at hd2
  obtain rfl : oper = operE := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hd2)).1
  obtain ⟨x, hk, htk, hown, fp⟩ := old
  exact ⟨x, hk, htk, hown, ⟨fp.pre2, fp.post⟩⟩

theorem inv7_L {σ τ : State DetExt} (Ls : LiveS σ) (Lt : LiveS τ) : InvPreQ wAagS (Q7 wAagS ExL.lo Kd' Wbot) false false false false cap_register σ τ :=
  ⟨top_L Ls, fun cptr hm => by
    obtain rfl := cptr_L Ls hm
    exact ⟨hiTop7_L Ls, hiTop7_L Lt, dr_L Ls⟩⟩

/-- **`callKernel` over `handleInvocation_rr7` on a real two-run pair**: both states `PasRefined` and different, both runs have outcomes, related and different. -/
theorem callKernel_c7_witness (hcb3 : 3 ≤ resetChunkBits) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (lT maxTime o) ∧ PasRefined wAagS (lT maxTime o') ∧ capsOfState (lT maxTime o) slotU = some capU ∧
    ReadsEquiv wAagS (lT maxTime o) (lT maxTime o') ∧ AffectsEquiv wAagS ExL.lo (lT maxTime o) (lT maxTime o') ∧ lT maxTime o ≠ lT maxTime o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT maxTime o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (lT maxTime o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  have hD : MIN_BUDGET < maxTime := minBudgetS_lt
  obtain ⟨hI, hA, hn⟩ := lT_pair maxTime o o' hne
  have hD0 : maxTime ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have h := lT_TmS maxTime hD0 o
  have h' := lT_TmS maxTime hD0 o'
  have L := liveS maxTime hD o ho
  have L' := liveS maxTime hD o' ho'
  have hE : ERun wAagS ExL.lo (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (lT maxTime o) (lT maxTime o') :=
    syscallEvent_rr7 wAagS ExL.lo (rdCtx_rdK' wAagS_wfNI _) ffCtx_rdK' hcb3 hKe_Kd (W := Wbot) (fun _ _ _ _ _ _ _ _ _ _ _ _ hs => hs.elim) hI hA .sysNBSend (cbr_T L.tm L.tcbs)
      (fun u hu => by rw [L.tm.cons] at hu; rw [ts_cm L'.tm u hu]; exact ts_post L'.tm L'.tcbs)
      (fun r hr r' hr' _ => by
        rw [(ts_cbr L.tm r).1 hr, (ts_cbr L'.tm r').1 hr']
        exact inv7_L L L')
  obtain ⟨m1, m2, hI', hA'⟩ := callKernel_gen h h' hD hD rfl rfl L.tcbs L'.tcbs (hi_L L.tm L.k2 L.k4) (hi_L L'.tm L'.k2 L'.k4)
    (chq_L maxTime hD o ho) (chq_L maxTime hD o' ho') rfl rfl rfl hE
  refine ⟨wAagS_wfNI, lT_ref _ o ho, lT_ref _ o' ho', capsU_L (lT_k _ o).2.2.1, hI, hA, hn, _, m1, _, m2, hI', hA', fun he => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 3) he
  simp [tsF, clkSet, lT, tmF, uL, u0, updK_kheap] at this
  exact this

end

end Fl4ProofsA64.P4
