/-
P3 (AArch64, delete hooks, contract §96; A64-P3 DelBodyA slice 1): **the twin tops** of CNode Delete / Revoke at a
syscall entry, with the S4 VCPU finaliser hook discharged (`Vcpu.vcpuHookA`, through `DelS4A.ofHookA`), and the body
facts carried through the loop.

* **`JSyscallA.delHypsBaseA`**: `DelHypsA` at a syscall entry's own state (no body facts).
* **`JSyscallA.delHypsTopA`**: the same hooks at `DelWBodyA (DelWTopA ..)` / `DelWBodyA (DelWxTopA ..)` /
  `DelWBodyPA (DelWTopA ..)`.
* **`JSyscallA.cnodeDeleteAsmA`** / **`JSyscallA.cnodeRevokeAsmA`**: the twin tops from the syscall record, the
  platform premises and the run's slot / decode facts, concluding `CnodeDelBodyOutA` (the body-end facts by result).

Named premises: `DelPlatA` ([P]; `numNodes1` / `numDomains1` [S]), `ArchPlat` [P], `hCl` [P] (the clock relation at
entry), `hCs` [S]; no [W] remains (slice 2 proved the SchedContext and Thread finaliser frames,
`Stage3DelFinScA` / `Stage3DelFinThrA`); run facts: the invoked slot and extra slots (`hsl`,
`hcov`, `hext`, `hSC`) and the decode data. The entry-state facts (tree, slot set, `DelSiteA`, canonical slots, VSpace
/ VCPU words apart from the caller's state) come from the record. `PlainStore` (the Frame hook). New module.
-/
import Fl4ProofsA64.P3.VcpuDelFinHookA
import Fl4ProofsA64.P3.Stage3DelBodyLoopA
import Fl4ProofsA64.P3.Stage3DelFinReplyA
import Fl4ProofsA64.P3.Stage3DelFinChA
import Fl4ProofsA64.P3.Stage3DelFinIrqA
import Fl4ProofsA64.P3.Stage3DelFinThrA
import Fl4ProofsA64.P3.Stage3LiftIrqClearA
import Fl4ProofsA64.P3.Stage3LiftBodyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

/-- **`DelHypsA` at a syscall entry's own state** (no body facts). -/
theorem JSyscallA.delHypsBaseA [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have hY : PtHA H Z.Y := by
    intro y hy
    obtain ⟨q', z, hq', h1, h2⟩ := J.setsInH.roots y (Or.inr hy)
    obtain ⟨g1, g2, -, -⟩ := root_pageA J.sys.ent.heap hq' h1 h2 (Or.inl rfl)
    exact ⟨q', z, hq', g1, g2⟩
  exact delHypsA_topGA hPl P s (DelFootA.of_entA J.toJEntA) J.toJStage3A.offAsE
    (fun y hy j hj => ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw hY hy hj) hCs
    (Vcpu.vcpuHookA s P hCs) (DelS4A.ofHookA (Vcpu.vcpuHookA s P hCs))

/-! ## The body facts -/

/-- The record facts a deletion's hooks read of the spec state. -/
def DelPrA (m : Fl4SpecA64.McState) (n : Nat) (σ : Fl4SpecA64.State Unit) : Prop :=
  SInvXA σ m n ∧ SActA σ ∧ SchedValidA σ

theorem DelPrA.curSc {m : Fl4SpecA64.McState} {n : Nat} {σ : Fl4SpecA64.State Unit} (h : DelPrA m n σ) :
    CurScA σ := h.1.curSc

theorem DelPrA.notRunVm {m : Fl4SpecA64.McState} {n : Nat} {σ : Fl4SpecA64.State Unit} (h : DelPrA m n σ) :
    NotRunVmA σ := fun x hx hs => by
  obtain ⟨y, hy, hc⟩ := h.2.1.f2
  rw [hx] at hy
  obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hy)
  rw [hs] at hc
  rcases hc with h | h | h | h <;> cases h

theorem delW_prA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {ipa : U64}
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) :
    DelPrA m n σ ∧ DelPpTimeA Clock a σ := by
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, sv⟩, T⟩ := h
  exact ⟨⟨J.sinv, J.sact, sv⟩, T⟩

theorem delWx_prA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}
    (h : DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0 s a σ G) : DelPrA m n σ := by
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, sv⟩, -⟩ := h
  exact ⟨J.sinv, J.sact, sv⟩

/-- The endpoint finaliser's side condition, from the loop's record. -/
theorem delW_epPrA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {ipa : U64}
    {sl : Fl4SpecA64.CslotPtr} (D : DStateA st Z.th OS s σ G)
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) (hsl : AbsSlotA Z.th sl) :
    EpPrA σ (capA st s (cslotAddrA sl)) := by
  refine ⟨(delW_prA h).1.curSc, fun r b rs hc => ?_⟩
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, -⟩, -⟩ := h
  have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
  obtain ⟨p, b0, b1, b2, b3, b4, hcp, er⟩ : ∃ p b0 b1 b2 b3 b4,
      capA st s (cslotAddrA sl) = .Endpoint p b0 b1 b2 b3 b4 ∧ r = specPtr p := by
    generalize capA st s (cslotAddrA sl) = c at hc ⊢
    cases c <;> simp [absCapA] at hc
    exact ⟨_, _, _, _, _, _, rfl, hc.1.symm⟩
  subst er
  have he := J.ipcHeapCov.ep p ((J.capTy _ hxO).1 p b0 b1 b2 b3 b4 hcp)
  exact ⟨epQNe_ofRecA J.ep J.sact he, epQBlk_ofRecA J.ep he⟩

/-- The notification finaliser's side condition, from the loop's record. -/
theorem delW_ntfnPrA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {ipa : U64}
    {sl : Fl4SpecA64.CslotPtr} (D : DStateA st Z.th OS s σ G)
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) (hsl : AbsSlotA Z.th sl) :
    NtfnPrA σ (capA st s (cslotAddrA sl)) := by
  refine ⟨(delW_prA h).1.curSc, fun r b rs hc => ?_⟩
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, -⟩, -⟩ := h
  have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
  obtain ⟨p, b0, b1, b2, hcp, er⟩ : ∃ p b0 b1 b2,
      capA st s (cslotAddrA sl) = .Notification p b0 b1 b2 ∧ r = specPtr p := by
    generalize capA st s (cslotAddrA sl) = c at hc ⊢
    cases c <;> simp [absCapA] at hc
    exact ⟨_, _, _, _, rfl, hc.1.symm⟩
  subst er
  have hn := J.ipcHeapCov.ntfn p ((J.capTy _ hxO).2.1 p b0 b1 b2 hcp)
  exact ⟨ntfnQNe_ofRecA J.ntfn J.sact hn, fun y q hk hq t hm => (ntfnQueue_blockedA J.ntfn hn hk q hq).2 t hm⟩

/-- The IRQ handler hook's side condition, from the loop's record. -/
theorem delW_irqPrA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {ipa : U64}
    {sl : Fl4SpecA64.CslotPtr} (D : DStateA st Z.th OS s σ G)
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) (hsl : AbsSlotA Z.th sl) :
    IrqPrA σ (capA st s (cslotAddrA sl)) := by
  refine ⟨(delW_prA h).1.curSc, fun irq hirq => ?_⟩
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, -⟩, -⟩ := h
  have wf := D.wf (D.mem_slot hsl)
  rw [hirq] at wf
  have hi : irq.val < 5376 := by
    simpa [CapWfA, Fl4SpecA64.fl4IrqCount] using wf
  obtain ⟨ac0, hg, hac⟩ := irqSlot_ntfnOrNullA J D hi
  exact ⟨ac0, hg, hac, irqSlot_qneBA J D hi hg⟩

/-- The SchedContext finaliser's side condition, from the loop's record: the cap names no idle SC. -/
theorem delW_scPrA {s0 : S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {ipa : U64}
    {sl : Fl4SpecA64.CslotPtr} (D : DStateA st Z.th OS s σ G)
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) (hsl : AbsSlotA Z.th sl) :
    ScPrA σ (capA st s (cslotAddrA sl)) := by
  refine ⟨(delW_prA h).1.curSc, fun p b hc => ?_⟩
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, -⟩, -⟩ := h
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some (.sc b.val) := (J.capTy _ hOSx).2.2.2.1 p b hc
  have hni := J.ciSc _ hOSx p b hc
  have hp : p ∈ Z.C := by
    rw [← J.scs]
    first
      | exact ⟨_, hH⟩
      | (change H p ∈ _; rw [hH]; simp)
      | simp [Heap.scs, hH]
  exact J.sr.sch.scOff p hp hni

/-- **`DelHypsA` with the body facts** (module docstring). -/
theorem JSyscallA.delHypsTopA [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWBodyA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
      (DelWBodyA (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s) σ.curThread m)
      (DelWBodyPA (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have H0 := J.delHypsBaseA (Ag := Ag) hPl P hCs
  have step : ∀ {σ0 σ1 : Fl4SpecA64.State Unit}, DelBodyInvA σ.curThread m σ0 ∧ DelOwnA σ0 → DelStepCA σ0 σ1 →
      DelBodyInvA σ.curThread m σ1 ∧ DelOwnA σ1 := fun h k => ⟨BodyOKA.stepA h.1 k, h.2.stepA k⟩
  have sk : ∀ {σ0 σ1 : Fl4SpecA64.State Unit}, CurScA σ0 → DSkA σ0 σ1 → DelStepCA σ0 σ1 :=
    fun h k => DelStepA.ofWk h k.toDWkA (Or.inl k) k.ch
  refine
    { agree := H0.agree
      fin := finHookA_of_kinds fun k => ?_
      triv := fun s1 a1 σ1 G sl c D hW => H0.triv s1 a1 σ1 G sl c D hW.1
      pp := ?_
      post := ?_
      zomb := ?_
      swap := ?_
      empty := ?_
      wx := fun s1 a1 σ1 G hW => ⟨H0.wx s1 a1 σ1 G hW.1, hW.2⟩ }
  · have H1 := H0.fin.kind k
    cases k
    case endpoint =>
      exact H1.bodyCapA finBodySpec_epA fun _ _ _ _ _ D h hsl => delW_epPrA D h hsl
    case notification =>
      exact H1.bodyCapA finBodySpec_ntfnA fun _ _ _ _ _ D h hsl => delW_ntfnPrA D h hsl
    case reply =>
      exact H1.bodyA finBodySpec_replyA fun _ _ _ _ h =>
        ⟨(delW_prA h).1.curSc, (delW_prA h).1.1.rlsRun, (delW_prA h).1.2.1⟩
    case irqHandler =>
      exact H1.bodyCapA finBodySpec_irqA fun _ _ _ _ _ D h hsl => delW_irqPrA D h hsl
    case vcpu =>
      exact H1.bodyA finBodySpec_vcpuA fun _ _ _ _ h => (delW_prA h).1.notRunVm
    case thread =>
      exact H1.bodyA finBodySpec_threadA fun _ _ _ _ h => ⟨(delW_prA h).1.curSc, (delW_prA h).1.notRunVm⟩
    case schedContext => exact H1.bodyCapA finBodySpec_scA fun _ _ _ _ _ D h hsl => delW_scPrA D h hsl
    all_goals
      exact H1.bodyA (Pr := fun _ => True) (finBodySpec_vsA (by simp)) fun _ _ _ _ _ => trivial
  · intro s1 a1 σ1 G D hW
    refine WP.spec_mono (H0.pp s1 a1 σ1 G D hW.1) ?_
    rintro r ⟨hc, σ2, D', hr⟩
    refine ⟨hc, σ2, D', ?_⟩
    have T := (delW_prA hW.1).2
    have mono : σ1.curTime ≤ rawNextA σ1.machineState := BitVec.le_trans T.1 T.2.2.1
    rcases hr with ⟨e, hm, hW'⟩ | ⟨e, hm, hW'⟩
    · refine Or.inl ⟨e, hm, hW', ?_⟩
      rcases preemptionPoint_casesA P.numDomains1 (P.rawNow σ1) hm with ⟨-, rfl⟩ | ⟨t, F⟩
      · exact hW.2
      · have own := hW.2.2.tickA t
        exact ⟨ppBody_okA hW.2.1 t mono P.minAgree (F rfl) (delW_prA hW').2.1 own, own⟩
    · refine Or.inr ⟨e, hm, hW', ?_⟩
      rcases preemptionPoint_casesA P.numDomains1 (P.rawNow σ1) hm with ⟨c, -⟩ | ⟨t, -⟩
      · cases c
      · exact ppBody_preA hW.2.1 t mono (delW_prA hW').2.1 (hW.2.2.tickA t)
  · intro s1 a1 σ1 G cl D hW hcl hne hwf hno
    refine WP.spec_mono (H0.post s1 a1 σ1 G cl D hW.1 hcl hne hwf hno) ?_
    rintro r ⟨hc, σ2, hm, D', hW'⟩
    obtain ⟨i, rfl⟩ : ∃ i, cl = .IrqHandler i := by
      cases cl <;> simp [CleanCapA] at hcl hne
      exact ⟨_, rfl⟩
    exact ⟨hc, σ2, hm, D', hW', step hW.2 (postCapIrq_dlA _ σ1 _ hm).step⟩
  · intro s1 s2 a1 σ1 σ2 G sl p zt k hW hRz hZ hNZ D D' w HS hset hA hne hz hcap M
    refine ⟨H0.zomb s1 s2 a1 σ1 σ2 G sl p zt k hW.1 hRz hZ hNZ D D' w HS hset hA hne hz hcap M, step hW.2 ?_⟩
    refine sk (delW_prA hW.1).1.curSc (setCap_skA (absCapA (.Zombie p zt k)) sl σ1 ((), σ2) ?_)
    rw [hset]; exact rfl
  · intro s1 s2 a1 σ1 σ2 G sl p zt k hW h1 D D' w HS hm hA hz hne hcap M
    exact ⟨H0.swap s1 s2 a1 σ1 σ2 G sl p zt k hW.1 h1 D D' w HS hm hA hz hne hcap M,
      step hW.2 (sk (delW_prA hW.1).1.curSc (capSwapForDelete_skA _ _ σ1 _ hm))⟩
  · intro s1 s2 a1 σ1 σ2 G sl hW hRd D D' w HS hm hA hne h0 hcap M
    exact ⟨H0.empty s1 s2 a1 σ1 σ2 G sl hW.1 hRd D D' w HS hm hA hne h0 hcap M,
      step hW.2 (sk (delWx_prA hW.1).curSc (emptySlot_skA _ σ1 _ hm))⟩

/-- **The body invariant at the caller's restarted state** (the tops' `hXr`). -/
theorem JSyscallA.delRestartBodyA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (x : Fl4SpecA64.Tcb) (hkx : σ.kheap σ.curThread = some (.tcb x)) :
    DelBodyInvA σ.curThread m (stUpdA σ σ.curThread x .restart) ∧ DelOwnA (stUpdA σ σ.curThread x .restart) := by
  have B := (BodyOKA.ofRestart J hkx rfl).1
  have BB : DelBudA (stUpdA σ σ.curThread x .restart) := by
    obtain ⟨z, hz, hzs, -⟩ := J.curInv.tcb
    obtain ⟨w, j, hw, -⟩ := J.sr.inv.back _ z _ hz hzs
    have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hz] at hw; cases hw
    have eK : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = σ.kheap σ.curSc := by
      change Function.update σ.kheap σ.curThread _ σ.curSc = _
      rw [Function.update_of_ne ne]
    intro _ _ _ _
    refine ⟨fun y k hy => J.offReady y k ?_, fun hpos y k hy ha => J.offOK hpos y k ?_ ha⟩
    · change (stUpdA σ σ.curThread x .restart).kheap σ.curSc = _ at hy
      rw [eK] at hy; exact hy
    · change (stUpdA σ σ.curThread x .restart).kheap σ.curSc = _ at hy
      rw [eK] at hy; exact hy
  have PS : DelPreSchedA σ.curThread (stUpdA σ σ.curThread x .restart) := by
    refine ⟨fun d p => J.toJStage3A.sinv.ctQ J.act d p, fun x' hx' => ?_, J.curInv.notRel, fun _ x' hx' => ?_⟩
    swap
    · change Function.update σ.kheap σ.curThread _ σ.curThread = _ at hx'
      rw [Function.update_self] at hx'
      obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hx')
      rfl
    obtain ⟨t, hkt, hsc, -⟩ := J.curInv.tcb
    change Function.update σ.kheap σ.curThread _ σ.curThread = _ at hx'
    rw [Function.update_self] at hx'
    obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hx')
    rw [hkx] at hkt
    obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hkt)
    exact Or.inr hsc
  refine ⟨⟨B, rfl, fun u h => ?_, BB, PS⟩, fun y k hk _ _ o ho => ?_, ?_⟩
  · have h' : σ.schedulerAction = .switchThread u := h
    exact J.noSwitch u h'
  · obtain ⟨z, hz, hzs, -⟩ := J.curInv.tcb
    obtain ⟨w, j, hw, hwt⟩ := J.sr.inv.back _ z _ hz hzs
    have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hz] at hw; cases hw
    change Function.update σ.kheap σ.curThread _ σ.curSc = _ at hk
    rw [Function.update_of_ne ne, hw] at hk
    obtain ⟨rfl, -⟩ := Fl4SpecA64.KernelObject.schedContext.inj (Option.some.inj hk)
    rw [hwt] at ho
    rw [← Option.some.inj ho]
    exact J.curInv.notRel
  · intro y n o x2 hy ho hx
    obtain ⟨z, hz, hzs, -⟩ := J.curInv.tcb
    obtain ⟨w, j, hw, hwt⟩ := J.sr.inv.back _ z _ hz hzs
    have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hz] at hw; cases hw
    change Function.update σ.kheap σ.curThread _ σ.curSc = _ at hy
    rw [Function.update_of_ne ne, hw] at hy
    obtain ⟨rfl, -⟩ := Fl4SpecA64.KernelObject.schedContext.inj (Option.some.inj hy)
    rw [hwt] at ho
    have eo : σ.curThread = o := Option.some.inj ho
    rw [← eo] at hx
    change Function.update σ.kheap σ.curThread _ σ.curThread = _ at hx
    rw [Function.update_self] at hx
    obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj hx)
    exact Or.inl ⟨eo.symm, rfl⟩

/-- **From the deletion's post at the body invariants and `SysL` / `SymL` at the final state, the outcome**. -/
theorem cnodeDelBodyOut_ofA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {ipa : U64} {s0 : S}
    {msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation} {r : core.result.Result Unit error.Exc} {s3 : S}
    {a3 : A} (B : BodyOKA σ m)
    (h : InvPostDA st AR Z OS σ msp s a
      (DelWBodyA (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) σ.curThread m)
      (DelWBodyPA (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) σ.curThread m)
      (r, s3, a3))
    (sysl : SysL st H Z.Cs OS ia ie s3) (symL : SymL st H Z.Cs s3) :
    CnodeDelBodyOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar Clock ipa s a σ msp (r, s3, a3) := by
  rcases h with ⟨e, hr, hs, ha, e', hrun, herr⟩ | ⟨inv, hinv, σ1, hset, σ', G', hres, -, hW⟩
  · exact Or.inl ⟨e, e', hr, hs, ha, hrun, herr, B, rfl⟩
  · have hW' : DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s3 a3 σ' G' ∧
        DelBodyEndA σ σ' m r := by
      rcases hres with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨hW.1, hW.2.1.1, hW.2.1.2.1⟩
      · exact ⟨hW.1, hW.2.1, hW.2.2⟩
    obtain ⟨⟨⟨-, X, sv⟩, tm⟩, hend⟩ := hW'
    obtain ⟨Q, R, hw, Ac', Bf', stack', J'⟩ := X.toStage3A sysl symL sv
    exact Or.inr ⟨inv, σ1, σ', G', hinv, hset, hres, Q, R, hw, Ac', Bf', stack', J', hend, tm.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **CNode Delete at a syscall entry**, from the platform premises. -/
theorem JSyscallA.cnodeDeleteAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelBodyOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar Clock hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hl' : lbl = fl4_abi.label.CNodeDelete := by rw [u64_eq_iffA]; simp [hl]
  have sy := J.cnodeRvDelSysA P.total hPl hsl hcov hext hcap (Or.inr hl') hdec
  have post := post_of_okA (cnode_delete_refinesWA ar J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc J.delTreeA J.j5.2.1 J.j5.2.2 J.delSiteA J.delCanA
    (J.delHypsTopA hPl P hCs)
    (fun x hkx _ => ⟨J.delRestartWA hPl hsl hcov hext hCl hCnt x hkx, J.delRestartBodyA x hkx⟩)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv excaps) hdec
  exact cnodeDelBodyOut_ofA J.bodyOKA post sy.1 sy.2

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke at a syscall entry**, from the platform premises. -/
theorem JSyscallA.cnodeRevokeAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelBodyOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar Clock hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hl' : lbl = fl4_abi.label.CNodeRevoke := by rw [u64_eq_iffA]; simp [hl]
  have sy := J.cnodeRvDelSysA P.total hPl hsl hcov hext hcap (Or.inl hl') hdec
  have post := post_of_okA (cnode_revoke_refinesWA ar J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc J.delTreeA J.j5.2.1 J.j5.2.2 J.delSiteA J.delCanA
    (J.delHypsTopA hPl P hCs)
    (fun _ _ _ _ _ hW => hW.1.1.2.1.2.1)
    (fun x hkx _ => ⟨J.delRestartWA hPl hsl hcov hext hCl hCnt x hkx, J.delRestartBodyA x hkx⟩)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv excaps) hdec
  exact cnodeDelBodyOut_ofA J.bodyOKA post sy.1 sy.2

end

end

end Fl4ProofsA64.P3
