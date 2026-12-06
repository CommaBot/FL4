/-
P3 (AArch64, delete hooks, contract §78): **the Thread finaliser hook** `finHookThreadA : FinHookKA .thread` at
`W ∧ DelPpTimeA ∧ SchedValidA`. A non-final cap is a no-op. A final one runs `thrFront_recA` (stall, `vcpu.detach`,
`unbind_notification`), `thrMid_recA` (timer, SC, `suspend`), `debugRm_recA`, then `fpu_release` (`fpu_recA`). The spec
side moves the VCPU dissociation to `prepareThreadDelete` (`hComm`).

Premises.
* [P] `hA`, `hCs`, `hmb`, `hmax`, `htu`, `Da`, `hP`, `hAK`, `hVR`; [S] `h1`.
* Temporary, from other lines (stated, not proved here):
  - `hDetS`: S4's updated frozen `vcpu_detach_stage3TA` at this J7, with `VcpuStateSnapA` / `UserFrSpecA` (record
    edit #6) and `hFrOff`, and no `[J7FrA]` binder;
  - `hComm`, `hKeepB`: S4's `fl4Dissociate_comm_tcbFinA` and `fl4VcpuEndRun_keeps_bindA`;
The record edit #6 facts the detach takes are `W`'s `Std6A` (`DelXA6`), carried to the post-state.
New module.
-/
import Fl4ProofsA64.P3.DelThrFrontA
import Fl4ProofsA64.P3.DelThrSusA
import Fl4ProofsA64.P3.DelThrFpuA
import Fl4ProofsA64.P3.DelScHookA
import Fl4ProofsA64.P3.DelClockA
import Fl4ProofsA64.P3.DelRdThA
import Fl4ProofsA64.P3.DelThrTimeA
import Fl4ProofsA64.P3.Stage3DelSvThrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

private theorem thrBindAssocA {α β γ : Type} (r : Result α) (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind r f) g = Std.bind r (fun x => Std.bind (f x) g) := by
  cases r with
  | ret x => simp only [bind_ok]
  | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
  | div => simp only [bind_div]

private theorem archGet_memA {α : Type} {f : ArchTcb → α} {t : ObjRef} {σ : State Unit} {r : α × State Unit}
    (h : r ∈ (archThreadGet (Z := Unit) f t σ).1) :
    ∃ x, σ.kheap t = some (.tcb x) ∧ r = (f x.tcbArch, σ) := by
  obtain ⟨y, hy, hr⟩ := h
  have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy
  cases hk : σ.kheap t with
  | none =>
    have e : getTcb (Z := Unit) t σ = none := by simp [getTcb, readObject, hk]
    rw [e] at hy'; exact absurd hy' (Set.notMem_empty _)
  | some o =>
    cases o with
    | tcb x =>
      have e : getTcb (Z := Unit) t σ = some x := by simp [getTcb, readObject, hk]
      rw [e] at hy'
      have : y = (x, σ) := hy'
      subst this
      exact ⟨x, rfl, hr⟩
    | _ =>
      have e : getTcb (Z := Unit) t σ = none := by simp [getTcb, readObject, hk]
      rw [e] at hy'; exact absurd hy' (Set.notMem_empty _)

private theorem archGet_ofA {α : Type} (f : ArchTcb → α) {t : ObjRef} {σ : State Unit} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) : (f x.tcbArch, σ) ∈ (archThreadGet (Z := Unit) f t σ).1 :=
  ⟨(x, σ), by rw [Notif.getTcb_eq hk]; exact rfl, rfl⟩

private theorem whenT_memA {f : SMonad Unit Unit} {τ τ' : State Unit} (h : ((), τ') ∈ (f τ).1) :
    ((), τ') ∈ (NonDet.when (true = true) f τ).1 := by
  unfold NonDet.when; rw [if_pos rfl]; exact h

/-- `fl4CancelRun t` keeps `t`'s arch TCB. -/
private theorem cancelRun_archA {t : ObjRef} {σ σ' : State Unit} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (h : ((), σ') ∈ (fl4CancelRun (Z := Unit) t σ).1) :
    ∃ x', σ'.kheap t = some (.tcb x') ∧ x'.tcbArch = x.tcbArch := by
  cases hr : x.tcbExt.tcbRunVcpu with
  | none =>
    rw [fl4CancelRun_quietA hk hr] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (show ((), σ') = ((), σ) from h)
    exact ⟨x, hk, rfl⟩
  | some vc =>
    unfold fl4CancelRun getRunVcpu at h
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), hr] at h
    obtain ⟨⟨_, σ1⟩, h1, h2⟩ := mem_bindA.1 h
    unfold fl4VcpuExtUpdate at h1
    obtain ⟨⟨v, σg⟩, hg, h3⟩ := mem_bindA.1 h1
    have hg' : (v, σg) ∈ (NonDet.assertOpt (vcpusOf (Z := Unit) σ vc) σ).1 := by
      unfold getVcpu NonDet.getsMap at hg
      rwa [Fl4ProofsA64.P3.Notif.nd_bind_one' (show NonDet.gets (vcpusOf (Z := Unit)) σ =
        ({(vcpusOf σ, σ)}, False) from rfl)] at hg
    cases hv : vcpusOf (Z := Unit) σ vc with
    | none => rw [hv] at hg'; exact absurd hg' (Set.notMem_empty _)
    | some y =>
      rw [hv] at hg'
      obtain ⟨-, e⟩ := Prod.mk.inj (show (v, σg) = (y, σ) from hg')
      rw [e] at h3
      have hne : t ≠ vc := fun e' => by
        subst e'
        simp [vcpusOf, optMap, aobjsOf, aobjOf, hk] at hv
      obtain ⟨_, -, e1⟩ := setObject_mem h3
      have hk1 : σ1.kheap t = some (.tcb x) := by
        rw [show σ1 = _ from e1]; exact (Function.update_of_ne hne _ _).trans hk
      obtain ⟨x1, hx1, e2⟩ := threadSet_memA _ _ h2
      rw [hk1] at hx1
      cases hx1
      rw [show σ' = _ from e2]
      exact ⟨_, Function.update_self _ _ _, rfl⟩

/-- `fl4VcpuDetach` keeps the time fields. -/
private theorem detach_tmA (t : ObjRef) : NdTmA (fl4VcpuDetach t) := by
  unfold fl4VcpuDetach fl4VcpuUnbind
  refine NdTmA.bind (fl4CancelRun_tmA t) fun _ => NdTmA.bind (by unfold archThreadGet; tm) fun o => ?_
  cases o with
  | none => exact NdTmA.pure _
  | some v =>
    refine NdTmA.bind (fl4VcpuEndRun_tmA v) fun _ => NdTmA.bind (by unfold getVcpu; tm) fun x => ?_
    cases x.vcpuTcb with
    | none => exact NdTmA.pure _
    | some u => unfold dissociateVcpuTcb; tm

/-- **The spec side of the final Thread finaliser** (module docstring). -/
private theorem thrSpecA {t : ObjRef} {σ σ1 σ2 σ5 σ6 σ7 : State Unit}
    (hDet : ((), σ1) ∈ (fl4VcpuDetach t σ).1)
    (hU : unbindNotification (Z := Unit) t σ1 = ({((), σ2)}, False))
    (hSc : ((), σ5) ∈ (unbindFromSc (Z := Unit) t σ2).1)
    (hSus : ((), σ6) ∈ (Fl4SpecA64.suspend (Z := Unit) t σ5).1)
    (hFpu : ((), σ7) ∈ (fpuRelease (Z := Unit) t σ6).1)
    (hv6 : ∀ σc xc, ((), σc) ∈ (fl4CancelRun (Z := Unit) t σ).1 → σc.kheap t = some (.tcb xc) →
      xc.tcbArch.tcbVcpu = none → ∃ y, σ6.kheap t = some (.tcb y) ∧ y.tcbArch.tcbVcpu = none)
    (hLink : ∀ v σc σe xc, ((), σc) ∈ (fl4CancelRun (Z := Unit) t σ).1 → σc.kheap t = some (.tcb xc) →
      xc.tcbArch.tcbVcpu = some v → ((), σe) ∈ (fl4VcpuEndRun (Z := Unit) v σc).1 →
      (∃ xt, σe.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) ∧
        ∃ xv, σe.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t)
    (hComm : ∀ (τ τ1 τ2 : State Unit) (t v : ObjRef),
      (∃ xt, τ.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) →
      (∃ xv, τ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) →
      ((), τ1) ∈ (dissociateVcpuTcb (Z := Unit) v t τ).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t) : SMonad Unit Unit) τ1).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t; dissociateVcpuTcb v t) :
        SMonad Unit Unit) τ).1) :
    ((Fl4SpecA64.Cap.zombie t none fl4TcbSlotCount, Fl4SpecA64.Cap.nullCap), σ7) ∈
      (fl4FinaliseCap (Z := Unit) (.threadCap t) true σ).1 := by
  have fin : ∀ (τ τu τs τm τp : State Unit), ((), τu) ∈ (unbindNotification (Z := Unit) t τ).1 →
      ((), τs) ∈ (unbindFromSc (Z := Unit) t τu).1 → ((), τm) ∈ (Fl4SpecA64.suspend (Z := Unit) t τs).1 →
      ((), τp) ∈ (prepareThreadDelete (Z := Unit) t τm).1 →
      ((Fl4SpecA64.Cap.zombie t none fl4TcbSlotCount, Fl4SpecA64.Cap.nullCap), τp) ∈
        (finaliseCap (Z := Unit) (.threadCap t) true τ).1 := fun τ τu τs τm τp h1 h2 h3 h4 => by
    simp only [finaliseCap]
    exact mem_bindA.2 ⟨((), τu), whenT_memA h1, mem_bindA.2 ⟨((), τs), whenT_memA h2,
      mem_bindA.2 ⟨((), τm), whenT_memA h3, mem_bindA.2 ⟨((), τp), whenT_memA h4, rfl⟩⟩⟩⟩
  have hU' : ((), σ2) ∈ (unbindNotification (Z := Unit) t σ1).1 := by rw [hU]; exact rfl
  unfold fl4VcpuDetach at hDet
  obtain ⟨⟨_, σc⟩, hc, hDet⟩ := mem_bindA.1 hDet
  obtain ⟨⟨vo, σc'⟩, hg, hD2⟩ := mem_bindA.1 hDet
  obtain ⟨xc, hkc, e⟩ := archGet_memA hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  dsimp only at hD2
  simp only [fl4FinaliseCap]
  cases hv : xc.tcbArch.tcbVcpu with
  | none =>
    rw [hv] at hD2
    have e1 : σ1 = σc' := (Prod.mk.inj (show ((), σ1) = ((), σc') from hD2)).2
    subst e1
    obtain ⟨y, hy, hyv⟩ := hv6 _ xc hc hkc hv
    have hp : ((), σ7) ∈ (prepareThreadDelete (Z := Unit) t σ6).1 := by
      unfold prepareThreadDelete
      refine mem_bindA.2 ⟨_, archGet_ofA _ hy, ?_⟩
      dsimp only
      rw [hyv]
      dsimp only
      first
        | exact hFpu
        | exact mem_bindA.2 ⟨((), σ6), rfl, hFpu⟩
    refine mem_bindA.2 ⟨((), σ1), whenT_memA ?_, fin _ _ _ _ _ hU' hSc hSus hp⟩
    refine mem_bindA.2 ⟨((), σ1), hc, mem_bindA.2 ⟨_, archGet_ofA _ hkc, ?_⟩⟩
    simp only [hv]
    exact rfl
  | some v =>
    rw [hv] at hD2
    unfold fl4VcpuUnbind at hD2
    obtain ⟨⟨_, σe⟩, he, hD2⟩ := mem_bindA.1 hD2
    obtain ⟨htv, xv, hkv, hvt⟩ := hLink v _ _ xc hc hkc hv he
    have gv : getVcpu (Z := Unit) v σe = ({(xv, σe)}, False) := by
      have h0 : vcpusOf σe v = some xv := by simp only [vcpusOf, optMap, aobjsOf, hkv]; rfl
      unfold getVcpu NonDet.getsMap
      show NonDet.bind (NonDet.gets vcpusOf) (fun m => NonDet.assertOpt (m v)) σe = _
      rw [Fl4ProofsA64.P3.Notif.nd_bind_one' (show NonDet.gets (vcpusOf (Z := Unit)) σe = ({(vcpusOf σe, σe)}, False) from rfl),
        h0]
      rfl
    obtain ⟨⟨xv', σg⟩, hg', hD3⟩ := mem_bindA.1 hD2
    rw [gv] at hg'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (show (xv', σg) = (xv, σe) from hg')
    rw [e1, e2] at hD3
    simp only [hvt] at hD3
    have h2 : ((), σ6) ∈ (((do unbindNotification t; unbindFromSc t; suspend t) : SMonad Unit Unit) σ1).1 :=
      mem_bindA.2 ⟨((), σ2), hU', mem_bindA.2 ⟨((), σ5), hSc, hSus⟩⟩
    have c := hComm _ _ _ t v htv ⟨xv, hkv, hvt⟩ hD3 h2
    obtain ⟨⟨_, σu⟩, c1, c⟩ := mem_bindA.1 c
    obtain ⟨⟨_, σs⟩, c2, c⟩ := mem_bindA.1 c
    obtain ⟨⟨_, σm⟩, c3, c4⟩ := mem_bindA.1 c
    have hp : ((), σ7) ∈ (prepareThreadDelete (Z := Unit) t σm).1 := by
      have c4' := c4
      unfold dissociateVcpuTcb at c4'
      obtain ⟨⟨o, τ⟩, g1, c5⟩ := mem_bindA.1 c4'
      obtain ⟨xm, hkm, e⟩ := archGet_memA g1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨⟨w, τ'⟩, -, c6⟩ := mem_bindA.1 c5
      obtain ⟨⟨_, τ''⟩, hset, -⟩ := mem_bindA.1 c6
      have hm : xm.tcbArch.tcbVcpu = some v := hset.1.1
      unfold prepareThreadDelete
      refine mem_bindA.2 ⟨_, archGet_ofA _ hkm, ?_⟩
      simp only [hm]
      exact mem_bindA.2 ⟨((), σ6), c4, hFpu⟩
    refine mem_bindA.2 ⟨((), σe), whenT_memA ?_, fin _ _ _ _ _ c1 c2 c3 hp⟩
    refine mem_bindA.2 ⟨((), _), hc, mem_bindA.2 ⟨_, archGet_ofA _ hkc, ?_⟩⟩
    simp only [hv]
    exact he

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

variable {Ag : Set U64}

set_option maxHeartbeats 3200000 in
/-- **The Thread finaliser hook** (module docstring). -/
theorem finHookThreadA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (Da : DelArchA st ar AR Clock)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hDetS : ∀ {Z' : XSetsA} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
      {s : S} {a : A} {σ : State Unit} {m : McState}
      (_ : JStage3TA st AR Z' H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
      (_ : SchedValidA σ) (_ : VcpuStateSnapA Z'.V (L.mem s) σ) (_ : VcSym1A st Z'.T s) (_ : VcSym2A st Z'.V s)
      (_ : ∀ v ∈ Z'.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v)
      (_ : ∀ u ∈ Z'.T, L.mem s (runVcpuA u) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA u)) 24#u64) = u)
      (_ : ∀ b, VcW Z'.V b → ¬ InOS OS b) (_ : FrOff st Z'.Cs OS (L.ksb s) s) (_ : UserFrSpecA st H OS s σ) (_ : FrThA st Z'.th OS s) (_ : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
      (_ : Clock a σ.machineState)
      (_ : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
      (_ : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
      (_ : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
      (_ : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
        ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
      (_ : VcpuPlatAgreeA ar) (_ : VcpuArchKeepsA ar AR) (_ : VcpuVmRootA st ar AR)
      (_ : ∀ c ∈ Z'.Cs, c.val < fl4A64Platform.numNodes) (_ : fl4A64Platform.numNodes = 1)
      {t : U64} (_ : t ∈ Z'.T),
      vcpu.detach st ar s a t ⦃ res =>
        ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ' : State Unit),
          ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
          JStage3TA st AR { Z' with Q := Q', R := R', hw := hw' } H OS U Ac Pp Tb Lv ia ie
            N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) res.1 res.2 σ' m ∧
          SchedValidA σ' ∧
          VcpuStateSnapA Z'.V (L.mem res.1) σ' ∧
          VcSym1A st Z'.T res.1 ∧ VcSym2A st Z'.V res.1 ∧
          (∀ v ∈ Z'.V, L.mem res.1 v ≠ 0#u64 → L.mem res.1 (wa (L.mem res.1 v) 3664#u64) = v) ∧
          (∀ u ∈ Z'.T, L.mem res.1 (runVcpuA u) ≠ 0#u64 →
            L.mem res.1 (wa (L.mem res.1 (runVcpuA u)) 24#u64) = u) ∧
          UserFrSpecA st H OS res.1 σ' ∧
          Clock res.2 σ'.machineState ∧
          σ'.machineState.timeState = σ.machineState.timeState ∧
          σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
          L.mem res.1 (wa t 3664#u64) = 0#u64 ∧
          L.mem res.1 (runVcpuA t) = 0#u64 ∧
          (L.mem s (wa t 3664#u64) ≠ 0#u64 →
            L.mem res.1 (L.mem s (wa t 3664#u64)) = 0#u64 ∧
            L.mem res.1 (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64) ∧
          L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧ OSKeep st OS s res.1 ∧
          (∀ y ∈ OS, capA st res.1 y = capA st s y) ∧
          L.mem res.1 (boundA t) = L.mem s (boundA t) ∧
          L.mem res.1 (scA t) = L.mem s (scA t) ∧
          L.mem res.1 (stA t) = L.mem s (stA t) ∧
          (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
            ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
              x'.tcbArch.tcbVcpu = none ∧ x'.tcbExt.tcbRunVcpu = none ∧
              x'.tcbBoundNotification = x.tcbBoundNotification ∧
              x'.tcbSchedContext = x.tcbSchedContext ∧
              x'.tcbState = x.tcbState) ∧
          FrKeepA st OS s σ res.1 σ' ⦄)
    (hComm : ∀ (τ τ1 τ2 : State Unit) (t v : ObjRef),
      (∃ xt, τ.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) →
      (∃ xv, τ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) →
      ((), τ1) ∈ (dissociateVcpuTcb (Z := Unit) v t τ).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t) : SMonad Unit Unit) τ1).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t; dissociateVcpuTcb v t) :
        SMonad Unit Unit) τ).1)
    (hKeepB : ∀ (σ σc σe : State Unit) (t v : ObjRef) (xc : Fl4SpecA64.Tcb),
      (∃ xv, σ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) →
      ((), σc) ∈ (fl4CancelRun (Z := Unit) t σ).1 → σc.kheap t = some (.tcb xc) → xc.tcbArch.tcbVcpu = some v →
      ((), σe) ∈ (fl4VcpuEndRun (Z := Unit) v σc).1 →
      (∃ xt, σe.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) ∧
        (∃ xv, σe.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t)) :
    FinHookKA st .thread ar Z.th OS fl4FinaliseCap
      (fun s a σ G => (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ) ∧ SchedValidA σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ)
      (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  obtain ⟨t, rfl⟩ : ∃ t, c = .Thread t := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl⟩
  have eac : ac = .threadCap (specPtr t) := (show absCapA (.Thread t) = ac from hac).symm
  obtain ⟨⟨hW0, hTime⟩, hSVσ⟩ := hW
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩ := hW0
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have unread : ¬ S1aR2Reads (capability.Cap.Thread t) := fun h => h
  rw [fin_cap_eq_obj (by simp)]
  cases f
  · have e : objects.finalise_cap_object st ar s a (.Thread t) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    have hnoop : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
        (fl4FinaliseCap (Z := Unit) ac false σ).1 := by
      have skip : ∀ f : SMonad Unit Unit, ((), σ) ∈ (NonDet.when (false = true) f σ).1 := fun f => by
        unfold NonDet.when
        rw [if_neg (by simp)]
        exact rfl
      rw [eac]
      simp only [fl4FinaliseCap, finaliseCap]
      exact mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _,
        mem_bindA.2 ⟨((), σ), skip _, mem_bindA.2 ⟨((), σ), skip _, rfl⟩⟩⟩⟩⟩
    rw [e, WP.spec_ok]
    refine ⟨rfl, trivial, trivial, σ, G, ⟨false, hf trivial, hnoop⟩, D, hc, fun y _ _ => Or.inl rfl, ?_, ?_,
      fun _ _ _ h => by cases h⟩
    · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ => ⟨⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, 
        J.mapJ7A fun _ _ => trivial, X⟩, hPA, hZT, hBH, hCT, hFx⟩, hTime⟩⟩
    · exact fun _ => ⟨⟨delRdA_other (fun r g h => by rw [hc] at h; cases h) (fun r g h => by rw [hc] at h; cases h)
        (fun v h => by rw [hc] at h; cases h), rdThA_of_nonfinalA D.toFinStA hsl fun t' e h => by
          rw [hc] at e; cases e
          have e' : absCapA (.Thread t) = ac := hac
          rw [e'] at h
          exact absurd ((hf trivial).2 h) (by simp)⟩, m, J.j7.pinUnreadA (by rw [hc]; exact unread)⟩
  · -- final
    have hf := hf trivial
    -- the thread is a TCB of the record, and not an idle thread
    have hslot : IsSlotA Z.th (cslotAddrA sl) := by
      by_contra h
      have := D.nul _ hOSx h
      rw [hc] at this
      cases this
    have ht : t ∈ Z.T := by
      have h0 := D.cv _ hOSx
      rw [hc] at h0
      exact (J.j.1.thT t).1 h0
    have hcap : specCapAtA σ sl = some (.threadCap (specPtr t)) := by
      rw [← eac]; exact (getCap_outA (c := ac) (σ' := σ) (by rw [hg]; exact rfl)).2
    have hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc' e =>
      (J.sidle.f6 sl).1 c hc' (e ▸ hcap)
    have hCl := hTime.2.1
    have hSym1 := X.vcSym1
    have hDetN := hDetS J hSVσ X.vcSnap X.vcSym1 X.vcSym2 X.vcBack X.runBack X.vcOS X.frOff X.userFr X.frTh X.bfSpec hCl
      (fun s' a' ms u h => Da.clockVm s' a' ms u h) Da.clockVcpuFlush Da.clockVcpuFlushState Da.clockFr hP hAK hVR
      hCs h1 ht
    have hDet : vcpu.detach st ar s a t ⦃ res =>
      ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ' : State Unit),
        ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
        JStage3TA st AR { ({ Z with G := G, Q := Q, R := R, hw := hw } : XSetsA) with Q := Q', R := R', hw := hw' }
          H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcSym1A st Z.T res.1 ∧ VcSym2A st Z.V res.1 ∧
        Clock res.2 σ'.machineState ∧
        L.mem res.1 (wa t 3664#u64) = 0#u64 ∧
        L.mem res.1 (runVcpuA t) = 0#u64 ∧
        (L.mem s (wa t 3664#u64) ≠ 0#u64 →
          L.mem res.1 (L.mem s (wa t 3664#u64)) = 0#u64 ∧
          L.mem res.1 (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        (∀ y ∈ OS, capA st res.1 y = capA st s y) ∧
        L.mem res.1 (boundA t) = L.mem s (boundA t) ∧
        L.mem res.1 (scA t) = L.mem s (scA t) ∧
        L.mem res.1 (stA t) = L.mem s (stA t) ∧
        (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
          ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = none ∧ x'.tcbExt.tcbRunVcpu = none ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            x'.tcbState = x.tcbState) ∧
        Std6GA st Ag { Z with G := G, Q := Q, R := R, hw := hw } H OS Bf res.1 σ' ⦄ := WP.spec_mono hDetN (by
      rintro res ⟨Q', R', hw', σ', m1, J1, sv, snap, v1, v2, vb, rb, uf, cl, -, -, c1, c2, c3, kb, cp, k, caps, bd, sc, sta, sp, fk⟩
      exact ⟨Q', R', hw', σ', m1, J1, sv, v1, v2, cl, c1, c2, c3, kb, cp, caps, bd, sc, sta, sp,
        { utWin := X.utWin.keepA fun u hu => k.capA hu
          devWin := X.devWin.keepA fun u hu => k.capA hu
          vcBack := vb, runBack := rb, vcSnap := snap, vcOS := X.vcOS, userFr := uf, bfSpec := X.bfSpec,
          frTh := X.frTh.keepA (fun u hu => k.capA hu) fun _ _ e => e
          vcSym1 := v1, vcSym2 := v2, heapWin := X.heapWin, coresAll := X.coresAll
          zwf := fun y hy p zt c e => X.zwf y hy p zt c ((k.capA (D.sub y hy)).symm.trans e)
          frOff := FrOff.ks kb (CapInv.keepO X.frOff k)
          frAg := FrAgA.keepP X.frAg fk }⟩)
    have hOskD : vcpu.detach st ar s a t ⦃ r => OSKeep st OS s r.1 ⦄ := WP.spec_mono hDetN (by
      rintro res ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩
      exact k)
    have prog : objects.finalise_cap_object st ar s a (.Thread t) true =
        Std.bind (do
          let (s1, a1) ← smp.remote_tcb_stall st ar s a t
          let (s2, a2) ← vcpu.detach st ar s1 a1 t
          let s3 ← notification.unbind_notification st s2 t
          ok (s3, a2)) (fun p =>
        Std.bind (do
          let s4 ← timer.remove st p.1 t
          let r ← (do
            let i ← obj.Tcb.sc st t s4
            let b ← obj.Sc.is_null i
            if b then ok (s4, p.2) else do
              let s6 ← schedcontext.unbind_tcb st s4 i
              let i1 ← obj.Sc.yield_from st i s6
              let b1 ← obj.Tcb.is_null i1
              if b1 then ok (s6, p.2) else schedcontext.complete_yield_to st ar s6 p.2 i1)
          sched.suspend st ar r.1 r.2 t) (fun q =>
        Std.bind (objects.debug_remove st q.1 t) (fun s7 =>
        Std.bind (ar.fpu_release q.2 t) (fun a5 =>
          ok ((capability.Cap.Zombie t capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS, capability.Cap.Null), s7, a5))))) := by
      have bc : ∀ {α β : Type} (x : Result α) (f g : α → Result β), (∀ y, f y = g y) →
          Std.bind x f = Std.bind x g := fun x f g h => by rw [funext h]
      unfold objects.finalise_cap_object
      simp only [↓reduceIte, Bind.bind]
      repeat' first
        | rfl
        | refine bc _ _ _ (fun ⟨_, _⟩ => ?_)
        | refine bc _ _ _ (fun _ => ?_)
        | simp only [thrBindAssocA, bind_ok, tcb_slot0A, WP.uncurry'_pair, uncurry_apply_pair]
    rw [prog]
    have hFront := Vcpu.thrFront_recA J hCs h1 ht hDet
    refine WP.spec_bind (WP.spec_and hFront (show (do
        let (s1, a1) ← smp.remote_tcb_stall st ar s a t
        let (s2, a2) ← vcpu.detach st ar s1 a1 t
        let s3 ← notification.unbind_notification st s2 t
        ok (s3, a2)) ⦃ p => OSKeep st OS s p.1 ⦄ by
      rw [J.stall_singleA hCs h1 ht, bind_ok]
      refine WP.spec_bind (WP.spec_and hDet hOskD) ?_
      rintro ⟨s2, a2⟩ ⟨⟨Q', R', hw', σ1, -, J1, -⟩, k1⟩
      refine WP.spec_bind (J1.thrUnbind_recA (t := t) ht) ?_
      rintro s3 ⟨σ2, -, -, -, -, k2, -⟩
      rw [WP.spec_ok]
      exact OSKeep.transA k1 k2)) ?_
    rintro ⟨s3, a2⟩ ⟨⟨Q2, R2, hw2, σ1, σ2, m1, sp2, J2, -, cl2, ems, kb2, cpu2, caps2, v0, rv0, -, -, k62⟩, osk2⟩
    dsimp only at m1 sp2 J2 cl2 ems kb2 cpu2 caps2 v0 rv0 osk2 ⊢
    have hti : specPtr t ≠ σ2.idleThread := fun e => by
      refine hidles m.curCore J.sinv.mc.curCore_lt ?_
      rw [e, J2.sr.sch.idle, J2.sr.sch.core, J2.sr.sch.idleOf _ J2.sr.sch.cpuCs]
      rfl
    have hQ7 : ∀ Q' Rl', J7LA st (J7R2A st ar ipa) { ({ ({ Z with G := G, Q := Q, R := R, hw := hw } : XSetsA)
        with Q := Q2, R := R2, hw := hw2 } : XSetsA) with Q := Q', R := Rl' } =
        J7LA st (J7R2A st ar ipa) { ({ Z with G := G, Q := Q, R := R, hw := hw } : XSetsA)
          with Q := Q2, R := R2, hw := hw2 } := fun _ _ => rfl
    refine WP.spec_bind (J2.thrMid_recA hQ7 hA hCs h1 hmb hmax htu ht hti hidles rv0) ?_
    rintro ⟨s6, a4⟩ ⟨ea, σ5, σ6, Q6, R6, Ac6, stack6, m5, F5, sp6, J6, osk6, kb6, cpu6, -, hy6, vk6, k66⟩
    dsimp only at ea J6 osk6 kb6 cpu6 vk6 ⊢
    subst a4
    refine WP.spec_bind (J6.debugRm_recA ht) ?_
    rintro s7 ⟨J7', w7, osk7, tk7⟩
    refine WP.spec_bind (WP.spec_and (Da.fpuRelease a2 _ t J7'.j.1.ar) (Da.clockFpu a2 _ t cl2)) ?_
    rintro a5 ⟨har5, hcl5⟩
    rw [WP.spec_ok]
    have z6 : L.mem s6 (wa t 3664#u64) = 0#u64 := (vk6 t ht).trans v0
    have z7 : L.mem s7 (wa t 3664#u64) = 0#u64 :=
      (tk7 t ht 3664#u64 (by simp) (by simp) (Or.inr (by simp))).trans z6
    -- no run link after the SC step, so `fl4CancelRun` there is a no-op
    obtain ⟨x2, hx2, -, hr2⟩ := J2.j.2.1.tcb t ht
    obtain ⟨x5, hx5, k5⟩ := F5.1.tcb hx2
    have r5 : x5.tcbExt.tcbRunVcpu = none := by
      rw [k5.2.2, hr2, rv0]; simp [optRefA]
    have hsus : ((), σ6) ∈ (Fl4SpecA64.suspend (Z := Unit) (specPtr t) σ5).1 := by
      have h0 : ((), σ6) ∈ ((fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ5).1 := by
        rw [sp6]; exact rfl
      rwa [Fl4ProofsA64.P3.Notif.nd_bind_one (fl4CancelRun_quietA hx5 r5)] at h0
    obtain ⟨y6, hk6, -⟩ := hy6
    obtain ⟨σ7, hfpu, F7⟩ := fpuRelease_memA hk6
    have J8 := J7'.fpu_recA F7 har5 J7'.j7
    have X6 := k66 _ rfl D.sub ((k62 _ rfl D.sub).ghostA G Q2 R2 hw2)
    have X7 := Std6GA.schedStepA J6 (X6.ghostA G Q6 R6 hw2) D.sub w7 osk7 ⟨SpecSchedA.refl _, SSzA.refl _, rfl⟩
    have X8 := Std6GA.keepA X7 J7'.vcRun D.sub (OSKeep.reflA _) rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ e => F7.back e (fun _ c => by cases c))
      (fun _ _ _ e => F7.get e (fun _ c => by cases c))
      (fun h => FrAgA.stepA h (fun _ x => x) (fun _ _ _ => rfl) F7.um)
    have osk : OSKeep st OS s s7 := OSKeep.transA osk2 (OSKeep.transA osk6 osk7)
    have caps : ∀ y ∈ OS, capA st s7 y = capA st s y := fun y hy => osk.capA hy
    have kb : L.ksb s7 = L.ksb s := w7.1.trans (kb6.trans kb2)
    have hmem : ((Fl4SpecA64.Cap.zombie (specPtr t) none fl4TcbSlotCount, Fl4SpecA64.Cap.nullCap), σ7) ∈
        (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
      rw [eac]
      have hLinkσ : ∀ v σc σe xc, ((), σc) ∈ (fl4CancelRun (Z := Unit) (specPtr t) σ).1 →
          σc.kheap (specPtr t) = some (.tcb xc) → xc.tcbArch.tcbVcpu = some v →
          ((), σe) ∈ (fl4VcpuEndRun (Z := Unit) v σc).1 →
          (∃ xt, σe.kheap (specPtr t) = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) ∧
            ∃ xv, σe.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some (specPtr t) := by
        intro v σc σe xc hc1 hk1 hv1 he1
        refine hKeepB _ _ _ _ _ _ ?_ hc1 hk1 hv1 he1
        -- the record's back link: `t`'s VCPU names `t`
        obtain ⟨x0, hx0, hb0, -⟩ := J.j.2.1.tcb t ht
        obtain ⟨x', hx', ea⟩ := cancelRun_archA hx0 hc1
        rw [hk1] at hx'
        cases hx'
        rw [ea, hb0] at hv1
        have hne : L.mem s (wa t 3664#u64) ≠ 0#u64 := fun e => by rw [e] at hv1; simp [optRefA] at hv1
        have ev : v = specPtr (L.mem s (wa t 3664#u64)) := by
          rw [show optRefA (L.mem s (wa t 3664#u64)) = some (specPtr (L.mem s (wa t 3664#u64))) by
            simp [optRefA, hne]] at hv1
          exact (Option.some.inj hv1).symm
        have hV : L.mem s (wa t 3664#u64) ∈ Z.V := (J.vcRun.tcb t ht).resolve_left hne
        obtain ⟨y, hy, hyt, -⟩ := J.j.2.1.obj _ hV
        have e0 : L.mem s (L.mem s (wa t 3664#u64)) = t := hSym1 t ht hne
        refine ⟨y, ev ▸ hy, ?_⟩
        have ht0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
        rw [hyt, e0]
        simp [optRefA, ht0]
      refine thrSpecA m1 sp2 m5 hsus hfpu (fun σc xc _ _ _ => ?_) hLinkσ hComm
      obtain ⟨x6, hx6, hv6, -⟩ := J6.j.2.1.tcb t ht
      exact ⟨x6, hx6, by rw [hv6, z6]; simp [optRefA]⟩
    have D' : DStateA st Z.th OS s7 σ7 G := DStateA.keepOSA (Z := { Z with G := G, Q := Q6, R := R6, hw := hw2 }) D J8 osk
    have eS : capability.Cap.Zombie t capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS =
        capability.Cap.Zombie t capability.ZOMBIE_TCB 7#u64 := by
      unfold layout.tcb.NUM_SLOTS; rfl
    have hTime' : DelPpTimeA Clock a5 σ7 := by
      obtain ⟨e1, e2, e3, ek⟩ := finTimeSpec_threadA (.Thread t) ac true σ _ σ7 rfl hac hmem
      obtain ⟨-, d2, d1, -⟩ := detach_tmA _ _ _ m1
      have em : σ2.machineState.timeState = σ.machineState.timeState ∧
          σ2.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
        rw [ems]; exact ⟨d1, d2⟩
      refine ⟨?_, Da.clockFr _ _ _ hcl5 (e3.trans em.1.symm) (e2.trans em.2.symm), ?_,
        hTime.2.2.2.keepA ek (by rw [e1]; exact BitVec.le_refl _)⟩
      · have h0 := hTime.1
        unfold ValidMachineTimeA at h0 ⊢
        rw [e1, e2]; exact h0
      · unfold CounterStepA rawNextA
        rw [e2, e3]; exact hTime.2.2.1
    have Zt : ZombieTcbNoVcpuA st OS s7 := J8.zombieNoVcpu
    have hPA' : ParentAdjA st G.chains G.par s7 := ParentAdjA.keepOS D.lk osk hPA
    have W' : DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s7 a5 σ7 G :=
      ⟨⟨kb.trans hcore.1, (w7.2.1.trans (cpu6.trans cpu2)).trans hcore.2⟩, ⟨Q6, R6, hw2, Ac6, Bf, stack6, J8, X8.ghostA Z.G Z.Q Z.R Z.hw⟩, hPA', Zt,
        bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps, hFx.keepA st D.sub caps⟩
    have hrm : ¬ RmOKA (capability.Cap.Zombie t capability.ZOMBIE_TCB 7#u64) (cslotAddrA sl) := by
      rintro (h | ⟨p, zt, k, e, h⟩)
      · cases h
      · cases e
        rcases h with h | ⟨h, -⟩ <;> simp at h
    rw [eS]
    have hc' : capA st s7 (cslotAddrA sl) = .Thread t := (caps _ hOSx).trans hc
    have ez : capability.ZOMBIE_TCB = 65#u64 := by unfold capability.ZOMBIE_TCB; rfl
    have ea : absCapA (.Zombie t capability.ZOMBIE_TCB 7#u64) =
        Fl4SpecA64.Cap.zombie (specPtr t) none fl4TcbSlotCount := by
      rw [ez]; simp [absCapA, zombieBitsA, fl4TcbSlotCount]
    have hmemA : ((absCapA (.Zombie t capability.ZOMBIE_TCB 7#u64), absCapA .Null), σ7) ∈
        (fl4FinaliseCap (Z := Unit) ac true σ).1 := by rw [ea]; exact hmem
    refine ⟨rfl, trivial, trivial, σ7, G, ⟨true, hf, hmemA⟩, D', hc',
      fun y hy _ => Or.inl (caps y hy), ⟨fun _ => ⟨⟨W', hTime'⟩, threadFin_schedValid (specPtr t) true σ ⟨hSVσ, rqDomPrio_of_schedA J.sr⟩ (_, σ7) (eac ▸ hmem)⟩,
      fun h => absurd h hrm⟩, fun h => absurd h hrm,
      fun _ _ _ _ t' e => ?_⟩
    rw [hc'] at e
    cases e
    exact z7

end

end

end Fl4ProofsA64.P3
