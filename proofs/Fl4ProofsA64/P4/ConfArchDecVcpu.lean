/-
P4 (DESIGN.md §9), confidentiality **C10-D1a/b: the VCPU decode bridge for all five arms, without `hv`**.

`adv_vcpuAt_of_entry`: a held VCPU cap names a VCPU object, from the entry record (the slot's cap is the FL4 `.Vcpu` cap, `slotCapRel`;
`VcpuCoreA.cap` and `VcpuCoreA.obj`). `adv_c9Pre_of_archDecode`: every `c9Pre` arm of a successful architecture decode through a held
VCPU cap, `setTCB` included (its thread is the extra thread cap's; the old links are the subject's by `PasRefined`). `adv_c8Pre_of_archDecode`: `SmcOne` only for SMC.

The record has no current VCPU (`curVcpuNone`), so the `setTCB` precondition is at `cv = none` only.
Premises: **[P] `ArchEntryA (trunc σ)`** (as the `c7Pre` bridge); `PasRefined`; the invoked and extra caps are held by the subject;
`st`, `n` are the state's timer interrupt state and list-register count (`n ≤ 2^64` stays with the two-run theorems). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfArchDecBridgeC9
import Fl4ProofsA64.P4.AcInvUtA
import Fl4ProofsA64.P4.AcVcpuDecode
import Fl4ProofsA64.P4.AcVcpuLink

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- Only the FL4 `.Vcpu` cap is related to a spec VCPU cap. -/
theorem adv_capRel_vcpu {c : capability.Cap} {v : ObjRef} (h : CapRelA c (.archObjectCap (.vcpuCap v))) :
    ∃ p, c = .Vcpu p ∧ specPtr p = v := by
  cases c
  case Vcpu p => exact ⟨p, rfl, by simpa [CapRelA, CapWfA, CapEqA, absCapA] using h⟩
  case Frame p0 sz r dev m0 ept asid0 va0 => cases ept <;> simp [CapRelA, CapEqA, absCapA, absFrameE] at h
  all_goals (simp [CapRelA, CapWfA, CapEqA, absCapA] at h)

/-- **A held VCPU cap's object exists.** -/
theorem adv_vcpuAt_of_entry {σ : State DetExt} (E : ArchEntryA (trunc σ)) {sl : CslotPtr} {v : ObjRef}
    (hc : HeldAt aag (trunc σ) sl (.archObjectCap (.vcpuCap v))) : ∃ g, vcpuAt σ v = some g := by
  obtain ⟨S, st, Law, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E', Rp, Bf, stack, κ, n, s0, a, m, X⟩ := E
  obtain ⟨b, hb, he⟩ := slotCapRel X.toJStage3A hc.holder hc.cap
  obtain ⟨p, hp, rfl⟩ := adv_capRel_vcpu he
  obtain ⟨g, hk, -⟩ := X.j.2.1.obj p (X.j.2.1.cap b hb p hp)
  have hk' : σ.kheap (specPtr p) = some (.archObj (.vcpu g)) := hk
  exact ⟨g, by simp [vcpuAt, hk']⟩

/-- The entry record has no current VCPU. -/
theorem adv_curNone {σ : State DetExt} (E : ArchEntryA (trunc σ)) : σ.archState.armCurrentVcpu = none := by
  obtain ⟨S, st, Law, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E', Rp, Bf, stack, κ, n, s0, a, m, X⟩ := E
  exact X.curVcpuNone

/-- Not a `setTCB` invocation. -/
def adv_NotSet (i : ArchInvocation) : Prop := ∀ vr t, i ≠ .invokeVCPU (.vcpuSetTCB vr t)

local macro "adv_ns" : tactic => `(tactic|
  repeat' (first
    | exact OkP.throw _
    | exact OkP.returnOk _ (fun _ _ e => by cases e)
    | refine OkP.bind (fun _ => ?_)
    | split
    | intro _
    | dsimp only))

/-- Only the `setTCB` label decodes to `setTCB`: the VCPU is the cap's, the thread the first extra cap's. -/
theorem adv_setTcb_inv {label : Word} {args : List Word} {v : ObjRef} {ex : List (Cap × CslotPtr)}
    {σ s' : State Unit} {i : ArchInvocation}
    (h : (Except.ok i, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1)
    {vr t : ObjRef} (e : i = .invokeVCPU (.vcpuSetTCB vr t)) : vr = v ∧ ∃ sl rest, ex = (.threadCap t, sl) :: rest := by
  have rd : OkP adv_NotSet (decodeVcpuReadRegister args (.vcpuCap v) : SEMonad Unit ArchInvocation) := by
    unfold decodeVcpuReadRegister adv_NotSet; adv_ns
  have wr : OkP adv_NotSet (decodeVcpuWriteRegister args (.vcpuCap v) : SEMonad Unit ArchInvocation) := by
    unfold decodeVcpuWriteRegister adv_NotSet; adv_ns
  have inj : OkP adv_NotSet (decodeVcpuInjectIrq args (.vcpuCap v) : SEMonad Unit ArchInvocation) := by
    unfold decodeVcpuInjectIrq adv_NotSet; adv_ns
  have ack : OkP adv_NotSet (decodeVcpuAckVppi args (.vcpuCap v) : SEMonad Unit ArchInvocation) := by
    unfold decodeVcpuAckVppi adv_NotSet; adv_ns
  unfold decodeVcpuInvocation at h
  dsimp only at h
  generalize invocationType label = ty at h
  rcases ty with g | a
  · dsimp only at h; exact absurd h throw_no
  · cases a <;> dsimp only at h <;> first
      | (obtain ⟨t', sl, rest, ee, ei⟩ := decodeVcpuSetTcb_shapeV h
         rw [e] at ei; cases ei; exact ⟨rfl, sl, rest, ee⟩)
      | exact absurd e (rd σ _ h i rfl vr t)
      | exact absurd e (wr σ _ h i rfl vr t)
      | exact absurd e (inj σ _ h i rfl vr t)
      | exact absurd e (ack σ _ h i rfl vr t)
      | exact absurd h throw_no

/-- **C10: every `c9Pre` arm of the architecture decoder's outcome through a held VCPU cap.** -/
theorem adv_c9Pre_of_archDecode {σ s' : State DetExt} (E : ArchEntryA (trunc σ)) (hp : PasRefined aag σ)
    {label : Data} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {v : ObjRef} {ex : List (Cap × CslotPtr)}
    {i : ArchInvocation} (hc : HeldAt aag (trunc σ) cte (.archObjectCap (.vcpuCap v)))
    (hex : ∀ c ∈ ex, HeldAt aag (trunc σ) c.2 c.1)
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation label args xSlot cte (.vcpuCap v) ex : SEMonad DetExt ArchInvocation) σ).1)
    {st : IrqState} {n : Nat} (hst : VTimerSt st σ) (hn : σ.archState.armGicvcpuNumlistregs = n)
    {P : State DetExt → Prop} (hP : c9Pre aag st n none (.invokeArchObject i) = some P) : P σ := by
  by_cases h4 : adv_NotSet i
  · exact c9Pre_of_archDecode hp hc (adv_vcpuAt_of_entry E hc) h h4 hP
  unfold adv_NotSet at h4
  push_neg at h4
  obtain ⟨vr, t, e⟩ := h4
  have h' : (Except.ok i, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad DetExt ArchInvocation) σ).1 := by
    unfold archDecodeInvocation at h; exact h
  obtain ⟨b, rfl, hb⟩ := tsx_decodeVcpuInvocation label args (.vcpuCap v) ex σ _ s' h'
  obtain ⟨rfl, sl, rest, eex⟩ := adv_setTcb_inv hb e
  have hu : PasRefined aag (trunc σ) := pasRefined_trunc.2 hp
  have ov : aag.objAbs vr = aag.subject := hu.cap_ref_owned hc.own hc.cap
    (by simp [capAuthConferred, archCapAuthConferred]) (o := vr) (show vr ∈ objRefsAc (.archObjectCap (.vcpuCap vr)) from rfl)
  have ht := hex (.threadCap t, sl) (by rw [eex]; exact List.mem_cons_self)
  have ot : aag.objAbs t = aag.subject := hu.cap_ref_owned ht.own ht.cap
    (by simp [capAuthConferred]) (o := t) (by simp [objRefsAc, objRefs])
  subst e
  obtain rfl := Option.some.inj hP
  refine ⟨canRead_of_owned ov, canRead_of_owned ot, ⟨adv_curNone E, hst, hn, fun _ _ h => by cases h⟩, ?_, ?_⟩
  · intro x p hk hv
    exact canRead_of_owned (hu.tcb_vcpu_owned (t := t) (tc := x) ot hk hv)
  · intro g q hk hq
    exact canRead_of_owned (hu.vcpu_tcb_owned' (vc := vr) (v := g) ov hk hq)

/-- **The `c8Pre` arms**, with `SmcOne` asked of the SMC call only. -/
theorem adv_c8Pre_of_archDecode {smcR : EightTuple Word → EightTuple Word} {σ : State DetExt} {i : ArchInvocation} {P : State DetExt → Prop}
    (hsmc : ∀ args, i = .invokeSMCCall (.smcCall args) → SmcOne smcR args σ) (hP : c8Pre smcR (.invokeArchObject i) = some P) : P σ := by
  unfold c8Pre at hP
  split at hP <;> rename_i heq <;> first | (cases hP; done) | (obtain rfl := Option.some.inj hP)
  all_goals first | trivial | (cases heq; exact hsmc _ rfl)

end

end Fl4ProofsA64.P4
