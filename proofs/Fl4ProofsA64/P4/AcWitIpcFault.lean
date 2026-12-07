/-
P4 (DESIGN.md §9), AArch64: **the premises of `handleFault_cur` hold with an endpoint fault handler**
(`wit_handleFault_ep`), at spec level.

The state `σf` is `σ_ipc`'s `call` variant (`AcWitIpcA`: `tR` waits on `ep` with the Reply object `rp`) in which the
current thread `tS` also holds the subject's endpoint cap in its fault-handler slot. So `handle_fault` of `tS` reads an
endpoint cap, the delivery branch, and every outcome is an `Integrity` step.

**Coverage.** Spec level only: no P3 record relates `σf`, so this is not a Rust-level witness of delivery. It shows that
the premises are jointly satisfiable with an endpoint handler; it does not compute an outcome of the run (it does not
show that the outcome set is non-empty).

Named premises: none. New module.
-/
import Fl4ProofsA64.P4.AcWitIpcA
import Fl4ProofsA64.P4.AcIpcEntry
import Fl4ProofsA64.P4.AcCsPrim
import Fl4ProofsA64.P4.AcVfhSpecA

namespace Fl4ProofsA64.P4.WitIpc

open Fl4AcBase Fl4SpecA64 Fl4ProofsA64.P3 Fl4ProofsA64.P4
open Classical

noncomputable section

/-- `tS` with the endpoint cap as its fault handler. -/
def tcbF : Tcb := { tcbS .call with tcbFaultHandler := epCapV }

def σf : State Unit := updHeap (sg .call) tS (.tcb tcbF)

theorem σf_ne {p : ObjRef} (h : p ≠ tS) : σf.kheap p = kh .call p := by
  unfold σf updHeap
  show Function.update (sg .call).kheap tS (some (.tcb tcbF)) p = _
  rw [Function.update_of_ne h]
  rfl
theorem σf_tS : σf.kheap tS = some (.tcb tcbF) := by
  unfold σf updHeap
  exact Function.update_self _ _ _

/-- An object of `σf` that is not a TCB is `σ_ipc`'s. -/
theorem σf_obj {p : ObjRef} {o : KernelObject} (ho : ∀ x, o ≠ .tcb x) : σf.kheap p = some o ↔ kh .call p = some o := by
  by_cases h : p = tS
  · subst h
    rw [σf_tS, kh_tS]
    constructor <;> intro e <;> exact absurd (Option.some.inj e).symm (ho _)
  · rw [σf_ne h]

/-- A TCB of `σf` has a TCB of `σ_ipc` at the same address with the same links. -/
theorem σf_tcb {t : ObjRef} {x : Tcb} (h : σf.kheap t = some (.tcb x)) :
    ∃ x0, kh .call t = some (.tcb x0) ∧ x.tcbState = x0.tcbState ∧ x.tcbSchedContext = x0.tcbSchedContext ∧
      x.tcbBoundNotification = x0.tcbBoundNotification ∧ x.tcbIpcBuffer = x0.tcbIpcBuffer := by
  by_cases e : t = tS
  · subst e
    rw [σf_tS] at h; cases h
    exact ⟨_, kh_tS .call, rfl, rfl, rfl, rfl⟩
  · rw [σf_ne e] at h
    exact ⟨x, h, rfl, rfl, rfl, rfl⟩

theorem σf_tcb_fwd {t : ObjRef} {x0 : Tcb} (h : kh .call t = some (.tcb x0)) :
    ∃ x, σf.kheap t = some (.tcb x) ∧ x.tcbState = x0.tcbState ∧ x.tcbSchedContext = x0.tcbSchedContext ∧
      x.tcbBoundNotification = x0.tcbBoundNotification := by
  by_cases e : t = tS
  · subst e
    rw [kh_tS] at h; cases h
    exact ⟨_, σf_tS, rfl, rfl, rfl⟩
  · exact ⟨x0, by rw [σf_ne e]; exact h, rfl, rfl, rfl⟩

theorem slot_ep : capsOfState (sg .call) (cn, [false, false, true]) = some epCapV := by
  unfold capsOfState
  rw [show (sg .call).kheap cn = some (.cnode 3 cnContents) from kh_cn .call]
  rfl

theorem upd_tS : CapSlotUpd (tcbCnodeIndex 3) epCapV (.tcb (tcbS .call)) (.tcb tcbF) :=
  ⟨3, by norm_num, rfl, rfl⟩

theorem pas_f : PasRefined aag σf :=
  PasRefined.of_setCap (pas .call) (kh_tS .call) upd_tS
    ((CapPolicyOk.of_slot (pas .call) slot_ep).relabel
      (show labelOf tS = labelOf cn by rw [labelOf_tS, labelOf_cn]))

theorem wfCn : wellFormedCnodeN 3 cnContents := by
  unfold wellFormedCnodeN
  ext idx
  simp [dom, cnContents]

theorem holder_f {p : ObjRef} (h : HolderOkA σf p) : HolderOkA (sg .call) p := by
  rcases h with ⟨t, ht⟩ | ⟨r, cs, hc, hw⟩
  · obtain ⟨x0, h0, -⟩ := σf_tcb ht
    exact Or.inl ⟨x0, h0⟩
  · exact Or.inr ⟨r, cs, (σf_obj (fun _ e => by cases e)).1 hc, hw⟩

/-- **Every cap of `σf` is a cap of `σ_ipc`** in a slot of a TCB or well-formed CNode. -/
theorem avail_f {c : Cap} (h : Avail σf c) : Avail (sg .call) c := by
  obtain ⟨sl, hh, hc⟩ := h
  by_cases e : sl.1 = tS
  · have hc' : capOf (.tcb tcbF) sl.2 = some c := by
      unfold capsOfState at hc
      rw [e, σf_tS] at hc
      exact hc
    rcases upd_tS.capOf_cases hc' with ⟨-, rfl⟩ | hold
    · exact ⟨(cn, [false, false, true]), Or.inr ⟨3, cnContents, kh_cn .call, wfCn⟩, slot_ep⟩
    · refine ⟨sl, holder_f hh, ?_⟩
      unfold capsOfState
      rw [e, show (sg .call).kheap tS = some (.tcb (tcbS .call)) from kh_tS .call]
      exact hold
  · refine ⟨sl, holder_f hh, ?_⟩
    unfold capsOfState at hc ⊢
    rw [σf_ne e] at hc
    exact hc

theorem q_f : AcInvQA σf where
  blkEp t x e h hb := by
    obtain ⟨x0, h0, es, -⟩ := σf_tcb h
    obtain ⟨y, hy, hq⟩ := (acInvQ .call).blkEp t x0 e h0 (es ▸ hb)
    exact ⟨y, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩
  blkNtfn t x n h hb := by
    obtain ⟨x0, h0, es, -⟩ := σf_tcb h
    obtain ⟨y, q, hy, hq⟩ := (acInvQ .call).blkNtfn t x0 n h0 (es ▸ hb)
    exact ⟨y, q, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩
  tcbBound t x n h hb := by
    obtain ⟨x0, h0, -, -, eb, -⟩ := σf_tcb h
    obtain ⟨y, hy, hq⟩ := (acInvQ .call).tcbBound t x0 n h0 (eb ▸ hb)
    exact ⟨y, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩
  tcbSc t x sc h hs := by
    obtain ⟨x0, h0, -, ec, -⟩ := σf_tcb h
    obtain ⟨y, k, hy, hq⟩ := (acInvQ .call).tcbSc t x0 sc h0 (ec ▸ hs)
    exact ⟨y, k, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩
  scTcb sc y k t h ht := by
    obtain ⟨x0, h0, hs⟩ := (acInvQ .call).scTcb sc y k t ((σf_obj (fun _ e => by cases e)).1 h) ht
    obtain ⟨x, hx, -, ec, -⟩ := σf_tcb_fwd h0
    exact ⟨x, hx, ec.trans hs⟩
  scNtfn sc y k n h hne hn := by
    obtain ⟨z, hz, hq⟩ := (acInvQ .call).scNtfn sc y k n ((σf_obj (fun _ e => by cases e)).1 h) hne hn
    exact ⟨z, (σf_obj (fun _ e => by cases e)).2 hz, hq⟩
  tcbReply t x r h hb := by
    obtain ⟨x0, h0, es, -⟩ := σf_tcb h
    obtain ⟨z, hz, hq⟩ := (acInvQ .call).tcbReply t x0 r h0 (es ▸ hb)
    exact ⟨z, (σf_obj (fun _ e => by cases e)).2 hz, hq⟩

theorem qr_f : AcInvQrA σf where
  scStack sc y k h := by
    obtain ⟨hn, ha⟩ := (acInvQr .call).scStack sc y k ((σf_obj (fun _ e => by cases e)).1 h)
    refine ⟨hn, fun r hr => ?_⟩
    obtain ⟨z, hz, hq⟩ := ha r hr
    exact ⟨z, (σf_obj (fun _ e => by cases e)).2 hz, hq⟩
  scStackUniq sc y k sc' y' k' r h h' :=
    (acInvQr .call).scStackUniq sc y k sc' y' k' r ((σf_obj (fun _ e => by cases e)).1 h)
      ((σf_obj (fun _ e => by cases e)).1 h')
  tcbReplySc t x r z p h hb hr hp := by
    obtain ⟨x0, h0, es, -⟩ := σf_tcb h
    obtain ⟨y, k, hy, hq⟩ := (acInvQr .call).tcbReplySc t x0 r z p h0 (es ▸ hb)
      ((σf_obj (fun _ e => by cases e)).1 hr) hp
    exact ⟨y, k, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩
  capReplySc sl r rr z p hh hc hr hp := by
    obtain ⟨sl0, hh0, hc0⟩ := avail_f ⟨sl, hh, hc⟩
    obtain ⟨y, k, hy, hq⟩ := (acInvQr .call).capReplySc sl0 r rr z p hh0 hc0 ((σf_obj (fun _ e => by cases e)).1 hr) hp
    exact ⟨y, k, (σf_obj (fun _ e => by cases e)).2 hy, hq⟩

theorem k_sg : FinK (sg .call) :=
  { acInvQcap .call with
    frame := fun sl p R sz dev md _ hc => by
      rcases capsCases .call hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
      · cases hn
      · cases hc'
      · rcases hc' with e | e | e <;> cases e
    rootAligned := fun hi pl ko r h => by
      simp [sg, initAStFl4, initAStAt, initASt, initArchState] at h }

theorem k_f : FinK σf := by
  refine k_sg.keep ?_ (fun c _ h => avail_f h)
  exact
    { ep := fun p y => σf_obj (fun _ e => by cases e)
      ntfn := fun p y => σf_obj (fun _ e => by cases e)
      reply := fun p y => σf_obj (fun _ e => by cases e)
      tcb := fun t x h => by
        obtain ⟨x', hx', es, -, eb⟩ := σf_tcb_fwd h
        exact ⟨x', hx', es, eb⟩
      ra := fun _ hi pl ko r h => by
        simp [σf, updHeap, sg, initAStFl4, initAStAt, initASt, initArchState] at h }

theorem al_f : IpcBufAlignA σf := fun t x h => by
  obtain ⟨x0, h0, -, -, -, eb⟩ := σf_tcb h
  rw [eb]
  rcases tcb_cases .call h0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩
  · simp [tcbS, baseTcb]
  · simp [tcbR, baseTcb]
  · have hi : initKheapAt initIrqNodePtr fl4IrqCount idleThreadPtr = some (.tcb x0) := by
      rw [← kh_idleT .call]; exact h0
    unfold initKheapAt at hi
    simp [Function.update_apply, idleT_ne_gpt, idleT_ne_idleSc] at hi
    subst hi
    rfl

theorem vfh_f : VfhSpecA σf := fun t x h => by
  have ep_ok : validFaultHandler epCapV := Or.inl (by
    refine ⟨by simp [epCapV, isEpCap], by simp [hasHandlerRights, epCapV, capRights, AllowSend], ?_⟩
    refine Set.Nonempty.ne_empty ⟨Rights.allowGrantReply, ?_⟩
    simp [epCapV, capRights])
  have nl : validFaultHandler .nullCap := Or.inr rfl
  by_cases e : t = tS
  · subst e
    rw [σf_tS] at h; cases h
    exact ⟨ep_ok, nl⟩
  · rw [σf_ne e] at h
    rcases tcb_cases .call h with ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨-, -, -, -, -, -, -, -, hf, ht, -⟩
    · exact absurd h1 e
    · exact ⟨nl, nl⟩
    · rw [hf, ht]; exact ⟨nl, nl⟩

theorem cur_f : AcInvCurA σf :=
  ⟨⟨tcbF, scS, σf_tS, rfl, rfl⟩⟩

theorem cn_f : CnWfA σf := fun sl c hh hc o r g e => by
  obtain ⟨sl0, -, hc0⟩ := avail_f ⟨sl, hh, hc⟩
  subst e
  rcases capsCases .call hc0 with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
  · cases hn
  · cases hc'
    exact ⟨cnContents, (σf_obj (fun _ e => by cases e)).2 (kh_cn .call), wfCn⟩
  · rcases hc' with e | e | e <;> cases e

theorem inv_f : IpcInvA σf := ⟨q_f, qr_f, k_f, al_f, cur_f, cn_f⟩

/-- The fault-handler slot of the current thread holds the endpoint cap. -/
theorem handler_f : capsOfState σf (getTcbFaultHandlerPtr σf.curThread) = some epCapV := by
  show capsOfState σf (tS, tcbCnodeIndex 3) = some epCapV
  unfold capsOfState
  rw [σf_tS]
  exact tcbCnodeMap_fault tcbF

/-- **`handleFault_cur` with an endpoint handler** (module docstring). -/
theorem wit_handleFault_ep (ex : Fault) :
    capsOfState σf (getTcbFaultHandlerPtr σf.curThread) = some epCapV ∧ σf.kheap ep = some (.endpoint (.recvEP [tR])) ∧
    ∀ x ∈ ((handleFault σf.curThread ex : SMonad Unit Unit) σf).1, Integrity aag σf x.2 ∧ PasRefined aag x.2 :=
  ⟨handler_f, (σf_obj (fun _ e => by cases e)).2 (kh_ep .call), fun _ h =>
    handleFault_cur trivial pas_f inv_f vfh_f (show labelOf tS = true from labelOf_tS) h⟩

end

end Fl4ProofsA64.P4.WitIpc
