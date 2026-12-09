/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, a real `threadControlCaps` run under `invokeTcb_rr_all`**. In the world `xwu_S q` the
subject thread holds an untyped cap in CSlot 0; the invocation installs the null cap as its CSpace root, which deletes that slot (a real
state change), with `RdCtxX` instantiated by `xwdel_ctx`. Not covered: the insertion after the deletion (a non-null new cap needs an
`RdCtxX` whose invariant admits that object's finaliser), the other CSlots, the buffer. Premise **[P]** `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfTcbAllX
import Fl4Proofs.P4.ConfWitDeleteX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The invocation: clear the thread's CSpace root. -/
def xwtc_inv : TcbInvocation := .threadControlCaps xwp_t1 xwu_slot none none (some (.nullCap, xwu_slot)) none none

/-- **The invocation runs**; the hidden thread's heap entry is untouched. -/
theorem xwtc_run (q : Priority) : ∃ s' : State DetExt, (Except.ok [], s') ∈ ((invokeTcb xwtc_inv : PMonad DetExt (List Data)) (xwu_S q)).1 ∧
    s'.kheap xwp_t2 = (xwu_S q).kheap xwp_t2 := by
  obtain ⟨s', hd, hk⟩ := xwdel_run q
  refine ⟨s', ?_, hk⟩
  have skip : ∀ σ : State DetExt, (Except.ok (), σ) ∈ ((NonDetE.returnOk () : PMonad DetExt Unit) σ).1 := fun _ => Set.mem_singleton _
  unfold xwtc_inv invokeTcb
  refine xwdel_be (a := ()) (s1 := xwu_S q) (skip _) (xwdel_be (a := ()) (s1 := xwu_S q) (skip _) ?_)
  refine xwdel_be (a := ()) (s1 := s') ?_ (xwdel_be (a := ()) (s1 := s') (skip _) (xwdel_be (a := ()) (s1 := s') (skip _) (Set.mem_singleton _)))
  unfold installTcbCap
  dsimp only
  refine xwdel_be (a := ()) (s1 := s') hd ?_
  unfold NonDetE.unlessE
  rw [if_pos rfl]
  exact skip _

/-- **A real `threadControlCaps`**: two related start states, both runs clear the slot; the post-states differ and are related. -/
theorem xwtc_witness [X86HwP] : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧
    XtallPre wAagSX ExL.lo xwdel_K s t xwtc_inv ∧
    ∃ x y : Except Unit (List Data) × State DetExt, x ∈ ((invokeTcb xwtc_inv : PMonad DetExt (List Data)) s).1 ∧
      y ∈ ((invokeTcb xwtc_inv : PMonad DetExt (List Data)) t).1 ∧ x.2 ≠ y.2 ∧ x.1 = y.1 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨x, hx, kx⟩ := xwtc_run 0
  obtain ⟨y, hy, ky⟩ := xwtc_run 1
  obtain ⟨hs, ht, hI, hA, -, -, -⟩ := xwu_joint
  have own : wAagSX.objAbs xwp_t1 = wAagSX.subject := xwp_lo (by decide)
  have rd : wAagSX.canRead xwp_t1 := canRead_of_owned own
  have P : XtallPre wAagSX ExL.lo xwdel_K (xwu_S 0) (xwu_S 1) xwtc_inv := by
    have none_ : ∀ (s t : State DetExt) (n : Nat), XtcapPre wAagSX ExL.lo xwdel_K s t xwp_t1 n none := fun _ _ _ _ _ h => by cases h
    have ret : ∀ σ s' : State DetExt, (Except.ok (), s') ∈ ((installTcbCap xwp_t1 xwu_slot 3 none : PMonad DetExt Unit) σ).1 → s' = σ :=
      fun σ s' h => (Prod.mk.inj (returnOkE_mem h)).2
    refine ⟨rd, rd, none_ _ _ 3, fun s1 t1 h1 g1 _ _ => ⟨none_ _ _ 4, fun s2 t2 h2 g2 _ _ => ?_⟩⟩
    obtain rfl := ret _ _ h1
    obtain rfl := ret _ _ g1
    have e2 : s2 = xwu_S 0 := (Prod.mk.inj (returnOkE_mem h2)).2
    have f2 : t2 = xwu_S 1 := (Prod.mk.inj (returnOkE_mem g2)).2
    refine ⟨fun c src e => ?_, fun _ _ _ _ _ _ => ⟨none_ _ _ 1, fun _ _ _ _ _ _ => fun _ _ h => by cases h⟩⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [e2, f2]
    exact ⟨{ rd := hI, af := hA, ps := hs, pt := ht, ks := xwdel_K_world 0, kt := xwdel_K_world 1, pre := own }, rd, rfl⟩
  have R := invokeTcb_rr_all xwdel_ctx hI hA xwtc_inv P _ hx _ hy
  refine ⟨xwp_wfNI, xwu_S 0, xwu_S 1, xwu_joint, P, _, _, hx, hy, fun e => ?_, R⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have h := congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e
  simp only [kx, ky] at h
  exact absurd h (by decide)

end

end Fl4Proofs.P4
