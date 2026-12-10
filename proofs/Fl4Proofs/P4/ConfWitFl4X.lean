/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the timer-step witness**: in the two worlds `σX` the current thread is bound
to the idle notification `xwp_n1`. `xfl_wit_fire`: one timer firing really signals it, `XflOk` holds, both outcomes are in
`fl4Awaken`, and the exits are `PasRefined`, related and different. The firing takes the store arm; the wake and bound arms are
witnessed in `ConfWitNtfnScRunX` and `ConfWitNtfnScBoundRunX`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFl4AwakenX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitEquivX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xfl_nt (b : Badge) : Notification := xflNt (xww_ntfn xwp_t1) b
def xfl_exit (q : Priority) (b : Badge) : State DetExt := xflFlag (updK (σX (Z := DetExt) q) xwp_n1 (.notification (xfl_nt b)))

theorem xfl_k1 (q : Priority) : (σX (Z := DetExt) q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xfl_kn (q : Priority) : (σX (Z := DetExt) q).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := rfl

theorem xfl_isStore (q : Priority) : XflStore xwp_n1 (σX (Z := DetExt) q) := by
  refine ⟨_, xfl_kn q, Or.inr ⟨rfl, fun d hd => ?_⟩⟩
  rw [← Option.some.inj (show some xwp_t1 = some d from hd)]
  exact ⟨_, xfl_k1 q, rfl⟩

theorem xfl_fire (q : Priority) (b : Badge) : XflFires [some (xwp_n1, b)] (σX (Z := DetExt) q) (xfl_exit q b) :=
  .sig ⟨xwp_t1, _, xfl_k1 q, rfl⟩ (xfl_store_out b (xfl_kn q) (xfl_isStore q)) (.nil _)

theorem xfl_exitPas (q : Priority) (b : Badge) : PasRefined wAagSX (xfl_exit q b) := by
  have base : ∀ p ko, (σX (Z := DetExt) q).kheap p = some ko → xws_Ok p ko := fun p ko h =>
    xws_cleanOk (xww_objsOk q _ (xww_mem (show (xww_objs q).lookup p = some ko from h)))
  have a : PasRefined wAagSX (updK (σX (Z := DetExt) q) xwp_n1 (.notification (xfl_nt b))) := by
    refine xws_refined (fun p ko h => ?_) rfl rfl rfl
    rw [updK_kheap] at h
    by_cases e : p = xwp_n1
    · rw [e, Function.update_self] at h
      rw [← Option.some.inj h]
      exact xws_cleanOk ⟨fun s hs => (by cases hs), trivial⟩
    · rw [Function.update_of_ne e] at h
      exact base p ko h
  exact PasRefined.of_same a rfl rfl rfl rfl

/-- **One real timer firing in two runs.** -/
theorem xfl_wit_fire (b : Badge) : PolicyWfNI wAagSX ∧ xwe_Joint (σX (Z := DetExt) 0) (σX (Z := DetExt) 1) ∧
    XflOk wAagSX ExL.lo [some (xwp_n1, b)] (σX (Z := DetExt) 0) (σX (Z := DetExt) 1) ∧
    ((), xfl_exit 0 b) ∈ ((fl4Awaken : SMonad DetExt Unit) (σX (Z := DetExt) 0)).1 ∧
    ((), xfl_exit 1 b) ∈ ((fl4Awaken : SMonad DetExt Unit) (σX (Z := DetExt) 1)).1 ∧
    PasRefined wAagSX (xfl_exit 0 b) ∧ PasRefined wAagSX (xfl_exit 1 b) ∧ xfl_exit 0 b ≠ xfl_exit 1 b ∧
    ReadsEquivX wAagSX (xfl_exit 0 b) (xfl_exit 1 b) ∧ AffectsEquivX wAagSX ExL.lo (xfl_exit 0 b) (xfl_exit 1 b) := by
  have ne : (0 : Priority) ≠ 1 := by decide
  let g : Option KernelObject → Priority := fun o => match o with | some (.tcb t) => t.tcbPriority | _ => 0
  have pas : ∀ q : Priority, PasRefined wAagSX (σX (Z := DetExt) q) := fun q =>
    xws_refined (fun p ko h => xws_cleanOk (xww_objsOk q _ (xww_mem (show (xww_objs q).lookup p = some ko from h)))) rfl rfl rfl
  have j : xwe_Joint (σX (Z := DetExt) 0) (σX (Z := DetExt) 1) := by
    have l : ∀ p, p ≠ xwp_t2 → (xww_objs 0).lookup p = (xww_objs 1).lookup p := fun p hp => by
      have e := xwe_lookup 0 1 [] p hp
      rwa [List.append_nil, List.append_nil] at e
    exact xwe_joint l (pas 0) (pas 1) (fun e => ne (congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e))
  have ok : XflOk wAagSX ExL.lo [some (xwp_n1, b)] (σX (Z := DetExt) 0) (σX (Z := DetExt) 1) :=
    ⟨⟨xwp_read (by decide), Or.inr (Or.inr ⟨xfl_isStore 0, xfl_isStore 1⟩)⟩, fun _ _ _ _ => trivial⟩
  obtain ⟨-, -, hI, hA, -⟩ := id j
  have R := xfl_fires_rr wAagSX ExL.lo _ hI hA ok (xfl_fire 0 b) (xfl_fire 1 b)
  have diff : xfl_exit 0 b ≠ xfl_exit 1 b := fun e => by
    have k : ∀ q, (xfl_exit q b).kheap xwp_t2 = (σX (Z := DetExt) q).kheap xwp_t2 := fun q => by
      show (updK (σX (Z := DetExt) q) xwp_n1 (.notification (xfl_nt b))).kheap xwp_t2 = _
      rw [updK_kheap, Function.update_of_ne (show xwp_t2 ≠ xwp_n1 by decide)]
    have h2 := congrArg (fun s : State DetExt => g (s.kheap xwp_t2)) e
    change g ((xfl_exit 0 b).kheap xwp_t2) = g ((xfl_exit 1 b).kheap xwp_t2) at h2
    rw [k, k] at h2
    exact ne h2
  exact ⟨xwp_wfNI, j, ok, (xfl_awaken_iff _ _).mpr ⟨_, xfl_fire 0 b⟩, (xfl_awaken_iff _ _).mpr ⟨_, xfl_fire 1 b⟩,
    xfl_exitPas 0 b, xfl_exitPas 1 b, diff, R⟩

end

end Fl4Proofs.P4
