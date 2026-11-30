/-
# P2 (AArch64 vm timer, line P2-A64VT gen 5): **`move` of the VM-timer run under `ownV`**

* `vtiBody` / `vtiP`, `vti_isProg`, `vti_noZero`, `vti_eq`: the body `handle_vm_timer_irq_local` is the generated
  tree `R.localvm.handle_vm_timer_irq_local` (`P2/ProgGenVt0.lean`);
* `VtWOK`: the checked store's write rule, `ownV`'s `StepOK` of the write itself (x86_64 `StWrOKV`);
* **`vt_move`**: `PathObl.move` of an accepted VM-timer run, quiet or fire. The run on `gd st (VxRS …) VtWOK`
  is the real one (`vtimer_accGF`: reads as `vt_acc`; every `IrqWr` / `FireWr` word other than the current thread's
  `STATE`, which the run never writes, decides nothing (`irq_wr_nondec`, `fire_wr_nondecC`, `stepOK_nondec`); the
  tree's `TIMER_HEIGHT` / `TIMER_DEADLINE` writes, which decide the timer group's owner, pass `stepOK_height` /
  `stepOK_deadline`, the latter with `hmA`), then `interp_gd` turns it into the run on `mguard` (`vti_isProg`).
  `P2/MoveSl.lean`'s `PW` admits no timer-field write, hence `VtWOK` (as x86_64 `vtimer_move_fnw`).

Premises: `VtEntA`'s (`hub` [P]; `sl`, `ly`, `aff`, `iqV`, `nfar` [J]; `VrePre`'s), `RegionOKV` / `UserOKV` [J],
`hNt` (P1's notifications typed in `H`), **[J] `hmA`** (`ko`'s memory agrees with the entry state on every TCB's
`AFFINITY`: P2-A64V's `vxa_moveR` / x86_64 `vtimer_move_fnw`'s `hM`). No [W].
-/
import Fl4ProofsA64.P2.VtTo
import Fl4ProofsA64.P2.VtFWn
import Fl4ProofsA64.P2.ProgGenVtTop
import Fl4ProofsA64.P2.FootTimerSetMv
import Fl4ProofsA64.P2.MoveSl
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld oAFFINITY stepOK_nondec)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV stepOKV_of_stepOK)

noncomputable section

/-- The VM-timer body as `E2E.LocalPath.F`. -/
abbrev vtiBody (S : Type) (irq : U64) (pl : localtimer.TimerIrqPlan) (n : U64) : ∀ {A : Type},
    machine.Arch A → machine.Store S → S → A → Result (Bool × S × A) :=
  fun ar m s a => localvm.handle_vm_timer_irq_local m ar s a irq pl n

/-- The VM-timer tree. -/
abbrev vtiP (irq : U64) (pl : localtimer.TimerIrqPlan) (n : U64) : SProg Bool :=
  R.localvm.handle_vm_timer_irq_local irq pl n

theorem vti_isProg (S : Type) (irq : U64) (pl : localtimer.TimerIrqPlan) (n : U64) :
    IsProg (vtiBody S irq pl n) (vtiP irq pl n) := by
  intro A ar st
  funext s a
  show localvm.handle_vm_timer_irq_local st ar s a irq pl n = _
  rw [R.localvm.handle_vm_timer_irq_local_eq st ar, bind_proj3]

theorem vti_noZero (irq : U64) (pl : localtimer.TimerIrqPlan) (n : U64) : NoZero (vtiP irq pl n) :=
  R.localvm.handle_vm_timer_irq_local_nz irq pl n

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

theorem vti_eq {irq n : U64} {pl : localtimer.TimerIrqPlan} (m : machine.Store S) (x : S) (a : A) :
    localvm.handle_vm_timer_irq_local m ar x a irq pl n = interp m ar (vtiP irq pl n) x a :=
  congrFun (congrFun (vti_isProg S irq pl n A ar m) x) a

variable (K) in
/-- The checked store's write rule: the write itself passes `ownV`'s `StepOK` (x86_64 `StWrOKV`). -/
abbrev VtWOK (m0 : U64 → U64) (c : U64) (lk : U64 → Prop) (x : S) (w v : U64) : Prop :=
  StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) c lk (L.mem x)
    (L.mem (L.wr x w v))

/-- **`move` of an accepted VM-timer run under `ownV`** (module docstring). -/
theorem vt_move (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K) (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    {m0 : U64 → U64} {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (hmA : ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    localvm.handle_vm_timer_irq_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a irq p n =
      ok (true, s', a') := by
  have hb := vt_irq_lt ar h
  have hbn := vt_bn ar h
  have B := E.toVBase
  have rD : VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) :=
    B.rdKs hK (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
  have nd : ∀ {w : U64}, Aligned w → ¬ OwnMap.DecW K.toKLayout w → WAll (VtWOK (st := st) K m0 (L.cpu s) (Locks s)) w :=
    fun ha hd x v => stepOKV_of_stepOK hK (stepOK_nondec hK.base hU.base ha hd)
  have hg : localvm.handle_vm_timer_irq_local (gd st (VxRS (st := st) K Locks s) (VtWOK (st := st) K m0 (L.cpu s) (Locks s)))
      ar s a irq p n = ok (true, s', a') :=
    vtimer_accGF (gS := gd st (VxRS (st := st) K Locks s) (VtWOK (st := st) K m0 (L.cpu s) (Locks s)))
      (R := VxRS (st := st) K Locks s) (W := WAll (VtWOK (st := st) K m0 (L.cpu s) (Locks s))) ar hA E.bxi hNt
      (fun hok w ha hw => vt_rd hK E hok ha hw)
      (fun _ w ha hw hn => nd ha (irq_wr_nondec hK.base E.bxi E.sl hw hn))
      (fun hok hTm w ha hw => vt_rdF hK E hok hTm ha hw)
      (fun _ _ w ha hw hn => nd ha (fire_wr_nondecC hK.base E.bxi E.sl E.ly hw hn))
      (fun i hi => vt_iq E hb hi) rD
      (B.rdKs hK (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
      (fun s1 k1 c1 m1 now => by
        obtain ⟨mx, tip, -, -, -, etip, eb, -⟩ := vtimer_split ar h
        exact fire_rdGV (W := WAll (VtWOK (st := st) K m0 (L.cpu s) (Locks s)))
          hK.base E.bxi E.sl E.ly.ntw (lk := Locks s)
          (fun w hp ha hr ht => vt_rpV hK B hp ha hr ht) rD hNt k1 c1 m1 etip eb _ now)
      (fun X y v hy _ hc => gd_write (stepOKV_of_stepOK hK (stepOK_height hK.base hU.base (B.hT y hy) hc)))
      (fun X y v hy _ ha1 ha0 hc => gd_write (stepOKV_of_stepOK hK
        (stepOK_deadline hK.base hU.base (B.hT y hy) ha1 (by rw [hmA y (B.hT y hy)]; exact ha0) hc)))
      (fun hn => E.rdNq hK hbn hn)
      (fun hn => by rw [← hbn]; exact E.nfar (by rw [hbn]; exact hn))
      h
  rw [vti_eq] at hg ⊢
  exact interp_gd (I := fun _ => True) (fun x q w x' _ hq hw => by
      rw [L.write_eq] at hw
      have e := ok_inj_ff hw
      subst e
      exact ⟨hq, trivial⟩) _ s a _ trivial hg

end

end

end Fl4ProofsA64.P2.PathObl
