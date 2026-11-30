/-
# P2 (AArch64 vm timer, line P2-A64VT gen 4): **`acc` of the VM-timer run under `ownV`**

* `vt_irq_lt`: an accepted run has `irq < 5376` (`vtimer_split`: `irq ≤ irqn::MAX = 5375`);
* `vt_bn`: the current thread's `BOUND_NTFN` is the glue's `n`;
* `vt_rpV`: an `own`-readable aligned word in a region other than `.none`, a TCB word only from offset 1672, is a
  `VxRS` word (`ownV` is `own` there but for a bound guest's `STATE`, the gate's: rule 8) — `fire_rdGV`'s `hR`;
* **`vt_acc`**: `PathObl.acc` of an accepted VM-timer run, quiet or fire, on `guard st (VxRS …) (VxWS …)`
  (`vtimer_accGF` with `P2/VtEnt.lean`'s word lemmas, `gfire` by `fire_rdGV`, the tree's height / deadline writes
  by `ftree_own`). No fire-case premise.

Premises: `VtEntA`'s (`hub` [P]; `sl`, `ly`, `aff`, `iqV`, `nfar` [J]; `VrePre`'s), `RegionOKV` [J], `hNt` (P1's
notifications typed in `H`, `fun _ h => h` at the canonical instantiation). No [W].
-/
import Fl4ProofsA64.P2.VtEnt
import Fl4ProofsA64.P2.VtF
import Fl4ProofsA64.P2.VtFC
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV Special GuestOff rpermV_of_own wpermV_of_own ownV_guest)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **An accepted VM-timer run has `irq < 5376`.** -/
theorem vt_irq_lt {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) : irq.val < 5376 := by
  obtain ⟨mx, -, emx, hle, -⟩ := vtimer_split ar h
  rw [eq_of_spec_fd layout.irq.MAX.spec] at emx
  have e := ok_inj_ff emx
  subst e
  scalar_tac

/-- The current thread's `BOUND_NTFN` is `n`. -/
theorem vt_bn {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    L.mem s (boundA (L.curW s)) = n := by
  obtain ⟨-, -, -, -, -, -, -, -, en, -⟩ := vtimer_split ar h
  rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en
  exact ok_inj_ff en

/-- An `own`-readable aligned word of a region other than `.none`, a TCB word only from offset 1672, is a `VxRS`
word (module docstring). -/
theorem vt_rpV (hK : RegionOKV K) {s : S} (B : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {w : U64}
    (hp : RPerm (own K.toKLayout) (L.cpu s) (Locks s) (L.mem s) w) (ha : Aligned w)
    (hr : region K.toKLayout w ≠ .none) (ht : ∀ t, region K.toKLayout w = .tcb t → 1672 ≤ w.val - t.val) :
    VxRS (st := st) K Locks s w := by
  refine ⟨ha, B.notUser hK hr, ?_⟩
  by_cases hs : Special K w
  · rcases hs with ⟨v, hv⟩ | ⟨t, hrt, hvc, ho⟩
    · exact absurd (hK.none v w hv) hr
    · have h1 := ht t hrt
      have h33 : w.val - t.val = 3328 := by unfold GuestOff OwnMapV.FpOff at ho; omega
      refine Or.inr ?_
      show ownV K (L.mem s) w = .gate
      rw [ownV_guest hK hrt hvc ho, h33]
      simp [OwnMapV.guestOwner]
  · exact rpermV_of_own hs hp

/-- **`acc` of an accepted VM-timer run under `ownV`** (module docstring). -/
theorem vt_acc (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    localvm.handle_vm_timer_irq_local (guard st (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s))
      ar s a irq p n = ok (true, s', a') := by
  have hb := vt_irq_lt ar h
  have hbn := vt_bn ar h
  have B := E.toVBase
  have hT : TcbPlaced T := E.bxi.1.choose_spec.choose_spec.tcbs
  have rD : VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) :=
    B.rdKs hK (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
  have wr : ∀ (X : S) (w v' : U64), VxWS (st := st) K Locks s w →
      (guard st (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s)).write X w v' = st.write X w v' :=
    fun X w v' hw => PathObl.GWr.write (g := guard st (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s))
      hw X v'
  have tmW : ∀ {y k : U64}, y ∈ T → FootLtArmed st s (L.cpu s) y → 3528 ≤ k.val → k.val < 3576 →
      k.val % 8 = 0 → VxWS (st := st) K Locks s (core.num.U64.wrapping_add y k) := fun hy hA' h1 h2 h8 =>
    ⟨field_aligned (hT _ hy) (by omega) h8, Or.inr (wpermV_of_own
      (vt_tcbNs hK E hy (by omega) (by omega) (Or.inr (by unfold GuestOff OwnMapV.FpOff; omega)))
      (held_core (ftree_own E.sl hT hy hA' h1 h2 h8)))⟩
  exact vtimer_accGF (gS := guard st (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s))
    (R := VxRS (st := st) K Locks s) (W := VxWS (st := st) K Locks s) ar hA E.bxi hNt
    (fun hok w ha hw => vt_rd hK E hok ha hw)
    (fun hok w ha hw _ => vt_wr hK E hok ha hw)
    (fun hok hTm w ha hw => vt_rdF hK E hok hTm ha hw)
    (fun hok hTm w ha hw _ => vt_wrF hK E hok hTm ha hw)
    (fun i hi => vt_iq E hb hi) rD
    (B.rdKs hK (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
    (fun s1 k1 c1 m1 now => by
      obtain ⟨mx, tip, -, -, -, etip, eb, -⟩ := vtimer_split ar h
      exact fire_rdGV hK.base E.bxi E.sl E.ly.ntw (lk := Locks s)
        (fun w hp ha hr ht => vt_rpV hK B hp ha hr ht) rD hNt k1 c1 m1 etip eb _ now)
    (fun X y v' hy hA' _ => wr X _ v' (tmW (k := 3568#u64) hy hA' (by simp) (by simp) (by simp)))
    (fun X y v' hy hA' _ _ _ => wr X _ v' (tmW (k := 3528#u64) hy hA' (by simp) (by simp) (by simp)))
    (fun hn => E.rdNq hK hbn hn)
    (fun hn => by rw [← hbn]; exact E.nfar (by rw [hbn]; exact hn))
    h

end

end Fl4ProofsA64.P2.PathObl
