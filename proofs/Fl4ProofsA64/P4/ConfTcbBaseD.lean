/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `DetExt` copies of the `Unit`-only P3 helpers** (`updK_selfA`, `asUser_writeA`) used by the TCB arms.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTcbNtfn
import Fl4ProofsA64.P4.ConfTruncFin
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P4.ConfDonate
import Fl4ProofsA64.P3.ScSpecA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

theorem updK_selfD {σ : State DetExt} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  unfold updK
  rw [show Function.update σ.kheap p (some o) = σ.kheap from by rw [← hk, Function.update_eq_self]]

/-- `as_user` of a deterministic computation on the user context, at `DetExt`. -/
theorem asUser_writeD {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {f : UserMonad Unit} {u : UserContext} (hf : f (archTcbContextGet x.tcbArch) = ({((), u)}, False)) :
    asUser (Z := DetExt) t f σ = ({((), updK σ t (.tcb { x with tcbArch := archTcbContextSet u x.tcbArch }))}, False) := by
  unfold asUser
  show (Fl4Spec.NonDet.getsThe _ >>= _) σ = _
  rw [nd_bind_one (Fl4ProofsA64.P3.Notif.getTcb_eq hk)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) UserContext) >>= _) σ = _
  rw [nd_pure_bind']
  show (Fl4Spec.NonDet.selectF _ >>= _) σ = _
  rw [nd_bind_one (show Fl4Spec.NonDet.selectF (σ := State DetExt) (f (archTcbContextGet x.tcbArch)) σ =
      ({(((), u), σ)}, False) by
    rw [hf]; simp only [Fl4Spec.NonDet.selectF]
    ext ⟨a', c⟩ <;> simp)]
  show ((pure _ : Fl4Spec.NonDet (State DetExt) Tcb) >>= _) σ = _
  rw [nd_pure_bind']
  exact (nd_bind_one (setObject_eq (o' := KernelObject.tcb { x with tcbArch := archTcbContextSet u x.tcbArch })
    hk rfl) _).trans rfl

theorem getScRefillReady_eqD {σ : State DetExt} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (hne : x.scRefills ≠ []) :
    getScRefillReady (Z := DetExt) p σ = ({(refillReady σ.curTime (refillHd x), σ)}, False) := by
  have : readScRefillReady (Z := DetExt) p σ = some (refillReady σ.curTime (refillHd x)) := by
    rw [← readScRefillReady_trunc]
    show Option.bind (readRefillHead (Z := Unit) p (trunc σ)) (fun h => Option.bind (Fl4Spec.Lookup.asks
      (fun s : State Unit => s.curTime) (trunc σ)) (fun ct => Fl4Spec.Lookup.oreturn (refillReady ct h) (trunc σ))) = _
    rw [Fl4ProofsA64.P3.Sched.readRefillHead_eqA (σ := trunc σ) hk hne]; rfl
  simp [getScRefillReady, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem getScRefillSufficient_eqD {σ : State DetExt} {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n))
    (hne : x.scRefills ≠ []) (u : Ticks) :
    getScRefillSufficient (Z := DetExt) p u σ = ({(refillSufficient u (refillHd x), σ)}, False) := by
  have : readScRefillSufficient (Z := DetExt) p u σ = some (refillSufficient u (refillHd x)) := by
    rw [← readScRefillSufficient_trunc]
    show Option.bind (readRefillHead (Z := Unit) p (trunc σ)) (fun h => Fl4Spec.Lookup.oreturn (refillSufficient u h) (trunc σ)) = _
    rw [Fl4ProofsA64.P3.Sched.readRefillHead_eqA (σ := trunc σ) hk hne]; rfl
  simp [getScRefillSufficient, Fl4Spec.NonDet.getsThe, this, Fl4Spec.NonDet.assertOpt]; rfl

theorem updK_updKD (σ : State DetExt) (d : ObjRef) (a b : KernelObject) : updK (updK σ d a) d b = updK σ d b := by
  unfold updK; simp [Function.update_idem]

/-- **Sequencing at `DetExt`** (`ConfReplyRecv.ReadsRespects.seq` is stated at `Unit`). -/
theorem ReadsRespects.seqD {β : Type} {L : Type} {aag : PASA L} {l : L} {P Q : State DetExt → Prop} {f : NonDet (State DetExt) Unit}
    {g : NonDet (State DetExt) β} (hf : ReadsRespects aag l P f) (hg : ReadsRespects aag l Q g) :
    ReadsRespects aag l (fun s => P s ∧ ∀ x ∈ (f s).1, Q x.2) (f >>= fun _ => g) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, ha, hxa⟩ := bind_mem hx
  obtain ⟨b, hb, hyb⟩ := bind_mem hy
  have H := hf s t hI hA hs.1 ht.1 a ha b hb
  exact hg a.2 b.2 H.2.1 H.2.2 (hs.2 a ha) (ht.2 b hb) x hxa y hyb

/-! ### The refill test at `DetExt` (copies of `ConfSendDonate.ifSporadic_nop`, `ConfReplyXfer.ifSporadic_none_nop`) -/

theorem np_D (σ : State DetExt) : (NonDet.pure () : NonDet (State DetExt) Unit) σ = ({((), σ)}, False) := rfl

theorem ifCond_nopD {σ : State DetExt} {scp : ObjRef} {c : SchedContext} {n : Nat} (asst : Option Bool)
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifCondRefillUnblockCheck (Z := DetExt) (some scp) (some false) asst σ = ({((), σ)}, False) := by
  unfold ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getSchedContext_eq' hk), nd_gets_bind, nd_pure_bind']
  unfold NonDet.when
  rw [if_neg (fun h => by simp [hs] at h)]
  exact np_D σ

theorem ifSporadic_nopD {σ : State DetExt} {scp : ObjRef} {c : SchedContext} {n : Nat}
    (hk : σ.kheap scp = some (.schedContext c n)) (hs : c.scSporadic = false) :
    ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) (some scp) σ = ({((), σ)}, False) := ifCond_nopD _ hk hs

theorem ifSporadic_none_nopD {σ : State DetExt} :
    ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none σ = ({((), σ)}, False) := by
  unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  exact np_D σ

theorem ifSporadic_none_pureD :
    (ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none : SMonad DetExt Unit) = pure () := funext fun _ => ifSporadic_none_nopD

end

end Fl4ProofsA64.P4
