import Fl4ProofsA64.P1.S1aActUtEp2
import Fl4ProofsA64.P2.AccessIoSwAct

/-!
P1 (aarch64, Wave 35 slot 5): **a `finish` that resumes the current thread with nothing due, as one statement** (`syscall.finish.again`).

`syscall::finish` from a chain state `s3` with the action `RESUME_CURRENT`, no timer, no release head, the current thread running and not yielding, `SwOK` (`finish.resumeW`'s premises) and a fresh endpoint (`FreshEp`):

* it **returns `ok (s', a')`** (the exit state exists: `finish.osKeep` and the totality of the arch);
* the current thread of `s'` is that of `s3` and its `STATE` is still `TS_RUNNING` (the `SwB` write frame misses every thread word);
* **`FreshEp st x e s'`** (`FreshEp.finish`), the state block and the core are those of `s3`.

The existential is pinned by the equation `finish … = ok (s', a')`.

* **`sched.activate_thread.id_running`**: a running current thread that does not yield makes `activate_thread` the identity (`vcpu.check` of it is `P2.PathObl.LT.vcpu.check.guard_running`'s second conjunct);
* **`syscall.finish.act`**: under the same premises `finish` ends with `SCHED_ACTION = RESUME_CURRENT` (the `schedRes` of `finish.resumeW`'s proof, whose body it repeats up to the last step: `SwOK.schedRes_act`, `P2/AccessIoSwAct`;
  `resumeW`'s conclusion `WritesIn … SwB` cannot say it, `SwB` contains the `SCHED_ACTION` word).

Premises: [P] `P0.ArchTotal`; the chain and [J] `RunVcpuInv` at `s3`; the state facts of `finish.resumeW`.
Nothing here says where those facts come from at a given state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P2.PathObl

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {Cs : Set U64}

set_option maxHeartbeats 8000000 in
/-- **`finish` again**: it returns, keeps the current thread running and the fresh endpoint fresh (module docstring). -/
theorem syscall.finish.again {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {H2 : Heap}
    {OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Ac2 : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
    {K : capability.Cap → Prop} {Ty : S → Prop} {s3 : S} (a : A) {c x e : U64} {zc : Nat}
    (D3 : S1aChainD st ar H2 Cs OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s3)
    (hRV3 : RunVcpuInv st H2.tcbs s3)
    (F : SwOK st H2.tcbs Cs H2.omega (fun _ => True) (fun _ => True) s3 c zc)
    (hact : L.actionW s3 = sched.ACTION_RESUME_CURRENT)
    (htm : L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : L.mem s3 (yieldA (L.curW s3)) = 0#u64) (hst : L.mem s3 (stA (L.curW s3)) = sched.TS_RUNNING)
    (fresh : FreshEp st x e s3) (hx : x ∈ OS2)
    (out : ∀ b, Aligned b → InObj e .ep b → OutsideObjs st H2.tcbs Cs s3 b ∧ b ∉ H2.omega) :
    ∃ (s' : S) (a' : A), syscall.finish st ar s3 a = ok (s', a') ∧
      L.curW s' = L.curW s3 ∧ L.mem s' (stA (L.curW s3)) = sched.TS_RUNNING ∧ FreshEp st x e s' ∧
      L.ksb s' = L.ksb s3 ∧ L.cpu s' = L.cpu s3 := by
  obtain ⟨⟨s', a'⟩, hfin, -⟩ := specEx (syscall.finish.osKeep hA a D3 hRV3)
  have w := syscall.finish.resumeW hA F hact htm hrh hy hst hfin
  refine ⟨s', a', hfin, F.curM w, ?_, FreshEp.finish hA D3 hRV3 F hact htm hrh hy hst fresh hx out hfin, w.1, w.2.1⟩
  rw [stA_eq]
  exact (F.tcbM w F.cT (K := 3328#u64) (by simp) (by simp)).trans (by rw [← stA_eq]; exact hst)

section
/-- `st` answers as itself: the instances `guard_none` needs (as in `S1aActFlagsSet`). -/
local instance : GRd st st (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, read := fun _ _ => rfl, read_pair := fun _ _ _ => rfl }

local instance : GWr st st (fun _ => True) :=
  { ks_base := rfl, cur_cpu := rfl, frame_masks := rfl, write := fun _ _ _ => rfl }

/-- **`activate_thread` of a running, not yielding current thread is the identity** (the step of `finish.act`; premises: its `STATE` is `TS_RUNNING` and its yield word `0`; no chain). -/
theorem sched.activate_thread.id_running {A : Type _} {ar : machine.Arch A} {s : S} (a : A)
    (yv : L.mem s (yieldA (L.curW s)) = 0#u64) (sv : L.mem s (stA (L.curW s)) = sched.TS_RUNNING) :
    sched.activate_thread st ar s a = ok (s, a) := by
  have yt : obj.Tcb.yield_to st (L.curW s) s = ok 0#u64 := by
    rw [eq_of_spec_fd (obj.Tcb.yield_to.spec (L := L) s _)]; exact congrArg ok yv
  have sr : obj.Tcb.state st (L.curW s) s = ok sched.TS_RUNNING := by
    rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)]; exact congrArg ok sv
  have ne : sched.TS_RUNNING ≠ sched.TS_RESTART := by simp [sched.TS_RUNNING, sched.TS_RESTART]
  unfold sched.activate_thread
  rw [cur_thread_ok, bind_ok, yt, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false, bind_ok, uncurry_apply_pair]
  rw [sr, bind_ok, if_neg ne]

set_option maxHeartbeats 4000000 in
/-- **`finish` with nothing due ends with `SCHED_ACTION = RESUME_CURRENT`** (module docstring; the body of `finish.resumeW` with its last step `SwOK.schedRes_act`). -/
theorem syscall.finish.act {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {T Cs Ω : Set U64} {x y : S}
    {c : U64} {zc : Nat} {a a1 : A} (F : SwOK st T Cs Ω (fun _ => True) (fun _ => True) x c zc)
    (hact : L.actionW x = sched.ACTION_RESUME_CURRENT)
    (htm : L.mem x (L.nodeAt x (L.cpu x) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem x (L.nodeAt x (L.cpu x) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : L.mem x (yieldA (L.curW x)) = 0#u64) (hst : L.mem x (stA (L.curW x)) = sched.TS_RUNNING)
    (e : syscall.finish st ar x a = ok (y, a1)) :
    L.mem y (L.nodeAt y (L.cpu y) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT := by
  have aw : sched.awaken st ar x a = ok (x, a) :=
    Fl4ProofsA64.P2.PathObl.LT.sched.awaken.guard_none (st := st) (gS := st) (R := fun _ => True)
      ar x a trivial trivial trivial htm hrh
  have ac : sched.action st x = ok sched.ACTION_RESUME_CURRENT := by
    unfold sched.action
    rw [L.cur_cpu_eq, bind_ok, node_get_ok]
    exact congrArg ok hact
  unfold syscall.finish at e
  rw [Fl4ProofsA64.P2.PathObl.LT.schedule_res_eq st ar x a aw ac] at e
  obtain ⟨⟨y1, a2⟩, h1, e⟩ := bind_eq_ok e
  have w := F.schedRes hA h1
  have ec : L.curW y1 = L.curW x := F.curM w
  have yv : L.mem y1 (yieldA (L.curW x)) = 0#u64 :=
    (F.tcbM w (t := L.curW x) (K := 3472#u64) F.cT (by simp) (by simp)).trans hy
  have sv : L.mem y1 (stA (L.curW x)) = sched.TS_RUNNING := by
    have := F.tcbM w (t := L.curW x) (K := 3328#u64) F.cT (by simp) (by simp)
    rw [stA_eq] at hst ⊢
    exact this.trans hst
  have act := sched.activate_thread.id_running (ar := ar) a2 (by rw [ec]; exact yv) (by rw [ec]; exact sv)
  simp only [uncurry_apply_pair] at e
  rw [act, bind_ok] at e
  simp only [uncurry_apply_pair] at e
  rw [cur_thread_ok, ec, bind_ok,
    (Fl4ProofsA64.P2.PathObl.LT.vcpu.check.guard_running (R := fun _ => True) (st := st) (gS := st) ar y1 a2 _ trivial sv).2] at e
  have := ok_inj_ff e
  simp only [Prod.mk.injEq] at this
  rw [← this.1]
  exact F.schedRes_act hA h1
end

end Fl4ProofsA64.P1.W7.R.ST
