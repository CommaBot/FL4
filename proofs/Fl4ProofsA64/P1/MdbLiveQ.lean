/-
P1 (aarch64, gen 90): **the TCB finaliser is liveness-monotone** (Architect ruling of 2026-11-28 22:29Z, item 1),
over MdbLiveM's `LvM` / `NzX` and MdbLiveR's `LvK`.

* **`fin_tcb.lvm`** (the `liveV` form: a bound VCPU or a run in flight allowed): `fin_tcb.liveV`'s post and `LvM p`.
  MdbLiveV's `fin_tcb.lvV` (strengthened in place, gen 90) gives an `LvK` over MdbLiveT's `FinE` — the thread, the
  null address, its bound notification and the objects live by own words at the start (`LiveW`) — composed per
  sub-step by `LvK.trans` (the stall; `detach`, writing the `STATE` words of `RUN_CALLER`s in `TS_RUNNING_VM`;
  `unbind_notification`; `timer.remove` through TimerRBRmv's `timer.remove.rb`, whose footprint holds only armed
  tree keys; `unbind_tcb` / `complete_yield_to`; `suspend`, through `ipc.cancel_ipc.lv` / `sched.suspend.lv`'s new
  `LvK` conjuncts over `CanE`; `debug_remove`, through MdbLiveR's `DbgK.of_rm` and `LvK.of_mig`), and the endpoint
  states monotone (`EpM`: `Foot … ∅` steps keep the endpoint words, `cancel_ipc` by MdbLiveN's `epS_mono`, `detach`
  by `ep_kept_vw`). Here the bound notification is live (`BndS.tb`: its `BOUND_TCB` names the thread), `LiveW`
  objects are `LiveQ`, so `FinE` lies inside "the thread, the null address and the objects live before", and
  `NzX.ofLvK` / `LvM.ofNzXL` (with `SymL` at both ends) give `LvM p` once at the end.

Named premises: none. Case facts: none new (`fin_tcb.lvm` takes exactly `fin_tcb.liveV`'s hypotheses).
-/
import Fl4ProofsA64.P1.MdbLiveP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

section thr
variable {A : Type _} {ar : machine.Arch A} {OS Vc Ub : Set U64} {ia ie : Nat}

/-- **The final TCB cap's finalisation is liveness-monotone off the thread** (module docstring), beside
`fin_tcb.liveV`'s post. -/
theorem fin_tcb.lvm (hA : P0.ArchTotal ar) {s0 : S} (s : S) (a : A) (p : U64)
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hRV : RunVcpuInv st H.tcbs s) (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hp : p ∈ H.tcbs) (hidle : L.idleW s ≠ p)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Thread p) true ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ∧ LvM st H Cs p s r.2.1 ⦄ := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have hX := hb1.blk.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have h0 := Ly.h0
  refine WP.spec_mono (WP.spec_and (fin_tcb.liveV hA s a p h hRV hv hV hp hidle hOS hSA Y VR Ly)
    (fin_tcb.lvV hA s a p h hv hOS hV hp hidle h0 Y VR)) ?_
  rintro r ⟨⟨y', v', l', d'⟩, -, -, -, -, -, K, M⟩
  refine ⟨⟨y', v', l'⟩, d', LvM.ofNzXL (NzX.ofLvK (K.mono fun q hq => ?_) (fun e he _ => M.1 e he)
    (fun n hn _ => M.2 n hn)) Y y' hz h0⟩
  rcases hq with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · -- the bound notification names the thread back
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hb0 : L.mem s (boundA p) ≠ 0#u64 := by rw [← e]; exact q0
    have hn : q ∈ H.ntfns := by rw [e]; exact hX.2.2.bnd p hp hb0
    have bt : L.mem s (ntfnBtA q) = p := by rw [e]; exact hX.2.2.bs.tb p hp hb0
    exact Or.inr (Or.inr (LiveQ.ntfn hn (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 hp)))))
  · exact Or.inr (Or.inr e.q)

end thr

end ST
end R
end W7

end

end Fl4ProofsA64.P1
