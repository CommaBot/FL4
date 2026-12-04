/-
P3 (aarch64, A64-P3 Lift 3b labels): **the caller's restart and one deletion of a slot, at a syscall entry, with the
DelBodyA body frame** (the shared head of SetIPCBuffer, SetTimeoutEndpoint and SetSchedParams).

* **`JSyscallA.restartDelA`**: `decDel_restartWA` (the caller's Restart) then `delete_exposed_capDeleteA` on an abstract
  slot `sl` at `DelWBodyA` / `DelWBodyPA` over `DelWTopA`, i.e. `cdt::delete st ar s1 a (cslotAddrA sl) true`'s
  post: `DStateA`, the spec's `capDeleteGA fl4FinaliseCap sl` outcome and `WPostA` (the loop record with the body
  invariant at `Ok`, the preempted exit's body facts at `Preempted`).

Named premises: those of `JSyscallA.delHypsTopA` (`DelPlatA`, `hCl`, `hCs`, and the two [W] finaliser frames `hFrSc` /
`hFrThr`, which DelBodyA slice 2 discharges) and `hCnt`. New module.
-/
import Fl4ProofsA64.P3.Stage3DelAsmTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **The caller's restart, then the deletion of the slot `sl`** (module docstring). -/
theorem JSyscallA.restartDelA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hFrSc : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .schedContext σ.curThread m (DelPrA m n))
    (hFrThr : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .thread σ.curThread m (DelPrA m n))
    (sl : Fl4SpecA64.CslotPtr) (hAd : AbsSlotA Z.th sl) :
    ∃ x, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      DStateA st Z.th OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) Z.G ∧
      cdt.delete st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) true ⦃ res =>
        ∃ σ' G', DStateA st Z.th OS res.2.1 σ' G' ∧
          ((res.1 = .Ok () ∧ (.ok (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run
              (stUpdA σ σ.curThread x .restart)).1) ∨
            (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((capDeleteGA Fl4SpecA64.fl4FinaliseCap sl).run
              (stUpdA σ σ.curThread x .restart)).1)) ∧
          WPostA
            (DelWBodyA (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
            (DelWBodyPA (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
            res.1 res.2.1 res.2.2 σ' G' ⦄ := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  obtain ⟨x, heq, hset, D1, hW1⟩ := decDel_restartWA J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc J.delTreeA J.j5.2.1 J.j5.2.2 J.delSiteA
    (W := DelWBodyA (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s) σ.curThread m)
    (fun x hkx _ => ⟨J.delRestartWA hPl hsl hcov hext hCl hCnt x hkx, J.delRestartBodyA x hkx⟩)
  refine ⟨x, heq, hset, D1, ?_⟩
  exact WP.spec_mono (delete_exposed_capDeleteA J.toJEntA.sys.ent.os J.delCanA
    (J.delHypsTopA hPl P hCs hFrSc hFrThr) sl hAd _ a _ Z.G D1 hW1) fun r h => h

end

end

end Fl4ProofsA64.P3
