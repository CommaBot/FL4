import Fl4ProofsA64.P1.MdbSspBind

/-! SCRATCH (not committed): S3's `bind_tcb.preG` statement with `sorry`, for the pre-flight of `schedActG`. -/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}
variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A}

namespace W7
namespace R
namespace ST

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

theorem schedcontext.bind_tcb.preG (hA : P0.ArchTotal ar) {s : S} (a : A) (sc t : U64)
    (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (ht : t ∈ H.tcbs) (hsc : sc ∈ H.scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hti : L.idleW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v)
    (K : S → A → Result (S × A)) (P : S × A → Prop)
    (hK : ∀ (s4 : S) (a1 : A), (BK s4) → L.mem s4 (scA t) = sc → L.actionW s4 = L.actionW s → L.curW s4 = L.curW s →
      L.idleW s4 = L.idleW s → L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) →
      L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) → DMV st H Cs Vc t sc s s4 → RvSt st H.tcbs s s4 →
      K s4 a1 ⦃ r => P r ⦄) :
    (do
      let s1 ← obj.Tcb.set_sc st t s sc
      let s2 ← obj.Sc.set_tcb st sc s1 t
      let i ← obj.Sc.cpu st sc s2
      let (s3, a1) ← smp.migrate_tcb st ar s2 a t i
      let b ← sporadic.sc_sporadic st s3 sc
      let s4 ←
        if b then
          do
          let b1 ← sporadic.sc_active st s3 sc
          if b1 then
            let s5 ← sched.cur_sc st s3
            let b2 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc s5
            if b2 then sporadic.unblock_check st s3 sc else ok s3
          else ok s3
        else ok s3
      K s4 a1) ⦃ r => P r ⦄ := sorry

end ST
end R
end W7

end

end Fl4ProofsA64.P1
