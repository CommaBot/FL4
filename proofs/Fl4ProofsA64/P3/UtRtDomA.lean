/-
P3 (aarch64, A64-P3 Stage 3, record edit #8b-B1, Untyped line): **`NdOKA` across a RAM creation**. A creation's write
set `UtCrtWA` (`OS` slot words, the window of new objects, the debug word of node 0, the TCB debug-pointer words) misses
the domain-schedule words `DomW`: the window lies in the source untyped, whose region misses the kernel-state block
(`KsOffA`), and the other three kinds are slot words, a node word and TCB words. The spec step keeps the schedule.

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.Stage3SchedWrA
import Fl4ProofsA64.P3.UtRtKeptA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`NdOKA` after a RAM creation** (module docstring). -/
theorem utRt_domA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s2 q : S} {a : A}
    {σ σ' : State Unit} {m : McState} {nt aligned z : U64} {len : Nat} {slot p sb fi : U64}
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s2 a σ m)
    (hx : slot ∈ OS) (hc : capA st s2 slot = .Untyped p sb fi false) (h1 : p.val ≤ aligned.val)
    (h2 : aligned.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s2 q (UtCrtWA st H OS s2 nt aligned z len)) (D : DomKeepA σ σ') :
    NdOKA (st := st) q σ' := by
  obtain ⟨-, -, hK1⟩ := J2.sys.sysl.sys.stz
  have ks := (hK1 slot hx p sb fi hc).2
  refine J2.domOK.keepS J2.sr.toSchedSRN D w.1 w.2.1 (fun b hb hd => w.mem_eq hb (fun h => ?_))
  rcases h with ⟨y, hy, y1, y2⟩ | ⟨-, h3, h4⟩ | e | ⟨t, ht, e⟩
  · exact J2.os_domA hy y1 y2 hd
  · unfold DomW at hd
    omega
  · have c0 : (0#u64 : U64).val = 0 := rfl
    have v := nodeAt_valSc (s := s2) J2.sr.ksFit (c := 0#u64) (o := layout.node.DEBUG_TCBS) (by decide)
      (by simp [layout.node.DEBUG_TCBS])
    have o : (layout.node.DEBUG_TCBS).val < 4288 := by simp [layout.node.DEBUG_TCBS]
    have e' : b = L.nodeAt s2 0#u64 layout.node.DEBUG_TCBS := e
    rw [e'] at hd
    unfold DomW at hd
    omega
  · have htZ : t ∈ Z.T := by rw [← J2.tcbs]; exact ht
    have hfit := (J2.sr.core.tcbs t htZ).fits
    have kk := J2.sr.tcb_ks htZ
    have v : (wa t 3584#u64).val = t.val + 3584 := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    unfold dpA at e
    rw [e] at hd
    unfold DomW at hd
    unfold ksSizeA at kk
    omega

/-- (record edit B2) **The IPI pair after a RAM creation** (module docstring). -/
theorem utRt_ipiA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s2 q : S} {a : A}
    {σ : State Unit} {m : McState} {nt aligned z : U64} {len : Nat} {slot p sb fi : U64}
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s2 a σ m)
    (hx : slot ∈ OS) (hc : capA st s2 slot = .Untyped p sb fi false) (h1 : p.val ≤ aligned.val)
    (h2 : aligned.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s2 q (UtCrtWA st H OS s2 nt aligned z len)) :
    Sched.SilentScheduleIpiA (st := st) q := by
  obtain ⟨hnodes, -⟩ := J2.sys.sysl.sys.stz.2.2 slot hx p sb fi hc
  have hH : HeapOK H := J2.sys.ent.heap
  refine J2.ipiKeepOf w (fun o ho h => ?_)
  obtain ⟨hv, hcl⟩ := J2.sr.toSchedSRN.ipi_val ho
  have hcpu := J2.sr.sch.cpuCs
  have nc := J2.sq.nodes _ hcpu
  have hnb := hnodes _ hcpu
  unfold LawfulStore.nodeBase at hnb
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J2.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have n0 := J2.sq.nodes 0#u64 h0
  have d88 : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
  have hv0 : (nwA st s2).val = (L.ksb s2).val + 223576 := by
    rw [nodeAt_val n0 d88, debug_val]
    unfold LawfulStore.nodeBase
    simp
  rcases h with h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩
  · exact J2.ipi_capwA ho (Or.inr ⟨h, id⟩)
  · omega
  · have := congrArg UScalar.val h
    omega
  · have hfit := hH.fits u .tcb hu
    simp only [HKind.bits] at hfit
    have hdpv : (dpA u).val = u.val + 3584 := by
      unfold dpA
      rw [wa_valP, show (3584#u64 : U64).val = 3584 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have ev := congrArg UScalar.val h
    have d := nc.disj u hu
    unfold LawfulStore.nodeBase at d
    omega

end

end

end Fl4ProofsA64.P3
