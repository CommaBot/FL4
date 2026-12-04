/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the entry-invariant side of the record after a
creation**: `sys.ent`, `sys.sysl`, `SymL`, `poolOff`, `sq`, `tcbs`, `scs`, `ap`, `pp`, `s1`, `ko`, `j7`, `vsOk`. A64
P1's creation top (`utRt_j7TopA`: `ArmQIVAt`, `HeapKsOff`, the `J7A` hook) supplies the invariants; what is left in
`UtAsmSysInA` the assembly supplies. `Ac` and the table set `Tb` of the grown record are new ones. `j5` is
`utRt_j5A`.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P3.UtFullSqA
import Fl4ProofsA64.P3.UtVsOkJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' Vn U Ac Pp Tb Tb' : Set U64}
  {Lv Lv' : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {J5 : JSlotA S} {s s' : S} {a : A}
  {σ σ' : State Unit} {m m' : McState} {slot p sb nt us aligned : U64} {win : Nat}

/-- The creation's side of these fields. -/
structure UtAsmSysInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (nA : U64)
    (Z Z' : XSetsA) (H H' : Heap) (OS OS' Vn U Pp Tb' : Set U64) (Lv' : U64 → Nat) (ia ie : Nat) (s s' : S)
    (σ' : State Unit) (m' : McState) (slot p sb nt us aligned : U64) (win : Nat) : Prop where
  /- A64 P1's creation top -/
  arm : ArmQIVAt st H Z.Cs OS ia ie s H' OS' Vn s'
  ko : HeapKsOff H' (L.ksb s)
  j7at : ∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
    UtJ7SplitA st Z Z'' OS' s s' slot p sb nt us aligned win → J7A st (J7R2A st ar nA) Z'' H' OS' s' σ'' m''
  split : UtJ7SplitA st Z Z' OS' s s' slot p sb nt us aligned win
  ksb : L.ksb s' = L.ksb s
  /- the rest of the entry invariant -/
  heapOK : HeapOK H'
  os : OSOK H'.tcbs H'.omega H'.frame OS'
  user : Fl4ProofsA64.P1.UserOK st H'.tcbs Z'.Cs H'.omega H' U s'
  vs : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb' Lv' s'
  /- the grown sets -/
  cs : Z'.Cs = Z.Cs
  tcbs : H'.tcbs = Z'.T
  scs : H'.scs = Z'.C
  pp : Z'.Pp = Z.Pp
  tb : Tb ⊆ Tb'
  s1New : ∀ x ∈ Z'.S1, x ∈ UtSchedNewA nt us aligned win → x ∈ Tb'
  /-- the old queue lists over the grown TCBs (`utRt_schedCoreA`). -/
  core : SchedCoreA st H'.tcbs Z'.Cs s' Z'.Q Z'.R
  /- slot apartness -/
  sca : ScApart H'.scs H'.scBits OS'
  irqSt : IrqStApart OS' (L.ksb s')
  vcAl : ∀ v ∈ Z'.V, Aligned v
  vc : ∀ v ∈ Z'.V, ∀ b, (b = v ∨ b = wa v 24#u64) → ¬ InOS OS' b ∧ ¬ W7.TLow H'.tcbs b
  vsAp : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → ¬ InOS OS' b ∧ ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val
  ext : ∀ b, ExtFootE Z'.X Z'.Y Z'.T2 b → ¬ InOS OS' b ∧ ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val

/-- The entry-invariant side of the grown record, at the new block set `Ac'`. -/
structure UtAsmSysOutA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (nA : U64) (Z' : XSetsA)
    (H' : Heap) (OS' U Ac' Pp Tb' : Set U64) (Lv' : U64 → Nat) (ia ie : Nat) (s' : S) (σ' : State Unit)
    (m' : McState) : Prop where
  sys : SysInvA st H' Z'.Cs OS' U Ac' Pp Tb' Lv' ia ie s'
  symL : SymL st H' Z'.Cs s'
  poolOff : PoolOff st H' Z'.Cs OS' s'
  sq : SchedQueuesInv st H'.tcbs Z'.Cs H'.omega H' s' Z'.Q Z'.R
  tcbs : H'.tcbs = Z'.T
  scs : H'.scs = Z'.C
  ap : SlotApA Z' H' OS' (L.ksb s')
  pp : Z'.Pp = Pp
  s1 : Z'.S1 ⊆ Tb'
  ko : HeapKsOff H' (L.ksb s')
  j7 : J7A st (J7R2A st ar nA) Z' H' OS' s' σ' m'
  vsOk : UtVsOkA st H' OS' Z'.V Pp Tb' Lv' s'

theorem utRt_asmSysA {U0 : Set U64}
    (J : JStage3A st AR Z H OS U0 Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    (K : UtAsmSysInA st ar nA Z Z' H H' OS OS' Vn U Pp Tb' Lv' ia ie s s' σ' m' slot p sb nt us aligned win
      (Tb := Tb)) :
    ∃ Ac', UtAsmSysOutA st ar nA Z' H' OS' U Ac' Pp Tb' Lv' ia ie s' σ' m' := by
  obtain ⟨sysl, symL, ⟨Ac', blk⟩, -, -, poolOff, -⟩ := K.arm
  obtain ⟨⟨Q0, R0, h0⟩, bound, xinv, scsok, sg⟩ := blk
  have j7 := K.j7at Z' σ' m' K.split
  have sq : SchedQueuesInv st H'.tcbs Z'.Cs H'.omega H' s' Z'.Q Z'.R := by
    rw [← K.cs] at h0
    exact utRt_sqA K.core h0
  refine ⟨Ac', ?_⟩
  exact
    { sys :=
        { ent := ⟨K.heapOK, ⟨⟨_, _, sq⟩, bound, K.cs.symm ▸ xinv, sg, scsok⟩, K.os, K.user, K.vs,
            K.ksb.symm ▸ J.sys.ent.ksw⟩
          sysl := K.cs.symm ▸ sysl }
      symL := K.cs.symm ▸ symL
      poolOff := K.cs.symm ▸ poolOff J.poolOff
      sq := sq
      tcbs := K.tcbs
      scs := K.scs
      ap := ⟨K.sca, K.irqSt, K.vcAl, K.vc, K.vsAp, K.ext⟩
      pp := K.pp.trans J.pp
      s1 := fun x hx => by
        rcases K.split.s1 x hx with ⟨old, -⟩ | new
        · exact K.tb (J.s1 old)
        · exact K.s1New x hx new
      ko := K.ksb.symm ▸ K.ko
      j7 := j7
      vsOk := utVsOk_of_J7A j7 K.vs }

end

end Fl4ProofsA64.P3
