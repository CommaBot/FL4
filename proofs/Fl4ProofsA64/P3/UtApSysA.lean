/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the entry-invariant bundle `UtAsmSysInA`** from A64
P1's creation end (`S1aRtIn`) and the record before it. Discharged here: `HeapOK`, `OSOK` (`UtEnd.osok`), `UserOK`
(at `utUserA`), `VsTyR` (the table set grows by the new table pages, `VsTyR.mono`), the old-queue core and the six
`ap` fields. Left as hypotheses: A64 P1's top (`utRt_j7TopA`), the shapes of the grown sets, and that the creation
keeps or zeroes the reachable VSpace words (`vsk`, `hps`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApA
import Fl4ProofsA64.P3.UtAsmSysA
import Fl4ProofsA64.P3.UtFullSchedA
import Fl4ProofsA64.P1.MdbGrowO

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H1 H' : Heap} {Cs OS OS1 U0 Ac0 Vn Tn U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {N E0 Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {s s1 q : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m m' : Fl4SpecA64.McState} {ia ie lo hi : Nat} {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

theorem utRt_sysInA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E0 Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    (E : S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hH1 : H1 = H) (hp : 0 < aligned.val) (ram12 : nt.val = 12 → 0 < win.val → dev = false)
    (arm : ArmQIVAt st H Z.Cs OS ia ie s H' (s1aRtSlots OS1 dev nt us aligned win) Vn q)
    (ko : HeapKsOff H' (L.ksb s))
    (j7at : ∀ (Z'' : XSetsA) (σ'' : Fl4SpecA64.State Unit) (m'' : Fl4SpecA64.McState),
      UtJ7SplitA st Z Z'' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H' (s1aRtSlots OS1 dev nt us aligned win) q σ'' m'')
    (split : UtJ7SplitA st Z Z' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val)
    -- the grown sets
    (cs : Z'.Cs = Z.Cs) (tcbs : H'.tcbs = Z'.T) (scs : H'.scs = Z'.C) (pp : Z'.Pp = Z.Pp) (eQ : Z'.Q = Z.Q)
    (eR : Z'.R = Z.R)
    -- the new TCBs (for the old queue lists)
    (eT : H'.tcbs = Z.T ∪ Tn) (h0 : (0#u64 : U64) ∈ Z.Cs) (hd : ∀ t ∈ Tn, t ∉ Z.T) (ha : ∀ t ∈ Tn, TcbAddr t)
    (hn : ∀ c ∈ Z.Cs, ∀ t ∈ Tn, t.val + 2 ^ 12 ≤ L.nodeBase q c ∨ L.nodeBase q c + 4288 ≤ t.val)
    (hw : ∀ t ∈ Tn, L.mem q (affA t) = 0#u64 ∧ L.mem q (prioA t) = 0#u64 ∧ L.mem q (inqA t) = 0#u64)
    (core : SchedCoreA st Z.T Z.Cs q Z.Q Z.R)
    -- the reachable VSpace words
    (vsk : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s q) (hps : PoolSet st Pp q = PoolSet st Pp s) :
    UtAsmSysInA st ar nA Z Z' H H' OS (s1aRtSlots OS1 dev nt us aligned win) Vn (utUserA H' U) Pp
      (Tb ∪ UtSchedNewA nt us aligned win.val) Lv ia ie s q σ' m' slot p sb nt us aligned win.val
      (Tb := Tb) := by
  have kb : L.ksb q = L.ksb s := E.ksb
  have hH' := E.heapOK
  have hcol := J.j7
  obtain ⟨Pt, Ub, -, -, armc, -⟩ := hcol
  obtain ⟨Pt', Ub', -, -, armc', -⟩ := j7at Z' σ' m' split
  have A : SlotApA Z' H' (s1aRtSlots OS1 dev nt us aligned win) (L.ksb s) :=
    utRt_apA E hH1 J.ap armc.case.slot armc'.case.slot J.sys.ent.heap armc.vh J.ptH J.setsInH J.sys.ent.ksw split
      ram12
  have vs : VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ (Tb ∪ UtSchedNewA nt us aligned win.val) Lv q :=
    (utVsTyR_keepA J.sys.ent.vs kb vsk hps).mono (Set.empty_subset _) Set.subset_union_left
  have core' : SchedCoreA st H'.tcbs Z'.Cs q Z'.Q Z'.R := by
    rw [eT, cs, eQ, eR]
    exact utRt_schedCoreA core h0 hd ha hn hw
  exact
    { arm := arm
      ko := ko
      j7at := j7at
      split := split
      ksb := kb
      heapOK := hH'
      os := E.creation.osok E.kept hp
      user := by rw [cs]; exact utRt_userA J.sys.ent.user kb
      vs := vs
      cs := cs
      tcbs := tcbs
      scs := scs
      pp := pp
      tb := Set.subset_union_left
      s1New := fun x _ h => Or.inr h
      core := core'
      sca := A.sca
      irqSt := by rw [kb]; exact A.irqSt
      vcAl := A.vcAl
      vc := A.vc
      vsAp := by rw [kb]; exact A.vs
      ext := A.ext }

end

end Fl4ProofsA64.P3
