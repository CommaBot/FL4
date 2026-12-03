/-
P1 (aarch64, A64-P1 completion, stage 1): **a liveness-dropping step with an exempt set of objects**.

MdbDfM's `DM p` lets one object become live; a step that binds two objects needs both exempt. `SysL.dfE` is
`SysL.dfMDO` with the exempt set `E`: every object of `E` is named by an `OS` slot at the step's start.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac : Set U64} {ia ie : Nat}

/-- **A step that lets only the objects of `E` become live** (MdbDfM's `DMD` with a set for `p`). -/
structure DME (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (E : U64 → Prop) (s s' : S) :
    Prop where
  w : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s'
  lv : ∀ q, ¬ E q → LiveQ st H Cs s' q → LiveQ st H Cs s q
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

set_option maxHeartbeats 1000000 in
/-- **A `DME E` step keeps `SysL ∧ SymL`** when every object of `E` is named. -/
theorem SysL.dfE {Xq : Set U64} {E : U64 → Prop} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hSA : ScApart H.scs H.scBits OS) (hp : ∀ q k, E q → H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (B : SysL st H Cs OS ia ie s) (d : DME st H Cs E s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have k : OSKeep st OS s s' :=
    OSKeep.of_kwd7 hO q hSg.sub hSA (fun _ he => he) (K8.FootD.to7 d.w)
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) hH hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (hw.elim kw8_hw dbgw_hw) y0 hy0 p b i hc) u,
      CoverA.keepO hC k d.w.1⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun q k' hq hl _ => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k), FrOff.ks d.w.1 (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, B.ipc.keep (IbK.of_footDX h d.w)⟩, d.sym⟩
  by_cases e : E q
  · obtain ⟨x, hx, hn⟩ := hp q k' e hq
    exact Or.inr ⟨x, hx, by rw [k.capA hx]; exact hn⟩
  · exact Or.inl ⟨hq, d.lv q e hl⟩

end Fl4ProofsA64.P1.W7.R.ST
