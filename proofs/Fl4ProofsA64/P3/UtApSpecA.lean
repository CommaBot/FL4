/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the spec-side bundle `UtAsmSpecInA`** at an outcome of
the spec's retype body, from the record before it (`utRtBody_invA`, `utRtBody_globA`, `utRtBody_umA`). Discharged
here: `th`, `cs`, `idleThreadOf`, `kheapNone`, `um`, `cdt`, `tcb`, `asid`. Left as hypotheses: the idle node words,
the new original caps and the CNodes.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmSpecA
import Fl4ProofsA64.P3.UtRtCapsA
import Fl4ProofsA64.P3.UtRtGlobA
import Fl4ProofsA64.P3.UtRtUmA
import Fl4ProofsA64.P3.UtRtSchedA
import Fl4ProofsA64.P3.UtRtPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState}
  {nt us aligned : U64} {win : Nat} {G' : MdbGhostA} {Tn Cn Vn : Set U64}
  {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr}
  {dev : Bool} {r : Unit × State Unit}

theorem utRt_specInA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1)
    {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS)) {capS : Cap}
    (hcapS : csS srcSlot.2 = some capS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    -- the new addresses lie in the window and are off the old typed heap
    (hwin : ∀ q : U64, specPtr q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t → t ≠ .untyped →
      aligned.val ≤ q.val ∧ q.val < aligned.val + win * 2 ^ (zA nt.val us).val ∧ nt.val ≠ 0)
    (hfree : ∀ q, UtNewA false nt us aligned win q → Z.th q = none)
    (hnewTcb : ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t, t ≠ .untyped →
      (∃ y, defaultObject t dev objSz σ.curDomain = .tcb y) →
      utRtThA Z.th false nt us aligned win (fl4Ptr q) = some .tcb)
    -- not discharged here
    (idleW : ∀ c ∈ Z.Cs, ∀ o : U64, (o = layout.node.IDLE_THREAD ∨ o = layout.node.IDLE_SC) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o))
    (orig : ∀ sl, r.2.isOriginalCap sl = true →
      (σ.isOriginalCap sl = true ∧ specCapAtA r.2 sl = specCapAtA σ sl) ∨
        ((∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → sl.1 ≠ specPtr q) ∧
          AbsSlotA (utRtThA Z.th false nt us aligned win) sl ∧ specCapAtA r.2 sl ≠ some .nullCap))
    (cnode : ∀ q rr cs, r.2.kheap q = some (.cnode rr cs) → wellFormedCnodeN rr cs →
      (∃ cs0, σ.kheap q = some (.cnode rr cs0) ∧ wellFormedCnodeN rr cs0) ∨
        utRtThA Z.th false nt us aligned win (fl4Ptr q) = some (.cnode rr)) :
    UtAsmSpecInA st Z (utRtZA Z G' nt us aligned win Tn Cn Vn) OS s s' σ r.2 m (utRtMA m Tn) nt us aligned win := by
  obtain ⟨-, hcn, hnew, hoth, hcdt, -, -⟩ := utRtBody_invA hr hS hcapS hSa hd
  have G := utRtBody_globA hr
  have um := utRtBody_umA hr
  -- a free address holds no object, so no CNode
  have notFree : ∀ (o : ObjRef) (sz : Nat) (cn : CnodeContents), σ.kheap o = some (.cnode sz cn) →
      ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → o ≠ specPtr q := by
    intro o sz cn h q hq e
    rw [e, J.specFree.heap q hq] at h
    cases h
  -- off the new objects an outcome's non-CNode object, and its absence, are the old ones
  have srcNe : ∀ o, o ≠ srcSlot.1 → ∀ u : Cap,
      (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some u)))).kheap o = σ.kheap o := by
    intro o h u
    exact Function.update_of_ne h _ _
  refine
    { th := fun q k h => ?_
      cs := rfl
      idleThreadOf := rfl
      idleW := idleW
      kheapNone := fun q h hw => ?_
      um := fun w h => by rw [um]; exact h
      cdt := fun c d h => ?_
      orig := orig
      cnode := cnode
      tcb := fun q y h => ?_
      asid := G.asid
      vcur := G.vcur }
  · show utRtThA Z.th false nt us aligned win q = some k
    rw [utRtTh_oldA (fun c => by rw [hfree q c] at h; cases h)]
    exact h
  · have off : t = .untyped ∨ specPtr q ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
      by_cases g : t = .untyped
      · exact Or.inl g
      refine Or.inr (fun mem => ?_)
      obtain ⟨a1, a2, a3⟩ := hwin q mem g
      exact a3 (hw a1 a2)
    have ne : specPtr q ≠ srcSlot.1 := fun e => by
      rw [e, hS] at h
      cases h
    rw [hoth _ off (fun sz cn k => by rw [srcNe _ ne, h] at k; cases k), srcNe _ ne]
    exact h
  · rw [hcdt c] at h
    split at h
    · rename_i mem
      obtain rfl := Option.some.inj h
      obtain ⟨⟨sz, cn, k⟩, -⟩ := hd c mem
      exact Or.inr (fun q hq => ⟨notFree _ _ _ k q hq, notFree _ _ _ hS q hq⟩)
    · exact Or.inl h
  · by_cases g : t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
    · rw [hnew g.1 q g.2] at h
      exact Or.inr (hnewTcb q g.2 g.1 ⟨y, Option.some.inj h⟩)
    have off : t = .untyped ∨ q ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
      by_cases e : t = .untyped
      · exact Or.inl e
      · exact Or.inr fun mem => g ⟨e, mem⟩
    refine Or.inl ?_
    by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap dev base (bitsOf capS)
          (unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz - base))))))).kheap q =
        some (.cnode sz cn)
    · obtain ⟨sz, cn, k⟩ := c
      rw [(hcn q sz cn off k).1] at h
      cases h
    have e := hoth q off (fun sz cn k => c ⟨sz, cn, k⟩)
    rw [e] at h
    have ne : q ≠ srcSlot.1 := fun eq => c ⟨rS, _, by
      rw [eq]
      exact Function.update_self _ _ _⟩
    rw [srcNe _ ne] at h
    exact ⟨y, h⟩

end

end

end Fl4ProofsA64.P3
