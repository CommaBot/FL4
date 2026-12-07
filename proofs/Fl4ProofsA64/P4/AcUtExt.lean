/-
P4 (DESIGN.md §9), S2b, AArch64: **the cap of a new object names only the object's extent** (`NewCapFacts`) for every
FL4 object type, the `ext` kinds (Stage-2 root, high window) and VCPUs included; the ASID pool type is excluded by the
decode (l4v `data_to_obj_type_ret_not_asid_pool`).

Premise: the extent `ptrRange oref (fl4ObjBitsApi ty bits)` is subject-labelled (from the Untyped cap's range and the
decode's `range_cover`).
-/
import Fl4ProofsA64.P4.AcUtCreate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem NewCapFacts.of_extent {ty : ApiObjectType} {bits : Nat} {dev : Bool} {oref : ObjRef}
    (hty : ty ≠ .archObject .asidPoolObj)
    (hext : ∀ o : Word, oref.toNat ≤ o.toNat → o.toNat < oref.toNat + 2 ^ fl4ObjBitsApi ty bits →
      aag.objAbs o = aag.subject) (hg : aag.subject ∈ aag.replyGrantLabels) : NewCapFacts aag ty bits dev oref where
  grant _ _ _ _ := hg
  obj o ho := by
    have hself : aag.objAbs oref = aag.subject := hext oref le_rfl (by have := Nat.two_pow_pos (fl4ObjBitsApi ty bits); omega)
    cases ty with
    | untyped => simp [defaultCap, objRefsAc, objRefs] at ho
    | capTableObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | tcbObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | endpointObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | notificationObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | schedContextObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | replyObject => simp [defaultCap, objRefsAc, objRefs] at ho; subst ho; exact hself
    | archObject a =>
      cases a with
      | smallPageObj =>
        simp only [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, ptrRange, Set.mem_setOf_eq] at ho
        exact hext o ho.1 (by simpa [fl4ObjBitsApi, objBitsApi, objBits, archKobjSize, defaultArchObject, pageBitsForSize] using ho.2)
      | largePageObj =>
        simp only [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, ptrRange, Set.mem_setOf_eq] at ho
        exact hext o ho.1 (by simpa [fl4ObjBitsApi, objBitsApi, objBits, archKobjSize, defaultArchObject, pageBitsForSize] using ho.2)
      | hugePageObj =>
        simp only [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, ptrRange, Set.mem_setOf_eq] at ho
        exact hext o ho.1 (by simpa [fl4ObjBitsApi, objBitsApi, objBits, archKobjSize, defaultArchObject, pageBitsForSize] using ho.2)
      | pageTableObj => simp [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, aobjRef, ArchCap.acapObj] at ho; subst ho; exact hself
      | vspaceObj => simp [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, aobjRef, ArchCap.acapObj] at ho; subst ho; exact hself
      | vcpuObj => simp [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, aobjRef, ArchCap.acapObj] at ho; subst ho; exact hself
      | asidPoolObj => exact absurd rfl hty
      | ext t =>
        cases t <;> simp [defaultCap, objRefsAc, archObjRefsAc, archDefaultCap, aobjRef, ArchCap.acapObj,
          ExtAObjectType.defaultCap] at ho <;> (subst ho; exact hself)
  untyped o ho := by
    cases ty with
    | untyped =>
      simp only [defaultCap, untypedRange, ptrRange, Set.mem_setOf_eq] at ho
      exact hext o ho.1 (by simpa [fl4ObjBitsApi, objBitsApi] using ho.2)
    | archObject a => cases a <;> simp [defaultCap, untypedRange, archDefaultCap] at ho <;> (rename_i t; cases t <;> simp [ExtAObjectType.defaultCap, untypedRange] at ho)
    | _ => simp [defaultCap, untypedRange] at ho
  irq := by
    cases ty with
    | archObject a => cases a <;> simp [defaultCap, capIrqsControlled]
    | _ => simp [defaultCap, capIrqsControlled]
  asid a h := by
    cases ty with
    | archObject aobj =>
      simp only [defaultCap, Cap.archObjectCap.injEq] at h
      subst h
      cases aobj with
      | asidPoolObj => exact absurd rfl hty
      | ext t => cases t <;> (ext x; simp [archDefaultCap, ExtAObjectType.defaultCap, acapAsid])
      | _ => ext x; simp [archDefaultCap, acapAsid]
    | _ => simp [defaultCap] at h

end

end Fl4ProofsA64.P4
