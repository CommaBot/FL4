/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, frames** (l4v `decode_page_invocation_reads_respects`).

`pageMap` decode takes the address space of the PML4 cap (its ASID is the subject's: from the held cap), checks that it is the one the ASID
table names (`RootAlignedA` makes it a walk root) and builds the entries (`ConfDecodeVsX`). Unmap and get-address read nothing. Premises:
`PasRefined`, `RootAlignedA`, `VsAligned`, extra caps held (`HeldEx`), and [S] a mapped frame cap's address has a user PML4 index
(`VaBound`, as on the integrity side). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeVsX
import Fl4Proofs.P4.AcVsDecTab

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The address space named by a PML4 cap in the extra caps: the walk's root, the same in both runs. -/
theorem xda_root (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {asid : Asid} (ha : aag.asidAbs asid = aag.subject) (vspace : ObjRef) {β : Type}
    {k : SEMonad DetExt β} (hk : WalkAt aag s vspace → NdSimE k s t) :
    NdSimE (do
      let vspace' ← lookupErrorOnFailure false <| findVspaceForAsid asid
      NonDetE.whenE (vspace' ≠ vspace) <| NonDetE.throwError (.invalidCapability 1)
      k : SEMonad DetExt β) s t := by
  refine NdSimE.bind (xda_lef _ (findVspaceForAsid_sim aag hp hI hA ha)) (fun v' hv => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ hw => hk ?_)
  have e : v' = vspace := not_not.mp (whenE_throw_ok hw).1
  exact e ▸ (findVspaceForAsid_walk hp hra ha (xda_lef_ok hv)).2 v' rfl

/-- The ASID of a PML4 cap among the held extra caps is the subject's. -/
theorem HeldEx.pml4_asid {aag : PASX L} {s : State DetExt} (hp : PasRefined aag s) {ex : List (Cap × CslotPtr)}
    (h : HeldEx aag s ex) {c : Cap × CslotPtr} (hc : c ∈ ex) {r : ObjRef} {a : Asid}
    (e : c.1 = .archObjectCap (.pml4Cap r (some a))) : aag.asidAbs a = aag.subject := by
  obtain ⟨hown, hcs⟩ := h c hc
  rw [e] at hcs
  exact asid_of_slot hp hcs hown rfl

theorem decodePageInvocation_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data) (args : List Data)
    (cte : CslotPtr) (cap : ArchCap) {ex : List (Cap × CslotPtr)} (hex : HeldEx aag s ex)
    (hvu : ∀ a v, pageMapped cap = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))) :
    NdSimE (decodePageInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePageInvocation
  cases cap with
  | pageCap dev p R mapType pgsz md =>
    refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ =>
      NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ =>
        NdSimE.ite (fun _ => NdSimE.returnOk _ s t) (fun _ => NdSimE.throwError _ s t)))
    have m0 : (the ex[0]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 0 hbig.2
    dsimp only
    cases hc : (the ex[0]? : Cap × CslotPtr).1 <;> first | exact xda_throwBind _ _ | skip
    rename_i ac
    cases ac <;> first | exact xda_throwBind _ _ | skip
    rename_i pm masid
    cases masid with
    | none => exact xda_throwBind _ _
    | some asid =>
      have ha : aag.asidAbs asid = aag.subject := hex.pml4_asid hp m0 hc
      xnd_sub
      have go : ∀ vaddr : VSpaceRef, UserPml4 (ucast 9 (getPml4Index vaddr)) → ∀ (R' : VMRights) (attr : VMAttributes),
          NdSimE (do
            let vspace' ← lookupErrorOnFailure false <| findVspaceForAsid asid
            NonDetE.whenE (vspace' ≠ pm) <| NonDetE.throwError (.invalidCapability 1)
            let vmRights ← NonDetE.returnOk R'
            checkVpAlignment pgsz vaddr
            let entries ← createMappingEntries (addrFromPPtr p) vaddr pgsz vmRights attr pm
            ensureSafeMapping entries
            NonDetE.returnOk <| .invokePage <| .pageMap
              (.archObjectCap <| .pageCap dev p R .vmVSpaceMap pgsz (some (asid, vaddr))) cte entries pm :
              SEMonad DetExt ArchInvocation) s t := fun vaddr hu R' attr => by
        refine xda_root aag hp hra hI hA ha pm (fun hv => ?_)
        xnd_sub
        refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s t) (fun _ _ => ?_)
        exact xda_entries aag hp hal hI hA _ pgsz R' attr hv hu (fun _ => NdSimE.returnOk _ s t)
      cases md with
      | some m =>
        obtain ⟨asid', vaddr'⟩ := m
        xnd_when
        xnd_when
        refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ hw => ?_)
        have e : vaddr' = (the args[0]? : Word) := not_not.mp (whenE_throw_ok hw).1
        exact go _ (e ▸ hvu asid' vaddr' rfl) _ _
      | none =>
        xnd_sub
        refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ hw => ?_)
        exact go _ (userPml4_of_le fun h => (whenE_throw_ok hw).1 (Or.inl h)) _ _
  | _ => exact NdSimE.liftE (NdSim.fail s t)

end

end Fl4Proofs.P4
