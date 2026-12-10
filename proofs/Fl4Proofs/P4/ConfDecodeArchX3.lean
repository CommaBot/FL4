/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, the paging-structure decoders and `archDecodeInvocation`**
(l4v `arch_decode_invocation_reads_respects`).

PT / PD / PDPT map decode takes the PML4 cap's address space (`xda_root`), walks to the slot and reads the entry (the subject's tables).
Their unmap decode asks `isFinalCap`, a scan of **every** slot: **[S] `FinalAgree`** (finality of a cap held in a readable slot is the same
in both runs, as for the TCB decoders), asked only for those three unmap invocations (`UnmapDecode`). `archDecodeInvocation_sim` covers every `ArchCap`: VCPU and EPT caps fail in the model, PML4 and TDX
control caps throw. Premises: `PasRefined` in both runs, `RootAlignedA`, `VsAligned`, the invoked cap held in a subject slot, extra caps
held (`HeldEx`), [S] `FinalAgree`, [S] the user PML4 index of a mapped frame cap. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeArchX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The unmap arms: finality of the invoked cap, then the invocation. -/
theorem xda_final (aag : PASX L) {s t : State DetExt} (hfin : FinalAgree aag s t) {cte : CslotPtr} {c : Cap}
    (hown : aag.objAbs cte.1 = aag.subject) (hcs : capsOfState s cte = some c) (inv : ArchInvocation) :
    NdSimE (do
      let final ← NonDetE.liftE <| isFinalCap c
      NonDetE.unlessE final <| NonDetE.throwError .revokeFirst
      NonDetE.returnOk inv : SEMonad DetExt ArchInvocation) s t := by
  have e : NdSim (isFinalCap c : SMonad DetExt Bool) s t := by
    unfold isFinalCap
    refine xdb_gets ?_
    rw [decide_eq_decide]
    exact hfin cte c (canRead_of_owned hown) hcs
  refine NdSimE.bind (NdSimE.liftE e) (fun _ _ => ?_)
  xnd_unless
  exact NdSimE.returnOk _ s t

theorem decodePageTableInvocation_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data)
    (hfin : invocationType label = .archInvocationLabel .x64PageTableUnmap → FinalAgree aag s t)
    (args : List Data) {cte : CslotPtr} (cap : ArchCap) {ex : List (Cap × CslotPtr)} (hex : HeldEx aag s ex)
    (hown : aag.objAbs cte.1 = aag.subject) (hcs : capsOfState s cte = some (.archObjectCap cap)) :
    NdSimE (decodePageTableInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePageTableInvocation
  cases cap with
  | pageTableCap p md =>
    refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ =>
      NdSimE.ite (fun hl => xda_final aag (hfin hl) hown hcs _) (fun _ => NdSimE.throwError _ s t))
    have m0 : (the ex[0]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 0 hbig.2
    dsimp only
    xnd_when
    xnd_ret
    cases hc : (the ex[0]? : Cap × CslotPtr).1 <;> first | exact xda_throwBind _ _ | skip
    rename_i ac
    cases ac <;> first | exact xda_throwBind _ _ | skip
    rename_i pm masid
    cases masid with
    | none => exact xda_throwBind _ _
    | some asid =>
      have ha : aag.asidAbs asid = aag.subject := hex.pml4_asid hp m0 hc
      xnd_sub
      refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ hw => ?_)
      have hu := userPml4_of_le (whenE_throw_ok hw).1
      refine xda_root aag hp hra hI hA ha pm (fun hv => ?_)
      refine NdSimE.bind (xda_lef _ (lookupPdSlot_sim aag l hp hI hA hal hv _ hu)) (fun slot hs => ?_)
      obtain ⟨-, hwk⟩ := lookupPdSlot_walk hp hal hv hu (xda_lef_ok hs)
      obtain ⟨tt, hse, hwt⟩ := hwk slot rfl
      subst hse
      have hk := xcl_kheap hI hA (p := tt) (Or.inl (canRead_of_owned hwt.own))
      refine NdSimE.bind (NdSimE.liftE (NdSim.getPde_at hwt.al (idx_lt _ _) hk)) (fun _ _ => ?_)
      xnd_unless
      xnd_ret
      xnd_ret
      exact NdSimE.returnOk _ s t
  | _ => exact NdSimE.liftE (NdSim.fail s t)

theorem decodePageDirectoryInvocation_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data)
    (hfin : invocationType label = .archInvocationLabel .x64PageDirectoryUnmap → FinalAgree aag s t)
    (args : List Data) {cte : CslotPtr} (cap : ArchCap) {ex : List (Cap × CslotPtr)} (hex : HeldEx aag s ex)
    (hown : aag.objAbs cte.1 = aag.subject) (hcs : capsOfState s cte = some (.archObjectCap cap)) :
    NdSimE (decodePageDirectoryInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePageDirectoryInvocation
  cases cap with
  | pageDirectoryCap p md =>
    refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ =>
      NdSimE.ite (fun hl => xda_final aag (hfin hl) hown hcs _) (fun _ => NdSimE.throwError _ s t))
    have m0 : (the ex[0]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 0 hbig.2
    dsimp only
    xnd_when
    xnd_ret
    cases hc : (the ex[0]? : Cap × CslotPtr).1 <;> first | exact xda_throwBind _ _ | skip
    rename_i ac
    cases ac <;> first | exact xda_throwBind _ _ | skip
    rename_i pm masid
    cases masid with
    | none => exact xda_throwBind _ _
    | some asid =>
      have ha : aag.asidAbs asid = aag.subject := hex.pml4_asid hp m0 hc
      xnd_sub
      refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s t) (fun _ hw => ?_)
      have hu := userPml4_of_le (whenE_throw_ok hw).1
      refine xda_root aag hp hra hI hA ha pm (fun hv => ?_)
      refine NdSimE.bind (xda_lef _ (lookupPdptSlot_sim aag l hI hA hv _)) (fun slot hs => ?_)
      obtain ⟨-, hwk⟩ := lookupPdptSlot_walk hp hal hv hu (xda_lef_ok hs)
      obtain ⟨tt, hse, hwt⟩ := hwk slot rfl
      subst hse
      have hk := xcl_kheap hI hA (p := tt) (Or.inl (canRead_of_owned hwt.own))
      refine NdSimE.bind (NdSimE.liftE (NdSim.getPdpte_at hwt.al (idx_lt _ _) hk)) (fun _ _ => ?_)
      xnd_unless
      xnd_ret
      xnd_ret
      exact NdSimE.returnOk _ s t
  | _ => exact NdSimE.liftE (NdSim.fail s t)

theorem decodePdptInvocation_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (label : Data)
    (hfin : invocationType label = .archInvocationLabel .x64PDPTUnmap → FinalAgree aag s t)
    (args : List Data) {cte : CslotPtr} (cap : ArchCap) {ex : List (Cap × CslotPtr)} (hex : HeldEx aag s ex)
    (hown : aag.objAbs cte.1 = aag.subject) (hcs : capsOfState s cte = some (.archObjectCap cap)) :
    NdSimE (decodePdptInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) s t := by
  unfold decodePdptInvocation
  cases cap with
  | pdPointerTableCap p md =>
    refine NdSimE.ite (fun _ => NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.throwError _ s t)) (fun _ =>
      NdSimE.ite (fun hl => xda_final aag (hfin hl) hown hcs _) (fun _ => NdSimE.throwError _ s t))
    have m0 : (the ex[0]? : Cap × CslotPtr) ∈ ex := the_getElem_mem ex 0 hbig.2
    dsimp only
    xnd_when
    xnd_ret
    cases hc : (the ex[0]? : Cap × CslotPtr).1 <;> first | exact xda_throwBind _ _ | skip
    rename_i ac
    cases ac <;> first | exact xda_throwBind _ _ | skip
    rename_i pm masid
    cases masid with
    | none => exact xda_throwBind _ _
    | some asid =>
      have ha : aag.asidAbs asid = aag.subject := hex.pml4_asid hp m0 hc
      xnd_sub
      xnd_when
      refine xda_root aag hp hra hI hA ha pm (fun hv => ?_)
      xnd_sub
      have hk := xcl_kheap hI hA (p := pm) (Or.inl (canRead_of_owned hv.own))
      unfold lookupPml4Slot getPml4Index
      refine NdSimE.bind (NdSimE.liftE (NdSim.getPml4e_at hv.al (idx_lt _ _) hk)) (fun _ _ => ?_)
      xnd_unless
      xnd_ret
      xnd_ret
      exact NdSimE.returnOk _ s t
  | _ => exact NdSimE.liftE (NdSim.fail s t)

/-- The arch decodes that ask `isFinalCap`: the unmap invocations of the three paging structures. -/
def UnmapDecode (label : Data) : ArchCap → Prop
  | .pageTableCap _ _ => invocationType label = .archInvocationLabel .x64PageTableUnmap
  | .pageDirectoryCap _ _ => invocationType label = .archInvocationLabel .x64PageDirectoryUnmap
  | .pdPointerTableCap _ _ => invocationType label = .archInvocationLabel .x64PDPTUnmap
  | _ => False

/-- **`arch_decode_invocation_reads_respects`**. -/
theorem archDecodeInvocation_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hpt : PasRefined aag t)
    (hra : RootAlignedA s) (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (label : Data) (args : List Data) (xs : CapRef) {cte : CslotPtr} (cap : ArchCap) (hfin : UnmapDecode label cap → FinalAgree aag s t)
    {ex : List (Cap × CslotPtr)} (hex : HeldEx aag s ex) (hown : aag.objAbs cte.1 = aag.subject)
    (hcs : capsOfState s cte = some (.archObjectCap cap))
    (hvu : ∀ a v, pageMapped cap = some (a, v) → UserPml4 (ucast 9 (getPml4Index v))) :
    NdSimE (archDecodeInvocation label args xs cte cap ex : SEMonad DetExt ArchInvocation) s t := by
  cases cap with
  | pdPointerTableCap p md => exact decodePdptInvocation_sim aag hp hra hI hA label hfin args _ hex hown hcs
  | pageDirectoryCap p md => exact decodePageDirectoryInvocation_sim aag hp hra hal hI hA label hfin args _ hex hown hcs
  | pageTableCap p md => exact decodePageTableInvocation_sim aag hp hra hal hI hA label hfin args _ hex hown hcs
  | pageCap d b R mt sz md => exact decodePageInvocation_sim aag hp hra hal hI hA label args cte _ hex hvu
  | asidControlCap => exact decodeAsidControl_sim aag l hp hpt hI hA label args xs cte hown hcs hex
  | asidPoolCap p base => exact decodeAsidPool_sim aag hp hI hA label args xs cte ex hown hcs
  | ioPortCap f lst o => exact decodePortInvocation_sim label args (.ioPortCap f lst o)
  | ioPortControlCap =>
    exact decodeIoportControlInvocation_sim aag l hp hI hA label args cte .ioPortControlCap hown hcs (fun c hc => by
      obtain ⟨ce, hm, rfl⟩ := List.mem_map.mp hc
      exact hex.cnode hp hm)
  | pml4Cap _ _ => exact NdSimE.throwError _ s t
  | tdxControlCap => exact NdSimE.throwError _ s t
  | _ => exact NdSimE.liftE (NdSim.fail s t)

end

end Fl4Proofs.P4
