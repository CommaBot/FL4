/-
P3 (line mmuAD, gen 42b38): **the EPT map / unmap invocations through FL4's dispatcher at `VmEptState`, every arm**
— the Architect's ruling (2026-11-29 04:55Z) item 2: FL4's `syscall::decode_invocation` (syscall.rs: the `Cap::Ept`
arm to `ept::decode`, ept.rs l. 236-315; a `Frame` cap's `vspace::decode_frame`, vspace.rs l. 495: `X86PageMapEPT` to
`ept::map_frame`, l. 500-507: `X86PageUnmap` of an EPT-mapped frame) against the extended decoder
`fl4DecodeInvocationV` (Fl4Spec/Ext/VirtDispatch: `decodeEptInvocation`, `decodePageMapEpt`, the EPT-mapped
`X86PageUnmap` arm), then the spec's restart and `performEptInvocation`.

* **`EptInvPost`**: either FL4 returned an error with its store and arch state unchanged (so `VmEptState` is kept as
  it was) and the extended decoder's single outcome is a related error (`ErrRel`), or FL4 returned `Ok ()`, the
  extended decoder decodes an EPT invocation `.ept inv` (`DecOut`), the spec's restart then `performEptInvocation inv`
  has the single outcome `σ'`, and `VmEptState` (same sets) holds at FL4's state after and `σ'`.
* **`VmEptState.eptDecode`**: an invoked `Ept ptr level m asid va` cap in a CNode slot, any label, length and
  extra caps (spec arguments by `VArgs`, the first extra cap by `ExtraSRel`): the arms that read no guest table
  (P3/JAtZV3EptE's **`JAtZB.eptErr`**: level 0, neither label, a non-final unmap, the map's truncation / mapped
  arms), the map's guest-address bound (P3/JAtZV3EptG's **`eptGpaE`**), the final unmap (P3/EptTableUnmapV's
  `eptTableUnmap_decode_vmEpt`) and the map past the bound (P3/EptTableMapV's `eptTableMap_decode_vmEpt`, its own
  error outcomes included).
* **`VmEptState.frameEptDecode`**: an invoked `Frame` cap at `X86PageMapEPT`: P3/EptFrameMapTop's
  `frameMapErr_decode` (truncation, the guest-address bound, a mapped frame) or `eptFrameMap_decode_vmEpt` (its own
  error outcomes included); the cap's rights in 1 … 3 from the base's CNode relation (`CapAbs`, as
  P3/EptFrameUnmap's `frameUnmapSlot`).
* **`VmEptState.frameUnmapDecode`**: an EPT-mapped `Frame` cap at `X86PageUnmap`: P3/EptFrameUnmap's
  `eptFrameUnmap_decode_vmEpt` in `EptInvPost`'s form.

* **`VmEptState.poolAssignDecode`** (gen 42b39, the Architect's ruling 2026-11-29 05:17Z item 2): an invoked
  `AsidPool` cap at `X86ASIDPoolAssign` whose first extra cap is an unmapped level-0 `Ept` cap of a CNode slot, through
  the dispatcher (`syscall::decode_invocation`'s `AsidPool` arm is `vspace::decode`): P3/EptAssignV's
  `eptAssign_decode_vmEpt` (which reuses P3/EptAssign's `EptCore.assignE`) in `EptInvPost`'s form (`VsErrRel` is
  `ErrRel`; `EptAssignSpec` is the restart-then-perform clause). This completes the EPT syscall suite at the
  dispatcher.

Gen 42b38 also generalises in place (proof moves, old statements unchanged, their corollaries):
`JAtZV3.eptErrJ` → `JAtZB.eptErr` (it read only the base's relation), `JAtZV3.eptGpaJ` → `eptGpaE` (it read no
invariant). Nothing routes through `JAtZV3`.

Named premises: `ArchRefines arI AR` [P] (the unmaps, as P3/EptUnmapRel), `ZvVirtAgree arI` [P] (the frame map, as
P3/EptFrameMapV), both existing; the pool assign has none. No new premise. No `sorry`; only the three standard axioms. New file.
-/
import Fl4Proofs.P3.EptFrameMapTop
import Fl4Proofs.P3.EptFrameUnmap
import Fl4Proofs.P3.EptAssignV
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The post of an EPT invocation at FL4's dispatcher** (module docstring). -/
def EptInvPost (arI : machine.Arch A) (V X : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets)
    (H : P1.Heap) (Cs Ac : Set U64) (D : Set U64) (σ : Fl4Spec.State Unit)
    (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV) (s : S) (a : A)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e e', res = (.Err e, s, a) ∧ ErrRel e e' ∧ m.run σ = ({(.error e', σ)}, False)) ∨
  (res.1 = .Ok () ∧ ∃ (inv : Fl4Spec.EptInvocation) (σ' : Fl4Spec.State Unit), DecOut m σ (.ept inv) ∧
    (Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ => Fl4Spec.performEptInvocation inv) σ =
      ({((), σ')}, False) ∧
    ∃ Lst' : U64 → List U64, VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D res.2.1 res.2.2 σ')

/-- `ExtraSRel`'s null flag, as the error arms read it. -/
theorem ExtraSRel.nil_iff {th : TypedHeap} {mem : U64 → U64} {x0 : U64} {ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (h : ExtraSRel th mem x0 ec) : (x0 = 0#u64 → ec = []) ∧ (x0 ≠ 0#u64 → ec ≠ []) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, ps, rs, idxs, rest, -, -, -, h2⟩
  · exact ⟨fun _ => h2, fun h => absurd h1 h⟩
  · exact ⟨fun h => absurd h h1, fun _ => by rw [h2]; exact List.cons_ne_nil _ _⟩

/-- `ExtraSRel`'s non-null case: the first extra slot is a CNode slot of the typed heap. -/
theorem ExtraSRel.slot {th : TypedHeap} {mem : U64 → U64} {x0 : U64} {ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (h : ExtraSRel th mem x0 ec) (hz : x0 ≠ 0#u64) :
    IsSlot th x0 ∧ ∃ (sl0 : Fl4Spec.CslotPtr) (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)),
      ec = (absCap (capV mem x0), sl0) :: rest := by
  rcases h with ⟨h1, -⟩ | ⟨-, ps, rs, idxs, rest, hps, hls, hxe, hec⟩
  · exact absurd h1 hz
  · refine ⟨?_, _, rest, hec⟩
    rw [hxe]
    exact AbsSlot.isSlot ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩

set_option maxHeartbeats 4000000 in
/-- **An EPT table cap's invocation through FL4's dispatcher at `VmEptState`** (module docstring). Premise:
`ArchRefines` [P] (existing). -/
theorem VmEptState.eptDecode (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hA : ArchRefines arI AR) {lbl len ptr level asid va : U64} {m : Bool} (block call cd fp : Bool) (buf : U64)
    (ex : Array obj.Slot 3#usize) {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool}
    (hidx : idx.length = r) (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Ept ptr level m asid va))
    (args : List Fl4Spec.Data) (hV : VArgs st s (L.curW s) buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraSRel Z.th (L.mem s) (exAt ex 0) ec)
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Ept ptr level m asid va) block call cd fp
        buf ex ⦃ res => EptInvPost (L := L) arI V X XL AR Z H Cs Ac D σ
          (Fl4Spec.fl4DecodeInvocationV fp' lbl.bv args cref (pc.bv, idx) (absCap (.Ept ptr level m asid va)) ec
            buffer) s a res ⦄ := by
  have hAs : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  obtain ⟨hz0, hzn⟩ := hex.nil_iff
  by_cases hE : EptErrArm lbl len level m (finF (L.mem s) (cslotAddr (pc.bv, idx))) (decide (exAt ex 0 = 0#u64))
  · obtain ⟨e, h1, h2⟩ := J.1.1.eptErr hAs hcx lbl len block call cd fp buf ex hE
    obtain ⟨e', he, h3⟩ := h2 args ec hV.1 hz0 hzn fp' cref buffer
    rw [h1, WP.spec_ok]
    exact Or.inl ⟨e, e', rfl, he, h3⟩
  obtain ⟨h0, hE⟩ := not_or.1 hE
  obtain ⟨hB, hE⟩ := not_or.1 hE
  obtain ⟨hC, hD⟩ := not_or.1 hE
  by_cases hu : lbl.val = (Fl4Spec.eptTableLabels level.val).2
  · have hf : finF (L.mem s) (cslotAddr (pc.bv, idx)) = true := by
      cases h : finF (L.mem s) (cslotAddr (pc.bv, idx))
      · exact absurd ⟨h0, hu, h⟩ hC
      · rfl
    obtain ⟨hdo, hdec⟩ := eptTableUnmap_decode_vmEpt J hni hA block call cd fp buf ex hpc hidx hcx h0 hu hf args ec
      fp' cref buffer
    exact WP.spec_mono hdec fun res ⟨h1, σ', hS, Lst', hJ⟩ => Or.inr ⟨h1, _, σ', hdo, hS, Lst', hJ⟩
  have hm : lbl.val = (Fl4Spec.eptTableLabels level.val).1 := by
    by_contra hm; exact hB ⟨h0, hu, hm⟩
  have hl : ¬ len.val < 2 := fun h => hD ⟨h0, hu, hm, Or.inl h⟩
  have hz : exAt ex 0 ≠ 0#u64 := fun h => hD ⟨h0, hu, hm, Or.inr (Or.inl (decide_eq_true h))⟩
  have hmf : m = false := by
    cases m
    · rfl
    · exact absurd ⟨h0, hu, hm, Or.inr (Or.inr rfl)⟩ hD
  subst hmf
  obtain ⟨i, hsa, -⟩ := spec_exists (P0.msg.syscall_arg.p0 st s (L.curW s) buf 0#u64 L.total)
  by_cases hg : (i.bv &&& ~~~((1#64 <<< level.val) - 1)) ≥ Fl4Spec.guestGpaLimit
  · obtain ⟨h1, h2⟩ := eptGpaE (σ := σ) hcx lbl len block call cd fp buf ex h0 hu hm hl hz hct hsa hg
    obtain ⟨he, h3⟩ := h2 args ec hV (hzn hz) fp' cref buffer
    rw [h1, WP.spec_ok]
    exact Or.inl ⟨_, _, rfl, he, h3⟩
  obtain ⟨hxs, sl0, rest, rfl⟩ := hex.slot hz
  obtain ⟨res, hdec, hout⟩ := eptTableMap_decode_vmEpt J hni block call cd fp buf ex hpc hidx hcx h0 hu hm hl hz hxs
    hsa hg args hV sl0 rest fp' cref buffer
  rw [hdec, WP.spec_ok]
  rcases hout with ⟨e, e', h1, he, h3⟩ | ⟨h1, g, t, asid1, σ', -, -, hdo, hS, Lst', hJ⟩
  · exact Or.inl ⟨e, e', h1, he, h3⟩
  · exact Or.inr ⟨h1, _, σ', hdo, hS, Lst', hJ⟩

set_option maxHeartbeats 4000000 in
/-- **A frame cap's `X86PageMapEPT` through FL4's dispatcher at `VmEptState`** (module docstring). Premise:
`ZvVirtAgree` [P] (existing). -/
theorem VmEptState.frameEptDecode (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hVA : ZvVirtAgree arI) {lbl len ptr rights asid va : U64} {size : capability.FrameSize} {dev m ep : Bool}
    (hlb : lbl.val = Fl4Spec.fl4PageMapEptLabel) (block call cd fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame ptr size rights dev m ep asid va))
    (args : List Fl4Spec.Data) (hV : VArgs st s (L.curW s) buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraSRel Z.th (L.mem s) (exAt ex 0) ec)
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame ptr size rights dev m ep asid va)
        block call cd fp buf ex ⦃ res => EptInvPost (L := L) arI V X XL AR Z H Cs Ac D σ
          (Fl4Spec.fl4DecodeInvocationV fp' lbl.bv args cref (pc.bv, idx)
            (absCap (.Frame ptr size rights dev m ep asid va)) ec buffer) s a res ⦄ := by
  obtain ⟨hz0, hzn⟩ := hex.nil_iff
  obtain ⟨i, hsa, -⟩ := spec_exists (P0.msg.syscall_arg.p0 st s (L.curW s) buf 0#u64 L.total)
  obtain ⟨mask, hsm, -⟩ := spec_exists (P0.msg.syscall_arg.p0 st s (L.curW s) buf 1#u64 L.total)
  obtain ⟨attr, hsr, -⟩ := spec_exists (P0.msg.syscall_arg.p0 st s (L.curW s) buf 2#u64 L.total)
  by_cases hE : FrameErrArm len (decide (exAt ex 0 = 0#u64))
      (decide ((i.bv &&& ~~~(4095 : Fl4Spec.Word)) ≥ Fl4Spec.guestGpaLimit)) m
  · obtain ⟨e, h1, h2⟩ := frameMapErr_decode (arI := arI) s a hlb (cslotAddr (pc.bv, idx)) block call cd fp buf ex
      hsa hsm hsr hE
    obtain ⟨e', he, h3⟩ := h2 args ec hV hz0 hzn fp' cref (pc.bv, idx) buffer σ
    rw [h1, WP.spec_ok]
    exact Or.inl ⟨e, e', rfl, he, h3⟩
  obtain ⟨hl, hE⟩ := not_or.1 hE
  obtain ⟨hzb, hE⟩ := not_or.1 hE
  obtain ⟨hgb, hmb⟩ := not_or.1 hE
  have hz : exAt ex 0 ≠ 0#u64 := fun h => hzb (decide_eq_true h)
  have hg : ¬ (i.bv &&& ~~~(4095 : Fl4Spec.Word)) ≥ Fl4Spec.guestGpaLimit := fun h => hgb (decide_eq_true h)
  have hmf : m = false := by
    cases m
    · rfl
    · exact absurd rfl hmb
  subst hmf
  have hrw : 1 ≤ rights.val ∧ rights.val ≤ 3 := by
    obtain ⟨cs, -, -, hsl⟩ := J.1.1.xtop.rel.2.1.1.cnode pc r hpc
    obtain ⟨c0, ac, hc0, -, hca0⟩ := hsl idx hidx
    have hc0' : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c0 := hc0
    rw [hcx] at hc0'
    obtain rfl : c0 = .Frame ptr size rights dev false ep asid va := (ok_inj hc0').symm
    exact hca0.1
  obtain ⟨hxs, sl0, rest, rfl⟩ := hex.slot hz
  obtain ⟨g, -, -, res, hdec, hout⟩ := eptFrameMap_decode_vmEpt J hni hVA hlb block call cd fp buf ex hpc hidx hcx hrw
    hl hz hxs hsa hsm hsr hg args hV sl0 rest fp' cref buffer
  rw [hdec, WP.spec_ok]
  rcases hout with ⟨e, e', h1, he, h3⟩ | ⟨h1, nc, t, gi, E, σ', hdo, hS, hJ⟩
  · exact Or.inl ⟨e, e', h1, he, h3⟩
  · obtain ⟨Lst', hJ⟩ := hJ
    exact Or.inr ⟨h1, _, σ', hdo, hS, Lst', hJ⟩

/-- **An EPT-mapped frame's `X86PageUnmap` through FL4's dispatcher at `VmEptState`**, in `EptInvPost`'s form
(module docstring). Premise: `ArchRefines` [P] (existing). -/
theorem VmEptState.frameUnmapDecode (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hA : ArchRefines arI AR) {lbl len ptr rights asid va : U64} {size : capability.FrameSize} {dev : Bool}
    (hl : lbl = fl4_abi.label.X86PageUnmap) (block call cd fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame ptr size rights dev true true asid va))
    (args : List Fl4Spec.Data) (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame ptr size rights dev true true asid va)
        block call cd fp buf ex ⦃ res => EptInvPost (L := L) arI V X XL AR Z H Cs Ac D σ
          (Fl4Spec.fl4DecodeInvocationV fp' lbl.bv args cref (pc.bv, idx)
            (absCap (.Frame ptr size rights dev true true asid va)) ec buffer) s a res ⦄ := by
  obtain ⟨hdo, hdec⟩ := eptFrameUnmap_decode_vmEpt J hni hA hl block call cd fp buf ex hpc hidx hcx args ec fp' cref
    buffer
  exact WP.spec_mono hdec fun res ⟨h1, σ', hS, Lst', hJ⟩ => Or.inr ⟨h1, _, σ', hdo, hS, Lst', hJ⟩


set_option maxHeartbeats 4000000 in
/-- **The ASID-pool assign of an unmapped EPT root through FL4's dispatcher at `VmEptState`**, in `EptInvPost`'s
form (module docstring; gen 42b39). No premise. -/
theorem VmEptState.poolAssignDecode (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (ptr base : U64) {slot : U64} (hsl : IsSlot Z.th slot) (hcap : capAt (L.mem s) slot = ok (.AsidPool ptr base))
    {lbl : U64} (hl : lbl = fl4_abi.label.X86ASIDPoolAssign) (len : U64) (block call cd fp : Bool) (buf : U64)
    (ex : Array obj.Slot 3#usize) {pc : U64} {r : Nat} (hpc : Z.th pc = some (.cnode r)) {idx : List Bool}
    (hidx : idx.length = r) (hex : vspace.extra ex 0#usize = ok (some (cslotAddr (pc.bv, idx))))
    {ptr1 asid0 va0 : U64} (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Ept ptr1 0#u64 false asid0 va0))
    (args : List Fl4Spec.Data) (fp' : Bool) (cref : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl len slot (.AsidPool ptr base) block call cd fp buf ex ⦃ res =>
      EptInvPost (L := L) arI V X XL AR Z H Cs Ac D σ
        (Fl4Spec.fl4DecodeInvocationV fp' lbl.bv args cref sl (absCap (.AsidPool ptr base))
          ((absCap (.Ept ptr1 0#u64 false asid0 va0), (pc.bv, idx)) :: rest) buffer) s a res ⦄ := by
  have hd : syscall.decode_invocation st arI s a lbl len slot (.AsidPool ptr base) block call cd fp buf ex =
      vspace.decode st arI s a lbl len slot (.AsidPool ptr base) call buf ex := by
    unfold syscall.decode_invocation
    rw [cur_thread_eq s]
    simp only [bind_ok]
  rw [hd]
  subst hl
  refine WP.spec_mono (eptAssign_decode_vmEpt J hni ptr base hsl hcap len call buf ex hpc hidx hex hcx
    ((pool_label _).1 rfl) fp' args cref sl rest buffer) ?_
  rintro ⟨r1, r2, r3⟩ (⟨e, e', h1, he, hdec, h2, h2a⟩ | ⟨h1, asid, σ', hdo, hS, hJ⟩)
  · simp only at h1 h2 h2a
    subst h1 h2 h2a
    exact Or.inl ⟨e, e', rfl, he, hdec⟩
  · exact Or.inr ⟨h1, _, σ', hdo, hS, hJ⟩

end

end

end Fl4Proofs.P3
