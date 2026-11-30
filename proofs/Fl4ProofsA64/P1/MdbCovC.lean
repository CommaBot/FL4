/-
P1 (aarch64, gen 60): **`CoverA` through the CNode decode tops** — CNode Copy / Mint / Move / Mutate / Rotate at
`cnode.decode` / `decode_invocation` keep `MdbS ∧ CoverA`, and with gen 57's `cnode_mdbSTR` the bundle
`MdbST ∧ UtRev ∧ CoverA` (l4v `cap_insert` / `cap_move` / `cap_swap` keep `if_unsafe_then_cap`).

All five go through the one decode traversal of each shape (MdbCopyD's `cnode.decode_copy.gen`, MdbRot's
`cnode.decode_rotate.gen`, the dispatch `cnode.decode.cnodeG` / `syscall.decode_invocation.cnodeG`); here only the
`CoverA` steps are new:

* **`CovBy.ua`**: a cap `UA` another covers what it covers (same physical / untyped bits, base, top).
* **`cnode.decode_copy.mvC`** / **`insC`** (`CpMv` / `CpIns` for `CoverA`): MdbCov's `cdt.move_cap.covG` /
  `cdt.insert_with_cap.cov`, the new cap `UN` the source's (`cnode.copied_cap.uaM` / `.ua`), the destination covered
  at the start (`hcd`).
* **`cnode.decode_rotate.swC`** (`RtSw`): `cdt.swap.covG`, both slots non-null, so covered by `CoverA` itself;
  **`mvC`** (`RtMv` for `MdbS ∧ CoverA`): the pivot into `dest` (`dest` covered at the start), then the source into
  the emptied pivot slot — covered after the first move by the cap that covered it before, which is either unchanged
  or (if the pivot covered itself) now in `dest` (`update_cap_data.ua`).
* Tops **`cnode.decode.cnode_cov`** / **`syscall.decode_invocation.cnode_cov`** (`MdbS ∧ CoverA`; the destination's
  cover from MdbCovL's `lookup_tgt_cov` and `SlotCov.cov`, the root `Held`: at `decode_invocation` the invoked cap is
  read from an `OS` slot) and **`cnode.decode.cnode_mdbSTRC`** / **`syscall.decode_invocation.cnode_mdbSTRC`**
  (`MdbST ∧ UtRev ∧ CoverA` before ⇒ after).

(gen 65) Each step and top is now the `CovBy` instance of a `CoverR` form for any cover relation `R` (`mvR` / `insR`
/ `swR` / `mvR`, **`cnode.decode.cnode_covR`** / **`syscall.decode_invocation.cnode_covR`**; statements of the `CoverA`
forms unchanged), so MdbCovZ's `CoverZ` passes the same proofs: `R` no `Null` / untyped satisfies, kept along
`UA ∧ FE` (MdbFrE) and given by a CNode cap covering a slot.

(gen 66) The `CoverR` steps and tops are stated once more generally with `hRua` also given `AlikeA` (`mvRA` / `swRA` /
`mvRA`, **`cnode.decode.cnode_covRA`**, **`syscall.decode_invocation.cnode_covRA`**; the proofs moved there, the gen 65
`…R` forms are their instances, statements unchanged), for MdbCovZ's container-restricted `CovZ`.

No named premise. Case hypotheses: gen 52's (`SlotTy`, `WinOK`, extra slots `0` or in `OS`), `Held` of the root at
the `cnode.decode` level.
-/
import Fl4ProofsA64.P1.MdbCovL
import Fl4ProofsA64.P1.MdbFrE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

theorem CovBy.ua {d c : capability.Cap} (h : UA d c) {y : U64} (hc : CovBy c y) : CovBy d y := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact ⟨by rw [h.phys]; exact h1, by rw [h.isut]; exact h2, by rw [h.base]; exact h3, by rw [h.top]; exact h4⟩

/-! ## The `CoverR` steps of the decode traversals (gen 65: any cover relation; gen 60's `CoverA` steps below) -/

section covR
variable {R : capability.Cap → U64 → Prop}

/-- (gen 66) **`CoverR`'s `move_cap` step** of CNode Move / Mutate (gen 60's `mvC` proof; the new cap `UA`, `FE` and
`AlikeA` the source's, `hRua`). -/
theorem cnode.decode_copy.mvRA (hR0 : ∀ y, ¬ R .Null y)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → AlikeA d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) (hC : CoverR R st OS s)
    {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hcd : ∃ z ∈ OS, R (capA st s z) dest) :
    CpMv st OS s lbl len buf dest (CoverR R st OS) := by
  intro s2 v nc k2 w2 hv hs0 hd0 he hn0
  have hc2 : ∀ y ∈ OS, capA st s2 y = capA st s y := fun y hy => by
    unfold capA; rw [(k2 y hy).1, (k2 y hy).2.1]
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hmv := cnode.copied_cap.lblT hl4 hwf he
  have h2 := cnode.copied_cap.mv (st := st) s lbl len buf v (capA st s v) hmv hwf
  have hu2 := cnode.copied_cap.uaM (st := st) s lbl len buf v (capA st s v) hmv
  have hf2 := cnode.copied_cap.feM (st := st) s lbl len buf v (capA st s v) hmv
  rw [he, WP.spec_ok] at h2 hu2 hf2
  have hwn := (h2 nc true rfl).2.2
  have hua := (hu2 nc true rfl).ne hn0
  have hal := (h2 nc true rfl).2.1.ne hn0
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨z, hz, hcz⟩ := hcd
  exact cdt.move_cap.covR hR0 hO (hC.keepO k2 w2.1) (hm.keep k2) hv hd hsd hdc (by rw [hc2 dest hd]; exact hd0) hwn
    (fun y hy => hRua hua (hf2 nc true rfl) hal (by rw [hc2 v hv] at hy; exact hy))
    (fun _ _ => ⟨z, hz, by rw [hc2 z hz]; exact hcz⟩)

/-- (gen 65) **`CoverR`'s `move_cap` step** of CNode Move / Mutate (gen 60's `mvC` proof; the new cap `UA` and `FE`
the source's, `hRua`). -/
theorem cnode.decode_copy.mvR (hR0 : ∀ y, ¬ R .Null y)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) (hC : CoverR R st OS s)
    {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hcd : ∃ z ∈ OS, R (capA st s z) dest) :
    CpMv st OS s lbl len buf dest (CoverR R st OS) :=
  cnode.decode_copy.mvRA hR0 (fun h f _ c => hRua h f c) hO hm hC hl4 hd hdc hcd

/-- (gen 65) **`CoverR`'s `insert_with_cap` step** of CNode Copy / Mint (gen 60's `insC` proof). -/
theorem cnode.decode_copy.insR (hR0 : ∀ y, ¬ R .Null y) (hRu : ∀ c y, R c y → isUtA c = false)
    (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) (hC : CoverR R st OS s)
    {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hcd : ∃ z ∈ OS, R (capA st s z) dest) :
    CpIns st OS s lbl len buf dest (CoverR R st OS) := by
  intro s2 v nc k2 w2 hv hs0 hd0 he hn0
  have hc2 : ∀ y ∈ OS, capA st s2 y = capA st s y := fun y hy => by
    unfold capA; rw [(k2 y hy).1, (k2 y hy).2.1]
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hw2 := cnode.copied_cap.wf (st := st) s lbl len buf v (capA st s v)
    (cnode.copied_cap.lblF hl4 hwf he) hwf
  rw [he, WP.spec_ok] at hw2
  have hwn := (hw2 nc false rfl).2
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨z, hz, hcz⟩ := hcd
  exact cdt.insert_with_cap.covR hR0 hRu hO (hC.keepO k2 w2.1) (hm.keep k2) hv hd hsd hdc (hc2 v hv) hs0 hwn
    (by rw [hc2 dest hd]; exact hd0) (fun _ _ => ⟨z, hz, by rw [hc2 z hz]; exact hcz⟩)

/-- (gen 66) **`CoverR`'s `swap` step** of CNode Rotate (gen 60's `swC` proof; `hRua` also given `AlikeA`). -/
theorem cnode.decode_rotate.swRA (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → AlikeA d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverR R st OS s) {dest : U64} : RtSw st OS s dest (CoverR R st OS) := by
  intro s3 src pv sd pd ns np k3 w3 hsrc hpv hps hpd hs0 hp0 hsd e1 e2 hns hnp
  have hc3 : ∀ y ∈ OS, capA st s3 y = capA st s y := fun y hy => by
    unfold capA; rw [(k3 y hy).1, (k3 y hy).2.1]
  have has := objects.update_cap_data.ua true sd (capA st s src)
  have hwns := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
  have hfs := objects.update_cap_data.fe true sd (capA st s src)
  have hap := objects.update_cap_data.ua true pd (capA st s pv)
  have hwnp := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
  have hfp := objects.update_cap_data.fe true pd (capA st s pv)
  have hls := objects.update_cap_data.al true sd (capA st s src)
  have hlp := objects.update_cap_data.al true pd (capA st s pv)
  rw [e1, WP.spec_ok] at has hwns hfs hls
  rw [e2, WP.spec_ok] at hap hwnp hfp hlp
  have C3 := hC.keepO k3 w3.1
  exact cdt.swap.covR hO C3 (hm.keep k3) hsrc hpv (Ne.symm hps) (hO.canon hW hsrc) (hO.canon hW hpv) hwns hwnp
    (fun y hy => hRua (has.ne hns) hfs (hls.ne hns) (by rw [hc3 src hsrc] at hy; exact hy))
    (fun y hy => hRua (hap.ne hnp) hfp (hlp.ne hnp) (by rw [hc3 pv hpv] at hy; exact hy))
    (fun hI _ => C3 src hsrc hI (by rw [hc3 src hsrc]; exact hs0))
    (fun hI _ => C3 pv hpv hI (by rw [hc3 pv hpv]; exact hp0))

/-- (gen 65) **`CoverR`'s `swap` step** of CNode Rotate (gen 60's `swC` proof). -/
theorem cnode.decode_rotate.swR (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverR R st OS s) {dest : U64} : RtSw st OS s dest (CoverR R st OS) :=
  cnode.decode_rotate.swRA (R := R) (dest := dest)
    (fun {d0 c0 y0} h f _ hc => hRua (d := d0) (c := c0) (y := y0) h f hc) hO hW hm hC

/-- (gen 66) **`MdbS ∧ CoverR`'s two `move_cap` steps** of CNode Rotate (gen 60's `mvC` proof; `hRua` also given
`AlikeA`). -/
theorem cnode.decode_rotate.mvRA (hR0 : ∀ y, ¬ R .Null y)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → AlikeA d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverR R st OS s) {dest : U64} (hd : dest ∈ OS) (hcd : ∃ z ∈ OS, R (capA st s z) dest) :
    RtMv st OS s dest fun x => MdbS st OS x ∧ CoverR R st OS x := by
  intro s3 src pv sd pd ns np k3 w3 hsrc hpv hps hpd hs0 hp0 hsd hd0 e1 e2 hns hnp
  have hc3 : ∀ y ∈ OS, capA st s3 y = capA st s y := fun y hy => by
    unfold capA; rw [(k3 y hy).1, (k3 y hy).2.1]
  have hal := objects.update_cap_data.al true sd (capA st s src)
  have has := objects.update_cap_data.ua true sd (capA st s src)
  have hwns := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
  have hfs := objects.update_cap_data.fe true sd (capA st s src)
  have hapl := objects.update_cap_data.al true pd (capA st s pv)
  have hap := objects.update_cap_data.ua true pd (capA st s pv)
  have hwnp := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
  have hfp := objects.update_cap_data.fe true pd (capA st s pv)
  rw [e1, WP.spec_ok] at hal has hwns hfs
  rw [e2, WP.spec_ok] at hapl hap hwnp hfp
  have m3 := hm.keep k3
  have C3 := hC.keepO k3 w3.1
  obtain ⟨G, hM, -, -, -, -⟩ := id m3
  have F := hM.lkF hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have gp : pv ∈ G.flatten := (hM.members pv).2 ⟨hpv, by rw [hc3 pv hpv]; exact hp0⟩
  obtain ⟨z, hz, hcz⟩ := hcd
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.move_cap.mdbS hO m3 hpv (by rw [hc3 pv hpv]; exact hp0) hd (by rw [hc3 dest hd]; exact hd0)
      (hO.canon hW hd) hwnp hnp (by rw [hc3 pv hpv]; exact hapl.ne hnp))
    (cdt.move_cap.covR hR0 hO C3 m3 hpv hd hpd (hO.canon hW hd) (by rw [hc3 dest hd]; exact hd0) hwnp
      (fun y hy => hRua (hap.ne hnp) hfp (hapl.ne hnp) (by rw [hc3 pv hpv] at hy; exact hy))
      (fun _ _ => ⟨z, hz, by rw [hc3 z hz]; exact hcz⟩)))
    (cdt.move_cap.lrF hO (LR.self s3) hpv hd hpd (hO.canon hW hd) hwnp
      (fun h => inOS _ (F.pvm _ gp h)) (fun h => inOS _ (F.nxm _ gp h)))) fun s4 h4 => ?_
  obtain ⟨⟨m4, C4⟩, hW4, -, e4d, e4p, e4k⟩ := h4
  have c4s : capA st s4 src = capA st s src := by rw [e4k src hsrc hps.symm hsd, hc3 src hsrc]
  -- the emptied pivot slot is covered at `s4`
  have hcp : ¬ IslN (L.ksb s4) pv → ∃ z ∈ OS, R (capA st s4 z) pv := by
    intro hI4
    obtain ⟨w, hw, hcw⟩ := C3 pv hpv (hW4.1 ▸ hI4) (by rw [hc3 pv hpv]; exact hp0)
    by_cases a1 : w = pv
    · refine ⟨dest, hd, ?_⟩
      rw [e4d]
      rw [a1, hc3 pv hpv] at hcw
      exact hRua (hap.ne hnp) hfp (hapl.ne hnp) hcw
    · by_cases a2 : w = dest
      · rw [a2, hc3 dest hd, hd0] at hcw
        exact absurd hcw (hR0 _)
      · exact ⟨w, hw, by rw [e4k w hw a1 a2]; exact hcw⟩
  exact WP.spec_and
    (cdt.move_cap.mdbS hO m4 hsrc (by rw [c4s]; exact hs0) hpv e4p (hO.canon hW hpv) hwns hns
      (by rw [c4s]; exact hal.ne hns))
    (cdt.move_cap.covR hR0 hO C4 m4 hsrc hpv (Ne.symm hps) (hO.canon hW hpv) e4p hwns
      (fun y hy => hRua (has.ne hns) hfs (hal.ne hns) (by rw [c4s] at hy; exact hy)) fun hI4 _ => hcp hI4)

/-- (gen 65) **`MdbS ∧ CoverR`'s two `move_cap` steps** of CNode Rotate (gen 60's `mvC` proof). -/
theorem cnode.decode_rotate.mvR (hR0 : ∀ y, ¬ R .Null y)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → R c y → R d y)
    (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverR R st OS s) {dest : U64} (hd : dest ∈ OS) (hcd : ∃ z ∈ OS, R (capA st s z) dest) :
    RtMv st OS s dest fun x => MdbS st OS x ∧ CoverR R st OS x :=
  cnode.decode_rotate.mvRA hR0 (fun h f _ c => hRua h f c) hO hW hm hC hd hcd

end covR

/-! ## The `CoverA` steps of the decode traversals -/

theorem CovBy.uaF {d c : capability.Cap} {y : U64} (h : UA d c) (_ : FE d c) (hc : CovBy c y) : CovBy d y :=
  CovBy.ua h hc

/-- **`CoverA`'s `move_cap` step** of CNode Move / Mutate (module docstring). -/
theorem cnode.decode_copy.mvC (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) (hC : CoverA st OS s)
    {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hcd : ∃ z ∈ OS, CovBy (capA st s z) dest) :
    CpMv st OS s lbl len buf dest (CoverA st OS) :=
  cnode.decode_copy.mvR (R := CovBy) CovBy.null CovBy.uaF hO hm hC hl4 hd hdc hcd

/-- **`CoverA`'s `insert_with_cap` step** of CNode Copy / Mint (module docstring). -/
theorem cnode.decode_copy.insC (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) (hC : CoverA st OS s)
    {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hcd : ∃ z ∈ OS, CovBy (capA st s z) dest) :
    CpIns st OS s lbl len buf dest (CoverA st OS) :=
  cnode.decode_copy.insR (R := CovBy) CovBy.null (fun _ _ h => h.ut) hO hm hC hl4 hd hdc hcd

/-- **`CoverA`'s `swap` step** of CNode Rotate (module docstring). -/
theorem cnode.decode_rotate.swC (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverA st OS s) {dest : U64} : RtSw st OS s dest (CoverA st OS) :=
  cnode.decode_rotate.swR (R := CovBy) CovBy.uaF hO hW hm hC

/-- **`MdbS ∧ CoverA`'s two `move_cap` steps** of CNode Rotate (module docstring). -/
theorem cnode.decode_rotate.mvC (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω) {s : S} (hm : MdbS st OS s)
    (hC : CoverA st OS s) {dest : U64} (hd : dest ∈ OS) (hcd : ∃ z ∈ OS, CovBy (capA st s z) dest) :
    RtMv st OS s dest fun x => MdbS st OS x ∧ CoverA st OS x :=
  cnode.decode_rotate.mvR (R := CovBy) CovBy.null CovBy.uaF hO hW hm hC hd hcd

/-! ## The decode tops -/

/-- The `UtInvA.reg` of an `MdbST` state. -/
theorem MdbST.reg {s : S} (hm : MdbST st OS s) :
    ∀ x ∈ OS, physA (capA st s x) = true → baseA (capA st s x) ≤ topA (capA st s x) := fun x hx hp =>
  hm.tu.elim fun _ h => h.elim fun _ hT => hT.ut.reg x hx hp

set_option maxHeartbeats 1000000 in
/-- (gen 66) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `MdbS ∧ CoverR`** for a cover
relation no `Null` and no untyped satisfies, passed along `UA ∧ FE ∧ AlikeA` and holding for a CNode cap covering a slot
(gen 60's `cnode_cov` proof; the destination's cover is a CNode cap, `SlotCov.covC`). -/
theorem cnode.decode.cnode_covRA {R : capability.Cap → U64 → Prop} (hR0 : ∀ y, ¬ R .Null y)
    (hRu : ∀ c y, R c y → isUtA c = false)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → AlikeA d c → R c y → R d y)
    (hRc : ∀ p r g b y, CovBy (.CNode p r g b) y → R (.CNode p r g b) y)
    {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverR R st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => MdbS st OS s' ∧ CoverR R st OS s' ⦄ := by
  have hS := hm.mdbS
  have hcov : ∀ y, y ∈ OS ∧ SlotCov st OS s y → ∃ z ∈ OS, R (capA st s z) y := fun y hy => by
    obtain ⟨z, hz, p, r, g, b, e, hcv⟩ := SlotCov.covC hO hm.reg
      (fun x hx p r g b h => (RootOK.of_slot hT hx (capA_eq s x)).2 p r g b h) hy.1 hy.2
    exact ⟨z, hz, by rw [e]; exact hRc p r g b y hcv⟩
  exact cnode.decode.cnodeG (P := fun x => MdbS st OS x ∧ CoverR R st OS x) ⟨hS, hC⟩ a hl c (lookup_tgt_cov hT c hc hh)
    (fun hl4 dest hy => cnode.decode_copy.gen hO q (P := fun x => MdbS st OS x ∧ CoverR R st OS x) ⟨hS, hC⟩
      (fun sl hsl hs0 i d => lookup_src_in hT _ (RootOK.of_slot hT (hx sl hsl hs0) (capA_eq s sl)) i d)
      ((cnode.decode_copy.mvS hO hS hl4 hy.1 (hO.canon hW hy.1)).and
        (cnode.decode_copy.mvRA (R := R) hR0 hRua hO hS hC hl4 hy.1 (hO.canon hW hy.1) (hcov dest hy)))
      ((cnode.decode_copy.insS hO hS hl4 hy.1 (hO.canon hW hy.1)).and
        (cnode.decode_copy.insR (R := R) hR0 hRu hO hS hC hl4 hy.1 (hO.canon hW hy.1) (hcov dest hy))))
    fun dest hy => cnode.decode_rotate.gen hO q hT (P := fun x => MdbS st OS x ∧ CoverR R st OS x)
      ⟨hS, hC⟩ hx
      ((cnode.decode_rotate.swS hO hW hS).and (cnode.decode_rotate.swRA (R := R) hRua hO hW hS hC))
      (cnode.decode_rotate.mvRA (R := R) hR0 hRua hO hW hS hC hy.1 (hcov dest hy))

/-- (gen 66) **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** keep `MdbS ∧ CoverR` (`cnode_covRA`;
gen 60's `decode_invocation.cnode_cov` proof). -/
theorem syscall.decode_invocation.cnode_covRA {R : capability.Cap → U64 → Prop} (hR0 : ∀ y, ¬ R .Null y)
    (hRu : ∀ c y, R c y → isUtA c = false)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → AlikeA d c → R c y → R d y)
    (hRc : ∀ p r g b y, CovBy (.CNode p r g b) y → R (.CNode p r g b) y)
    {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS)
    (hW : WinOK T Ω) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverR R st OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      MdbS st OS s' ∧ CoverR R st OS s' ⦄ :=
  syscall.decode_invocation.cnodeG (P := fun x => MdbS st OS x ∧ CoverR R st OS x) ⟨hm.mdbS, hC⟩ a len slot cap
    blk call don fp buf extra hf
    (cnode.decode.cnode_covRA (R := R) hR0 hRu hRua hRc hO hW q hT hm hC a hl cap (RootOK.of_slot hT hslot hcap)
      ⟨slot, hslot, okinj ((capA_eq s slot).symm.trans hcap)⟩ hx)

/-- (gen 65) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `MdbS ∧ CoverR`** for a cover
relation no `Null` and no untyped satisfies, passed along `UA ∧ FE` and holding for a CNode cap covering a slot
(gen 60's `cnode_cov` proof; the destination's cover is a CNode cap, `SlotCov.covC`). -/
theorem cnode.decode.cnode_covR {R : capability.Cap → U64 → Prop} (hR0 : ∀ y, ¬ R .Null y)
    (hRu : ∀ c y, R c y → isUtA c = false)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → R c y → R d y)
    (hRc : ∀ p r g b y, CovBy (.CNode p r g b) y → R (.CNode p r g b) y)
    {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverR R st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => MdbS st OS s' ∧ CoverR R st OS s' ⦄ :=
  cnode.decode.cnode_covRA hR0 hRu (fun h f _ c => hRua h f c) hRc hO hW q hT hm hC a hl c hc hh hx

/-- (gen 65) **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** keep `MdbS ∧ CoverR` (`cnode_covR`;
gen 60's `decode_invocation.cnode_cov` proof). -/
theorem syscall.decode_invocation.cnode_covR {R : capability.Cap → U64 → Prop} (hR0 : ∀ y, ¬ R .Null y)
    (hRu : ∀ c y, R c y → isUtA c = false)
    (hRua : ∀ {d c : capability.Cap} {y : U64}, UA d c → FE d c → R c y → R d y)
    (hRc : ∀ p r g b y, CovBy (.CNode p r g b) y → R (.CNode p r g b) y)
    {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS)
    (hW : WinOK T Ω) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverR R st OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      MdbS st OS s' ∧ CoverR R st OS s' ⦄ :=
  syscall.decode_invocation.cnode_covRA hR0 hRu (fun h f _ c => hRua h f c) hRc hO hW q hT hm hC a len slot cap blk call
    don fp buf extra hl hf hslot hcap hx

set_option maxHeartbeats 1000000 in
/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `MdbS ∧ CoverA`** (module docstring). -/
theorem cnode.decode.cnode_cov {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverA st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => MdbS st OS s' ∧ CoverA st OS s' ⦄ :=
  cnode.decode.cnode_covR (R := CovBy) CovBy.null (fun _ _ h => h.ut) CovBy.uaF (fun _ _ _ _ _ h => h) hO hW q hT hm hC a hl c hc
    hh hx

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation`** of a CNode cap read from an `OS` slot
keep `MdbS ∧ CoverA`. -/
theorem syscall.decode_invocation.cnode_cov {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS)
    (hW : WinOK T Ω) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbST st OS s)
    (hC : CoverA st OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      MdbS st OS s' ∧ CoverA st OS s' ⦄ :=
  syscall.decode_invocation.cnode_covR (R := CovBy) CovBy.null (fun _ _ h => h.ut) CovBy.uaF (fun _ _ _ _ _ h => h) hO hW q hT hm
    hC a len slot cap blk call don fp buf extra hl hf hslot hcap hx

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `MdbST ∧ UtRev ∧ CoverA`.** -/
theorem cnode.decode.cnode_mdbSTRC {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hW : WinOK T Ω)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s)
    (hm : MdbST st OS s ∧ UtRev st OS s ∧ CoverA st OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ =>
      MdbST st OS s' ∧ UtRev st OS s' ∧ CoverA st OS s' ⦄ :=
  WP.spec_mono (WP.spec_and (cnode.decode.cnode_mdbSTR hO hW q hT ⟨hm.1, hm.2.1⟩ a hl c hc hx)
    (cnode.decode.cnode_cov hO hW q hT hm.1 hm.2.2 a hl c hc hh hx))
    fun ⟨_, _, _⟩ ⟨h1, h2⟩ => ⟨h1.1, h1.2, h2.2⟩

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation` keep `MdbST ∧ UtRev ∧ CoverA`.** -/
theorem syscall.decode_invocation.cnode_mdbSTRC {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS)
    (hW : WinOK T Ω) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hT : SlotTy st T Ω Sg H Rp Nt OS s)
    (hm : MdbST st OS s ∧ UtRev st OS s ∧ CoverA st OS s)
    (a : A) {lbl : U64} (len : U64) (slot : obj.Slot) (cap : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hslot : slot ∈ OS) (hcap : obj.Slot.cap st slot s = ok cap)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      MdbST st OS s' ∧ UtRev st OS s' ∧ CoverA st OS s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.cnode_mdbSTR hO hW q hT ⟨hm.1, hm.2.1⟩ a len slot cap blk call don fp buf extra hl hf
      hslot hcap hx)
    (syscall.decode_invocation.cnode_cov hO hW q hT hm.1 hm.2.2 a len slot cap blk call don fp buf extra hl hf
      hslot hcap hx))
    fun ⟨_, _, _⟩ ⟨h1, h2⟩ => ⟨h1.1, h1.2, h2.2⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
