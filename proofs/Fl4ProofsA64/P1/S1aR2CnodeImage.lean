/-
P1 (aarch64): CNode Copy, Mint, Move, Mutate and Rotate keep R2 (A64-S1A gen 41).

The transformers keep every capability R2 reads or make it unread; a derived table capability is mapped. The
slot walk is `S1aR2Image`'s at the slot image `S1aSlotImage`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2OfImage
import Fl4ProofsA64.P1.S1aR2Image
import Fl4ProofsA64.P1.S1aR2Keep
import Fl4ProofsA64.P1.MdbUt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {s s' : S}

/-! ## The capability transformers -/

def S1aIsFrame : capability.Cap → Prop
  | .Frame .. => True
  | _ => False

/-- Copying: frames stay frames, any other capability R2 reads afterwards is unchanged. -/
def S1aCopyRel (after before : capability.Cap) : Prop :=
  (S1aIsFrame after ↔ S1aIsFrame before) ∧ (¬ S1aIsFrame before → S1aR2Reads after → after = before)

/-- Moving: a capability R2 reads on either side is unchanged. -/
def S1aMoveRel (after before : capability.Cap) : Prop := S1aR2Reads after ∨ S1aR2Reads before → after = before

/-- A derived capability: never a mapped frame, and a table capability is mapped. -/
def S1aDerived (c : capability.Cap) : Prop :=
  (S1aIsFrame c → ¬ S1aR2Reads c) ∧ ∀ k, s1aTableKey c = some k → s1aTableRef c ≠ none

theorem S1aCopyRel.refl (c : capability.Cap) : S1aCopyRel c c := ⟨Iff.rfl, fun _ _ => rfl⟩

theorem S1aCopyRel.trans {a b c : capability.Cap} (first : S1aCopyRel a b) (second : S1aCopyRel b c) :
    S1aCopyRel a c := by
  refine ⟨first.1.trans second.1, fun plain reads => ?_⟩
  have eq := first.2 (fun h => plain (second.1.1 h)) reads
  exact eq.trans (second.2 plain (eq ▸ reads))

theorem S1aMoveRel.refl (c : capability.Cap) : S1aMoveRel c c := fun _ => rfl

theorem objects.update_cap_data.s1aRel (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => S1aCopyRel m c ∧ S1aMoveRel m c ⦄ := by
  refine WP.spec_mono (spec_eqv (P0.objects.update_cap_data.p0 pr data c)) fun m ⟨eq, _⟩ => ?_
  have cases : m = c ∨ ((¬ S1aR2Reads c ∧ ¬ S1aR2Reads m) ∧ ¬ S1aIsFrame c ∧ ¬ S1aIsFrame m) := by
    cases c
    case CNode p r g b =>
      simp only [objects.update_cap_data, lift, bind_ok] at eq
      split at eq
      · have same := okinj eq
        subst same
        exact Or.inr ⟨⟨id, id⟩, id, id⟩
      · obtain ⟨_, -, eq⟩ := bind_eq_ok eq
        obtain ⟨_, -, eq⟩ := bind_eq_ok eq
        have same := okinj eq
        subst same
        exact Or.inr ⟨⟨id, id⟩, id, id⟩
    all_goals (simp only [objects.update_cap_data] at eq)
    all_goals (repeat' split at eq)
    all_goals (have same := okinj eq; subst same)
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr ⟨⟨id, id⟩, id, id⟩
  rcases cases with rfl | ⟨⟨unread, unread'⟩, plain, plain'⟩
  · exact ⟨.refl _, .refl _⟩
  · exact ⟨⟨⟨fun h => absurd h plain', fun h => absurd h plain⟩, fun _ h => absurd h unread'⟩,
      fun h => h.elim (absurd · unread') (absurd · unread)⟩

theorem capability.mask_cap_rights.s1aRel (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => S1aCopyRel m c ⦄ := by
  have unread {m c : capability.Cap} (h : ¬ S1aR2Reads m) (pm : ¬ S1aIsFrame m) (pc : ¬ S1aIsFrame c) :
      S1aCopyRel m c :=
    ⟨⟨fun x => absurd x pm, fun x => absurd x pc⟩, fun _ x => absurd x h⟩
  cases c
  case Endpoint p b sd rc g gr =>
    cases sd <;> cases rc <;> cases g <;> cases gr <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (unread id id id)
  case Notification p b sd rc =>
    cases sd <;> cases rc <;>
      simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
      exact (WP.spec_ok _).2 (unread id id id)
  case Reply p g =>
    cases g <;> simp only [capability.mask_cap_rights, Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).2 (unread id id id)
  case Frame p sz rt dv mp ep asd va =>
    simp only [capability.mask_cap_rights]
    exact WP.spec_bind (P0.capability.mask_vm_rights.p0 rt r) fun _ _ =>
      (WP.spec_ok _).2 ⟨Iff.rfl, fun h => absurd trivial h⟩
  all_goals (simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (.refl _))

theorem objects.derive_cap.s1aRel (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ d, r = .Ok d → S1aCopyRel d c ∧ S1aDerived d ⦄ := by
  have plain {c : capability.Cap} (pf : ¬ S1aIsFrame c) (nk : s1aTableKey c = none) : S1aDerived c :=
    ⟨fun h => absurd h pf, fun k h => by rw [nk] at h; cases h⟩
  have gone {c : capability.Cap} (pf : ¬ S1aIsFrame c) : S1aCopyRel .Null c :=
    ⟨⟨fun h => h.elim, fun h => absurd h pf⟩, fun _ h => h.elim⟩
  cases c
  case Untyped p b i d =>
    simp only [objects.derive_cap]
    refine WP.spec_bind (P0.cdt.ensure_no_children.p0 st s slot L.total) fun r _ => ?_
    rcases r with u | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, plain id rfl⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      exact (WP.spec_ok _).2 fun _ e => by cases e
  case Frame p sz rt dv mp ep asd va =>
    simp only [objects.derive_cap]
    exact (WP.spec_ok _).2 fun _ e => by
      cases e
      exact ⟨⟨Iff.rfl, fun h => absurd trivial h⟩, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  case IrqControl =>
    simp only [objects.derive_cap]
    exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨gone id, plain id rfl⟩
  case Zombie p t m =>
    simp only [objects.derive_cap]
    exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨gone id, plain id rfl⟩
  case IoPortControl =>
    simp only [objects.derive_cap]
    exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨gone id, plain id rfl⟩
  case PageTable p m a v =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, fun h => h.elim, fun _ _ h => by cases h⟩
  case PageDirectory p m a v =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, plain id rfl⟩
  case Pdpt p m a v =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, plain id rfl⟩
  case Pml4 p m a =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, fun h => h.elim, fun _ _ h => by cases h⟩
  case Ept p l m a v =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, fun h => h.elim, fun _ _ h => by cases h⟩
  case HighVSpace p m a =>
    cases m <;> simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte, error.illegal]
    · exact (WP.spec_ok _).2 fun _ e => by cases e
    · exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, fun h => h.elim, fun _ _ h => by cases h⟩
  all_goals (simp only [objects.derive_cap]; exact (WP.spec_ok _).2 fun _ e => by cases e; exact ⟨.refl _, plain id rfl⟩)

/-- The capability Copy and Mint insert. -/
theorem cnode.copied_cap.s1aCopy (s : S) (lbl len buf src : U64) (c : capability.Cap) :
    cnode.copied_cap st s lbl len buf src c ⦃ r => ∀ nc, r = .Ok (nc, false) →
      S1aCopyRel nc c ∧ S1aDerived nc ⦄ :=
  WP.spec_mono (cnode.copied_cap.chainG (R := S1aCopyRel) (D := fun d m => S1aCopyRel d m ∧ S1aDerived d)
    S1aCopyRel.trans capability.mask_cap_rights.s1aRel
    (fun pr data c => WP.spec_mono (objects.update_cap_data.s1aRel pr data c) fun _ h => h.1)
    (objects.derive_cap.s1aRel (st := st)) s lbl len buf src c) fun _ h nc e => by
    obtain ⟨m, first, second, derived⟩ := h nc e
    exact ⟨second.trans first, derived⟩

theorem S1aDerived.same {c before : capability.Cap} (d : S1aDerived c) (rel : S1aCopyRel c before)
    (reads : S1aR2Reads c) : c = before :=
  rel.2 (fun frame => d.1 (rel.1.2 frame) reads) reads

/-! ## The slot operations -/

/-- A move into an empty slot, up to capabilities R2 does not read. -/
theorem S1aSlotImage.move (refs : S1aRefs st OS s) {src dest : U64} {c : capability.Cap} (hs : src ∈ OS)
    (hd : dest ∈ OS) (empty : capA st s dest = .Null) (new : capA st s' dest = c) (clear : capA st s' src = .Null)
    (rel : S1aMoveRel c (capA st s src))
    (keep : ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st s' z = capA st s z) : S1aSlotImage st OS s s' := by
  refine .swap refs hs hd (Or.inl (clear.trans empty.symm)) ?_ keep
  by_cases reads : S1aR2Reads c ∨ S1aR2Reads (capA st s src)
  · exact Or.inl (new.trans (rel reads))
  · exact Or.inr ⟨fun h => reads (Or.inr h), fun h => reads (Or.inl (new ▸ h))⟩

/-- `insert_with_cap` leaves its source, or turns an untyped source's free index. -/
theorem S1aCapSame.insertSource {src : U64} (full : FullA (capA st s' src) (capA st s src)) :
    S1aCapSame st s s' src := by
  rcases full with same | ⟨p, b, i, e, i1, before, after, -⟩
  · exact Or.inl same
  · exact Or.inr ⟨by rw [before]; exact id, by rw [after]; exact id⟩

section cnode

variable {H : Heap} {Cs : Set U64}
  (place : OSOK H.tcbs H.omega H.frame OS) (win : WinOK H.tcbs H.omega)
  (mdb : MdbST st OS s) (refs : S1aRefs st OS s)

include place win refs

omit mdb in
private theorem keepImage {q : S} (keep : OSKeep st OS s q) : S1aSlotImage st OS s q :=
  .ofSame refs fun _ hy => Or.inl (keep.capA hy)

omit mdb in
private theorem cdt.move_cap.s1aImage {q : S} (refsq : S1aRefs st OS q) (hma : MdbS st OS q) {src dest : U64}
    {c : capability.Cap} (hs : src ∈ OS) (hd : dest ∈ OS) (ne : src ≠ dest) (encoding : CapRt.EncWf c)
    (empty : capA st q dest = .Null) (rel : S1aMoveRel c (capA st q src)) :
    cdt.move_cap st q c src dest ⦃ s' => S1aSlotImage st OS q s' ∧ capA st s' src = .Null ∧
      ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st s' z = capA st q z ⦄ := by
  obtain ⟨prev, next⟩ := hma.lnk place hs
  refine WP.spec_mono (cdt.move_cap.lrF place (LR.self q) hs hd ne (place.canon win hd) encoding prev next) ?_
  rintro s' ⟨_, _, write, clear, keep⟩
  exact ⟨.move refsq hs hd empty write clear rel keep, clear, keep⟩

include mdb

private theorem copyMoveImage {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpMv st OS s lbl len buf dest (S1aSlotImage st OS s) := by
  intro s2 src c keep _ hs full empty eq _
  have enc : CapRt.EncWf (capA st s src) := CapRt.decodeF_encWf _ _
  have hm := cnode.copied_cap.lblT hl enc eq
  have wf := cnode.copied_cap.mv (st := st) s lbl len buf src (capA st s src) hm enc
  have rel := cnode.copied_cap.uaMG (st := st) (R := S1aMoveRel) S1aMoveRel.refl
    (fun pr data c => WP.spec_mono (objects.update_cap_data.s1aRel pr data c) fun _ h => h.2)
    s lbl len buf src (capA st s src) hm
  rw [eq, WP.spec_ok] at wf rel
  have ne : src ≠ dest := fun e => full (by rwa [e])
  have first := keepImage place win refs keep
  refine WP.spec_mono (cdt.move_cap.s1aImage place win refs (first.refs refs) (mdb.mdbS.keep keep) hs hd ne
    (wf c true rfl).2.2 (by rwa [keep.capA hd]) (by rw [keep.capA hs]; exact rel c true rfl)) ?_
  exact fun _ post => first.trans post.1

private theorem copyInsertImage {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpIns st OS s lbl len buf dest (S1aSlotImage st OS s) := by
  intro s2 src c keep _ hs full empty eq _
  have enc : CapRt.EncWf (capA st s src) := CapRt.decodeF_encWf _ _
  have hc := cnode.copied_cap.lblF hl enc eq
  have wf := cnode.copied_cap.wf (st := st) s lbl len buf src (capA st s src) hc enc
  have rel := cnode.copied_cap.s1aCopy (st := st) s lbl len buf src (capA st s src)
  rw [eq, WP.spec_ok] at wf rel
  obtain ⟨copied, derived⟩ := rel c rfl
  have ne : src ≠ dest := fun e => full (by rwa [e])
  obtain ⟨_, next⟩ := (mdb.mdbS.keep keep).lnk place hs
  have first := keepImage place win refs keep
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF place (LR.self s2) hs hd ne (place.canon win hd)
    (keep.capA hs) full (wf c false rfl).2 next)
    (cdt.insert_with_cap.srcF place hs hd ne (keep.capA hs) (wf c false rfl).2 next)) ?_
  rintro s' ⟨⟨_, _, write, _, _, stay, _⟩, turned⟩
  refine first.trans (.copy (first.refs refs) hs hd ne (by rwa [keep.capA hd]) write
    (fun reads => by rw [keep.capA hs]; exact derived.same copied reads) derived.2
    (S1aCapSame.insertSource (by rw [keep.capA hs]; exact turned)) stay)

omit place win mdb refs in
private theorem rotateRel {c nc : capability.Cap} {data : U64}
    (eq : objects.update_cap_data true data c = ok nc) (enc : CapRt.EncWf c) :
    CapRt.EncWf nc ∧ S1aMoveRel nc c := by
  have wf := objects.update_cap_data.wf true data c enc
  have rel := objects.update_cap_data.s1aRel true data c
  rw [eq, WP.spec_ok] at wf rel
  exact ⟨wf, rel.2⟩

private theorem rotateSwapImage {dest : U64} :
    RtSw st OS s dest (S1aSlotImage st OS s) := by
  intro s3 src pivot sd pd c d keep _ hs hp ne _ _ _ _ ec ed _ _
  obtain ⟨fc, mc⟩ := rotateRel ec (CapRt.decodeF_encWf _ _)
  obtain ⟨fd, md⟩ := rotateRel ed (CapRt.decodeF_encWf _ _)
  have h := mdb.mdbS.keep keep
  obtain ⟨prev1, next1⟩ := h.lnk place hs
  obtain ⟨prev2, next2⟩ := h.lnk place hp
  have first := keepImage place win refs keep
  refine WP.spec_mono (cdt.swap.lrWF place (LR.self s3) hs hp ne.symm (place.canon win hs)
    (place.canon win hp) fc fd prev1 next1 prev2 next2) ?_
  rintro s' ⟨_, _, es, ep, stay⟩
  have moved {after : capability.Cap} {x y : U64} (hy : y ∈ OS) (new : capA st s' x = after)
      (rel : S1aMoveRel after (capA st s y)) :
      capA st s' x = capA st s3 y ∨ (¬ S1aR2Reads (capA st s3 y) ∧ ¬ S1aR2Reads (capA st s' x)) := by
    rw [keep.capA hy]
    by_cases reads : S1aR2Reads after ∨ S1aR2Reads (capA st s y)
    · exact Or.inl (new.trans (rel reads))
    · exact Or.inr ⟨fun h => reads (Or.inr h), fun h => reads (Or.inl (new ▸ h))⟩
  exact first.trans (.swap (first.refs refs) hs hp (moved hp es md) (moved hs ep mc) stay)

private theorem rotateMoveImage {dest : U64} (hd : dest ∈ OS) :
    RtMv st OS s dest (S1aSlotImage st OS s) := by
  intro s3 src pivot sd pd c d keep _ hs hp ne npd _ full nsd empty ec ed _ nonnull
  obtain ⟨fc, mc⟩ := rotateRel ec (CapRt.decodeF_encWf _ _)
  obtain ⟨fd, md⟩ := rotateRel ed (CapRt.decodeF_encWf _ _)
  have same := keep.capA hp
  have empty3 : capA st s3 dest = .Null := by rwa [keep.capA hd]
  have m3 := mdb.mdbS.keep keep
  have alike := objects.update_cap_data.al true pd (capA st s pivot)
  rw [ed, WP.spec_ok] at alike
  have first := keepImage place win refs keep
  refine WP.spec_mono (WP.spec_and
    (cdt.move_cap.mdbS place m3 hp (by rwa [same]) hd empty3 (place.canon win hd) fd nonnull
      (by rw [same]; exact alike.ne nonnull))
    (cdt.move_cap.s1aImage place win refs (first.refs refs) m3 hp hd npd fd empty3 (by rw [same]; exact md))) ?_
  rintro s4 ⟨m4, i4, clear, stay⟩
  have original : capA st s4 src = capA st s src := (stay src hs ne.symm nsd).trans (keep.capA hs)
  have second := first.trans i4
  refine WP.spec_mono (cdt.move_cap.s1aImage place win refs (second.refs refs) m4 hs hp ne.symm fc clear
    (by rw [original]; exact mc)) fun _ post => ?_
  exact second.trans post.1

variable {A : Type _} {ar : machine.Arch A} {Rp Nt X : Set U64}
  {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (queues : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
  (slots : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s)
  (extras : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
include queues slots extras

private theorem cnode.decode_copy.s1aImage {lbl len buf dest : U64} (hd : dest ∈ OS)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => S1aSlotImage st OS s r.2 ⦄ :=
  cnode.decode_copy.genR place queues (keepImage place win refs (OSKeep.rfl' s))
    (fun sl hsl hn i d => lookup_src_in slots _ (RootOK.of_slot slots (extras sl hsl hn) (capA_eq s sl)) i d)
    ((copyMoveImage place win mdb refs hl hd).toR _) ((copyInsertImage place win mdb refs hl hd).toR _)

private theorem cnode.decode_rotate.s1aImage {len buf dest : U64} (hd : dest ∈ OS) :
    cnode.decode_rotate st s len buf extra dest ⦃ r => S1aSlotImage st OS s r.2 ⦄ :=
  cnode.decode_rotate.genPR (Pv := fun _ => True) place queues slots
    (keepImage place win refs (OSKeep.rfl' s)) extras
    (fun sl hsl hn i d => WP.spec_mono
      (lookup_piv_in slots _ (RootOK.of_slot slots (extras sl hsl hn) (capA_eq s sl)) i d)
      fun _ h x e => ⟨h x e, trivial⟩)
    (((rotateSwapImage place win mdb refs).toP _).toR _) (((rotateMoveImage place win mdb refs hd).toP _).toR _)

/-- Copy, mint, move, mutate and rotate keep the image of the capabilities R2 reads. -/
theorem cnode.decode.s1aImage (a : A) {lbl len buf : U64} (c : capability.Cap) (root : RootOK OS c)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate) :
    cnode.decode st ar s a lbl len c buf extra ⦃ _ s' _ => S1aSlotImage st OS s s' ⦄ :=
  cnode.decode.cnodeG (keepImage place win refs (OSKeep.rfl' s)) a labels c (lookup_tgt_in slots c root)
    (fun hl _ hd => cnode.decode_copy.s1aImage place win mdb refs queues slots extras hd hl)
    fun _ hd => cnode.decode_rotate.s1aImage place win mdb refs queues slots extras hd

end cnode

/-- **The CNode Copy, Mint, Move, Mutate and Rotate arm keeps R2.** -/
theorem syscall.decode_invocation.cnodeExactR2
    {H : Heap} {Cs Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat}
    {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop} {c : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot lbl : U64}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (source : obj.Slot.cap st slot s = ok c) (family : capFam c = .cnode)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot c blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  obtain ⟨_, _, queues⟩ := D.bxi.1
  have refs := h.capRefs.refs
  have image : syscall.decode_invocation st ar s a lbl len slot c blk call don fp buf extra ⦃ _ s' _ =>
      S1aSlotImage st OS s s' ⦄ :=
    syscall.decode_invocation.cnodeG (.ofSame refs fun _ _ => Or.inl rfl) a len slot c blk call don fp buf extra
      family (cnode.decode.s1aImage P.os P.win B.sys.stz.1.1 refs queues P.ty P.ext a c
        (RootOK.of_slot P.ty P.src source) labels)
  exact WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.cnode_armQIKAt D P B Y I.del.vr a len blk call don fp buf labels family source)
    image) fun _ ⟨⟨_, _, mem⟩, slots⟩ => h.ofImage mem.1 (mem.vsKeep I.del.vr I.fu) slots

end Fl4ProofsA64.P1.W7.R.ST
