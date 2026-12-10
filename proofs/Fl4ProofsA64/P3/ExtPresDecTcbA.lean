/-
P3x (aarch64, a64p8 W4-p3x V2 S3b, TCB half): **`NE` across the TCB decode.** Every `ok` outcome of the TCB decoders
from a state with `NE`, for a thread cap and extra caps that are not extension caps, satisfies `ept_TcbOk`:

* the decoders that install caps (`decodeSetIpcBuffer`, `decodeCvSpace`, `decodeSetSpace`, `decodeTcbConfigure`,
  `decodeSetTimeoutEp`, `decodeSetSchedParams`; `epdt_BufOk` / `epdt_CvOk` carry the buffer and root caps between them)
  and those that do not (registers, notification binding, TLS base, flags, priorities), and the dispatch
  **`epdt_decodeTcb`** over `decodeTcbInvocation`;
* FL4's variants: `fl4DecodeTcbConfigure` / `fl4DecodeSetSpace` (the Stage-2-root branch is unreachable for non-extension
  caps, `epdt_mapped_false`), `decodeSetHighVSpace` (the new cap is the null cap), and the dispatch
  **`epdt_fl4DecodeTcb`** over `fl4DecodeTcbInvocation` with `epdt_FTcbOk` (TCB payload `ept_TcbOk`, `SetHighVSpace`
  payload not an extension cap).

Named premises: [S] the extra caps are not extension caps (`epdt_ExcOk`); the invoked cap is a thread cap (the case of
`decode_invocation`). No [J] / [P] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresDecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

local macro "hs" : tactic => `(tactic| refine HE.bind (HE.of_pres (by epie)) (fun _ _ => ?_))

theorem HE.mono' {ε α : Type} {P Q : α → Prop} {m : NonDetE (State Unit) ε α} (h : ∀ a, P a → Q a) (hm : HE P m) : HE Q m :=
  fun σ hN x hx => ⟨(hm σ hN x hx).1, fun a ha => h a ((hm σ hN x hx).2 a ha)⟩

/-- **[S]** the extra caps are not extension caps. -/
def epdt_ExcOk (excs : List (Cap × CslotPtr)) : Prop := ∀ x ∈ excs, ¬ IsExtCap x.1

theorem epdt_whenE {c : Prop} [Decidable c] {ε α : Type} {e : ε} {Q : α → Prop}
    {f : Unit → NonDetE (State Unit) ε α} (hf : ¬ c → HE Q (f ())) :
    HE Q (NonDetE.whenE c (NonDetE.throwError e) >>= f) := by
  unfold NonDetE.whenE
  by_cases hc : c
  · rw [if_pos hc]; exact HE.bind (P := fun _ => False) (HE.throw e) (fun _ h => h.elim)
  · rw [if_neg hc]; exact HE.bind (P := fun _ => True) (HE.pure trivial) (fun _ _ => hf hc)

theorem epdt_unlessE {c : Prop} [Decidable c] {ε α : Type} {e : ε} {Q : α → Prop}
    {f : Unit → NonDetE (State Unit) ε α} (hf : c → HE Q (f ())) :
    HE Q (NonDetE.unlessE c (NonDetE.throwError e) >>= f) := by
  unfold NonDetE.unlessE
  by_cases hc : c
  · rw [if_pos hc]; exact HE.bind (P := fun _ => True) (HE.pure trivial) (fun _ _ => hf hc)
  · rw [if_neg hc]; exact HE.bind (P := fun _ => False) (HE.throw e) (fun _ h => h.elim)

theorem epdt_get {α : Type} [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) : the l[i]? ∈ l := by
  have e : l[i]? = some l[i] := List.getElem?_eq_getElem h
  rw [e]
  exact List.getElem_mem h

theorem epdt_none : ept_OptCapOk none := fun _ h => by cases h
theorem epdt_some {c : Cap} {s : CslotPtr} (h : ¬ IsExtCap c) : ept_OptCapOk (some (c, s)) :=
  fun x hx => by cases hx; exact h

theorem epdt_some' {c : Cap × CslotPtr} (h : ¬ IsExtCap c.1) : ept_OptCapOk (some c) :=
  fun x hx => by cases hx; exact h

theorem epdt_checkHandlerEp (pos : Nat) (hs : Cap × CslotPtr) (h : ¬ IsExtCap hs.1) :
    HE (fun x => ¬ IsExtCap x.1) (checkHandlerEp (Z := Unit) pos hs) := by
  unfold checkHandlerEp
  exact epdt_unlessE (fun _ => HE.pure h)

/-! ## The decoders that install caps -/

instance (v : VSpaceRef) (c : Cap) : PIE NeR (checkValidIpcBuffer (Z := Unit) v c) := ⟨by unfold checkValidIpcBuffer; epie⟩
instance (n : Data) (a : ObjRef) : PIE NeR (checkPrio (Z := Unit) n a) := ⟨by unfold checkPrio; epie⟩


/-- The IPC buffer's cap of a decoded invocation (as `tcNewBuffer`) is not an extension cap. -/
def epdt_BufOk (i : TcbInvocation) : Prop := ∀ p fr, i.tcNewBuffer = some (p, fr) → ept_OptCapOk fr

/-- The new CSpace / VSpace roots of a decoded invocation are not extension caps. -/
def epdt_CvOk (i : TcbInvocation) : Prop := ept_OptCapOk i.tcNewCroot ∧ ept_OptCapOk i.tcNewVroot

theorem epdt_setIpcBuffer (args : List Data) (t : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excs) :
    HE (fun i => ept_TcbOk i ∧ epdt_BufOk i) (decodeSetIpcBuffer (Z := Unit) args (.threadCap t) slot excs) := by
  unfold decodeSetIpcBuffer
  refine epdt_whenE (fun _ => ?_)
  refine epdt_whenE (fun h2 => ?_)
  refine HE.bind (HE.of_pres (by epie)) (fun buffer _ => ?_)
  have hm := hx _ (epdt_get excs 0 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) hm) (fun r hr => ?_)
  obtain ⟨bcap, bslot⟩ := r
  dsimp only at hr ⊢
  refine HE.bind (P := ept_OptCapOk) (HE.ite' (HE.pure epdt_none) ?_) (fun newbuf hnb => ?_)
  · refine HE.bind (epv_deriveCap bslot bcap hr) (fun bufferCap hb => ?_)
    hs
    exact HE.pure (epdt_some hb)
  · refine HE.pure ⟨?_, fun p fr h => ?_⟩
    · unfold ept_TcbOk
      exact ⟨epdt_none, epdt_none, epdt_none, epdt_none, fun p fr h => by cases h; exact hnb⟩
    · cases h; exact hnb

theorem epdt_setTimeoutEp (t : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr)) (hx : epdt_ExcOk excs) :
    HE ept_TcbOk (decodeSetTimeoutEp (Z := Unit) (.threadCap t) slot excs) := by
  unfold decodeSetTimeoutEp
  refine epdt_whenE (fun h1 => ?_)
  have hm := hx _ (epdt_get excs 0 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) hm) (fun r hr => ?_)
  refine HE.bind (epdt_checkHandlerEp 1 r hr) (fun handler hh => ?_)
  refine HE.pure ?_
  unfold ept_TcbOk
  exact ⟨epdt_none, epdt_some hh, epdt_none, epdt_none, fun p fr h => by cases h⟩

theorem epdt_derive (slot : CslotPtr) (data : Data) (c : Cap) (h : ¬ IsExtCap c) :
    HE (fun x => ¬ IsExtCap x) (deriveCap (Z := Unit) slot ((if data = 0 then id else updateCapData false data) c)) :=
  epv_deriveCap _ _ (by split_ifs <;> first | exact h | exact epd_updateCapData _ _ h)

theorem epdt_cvSpace (args : List Data) (t : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE (fun i => ept_TcbOk i ∧ epdt_CvOk i) (decodeCvSpace (Z := Unit) args (.threadCap t) slot excaps) := by
  unfold decodeCvSpace
  refine epdt_whenE (fun h1 => ?_)
  hs; hs
  have h0 := hx _ (epdt_get excaps 0 (by omega))
  have h1' := hx _ (epdt_get excaps 1 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) h0) (fun crootArg hcr => ?_)
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) h1') (fun vrootArg hvr => ?_)
  hs; hs
  refine epdt_unlessE (fun _ => ?_)
  refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) hcr) (fun crootCap hcc => ?_)
  hs
  refine HE.bind (epdt_derive _ _ _ hcc) (fun crootCap' hc' => ?_)
  refine epdt_unlessE (fun _ => ?_)
  refine HE.bind (HE.pure (Q := fun x : Cap × CslotPtr => ¬ IsExtCap x.1) hc') (fun croot hcroot => ?_)
  refine HE.bind (HE.pure (Q := fun c => ¬ IsExtCap c) hvr) (fun vrootCap hvc => ?_)
  hs
  refine HE.bind (epdt_derive _ _ _ hvc) (fun vrootCap' hv' => ?_)
  refine epdt_unlessE (fun _ => ?_)
  refine HE.bind (HE.pure (Q := fun x : Cap × CslotPtr => ¬ IsExtCap x.1) hv') (fun vroot hvroot => ?_)
  refine HE.pure ⟨?_, epdt_some' hcroot, epdt_some' hvroot⟩
  unfold ept_TcbOk
  exact ⟨epdt_none, epdt_none, epdt_some' hcroot, epdt_some' hvroot, fun p fr h => by cases h⟩

theorem epdt_setPriority (args : List Data) (t : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr)) :
    HE ept_TcbOk (decodeSetPriority (Z := Unit) args (.threadCap t) slot excs) := by
  unfold decodeSetPriority
  refine epdt_whenE (fun _ => ?_)
  hs
  try dsimp only
  split
  · hs
    try dsimp only
    hs
    refine HE.pure ?_
    unfold ept_TcbOk
    exact epdt_none
  · exact HE.bind (P := fun _ => False) (HE.throw _) (fun _ h => h.elim)

theorem epdt_setMcpriority (args : List Data) (t : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr)) :
    HE ept_TcbOk (decodeSetMcpriority (Z := Unit) args (.threadCap t) slot excs) := by
  unfold decodeSetMcpriority
  refine epdt_whenE (fun _ => ?_)
  hs
  try dsimp only
  split
  · hs
    try dsimp only
    hs
    refine HE.pure ?_
    unfold ept_TcbOk
    exact epdt_none
  · exact HE.bind (P := fun _ => False) (HE.throw _) (fun _ h => h.elim)

theorem epdt_setSpace (args : List Data) (t : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE ept_TcbOk (decodeSetSpace (Z := Unit) args (.threadCap t) slot excaps) := by
  unfold decodeSetSpace
  refine epdt_whenE (fun h1 => ?_)
  refine HE.bind (epdt_cvSpace _ t slot ((excaps.drop 1).take 2)
    (fun x hxm => hx x (List.mem_of_mem_drop (List.mem_of_mem_take hxm)))) (fun space hsp => ?_)
  have hm := hx _ (epdt_get excaps 0 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) hm) (fun fhArg hfh => ?_)
  refine HE.bind (epdt_checkHandlerEp 1 fhArg hfh) (fun fault hf => ?_)
  refine HE.pure ?_
  unfold ept_TcbOk
  exact ⟨epdt_some' hf, epdt_none, hsp.2.1, hsp.2.2, fun p fr h => by cases h⟩

theorem epdt_configure (args : List Data) (t : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE ept_TcbOk (decodeTcbConfigure (Z := Unit) args (.threadCap t) slot excaps) := by
  unfold decodeTcbConfigure
  refine epdt_whenE (fun _ => ?_)
  refine epdt_whenE (fun h2 => ?_)
  hs
  have hm := hx _ (epdt_get excaps 2 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) hm) (fun bufferCap hb => ?_)
  refine HE.bind (epdt_setIpcBuffer _ t slot [bufferCap]
    (fun x hxm => by simp at hxm; subst hxm; exact hb)) (fun setParams hp => ?_)
  refine HE.bind (epdt_cvSpace _ t slot (excaps.take 2)
    (fun x hxm => hx x (List.mem_of_mem_take hxm))) (fun setSpace hsp => ?_)
  refine HE.pure ?_
  unfold ept_TcbOk
  exact ⟨epdt_none, epdt_none, hsp.2.1, hsp.2.2, fun p fr h => hp.2 p fr h⟩

instance (p : ObjRef) : PI NeR (getScReleased (Z := Unit) p) := ⟨by unfold getScReleased; pi⟩

instance (c : Cap) (s : CslotPtr) (sc : Cap) : PIE NeR (decodeUpdateSc (Z := Unit) c s sc) :=
  ⟨by unfold decodeUpdateSc; epie⟩

theorem epdt_setSchedParams (args : List Data) (t : ObjRef) (slot : CslotPtr) (excs : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excs) :
    HE ept_TcbOk (decodeSetSchedParams (Z := Unit) args (.threadCap t) slot excs) := by
  unfold decodeSetSchedParams
  refine epdt_whenE (fun _ => ?_)
  refine epdt_whenE (fun h2 => ?_)
  hs; hs; hs; hs
  have hm := hx _ (epdt_get excs 2 (by omega))
  refine HE.bind (HE.pure (Q := fun x => ¬ IsExtCap x.1) hm) (fun fhArg hfh => ?_)
  try dsimp only
  split
  · hs
    try dsimp only
    hs; hs; hs
    refine HE.bind (epdt_checkHandlerEp 3 fhArg hfh) (fun fh hf => ?_)
    refine HE.pure ?_
    unfold ept_TcbOk
    exact epdt_some' hf
  · exact HE.bind (P := fun _ => False) (HE.throw _) (fun _ h => h.elim)

/-! ## The decoders that install no cap -/

local macro "hdec" : tactic => `(tactic| repeat' (first
  | exact HE.throw _
  | (refine HE.pure ?_; show True; trivial)
  | refine HE.ite' ?_ ?_
  | hs
  | split))

theorem epdt_readRegisters (args : List Data) (t : ObjRef) :
    HE ept_TcbOk (decodeReadRegisters (Z := Unit) args (.threadCap t)) := by
  unfold decodeReadRegisters; hdec

theorem epdt_writeRegisters (args : List Data) (t : ObjRef) :
    HE ept_TcbOk (decodeWriteRegisters (Z := Unit) args (.threadCap t)) := by
  unfold decodeWriteRegisters; hdec

theorem epdt_copyRegisters (args : List Data) (t : ObjRef) (ec : List Cap) :
    HE ept_TcbOk (decodeCopyRegisters (Z := Unit) args (.threadCap t) ec) := by
  unfold decodeCopyRegisters; hdec

theorem epdt_bindNotification (t : ObjRef) (excs : List (Cap × CslotPtr)) :
    HE ept_TcbOk (decodeBindNotification (Z := Unit) (.threadCap t) excs) := by
  unfold decodeBindNotification; hdec

theorem epdt_unbindNotification (t : ObjRef) :
    HE ept_TcbOk (decodeUnbindNotification (Z := Unit) (.threadCap t)) := by
  unfold decodeUnbindNotification; hdec

theorem epdt_setTlsBase (args : List Data) (t : ObjRef) :
    HE ept_TcbOk (decodeSetTlsBase (Z := Unit) args (.threadCap t)) := by
  unfold decodeSetTlsBase; hdec

theorem epdt_setFlags (args : List Data) (t : ObjRef) :
    HE ept_TcbOk (decodeSetFlags (Z := Unit) args (.threadCap t)) := by
  unfold decodeSetFlags; hdec

/-! ## The dispatch -/

theorem epdt_decodeTcb (label : Data) (args : List Data) (t : ObjRef) (slot : CslotPtr)
    (excs : List (Cap × CslotPtr)) (hx : epdt_ExcOk excs) :
    HE ept_TcbOk (decodeTcbInvocation (Z := Unit) label args (.threadCap t) slot excs) := by
  unfold decodeTcbInvocation
  split
  all_goals first
    | exact epdt_readRegisters args t
    | exact epdt_writeRegisters args t
    | exact epdt_copyRegisters args t _
    | (refine HE.pure ?_; show True; trivial)
    | exact epdt_configure args t slot excs hx
    | exact epdt_setPriority args t slot excs
    | exact epdt_setMcpriority args t slot excs
    | exact epdt_setSchedParams args t slot excs hx
    | exact epdt_setTimeoutEp t slot excs hx
    | (exact HE.mono' (fun _ h => h.1) (epdt_setIpcBuffer args t slot excs hx))
    | exact epdt_setSpace args t slot excs hx
    | exact epdt_bindNotification t excs
    | exact epdt_unbindNotification t
    | exact epdt_setTlsBase args t
    | exact epdt_setFlags args t
    | exact HE.throw _

/-! ## FL4's TCB decode -/

theorem epdt_mapped_false {c : Cap} (h : ¬ IsExtCap c) : fl4MappedStage2Root c = false := by
  unfold fl4MappedStage2Root
  split <;> first | exact absurd trivial h | rfl

theorem epdt_fl4Configure (args : List Data) (t : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE ept_TcbOk (fl4DecodeTcbConfigure (Z := Unit) args (.threadCap t) slot excaps) := by
  unfold fl4DecodeTcbConfigure
  split_ifs with hm
  · refine epdt_whenE (fun _ => ?_)
    refine epdt_whenE (fun h2 => ?_)
    have := epdt_mapped_false (hx _ (epdt_get excaps 1 (by omega)))
    rw [this] at hm
    exact absurd hm (by decide)
  · exact epdt_configure args t slot excaps hx

theorem epdt_fl4SetSpace (args : List Data) (t : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE ept_TcbOk (fl4DecodeSetSpace (Z := Unit) args (.threadCap t) slot excaps) := by
  unfold fl4DecodeSetSpace
  split_ifs with hm
  · refine epdt_whenE (fun h2 => ?_)
    have := epdt_mapped_false (hx _ (epdt_get excaps 2 (by omega)))
    rw [this] at hm
    exact absurd hm (by decide)
  · exact epdt_setSpace args t slot excaps hx

theorem epdt_liftME {ε α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β} {m : NonDetE (State Unit) ε α}
    (hm : HE P m) (hf : ∀ a, P a → Q (f a)) : HE Q (NonDetE.liftME f m) := by
  unfold NonDetE.liftME
  exact HE.bind hm (fun a ha => HE.pure (hf a ha))

theorem epdt_setHighVSpace (target : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr))
    (hx : epdt_ExcOk excaps) :
    HE (fun i => ¬ IsExtCap i.newCap) (decodeSetHighVSpace (Z := Unit) target slot excaps) := by
  unfold decodeSetHighVSpace
  split
  · exact HE.throw _
  · rename_i c src rest
    have hc := hx _ (List.mem_cons_self ..)
    split
    · exact HE.pure (fun h => h)
    · rename_i p asid
      exact absurd trivial hc
    · exact HE.throw _

/-- The decoded FL4 TCB invocation's cap payloads (`TCB` and `SetHighVSpace`) are not extension caps. -/
def epdt_FTcbOk : Fl4Invocation → Prop
  | .invokeTCB i => ept_TcbOk i
  | .invokeSetHighVSpace i => ¬ IsExtCap i.newCap
  | _ => True

theorem epdt_fl4DecodeTcb (l : Fl4Label) (args : List Data) (t : ObjRef) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (hx : epdt_ExcOk excaps) :
    HE epdt_FTcbOk (fl4DecodeTcbInvocation (Z := Unit) l args (.threadCap t) slot excaps buffer) := by
  unfold fl4DecodeTcbInvocation
  split
  · exact epdt_liftME (epdt_fl4Configure args t slot excaps hx) (fun a h => h)
  · exact epdt_liftME (epdt_fl4SetSpace args t slot excaps hx) (fun a h => h)
  · exact epdt_liftME (P := fun _ => True) (HE.of_pres (by unfold decodeFl4SetFlags; epie)) (fun a _ => trivial)
  · exact epdt_liftME (epdt_setHighVSpace _ slot excaps hx) (fun a h => h)
  · split
    · rename_i d hd
      refine epdt_liftME (P := fun _ => True) (HE.of_pres ?_) (fun a _ => trivial)
      unfold decodeFl4TcbExt? at hd
      split at hd <;> first
        | (cases hd; unfold decodeFl4FpuTransfer; epie)
        | (cases hd; unfold decodeFl4SetTimer; epie)
        | (cases hd; unfold decodeFl4SetPacKeys; epie)
        | (cases hd)
    · exact epdt_liftME (epdt_decodeTcb _ args t slot excaps hx) (fun a h => h)
  · exact epdt_liftME (epdt_decodeTcb _ args t slot excaps hx) (fun a h => h)

end

end Fl4ProofsA64.P3.Sched
