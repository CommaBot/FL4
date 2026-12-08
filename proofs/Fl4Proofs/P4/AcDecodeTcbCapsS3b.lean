/-
P4 (DESIGN.md §9), S3b, AArch64: **decode lemmas and perform arms for the TCB cap installs**: Configure, SetSpace,
SetIPCBuffer, SetTimeoutEndpoint (all `threadControlCaps`) and SetHighVSpace. The authority of an installed cap
(`InstOk`) mentions no state, so it needs no carry from the decode state.

Hooks left in statements: S2f's `FinRest`. `ArchFinOk` **[W]** (S4). No other premises.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcTcbInstQ
import Fl4Proofs.P4.AcPerformArmsS3b
import Fl4Proofs.P4.AcTcbThread
import Fl4Proofs.P4.AcTcbInst
import Fl4Proofs.P4.AcCsDeriveM
import Fl4Proofs.P4.AcCsDerive2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- No wrapping range of a frame cap, native or Stage-2 (`derive_cap` turns a Stage-2 frame into a native one). -/
def SrcBound (c : Cap) : Prop := FrameBound c

/-- Every extra cap is held, with no wrapping frame range, in a slot of the subject's objects. -/
def ExHeld (aag : PASX L) (σ : State Unit) (ex : List (Cap × CslotPtr)) : Prop :=
  ∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1 ∧ SrcBound c.1

theorem ExHeld.sub {ex ex' : List (Cap × CslotPtr)} (h : ExHeld aag σ ex) (s : ∀ c ∈ ex', c ∈ ex) :
    ExHeld aag σ ex' := fun c hc => h c (s c hc)

theorem ExHeld.get {ex : List (Cap × CslotPtr)} (h : ExHeld aag σ ex) {i : Nat} (hi : i < ex.length) :
    aag.objAbs (the ex[i]?).2.1 = aag.subject ∧ capsOfState σ (the ex[i]?).2 = some (the ex[i]?).1 ∧
      SrcBound (the ex[i]?).1 :=
  h _ (the_getElem_mem ex i hi)

/-- An install of a cap derived from a held one (not a Reply cap) into the subject's thread. -/
theorem instOk_one (hp : PasRefined aag σ) {target : ObjRef} (ht : aag.objAbs target = aag.subject)
    {c nc : Cap} {src : CslotPtr} (hs : aag.objAbs src.1 = aag.subject) (hc : capsOfState σ src = some c)
    (hd : AuthDerived nc c) (hnr : ∀ r r', nc ≠ .replyCap r r') (hfb : FrameBound nc) :
    InstOk aag target (some (nc, src)) := by
  intro nc' src' e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have P : CapPolicyOk aag σ target nc :=
    ((CapPolicyOk.of_slot hp hc).of_derived hd (fun _ _ h => h)).relabel (ht.trans hs.symm)
  exact ⟨hs, fun σ' => P.stateFree hnr σ', hfb⟩

theorem instOk_none (target : ObjRef) : InstOk aag target none := fun _ _ e => by cases e

theorem frameWrap_derive {slot : CslotPtr} {c nc : Cap} {s' : State Unit} (hfb : FrameWrap c)
    (h : (Except.ok nc, s') ∈ ((deriveCap slot c : SEMonad Unit Cap) σ).1) : FrameWrap nc := by
  have ret : ∀ {d : Cap}, (Except.ok nc, s') ∈ ((NonDetE.returnOk d : SEMonad Unit Cap) σ).1 → nc = d :=
    fun hd => (returnOkE_ok hd).1
  intro dev p R mt sz md e
  unfold deriveCap at h
  cases c with
  | archObjectCap a =>
    simp only at h
    cases a with
    | pageCap d r R' m pg md' =>
      simp only [archDeriveCap] at h
      rw [ret h] at e
      cases e
      exact hfb _ _ _ _ _ _ rfl
    | pageTableCap q m =>
      cases m <;> simp only [archDeriveCap] at h <;> first | (thr h) | (rw [ret h] at e; cases e)
    | pageDirectoryCap q m =>
      cases m <;> simp only [archDeriveCap] at h <;> first | (thr h) | (rw [ret h] at e; cases e)
    | pdPointerTableCap q m =>
      cases m <;> simp only [archDeriveCap] at h <;> first | (thr h) | (rw [ret h] at e; cases e)
    | pml4Cap q m =>
      cases m <;> simp only [archDeriveCap] at h <;> first | (thr h) | (rw [ret h] at e; cases e)
    | eptCap q l m =>
      cases m <;> simp only [archDeriveCap] at h <;> first | (thr h) | (rw [ret h] at e; cases e)
    | _ =>
      simp only [archDeriveCap] at h
      first | (thr h) | (rw [ret h] at e; cases e)
  | untypedCap a b d f =>
    obtain ⟨_, _, -, h2⟩ := bindE_ok h
    rw [(returnOkE_ok h2).1] at e; cases e
  | _ => rw [ret h] at e; cases e

/-- A derived cap carries a user-half address if the source does: a mapped table cap is copied, a frame cap is unmapped. -/
theorem vaBound_derive {slot : CslotPtr} {c nc : Cap} {s' : State Unit} (hva : VaBound c)
    (h : (Except.ok nc, s') ∈ ((deriveCap slot c : SEMonad Unit Cap) σ).1) : VaBound nc := by
  have ret : ∀ {d : Cap}, (Except.ok nc, s') ∈ ((NonDetE.returnOk d : SEMonad Unit Cap) σ).1 → nc = d :=
    fun hd => (returnOkE_ok hd).1
  intro ac a v e mp
  unfold deriveCap at h
  cases c with
  | archObjectCap a0 =>
    simp only at h
    have fin : ∀ {d : Cap}, (Except.ok nc, s') ∈ ((NonDetE.returnOk d : SEMonad Unit Cap) σ).1 →
        d = .archObjectCap a0 → nc = .archObjectCap a0 := fun hd e' => (ret hd).trans e'
    cases a0 <;> first
      | (simp only [archDeriveCap] at h; first
          | (thr h)
          | (have h1 := fin h rfl; rw [h1] at e; cases e; exact hva _ a v rfl mp)
          | (rw [ret h] at e; cases e; simp [MappedAt] at mp)
          | (rw [ret h] at e; cases e))
      | (rename_i q m; cases m <;> simp only [archDeriveCap] at h <;> first
          | (thr h)
          | (have h1 := fin h rfl; rw [h1] at e; cases e; exact hva _ a v rfl mp))
  | untypedCap a b d f =>
    obtain ⟨_, _, -, h2⟩ := bindE_ok h
    rw [(returnOkE_ok h2).1] at e; cases e
  | _ => rw [ret h] at e; cases e

theorem frameBound_derive {slot : CslotPtr} {c nc : Cap} {s' : State Unit} (hfb : SrcBound c)
    (h : (Except.ok nc, s') ∈ ((deriveCap slot c : SEMonad Unit Cap) σ).1) : FrameBound nc :=
  ⟨frameWrap_derive hfb.1 h, vaBound_derive hfb.2 h⟩

/-- What a decoded `threadControlCaps` for thread `t` installs. -/
def CapsOk (aag : PASX L) (t : ObjRef) : TcbInvocation → Prop
  | .threadControlCaps tg _ fh th cr vr buf => tg = t ∧ InstOk aag t fh ∧ InstOk aag t th ∧ InstOk aag t cr ∧
      InstOk aag t vr ∧ ∀ ptr o, buf = some (ptr, o) → InstOk aag t o
  | _ => False

theorem handlerEp_inst (hp : PasRefined aag σ) {target : ObjRef} (ht : aag.objAbs target = aag.subject)
    {x : Cap × CslotPtr} (hs : aag.objAbs x.2.1 = aag.subject) (hc : capsOfState σ x.2 = some x.1)
    {pos : Nat} {r : Cap × CslotPtr} {s s' : State Unit}
    (h : (Except.ok r, s') ∈ ((checkHandlerEp pos x : SEMonad Unit (Cap × CslotPtr)) s).1) :
    InstOk aag target (some r) := by
  unfold checkHandlerEp at h
  obtain ⟨hv, h⟩ := bindE_unless h
  rw [(returnOkE_ok h).1]
  obtain ⟨c, sl⟩ := x
  have hv' : validFaultHandler c := hv
  refine instOk_one hp ht hs hc (AuthDerived.refl _) (fun r r' e => ?_)
    ⟨fun dev p R mt sz md e => ?_, fun ac a v e _ => ?_⟩ <;>
  (rcases hv' with ⟨hep, -⟩ | h0
   · rw [e] at hep; simp [isEpCap] at hep
   · rw [e] at h0; cases h0)

theorem ipcBuffer_ok (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetIpcBuffer args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    CapsOk aag (objRefOf cap) inv := by
  unfold decodeSetIpcBuffer at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨hne, h⟩ := bindE_when h
  obtain ⟨buffer, _, h1, h⟩ := bindE_ok h
  obtain ⟨b, _, h2, h⟩ := bindE_ok h
  rw [(returnOkE_ok h2).1] at h
  obtain ⟨hs, hc, hfb⟩ := hx.get (i := 0) (by omega)
  rcases e : the ex[0]? with ⟨bcap, bslot⟩
  rw [e] at h hs hc hfb
  dsimp only at h hs hc hfb
  obtain ⟨newbuf, _, h3, h4⟩ := bindE_ok h
  rw [(returnOkE_ok h4).1]
  refine ⟨rfl, instOk_none _, instOk_none _, instOk_none _, instOk_none _, fun ptr o eo => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at eo
  obtain ⟨-, rfl⟩ := eo
  split at h3
  · rw [(returnOkE_ok h3).1]; exact instOk_none _
  · obtain ⟨nc, _, h5, h6⟩ := bindE_ok h3
    obtain ⟨_, _, h7, h8⟩ := bindE_ok h6
    rw [(returnOkE_ok h8).1]
    refine instOk_one hp ht hs hc (deriveCap_derived h5).1 (fun r r' e => ?_) (frameBound_derive hfb h5)
    unfold checkValidIpcBuffer at h7
    rw [e] at h7
    thr h7

/-- The CSpace / VSpace roots: both the l4v and the Stage-2 decoder end in these two derivations. -/
theorem root_inst (hp : PasRefined aag σ) {target : ObjRef} (ht : aag.objAbs target = aag.subject)
    {c nc : Cap} {src : CslotPtr} (hs : aag.objAbs src.1 = aag.subject) (hc : capsOfState σ src = some c)
    {preserve : Bool} {w : Data} {s s' : State Unit}
    (h : (Except.ok nc, s') ∈ ((deriveCap src ((if w = 0 then id else updateCapData preserve w) c) :
      SEMonad Unit Cap) s).1)
    (hk : isCnodeCap nc = true ∨ isValidVtableRoot nc) :
    InstOk aag target (some (nc, src)) := by
  have hd : AuthDerived nc c := by
    refine (deriveCap_derived h).1.trans ?_
    split
    · exact AuthDerived.refl _
    · exact authDerived_updateCapData _ _ _
  refine instOk_one hp ht hs hc hd (fun r r' e => ?_) ⟨fun dev p R mt sz md e => ?_, fun ac a v e mp => ?_⟩
  · rw [e] at hk; simp [isCnodeCap, isValidVtableRoot] at hk
  · rw [e] at hk; simp [isCnodeCap, isValidVtableRoot] at hk
  · rw [e] at hk; cases ac <;> simp_all [isCnodeCap, isValidVtableRoot, MappedAt]

/-- The roots a CSpace/VSpace decode returns. -/
def SpaceOk (aag : PASX L) (t : ObjRef) (inv : TcbInvocation) : Prop :=
  InstOk aag t inv.tcNewCroot ∧ InstOk aag t inv.tcNewVroot

theorem cvSpace_ok (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeCvSpace args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    SpaceOk aag (objRefOf cap) inv := by
  unfold decodeCvSpace at h
  obtain ⟨hl, h⟩ := bindE_when h
  obtain ⟨hs0, hc0, -⟩ := hx.get (i := 0) (by omega)
  obtain ⟨hs1, hc1, -⟩ := hx.get (i := 1) (by omega)
  obtain ⟨_, _, a1, h⟩ := bindE_ok h
  rw [(returnOkE_ok a1).1] at h
  obtain ⟨_, _, a2, h⟩ := bindE_ok h
  rw [(returnOkE_ok a2).1] at h
  obtain ⟨_, _, a3, h⟩ := bindE_ok h
  rw [(returnOkE_ok a3).1] at h
  obtain ⟨_, _, a4, h⟩ := bindE_ok h
  rw [(returnOkE_ok a4).1] at h
  obtain ⟨_, _, -, h⟩ := bindE_ok h
  obtain ⟨_, _, -, h⟩ := bindE_ok h
  obtain ⟨-, h⟩ := bindE_unless h
  obtain ⟨_, _, b1, h⟩ := bindE_ok h
  rw [(returnOkE_ok b1).1] at h
  obtain ⟨_, _, b2, h⟩ := bindE_ok h
  rw [(returnOkE_ok b2).1] at h
  obtain ⟨croot, _, d1, h⟩ := bindE_ok h
  obtain ⟨k1, h⟩ := bindE_unless h
  obtain ⟨_, _, b3, h⟩ := bindE_ok h
  rw [(returnOkE_ok b3).1] at h
  obtain ⟨_, _, b4, h⟩ := bindE_ok h
  rw [(returnOkE_ok b4).1] at h
  obtain ⟨_, _, b5, h⟩ := bindE_ok h
  rw [(returnOkE_ok b5).1] at h
  obtain ⟨vroot, _, d2, h⟩ := bindE_ok h
  obtain ⟨k2, h⟩ := bindE_unless h
  obtain ⟨_, _, b6, h⟩ := bindE_ok h
  rw [(returnOkE_ok b6).1] at h
  rw [(returnOkE_ok h).1]
  exact ⟨root_inst hp ht hs0 hc0 d1 (Or.inl k1), root_inst hp ht hs1 hc1 d2 (Or.inr k2)⟩

theorem singleton_get {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) {i : Nat} (hi : i < ex.length) :
    ExHeld aag σ [the ex[i]?] := fun c hc => by
  rw [List.mem_singleton] at hc
  rw [hc]
  exact hx.get hi

theorem configure_ok (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeTcbConfigure args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    CapsOk aag (objRefOf cap) inv := by
  have take2 : ExHeld aag σ (ex.take 2) := hx.sub fun c hc => List.mem_of_mem_take hc
  unfold decodeTcbConfigure at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨hl, h⟩ := bindE_when h
  obtain ⟨_, _, a1, h⟩ := bindE_ok h
  rw [(returnOkE_ok a1).1] at h
  obtain ⟨_, _, a2, h⟩ := bindE_ok h
  rw [(returnOkE_ok a2).1] at h
  obtain ⟨buf, _, h1, h⟩ := bindE_ok h
  obtain ⟨space, _, h2, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  have B := ipcBuffer_ok hp (singleton_get hx (i := 2) (by omega)) ht h1
  have S := cvSpace_ok hp take2 ht h2
  cases buf <;> try exact B.elim
  exact ⟨rfl, instOk_none _, instOk_none _, S.1, S.2, B.2.2.2.2.2⟩

theorem setSpace_ok (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetSpace args cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    CapsOk aag (objRefOf cap) inv := by
  have tail : ExHeld aag σ ((ex.drop 1).take 2) :=
    hx.sub fun c hc => List.mem_of_mem_drop (List.mem_of_mem_take hc)
  unfold decodeSetSpace at h
  obtain ⟨hl, h⟩ := bindE_when h
  obtain ⟨space, _, h2, h⟩ := bindE_ok h
  obtain ⟨_, _, a1, h⟩ := bindE_ok h
  rw [(returnOkE_ok a1).1] at h
  obtain ⟨fh, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  have S := cvSpace_ok hp tail ht h2
  obtain ⟨hs, hc, -⟩ := hx.get (i := 0) (by omega)
  exact ⟨rfl, handlerEp_inst hp ht hs hc h3, instOk_none _, S.1, S.2, fun _ _ e => by cases e⟩

theorem timeoutEp_ok (hp : PasRefined aag σ) {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)}
    (hx : ExHeld aag σ ex) (ht : aag.objAbs (objRefOf cap) = aag.subject) {inv : TcbInvocation} {s s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetTimeoutEp cap slot ex : SEMonad Unit TcbInvocation) s).1) :
    CapsOk aag (objRefOf cap) inv := by
  unfold decodeSetTimeoutEp at h
  obtain ⟨hl, h⟩ := bindE_when h
  obtain ⟨_, _, a1, h⟩ := bindE_ok h
  rw [(returnOkE_ok a1).1] at h
  obtain ⟨th, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  obtain ⟨hs, hc, -⟩ := hx.get (i := 0) (by omega)
  exact ⟨rfl, instOk_none _, handlerEp_inst hp ht hs hc h3, instOk_none _, instOk_none _, fun _ _ e => by cases e⟩

/-- **The TCB cap installs.** -/
theorem perform_tcb_caps (hm : aag.mayEditReadyQueues) (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'')
    (hpp : PasRefined aag σp) (I : FinK'' σ) (C : Carry t0 σ σp) {t : ObjRef} (ht : aag.objAbs t = aag.subject)
    {inv : TcbInvocation} (hi : CapsOk aag t inv) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  cases inv <;> try exact hi.elim
  rename_i tg slot fh th cr vr buf
  obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := hi
  unfold fl4PerformInvocation at h
  have P := fl4InvokeTcb_caps_fpeK hm hr ha (slot := slot) ht h1 h2 h3 h4 h5 σp hpp (I.carry C) y h
  exact P

end

end Fl4Proofs.P4
