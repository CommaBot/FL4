/-
P3 (AArch64, delete hooks W2, Architect ruling E2′ / Option P): **the slot-pinned `Rd`** `DelRdXA` (`DelRdA` and J7 with
R2 over the slots other than the finalised one) and its producers for the Frame, PageTable and VSpace-root kinds:
A64 P1's call-level `S1aFin.frame / pageTable / root`, read at the hook's own evaluated call, put into the J7 export of
the keep lemmas (`rdXA_of_J7A`). Also the relaxed J7 slots `J7R2tA`, `J7R2xA` (moved from `P3/DelPoolRecA`).
Named premises: none beyond P1's (`P0.ArchTotal`, `ArchPlat` [P]). New module.
-/
import Fl4ProofsA64.P3.DelZeroKeepA
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P1.S1aR2FinPt
import Fl4ProofsA64.P1.S1aR2FinFrame
import Fl4ProofsA64.P1.S1aR2FinRoot
import Fl4ProofsA64.P1.S1aStepR2Boot
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The relaxed R2 part of J7** (module docstring). -/
def J7R2tA : Set U64 → JSlotA S := fun _ _ _ _ _ _ _ => True

variable (st) in
/-- **R2 over the slots other than `x`** (A64 P1's `S1aDelPn`), with the key/untyped separation over all slots. -/
def J7R2xA {A : Type} (ar : machine.Arch A) (n x : U64) (Pt : Set U64) : JSlotA S := fun _ H OS s _ _ =>
  ∃ (Pp Tb Te Kt : Set U64) (Lv Re bits : U64 → Nat),
    S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x ∧ S1aKtUt st OS Kt s ∧ KTab ar Kt Lv ∧
    ∃ KLv : U64 → Nat, KTab ar Kt KLv ∧ S1aHiK st (OS \ {x}) Kt KLv s

theorem J7LA.mapR {Z : XSetsA} {H : Heap} {OS : Set U64} {R R' : Set U64 → JSlotA S} {s : S}
    {σ : State Unit} {m : McState} (h : J7LA st R Z H OS s σ m)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R' Pt Z H OS s σ m) : J7LA st R' Z H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, hR Pt r⟩

theorem JStage3TA.mapJ7A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R R' : Set U64 → JSlotA S} {s : S} {a : A} {σ : State Unit}
    {m : McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R) s a σ m)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R' Pt Z H OS s σ m) :
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R') s a σ m :=
  { J with j7 := J.j7.mapR hR }

variable (st) in
/-- (Architect pre-approval, contract §24, `deadExt.tvcpu`) **A Thread cap reaching `Rd` is not the last**: another
`OS` slot holds a typed namer of the same TCB (`NamesDA .tcb`: a Thread cap, or a TCB zombie: what `¬ isFinalCap'` gives through
`isFinalCap_iffA`). A final Thread cap leaves a zombie (`finRemA`), never a removable
remainder, so only a non-final one reaches the emptying; the emptying needs this to keep `DeadExtA.tvcpu`. -/
def RdThA (OS : Set U64) (s : S) (x : U64) : Prop :=
  ∀ t, capA st s x = .Thread t → ∃ y ∈ OS, y ≠ x ∧ NamesDA .tcb t (capA st s y)

/-- A slot not holding a Thread cap has `RdThA`. -/
theorem rdThA_of_ne {OS : Set U64} {s : S} {x : U64} (h : ∀ t, capA st s x ≠ .Thread t) : RdThA st OS s x :=
  fun t e => absurd e (h t)

variable (st) in
/-- **`Rd` with the slot-pinned R2** (module docstring; with the Thread clause `RdThA`). -/
def DelRdXA (ar : machine.Arch A) (Z : XSetsA) (H : Heap) (OS : Set U64) (ipa : U64)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) : S → A → State Unit → MdbGhostA → U64 → Prop :=
  fun s a σ G x => (DelRdA st Rv s a σ G x ∧ RdThA st OS s x) ∧ ∃ m, J7LA st (J7R2xA st ar ipa x) Z H OS s σ m

/-- J7 at an unchanged state, with the R2 slot replaced (the shape of the keep lemmas' J7 export). -/
theorem J7LA.preMapA {Z : XSetsA} {H : Heap} {OS : Set U64} {ipa : U64} {s : S} {σ : State Unit} {m : McState}
    (J : J7LA st (J7R2A st ar ipa) Z H OS s σ m) :
    ∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → J7R2A st ar ipa Pt Z H OS s σ m → Rj' Pt Z H OS s σ m) →
      J7LA st Rj' Z H OS s σ m := by
  intro Rj' h
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J
  exact ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, h Pt Ub vr link R⟩

/-- **The slot-pinned J7** from a keep lemma's J7 export and A64 P1's R2 over the other slots at the post state. -/
theorem rdXA_of_J7A {Z Z' : XSetsA} {H : Heap} {OS : Set U64} {ipa x : U64} {s q : S} {σ σ' : State Unit} {m : McState}
    (J7f : ∀ Rj' : Set U64 → JSlotA S, (∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → J7R2A st ar ipa Pt Z H OS s σ m → Rj' Pt Z' H OS q σ' m) →
      J7LA st Rj' Z' H OS q σ' m)
    (caps : ∀ y ∈ OS, capA st q y = capA st s y)
    (vz : ∀ (Pt Ub Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat),
      VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → (∀ p, SchedPageA st Z OS s p → p ∈ Pt) →
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits ipa s → VsZ st (L.ksb s) Pt s q)
    (pn : ∀ (Pt Ub Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat),
      VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits ipa s →
      S1aDelPn st H OS Pt (PoolSet st Pp s) Tb Te Kt Lv Re bits ipa q x) :
    J7LA st (J7R2xA st ar ipa x) Z' H OS q σ' m := by
  refine J7f _ fun Pt Ub vr link R => ?_
  obtain ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, R2, sep, kt, KLv, ktK, hik⟩ := R
  exact ⟨PoolSet st Pp s, Tb, Te, Kt, Lv, Re, bits, pn Pt Ub Pp Tb Hr Te Kt Lv Re bits vr R2,
    sep.slots fun y hy => Or.inl (caps y hy), kt, KLv, ktK,
    S1aHiK.keep hik ⟨EdgeKeepOn.ofVsZ R2 (vz Pt Ub Pp Tb Hr Te Kt Lv Re bits vr link R2),
      fun y hy R m a c => ⟨y, hy.1, m, a, by rwa [caps y hy.1] at c⟩⟩⟩

/-- No `PtW Pt` word is an ASID-table word, from R2's footprint and `HeapKsOff`. -/
theorem ptKs_footA {H : Heap} {kb : U64} {Pt : Set U64} (hH : HeapOK H) (hK : HeapKsOff H kb)
    (hw : kb.val + 788736 ≤ 2 ^ 64) (hF : PtHG H Pt) : ∀ b, PtW Pt b → ¬ AsW kb b := by
  rintro b ⟨p, hp, o, ho, al, rfl⟩
  let i : U64 := ⟨BitVec.ofNat 64 (o.val / 8)⟩
  have hi : i.val = o.val / 8 := by
    show (BitVec.ofNat 64 (o.val / 8)).toNat = o.val / 8
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hi' : i.val < 512 := by omega
  have e : peAF p i = wa p o := by
    have : core.num.U64.wrapping_mul i 8#u64 = o := UScalar.eq_of_val_eq (by rw [wm8_valA hi']; omega)
    unfold peAF
    rw [this]
  rw [← e]
  exact ptHA_not_asW hH hK hw (P := Pt) (fun p hp => (hF p hp).2) hp hi'

variable {H : Heap} {OS : Set U64} {s q : S} {a a' : A} {x : U64}

/-- R2 over the other slots after the evaluated Frame finaliser. -/
theorem pnFrameA [PlainStore st] (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {V Ub Pt Pp Tb Hr Te Kt : Set U64}
    {Lv Re bits : U64 → Nat}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS V Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (heap : HeapOK H) (hK : HeapKsOff H (L.ksb s)) (hw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (kinds : KindA st OS s)
    (hx : x ∈ OS) (R2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (f : vspace.FrameCap)
    (cap : capA st s x = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (fin : Bool) {n : capability.Cap × capability.Cap}
    (e : objects.finalise_cap_object st ar s a
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) fin = ok (n, q, a')) :
    S1aDelPn st H OS Pt (PoolSet st Pp s) Tb Te Kt Lv Re bits hPl.ipa q x := by
  have R2a := S1aR2.activePools R2
  have high : HvRt st OS s ⊆ Hr := fun p hp => by rw [R2a.highRoots]; exact hp
  have P1 := S1aFin.frame hA hPl vr os heap R2.place high R2a.toDelM kinds hx
    (ptKs_footA heap hK hw R2a.footprint) f cap fin a
  rw [fin_cap_eq_obj (by simp), e, WP.spec_ok] at P1
  exact P1.2

/-- R2 over the other slots after the evaluated PageTable finaliser. -/
theorem pnPtA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {V Ub Pt Pp Tb Hr Te Kt : Set U64}
    {Lv Re bits : U64 → Nat}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS V Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (heap : HeapOK H) (hK : HeapKsOff H (L.ksb s)) (hw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (mdb : MdbS st OS s)
    (hx : x ∈ OS) (R2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) {ptr asid va : U64} {mapped f : Bool}
    (cap : capA st s x = .PageTable ptr mapped asid va)
    (final : cdt.is_final_capability_with_cap st s x (.PageTable ptr mapped asid va) = ok f)
    {n : capability.Cap × capability.Cap}
    (e : objects.finalise_cap_object st ar s a (.PageTable ptr mapped asid va) f = ok (n, q, a')) :
    S1aDelPn st H OS Pt (PoolSet st Pp s) Tb Te Kt Lv Re bits hPl.ipa q x := by
  have R2a := S1aR2.activePools R2
  have high : HvRt st OS s ⊆ Hr := fun p hp => by rw [R2a.highRoots]; exact hp
  have P1 := S1aFin.pageTable hA hPl os vr heap R2.place high (ptKs_footA heap hK hw R2a.footprint) R2a.toDelM mdb
    hx cap final a
  rw [fin_cap_eq_obj (by simp), e, WP.spec_ok] at P1
  exact P1.2

/-- R2 over the other slots after the evaluated VSpace-root finaliser. -/
theorem pnRootA (hA : P0.ArchTotal ar) {V Ub Pt Pp Tb Hr Te Kt : Set U64}
    {Lv Re bits : U64 → Nat} {ipa : U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS V Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (heap : HeapOK H) (hK : HeapKsOff H (L.ksb s)) (hw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (mdb : MdbS st OS s)
    (hx : x ∈ OS) (R2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits ipa s) {c : capability.Cap} {ptr : U64} {f : Bool}
    (cap : capA st s x = c) (root : S1aRootCap c ptr) (final : cdt.is_final_capability_with_cap st s x c = ok f)
    (hcn : c ≠ .Null) (hz : ∀ p t n, c ≠ .Zombie p t n) {n : capability.Cap × capability.Cap}
    (e : objects.finalise_cap_object st ar s a c f = ok (n, q, a')) :
    S1aDelPn st H OS Pt (PoolSet st Pp s) Tb Te Kt Lv Re bits ipa q x := by
  have R2a := S1aR2.activePools R2
  have high : HvRt st OS s ⊆ Hr := fun p hp => by rw [R2a.highRoots]; exact hp
  have P1 := S1aFin.root (ar := ar) hA os vr heap R2.place high (ptKs_footA heap hK hw R2a.footprint) R2a.toDelM mdb
    hx cap root final a
  have eo : objects.finalise_cap st ar s a c f false = objects.finalise_cap_object st ar s a c f := by
    rcases root with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fin_cap_eq_obj (by simp)
  rw [eo, e, WP.spec_ok] at P1
  exact P1.2

end

end

end Fl4ProofsA64.P3
