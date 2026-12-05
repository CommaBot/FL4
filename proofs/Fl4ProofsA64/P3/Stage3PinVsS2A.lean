/-
P3 (aarch64, Stage 4 line vsx-A): **the pin of `VsScopeA.frameMapS2`** at the real decode (`DecPinA`): the Stage-2 frame
map's spec decode `fl4ArchDecodeInvocation` is `decodeS2PageMap` (plain frame: unmapped; mapped: a Stage-2 frame cap), which
after `checkExtRoot` (from `ept_rootA` at the extra cap) is the constructor's `decodeS2PageMapAt`.

Named premises: [J] `JSyscallA`; the constructor's decode-site facts. New module (kept apart from `Stage3PinVsA` so the
other vsx lines' appends do not conflict).
-/
import Fl4ProofsA64.P3.Stage3PinVsA
import Fl4ProofsA64.P3.ExtMapFrA
import Fl4ProofsA64.P3.FrFlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
variable {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
  {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}

/-- **`VsScopeA.frameMapS2`'s pin.** -/
theorem frameMapS2_pinA {ar : machine.Arch A} {R : Set U64 → JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMPageMap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev mp e call : Bool} (hemp : e = mp)
    (hcap : capA st s slot = .Frame fp sz rt dev mp e asid va)
    {x0 p1 asid1 va1 : U64} {mp1 : Bool} (hx : vspace.extra extra 0#usize = ok (some x0))
    (hx0c : capA st s x0 = .Ept p1 0#u64 mp1 asid1 va1) (h16 : asid1.val < 2 ^ 16)
    (hrt : ept.root st s (.Ept p1 0#u64 mp1 asid1 va1) 1#u64 = ok (core.result.Result.Ok (p1, asid1)))
    {vaddr rightsMask attr : U64} (hlen : msgLenA info buf ≥ 3#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok rightsMask)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok attr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageMapAt (Z := Unit) sl (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va) (specPtr p1) (asidOfA asid1) vaddr.bv rightsMask.bv attr.bv)).run σ) :
    ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace iv)) := by
  intro iv hiv
  have hc : c = .archObjectCap (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (mapDataA mp asid va)) := F.absA hcap (fun _ _ _ e' => by cases e')
  -- the root check
  have E0 := J.toJEntA
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => let ⟨es, hk, _⟩ := E0.j.1.ext.s2root r hr; ⟨es, hk⟩
  have hr0 := ept_rootA E0.j.1.vs hX p1 asid1 va1 1#u64 mp1 (lt_of_lt_of_eq h16 (by norm_num))
  rw [hrt] at hr0
  obtain ⟨-, -, -, hchk⟩ := (WP.spec_ok _).1 hr0
  -- the three words
  have h3 : 3 ≤ argsU.length := by
    have := F.len
    have : (3#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
    have : (3#u64 : U64).val = 3 := rfl
    omega
  obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
    match argsU, h3 with
    | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
  have e0 : y0 = vaddr := okinj ((F.args 0#u64 y0 rfl).symm.trans h0)
  have e1 : y1 = rightsMask := okinj ((F.args 1#u64 y1 rfl).symm.trans h1)
  have e2 : y2 = attr := okinj ((F.args 2#u64 y2 rfl).symm.trans h2)
  subst e0 e1 e2
  -- the extra cap
  have hread := extra0_eqA (exAtA_idx0 extra)
  rw [hx] at hread
  have hne : exAtA extra 0 ≠ 0#u64 ∧ x0 = exAtA extra 0 := by
    by_cases h : exAtA extra 0 = 0#u64
    · rw [if_pos h] at hread; cases okinj hread
    · rw [if_neg h] at hread; exact ⟨h, Option.some.inj (okinj hread)⟩
  obtain ⟨⟨vc, xs⟩, erest, hexc⟩ : ∃ y erest, excaps = y :: erest := by
    cases h : excaps with
    | nil => exact absurd (F.extra.2.2 0 (by simp [h]) (by omega)) hne.1
    | cons y erest => exact ⟨y, erest, rfl⟩
  have hy : vc = extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1) := by
    obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hexc])
    simp only [hexc, List.getElem_cons_zero] at hrel
    rw [← hne.2, capAtA_eq (st := st), hx0c] at hrel
    exact (hrel.2.eq_abs (fun _ _ _ e' => by cases e')).symm
  subst hexc hy
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 49) (l := archL .armPageMap) (by simp [fl4_abi.label.ARMPageMap]) (by decide)) fun cptr => ?_
  have ed : fl4ArchDecodeInvocation (Z := Unit) call (archL .armPageMap) ((y0 :: y1 :: y2 :: rest).map UScalar.bv)
      cptr sl (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
      ((extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1), xs) :: erest) =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeS2PageMap (Z := Unit) sl
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
          (extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1)) y0.bv y1.bv y2.bv) := by
    have a1 : ¬ (archL .armPageMap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
    have a2 : ¬ (archL .armPageMap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
    cases e <;> (
      unfold fl4ArchDecodeInvocation
      simp only [absFrameE, Bool.false_eq_true, ↓reduceIte, if_neg a1, if_neg a2, flushLbl_pgMapA,
        List.map_cons, List.length_cons, gt_iff_lt, Nat.zero_lt_succ, show 2 < rest.length + 1 + 1 + 1 by omega,
        and_self, List.getElem?_cons_zero, List.getElem?_cons_succ, Fl4SpecA64.the, extRootCapA]
      rfl)
  rw [ed]
  have hAt : (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeS2PageMap (Z := Unit) sl
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
          (extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1)) y0.bv y1.bv y2.bv)).run σ = D := by
    rw [hD]
    subst hemp
    cases e
    · unfold decodeS2PageMap absFrameE
      exact run_liftME_congrA ((run_bind_okA hchk _).trans
        (run_bind_okA (by simp [mapDataA, NonDetE.whenE]; rfl) _))
    · unfold decodeS2PageMap absFrameE
      exact run_liftME_congrA (run_bind_okA hchk _)
  rw [← hAt] at hiv
  exact hiv

end

end

end Fl4ProofsA64.P3
