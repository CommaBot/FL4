/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`): **`VsUniqA` across the retype's drop** (`utDrop_vsUniqA`): the sets filtered
by `D`, the spec state `detype D σ`, FL4's memory unchanged. From **`UtVsClosA`** (nothing reachable from the ASID table
refers into `D`): roots and walks survive; every other field is monotone. No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDropVsA
import Fl4ProofsA64.P3.UtDropJ57A
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

local notation "wa" => core.num.U64.wrapping_add

variable {D : Set Fl4SpecA64.ObjRef} {th : TypedHeapA} {Pp Tb Y X T2 : Set U64} {Sh2 Lv : U64 → Nat}
  {mem : U64 → U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- An entry installed in the spec's ASID table at a tracked pool survives the drop, with its root. -/
theorem utAsidEnt_upA (R : VsRelA Pp Tb Lv X Y mem ksb σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ)
    {asid : Fl4SpecA64.Asid} {p r : U64} {f : Fl4SpecA64.AsidPool} (hp : p ∈ Pp)
    (htab : σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf asid) = some (specPtr p))
    (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hf : f (Fl4SpecA64.asidLowBitsOf asid) = some (.asidPoolVSpace (specPtr r))) :
    specPtr p ∉ D ∧ specPtr r ∉ D := by
  obtain ⟨hi, hiv⟩ : ∃ hi : U64, hi.val = (Fl4SpecA64.asidHighBitsOf asid).toNat :=
    ⟨⟨BitVec.ofNat 64 (Fl4SpecA64.asidHighBitsOf asid).toNat⟩, by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans (Fl4SpecA64.asidHighBitsOf asid).isLt (by norm_num))⟩
  have hi128 : hi.val < 128 := by rw [hiv]; exact (Fl4SpecA64.asidHighBitsOf asid).isLt
  have ht := R.table hi hi128
  rw [hiv, BitVec.ofNat_toNat, BitVec.setWidth_eq, htab] at ht
  unfold optPtrA at ht
  split_ifs at ht with h0
  have hw : mem (atAF ksb hi) = p := (specPtr_inj (Option.some.inj ht)).symm
  have hpD : specPtr p ∉ D := by rw [← hw]; exact C.tpool hi hi128 h0
  refine ⟨hpD, ?_⟩
  have hact : ActivePoolA mem ksb p := ⟨hw ▸ h0, hi, hi128, hw⟩
  obtain ⟨lo, lov⟩ : ∃ lo : U64, lo.val = (Fl4SpecA64.asidLowBitsOf asid).toNat :=
    ⟨⟨BitVec.ofNat 64 (Fl4SpecA64.asidLowBitsOf asid).toNat⟩, by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans (Fl4SpecA64.asidLowBitsOf asid).isLt (by norm_num))⟩
  have lo512 : lo.val < 512 := by rw [lov]; exact (Fl4SpecA64.asidLowBitsOf asid).isLt
  obtain ⟨f', hk', hf'⟩ := R.pool p hp
  rw [hk] at hk'
  cases hk'
  have e := hf' hact lo lo512
  rw [lov, BitVec.ofNat_toNat, BitVec.setWidth_eq, hf] at e
  unfold poolEntA at e
  split_ifs at e with h1
  have hr : r = untagA (mem (peAF p lo)) := specPtr_inj (by injection (Option.some.inj e))
  rw [hr]
  exact C.ent p hp hpD hact lo lo512 h1

theorem utS2RootOfAsid_upA (R : VsRelA Pp Tb Lv X Y mem ksb σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ)
    {asid r : U64} (h : S2RootOfAsidA Pp X σ asid r) :
    S2RootOfAsidA (dropSetA D Pp) (dropSetA D X) (Fl4SpecA64.detype D σ) asid r ∧ specPtr r ∉ D := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  obtain ⟨hpD, hrD⟩ := utAsidEnt_upA R C hp htab hk hf
  exact ⟨⟨⟨hr, hrD⟩, p, f, h0, ⟨hp, hpD⟩, htab, (detype_keptA σ hpD).trans hk, hf⟩, hrD⟩

theorem utS2RootOfAsid_dropA {asid r : U64}
    (h : S2RootOfAsidA (dropSetA D Pp) (dropSetA D X) (Fl4SpecA64.detype D σ) asid r) :
    S2RootOfAsidA Pp X σ asid r := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  exact ⟨hr.1, p, f, h0, hp.1, htab, (detype_someA.1 hk).2, hf⟩

theorem utS2Entry_dropA {w : U64}
    (h : S2EntryA (dropSetA D Pp) (dropSetA D X) (dropSetA D T2) Sh2 mem (Fl4SpecA64.detype D σ) w) :
    S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases h with ⟨r, i, hr, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · exact Or.inl ⟨r, i, utActiveS2_dropA hr, hi, e⟩
  · exact Or.inr ⟨t, i, utS2Reach_dropA hr, ht.1, h12, hi, e⟩

/-- A Stage-2 walk from a retained table stays in retained tables. -/
theorem utWalk2_upA (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ)
    {va t w : U64} {sh n : Nat} (W : WalkSlotA (· ∈ T2) mem va t sh n w)
    (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (htD : specPtr t ∉ D) :
    WalkSlotA (· ∈ dropSetA D T2) mem va t sh n w := by
  revert ht htD
  induction W with
  | here t sh n => intro _ _; exact .here t sh n
  | @down t sh n w h3 h12 hc W' ih =>
    intro ht htD
    have hn := ht.n_pos
    have hi := walkIdx_lt va sh n hn.1 hn.2
    obtain ⟨ht', -⟩ := S2WalkTabA.step E ht hi h3 h12 hc
    obtain ⟨b0, b1⟩ := (and3_bits_sh _).1 h3
    have hcD : specPtr (dTabA (mem (peAF t (walkIdx va sh n)))) ∉ D := by
      rcases ht with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
      · have := s2Top1k
        exact C.s2root t ha htD _ (by omega) hi b0 b1 hc
      · exact C.s2pt t hr htT h12 _ hi b0 b1 hc
    exact .down t sh n w h3 h12 ⟨hc, hcD⟩ (ih ht' hcD)

/-- A Stage-1 / window walk from a reached table stays in retained tables. -/
theorem utWalk1_upA (R : VsRelA Pp Tb Lv X Y mem ksb σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ)
    {va t w : U64} {sh n : Nat} (W : WalkSlotA (S1TabA Tb Y) mem va t sh n w) (hn : n = 512)
    (ht : ∃ tag, (tag = 0#u64 ∨ tag = 2#u64) ∧ VsPathA Pp Tb Y mem ksb tag sh t) (htb : S1TabA Tb Y t) :
    WalkSlotA (S1TabA (dropSetA D Tb) (dropSetA D Y)) mem va t sh n w := by
  revert hn ht htb
  induction W with
  | here t sh n => intro _ _ _; exact .here t sh n
  | @down t sh n w h3 h12 hc W' ih =>
    intro hn ht htb
    subst hn
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    obtain ⟨tag, htag, hp⟩ := ht
    have hcTb := R.child_tb hp htb h12 hi h3
    obtain ⟨b0, b1⟩ := (and3_bits_sh _).1 h3
    have hcD := C.tab tag sh t htag hp h12 htb _ hi b0 b1 hcTb
    exact .down t sh 512 w h3 h12 (Or.inl ⟨hcTb, hcD⟩) (ih rfl ⟨tag, htag, .child hp htb h12 hi h3⟩ hc)

/-- An installed Stage-1 / window root word survives the drop; its root is retained. -/
theorem utActiveAsid_upA (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ) {asid raw : U64}
    (h : ActiveAsidRootA mem ksb Pp asid raw) :
    ActiveAsidRootA mem ksb (dropSetA D Pp) asid raw ∧ specPtr (untagA raw) ∉ D := by
  obtain ⟨hi, lo, h1, h2, h3, pool, hp, h0, hm, hr, hr0⟩ := h
  have hpD : specPtr pool ∉ D := by rw [← hm]; exact C.tpool hi h1 (hm ▸ h0)
  refine ⟨⟨hi, lo, h1, h2, h3, pool, ⟨hp, hpD⟩, h0, hm, hr, hr0⟩, ?_⟩
  rw [← hr]
  exact C.ent pool hp hpD ⟨h0, hi, h1, hm⟩ lo h2 (hr ▸ hr0)

theorem utDrop_vsUniqA (R : VsRelA Pp Tb Lv X Y mem ksb σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ) (U : VsUniqA th Pp Tb X Y T2 Sh2 mem ksb σ) :
    VsUniqA (dropThA D th) (dropSetA D Pp) (dropSetA D Tb) (dropSetA D X) (dropSetA D Y) (dropSetA D T2) Sh2 mem
      ksb (Fl4SpecA64.detype D σ) where
  t2 y hy ptr asid va hcap hT w hw h3 hd := by
    obtain ⟨r, hr, hws⟩ := U.t2 y (utIsSlot_dropA hy) ptr asid va hcap hT.1 w (utS2Entry_dropA hw) h3 hd
    obtain ⟨hr', hrD⟩ := utS2RootOfAsid_upA R C hr
    exact ⟨r, hr', utWalk2_upA E C hws (Or.inl ⟨hr.active, rfl, rfl⟩) hrD⟩
  s1 y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd := by
    have htab' : S1TabA Tb Y t := htab.imp And.left fun ⟨y, hy, e⟩ => ⟨y, hy.1, e⟩
    obtain ⟨raw, hact, hw⟩ := U.s1 y (utIsSlot_dropA hy) ptr asid va hcap hS.1 tag sh t i (utVsPath_dropA hpath) htab'
      h12 hi h3 hd
    obtain ⟨hact', hrD⟩ := utActiveAsid_upA C hact
    refine ⟨raw, hact', ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · rw [untagA_of h0] at hrD
      exact Or.inl ⟨h0, ⟨hr, hrD⟩, utWalk1_upA R C hws rfl ⟨0#u64, Or.inl rfl, .native hact h0 hr⟩ (Or.inl hr)⟩
    · exact Or.inr ⟨h2, ⟨hy2, hrD⟩, utWalk1_upA R C hws rfl ⟨2#u64, Or.inr rfl, .high hact h2 hy2⟩
        (Or.inr ⟨untagA raw, hy2, rfl⟩)⟩
  out y hy ptr asid va hcap := ⟨fun h => (U.out y (utIsSlot_dropA hy) ptr asid va hcap).1 h.1, fun h => (U.out y (utIsSlot_dropA hy) ptr asid va hcap).2 h.1⟩
  inj2 w1 w2 h1 h2 v1 v2 e hT :=
    U.inj2 w1 w2 (utS2Entry_dropA h1) (utS2Entry_dropA h2) v1 v2 e hT.1
  rootInj2 a1 a2 r h1 h2 := U.rootInj2 a1 a2 r (utS2RootOfAsid_dropA h1) (utS2RootOfAsid_dropA h2)
  inj1 tag tag' sh sh' t t' i i' p1 b1 s1 i1 v1 p2 b2 s2 i2 v2 e hT :=
    U.inj1 tag tag' sh sh' t t' i i' (utVsPath_dropA p1) (b1.imp And.left fun ⟨y, hy, e⟩ => ⟨y, hy.1, e⟩) s1 i1 v1
      (utVsPath_dropA p2) (b2.imp And.left fun ⟨y, hy, e⟩ => ⟨y, hy.1, e⟩) s2 i2 v2 e hT.1
  rootInj1 a1 a2 raw h1 h2 := U.rootInj1 a1 a2 raw (utActiveAsid_dropA h1) (utActiveAsid_dropA h2)
  rootOnce y hy r h :=
    let ⟨hn, hu⟩ := U.rootOnce y (utIsSlot_dropA hy) r h
    ⟨fun hi => hn (hi.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, utActiveAsid_dropA h, e⟩)
      (fun ⟨a, h⟩ => ⟨a, utS2RootOfAsid_dropA h⟩)), fun z hz hk => hu z (utIsSlot_dropA hz) hk⟩
  ptOnce y hy r h z hz hk := U.ptOnce y (utIsSlot_dropA hy) r h z (utIsSlot_dropA hz) hk

end Fl4ProofsA64.P3
