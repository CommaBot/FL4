/-
P3 (aarch64, Stage 5, line pool, item 6): **the P1 → `PoolJ7EndA` transformer** of the MakePool record lift.

`poolJ7A` (`P3/Stage3PoolJ7A`) takes `Ee : ∀ Pt Ub, J7BodyA … Z0 H0 OS0 s0 σ0 m0 Pt Ub → PoolJ7EndA … Pt Ub`. This module
proves, for ONE pair of witnesses `Pt Ub`, the body `PoolJ7EndA … Pt Ub` from A64 P1's MakePool end facts at the undropped
decode state `s0` / heap `H0` (the success branch of `syscall.decode_invocation.makePoolEndR2` and `makePoolLIEAtX`):
the assembler builds `Ee := fun Pt Ub hb => poolEndA hb …`.

* `PoolP1EndA`: that success branch's decode-level facts (`PoolPost`, the slot clause, `ArmQIEnd`) in P1's own form.
* `poolEndA`: the transformer. `col` := `S1aArmCol.poolEnd`, `pools` := `ArmQIEnd`, `dev` := `DevFrAl.poolEnd`,
  `frub` := `CapInv.poolEnd` at `FrUbP` (trivial on `AsidPool`/`Untyped`), `asw` := `AsW.poolH`, `hi` := the new R2's
  `highHeaders` (so `PoolPost.hiCap511` is not needed), `r2` := `makePoolEndR2`'s R2 / `S1aKtUt` with `S1aHiK` through
  `S1aHiKeep.ofPool`. `vcc` is a hypothesis (`poolVcCapA` derives it from the dropped record).
* `poolP1FactsA`: the P1-side hypotheses of `poolSysEndA` (`hsys hsym hblk hpo hHE`, the table-word facts).

P1 side change: `makePoolEndR2` now names the page-table witness of its new R2 (`insert p (s1aKeptPt …)`).
Named premises: none.
-/
import Fl4ProofsA64.P3.Stage3PoolSysEndA
import Fl4ProofsA64.P1.S1aStepR2K

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **MakePool's decode-level end facts** (`makePoolEndR2`'s success branch, P1's form; `p` is the pool page). -/
structure PoolP1EndA (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vq : Set U64) (ia ie : Nat)
    (s0 s5 : S) (x v p sb fi i base : U64) : Prop where
  hx : x ∈ OS
  src : capA st s0 x = .Untyped p sb fi false
  size : sb = fl4_abi.consts.bits.ASID_POOL
  nochild : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ())
  post : PoolPost st H OS s0 s5 x v p sb i base
  others : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
    capA st s5 y = capA st s0 y ∨ ∃ p' b' i' d', capA st s5 y = .Untyped p' b' i' d'
  E : ArmQIEnd st H Cs OS Vq ia ie s0 (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
    (OffR p.val (p.val + 2 ^ sb.val) OS) s5

theorem PoolP1EndA.h12 {H : Heap} {Cs OS Vq : Set U64} {ia ie : Nat} {s0 s5 : S} {x v p sb fi i base : U64}
    (E : PoolP1EndA st H Cs OS Vq ia ie s0 s5 x v p sb fi i base) : sb.val = 12 := by
  have := E.size
  rw [this]
  first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]

/-- **The transformer** (module docstring): `PoolJ7EndA` at the witnesses `Pt Ub` of the old `J7A` body `hb`.
`hR2` is `makePoolEndR2`'s R2 / separation clause, for every R2 witness of `hb` (P1's form, over `2 ^ sb.val`). -/
theorem poolEndA {Z0 Zn : XSetsA} {H0 Hd : Heap} {OS0 OS' Pt Ub : Set U64} {ia ie : Nat} {nA : U64} {s0 s5 : S}
    {σ0 σ' : Fl4SpecA64.State Unit} {m0 m' : Fl4SpecA64.McState} {frame x v sb fi i base slot : U64}
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hb : J7BodyA st (J7R2A st ar nA) Z0 H0 OS0 s0 σ0 m0 Pt Ub)
    (P : SysPlace st H0 Z0.Cs H0.frame Rp Nt OS0 s0 extra slot) (B : SysL st H0 Z0.Cs OS0 ia ie s0)
    (hks : HeapKsOff H0 (L.ksb s0))
    (E1 : PoolP1EndA st H0 Z0.Cs OS0 Z0.V ia ie s0 s5 x v frame sb fi i base)
    (hHd : Hd = H0.drop (RegionD H0 frame.val (frame.val + 4096)))
    (hOS' : OS' = OffR frame.val (frame.val + 4096) OS0)
    (hvc : VcCap st Zn.V OS' s5)
    (hR2 : ∀ Pp Tb Hr Te Kt Lv Re bits, S1aR2 st H0 OS0 Pt Pp Tb Hr Te Kt Lv Re bits nA s0 →
      S1aKtUt st OS0 Kt s0 → ∃ Pp' Tb' Te' : Set U64,
        S1aR2 st (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) frame sb.val)
          (OffR frame.val (frame.val + 2 ^ sb.val) OS0)
          (insert frame (s1aKeptPt (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) Pt)) Pp' Tb'
          (HvRt st (OffR frame.val (frame.val + 2 ^ sb.val) OS0) s5) Te' Kt Lv Re bits nA s5 ∧
        S1aKtUt st (OffR frame.val (frame.val + 2 ^ sb.val) OS0) Kt s5) :
    PoolJ7EndA st ar nA Z0 Zn Hd frame OS' s5 σ' m' Pt Ub := by
  have h12 := E1.h12
  have e4 : (2 : Nat) ^ sb.val = 4096 := by rw [h12]; norm_num
  subst hHd hOS'
  obtain ⟨vr, pools, C, Kc, -, Df, -, -, -, frub, hal, -, R⟩ := hb
  obtain ⟨Pp, Tb, Hr, Te, Kt, Lv, Re, bits, R0, sep, KLv, ktab, hik⟩ := R
  have col := S1aArmCol.poolEnd P B vr C Kc hal E1.hx E1.src E1.size E1.nochild E1.post E1.E
  have hRin := B.sys.ur.rin E1.hx E1.src
  have hks' := (B.sys.stz.2.2 x E1.hx frame sb fi E1.src).2
  have hfr : (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) frame = none := by
    cases e : (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) frame with
    | none => rfl
    | some k =>
      obtain ⟨hD, hHp⟩ := Heap.drop_eq_some.1 e
      exfalso
      apply hD
      have := @Nat.one_le_two_pow k.bits
      have := @Nat.one_le_two_pow sb.val
      simp only [RegionD, hHp, Option.elim, MeetsR]
      omega
  have hAs := AsW.poolH hRin hks' B.ly.ksw hfr (fun b hb =>
    ⟨vr.om b (Or.inr hb), vr.sg b (Or.inr hb), vr.os b (Or.inr hb)⟩)
  have frub' := CapInv.poolEnd E1.post E1.others (Q := FrUbP Ub)
    (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) frub
  have dev := DevFrAl.poolEnd E1.post E1.others Df
  have ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b := hks.ptAsWG R0.footprint B.ly.ksw (R0.footprint.fit P.heap)
  have keep := S1aHiKeep.ofPool (Kt := Kt) R0 vr ptKs E1.post E1.others
  obtain ⟨Pp', Tb', Te', R', sep'⟩ := hR2 Pp Tb Hr Te Kt Lv Re bits R0 sep
  have pn := E1.E.2.2.2.2.2.1 pools
  rw [e4] at R' sep' col hAs frub' dev keep pn
  rw [h12] at R' col hAs
  refine
    { col := col
      pools := pn
      vcc := hvc
      asw := fun b hb => ?_
      dev := dev
      hi := R'.highHeaders
      frub := frub'
      r2 := ⟨Pp', Tb', HvRt st _ s5, Te', Kt, Lv, Re, bits, R', sep', KLv, ktab, ?_⟩ }
  · rw [E1.post.ksb] at hb
    have := hAs b hb
    exact ⟨this.1, this.2.1⟩
  · exact S1aHiK.keep hik keep

/-- **The P1-side hypotheses of `poolSysEndA`** (module docstring), over the pool heap `PoolH Hd frame 12` and the slots
`OS'`; the ASID-table entry is `AtOff i`. -/
structure PoolEndFactsA (st : machine.Store S) [L : LawfulStore st] (Cs OS' : Set U64) (Hd : Heap) (frame : U64)
    (ia ie : Nat) (s0 s5 : S) (i : U64) : Prop where
  hsys : SysL st (PoolH Hd frame 12) Cs OS' ia ie s5
  hsym : SymL st (PoolH Hd frame 12) Cs s5
  hblk : ∃ Ac', BlkOK st (PoolH Hd frame 12).tcbs Cs (PoolH Hd frame 12).omega (PoolH Hd frame 12)
    (PoolH Hd frame 12).frame (PoolH Hd frame 12).replies (PoolH Hd frame 12).scs (PoolH Hd frame 12).ntfns
    (PoolH Hd frame 12).scBits Ac' s5
  hpo : PoolOff st (PoolH Hd frame 12) Cs OS' s5
  hHE : HeapOK (PoolH Hd frame 12)
  hoi : 772352 ≤ (AtOff i).val ∧ (AtOff i).val < 773376 ∧ (AtOff i).val % 8 = 0
  htab : L.mem s5 (wa (L.ksb s5) (AtOff i)) = frame
  hfz : frame ≠ 0#u64
  hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ AtOff i →
    L.mem s5 (wa (L.ksb s0) o) = L.mem s0 (wa (L.ksb s0) o)
  hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa frame o) = 0#u64

/-- **MakePool's end facts for `poolSysEndA`** from P1's decode facts `E1` and the old column's `PoolOff`
(`po`: `S1aArmCol.case.po`). -/
theorem poolEndFactsA {Cs OS0 OS' : Set U64} {H0 Hd : Heap} {ia ie : Nat} {s0 s5 : S} {frame x v sb fi i base : U64}
    {Vq : Set U64} (B : SysL st H0 Cs OS0 ia ie s0) (po : PoolOff st H0 Cs OS0 s0)
    (E1 : PoolP1EndA st H0 Cs OS0 Vq ia ie s0 s5 x v frame sb fi i base)
    (hHd : Hd = H0.drop (RegionD H0 frame.val (frame.val + 4096)))
    (hOS' : OS' = OffR frame.val (frame.val + 4096) OS0) :
    PoolEndFactsA st Cs OS' Hd frame ia ie s0 s5 i := by
  have h12 := E1.h12
  have e4 : (2 : Nat) ^ sb.val = 4096 := by rw [h12]; norm_num
  have post := E1.post
  have hE := E1.E
  have hpool : PoolOff st (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) frame sb.val)
      Cs (OffR frame.val (frame.val + 2 ^ sb.val) OS0) s5 := hE.2.2.2.2.1 po
  have hheap := post.heap
  have hs : SysL st (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ sb.val))) frame sb.val) Cs
      (OffR frame.val (frame.val + 2 ^ sb.val) OS0) ia ie s5 := hE.1
  have hy := hE.2.1
  have hk := hE.2.2.1
  rw [e4, h12] at hpool hheap hs hy hk
  subst hHd hOS'
  have hpos : 0 < frame.val := B.ly.ut0 x E1.hx frame sb fi E1.src
  refine ⟨hs, hy, hk, hpool, hheap, AtOff.v i, ?_, fun h => by rw [h] at hpos; exact absurd hpos (by decide), ?_, ?_⟩
  · rw [post.ksb]; exact post.tabI
  · intro o h1 h2 h8 hne
    obtain ⟨j, rfl⟩ := atOff_of_off h1 h2 h8
    exact post.tab j hne
  · intro o ho h8
    have align := post.heap.align frame (.other sb.val) (Heap.add_eq_some.2 (Or.inl ⟨rfl, rfl⟩))
    have fit := post.heap.fits frame (.other sb.val) (Heap.add_eq_some.2 (Or.inl ⟨rfl, rfl⟩))
    change frame.val % 2 ^ sb.val = 0 at align
    change frame.val + 2 ^ sb.val ≤ 2 ^ 64 at fit
    rw [e4] at align fit
    have value : (wa frame o).val = frame.val + o.val := wadd_val (by omega)
    exact post.zr _ (by unfold Aligned; rw [value]; omega) (by rw [value]; omega) (by rw [value, e4]; omega)

/-- **`PtZ` for the pool's footprint**: every placed page-table word of the reachable VSpace pages is kept or zeroed
(`PoolPost.vs`; `ptKs`: none of them is an ASID-table word, `HeapKsOff.ptAsWG`). -/
theorem poolPtZA {H0 : Heap} {Cs OS0 Vc Ub Pt : Set U64} {ia ie : Nat} {s0 s5 : S} {frame x v sb fi i base : U64}
    {Vq : Set U64} (vr : VrOK H0.omega H0.frame H0.scs H0.scBits OS0 Vc Ub (L.ksb s0) Pt)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b)
    (E1 : PoolP1EndA st H0 Cs OS0 Vq ia ie s0 s5 x v frame sb fi i base) : PtZ st Pt s0 s5 := by
  intro b hb
  rcases E1.post.vs Vc Ub Pt vr b (Or.inl hb) with kept | ⟨lo, hi⟩ | table
  · exact Or.inl kept
  · exact Or.inr (E1.post.zr b (vr.al b (Or.inl hb)) lo hi)
  · exact (ptKs b hb (by rw [table]; exact asW_at (L.ksb s0) i)).elim

/-- **`VcCap` after the perform tail** at any vcpu set the dropped record satisfies: the parent slot becomes `Untyped`,
the destination `AsidPool`, every other slot of `OSd` keeps its cap (`MakePoolExpoA.capP/capD/capK`). -/
theorem poolVcCapA {V OSd OS' : Set U64} {s s5 : S} {pA dA frame fi base : U64} (h0 : VcCap st V OSd s)
    (hsub : OS' ⊆ OSd) (capP : capA st s5 pA = .Untyped frame 12#u64 fi false)
    (capD : capA st s5 dA = .AsidPool frame base)
    (capK : ∀ y ∈ OSd, y ≠ pA → y ≠ dA → capA st s5 y = capA st s y) : VcCap st V OS' s5 := by
  intro y hy
  by_cases a : y = pA
  · rw [a, capP]; exact VcCapP.ut _ _ _ _ _
  by_cases b : y = dA
  · rw [b, capD]; exact fun v h => by cases h
  rw [capK y (hsub hy) a b]
  exact h0 y (hsub hy)

end

end

end Fl4ProofsA64.P3
