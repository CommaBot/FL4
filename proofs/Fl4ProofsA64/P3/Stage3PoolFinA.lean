/-
P3 (aarch64, Stage 5, line pool): **the `PoolEndA` hypothesis discharged** from A64 P1's `makePoolEndR2` and the pool-End
line (`Stage3PoolEndA`).

* `poolHgrowA`: the reachable VSpace set after MakePool is the old one plus the pool page (`bufVs`'s input).
* **`poolFinA`**: `PoolEndA` (but `j5`) from the entry record `J`, the dropped record `Jd`, the perform's context `C`, the
  label-58 decode run `hrun = ok (Ok, s5, a)` and its entry facts (`D0`, `P0`, `hSC`): `makePoolEndR2` is applied per R2
  witness of the old `J7A`, its success branch is identified with the run's pool (`p = frame`, the table entry) and fed to
  `poolEndA`, `poolEndFactsA`, `poolPtZA`, `poolVcCapA`.

Named premises: `j5` (`Stage3PoolJ5A`, not landed). New module.
-/
import Fl4ProofsA64.P3.Stage3PoolTopA
import Fl4ProofsA64.P3.Stage3PoolEndA
import Fl4ProofsA64.P3.UtVsOkJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {nA : U64}
variable {AR : A → HwRootA → Prop}

/-- **The reachable VSpace words grow by the pool page only** (`poolVsTyR`'s reachability, as a set). -/
theorem poolHgrowA {Pp Tb : Set U64} {Lv : U64 → Nat} {s s5 : S} {frame oi : U64}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (ksb : L.ksb s5 = L.ksb s)
    (vsz : PtZ st (utVsPtA st Pp Tb Lv s) s s5)
    (htab : L.mem s5 (wa (L.ksb s) oi) = frame)
    (hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ oi →
      L.mem s5 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o))
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa frame o) = 0#u64) :
    utVsPtA st (insert frame Pp) Tb Lv s5 ⊆ utVsPtA st Pp Tb Lv s ∪ {frame} := by
  have toOld : ∀ p, p ∈ PoolSet st (insert frame Pp) s5 → p ≠ frame → p ∈ PoolSet st Pp s := by
    intro p hp hne
    obtain ⟨a, o, b, c, d, e, f⟩ := hp
    rw [ksb] at e
    have hoo : o ≠ oi := fun eq => by
      rw [eq, htab] at e
      exact hne e.symm
    exact ⟨a.resolve_left hne, o, b, c, d, by rw [← hother o b c d hoo]; exact e, f⟩
  have h' : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) Lv s :=
    h.sub.toRsub (Set.Subset.refl _) (Set.empty_subset _)
  have reach : ∀ t, VsReach st (PoolSet st (insert frame Pp) s5) ∅ Lv s5 t →
      VsReach st (PoolSet st Pp s) ∅ Lv s t := by
    intro t hr
    have sub : PoolSet st (insert frame Pp) s5 ⊆ insert frame (PoolSet st Pp s) := fun p hp => by
      by_cases e : p = frame
      · exact Or.inl e
      · exact Or.inr (toOld p hp e)
    have r2 : VsReach st (PoolSet st Pp s) ∅ Lv s5 t := (VsReach.zeroPool hz).1 (hr.poolMono sub)
    exact VsReach.ptz (Pt := utVsPtA st Pp Tb Lv s) (fun p hp => Or.inl hp) (fun p hp => Or.inr hp)
      (Set.empty_subset _) h' vsz r2
  rintro q (hq | ⟨hqT, hr⟩)
  · by_cases e : q = frame
    · exact Or.inr e
    · exact Or.inl (Or.inl (toOld q hq e))
  · exact Or.inl (Or.inr ⟨hqT, reach q hr⟩)

set_option maxHeartbeats 8000000 in
/-- **`PoolEndA` from A64 P1** (module docstring). -/
theorem poolFinA {Z Zn : XSetsA} {H0 : Heap} {OS0 U Ac Pp0 Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s s5 : S} {a : A} {σ σ1 σ' : State Unit} {m m' : McState} {parent dest : CslotPtr} {frame fi i base : U64}
    (J : JStage3A st AR Z H0 OS0 U Ac Pp0 Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (Jd : JStage3A st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) U Ac
      (dropSetA (utDA frame 12) Pp0) Tb Lv ia ie (dropSetA (utDA frame 12) N) (dropSetA (utDA frame 12) E)
      (dropSetA (utDA frame 12) Rp) (dropBfA (utDA frame 12) Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a
      (detype (utDA frame 12) σ) m')
    (C : PoolCtxA st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) s s5 a σ1
      σ' Zn m m' parent dest frame fi i base)
    (RS : RsSiteA (L := L) Z H0 OS0 Ac Pp0 Tb Lv s)
    {Ud Acd : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D0 : DecPre st H0.tcbs Z.Cs H0.omega H0 H0.frame H0.replies H0.scs H0.ntfns H0.scBits Ud Acd s .AsidControl ex)
    (P0 : SysPlace st H0 Z.Cs H0.frame H0.replies H0.ntfns OS0 s ex slot)
    (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS0 s x)
    {length buf : U64} {block call cd fp : Bool}
    (hrun : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length slot .AsidControl
      block call cd fp buf ex = ok (core.result.Result.Ok (), s5, a))
    (hs1 : m' = dropMA (utDA frame 12) m)
    (j5 : J5A st Zn (PoolH (dropHA (utDA frame 12) H0) frame 12) (dropSetA (utDA frame 12) OS0) s5 σ' m') :
    PoolEndA st ar nA Z (dropZA (utDA frame 12) Z) Zn H0 (dropHA (utDA frame 12) H0) OS0
      (dropSetA (utDA frame 12) OS0) (dropSetA (utDA frame 12) Pp0) Tb Lv ia ie s
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) s5 σ σ' m m' frame i := by
  have e12 : (12#u64 : U64).val = 12 := rfl
  have hxO : cslotAddrA parent ∈ dropSetA (utDA frame 12) OS0 := Jd.j5.2.1 _ (C.absP.isSlot Jd.j.1.place)
  have off := poolHeap_offA Jd.objAlloc C hxO
  have hwin := Jd.utWin (cslotAddrA parent) hxO frame 12#u64 fi C.hcp
  have hbase : layout.PPTR_BASE.val = 18446603336221196288 := by unfold layout.PPTR_BASE; rfl
  rw [hbase, e12] at hwin
  have hp : frame.val + 2 ^ 12 ≤ 2 ^ 64 := by omega
  have hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64 := by rw [specPtr_toNat]; omega
  have hfz : frame ≠ 0#u64 := fun e => by
    have h0 : frame.val = 0 := by rw [e]; rfl
    omega
  obtain ⟨hpal, -, -⟩ := Jd.sys.sysl.sys.ur.utv Jd.sys.sysl.sys.stz.1.1 hxO C.hcp
  rw [e12] at hpal
  have hf8 : frame.val % 8 = 0 := by omega
  have hHd := poolDrop_regionA hp hsp off
  have hOS := (poolOS_eqA hp hsp hf8 Jd.sys.ent.heap Jd.sys.ent.os off).symm
  have ksb5 : L.ksb s5 = L.ksb s := C.expo.w.1
  have htab : L.mem s5 (wa (L.ksb s) (AtOff i)) = frame := by rw [poolAtOffA C.hi]; exact C.expo.tab
  have hfree' : L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64 := by rw [poolAtOffA C.hi]; exact C.hfree
  have hks1 : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have B := J.sys.sysl
  -- A64 P1's success branch of the run, for one R2 witness, identified with the run's pool
  have post : ∀ (Pt Ub : Set U64) (hb : J7BodyA st (J7R2A st ar nA) Z H0 OS0 s σ m Pt Ub),
      ∀ (Pp Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat), S1aR2 st H0 OS0 Pt Pp Tb' Hr Te Kt Lv' Re bits nA s →
        S1aKtUt st OS0 Kt s → ∃ (x v fi1 i1 base1 : U64) (Pp' Tb'' Te' : Set U64),
          PoolP1EndA st H0 Z.Cs OS0 Z.V ia ie s s5 x v frame fl4_abi.consts.bits.ASID_POOL fi1 i1 base1 ∧
          AtOff i1 = AtOff i ∧
          S1aR2 st (PoolH (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ fl4_abi.consts.bits.ASID_POOL.val)))
            frame fl4_abi.consts.bits.ASID_POOL.val)
            (OffR frame.val (frame.val + 2 ^ fl4_abi.consts.bits.ASID_POOL.val) OS0)
            (insert frame (s1aKeptPt (H0.drop (RegionD H0 frame.val (frame.val + 2 ^ fl4_abi.consts.bits.ASID_POOL.val))) Pt))
            Pp' Tb'' (HvRt st (OffR frame.val (frame.val + 2 ^ fl4_abi.consts.bits.ASID_POOL.val) OS0) s5) Te' Kt Lv' Re
            bits nA s5 ∧
          S1aKtUt st (OffR frame.val (frame.val + 2 ^ fl4_abi.consts.bits.ASID_POOL.val) OS0) Kt s5 := by
    intro Pt Ub hb Pp Tb' Hr Te Kt Lv' Re bits R sep
    have P1 := syscall.decode_invocation.makePoolEndR2 (ar := ar) D0 P0 B J.symL hb.1 hSC J.ko R sep a rfl length
      block call cd fp buf
    rw [hrun] at P1
    have P1' := (WP.spec_ok _).1 P1
    rcases P1' with ⟨hq, -⟩ | ⟨x, v, p, sb, fi1, i1, base1, Pp', Tb'', Te', hx, src, size, nochild, pp, others, E, R2', sep'⟩
    · exfalso
      rw [hq] at htab
      rw [htab] at hfree'
      exact hfz hfree'
    · have hAt : AtOff i1 = AtOff i := by
        by_contra hne
        have := pp.tab i (Ne.symm hne)
        rw [htab, hfree'] at this
        exact hfz this
      have hp1 : p = frame := by
        have := pp.tabI
        rw [hAt, htab] at this
        exact this.symm
      subst hp1
      subst size
      exact ⟨x, v, fi1, i1, base1, Pp', Tb'', Te',
        { hx := hx, src := src, size := rfl, nochild := nochild, post := pp, others := others, E := E }, hAt, R2', sep'⟩
  have wit : ∀ (Pt Ub : Set U64) (hb : J7BodyA st (J7R2A st ar nA) Z H0 OS0 s σ m Pt Ub),
      ∃ (Pp Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat), S1aR2 st H0 OS0 Pt Pp Tb' Hr Te Kt Lv' Re bits nA s ∧
        S1aKtUt st OS0 Kt s := fun Pt Ub hb => by
    obtain ⟨Pp, Tb', Hr, Te, Kt, Lv', Re, bits, R, sep, -⟩ := hb.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨Pp, Tb', Hr, Te, Kt, Lv', Re, bits, R, sep⟩
  obtain ⟨Pt0, Ub0, hb0⟩ := J.j7
  obtain ⟨Pp1, Tb1, Hr1, Te1, Kt1, Lv1, Re1, bits1, R0, sep0⟩ := wit Pt0 Ub0 hb0
  obtain ⟨x0, v0, fi0, i0, base0, -, -, -, E1, hAt, R2z, sz⟩ := post Pt0 Ub0 hb0 Pp1 Tb1 Hr1 Te1 Kt1 Lv1 Re1 bits1 R0 sep0
  have facts := poolEndFactsA (OS' := dropSetA (utDA frame 12) OS0) B J.poolOff E1 hHd hOS
  have hvc : VcCap st Zn.V (dropSetA (utDA frame 12) OS0) s5 := by
    obtain ⟨-, -, -, -, -, -, vcd, -⟩ := Jd.j7
    rw [C.eV]
    exact poolVcCapA vcd Set.Subset.rfl C.expo.capP C.expo.capD C.expo.capK
  have hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ AtOff i →
      L.mem s5 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := fun o h1 h2 h8 hne =>
    facts.hother o h1 h2 h8 (fun e => hne (e.trans hAt))
  have vsz : PtZ st (utVsPtA st (dropSetA (utDA frame 12) Pp0) Tb Lv s) s s5 := by
    have ptKs : ∀ b, PtW Pt0 b → ¬ AsW (L.ksb s) b := J.ko.ptAsWG R0.footprint B.ly.ksw (R0.footprint.fit J.sys.ent.heap)
    have z := poolPtZA hb0.1 ptKs E1
    exact fun b hb => z b (ptw_mono (utVsPt_subR2A R0 Jd.sys.ent.vs) hb)
  have hz := poolZeroWordsA C.expo.pool
  have hgrow : utVsPtA st (insert frame (dropSetA (utDA frame 12) Pp0)) Tb Lv s5 ⊆
      utVsPtA st (dropSetA (utDA frame 12) Pp0) Tb Lv (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∪ {frame} := by
    have g := poolHgrowA Jd.sys.ent.vs ksb5 vsz htab hother hz
    have sA : Aligned (stA (L.curW s)) := by
      rw [stA_eq]; exact field_aligned (J.toJEntA.sq.tcbs _ J.toJEntA.sq.curT) (by simp) (by simp)
    have k : ∀ b, VsR (L.ksb s) (utVsPtA st (dropSetA (utDA frame 12) Pp0) Tb Lv s) b →
        L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) b = L.mem s b := fun b hb => by
      obtain ⟨al, ne⟩ := RS.vs b (hb.imp (ptw_mono (utVsPtA_monoA (st := st) (Tb := Tb) (Lv := Lv) (s := s)
        (show dropSetA (utDA frame 12) Pp0 ⊆ Pp0 from fun _ h => h.1))) id)
      exact L.mem_wr_ne sA al (fun e => ne (UScalar.eq_of_val_eq e).symm)
    rw [(utVsPt_keepA Jd.sys.ent.vs hks1 k).2]
    exact g
  exact
    { Ee := fun Pt Ub hb => by
        obtain ⟨Pp2, Tb2, Hr2, Te2, Kt2, Lv2, Re2, bits2, R2, sep2⟩ := wit Pt Ub hb
        obtain ⟨x, v, fi, i2, base, -, -, -, E2, -, -, -⟩ := post Pt Ub hb Pp2 Tb2 Hr2 Te2 Kt2 Lv2 Re2 bits2 R2 sep2
        exact poolEndA hb P0 B J.ko E2 hHd hOS hvc fun Pp Tb' Hr Te Kt Lv' Re bits R sep => by
          obtain ⟨x', v', fi', i', base', Pp', Tb'', Te', -, -, R2', sep'⟩ := post Pt Ub hb Pp Tb' Hr Te Kt Lv' Re bits R sep
          exact ⟨Pp', Tb'', Te', R2', sep'⟩
      hHE := facts.hHE
      hsys := facts.hsys
      hsym := facts.hsym
      hblk := facts.hblk
      hpo := facts.hpo
      hother := hother
      vsz := vsz
      hgrow := hgrow
      j5 := j5 }

end

end

end Fl4ProofsA64.P3
