/-
P3 (aarch64, A64-P3 Lift 1b): **the record across the access-flag clear** (`ARMPageTestAndClearAccessed`'s
`fetch_and` of one leaf word with `~~~D_AF`), with the spec state unchanged: **`JSyscallA.clearAFA`**.

The joint relation is `jat_clearAF` (`P3/FrReplyA`); the A64 P1 facts are the ones its S1a step uses
(`PtW.sysK`, `S1aR2.ofAccessWrite`, the cap-only classes along `OSKeep`).

Named premises: none beyond the record.
-/
import Fl4ProofsA64.P3.Stage3ReplyOneA
import Fl4ProofsA64.P3.Stage3SyscallA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3VsFootA
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P1.S1aR2AccessPost
import Fl4ProofsA64.P1.S1aHiTca
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- Clearing `D_AF` (bit 10) keeps every bit-mask that misses it. -/
theorem andNot1024A (w c : U64) (hc : (~~~1024#u64) &&& c = c) : (w &&& ~~~1024#u64) &&& c = w &&& c := by
  have h : (~~~1024#u64 : U64).bv &&& c.bv = c.bv := congrArg UScalar.bv hc
  apply UScalar.eq_of_val_eq
  refine congrArg BitVec.toNat (show (w.bv &&& (~~~1024#u64 : U64).bv) &&& c.bv = w.bv &&& c.bv from ?_)
  rw [BitVec.and_assoc, h]

theorem andNot1024_3A (w : U64) : (w &&& ~~~1024#u64) &&& 3#u64 = w &&& 3#u64 := by
  refine andNot1024A w _ (UScalar.eq_of_val_eq ?_)
  refine congrArg BitVec.toNat (show (~~~(1024#64 : BitVec 64)) &&& 3#64 = 3#64 by decide)

theorem andNot1024_bit0A (w : U64) : dBitA (w &&& ~~~1024#u64) 0 = dBitA w 0 := by
  unfold dBitA
  change (w.bv &&& ~~~(1024#64)).getLsbD 0 = w.bv.getLsbD 0
  rw [BitVec.getLsbD_and, show (~~~(1024#64 : BitVec 64)).getLsbD 0 = true by decide, Bool.and_true]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The narrowed Stage-1 typing across the access-flag clear** of a word that is no installed pool's word and no
ASID-table word. -/
theorem utVsTy_clearAFA {H : Heap} {OS V Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {sl : U64} (hsl : Aligned sl)
    (T : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (V0 : UtVsOkA st H OS V Pp Tb Lv s)
    (hA : ¬ AsW (L.ksb s) sl)
    (hP : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o ≠ sl) :
    let q := L.wr s sl (L.mem s sl &&& ~~~1024#u64)
    VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q ∧ UtVsOkA st H OS V Pp Tb Lv q ∧
      utVsPtA st Pp Tb Lv q ⊆ utVsPtA st Pp Tb Lv s := by
  intro q
  have hks : L.ksb q = L.ksb s := L.ksb_wr _ _ _
  have ne : ∀ b, Aligned b → b ≠ sl → L.mem q b = L.mem s b := fun b hb h => mem_wr_ne' hsl hb h.symm
  have bits : ∀ b, Aligned b → (L.mem q b &&& 3#u64) = (L.mem s b &&& 3#u64) ∧
      (L.mem q b &&& vspace.ADDR_MASK) = (L.mem s b &&& vspace.ADDR_MASK) := fun b hb => by
    by_cases h : b = sl
    · rw [h, show L.mem q sl = L.mem s sl &&& ~~~1024#u64 from L.mem_wr_same hsl]
      exact ⟨andNot1024_3A _, andNot1024A _ _ (UScalar.eq_of_val_eq
        (congrArg BitVec.toNat (congrArg UScalar.bv (show (~~~1024#u64) &&& vspace.ADDR_MASK = vspace.ADDR_MASK from
          s1aAccessMaskStage1))))⟩
    · rw [ne b hb h]; exact ⟨rfl, rfl⟩
  have asid : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem q (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := fun o h1 h2 h8 =>
    ne _ (V0.al _ (Or.inr ⟨o, h1, h2, h8, rfl⟩)) (fun e => hA ⟨o, h1, h2, h8, e.symm⟩)
  have hps : PoolSet st Pp q = PoolSet st Pp s := by
    ext p
    unfold PoolSet
    rw [hks]
    constructor <;> rintro ⟨hp, o, h1, h2, h8, e, hn⟩
    · exact ⟨hp, o, h1, h2, h8, by rw [← asid o h1 h2 h8]; exact e, hn⟩
    · exact ⟨hp, o, h1, h2, h8, by rw [asid o h1 h2 h8]; exact e, hn⟩
  have poolAl : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa p o) :=
    fun p hp o h1 h2 => V0.al _ (Or.inl ⟨p, Or.inl hp, o, h1, h2, rfl⟩)
  have poolW : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem q (wa p o) = L.mem s (wa p o) := fun p hp o h1 h2 => ne _ (poolAl p hp o h1 h2) (hP p hp o h1 h2)
  have tabAl : ∀ p ∈ Tb, VsReach st (PoolSet st Pp s) ∅ Lv s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      Aligned (wa p o) := fun p hp r o h1 h2 => V0.al _ (Or.inl ⟨p, Or.inr ⟨hp, r⟩, o, h1, h2, rfl⟩)
  have back : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv q p → VsReach st (PoolSet st Pp s) ∅ Lv s p ∧ p ∈ Tb := by
    intro p r
    induction r with
    | hr h => exact absurd h (Set.notMem_empty _)
    | @root0 p o hp h1 h2 h3 h4 =>
      rw [poolW p hp o h1 h2] at h3 h4 ⊢
      exact ⟨.root0 hp h1 h2 h3 h4, ((T.pool p hp o h1 h2 h3).1 h4).1⟩
    | @root2 p o hp h1 h2 h3 =>
      rw [poolW p hp o h1 h2] at h3 ⊢
      have hn : L.mem s (wa p o) ≠ 0#u64 := fun e => by
        rw [e] at h3
        exact absurd (congrArg UScalar.val h3) (by simp)
      exact ⟨.root2 hp h1 h2 h3, ((T.pool p hp o h1 h2 hn).2 h3).1⟩
    | @step p o _ hl h1 h2 h3 ih =>
      have al := tabAl p ih.2 ih.1 o h1 h2
      rw [(bits _ al).1] at h3
      rw [(bits _ al).2]
      exact ⟨.step ih.1 hl h1 h2 h3, (T.desc p ih.2 ih.1 hl o h1 h2 h3).1⟩
  have sub : utVsPtA st Pp Tb Lv q ⊆ utVsPtA st Pp Tb Lv s := by
    unfold utVsPtA
    rw [hps]
    rintro p (h | ⟨h, r⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, (back p r).1⟩
  refine ⟨?_, ?_, sub⟩
  · rw [hks, hps]
    refine ⟨fun o h1 h2 h8 h => ?_, fun p hp o h1 h2 h => ?_, fun p hp r hl o h1 h2 h => ?_⟩
    · rw [asid o h1 h2 h8] at h ⊢; exact T.tbl o h1 h2 h8 h
    · rw [poolW p hp o h1 h2] at h ⊢; exact T.pool p hp o h1 h2 h
    · have rs := (back p r).1
      have al := tabAl p hp rs o h1 h2
      rw [(bits _ al).1] at h
      rw [(bits _ al).2]
      exact T.desc p hp rs hl o h1 h2 h
  · unfold UtVsOkA
    rw [hks]
    exact VrOK.monoPtA V0 sub

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across the access-flag clear** of the leaf word that FL4's walk reaches (module docstring). -/
theorem JSyscallA.clearAFA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    {f : vspace.FrameCap} {root k : U64} {lu : vspace.PtSlot}
    (hfr : vspace.frame_root st s f.asid = ok (.Ok (root, k)))
    (hme : vspace.mapped_entry st s f root = ok (some lu))
    {P j : U64} (hP : P ∈ Z.S1 ∨ ∃ y ∈ Z.Y, P = wa y 4096#u64) (hj : j.val < 512) (hlu : lu.slot = peAF P j) :
    let q := L.wr s (peAF P j) (L.mem s (peAF P j) &&& ~~~1024#u64)
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) q a σ m ∧
      L.curW q = L.curW s ∧ L.mem q (scA (L.curW s)) = L.mem s (scA (L.curW s)) ∧
      L.mem q (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
  intro q
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J3.j7
  have h := W.r2
  have E0 := J3.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J3.j.1.cdt.tree.grow J3.j5.2.1 (fun x hx hn => J3.j5.2.2 x hx hn)
  obtain ⟨jx, -, -, -, -, hcur, hsc, hiq, -⟩ := jat_clearAF E0 RS J3.tabS1 J3.tabExt hTr hP hj
  -- the leaf in A64 P1's form
  have loc : PtW (TbO Tb7 Hr) lu.slot := by
    have res := post_of_okA (vspace.frame_root.ty (st := st) h.core.stage1.sub rfl f.asid) hfr
    obtain ⟨reach, lev⟩ := res _ rfl
    obtain ⟨p, hp, off, bound, al, address, below⟩ :=
      post_of_okA (vspace.mapped_entry.leafSlot h.core.stage1.sub reach lev f) hme lu rfl
    exact ⟨p, ⟨hp.1, fun r => (Nat.ne_of_gt below) (h.place.high.lv p r)⟩, off, bound, al, address⟩
  have foot : PtW Pt lu.slot := ptw_mono (tbo_sub.trans h.place.tables) loc
  have al : Aligned lu.slot := W.vr.al _ (Or.inl foot)
  rw [hlu] at loc foot al
  have one : WritesIn st s q (· = peAF P j) := writesIn_wr al
  have writes : WritesIn st s q (PtW Pt) := one.mono (fun _ e => e.symm ▸ foot)
  have ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b :=
    J3.ko.ptAsWG h.footprint J3.sys.sysl.ly.ksw (h.footprint.fit J3.sys.ent.heap)
  have tbl := TabKeep.ofW W.vr writes ptKs
  have hB := J3.sys.ent.bxi.blk
  obtain ⟨⟨sysl, symL⟩, kept⟩ := PtW.sysK J3.sys.ent.heap J3.sys.ent.os W.vr J3.sys.sysl J3.symL hB writes
  have ne : ∀ b, Aligned b → b ≠ peAF P j → L.mem q b = L.mem s b := fun b hb e => one.mem_eq hb e
  have edit : S1aAccessWrite st OS Pt Hr s q := by
    refine ⟨tbl, fun root hr => ?_, fun x hx => kept.capA hx, fun b hb => ?_⟩
    · have header : PtW Pt (wa root 4088#u64) :=
        ⟨root, h.place.tables (h.place.high.sub hr), 4088#u64, by decide, by decide, rfl⟩
      exact ne _ (W.vr.al _ (Or.inl header)) (fun eq => h.place.high.tbo loc root hr eq.symm)
    · by_cases e : b = peAF P j
      · rw [e]; exact Or.inr (L.mem_wr_same al)
      · exact Or.inl (ne b (W.vr.al _ (Or.inl hb)) e)
  obtain ⟨_, _, _, kinds, _, _⟩ := J3.sys.sysl.sys.stz.1.1.mdbS
  have R' := h.ofAccessWrite J3.sys.ent.heap kinds edit
  have edge : EdgeKeepOn st (KtHdrW st OS Kt s) s q := fun b hF h3 => by
    have bal : Aligned b := by
      rcases hF with ⟨t, ht, o, o1, o2, rfl⟩ | ⟨R, hR, o, o1, o2, rfl⟩
      · exact W.vr.al _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, o1, o2, rfl⟩)
      · exact W.vr.al _ (Or.inl ⟨R, h.place.tables (h.place.high.sub (h.highRoots ▸ hR)), o, by omega, o2, rfl⟩)
    by_cases e : b = peAF P j
    · have m3 := edit.mask (e ▸ foot) 3#u64 (by decide)
      have ma := edit.mask (e ▸ foot) vspace.ADDR_MASK s1aAccessMaskStage1
      refine ⟨by rw [← m3]; exact h3, ?_⟩
      unfold kChild; rw [ma]
    · rw [ne b bal e] at h3 ⊢; exact ⟨h3, rfl⟩
  have Fx : S1aStepFix st H Z.Cs OS Z.V Ub Pt Kt KLv ia ie nA q :=
    S1aStepFix.mk sysl symL (S1aArmCol.ofTZ tbl.toDel W.col) (CapInv.keepO W.fu kept) (CapInv.keepO W.vcc kept)
      (CapInv.keepO h.pageTables kept) (CapInv.keepO h.hvPt kept) h.footprint (CapInv.keepO W.df kept)
      R'.highHeaders (CapInv.keepO h.eptRoots kept) (CapInv.keepO h.pageObjects kept)
      (CapInv.keepO h.highObjects kept) (W.sep.keep kept) R'.ex
      (W.hiK.keep ⟨edge, fun y hy R m a c => ⟨y, hy, m, a, (kept.capA hy).symm.trans c⟩⟩)
  have j7 : J7A st (J7R2A st ar nA) Z H OS q σ m :=
    J7A.of_stepFixedA Fx W.vr tbl.1 W.al W.vu (PoolNamed.ofTab tbl.1 tbl.2 kept W.pn) (schedPage_ptA R' W.sp)
      (fun b hb o ho => by rw [tbl.1]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ) (m := m) Fx W.ktK)
  -- the VSpace typing of the record's own sets
  have R := J3.j.1.vs
  have hPa : P.val % 4096 = 0 := by
    rcases hP with hP | ⟨y, hy, rfl⟩
    · exact Nat.mod_eq_zero_of_dvd (R.al P hP)
    · exact waWin_modA (R.yal y hy)
  have hAs : ¬ AsW (L.ksb s) (peAF P j) := ptKs _ foot
  have hPool : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o ≠ peAF P j := by
    rintro p ⟨-, o', h1, h2, h8, e, hn⟩ o ho ho8 eq
    obtain ⟨hi, hhi, ea⟩ := asW_iff_atAF.1 (⟨o', h1, h2, h8, rfl⟩ : AsW (L.ksb s) (wa (L.ksb s) o'))
    rw [ea] at e
    have hpZ : p ∈ Z.Pp := e ▸ R.tmem hi hhi (by rw [e]; exact hn)
    have pa : p.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (R.pal p hpZ)
    have pb : p.val < 2 ^ 64 := p.bv.isLt
    have Pb : P.val < 2 ^ 64 := P.bv.isLt
    have ep : p = P := by
      have ev := congrArg UScalar.val eq
      rw [wa_valm, Nat.mod_eq_of_lt (by omega), peAF_valA (by omega) hj] at ev
      exact UScalar.eq_of_val_eq (by omega)
    obtain ⟨pf, hpf, -⟩ := R.pool p hpZ
    rcases hP with hP | ⟨y, hy, rfl⟩
    · obtain ⟨pt, hpt, -⟩ := R.pt P hP
      rw [ep, hpt] at hpf
      cases hpf
    · exact J3.j.1.ext.ypp y hy (ep ▸ hpZ)
  obtain ⟨vsT, vsOk', vsSub⟩ := utVsTy_clearAFA al J3.sys.ent.vs J3.vsOk hAs hPool
  have bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q :=
    BlkOK.bxi (blk_capw_wr hB al (Or.inr ⟨W.vr.om _ (Or.inl foot), W.vr.sg _ (Or.inl foot)⟩))
  have sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie q :=
    ⟨⟨J3.sys.ent.heap, bxi, J3.sys.ent.os, J3.sys.ent.user.ksb tbl.1, vsT, by rw [tbl.1]; exact J3.sys.ent.ksw⟩, sysl⟩
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H q Z.Q Z.R :=
    inv_of_capw J3.sq writes (fun b hb => Or.inl (Or.inl (W.vr.om b (Or.inl hb))))
  have poolOff : PoolOff st H Z.Cs OS q := PoolOff.ofTab tbl.1 tbl.2 J3.poolOff
  have bit : ∀ p ∈ Pt, ∀ i : U64, i.val < 512 → dBitA (L.mem q (peAF p i)) 0 = dBitA (L.mem s (peAF p i)) 0 := by
    intro p hp i hi
    have w : PtW Pt (peAF p i) := ⟨p, hp, core.num.U64.wrapping_mul i 8#u64,
      by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩
    by_cases e : peAF p i = peAF P j
    · rw [e, show L.mem q (peAF P j) = L.mem s (peAF P j) &&& ~~~1024#u64 from L.mem_wr_same al]
      exact andNot1024_bit0A _
    · rw [ne _ (W.vr.al _ (Or.inl w)) e]
  have hcpu : L.cpu q = L.cpu s := L.cpu_wr _ _ _
  have unmPt : UnmPtSpecA st Z m OS q σ := by
    have tab : ∀ ty p, p ∈ Pt → UnmTabA st Z m s σ ty p → UnmTabA st Z m q σ ty p := fun ty p hp u =>
      ⟨fun i hi => by rw [bit p hp i hi]; exact u.inv i hi, u.spec, u.off.of_ksA tbl.1 hcpu⟩
    refine ⟨fun u hu p asid va c => ?_, fun u hu p asid c => ?_, fun u hu p asid va c => ?_,
      fun u hu p asid c => ?_⟩
    · have o := (kept.capA hu).symm.trans c
      exact tab _ _ (W.sp p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) (J3.unmPt.pt u hu p asid va o)
    · have o := (kept.capA hu).symm.trans c
      exact tab _ _ (W.sp p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (J3.unmPt.vs u hu p asid o)
    · have o := (kept.capA hu).symm.trans c
      have l0 : p ∈ Pt := W.sp p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
      have l1 : wa p 4096#u64 ∈ Pt := W.sp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, _, _, o, rfl⟩)))⟩)))))))
      have u0 := J3.unmPt.s2 u hu p asid va o
      refine ⟨fun i hi => ?_, u0.spec⟩
      by_cases hlo : i.val < 512
      · rw [bit p l0 i hlo]; exact u0.inv i hi
      · obtain ⟨i', hi', ei⟩ := peAF_hiA p i (by omega) hi
        have := u0.inv i hi
        rw [ei] at this ⊢
        rw [bit _ l1 i' hi']; exact this
    · have o := (kept.capA hu).symm.trans c
      have l1 : wa p 4096#u64 ∈ Pt := W.sp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, _, o, rfl⟩)))⟩)))))))
      have u0 := J3.unmPt.hv u hu p asid o
      exact ⟨fun i hi => by rw [bit _ l1 i hi]; exact u0.inv i hi, u0.spec⟩
  have j5 : J5A st Z H OS q σ m := by
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J3.j5.1.1 kept, IrqRunA.keepO hTr.lk J3.j5.1.2.1 kept,
      HandlersActiveA.keepO hTr.lk J3.j5.1.2.2 kept tbl.1 (fun i hi => ?_)⟩, J3.j5.2.1,
      fun y hy hn => by rw [kept.capA hy]; exact J3.j5.2.2 y hy hn⟩
    have hal : Aligned (irqWordA (L.ksb s) i) := by
      have := J3.sr.toSchedSRN.ksb_al
      have := irqWordA_val J3.sr.ksFit hi
      show _ % 8 = 0
      omega
    refine ne _ hal (fun e => ?_)
    have o : (wa 224#u64 (core.num.U64.wrapping_mul i 8#u64)).val < 223488 := by
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    exact W.vr.ks _ (Or.inl foot) _ o e
  refine ⟨?_, hcur, hsc, hiq⟩
  exact J3.of_vsWordsA (hw := Z.hw) (P := (· = peAF P j)) one
    (fun b e => by
      subst e
      refine vsWord_entryA ?_ hj
      rcases hP with hP | hP
      · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP)))))))
    ⟨by cases σ; rfl, fun _ => Or.inl rfl, fun _ _ h => h⟩ (fun _ _ _ h => h) jx sys vsOk' (bufVs_subA J3.bufVs tbl.1 vsSub) sq poolOff unmPt j5 j7
    symL J3.j5.2.1

end

end

end Fl4ProofsA64.P3
