/-
P3 (aarch64, A64-P3 Untyped, J8 `hW`): **the record across the preemption point's `WORK_UNITS` write**.

* `JStage3A.of_workUnitsA`: `JStage3A` (concrete J5, J7 at `J7R2A`) and `SymL` after FL4's `ks_set WORK_UNITS`; the
  spec state is unchanged. Through `JStage3A.of_schedWr` (the word is a kernel-state global).
* **`UtRstInvA.workUnitsA`**: the reset loop's invariant after the write, and the `OS` caps — `preemption_point_refinesA`'s
  `hW` for `R := UtRstInvA`.

Named premises:
* [J] `hvw`: no word of `sys.ent.vs`'s pools and tables, and no ASID-table word, is `WORK_UNITS`.

New theorems only.
-/
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.Stage3RestartA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across the `WORK_UNITS` write** (module docstring). -/
theorem JStage3A.of_workUnitsA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hvw : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS) (v : U64) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA))
        (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) a σ m ∧
      SymL st H Z.Cs (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) ∧
      OSKeep st OS s (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) := by
  obtain ⟨wu, ewu⟩ : ∃ wu, wu = wa (L.ksb s) layout.ks.WORK_UNITS := ⟨_, rfl⟩
  rw [← ewu]
  have hblk := BXI.blk J.sys.ent.bxi
  obtain ⟨ha, hΩ, hnS⟩ := ks_work_units hblk
  rw [← ewu] at ha hΩ hnS
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have e40 : (layout.ks.WORK_UNITS : U64).val = 40 := by unfold layout.ks.WORK_UNITS; rfl
  have wv : wu.val = (L.ksb s).val + 40 := by
    rw [ewu, wa_valP, e40]; exact Nat.mod_eq_of_lt (by omega)
  have kb : L.ksb (L.wr s wu v) = L.ksb s := L.ksb_wr _ _ _
  have hw : WritesIn st s (L.wr s wu v) (· = wu) := writesIn_wr ha
  have memk : ∀ b, Aligned b → b ≠ wu → L.mem (L.wr s wu v) b = L.mem s b := fun b hb ne => hw.mem_eq hb ne
  have C := LvC.of_blk hblk
  -- the system invariants
  have blk2 := blk_capw_wr (st := st) (v := v) hblk ha (Or.inr ⟨hΩ, hnS⟩)
  have d : DFB st H Z.Cs (L.curW s) ∅ (· = wu) s (L.wr s wu v) :=
    DFB.ofBw C hw fun b e => by rw [e]; exact ⟨hΩ, hnS⟩
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  have hBo : ∀ y ∈ OS, ∀ b : U64, y.val ≤ b.val → b.val < y.val + 32 → ¬ b = wu := by
    intro y hy b h1 h2 e
    refine J.sys.sysl.ly.kslo layout.ks.WORK_UNITS (by rw [e40]; omega) y hy ?_
    rw [← ewu, ← e]
    exact ⟨h1, h2⟩
  obtain ⟨sysl2, Y2⟩ := SysL.dfB P J.sys.ent.bxi hrun hKo (fun b e => by rw [e]; exact ⟨hΩ, hnS⟩) hBo J.sys.sysl Y d
  have hvsT : VsTy st (L.ksb (L.wr s wu v)) Pp Tb Lv (L.wr s wu v) := by
    rw [kb]
    refine VsTy.keepZ (Pt := Pp ∪ Tb) Set.subset_union_left Set.subset_union_right J.sys.ent.vs
      (VsZ.of_keep fun b hb => ?_)
    have h := hvw b hb
    rw [← ewu] at h
    exact memk b h.1 h.2
  -- heap objects other than `other` ones are off the state block
  have offK : ∀ q k, H q = some k → (∀ y, k ≠ .other y) → ∀ b : U64, q.val ≤ b.val → b.val < q.val + 2 ^ k.bits →
      b ≠ wu := by
    intro q k hq ne b h1 h2 e
    rw [e, wv] at h1 h2
    rcases J.ko.1 q k hq ne with g | g <;> omega
  -- the write is off the record's words
  have hW : ∀ b, b = wu → ¬ UtRdA st Z N E Rp Bf m s σ b := by
    intro b e hrd
    have hom := C.om wu hΩ
    have tcbOff : ∀ t ∈ Z.T, ¬ (t.val ≤ b.val ∧ b.val < t.val + 4096) := by
      intro t ht h
      have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      rw [e] at h
      rcases hom.2.1 t htH with g | g <;> omega
    cases ut_rd_whereA J hrd with
    | tcb t ht h1 h2 => exact tcbOff t ht ⟨by omega, h2⟩
    | ibuf t ht h =>
      have g := ut_sbValA J ht
      refine tcbOff t ht ?_
      rcases h with h | h <;> rw [h] <;> omega
    | other q len hq h1 h2 =>
      have g := J.j.1.place.ks q _ hq (fun h => by cases J.j.1.place.irqK hq h)
      simp only [ObjKindA.size, ksSizeA] at g
      rw [e, wv] at h1 h2
      omega
    | sc c y k hc hk h =>
      have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
      obtain ⟨z, hz⟩ := hcH
      have hsz := J.scSize c hc y k hk
      have eb : H.scBits c = z := by simp [Heap.scBits, hz]
      rw [eb] at hsz
      obtain ⟨g1, g2⟩ := h
      refine offK c _ hz (fun _ h => by cases h) b g1 (lt_of_lt_of_le g2 ?_) e
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hsz) _
    | node c o hc ho h =>
      have v' : b.val = L.nodeBase s c + o.val := by rw [h]; exact nodeAt_val (J.sq.nodes c hc) ho
      have hc' : c ∈ Z.Cs := hc
      rcases hom.2.2 c hc' with g | g <;> (rw [e] at v'; omega)
    | glob o ho h =>
      have v' : b.val = (L.ksb s).val + o.val := by
        rw [h, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, wv] at v'
      omega
  have H2 : UtCnStepA σ σ := UtCnStepA.refl σ
  have wS : WritesIn st s (L.wr s wu v) (SchedStepWA (st := st) Z m σ s) :=
    hw.mono fun b e => Or.inl (Or.inr (Or.inl (Or.inl (by rw [e, wv]; omega))))
  have osk : OSKeep st OS s (L.wr s wu v) := J.osKeep_stepA wS
  -- the scheduler queues
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H (L.wr s wu v) Z.Q Z.R := by
    have hom := C.om wu hΩ
    refine utFr_sqA (Sg := H.frame) J.sq hw (fun y hy K h1 h2 h3 => ?_) (fun c hc o ho h8 => ?_) (fun b hb => ?_) (fun q hq => ?_)
    · have f := J.sys.ent.heap.fits y .tcb hy
      have al := J.sys.ent.heap.align y .tcb hy
      simp only [HKind.bits] at f al
      have ev : (wa y K).val = y.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by unfold Aligned; rw [ev]; omega, fun e => ?_⟩
      have g := congrArg UScalar.val e
      rw [ev] at g
      rcases hom.2.1 y hy with k | k <;> omega
    · refine ⟨nodeAt_aligned (J.sq.nodes c hc) ho h8, fun e => ?_⟩
      have g : (L.nodeAt s c o).val = L.nodeBase s c + o.val := nodeAt_val (J.sq.nodes c hc) ho
      rw [e] at g
      rcases hom.2.2 c hc with k | k <;> omega
    · have g := C.sub b hb
      exact ⟨(C.om b g).1, fun e => hnS (e ▸ hb)⟩
    · have hk : ∃ k, H q = some k ∧ (∀ y, k ≠ .other y) ∧ 4 ≤ k.bits := by
        rcases hq with h | h
        · exact ⟨_, h, fun _ g => (by cases g), by simp [HKind.bits]⟩
        · exact ⟨_, h, fun _ g => (by cases g), by simp [HKind.bits]⟩
      obtain ⟨k, hk, ne, b4⟩ := hk
      have al := J.sys.ent.heap.align q k hk
      have f := J.sys.ent.heap.fits q k hk
      have h16 : 2 ^ 4 ≤ 2 ^ k.bits := Nat.pow_le_pow_right (by decide) b4
      have h8 : 8 ∣ q.val := by
        have : 2 ^ 3 ∣ 2 ^ k.bits := Nat.pow_dvd_pow 2 (by omega)
        exact (show (8 : Nat) ∣ 2 ^ k.bits from this).trans (Nat.dvd_of_mod_eq_zero al)
      have eh : (epHeadA q).val = q.val := by simp [epHeadA]
      have et : (epTSA q).val = q.val + 8 := by
        unfold epTSA
        have e8 : (layout.ep.TAIL_STATE : U64).val = 8 := by unfold layout.ep.TAIL_STATE; rfl
        rw [wa_valP, e8]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨by unfold Aligned; rw [eh]; omega, offK q k hk ne _ (by omega) (by omega),
        by unfold Aligned; rw [et]; omega, offK q k hk ne _ (by omega) (by omega)⟩
  have hTable (i : U64) : L.mem (L.wr s wu v) (wa (L.ksb s) (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
    have h := hvw _ (.inr (asW_at _ i))
    rw [← ewu] at h
    exact memk _ h.1 h.2
  have tAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun t ht K h1 h2 =>
    field_aligned (J.sr.core.tcbs t ht) h1 h2
  have sbAl : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64) := by
    intro t ht
    have g := ut_sbValA J ht
    have al := (J.sr.core.tcbs t ht).align
    refine ⟨tAl t ht _ (by simp) (by simp), by unfold Aligned; rw [g.1]; omega, by unfold Aligned; rw [g.2]; omega⟩
  have rAl : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
    intro r hr'
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr'
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    constructor <;> show _ % 8 = 0 <;> omega
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st Z H OS (L.wr s wu v) σ m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        have hv := irqWordA_val J.sr.ksFit hi
        have hal : Aligned (irqWordA (L.ksb s) i) := by
          have := J.sr.toSchedSRN.ksb_al
          show _ % 8 = 0
          omega
        rw [eI]
        exact memk _ hal (fun e => by rw [e, wv] at hv; omega))⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  have j7 : J7A st (J7R2A st nA) Z H OS (L.wr s wu v) σ m := by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut⟩ := J.j7
    have vsr : VsKeep st (L.ksb s) Pt s (L.wr s wu v) := fun b hb => by
      refine wS.mem_eq (vr.al _ hb) ?_
      by_cases h : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := h
        have ev : b.val = (L.ksb s).val + o.val := by
          rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA vr hb h
    have tab : TabKeep st s (L.wr s wu v) := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      S1aCapCol.ofOSK osk cc, CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p ?_,
      by rw [kb]; exact vcw, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)
    · unfold SchedPageA at hp ⊢
      rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      · rw [osk.capA hu] at hp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hp⟩))))))
  refine ⟨?_, Y2, osk⟩
  exact JStage3A.of_schedWr J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wS
    (SpecSchedA.refl σ) (SSzA.refl σ) rfl J.j.1.ar (fun _ _ => rfl)
    ⟨utFr_entA J.sys.ent blk2 kb hvsT, sysl2⟩ sq2 (poolOff_keepTableA (Z := Z) J.poolOff kb hTable)
    (utFr_schedSRA hw hW H2 J.sr) J.scCov (utFr_epA hw hW H2 J.ep J.iplaced.e)
    (utFr_ntfnA hw hW H2 J.ntfn J.iplaced.n) (utFr_replyA hw hW H2 J.reply rAl)
    (utFr_bufCoverA hw hW H2 J.bufCover sbAl) J.idleNoFault
    (utFr_mcpA hw hW H2 J.mcp fun t ht => tAl t ht _ (by simp) (by simp))
    (utFr_yieldA hw hW H2 J.yieldRel fun t ht => tAl t ht _ (by simp) (by simp)) J.sinv j5 j7

/-- **The reset loop's invariant across the `WORK_UNITS` write** (`preemption_point_refinesA`'s `hW`). -/
theorem UtRstInvA.workUnitsA {p sb x : U64} {i : U64} {s s1 : S} {a : A} {σ : State Unit}
    (I : UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hvw : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS) {v : U64}
    (h : obj.ks_set st s layout.ks.WORK_UNITS v = ok s1) :
    UtRstInvA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s1 a σ i ∧
      ∀ y ∈ OS, capA st s1 y = capA st s y := by
  have e1 : s1 = L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v := by
    have g := eq_of_spec_fd (obj.ks_set.spec (st := st) s layout.ks.WORK_UNITS v)
    exact okinj (h.symm.trans g)
  obtain ⟨J2, Y2, osk⟩ := JStage3A.of_workUnitsA I.rec_ I.place I.symL I.run hvw v
  rw [← e1] at J2 Y2 osk
  have kb : L.ksb s1 = L.ksb s := by rw [e1]; exact L.ksb_wr _ _ _
  have cpu : L.cpu s1 = L.cpu s := by rw [e1]; exact L.cpu_wr _ _ _
  have hblk := BXI.blk I.rec_.sys.ent.bxi
  obtain ⟨ha, hΩ, -⟩ := ks_work_units hblk
  have C := LvC.of_blk hblk
  have hom := C.om _ hΩ
  obtain ⟨wu, ewu⟩ : ∃ wu, wu = wa (L.ksb s) layout.ks.WORK_UNITS := ⟨_, rfl⟩
  rw [← ewu] at ha hom
  have memk : ∀ b : U64, Aligned b → b.val ≠ wu.val → L.mem s1 b = L.mem s b := fun b hb ne => by
    rw [e1, ← ewu]; exact L.mem_wr_ne ha hb (fun e => ne e.symm)
  have curW : L.curW s1 = L.curW s := by
    have hc := I.rec_.sq.cur
    have nd := I.rec_.sq.nodes _ hc
    have d : layout.node.CUR_THREAD.val < 4288 := by simp [layout.node.CUR_THREAD]
    have al := nodeAt_aligned nd d (by simp [layout.node.CUR_THREAD])
    have g : (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD).val =
        L.nodeBase s (L.cpu s) + layout.node.CUR_THREAD.val := nodeAt_val nd d
    unfold LawfulStore.curW
    rw [cpu, nodeAt_of_ksb kb]
    refine memk _ al (fun e => ?_)
    have k := hom.2.2 _ hc
    omega
  have run : Runnable (L.mem s1 (stA (L.curW s1))) := by
    have ct := I.rec_.sq.curT
    have hta := I.rec_.sq.tcbs _ ct
    have al : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
    have f := hta.fits
    have ev : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
      rw [stA_eq]; exact Notif.tfield_val hta (by decide : (3328#u64 : U64).val < 4096)
    have k : wu.val < (L.curW s).val ∨ (L.curW s).val + 2 ^ 12 ≤ wu.val := hom.2.1 _ ct
    have ne : (stA (L.curW s)).val ≠ wu.val := fun e => by omega
    rw [curW, memk _ al ne]
    exact I.run
  refine ⟨?_, fun y hy => osk.capA hy⟩
  exact
    { rec_ := J2
      symL := Y2
      clr := ⟨I.clr.obj, fun c hc => by
        have := I.clr.nodes c hc
        unfold LawfulStore.nodeBase at this ⊢
        rw [kb]; exact this, by rw [kb]; exact I.clr.ks⟩
      place := SysPlace.keepO I.place osk kb
      run := run
      cap := by rw [osk.capA I.place.src]; exact I.cap
      noch := by
        have J := I.rec_
        have htr : TreeA st OS Z.G.chains Z.G.par s :=
          J.j.1.cdt.tree.grow J.j5.2.1 (fun y hy hn => J.j5.2.2 y hy hn)
        have hx : x ∈ OS := I.place.src
        have hxG : x ∈ Z.G.chains.flatten :=
          (htr.lk.members x).2 ⟨hx, by rw [I.cap]; exact fun e => by cases e⟩
        have x0 : x ≠ 0#u64 := I.place.os.nz x hx
        rw [utNoChild_congrA (s := s) (s' := s1) (x := x) (fun y hy h0 => ?_) x0]
        · exact I.noch
        · have hyO : y ∈ OS := by
            rcases hy with e | e
            · rw [e]; exact hx
            · rw [e]
              exact ((htr.lk.members _).1 (htr.lk.next_memA hxG (e ▸ h0))).1
          have k := osk y hyO
          exact ⟨k.1, k.2.1, k.2.2.2⟩
      vs := fun b hb => I.vs b (kb ▸ hb)
      heap := I.heap
      link := I.link
      orig := I.orig
      zero := I.zero }

end

end

end Fl4ProofsA64.P3
