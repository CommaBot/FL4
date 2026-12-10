/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2-j(b)): the second half of `RichG2.j` at `w1r`: the scheduler, IRQ, VSpace,
Stage-2 and VCPU relations (`rich_sch`, `rich_irq`, `rich_rest`, `rich_vs`, `rich_vsuA`, `rich_ext`; `RichG2.j` is assembled in `A64WitRichG2A`). The scheduler / IRQ parts are `w1`'s (`W1W`) re-based to the `w1r`
memory and heap (the new thread `tv` is the one new TCB); the VSpace parts are `w1v`'s (`P3/A64WitVsStA`,
`P3/A64WitVsExtA`) with the footprint away from the new words; the VCPU / Stage-2 / high-window records are `w1v`'s
`w1v_extA` with `vb` / `vr` added.
Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`, `s2IpaBits = 40`, `nc ≤ 128`. No new premise. New module.
-/
import Fl4ProofsA64.P3.A64WitRichJHA
import Fl4ProofsA64.P3.VsUniqAssignA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section jb
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw
local notation "σR" => richSA kb ib nc now mt sl

/-! ## Words and objects off the new ranges -/

/-- A word below the Stage-2 block, off the new slots, the root TCB's `vb` word and the two pool words, is `w1`'s. -/
theorem richMem_w1 (hnc : nc ≤ 128) {b : U64} (hb : b.val < S2n) (h1 : b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val)
    (h2 : b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) (h6 : b.val ≠ RTb + 3664)
    (h7 : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) (h8 : b.val ≠ PLn + 16) (h9 : b.val ≠ PLn + 24) :
    bL.mem SR b = bL.mem S1 b := by
  refine richMem_S1 (fun _ => ?_)
  rw [richFM_keep h1 h2 (by omega) (by omega) (by omega) h6]
  show w1vFM nc _ b = _
  rw [w1vFM_out h7, w1vM_keep h8 h9 (Or.inl hb)]

/-- A thread of `richH` is `tv` or a thread of `w1`'s heap. -/
theorem richTcbs_cases {t : U64} (h : t ∈ (richH kb ib nc).tcbs) :
    t = bwv TVn ∨ (t ≠ bwv TVn ∧ t ∈ (w1H kb ib nc).tcbs) := by
  change richH kb ib nc t = some .tcb at h
  unfold richH at h
  split_ifs at h with h1
  · exact Or.inl (UScalar.eq_of_val_eq (h1.trans vTV.symm))
  all_goals first | exact Or.inr ⟨fun e => h1 (by rw [e, vTV]), h⟩ | cases h

/-- An SC of `richH` is `w1`'s. -/
theorem richScs_cases {c : U64} (h : c ∈ (richH kb ib nc).scs) : c ∈ (w1H kb ib nc).scs := by
  obtain ⟨z, h⟩ := h
  unfold richH at h
  split_ifs at h with h1
  all_goals first | exact ⟨z, h⟩ | cases h

/-- A `w1` thread is a `w1r` thread. -/
theorem w1_tcb_rich (P : BootLay1 kb ib nc) {t : U64} (h : t ∈ (w1H kb ib nc).tcbs) : t ∈ (richH kb ib nc).tcbs :=
  richH_of_w1 P h

/-- A `w1` SC is a `w1r` SC. -/
theorem w1Scs_rich (P : BootLay1 kb ib nc) {c : U64} (h : c ∈ (w1H kb ib nc).scs) : c ∈ (richH kb ib nc).scs := by
  obtain ⟨z, h⟩ := h
  exact ⟨z, richH_of_w1 P h⟩

/-- A `w1` thread is `tv`-free and off the new heap names. -/
theorem w1T_loc (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs) :
    t.val + 4096 ≤ RRn ∨ t = bwv RTb := by
  have hkb := P.kbR
  have hib := P.ibR
  rcases w1T P ht with h | h
  · obtain ⟨c, hc, e⟩ := bootT_of hL h
    have := idleTA_val hL hc
    rw [e]; omega
  · exact Or.inr h

/-- A `w1` SC is an idle SC or the root SC. -/
theorem w1Sc_loc (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ (w1H kb ib nc).scs) :
    c.val + 4096 ≤ RRn ∨ c = bwv SCb := by
  have hkb := P.kbR
  have hib := P.ibR
  rcases w1Sc P hc with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨c', hc', e⟩ := bootC_of hL h
    have := idleSA_val hL hc'
    rw [e]; omega
  · exact Or.inr h

/-- The spec heap at a `w1` object away from the six special names is `w1`'s. -/
theorem richKA_w1 (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {q : U64} (hq : q.val < S2n) (h1 : q.val ≠ RTb) (h2 : q.val ≠ RRb) (h3 : q.val ≠ FRn)
    (h4 : q.val ≠ PLn) :
    richKA kb ib nc now mt sl (specPtr q) = w1KA kb ib nc now mt sl (specPtr q) := by
  have n : ∀ {n : Nat}, n < 2 ^ 64 → q.val ≠ n → specPtr q ≠ specPtr (bwv n) := fun hn hne e => hne (by
    have := congrArg UScalar.val (specPtr_inj e); rw [bwv_val hn] at this; exact this)
  rw [richK_old (n (by norm_num) (by omega)) (n (by norm_num) (by omega)) (n (by norm_num) (by omega))
    (n (by norm_num) h1) (n (by norm_num) h2) (n (by norm_num) h3)]
  exact w1vK_old hL hK P hq h4

/-- The spec heap at a renamed `w1` SC is `w1`'s. -/
theorem richK_scRen (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) (m : Fl4SpecA64.McState) {c : U64} (hq : c.val < S2n) (h1 : c.val ≠ RTb) (h2 : c.val ≠ RRb)
    (h3 : c.val ≠ FRn) (h4 : c.val ≠ PLn) :
    richKA kb ib nc now mt sl (scRenA m c) = w1KA kb ib nc now mt sl (scRenA m c) := by
  unfold scRenA
  split_ifs
  · have e : specPtr (bwv 18446603336221208576) = Fl4SpecA64.idleScPtr :=
      specPtr_eq_idleSc.mpr (bwv_val (by norm_num))
    rw [← e]
    exact richKA_w1 hL hK P (by rw [bwv_val (by norm_num)]; norm_num) (by rw [bwv_val (by norm_num)]; norm_num)
      (by rw [bwv_val (by norm_num)]; norm_num) (by rw [bwv_val (by norm_num)]; norm_num)
      (by rw [bwv_val (by norm_num)]; norm_num)
  · exact richKA_w1 hL hK P hq h1 h2 h3 h4

/-- A word of a `w1` TCB (other than the `vb` word of the root TCB) is `w1`'s. -/
theorem richT_mem (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs)
    {y : U64} {k : Nat} (hy : y.val = k) (hk : 224 ≤ k) (hk2 : k < 4096) (hk6 : t ≠ bwv RTb ∨ k ≠ 3664) :
    bL.mem SR (wa t y) = bL.mem S1 (wa t y) := by
  have hnc := P.w0.nc128
  have hkb := P.kbR
  rcases w1T_loc hL P ht with hl | rfl
  · have v : (wa t y).val = t.val + k := wal hy (by omega)
    exact richMem_lo hnc (b := wa t y) (by rw [v]; omega)
  · have v : (wa (bwv RTb) y).val = RTb + k := by rw [wal hy (by rw [vRT']; omega), vRT']
    have hk6' : k ≠ 3664 := by rcases hk6 with h | h; exact absurd rfl h; exact h
    exact richMem_w1 hnc (b := wa (bwv RTb) y) (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)
      (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)

/-- A word of a `w1` SC is `w1`'s. -/
theorem richSC_mem (hL : BootLayA ib nc) (P : BootLay1 kb ib nc) {c : U64} (hc : c ∈ (w1H kb ib nc).scs)
    {y : U64} {k : Nat} (hy : y.val = k) (hk2 : k < 4096) :
    bL.mem SR (wa c y) = bL.mem S1 (wa c y) := by
  have hnc := P.w0.nc128
  have hkb := P.kbR
  rcases w1Sc_loc hL P hc with hl | rfl
  · have v : (wa c y).val = c.val + k := wal hy (by omega)
    exact richMem_lo hnc (b := wa c y) (by rw [v]; omega)
  · have v : (wa (bwv SCb) y).val = SCb + k := by rw [wal hy (by rw [vSC]; omega), vSC]
    exact richMem_w1 hnc (b := wa (bwv SCb) y) (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)
      (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega) (by rw [v]; omega)

/-- A word of `tv`. -/
theorem tvWd (hnc : nc ≤ 128) {y : U64} {k : Nat} (hy : y.val = k) (hk : k < 4096) :
    bL.mem SR (wa (bwv TVn) y) = tvW k := by
  have h : (wa (bwv TVn) y).val = TVn + k := by rw [wal hy (by rw [vTV]; omega), vTV]
  refine richMem_val (fun _ => richFM_tv (o := k) hnc hk h) (fun hna => tvW_un ?_)
  have : ¬ (wa (bwv TVn) y).val % 8 = 0 := hna
  rw [h] at this; omega

/-! ## The IRQ and scheduler relations -/

theorem rich_irq (P : BootLay1 kb ib nc) (hK : BootKsA kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    IrqRelA (bL.mem SR) (bL.ksb SR) σR where
  st i hi := by
    have h := hW.j.1.irq.st i hi
    have hk := P.kbR
    have hw := irqWordA_val hK.fit hi
    have e : bL.mem SR (irqWordA kb i) = bL.mem S1 (irqWordA kb i) :=
      richMem_lo P.w0.nc128 (b := irqWordA kb i) (by rw [hw]; omega)
    exact h.trans (by rw [show bL.ksb SR = kb from rfl, e]; rfl)
  node i hi := hW.j.1.irq.node i hi
  nodeHi i hi := hW.j.1.irq.nodeHi i hi

theorem rich_sch (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    SchedRelA (L := bL) (richZA kb ib nc).T (richZA kb ib nc).C (richZA kb ib nc).Cs (richZA kb ib nc).curOf
      (richZA kb ib nc).curScOf SR σR (richMA ib nc) where
  core := hW.j.1.sch.core
  cpuCs := hW.j.1.sch.cpuCs
  curOfW c hc := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
      (K := layout.node.CUR_THREAD) (by simp [layout.node.CUR_THREAD])
    exact (hW.j.1.sch.curOfW c hc).trans (congrArg specPtr e.symm)
  curScOfW c hc := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
      (K := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])
    exact (hW.j.1.sch.curScOfW c hc).trans (by rw [e]; try rfl)
  cur := hW.j.1.sch.cur
  csc := hW.j.1.sch.csc
  idle := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) hL.nc0
      (K := layout.node.IDLE_THREAD) (by simp [layout.node.IDLE_THREAD])
    exact hW.j.1.sch.idle.trans (congrArg specPtr e.symm)
  idleOf c hc := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
      (K := layout.node.IDLE_THREAD) (by simp [layout.node.IDLE_THREAD])
    exact (hW.j.1.sch.idleOf c hc).trans (congrArg specPtr e.symm)
  idleScOf c hc := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hc
      (K := layout.node.IDLE_SC) (by simp [layout.node.IDLE_SC])
    exact (hW.j.1.sch.idleScOf c hc).trans (congrArg specPtr e.symm)
  act := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) hL.nc0
      (K := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    exact hW.j.1.sch.act.trans (congrArg actOfA e.symm)
  time := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) hL.nc0
      (K := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
    exact hW.j.1.sch.time.trans (congrArg (fun w : U64 => w.bv) e.symm)
  aff t ht := by
    have hnc := P.w0.nc128
    rcases richTcbs_cases (kb := kb) (ib := ib) (nc := nc) ht with rfl | ⟨hn, hw⟩
    · show (if specPtr (bwv TVn) = specPtr (bwv TVn) then some 0 else _) = some (bL.mem SR (affA (bwv TVn))).val
      have e : bL.mem SR (affA (bwv TVn)) = 0#u64 := by
        rw [show bL.mem SR (affA (bwv TVn)) = bL.mem SR (wa (bwv TVn) 3520#u64) from rfl,
          tvWd hnc (k := 3520) rfl (by norm_num)]
        unfold tvW; simp
      rw [if_pos rfl, e]; rfl
    · have e1 : (richMA ib nc).tcbAffinity (specPtr t) = (w1MA ib nc).tcbAffinity (specPtr t) :=
        if_neg (fun e => hn (specPtr_inj e))
      have e2 : bL.mem SR (affA t) = bL.mem S1 (affA t) :=
        richT_mem hL P hw (y := 3520#u64) (k := 3520) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      rw [e1, e2]
      exact hW.j.1.sch.aff t hw
  affT p c h := by
    change (if p = specPtr (bwv TVn) then some 0 else (w1MA ib nc).tcbAffinity p) = some c at h
    split_ifs at h with hp
    · exact ⟨bwv TVn, richH_tv, hp.symm⟩
    · obtain ⟨t, ht, e⟩ := hW.j.1.sch.affT p c h
      exact ⟨t, w1_tcb_rich P ht, e⟩
  tcb t ht := by
    have hnc := P.w0.nc128
    rcases richTcbs_cases (kb := kb) (ib := ib) (nc := nc) ht with rfl | ⟨hn, hw⟩
    · refine ⟨tcbVmA, richK_tv, ?_, ?_⟩
      · rw [rich_tv_state hnc, Fl4ProofsA64.P0.Consts.sched.TS_RUNNING_VM.val_eq]; rfl
      · have e : bL.mem SR (scA (bwv TVn)) = 0#u64 := by
          rw [show bL.mem SR (scA (bwv TVn)) = bL.mem SR (wa (bwv TVn) 3464#u64) from rfl,
            tvWd hnc (k := 3464) rfl (by norm_num)]
          unfold tvW; simp
        rw [e]; simp [tcbVmA, Fl4SpecA64.defaultTcb, optScA]
    · obtain ⟨x, hx, es, esc⟩ := hW.j.1.sch.tcb t hw
      have hx' : w1KA kb ib nc now mt sl (specPtr t) = some (.tcb x) := hx
      have e1 : bL.mem SR (stA t) = bL.mem S1 (stA t) := by
        rw [Fl4ProofsA64.P3.Vcpu.stA_eq_wa]
        exact richT_mem hL P hw (y := 3328#u64) (k := 3328) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      have e2 : bL.mem SR (scA t) = bL.mem S1 (scA t) :=
        richT_mem hL P hw (y := 3464#u64) (k := 3464) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      by_cases hrt : t = bwv RTb
      · subst hrt
        rw [w1KA_rt] at hx'
        cases hx'
        refine ⟨rootTcbBA, richK_rt, ?_, ?_⟩
        · rw [e1]; exact es
        · rw [e2]; exact esc
      · have hl := w1T_loc hL P hw
        have hkb := P.kbR
        have hv : t.val + 4096 ≤ RRn := by
          rcases hl with h | h
          · exact h
          · exact absurd h hrt
        refine ⟨x, (richKA_w1 hL hK P (by omega) (by omega) (by omega) (by omega) (by omega)).trans hx', ?_, ?_⟩
        · rw [e1]; exact es
        · rw [e2]; exact esc
  sc c hc := by
    have hc' := richScs_cases (kb := kb) (ib := ib) (nc := nc) hc
    obtain ⟨y, n, hy, ht⟩ := hW.j.1.sch.sc c hc'
    have hkb := P.kbR
    have hl := w1Sc_loc hL P hc'
    have hb : c.val < S2n ∧ c.val ≠ RTb ∧ c.val ≠ RRb ∧ c.val ≠ FRn ∧ c.val ≠ PLn := by
      rcases hl with h | rfl
      · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · rw [vSC]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    refine ⟨y, n, ?_, ?_⟩
    · exact (richK_scRen hL hK P (richMA ib nc) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2).trans hy
    · rw [richSC_mem hL P hc' (y := 24#u64) (k := 24) rfl (by norm_num)]
      exact ht
  scOff c hc := hW.j.1.sch.scOff c (richScs_cases (kb := kb) (ib := ib) (nc := nc) hc)

/-- A kernel-state word (`k < 4096`) is `w1`'s. -/
theorem richMem_ks (P : BootLay1 kb ib nc) {k : U64} (hk4 : k.val < 4096) :
    bL.mem SR (wa kb k) = bL.mem S1 (wa kb k) := by
  have hk := P.w0.kbw
  have hkb := P.kbR
  have hv : (wa kb k).val = kb.val + k.val := by
    rw [wa_valP]; omega
  exact richMem_lo P.w0.nc128 (by rw [hv]; omega)

theorem rich_rest (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
    (hW : W1W kb ib nc r now mt sl uw) :
    SchedRestA (L := bL) (richZA kb ib nc) SR σR (richMA ib nc) where
  rq p hp := hW.j.1.rest.rq p hp
  rqDom d p hd := hW.j.1.rest.rqDom d p hd
  rel := hW.j.1.rest.rel
  consumed := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) hL.nc0
      (K := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
    exact hW.j.1.rest.consumed.trans (congrArg UScalar.bv e.symm)
  repr := by
    have e := richMem_node (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (c := 0#u64) hL.nc0
      (K := layout.node.REPROGRAM) (by simp [layout.node.REPROGRAM])
    exact hW.j.1.rest.repr.trans (congrArg (fun w => decide (w ≠ 0#u64)) e.symm)
  curDom := ⟨hW.j.1.rest.curDom.1, (richMem_ks P (k := 8#u64) (by show (8:Nat) < 4096; norm_num)).trans hW.j.1.rest.curDom.2⟩
  domTime := by
    exact hW.j.1.rest.domTime.trans (congrArg UScalar.bv (richMem_ks P (k := 16#u64) (by show (16:Nat) < 4096; norm_num)).symm)
  prio t ht := by
    have hnc := P.w0.nc128
    rcases richTcbs_cases (kb := kb) (ib := ib) (nc := nc) ht with rfl | ⟨hn, hw⟩
    · refine ⟨tcbVmA, richK_tv, rfl, ?_, ?_⟩
      · rw [show domA (bwv TVn) = wa (bwv TVn) 3432#u64 from rfl, tvWd hnc (k := 3432) rfl (by norm_num)]
        unfold tvW; simp
      · rw [show prioA (bwv TVn) = wa (bwv TVn) 3448#u64 from rfl, tvWd hnc (k := 3448) rfl (by norm_num)]
        unfold tvW; simp [tcbVmA]
    · obtain ⟨x, hx, hd, hm, hp⟩ := hW.j.1.rest.prio t hw
      have hx' : w1KA kb ib nc now mt sl (specPtr t) = some (.tcb x) := hx
      have e1 : bL.mem SR (domA t) = bL.mem S1 (domA t) :=
        richT_mem hL P hw (y := 3432#u64) (k := 3432) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      have e2 : bL.mem SR (prioA t) = bL.mem S1 (prioA t) :=
        richT_mem hL P hw (y := 3448#u64) (k := 3448) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      by_cases hrt : t = bwv RTb
      · subst hrt
        rw [w1KA_rt] at hx'
        cases hx'
        exact ⟨rootTcbBA, richK_rt, hd, by rw [e1]; exact hm, by rw [e2]; exact hp⟩
      · have hl := w1T_loc hL P hw
        have hkb := P.kbR
        have hv : t.val + 4096 ≤ RRn := by
          rcases hl with h | h
          · exact h
          · exact absurd h hrt
        exact ⟨x, (richKA_w1 hL hK P (by omega) (by omega) (by omega) (by omega) (by omega)).trans hx', hd,
          by rw [e1]; exact hm, by rw [e2]; exact hp⟩
  scMem t ht hne := by
    have hnc := P.w0.nc128
    rcases richTcbs_cases (kb := kb) (ib := ib) (nc := nc) ht with rfl | ⟨hn, hw⟩
    · exfalso; apply hne
      rw [show scA (bwv TVn) = wa (bwv TVn) 3464#u64 from rfl, tvWd hnc (k := 3464) rfl (by norm_num)]
      unfold tvW; simp
    · have e2 : bL.mem SR (scA t) = bL.mem S1 (scA t) :=
        richT_mem hL P hw (y := 3464#u64) (k := 3464) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      rw [e2] at hne ⊢
      exact w1Scs_rich P (hW.j.1.rest.scMem t hw hne)
  refillMax c hc := by
    have hc' := richScs_cases (kb := kb) (ib := ib) (nc := nc) hc
    obtain ⟨y, n, hy, hr⟩ := hW.j.1.rest.refillMax c hc'
    have hkb := P.kbR
    have hl := w1Sc_loc hL P hc'
    have hb : c.val < S2n ∧ c.val ≠ RTb ∧ c.val ≠ RRb ∧ c.val ≠ FRn ∧ c.val ≠ PLn := by
      rcases hl with h | rfl
      · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · rw [vSC]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    refine ⟨y, n, (richK_scRen hL hK P (richMA ib nc) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2).trans hy, ?_⟩
    rw [richSC_mem hL P hc' (y := 72#u64) (k := 72) rfl (by norm_num)]
    exact hr

/-! ## The VSpace relations -/

/-- A word off the new ranges is `w1v`'s. -/
theorem richMem_v {b : U64} (h1 : b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val)
    (h2 : b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) (h3 : b.val < TVn ∨ TVn + 4096 ≤ b.val)
    (h4 : b.val < VRn ∨ VRn + 4096 ≤ b.val) (h5 : b.val < VBn ∨ VBn + 4096 ≤ b.val) (h6 : b.val ≠ RTb + 3664) :
    bL.mem SR b = bL.mem SV b := richMem_keepEq (fun _ => richFM_keep h1 h2 h3 h4 h5 h6)

/-- A spec object off the six replaced / new addresses is `w1v`'s. -/
theorem richK_oldq {q : U64} (h1 : q.val ≠ TVn) (h2 : q.val ≠ VRn) (h3 : q.val ≠ VBn) (h4 : q.val ≠ RTb)
    (h5 : q.val ≠ RRb) (h6 : q.val ≠ FRn) :
    richKA kb ib nc now mt sl (specPtr q) = w1vKA kb ib nc now mt sl (specPtr q) :=
  richK_old (fun e => h1 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vTV] at this))
    (fun e => h2 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vVR] at this))
    (fun e => h3 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vVB] at this))
    (fun e => h4 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vRT'] at this))
    (fun e => h5 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vRR] at this))
    (fun e => h6 (by have := congrArg UScalar.val (specPtr_inj e); rwa [vFR] at this))

theorem rich_vs (P : BootLay1 kb ib nc) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    VsRelA w1Pp w1Tb w1Lv w1vX w1vY (bL.mem SR) kb (richSA kb ib nc now mt sl) ∧
      ExtVsRelA w1Pp w1Tb w1vX w1vY w1vT2 w1vSh2 (bL.mem SR) (richSA kb ib nc now mt sl) := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  refine ⟨((w1v_vsRelA_st (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).of_mem
    (mem' := bL.mem SR) fun b hb => ?_).of_spec rfl fun p hp => ?_,
    ((w1v_extVsRelA_st (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hI).of_mem
    (mem' := bL.mem SR) fun b hb => ?_).of_spec rfl fun q hq => ?_⟩
  · cases hb with
    | asid hi hh =>
      have v := atAF_valA (kb := kb) hk hh
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | pool p lo hp hl =>
      have e : p.val = PLn := hp
      have v : (peAF p lo).val = p.val + 8 * lo.val := peAF_valA (by omega) hl
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | pt p i hp hi =>
      have e := w1Tb_val hp
      have v : (peAF p i).val = p.val + 8 * i.val := peAF_valA (by omega) hi
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | high y i hy hi =>
      obtain rfl : y = bwv HWn := hy
      have v : (peAF (wa (bwv HWn) 4096#u64) i).val = H1n + 8 * i.val := by
        rw [waHW, peAF_valA (by rw [vH1]; norm_num) hi, vH1]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have e : q.val = PLn := hq
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have e := w1Tb_val hq
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain rfl : q = bwv HWn := hq
      have e := vHW
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have z : (511#u64 : U64).val = 511 := rfl
    cases hb with
    | s2lo r i hr hi =>
      obtain rfl : r = bwv S2n := hr
      have v : (peAF (bwv S2n) i).val = S2n + 8 * i.val := by
        rw [peAF_valA (by rw [vS2]; norm_num) hi, vS2]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | s2hi r i hr hi =>
      obtain rfl : r = bwv S2n := hr
      have e : (wa (bwv S2n) 4096#u64).val = S2n + 4096 := by rw [waWin_valA (by rw [vS2]; norm_num), vS2]
      have v : (peAF (wa (bwv S2n) 4096#u64) i).val = S2n + 4096 + 8 * i.val := by
        rw [peAF_valA (by omega) hi, e]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | s2pt t i ht hi =>
      obtain rfl : t = bwv T2n := ht
      have v : (peAF (bwv T2n) i).val = T2n + 8 * i.val := by
        rw [peAF_valA (by rw [vT2]; norm_num) hi, vT2]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | wl0 y hy =>
      obtain rfl : y = bwv HWn := hy
      have v : (peAF (bwv HWn) 511#u64).val = HWn + 8 * (511#u64 : U64).val := by
        rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    | wlo y i hy hi =>
      obtain rfl : y = bwv HWn := hy
      have v : (peAF (bwv HWn) i).val = HWn + 8 * i.val := by
        rw [peAF_valA (by rw [vHW]; norm_num) (by omega), vHW]
      exact richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases hq with hp | hx | ht
    · have e : q.val = PLn := hp
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain rfl : q = bwv S2n := hx
      have e := vS2
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain rfl : q = bwv T2n := ht
      have e := vT2
      exact richK_oldq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## The extension records -/

/-- A spec object of `w1r` is one of the six new / replaced objects, or `w1v`'s. -/
theorem richK_casesS {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : richKA kb ib nc now mt sl p = some ko) :
    (p = specPtr (bwv TVn) ∧ ko = .tcb tcbVmA) ∨ (p = specPtr (bwv VRn) ∧ ko = .archObj (.vcpu vcpuRA)) ∨
    (p = specPtr (bwv VBn) ∧ ko = .archObj (.vcpu vcpuBA)) ∨ ko = .tcb rootTcbBA ∨
    ko = .cnode 13 (richCsA nc) ∨ ko = .archObj (.dataPage false .armLargePage) ∨
    w1vKA kb ib nc now mt sl p = some ko := by
  unfold richKA at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj h).symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj h).symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj h).symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj h).symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem optRef_bwv {n : Nat} (hn : n < 2 ^ 64) (h0 : n ≠ 0) : optRefA (bwv n) = some (specPtr (bwv n)) := by
  unfold optRefA
  rw [if_neg]
  intro e
  have := congrArg UScalar.val e
  rw [bwv_val hn] at this
  exact h0 this

theorem optRef_zero : optRefA 0#u64 = none := by
  unfold optRefA; rw [if_pos rfl]

theorem rich_ext (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    VcpuCoreA (L := bL) (richZA kb ib nc) SR σR ∧ Stage2CoreA (L := bL) (richZA kb ib nc) SR σR ∧
      HighVSpaceCoreA (L := bL) (richZA kb ib nc) SR σR := by
  have hnc := P.w0.nc128
  have hkb := P.kbR
  obtain ⟨V1, -, -⟩ := w1_extA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  obtain ⟨Vv, Sv, Hv⟩ := w1v_extA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  have hos : ∀ y, IsSlotA (richThA kb ib nc) y → y ∈ richOS kb ib nc := fun y hy =>
    richIsSlot hL hK P hy
  have w1os : ∀ y, y ∈ w1OS kb ib nc → IsSlotA (w1ThA kb ib nc) y := fun y hy => by
    rw [← w1OS_eqA hL hK P] at hy; exact hy
  refine ⟨⟨fun v hv => ?_, fun p x h => ?_, fun t ht => ?_, fun y hy p e => ?_⟩,
    ⟨fun q hq => ?_, fun p es h => ?_, fun y hy p l mp asid va e => ?_⟩,
    ⟨fun q hq => ?_, fun p l1 h => ?_, fun y hy p mp asid e => ?_⟩⟩
  · -- the VCPU objects
    rcases hv with rfl | rfl
    · refine ⟨vcpuBA, richK_vb, ?_, ?_⟩
      · have m : bL.mem SR (bwv VBn) = bwv RTb := by
          rw [richMem (by show (bwv VBn).val % 8 = 0; rw [vVB]), richFM_vb (o := 0) hnc (by norm_num) (by rw [vVB])]
          simp [vbW]
        rw [m, optRef_bwv (by norm_num) (by norm_num)]; rfl
      · have h : (wa (bwv VBn) 24#u64).val = VBn + 24 := by rw [wal (k := 24) rfl (by rw [vVB]; norm_num), vVB]
        have m : bL.mem SR (wa (bwv VBn) 24#u64) = 0#u64 := by
          rw [richMem (by show (wa (bwv VBn) 24#u64).val % 8 = 0; rw [h]), richFM_vb (o := 24) hnc (by norm_num) h]
          simp [vbW]
        rw [m, optRef_zero]; rfl
    · refine ⟨vcpuRA, richK_vr, ?_, ?_⟩
      · have m : bL.mem SR (bwv VRn) = 0#u64 := by
          rw [richMem (by show (bwv VRn).val % 8 = 0; rw [vVR]), richFM_vr (o := 0) hnc (by norm_num) (by rw [vVR])]
          simp [vrW]
        rw [m, optRef_zero]; rfl
      · have h : (wa (bwv VRn) 24#u64).val = VRn + 24 := by rw [wal (k := 24) rfl (by rw [vVR]; norm_num), vVR]
        have m : bL.mem SR (wa (bwv VRn) 24#u64) = bwv TVn := by
          rw [richMem (by show (wa (bwv VRn) 24#u64).val % 8 = 0; rw [h]), richFM_vr (o := 24) hnc (by norm_num) h]
          simp [vrW]
        rw [m, optRef_bwv (by norm_num) (by norm_num)]; rfl
  · change richKA kb ib nc now mt sl p = _ at h
    rcases richK_casesS h with ⟨-, c⟩ | ⟨e, -⟩ | ⟨e, -⟩ | c | c | c | c
    · cases c
    · exact ⟨bwv VRn, by simp [richZA, richV], e.symm⟩
    · exact ⟨bwv VBn, by simp [richZA, richV], e.symm⟩
    · cases c
    · cases c
    · cases c
    · obtain ⟨v, hv, -⟩ := Vv.back p x c
      exact absurd hv (Set.notMem_empty _)
  · rcases richTcbs_cases (kb := kb) (ib := ib) (nc := nc) ht with rfl | ⟨hn, hw⟩
    · refine ⟨tcbVmA, richK_tv, ?_, ?_⟩
      · have m : bL.mem SR (wa (bwv TVn) 3664#u64) = 0#u64 := by
          rw [tvWd hnc (k := 3664) rfl (by norm_num)]
          unfold tvW; simp
        rw [m, optRef_zero]; rfl
      · have m : bL.mem SR (runVcpuA (bwv TVn)) = bwv VRn := by
          rw [show runVcpuA (bwv TVn) = wa (bwv TVn) 3672#u64 from rfl, tvWd hnc (k := 3672) rfl (by norm_num)]
          unfold tvW; simp
        rw [m, optRef_bwv (by norm_num) (by norm_num)]; rfl
    · obtain ⟨x, hx, h1, h2⟩ := V1.tcb t hw
      have hx' : w1KA kb ib nc now mt sl (specPtr t) = some (.tcb x) := hx
      have e2 : bL.mem SR (runVcpuA t) = bL.mem S1 (runVcpuA t) :=
        richT_mem hL P hw (y := 3672#u64) (k := 3672) rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
      by_cases hrt : t = bwv RTb
      · subst hrt
        rw [w1KA_rt] at hx'
        cases hx'
        refine ⟨rootTcbBA, richK_rt, ?_, ?_⟩
        · have h : (wa (bwv RTb) 3664#u64).val = RTb + 3664 := by
            rw [wal (k := 3664) rfl (by rw [vRT']; norm_num), vRT']
          rw [richMem (by show (wa (bwv RTb) 3664#u64).val % 8 = 0; rw [h]), richFM_rt hnc h, optRef_bwv (by norm_num) (by norm_num)]; rfl
        · rw [e2]; exact h2
      · have e1 : bL.mem SR (wa t 3664#u64) = bL.mem S1 (wa t 3664#u64) :=
          richT_mem hL P hw (y := 3664#u64) (k := 3664) rfl (by norm_num) (by norm_num) (Or.inl hrt)
        have hl := w1T_loc hL P hw
        have hv : t.val + 4096 ≤ RRn := by
          rcases hl with h | h
          · exact h
          · exact absurd h hrt
        refine ⟨x, (richKA_w1 hL hK P (by omega) (by omega) (by omega) (by omega) (by omega)).trans hx', ?_, ?_⟩
        · rw [e1]; exact h1
        · rw [e2]; exact h2
  · -- VCPU caps
    change capA bst SR y = _ at e
    rcases rcap_cases P (hos y hy) with ⟨hw, c⟩ | ⟨k, hk, c⟩ | ⟨k, hk, c⟩ | c | c | c
    · exact absurd (V1.cap y (w1os y hw) p (c.symm.trans e)) (Set.notMem_empty _)
    · rw [c] at e; interval_cases k <;> simp [newC] at e
    · rw [c] at e
      interval_cases k <;> simp [vcC] at e <;> subst e <;> simp [richZA, richV]
    · rw [c] at e; simp [devC] at e
    · rw [c] at e; cases e
    · rw [c] at e; simp [tvC] at e
  · obtain rfl : q = bwv S2n := hq
    have e := vS2
    exact ⟨_, (richK_oldq (q := bwv S2n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans w1vK_s2⟩
  · change richKA kb ib nc now mt sl p = _ at h
    rcases richK_casesS h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | c | c | c | c
    · cases c
    · cases c
    · cases c
    · cases c
    · cases c
    · cases c
    · exact Sv.back p es c
  · change capA bst SR y = _ at e
    rcases rcap_cases P (hos y hy) with ⟨hw, c⟩ | ⟨k, hk, c⟩ | ⟨k, hk, c⟩ | c | c | c
    · exact absurd (c.symm.trans e) ((w1_noExtA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hw).1
        p l mp asid va)
    · rw [c] at e
      interval_cases k <;> cases e
      rfl
    · rw [c] at e; interval_cases k <;> simp [vcC] at e
    · rw [c] at e; simp [devC] at e
    · rw [c] at e; cases e
    · rw [c] at e; simp [tvC] at e
  · obtain rfl : q = bwv HWn := hq
    have e := vHW
    exact ⟨_, (richK_oldq (q := bwv HWn) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans w1vK_hw⟩
  · change richKA kb ib nc now mt sl p = _ at h
    rcases richK_casesS h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | c | c | c | c
    · cases c
    · cases c
    · cases c
    · cases c
    · cases c
    · cases c
    · exact Hv.back p l1 c
  · change capA bst SR y = _ at e
    rcases rcap_cases P (hos y hy) with ⟨hw, c⟩ | ⟨k, hk, c⟩ | ⟨k, hk, c⟩ | c | c | c
    · exact absurd (c.symm.trans e) ((w1_noExtA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hw).2
        p mp asid)
    · rw [c] at e
      interval_cases k <;> cases e
      rfl
    · rw [c] at e; interval_cases k <;> simp [vcC] at e
    · rw [c] at e; simp [devC] at e
    · rw [c] at e; cases e
    · rw [c] at e; simp [tvC] at e

/-! ## `VsUniqA` at `w1r` -/

/-- Every slot of `richOS`: a `w1` cap, a new `w1v` cap `newC k` (with its slot), a VCPU cap, the device cap, `Null` or `tvC`. -/
theorem rcap_slot (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst S1 x) ∨
      (∃ k, k < 5 ∧ x.val = newLo nc + 32 * k ∧ capA bst SR x = newC k) ∨
      (∃ k, k < 2 ∧ capA bst SR x = vcC k) ∨ capA bst SR x = devC ∨ capA bst SR x = .Null ∨
      capA bst SR x = tvC := by
  rcases capR_split P hx with ⟨hw, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split P hw with e' | ⟨k, hk, hx2, e', -⟩
    · exact Or.inl ⟨hw, e.trans e'⟩
    · exact Or.inr (Or.inl ⟨k, hk, hx2, e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- A `w1` slot holding a page-table cap holds one of `capOf`'s. -/
theorem w1cap_pt (P : BootLay1 kb ib nc) {y ptr asid va : U64} {mp : Bool} (hy : y ∈ w1OS kb ib nc)
    (hc : capA bst S1 y = .PageTable ptr mp asid va) : ∃ j, capOf nc j = .PageTable ptr mp asid va := by
  rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at hc
  · cases hc
  · exact ⟨j, hc⟩
  · exact ⟨2, hc⟩
  · exact ⟨3, hc⟩
  · cases hc
  · cases hc

theorem w1cap_noRootUnm (P : BootLay1 kb ib nc) {y q : U64} (hy : y ∈ w1OS kb ib nc)
    (h : RootUnmA q (capA bst S1 y)) : False := by
  rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    e | ⟨j, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨_, -, -, -, e⟩ <;> rw [e] at h
  all_goals first
    | exact capOf_noRootUnmA _ _ h
    | (rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h)

/-- A page-table cap of `w1r`: a `w1` one, `newC 2` (`T2`, mapped) or `newC 3` (`UP`, unmapped). -/
theorem rcap_pt (P : BootLay1 kb ib nc) {x ptr asid va : U64} {mp : Bool} (hx : x ∈ richOS kb ib nc)
    (h : capA bst SR x = .PageTable ptr mp asid va) :
    (∃ j, capOf nc j = .PageTable ptr mp asid va) ∨
      (x.val = newLo nc + 32 * 2 ∧ ptr = bwv T2n ∧ mp = true ∧ asid = 2#u64 ∧ va = 0#u64) ∨
      (x.val = newLo nc + 32 * 3 ∧ ptr = bwv UPn ∧ mp = false ∧ asid = 0#u64 ∧ va = 0#u64) := by
  rcases rcap_slot (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with
    ⟨hw, e⟩ | ⟨k, hk, hx2, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rw [e] at h; exact Or.inl (w1cap_pt P hw h)
  · rw [e] at h
    interval_cases k
    · simp [newC] at h
    · simp [newC] at h
    · simp [newC] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      exact Or.inr (Or.inl ⟨hx2, rfl, rfl, rfl, rfl⟩)
    · simp [newC] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h1 h2 h3 h4
      exact Or.inr (Or.inr ⟨hx2, rfl, rfl, rfl, rfl⟩)
    · simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h; simp [devC] at h
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

theorem rvu_z0 : ¬ ((0#u64 : U64) &&& 3#u64) = 3#u64 := by
  intro e; have := congrArg UScalar.val e; simp at this

theorem rvu_w0 (sh n : Nat) : walkIdx 0#u64 sh n = 0#u64 := by
  unfold walkIdx; apply UScalar.eq_of_val_eq; simp [UScalar.val]

/-! ### Words of `w1r`'s memory -/

/-- A word off the new block is `w1vM`'s. -/
theorem rMem_w {b : U64} (hal : Aligned b) (h : b.val < newLo nc ∨ newLo nc + 160 ≤ b.val) :
    bL.mem SV b = w1vM (w1M kb ib nc r now mt sl uw) b := w1vS_mem hal h

theorem rMem_asid (P : BootLay1 kb ib nc) {hi : U64} (hh : hi.val < 128) :
    bL.mem SR (atAF kb hi) = if hi.val = 0 then bwv PLb else 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have v := atAF_valA (kb := kb) hk hh
  rw [richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [rMem_w (b := atAF kb hi) (by show (atAF kb hi).val % 8 = 0; rw [v]; have := P.w0.kb64; omega) (by omega)]
  exact w1v_asidW (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hh

theorem rMem_pool (P : BootLay1 kb ib nc) {lo : U64} (hl : lo.val < 512) :
    bL.mem SR (peAF (bwv PLb) lo) = if lo.val = 2 then bwv (S2n + 1) else if lo.val = 3 then bwv (HWn + 2)
      else if lo.val = 1 then bwv VSb else 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have v : (peAF (bwv PLb) lo).val = PLn + 8 * lo.val := by
    rw [peAF_valA (by rw [vPL]; norm_num) hl, vPL]
  rw [richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [rMem_w (b := peAF (bwv PLb) lo) (by show (peAF (bwv PLb) lo).val % 8 = 0; rw [v]; omega) (by omega)]
  exact w1v_poolW (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hl

theorem rMem_tb (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ w1Tb) {i : U64} (hi : i.val < 512) :
    bL.mem SR (peAF p i) = ptWA p.val (8 * i.val) := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have e := w1Tb_val hp
  have v : (peAF p i).val = p.val + 8 * i.val := peAF_valA (by omega) hi
  rw [richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [rMem_w (b := peAF p i) (by show (peAF p i).val % 8 = 0; rw [v]; omega) (by omega)]
  exact w1v_tbW (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hp hi

theorem rMem_zero (P : BootLay1 kb ib nc) {t : Nat} (ht : t = H1n ∨ t = T2n ∨ t = UPn) {i : U64}
    (hi : i.val < 512) : bL.mem SR (peAF (bwv t) i) = 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have v : (peAF (bwv t) i).val = t + 8 * i.val := by
    have e : (bwv t).val = t := bwv_val (by rcases ht with rfl | rfl | rfl <;> norm_num)
    rw [peAF_valA (by rw [e]; rcases ht with rfl | rfl | rfl <;> norm_num) hi, e]
  rw [richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [rMem_w (b := peAF (bwv t) i) (by show (peAF (bwv t) i).val % 8 = 0; rw [v]; rcases ht with rfl | rfl | rfl <;> omega) (by rcases ht with rfl | rfl | rfl <;> omega)]
  exact w1v_zeroPg ht hi

theorem rMem_s2 (P : BootLay1 kb ib nc) {i : U64} (hi : i.val < 1024) :
    bL.mem SR (peAF (bwv S2n) i) = if i.val = 0 then bwv (tabE T2n) else 0#u64 := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  have v : (peAF (bwv S2n) i).val = S2n + 8 * i.val := by
    rw [peAF_val1kE (by rw [vS2]; norm_num) hi, vS2]
  rw [richMem_v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rw [rMem_w (b := peAF (bwv S2n) i) (by show (peAF (bwv S2n) i).val % 8 = 0; rw [v]; omega) (by omega)]
  by_cases h0 : i.val = 0
  · rw [if_pos h0]; exact w1vM_s2e (by omega)
  · rw [if_neg h0]; exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

/-! ### The Stage-1 side -/

/-- The active ASIDs of `w1r`: 1 (the VSpace root), 2 (the Stage-2 root), 3 (the window). -/
theorem rich_activeA (P : BootLay1 kb ib nc) {asid raw : U64}
    (h : ActiveAsidRootA (bL.mem SR) kb w1Pp asid raw) :
    (asid = 1#u64 ∧ raw = bwv VSb) ∨ (asid = 2#u64 ∧ raw = bwv (S2n + 1)) ∨
      (asid = 3#u64 ∧ raw = bwv (HWn + 2)) := by
  obtain ⟨hi, lo, hhi, hlo, he, pool, hp, hpne, htab, hw, hrne⟩ := h
  rw [rMem_asid P hhi] at htab
  by_cases h0 : hi.val = 0
  · rw [if_pos h0] at htab
    subst htab
    rw [rMem_pool P hlo] at hw
    by_cases h2 : lo.val = 2
    · rw [if_pos h2] at hw
      exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by rw [he, h0, h2]; rfl), hw.symm⟩)
    by_cases h3 : lo.val = 3
    · rw [if_neg h2, if_pos h3] at hw
      exact Or.inr (Or.inr ⟨UScalar.eq_of_val_eq (by rw [he, h0, h3]; rfl), hw.symm⟩)
    by_cases h1 : lo.val = 1
    · rw [if_neg h2, if_neg h3, if_pos h1] at hw
      exact Or.inl ⟨UScalar.eq_of_val_eq (by rw [he, h0, h1]; rfl), hw.symm⟩
    · rw [if_neg h2, if_neg h3, if_neg h1] at hw; exact absurd hw.symm hrne
  · rw [if_neg h0] at htab; exact absurd htab.symm hpne

theorem rich_activeI (P : BootLay1 kb ib nc) : ActiveAsidRootA (bL.mem SR) kb w1Pp 1#u64 (bwv VSb) := by
  refine ⟨0#u64, 1#u64, by decide, by decide, by rfl, bwv PLb, vPL, bwv_PL_ne0, ?_, ?_, ?_⟩
  · rw [rMem_asid P (hi := 0#u64) (by decide), if_pos (show (0#u64 : U64).val = 0 from rfl)]
  · rw [rMem_pool P (lo := 1#u64) (by decide), if_neg (show ¬ (1#u64 : U64).val = 2 by decide),
      if_neg (show ¬ (1#u64 : U64).val = 3 by decide), if_pos (show (1#u64 : U64).val = 1 from rfl)]
  · exact fun e => by have := congrArg UScalar.val e; rw [vVS] at this; simp at this

theorem rich_descA (P : BootLay1 kb ib nc) {t i : U64} (ht : t = bwv VSb ∨ t = bwv L1b ∨ t = bwv L2b)
    (hi : i.val < 512) (h3 : (bL.mem SR (peAF t i) &&& 3#u64) = 3#u64) :
    (t = bwv VSb ∧ i = 0#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L1b) ∨
    (t = bwv L1b ∧ i = 0#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L2b) ∨
    (t = bwv L2b ∧ i = 2#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L3b) := by
  have vL1 : (bwv L1b).val = L1b := wv (by norm_num)
  have vL2 : (bwv L2b).val = L2b := wv (by norm_num)
  rcases ht with rfl | rfl | rfl
  · rw [rMem_tb P (Or.inl vVS) hi, vVS, ptWA_VS] at h3 ⊢
    by_cases h : 8 * i.val = 0
    · rw [if_pos h]
      exact Or.inl ⟨rfl, UScalar.eq_of_val_eq (show i.val = 0 by omega), (tabE_okA (Or.inl rfl)).2.2.2⟩
    · rw [if_neg h] at h3; exact absurd h3 rvu_z0
  · rw [rMem_tb P (Or.inr (Or.inl vL1)) hi, vL1, ptWA_L1] at h3 ⊢
    by_cases h : 8 * i.val = 0
    · rw [if_pos h]
      exact Or.inr (Or.inl ⟨rfl, UScalar.eq_of_val_eq (show i.val = 0 by omega),
        (tabE_okA (Or.inr (Or.inl rfl))).2.2.2⟩)
    · rw [if_neg h] at h3; exact absurd h3 rvu_z0
  · rw [rMem_tb P (Or.inr (Or.inr (Or.inl vL2))) hi, vL2, ptWA_L2] at h3 ⊢
    by_cases h : 8 * i.val = 16
    · rw [if_pos h]
      exact Or.inr (Or.inr ⟨rfl, UScalar.eq_of_val_eq (show i.val = 2 by omega),
        (tabE_okA (Or.inr (Or.inr rfl))).2.2.2⟩)
    · rw [if_neg h] at h3; exact absurd h3 rvu_z0

/-- The Stage-1 / window walk of `w1r`: four tables of the root task's VSpace and the (all-zero) window page. -/
theorem rich_vsPathA (P : BootLay1 kb ib nc) {tag : U64} {sh : Nat} {t : U64}
    (h : VsPathA w1Pp w1Tb w1vY (bL.mem SR) kb tag sh t) :
    (sh = 39 ∧ t = bwv VSb) ∨ (sh = 30 ∧ t = bwv L1b) ∨ (sh = 21 ∧ t = bwv L2b) ∨ (sh = 12 ∧ t = bwv L3b) ∨
      (sh = 30 ∧ t = bwv H1n) := by
  induction h with
  | native hact h0 _ =>
    rcases rich_activeA P hact with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl ⟨rfl, e⟩
    · rw [e, tag_s2] at h0; exact absurd h0 (by decide)
    · rw [e, tag_hw] at h0; exact absurd h0 (by decide)
  | high hact h2 hy =>
    rcases rich_activeA P hact with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at h2; simp [tagA, vVS] at h2
    · rw [e, tag_s2] at h2; exact absurd h2 (by decide)
    · rw [e, untag_hw, waHW]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | child _ _ h12 hi h3 ih =>
    rcases ih with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩
    · rcases rich_descA P (Or.inl ht) hi h3 with ⟨-, -, e⟩ | ⟨e', -⟩ | ⟨e', -⟩
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
    · rcases rich_descA P (Or.inr (Or.inl ht)) hi h3 with ⟨e', -⟩ | ⟨-, -, e⟩ | ⟨e', -⟩
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, e⟩))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
    · rcases rich_descA P (Or.inr (Or.inr ht)) hi h3 with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, -, e⟩
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (ht.symm.trans e') (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e⟩)))
    · omega
    · rw [ht, rMem_zero P (t := H1n) (Or.inl rfl) hi] at h3
      exact absurd h3 rvu_z0

/-- A reachable valid table descriptor of `w1r` above level 3 is one of three. -/
theorem rich_pathDescA (P : BootLay1 kb ib nc) {tag : U64} {sh : Nat} {t i : U64}
    (h : VsPathA w1Pp w1Tb w1vY (bL.mem SR) kb tag sh t) (h12 : 12 < sh) (hi : i.val < 512)
    (h3 : (bL.mem SR (peAF t i) &&& 3#u64) = 3#u64) :
    (t = bwv VSb ∧ i = 0#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L1b) ∨
    (t = bwv L1b ∧ i = 0#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L2b) ∨
    (t = bwv L2b ∧ i = 2#u64 ∧ dTabA (bL.mem SR (peAF t i)) = bwv L3b) := by
  refine rich_descA P ?_ hi h3
  rcases rich_vsPathA P h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · omega
  · exfalso
    rw [e, rMem_zero P (t := H1n) (Or.inl rfl) hi] at h3
    exact rvu_z0 h3

/-- The three descriptors are on the walks of the three caps' addresses. -/
theorem rich_walkA (P : BootLay1 kb ib nc) :
    WalkSlotA (S1TabA w1Tb w1vY) (bL.mem SR) 0#u64 (bwv VSb) 39 512 (peAF (bwv VSb) 0#u64) ∧
    WalkSlotA (S1TabA w1Tb w1vY) (bL.mem SR) 0#u64 (bwv VSb) 39 512 (peAF (bwv L1b) 0#u64) ∧
    WalkSlotA (S1TabA w1Tb w1vY) (bL.mem SR) (bwv 4194304) (bwv VSb) 39 512 (peAF (bwv L2b) 2#u64) := by
  have vL1 : (bwv L1b).val = L1b := wv (by norm_num)
  have vL2 : (bwv L2b).val = L2b := wv (by norm_num)
  have a39 : walkIdx (bwv 4194304) 39 512 = 0#u64 := by unfold walkIdx; rfl
  have a30 : walkIdx (bwv 4194304) 30 512 = 0#u64 := by unfold walkIdx; rfl
  have a21 : walkIdx (bwv 4194304) 21 512 = 2#u64 := by unfold walkIdx; rfl
  have mVS : bL.mem SR (peAF (bwv VSb) 0#u64) = bwv (tabE L1b) := by
    rw [rMem_tb P (Or.inl vVS) (by decide), vVS, ptWA_VS]; rfl
  have mL1 : bL.mem SR (peAF (bwv L1b) 0#u64) = bwv (tabE L2b) := by
    rw [rMem_tb P (Or.inr (Or.inl vL1)) (by decide), vL1, ptWA_L1]; rfl
  have tL1 : S1TabA w1Tb w1vY (bwv L1b) := Or.inl (Or.inr (Or.inl vL1))
  have tL2 : S1TabA w1Tb w1vY (bwv L2b) := Or.inl (Or.inr (Or.inr (Or.inl vL2)))
  have dVS : dTabA (bL.mem SR (peAF (bwv VSb) 0#u64)) = bwv L1b := by
    rw [mVS]; exact (tabE_okA (Or.inl rfl)).2.2.2
  have dL1 : dTabA (bL.mem SR (peAF (bwv L1b) 0#u64)) = bwv L2b := by
    rw [mL1]; exact (tabE_okA (Or.inr (Or.inl rfl))).2.2.2
  have vVS3 : (bL.mem SR (peAF (bwv VSb) 0#u64) &&& 3#u64) = 3#u64 := by
    rw [mVS]; exact w1_tabE_and3A (Or.inl rfl)
  have vL13 : (bL.mem SR (peAF (bwv L1b) 0#u64) &&& 3#u64) = 3#u64 := by
    rw [mL1]; exact w1_tabE_and3A (Or.inr (Or.inl rfl))
  have down : ∀ (va t c : U64) (sh : Nat) (w : U64), walkIdx va sh 512 = 0#u64 →
      (bL.mem SR (peAF t 0#u64) &&& 3#u64) = 3#u64 → 12 < sh → dTabA (bL.mem SR (peAF t 0#u64)) = c →
      S1TabA w1Tb w1vY c → WalkSlotA (S1TabA w1Tb w1vY) (bL.mem SR) va c (sh - 9) 512 w →
      WalkSlotA (S1TabA w1Tb w1vY) (bL.mem SR) va t sh 512 w := by
    intro va t c sh w hx hv h12 hd hc hw
    refine .down t sh 512 w ?_ h12 ?_ ?_ <;> rw [hx]
    · exact hv
    · rw [hd]; exact hc
    · rw [hd]; exact hw
  refine ⟨?_, ?_, ?_⟩
  · have := WalkSlotA.here (P := S1TabA w1Tb w1vY) (mem := bL.mem SR) (va := 0#u64) (bwv VSb) 39 512
    rwa [rvu_w0] at this
  · refine down _ _ _ 39 _ (rvu_w0 _ _) vVS3 (by omega) dVS tL1 ?_
    have := WalkSlotA.here (P := S1TabA w1Tb w1vY) (mem := bL.mem SR) (va := 0#u64) (bwv L1b) 30 512
    rwa [rvu_w0] at this
  · refine down _ _ _ 39 _ a39 vVS3 (by omega) dVS tL1 (down _ _ _ 30 _ a30 vL13 (by omega) dL1 tL2 ?_)
    have := WalkSlotA.here (P := S1TabA w1Tb w1vY) (mem := bL.mem SR) (va := bwv 4194304) (bwv L2b) 21 512
    rwa [a21] at this

/-! ### The Stage-2 side -/

theorem richK_pl : (richSA kb ib nc now mt sl).kheap (specPtr (bwv PLb)) = some (.archObj (.asidPool w1vPoolA)) := by
  have e : (bwv PLb).val = PLn := vPL
  exact (richK_oldq (q := bwv PLb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans w1vK_pl

theorem rich_s2RootI : S2RootOfAsidA w1Pp w1vX (richSA kb ib nc now mt sl) 2#u64 (bwv S2n) := by
  refine ⟨rfl, bwv PLb, w1vPoolA, by decide, vPL, ?_, richK_pl, ?_⟩
  · show w1AsidA (Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 (2#u64 : U64).val)) = _
    unfold w1AsidA; rw [if_pos (by decide)]
  · show w1vPoolA (Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 (2#u64 : U64).val)) = _
    unfold w1vPoolA; rw [if_pos (by decide)]

theorem rich_s2Root_inv {a r' : U64} (h : S2RootOfAsidA w1Pp w1vX (richSA kb ib nc now mt sl) a r') :
    r' = bwv S2n ∧ BitVec.ofNat 16 a.val = 2 := by
  obtain ⟨hr, p, f, -, hp, ht, hk, hf⟩ := h
  have hr' : r' = bwv S2n := hr
  refine ⟨hr', ?_⟩
  have hp' : p = bwv PLb := UScalar.eq_of_val_eq (by have e : p.val = PLn := hp; rw [e, vPL])
  subst hp'
  have hk' := (richK_pl (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl)).symm.trans hk
  cases hk'
  subst hr'
  have hh : Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 a.val) = 0 := by
    have ht' : w1AsidA (Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 a.val)) = some (specPtr (bwv PLb)) := ht
    unfold w1AsidA at ht'
    by_contra hne
    rw [if_neg hne] at ht'
    cases ht'
  have hl : Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 a.val) = 2 := by
    generalize Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 a.val) = lo at hf ⊢
    simp only [w1vPoolA, w1PoolA] at hf
    split_ifs at hf with h2 h3 h1
    · exact h2
    · exfalso
      injection hf with h; injection h with h
      have := congrArg UScalar.val (specPtr_inj h); rw [vHW, vS2] at this; omega
    · exfalso
      injection hf with h; injection h with h
      have := congrArg UScalar.val (specPtr_inj h); rw [vVS, vS2] at this; omega
  exact asid16_ext (hh.trans (by decide)) (hl.trans (by decide))

/-- A valid word of a Stage-2 entry of `w1r` is the root's entry 0. -/
theorem rich_s2E (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (P : BootLay1 kb ib nc) {w : U64}
    (hw : S2EntryA w1Pp w1vX w1vT2 w1vSh2 (bL.mem SR) (richSA kb ib nc now mt sl) w)
    (h3 : (bL.mem SR w &&& 3#u64) = 3#u64) : w = peAF (bwv S2n) 0#u64 := by
  have gm : Fl4SpecA64.s2Geom.topMask = 1023 := by unfold Fl4SpecA64.s2Geom; rw [hI]; rfl
  rcases hw with ⟨r', i, ha, hi, rfl⟩ | ⟨t, i, -, ht, -, hi, rfl⟩
  · have hr : r' = bwv S2n := ha.1
    subst hr
    have hi' : i.val < 1024 := by rw [gm] at hi; omega
    rw [rMem_s2 P hi'] at h3
    by_cases h0 : i.val = 0
    · have : i = 0#u64 := UScalar.eq_of_val_eq (by simp [h0])
      rw [this]
    · rw [if_neg h0] at h3; exact absurd h3 rvu_z0
  · have hT : t = bwv T2n := ht
    subst hT
    rw [rMem_zero P (t := T2n) (Or.inr (Or.inl rfl)) hi] at h3
    exact absurd h3 rvu_z0

/-! ### The record -/

/-- **`VsUniqA` at `w1r`.** -/
theorem rich_vsuA (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    VsUniqA (richThA kb ib nc) w1Pp w1Tb w1vX w1vY w1vT2 w1vSh2 (bL.mem SR) kb
      (richSA kb ib nc now mt sl) where
  t2 y hy ptr asid va hc hptr w hw h3 hd := by
    have hos := richIsSlot hL hK P hy
    change capA bst SR y = .PageTable ptr true asid va at hc
    have hptr' : ptr = bwv T2n := hptr
    rcases rcap_pt P hos hc with ⟨j, hj⟩ | ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, hmp, -⟩
    · obtain ⟨rfl, hv⟩ := capOf_ptCapA nc j hj
      exfalso
      rcases hv with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hptr' <;>
        exact w1_bwvNeA (by norm_num) (by norm_num) (by norm_num) hptr'
    · refine ⟨bwv S2n, rich_s2RootI, ?_⟩
      rw [rich_s2E hI P hw h3]
      have := WalkSlotA.here (P := fun x => x ∈ w1vT2) (mem := bL.mem SR) (va := 0#u64) (bwv S2n)
        Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1)
      rwa [rvu_w0] at this
    · exact absurd hmp (by decide)
  s1 y hy ptr asid va hc hptr tag sh t i hp _ h12 hi h3 hd := by
    have hos := richIsSlot hL hK P hy
    change capA bst SR y = .PageTable ptr true asid va at hc
    have hcap : ∃ j, capOf nc j = .PageTable ptr true asid va := by
      rcases rcap_pt P hos hc with hj | ⟨-, hp2, -⟩ | ⟨-, -, hmp, -⟩
      · exact hj
      · exfalso
        have := w1Tb_val hptr
        rw [hp2, vT2] at this
        omega
      · exact absurd hmp (by decide)
    obtain ⟨j, hj⟩ := hcap
    obtain ⟨rfl, hv⟩ := capOf_ptCapA nc j hj
    refine ⟨bwv VSb, rich_activeI P, Or.inl ⟨by simp [tagA, vVS], Or.inl vVS, ?_⟩⟩
    obtain ⟨wA, wB, wC⟩ := rich_walkA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
    rcases rich_pathDescA P hp h12 hi h3 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rw [e] at hd <;> subst hd <;> rcases hv with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    all_goals first
      | exact wA
      | exact wB
      | exact wC
      | exact absurd q (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
  out y hy ptr asid va hc := by
    have hos := richIsSlot hL hK P hy
    change capA bst SR y = .PageTable ptr false asid va at hc
    rcases rcap_pt P hos hc with ⟨j, hj⟩ | ⟨-, -, hmp, -⟩ | ⟨-, hpt, -⟩
    · exact (capOf_noPtUnmA nc j ⟨asid, va, hj⟩).elim
    · exact absurd hmp (by decide)
    · refine ⟨fun hptr => ?_, fun h => ?_⟩
      · have := w1Tb_val hptr
        rw [hpt] at this
        first | omega | (revert this; decide) | (simp [bwv] at this) | (norm_num [bwv] at this)
      · have h' : ptr = bwv T2n := h
        rw [hpt] at h'
        exact w1_bwvNeA (by norm_num) (by norm_num) (by norm_num) h'
  inj2 a b h1 h2 h31 h32 _ _ := (rich_s2E hI P h1 h31).trans (rich_s2E hI P h2 h32).symm
  rootInj2 a1 a2 r' h1 h2 := (rich_s2Root_inv h1).2.trans (rich_s2Root_inv h2).2.symm
  inj1 _ _ _ _ t t' i i' p1 _ h12 hi h3 p2 _ h12' hi' h3' he _ := by
    rcases rich_pathDescA P p1 h12 hi h3 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases rich_pathDescA P p2 h12' hi' h3' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      have he' := e.symm.trans (he.trans e')
    all_goals first
      | rfl
      | exact absurd he' (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
  rootInj1 a1 a2 raw h1 h2 := by
    rcases rich_activeA P h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases rich_activeA P h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    all_goals first
      | exact e1.symm
      | exact absurd e2 (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
  rootOnce y hy rr h := by
    exfalso
    have hos := richIsSlot hL hK P hy
    change RootUnmA rr (capA bst SR y) at h
    rcases rcap_slot (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hos with
      ⟨hw, e⟩ | ⟨k, hk, -, e⟩ | ⟨k, hk, e⟩ | e | e | e <;> rw [e] at h
    · exact w1cap_noRootUnm P hw h
    · interval_cases k <;> (rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> simp [newC] at h)
    · interval_cases k <;> (rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> simp [vcC] at h)
    · rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> simp [devC] at h
    · rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
    · rcases h with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> simp [tvC] at h
  ptOnce y hy r' h z hz hk := by
    have hos := richIsSlot hL hK P hy
    have hzs := richIsSlot hL hK P hz
    change PtUnmA r' (capA bst SR y) at h
    change PtKindA r' (capA bst SR z) at hk
    obtain ⟨asid, va, h⟩ := h
    obtain ⟨mp', a', v', hk⟩ := hk
    rcases rcap_pt P hos h with ⟨j, hj⟩ | ⟨-, -, hmp, -⟩ | ⟨hyv, hr, -⟩
    · exact (capOf_noPtUnmA nc j ⟨asid, va, hj⟩).elim
    · exact absurd hmp (by decide)
    · rcases rcap_pt P hzs hk with ⟨j, hj⟩ | ⟨-, hz2, -⟩ | ⟨hzv, -⟩
      · obtain ⟨-, hv⟩ := capOf_ptCapA nc j hj
        exfalso
        rcases hv with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
          exact absurd (hr.symm.trans e) (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (hr.symm.trans hz2) (w1_bwvNeA (by norm_num) (by norm_num) (by norm_num))
      · exact UScalar.eq_of_val_eq (by omega)

end jb

end

end Fl4ProofsA64.P3.Wit
