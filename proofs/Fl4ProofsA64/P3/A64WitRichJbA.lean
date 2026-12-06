/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2-j(b)): the second half of `RichG2.j` at `w1r`: the scheduler, IRQ, VSpace,
Stage-2 and VCPU relations (`RichJb`, `rich_jb`). The scheduler / IRQ parts are `w1`'s (`W1W`) re-based to the `w1r`
memory and heap (the new thread `tv` is the one new TCB); the VSpace parts are `w1v`'s (`P3/A64WitVsStA`,
`P3/A64WitVsExtA`) with the footprint away from the new words; the VCPU / Stage-2 / high-window records are `w1v`'s
`w1v_extA` with `vb` / `vr` added.
Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`, `W1W`, `s2IpaBits = 40`, `nc ≤ 128`. No new premise. New module.
-/
import Fl4ProofsA64.P3.A64WitRichJHA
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
  rw [richMem, richFM_keep h1 h2 (by omega) (by omega) (by omega) h6]
  exact memV_keep h7 h8 h9 (Or.inl hb)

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
  rw [richMem, richFM_tv (o := k) hnc hk h]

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
    bL.mem SR b = bL.mem SV b := by
  rw [richMem, richFM_keep h1 h2 h3 h4 h5 h6]
  rfl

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
theorem richK_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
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
          rw [richMem, richFM_vb (o := 0) hnc (by norm_num) (by rw [vVB])]
          simp [vbW]
        rw [m, optRef_bwv (by norm_num) (by norm_num)]; rfl
      · have h : (wa (bwv VBn) 24#u64).val = VBn + 24 := by rw [wal (k := 24) rfl (by rw [vVB]; norm_num), vVB]
        have m : bL.mem SR (wa (bwv VBn) 24#u64) = 0#u64 := by
          rw [richMem, richFM_vb (o := 24) hnc (by norm_num) h]
          simp [vbW]
        rw [m, optRef_zero]; rfl
    · refine ⟨vcpuRA, richK_vr, ?_, ?_⟩
      · have m : bL.mem SR (bwv VRn) = 0#u64 := by
          rw [richMem, richFM_vr (o := 0) hnc (by norm_num) (by rw [vVR])]
          simp [vrW]
        rw [m, optRef_zero]; rfl
      · have h : (wa (bwv VRn) 24#u64).val = VRn + 24 := by rw [wal (k := 24) rfl (by rw [vVR]; norm_num), vVR]
        have m : bL.mem SR (wa (bwv VRn) 24#u64) = bwv TVn := by
          rw [richMem, richFM_vr (o := 24) hnc (by norm_num) h]
          simp [vrW]
        rw [m, optRef_bwv (by norm_num) (by norm_num)]; rfl
  · change richKA kb ib nc now mt sl p = _ at h
    rcases richK_cases h with ⟨-, c⟩ | ⟨e, -⟩ | ⟨e, -⟩ | c | c | c | c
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
          rw [richMem, richFM_rt hnc h, optRef_bwv (by norm_num) (by norm_num)]; rfl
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
    rcases richK_cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | c | c | c | c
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
    rcases richK_cases h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ | c | c | c | c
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

end jb

end

end Fl4ProofsA64.P3.Wit
