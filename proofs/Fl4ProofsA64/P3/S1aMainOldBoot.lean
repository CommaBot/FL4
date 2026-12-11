import Fl4ProofsA64.P3.S1aMainInv
import Fl4ProofsA64.P3.S1aMainBootFacts
import Fl4ProofsA64.P3.S1aMainOfW

/-!
P3 (aarch64, W36 slot 3): **the first instance of the main line's premise table: `MainOld` without the new SchedContext's words, on the boot state** (`mainBoot_old`, `mainBoot_atExit3`).

* `mainBootP t sl`: the main-line parameters as literals of the boot state `w1S KB IB 1` (the clock `wNow`, the root SC's budget `sl`, the future thread's address `t`). `vNxCn`, `vNxVs` are the raw MDB words of root slots 2 and 3.
* `MainOldNoSc H p y`: the fields of `MainOld` that do not speak of the new SchedContext (all but `slSc`, `scTcb`, `scCore`, `scSpor`, `scPeriod`, `scMax`, `scHead`, `scTail`, `scR0`, `scR1`, `scIn`: step 1 makes that object and step 2 writes it). `MainOld.noSc` is the projection, so a field cannot drift from `MainOld`'s.
* `mainBoot_old`: `MainOldNoSc` holds on the boot state at `mainBootP`. `mainBoot_atExit3`: every equation of `MainP.AtExit3` holds of `mainBootP` (for the words of the new thread and SC the parameters are the values step 3 is to leave; the two successor words and the ready-queue head are boot words, `mainBoot_old`).

Not covered: carrying these facts to the state after steps 1 and 2 (`mainOld_y2`). Premises: none. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The main-line parameters on the boot state** (module docstring). -/
def mainBootP (t sl : U64) : MainP where
  r := bwv RTb
  t := t
  cn := bwv RRb
  rsc := bwv SCb
  sc := bwv UTb
  idl := bwv (IB : U64).val
  c0 := 7#u64
  cp := bwv RRb
  crg := 13#u64
  cg := 51#u64
  cd := 0#u64
  vq := bwv VSb
  vm := 1#u64
  now := wNow
  dom := 0#u64
  dtime := 72057594037927935#u64
  mx := 2#u64
  hi := 0#u64
  ti := 1#u64
  hT := wNow
  hA := sl
  tT := wNow
  tA := 0#u64
  t0 := wNow
  a0 := 20000#u64
  t1 := wNow
  a1 := 0#u64
  vMcp := 0#u64
  vSc := 0#u64
  vScTcb := 0#u64
  vS0a := 0#u64
  vS0b := 0#u64
  vS1a := 0#u64
  vS1b := 0#u64
  vNxCn := bwv (3 * P48b + RTb % P48b)
  vNxVs := bwv (3 * P48b + RTb % P48b + 32)
  vState := sched.TS_INACTIVE
  vInq := 0#u64
  vQ255 := 0#u64

/-- **Step-7 root-SC facts on `MainP`** (S2's `RRSc`): the root SC has two distinct refill slots, its head refill time
is not after `now`, and the tail amount is `0`. -/
def MainP.RrOk (p : MainP) : Prop := p.hi ≠ p.ti ∧ p.hT.val ≤ p.now.val ∧ p.tA = 0#u64

theorem mainBootP_rrOk (t sl : U64) : (mainBootP t sl).RrOk :=
  ⟨show (0#u64 : U64) ≠ 1#u64 by decide, le_refl _, rfl⟩

/-- **`MainOld` without the new SchedContext's words** (module docstring). -/
structure MainOldNoSc (H : Heap) (p : MainP) (y : BS) : Prop where
  slFh : capA bst y (mainSlot p.cn 0#u64) = .Null
  slTcb : capA bst y (mainSlot p.cn 1#u64) = .Thread p.r
  slCn : capA bst y (mainSlot p.cn 2#u64) = .CNode p.cp p.crg p.cg p.cd
  slVs : capA bst y (mainSlot p.cn 3#u64) = .Pml4 p.vq true p.vm
  nxCn : bL.mem y (wa (mainSlot p.cn 2#u64) 24#u64) = p.vNxCn
  nxVs : bL.mem y (wa (mainSlot p.cn 3#u64) 24#u64) = p.vNxVs
  rMcp : bL.mem y (wa p.r 3440#u64) = 255#u64
  rPrio : bL.mem y (prioA p.r) = 255#u64
  rAff : bL.mem y (affA p.r) = bL.cpu y
  rDom : bL.mem y (domA p.r) = p.dom
  rBntfn : bL.mem y (wa p.r 3368#u64) = 0#u64
  rscMax : bL.mem y (maxA p.rsc) = p.mx
  rscMax0 : p.mx ≠ 0#u64
  rscMx2 : p.mx = 2#u64
  rscHi2 : p.hi.val < 2
  rscTi2 : p.ti.val < 2
  rscHead : bL.mem y (headA p.rsc) = p.hi
  rscTail : bL.mem y (tailA p.rsc) = p.ti
  rscPeriod : bL.mem y (periodA p.rsc) = 0#u64
  rscSpor : bL.mem y (sporA p.rsc) = 0#u64
  rscRh : bL.mem y (rtA p.rsc p.hi) = p.hT ∧ bL.mem y (raA p.rsc p.hi) = p.hA
  rscRt : bL.mem y (rtA p.rsc p.ti) = p.tT ∧ bL.mem y (raA p.rsc p.ti) = p.tA
  consumed : bL.mem y (bL.nodeA y layout.node.CONSUMED) = 0#u64
  curTime : bL.curTime y = p.now
  q255 : (bL.rqQ y (bL.cpu y) 255#u64).head = p.vQ255
  idleSc : bL.mem y (bL.nodeA y layout.node.IDLE_SC) ≠ p.rsc
  idleScNew : bL.mem y (bL.nodeA y layout.node.IDLE_SC) ≠ p.sc
  idleW : bL.idleW y = p.idl
  domTime : bL.mem y (wa (bL.ksb y) layout.ks.DOMAIN_TIME) = p.dtime
  domTime0 : p.dtime ≠ 0#u64
  curDom : bL.mem y (wa (bL.ksb y) layout.ks.CUR_DOMAIN) = p.dom
  rscIn : p.rsc ∈ H.scs
  idlMcp : (bL.mem y (wa p.idl 3440#u64)).val < 256
  dScs : p.sc.val + 128 ≤ p.rsc.val ∨ p.rsc.val + 128 ≤ p.sc.val
  scAl : p.sc.val % 8 = 0
  rscAl : p.rsc.val % 8 = 0
  sc0 : p.sc ≠ 0#u64
  rsc0 : p.rsc ≠ 0#u64
  cnAl : p.cn.val % 8 = 0
  cn0 : 0 < p.cn.val
  ksbAl : (bL.ksb y).val % 8 = 0

/-- **`MainOld` has all of them.** -/
theorem MainOld.noSc {H : Heap} {p : MainP} {y : BS} (m : MainOld H p y) : MainOldNoSc H p y :=
  { slFh := m.slFh, slTcb := m.slTcb, slCn := m.slCn, slVs := m.slVs, nxCn := m.nxCn, nxVs := m.nxVs, rMcp := m.rMcp,
    rPrio := m.rPrio, rAff := m.rAff, rDom := m.rDom, rBntfn := m.rBntfn, rscSpor := m.rscSpor, rscMax := m.rscMax, rscMax0 := m.rscMax0, rscMx2 := m.rscMx2, rscHi2 := m.rscHi2,
    rscTi2 := m.rscTi2, rscHead := m.rscHead, rscTail := m.rscTail, rscPeriod := m.rscPeriod, rscRh := m.rscRh,
    rscRt := m.rscRt, consumed := m.consumed, curTime := m.curTime, q255 := m.q255, idleSc := m.idleSc, idleScNew := m.idleScNew, domTime := m.domTime,
    domTime0 := m.domTime0, idleW := m.idleW, curDom := m.curDom, rscIn := m.rscIn, idlMcp := m.idlMcp, dScs := m.dScs, scAl := m.scAl,
    rscAl := m.rscAl, sc0 := m.sc0, rsc0 := m.rsc0, cnAl := m.cnAl, cn0 := m.cn0, ksbAl := m.ksbAl }

/-- **Every equation of `AtExit3` holds of the boot parameters** (the successor words encode the root thread's slots 0 and 1). -/
theorem mainBoot_atExit3 (t sl : U64) : (mainBootP t sl).AtExit3 := by
  have e0 : ts 0#u64 = bwv RTb := UScalar.eq_of_val_eq (by rw [ts_val (by simp), vRT]; simp)
  have e1 : ts 1#u64 = wa (bwv RTb) 32#u64 := by
    apply UScalar.eq_of_val_eq
    rw [ts_val (by simp), wa_valm, vRT]; simp
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, sx_rt0w.trans e0, sx_rt1w.trans e1, rfl, rfl, rfl⟩ -- audit:anon-ok the target is a conjunction

variable {r mt sl t : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r wNow mt sl uw

/-- A word of the root thread's TCB on the boot state. -/
theorem boot_rtWord {b : U64} {o : Nat} (ho : o < 4096) (h8 : o % 8 = 0) (hb : b.val = RTb + o) :
    bL.mem S1 b = rtW IB o := by
  show (w1S KB IB 1 r wNow mt sl uw).m b = _
  rw [w1S_m (by show b.val % 8 = 0; rw [hb]; omega)]
  exact w1M_rt lay1 ho hb

/-- A word of the root SchedContext on the boot state. -/
theorem boot_rscWord {b : U64} {o : Nat} (ho : o < 128) (h8 : o % 8 = 0) (hb : b.val = SCb + o) :
    bL.mem S1 b = rscW wNow sl o := by
  have hb' : b.val = RRb + (425984 + o) := by omega
  show (w1S KB IB 1 r wNow mt sl uw).m b = _
  rw [w1S_m (by show b.val % 8 = 0; rw [hb]; omega), w1M_root lay1 (o := 425984 + o) (by omega) hb']
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 425984 + o - 425984 = o by omega]

/-- A word of the kernel-state block below the IRQ states on the boot state. -/
theorem boot_ksWord {b : U64} {o : Nat} (ho : o < 224) (h8 : o % 8 = 0) (hb : b.val = KBn + o) :
    bL.mem S1 b = ksW IB 1 r wNow o := by
  have hb' : b.val = (KB : U64).val + o := by rw [kbv]; exact hb
  show (w1S KB IB 1 r wNow mt sl uw).m b = _
  rw [w1S_m (by show b.val % 8 = 0; rw [hb]; omega), w1M_ks lay1 (o := o) (by omega) hb']
  unfold ksW1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A root-CNode slot's address by index. -/
theorem boot_slotVal (k : U64) (hk : k.val < 8192) : (mainSlot (bwv RRb) k).val = RRb + 32 * k.val := by
  have m : (core.num.U64.wrapping_mul k 32#u64).val = 32 * k.val := by
    rw [core.num.U64.wrapping_mul_val_eq]; simp [U64.size_def, U64.numBits]; omega
  unfold mainSlot
  rw [wa_valm, vRR, m]
  exact (Nat.mod_eq_of_lt (by scalar_tac))

/-- **`MainOld` without the new SchedContext's words holds on the boot state.** -/
theorem mainBoot_old : MainOldNoSc (w1H KB IB 1) (mainBootP t sl) S1 := by
  have v0 := boot_slotVal 0#u64 (by simp)
  have v1 := boot_slotVal 1#u64 (by simp)
  have v2 := boot_slotVal 2#u64 (by simp)
  have v3 := boot_slotVal 3#u64 (by simp)
  have s01 := slots01_w1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  have c2 : capA bst S1 (mainSlot (bwv RRb) 2#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    rw [cap_root (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (i := 2) (by omega) (by rw [v2]; simp)]
    simp [capOf, slotC, fixC]
  have c3 : capA bst S1 (mainSlot (bwv RRb) 3#u64) = .Pml4 (bwv VSb) true 1#u64 := by
    rw [cap_root (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (i := 3) (by omega) (by rw [v3]; simp)]
    simp [capOf, slotC, fixC]
  have e2 : mainSlot (bwv RRb) 2#u64 = rs 2 := UScalar.eq_of_val_eq (by rw [v2, rs_val (by omega)]; simp)
  have e3 : mainSlot (bwv RRb) 3#u64 = rs 3 := UScalar.eq_of_val_eq (by rw [v3, rs_val (by omega)]; simp)
  have nx2 : bL.mem S1 (wa (mainSlot (bwv RRb) 2#u64) 24#u64) = bwv (3 * P48b + RTb % P48b) := by
    rw [e2, rs_md (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (i := 2) (by omega) (K := 24#u64) (k := 24) rfl
      (by omega) (by omega)]
    unfold mdbR
    rw [if_neg (by have := cw0_2 1; omega), if_pos rfl]
  have nx3 : bL.mem S1 (wa (mainSlot (bwv RRb) 3#u64) 24#u64) = bwv (3 * P48b + RTb % P48b + 32) := by
    rw [e3, rs_md (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (i := 3) (by omega) (K := 24#u64) (k := 24) rfl
      (by omega) (by omega)]
    unfold mdbR
    rw [if_neg (by have := cw0_3 1; omega), if_neg (by omega), if_pos rfl]
  have rt : ∀ (K : U64) (o : Nat), K.val = o → o < 4096 → o % 8 = 0 → bL.mem S1 (wa (bwv RTb) K) = rtW IB o :=
    fun K o hK ho h8 => boot_rtWord ho h8 (by rw [wa_valm, vRT, hK]; exact Nat.mod_eq_of_lt (by scalar_tac))
  have sc : ∀ (K : U64) (o : Nat), K.val = o → o < 128 → o % 8 = 0 → bL.mem S1 (wa (bwv SCb) K) = rscW wNow sl o :=
    fun K o hK ho h8 => boot_rscWord ho h8 (by rw [wa_valm, vSC, hK]; exact Nat.mod_eq_of_lt (by scalar_tac))
  have refill : ∀ (i : U64), i.val < 2 → bL.mem S1 (rtA (bwv SCb) i) = rscW wNow sl (96 + i.val * 16) ∧
      bL.mem S1 (raA (bwv SCb) i) = rscW wNow sl (104 + i.val * 16) := fun i hi => by
    have v := rtA_raA_val (sc := bwv SCb) (i := i) (by rw [vSC]) (by rw [vSC]; norm_num) hi
    exact ⟨boot_rscWord (by omega) (by omega) (by rw [v.1, vSC]; omega),
      boot_rscWord (by omega) (by omega) (by rw [v.2, vSC]; omega)⟩
  have cpu0 : bL.cpu S1 = 0#u64 := rfl
  have ks0 : bL.ksb S1 = KB := rfl
  have c0 : (0#u64 : U64) ∈ bootCs 1 := by simp [bootCs]
  have node0 : ∀ (K : U64) (k : Nat), K.val = k → k < 4288 → NZ k → k ≠ 16 → bL.mem S1 (bL.nodeAt S1 0#u64 K) = 0#u64 :=
    fun K k hk h4 hz h16 => nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 c0 hk h4 hz h16
  have ksv : ∀ (K : U64) (o : Nat), K.val = o → o < 224 → o % 8 = 0 → bL.mem S1 (wa KB K) = ksW IB 1 r wNow o :=
    fun K o hK ho h8 => boot_ksWord ho h8 (by rw [wa_valm, kbv, hK]; exact Nat.mod_eq_of_lt (by scalar_tac))
  have idlW : bL.mem S1 (wa (bwv (IB : U64).val) 3440#u64) = 0#u64 := by
    have hv : (wa (bwv (IB : U64).val) 3440#u64).val = (IB : U64).val + 3440 := by
      rw [wa_valm, bwv_val (by rw [ibv]; norm_num), ibv]; simp
    have P := lay1
    show (w1S KB IB 1 r wNow mt sl uw).m (wa (bwv (IB : U64).val) 3440#u64) = _
    rw [w1S_m (by show (wa (bwv (IB : U64).val) 3440#u64).val % 8 = 0; rw [hv, ibv]),
      w1M_idle P (by omega) (by omega) (by omega),
      tcbV P.w0 (c := 0) (o := 3440) (by omega) (by omega) (by omega)]
    simp [tcbW]
  have hidle : bL.idleW S1 = bwv (IB : U64).val := idle_w1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
  exact
    { idleW := hidle
      slFh := s01.2
      slTcb := s01.1
      slCn := c2
      slVs := c3
      nxCn := nx2
      nxVs := nx3
      rMcp := (rt 3440#u64 3440 rfl (by omega) (by omega)).trans (by simp [rtW, mainBootP])
      rPrio := (rt 3448#u64 3448 rfl (by omega) (by omega)).trans (by simp [rtW, mainBootP])
      rAff := (rt 3520#u64 3520 rfl (by omega) (by omega)).trans (by rw [cpu0]; simp [rtW])
      rDom := (rt 3432#u64 3432 rfl (by omega) (by omega)).trans (by simp [rtW, mainBootP])
      rBntfn := (rt 3368#u64 3368 rfl (by omega) (by omega)).trans (by simp [rtW])
      rscSpor := (sc layout.sc.SPORADIC 64 (by simp [layout.sc.SPORADIC]) (by omega) (by omega)).trans (by simp [rscW])
      rscMax := (sc layout.sc.REFILL_MAX 72 (by simp [layout.sc.REFILL_MAX]) (by omega) (by omega)).trans
        (by simp [rscW, mainBootP])
      rscMax0 := by simp [mainBootP]
      rscMx2 := rfl
      rscHi2 := by simp [mainBootP]
      rscTi2 := by simp [mainBootP]
      rscHead := (sc layout.sc.REFILL_HEAD 80 (by simp [layout.sc.REFILL_HEAD]) (by omega) (by omega)).trans
        (by simp [rscW, mainBootP])
      rscTail := (sc layout.sc.REFILL_TAIL 88 (by simp [layout.sc.REFILL_TAIL]) (by omega) (by omega)).trans
        (by simp [rscW, mainBootP])
      rscPeriod := (sc layout.sc.PERIOD 0 (by simp) (by omega) (by omega)).trans (by simp [rscW])
      rscRh := ⟨(refill 0#u64 (by simp)).1.trans (by simp [rscW, mainBootP]),
        (refill 0#u64 (by simp)).2.trans (by simp [rscW, mainBootP])⟩
      rscRt := ⟨(refill 1#u64 (by simp)).1.trans (by simp [rscW, mainBootP]),
        (refill 1#u64 (by simp)).2.trans (by simp [rscW, mainBootP])⟩
      consumed := node0 layout.node.CONSUMED _ rfl (by simp [layout.node.CONSUMED]) (by simp [NZ, layout.node.CONSUMED])
        (by simp [layout.node.CONSUMED])
      curTime := by
        have h := nw1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 c0 (K := layout.node.CUR_TIME) (k := 48)
          (by simp [layout.node.CUR_TIME]) (by omega) (by omega)
        show bL.mem S1 (bL.nodeAt S1 0#u64 layout.node.CUR_TIME) = wNow
        rw [h]; simp [nodeW]
      q255 := by
        have rq : (rqOff 255#u64).val = 4256 := by
          unfold rqOff; simp
        show bL.mem S1 (bL.nodeAt S1 0#u64 (rqOff 255#u64)) = 0#u64
        exact node0 _ 4256 rq (by omega) (by simp [NZ]) (by omega)
      idleSc := idleSc_w1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
      idleScNew := idleScNew_w1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
      domTime := (ksv layout.ks.DOMAIN_TIME 16 (by simp [layout.ks.DOMAIN_TIME]) (by omega) (by omega)).trans
        (by simp [ksW, mainBootP])
      domTime0 := by simp [mainBootP]
      curDom := (ksv layout.ks.CUR_DOMAIN 8 (by simp [layout.ks.CUR_DOMAIN]) (by omega) (by omega)).trans
        (by simp [ksW, mainBootP])
      rscIn := w1_rsc
      idlMcp := by
        show (bL.mem S1 (wa (bwv (IB : U64).val) 3440#u64)).val < 256
        rw [idlW]; simp
      dScs := by
        right
        show (bwv SCb).val + 128 ≤ (bwv UTb).val
        rw [vSC, bwv_val (by omega)]; norm_num
      scAl := by show (bwv UTb).val % 8 = 0; rw [bwv_val (by omega)]
      rscAl := by show (bwv SCb).val % 8 = 0; rw [vSC]
      sc0 := fun e => by
        have := congrArg UScalar.val e
        change (bwv UTb).val = 0 at this
        rw [bwv_val (by omega)] at this
        omega
      rsc0 := fun e => by
        have := congrArg UScalar.val e
        change (bwv SCb).val = 0 at this
        rw [vSC] at this
        omega
      cnAl := by show (bwv RRb).val % 8 = 0; rw [vRR]
      cn0 := by show 0 < (bwv RRb).val; rw [vRR]; norm_num
      ksbAl := by rw [ks0, kbv] }

end

end Fl4ProofsA64.P3
