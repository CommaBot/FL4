/-
P3 (aarch64, A64-P3 Stage 5, line witvs): **the premise-level witness of the VS arms** `ptMapHi`, `ptMapS2`,
`frameMapS2`, `ptUnmapT2` (`VsScopeA`, `P3/Stage3DispVsA`), as `P3/A64WitUtA` is for the Untyped reset arm.

The state `w1vR … v0 v1 v2` is `w1vS` (`P3/A64WitVsStA`) with core 0's current thread the root TCB and the first
three message registers `v0`, `v1`, `v2`. Per arm, jointly satisfiable at it: the invoked cap, the extra root cap,
the root lookup (`ept.root`), the unmapped-table / frame facts, the message words and **FL4's kernel run** (the map
returns `Ok`); for `ptUnmapT2` the finality run, the spec root kind and the absence of another cap on the table.
The VSpace relations hold at the same state (`w1vR_vsRels`).

**Not shown** (state exactly what is open):
* **the whole record (`JStage3A` / `JSyscallA`) is not proved satisfiable with non-empty Stage-2 roots, high
  windows or Stage-2 tables** (backlog: the full VS-world witness, measured projection ≈ 6,600 lines, range
  4,900–8,300);
* hence the record-dependent premises of the arms: `hTO` / `hEO` (`TabOffA`, `ExtTabOffA`), `DecPre` (`d`),
  `hcov` / `hSC` beyond the invoked slot's `SlotCov`, `hpin` (`DecPinA`) and the spec decode's success.

Hypotheses: `BootLay1`; [P] `s2IpaBits = 40` where the Stage-2 geometry is read; `P0.ArchTotal` and
`s2_ipa_bits = ok 40` of the arch (both hold at the model arch `AR1`). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitVsStA
import Fl4ProofsA64.P3.VsMapPageA
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.VsMapA
import Fl4ProofsA64.P3.CapRelA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P1.VcpuHooks
import Fl4ProofsA64.P1.VmRootRd
import Fl4ProofsA64.P0.Auto
import Fl4ProofsA64.P1.QueueUtRetype
import Fl4ProofsA64.P1.QueueSlotTy
import Fl4ProofsA64.P3.ExtVsWalkA
import Fl4ProofsA64.P3.VsWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- `NB`'s root TCB address and `NODE 0`'s `CUR_THREAD` offset. -/
scoped notation "RTn" => (18446604435733233664 : Nat)

/-! ## The state with a message -/

/-- The current thread and the three message registers over a memory. -/
def msgM (kb : Nat) (v0 v1 v2 : U64) (mem : U64 → U64) (b : U64) : U64 :=
  if b.val = kb + 223488 then bwv RTn else if b.val = RTn + 272 then v0 else
  if b.val = RTn + 280 then v1 else if b.val = RTn + 288 then v2 else mem b

/-- **The witness state of the arms.** -/
def w1vR (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) (v0 v1 v2 : U64) : BS :=
  BS.of (msgM kb.val v0 v1 v2 (w1vFM nc (w1M kb ib nc r now mt sl uw))) kb 0#u64

/-- The extra-cap array with one cap. -/
def extraV (x0 : U64) : Aeneas.Std.Array obj.Slot 3#usize := Aeneas.Std.Array.make 3#usize [x0, 0#u64, 0#u64]

/-- Root CNode slot `j`'s address. -/
abbrev rsV (j : Nat) : U64 := bwv (RRn + 32 * j)

theorem rsV_val {j : Nat} (h : j < 8192) : (rsV j).val = RRn + 32 * j := bwv_val (by omega)

section st
variable {kb ib r now mt sl v0 v1 v2 : U64} {nc : Nat} {uw : U64 → U64}

local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw
local notation "SR" => w1vR kb ib nc r now mt sl uw v0 v1 v2

/-- A word other than the current thread and the three registers is `w1vS`'s. -/
theorem w1vR_m {a : U64} (hal : Aligned a) :
    (w1vR kb ib nc r now mt sl uw v0 v1 v2).m a = msgM kb.val v0 v1 v2 (w1vFM nc (w1M kb ib nc r now mt sl uw)) a :=
  BS.of_m _ _ _ hal

theorem memR_keep {b : U64} (h0 : b.val ≠ kb.val + 223488) (h1 : b.val < RTn + 272 ∨ RTn + 296 ≤ b.val) :
    bL.mem SR b = bL.mem SV b := by
  refine BS.of_m_congr _ (fun _ => ?_)
  show msgM kb.val v0 v1 v2 _ b = w1vFM nc _ b
  unfold msgM
  rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem curR (P : BootLay1 kb ib nc) : bL.curW SR = bwv RTn := by
  have h128 := P.w0.nc128
  have hnc := P.w0.nc0
  have e : bL.nodeAt SR 0#u64 layout.node.CUR_THREAD = bL.nodeAt (bootS kb ib nc r now mt) 0#u64
      layout.node.CUR_THREAD := nodeAt_of_ksb (by rfl) _ _
  have v : (bL.nodeAt SR 0#u64 layout.node.CUR_THREAD).val = kb.val + 223488 := by
    rw [e, nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (by simp) (by simp [layout.node.CUR_THREAD])]
    simp [layout.node.CUR_THREAD]
  have hal : Aligned (bL.nodeAt SR 0#u64 layout.node.CUR_THREAD) := by
    show (bL.nodeAt SR 0#u64 layout.node.CUR_THREAD).val % 8 = 0
    rw [v]; have := P.w0.kb64; omega
  change (w1vR kb ib nc r now mt sl uw v0 v1 v2).m (bL.nodeAt SR 0#u64 layout.node.CUR_THREAD) = _
  rw [w1vR_m hal]
  unfold msgM
  rw [if_pos v]

theorem curThreadR (P : BootLay1 kb ib nc) : sched.cur_thread bst SR = ok (bwv RTn) := by
  rw [cur_thread_ok, curR P]

/-- The kernel block lies below the root-server block and off the root TCB. -/
theorem kb_lo (P : BootLay1 kb ib nc) : kb.val + 788736 ≤ RRn := P.kbR

/-- A slot of `w1OS` keeps its cap from `w1vS`. -/
theorem capR_keep (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) : capA bst SR x = capA bst SV x := by
  have hkb := P.kbR
  have e8 : (8#u64 : U64).val = 8 := by simp
  have loc : (x.val + 32 ≤ kb.val + 223488 ∨ kb.val + 223496 ≤ x.val) ∧
      (x.val + 32 ≤ RTn + 272 ∨ RTn + 296 ≤ x.val) ∧ x.val + 32 ≤ 2 ^ 64 := by
    have hib := P.ibR
    have ha := P.w0.apart
    rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
    · exact ⟨by omega, Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (by omega), Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (by omega), by omega, by omega⟩
    · exact ⟨Or.inl (by omega), Or.inl (by omega), by omega⟩
  have h8 : (wa x 8#u64).val = x.val + 8 := by rw [wadd_val (by rw [e8]; omega), e8]
  rw [capA_w, capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv =
    CapRt.decodeF (bL.mem SV x).bv (bL.mem SV (wa x 8#u64)).bv
  rw [memR_keep (b := x) (by omega) (by omega), memR_keep (b := wa x 8#u64) (by omega) (by omega)]

theorem rsV_os {j : Nat} (h : j < 8192) : rsV j ∈ w1OS kb ib nc := Or.inr ⟨j, h, rsV_val h⟩

/-- **New slot `k`'s cap at the witness state.** -/
theorem capR_new (P : BootLay1 kb ib nc) {k : Nat} (hk : k < 5) : capA bst SR (rsV (53 + nc + k)) = newC k := by
  have h128 := P.w0.nc128
  rw [capR_keep P (rsV_os (by omega))]
  exact capV_new h128 hk (by rw [rsV_val (by omega)]; omega)

/-- The root CNode cap covers every root slot. -/
theorem slotCovR (P : BootLay1 kb ib nc) {j : Nat} (h : j < 8192) : SlotCov bst (w1OS kb ib nc) SR (rsV j) := by
  have hz : slotIdx (bwv RTn) 0#u64 ∈ w1OS kb ib nc := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have zv : (slotIdx (bwv RTn) 0#u64).val = RTn := by rw [slotRT (i := 0#u64) (by simp)]; simp
  refine ⟨_, hz, bwv RRn, 13#u64, 51#u64, 0#u64, ?_, bwv j, ?_, ?_⟩
  · have h128 := P.w0.nc128
    rw [capR_keep P hz, capV_keep (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (by omega),
      cap_rt P (i := 0#u64) (by simp)]
    rfl
  · rw [bwv_val (by omega)]; simp; omega
  · apply UScalar.eq_of_val_eq
    have a : (bwv j).val = j := bwv_val (by omega)
    have b : (bwv RRn).val = RRn := bwv_val (by norm_num)
    rw [slotIdx_valG (by rw [a, b]; omega), a, b, rsV_val h]

/-! ## The message registers -/

theorem regAv {k : U64} (hk : k.val < 6) : (regWA (bwv RTn) k).val = RTn + 256 + 8 * k.val := by
  have a : (bwv RTn).val = RTn := bwv_val (by norm_num)
  unfold regWA
  have h1 : (wa (bwv RTn) layout.tcb.REGS).val = RTn + 256 := by
    have e : (layout.tcb.REGS : U64).val = 256 := by simp [layout.tcb.REGS]
    rw [wadd_val (by omega), a, e]
  have h2 : (core.num.U64.wrapping_mul k 8#u64).val = 8 * k.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  rw [wadd_val (by omega), h1, h2]

theorem regR (i k : U64) (hk : k.val = 2 ∨ k.val = 3 ∨ k.val = 4) (v : U64) (e : msg.msg_register i = ok k)
    (hi : i < 4#u64) (P : BootLay1 kb ib nc) (buf : U64)
    (hv : msgM kb.val v0 v1 v2 (w1vFM nc (w1M kb ib nc r now mt sl uw)) (regWA (bwv RTn) k) = v) :
    msg.syscall_arg bst SR (bwv RTn) buf i = ok v := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  unfold msg.syscall_arg
  rw [n, if_pos hi, e, bind_ok, tcb_reg_eqA]
  have hal : Aligned (regWA (bwv RTn) k) := by
    show (regWA (bwv RTn) k).val % 8 = 0
    rw [regAv (by omega)]; omega
  exact congrArg ok ((w1vR_m hal).trans hv)

/-- **The three message words.** -/
theorem argsR (P : BootLay1 kb ib nc) (buf : U64) :
    msg.syscall_arg bst SR (bwv RTn) buf 0#u64 = ok v0 ∧
    msg.syscall_arg bst SR (bwv RTn) buf 1#u64 = ok v1 ∧
    msg.syscall_arg bst SR (bwv RTn) buf 2#u64 = ok v2 := by
  have hkb := P.kbR
  have go : ∀ (i k : U64), (k.val = 2 ∨ k.val = 3 ∨ k.val = 4) → msg.msg_register i = ok k → i < 4#u64 →
      msg.syscall_arg bst SR (bwv RTn) buf i =
        ok (if k.val = 2 then v0 else if k.val = 3 then v1 else v2) := by
    intro i k hk e hi
    refine regR i k hk _ e hi P buf ?_
    have a := regAv (k := k) (by omega)
    unfold msgM
    rw [if_neg (by omega)]
    rcases hk with h | h | h
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have := go 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by decide)
    simpa using this
  · have := go 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by decide)
    simpa using this
  · have := go 2#u64 4#u64 (by simp) (by simp [msg.msg_register, layout.reg.X4]) (by decide)
    simpa using this

/-- The current thread is not running a VCPU (`hnvm`). -/
theorem hnvmR (P : BootLay1 kb ib nc) : bL.mem SR (stA (bL.curW SR)) ≠ sched.TS_RUNNING_VM := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  rw [curR P]
  have a : (bwv RTn).val = RTn := bwv_val (by norm_num)
  have v : (stA (bwv RTn)).val = RTn + 3328 := by
    rw [stA_eq]
    have e : (3328#u64 : U64).val = 3328 := by simp
    rw [wadd_val (by omega), a, e]
  rw [memR_keep (by omega) (by omega), memV_keep (by omega) (by omega) (by omega) (by omega)]
  have w : bL.mem S1 (stA (bwv RTn)) = 1#u64 := by
    rw [stA_eq]
    have x : (wa (bwv RTn) 3328#u64).val = RTn + 3328 := by rw [← stA_eq]; exact v
    exact (w1M_rt P (by omega) x).trans (by simp [rtW])
  rw [w]
  intro h
  have := congrArg UScalar.val h
  simp [sched.TS_RUNNING_VM] at this

/-! ## The VSpace words -/

/-- A word of the new block or the pool is `w1vM`'s. -/
theorem memR_vs (P : BootLay1 kb ib nc) {b : U64} (h : RRn + 397312 ≤ b.val) (h' : b.val < RTn ∨ S2n ≤ b.val)
    (hal : Aligned b) : bL.mem SR b = w1vM (w1M kb ib nc r now mt sl uw) b := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  rw [memR_keep (by omega) (by omega)]
  exact w1vS_mem hal (Or.inr (by omega))

theorem asidR (P : BootLay1 kb ib nc) : bL.mem SR (atAF kb 0#u64) = bwv PLb := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have v : (atAF kb 0#u64).val = kb.val + 772352 := by
    rw [atAF_valA P.w0.kbw (by simp)]; simp
  have hal : Aligned (atAF kb 0#u64) := by
    show (atAF kb 0#u64).val % 8 = 0
    rw [v]; have := P.w0.kb64; omega
  rw [memR_keep (by omega) (by omega), w1vS_mem hal (Or.inl (by omega)), w1v_asidW P (by simp)]
  simp

/-- **`find_asid_raw`** at ASID 2 (the Stage-2 root) and 3 (the window). -/
theorem findRawR (P : BootLay1 kb ib nc) {asid : U64} (h : asid = 2#u64 ∨ asid = 3#u64) :
    vspace.find_asid_raw bst SR asid =
      ok (.Ok (if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2))) := by
  have hlo : asid.val < 512 := by rcases h with rfl | rfl <;> simp
  have b16 : asid >>> vspace.ASID_BITS = ok 0#u64 := by
    rcases h with rfl | rfl <;> simp [vspace.ASID_BITS] <;> rfl
  have b9 : asid >>> vspace.ASID_LOW_BITS = ok 0#u64 := by
    rcases h with rfl | rfl <;> simp [vspace.ASID_LOW_BITS] <;> rfl
  have m : (asid &&& 511#u64) = asid := by rcases h with rfl | rfl <;> rfl
  have t : vspace.asid_table bst SR 0#u64 = ok (bwv PLb) := by
    rw [asid_table_eq, show (0#u64 &&& 127#u64) = 0#u64 from rfl]
    exact congrArg ok (asidR P)
  have pv : (bwv PLb).val = PLn := vPL
  have pa : wa (bwv PLb) (core.num.U64.wrapping_mul asid 8#u64) = peAF (bwv PLb) asid := rfl
  have pe : (peAF (bwv PLb) asid).val = PLn + 8 * asid.val := by
    rw [peAF_valA (by rw [pv]; norm_num) hlo, pv]
  have word : bL.mem SR (peAF (bwv PLb) asid) = if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2) := by
    rw [memR_vs P (by omega) (Or.inl (by omega)) (by show (peAF (bwv PLb) asid).val % 8 = 0; rw [pe]; omega), w1v_poolW P hlo]
    rcases h with rfl | rfl <;> simp
  have pne : bwv PLb ≠ 0#u64 := fun e => by have := congrArg UScalar.val e; rw [pv] at this; simp at this
  have wne : (if asid = 2#u64 then bwv (S2n + 1) else bwv (HWn + 2)) ≠ 0#u64 := by
    intro e
    have := congrArg UScalar.val e
    split_ifs at this <;> rw [bwv_val (by norm_num)] at this <;> simp at this
  unfold vspace.find_asid_raw
  rw [b16, bind_ok, if_neg (by simp), b9, bind_ok, t, bind_ok, if_neg pne]
  simp only [lift, bind_ok, m, pa, LawfulStore.read_eq, word]
  rw [if_neg wne]

/-- **`hrt`**: the Stage-2 root cap resolves. -/
theorem eptRootR (P : BootLay1 kb ib nc) :
    ept.root bst SR (.Ept (bwv S2n) 0#u64 true 2#u64 0#u64) 1#u64 =
      ok (core.result.Result.Ok (bwv S2n, 2#u64)) := by
  have f := findRawR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (v0 := v0) (v1 := v1) (v2 := v2) P
    (asid := 2#u64) (Or.inl rfl)
  rw [if_pos rfl] at f
  have tag : (bwv (S2n + 1) &&& vspace.ROOT_TAG) = vspace.ROOT_S2 := by
    simp only [vspace.ROOT_TAG, vspace.ROOT_S2]; rfl
  have un : (bwv (S2n + 1) &&& ~~~ vspace.ROOT_TAG) = bwv S2n := by simp only [vspace.ROOT_TAG]; rfl
  have fd : ept.find bst SR 2#u64 = ok (.Ok (bwv S2n)) := by
    unfold ept.find
    rw [f, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, tag, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, un]
  unfold ept.root
  simp [fd, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

/-- The window cap resolves (`map_high_page_table`'s `check_high_vspace`). -/
theorem checkHighR (P : BootLay1 kb ib nc) :
    vspace.check_high_vspace bst SR (.HighVSpace (bwv HWn) true 3#u64) 1#u64 =
      ok (core.result.Result.Ok (bwv HWn, 3#u64)) := by
  have f := findRawR (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (v0 := v0) (v1 := v1) (v2 := v2) P
    (asid := 3#u64) (Or.inr rfl)
  rw [if_neg (by decide)] at f
  have tag : (bwv (HWn + 2) &&& vspace.ROOT_TAG) = vspace.ROOT_HIGH := by
    simp only [vspace.ROOT_TAG, vspace.ROOT_HIGH]; rfl
  have un : (bwv (HWn + 2) &&& ~~~ vspace.ROOT_TAG) = bwv HWn := by simp only [vspace.ROOT_TAG]; rfl
  have fd : vspace.find_high_asid bst SR 3#u64 = ok (.Ok (bwv HWn)) := by
    unfold vspace.find_high_asid
    rw [f, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, tag, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, un]
  unfold vspace.check_high_vspace
  simp [fd]

/-- **The VSpace relations at the witness state.** -/
theorem w1vR_vsRels (P : BootLay1 kb ib nc) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    VsRelA w1Pp w1Tb w1Lv w1vX w1vY (bL.mem SR) kb (w1vSA kb ib nc now mt sl) ∧
      ExtVsRelA w1Pp w1Tb w1vX w1vY w1vT2 w1vSh2 (bL.mem SR) (w1vSA kb ib nc now mt sl) := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have hk := P.w0.kbw
  refine ⟨(w1v_vsRelA_st (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).of_mem fun b hb => ?_,
    (w1v_extVsRelA_st (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hI).of_mem fun b hb => ?_⟩
  · cases hb with
    | asid hi hh =>
      have v := atAF_valA (kb := kb) hk hh
      exact memR_keep (by omega) (by omega)
    | pool p lo hp hl =>
      have e : p.val = PLn := hp
      have v : (peAF p lo).val = p.val + 8 * lo.val := peAF_valA (by omega) hl
      exact memR_keep (by omega) (by omega)
    | pt p i hp hi =>
      have e := w1Tb_val hp
      have v : (peAF p i).val = p.val + 8 * i.val := peAF_valA (by omega) hi
      exact memR_keep (by omega) (by omega)
    | high y i hy hi =>
      obtain rfl : y = bwv HWn := hy
      have v : (peAF (wa (bwv HWn) 4096#u64) i).val = H1n + 8 * i.val := by
        rw [waHW, peAF_valA (by rw [vH1]; norm_num) hi, vH1]
      exact memR_keep (by omega) (by omega)
  · have far : S2n ≤ b.val → bL.mem SR b = bL.mem SV b := fun h => memR_keep (by omega) (by omega)
    refine far ?_
    cases hb with
    | s2lo r i hr hi =>
      obtain rfl : r = bwv S2n := hr
      rw [peAF_valA (by rw [vS2]; norm_num) hi, vS2]; omega
    | s2hi r i hr hi =>
      obtain rfl : r = bwv S2n := hr
      have e : (wa (bwv S2n) 4096#u64).val = S2n + 4096 := by rw [waWin_valA (by rw [vS2]; norm_num), vS2]
      rw [peAF_valA (by omega) hi, e]; omega
    | s2pt t i ht hi =>
      obtain rfl : t = bwv T2n := ht
      rw [peAF_valA (by rw [vT2]; norm_num) hi, vT2]; omega
    | wl0 y hy =>
      obtain rfl : y = bwv HWn := hy
      rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]; omega
    | wlo y i hy hi =>
      obtain rfl : y = bwv HWn := hy
      rw [peAF_valA (by rw [vHW]; norm_num) (by omega), vHW]; omega

/-- A word of the new block other than the two descriptors is zero. -/
theorem zeroR (P : BootLay1 kb ib nc) {b : U64} {n : Nat} (hb : b.val = n) (h1 : S2n ≤ n) (h2 : n < NEn)
    (h3 : n ≠ S2n) (h4 : n ≠ HWn + 4088) : bL.mem SR b = 0#u64 := by
  by_cases hal : Aligned b
  swap; exact BS.m_un _ hal
  rw [memR_vs P (by omega) (Or.inr (by omega)) hal]
  exact w1vM_zero (by omega) (by omega) (by omega) (by omega)

/-! ## The unmapped table -/

/-- **`UnmPtA`** for the unmapped page table (`ptMapHi`, `ptMapS2`). -/
theorem unmPtR (P : BootLay1 kb ib nc) :
    UnmPtA w1Tb w1vY (w1OS kb ib nc) (w1H kb ib nc).tcbs (bL.mem SR) (w1vSA kb ib nc now mt sl) (bwv UPn) := by
  have hkb := P.kbR
  have hib := P.ibR
  have pv : ∀ i : U64, i.val < 512 → (peAF (bwv UPn) i).val = UPn + 8 * i.val := fun i hi => by
    rw [peAF_valA (by rw [vUP]; norm_num) hi, vUP]
  refine ⟨fun h => ?_, by rw [vUP]; norm_num, fun y hy e => ?_, ?_, fun i hi => ?_, fun i hi ⟨y, hy, h1, h2⟩ => ?_,
    fun i hi t ht => ?_, ⟨w1vPtA, w1vK_up, rfl, fun _ _ => rfl⟩⟩
  · have := w1Tb_val h; rw [vUP] at this; omega
  · obtain rfl : y = bwv HWn := hy
    rw [waHW] at e
    have := congrArg UScalar.val e
    rw [vH1, vUP] at this; omega
  · have e : (core.num.U64.wrapping_sub (bwv UPn) layout.PPTR_BASE).val = UPn - 18446603336221196288 := by
      have b : (layout.PPTR_BASE : U64) = 18446603336221196288#u64 := by simp [layout.PPTR_BASE]
      rw [b]; rfl
    rw [e]; norm_num
  · rw [zeroR P (pv i hi) (by omega) (by omega) (by omega) (by omega)]
    exact dBitA_zero 0
  · have a := pv i hi
    have : y.val + 32 ≤ RRn + 262144 ∨ y.val + 32 ≤ RTn + 224 := by
      rcases w1OS_val P hy with ⟨t, c, k, -, hc, et, hk, -, ex⟩ | ⟨k, hk, -, ex⟩ | ⟨k, hk, ex⟩ | ⟨j, hj, -, ex⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    omega
  · refine Or.inr ?_
    rw [pv i hi]
    have : t.val + 4096 ≤ RTn + 4096 := by
      rcases w1H_tcbs P ht with ⟨c, hc, e⟩ | e
      · omega
      · omega
    omega

/-! ## The runs -/

theorem sts_ok (s : BS) (t : U64) (v : U64) : ∃ s', sched.set_thread_state bst s t v = ok s' := by
  obtain ⟨s', h, -⟩ := spec_exists_u (Fl4ProofsA64.P0.sched.set_thread_state.p0 bst s t v LawfulStore.total)
  exact ⟨s', h⟩

theorem setcap_ok (x : U64) (s : BS) (c : capability.Cap) : ∃ s', obj.Slot.set_cap bst x s c = ok s' := by
  obtain ⟨s', h, -⟩ := spec_exists_u (Fl4ProofsA64.P0.obj.Slot.set_cap.p0 bst x s c LawfulStore.total)
  exact ⟨s', h⟩

end st

/-! ## The walks -/

theorem is_table_zero {sh : U64} (h : 12 < sh.val) : vspace.is_table 0#u64 sh = ok false := by
  unfold vspace.is_table
  rw [if_pos (show sh > vspace.PAGE_BITS by simp [vspace.PAGE_BITS]; scalar_tac),
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  rfl

theorem is_table_desc {e sh : U64} (h : 12 < sh.val) (he : (e &&& 3#u64) = 3#u64) :
    vspace.is_table e sh = ok true := by
  unfold vspace.is_table
  rw [if_pos (show sh > vspace.PAGE_BITS by simp [vspace.PAGE_BITS]; scalar_tac),
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  rw [show (1#u64 ||| 2#u64) = 3#u64 from rfl, he]
  rfl

theorem loop_done {s : BS} {v sh sl lv : U64} {x : U64 × U64}
    (h : vspace.lookup_pt_slot_loop.body bst s v sh sl lv = ok (.done x)) :
    vspace.lookup_pt_slot_loop bst s v sh sl lv = ok x := by
  unfold vspace.lookup_pt_slot_loop
  rw [loop]
  dsimp only
  rw [h, bind_ok]

theorem loop_cont {s : BS} {v sh sl lv a b c : U64}
    (h : vspace.lookup_pt_slot_loop.body bst s v sh sl lv = ok (.cont (a, b, c))) :
    vspace.lookup_pt_slot_loop bst s v sh sl lv = vspace.lookup_pt_slot_loop bst s v a b c := by
  unfold vspace.lookup_pt_slot_loop
  conv_lhs =>
    rw [loop]
    dsimp only
    rw [h, bind_ok]

/-- A walk step at a zero word ends the walk. -/
theorem body_zero {s : BS} {v sh sl lv : U64} (h12 : 12 < sh.val) (hlv : lv > 0#u64) (hm : bL.mem s sl = 0#u64) :
    vspace.lookup_pt_slot_loop.body bst s v sh sl lv = ok (.done (sh, sl)) := by
  unfold vspace.lookup_pt_slot_loop.body
  rw [if_pos hlv]
  simp only [bL.read_eq, bind_ok, hm, is_table_zero h12, Bool.false_eq_true, ↓reduceIte]

/-- A walk step through a table descriptor of the new block. -/
theorem body_tab {s : BS} {v sh sl lv lv1 sh1 : U64} {t : Nat} (ht : t = T2n ∨ t = H1n) (h12 : 12 < sh.val)
    (hlv : lv > 0#u64) (hm : bL.mem s sl = bwv (tabE t)) (hl : lv - 1#u64 = ok lv1)
    (hs : core.num.U64.wrapping_sub sh 9#u64 = sh1) (hs1 : sh1.val < 64) :
    vspace.lookup_pt_slot_loop.body bst s v sh sl lv = ok (.cont (sh1, peAF (bwv t) (idxA v sh1), lv1)) := by
  have d := tabDesc_of ht
  have tof : vspace.table_of (bwv (tabE t)) = ok (bwv t) := by
    unfold vspace.table_of layout.pptr
    simp only [lift, bind_ok]
    have e : core.num.U64.wrapping_add (bwv (tabE t) &&& vspace.ADDR_MASK) layout.PPTR_BASE =
        dTabA (bwv (tabE t)) := by
      have b : (layout.PPTR_BASE : U64) = 18446603336221196288#u64 := by simp [layout.PPTR_BASE]
      unfold dTabA dAddrA vspace.ADDR_MASK
      rw [b]
    rw [e, d.tab]
  unfold vspace.lookup_pt_slot_loop.body
  rw [if_pos hlv]
  simp only [bL.read_eq, bind_ok, hm, is_table_desc h12 d.and3, ↓reduceIte, hl, lift, hs, tof,
    entry_addr_eqA _ _ _ hs1]

section runs
variable {kb ib r now mt sl v1 v2 : U64} {nc : Nat} {uw : U64 → U64}

/-- The high-window address of `ptMapHi`'s message. -/
scoped notation "VAhi" => (18446743936270598144#u64 : U64)
/-- `ptMapS2`'s guest-physical address `2^30`, `frameMapS2`'s `2^21`. -/
scoped notation "IPApt" => (1073741824#u64 : U64)
scoped notation "IPAfr" => (2097152#u64 : U64)

local notation "SR" v0 => w1vR kb ib nc r now mt sl uw v0 v1 v2

theorem lookupHi (P : BootLay1 kb ib nc) :
    vspace.lookup_pt_slot bst (SR VAhi) (bwv HWn) VAhi =
      ok { slot := peAF (bwv H1n) (idxA VAhi 30#u64), shift := 30#u64 } := by
  have i39 : idxA VAhi 39#u64 = 511#u64 := by
    apply UScalar.eq_of_val_eq; rw [idxA_val]; rfl
  have i30 : (idxA VAhi 30#u64).val = 384 := by rw [idxA_val]; rfl
  have top : vspace.TOP_LEVEL_SHIFT = 39#u64 := by simp [vspace.TOP_LEVEL_SHIFT]
  have w0 : bL.mem (SR VAhi) (peAF (bwv HWn) 511#u64) = bwv (tabE H1n) := by
    have v : (peAF (bwv HWn) 511#u64).val = HWn + 4088 := by
      rw [peAF_valA (by rw [vHW]; norm_num) (by decide), vHW]; rfl
    rw [memR_vs P (by omega) (Or.inr (by omega)) (by show (peAF (bwv HWn) 511#u64).val % 8 = 0; rw [v])]
    exact w1vM_wl v
  have w1 : bL.mem (SR VAhi) (peAF (bwv H1n) (idxA VAhi 30#u64)) = 0#u64 := by
    have v : (peAF (bwv H1n) (idxA VAhi 30#u64)).val = H1n + 3072 := by
      rw [peAF_valA (by rw [vH1]; norm_num) (by omega), vH1, i30]
    exact zeroR P v (by omega) (by omega) (by omega) (by omega)
  unfold vspace.lookup_pt_slot
  rw [top, entry_addr_eqA _ _ _ (by simp), bind_ok, i39,
    loop_cont (body_tab (t := H1n) (lv1 := 2#u64) (sh1 := 30#u64) (Or.inr rfl) (by simp) (by decide) w0
      (by rfl) (by rfl) (by simp)),
    loop_done (body_zero (by simp) (by decide) w1), bind_ok]
  rfl

/-- `map_high_page_table` returns `Ok` when the window resolves, the address is in range, the walk stops at a free
level-1 slot (every argument abstract, so no literal is elaborated in the unfolded goal). -/
theorem map_high_ok {s : BS} {slot ptr root asid va ct sl : U64} {vcap : capability.Cap}
    (hct : sched.cur_thread bst s = ok ct)
    (hchk : vspace.check_high_vspace bst s vcap 1#u64 = ok (core.result.Result.Ok (root, asid)))
    (hlo : ¬ va < fl4_abi.consts.HIGH_VSPACE_BASE) (hhi : ¬ va ≥ fl4_abi.consts.HIGH_VSPACE_TOP)
    (hlu : vspace.lookup_pt_slot bst s root va = ok { slot := sl, shift := 30#u64 })
    (hw : bL.mem s sl = 0#u64) :
    ∃ s3, vspace.map_high_page_table bst s slot ptr vcap va = ok (core.result.Result.Ok (), s3) := by
  have hS := LawfulStore.total (st := bst)
  have dv : vspace.D_VALID = ok 1#u64 := eq_of_spec_fd P0.Consts.vspace.D_VALID.spec
  have ne1 : ¬ (30#u64 : U64) = vspace.PAGE_BITS := by simp [vspace.PAGE_BITS]
  have ne2 : ¬ (30#u64 : U64) = vspace.TOP_LEVEL_SHIFT := by simp [vspace.TOP_LEVEL_SHIFT]
  have z : (0#u64 &&& 1#u64) = 0#u64 := rfl
  suffices h : vspace.map_high_page_table bst s slot ptr vcap va ⦃ x => x.1 = core.result.Result.Ok () ⦄ by
    obtain ⟨⟨a, s3⟩, e, ha⟩ := spec_exists_u h
    exact ⟨s3, by rw [e]; simp only at ha; rw [ha]⟩
  unfold vspace.map_high_page_table
  rw [hct, bind_ok, hchk, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- the pair `let` stays in the term: split the range checks, then bind the walk through it
  split
  · rename_i h; first | exact absurd h hlo | exact absurd h hhi
  refine WP.spec_bind (spec_of_eq_fd hlu) ?_
  rintro lu rfl
  simp only []
  rw [if_neg ne1, if_neg ne2, bL.read_eq, bind_ok, hw, dv, bind_ok]
  simp only [lift, bind_ok, z]
  rw [if_neg (by simp)]
  step*

/-- **`ptMapHi`'s run**: FL4 maps the unmapped table into the high window. -/
theorem ptMapHiR (P : BootLay1 kb ib nc) :
    ∃ s3, vspace.map_high_page_table bst (SR VAhi) (rsV (53 + nc + 3)) (bwv UPn)
      (.HighVSpace (bwv HWn) true 3#u64) VAhi = ok (core.result.Result.Ok (), s3) := by
  have base : fl4_abi.consts.HIGH_VSPACE_BASE = VAhi := by simp [fl4_abi.consts.HIGH_VSPACE_BASE]
  have topv : fl4_abi.consts.HIGH_VSPACE_TOP = 18446744056529682432#u64 := by
    simp [fl4_abi.consts.HIGH_VSPACE_TOP]
  have w1 : bL.mem (SR VAhi) (peAF (bwv H1n) (idxA VAhi 30#u64)) = 0#u64 := by
    have i30 : (idxA VAhi 30#u64).val = 384 := by rw [idxA_val]; rfl
    have v : (peAF (bwv H1n) (idxA VAhi 30#u64)).val = H1n + 3072 := by
      rw [peAF_valA (by rw [vH1]; norm_num) (by omega), vH1, i30]
    exact zeroR P v (by omega) (by omega) (by omega) (by omega)
  exact map_high_ok (curThreadR P) (checkHighR P) (by rw [base]; exact lt_irrefl _)
    (by rw [topv]; scalar_tac) (lookupHi P) w1

theorem eptGeom40 : ept.geom 40#u64 =
    ok { ipa_bits := 40#u64, top_shift := 30#u64, top_mask := 1023#u64, levels := 3#u64 } := by
  unfold ept.geom
  rw [if_pos (by decide)]

/-- The Stage-2 root's slot for `ipa`. -/
theorem eptTop (ipa i : U64) (h : (idxME ipa 30#u64 10) = i) :
    ept.entry_addr (bwv S2n) ipa 30#u64 1023#u64 = ok (peAF (bwv S2n) i) := by
  rw [ept_entry_addrE (k := 10) _ _ _ _ (by simp) (by simp), h]

theorem lookupS2pt (P : BootLay1 kb ib nc) :
    ept.lookup_slot bst (SR IPApt) (bwv S2n) IPApt 40#u64 =
      ok { slot := peAF (bwv S2n) 1#u64, shift := 30#u64 } := by
  have i1 : idxME IPApt 30#u64 10 = 1#u64 := by apply UScalar.eq_of_val_eq; rfl
  have w : bL.mem (SR IPApt) (peAF (bwv S2n) 1#u64) = 0#u64 := by
    have v : (peAF (bwv S2n) 1#u64).val = S2n + 8 := by
      rw [peAF_valA (by rw [vS2]; norm_num) (by decide), vS2]; rfl
    exact zeroR P v (by omega) (by omega) (by omega) (by omega)
  unfold ept.lookup_slot
  rw [eptGeom40, bind_ok]
  simp only []
  rw [eptTop _ _ i1, bind_ok]
  simp only [lift, bind_ok]
  rw [ept_lookup_loopE, show core.num.U64.wrapping_sub 3#u64 1#u64 = 2#u64 from rfl,
    loop_done (body_zero (by simp) (by decide) w), bind_ok]
  rfl

theorem lookupS2fr (P : BootLay1 kb ib nc) :
    ept.lookup_slot bst (SR IPAfr) (bwv S2n) IPAfr 40#u64 =
      ok { slot := peAF (bwv T2n) (idxA IPAfr 21#u64), shift := 21#u64 } := by
  have i0 : idxME IPAfr 30#u64 10 = 0#u64 := by apply UScalar.eq_of_val_eq; rfl
  have i21 : (idxA IPAfr 21#u64).val = 1 := by rw [idxA_val]; rfl
  have w0 : bL.mem (SR IPAfr) (peAF (bwv S2n) 0#u64) = bwv (tabE T2n) := by
    have v : (peAF (bwv S2n) 0#u64).val = S2n := by
      rw [peAF_valA (by rw [vS2]; norm_num) (by decide), vS2]; rfl
    rw [memR_vs P (by omega) (Or.inr (by omega)) (by show (peAF (bwv S2n) 0#u64).val % 8 = 0; rw [v])]
    exact w1vM_s2e v
  have w1 : bL.mem (SR IPAfr) (peAF (bwv T2n) (idxA IPAfr 21#u64)) = 0#u64 := by
    have v : (peAF (bwv T2n) (idxA IPAfr 21#u64)).val = T2n + 8 := by
      rw [peAF_valA (by rw [vT2]; norm_num) (by omega), vT2, i21]
    exact zeroR P v (by omega) (by omega) (by omega) (by omega)
  unfold ept.lookup_slot
  rw [eptGeom40, bind_ok]
  simp only []
  rw [eptTop _ _ i0, bind_ok]
  simp only [lift, bind_ok]
  rw [ept_lookup_loopE, show core.num.U64.wrapping_sub 3#u64 1#u64 = 2#u64 from rfl,
    loop_cont (body_tab (t := T2n) (lv1 := 1#u64) (sh1 := 21#u64) (Or.inl rfl) (by simp) (by decide) w0
      (by rfl) (by rfl) (by simp)),
    loop_done (body_zero (by simp) (by decide) w1), bind_ok]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem ipaLimit40 : ept.ipa_limit 40#u64 = ok 1099511627775#u64 := by
  unfold ept.ipa_limit
  have s40 : (1#u64 <<< 40#u64 : Result U64) = ok 1099511627776#u64 := rfl
  rw [eptGeom40, bind_ok]
  show (1#u64 <<< 40#u64 >>= fun i => ok (core.num.U64.wrapping_sub i 1#u64)) = _
  rw [s40]
  refine (bind_tc_ok _ _).trans ?_
  rfl

/-- **`ptMapS2`'s run.** -/
theorem ptMapS2R (P : BootLay1 kb ib nc) {A : Type} (ar : machine.Arch A) (a : A) (hA : P0.ArchTotal ar)
    (hI : ar.s2_ipa_bits a = ok 40#u64) :
    ∃ s3 a3, ept.map_table bst ar (SR IPApt) a (bwv S2n) 2#u64 IPApt (bwv UPn) (rsV (53 + nc + 3)) =
      ok (core.result.Result.Ok (), s3, a3) := by
  have hS := LawfulStore.total (st := bst)
  have dv : ept.D_VALID = ok 1#u64 := eq_of_spec_fd P0.Consts.ept.D_VALID.spec
  have ne1 : ¬ (30#u64 : U64) = ept.PAGE_BITS := by simp [ept.PAGE_BITS]
  have w : bL.mem (SR IPApt) (peAF (bwv S2n) 1#u64) = 0#u64 := by
    have v : (peAF (bwv S2n) 1#u64).val = S2n + 8 := by
      rw [peAF_valA (by rw [vS2]; norm_num) (by decide), vS2]; rfl
    exact zeroR P v (by omega) (by omega) (by omega) (by omega)
  have z : (0#u64 &&& 1#u64) = 0#u64 := rfl
  suffices h : ept.map_table bst ar (SR IPApt) a (bwv S2n) 2#u64 IPApt (bwv UPn) (rsV (53 + nc + 3))
      ⦃ x => x.1 = core.result.Result.Ok () ⦄ by
    obtain ⟨⟨c, s3, a3⟩, e, hc⟩ := spec_exists_u h
    exact ⟨s3, a3, by rw [e]; simp only at hc; rw [hc]⟩
  unfold ept.map_table
  rw [hI, bind_ok, ipaLimit40, bind_ok, if_neg (by scalar_tac), lookupS2pt P, bind_ok]
  simp only []
  rw [if_neg ne1, bL.read_eq, bind_ok, w, dv, bind_ok]
  simp only [lift, bind_ok, z]
  rw [if_neg (by simp)]
  step*

/-- **`frameMapS2`'s run**: the `Large` frame maps at the shift-21 table. -/
theorem frameMapS2R (P : BootLay1 kb ib nc) {A : Type} (ar : machine.Arch A) (a : A) (hA : P0.ArchTotal ar)
    (hI : ar.s2_ipa_bits a = ok 40#u64) (attr : U64) :
    ∃ s3 a3, ept.map_frame bst ar (SR IPAfr) a (bwv S2n) 2#u64 IPAfr 3#u64 attr (bwv FRn) .Large 3#u64 false 0#u64
      0#u64 (rsV (53 + nc + 4)) = ok (core.result.Result.Ok (), s3, a3) := by
  have hS := LawfulStore.total (st := bst)
  suffices h : ept.map_frame bst ar (SR IPAfr) a (bwv S2n) 2#u64 IPAfr 3#u64 attr (bwv FRn) .Large 3#u64 false 0#u64
      0#u64 (rsV (53 + nc + 4)) ⦃ x => x.1 = core.result.Result.Ok () ⦄ by
    obtain ⟨⟨c, s3, a3⟩, e, hc⟩ := spec_exists_u h
    exact ⟨s3, a3, by rw [e]; simp only at hc; rw [hc]⟩
  unfold ept.map_frame
  have sh : capability.FrameSize.bits .Large = ok 21#u64 := rfl
  have pw : (1#u64 <<< (21#u64 &&& 63#u64) : Result U64) = ok 2097152#u64 := by rfl
  rw [sh, bind_ok, hI, bind_ok]
  simp only [lift, bind_ok]
  rw [pw, bind_ok]
  rw [if_neg (show ¬ (IPAfr &&& core.num.U64.wrapping_sub 2097152#u64 1#u64) != 0#u64 by decide),
    if_neg (show ¬ (0#u64 : U64) != 0#u64 by decide), bind_ok, ipaLimit40, bind_ok,
    if_neg (show ¬ core.num.U64.wrapping_add IPAfr (core.num.U64.wrapping_sub 2097152#u64 1#u64) >
      1099511627775#u64 by decide),
    if_neg (show ¬ core.num.U64.wrapping_add IPAfr (core.num.U64.wrapping_sub 2097152#u64 1#u64) <
      IPAfr by decide), lookupS2fr P, bind_ok]
  simp only []
  rw [if_neg (show ¬ (21#u64 : U64) != 21#u64 by decide)]
  step*

/-- **`ptUnmapT2`'s finality run** (`hf`): the table cap has no CDT neighbour. -/
theorem finalT2R (P : BootLay1 kb ib nc) (v0 : U64) :
    cdt.is_final_capability bst (SR v0) (rsV (53 + nc + 2)) = ok true := by
  have hkb := P.kbR
  have h128 := P.w0.nc128
  have xv : (rsV (53 + nc + 2)).val = newLo nc + 64 := by rw [rsV_val (by omega)]; omega
  have word : ∀ o : U64, o.val < 32 → bL.mem (SR v0) (wa (rsV (53 + nc + 2)) o) = newSlotW (64 + o.val) := by
    intro o ho
    have v : (wa (rsV (53 + nc + 2)) o).val = newLo nc + (32 * 2 + o.val) := by
      rw [wadd_val (by omega)]; omega
    rw [memR_keep (by omega) (by omega), memV_new (k := 2) (by omega) ho v]
  have prev : obj.Slot.prev bst (rsV (53 + nc + 2)) (SR v0) = ok 0#u64 := by
    rw [slot_prev_eq, word 16#u64 (by simp)]; rfl
  have next : obj.Slot.next bst (rsV (53 + nc + 2)) (SR v0) = ok 0#u64 := by
    have nw : obj.Slot.next_word bst (rsV (53 + nc + 2)) (SR v0) = ok (bwv (3 * P48n)) := by
      unfold obj.Slot.next_word
      have e : (layout.cte.NEXT : U64) = 24#u64 := by simp [layout.cte.NEXT]
      simp only [lift, bind_ok, e, bL.read_eq]
      rw [word 24#u64 (by simp)]; rfl
    unfold obj.Slot.next
    rw [nw, bind_ok]
    have m : (obj.MDB_PTR_MASK : U64) = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
    unfold obj.sext48
    simp only [lift, bind_ok, m]
    rw [show (bwv (3 * P48n) &&& 281474976710655#u64) = 0#u64 from rfl,
      show (0#u64 &&& 140737488355328#u64) = 0#u64 from rfl, if_neg (by decide)]
    simp only [bind_ok]
  unfold cdt.is_final_capability
  rw [capA_eq (st := bst), bind_ok]
  unfold cdt.is_final_capability_with_cap
  rw [prev, bind_ok]
  simp only [obj.Slot.is_null, decide_true, bind_ok, ↓reduceIte, Bool.false_eq_true, next]

end runs

end

end Fl4ProofsA64.P3.Wit
