/-
P1 (aarch64, A64-Boot gen 7, Architect ruling 12:15Z item 1): **P1's syscall-level bundle `SysL` at the
post-`create_root_task` witness `w1`** (`BootW1`), over its heap `w1H`, its slot set `w1OS` (idle TCB slots, IRQ-node
slots, root TCB slots, root CNode slots), the cores `bootCs nc` and the idle area `[ib, ib + 8192·nc)`.

The MDB part is gen 6's (`BootMdb1`: `w1_mdbST`); `FrameOK` is `BootW1Items`' `w1_frameOK`, `FrOff` is `BootEpB`'s
`w1_frOff`. The rest, by what `w1` holds:
* **the caps** (`RootK`, `w1_capK`): no `Zombie`, no `IoPort` cap; the only thread cap names the root TCB, the only
  CNode caps the root CNode (radix 13), the only SC cap the root SC. So `ZombiesFinal` (`w1_zf`), `CnOmega`
  (`w1_cnOmega`: the root CNode is an `other 18` object), `CapInv IdP` (`w1_idP`: the idle thread and its SC lie
  below the root task), `CapInv ScCapP` (`w1_scCap`), `CtOff` (`w1_ctOff`: the root CNode's slots lie above the
  state block, so off the IRQ node);
* **the one untyped** (`Untyped (UT, 20, 0, false)` in root slot `52 + nc`): `UtRev` (`w1_utRev`: its `NEXT` word is
  `REVOCABLE | FIRST_BADGED`), `ValidUntypedA` / `UtRV` (no heap object meets `[UT, UT + 2^20)`, `w1H_offUT`),
  `UtZeroA` (its memory is zero), `KsOffA` (the state block and the nodes lie below the root task);
* **coverage** (`w1_coverZ`, `CoverZ`, hence `CoverA`): every non-null root CNode slot lies in the CNode cap's range
  (slot 2), every non-null root TCB slot in the thread cap's (slot 1); the other slots are `Null`;
* **`LiveNamed`** (`w1_liveNamed`, any `Cs`): off the idle area the only possibly live objects are the root TCB, named
  by slot 1, and the root SC, named by slot 14 (everything else is an `other` object);
* **`ValidReplies`**: no reply object, every SC's `REPLY` word zero (`m1_scReply`);
* **`A64Layout`** (`w1_a64Layout`): the idle thread and its SC are `w0`'s, the untyped lies above the idle area;
* **`BufHold`** / **`EptSlot`**: the root TCB's `BUFFER` slot holds the derived IPC-buffer cap (a non-device frame),
  its `SLOT_EPT` slot is `Null`, and no root CNode slot is a TCB's buffer or EPT slot;
* **`IpcAl`**: the idle TCBs' `IPC_BUFFER` words are zero, the root TCB's is `0x401000`.

* **`w1_sysZ`**: `SysZ bst (w1H …) (bootCs nc) (w1OS …) (w1S …)`.
* **`w1_sysL`**: `SysL bst (w1H …) (bootCs nc) (w1OS …) ib (ib + 8192·nc) (w1S …)`.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootMdb1
import Fl4ProofsA64.P2.BootEpB
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

/-! ## The root caps by kind -/

/-- **What the root task's caps name** (module docstring). -/
structure RootK (c : capability.Cap) : Prop where
  nz : ∀ p t n, c ≠ .Zombie p t n
  io : ∀ f l o, c ≠ .IoPort f l o
  th : ∀ p, c = .Thread p → p = bwv RTb
  cn : ∀ p r g b, c = .CNode p r g b → p = bwv RRb ∧ r = 13#u64
  sc : ∀ p z, c = .SchedContext p z → p = bwv SCb

/-- `RootK` of a concrete cap. -/
macro "rkt" : tactic => `(tactic|
  (refine ⟨fun p t n h => ?_, fun f l o h => ?_, fun p h => ?_, fun p r g b h => ?_, fun p z h => ?_⟩ <;>
    first
    | (cases h; done)
    | (cases h; exact rfl)
    | (cases h; exact ⟨rfl, rfl⟩)))

set_option maxHeartbeats 4000000 in
/-- **Every root CNode slot's cap is `RootK`.** -/
theorem rootK_of (nc i : Nat) : RootK (capOf nc i) := by
  capsplit rkt

theorem rootK_null : RootK .Null := by rkt

theorem rootK_buf : RootK bufC := by rkt

theorem cap1 {nc : Nat} : capOf nc 1 = .Thread (bwv RTb) := by rw [capOf_lo (by omega)]; rfl
theorem cap14 {nc : Nat} : capOf nc 14 = .SchedContext (bwv SCb) 7#u64 := by rw [capOf_lo (by omega)]; rfl

/-- A slot index's value, any index. -/
theorem slotIdx_valG {t i : U64} (h : t.val + 32 * i.val + 32 ≤ 2 ^ 64) : (slotIdx t i).val = t.val + 32 * i.val := by
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A cap covering slot `y` from its base, size and kind. -/
theorem covBy_ofA {c : capability.Cap} {p y : U64} {n N : Nat} (hp : ptrA c = p) (hs : (sizeA c).val = n)
    (hN : 2 ^ n = N) (h64 : n < 64) (hw : p.val + N ≤ 2 ^ 64) (hph : physA c = true) (hu : isUtA c = false)
    (h1 : p.val ≤ y.val) (h2 : y.val + 32 ≤ p.val + N) : CovBy c y := by
  have hm := mskA_val (b := sizeA c) (by omega)
  rw [hs, hN] at hm
  have h1' : 1 ≤ N := hN ▸ Nat.one_le_two_pow
  refine ⟨hph, hu, ?_, ?_⟩
  · unfold baseA; rw [hp]; exact h1
  · unfold topA; rw [hp, wadd_val (by rw [hm]; omega), hm]; omega

theorem ts0v : (ts 0#u64).val = RTb := by rw [ts_val (by simp)]; simp
theorem ts1v : (ts 1#u64).val = RTb + 32 := by rw [ts_val (by simp)]; simp
theorem ts2v : (ts 2#u64).val = RTb + 64 := by rw [ts_val (by simp)]; simp

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H1" => w1H kb ib nc
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

/-- **Every `w1` slot's cap is `RootK`.** -/
theorem w1_capK {y : U64} (hy : y ∈ OS1) : RootK (capA bst S1 y) := by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact rootK_null
  · exact rootK_of nc i
  · exact rootK_of nc 2
  · exact rootK_of nc 3
  · exact rootK_buf
  · exact rootK_null

/-- The idle thread of `w1` (`w0`'s, core 0's). -/
theorem w1_idleV : (bL.idleW S1).val = ib.val := by rw [idle1 P]; exact boot_idleV P.w0

/-- The idle thread's SC (`w0`'s). -/
theorem w1_idleScV : (bL.mem S1 (scA (bL.idleW S1))).val = ib.val + 4096 := by
  have e : bL.mem S1 (scA (bL.idleW S1)) = bL.mem S0 (scA (bL.idleW S0)) := by
    rw [idle1 P]; exact w1_tI P (idle_mem P.w0) (K := 3464#u64) (by simp) (fun _ => by simp)
  rw [e]; exact boot_idleScV P.w0

/-- A `w1` TCB: an idle one (below the root task) or the root TCB. -/
theorem w1_tcbV {t : U64} (ht : t ∈ (H1).tcbs) : t.val + 4096 ≤ RRb ∨ t.val = RTb := by
  rcases w1T P ht with h | rfl
  · obtain ⟨c, hc, e⟩ := bootH_tcbs h
    have := P.ibR
    left
    have : (c + 1) * 8192 ≤ nc * 8192 := Nat.mul_le_mul_right _ hc
    omega
  · exact Or.inr vRT

/-- **No `w1` object meets the RAM untyped's region.** -/
theorem w1H_offUT {q : U64} {k : HKind} (h : H1 q = some k) : q.val + 2 ^ k.bits ≤ UTb ∨ UTb + 1048576 ≤ q.val := by
  rcases w1H_pos P h with ⟨-, g⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · left; omega
  all_goals (simp only [HKind.bits, bw_two18, bw_two12, bw_two7]; omega)

/-! ## `SysZ` -/

/-- **`UtRev` at `w1`**: the RAM untyped's slot has `NEXT = REVOCABLE | FIRST_BADGED`. -/
theorem w1_utRev : UtRev bst OS1 S1 := by
  intro u hu hut
  obtain ⟨p, b, i, d, h⟩ : ∃ p b i d, capA bst S1 u = .Untyped p b i d := by
    cases hc : capA bst S1 u <;> rw [hc] at hut <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hut
  obtain ⟨rfl, -⟩ := w1_ut P hu h
  have h128 := P.w0.nc128
  rw [cap_root P (i := 52 + nc) (by omega) (rs_val (by omega))] at h
  obtain ⟨-, h0⟩ := capOf_ne (nc := nc) (i := 52 + nc) (by rw [h]; exact fun e => by cases e)
  rw [revocable_eqA, rs_md P (i := 52 + nc) (by omega) (k := 24) rfl (by omega) (by omega)]
  unfold mdbR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hb : ((bwv (3 * P48b) &&& RVB) != 0#u64) = true := by decide
  rw [hb]

/-- **`ValidUntypedA` at `w1`.** -/
theorem w1_vu : ValidUntypedA bst H1 OS1 S1 := by
  intro u hu p b i h q k hq
  obtain ⟨-, rfl, rfl, rfl, -⟩ := w1_ut P hu h
  have := w1H_offUT P hq
  rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl, show (0#u64 : U64).val = 0 from rfl]
  omega

/-- **`UtZeroA` at `w1`**: the RAM untyped's memory is zero. -/
theorem w1_uz : UtZeroA bst OS1 S1 := by
  intro u hu p b i h a _ h1 h2
  obtain ⟨-, rfl, rfl, rfl, -⟩ := w1_ut P hu h
  rw [vUT, show (0#u64 : U64).val = 0 from rfl] at h1
  rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl] at h2
  have := P.kbR; have := P.ibR; have := P.w0.nc0
  by_cases hal : Aligned a
  swap; exact BS.m_un _ hal
  show (w1S kb ib nc r now mt sl uw).m a = 0#u64
  rw [w1S_m hal]
  unfold w1M bootM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-- **`ZombiesFinal` at `w1`** (no `Zombie`). -/
theorem w1_zf : ZombiesFinal bst OS1 S1 := fun _ hz p t n h => absurd h ((w1_capK P hz).nz p t n)

/-- **`KsOffA` at `w1`**: the state block and the nodes lie below the root task. -/
theorem w1_ksOff : KsOffA bst (bootCs nc) OS1 S1 := by
  intro u hu p b i h
  obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hu h
  have := P.kbR; have := P.w0.nc128
  refine ⟨fun c hc => Or.inl ?_, Or.inl ?_⟩
  · have hc' : c.val < nc := hc
    show kb.val + 223488 + c.val * 4288 + 4288 ≤ (bwv UTb).val
    rw [vUT]; omega
  · show kb.val + 788736 ≤ (bwv UTb).val
    rw [vUT]; omega

/-- A root TCB slot `k < 7` is covered by the thread cap of root slot 1. -/
theorem cov_ts {k : U64} (hk : k.val < 7) : ∃ z ∈ OS1, CovZ (capA bst S1 z) (ts k) := by
  have hv := ts_val hk
  refine ⟨rs 1, slot_os (by omega), ?_⟩
  rw [cap_root P (i := 1) (by omega) (rs_val (by omega)), cap1]
  exact ⟨covBy_ofA (ptrA_of rfl) (sz_th _) bw_two12 (by omega) (by rw [vRT]; norm_num) (physA_of rfl) rfl
      (by rw [vRT, hv]; omega) (by rw [vRT, hv]; omega), (fun _ _ _ e => by cases e),
    Or.inr (Or.inl ⟨_, rfl, by rw [vRT, hv]; omega⟩)⟩

/-- **`CoverZ` at `w1`**: root CNode slots by the CNode cap (slot 2), root TCB slots by the thread cap (slot 1). -/
theorem w1_coverZ : CoverZ bst OS1 S1 := by
  intro y hy _ hn
  rcases w1_capS P hy with h | ⟨i, hi, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨i, -, -, rfl, h⟩
  · exact absurd h hn
  · have hv := rs_val hi
    refine ⟨rs 2, slot_os (by omega), ?_⟩
    rw [cap_root P (i := 2) (by omega) (rs_val (by omega)), cap2]
    exact ⟨covBy_ofA (ptrA_of rfl) (sz_cn _ _ _) bw_two18 (by omega) (by rw [vRR]; norm_num) (physA_of rfl) rfl
        (by rw [vRR, hv]; omega) (by rw [vRR, hv]; omega), (fun _ _ _ e => by cases e),
      Or.inl ⟨_, _, _, _, rfl⟩⟩
  · exact cov_ts P (by simp)
  · exact cov_ts P (by simp)
  · exact cov_ts P (by simp)
  · exact absurd h hn

/-- **`UtRV` at `w1`**: the RAM untyped is aligned, of 20 bits, and no heap object meets it. -/
theorem w1_utRV : UtRV bst H1 OS1 S1 := by
  intro y hy p sb fi dev h
  obtain ⟨-, rfl, rfl, -, rfl⟩ := w1_ut P hy h
  rw [vUT, show (2 : Nat) ^ (20#u64 : U64).val = 1048576 from rfl]
  refine ⟨⟨by norm_num, by decide, by decide⟩, fun _ q k hq hm => ?_⟩
  exfalso
  have := w1H_offUT P hq
  unfold MeetsR at hm
  omega

/-- **`SysZ` at `w1`.** -/
theorem w1_sysZ : SysZ bst H1 (bootCs nc) OS1 S1 :=
  ⟨⟨⟨w1_mdbST P, w1_utRev P, w1_vu P, w1_uz P, (w1_coverZ P).toA⟩, w1_zf P, w1_ksOff P⟩, w1_frameOK P,
    w1_coverZ P, w1_utRV P⟩

/-! ## Liveness, replies, layout -/

/-- **`LiveNamed` at `w1`** over the idle area: off it, the root TCB (slot 1) and the root SC (slot 14) are named,
everything else is an `other` object. -/
theorem w1_liveNamed (Cs : Set U64) : LiveNamed bst H1 Cs OS1 ib.val (ib.val + nc * 8192) S1 := by
  intro q k hq hl hn
  have := P.kbR; have := P.ibR
  rcases w1H_pos P hq with ⟨g, -⟩ | ⟨-, rfl⟩ | ⟨e, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ | ⟨e, rfl⟩ | ⟨-, rfl⟩
  · rcases bootH_pos P.w0 g with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact (liveQ_other hq hl).elim
    · exact (hn ⟨by omega, by omega⟩).elim
    · exact (hn ⟨by omega, by omega⟩).elim
  · exact (liveQ_other hq hl).elim
  · obtain rfl := rtEq e
    refine ⟨rs 1, slot_os (by omega), ?_⟩
    rw [cap_root P (i := 1) (by omega) (rs_val (by omega)), cap1]
    have ep : ptrA (.Thread (bwv RTb)) = bwv RTb := ptrA_of rfl
    refine ⟨RngKeyA.thread _, by rw [ep], by rw [ep, vRT]; simp only [HKind.bits, bw_two12]; omega,
      by simp [kindA], rfl⟩
  · exact (liveQ_other hq hl).elim
  · obtain rfl : q = bwv SCb := UScalar.eq_of_val_eq (by rw [e, vSC])
    refine ⟨rs 14, slot_os (by omega), ?_⟩
    rw [cap_root P (i := 14) (by omega) (rs_val (by omega)), cap14]
    have ep : ptrA (.SchedContext (bwv SCb) 7#u64) = bwv SCb := ptrA_of rfl
    refine ⟨RngKeyA.sc _ _, by rw [ep], by rw [ep, vSC]; simp only [HKind.bits, bw_two7]; omega,
      by simp [kindA], rfl⟩
  · exact (liveQ_other hq hl).elim

/-- **`ValidReplies` at `w1`**: no reply, every SC's reply stack empty. -/
theorem w1_validReplies : ValidReplies bst H1 S1 :=
  ValidReplies.empty (fun _ h => noRp1 P h) (fun _ hc => m1_scReply P hc)

/-- **`A64Layout` at `w1`** over the idle area. -/
theorem w1_a64Layout : A64Layout bst H1 OS1 ib.val (ib.val + nc * 8192) S1 := by
  have := P.kbR; have := P.ibR; have := P.w0.nc0
  have hI := w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hS := w1_idleScV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  refine ⟨w1H_zero P, P.w0.kbw, by rw [hI]; omega, by rw [hS]; omega, fun u hu p b i h => ?_,
    fun u hu p b i h => ?_, fun o ho y hy ⟨g1, g2⟩ => ?_⟩
  · obtain ⟨-, rfl, rfl, -, -⟩ := w1_ut P hu h
    left; rw [vUT]; omega
  · obtain ⟨-, rfl, -, -, -⟩ := w1_ut P hu h
    rw [vUT]; norm_num
  · have hk := P.w0.kbw; have hA := P.w0.apart; have hw := P.w0.ibw
    have hv : (wa (bL.ksb S1) o).val = kb.val + o.val := wadd_val (x := kb) (by omega)
    rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨i, hi, -, ey⟩ | ⟨i, hi, ey⟩ | ⟨j, hj, -, ey⟩
    · have : (c + 1) * 8192 ≤ nc * 8192 := Nat.mul_le_mul_right _ hc
      omega
    all_goals omega

/-! ## The cap-local facts -/

/-- **`CnOmega` at `w1`**: the CNode caps name the root CNode, an `other 18` object; no `Zombie`. -/
theorem w1_cnOmega : CnOmega bst H1 OS1 S1 := fun y hy =>
  ⟨fun p r g b h => by
    obtain ⟨rfl, rfl⟩ := (w1_capK P hy).cn p r g b h
    rw [show (13#u64 : U64).val + 5 = 18 from rfl]; exact w1H_cn vRR,
   fun p t n h => absurd h ((w1_capK P hy).nz p t n)⟩

/-- **`BufHold` at `w1`**: the root TCB's `BUFFER` slot holds the IPC-buffer frame; the idle ones are `Null`. -/
theorem w1_bufHold : BufHold bst H1 OS1 S1 := by
  rintro x hx ⟨t, ht, rfl⟩
  have ht' := w1_tcbV P ht
  have hv : (sbWordA t).val = t.val + 64 := by rw [sbWordA_eq]; exact wa_lit (n := 64) (by simp) (by omega)
  rcases w1_capS P hx with h | ⟨i, hi, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, h⟩ | ⟨i, -, -, -, h⟩
  · rw [h]; exact Or.inl rfl
  · exfalso; have := congrArg UScalar.val e; rw [hv, rs_val hi] at this; omega
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts0v] at this; omega
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts1v] at this; omega
  · rw [h]; exact Or.inr ⟨_, _, _, _, _, _, _, rfl⟩
  · rw [h]; exact Or.inl rfl

/-- **`EptSlot` at `w1`**: no `w1` TCB's `SLOT_EPT` slot holds a cap. -/
theorem w1_ept : EptSlot bst H1 OS1 S1 := by
  rintro x hx ⟨t, ht, rfl⟩
  have ht' := w1_tcbV P ht
  have hv : (slotIdx t 5#u64).val = t.val + 160 := by
    rw [slotIdx_valG (by rw [show (5#u64 : U64).val = 5 by simp]; omega), show (5#u64 : U64).val = 5 by simp]
  rcases w1_capS P hx with h | ⟨i, hi, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨i, -, -, -, h⟩
  · rw [h]; exact EptCap.null
  · exfalso; have := congrArg UScalar.val e; rw [hv, rs_val hi] at this; omega
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts0v] at this; omega
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts1v] at this; omega
  · exfalso; have := congrArg UScalar.val e; rw [hv, ts2v] at this; omega
  · rw [h]; exact EptCap.null

/-- **`CapInv IdP` at `w1`**: the thread and SC caps name the root TCB and SC, above the idle area; no `IoPort`. -/
theorem w1_idP : CapInv bst (IdP (bL.idleW S1) (bL.mem S1 (scA (bL.idleW S1)))) OS1 S1 := by
  intro y hy
  have K : RootK (capA bst S1 y) := w1_capK P hy
  have hI := w1_idleV P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have hS := w1_idleScV P (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  have := P.ibR; have := P.w0.nc0
  refine ⟨fun e => ?_, fun z e => ?_, fun f l o e => K.io f l o e⟩
  · have := congrArg UScalar.val (K.th _ e); rw [hI, vRT] at this; omega
  · have := congrArg UScalar.val (K.sc _ _ e); rw [hS, vSC] at this; omega

/-- **`CapInv ScCapP` at `w1`**: the SC cap names the root SC. -/
theorem w1_scCap : CapInv bst (ScCapP (H1).scs) OS1 S1 := fun y hy p b e => by
  obtain rfl := (w1_capK P hy).sc p b e
  exact ⟨w1_rsc, fun h => by have := congrArg UScalar.val h; rw [vSC] at this; simp at this⟩

/-- **`CtOff` at `w1`**: the root CNode's slots lie above the state block, so off the IRQ node; no `Zombie`. -/
theorem w1_ctOff : CtOff bst (bL.ksb S1) OS1 S1 := fun y hy => by
  refine ⟨fun p r g b e i hi hisl => ?_, fun p t n e => absurd e ((w1_capK P hy).nz p t n)⟩
  obtain ⟨rfl, rfl⟩ := (w1_capK P hy).cn p r g b e
  have e13 : (2 : Nat) ^ ((13#u64 : U64).val % 64) = 8192 := by simp
  rw [e13] at hi
  obtain ⟨j, hj, ej⟩ := hisl
  change slotIdx (bwv RRb) i = irqSlotA kb j at ej
  have := P.kbR
  have v1 := slotIdx_valG (t := bwv RRb) (i := i) (by rw [vRR]; omega)
  have v2 := irqSlot_val P.w0.kbw hj
  have := congrArg UScalar.val ej
  rw [v1, v2, vRR] at this
  omega

/-- **`IpcAl` at `w1`**: the idle TCBs' `IPC_BUFFER` words are zero, the root TCB's is `0x401000`. -/
theorem w1_ipcAl : IpcAl bst H1 S1 := by
  intro t ht
  rcases w1T P ht with h | rfl
  · rw [show bL.mem S1 (ibWordA t) = 0#u64 from (w1_tI P h (K := 3512#u64) (by simp) (fun _ => by simp)).trans
      (tz P.w0 h (K := 3512#u64) (k := 3512) (by simp) (by omega) (by unfold TZ; decide))]
    rfl
  · rw [show bL.mem S1 (ibWordA (bwv RTb)) = bwv 4198400 from
      (w1_tR P (K := 3512#u64) (by simp)).trans (by simp [rtW]), wv (by norm_num)]

/-! ## The bundle -/

/-- **`SysL` at `w1`** (module docstring), at the cores `bootCs nc`, over the idle area `[ib, ib + 8192·nc)`. -/
theorem w1_sysL : SysL bst H1 (bootCs nc) OS1 ib.val (ib.val + nc * 8192) S1 :=
  ⟨w1_sysZ P, w1_liveNamed P _, w1_validReplies P, w1_a64Layout P, w1_cnOmega P, w1_bufHold P, w1_idP P,
    w1_scCap P, w1_ctOff P, Fl4ProofsA64.P2.BootEpB.w1_frOff P, w1_ept P, w1_ipcAl P⟩

end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
