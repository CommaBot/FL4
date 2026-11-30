/-
P1 (aarch64, A64-Boot gen 6, Architect ruling 11:25Z item 1): **P1's syscall-level bundle `SysL` at the idle-only
boot witness `w0`** (`BootWit`'s `bootS`, heap `bootH`, slot set `bootOS` with the IRQ-node slots).

Every `w0` slot (idle TCB slots, IRQ-node slots) is `Null` with zero `PREV` / `NEXT` words, so the MDB part is the
empty ghost (`MdbST.empty`: `MdbLk` / `RngOneA64` / `KindA` / `NullLk` / `ClsA` / `MdbOK` / `UtInvA` over `[]`), and
so are the cap-indexed facts (`CapInv.empty`, `BufInv.empty`, `EptSlot.empty`, …). The heap facts:
* **`LiveNamed`** over the idle area `[ib, ib + 8192·nc)`: every object off it is a globals tile (`other 6`), never
  live (`boot_liveNamed`);
* **`ValidReplies`**: no reply object, every idle SC's `REPLY` word zero;
* **`A64Layout`**: `H 0 = none`, the block does not wrap, the idle thread (core 0's) and its SC in the idle area, no
  slot over a low state-block word (`boot_kslo`);
* **`IpcAl`**: every idle TCB's `IPC_BUFFER` word is zero.

* **`boot_sysL`**: `SysL bst (bootH …) Cs (bootOS …) ib (ib + 8192·nc) (bootS …)`, any `Cs`.
* **`boot_mdbST`** (with `TreeA` over the empty ghost, `boot_treeA`): the MDB tree facts at `w0`.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootBxi
import Fl4ProofsA64.P1.MdbLiveC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt : U64} {nc : Nat}

/-- A live object is a TCB, endpoint, notification, reply or SC of the heap. -/
theorem liveQ_kind {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {s : S}
    {q : U64} (h : LiveQ st H Cs s q) :
    H q = some .tcb ∨ H q = some .ep ∨ H q = some .ntfn ∨ H q = some .reply ∨ ∃ z, H q = some (.sc z) := by
  rcases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

/-- An `other` object is never live. -/
theorem liveQ_other {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {s : S}
    {q : U64} {z : Nat} (hq : H q = some (.other z)) (h : LiveQ st H Cs s q) : False := by
  rcases liveQ_kind h with e | e | e | e | ⟨_, e⟩ <;> rw [hq] at e <;> cases e

section w0
variable (P : BootLay kb ib nc)
include P

/-- The `w0` slots' link words (`PREV`, `NEXT`) are zero. -/
theorem boot_lk0 : ∀ x ∈ bootOS kb ib nc, bL.mem (bootS kb ib nc r now mt) (wa x 16#u64) = 0#u64 ∧
    bL.mem (bootS kb ib nc r now mt) (wa x 24#u64) = 0#u64 := by
  intro x hx
  have hw := P.ibw
  have hk := P.kbw
  have hA := P.apart
  show bootM kb ib nc r now mt (wa x 16#u64) = 0#u64 ∧ bootM kb ib nc r now mt (wa x 24#u64) = 0#u64
  rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
  · have v16 : (wa x 16#u64).val = ib.val + c * 8192 + (i.val * 32 + 16) := by
      rw [wa_lit (n := 16) (by simp) (by omega)]; omega
    have v24 : (wa x 24#u64).val = ib.val + c * 8192 + (i.val * 32 + 24) := by
      rw [wa_lit (n := 24) (by simp) (by omega)]; omega
    rw [tcbV P hc (by omega) v16, tcbV P hc (by omega) v24]
    exact ⟨tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · have v16 : (wa x 16#u64).val = kb.val + (43232 + 32 * j.val + 16) := by
      rw [wa_lit (n := 16) (by simp) (by omega)]; omega
    have v24 : (wa x 24#u64).val = kb.val + (43232 + 32 * j.val + 24) := by
      rw [wa_lit (n := 24) (by simp) (by omega)]; omega
    exact ⟨bootM_irqZ P (by omega) (by omega) v16, bootM_irqZ P (by omega) (by omega) v24⟩

/-- No `w0` slot is the null address. -/
theorem boot_os0 : ∀ y ∈ bootOS kb ib nc, y ≠ 0#u64 := by
  intro y hy e
  have := P.ib0
  have := P.kb0
  rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨j, hj, -, ey⟩ <;> (rw [e, w0c] at ey; omega)

/-- **The MDB facts and the tree at `w0`** (over the empty ghost). -/
theorem boot_mdbST : MdbST bst (bootOS kb ib nc) (bootS kb ib nc r now mt) :=
  MdbST.empty (boot_os0 P) (boot_null P) (boot_lk0 P)

/-- **`TreeA` at `w0`** over the empty ghost and parent map. -/
theorem boot_treeA : TreeA bst (bootOS kb ib nc) [] (fun _ => none) (bootS kb ib nc r now mt) :=
  TreeA.empty (boot_null P)

/-- The idle thread of `w0` (core 0's). -/
theorem boot_idleV : (bL.idleW (bootS kb ib nc r now mt)).val = ib.val := by
  have e : bL.idleW (bootS kb ib nc r now mt) = bwv (ib.val + (0#u64 : U64).val * 8192) := by
    show bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.IDLE_THREAD) = _
    exact node_t P (zero_cs P) idle8 (Or.inr (Or.inl rfl))
  rw [e, idT_v P (zero_cv P), w0c]; omega

/-- The idle thread's SC lies in the idle area. -/
theorem boot_idleScV : (bL.mem (bootS kb ib nc r now mt) (scA (bL.idleW (bootS kb ib nc r now mt)))).val =
    ib.val + 4096 := by
  obtain ⟨c, hc, e, h⟩ := sc_of (r := r) (now := now) (mt := mt) P (idle_mem P)
  rw [boot_idleV P] at e
  have hc0 : c = 0 := by omega
  subst hc0
  rw [h, idS_v P hc]

/-- `w0`'s heap has nothing at the null address. -/
theorem boot_h0 : bootH kb ib nc 0#u64 = none := by
  cases h : bootH kb ib nc 0#u64 with
  | none => rfl
  | some k =>
    exfalso
    have := P.ib0
    have := P.kb0
    rcases bootH_pos P h with ⟨-, -, -, h1, -⟩ | ⟨c, hc, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> (rw [w0c] at *; omega)

/-- No `w0` slot covers a low state-block word. -/
theorem boot_kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ bootOS kb ib nc,
    ¬ (y.val ≤ (wa (bL.ksb (bootS kb ib nc r now mt)) o).val ∧
      (wa (bL.ksb (bootS kb ib nc r now mt)) o).val < y.val + 32) := by
  intro o ho y hy ⟨g1, g2⟩
  have hk := P.kbw
  have hA := P.apart
  have hw := P.ibw
  have hv : (wa (bL.ksb (bootS kb ib nc r now mt)) o).val = kb.val + o.val := wadd_val (x := kb) (by omega)
  rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega

/-- **`LiveNamed` at `w0`** over the idle area: every object off it is a globals tile, never live. -/
theorem boot_liveNamed (Cs : Set U64) :
    LiveNamed bst (bootH kb ib nc) Cs (bootOS kb ib nc) ib.val (ib.val + nc * 8192) (bootS kb ib nc r now mt) := by
  intro q k hq hl hn
  exfalso
  rcases bootH_pos P hq with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e, -⟩ | ⟨e, -⟩⟩
  · exact liveQ_other hq hl
  · exact hn ⟨by omega, by omega⟩
  · exact hn ⟨by omega, by omega⟩

/-- **`ValidReplies` at `w0`**: no reply, every SC's reply stack empty. -/
theorem boot_validReplies : ValidReplies bst (bootH kb ib nc) (bootS kb ib nc r now mt) :=
  ValidReplies.empty (fun _ h => noRp P h) (fun _ hp => m_scReply P hp)

/-- **`A64Layout` at `w0`** over the idle area. -/
theorem boot_a64Layout :
    A64Layout bst (bootH kb ib nc) (bootOS kb ib nc) ib.val (ib.val + nc * 8192) (bootS kb ib nc r now mt) := by
  have := P.nc0
  refine A64Layout.empty (boot_h0 P) P.kbw ?_ ?_ (boot_null P) (boot_kslo P)
  · rw [boot_idleV P]; omega
  · rw [boot_idleScV P]; omega

/-- **`IpcAl` at `w0`**: every idle TCB's `IPC_BUFFER` word is zero. -/
theorem boot_ipcAl : IpcAl bst (bootH kb ib nc) (bootS kb ib nc r now mt) := by
  intro t ht
  rw [show bL.mem (bootS kb ib nc r now mt) (ibWordA t) = 0#u64 from
    tz P ht (K := 3512#u64) (k := 3512) (by simp) (by omega) (by unfold TZ; decide)]
  rfl

/-- **`SysZ` at `w0`** (every slot `Null`). -/
theorem boot_sysZ (Cs : Set U64) : SysZ bst (bootH kb ib nc) Cs (bootOS kb ib nc) (bootS kb ib nc r now mt) :=
  have h := boot_null (r := r) (now := now) (mt := mt) P
  ⟨⟨⟨boot_mdbST P, UtRev.empty h, ValidUntypedA.empty h, UtZeroA.empty h, CoverA.empty h⟩, ZombiesFinal.empty h,
    KsOffA.empty h⟩, FrameOK.empty h, CoverZ.empty h, UtRV.empty h⟩

/-- **`SysL` at `w0`** (module docstring), for any core set `Cs`, over the idle area `[ib, ib + 8192·nc)`. -/
theorem boot_sysL (Cs : Set U64) :
    SysL bst (bootH kb ib nc) Cs (bootOS kb ib nc) ib.val (ib.val + nc * 8192) (bootS kb ib nc r now mt) :=
  have h := boot_null (r := r) (now := now) (mt := mt) P
  ⟨boot_sysZ P Cs, boot_liveNamed P Cs, boot_validReplies P, boot_a64Layout P, (BufInv.empty h).cn,
    (BufInv.empty h).bh, CapInv.empty (IdP.null _ _) h, CapInv.empty (ScCapP.null _) h,
    CapInv.empty (CtOffP.null _) h, CapInv.empty (FrOffP.null _ _ _) h, EptSlot.empty h, boot_ipcAl P⟩

end w0

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
