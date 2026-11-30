/-
P1 (aarch64, gen 127): **ASIDControl MakePool, the region-drop half** (Architect ruling of gen 127, items 1–2, on
MdbDropR's `SysL.dropR`; crates/fl4-core/src/arch/aarch64/vspace.rs, `vspace.decode`'s `AsidControl` arm,
Funs.lean 24531–24600).

MakePool runs, from the decode's state `s0`: `ensure_no_children x` (the untyped in `extra[0]`), the target slot's
lookup and `ensure_empty_slot`, then `s1 = restart`, `s2 = set_cap x (Untyped ptr 12 4096 false)`,
`s3 = clear_free s2 ptr 4096`, `cdt.insert (AsidPool ptr base) x val`, `set_asid_table i ptr`.

* **`PoolDrop`** (record): the inputs of `SysL.dropR` at a state — the untyped slot's `SysPlace`, `BlkOK`, `SysL`,
  `SymL`, the region's `DropOK`, the current thread runnable, the slot's RAM untyped cap and its childlessness.
* **`SlotCov.slotW`**: a `SlotCov` slot (a slot of a CNode cap held by an `OS` slot, the ruled extra-slot case fact
  `hSC`) is a `CapSlotW` slot (its words are `Ω` words of the CNode's `other` object, off `Sg`): the extra slot's
  `SysPlace` (`SysPlace.atX`).
* **`sched.set_thread_state.poolDrop`** (item 1): the caller's restart from `s0` gives `PoolDrop` at `s1` (MdbLive's
  `DropOK.of_liveNamed` at `s0`, then MdbRstD's `DropOK.restart`; childlessness by MdbUtR's `UtDecP.restart` on
  MdbDropR's `UtDecP.ofDrop`; `SysL ∧ SymL ∧ BlkOK` by MdbIrqC's `restartS`; runnable by QueueInvoke's
  `restart_blk`), every `OS` slot and the state block's base kept.
* **`obj.Slot.set_cap.poolDropR`** (item 2): from `PoolDrop` at `s1`, `set_cap x (Untyped p sb n false)` with
  `n = 2^sb` (the untyped made full), then `clear_free p n`, gives `SysL ∧ SymL ∧ BlkOK` over `H.drop R` and `OffR`
  (MdbDropR's `SysL.dropR`: the writes by `set_cap.wrx`'s two words and QueueReset's `writesIn_zr'`, the kept caps by
  `capA_wr2_other` / MdbVUS's `OSKeep.clearR`, `UtZeroA` by MdbRstZ's `UtZeroA.lowerW` (free part empty) then
  `UtZeroA.zr`), with the slot's cap `Untyped p sb n false`, `x ∈ OffR` and every other `OffR` cap kept.

Named premises: none. Case facts: none new (`hSC` for `extra[0]` is the ruled one of `armLD7` / `armLD8`).
-/
import Fl4ProofsA64.P1.MdbSendC
import Fl4ProofsA64.P1.MdbAsidA
import Fl4ProofsA64.P1.MdbDropR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-- **MakePool's drop inputs at a state** (`SysL.dropR`'s premises at `s`, module docstring). -/
structure PoolDrop (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Rp Nt OS : Set U64) (ia ie : Nat)
    (s : S) (extra : Aeneas.Std.Array obj.Slot 3#usize) (x p sb fi : U64) : Prop where
  place : SysPlace st H Cs H.frame Rp Nt OS s extra x
  blk : ∃ Ac, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  sysl : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  drop : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s
  run : Runnable (L.mem s (stA (L.curW s)))
  cap : capA st s x = .Untyped p sb fi false
  nd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x

/-- **A `SlotCov` slot is a cap slot** (`CapSlotW`: aligned, its four words `Ω` words of the covering CNode's
`other` object, off `Sg`). -/
theorem SlotCov.slotW (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S} (B : SysL st H Cs OS ia ie s)
    {y : U64} (hy : y ∈ OS) (h : SlotCov st OS s y) : CapSlotW H.tcbs H.omega H.frame y := by
  obtain ⟨z, hz, p, r, g, b, hcz, i, hi, e⟩ := h
  have hcn : CnOP H (.CNode p r g b) := by rw [← hcz]; exact B.cn z hz
  have hp := hcn.1 p r g b rfl
  have ha := hH.align p _ hp
  have hf := hH.fits p _ hp
  have hl := hH.lt64 p _ hp
  simp only [HKind.bits] at ha hf hl
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  have hK : 2 ^ (r.val + 5) = 2 ^ r.val * 32 := by rw [pow_add]; norm_num
  have h1 : i.val * 32 < 2 ^ 64 := by omega
  have h2 : p.val + i.val * 32 < 2 ^ 64 := by omega
  have hv : y.val = p.val + i.val * 32 := by
    rw [e]; unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have h8 : 8 ∣ 2 ^ (r.val + 5) := by
    rw [show r.val + 5 = 3 + (r.val + 2) by omega, pow_add]; exact Dvd.intro _ rfl
  have hm8 := Nat.mod_mod_of_dvd p.val h8
  have hfy := hO.fit y hy
  refine ⟨hO.al0 hy, fun o ho h8o => Or.inr ⟨⟨?_, p, .other (r.val + 5), hp, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), ?_⟩, ?_⟩⟩
  · show (wa y o).val % 8 = 0
    rw [wv hfy ho, hv]; omega
  · refine ⟨?_, ?_⟩ <;> (try simp only [HKind.bits]) <;> rw [wv hfy ho, hv] <;> omega
  · rintro ⟨-, q, k, hq, hk, hin⟩
    have hb1 := hin.1; have hb2 := hin.2
    rw [wv hfy ho, hv] at hb1 hb2
    by_cases hqp : q = p
    · subst hqp
      rw [hp] at hq; cases hq
      rcases hk with h | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · have := Nat.one_le_two_pow (n := k.bits)
      have hpb : (HKind.other (r.val + 5)).bits = r.val + 5 := rfl
      rcases hH.disj p _ q k hp hq (Ne.symm hqp) with g | g <;> (try rw [hpb] at g) <;> omega

/-- **The extra slot's placement** (`SysPlace` at a `SlotCov` slot of `OS`). -/
theorem SysPlace.atX {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (hc : SlotCov st OS s x) : SysPlace st H Cs H.frame Rp Nt OS s extra x :=
  ⟨P.heap, P.os, P.win, P.ty, P.core0, P.ext, hx, SlotCov.slotW P.heap P.os B hx hc, P.wu⟩

/-- An `ok` result of a total program (QueueDecUt's `spec_exists_dut` at any universe). -/
theorem spec_existsU {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

set_option maxHeartbeats 1000000 in
/-- **Item 1: the caller's restart gives MakePool's drop inputs** (module docstring). -/
theorem sched.set_thread_state.poolDrop {s0 : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x p sb fi : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ())) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      PoolDrop st H Cs Rp Nt OS ia ie s1 extra x p sb fi ∧ OSKeep st OS s0 s1 ∧ L.ksb s1 = L.ksb s0 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have Px := P.atX B hx hxc
  have DK0 := DropOK.of_liveNamed D B.sys Px hcx B.ln B.vr B.ly he
  have R := UtDecP.ofDrop Px D.bxi.blk B.sys D.run hcx DK0
  have hct : L.curW s0 ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  obtain ⟨s1, e1, -⟩ := spec_existsU (P0.sched.set_thread_state.p0 st s0 (L.curW s0) sched.TS_RESTART hS)
  have h1 := sched.set_thread_state.restartS D P B Y
  have h2 := sched.set_thread_state.restart_blk (Es := ∅) s0 _ D.bxi.blk hct (runnable_ok D.run).1
    (runnable_ok D.run).2
  rw [e1, WP.spec_ok] at h1 h2
  rw [e1, WP.spec_ok]
  obtain ⟨hb1, k1, kb1, B1, Y1⟩ := h1
  obtain ⟨-, -, est, kt⟩ := h2
  obtain ⟨-, Q, Rq, q, -, w, hact, -, -, -, -, -, -, -, -, -, hnd1⟩ := R.restart e1 ⟨(), he⟩
  exact ⟨⟨Px.keepO k1 kb1, ⟨Ac, hb1⟩, B1, Y1, DK0.restart q w hact,
    by rw [kt.curW, est]; exact runnable_restart, by rw [k1.capA hx, hcx], hnd1⟩, k1, kb1⟩

set_option maxHeartbeats 2000000 in
/-- **Item 2: the untyped made full, its page cleared** (module docstring): `set_cap` then `clear_free` from
`PoolDrop` keep `SysL ∧ SymL ∧ BlkOK` over the dropped heap and `OffR`. -/
theorem obj.Slot.set_cap.poolDropR {s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {x p sb fi n : U64}
    (Dr : PoolDrop st H Cs Rp Nt OS ia ie s1 extra x p sb fi) (hn : n.val = 2 ^ sb.val) (hn8 : n.val % 8 = 0) :
    obj.Slot.set_cap st x s1 (.Untyped p sb n false) ⦃ s2 => st.clear_free s2 p n ⦃ s3 =>
      ∃ Ac', (SysL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s3 ∧
        SymL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs s3 ∧
        BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
          (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
          (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
          (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
          (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac' s3) ∧
      capA st s3 x = .Untyped p sb n false ∧ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS ∧
      WritesIn st s1 s3 (fun b => (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) ∧
      ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → capA st s3 y = capA st s1 y ⦄ ⦄ := by
  obtain ⟨P, ⟨Ac1, hb⟩, B, Y, DK, hrun, hcx, hnd⟩ := Dr
  have hH := P.heap
  have hO := P.os
  have hx := P.src
  have hO' : OSOK H.tcbs H.omega H.frame (OffR p.val (p.val + 2 ^ sb.val) OS) := hO.offR
  have F := DropF.of (UtDecP.ofDrop P hb B.sys hrun hcx DK) DK hnd
  have hxR : x ∈ OffR p.val (p.val + 2 ^ sb.val) OS := F.src
  obtain ⟨⟨-, -, hV, hZ, -⟩, -, -⟩ := B.sys.stz
  have wf : CapRt.EncWf (.Untyped p sb n false) := by
    have w := CapRt.decodeF_encWf (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv
    have e' : CapRt.decodeF (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv = .Untyped p sb fi false := hcx
    rw [e'] at w; exact w
  obtain ⟨w0, w1, he, hd⟩ := CapRt.decode_encode _ wf
  rw [set_cap_eq he, WP.spec_ok]
  refine WP.spec_mono (LawfulStore.clear_free_spec _ p n) fun s3 e3 => ?_
  subst e3
  have a0 := hO.al0 hx
  have a8 := hO.al hx (k := 8#u64) (by simp) (by simp)
  have hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64 := F.pf
  have hpa : Aligned p := by unfold Aligned; exact F.p8
  have wz := writesIn_zr' (st := st) (s := L.wr (L.wr s1 x w0) (wa x 8#u64) w1) hpa hn8 (by omega)
  have w2 : WritesIn st s1 (L.wr (L.wr s1 x w0) (wa x 8#u64) w1) (fun b => b = x ∨ b = wa x 8#u64) :=
    ((writesIn_wr a0).trans (writesIn_wr a8)).mono fun _ h => h
  have kz : OSKeep st (OffR p.val (p.val + 2 ^ sb.val) OS) (L.wr (L.wr s1 x w0) (wa x 8#u64) w1)
      (L.zr (L.wr (L.wr s1 x w0) (wa x 8#u64) w1) p n) :=
    OSKeep.clearR hO wz fun b hb => ⟨hb.1, by omega⟩
  have hw : WritesIn st s1 (L.zr (L.wr (L.wr s1 x w0) (wa x 8#u64) w1) p n)
      (fun b => (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) :=
    (w2.trans wz).mono fun b hb => by
      rcases hb with h | ⟨h1, h2⟩
      · exact Or.inr h
      · exact Or.inl ⟨h1, by omega⟩
  have kc : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x →
      capA st (L.zr (L.wr (L.wr s1 x w0) (wa x 8#u64) w1) p n) y = capA st s1 y := fun y hy hyx => by
    rw [kz.capA hy, capA_wr2_other hO hx hy.1 hyx]
  have hcx' : capA st (L.zr (L.wr (L.wr s1 x w0) (wa x 8#u64) w1) p n) x = .Untyped p sb n false := by
    rw [kz.capA hxR, capA_wr2_self hO hx hd]
  have hUZ2 := UtZeroA.lowerW hH hO' (hV.sub OffR.sub) (hZ.sub OffR.sub) hxR (fun _ _ _ => rfl) hxR.2
    (fun _ a _ h1 h2 => absurd h2 (by omega)) hd
  have hUZ := UtZeroA.zr hUZ2 hpa hn8 (by omega) kz
  obtain ⟨E1, E2, E3⟩ := SysL.dropR P hb B Y DK hrun hcx hnd hw kc hcx' (by omega) hUZ
  exact ⟨Ac1, ⟨E1, E2, E3⟩, hcx', hxR, hw, kc⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
