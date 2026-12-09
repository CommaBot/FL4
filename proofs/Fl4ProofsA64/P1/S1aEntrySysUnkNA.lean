/-
P1 (aarch64, A64-P1 entry composition, Wave 15 slot 4): **`handle_unknown_syscall` on `SysDebugNameThread`** (closes the other `[S]` exclusion of `S1aEntrySysUnkA`).

`debug_name_thread` writes only the eight name words (`TCB + 3600 + 8 w`, `w < 8`) of the TCB `x` named by the invoked thread cap, after reading the source IPC-buffer words; each write is a
`FldW` word (off the liveness offsets, not 3512 / 3664 / 3672), so it is a `DMD.ofFld` step of the `RpWV` walk exactly like `curreg_set.chainD`:
* `fldWr.chainD`: one `FldW` write at `x ∈ H.tcbs` keeps the chain state with `DelIn` (`plainW_all` + `DMD.ofFld` + `RpWV.dmd` + `S1aChainD.ofRpWV`);
* `syscall.name_thread_loop.chainD`: the eight-word loop (`loop.spec_decr_nat`, invariant the chain state with a shrinking `Ub`);
* `syscall.debug_name_thread.chainD`, `syscall.debug_syscall.chainNT`, `syscall.handle_unknown_syscall.chainN`.
Named premises: [P] `P0.ArchTotal`; per-run nested `⦃ ⦄` fact `UnkPreN` (the thread cap the current thread invokes names a TCB in `H.tcbs`; nothing about other states). No new [J]/[W]/[S]; no free `∀ σ` hook.
New file only (before Wave 21).
Wave 21 (rule R): also hosts the K twins moved from `S1aKsbUnkB` (`fldWr.chainDK`, `name_thread_loop.chainDK`, `debug_name_thread.chainDK`, `debug_syscall.chainNTK`, `handle_unknown_syscall.chainNK`); the `.chainD` / `.chainNT` / `.chainN` are corollaries.
-/
import Fl4ProofsA64.P1.S1aEntrySysUnkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The per-run premise of the `SysDebugNameThread` arm**: a thread cap the current thread invokes names a TCB of the heap. -/
def UnkPreN (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) : Prop :=
  syscall.invoked_cap st s (L.curW s) ⦃ c => ∀ x, c = .Thread x → x ∈ H.tcbs ⦄

set_option maxHeartbeats 16000000 in
/-- **One `FldW` write of a TCB of the heap keeps the chain state with `DelIn`** (`curreg_set.chainD`'s proof for a field word). -/
theorem fldWr.chainD {s : S} (x Kw v : U64) (hx : x ∈ H.tcbs) (hlo : 3600 ≤ Kw.val) (hhi : Kw.val ≤ 3656)
    (h8 : Kw.val % 8 = 0)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty (L.wr s (wa x Kw) v) := by
  have I := D.I
  have B := D.ch.sys
  have Y := D.ch.sym
  have hb1 := D.ch.blk
  have hc0 := D.ch.hc0
  have hks := D.ch.hks
  have h0 := B.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  obtain ⟨h2, -, -⟩ := plainW_all (K := Kw) (v := v) hb1 hx (by omega) (by omega) h8 (by omega) (by omega)
    (by omega) (by omega)
  have d2 : DMD st H Cs 0#u64 s (L.wr s (wa x Kw) v) :=
    DMD.ofFld 0#u64 hb1 h0 Y B.vr ((writesIn_wr (field_aligned (q.tcbs _ hx) (by omega) (by omega))).mono
      fun b e => ⟨_, hx, Kw, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
  have hp : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s x) 0#u64 k := fun k hk _ => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start B Y hb1
  obtain ⟨R3, k3⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d2 h2
  have W3 := W0.dmd I hc0 hks hp d2 h2
  exact S1aChainD.ofRpWV D W3 (IrqN.ofK I rfl R3.ksb I.irq k3)


set_option maxHeartbeats 16000000 in
theorem fldWr.chainDK {s : S} (x Kw v : U64) (hx : x ∈ H.tcbs) (hlo : 3600 ≤ Kw.val) (hhi : Kw.val ≤ 3656)
    (h8 : Kw.val % 8 = 0) (D : CD Ub s) : KD Ub s (L.wr s (wa x Kw) v) :=
  let ⟨Ub3, hs3, D3⟩ := fldWr.chainD x Kw v hx hlo hhi h8 D
  ⟨Ub3, hs3, D3, L.ksb_wr _ _ _⟩

set_option maxHeartbeats 16000000 in
/-- **`name_thread`'s eight-word loop keeps `S1aKD`** (`name_thread_loop.chainD` with `fldWr.chainDK`). -/
theorem syscall.name_thread_loop.chainDK (s : S) (x src w : U64) (dn : Bool) (hx : x ∈ H.tcbs)
    (D : CD Ub s) :
    syscall.name_thread_loop st s x src w dn ⦃ s' => KD Ub s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold syscall.name_thread_loop
  apply loop.spec_decr_nat (measure := fun y => 8 - y.2.1.val) (inv := fun y => KD Ub s y.1)
  · rintro ⟨s1, w1, d1⟩ h1
    obtain ⟨Ub1, hs1, D1, k1⟩ := h1
    dsimp only
    unfold syscall.name_thread_loop.body
    split
    · rename_i hw
      have hw' : w1.val < 8 := by simpa using hw
      refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun v _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by
        split
        · exact (WP.spec_ok _).2 trivial
        · step*
          all_goals first | exact (WP.spec_ok _).2 trivial | (split <;> step*)) ?_
      rintro ⟨d2, v1⟩ -
      try simp only [WP.uncurry'_pair]
      refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun v2 _ => ?_
      unfold obj.Tcb.name_addr layout.tcb.NAME layout.tcb.F
      step as ⟨nm, hnm⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok]
      step with LawfulStore.write_spec as ⟨s2, e2⟩
      step as ⟨w2, hw2⟩
      subst e2
      have hT := D1.ch.blk.1.choose_spec.choose_spec.tcbs
      let Kw : U64 := ⟨BitVec.ofNat 64 (3600 + 8 * w1.val)⟩
      have hK : Kw.val = 3600 + 8 * w1.val := by
        show (BitVec.ofNat 64 (3600 + 8 * w1.val)).toNat = _
        simp; omega
      have ea : core.num.U64.wrapping_add (core.num.U64.wrapping_add x nm) i1 = core.num.U64.wrapping_add x Kw := by
        apply UScalar.eq_of_val_eq
        rw [field_val (hT x hx) (by omega)]
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] at hnm hi1 ⊢
        have := (hT x hx).fits
        omega
      rw [ea]
      obtain ⟨Ub3, hs3, D3, k3⟩ := fldWr.chainDK x Kw v2 hx (by omega) (by omega) (by omega) D1
      exact ⟨⟨Ub3, fun z hz => hs1 (hs3 hz), D3, k3.trans k1⟩, by omega⟩
    · exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1, k1⟩
  · exact S1aKD.refl D

set_option maxHeartbeats 16000000 in
/-- **`name_thread`'s eight-word loop keeps the chain state with `DelIn`** (`name_thread_loop.entry`'s proof with `fldWr.chainD`). -/
theorem syscall.name_thread_loop.chainD (s : S) (x src w : U64) (dn : Bool) (hx : x ∈ H.tcbs)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    syscall.name_thread_loop st s x src w dn ⦃ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  refine WP.spec_mono (syscall.name_thread_loop.chainDK s x src w dn hx D) ?_
  rintro s' ⟨Ub', hs, D', -⟩
  exact ⟨Ub', hs, D'⟩

set_option maxHeartbeats 16000000 in
/-- **`debug_name_thread` keeps `S1aKD`** (`debug_name_thread.chainD` with `name_thread_loop.chainDK`). -/
theorem syscall.debug_name_thread.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hdbg : UnkPreN st H s) :
    syscall.debug_name_thread st ar s a (L.curW s) ⦃ s' _ => KD Ub s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold syscall.debug_name_thread
  refine WP.spec_bind hdbg fun c hc => ?_
  refine WP.spec_bind (syscall.thread_of.some c) fun o ho => ?_
  rcases o with _ | x
  · exact WP.spec_bind (hA.halt a) fun _ _ => (WP.spec_ok _).2 (S1aKD.refl D)
  have hx := hc x (ho x rfl)
  refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s true _ hS) fun buf _ => ?_
  split
  · exact WP.spec_bind (hA.halt a) fun _ _ => (WP.spec_ok _).2 (S1aKD.refl D)
  · simp only [lift, bind_ok]
    exact WP.spec_bind (syscall.name_thread_loop.chainDK s x _ 0#u64 false hx D) fun s1 h1 => (WP.spec_ok _).2 h1

/-- **`debug_name_thread` keeps the chain state with `DelIn`** (halt on no thread cap or no IPC buffer, else the name loop). -/
theorem syscall.debug_name_thread.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hdbg : UnkPreN st H s) :
    syscall.debug_name_thread st ar s a (L.curW s) ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  refine WP.spec_mono (syscall.debug_name_thread.chainDK hA a D hdbg) ?_
  rintro ⟨s1, a1⟩ ⟨Ub', hs, D', -⟩
  exact ⟨Ub', hs, D'⟩

theorem nt_ne : fl4_abi.syscall.SysDebugNameThread ≠ fl4_abi.syscall.SysDebugPutChar ∧
    fl4_abi.syscall.SysDebugNameThread ≠ fl4_abi.syscall.SysDebugDumpScheduler ∧
    fl4_abi.syscall.SysDebugNameThread ≠ fl4_abi.syscall.SysDebugHalt ∧
    fl4_abi.syscall.SysDebugNameThread ≠ fl4_abi.syscall.SysDebugSnapshot ∧
    fl4_abi.syscall.SysDebugNameThread ≠ fl4_abi.syscall.SysDebugCapIdentify := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [fl4_abi.syscall.SysDebugNameThread, fl4_abi.syscall.SysDebugPutChar,
      fl4_abi.syscall.SysDebugDumpScheduler, fl4_abi.syscall.SysDebugHalt, fl4_abi.syscall.SysDebugSnapshot,
      fl4_abi.syscall.SysDebugCapIdentify]
    decide

/-- **`debug_syscall` on `SysDebugNameThread`, the kernel base kept**: answers `true` with `S1aKD`. -/
theorem syscall.debug_syscall.chainNTK (hA : P0.ArchTotal ar) {s : S} (a : A) (number : Std.I64)
    (hNT : number = fl4_abi.syscall.SysDebugNameThread) (D : CD Ub s) (hdbg : UnkPreN st H s) :
    syscall.debug_syscall st ar s a (L.curW s) number ⦃ b s' _ => b = true ∧ KD Ub s s' ⦄ := by
  obtain ⟨-, -, nH, nS, nC⟩ := nt_ne
  have nH' : number ≠ fl4_abi.syscall.SysDebugHalt := by rw [hNT]; exact nH
  have nS' : number ≠ fl4_abi.syscall.SysDebugSnapshot := by rw [hNT]; exact nS
  have nC' : number ≠ fl4_abi.syscall.SysDebugCapIdentify := by rw [hNT]; exact nC
  unfold syscall.debug_syscall
  rw [if_neg nH', if_neg nS', if_neg nC', if_pos hNT]
  refine WP.spec_bind (syscall.debug_name_thread.chainDK hA a D hdbg) ?_
  rintro ⟨s1, a1⟩ h
  exact (WP.spec_ok _).2 ⟨rfl, h⟩

/-- **`debug_syscall` on `SysDebugNameThread`**: answers `true` with a chain state with `DelIn`. -/
theorem syscall.debug_syscall.chainNT (hA : P0.ArchTotal ar) {s : S} (a : A) (number : Std.I64)
    (hNT : number = fl4_abi.syscall.SysDebugNameThread)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hdbg : UnkPreN st H s) :
    syscall.debug_syscall st ar s a (L.curW s) number ⦃ b s' _ => b = true ∧ ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  refine WP.spec_mono (syscall.debug_syscall.chainNTK hA a number hNT D hdbg) ?_
  rintro ⟨b, s1, a1⟩ ⟨hb, Ub', hs, D', -⟩
  exact ⟨hb, Ub', hs, D'⟩

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`) on `SysDebugNameThread` maps a chain state to a chain state, the kernel base kept.** -/
theorem syscall.handle_unknown_syscall.chainNK (hA : P0.ArchTotal ar) {s : S} (a : A) (number : Std.I64)
    (hNT : number = fl4_abi.syscall.SysDebugNameThread) (D : CD Ub s) (hdbg : UnkPreN st H s) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨nPC, nDS, -, -, -⟩ := nt_ne
  have nPC' : number ≠ fl4_abi.syscall.SysDebugPutChar := by rw [hNT]; exact nPC
  have nDS' : number ≠ fl4_abi.syscall.SysDebugDumpScheduler := by rw [hNT]; exact nDS
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  unfold syscall.handle_unknown_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  simp only [eP, eD, ↓reduceIte]
  rw [if_neg nPC', if_neg nDS']
  refine WP.spec_bind (syscall.debug_syscall.chainNTK hA a number hNT D hdbg) ?_
  rintro ⟨b, s1, a1⟩ ⟨hb, Ub', hs, D', k⟩
  subst hb
  exact (WP.spec_ok _).2 ⟨Ac, _, hs, D'.ch, k⟩

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`) on `SysDebugNameThread` maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_unknown_syscall.chainN (hA : P0.ArchTotal ar) {s : S} (a : A) (number : Std.I64)
    (hNT : number = fl4_abi.syscall.SysDebugNameThread)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hdbg : UnkPreN st H s) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_unknown_syscall.chainNK hA a number hNT D hdbg) ?_
  rintro ⟨b, s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
