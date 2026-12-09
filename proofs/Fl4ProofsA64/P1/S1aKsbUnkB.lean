/-
P1 (aarch64, Wave 19 slot 1, part B): **`syscall.syscall.unkTotal.entK` and `unkTotal.fast.entK`: the out-of-range `syscall` on every number, the kernel base kept, without `[S] hksb`**.
* **`fldWr.chainDK`**, **`syscall.name_thread_loop.chainDK`**, **`syscall.debug_name_thread.chainDK`**, **`syscall.debug_syscall.chainNTK`**, **`syscall.handle_unknown_syscall.chainNK`**: the `SysDebugNameThread` arm with `S1aKD`
  (the loop is `name_thread_loop.chainD`'s body with the kernel base added to its invariant).
* **`syscall.handle_unknown_syscall.chainVK`**: the `SysVMEnter` arm; **`.totalK`**: the three-way split on the number (`UnkPre2`).
* **`syscall.syscall.unkTotal.entK`** (through S1aKsbUnkA's `unkGen.chainK`, its handler premise discharged here) and **`syscall.syscall.unkTotal.fast.entK`** (`fast_of_general`): the statements of the `.ent` theorems with `hksb` dropped.
Named premises: [P] `P0.ArchTotal`; the per-run `UnkPre2` fact of `unkTotal.ent` (`UnkPre` / `UnkPreN` / `UnkPreV` by number); no [S] `hksb`, no new [J]/[W]; no undischarged `∀ σ` hook on the exported `*.entK`. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbUnkA
import Fl4ProofsA64.P1.S1aEntrySysUnkTA
import Fl4ProofsA64.P1.S1aEntryFastDecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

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
/-- **`handle_unknown_syscall` (`fast = false`) on `SysVMEnter` maps a chain state to a chain state, the kernel base kept.** -/
theorem syscall.handle_unknown_syscall.chainVK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hV : number = fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPreV st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨nPC, nDS, nTLS, nNT⟩ := vm_ne
  have nPC' : number ≠ fl4_abi.syscall.SysDebugPutChar := by rw [hV]; exact nPC
  have nDS' : number ≠ fl4_abi.syscall.SysDebugDumpScheduler := by rw [hV]; exact nDS
  have nTLS' : number ≠ fl4_abi.syscall.SysSetTLSBase := by rw [hV]; exact nTLS
  have nNT' : number ≠ fl4_abi.syscall.SysDebugNameThread := by rw [hV]; exact nNT
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  have eT : fl4_abi.config.SET_TLS_BASE_SELF = true := by simp [fl4_abi.config.SET_TLS_BASE_SELF]
  unfold syscall.handle_unknown_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  simp only [eP, eD, eT, ↓reduceIte]
  rw [if_neg nPC', if_neg nDS']
  refine WP.spec_bind (syscall.debug_syscall.chainDK hA a number nNT' D Pz) ?_
  rintro ⟨b, s1, a1⟩ ⟨hT, hF⟩
  cases b
  swap
  · obtain ⟨Ub', hs, D', k⟩ := hT rfl
    exact (WP.spec_ok _).2 ⟨Ac, _, hs, D'.ch, k⟩
  obtain ⟨e1, e2⟩ := hF rfl
  subst e1 e2
  simp only [Bool.false_eq_true, ↓reduceIte, if_neg nTLS', if_pos hV]
  refine WP.spec_bind hpre ?_
  intro i ⟨hv1, hv0⟩
  by_cases hi : (i != 0#u64) = true
  · rw [if_pos hi]
    refine WP.spec_bind (hv1 hi) ?_
    intro i1 ⟨hb1, hb0⟩
    by_cases hb : (i1 != 0#u64) = true
    · rw [if_pos hb]
      refine WP.spec_bind (syscall.budget_ok.chainDK hA a1 D (hb1 hb)) ?_
      rintro ⟨b', s2, a2⟩ ⟨hb', ⟨Ub2, hs2, D2, k2⟩, hRV⟩
      subst hb'
      refine WP.spec_bind (Pₘ := fun r : S × A => r.1 = s2 ∧ r.2 = a2) ((WP.spec_ok _).2 ⟨rfl, rfl⟩) ?_
      rintro ⟨s3, a3⟩ ⟨e3, e4⟩
      obtain rfl : s3 = s2 := e3
      obtain rfl : a3 = a2 := e4
      refine WP.spec_bind (syscall.finish.chainK hA _ D2 hRV) ?_
      rintro ⟨s4, a4⟩ h
      simp only [WP.uncurry'_pair] at h
      obtain ⟨Ac', Ub', hs, c, k⟩ := h
      exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs2 (hs hx), c, k.trans k2⟩
    · rw [if_neg hb]
      have hb0' : i1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hb)
      simp only [lift, bind_ok]
      exact syscall.unknown_syscall_fault.chainK hA _ _ D (hb0 hb0')
  · rw [if_neg hi]
    have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simpa using hi)
    simp only [lift, bind_ok]
    exact syscall.unknown_syscall_fault.chainK hA _ _ D (hv0 hi0)

/-- **`handle_unknown_syscall` (`fast = false`) on any number maps a chain state to a chain state, the kernel base kept.** -/
theorem syscall.handle_unknown_syscall.totalK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPre2 st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  by_cases h1 : number = fl4_abi.syscall.SysDebugNameThread
  · exact syscall.handle_unknown_syscall.chainNK hA a number h1 D (hpre.2.1 h1)
  by_cases h2 : number = fl4_abi.syscall.SysVMEnter
  · exact syscall.handle_unknown_syscall.chainVK hA a number h2 D Pz (hpre.2.2 h2)
  exact syscall.handle_unknown_syscall.chainK hA a number h1 h2 D Pz (hpre.1 h1 h2)

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s `S1aStepEnt`, every number, without `[S] hksb`** (`unkTotal.ent` with `hksb` dropped). -/
theorem syscall.syscall.unkTotal.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.syscall.unkGen.chainK hA a hu D Pz
    (P := fun s1 => UnkPre2 st ar H Ac Cs OS extra slot number s1 a) hpre
    (fun hP D1 Pz1 => syscall.handle_unknown_syscall.totalK hA a number D1 Pz1 hP)) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall` with `fast = true`: `S1aStepEnt` without `[S] hksb`** (`unkTotal.fast.ent` with `hksb` dropped). -/
theorem syscall.syscall.unkTotal.fast.entK (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} (hF : FastPre (L := L) ar s a number)
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hF (syscall.syscall.unkTotal.entK hA a hu D Pz hpre hU)

end Fl4ProofsA64.P1.W7.R.ST
