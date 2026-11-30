/-
P1 (aarch64, gen 106): **TCB SetPACKeys keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 06:21Z, item 3): it is a
MdbLiveX `DF` step.

* **`tcb_wr_df`**: a write of a TCB field off the liveness offsets inside the `K8` footprint (offset in `[224, 4096)`,
  not the debug / VCPU links) is a `DF` step (QueueFoot8's `foot_field`, MdbLiveF's `LvF.wrT` / `LvF.junk`).
* **`tcb.decode.pacDF`**: TCB SetPACKeys (`tcb.decode` → `decode_arch` → `decode_set_pac_keys`) is a `DF (curW s) ∅`
  step — the target's stall (MdbLiveX's `smp.remote_tcb_stall.dfS`), the caller's restart (`set_thread_state.dfR`),
  the ten key words `PAC_KEYS + 8 j` by QueueDecTcb2's `tcb.write_pac_keys_loop.rf` (generalised in place, gen 106, to
  any predicate kept by a key-word write; here `DF ∧ LvC`), `PAC_FLAGS` (1680) and `PAC_EPOCH` (1688) by `tcb_wr_df`;
  the epoch from the arch; the truncated / invalid / no-PAuth errors write nothing.
* **`syscall.decode_invocation.pac_sysL`**: the Thread arm at SetPACKeys keeps `SysL ∧ SymL` (MdbLiveX's `SysL.df`).
  MdbDfM's `DecArmL` / `armL` take the arm (gen 106).

(gen 140) **`blk_wrT`** (a TCB word below `3328` keeps `BlkOK`, `blk_rf`) and **`tcb.decode.pacDFK`** (`pacDF`'s
body, moved, `BlkOK` carried; `pacDF` its projection, statement unchanged).

Named premises: none. No case fact.
-/
import Fl4ProofsA64.P1.MdbLiveX
import Fl4ProofsA64.P1.QueueDecTcb2
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-- **A TCB field write off the liveness offsets is a `DF` step** (module docstring). -/
theorem tcb_wr_df {c : U64} {Ko : Set Nat} {s : S}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) {t K v : U64} (ht : t ∈ H.tcbs)
    (hK : 224 ≤ K.val) (hK' : K.val < 4096) (h8 : K.val % 8 = 0)
    (hKd : K.val ≠ 3576 ∧ (K.val ≠ 3584 ∧ K.val ≠ 3664 ∧ K.val ≠ 3672 ∧ K.val ≠ 3512)) (hL : ¬ LvO K.val) :
    DF st H Cs c Ko s (L.wr s (wa t K) v) :=
  DF.ofKL (K8.foot_field C.tcb ht hK hK' h8 hKd)
    ((LvF.wrT C (v := v) ht hK' h8 rfl).junk (fun _ _ h hO => by obtain ⟨-, e⟩ := h; rw [e] at hO; exact hL hO)
      (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)) (LvF.none_le _)

/-- (gen 140) **A TCB word write below `3328` keeps `BlkOK`** (QueueDecTcb's `blk_rf`: one `XferFoot` word). -/
theorem blk_wrT {s : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) {t K v : U64} (ht : t ∈ T)
    (hK : K.val < 3328) (h8 : K.val % 8 = 0) : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr s (wa t K) v) :=
  (blk_rf h ((writesIn_wr (field_aligned ((LvC.of_blk h).tcb t ht) (by omega) h8)).mono
    fun b e => Or.inl ⟨t, ht, K, hK, h8, e⟩)).1

section dec
variable {A : Type _} {ar : machine.Arch A}

set_option hygiene false in
/-- `SetPACKeys`' tail after the caller's restart (`d2 : DF … s1 s2`, `C2 : LvC … s2`, `h2 : BlkOK … s2`, arch
state `a1`; gen 140: `BlkOK` carried). -/
local macro "pacDFK" : tactic => `(tactic| (
  repeat (refine WP.spec_bind (P0.tcb.arg.p0 st s2 _ _ hS) fun _ _ => ?_)
  refine WP.spec_bind (tcb.write_pac_keys_loop.rf
    (R := fun s' => DF st H Cs (L.curW s) ∅ s2 s' ∧
      LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s' ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (fun s' K v h1 h2 h3 hr => ⟨hr.1.trans (tcb_wr_df hr.2.1 ht (by omega) (by omega) h3 (by omega)
        (by unfold LvO; omega)),
      LvC.of_lv hr.2.1 (LvF.wrT hr.2.1 (v := v) ht (by omega) h3 rfl), blk_wrT hr.2.2 ht (by omega) h3⟩)
    ⟨DF.refl _, C2, h2⟩) fun s3 ⟨w3, C3, b3⟩ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec s3 _ flags) fun s4 e4 => ?_
  subst e4
  refine WP.spec_bind (hA.next_pac_epoch a1) ?_
  rintro ⟨ep, a3⟩ -
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec _ _ ep) fun s5 e5 => ?_
  subst e5
  have hFv : layout.tcb.PAC_FLAGS.val = 1680 := by simp [layout.tcb.PAC_FLAGS]
  have hEv : layout.tcb.PAC_EPOCH.val = 1688 := by simp [layout.tcb.PAC_EPOCH]
  have w4 := tcb_wr_df (c := L.curW s) (Ko := ∅) (v := flags) (K := layout.tcb.PAC_FLAGS) C3 ht (by omega)
    (by omega) (by omega) (by omega) (by unfold LvO; omega)
  have C4 := LvC.of_lv C3 (LvF.wrT C3 (v := flags) (K0 := layout.tcb.PAC_FLAGS) ht (by omega) (by omega) rfl)
  have w5 := tcb_wr_df (c := L.curW s) (Ko := ∅) (v := ep) (K := layout.tcb.PAC_EPOCH) C4 ht (by omega)
    (by omega) (by omega) (by omega) (by unfold LvO; omega)
  exact (WP.spec_ok _).2 ⟨d1.trans (d2.trans ((w3.trans w4).trans w5)),
    blk_wrT (blk_wrT b3 ht (K := layout.tcb.PAC_FLAGS) (by omega) (by omega)) ht (K := layout.tcb.PAC_EPOCH)
      (by omega) (by omega)⟩
  ))

set_option maxHeartbeats 2000000 in
/-- (gen 140) **TCB SetPACKeys is a `DF` step that keeps `BlkOK`** (`pacDF`'s body, moved). -/
theorem tcb.decode.pacDFK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetPACKeys) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.dfS hA s a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, ec1, f1, fw1, l1⟩
  try simp only [uncurry_apply_pair]
  have d1 : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL fw1 l1 (LvF.none_le _)
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, f1 _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  unfold tcb.decode_arch
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  unfold tcb.decode_set_pac_keys
  split
  · simp only [error.truncated, bind_ok]; exact (WP.spec_ok _).2 ⟨d1, h1.blk⟩
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  simp only [lift, bind_ok]
  split
  · simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 ⟨d1, h1.blk⟩
  split
  · refine WP.spec_bind (hA.has_pauth a1) fun b _ => ?_
    split
    · unfold tcb.restart_caller
      step with sched.cur_thread.spec as ⟨ct, ect⟩
      have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
      subst e
      refine WP.spec_bind (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1) fun s2 ⟨h2, fw2, l2⟩ => ?_
      have d2 : DF st H Cs (L.curW s) ∅ s1 s2 := DF.ofKL fw2 l2 (tc_le _ _)
      have C2 := LvC.of_blk h2
      pacDFK
    · simp only [error.illegal, bind_ok]; exact (WP.spec_ok _).2 ⟨d1, h1.blk⟩
  · unfold tcb.restart_caller
    step with sched.cur_thread.spec as ⟨ct, ect⟩
    have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans ec1
    subst e
    refine WP.spec_bind (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1) fun s2 ⟨h2, fw2, l2⟩ => ?_
    have d2 : DF st H Cs (L.curW s) ∅ s1 s2 := DF.ofKL fw2 l2 (tc_le _ _)
    have C2 := LvC.of_blk h2
    pacDFK

/-- **TCB SetPACKeys is a `DF` step** (module docstring). -/
theorem tcb.decode.pacDF (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetPACKeys) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DF st H Cs (L.curW s) ∅ s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.pacDFK hA D hl) fun _ h => h.1

/-- **The Thread arm of `decode_invocation` at SetPACKeys keeps `SysL ∧ SymL`.** -/
theorem syscall.decode_invocation.pac_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPACKeys) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.pacDF hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
