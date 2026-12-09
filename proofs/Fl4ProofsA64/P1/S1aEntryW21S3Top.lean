/-
P1 (aarch64, A64-P1 Wave-21 slot 3, part 3): **the second calling-arm entry witness: `syscall.syscall.sendG2.entK` at the root-current state with a `TCB SetTLSBase` message**
(prefix `w21t_`).

`S1aEntryW20S2Top.s2_sendC_nb_entK_closed` instantiated `sendC.entK` (a CNode Copy). Here `syscall.syscall.sendG2.entK` (`S1aKsbWire`; the `Send` / `NBSend` arms over the G2 arms, here the `DF`-family `Thread` arm
at `TCBSetTLSBase`) is instantiated at `witSc WitMsg.tls r wNow mt sl uw` (the root TCB current; `WitMsg.tls` of `S1aEntryW21S3Dec`: a `NBSend` on root slot 1, the root TCB's own `Thread` cap, no extra cap),
over the concrete arch `AR1`. Every per-run premise of the entry is discharged; nothing is a free `∀ σ` hook:
* `hA` = `ar1_total`; `D` (chain with `DelIn`) = `s2_chainAR1` (generic in `c0`); `Pz` = `tls_sysPlace`; `hU` = `tls_decPre.user`;
* `hpre : SnPreG` = `s2_prefix` (generic in `c0`) with the innermost `SnQG`: the `CAP` register reads 1 (`tls_capWord`), `SnDecG2` = `tls_snDecG2` (`S1aEntryW21S3Dec`), `SnFlt` vacuous (`blk = false`), `SnRun` = `tls_snRun`.
* **`tls_hI`**: `handle_invocation` at `S2t` returns `Ok ()` with `SysPlace` and every TCB's `RUN_VCPU` word kept. The decode is `tls_armN` (`S1aCDfV`: `ArmNPost` for the `DF` arm; its `OSKeep` keeps `SysPlace`, its `VKeep` the `RUN_VCPU` words and the state block base)
  and `syscall.decode_invocation.tlsNP` (`S1aEntryW21S3Np`: the result is not `Err Preempted`, so the `Err` arm of `SnRun` is vacuous and the other `Err` results are `Ok ()` after the match). The tail (a `TS_RESTART` caller set running) is as `s2_hP`.
* **`tls_nb_entK`**: the entry at `S2t`. **`tls_nb_entK_closed`**: parameters `r mt sl uw` and an arch state `a` exist (`witParams_ex`, `wit_r_ex`, `wa_clock_ex`), only `[P] Wit2.OpaqueWA`.

It is a witness of the `sendG2.entK` premise set at one concrete state (a `TCBSetTLSBase` `NBSend` that succeeds), not of any other arm; `AR1` is the model arch. No [J]/[S]/[W]; no `WitUw` (no extra cap, no rights word).
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW21S3Dec
import Fl4ProofsA64.P1.S1aEntryW21S3Np
import Fl4ProofsA64.P1.S1aEntryW20S2Top
import Fl4ProofsA64.P1.S1aCDfV
import Fl4ProofsA64.P1.S1aKsbWire

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2t" => witSc WitMsg.tls r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` at `S2t` returns `Ok ()`, posts `SysPlace` and keeps the `RUN_VCPU` words** (module docstring). -/
theorem tls_hI (a : WA) :
    syscall.handle_invocation bst AR1 S2t a false false false false 1#u64 ⦃ r' s1 _ =>
      r' = core.result.Result.Ok () ∧
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 ipc.NO_EXTRA_CAPS SL1 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2t (runVcpuA t) ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.tls) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hl : (16#u64 : U64) = fl4_abi.label.TCBSetTLSBase := by simp [fl4_abi.label.TCBSetTLSBase]
  have dec := WP.spec_and
    (syscall.decode_invocation.tls_armN (ar := AR1) Wit2.ar1_total D.I tls_decPre tls_sysPlace s2_sys.1 s2_sys.2 a hl
      1#u64 false false false false (bwv IPb))
    (syscall.decode_invocation.tlsNP (st := bst) (ar := AR1) Wit2.ar1_total S2t a (t := bwv RTb) (len := 1#u64)
      (slot := SL1) hl (extra := ipc.NO_EXTRA_CAPS) false false false (bwv IPb))
  have ct : sched.cur_thread bst S2t = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have c : obj.Slot.cap bst SL1 S2t = ok (.Thread (bwv RTb)) := by rw [capA_eq, tls_cap1]
  unfold syscall.handle_invocation
  rw [ct, bind_ok, tls_msgInfo, bind_ok, tls_slot1, bind_ok]
  try simp only
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, tls_extra, bind_ok]
  try simp only
  rw [n, if_neg (by first | decide | simp | scalar_tac), bind_ok]
  try simp only
  refine WP.spec_bind dec ?_
  rintro ⟨r3, s1, a1⟩ ⟨hAP, hnp⟩
  have hsp : SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 ipc.NO_EXTRA_CAPS SL1 :=
    tls_sysPlace.keepO hAP.1.2.2.2 hAP.2.2.2.2.1.ksb
  have hrv := hAP.2.2.2.2.1.run
  have hbk := hAP.2.1
  rcases r3 with u | e1
  · cases u
    try simp only
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    by_cases hr : i = sched.TS_RESTART
    · rw [if_pos hr]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hsr : bL.mem s1 (stA RT) = sched.TS_RESTART := by rw [← ei]; exact hr
      refine WP.spec_bind (WP.spec_and (sched.set_thread_state.sysPlace hbk.1.choose_spec.choose_spec hsp w1_rtT _)
        (sched.set_thread_state.running.rvKeep (Ac := (H1).scs) hbk w1_rtT hsr)) fun s3 h3 => ?_
      exact (WP.spec_ok _).2 ⟨rfl, h3.1, fun t ht => (h3.2 t ht).trans (hrv t ht)⟩
    · rw [if_neg hr]
      exact (WP.spec_ok _).2 ⟨rfl, hsp, hrv⟩
  · cases e1 with
    | Fault f => exact (WP.spec_ok _).2 ⟨rfl, hsp, hrv⟩
    | Lookup l => exact (WP.spec_ok _).2 ⟨rfl, hsp, hrv⟩
    | Sys e2 =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, hsp, hrv⟩
    | Preempted => exact absurd rfl hnp

/-- **`SnRun` at `(S2t, a)`**, `cptr = 1`, `blk = false`. -/
theorem tls_snRun (a : WA) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 false S2t a 1#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hok, hSP, hRv⟩ := spec_existsA (tls_hI (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) a)
  subst hok
  unfold SnRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (by simp), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2c_runVcpu_zero (c0 := WitMsg.tls) ht]) hne

/-- **`SnQG` at `(S2t, a)`**: the `CAP` register reads 1, `tls_snDecG2`, the vacuous `SnFlt` and `tls_snRun`. -/
theorem tls_snQG (a : WA) :
    SnQG bst AR1 (fun s c => SnDecG2 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1) (w1OS KB IB 1)
      (H1).scs ipc.NO_EXTRA_CAPS SL1 false S2t a := by
  intro cptr hc
  have h1 : cptr = 1#u64 := by
    rw [tcb_reg_eqA, curW2, tls_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h1
  exact ⟨tls_snDecG2, fun h => absurd h (by simp), tls_snRun a⟩

set_option maxHeartbeats 4000000 in
/-- **`syscall.syscall.sendG2.entK` at the root-current state with a `TCBSetTLSBase` message** (module docstring). -/
theorem tls_nb_entK (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.tls wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.tls) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.tls) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  exact syscall.syscall.sendG2.entK Wit2.ar1_total a (Or.inr ⟨rfl, rfl⟩) D tls_sysPlace
    (hp (fun s a2 => SnQG bst AR1 (fun s c => SnDecG2 bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1)
      (w1OS KB IB 1) (H1).scs ipc.NO_EXTRA_CAPS SL1 false s a2) (tls_snQG a1)) tls_decPre.user

/-- **The closed entry witness**: parameters and an arch state exist for which `sendG2.entK`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem tls_nb_entK_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witSc WitMsg.tls r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.tls wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, tls_nb_entK O hsl hr a ha⟩

end

end Fl4ProofsA64.P3.Wit
