/-
P1 (aarch64, A64-P1 Wave-22 slot 5, part 3): **the first `sendI.entX` witness: `syscall.syscall.sendI.entX` (S1aCArmIW) at the root-current
state with a `TCB SetTimeoutEndpoint` message on the Null-handler path** (prefix `tmw_`).

`S1aEntryW21S3Top` instantiated `sendG2.entK` with `TCBSetTLSBase`. Here S1aCArmIW's `syscall.syscall.sendI.entX` (the `S1aKX` layer over the `SnArmI`
arms, which adds `TCBSetTimeoutEndpoint` to the `SnArmK` arms) is instantiated at `S2t = witSc WitMsg.tmo r wNow mt sl uw` (`S1aEntryW22S5TmoDec`: a
`NBSend` on root slot 1, the root TCB's own `Thread` cap, **one extra cap: the empty root slot 1000**, so the new handler is `Null`), over `AR1`.
This is the Null-handler path (`valid_fault_handler Null`), not the endpoint path. Every per-run premise of the entry is discharged:
* `hA` = `ar1_total`, `hPl` = `ar1_plat`; `D` = `s2_chainAR1` at `n := ar1_plat.ipa`; `Pz` = `tmw_sysPlace`; `hU` = `tmw_decPre.user`;
* `hpre : SnPreG` = `s2_prefix` with the innermost `SnQG`: the `CAP` register reads 1 (`tmw_capWord`), `SnDecI` = `tmw_snDecI` (its `[S] NullOrEp` gate is
  `tmw_hth`, proved), `SnFlt` vacuous (`blk = false`), `SnRun` = `tmw_snRun`.
* **`tmw_hI`**: `handle_invocation` at `S2t` returns `Ok ()` with `SysPlace` and every TCB's `RUN_VCPU` word kept. The decode is
  `syscall.decode_invocation.tmo_armNOk` (`S1aEntryW22S5TmoOk`: the stall, the restart and the identity install, a `DF` step, so `ArmNPost`, and `Ok ()`).
* **`tmw_nb_entX`**: the entry at `S2t`. **`tmw_nb_entX_closed`**: parameters `r mt sl uw` and an arch state `a` exist (`witParams_ex` for `sl`,
  `witUwT_ex` for `uw`, `wit_r_ex`, `wa_clock_ex`), only `[P] Wit2.OpaqueWA`.

It is a witness of the `sendI.entX` premise set at one concrete state (a `TCBSetTimeoutEndpoint` `NBSend` with a `Null` handler that succeeds), not of the
endpoint path nor of any other arm; `AR1` is the model arch. No [J]/[S]/[W]; `WitUwT uw` is a witness-parameter condition, discharged in the closed form.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk
import Fl4ProofsA64.P1.S1aEntryW21S3Top

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2t" => witSc WitMsg.tmo r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))
local notation "SLN" => (bwv (RRb + 32000))

/-- The decode's first extra slot is root slot 1000. -/
theorem tmw_tcbExtra (len buf : U64) (call : Bool) (slot : U64) :
    tcb.extra { length := len, buf, call, slot, extra := tmwExtra } 0#usize = ok (some SLN) := by
  have hi : Aeneas.Std.Array.index_usize tmwExtra 0#usize = ok SLN := by
    first
      | rfl
      | simp [tmwExtra, Aeneas.Std.Array.make, Aeneas.Std.Array.index_usize]
  have hn : (SLN : U64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [slNv] at this
    simp at this
  unfold tcb.extra
  simp only [hi, bind_ok, obj.Slot.is_null, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp)]

/-- The root TCB's timeout-handler slot is a `w1OS` slot. -/
theorem tmw_thMem : slotIdx RT layout.tcb.SLOT_TIMEOUT_HANDLER ∈ w1OS KB IB 1 :=
  Or.inl (Or.inr ⟨layout.tcb.SLOT_TIMEOUT_HANDLER, by simp [layout.tcb.SLOT_TIMEOUT_HANDLER], rfl⟩)

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` at `S2t` returns `Ok ()`, posts `SysPlace` and keeps the `RUN_VCPU` words** (module docstring). -/
theorem tmw_hI (U : WitUwT uw) (a : WA) :
    syscall.handle_invocation bst AR1 S2t a false false false false 1#u64 ⦃ r' s1 _ =>
      r' = core.result.Result.Ok () ∧
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 tmwExtra SL1 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2t (runVcpuA t) ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.tmo) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hl : (9#u64 : U64) = fl4_abi.label.TCBSetTimeoutEndpoint := by simp [fl4_abi.label.TCBSetTimeoutEndpoint]
  have dec := syscall.decode_invocation.tmo_armNOk (ar := AR1) Wit2.ar1_total D.I tmw_decPre tmw_sysPlace s2_sys.1 s2_sys.2 a hl
    0#u64 (bwv IPb) false false false (tmw_tcbExtra _ _ _ _) slN_mem tmw_capN tmw_thMem tmw_thNull
  have ct : sched.cur_thread bst S2t = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have c : obj.Slot.cap bst SL1 S2t = ok (.Thread (bwv RTb)) := by rw [capA_eq, tmw_cap1]
  unfold syscall.handle_invocation
  rw [ct, bind_ok, tmw_msgInfo, bind_ok, tmw_slot1, bind_ok]
  try simp only
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, tmw_extra U, bind_ok]
  try simp only
  rw [n, if_neg (by first | decide | simp | scalar_tac), bind_ok]
  try simp only
  refine WP.spec_bind dec ?_
  rintro ⟨r3, s1, a1⟩ ⟨hok, hAP⟩
  subst hok
  have hsp : SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 tmwExtra SL1 :=
    tmw_sysPlace.keepO hAP.1.2.2.2 hAP.2.2.2.2.1.ksb
  have hrv := hAP.2.2.2.2.1.run
  have hbk := hAP.2.1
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

/-- **`SnRun` at `(S2t, a)`**, `cptr = 1`, `blk = false`. -/
theorem tmw_snRun (U : WitUwT uw) (a : WA) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs tmwExtra SL1 false S2t a 1#u64 := by
  obtain ⟨⟨r1, s1, a1⟩, he, hok, hSP, hRv⟩ := spec_existsA (tmw_hI (r := r) (now := now) (mt := mt) (sl := sl) U a)
  subst hok
  unfold SnRun
  rw [he]
  refine (WP.spec_ok _).2 ⟨hSP, fun x h => absurd h (by simp), ?_⟩
  unfold syscall.after_invocation
  refine (WP.spec_ok _).2 ?_
  intro t ht hne
  exact absurd (by rw [hRv t ht, s2c_runVcpu_zero (c0 := WitMsg.tmo) ht]) hne

/-- **`SnQG` at `(S2t, a)` over `SnDecI`**: the `CAP` register reads 1, `tmw_snDecI`, the vacuous `SnFlt` and `tmw_snRun`. -/
theorem tmw_snQG (U : WitUwT uw) (a : WA) :
    SnQG bst AR1 (fun s c => SnDecI bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1) (w1OS KB IB 1)
      (H1).scs tmwExtra SL1 false S2t a := by
  intro cptr hc
  have h1 : cptr = 1#u64 := by
    rw [tcb_reg_eqA, curW2, tmw_capWord] at hc
    exact (ok_inj_ff hc).symm
  subst h1
  exact ⟨tmw_snDecI U, fun h => absurd h (by simp), tmw_snRun U a⟩

set_option maxHeartbeats 4000000 in
/-- **`syscall.syscall.sendI.entX` at the root-current state with a `TCBSetTimeoutEndpoint` message** (module docstring). -/
theorem tmw_nb_entX (O : Wit2.OpaqueWA) (U : WitUwT uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.tmo wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witSc WitMsg.tmo r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
      S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.tmo) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := WitMsg.tmo) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) Wit2.ar1_plat.ipa
  exact syscall.syscall.sendI.entX Wit2.ar1_total Wit2.ar1_plat a (Or.inr ⟨rfl, rfl⟩) D tmw_sysPlace
    (hp (fun s a2 => SnQG bst AR1 (fun s c => SnDecI bst H1 (bootCs 1) (w1OS KB IB 1) w1U (H1).scs s c) H1 (bootCs 1)
      (w1OS KB IB 1) (H1).scs tmwExtra SL1 false s a2) (tmw_snQG U a1)) tmw_decPre.user

/-- **The closed entry witness**: parameters and an arch state exist for which `sendI.entX`'s conclusion holds; only `[P] OpaqueWA`. -/
theorem tmw_nb_entX_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      syscall.syscall bst AR1 (witSc WitMsg.tmo r wNow mt sl uw) a fl4_abi.syscall.SysNBSend false ⦃ _ s' _ =>
        S1aStepEnt bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (IB : U64).val ((IB : U64).val + 1 * 8192) s' ⦄ := by
  obtain ⟨sl, -, hsl, -⟩ := witParams_ex
  obtain ⟨uw, U⟩ := witUwT_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.tmo wNow 0#u64 sl uw).machineState
  exact ⟨r, 0#u64, sl, uw, a, tmw_nb_entX O U hsl hr a ha⟩

end

end Fl4ProofsA64.P3.Wit
