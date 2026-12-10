import Fl4ProofsA64.P1.S1aActFlagsSetMsg
import Fl4ProofsA64.P3.Stage3DispTcbA
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.TcbArchKeepsA
import Fl4ProofsA64.P3.EpFaultMoreA

/-!
P3 (aarch64, W34 slot 1): **`TcbScopeA.setFlags` at the `TCBSetFlags(clear = 0, set = TRAP_SYSCALLS)` witness `S2`** (`WitMsg.flagsSet`), and its
soundness.

* `wit_keepsAR1`: `TcbArchKeepsA AR1 (fun _ _ => True)` (`hk`).
* `s2_setFlags_scope`: the constructor `TcbScopeA.setFlags` at the entry record's site, for any `blk call don`: every premise is proved
  (`hX := BootWit.bs_ext`, the cap `Thread RT` in slot `SL1`, label 17, length 2, `clear = 0`, `set = 2` read off the message registers,
  `hfl` from the root TCB's flags word `0` and the spec's empty `tcbFlags`, `hrel` the `else` branch: `fl4TcbFlagsWord 0 0 2 &&& 1 = 0`, so **no
  `fpu_release` computation** is needed and the arch state stays `a`; `howner` vacuous).
* `s2_setFlags_decode`: `TcbScopeA.soundOk` on it: `decode_invocation` returns `Ok ()` (the arch state `a'` it leaves is **not pinned**: `soundOk` does not give
  `a' = a`), the same current thread, `A64RelS3` **at the concrete parameters** of the witness (`AR = fun _ _ => True`, `nA = ar1_plat.ipa`, `N = numNodes`,
  `Cs = witZA.Cs`, `m = w1MA IB 1`; these were existentially quantified before), and the spec outcome as `flagsOut` (the root TCB read from `σ`, restarted,
  `invokeFl4Tcb (.setFlags RT 0 2)` run from it).

Not pinned: the spec's invocation result `d` and the state `σ2` are given by membership in the (non-deterministic) spec monad.
Named premises: [P] `Wit2.OpaqueWA`, witness parameters (`MIN_BUDGET ≤ sl`, `specPtr r`). No `[S]`/`[J]`/`[V?]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {r mt sl : U64} {uw : U64 → U64}

local instance witPlainF : PlainStore bst := ⟨fun _ => rfl⟩

local notation "S2g" => witSc WitMsg.flagsSet r wNow mt sl uw
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

/-- `[P]` `hk` of `TcbScopeA.setFlags` at the model arch with the trivial hardware-root relation. -/
theorem wit_keepsAR1 : TcbArchKeepsA AR1 (fun _ _ => True) :=
  { next_pac_epoch := fun a _ _ => WP.spec_mono (Wit2.ar1_total.next_pac_epoch a) fun _ _ => trivial
    fpu_flush := fun a _ t _ => WP.spec_mono (Wit2.ar1_total.fpu_flush a t) fun _ _ => trivial
    fpu_sanitise := fun a _ t _ => WP.spec_mono (Wit2.ar1_total.fpu_sanitise a t) fun _ _ => trivial
    fpu_reload := fun a _ t _ => WP.spec_mono (Wit2.ar1_total.fpu_reload a t) fun _ _ => trivial
    fpu_release := fun a _ t _ => WP.spec_mono (Wit2.ar1_total.fpu_release a t) fun _ _ => trivial }

/-- The post-state predicate of `TcbScopeA.setFlags` for the root TCB, `clear = 0`, `set = 2`, from the spec state `σ0`. -/
def flagsOut (σ0 : State Unit) (call : Bool) (σ3 : State Unit) : Prop :=
  ∃ xc σ1 σ2 d, σ0.kheap σ0.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ0 σ0.curThread xc .restart ∧
    setThreadState (Z := Unit) σ0.curThread .restart σ0 = ({((), σ1)}, False) ∧
    (.ok d, σ2) ∈ ((invokeFl4Tcb (.setFlags (specPtr (bwv RTb)) (0#u64).bv (2#u64).bv)).run σ1).1 ∧
    σ2.curThread = σ0.curThread ∧
    ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ0.curThread (0, d))
      Fl4SpecA64.setThreadState (Z := Unit) σ0.curThread .running) σ2).1

theorem flagsSet_arg (i k : U64) (hi : i.val < 4) (e : msg.msg_register i = ok k) (hk : k.val < 6) (buf : U64) :
    msg.syscall_arg bst S2g RT buf i = ok (witRtW WitMsg.flagsSet (256 + 8 * k.val)) := by
  unfold msg.syscall_arg
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  rw [n, if_pos (by scalar_tac), e, bind_ok, regW2 k hk]

/-- **The root TCB's flags word at `S2` is the spec's empty `tcbFlags`.** -/
theorem flagsSet_hfl : wordToTcbFlags (bL.mem S2g (tTflA RT)).bv = (witTcbA WitMsg.flagsSet).tcbFlags := by
  have z : bL.mem S2g (tTflA RT) = 0#u64 :=
    s2_flags0 (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [z]
  ext f
  simp [wordToTcbFlags, witTcbA, rootTcbA, defaultTcb]

theorem flagsSet_msgLen :
    msgLenA { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } (bwv IPb) = 2#u64 := by
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  unfold msgLenA
  rw [n, if_neg (by simp)]

/-- The run's prefix, from any successful lookups: they are the SetFlags witness's. -/
theorem flagsSet_prefix {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (h1 : msg.msg_info bst S2g (bL.curW S2g) = ok info) (h2 : msg.lookup_ipc_buffer bst S2g false (bL.curW S2g) = ok buf)
    (h3 : cspace.lookup_slot bst S2g (bL.curW S2g) (bL.mem S2g (regWA (bL.curW S2g) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2g (bL.curW S2g) buf info = ok (.Ok e)) :
    info = { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } ∧ buf = bwv IPb ∧
      r1 = { slot := SL1, bits_left := 0#u64 } ∧ e = ipc.NO_EXTRA_CAPS := by
  have hc := s2_cap_reg (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [tcb_reg_eqA] at hc
  rw [curW2] at h1 h2 h3 h4 hc
  rw [flagsSet_msgInfo] at h1
  rw [wit_ipcBuffer (c0 := WitMsg.flagsSet)] at h2
  rw [ok_inj_ff hc, flagsSet_slot1] at h3
  have e1 := ok_inj_ff h1
  have e2 := ok_inj_ff h2
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e2
  rw [flagsSet_extra] at h4
  have e4 := ok_inj_ff h4
  injection e4 with e4
  exact ⟨rfl, rfl, e3.symm, e4.symm⟩

/-- **`TcbScopeA.setFlags` at the witness** (module docstring). -/
theorem s2_setFlags_scope (O : OpaqueWA) (a : WA) (blk call don : Bool) {info : msginfo.MessageInfo} {buf : U64}
    {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo} {sl' : CslotPtr} {c : Cap}
    {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
    (h1 : msg.msg_info bst S2g (bL.curW S2g) = ok info) (h2 : msg.lookup_ipc_buffer bst S2g false (bL.curW S2g) = ok buf)
    (h3 : cspace.lookup_slot bst S2g (bL.curW S2g) (bL.mem S2g (regWA (bL.curW S2g) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2g (bL.curW S2g) buf info = ok (.Ok e))
    (S : SiteA bst witZA (w1OS KB IB 1) S2g (witSAc WitMsg.flagsSet wNow mt sl uw) info buf r1.slot e mi sl' c excaps
      buffer argsU) :
    TcbScopeA bst (fun _ _ => True) witZA (w1OS KB IB 1) AR1 S2g a (witSAc WitMsg.flagsSet wNow mt sl uw) w1BfA
      info.label (msgLenA info buf) r1.slot blk call don false buf e
      (flagsOut (witSAc WitMsg.flagsSet wNow mt sl uw) call) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := flagsSet_prefix h1 h2 h3 h4
  have ct : sched.cur_thread bst S2g = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have F : fl4TcbFlagsWord (0#u64).bv (0#u64).bv (2#u64).bv &&& 1 = 0 := by decide
  have z : bL.mem S2g (tTflA RT) = 0#u64 :=
    s2_flags0 (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have hk : (witSAc WitMsg.flagsSet wNow mt sl uw).kheap (specPtr RT) = some (.tcb (witTcbA WitMsg.flagsSet)) :=
    Function.update_self _ _ _
  rw [flagsSet_msgLen]
  exact TcbScopeA.setFlags (t := RT) (clear := 0#u64) (set := 2#u64) (a' := a)
    (wit_hCs O) O.nodes BootWit.bs_ext S.hOS S.cov flagsSet_cap1 S.hext S.hSC
    (by simp [fl4_abi.label.TCBSetFlags]) (by simp)
    (by
      unfold tcb.arg
      rw [ct, bind_ok, flagsSet_arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
      simp [witRtW, WitMsg.flagsSet])
    (by
      unfold tcb.arg
      rw [ct, bind_ok, flagsSet_arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
      simp [witRtW, WitMsg.flagsSet])
    (fun y hy => by
      rw [hk] at hy
      cases hy
      exact flagsSet_hfl)
    (by rw [z, if_neg (by rw [F]; simp)])
    wit_keepsAR1 (fun h => absurd (by rw [z]; exact F) h)

/-- **`TcbScopeA.soundOk` on it: the `SetFlags` decode succeeds at `S2`** (module docstring). -/
theorem s2_setFlags_decode (O : OpaqueWA) (hsl : MIN_BUDGET ≤ sl.bv) (hr : specPtr r = armGlobalPtPtr) (a : WA)
    (blk call don : Bool) :
    ∃ (q : BS) (a' : WA) (σ' : State Unit),
      syscall.decode_invocation bst AR1 S2g a 17#u64 2#u64 SL1 (.Thread RT) blk call don false (bwv IPb)
        ipc.NO_EXTRA_CAPS = ok (.Ok (), q, a') ∧
      bL.curW q = RT ∧ A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa Fl4SpecA64.fl4A64Platform.numNodes witZA.Cs q a' σ' (w1MA IB 1) ∧
      flagsOut (witSAc WitMsg.flagsSet wNow mt sl uw) call σ' := by
  have J0 : WitJ witZA WitMsg.flagsSet r wNow mt sl uw S2g a (witSAc WitMsg.flagsSet wNow mt sl uw) := by
    rw [WitJ, O.nodes]
    exact wit_syscallA (fun _ _ => True) Wit2.witArA (a := a) r wNow mt sl uw Wit2.ar1_plat.ipa trivial O.nodes hsl hr
  have einfo : msg.msg_info bst S2g (bL.curW S2g) =
      ok { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } := by
    rw [curW2]; exact flagsSet_msgInfo
  have ebuf : msg.lookup_ipc_buffer bst S2g false (bL.curW S2g) = ok (bwv IPb) := by
    rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.flagsSet)
  have elr : cspace.lookup_slot bst S2g (bL.curW S2g) (bL.mem S2g (regWA (bL.curW S2g) layout.reg.CAP)) =
      ok (.Ok { slot := SL1, bits_left := 0#u64 }) := by
    have hc := s2_cap_reg (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [tcb_reg_eqA] at hc
    rw [curW2] at hc ⊢
    rw [ok_inj_ff hc]
    exact flagsSet_slot1
  have eex : ipc.lookup_extra_caps bst S2g (bL.curW S2g) (bwv IPb)
      { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 2#u64 } = ok (.Ok ipc.NO_EXTRA_CAPS) := by
    rw [curW2]; exact flagsSet_extra
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := J0.siteA einfo ebuf elr eex
  have S := s2_setFlags_scope O a blk call don einfo ebuf elr eex Q
  obtain ⟨s', a', σ', hdec, hOut, hcur, hrel⟩ := TcbScopeA.soundOk Wit2.ar1_total Wit2.ar1_spi Wit2.ar1_plat J0 rfl S
  rw [flagsSet_msgLen, flagsSet_cap1] at hdec
  rw [curW2] at hcur
  exact ⟨s', a', σ', hdec, hcur, hrel, hOut⟩

end

end Fl4ProofsA64.P3.Wit
