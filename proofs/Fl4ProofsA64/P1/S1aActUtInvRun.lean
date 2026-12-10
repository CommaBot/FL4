import Fl4ProofsA64.P1.S1aActUtEnd
import Fl4ProofsA64.P1.S1aEntrySysSendA
import Fl4ProofsA64.P1.S1aEntryKeep
import Fl4ProofsA64.P1.S1aActSendEEnt
import Fl4ProofsA64.P1.S1aCUtDisj

/-!
P1 (aarch64, Wave 34 slot 4): **the per-run facts of an Endpoint Retype through `handle_invocation`, over the grown heap**, for any state (not a witness).

`E : S1aRtEnd … H … H' … q` is the bundle of a RAM Retype (`dev = false`) ending at `q`, with `new_type = 2` (the type the creation record holds), `D` the chain at the start.

* **`S1aRtEnd.tcbKeep`**: every TCB keeps `RUN_VCPU`, and every TCB but the current one keeps `STATE` (from the creation record's write frames).
* **`S1aRtEnd.rvi`**: [J] `RunVcpuInv` is carried from the start to the end of the decode, over `H'`.
* **`syscall.decode_invocation.untyped_eq`**: the `Untyped` arm of `decode_invocation` is `untyped::decode` (so `S1aRtEnd.ofExec` applies to its run).
* **`syscall.handle_invocation.untyped.run`** (`Send` shape, `is_call = false`): when the decode returned `Ok`, `handle_invocation` returns `Ok`, and `SysPlace` and [J] `RunVcpuInv` hold over `H'` at its end; **`.snRun`** is the same as `SnRun` over `H'`.
* **`syscall.handle_invocation.untyped.runX`**: also the chain with the state block kept (`S1aKD`) over `H'`, `UserOK` over `H'`, in the shape `S1aActUtEpi`'s wrappers take (the exit sets existential, with `Pin :=` **`UtPin`**: they are those of a creation record), and `SchedAct`; needs the decode-level `SchedAct` ([V?] `hsq`).
* **`rtUserSet`**, **`S1aRtEnd.userOK`**: the user words off the new objects' window are user words over `H'`.
* **`S1aRtEnd.stepEnt`**: `S1aStepEnt` over `H'` from a chain over `H'` at a later state with the same state block.

Not covered: the `Call` shape (`is_call = true`), an `Err` result of the decode, Notification (no `SysPlace` over `H'`), the syscall entry around `handle_invocation`, and any step of the run relation.

Premises: [J] `RunVcpuInv st H.tcbs s` at the start; the per-run lookups, `new_type = 2` and the decode returning `Ok`. No [S]. `runX` also takes [P] `P0.ArchTotal`, `KTab`, `A64FrameMasks`, `hfresh`, `UserOK` at the start and [V?] `hsq`.
The premises of `run` and `stepEnt` are witnessed together at the Retype state: `ut_invRunG` (`S1aActUtInvRunWit`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap} {Cs : Set U64}
  {OS OS1 Vc Uq Ub U Ac Ac0 Ac' Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s s1 q : S}
  {ia ie lo hi : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

section
variable {dev : Bool}
  (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
  (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
  (two : nt.val = 2)
include E D two

/-- **A TCB's `RUN_VCPU` word is kept, and so is the `STATE` word of every TCB but the current one.** -/
theorem S1aRtEnd.tcbWord {t k : U64} (ht : t ∈ H.tcbs) (hk : k.val = 3328 ∨ k.val = 3672)
    (hcur : k.val = 3328 → t ≠ L.curW s) : L.mem q (wa t k) = L.mem s (wa t k) := by
  obtain ⟨Q, R, sq⟩ := D.ch.blk.1
  have U := E.rt.creation
  have ta := sq.tcbs t ht
  have hk4 : k.val < 4096 := by omega
  have al : Aligned (wa t k) := field_aligned ta hk4 (by omega)
  have v : (wa t k).val = t.val + k.val := field_val ta hk4
  have notCap : ¬ W7.CapW H.tcbs H.omega H.frame (wa t k) := fun h =>
    capw_ne_hi sq h ht (K := k) (by omega) hk4 rfl
  have notNode : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → wa t k ≠ L.nodeAt s c o := fun c hc o ho e =>
    node_ne_field (sq.nodes c hc) ho ht ta hk4 e.symm
  have inHole := U.hole t .tcb ht
  simp only [HKind.bits] at inHole
  have first : L.mem s1 (wa t k) = L.mem s (wa t k) := by
    refine U.w1.mem_eq al ?_
    rintro (h | ⟨low, high⟩ | h)
    · rcases h with h | h | h
      · exact notCap h
      · rw [stA_eq] at h
        refine field_ne ta (sq.tcbs _ sq.curT) hk4 (by simp) (fun same e => ?_) h
        exact hcur (by simpa using e) same
      · exact notNode _ sq.cur _ (by simp) h
    · omega
    · rcases h with h | h | h
      · have apart := D.ch.hks.1 t .tcb ht (fun z h => by cases h)
        simp only [HKind.bits] at apart
        have fit := E.rt.sys.ly.ksw
        have small : layout.ks.WORK_UNITS.val < 788736 := by simp [layout.ks.WORK_UNITS]
        have wu : (wa (L.ksb s) layout.ks.WORK_UNITS).val = (L.ksb s).val + layout.ks.WORK_UNITS.val :=
          wadd_val (by omega)
        have := congrArg UScalar.val h
        omega
      · exact notNode _ sq.cur _ (by simp) h
      · exact notNode _ sq.cur _ (by simp) h
  have second : L.mem q (wa t k) = L.mem s1 (wa t k) := by
    refine U.E.fr.mem_eq al ?_
    rintro (h | ⟨wk, -, -⟩ | h | ⟨t', ht', h⟩)
    · exact notCap h
    · unfold WKA at wk
      omega
    · rw [show nwA st s1 = L.nodeAt s 0#u64 layout.node.DEBUG_TCBS from nodeAt_of_ksb U.w1.1 _ _] at h
      exact notNode _ D.ch.hc0 _ (by rw [debug_val]; omega) h
    · exact field_ne ta (sq.tcbs t' ht') hk4 (by simp) (fun _ e => by simp at e; omega) h
  exact second.trans first

theorem S1aRtEnd.tcbKeep : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t) ∧
    (t ≠ L.curW s → L.mem q (stA t) = L.mem s (stA t)) := fun t ht => by
  refine ⟨E.tcbWord D two ht (k := 3672#u64) (Or.inr rfl) (fun h => by simp at h), fun ne => ?_⟩
  rw [stA_eq]
  exact E.tcbWord D two ht (k := 3328#u64) (Or.inl rfl) (fun _ => ne)

/-- **[J] `RunVcpuInv` is carried to the end of the decode, over the grown heap.** -/
theorem S1aRtEnd.rvi (hRV : RunVcpuInv st H.tcbs s) : RunVcpuInv st H'.tcbs q := by
  have eT := E.rt.tcbs_en (Or.inl two) rfl
  have cur : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have curZero := hRV.zero cur E.rt.pre.nvm
  intro t ht running
  rw [eT] at ht
  have keep := E.tcbKeep D two t ht
  rw [keep.1] at running
  have other : t ≠ L.curW s := fun e => running (e ▸ curZero)
  rw [keep.2 other]
  exact hRV t ht running

end

/-- **The `Untyped` arm of `decode_invocation` is `untyped::decode`.** -/
theorem syscall.decode_invocation.untyped_eq (s : S) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64)
    (dev : Bool) :
    syscall.decode_invocation st ar s a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra =
      untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` of an Endpoint Retype** (`Send` shape): `Ok`, and `SysPlace` and [J] `RunVcpuInv` over the grown heap after (module docstring). -/
theorem syscall.handle_invocation.untyped.run {a a' : A} {cptr buf length : U64} {blk : Bool}
    {r1 : cspace.Resolved} {info : msginfo.MessageInfo}
    (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie r1.slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest
      off win)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (two : nt.val = 2) (hRV : RunVcpuInv st H.tcbs s)
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok (.Untyped p sb fi false))
    (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok extra))
    (hlen : (if info.length > msg.N_MSG_REGISTERS then
      if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok length)
    (run : syscall.decode_invocation st ar s a info.label length r1.slot (.Untyped p sb fi false) blk false false false
      buf extra = ok (core.result.Result.Ok (), q, a')) :
    syscall.handle_invocation st ar s a false blk false false cptr ⦃ r s2 _ => r = core.result.Result.Ok () ∧
      SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 false nt us aligned win) s2 extra r1.slot ∧
      RunVcpuInv st H'.tcbs s2 ⦄ := by
  have P1 := E.rt.sysPlace_ep two rfl rfl D.ch.col.«case».slot E.sys
  have hRVq := E.rvi D two hRV
  have eT := E.rt.tcbs_en (Or.inl two) rfl
  have cur : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have hct : L.curW s ∈ H'.tcbs := by rw [eT]; exact cur
  have zero : L.mem q (runVcpuA (L.curW s)) = 0#u64 :=
    (E.tcbKeep D two _ cur).1.trans (hRV.zero cur E.rt.pre.nvm)
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
  dsimp only
  rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
  dsimp only
  rw [hlen, bind_ok, run, bind_ok]
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hrs : i = sched.TS_RESTART
  · rw [ite_eq_left hrs]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨⟨Q, Rq, sq⟩, -, hX, -, hSg⟩ := E.blk
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.sysPlace sq P1 hct sched.TS_RUNNING)
      (sched.set_thread_state.rvi q _ _ Q Rq sq hct hX.1 hSg.sub hRVq (Or.inr zero))) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 ⟨rfl, h3.1, h3.2.2⟩
  · rw [ite_eq_right hrs]
    exact (WP.spec_ok _).2 ⟨rfl, P1, hRVq⟩

/-- **The new objects' window is no longer user memory.** -/
def rtUserSet (U0 : Set U64) (aligned nt us win : U64) : Set U64 :=
  {b | b ∈ U0 ∧ ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val)}

section
variable {dev : Bool}
  (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
include E

/-- **`UserOK` over the grown heap**, for the user words off the window. -/
theorem S1aRtEnd.userOK {U0 : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U0 s) :
    UserOK st H'.tcbs Cs H'.omega H' (rtUserSet U0 aligned nt us win) q :=
  E.rt.creation.userOK E.rt.kept hU

/-- **`S1aStepEnt` over the grown heap**, from a chain over it at a later state with the same state block. -/
theorem S1aRtEnd.stepEnt {U0 OS' Vc' Uq' Ub' Pt' Pp' Tb' Hr' Te' Kt' Ac'' : Set U64} {Lv' Re' bits' KLv' : U64 → Nat}
    {n' : U64} {s2 : S} (hU : UserOK st H.tcbs Cs H.omega H U0 s)
    (C : S1aChain st ar H' Cs OS' Vc' Uq' Ub' Pt' Pp' Tb' Hr' Te' Kt' Lv' Re' bits' KLv' n' ia ie Ac'' s2)
    (hk : L.ksb s2 = L.ksb s) : S1aStepEnt st H' Cs OS' (rtUserSet U0 aligned nt us win) ia ie s2 :=
  S1aStepEnt.ofChain C (E.userOK hU) (hk.trans E.rt.ksb.symm)

end

/-- **What ties the exit sets of an Endpoint Retype to a creation record**: `H2` is the heap of an `S1aRtEnd` from `s` with `new_type = 2`, and `OS2`, `Hr2`, `U2` are that record's slots, its chain's `Hr` and `U0` off its window. -/
def UtPin (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc Ub U Ac0 : Set U64) (s : S) (ia ie : Nat)
    (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (U0 : Set U64) :
    Heap → Set U64 → Set U64 → Set U64 → Prop := fun H2 OS2 Hr2 U2 =>
  ∃ (OS1 Ac' : Set U64) (s1 q : S) (lo hi : Nat) (aligned nt us dest off win : U64),
    S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi false extra H2 OS1 Ac' s1 q lo hi aligned nt us dest off win ∧
    nt.val = 2 ∧ OS2 = s1aRtSlots OS1 false nt us aligned win ∧ Hr2 = HvRt st OS2 q ∧
    U2 = rtUserSet U0 aligned nt us win

set_option maxHeartbeats 8000000 in
/-- **`untyped.run` with the chain, `UserOK` and `SchedAct`**: the shape the syscall wrappers take (exit sets existential, with `Pin := UtPin …`), and `Ok`, `SchedAct`, the current thread a TCB of `H'`.
[V?] `hsq` (`SchedAct` after the decode): not instantiated in this wave's witness files. -/
theorem syscall.handle_invocation.untyped.runX (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {a a' : A} {cptr buf length : U64} {blk : Bool} {r1 : cspace.Resolved} {info : msginfo.MessageInfo}
    (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie r1.slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest
      off win)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (two : nt.val = 2) (hRV : RunVcpuInv st H.tcbs s)
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok (.Untyped p sb fi false))
    (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok extra))
    (hlen : (if info.length > msg.N_MSG_REGISTERS then
      if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok length)
    (run : syscall.decode_invocation st ar s a info.label length r1.slot (.Untyped p sb fi false) blk false false false
      buf extra = ok (core.result.Result.Ok (), q, a'))
    (masks : A64FrameMasks st s)
    (hfresh : cdt.ensure_no_children st s r1.slot = ok (.Ok ()) → fi = 0#u64)
    (hsq : SchedAct st q) {U0 : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U0 s) :
    syscall.handle_invocation st ar s a false blk false false cptr ⦃ r s2 a2 =>
      (∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64),
        UtPin st H Cs OS Vc Ub U Ac0 s ia ie r1.slot p sb fi extra U0 H2 OS2 Hr2 U2 ∧
        r = core.result.Result.Ok () ∧ SchedAct st s2 ∧
        UserOK st H2.tcbs Cs H2.omega H2 U2 s2 ∧
        S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s s2 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s2 extra r1.slot ∧
        (∀ e, r = core.result.Result.Err e → McsPre st ar H2 Ac2 s2 a2 ∧
          syscall.mcs_preemption_point st ar s2 a2 ⦃ s2' a2' => ar.take_pending_irq a2' ⦃ irq a3 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s2' extra r1.slot ∧ RunVcpuInv st H2.tcbs s2' ⦄ ⦄) ∧
        syscall.after_invocation st ar s2 a2 r ⦃ _ s3 _ => RunVcpuInv st H2.tcbs s3 ⦄) ∧
      r = core.result.Result.Ok () ∧ SchedAct st s2 ∧ L.curW s ∈ H'.tcbs ⦄ := by
  have base := syscall.handle_invocation.untyped.run E D two hRV hlk hcap hinfo hbuf hex hlen run
  have run' : untyped.decode st ar s a info.label length r1.slot (.Untyped p sb fi false) buf extra =
      ok (core.result.Result.Ok (), q, a') :=
    (syscall.decode_invocation.untyped_eq s a info.label length blk false false false buf false).symm.trans run
  have C := E.chainD hA KT D masks D.ch.col.«case».slot (fun _ => hfresh) run' (Or.inl two)
  have cur : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have hct : L.curW s ∈ H'.tcbs := by rw [E.rt.tcbs_en (Or.inl two) rfl]; exact cur
  have chain : syscall.handle_invocation st ar s a false blk false false cptr ⦃ _ s2 _ =>
      S1aKD st ar H' Cs (s1aRtSlots OS1 false nt us aligned win) Vc Uq Ub Pt Pp Tb
        (HvRt st (s1aRtSlots OS1 false nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac' K Ty s s2 ∧
      SchedAct st s2 ⦄ := by
    unfold syscall.handle_invocation
    rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
    dsimp only
    rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
    dsimp only
    rw [hlen, bind_ok, run, bind_ok]
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    by_cases hrs : i = sched.TS_RESTART
    · rw [ite_eq_left hrs]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hsr : L.mem q (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei]; exact hrs
      obtain ⟨⟨Q, Rq, sq⟩, -⟩ := E.blk
      refine WP.spec_bind (WP.spec_and (sched.set_thread_state.running.chainDK C hct hsr)
        (sched.set_thread_state.schedAct q _ sched.TS_RUNNING sq hct hsq)) fun s3 h3 => ?_
      exact (WP.spec_ok _).2 ⟨S1aKD.tr (Set.Subset.refl _) E.rt.ksb h3.1, h3.2⟩
    · rw [ite_eq_right hrs]
      exact (WP.spec_ok _).2 ⟨⟨Ub, Set.Subset.refl _, C, E.rt.ksb⟩, hsq⟩
  refine WP.spec_mono (WP.spec_and base chain) ?_
  rintro ⟨r, s2, a2⟩ ⟨h1, h2⟩
  simp only [WP.uncurry'_pair] at h1 h2 ⊢
  obtain ⟨rfl, P, R⟩ := h1
  have pin : UtPin st H Cs OS Vc Ub U Ac0 s ia ie r1.slot p sb fi extra U0 H'
      (s1aRtSlots OS1 false nt us aligned win) (HvRt st (s1aRtSlots OS1 false nt us aligned win) q)
      (rtUserSet U0 aligned nt us win) :=
    ⟨OS1, Ac', s1, q, lo, hi, aligned, nt, us, dest, off, win, E, two, rfl, rfl, rfl⟩  -- audit:anon-ok `UtPin` is a `def` of ∃ / ∧
  have user : UserOK st H'.tcbs Cs H'.omega H' (rtUserSet U0 aligned nt us win) s2 := by
    obtain ⟨_, -, -, k⟩ := h2.1
    exact (E.userOK hU).ksb (k.trans E.rt.ksb.symm)
  exact ⟨⟨H', _, _, Ac', _, pin, rfl, h2.2, user, h2.1, P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩, rfl, h2.2, hct⟩  -- audit:anon-ok existential witnesses and conjunctions; no structure is built

/-- **`SnRun` over the grown heap** (the shape of the `Send` arms' run hook). -/
theorem syscall.handle_invocation.untyped.snRun {a a' : A} {cptr buf length : U64} {blk : Bool}
    {r1 : cspace.Resolved} {info : msginfo.MessageInfo} {AcR : Set U64}
    (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie r1.slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest
      off win)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (two : nt.val = 2) (hRV : RunVcpuInv st H.tcbs s)
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok (.Untyped p sb fi false))
    (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok extra))
    (hlen : (if info.length > msg.N_MSG_REGISTERS then
      if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok length)
    (run : syscall.decode_invocation st ar s a info.label length r1.slot (.Untyped p sb fi false) blk false false false
      buf extra = ok (core.result.Result.Ok (), q, a')) :
    SnRun st ar H' Cs (s1aRtSlots OS1 false nt us aligned win) AcR extra r1.slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.untyped.run E D two hRV hlk hcap hinfo hbuf hex hlen run) ?_
  rintro ⟨r, s2, a2⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

end Fl4ProofsA64.P1.W7.R.ST
