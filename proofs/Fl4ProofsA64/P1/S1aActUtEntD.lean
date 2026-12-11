import Fl4ProofsA64.P1.S1aActEntDGen
import Fl4ProofsA64.P1.S1aActUtSched
import Fl4ProofsA64.P1.S1aActUtEnd
import Fl4ProofsA64.P1.S1aActUtInvRun
import Fl4ProofsA64.P1.S1aActUtFam
import Fl4ProofsA64.P1.S1aActUtEpi
import Fl4ProofsA64.P1.S1aActUtCallEpi

/-!
P1 (aarch64, Wave 34 slot 2): **the `Send` / `NBSend` / `Call` entry of an Untyped Retype (an Endpoint or a Notification), with the chain over the grown heap at the exit**
(`syscall.syscall.utRetype.entD`).

The existing `.entD` entries (`S1aActEntDGen`) end in the chain over the *entry* heap `H`. A retype grows the heap, so this entry takes the
run's creation record as parameters (`H' OS1 q aligned nt us win`, pinned by `hRet`) and ends in the chain over `H'`.

* **`UbFr.subUq`**: a chain's user-frame set `Ub` (aligned) lies below the chain's frame-word bound `Uq` (`UbFr` and `FrUb`).
  **`S1aRtEnd.mono`**: `S1aRtEnd` over a smaller `Ub` (its `col` and `kc` say `∀ b ∈ Ub, …`).
* **`UtRetHook`** [V?]: the per-run premise, at the prefix's result `s2`, an arch state `a2` pinned by `Ca`, and a cptr satisfying `Arm s2 cptr`: the lookups
  of `handle_invocation` succeed on a RAM `Untyped` cap (`r1.slot = slot`), `DecPre`, `A64FrameMasks`, `hfresh` (a childless
  source has free index 0), and the decode `syscall.decode_invocation … = ok (.Ok (), q, a')` with its creation record `S1aRtEnd … H' OS1 … q …`
  over `Uq` (Slot 4's) and `RtFam nt p sb` (Wave 36: the creatable types; today an Endpoint, or a Notification from an Untyped in the kernel window). It is satisfiable only for an `Arm` that pins the prefix's result state and a `Ca` that pins the arch state
  (a pending interrupt makes the reset return `Preempted`); `utRetype_closed` (`P3/S1aActUtRetypeClosed`) takes such an `Arm` and `Ca`.
* **`syscall.syscall.utRetype.entD`**: with `hpre : S1aPre … (S1aCapArm st Arm ∧ Ca)`, `Send` / `NBSend` / `Call` ends in `S1aStepEnt` over `H'` /
  `OS' = s1aRtSlots OS1 …` / `U' = rtUserSet U …`, `SchedAct`, `CurRun`, [J] `RunVcpuInv H'.tcbs`, and the chain over `H'` with `Hr' = HvRt st OS' q`.
  The chain's `Vc Uq Pt Pp Tb Te Lv Re bits KLv K Ty` are the entry's. Built from the prefix lemmas (`prefix.addRv` / `addKeep`), Slot 4's wrappers
  (`gen.chainKD2`) with `dispatch_syscall.invGen.chainDK2` (`S1aActUtCallEpi`) and `handle_invocation.untyped.runXG`, with `untyped.decode.schedAct` (`S1aActUtSched`) supplying
  `SchedAct` at the decode's end. `hal : ∀ b ∈ Ub, Aligned b` is the alignment of the chain's `Ub` (a chain does not carry it).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start; [V?] `hRet` (`UtRetHook`, witnessed by `utRetype_closed`); `KT : KTab`.
No [S]. [V?] the `nt = 3` (Notification) branch of `RtFam` (was `UtNtOK`): the entry allows it, but no witness message creates a Notification (the window fact alone is witnessed, `ut_utWin`).
Covered: `Send` / `NBSend` / `Call` of a Retype of an Endpoint (`nt = 2`; `nt = 3` only as above) from a RAM Untyped whose retype drops no object (`hfresh`: a childless source has free index 0).
Not covered: the other object types, a source with children or a used free index (a reset that drops objects), device sources,
the shared-frame path (`mask.noShare`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **A user-frame set `Ub` of a chain lies below the chain's frame-word bound `Uq`**: `Ub`'s words are aligned words of non-device frame
caps (`UbFr`), and every such word is in `Uq` (`FrUb`). -/
theorem UbFr.subUq {OS Ub Uq : Set U64} {s : S} (h : UbFr st OS Ub s) (f : FrUb st Uq OS s)
    (hal : ∀ b ∈ Ub, Aligned b) : Ub ⊆ Uq := fun b hb => by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := h b hb
  exact f y hy ptr size rights x1 x2 x3 x4 hc bits hbits b (hal b hb) h1 h2

/-- **`S1aRtEnd` over a smaller `Ub`**: the two `Ub`-dependent fields (`col`, `kc`) only say `∀ b ∈ Ub, …`. -/
theorem S1aRtEnd.mono {s : S} {H' : Heap} {OS1 Ac' Ac0 Ub2 : Set U64} {s1 q : S} {lo hi : Nat} {aligned nt us dest off win : U64}
    {slot p sb fi : U64} (hsub : Ub2 ⊆ Ub)
    (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win) :
    S1aRtEnd st H Cs OS Vc Ub2 U Ac0 s ia ie slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win :=
  { E with
    col := { E.col with
      kb := { E.col.kb with ksU := fun b hb => E.col.kb.ksU b (hsub hb) }
      nt := fun b hb => E.col.nt b (hsub hb)
      pool := fun i h b hb => E.col.pool i h b (hsub hb) }
    kc := { E.kc with uf := fun b hb => E.kc.uf b (hsub hb) } }

variable (st ar) in
/-- **The per-run premise of the Untyped Retype entry** [V?]: at the prefix's result `s2` (with the arch state `a2` pinned by `Ca`) and a
cptr satisfying `Arm`, the lookups succeed on a RAM `Untyped` cap, the decode returns `Ok` to the pinned `q`, with the creation record
`S1aRtEnd … H' OS1 … q …` for every aligned user-frame set `Ub2` of a chain (`S1aCapCol`, `S1aArmCol`, `FrUb st Uq`) (a continuation: the bound `Uq` is only an upper bound; a closed witness proves it from the record over `Uq` by `S1aRtEnd.mono` and `UbFr.subUq`). -/
def UtRetHook (H : Heap) (Cs OS Vc Uq : Set U64) (ia ie : Nat) (U : Set U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool) (Arm : S → U64 → Prop) (Ca : A → Prop)
    (H' : Heap) (OS1 : Set U64) (q : S) (aligned nt us win : U64) : Prop :=
  ∀ {s2 : S} {a2 : A} {cptr : U64}, Arm s2 cptr → Ca a2 →
    ∃ (r1 : cspace.Resolved) (p sb fi : U64) (info : msginfo.MessageInfo) (buf length dest off : U64) (a' : A)
      (lo hi : Nat) (Ac0 Ac' : Set U64) (s1 : S),
      r1.slot = slot ∧
      cspace.lookup_slot st s2 (L.curW s2) cptr = ok (core.result.Result.Ok r1) ∧
      obj.Slot.cap st r1.slot s2 = ok (.Untyped p sb fi false) ∧
      msg.msg_info st s2 (L.curW s2) = ok info ∧
      msg.lookup_ipc_buffer st s2 false (L.curW s2) = ok buf ∧
      ipc.lookup_extra_caps st s2 (L.curW s2) buf info = ok (core.result.Result.Ok extra) ∧
      (if info.length > msg.N_MSG_REGISTERS then
        if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok length ∧
      DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac0 s2 (.Untyped p sb fi false) extra ∧
      A64FrameMasks st s2 ∧
      (cdt.ensure_no_children st s2 r1.slot = ok (.Ok ()) → fi = 0#u64) ∧
      syscall.decode_invocation st ar s2 a2 info.label length r1.slot (.Untyped p sb fi false) blk false false false buf
        extra = ok (core.result.Result.Ok (), q, a') ∧
      (∀ Ub2 : Set U64, (∀ b ∈ Ub2, Aligned b) → S1aCapCol st H OS Ub2 s2 → S1aArmCol st H Cs OS Vc Ub2 s2 → FrUb st Uq OS s2 →
        S1aRtEnd st H Cs OS Vc Ub2 U Ac0 s2 ia ie r1.slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win) ∧
      RtFam st q aligned nt us win p sb

set_option maxHeartbeats 1500000 in
/-- **A `Send` / `NBSend` / `Call` of the Untyped Retype, with the grown heap at the exit** (module docstring). -/
theorem syscall.syscall.utRetype.entD (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv) {s : S} (a : A)
    {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {Arm : S → U64 → Prop} {Ca : A → Prop} {H' : Heap} {OS1 : Set U64} {q : S} {aligned nt us win : U64}
    (hpre : S1aPre st ar s a (fun s2 a2 => S1aCapArm st Arm s2 a2 ∧ Ca a2))
    (hal : ∀ b ∈ Ub, Aligned b)
    (hRet : UtRetHook st ar H Cs OS Vc Uq ia ie U extra slot blk Arm Ca H' OS1 q aligned nt us win) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H' Cs (s1aRtSlots OS1 false nt us aligned win) (rtUserSet U aligned nt us win) ia ie s' ∧
        SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H'.tcbs s') ∧
      ∃ Ac'', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H' Cs (s1aRtSlots OS1 false nt us aligned win) Vc Uq Ub' Pt Pp Tb
          (HvRt st (s1aRtSlots OS1 false nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac'' K Ty s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧ (S1aCapArm st Arm s2 a2 ∧ Ca a2)) (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => ((RunVcpuInv st H.tcbs s2 ∧ (S1aCapArm st Arm s2 a2 ∧ Ca a2)) ∧ SchedAct st s2 ∧
      UserOK st H.tcbs Cs H.omega H U s2) ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot)
    (fun s2 a2 _ Pz2 hU2 k hq => ⟨⟨hq, SchedAct.ofCurKeep hs k, hU2⟩, Pz2⟩) hR
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with h | h | ⟨rfl, -⟩
    · exact syscall.send_range (Or.inl h)
    · exact syscall.send_range (Or.inr h)
    · exact syscall.call_range
  refine WP.spec_mono (syscall.syscall.gen.chainKD2 hA a hmm
    (Pin := fun H2 OS2 Hr2 U2 => H2 = H' ∧ OS2 = s1aRtSlots OS1 false nt us aligned win ∧ Hr2 = HvRt st OS2 q ∧
      U2 = rtUserSet U aligned nt us win) D Pz hP (fun {Ub2 s2 a2} hsub hQ D2 => ?_)) ?_
  · obtain ⟨⟨⟨hrv2, harmCa⟩, hsa2, hU2⟩, Pz2⟩ := hQ
    refine syscall.dispatch_syscall.invGen.chainDK2 hA a2 hnum (extra := extra) (slot := slot) (fun call don cptr hc => ?_)
    obtain ⟨r1, p, sb, fi, info, buf, length, dest, off, a', lo, hi, Ac0, Ac', s1, hslot, hlk, hcap, hinfo, hbuf, hex,
      hlen, hdp, masks, hfresh, hdec, hE, ntok⟩ := hRet (harmCa.1 cptr hc) harmCa.2
    have Pz2' : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra r1.slot := hslot ▸ Pz2
    have hdec' : untyped.decode st ar s2 a2 info.label length r1.slot (.Untyped p sb fi false) buf extra =
        ok (core.result.Result.Ok (), q, a') := by
      rw [← syscall.decode_invocation.untyped_eq]; exact hdec
    have hdecC : syscall.decode_invocation st ar s2 a2 info.label length r1.slot (.Untyped p sb fi false) blk call don
        false buf extra = ok (core.result.Result.Ok (), q, a') := by
      rw [syscall.decode_invocation.untyped_eq]; exact hdec'
    have hsq : SchedAct st q := by
      have h := untyped.decode.schedAct hA hdp Pz2' D2.ch.sys hcap masks (fun _ => hfresh) hsa2 a2 info.label length buf
      rw [hdec', WP.spec_ok] at h
      exact h
    rw [← hslot]
    have E2 := hE _ (fun b hb => hal b (hsub hb)) D2.ch.kc D2.ch.col D2.ch.fu
    refine WP.spec_mono (syscall.handle_invocation.untyped.runXG hA KT E2 D2
      (E2.sysPlace_fam D2 ntok rfl) (E2.rvi_fam D2 ntok hrv2) (E2.tcbs_sub D2 ntok) (E2.tcbZero D2 ntok hrv2)
      (E2.chainD_fam hA KT D2 masks D2.ch.col.«case».slot (fun _ => hfresh) hdec' ntok)
      hlk hcap hinfo hbuf hex hlen hdecC hsq hU2) ?_
    rintro ⟨r, s3, a3⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    exact h.1
  · rintro ⟨s', a'⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨H2, OS2, Hr2, U2, ⟨hH, hOS, hHr, hU2e⟩, Ac', Ub', hsub, c, k, hUo, hsa, hcr, hrv⟩ := h
    subst hH hOS hHr hU2e
    exact ⟨⟨S1aStepEnt.ofChain c.ch hUo rfl, hsa, hcr, hrv⟩, Ac', Ub', hsub, c⟩

end Fl4ProofsA64.P1.W7.R.ST
