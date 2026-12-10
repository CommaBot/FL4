/-
P1 (aarch64, A64-P1 Wave-25 slot 5, part 2): **the per-run facts `SnRun` of the CNode `Copy` / `Mint` arm, `Send` / `NBSend` shape, at any chain state**.

* **`CnCpArm`**: the arm condition: the invocation's lookups succeed and give a CNode cap, and the message label is `CNodeCopy` or `CNodeMint`.
* **`cnW_ne_st`**: another thread's `STATE` word is outside the CNode decode's footprint.
* **`syscall.decode_invocation.cnode_post`**: the CNode `Copy` / `Mint` arm (never `Err Preempted`, S1aEntryW25S5Np) posts `SysPlace`, `BlkOK` and `RunVcpuInv`
  (every other thread's `STATE` and every `RUN_VCPU` word are kept; the caller runs no VCPU by `rv` / `nvm` of `DecPre`).
* **`SysPlace.swapTy`**: the placement of one `(extra, slot)` pair at a later state from the placement of another pair there (only `ty` and `wu` depend on the state).
* **`syscall.handle_invocation.cnode.run`**: on that arm, with `is_call = false`, `first_phase = false`, at a chain state: `Ok ()`, `SysPlace`, `RunVcpuInv`.
* **`CnCpArm.snRun`**: so `SnRun` holds on that arm.
Only the `Send` / `NBSend` shape; the `SysCall` shape (`reply_error` on a decode error) keeps `CaRun`. Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW25S5Np
import Fl4ProofsA64.P1.S1aEntryW24S4Top
import Fl4ProofsA64.P1.S1aEntryW20S2RunP

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **The arm**: the invocation's lookups succeed and give a CNode cap, and the message label is `CNodeCopy` or `CNodeMint`. -/
def CnCpArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 p rr gs g buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.CNode p rr gs g) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    (info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint)

/-- **Another thread's `STATE` word is outside the CNode decode's footprint.** -/
theorem cnW_ne_st {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {Sg : Set U64}
    (hO : OSOK H.tcbs H.omega Sg OS)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) {t : U64} (ht : t ∈ H.tcbs) (hne : t ≠ L.curW s) :
    ¬ CnW st ∅ {b | InOS OS b} ∅ s (wa t 3328#u64) := by
  have hta := q.tcbs t ht
  have hal : Aligned (wa t 3328#u64) := field_aligned hta (by simp) (by simp)
  rintro ((⟨t', ht', -⟩ | ⟨hin, -⟩) | e | e)
  · exact absurd ht' (Set.notMem_empty _)
  · exact capw_ne_hi q (os_capw hO hal (Or.inr ⟨hin, Set.notMem_empty _⟩)) ht (K := 3328#u64) (by simp) (by simp) rfl
  · exact field_ne (K1 := 3328#u64) (K2 := 3328#u64) hta (q.tcbs (L.curW s) q.curT) (by simp) (by simp)
      (fun h => absurd h hne) (by rw [e, stA_eq])
  · exact node_ne_field (q.nodes _ q.cur) (o := layout.node.SCHED_ACTION) (by simp) ht hta (by simp) e.symm

set_option maxHeartbeats 4000000 in
/-- **The CNode `Copy` / `Mint` arm of `decode_invocation` keeps `RunVcpuInv` and `BlkOK`** (module docstring). -/
theorem syscall.decode_invocation.cnode_rvi {s : S} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      RunVcpuInv st H.tcbs s' ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have cq : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      CnPQ st H Cs Ac OS s s' ⦄ := syscall.decode_invocation.cnodeG (P := CnPQ st H Cs Ac OS s)
    ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, D.bxi.blk⟩ a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_q P.os P.win q P.ty B.sys.stz.1.1 D.bxi.blk D.run P.ext a hl5 cap hc)
  refine WP.spec_mono cq ?_
  rintro ⟨_, s', _⟩ ⟨⟨-, hWr⟩, -, hBk⟩
  refine ⟨fun y hy h0 => ?_, hBk⟩
  have hct : L.curW s ∈ H.tcbs := q.curT
  have rvy : L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) :=
    WritesIn.mem_eq hWr (field_aligned (q.tcbs y hy) (K := 3672#u64) (by simp) (by simp))
      (cnW_ne_lnk P.os q hy (K' := 3672#u64) (Or.inr (by simp)))
  by_cases hyc : y = L.curW s
  · subst hyc
    exact absurd (by rw [rvy]; exact D.rv.zero hct D.nvm) h0
  · have sty : L.mem s' (stA y) = L.mem s (stA y) := by
      rw [stA_eq]
      exact WritesIn.mem_eq hWr (field_aligned (q.tcbs y hy) (K := 3328#u64) (by simp) (by simp))
        (cnW_ne_st P.os q hy hyc)
    rw [sty]
    exact D.rv y hy (by rw [← rvy]; exact h0)

/-- **The placement of one `(extra, slot)` pair at a later state from another pair's there** (only `ty` and `wu` depend on the state). -/
theorem SysPlace.swapTy {Rp Nt : Set U64} {extra' : Aeneas.Std.Array obj.Slot 3#usize} {slot' : U64} {s s' : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (Q : SysPlace st H Cs H.frame Rp Nt OS s' extra' slot') :
    SysPlace st H Cs H.frame Rp Nt OS s' extra slot :=
  { heap := P.heap, os := P.os, win := P.win, ty := Q.ty, core0 := P.core0, ext := P.ext, src := P.src,
    slotw := P.slotw, wu := Q.wu }

set_option maxHeartbeats 4000000 in
/-- **The CNode `Copy` / `Mint` arm of `decode_invocation`**: not preempted, posts `SysPlace`, `RunVcpuInv`, `BlkOK` (module docstring). -/
theorem syscall.decode_invocation.cnode_post {Vc Uq Pt : Set U64} {s : S} {p rr gs g : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.CNode p rr gs g) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.CNode p rr gs g)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (len : U64) (blk call don : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.CNode p rr gs g) blk call don false buf extra ⦃ r s' _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧ RunVcpuInv st H.tcbs s' ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have np := syscall.decode_invocation.cnNP (st := st) (ar := ar) s a hl (slot := slot) (len := len) (p := p) (r := rr)
    (gs := gs) (g := g) extra blk call don buf
  have pl := syscall.decode_invocation.cnode_cpPlace (ar := ar) (Ub := Uq) (Pt := Pt) (Vc := Vc) (ia := ia) (ie := ie) D P B Y
    I.del.vr hcap a hl (by rfl) len blk call don false buf
  have rv := syscall.decode_invocation.cnode_rvi (ar := ar) D P B hcap a hl (by rfl) len blk call don false buf
  refine WP.spec_mono (WP.spec_and (WP.spec_and np pl) rv) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **The tail of `handle_invocation` (`Send` / `NBSend` shape, `first_phase = false`) from a decode post**: when `decode_invocation` is never preempted and posts
`SysPlace` (of some pair), `RunVcpuInv` and `BlkOK`, the whole run returns `Ok ()` with `SysPlace` of the entry's pair and `RunVcpuInv`. -/
theorem syscall.handle_invocation.run_of_dec {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {r1 cap buf info e}
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok cap) (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e))
    {extra' : Aeneas.Std.Array obj.Slot 3#usize} {slot' : U64}
    (dec : ∀ length, syscall.decode_invocation st ar s a info.label length r1.slot cap blk false don false buf e ⦃ r s1 _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra' slot' ∧ RunVcpuInv st H.tcbs s1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
  dsimp only
  rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
  dsimp only
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
  · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
  refine WP.spec_bind (dec length) ?_
  rintro ⟨r3, s1, a1⟩ ⟨hnp, P1', R1, B1⟩
  try simp only [WP.uncurry'_pair] at hnp P1' R1 B1 ⊢
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot := Pz.swapTy P1'
  have tail : ∀ s2 : S, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → RunVcpuInv st H.tcbs s2 →
      L.mem s2 (stA (L.curW s)) = sched.TS_RESTART →
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING ⦃ s3 =>
        SysPlace st H Cs H.frame H.replies H.ntfns OS s3 extra slot ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
    intro s2 h2 P2 R2 e2
    have hz : L.mem s2 (runVcpuA (L.curW s)) = 0#u64 := R2.zero hct (by rw [e2]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
    obtain ⟨⟨Q, Rq, q⟩, -, hX, -, hSg⟩ := h2
    exact WP.spec_mono (WP.spec_and (sched.set_thread_state.sysPlace q P2 hct sched.TS_RUNNING)
      (sched.set_thread_state.rvi s2 _ _ Q Rq q hct hX.1 hSg.sub R2 (Or.inr hz))) fun _ h => ⟨h.1, h.2.2⟩
  rcases r3 with u | e1
  · try dsimp only
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    by_cases hr : i = sched.TS_RESTART
    · rw [ite_eq_left hr]
      have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei]; exact hr
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine WP.spec_bind (tail s1 B1 P1 R1 hsr) fun s3 h3 => ?_
      exact (WP.spec_ok _).2 ⟨rfl, h3⟩
    · rw [ite_eq_right hr]
      exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
  · cases e1 with
    | Preempted => exact absurd rfl (hnp _ rfl)
    | Fault f => exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
    | Lookup f => exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
    | Sys k =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩

/-- **`handle_invocation` on the CNode `Copy` / `Mint` arm, `Send` / `NBSend` shape** (module docstring). -/
theorem syscall.handle_invocation.cnode.run {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : CnCpArm st s cptr) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, p, rr, gs, g, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  exact syscall.handle_invocation.run_of_dec a cptr blk don D Pz hlk hcap hinfo hbuf hex fun length =>
    syscall.decode_invocation.cnode_post (ar := ar) (Vc := Vc) (Uq := Uq) (Pt := Pt) D.I Dp Pp' D.ch.sys D.ch.sym hcap a
      hlbl length blk false don buf

/-- **`SnRun` holds on the CNode `Copy` / `Mint` arm** (`Send` / `NBSend` shape). -/
theorem CnCpArm.snRun {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : CnCpArm st s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.cnode.run a cptr blk false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

end Fl4ProofsA64.P1.W7.R.ST
