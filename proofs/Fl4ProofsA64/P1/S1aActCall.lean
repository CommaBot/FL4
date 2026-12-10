import Fl4ProofsA64.P1.S1aActArmEnt
import Fl4ProofsA64.P1.S1aCCallV
/-!
P1 (aarch64, A64-P1 Wave-29 slot 5): **the error reply of a `SysCall` on the S1a chain, without `XferHyps`**, and the per-run
facts `CaRun` of the `SysCall` shape on the CNode `Copy` / `Mint`, `SetTLSBase`, `SetFlags` and Domain arms.

* **`CJ.schedAct`**, **`CJ.rvSt`**, **`CJ.sysPlace`**: what the walk invariant `CJ` (S1aCCallV) of a reply gives at its end: `SchedAct`
  (`XJX.act` / `.cur` / `.lv.idle` / `.fr`, as `do_ipc_transfer.schedActV`), every `STATE` / `RUN_VCPU` word (`XJX.fr`), the placement
  (`OSKeep` and the kernel base, `SysPlace.keepO`).
* **`syscall.reply_error.schedActC`**: `reply_error` keeps `SchedAct` at a chain state (`reply_error.cj`); no `XferHyps` / `XG` / `UserOK`.
* **`syscall.reply_error.run`**: `reply_error` at a chain state keeps `BlkOK`, `SysPlace` and every `STATE` / `RUN_VCPU` word.
* **`syscall.handle_invocation.run_of_decC`**: the tail of `handle_invocation` in the `SysCall` shape (`is_call`, blocking, donating,
  `first_phase = false`) from a decode post: `reply_success_empty` before the restart, `reply_error` on `Err (Sys _)`.
* **`CnCpArm.caRun`**, **`TlsArm.caRun`**, **`FlagsArm.caRun`**, **`DomainArm.caRun`**: so `CaRun` holds on those arms (the W25 `…Arm.snRun`
  for the `SysCall` shape), given the arm's chain decode `KDec`.
* **`InvDec.ofNtfnC`**, **`InvDec.ofCnCpC`**, **`InvDec.ofG2C`**: the decode hook of `S1aActInv` with `call = true` on those arms; its
  `reply_error` clause is `reply_error.schedActC` at the decode's post state.

Premises: [P] `P0.ArchTotal`; the state facts `SchedAct s`, `SysPlace`. No new `[J]`/`[S]`/`[W]`. New file only.
Needs `syscall.reply_error.cj` (S1aCCallV, W29 batch).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

/-! ## What a reply's walk `CJ` gives -/

theorem CJ.schedAct {s s' : S} (h : CJ st H Cs OS Vc ia ie Ac s s') (hs : SchedAct st s) (hcT : L.curW s ∈ H.tcbs) :
    SchedAct st s' := by
  have J := h.1.1.1.1
  refine hs.keep' (Or.inl J.act) J.cur J.lv.idle ?_ ?_
  · rw [stA_eq]; exact J.fr _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact J.fr _ hcT _ (by simp) (by simp) (by simp) (by simp)

theorem CJ.rvSt {s s' : S} (h : CJ st H Cs OS Vc ia ie Ac s s') : RvSt st H.tcbs s s' := fun y hy =>
  ⟨by rw [stA_eq]; exact h.1.1.1.1.fr y hy _ (by simp) (by simp) (by simp) (by simp),
    h.1.1.1.1.fr y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)⟩

theorem CJ.sysPlace {s s' : S} (h : CJ st H Cs OS Vc ia ie Ac s s')
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot :=
  P.keepO h.1.1.1.2 h.1.1.2.1

/-! ## `reply_error` at a chain state -/

/-- **`reply_error` keeps `SchedAct`** at a chain state (module docstring). -/
theorem syscall.reply_error.schedActC {s : S} (t : U64) (e : error.SysError) (D : CD Ub s) (ht : t ∈ H.tcbs)
    (hs : SchedAct st s) : syscall.reply_error st s t e ⦃ s' => SchedAct st s' ⦄ :=
  WP.spec_mono (syscall.reply_error.cj (Ac := Ac) t e D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks ht)
    fun _ hf => hf.schedAct hs D.ch.blk.1.choose_spec.choose_spec.curT

/-- **`reply_error` keeps `BlkOK`, `SysPlace` and every `STATE` / `RUN_VCPU` word** at a chain state. -/
theorem syscall.reply_error.run {s : S} (t : U64) (e : error.SysError) (D : CD Ub s) (ht : t ∈ H.tcbs)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) :
    syscall.reply_error st s t e ⦃ s' => (BK s') ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧
      RvSt st H.tcbs s s' ⦄ :=
  WP.spec_mono (syscall.reply_error.cj (Ac := Ac) t e D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks ht)
    fun _ hf => ⟨(CJ.post D.I hf).1.2.2.1, hf.sysPlace P, hf.rvSt⟩

/-! ## `CaRun` on the decode arms -/

set_option maxHeartbeats 4000000 in
/-- **The tail of `handle_invocation`, `SysCall` shape, from a decode post** (module docstring): when the decode is never preempted and
posts `SysPlace` (of some pair), `RunVcpuInv` and a chain state, the run returns `Ok ()` with `SysPlace` of the entry's pair and
`RunVcpuInv`. -/
theorem syscall.handle_invocation.run_of_decC {s : S} (a : A) (cptr : U64) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {r1 cap buf info e}
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok cap) (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e))
    {extra' : Aeneas.Std.Array obj.Slot 3#usize} {slot' : U64}
    (dec : ∀ length, syscall.decode_invocation st ar s a info.label length r1.slot cap true true true false buf e ⦃ r s1 _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra' slot' ∧ RunVcpuInv st H.tcbs s1 ∧
        S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1 ⦄) :
    syscall.handle_invocation st ar s a true true true false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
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
  rintro ⟨r3, s1, a1⟩ ⟨hnp, P1', R1, ⟨Ub1, -, D1, -⟩⟩
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot := Pz.swapTy P1'
  have B1 : BK s1 := D1.ch.blk
  rcases r3 with u | e1
  · step with obj.Tcb.state.spec as ⟨i, ei⟩
    by_cases hr : i = sched.TS_RESTART
    · rw [ite_eq_left hr]
      have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei]; exact hr
      simp only [↓reduceIte]
      refine WP.spec_bind (WP.spec_and (msg.reply_success_empty.sysPlace B1 P1 hct)
        (msg.reply_success_empty.rvSt B1.1.choose_spec.choose_spec.tcbs hct)) ?_
      rintro s2 ⟨⟨h2, P2, -, e2⟩, v2⟩
      have R2 : RunVcpuInv st H.tcbs s2 := R1.rvSt v2
      have hz : L.mem s2 (runVcpuA (L.curW s)) = 0#u64 :=
        R2.zero hct (by rw [e2, hsr]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
      obtain ⟨⟨Q, Rq, q⟩, -, hX, -, hSg⟩ := h2
      refine WP.spec_bind (WP.spec_and (sched.set_thread_state.sysPlace q P2 hct sched.TS_RUNNING)
        (sched.set_thread_state.rvi s2 _ _ Q Rq q hct hX.1 hSg.sub R2 (Or.inr hz))) fun s3 h3 => ?_
      exact (WP.spec_ok _).2 ⟨rfl, h3.1, h3.2.2⟩
    · rw [ite_eq_right hr]
      exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
  · cases e1 with
    | Preempted => exact absurd rfl (hnp _ rfl)
    | Fault f => exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
    | Lookup f => exact (WP.spec_ok _).2 ⟨rfl, P1, R1⟩
    | Sys k =>
      simp only [↓reduceIte]
      refine WP.spec_bind (syscall.reply_error.run (L.curW s) k D1 hct P1) fun s2 h2 => ?_
      exact (WP.spec_ok _).2 ⟨rfl, h2.2.1, R1.rvSt h2.2.2⟩

/-- `CaRun` from the run of `handle_invocation` in the `SysCall` shape. -/
theorem CaRun.of_run {s : S} {a : A} {cptr : U64}
    (h : syscall.handle_invocation st ar s a true true true false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  refine WP.spec_mono h ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

/-- A decode post with the chain decode `KDec`. -/
theorem KDec.and_post {s : S} {a : A} {cptr : U64} (hK : KDc Ub s a cptr true true true false) {r1 cap buf info e}
    (hlk : cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s = ok cap) (hinfo : msg.msg_info st s (L.curW s) = ok info)
    (hbuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (hex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e)) {Q : _ → S → A → Prop}
    (length : U64) (hp : syscall.decode_invocation st ar s a info.label length r1.slot cap true true true false buf e ⦃ r s1 a1 =>
      Q r s1 a1 ⦄) :
    syscall.decode_invocation st ar s a info.label length r1.slot cap true true true false buf e ⦃ r s1 a1 =>
      Q r s1 a1 ∧ S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1 ⦄ :=
  WP.spec_mono (WP.spec_and hp (hK r1 cap buf info e length hlk hcap hinfo hbuf hex)) fun r h => by
    obtain ⟨_, _, _⟩ := r; exact h

/-- **`CaRun` holds on the CNode `Copy` / `Mint` arm**. -/
theorem CnCpArm.caRun {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : CnCpArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, p, rr, gs, g, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.cnode_post (ar := ar) (Vc := Vc) (Uq := Uq) (Pt := Pt) D.I Dp Pp' D.ch.sys D.ch.sym hcap a
      hlbl length true true true buf)) fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

/-- **`CaRun` holds on the `SetTLSBase` arm**. -/
theorem TlsArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : TlsArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.tls_post hA D.I Dp Pp' D.ch.sys D.ch.sym a hlbl length true true true buf)) fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

/-- **`CaRun` holds on the `SetFlags` arm**. -/
theorem FlagsArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : FlagsArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.flags_post hA D.I Dp Pp' D.ch.sys D.ch.sym a hlbl length true true true buf)) fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

/-- **`CaRun` holds on the Domain cap arm**. -/
theorem DomainArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDc Ub s a cptr true true true false) (harm : DomainArm st s cptr) :
    CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, buf, info, e, hlk, hcap, hinfo, hbuf, hex⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.domain_post hA D.I Dp Pp' D.ch.sys D.ch.sym a info.label length true true true buf))
    fun r h => by obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

/-! ## The decode hook with `call = true` -/

/-- The `reply_error` clause of `InvDec` from the chain decode at the post state. -/
theorem InvDec.replyC {s s1 : S} (D : CD Ub s)
    (hk : S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1) (hsa : SchedAct st s1)
    (e2 : error.SysError) : syscall.reply_error st s1 (L.curW s) e2 ⦃ s2 => SchedAct st s2 ⦄ := by
  obtain ⟨Ub1, -, D1, -⟩ := hk
  exact syscall.reply_error.schedActC _ e2 D1 D.ch.blk.1.choose_spec.choose_spec.curT hsa

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the CNode `Copy` / `Mint` arm, `SysCall` shape** (`InvDec.ofCnCp` with `call = true`). -/
theorem InvDec.ofCnCpC {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hKD : KDc Ub s a cptr true true true false)
    (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : CnCpArm st s cptr) :
    ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', p, rr, gs, g, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  have hl4 : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint ∨
      info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate :=
    hl.elim Or.inl fun h => Or.inr (Or.inl h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.cnode4Act Dp Pp' D.ch.sys ec hs a hl4 rfl length true true true false buf))
    (syscall.decode_invocation.cnNP (st := st) (ar := ar) s a hl e true true true buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
  exact ⟨hk, hsa, fun h => hnp _ h rfl, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the Notification signal arm, `SysCall` shape** (`InvDec.ofNtfn` with `call = true`). -/
theorem InvDec.ofNtfnC (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hKD : KDc Ub s a cptr true true true false) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (harm : NtfnArm st s cptr) : ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', nn, b, rv, buf', info', e', hlk, hcap, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.sendArm.act hA D Dp Pp' ec a (Or.inl ⟨nn, b, true, rv, rfl⟩) length true true true
      false buf hs)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hsa, hnp, -⟩ := h
  exact ⟨hk, hsa, hnp, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the G2 arms, `SysCall` shape** (`InvDec.ofG2` with `call = true`). -/
theorem InvDec.ofG2C (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecG2 st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : G2Arm st s cptr) :
    ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := KDec.ofSnG2 (a := a) hA D hDec true true true false r1 cap buf info e length er ec ei eb er2
  rcases harm with ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ |
    ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ | ⟨r1', buf', info', e', hlk, hcap, hi, hb, he⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.tlsAct hA Dp hs a hl length r1.slot true true true false buf))
      (syscall.decode_invocation.tlsNP (st := st) (ar := ar) hA s a hl true true true buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, hnp, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.flagsAct hA Dp hs a hl length r1.slot true true true false buf))
      (syscall.decode_invocation.flagsNP (st := st) (ar := ar) hA s a hl true true true buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, fun h => hnp _ h rfl, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.domainAct hA Dp hs a info.label length r1.slot true true true false buf))
      (syscall.decode_invocation.domainNP (st := st) (ar := ar) hA s a info.label length r1.slot e true true true
        buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, fun h => hnp _ h rfl, fun _ e2 _ => InvDec.replyC D hk hsa e2⟩

end Fl4ProofsA64.P1.W7.R.ST
