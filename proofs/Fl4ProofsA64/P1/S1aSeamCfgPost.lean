/-
P1 (aarch64, Wave 36 slot 3): **the `Configure` decode over `Null` old slots with a zero buffer address**.

`syscall.decode_invocation.cfg_postE`: never `Err Preempted`, and `SysPlace`, [J] `RunVcpuInv`, `BlkOK` and a caller-chosen
state predicate `E` at the end, on every return path; `cfg_post` is the instance `E := True`.

Named premises: [P] `P0.ArchTotal`, `hPl : ArchPlat ar`. **The arm's per-run conditions (its domain, not general `Configure`), [V?]**: the target's old
CTABLE, VTABLE and IPC-buffer slots hold `Null`, and the buffer-address message word is `0` (`hbuf0`). A `Configure` with a
non-zero buffer is outside the run relation: there is no lemma for `VcTy` across the frame insert into the buffer slot.

**Copied walk** (approved exception): the part of `cfg_postE` from `unfold tcb.decode_configure` to the caller's restart repeats
the first half of `tcb.decode_configure.s1aPhiG` (S1aHiDelTcb), because that lemma's `derived` hook drops the `tcb.arg`
equation, so `hbuf0` cannot reach it. Cleanup: add the equations to its hooks and make this walk an instance, at the next
rebuild that already recompiles `s1aPhiG`'s dependents.

New file only.
-/
import Fl4ProofsA64.P1.S1aSeamSspPost
import Fl4ProofsA64.P1.S1aSchedActivate

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "SP" q => SysPlace st H Cs H.frame H.replies H.ntfns OS q extra slot
local notation "BK" q => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q

local macro "lbl_neP" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option hygiene false in
/-- An error exit before the restart: `?` returns the error from the stalled state. -/
local macro "cfgErr" h:term : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]
  exact (WP.spec_ok _).2 $h))

theorem tcb.derive_with_data.np (s : S) (slot data : U64) (r : core.result.Result capability.Cap error.Exc)
    (h : tcb.derive_with_data st s slot data = ok r) : NPe r := by
  unfold tcb.derive_with_data at h
  obtain ⟨c, -, h⟩ := ok_of_bind h
  obtain ⟨c1, -, h⟩ := ok_of_bind h
  have np := objects.derive_cap.np (st := st) s slot c1
  rw [h, WP.spec_ok] at np
  exact np

/-- `derive_roots` never returns `Err Preempted`. -/
theorem tcb.derive_roots.np (s : S) (t cd vd cs vs : U64)
    (r : core.result.Result (capability.Cap × capability.Cap) error.Exc)
    (h : tcb.derive_roots st s t cd vd cs vs = ok r) : NPe r := by
  have ill : error.illegal (capability.Cap × capability.Cap) = ok r → NPe r := fun h => by
    simp only [error.illegal] at h
    have e := okinj h; subst e; exact NPe.sys _
  have sub : ∀ x data (y : core.result.Result capability.Cap error.Exc), tcb.derive_with_data st s x data = ok y →
      ∀ e, y = .Err e → NPe (.Err e : core.result.Result (capability.Cap × capability.Cap) error.Exc) :=
    fun x data y hy e he => NPe.err (α := capability.Cap) (he ▸ tcb.derive_with_data.np s x data y hy)
  unfold tcb.derive_roots at h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  split at h
  · exact ill h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  split at h
  · exact ill h
  obtain ⟨r1, h1, h⟩ := ok_of_bind h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at h
    have e1 := okinj h; subst e1; exact sub _ _ _ h1 e rfl
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, -, h⟩ := ok_of_bind h
    split at h
    swap
    · exact ill h
    obtain ⟨r2, h2, h⟩ := ok_of_bind h
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok] at h
      have e1 := okinj h; subst e1; exact sub _ _ _ h2 e rfl
    | Ok c2 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨_, -, h⟩ := ok_of_bind h
      split at h
      · have e1 := okinj h; subst e1; exact NPe.ok _
      · exact ill h

variable (st) in
/-- Slot `y` holds the same capability at `q` as at `s`, or held at `s` a non-`Null` capability that R2 does not read. -/
def S1aStays (s q : S) (y : U64) : Prop :=
  capA st q y = capA st s y ∨ (¬ S1aR2Reads (capA st s y) ∧ capA st s y ≠ .Null)

theorem S1aStays.of_eq {s q : S} {y : U64} (h : capA st q y = capA st s y) : S1aStays st s q y := Or.inl h

theorem S1aStays.trans {s q r : S} {y : U64} (a : S1aStays st s q y) (b : S1aStays st q r y) : S1aStays st s r y := by
  rcases a with a | a
  swap
  · exact Or.inr a
  rcases b with b | ⟨b1, b2⟩
  · exact Or.inl (b.trans a)
  · exact Or.inr ⟨a ▸ b1, a ▸ b2⟩

set_option maxHeartbeats 3000000 in
/-- **An install over a `Null` slot leaves every other slot `S1aStays`.** -/
theorem tcb.install_tcb_cap.stays {s0 s : S} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {a : A} {target tslot index src : U64} {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7)
    (hsrc : src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hold : capA st s (slotIdx target index) = .Null) :
    tcb.install_tcb_cap st ar s a target tslot index nc src ⦃ r =>
      ∀ y ∈ OS, y ≠ slotIdx target index → S1aStays st s r.2.1 y ⦄ := by
  have hx := R.slot J ht hi
  refine tcb.install_tcb_cap.phi J hKZ hPI R Q ht hi (fun _ => hsrc) hnc
    (Φ := fun q => ∀ y ∈ OS, y ≠ slotIdx target index → S1aStays st s q y) ?_ ?_
  · refine WP.spec_mono (cdt.delete.ep8G J.del.os J.del.sca s a hx.1 hb R.jv.1.2 R.sys.sys.stz.1.1.mdbS
      (Or.inl hold)) ?_
    rintro ⟨r, s1, a1⟩ ⟨-, -, -, c1, -⟩
    try simp only [uncurry_apply_pair, WP.uncurry'_pair] at c1 ⊢
    exact fun y hy ne => .of_eq (c1 y hy ne)
  · intro q K3 R1 hsO hxy _ _ _ hw nn
    have next := (R1.sys.sys.stz.1.1.mdbS.lnk J.del.os hsO).2
    refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF J.del.os.inOS (LR.self q) hsO hx.1 hxy
      (J.del.dcan _ hx) rfl nn hw next) (cdt.insert_with_cap.srcF J.del.os hsO hx.1 hxy rfl hw next))
      fun q' ⟨⟨_, _, _, _, _, other, _⟩, turned⟩ y hy hd => ?_
    by_cases hs : y = src
    swap
    · exact (K3 y hy hd).trans (.of_eq (other y hy hs hd))
    subst hs
    rcases S1aCapSame.insertSource turned with same | ⟨unread, -⟩
    · exact (K3 y hy hd).trans (.of_eq same)
    · exact (K3 y hy hd).trans (Or.inr ⟨unread, nn⟩)

/-- Over a `Null` buffer slot `install_buffer` returns `Ok`: its only error is the deletion's preemption. -/
theorem tcb.install_buffer.okNull (hA : P0.ArchTotal ar) (s : S) (a : A) (t slot baddr : U64)
    (buffer : capability.Cap × obj.Slot) (H : Heap) (hold : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (r : core.result.Result Unit error.Exc × S × A)
    (h : tcb.install_buffer st ar s a t slot baddr buffer = ok r) : r.1 = core.result.Result.Ok () := by
  unfold tcb.install_buffer at h
  rw [tcb_slot_val] at h
  simp only [bind_ok] at h
  obtain ⟨d, hd, h⟩ := ok_of_bind h
  have np := cdt.delete.noPreempt_nullOrEp (st := st) hA s a (slotIdx t layout.tcb.SLOT_BUFFER) H
    (by rw [capA_eq]; exact (WP.spec_ok _).2 (Or.inl hold))
  rw [hd, WP.spec_ok] at np
  obtain ⟨rd, s1, a1⟩ := d
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at np h
  subst np
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨s2, -, h⟩ := ok_of_bind h
  obtain ⟨c, src⟩ := buffer
  try simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨_, -, h⟩ := ok_of_bind h
  split at h
  · obtain ⟨_, -, h⟩ := ok_of_bind h
    have e1 := okinj h; subst e1; rfl
  · have e1 := okinj h; subst e1; rfl

set_option maxHeartbeats 8000000 in
/-- **`Configure`'s decode, every return path** (module docstring), with any further state predicate `E` that holds at the entry
and is kept by each call the arm makes: the stall, the caller's restart, the two root installs, the deletion of the (`Null`)
buffer slot, `set_ipc_buffer`, `reschedule_required`. Each hook gets that call's own run and what the walk knows there. -/
theorem syscall.decode_invocation.cfg_postE (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hc : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null)
    (hv : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hb : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64) (blk call don fp : Bool) (buf : U64)
    (hbuf0 : tcb.arg st s { length := len, buf, call, slot, extra } 2#u64 = ok 0#u64)
    {E : S → Prop} (e0 : E s)
    (estall : ∀ (s1 : S) (a1 : A), smp.remote_tcb_stall st ar s a t = ok (s1, a1) →
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 →
      L.ksb s1 = L.ksb s → VsKeep st (L.ksb s) Pt s s1 → DS st H.tcbs OS Vc s s1 →
      (∀ z ∈ H.tcbs, L.mem s1 (runVcpuA z) = L.mem s (runVcpuA z)) → E s → E s1)
    (erestart : ∀ (Ty' : S → Prop) (s1 s2 : S), tcb.restart_caller st s1 = ok s2 →
      Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 →
      VsKeep st (L.ksb s) Pt s s2 → OSKeep st OS s s2 → DelR st H Cs OS Vc Uq Ac Ty' ia ie s s2 →
      (∀ z ∈ H.tcbs, L.mem s2 (runVcpuA z) = L.mem s1 (runVcpuA z)) → E s1 → E s2)
    (einstall : ∀ (index : U64) (Ty' : S → Prop) (s2 s3 : S) (a2 a3 : A) (nc : capability.Cap) (src : U64)
      (r : core.result.Result Unit error.Exc),
      index = layout.tcb.SLOT_CTABLE ∨ index = layout.tcb.SLOT_VTABLE → E s2 →
      DelR st H Cs OS Vc Uq Ac Ty' ia ie s s2 → (BK s2) → capA st s2 (slotIdx t index) = .Null → src ∈ OS →
      TcbK nc ∧ CapRt.EncWf nc →
      tcb.install_tcb_cap st ar s2 a2 t slot index nc src = ok (r, s3, a3) →
      DelR st H Cs OS Vc Uq Ac Ty' ia ie s s3 → (BK s3) → CaiFr st H.tcbs H.scs 0#u64 s2 s3 →
      (L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64) →
      (∀ y ∈ OS, y ≠ slotIdx t index → S1aStays st s2 s3 y) →
      (∀ z ∈ H.tcbs, L.mem s3 (runVcpuA z) = L.mem s2 (runVcpuA z)) → E s3)
    (ebufdel : ∀ (Ty' : S → Prop) (x y : S) (a2 a3 : A) (r : core.result.Result Unit error.Exc), E x →
      DelR st H Cs OS Vc Uq Ac Ty' ia ie s x → (BK x) → capA st x (slotIdx t layout.tcb.SLOT_BUFFER) = .Null →
      cdt.delete st ar x a2 (slotIdx t layout.tcb.SLOT_BUFFER) true = ok (r, y, a3) →
      DelR st H Cs OS Vc Uq Ac Ty' ia ie s y → (BK y) →
      (∀ z ∈ OS, z ≠ slotIdx t layout.tcb.SLOT_BUFFER → capA st y z = capA st x z) → E y)
    (eset : ∀ x y : S, E x → (BK x) → L.ksb x = L.ksb s → L.ksb y = L.ksb s → VsKeep st (L.ksb s) Pt x y →
      OSKeep st OS x y → obj.Tcb.set_ipc_buffer st t x 0#u64 = ok y → (BK y) → E y)
    (eresched : ∀ x y : S, E x → (BK x) → L.ksb x = L.ksb s → L.ksb y = L.ksb s → VsKeep st (L.ksb s) Pt x y →
      OSKeep st OS x y → sched.reschedule_required st x = ok y → (BK y) → E y) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ (SP s') ∧ RunVcpuInv st H.tcbs s' ∧ (BK s') ∧ E s' ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  obtain ⟨K', Ty', J, z⟩ : ∃ (K' : capability.Cap → Prop) (Ty' : S → Prop),
      ∃ _ : DelIn st ar H Cs OS Vc Uq Pt K' Ty' s, FinKZ st ar (L.ksb s) Pt Ty' K' :=
    ⟨_, _, J0.withVsZ z0, z0.withVsZ⟩
  have hPI := D.ch.r2.poolCaps.toIdx
  have ht := Dp.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := Dp.bxi.1.choose_spec.choose_spec.curT
  have hT := Dp.bxi.1.choose_spec.choose_spec.tcbs
  refine syscall.decode_invocation.threadR
    (Φ := fun r q => NPe r ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧ (BK q) ∧ E q)
    ⟨NPe.sys _, P, Dp.rv, Dp.bxi.blk, e0⟩ a lbl len blk call don fp buf ?_
  unfold tcb.decode
  refine WP.spec_bind (spec_eqv (smp.remote_tcb_stall.delS hA Dp J a t)) ?_
  rintro ⟨s1, a1⟩ ⟨srun, ⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 8
    refine spec_ite (fun h => absurd (hl.symm.trans h) ?_) fun _ => ?_
    · lbl_neP
  refine spec_ite (fun _ => ?_) fun h => absurd hl h
  have f1 : ∀ z ∈ H.tcbs, L.mem s1 (runVcpuA z) = L.mem s (runVcpuA z) := fun z hz =>
    h1.fld z hz 3672#u64 (by simp) (by simp)
  have e1 : E s1 := estall s1 a1 srun h1 d1.w.1 vk1 ds1 f1 e0
  have rv1 : RunVcpuInv st H.tcbs s1 :=
    Dp.rv.keep (fun y hy => by rw [stA_eq]; exact h1.fld y hy _ (by simp) (by simp)) f1
  have leaf : ∀ e : error.Exc, e ≠ .Preempted → NPe (.Err e : core.result.Result Unit error.Exc) ∧ (SP s1) ∧
      RunVcpuInv st H.tcbs s1 ∧ (BK s1) ∧ E s1 :=
    fun e ne => ⟨fun _ h => by cases h; exact ne, P.ofKeep d1.w.1 ds1.1, rv1, h1.bxi.blk, e1⟩
  have rd : ∀ x : S, L.curW x = L.curW s →
      tcb.arg st x { length := len, buf, call, slot, extra } 2#u64 =
        ok (L.mem x (core.num.U64.wrapping_add (L.curW s) 288#u64)) := by
    intro x hx
    unfold tcb.arg
    rw [cur_thread_ok, bind_ok, hx]
    unfold msg.syscall_arg
    rw [if_pos (by simp [msg.N_MSG_REGISTERS])]
    have m2 : msg.msg_register 2#u64 = ok layout.reg.X4 := by simp [msg.msg_register]
    rw [m2, bind_ok]
    exact obj.Tcb.reg.val x (hT _ hct) (by simp [layout.reg.X4]) (by simp [layout.reg.X4])
  have harg : tcb.arg st s1 { length := len, buf, call, slot, extra } 2#u64 = ok 0#u64 := by
    rw [rd s1 h1.cur, ← hbuf0, rd s rfl]
    exact congrArg ok (h1.fld _ hct 288#u64 (by simp) (by simp))
  -- the first half of `s1aPhiG` (module docstring)
  unfold tcb.decode_configure
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 0#usize _ (by simp)) (tcb.extra_with_length.np _ _ _))
    fun r ⟨result, np⟩ => ?_
  rcases r with cslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  have hcslot : cslot ∈ OS := P.ext cslot (result cslot rfl).1 (result cslot rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 1#usize _ (by simp)) (tcb.extra_with_length.np _ _ _))
    fun r ⟨result, np⟩ => ?_
  rcases r with vslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  have hvslot : vslot ∈ OS := P.ext vslot (result vslot rfl).1 (result vslot rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_np (tcb.extra_with_length.memi _ 2#usize _ (by simp)) (tcb.extra_with_length.np _ _ _))
    fun r ⟨_, np⟩ => ?_
  rcases r with bslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun vdata _ => ?_
  have dfb : tcb.derive_for_buffer st s1 0#u64 bslot = ok (.Ok (capA st s1 bslot, 0#u64)) := by
    unfold tcb.derive_for_buffer
    rw [if_pos rfl, capA_eq, bind_ok]
  rw [harg, bind_ok, dfb, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (spec_np (tcb.derive_roots.tk s1 t cdata vdata cslot vslot)
    (tcb.derive_roots.np s1 t cdata vdata cslot vslot)) fun r ⟨rs, np⟩ => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · cfgErr (leaf e (np e rfl))
  obtain ⟨cvalid, vvalid⟩ := rs cc vc rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct1 : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_bind (spec_eqv (WP.spec_and (WP.spec_and (tcb.restart_caller.delRP J Dp P D.ch.sys D.ch.sym h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK J Dp P D.ch.sys h1 d1 ds1))
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct1)))) fun s2 ⟨rrun, ⟨init, keep, os⟩, w2⟩ => ?_
  -- the two installs and the buffer
  have R2 := init.1.2
  have f2 : ∀ z ∈ H.tcbs, L.mem s2 (runVcpuA z) = L.mem s1 (runVcpuA z) := fun z hz =>
    w2.mem_eq (field_aligned (q1.tcbs z hz) (by simp) (by simp)) fun h => h.elim
      (fun e => field_ne (K1 := 3672#u64) (K2 := 3328#u64) (q1.tcbs z hz) (q1.tcbs _ hct1) (by simp) (by simp)
        (fun _ => by simp) (e.trans (stA_eq _)))
      (fun e => node_ne_field (K := 3672#u64) (q1.nodes _ q1.cur) (by rw [act_val]; omega) hz (q1.tcbs z hz) (by simp)
        e.symm)
  have p2 : E s2 := erestart Ty' s1 s2 rrun h1 (keep.2 Uq Pt J.del.vr J.fu) os R2 f2 e1
  have ic : layout.tcb.SLOT_CTABLE.val < 7 := by simp [layout.tcb.SLOT_CTABLE]
  have iv : layout.tcb.SLOT_VTABLE.val < 7 := by simp [layout.tcb.SLOT_VTABLE]
  have ib : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have fits := (hT t ht).fits
  have sne : ∀ i j : U64, i.val < 7 → j.val < 7 → i.val ≠ j.val → slotIdx t i ≠ slotIdx t j := fun i j hi hj ne e => by
    have := congrArg (·.val) e
    simp only [slotIdx_val (t := t) (by omega) hi, slotIdx_val (t := t) (by omega) hj] at this
    omega
  have oc := (R2.slot J ht ic).1
  have ov := (R2.slot J ht iv).1
  have ob := (R2.slot J ht ib).1
  have step : ∀ index : U64, index = layout.tcb.SLOT_CTABLE ∨ index = layout.tcb.SLOT_VTABLE →
      ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), DelR st H Cs OS Vc Uq Ac Ty' ia ie s q → PoolR st OS s q →
      (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) → (BK q) → (SP q) → E q → capA st q (slotIdx t index) = .Null →
      src ∈ OS → TcbK nc ∧ CapRt.EncWf nc →
      tcb.install_tcb_cap st ar q a t slot index nc src ⦃ r => r.1 = .Ok () ∧
        (DelR st H Cs OS Vc Uq Ac Ty' ia ie s r.2.1 ∧ PoolR st OS s r.2.1 ∧ ArmVsZ st H OS Vc s r.2.1 ∧
          FrC st OS s r.2.1) ∧ (BK r.2.1) ∧ (SP r.2.1) ∧ E r.2.1 ∧
        (∀ y ∈ OS, y ≠ slotIdx t index → S1aStays st q r.2.1 y) ⦄ := by
    intro index which q a nc src Rq Qq Zq bk sp eq null hsrc valid
    have hi : index.val < 7 := by rcases which with rfl | rfl <;> assumption
    have hi2 : index.val ≠ 2 := by rcases which with rfl | rfl <;> simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]
    have hi5 : index.val ≠ 5 := by rcases which with rfl | rfl <;> simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]
    refine WP.spec_mono (spec_eqv (WP.spec_and (WP.spec_and (WP.spec_and
      (tcb.install_tcb_cap.delRI J z hPI Rq Qq Zq (a := a) (slot := slot) (nc := nc) hi hi2 hi5 bk ht P.src
        (fun _ => hsrc) (fun _ => valid) (Or.inl null))
      (tcb.install_tcb_cap.stays J z hPI Rq Qq bk (a := a) (tslot := slot) ht hi hsrc (fun _ => valid) null))
      (tcb.install_tcb_cap.rvNoe J z hPI Rq Qq bk (a := a) (tslot := slot) ht hi hsrc (fun _ => valid) (Or.inl null)))
      (SysPlace.ofInstall J Rq sp (a := a) (tslot := slot) ht hi hi2 P.src (fun _ => hsrc) (fun _ => valid) hi5))) ?_
    rintro ⟨r, s3, a3⟩ ⟨run, ⟨⟨d, stays⟩, rv⟩, sp3⟩
    have okr := tcb.install_tcb_cap.okNullOrEp hA q a t slot index nc src H (Or.inl null) _ run
    exact ⟨okr, d.1, d.2.1, sp3,
      einstall index Ty' q s3 a a3 nc src r which eq Rq bk null hsrc valid run d.1.1 d.2.1 d.2.2.1 d.2.2.2.1 stays rv, stays⟩
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  have sp2 : SP s2 := P.ofKeep R2.jv.ksb os
  have c2 : capA st s2 (slotIdx t layout.tcb.SLOT_CTABLE) = .Null := (os.capA oc).trans hc
  have v2 : capA st s2 (slotIdx t layout.tcb.SLOT_VTABLE) = .Null := (os.capA ov).trans hv
  have b2 : capA st s2 (slotIdx t layout.tcb.SLOT_BUFFER) = .Null := (os.capA ob).trans hb
  have still : ∀ (q r : S) (y : U64), S1aStays st q r y → capA st q y = .Null → capA st r y = .Null :=
    fun q r y h n => h.elim (fun e => e.trans n) (fun h => absurd n h.2)
  refine rq_bind (Ψ := fun r q => NPe r ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧ (BK q) ∧ E q) (Q1 := fun q => (DelR st H Cs OS Vc Uq Ac Ty' ia ie s q ∧ PoolR st OS s q ∧ ArmVsZ st H OS Vc s q ∧
      FrC st OS s q) ∧ (BK q) ∧ (SP q) ∧ E q ∧ capA st q (slotIdx t layout.tcb.SLOT_VTABLE) = .Null ∧
      capA st q (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (WP.spec_mono (step _ (Or.inl rfl) s2 a1 _ _ R2 init.2.1 init.2.2 init.1.1.blk sp2 p2 c2 hcslot cvalid)
      fun r h => ⟨fun _ => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        still _ _ _ (h.2.2.2.2.2 _ ov (sne _ _ iv ic (by simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]))) v2,
        still _ _ _ (h.2.2.2.2.2 _ ob (sne _ _ ib ic (by simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_BUFFER]))) b2⟩,
        fun e he => by rw [h.1] at he; cases he⟩) fun s3 a3 p3 => ?_
  obtain ⟨d3, bk3, sp3, e3, v3, b3⟩ := p3
  refine rq_bind (Ψ := fun r q => NPe r ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧ (BK q) ∧ E q) (Q1 := fun q => DelR st H Cs OS Vc Uq Ac Ty' ia ie s q ∧ (BK q) ∧ (SP q) ∧ E q ∧
      capA st q (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (WP.spec_mono (step _ (Or.inr rfl) s3 a3 _ _ d3.1 d3.2.1 d3.2.2 bk3 sp3 e3 v3 hvslot vvalid)
      fun r h => ⟨fun _ => ⟨h.2.1.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        still _ _ _ (h.2.2.2.2.2 _ ob (sne _ _ ib iv (by simp [layout.tcb.SLOT_VTABLE, layout.tcb.SLOT_BUFFER]))) b3⟩,
        fun e he => by rw [h.1] at he; cases he⟩) fun s4 a4 p4 => ?_
  obtain ⟨R4, bk4, sp4, e4, b4⟩ := p4
  have hx := R4.slot J ht ib
  refine rq_bind (Ψ := fun r q => NPe r ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧ (BK q) ∧ E q) (Q1 := fun q => NPe (.Ok () : core.result.Result Unit error.Exc) ∧ (SP q) ∧ RunVcpuInv st H.tcbs q ∧
      (BK q) ∧ E q) ?_ fun _ _ h => (WP.spec_ok _).2 h
  refine WP.spec_mono (spec_eqv (tcb.install_buffer.phiG (s0 := s) J P.core0 R4 (a := a4) (slot := slot)
    (baddr := 0#u64) (buffer := (capA st s1 bslot, 0#u64)) ht P.src (by simp) (fun h => absurd rfl h)
    (Φ := fun x => (BK x) ∧ (SP x) ∧ RunVcpuInv st H.tcbs x ∧ E x) ?_ ?_ (fun _ _ _ h => absurd rfl h))) ?_
  · refine WP.spec_mono (spec_eqv (WP.spec_and (cdt.delete.delR J R4 hx)
      (cdt.delete.ep8G J.del.os J.del.sca s4 a4 hx.1 bk4 R4.jv.1.2 R4.sys.sys.stz.1.1.mdbS (Or.inl b4)))) ?_
    rintro ⟨r, y, a5⟩ ⟨run, R5, bk5, -, -, c5, -⟩
    exact ⟨bk5, SysPlace.ofDelR sp4 R5 R4.jv.ksb, R5.jv.1.1.2, ebufdel Ty' s4 y a4 a5 r e4 R4 bk4 b4 run R5 bk5 c5⟩
  · intro q r h hq hr mem k rvk bkk which
    refine ⟨bkk h.1, h.2.1.ofKeep (hr.trans hq.symm) k, rvk h.2.2.1, ?_⟩
    rcases which with w | w
    · exact eset q r h.2.2.2 h.1 hq hr mem k w (bkk h.1)
    · exact eresched q r h.2.2.2 h.1 hq hr mem k w (bkk h.1)
  · intro r ⟨run, h⟩
    have okr := tcb.install_buffer.okNull hA s4 a4 t slot 0#u64 _ H b4 _ run
    exact ⟨fun _ => ⟨NPe.ok _, h.2.1, h.2.2.1, h.1, h.2.2.2⟩, fun e he => by rw [okr] at he; cases he⟩

/-- **`Configure`'s decode, every return path** (module docstring). -/
theorem syscall.decode_invocation.cfg_post (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SP s) (hc : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null)
    (hv : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hb : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64) (blk call don fp : Bool) (buf : U64)
    (hbuf0 : tcb.arg st s { length := len, buf, call, slot, extra } 2#u64 = ok 0#u64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ (SP s') ∧ RunVcpuInv st H.tcbs s' ∧ (BK s') ⦄ :=
  WP.spec_mono (syscall.decode_invocation.cfg_postE hA hPl D Dp P hc hv hb a hl len blk call don fp buf hbuf0
    (E := fun _ => True) True.intro (fun _ _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ _ _ _ => True.intro)) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
