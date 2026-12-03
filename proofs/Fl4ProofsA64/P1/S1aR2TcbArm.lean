/-
P1 (aarch64): R2 across the TCB arms that install capabilities: SetSpace, Configure, SetIPCBuffer,
SetTimeoutEndpoint, SetHighVSpace and SetEPTRoot (A64-S1A gen 41).

The walks are `S1aHiDelTcb`'s at the predicate `S1aTcbKeep`: R2, and no new table reference since the entry.
Case fact: `HiDelTy`. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Install

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt U Ac Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The derived capabilities -/

theorem tcb.derive_with_data.s1aRel (s : S) (slot data : U64) :
    tcb.derive_with_data st s slot data ⦃ r => ∀ d, r = .Ok d →
      S1aCopyRel d (capA st s slot) ∧ S1aDerived d ⦄ := by
  unfold tcb.derive_with_data
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (Pₘ := fun c => S1aCopyRel c (capA st s slot)) ?_ fun c first =>
    WP.spec_mono (objects.derive_cap.s1aRel (st := st) s slot c) fun _ h d e =>
      ⟨(h d e).1.trans first, (h d e).2⟩
  split
  · exact WP.spec_mono (objects.update_cap_data.s1aRel false data _) fun _ h => h.1
  · exact (WP.spec_ok _).2 (.refl _)

theorem vspace.is_valid_vtable_root.root {c : capability.Cap} (h : vspace.is_valid_vtable_root c = ok true) :
    S1aInstallRoot c := by
  cases c <;> simp only [vspace.is_valid_vtable_root] at h <;> (repeat' split at h) <;>
    first
    | exact absurd (okinj h) (by decide)
    | (subst_vars; exact Or.inl ⟨_, _, rfl⟩)
    | (subst_vars; exact Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))

theorem tcb.derive_roots.s1aRoots (s : S) (t cd vd cs vs : U64) :
    tcb.derive_roots st s t cd vd cs vs ⦃ r => ∀ cc vc, r = .Ok (cc, vc) →
      ¬ S1aR2Reads cc ∧ (S1aR2Reads vc → vc = capA st s vs ∧ S1aInstallRoot vc) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have fail : ∀ e : error.Exc, (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (capability.Cap × capability.Cap) (core.convert.FromSame error.Exc) (.Err e)
      ok r) ⦃ r => ∀ cc vc, r = .Ok (cc, vc) →
        ¬ S1aR2Reads cc ∧ (S1aR2Reads vc → vc = capA st s vs ∧ S1aInstallRoot vc) ⦄ := fun e => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  unfold tcb.derive_roots
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (P0.cdt.slot_cap_long_running_delete.p0 st s _ hS) fun b _ => ?_
  split
  · simp [error.illegal]
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (P0.cdt.slot_cap_long_running_delete.p0 st s _ hS) fun b1 _ => ?_
  split
  · simp [error.illegal]
  refine WP.spec_bind (tcb.derive_with_data.wf s cs cd) fun r _ => ?_
  rcases r with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.tcb.is_cnode.p0 val)) fun b2 hb2 => ?_
  split
  swap
  · simp [error.illegal]
  rename_i isCnode
  refine WP.spec_bind (tcb.derive_with_data.s1aRel s vs vd) fun r1 rel => ?_
  rcases r1 with val1 | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.vspace.is_valid_vtable_root.p0 val1)) fun b3 hb3 => ?_
  split
  swap
  · simp [error.illegal]
  rename_i isRoot
  refine (WP.spec_ok _).2 fun cc vc e => ?_
  cases e
  have cnode : tcb.is_cnode val = ok true := isCnode ▸ hb2.1
  refine ⟨?_, fun reads => ?_⟩
  · revert cnode
    cases val <;> intro cnode <;> first
      | exact fun h => h
      | (simp only [tcb.is_cnode] at cnode; exact absurd (okinj cnode) (by decide))
  obtain ⟨copied, derived⟩ := rel val1 rfl
  exact ⟨derived.same copied reads, vspace.is_valid_vtable_root.root (isRoot ▸ hb3.1)⟩

theorem tcb.derive_for_buffer.s1aDerived (s : S) (baddr bslot : U64) :
    tcb.derive_for_buffer st s baddr bslot ⦃ r => ∀ c src, r = .Ok (c, src) → src ≠ 0#u64 → S1aDerived c ⦄ := by
  unfold tcb.derive_for_buffer
  split
  · rw [capA_eq, bind_ok]
    rw [WP.spec_ok]
    intro c src e nz
    cases e
    exact absurd rfl nz
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (objects.derive_cap.s1aRel (st := st) s bslot _) fun r rel => ?_
  rcases r with val | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (P0.vspace.check_valid_ipc_buffer.p0 _ val) fun r1 _ => ?_
  rcases r1 with u | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  intro c src e _
  cases e
  exact (rel val rfl).2

/-! ## The walks' predicate -/

/-- R2, and no table reference that the entry's slots did not carry. -/
def S1aTcbKeep (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s q : S) : Prop :=
  S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ S1aRefsMono st OS s q

/-- The install steps of the TCB walks keep R2. -/
theorem S1aTcbSteps.r2 {s s1 : S} {t slot : U64} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (h0 : 0#u64 ∈ Cs) (refs : S1aRefs st OS s) (stall : OSKeep st OS s s1) :
    S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot
      (S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
      (fun c => S1aR2Reads c → CapInv st (S1aRefAt c) OS s ∧ S1aInstallRoot c)
      (fun b => b.2 ≠ 0#u64 → ¬ S1aR2Reads b.1) where
  keep q r h hq hr mem same := ⟨h.1.osKeep hq hr mem same, h.2.trans (.keep same)⟩
  install q a index nc src h R Q _ hi _ _ hsrc hnc good :=
    WP.spec_mono (tcb.install_tcb_cap.r2G J vsK hPl place ptKs hKZ hPI R Q ht hi hsrc hnc
      (fun reads => ⟨h.2 nc (good reads).1, (good reads).2⟩) h.1) fun _ post => ⟨post.1, h.2.trans post.2⟩
  buffer q a baddr buffer h R hal hbuf unread :=
    WP.spec_mono (tcb.install_buffer.r2 J vsK hPl place ptKs h0 R ht hslot hal hbuf unread h.1)
      fun _ post => ⟨post.1, h.2.trans post.2⟩
  unread nc h reads := by
    rcases h with rfl | valid
    · exact reads.elim
    · exact absurd reads (faults.valid_fault_handler.unread valid)
  roots cd vd cs vs _ hvs :=
    WP.spec_mono (tcb.derive_roots.s1aRoots s1 t cd vd cs vs) fun _ h cc vc e => by
      obtain ⟨unread, root⟩ := h cc vc e
      refine ⟨fun reads => absurd reads unread, fun reads => ⟨?_, (root reads).2⟩⟩
      rw [(root reads).1, stall.capA hvs]
      exact .ofSlot refs hvs
  high x hx p a cap _ := by
    refine ⟨?_, Or.inr (Or.inl ⟨p, a, rfl⟩)⟩
    rw [← cap, stall.capA hx]
    exact .ofSlot refs hx
  derived baddr bslot _ :=
    WP.spec_mono (WP.spec_and (tcb.derive_for_buffer.s1aDerived s1 baddr bslot)
      (tcb.derive_for_buffer.buf s1 baddr bslot)) fun _ ⟨derived, frames⟩ c src e nz => by
      obtain ⟨-, frame⟩ := frames c src e
      obtain ⟨-, ⟨p, sz, rights, m, ept, asid, va, shape⟩, -⟩ := frame nz
      exact (derived c src e nz).1 (by rw [shape]; trivial)

/-! ## The dispatcher arms -/

local macro "r2Label" : tactic => `(tactic| exact lbl_ne_of_val (by simp [
  fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
  fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
  fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
  fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
  fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
  fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
  fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
  fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option hygiene false in
local macro "takeR2Arm" n:num : tactic => `(tactic| (
  iterate $n:num
    refine spec_ite (fun h => absurd (hl.symm.trans h) ?_) fun _ => ?_
    · r2Label
  refine spec_ite (fun _ => ?_) fun h => absurd hl h))

set_option maxHeartbeats 3000000 in
/-- **The five TCB install invocations keep any state assertion** that its install steps keep. -/
theorem syscall.decode_invocation.tcbInstall_phi (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (J : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (z : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (entry : Φ s)
    (walk : ∀ s1, DS st H.tcbs OS Vc s s1 → S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G Gb)
    (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
      lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
      lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ => Φ s' ⦄ := by
  have ht := D.cap.2.1 t rfl
  refine syscall.decode_invocation.tcbG (Φ := Φ) entry a len blk call don fp buf fun _ _ eq => ?_
  subst eq
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D J a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  have steps := walk s1 ds1
  rcases hl with hl | hl | hl | hl | hl
  · takeR2Arm 1
    unfold tcb.decode_arch
    have hne : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by r2Label
    rw [if_neg (fun h => hne (hl.symm.trans h))]
    exact WP.spec_mono (tcb.decode_set_high_vspace.s1aPhi J z hPI D P B Y h1 d1 ds1 vk1 steps entry)
      fun _ h => h.2
  · takeR2Arm 13
    exact WP.spec_mono (tcb.decode_set_space.s1aPhi J z hPI D P B Y h1 d1 ds1 vk1 steps entry) fun _ h => h.2
  · takeR2Arm 12
    exact WP.spec_mono (tcb.decode_set_ipc_buffer.s1aPhi J D P B Y h1 d1 ds1 vk1 entry steps.keep steps.buffer
      steps.derived) fun _ h => h.2
  · takeR2Arm 8
    exact WP.spec_mono (tcb.decode_configure.s1aPhi J z hPI D P B Y h1 d1 ds1 vk1 steps entry) fun _ h => h.2
  · takeR2Arm 14
    exact WP.spec_mono (tcb.decode_set_timeout_endpoint.s1aPhi J z hPI D P B Y h1 d1 ds1 vk1 steps entry)
      fun _ h => h.2

set_option maxHeartbeats 3000000 in
/-- **SetHighVSpace, SetSpace, SetIPCBuffer, Configure and SetTimeoutEndpoint keep R2** on every return. -/
theorem syscall.decode_invocation.tcbInstall_r2 (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
      lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
      lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
  have z := W.finKZ (hPl := hPl) I
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  have K2 : S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s s := ⟨R.toDelKeep, .refl s⟩
  have ht := D.cap.2.1 t rfl
  exact WP.spec_mono (syscall.decode_invocation.tcbInstall_phi hA J z hPI D P B Y
    (Φ := S1aTcbKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) K2
    (fun s1 ds1 => S1aTcbSteps.r2 (Re := Re) (Kt := Kt) (Ac := Ac) (ia := ia) (ie := ie) (s1 := s1) (t := t)
      (slot := slot) J (fun _ h => h.vsCap) hPl place ptKs z hPI ht P.src P.core0 R.capRefs.refs ds1.1)
    a hl len blk call don fp buf) fun r h => by
      obtain ⟨_, _, _⟩ := r
      exact h.1

set_option maxHeartbeats 2000000 in
/-- **SetEPTRoot keeps R2** on every return. -/
theorem syscall.decode_invocation.setEpt_r2 (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hPl : ArchPlat ar) (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (a : A)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.TCBSetEPTRoot len slot (.Thread t) blk call don fp buf extra
      ⦃ r s' _ => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s' ⦄ := by
  have J := I.forHiDel hPl W
  have place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s) :=
    ⟨W.pools, W.tables, W.granules, W.high, W.stage2⟩
  have ptKs := hks.ptAsWG R.footprint B.ly.ksw (R.footprint.fit I.del.heap)
  refine syscall.decode_invocation.tcbG (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) R.toDelKeep
    a len blk call don fp buf fun _ _ eq => ?_
  subst eq
  refine WP.spec_mono (tcb.decode.setEpt_s1aPhi hA J D P B Y hXE
    (Φ := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa) R.toDelKeep
    (fun q r h hq hr mem same => h.osKeep hq hr mem same)
    (fun q a x h Rq hx => cdt.delete.r2R J (fun _ h => h.vsCap) hPl place ptKs Rq hx h)
    (fun q src dest nc h Rq hs hd ne can source wf empty ept => by
      obtain ⟨p, l, m, v, rfl⟩ := ept
      exact cdt.insert_with_cap.r2C I.del.os I.del.vr Rq.jv.ksb Rq.sys.sys.stz.1.1.mdbS hs hd ne can source
        (fun e => by cases e) wf (fun _ => rfl) (fun _ _ none => by cases none) empty h)) fun _ h => h.2

end Fl4ProofsA64.P1.W7.R.ST
