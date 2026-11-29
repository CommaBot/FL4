/-
P1 (aarch64, gen 114): **TCB SetEPTRoot on `SysL ∧ SymL`** (Architect ruling relayed 2026-11-30, item 3): the
`TCBSetEPTRoot` branch of `tcb.decode` (tcb.rs #127: `derive_cap (extra[0])` → `restart_caller` → `cdt.delete` of the
target's `SLOT_EPT` (slot 5) → `cdt.insert` of the derived cap from `extra[0]` into slot 5). `TCBSetBreakpoint`,
`TCBGetBreakpoint`, `TCBUnsetBreakpoint` and `TCBConfigureSingleStepping` are the same label value (`U64::MAX`), so
the arm covers all four.

* **`cdt.delete.capK`** (ruling part (a)): the exposed deletion of a slot holding `Null` or a finaliser-class cap
  (`K`; an `Ept` cap is one, `S2Q ⊆ K`) keeps every other `OS` slot's cap — one round of
  `finalise_slot_immediate_loop` (`FinKT`: remainder `(Null, Null)`, only `VsR` words written, off the `OS` slots by
  `VrOK.os`), then `empty_slot` (MdbVUZ's `empty_slot.caps`).
* **`tcb.decode.setEptL`**: the stall (MdbDelIn's `smp.remote_tcb_stall.delS`), the extra cap a mapped level-0 `Ept`
  cap (else an error at the stalled state, `SysL.df`), `derive_cap` returns it, the caller's restart
  (`tcb.restart_caller.delR`, every `OS` word kept by MdbCopyD's `stt_osk`), the deletion of slot 5
  (`cdt.delete.delR` / `nullR` / `capK`: the extra slot and the invoked slot keep their caps), then MdbInsL's
  `cdt.insert_with_cap.sysLV` of the `Ept` cap into slot 5 (covered by the invoked `Thread` cap, off `BufS`).
* Top **`syscall.decode_invocation.setEpt_sysL`**, **`DecArmLD5`** (`DecArmLD4` ∨ SetEPTRoot) and
  **`syscall.decode_invocation.armLD5`** (`armLD4` byte-identical, the ruled fallback).

Case fact (ruled): **`hXE`** — every nonzero extra slot is off `EptS H.tcbs` (the extra slot differs from the target's
`SLOT_EPT`, handoff §117 finding (b)); owed to `lookup_extra_caps` at the `handle_invocation` assembly as `hTS` (the
A64 P1 has no `lookup_slot` lemma giving CNode-slot membership yet: MdbLook's `lookup_slotO` gives `x.slot ∈ OS`
only). Named premises: none new. Case facts otherwise: MdbDelIn's `DelIn`.
-/
import Fl4ProofsA64.P1.MdbIrqC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The deletion keeps the other caps -/

set_option maxHeartbeats 2000000 in
/-- **The exposed deletion of a slot holding `Null` or a `K` cap keeps every other `OS` slot's cap** (module
docstring). -/
theorem cdt.delete.capK {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {y : U64} (hy : y ∈ OS)
    (hc : capA st s y = .Null ∨ K (capA st s y)) :
    cdt.delete st ar s a y true ⦃ r => ∀ z ∈ OS, z ≠ y → capA st r.2.1 z = capA st s z ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hm : MdbS st OS s := R.sys.sys.stz.1.1.mdbS
  unfold cdt.delete
  simp only [↓reduceIte]
  refine WP.spec_bind (Pₘ := fun r => (∀ z ∈ OS, capA st r.2.1 z = capA st s z) ∧ MdbS st OS r.2.1 ∧
    (∀ v, r.1 = .Ok v → v.cleanup = .Null)) ?_ ?_
  · unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
    apply loop.spec_decr_nat (measure := fun y => y.2.2.val) (inv := fun y => y.1 = s)
    · rintro ⟨s1, a1, fuel⟩ e1
      simp only at e1
      subst s1
      dsimp only
      unfold cdt.finalise_slot_immediate_loop.body
      split
      swap
      · exact (WP.spec_ok _).2 ⟨fun _ _ => rfl, hm, by intro v hv; simp_all⟩
      step as ⟨fuel1, hf1⟩
      rw [capA_eq, bind_ok]
      refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 (capA st s y))) fun bn hbn => ?_
      split
      · exact (WP.spec_ok _).2 ⟨fun _ _ => rfl, hm, fun v hv => by cases hv; rfl⟩
      rename_i hbf
      have hK : K (capA st s y) := hc.resolve_left fun h => hbf (by rw [h] at hbn; simpa [capability.Cap.is_null]
        using hbn.symm)
      refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s y _ hS) fun fin _ => ?_
      refine WP.spec_bind (I.fin s a1 _ fin R.ty R.jv.ksb hK) ?_
      rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨e2, w2, -⟩
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      have k2 : OSKeep st OS s s2 := OSKeep.of_off I.del.os w2 fun z hz o ho _ hv =>
        I.del.vr.os _ hv ⟨z, hz, by rw [wv (I.del.os.fit z hz) ho]; omega, by rw [wv (I.del.os.fit z hz) ho]; omega⟩
      have P2 : (∀ z ∈ OS, capA st s2 z = capA st s z) ∧ MdbS st OS s2 :=
        ⟨fun z hz => k2.capA hz, hm.keep k2⟩
      try dsimp only
      first
      | (simp only [cdt.cap_removable, bind_ok, ↓reduceIte]
         exact (WP.spec_ok _).2 ⟨P2.1, P2.2, fun v hv => by cases hv; rfl⟩)
      | (simp only [cdt.cap_removable, bind_ok, ↓reduceIte, WP.spec_ok]
         exact ⟨P2.1, P2.2, fun v hv => by cases hv; rfl⟩)
      | (simp [cdt.cap_removable, WP.spec_ok]; exact P2)
    · rfl
  rintro ⟨r, s1, a1⟩ ⟨k1, m1, hv1⟩
  try simp only [uncurry_apply_pair] at k1 m1 hv1 ⊢
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hv1 v rfl]
    refine WP.spec_bind (cdt.empty_slot.caps (Pw := fun _ => False) I.del.os m1 hy (fun _ e => e.elim)
      fun s' a' _ => by rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)) ?_
    rintro ⟨s2, a2⟩ ⟨hcr, -⟩
    exact (WP.spec_ok _).2 fun z hz e => (hcr z hz e).trans (k1 z hz)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 fun z hz _ => k1 z hz

/-! ## The arm -/

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`). -/
local macro "eleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)))

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX,
    U64.rMax]))

set_option maxHeartbeats 8000000 in
/-- **TCB SetEPTRoot keeps `SysL ∧ SymL`** (module docstring; `DelIn`, the ruled `hXE`). -/
theorem tcb.decode.setEptL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (hl : lbl = fl4_abi.label.TCBSetEPTRoot) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hn1 : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetPACKeys := by lbl_ne
  have hn2 : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetHighVSpace := by lbl_ne
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hn1) fun _ => ?_
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hn2) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x hxs => ?_
  have hmem : x ∈ extra.val := hxs ▸ List.getElem_mem hl0
  simp only [obj.Slot.is_null, bind_ok]
  split
  · eleaf
  rename_i h0
  have hx0 : x ≠ 0#u64 := by simpa using h0
  have hxO : x ∈ OS := P.ext x hmem hx0
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s1 x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s1 x = cap at hwf
  cases cap <;> try eleaf
  rename_i p lv m asid va
  dsimp only
  split
  swap
  · eleaf
  split
  swap
  · eleaf
  rename_i hm
  subst hm
  have hd : ∀ l' : U64, objects.derive_cap st s1 x (.Ept p l' true asid va) = ok (.Ok (.Ept p l' true asid va)) :=
    fun _ => by simp [objects.derive_cap]
  rw [hd]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) fun s2 ⟨⟨Rs, R2⟩, w2⟩ => ?_
  have k2 : OSKeep st OS s1 s2 := stt_osk P.os q1 hct w2
  rw [tcb_slot_val, bind_ok]
  have hi : layout.tcb.SLOT_EPT.val < 7 := by simp [layout.tcb.SLOT_EPT]
  have hy := R2.slot I ht hi
  have hyE : slotIdx t layout.tcb.SLOT_EPT ∈ EptS H.tcbs := ⟨t, ht, by simp [layout.tcb.SLOT_EPT]⟩
  have hxy : x ≠ slotIdx t layout.tcb.SLOT_EPT := fun e => hXE x hmem hx0 (e ▸ hyE)
  have hsl : capA st s2 slot = .Thread t := okinj ((capA_eq s2 slot).symm.trans (Rs.cap.trans hcap))
  have hsy : slot ≠ slotIdx t layout.tcb.SLOT_EPT := fun e => by
    rcases R2.sys.ep _ hy.1 hyE with h | ⟨_, _, _, _, _, h⟩ <;> (rw [← e, hsl] at h; cases h)
  have hyc : capA st s2 (slotIdx t layout.tcb.SLOT_EPT) = .Null ∨ K (capA st s2 (slotIdx t layout.tcb.SLOT_EPT)) :=
    (R2.sys.ep _ hy.1 hyE).imp id fun ⟨p', l', m', a', v', e⟩ => e ▸ I.s2 _ (Or.inr (Or.inl ⟨p', l', m', a', v', rfl⟩))
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete.delR I R2 hy) (cdt.delete.nullR I R2 hy))
    (cdt.delete.capK I R2 hy.1 hyc)) ?_
  rintro ⟨r, s5, a2⟩ ⟨⟨R5, n5⟩, k5⟩
  try simp only [uncurry_apply_pair] at R5 n5 k5 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨R5.sys, R5.sym⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s5 (slotIdx t layout.tcb.SLOT_EPT) = .Null := okinj ((capA_eq s5 _).symm.trans (n5 v rfl))
  have hx5 : capA st s5 x = capA st s1 x := by rw [k5 x hxO hxy, k2.capA hxO]
  have hsl5 : capA st s5 slot = .Thread t := by rw [k5 slot P.src hsy, hsl]
  obtain ⟨Ac5, hb5⟩ := R5.jv.1.parts
  have C : InsC (capA st s1 x) (capA st s1 x) := by
    rw [hc]; exact insC_of rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ h => by cases h) (by simp [kindA])
  rw [hc] at C
  unfold cdt.insert
  rw [capA_eq, bind_ok, hx5, hc]
  refine WP.spec_bind (cdt.insert_with_cap.sysLVE I.del.heap I.del.os hb5 R5.sys R5.sym R5.vc hxO hy.1 hxy
    (I.del.dcan _ hy) (hx5.trans hc) hy0 (Or.inl (tcb_slot_notBufS I.del.heap ht hi (by simp [layout.tcb.SLOT_EPT])))
    ⟨slot, P.src, by rw [hsl5]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hwf (fun h => by cases h) C
    (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩))) fun s6 h6 => ?_
  exact (WP.spec_ok _).2 ⟨h6.1, h6.2.1⟩

/-- **The Thread arm of `decode_invocation` at SetEPTRoot keeps `SysL ∧ SymL`** (`DelIn`, `hXE`). -/
theorem syscall.decode_invocation.setEpt_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetEPTRoot) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
  syscall.decode_invocation.tcbL B Y a len blk call don fp buf fun _ _ e =>
    tcb.decode.setEptL hA I D P B Y hcap hXE (e.trans hl)

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD5`** (module docstring): `DecArmLD4` and (gen 114) TCB SetEPTRoot (the
`U64::MAX` label: also SetBreakpoint / GetBreakpoint / UnsetBreakpoint / ConfigureSingleStepping). -/
def DecArmLD5 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD4 cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetEPTRoot

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD5` arm** (module docstring): MdbIrqC's `armLD4` on
the `DecArmLD4` arms (`armLD4` byte-identical, the ruled fallback), SetEPTRoot over `DelIn` with the ruled `hXE`. -/
theorem syscall.decode_invocation.armLD5 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD5 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq → lbl = fl4_abi.label.IRQClearIRQHandler → irq.val < 5376)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armLD4 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.setEpt_sysL hA I D P B Y hcap hXE a hl len blk call don fp buf)
      fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
