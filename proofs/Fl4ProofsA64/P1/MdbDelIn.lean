/-
P1 (aarch64, gen 110): **the deletion inputs at a decode** (Architect ruling of 2026-11-29 08:54Z, item 1): the record
`DelIn` of what the `SysL`-level deletion tops (MdbLiveW's `cdt.delete.zqIGTsysL`, MdbDomQ's `cdt.revoke.sysLT`) take,
stated at the decode's state, and the decode top `syscall.decode_invocation.armLD` beside MdbRegRL's `armL`
(`armL` byte-identical).

* **`DelIn st ar H Cs OS Vc Ub Pt K Ty s`** (record, at the decode's state `s`): the deletion-domain record `DelS`
  over `OSN OS (ksb s)` (MdbDomQ; the `OS` slots off the IRQ node), the finaliser class facts `FinKT` / `TyK` /
  `NoLiveK` / `VcCapP` / `S2Q ⊆ K` (as `cdt.revoke.sysLT`), the thread-slot placement `hTS` (MdbDomQ's
  `TcbSlotsOS`), and the state facts `VcTy` (QueueVcTy; with the decode's restart it gives `JV`), `Ty`, `IrqN` and
  `VcCap` (MdbScP) at `s`.
* **`DelR … s0 s`** (record): the deletion tops' facts at a state `s` of the arm, from the decode's state `s0`:
  `JV s0 s`, `Ty`, `SysL`, `SymL`, `VcCap`, `IrqN` at `ksb s0`.
* **`cdt.delete.delR`**: the exposed deletion of a slot of `OSN OS (ksb s0)` keeps `DelR` (`DomQ.of_sysL` at the
  step's state, `cdt.delete.zqIGTsysL`, `VcCap.of_domQ` at the end — the text of `cdt.revoke.sysLT` for one
  slot); **`DelR.slot`**: a TCB's cap slot is such a slot (`hTS`, MdbDomQ's `tcb_slot_notIslN`).
* The arm's start: **`smp.remote_tcb_stall.delS`** (the stall with QueueVcTyThr's `DS` frame and every `VsR` word
  kept — the stall writes node words only, off `Ω`) and **`tcb.restart_caller.delR`** (the restart: MdbDfM's `RsR`,
  QueueDecTcbRv's `Stalled.restart0R` for `Cur0R`, `DS.sts`, **`vsk_sts`**; so `JV s s2` with `SlotTy` from `RsR`,
  `VcTy` by `VcTy.keepZ`, `Ty` by `TyK`, `IrqN` / `VcCap` along `OSKeep`).
* **`DecArmLD`** (`DecArmL` and the arms of this gen) and the top **`syscall.decode_invocation.armLD`** (`armL` for
  the `DecArmL` arms; `DelIn` for the cap-slot arms). `armL` / `armLD` are to be unified at the entry layer (Rule 3).

Named premises: none. **Owed at the entry layer (every field of `DelIn`, ruling item 1):** `del` (state-free given the
state block: `HeapOK`, `OSOK`, `ScApart`, `VcOK`, `VrOK`, `WuApart`, `IrqOK`, `IrqStApart`, canonical `OSN`), `fin` /
`tyk` / `kl` / `kv` / `s2` (state-free: the finaliser class), `ts` (MdbDomQ's ruled `hTS`), and the state facts `vty`
([J] `SlotTyEntV` delivers `VcTy` at an `EntAt` state, QueueVcTyEnt), `ty`, `irq`, `vcc` at the decode's state.
-/
import Fl4ProofsA64.P1.MdbRegRL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The records -/

/-- **The deletion inputs at the decode's state `s`** (module docstring; every field owed at the entry layer). -/
structure DelIn (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Ub Pt : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) : Prop where
  del : DelS ar H OS (OSN OS (L.ksb s)) Vc Ub Pt (L.ksb s)
  fin : FinKT st ar (L.ksb s) Pt Ty K
  tyk : TyK st (L.ksb s) Pt Ty
  kl : ∀ c, K c → NoLiveK c
  kv : ∀ c, K c → VcCapP Vc c
  s2 : ∀ c, S2Q c → K c
  ts : TcbSlotsOS H.tcbs OS
  vty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s
  ty : Ty s
  irq : IrqN st (L.ksb s) s
  vcc : VcCap st Vc OS s

/-- **The deletion tops' facts at a state `s` of the arm, from the decode's state `s0`** (module docstring). -/
structure DelR (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc Ub Ac : Set U64) (Ty : S → Prop)
    (ia ie : Nat) (s0 s : S) : Prop where
  jv : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s
  ty : Ty s
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  vc : VcCap st Vc OS s
  irq : IrqN st (L.ksb s0) s

/-! ## One deletion -/

/-- **A TCB's cap slot is an `OS` slot off the IRQ node** (`hTS`, `tcb_slot_notIslN`). -/
theorem DelR.slot {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    {t i : U64} (ht : t ∈ H.tcbs) (hi : i.val < 7) : slotIdx t i ∈ OSN OS (L.ksb s0) := by
  obtain ⟨Ac', hb⟩ := R.jv.1.parts
  refine ⟨I.ts t ht i hi, ?_⟩
  have h := tcb_slot_notIslN I.del.heap hb.blk.2.2.2.2 R.sys.ly.ksw ht hi
  rwa [R.jv.ksb] at h

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion of a slot of `OSN OS (ksb s0)` keeps `DelR`** (module docstring). -/
theorem cdt.delete.delR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  exact WP.spec_mono (cdt.delete.zqIGTsysL I.del I.fin I.tyk I.kl R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl
      R.irq R.ty R.sys R.sym)
    fun _ ⟨j, y, b, yy, d, _, _, n, _⟩ => ⟨j, y, b, yy, VcCap.of_domQ d I.kv n hall, n⟩

/-! ## The arm's start: the stall and the restart -/

section st
variable {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}

/-- **`set_thread_state`'s two words keep every `VsR` word** (off `Ω`; QueueVcTyThr's `DS.sts` argument). -/
theorem vsk_sts {kb : U64} (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s s' : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) {t : U64} (ht : t ∈ T)
    (hw : WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    VsKeep st kb Pt s s' :=
  VsKeep.of_w hR.al hw fun b hb hF => by
    have hO' := q.omega _ (hR.om b hb)
    rcases hF with e | e
    · exact out_ne_field hO' ht (q.tcbs t ht) (K := 3328#u64) (by simp) (by rw [e, stA_eq])
    · exact out_ne_node hO' q.cur (q.nodes _ q.cur) (by rw [act_val]; omega) (by rw [e])

/-- **The current core's node words keep every `VsR` word** (off `Ω`). -/
theorem vsk_node {kb : U64} (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s s' : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (hw : WritesIn st s s' (NodeW st s)) : VsKeep st kb Pt s s' :=
  VsKeep.of_w hR.al hw fun b hb ⟨o, ho, _, e⟩ =>
    out_ne_node (q.omega _ (hR.om b hb)) q.cur (q.nodes _ q.cur) ho (by rw [e])

end st

/-- `restart_caller` writes `set_thread_state`'s two words. -/
theorem tcb.restart_caller.sts {s : S} (hN : NodePlaced st T s (L.cpu s)) (ht : TcbAddr (L.curW s)) :
    tcb.restart_caller st s ⦃ s' => WritesIn st s s'
      (fun b => b = stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  unfold tcb.restart_caller
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  exact sts_fine s _ _ hN ht

/-- **The stall at a `DelIn` decode**: MdbDfM's `stS`, the `DS` frame, every `VsR` word kept. -/
theorem smp.remote_tcb_stall.delS (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (a : A) (t : U64) :
    smp.remote_tcb_stall st ar s a t ⦃ s1 _ =>
      (Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1 ∧
        DF st H Cs (L.curW s) ∅ s s1) ∧ DS st H.tcbs OS Vc s s1 ∧ VsKeep st (L.ksb s) Pt s s1 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q := D.bxi.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (smp.remote_tcb_stall.stS hA a t D.bxi)
    (smp.remote_tcb_stall.ds hA I.del.os I.del.vc hW (Stalled.cur0 D (Stalled.refl0 D)) a t)) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  exact ⟨hh.1, hh.2, vsk_node I.del.vr q hh.1.1.node⟩

set_option maxHeartbeats 1000000 in
/-- **The caller's restart after the stall at a `DelIn` decode**: MdbDfM's `RsR` and `DelR` from the decode's
state (module docstring). -/
theorem tcb.restart_caller.delR {s s1 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.restart_caller st s1 ⦃ s2 =>
      RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s s2 ∧ DelR st H Cs OS Vc Ub Ac Ty ia ie s s2 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_mono (WP.spec_and (WP.spec_and (tcb.restart_caller.restartR D P B Y h1 d1) (Stalled.restart0R h1 D))
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) ?_
  rintro s2 ⟨⟨R, c2⟩, w2⟩
  have ds : DS st H.tcbs OS Vc s s2 := ds1.trans (DS.sts I.del.os I.del.vc q1 hW hct w2)
  have vk : VsKeep st (L.ksb s) Pt s s2 := vk1.trans (vsk_sts I.del.vr q1 hct w2)
  exact ⟨R, ⟨⟨c2, R.pl.ty⟩, I.vty.keepZ ds.2⟩, I.tyk s s2 I.ty vk, R.sys, R.sym, I.vcc.keepO ds.1,
    IrqN.oka I.del.irq I.irq (OKA.of_osk ds.1)⟩

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD`** (module docstring): `DecArmL`; the cap-slot arms are added with
their proofs (gen 110, ruling item 3). -/
def DecArmLD (cap : capability.Cap) (lbl : U64) : Prop := DecArmL cap lbl

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD` arm** (module docstring): MdbRegRL's `armL` on the
`DecArmL` arms, over the decode's deletion inputs `DelIn`. -/
theorem syscall.decode_invocation.armLD (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (_I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ :=
  syscall.decode_invocation.armL hA D P B Y hcap hfm hSA a hc hrv hIB len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
