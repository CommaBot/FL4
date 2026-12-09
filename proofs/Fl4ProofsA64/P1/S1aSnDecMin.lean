/-
P1 (aarch64, A64-P1 Wave-23 slot 3, part 1): **the entry prefix keeps the invoked slot's `SysPlace` and the user words** (so the decode state's
`SysPlace.{heap,os,win,ty,core0,wu}` and `UserOK` need not be premises).

* **`syscall.prefix.addPlace`**: the entry prefix's per-run premise (`NEXT_IP` read, `FAULT_IP` write, `flags` read, `update_timestamp`) over `Q` gives the
  premise over any `Q'` that follows from `Q` with the chain at `s2`, `SysPlace … s2 extra slot` and `UserOK … s2`: `fault_ip_set.chainDK` carries the `SysPlace` to `s1`, `update_timestamp.keepS`
  gives `OSKeep s1 s2` and `update_timestamp.chainDK` the kernel base, so `SysPlace.keepO` and `UserOK.ksb` apply. `S1aKsbGen` is only imported.

* **`SnDecMin G`** (the minimal decode premise over a label gate), `SnDecC'.toMin` / `SnDecC3'.toMin` (it is weaker), `SnDecMin.toC'` / `.toC3'` (it implies them
  at a chain state), and the entry siblings **`sendC.entM`**, **`sendC3.entM`**, **`callC3.entM`**.
* What `SnDecMin` still carries (no chain source): `DecRest` = `csc/hcsc/run/act/cb/nvm` (no chain field states the current thread's run state), `rv` [J],
  `cap`/`extra` (`CapOK`: an SC cap's `scTcbA p ≠ idleW` and the write-stability of `extra` have no chain fact), and `PlaceRest` = `ext/src/slotw` (the
  lookup's landing in `OS`). `SysPlace.ty` is NOT derivable from `DelIn.ty` (`Ty` is an opaque chain parameter, `VsTy ∧ S2Ty` at the entries) but is carried from `Pz`.

Named premises: [P] `P0.ArchTotal` only. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aCnNiOfCt3

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The entry prefix keeps `SysPlace` and `UserOK`** (module docstring). -/
theorem syscall.prefix.addPlace (hA : P0.ArchTotal ar) {s : S} (a : A) {Q Q' : S → A → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hmap : ∀ s2 a2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 →
      Q s2 a2 → Q' s2 a2)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q' s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono hpre ?_
  intro next hn
  refine WP.spec_mono (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_mono h1 ?_
  rintro f ⟨hf0, hrest⟩
  refine ⟨hf0, ?_⟩
  have C := D1.ch
  have hT := sched.update_timestamp.chainDK hA a D1
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap C.del.os
    C.hc0 C.del.vr C.del.wu
  refine WP.spec_mono (WP.spec_and (WP.spec_and hT hK) hrest) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, hb, hq⟩
  exact ⟨hb, hmap s2 a2 ⟨Ub2, hs2.trans hs1, D2⟩ (Pz1.keepO ok k2) (hU.ksb (k2.trans k1)) hq⟩


variable (st) in
/-- **`DecPre` without `bxi` and `user`** (both are theorems at a chain state: `BlkOK.bxi D.ch.blk`, `UserOK.ksb`). [J] `rv`; the rest are the
current-thread facts no chain field states (`csc/hcsc/run/act/cb/nvm`) and the `CapOK` facts (`cap`, `extra`: an SC cap's `scTcbA p ≠ idleW`
has no chain source). -/
structure DecRest (T : Set U64) (Rp Scs Nt : Set U64) (H : Heap) (Ac : Set U64) (s : S) (cap : capability.Cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) : Prop where
  csc : L.cscW s ∈ Ac
  cap : CapOK st T Rp Scs Nt H s cap
  extra : ∀ s', WritesIn st s s' (NodeW st s) → ∀ sl ∈ extra.val, sl ≠ 0#u64 →
    obj.Slot.cap st sl s' ⦃ c => CapOK st T Rp Scs Nt H s' c ⦄
  run : Runnable (L.mem s (stA (L.curW s)))
  act : L.actionW s = 0#u64
  hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))
  cb : CanBlock st T Ac s (L.curW s)
  rv : RunVcpuInv st T s
  nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM

/-- **`SysPlace`'s lookup-dependent fields** (the rest is `Pz` carried over the prefix). -/
structure PlaceRest (H : Heap) (OS : Set U64) (s : S) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) : Prop where
  ext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS
  src : slot ∈ OS
  slotw : CapSlotW H.tcbs H.omega H.frame slot

variable (st) in
/-- **The minimal decode premise** over a label gate `G` (module docstring): the gate, `DecRest` and `PlaceRest`. -/
def SnDecMin (G : capability.Cap → U64 → Prop) (H : Heap) (OS Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧
        DecRest st H.tcbs H.replies H.scs H.ntfns H Ac s cap e ∧ PlaceRest H OS s e r1.slot

/-- **`SnDecC'` is stronger than `SnDecMin SnArmC`** (the weakening direction). -/
theorem SnDecC'.toMin {U : Set U64} {s : S} {cptr : U64} (h : SnDecC' st H Cs OS U Ac s cptr) : SnDecMin st SnArmC H OS Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, p⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, { csc := d.csc, cap := d.cap, extra := d.extra, run := d.run, act := d.act, hcsc := d.hcsc,
              cb := d.cb, rv := d.rv, nvm := d.nvm }, { ext := p.ext, src := p.src, slotw := p.slotw }⟩

/-- **`SnDecMin SnArmC` gives `SnDecC'`** at a chain state with the carried `SysPlace` and `UserOK`. -/
theorem SnDecMin.toC' {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (h : SnDecMin st SnArmC H OS Ac s cptr) : SnDecC' st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, p⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, { bxi := BlkOK.bxi D.ch.blk, csc := d.csc, cap := d.cap, extra := d.extra, run := d.run, act := d.act,
              hcsc := d.hcsc, cb := d.cb, user := hU, rv := d.rv, nvm := d.nvm },
    { heap := Pz.heap, os := Pz.os, win := Pz.win, ty := Pz.ty, core0 := Pz.core0, ext := p.ext, src := p.src, slotw := p.slotw,
      wu := Pz.wu }⟩

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over a CNode cap with the minimal decode premise** (`sendC.entK'` over `SnDecMin SnArmC`). -/
theorem syscall.syscall.sendC.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMin st SnArmC H OS Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC.entK' hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecC' st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc; ⟨SnDecMin.toC' D2 Pz2 hU2 x, y, z⟩) hpre) hU

/-- **`SnDecC3'` is stronger than `SnDecMin SnArmC3`.** -/
theorem SnDecC3'.toMin {U : Set U64} {s : S} {cptr : U64} (h : SnDecC3' st H Cs OS U Ac s cptr) :
    SnDecMin st SnArmC3 H OS Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, p⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, { csc := d.csc, cap := d.cap, extra := d.extra, run := d.run, act := d.act, hcsc := d.hcsc,
              cb := d.cb, rv := d.rv, nvm := d.nvm }, { ext := p.ext, src := p.src, slotw := p.slotw }⟩

/-- **`SnDecMin SnArmC3` gives `SnDecC3'`** at a chain state with the carried `SysPlace` and `UserOK`. -/
theorem SnDecMin.toC3' {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (h : SnDecMin st SnArmC3 H OS Ac s cptr) : SnDecC3' st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, p⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, { bxi := BlkOK.bxi D.ch.blk, csc := d.csc, cap := d.cap, extra := d.extra, run := d.run, act := d.act,
              hcsc := d.hcsc, cb := d.cb, user := hU, rv := d.rv, nvm := d.nvm },
    { heap := Pz.heap, os := Pz.os, win := Pz.win, ty := Pz.ty, core0 := Pz.core0, ext := p.ext, src := p.src, slotw := p.slotw,
      wu := Pz.wu }⟩

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the C3 arms with the minimal decode premise** (`sendC3.entK'` over `SnDecMin SnArmC3`). -/
theorem syscall.syscall.sendC3.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMin st SnArmC3 H OS Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entK' hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecC3' st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc; ⟨SnDecMin.toC3' D2 Pz2 hU2 x, y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the C3 arms with the minimal decode premise** (`callC3.entK'` over `SnDecMin SnArmC3`). -/
theorem syscall.syscall.callC3.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMin st SnArmC3 H OS Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callC3.entK' hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecC3' st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc; ⟨SnDecMin.toC3' D2 Pz2 hU2 x, y, z⟩) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
