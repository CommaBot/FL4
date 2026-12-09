/-
P1 (aarch64, A64-P1 Wave-23 slot 3, part 2): **the minimal decode premise for the G2 / R2 / K / I arm families**.

* **`SnDecMinX G X`**: `SnDecMin` with a tail fact `X s cap label` that stays in the gate (R2's `SnMcp` of `TCBSetPriority`, I's `NullOrEp` of the old timeout-handler
  slot: per-state facts of the arm that no chain field gives). `X := XnoneG` (`True`) for G2 and K. `SnDecFull` is the full lookups' conjunction over `G` and `X`.
* **`SnDecMinX.toFull`** (at a chain state, with the carried `SysPlace` and `UserOK`; `bxi` from `BlkOK.bxi D.ch.blk`), **`SnDecFull.toMinX`** (the premises are stronger), and the
  per-family equivalences `SnDecG2` / `SnDecK` / `SnDecR2` / `SnDecI` ↔ `SnDecFull`.
* **`sendG2.entM`, `callG2.entM`, `sendR2.entM`, `callR2.entM`, `sendK.entM`, `callK.entM`** (over `.entK`) and **`sendI.entM`, `callI.entM`** (over `.entX`).

No `SysPlace` conjunct remains in the premise (`SysPlace.ofLookups`). Named premises: [P] `P0.ArchTotal` (and `ArchPlat` for I). No new premise.
-/
import Fl4ProofsA64.P1.S1aSnDecMin
import Fl4ProofsA64.P1.S1aCArmIW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **The minimal decode premise with a gate-internal tail fact `X`** (module docstring). -/
def SnDecMinX (G : capability.Cap → U64 → Prop) (X : S → capability.Cap → U64 → Prop) (H : Heap) (Ac : Set U64) (s : S)
    (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧
        DecRest st H.tcbs H.replies H.scs H.ntfns H Ac s cap e ∧ X s cap info.label

variable (st) in
/-- **The full lookups' conjunction over a gate `G` and a tail fact `X`.** -/
def SnDecFull (G : capability.Cap → U64 → Prop) (X : S → capability.Cap → U64 → Prop) (H : Heap) (Cs OS U Ac : Set U64)
    (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot ∧ X s cap info.label

theorem SnDecFull.toMinX {G X} {s : S} {cptr : U64} (h : SnDecFull st G X H Cs OS U Ac s cptr) :
    SnDecMinX st G X H Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, -, x⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, { csc := d.csc, extra := d.extra, run := d.run, act := d.act, hcsc := d.hcsc,
              cb := d.cb, rv := d.rv, nvm := d.nvm }, x⟩

theorem SnDecMinX.toFull {G X} {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (h : SnDecMinX st G X H Ac s cptr) : SnDecFull st G X H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, x⟩ := h r1 cap buf info e er ec ei eb ee
  refine And.intro g (And.intro ?_ (And.intro (SysPlace.ofLookups Pz Pz.ty D.ch.sys D.ch.ts d.cb.mem er ee) x))
  exact { bxi := BlkOK.bxi D.ch.blk, csc := d.csc,
          cap := CapOK.ofSlot (SysPlace.ofLookups Pz Pz.ty D.ch.sys D.ch.ts d.cb.mem er ee).src Pz.ty D.ch.sys D.ch.blk ec, extra := d.extra, run := d.run, act := d.act,
          hcsc := d.hcsc, cb := d.cb, user := hU, rv := d.rv, nvm := d.nvm }

/-- **No tail fact** (G2, K). -/
def XnoneG (_ : S) (_ : capability.Cap) (_ : U64) : Prop := True

variable (st) in
/-- **R2's tail fact**: `SnMcp` of a `TCBSetPriority` target. -/
def XR2 (H : Heap) (s : S) (_ : capability.Cap) (lbl : U64) : Prop := lbl = fl4_abi.label.TCBSetPriority → SnMcp st H s

variable (st) in
/-- **I's tail fact**: the old timeout-handler slot of a `SetTimeoutEndpoint` target holds `Null` or an endpoint. -/
def XI (H : Heap) (s : S) (cap : capability.Cap) (lbl : U64) : Prop :=
  ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBSetTimeoutEndpoint →
    NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER))

theorem SnDecFull.toG2 {s : S} {cptr : U64} (h : SnDecFull st SnArmG2 XnoneG H Cs OS U Ac s cptr) :
    SnDecG2 st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDecFull.toK {s : S} {cptr : U64} (h : SnDecFull st SnArmK XnoneG H Cs OS U Ac s cptr) :
    SnDecK st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => (h r1 cap buf info e a b c d f).imp id fun h => ⟨h.1, h.2.1⟩

theorem SnDecG2.toMinX {s : S} {cptr : U64} (h : SnDecG2 st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmG2 XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

theorem SnDecK.toMinX {s : S} {cptr : U64} (h : SnDecK st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmK XnoneG H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨x, y, z, trivial⟩)

theorem SnDecR2.toMinX {s : S} {cptr : U64} (h : SnDecR2 st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmR2 (XR2 st H) H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => h r1 cap buf info e a b c d f)

theorem SnDecI.toMinX {s : S} {cptr : U64} (h : SnDecI st H Cs OS U Ac s cptr) :
    SnDecMinX st SnArmI (XI st H) H Ac s cptr :=
  SnDecFull.toMinX (fun r1 cap buf info e a b c d f => h r1 cap buf info e a b c d f)

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the G2 arms with the minimal decode premise** (`sendG2.entK` over `SnDecMinX`). -/
theorem syscall.syscall.sendG2.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmG2 XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendG2.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecG2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toG2 (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the G2 arms with the minimal decode premise** (`callG2.entK` over `SnDecMinX`). -/
theorem syscall.syscall.callG2.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmG2 XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callG2.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecG2 st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toG2 (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the K arms with the minimal decode premise** (`sendK.entK` over `SnDecMinX`). -/
theorem syscall.syscall.sendK.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmK XnoneG H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendK.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecK st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toK (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the K arms with the minimal decode premise** (`callK.entK` over `SnDecMinX`). -/
theorem syscall.syscall.callK.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmK XnoneG H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callK.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecK st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨SnDecFull.toK (SnDecMinX.toFull D2 Pz2 hU2 x), y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the R2 arms with the minimal decode premise** (`sendR2.entK` over `SnDecMinX`). -/
theorem syscall.syscall.sendR2.entM (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmR2 (XR2 st H) H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendR2.entK hA a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecR2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨fun r1 cap buf info e a b c d f => SnDecMinX.toFull D2 Pz2 hU2 x r1 cap buf info e a b c d f, y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the R2 arms with the minimal decode premise** (`callR2.entK` over `SnDecMinX`). -/
theorem syscall.syscall.callR2.entM (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmR2 (XR2 st H) H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callR2.entK hA a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecR2 st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨fun r1 cap buf info e a b c d f => SnDecMinX.toFull D2 Pz2 hU2 x r1 cap buf info e a b c d f, y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` over the `SnArmI` arms with the minimal decode premise** (`sendI.entX` over `SnDecMinX`). -/
theorem syscall.syscall.sendI.entM (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) {number : Std.I64}
    {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecMinX st SnArmI (XI st H) H Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendI.entX hA hPl a hnum D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar (fun s c => SnDecI st H Cs OS U Ac s c) H Cs OS Ac extra slot blk)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨fun r1 cap buf info e a b c d f => SnDecMinX.toFull D2 Pz2 hU2 x r1 cap buf info e a b c d f, y, z⟩) hpre) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `SnArmI` arms with the minimal decode premise** (`callI.entX` over `SnDecMinX`). -/
theorem syscall.syscall.callI.entM (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecMinX st SnArmI (XI st H) H Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callI.entX hA hPl a D Pz
    (syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar (fun s c => SnDecI st H Cs OS U Ac s c) H Cs OS Ac extra slot)
      (fun _ _ ⟨_, _, D2⟩ Pz2 hU2 hq cptr hc =>
        let ⟨x, y, z⟩ := hq cptr hc
        ⟨fun r1 cap buf info e a b c d f => SnDecMinX.toFull D2 Pz2 hU2 x r1 cap buf info e a b c d f, y, z⟩) hpre) hU

end Fl4ProofsA64.P1.W7.R.ST
