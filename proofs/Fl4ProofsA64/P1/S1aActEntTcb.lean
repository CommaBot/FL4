import Fl4ProofsA64.P1.S1aActEntTcbWrCall
import Fl4ProofsA64.P1.S1aSeamKDec
import Fl4ProofsA64.P1.S1aSnDecMinIS
import Fl4ProofsA64.P1.S1aActEntTcbCfg
import Fl4ProofsA64.P1.S1aActEntTcbSspArm

/-!
P1 (aarch64, Wave 36 slot 2): **the TCB family as one D-layer entry** (`syscall.syscall.tcb.entD`, the entry of the single `S1aStepAny.tcb` constructor).

The family is **parameterised by the arm**, not by the proof path of each arm:
* **`TcbGate cap lbl`** (a named inductive, one constructor per arm family): the label gate of the family (`g2`: `SnArmG2`, which contains `TCBWriteRegisters`; `cfg`: `SnArmCfg`; `is`: `SnArmIS`, which contains `TCBSetSchedParams`).
  A new arm family adds a constructor here.
* **`TcbArm st H s cptr`** (a named inductive, one constructor per arm): the per-run arm fact of the family (`wr`: `WriteRegsArm`; `cfg`: `CfgArm`; `ssp`: `SspArm`, S1aActEntTcbSspArm). Each arm's
  per-run conditions live inside its own arm predicate.
* **`TcbDec`** = `SnDecFull st TcbGate (XTcb st H)`: the lookups' facts over the gate, with the family's tail fact `XTcb` (= `XIS ∧ XCfg`; label-guarded; trivial for `TCBWriteRegisters`; `NullOrEp` ∧ `SnMcp` for `TCBSetSchedParams`).
* **`SnDecL.ofTcb`**, **`InvLk.ofTcb`**, **`TcbArm.snRun` / `.caRun`**, **`InvDec.ofTcbS` / `.ofTcbC`** (the decode hook, `Send` / `Call` shape), **`KDec.ofSnTcb`** (the chain at the exit, by cases on the gate),
  **`syscall.syscall.sendTcb.entX` / `callTcb.entX`** (the minimal entry over `TcbDec`), **`tcb.entBA`** and **`tcb.entD`**.
**[S]** (the `ssp` arm): `NullOrEp` of the old fault-handler slot and `SnMcp`, left for a later wave to prove as chain invariants; main-line step 4 proves them at its state. Every other per-run condition of the arms is **[V?]**.
**Coverage**: the family's arms are the constructors of `TcbArm`: `TCBWriteRegisters` (`wr`) and `TCBConfigure` over `Null` old slots with a zero buffer address (`cfg`), `TCBSetSchedParams` (`ssp`). **[V?]**: no concrete state satisfies the arms' per-run premises yet (`WriteRegsArm`, `CfgArm`); they are closed by the main line's steps 6 and 5. `g2` is all of `SnArmG2`, so the gate is wider than `TcbArm` (`SnArmG2` also lists `TCBUnbindNotification`);
that label has no `TcbArm` constructor, so a run on it is not in the family. The gate is not a coverage claim.
Adding an arm family adds one constructor to `TcbGate`, one to `TcbArm` and one case to each of `SnDecL.ofTcb`, `InvLk.ofTcb`, `snRun`, `caRun`, `InvDec.ofTcb*`, `KDec.ofSnTcb`, `tcb.entBA`, `tcb.entD`;
the constructor `S1aStepAny.tcb` and its consumers do not change.

Named premises: [P] `P0.ArchTotal`; **[P]** `∃ hPl : ArchPlat ar, n = hPl.ipa` (the field `hP` of `S1aStepAny.tcb` and the hypothesis of the entries: the IS / Configure chains are at `hPl.ipa`; unused by the arms
that do not need it); [J] `RunVcpuInv` at the start. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')

/-- **The label gate of the TCB family**, one constructor per arm family (module docstring). -/
inductive TcbGate : capability.Cap → U64 → Prop
  | g2 {cap : capability.Cap} {lbl : U64} : SnArmG2 cap lbl → TcbGate cap lbl
  | cfg {cap : capability.Cap} {lbl : U64} : SnArmCfg cap lbl → TcbGate cap lbl
  | is {cap : capability.Cap} {lbl : U64} : SnArmIS cap lbl → TcbGate cap lbl

variable (st) in
/-- **The per-run arm fact of the TCB family**, one constructor per arm (module docstring). -/
inductive TcbArm (H : Heap) : S → U64 → Prop
  | wr {s : S} {cptr : U64} : WriteRegsArm st s cptr → TcbArm H s cptr
  | ssp {s : S} {cptr : U64} : SspArm st H s cptr → TcbArm H s cptr
  | cfg {s : S} {cptr : U64} : CfgArm st s cptr → TcbArm H s cptr

variable (st) in
/-- **The family's tail fact**: the conjunction of the arms' label-guarded tail facts (`XIS`: `SetTimeoutEndpoint` / `SetSchedParams`, none of them an arm yet; `XCfg`: `Configure`). -/
def XTcb (H : Heap) (s : S) (cap : capability.Cap) (lbl : U64) : Prop := XIS st H s cap lbl ∧ XCfg st s cap lbl

variable (st) in
/-- **The lookups' facts over the family's gate**, with the tail fact `XIS` (module docstring). -/
def TcbDec (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  SnDecFull st TcbGate (XTcb st H) H Cs OS U Ac s cptr

local macro "lblNe" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint,
    fl4_abi.label.TCBConfigure]))

/-- **`TcbArm` gives the label gate `SnDecL` over `TcbGate` with the tail `XIS`.** -/
theorem SnDecL.ofTcb {s : S} {cptr : U64} (h : TcbArm st H s cptr) : SnDecL st TcbGate (XTcb st H) s cptr := by
  cases h with
  | wr h =>
    intro r1 cap buf info e er ec ei eb ee
    obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := h
    rw [er] at hlk; cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    exact ⟨TcbGate.g2 (Or.inr ⟨t, rfl, Or.inr hl⟩), ⟨fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe),
      fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe)⟩, fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe)⟩
  | cfg h =>
    intro r1 cap buf info e er ec ei eb ee
    obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl, hc, hv, hbf, hargs⟩ := h
    rw [er] at hlk; cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    exact ⟨TcbGate.cfg ⟨t, rfl, hl⟩, ⟨fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe),
      fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe)⟩,
      fun t' h' _ => by cases h'; exact ⟨hc, hv, hbf, hargs⟩⟩
  | ssp h =>
    intro r1 cap buf info e er ec ei eb ee
    obtain ⟨g, x⟩ := SnDecL.ofSsp h r1 cap buf info e er ec ei eb ee
    obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, -, -, hl, -⟩ := h
    rw [er] at hlk; cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    exact ⟨TcbGate.is g, x, fun t' _ hl' => absurd (hl.symm.trans hl') (by lblNe)⟩

/-- **`TcbArm` gives the lookups.** -/
theorem InvLk.ofTcb {s : S} {cptr : U64} (h : TcbArm st H s cptr) : InvLk st s cptr := by
  cases h with
  | wr h => exact InvLk.ofWriteRegs h
  | cfg h => exact InvLk.ofCfg h
  | ssp h => exact InvLk.ofSsp h

/-- **A `TcbDec` at a `WriteRegsArm` is the gate's `SnDecG2`** (the lookups are deterministic). -/
theorem TcbDec.toG2 {s : S} {cptr : U64} (hD : TcbDec st H Cs OS U Ac s cptr) (harm : WriteRegsArm st s cptr) :
    SnDecG2 st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨-, Dp, Pp', -⟩ := hD r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  exact ⟨Or.inr ⟨t, rfl, Or.inr hl⟩, Dp, Pp'⟩

/-- **A `TcbDec` gives the lookups' `LkDec`.** -/
theorem TcbDec.lk {s : S} {cptr : U64} (hD : TcbDec st H Cs OS U Ac s cptr) : LkDec st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨-, Dp, Pp', -⟩ := hD r1 cap buf info e er ec ei eb ee
  exact ⟨Dp, Pp'⟩

/-- **A `TcbDec` at a `SspArm` is the gate's `SnDecIS`.** -/
theorem TcbDec.toIS {s : S} {cptr : U64} (hD : TcbDec st H Cs OS U Ac s cptr) (harm : SspArm st H s cptr) :
    SnDecIS st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨-, Dp, Pp', hx⟩ := hD r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  exact ⟨Or.inr ⟨t, rfl, hl⟩, Dp, Pp', hx.1.1, hx.1.2⟩

/-- **`SnRun` holds on the family's arms** (`Send` / `NBSend` shape). -/
theorem TcbArm.snRun (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : TcbArm st H s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  cases harm with
  | wr h => exact WriteRegsArm.snRun hA D Pz hDec h
  | cfg h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact CfgArm.snRun hA hPl D Pz hDec h
  | ssp h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact SspArm.snRun hA hPl D Pz hDec h

/-- **`CaRun` holds on the family's arms.** -/
theorem TcbArm.caRun (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} {a : A} {cptr : U64}
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr true true true false)
    (harm : TcbArm st H s cptr) : CaRun st ar H Cs OS Ac extra slot s a cptr := by
  cases harm with
  | wr h => exact WriteRegsArm.caRun hA D Pz hDec hK h
  | cfg h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact CfgArm.caRun hA hPl D Pz hDec hK h
  | ssp h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact SspArm.caRun hA hPl D Pz hDec hK h

set_option maxHeartbeats 8000000 in
/-- **The family's arms as a `KDec`** (the chain at the exit, by cases on the gate). -/
theorem KDec.ofSnTcb (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} {a : A} {cptr : U64}
    (D : CD Ub s) (hDec : TcbDec st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hg, Dp, Pp', hx⟩ := hDec r1 cap buf info e er ec ei eb er2
  cases hg with
  | g2 g =>
    have hD2 : SnDecG2 st H Cs OS U Ac s cptr := by
      intro r1' cap' buf' info' e' er' ec' ei' eb' ee'
      rw [er] at er'; cases ok_inj_ff er'
      rw [ec] at ec'; cases ok_inj_ff ec'
      rw [ei] at ei'; cases ok_inj_ff ei'
      rw [eb] at eb'; cases ok_inj_ff eb'
      rw [er2] at ee'; cases ok_inj_ff ee'
      exact ⟨g, Dp, Pp'⟩
    exact KDec.ofSnG2 hA D hD2 call blk don fp r1 cap buf info e length er ec ei eb er2
  | cfg g =>
    obtain ⟨hPl, rfl⟩ := hP
    obtain ⟨t, rfl, hl⟩ := g
    obtain ⟨hc, hv, hb, hargs⟩ := hx.2 t rfl hl
    exact S1aChainD.cfgKD hA hPl D Dp Pp' hc hv hb a hl length blk call don fp buf
      (tcb.arg.zero_of hargs length buf call r1.slot e)
  | is g =>
    obtain ⟨hPl, rfl⟩ := hP
    have hD3 : SnDecIS st H Cs OS U Ac s cptr := by
      intro r1' cap' buf' info' e' er' ec' ei' eb' ee'
      rw [er] at er'; cases ok_inj_ff er'
      rw [ec] at ec'; cases ok_inj_ff ec'
      rw [ei] at ei'; cases ok_inj_ff ei'
      rw [eb] at eb'; cases ok_inj_ff eb'
      rw [er2] at ee'; cases ok_inj_ff ee'
      exact ⟨g, Dp, Pp', hx.1.1, hx.1.2⟩
    exact KDec.ofSnIS hA hPl D hD3 call blk don fp r1 cap buf info e length er ec ei eb er2

/-- **The decode hook on the family's arms, `Send` shape.** -/
theorem InvDec.ofTcbS (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : TcbDec st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : TcbArm st H s cptr) (blk : Bool) :
    ID Ub s a cptr false blk false false := by
  cases harm with
  | wr h => exact InvDec.ofWriteRegs hA D (hDec.toG2 h) hs h blk
  | ssp h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact InvDec.ofSsp hA hPl D (hDec.toIS h) hs h false blk false
  | cfg h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact InvDec.ofCfg hA hPl D hDec.lk false blk false (KDec.ofSnTcb hA ⟨hPl, rfl⟩ D hDec _ _ _ _) hs h

/-- **The decode hook on the family's arms, `Call` shape.** -/
theorem InvDec.ofTcbC (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : TcbDec st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : TcbArm st H s cptr) :
    ID Ub s a cptr true true true false := by
  cases harm with
  | wr h => exact InvDec.ofWriteRegsC hA D (hDec.toG2 h) hs h
  | ssp h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact InvDec.ofSsp hA hPl D (hDec.toIS h) hs h true true true
  | cfg h =>
    obtain ⟨hPl, rfl⟩ := hP
    exact InvDec.ofCfg hA hPl D hDec.lk true true true (KDec.ofSnTcb hA ⟨hPl, rfl⟩ D hDec _ _ _ _) hs h


/-- **The `Send` / `NBSend` entry over the family's decode premise, minimal form** (`sendIS.entX`'s assembly). -/
theorem syscall.syscall.sendTcb.entX (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => TcbDec st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainX hA _ hnum D2 (Dec := fun s c => TcbDec st H Cs OS U Ac s c)
      hQ (fun _ h => KDecX.ofKD (KDec.ofSnTcb hA hP D2 h _ _ _ _))) hU

/-- **The `SysCall` entry over the family's decode premise, minimal form.** -/
theorem syscall.syscall.callTcb.entX (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => TcbDec st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainX hA _ D2 (Dec := fun s c => TcbDec st H Cs OS U Ac s c) hQ
      (fun _ h => KDecX.ofKD (KDec.ofSnTcb hA hP D2 h _ _ _ _))) hU

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` / `Call` on the family's arms from the start-state facts** (`sendGen.entBA` / `callGen.entBA` instantiated). -/
theorem syscall.syscall.tcb.entBA (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → TcbArm st H s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  rcases hnum with h | h | ⟨rfl, -⟩
  · exact syscall.syscall.sendGen.entBA hA a (Or.inl h) D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h) (fun h => InvLk.ofTcb h)
      (fun D2 Pz2 hLk2 harm => TcbArm.snRun hA hP D2 Pz2 hLk2 harm)
      (fun hp => syscall.syscall.sendTcb.entX hA hP a (Or.inl h) D Pz hp hU)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (fun D2 hsa h harm => InvDec.ofTcbS hA hP D2 h hsa harm _)
  · exact syscall.syscall.sendGen.entBA hA a (Or.inr h) D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h) (fun h => InvLk.ofTcb h)
      (fun D2 Pz2 hLk2 harm => TcbArm.snRun hA hP D2 Pz2 hLk2 harm)
      (fun hp => syscall.syscall.sendTcb.entX hA hP a (Or.inr h) D Pz hp hU)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (fun D2 hsa h harm => InvDec.ofTcbS hA hP D2 h hsa harm _)
  · exact syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h) (fun h => InvLk.ofTcb h)
      (fun D2 Pz2 hLk2 hd harm => TcbArm.caRun hA hP D2 Pz2 hLk2 (KDec.ofSnTcb hA hP D2 hd _ _ _ _) harm)
      (fun hp => syscall.syscall.callTcb.entX hA hP a D Pz hp hU)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (fun D2 hsa h harm => InvDec.ofTcbC hA hP D2 h hsa harm)

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` / `Call` on the family's arms with the chain at the exit** (the entry of `S1aStepAny.tcb`). -/
theorem syscall.syscall.tcb.entD (hA : P0.ArchTotal ar) (hP : ∃ hPl : ArchPlat ar, n = hPl.ipa) {s : S} (a : A)
    {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => TcbArm st H s c)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ED s' ⦄ := by
  rcases hnum with h | h | ⟨rfl, hb⟩
  · exact syscall.syscall.sendGen.entD hA a (Or.inl h) D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h)
      (fun D2 Pz2 hLk2 harm => TcbArm.snRun hA hP D2 Pz2 hLk2 harm)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (syscall.syscall.tcb.entBA hA hP a (Or.inl h) D Pz hU hC ni nvm hRV hpre)
  · exact syscall.syscall.sendGen.entD hA a (Or.inr h) D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h)
      (fun D2 Pz2 hLk2 harm => TcbArm.snRun hA hP D2 Pz2 hLk2 harm)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (syscall.syscall.tcb.entBA hA hP a (Or.inr (Or.inl h)) D Pz hU hC ni nvm hRV hpre)
  · exact syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := TcbGate) (X := XTcb st H)
      (Dec := fun s c => TcbDec st H Cs OS U Ac s c) (Arm := fun s c => TcbArm st H s c) hpre
      (fun h => SnDecL.ofTcb h) (fun h => h)
      (fun D2 Pz2 hLk2 hd harm => TcbArm.caRun hA hP D2 Pz2 hLk2 (KDec.ofSnTcb hA hP D2 hd _ _ _ _) harm)
      (fun D2 h _ _ _ _ => KDec.ofSnTcb hA hP D2 h _ _ _ _)
      (syscall.syscall.tcb.entBA hA hP a (Or.inr (Or.inr ⟨rfl, hb⟩)) D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
