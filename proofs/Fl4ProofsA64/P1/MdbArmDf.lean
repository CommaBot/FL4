/-
P1 (aarch64, gen 140): **the DF-family arms to `ArmQI`** (gen-140 ruling, items 2–3; the Architect's 05:27Z note: one
shared wrapper, each arm a short instance).

* **`ArmQI.ofDF`** (the wrapper): a `DF (curW s)` step of a decode arm (MdbLiveX) whose end state carries `BlkOK`
  gives `ArmQI` at the decode's own heap and slots: `SysL ∧ SymL` by `SysL.df`, every `OS` word kept (`K8` words by
  `kw7_not_os`, the low state-block words by `A64Layout.kslo`), no ASID-table word written (`DfW.notAsW`), then
  MdbArmTab's `ArmQI.ofW`. An arm instance needs only its `dfK` lemma (post `DF ∧ BlkOK`).
* **Domain** (first instance): MdbLiveX's `domain.decode.dfK` (the body of `domain.decode.df`, moved, with
  `BlkOK` carried; `set_dom_sched.dfK`), top **`syscall.decode_invocation.domain_armQI`** (and `domain_armQ`).
* Further instances, each a `dfK` lemma (the arm's `DF` body, moved, `BlkOK` carried; the old `DF` lemma its
  projection, statement unchanged) and a short top: IRQ Ack (**`irqAck_armQI`**, MdbLiveX's `ackDFK`), TCB
  SetTLSBase (**`tls_armQI`**, `tlsDFK`), TCB SetPACKeys (**`pac_armQI`**, MdbPacL's `pacDFK`, the key loop's
  invariant with `BlkOK` by `blk_wrT`), TCB SetFlags (**`flags_armQI`**, MdbRegL's `flagsDFK`: the caller's
  `RESTART` kept to the final `RUNNING` write, QueueInvAll's `running_bxi`), VCPU ReadReg (**`vcRead_armQI`**,
  MdbVcRdL's `decode_read_reg.dfK` with `reply1.dfK`).
* (gen 143, Architect 06:55Z) **The frame exported**: `ArmQI.ofDFK` and the `…_armQIK` tops post
  `ArmQI ∧ TabKeep ∧ OSKeep` (MdbTabKeep's `TabKeep` by MdbArmTab's `ArmQI.ofWK`; `OSKeep` the one the wrapper
  computes; `TabKeep.refl` / `OSKeep.rfl'` on the unchanged exits). The bodies moved there; `ArmQI.ofDF` and the
  `…_armQI` tops are their `.1` projections, statements unchanged.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofDFK`**,
**`syscall.decode_invocation.domain_armQIKAt`**, **`syscall.decode_invocation.irqAck_armQIKAt`**,
**`syscall.decode_invocation.tls_armQIKAt`**, **`syscall.decode_invocation.pac_armQIKAt`**,
**`syscall.decode_invocation.flags_armQIKAt`**, **`syscall.decode_invocation.vcRead_armQIKAt`** post MdbPoolA's
`ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved, and that
name is now its `ArmQIAt.toQI` projection (statement unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofDFK` and the six `…_armQIKAt` tops also post the `ArmVsK`
they build (last conjunct; `ArmVsK.refl` on the unchanged exits); the `…_armQIK` projections take `h.2.1, h.2.2.1`.

Named premises: none. Case facts: none new. `hvr` is the entry record's `DelIn.del.vr`.
-/
import Fl4ProofsA64.P1.MdbArmTab
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- (gen 147, ruling (a)) **`ArmQI.ofDFK` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`ArmQI.ofDFK` its projection). -/
theorem ArmQIAt.ofDFK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (d : DF st H Cs (L.curW s) Ko s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hSg := D.bxi.blk.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  have k : OSKeep st OS s s' := OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
    rcases hF with hk | ⟨o, -, hl, -, e⟩
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
  have hA : ∀ b, DfW st H.tcbs Cs H.frame H.scBits Ko s b → ¬ AsW (L.ksb s) b :=
    fun b hd => DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
  have vk : ArmVsK st H OS Vc s s' := ArmVsK.ofDF q d hA
  exact (fun h => ⟨h.1, h.2, k, vk⟩) (ArmQIAt.ofWK hvr d.w hA k
    (SysL.df P D.bxi D.run (fun o _ hl y hy => B.ly.kslo o hl y hy) B Y d) hb vk.toVs)

/-- (gen 143) **`ofDF` with `TabKeep ∧ OSKeep` exported** (the body of `ofDF`, moved). -/
theorem ArmQI.ofDFK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (d : DF st H Cs (L.curW s) Ko s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' :=
  (fun h => ⟨h.1.toQI, h.2.1, h.2.2.1⟩) (ArmQIAt.ofDFK D P B Y hvr d hb)

/-- **The DF-family wrapper** (module docstring). -/
theorem ArmQI.ofDF {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (d : DF st H Cs (L.curW s) Ko s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' :=
  (ArmQI.ofDFK D P B Y hvr d hb).1

/-! ## Domain -/

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.domain_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.domain_armQIK` its projection). -/
theorem syscall.decode_invocation.domain_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (domain.decode.dfK hA s a lbl len buf extra D) fun r d => by
      obtain ⟨r, s', a'⟩ := r
      exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`domain_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `domain_armQI`, moved). -/
theorem syscall.decode_invocation.domain_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.domain_armQIKAt hA D P B Y hvr a lbl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Domain arm of `decode_invocation` to `ArmQI`** (module docstring). -/
theorem syscall.decode_invocation.domain_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.domain_armQIK hA D P B Y hvr a lbl len blk call don fp buf)
    fun _ h => h.1

/-- `domain_armQI`'s projection to `ArmQ`. -/
theorem syscall.decode_invocation.domain_armQ (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.domain_armQI hA D P B Y hvr a lbl len blk call don fp buf)
    fun _ h => h.q

/-! ## IRQ Ack and TCB SetTLSBase -/

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.irqAck_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.irqAck_armQIK` its projection). -/
theorem syscall.decode_invocation.irqAck_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {irq : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQAckIRQ) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact WP.spec_mono (interrupt.decode_irq_handler.ackDFK hA D a irq hl) fun r d => by
    obtain ⟨r, s', a'⟩ := r
    exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`irqAck_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `irqAck_armQI`, moved). -/
theorem syscall.decode_invocation.irqAck_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {irq : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQAckIRQ) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.irqAck_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The IrqHandler arm at Ack to `ArmQI`** (MdbLiveX's `ackDFK`). -/
theorem syscall.decode_invocation.irqAck_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {irq : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQAckIRQ) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.irqAck_armQIK hA D P B Y hvr a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.tls_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.tls_armQIK` its projection). -/
theorem syscall.decode_invocation.tls_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.tlsDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`tls_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `tls_armQI`, moved). -/
theorem syscall.decode_invocation.tls_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.tls_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Thread arm at SetTLSBase to `ArmQI`** (MdbLiveX's `tlsDFK`). -/
theorem syscall.decode_invocation.tls_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTLSBase) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.tls_armQIK hA D P B Y hvr a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.pac_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.pac_armQIK` its projection). -/
theorem syscall.decode_invocation.pac_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPACKeys) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.pacDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`pac_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `pac_armQI`, moved). -/
theorem syscall.decode_invocation.pac_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPACKeys) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.pac_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Thread arm at SetPACKeys to `ArmQI`** (MdbPacL's `pacDFK`). -/
theorem syscall.decode_invocation.pac_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPACKeys) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.pac_armQIK hA D P B Y hvr a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.flags_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.flags_armQIK` its projection). -/
theorem syscall.decode_invocation.flags_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.flagsDFK hA D hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`flags_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `flags_armQI`, moved). -/
theorem syscall.decode_invocation.flags_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.flags_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Thread arm at SetFlags to `ArmQI`** (MdbRegL's `flagsDFK`). -/
theorem syscall.decode_invocation.flags_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetFlags) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.flags_armQIK hA D P B Y hvr a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.vcRead_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.vcRead_armQIK` its projection). -/
theorem syscall.decode_invocation.vcRead_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {vc : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadReg) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  iterate 2
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) (lbl_ne_of_val (by
      simp [fl4_abi.label.ARMVCPUReadReg, fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ]))) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (vcpu.decode_read_reg.dfK hA D a vc len call buf) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact ArmQIAt.ofDFK D P B Y hvr d.1 d.2

/-- (gen 143) **`vcRead_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `vcRead_armQI`, moved). -/
theorem syscall.decode_invocation.vcRead_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {vc : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadReg) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.vcRead_armQIKAt hA D P B Y hvr a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The `Vcpu` arm at ReadReg to `ArmQI`** (MdbVcRdL's `decode_read_reg.dfK`). -/
theorem syscall.decode_invocation.vcRead_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {vc : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadReg) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.vcRead_armQIK hA D P B Y hvr a hl len blk call don fp buf)
    fun _ h => h.1

end ST
end R
end W7

end

end Fl4ProofsA64.P1
