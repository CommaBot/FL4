/-
P1 (aarch64, gen 141): **the DM-family wrapper and the liveness-dropping arms to `ArmQI`** (gen-141 ruling, item 2:
TCB UnbindNotification, SchedContext UnbindObject / Unbind, SchedContext Consumed; Suspend stays out, `hrv`).

* **`K8.KW.notAsWE`**: MdbCnArmQ's `K8.KW.notAsW` with endpoints *and notifications* (`EH H`, the `DM` steps'
  set): a notification is a non-`other` object of `2 ^ 6` bytes, so its head / tail-state words lie off the
  kernel-state block by S1a's two-region `HeapKsOff`, as an endpoint's.
* **`ArmQI.ofDM`** (the wrapper): an arm writing only MdbDfM's **`DmW`** words from the decode's start (`DfW` words of
  the stall / restart / `RUNNING` write, `K8.KW … H.scs H.scBits (EH H)` words of the `DM` steps) with `SysL ∧ SymL`
  and `BlkOK` at its end gives `ArmQI` at the decode's own heap and slots: `OSKeep` by `kw7_not_os` (the SC words
  under `ScApart`, the `EH` words), MdbLiveX's `A64Layout.kslo` for the low state-block words; no table word written
  (`DfW.notAsW`, `K8.KW.notAsWE`); then MdbArmTab's `ArmQI.ofW`.
* Per arm a `…LK` lemma in MdbDfM (the arm's body, moved, posting the end's `BlkOK` and the `DmW` frame; the old
  lemma its projection, statement unchanged; the restart's `DF` step by `restartRK`, the unbind's `BlkOK` by
  `unbind_notification.dmK`, Consumed's final `RUNNING` write by QueueInvAll's `running_bxi`) and a top here:
  **`syscall.decode_invocation.unbindN_armQI`**, **`scUnbind_armQI`**, **`scConsumed_armQI`** (and `…_armQ`).
* (gen 143) **The frame exported**: `ArmQI.ofDMK`, `unbindN_armQIK`, `scUnbind_armQIK`, `scConsumed_armQIK` post
  `ArmQI ∧ TabKeep ∧ OSKeep` (bodies moved; the old names their `.1` projections, statements unchanged).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofDMK`**,
**`syscall.decode_invocation.unbindN_armQIKAt`**, **`syscall.decode_invocation.scUnbind_armQIKAt`**,
**`syscall.decode_invocation.scConsumed_armQIKAt`** post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H,
OS)`); each is the body of the name without `At`, moved, and that name is now its `ArmQIAt.toQI` projection (statement
unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofDMK` and the three `…_armQIKAt` tops also post the
`ArmVsK` they build (last conjunct).

Named premises: none. Case facts: none new; `hks : HeapKsOff H (L.ksb s)` (S1aPlace, ruled gen 136) and the
state-free `ScApart H.scs H.scBits OS` (as MdbDfM's tops) are read. `hvr` is the entry record's `DelIn.del.vr`.
-/
import Fl4ProofsA64.P1.MdbArmDfB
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

/-- **No ASID-table word is a `K8.KW` word with endpoints and notifications** (module docstring). -/
theorem K8.KW.notAsWE {Sg Scs Vc Ub Pt Es : Set U64} {Z : U64 → Nat} {s0 : S} (hH : HeapOK H)
    (F : TabF st H Cs OS s0) (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hks : HeapKsOff H (L.ksb s0)) (hE : ∀ e ∈ Es, H e = some .ep ∨ H e = some .ntfn)
    (hN : ∀ c ∈ Cs, NodePlaced st H.tcbs s0 c) {b : U64}
    (hk : K8.KW st H.tcbs Cs Sg Scs Z Es s0 b) (hb : AsW (L.ksb s0) b) : False := by
  rcases hk with ⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c, hc, o, ho, -, e⟩ | h | ⟨c, hc, h⟩ | ⟨e0, he, e⟩
  · exact F.tcb hH hy hK hb e.symm
  · exact F.node rfl hc (hN c hc) ho hb e.symm
  · exact hvr.sg b (Or.inr hb) h
  · exact hvr.sc b (Or.inr hb) c hc h
  obtain ⟨o, h1, h2, -, rfl⟩ := hb
  have hv : (wa (L.ksb s0) o).val = (L.ksb s0).val + o.val := wadd_val (by have := F.ksw; omega)
  obtain ⟨k, hk, hk6⟩ : ∃ k, H e0 = some k ∧ 4 ≤ k.bits ∧ k.bits ≤ 6 ∧ (∀ z, k ≠ .other z) := by
    rcases hE e0 he with g | g
    · exact ⟨_, g, by simp [HKind.bits], by simp [HKind.bits], fun z h => by cases h⟩
    · exact ⟨_, g, by simp [HKind.bits], by simp [HKind.bits], fun z h => by cases h⟩
  have hf := hH.fits e0 _ hk
  have g := hks.1 e0 _ hk hk6.2.2
  have h16 : 16 ≤ 2 ^ k.bits := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk6.1)
  have h64 : 2 ^ k.bits ≤ 64 := le_trans (Nat.pow_le_pow_right (by norm_num) hk6.2.1) (by norm_num)
  rcases e with e | e
  all_goals
    have hv' := congrArg UScalar.val e
    simp only [epHeadA, epTSA, layout.ep.HEAD, layout.ep.TAIL_STATE] at hv'
    rw [hv'] at hv
    rw [wadd_val (by simp; omega)] at hv
    simp at hv
    omega

/-- (gen 147, ruling (a)) **`ArmQI.ofDMK` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`ArmQI.ofDMK` its projection). -/
theorem ArmQIAt.ofDMK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (w : WritesIn st s s' (DmW st H Cs s))
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hSg := D.bxi.blk.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  have k : OSKeep st OS s s' := OSKeep.of_in P.os w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, -, hl, -, e⟩) | hk
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact kw7_not_os (Es := EH H) q hSg.sub hSA (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
  have hA : ∀ b, DmW st H Cs s b → ¬ AsW (L.ksb s) b := fun b hd => by
    rcases hd with hd | hd
    · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
    · exact fun ha => K8.KW.notAsWE P.heap F hvr hks (fun _ he => he) (fun c hc => q.nodes c hc) hd ha
  have vk : ArmVsK st H OS Vc s s' := ArmVsK.ofDM P.heap q w hA
  exact (fun h => ⟨h.1, h.2, k, vk⟩) (ArmQIAt.ofWK hvr w hA k hS hb vk.toVs)

/-- (gen 143) **`ofDM` with `TabKeep ∧ OSKeep` exported** (the body of `ofDM`, moved). -/
theorem ArmQI.ofDMK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (w : WritesIn st s s' (DmW st H Cs s))
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' :=
  (fun h => ⟨h.1.toQI, h.2.1, h.2.2.1⟩) (ArmQIAt.ofDMK D P B hvr hks hSA w hS hb)

/-- **The DM-family wrapper** (module docstring). -/
theorem ArmQI.ofDM {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (w : WritesIn st s s' (DmW st H Cs s))
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' :=
  (ArmQI.ofDMK D P B hvr hks hSA w hS hb).1

/-! ## The arms -/

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.unbindN_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.unbindN_armQIK` its projection). -/
theorem syscall.decode_invocation.unbindN_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBUnbindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.unbindNLK hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDMK D P B hvr hks hSA d.w d.sys d.blk

/-- (gen 143) **`unbindN_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `unbindN_armQI`, moved). -/
theorem syscall.decode_invocation.unbindN_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBUnbindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.unbindN_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Thread arm at UnbindNotification to `ArmQI`** (MdbDfM's `unbindNLK`). -/
theorem syscall.decode_invocation.unbindN_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBUnbindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.unbindN_armQIK hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.scUnbind_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`;
the body moved here, `syscall.decode_invocation.scUnbind_armQIK` its projection). -/
theorem syscall.decode_invocation.scUnbind_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (schedcontext.decode.unbindLK hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDMK D P B hvr hks hSA d.w d.sys d.blk

/-- (gen 143) **`scUnbind_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `scUnbind_armQI`, moved). -/
theorem syscall.decode_invocation.scUnbind_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.scUnbind_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The SchedContext arm at UnbindObject / Unbind to `ArmQI`** (MdbDfM's `unbindLK`). -/
theorem syscall.decode_invocation.scUnbind_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.scUnbind_armQIK hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
    fun _ h => h.1

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.scConsumed_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`;
the body moved here, `syscall.decode_invocation.scConsumed_armQIK` its projection). -/
theorem syscall.decode_invocation.scConsumed_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextConsumed)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (schedcontext.decode.consumedLK hA D P B Y hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDMK D P B hvr hks hSA d.w d.sys d.blk

/-- (gen 143) **`scConsumed_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `scConsumed_armQI`, moved). -/
theorem syscall.decode_invocation.scConsumed_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextConsumed)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.scConsumed_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The SchedContext arm at Consumed to `ArmQI`** (MdbDfM's `consumedLK`). -/
theorem syscall.decode_invocation.scConsumed_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextConsumed)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.scConsumed_armQIK hA D P B Y hvr hks hSA hcap a hl len blk call don fp
    buf)
    fun _ h => h.1

/-! ## Projections to `ArmQ` -/

theorem syscall.decode_invocation.unbindN_armQ (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBUnbindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.unbindN_armQI hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
    fun _ h => h.q

theorem syscall.decode_invocation.scUnbind_armQ (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.scUnbind_armQI hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
    fun _ h => h.q

theorem syscall.decode_invocation.scConsumed_armQ (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {p b : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.SchedContextConsumed)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.scConsumed_armQI hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)
    fun _ h => h.q

end ST
end R
end W7

end

end Fl4ProofsA64.P1
