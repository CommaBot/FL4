/-
P1 (aarch64, gen 141): **the DFB-family wrapper and TCB ReadFPU to `ArmQI`** (gen-141 ruling, item 1).

* **`frObj_notAsW`**: no word of an `other` heap object of size at least `2 ^ 12` (a frame cap's object) is an
  ASID-table word. From S1a's two-region `HeapKsOff` (ruled case fact, as for MdbCnArmQ's `K8.KW.notAsW`): an `other`
  object lies off the kernel-state block, inside its low region `[kb, kb + 223488)`, or inside the table's
  `[kb + 772352, kb + 773376)` — the last one has room for at most `2 ^ 10` bytes. (The gen-140 plan's
  "frames are `H.frame` objects" is not the reason: frame objects are `other` objects, of `Ω \ Sg`, like the
  table; `HeapKsOff` is needed.)
* **`ArmQI.ofDFB`** (the wrapper): a MdbLiveX `DFB (curW s) Ko Bw` step whose extra words are MdbFpuL's `FrBw`
  words (frame-object words off the `OS` slots), with `SysL ∧ SymL` and `BlkOK` at its end, gives `ArmQI` at the
  decode's own heap and slots: `OSKeep` as in MdbArmDf's `ArmQI.ofDF` plus `FrBw`'s slot exclusion, no table word
  written (`DfW.notAsW`, `frObj_notAsW`), then MdbArmTab's `ArmQI.ofW`.
* **TCB ReadFPU** (first instance): MdbFpuL's `tcb.decode.readFpuLK`, top
  **`syscall.decode_invocation.readFpu_armQI`** (and `readFpu_armQ`).
* (gen 143) **The frame exported**: `ArmQI.ofDFBK`, `readFpu_armQIK` post `ArmQI ∧ TabKeep ∧ OSKeep` (bodies
  moved; `ArmQI.ofDFB`, `readFpu_armQI` their `.1` projections, statements unchanged).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofDFBK`**,
**`syscall.decode_invocation.readFpu_armQIKAt`** post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H,
OS)`); each is the body of the name without `At`, moved, and that name is now its `ArmQIAt.toQI` projection (statement
unchanged).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofDFBK` and `readFpu_armQIKAt` also post the `ArmVsK` they
build (last conjunct).

Named premises: none. Case facts: none new; `hks : HeapKsOff H (L.ksb s)` (S1aPlace, ruled gen 136) is read, as by
the CNode arms. `hvr` is the entry record's `DelIn.del.vr`.
-/
import Fl4ProofsA64.P1.MdbArmDf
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

/-- **No word of a large `other` object is an ASID-table word** (module docstring). -/
theorem frObj_notAsW {kb b ptr : U64} {z : Nat} (hks : HeapKsOff H kb) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hp : H ptr = some (.other z)) (hz : 12 ≤ z) (h1 : ptr.val ≤ b.val) (h2 : b.val < ptr.val + 2 ^ z)
    (hb : AsW kb b) : False := by
  obtain ⟨o, o1, o2, -, rfl⟩ := hb
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  have h4 : 4096 ≤ 2 ^ z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hz)
  rw [hv] at h1 h2
  rcases hks.2 ptr z hp with g | g | g | g <;> omega

/-- (gen 147, ruling (a)) **`ArmQI.ofDFBK` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`ArmQI.ofDFBK` its projection). -/
theorem ArmQIAt.ofDFBK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Bw : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs (L.curW s) Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s b)
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hSg := D.bxi.blk.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  have k : OSKeep st OS s s' := OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, -, hl, -, e⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact (hBw b hw).1.2.2 x hx ⟨h1, h2⟩
  have hA : ∀ b, (DfW st H.tcbs Cs H.frame H.scBits Ko s b ∨ Bw b) → ¬ AsW (L.ksb s) b := fun b hd => by
    rcases hd with hd | hw
    · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
    · obtain ⟨ptr, z, hp, hz, h1, h2⟩ := (hBw b hw).1.2.1
      exact fun ha => frObj_notAsW hks F.ksw hp hz h1 h2 ha
  have vk : ArmVsK st H OS Vc s s' :=
    ArmVsK.ofFoot P.heap q d.w (fun b hb => hb.imp_right fun hw => Or.inr (hBw b hw).2) hA
  exact (fun h => ⟨h.1, h.2, k, vk⟩) (ArmQIAt.ofWK hvr d.w hA k hS hb vk.toVs)

/-- (gen 143) **`ofDFB` with `TabKeep ∧ OSKeep` exported** (the body of `ofDFB`, moved). -/
theorem ArmQI.ofDFBK {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Bw : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs (L.curW s) Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s b)
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' :=
  (fun h => ⟨h.1.toQI, h.2.1, h.2.2.1⟩) (ArmQIAt.ofDFBK D P B hvr hks d hBw hS hb)

/-- **The DFB-family wrapper** (module docstring). -/
theorem ArmQI.ofDFB {Rp Nt Vc' Ub Pt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {Ko : Set Nat} {Bw : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs (L.curW s) Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s b)
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' :=
  (ArmQI.ofDFBK D P B hvr hks d hBw hS hb).1

/-! ## TCB ReadFPU -/

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.readFpu_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.readFpu_armQIK` its projection). -/
theorem syscall.decode_invocation.readFpu_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.readFpuLK hA D P B Y hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDFBK D P B hvr hks d.2.2 (fun _ h => h) d.1 d.2.1

/-- (gen 143) **`readFpu_armQI` with `TabKeep ∧ OSKeep` exported** (the body of `readFpu_armQI`, moved). -/
theorem syscall.decode_invocation.readFpu_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.readFpu_armQIKAt hA D P B Y hvr hks a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The Thread arm at ReadFPU to `ArmQI`** (MdbFpuL's `readFpuLK`). -/
theorem syscall.decode_invocation.readFpu_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.readFpu_armQIK hA D P B Y hvr hks a hl len blk call don fp buf)
    fun _ h => h.1

/-- `readFpu_armQI`'s projection to `ArmQ`. -/
theorem syscall.decode_invocation.readFpu_armQ (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.readFpu_armQI hA D P B Y hvr hks a hl len blk call don fp buf)
    fun _ h => h.q

end ST
end R
end W7

end

end Fl4ProofsA64.P1
