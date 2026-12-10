import Fl4ProofsA64.P1.S1aActArm2
import Fl4ProofsA64.P1.S1aActSend
import Fl4ProofsA64.P1.S1aCnNiOfCt3
import Fl4ProofsA64.P1.S1aEntryW25S5R
import Fl4ProofsA64.P1.S1aEntryW25S5Df
import Fl4ProofsA64.P1.S1aEntryW25S5Tls
import Fl4ProofsA64.P1.S1aCGEV2
import Fl4ProofsA64.P1.S1aKsbWire
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **the `Send` / `NBSend` entries keep `SchedAct` on the CNode `Copy` / `Mint` arm**.

* **`syscall.syscall.sendGen.entA`**: `send.entA` over any lookup predicate `Dec` and per-run arm fact `Arm`: the entry's `S1aStepEnt`
  (from a hook `hEnt`), `SchedAct` and `CurRun` at the exit, given the decode hooks `hKD` (`KDec`) and `hInv` (`InvDec`).
* **`InvDec.ofCnCp`**: the decode hook of `S1aActInv` on the CNode `Copy` / `Mint` arm (`cnode4Act`, `cnNP`; the call shape is not used).
* **`syscall.syscall.sendC3.entA`**: `Send` / `NBSend` over the C3 gate with the arm fact `CnCpArm` per run.
* **`syscall.syscall.sendGen.entBA`**: `entA` from the start-state facts (`CurRun`, `idle ≠ cur`, `STATE cur ≠ RUNNING_VM`, [J] `RunVcpuInv`); per
  run only the clock and flag facts and the arm fact. The old per-run `SnRun` is discharged by W25's `…Arm.snRun`.
* **`sendC.entBA`**, **`sendC3.entBA`** (arm `NtfnArm ∨ CnCpArm`) and **`sendG2.entBA`** (`NtfnArm ∨ G2Arm`, `G2Arm` = `TlsArm` ∨ `FlagsArm` ∨ `DomainArm`).

Premises: [P] `P0.ArchTotal`; `SchedAct s`. No `[S]`. New file only.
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
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 16000000 in
/-- **`send.entA` over any `Dec` / `Arm`** (module docstring). -/
theorem syscall.syscall.sendGen.entA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (SnQG st ar Dec H Cs OS Ac extra slot blk s2 a2 ∧ SnLk st blk s2 ∧
              ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr) ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s)
    (hEnt : SnPreG st ar Dec H Cs OS Ac extra slot blk s a →
      syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr false blk false false) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (SnQG st ar Dec H Cs OS Ac extra slot blk s2 a2 ∧ SnLk st blk s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr) ∧ SchedAct st s2)
    (fun s2 a2 _ _ _ k hq => ⟨hq, SchedAct.ofCurKeep hs k⟩) hpre
  have h0 : SnPreG st ar Dec H Cs OS Ac extra slot blk s a :=
    WP.spec_mono hP fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1.1⟩⟩
  refine WP.spec_mono (WP.spec_and (hEnt h0)
    (syscall.syscall.gen.schedAct hA a (syscall.send_range hnum) D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  refine WP.spec_mono (WP.spec_and (syscall.dispatch_syscall.sendGen.chainDK hA a2 hnum D2 (Dec := Dec) hQ.1
      (fun _ h => hKD D2 h _ _ _ _))
    (syscall.dispatch_syscall.sendGen.schedAct a2 hnum D2 hsa fun cptr hc =>
      ⟨fun hb => hQ.2.1 hb cptr hc, hInv D2 hsa (hQ.1 cptr hc).1 (hQ.2.2 cptr hc)⟩)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact h

/-- **`CnCpArm` gives the label gate `SnDecL` over the C3 arms.** -/
theorem SnDecL.ofCnCp {G : capability.Cap → U64 → Prop} {s : S} {cptr : U64} (h : CnCpArm st s cptr)
    (hG : ∀ p r g b l, (l = fl4_abi.label.CNodeCopy ∨ l = fl4_abi.label.CNodeMint) → G (.CNode p r g b) l) :
    SnDecL st G XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', p, rr, gs, g, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := h
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  exact ⟨hG p rr gs g _ hl, trivial⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the CNode `Copy` / `Mint` arm** (`cnode4Act`, `cnNP`; the `Send` shape: `call = false`). -/
theorem InvDec.ofCnCp {s : S} {a : A} {cptr : U64} {blk : Bool} (D : CD Ub s) (hKD : KDc Ub s a cptr false blk false false)
    (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : CnCpArm st s cptr) :
    ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', p, rr, gs, g, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  have hl4 : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint ∨
      info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate :=
    hl.elim Or.inl fun h => Or.inr (Or.inl h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.cnode4Act Dp Pp' D.ch.sys ec hs a hl4 rfl length blk false false false buf))
    (syscall.decode_invocation.cnNP (st := st) (ar := ar) s a hl e blk false false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
  exact ⟨hk, hsa, fun h => hnp _ h rfl, fun hc => absurd hc (by simp)⟩

theorem SnDecC3'.lk {s : S} {cptr : U64} (h : SnDecC3' st H Cs OS U Ac s cptr) : LkDec st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let x := h r1 cap buf info e a b c d f; ⟨x.2.1, x.2.2⟩

theorem SnDecC'.lk {s : S} {cptr : U64} (h : SnDecC' st H Cs OS U Ac s cptr) : LkDec st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let x := h r1 cap buf info e a b c d f; ⟨x.2.1, x.2.2⟩

theorem SnDecG2.lk {s : S} {cptr : U64} (h : SnDecG2 st H Cs OS U Ac s cptr) : LkDec st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let x := h r1 cap buf info e a b c d f; ⟨x.2.1, x.2.2⟩

theorem SnDecFull.toC' {s : S} {cptr : U64} (h : SnDecFull st SnArmC XnoneG H Cs OS U Ac s cptr) :
    SnDecC' st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨g, dp, pz, _⟩ := h r1 cap buf info e a b c d f; ⟨g, dp, pz⟩

/-- **`NtfnArm` gives the label gate** over any gate that contains the Notification signal arm. -/
theorem SnDecL.ofNtfn {G : capability.Cap → U64 → Prop} {s : S} {cptr : U64} (h : NtfnArm st s cptr)
    (hG : ∀ nn b rv l, G (.Notification nn b true rv) l) : SnDecL st G XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', nn, b, rv, buf', info', e', hlk, hcap, -⟩ := h
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  exact ⟨hG nn b rv _, trivial⟩

theorem InvLk.ofNtfn {s : S} {cptr : U64} (h : NtfnArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, nn, b, rv, buf, info, e, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r1, _, buf, info, e, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the Notification signal arm** (Slot 1's `sendArm.act`; the `Send` shape). -/
theorem InvDec.ofNtfn (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool} (D : CD Ub s)
    (hKD : KDc Ub s a cptr false blk false false) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (harm : NtfnArm st s cptr) : ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', nn, b, rv, buf', info', e', hlk, hcap, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.sendArm.act hA D Dp Pp' ec a (Or.inl ⟨nn, b, true, rv, rfl⟩) length blk false false
      false buf hs)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hsa, hnp, -⟩ := h
  exact ⟨hk, hsa, hnp, fun hc => absurd hc (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` over the C3 gate keep `SchedAct` and give `CurRun`**, with the arm fact `CnCpArm` per run (module docstring). -/
theorem syscall.syscall.sendC3.entA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (SnQG st ar (fun s c => SnDecC3' st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s2 a2 ∧ SnLk st blk s2 ∧
              ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → CnCpArm st s2 cptr) ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entA hA a hnum D Pz (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c)
    (Arm := fun s c => CnCpArm st s c) hpre hU hs (fun h => syscall.syscall.sendC3.entK' hA a hnum D Pz h hU)
    (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofCnCp D2 (KDec.ofSnC3' hA D2 h _ _ _ _) h.lk hsa harm)

/-- **A frame-free decode** for the arms `Arm` that name the lookups: the lookups succeed. -/
theorem InvLk.ofCnCp {s : S} {cptr : U64} (h : CnCpArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, p, rr, gs, g, buf, info, e, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨r1, .CNode p rr gs g, buf, info, e, h1, h2, h3, h4, h5⟩

theorem SnDecFull.toC3' {s : S} {cptr : U64} (h : SnDecFull st SnArmC3 XnoneG H Cs OS U Ac s cptr) :
    SnDecC3' st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨g, dp, pz, _⟩ := h r1 cap buf info e a b c d f; ⟨g, dp, pz⟩

theorem SnDecFull.toG2' {s : S} {cptr : U64} (h : SnDecFull st SnArmG2 XnoneG H Cs OS U Ac s cptr) :
    SnDecG2 st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨g, dp, pz, _⟩ := h r1 cap buf info e a b c d f; ⟨g, dp, pz⟩

set_option maxHeartbeats 16000000 in
/-- **`entA` from the start-state facts**: `CurRun`, `idle ≠ cur`, `STATE cur ≠ RUNNING_VM`, [J] `RunVcpuInv`; per run only the clock and
flag facts and the arm fact `Arm`. The hooks turn an `Arm` into the gate (`hL`), the decode predicate (`hFull`), the lookups (`hLk`)
and `SnRun` (`hRun`, the W25 `…Arm.snRun`). -/
theorem syscall.syscall.sendGen.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    {G : capability.Cap → U64 → Prop} {X : S → capability.Cap → U64 → Prop} {Dec Arm : S → U64 → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr ⦄ ⦄ ⦄ ⦄)
    (hL : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → SnDecL st G X s2 cptr)
    (hFull : ∀ {s2 : S} {cptr : U64}, SnDecFull st G X H Cs OS U Ac s2 cptr → Dec s2 cptr)
    (hLk : ∀ {s2 : S} {cptr : U64}, Arm s2 cptr → InvLk st s2 cptr)
    (hRun : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → LkDec st H Cs OS U Ac s2 cptr → Arm s2 cptr →
      SnRun st ar H Cs OS Ac extra slot blk s2 a2 cptr)
    (hEnt : SnPreG st ar Dec H Cs OS Ac extra slot blk s a →
      syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → Dec s2 cptr →
      ∀ call blk' don fp : Bool, KDc Ub2 s2 a2 cptr call blk' don fp)
    (hInv : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 → SchedAct st s2 → Dec s2 cptr → Arm s2 cptr →
      ID Ub2 s2 a2 cptr false blk false false) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (SnQG st ar Dec H Cs OS Ac extra slot blk s2 a2 ∧ SnLk st blk s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → Arm s2 cptr))
    (fun s2 a2 d Pz2 hU2 k hq => by
      obtain ⟨_, _, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      refine ⟨fun cptr hc => ?_, fun hb cptr hc => hLk (hq.2 cptr hc), hq.2⟩
      have harm := hq.2 cptr hc
      have m := SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 (hL harm))
      exact ⟨hFull (SnDecMinX.toFull D2 Pz2 hU2 m), fun _ => SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1,
        hRun D2 Pz2 (LkDec.ofMinX D2 Pz2 hU2 m) harm⟩) hR
  exact syscall.syscall.sendGen.entA hA a hnum D Pz hP hU hs hEnt hKD hInv

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` over the C3 gate on the CNode `Copy` / `Mint` arm, from the start-state facts** (module docstring). -/
theorem syscall.syscall.sendC3.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmC3)
    (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩)
    (fun h => SnDecFull.toC3' h)
    (fun h => h.elim InvLk.ofNtfn InvLk.ofCnCp)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.snRun D2 Pz2 hLk2 h)
    (fun h => syscall.syscall.sendC3.entK' hA a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnC3' hA D2 h _ _ _ _)
    (fun D2 hsa h harm => harm.elim (fun hn => InvDec.ofNtfn hA D2 (KDec.ofSnC3' hA D2 h _ _ _ _) h.lk hsa hn)
      fun hc => InvDec.ofCnCp D2 (KDec.ofSnC3' hA D2 h _ _ _ _) h.lk hsa hc)

variable (st) in
/-- **The G2 arm facts**: `SetTLSBase`, `SetFlags` or the Domain cap (W25's `TlsArm` / `FlagsArm` / `DomainArm`). -/
def G2Arm (s : S) (cptr : U64) : Prop := TlsArm st s cptr ∨ FlagsArm st s cptr ∨ DomainArm st s cptr

/-- **`G2Arm` gives the label gate `SnDecL` over the G2 arms.** -/
theorem SnDecL.ofG2 {s : S} {cptr : U64} (h : G2Arm st s cptr) : SnDecL st SnArmG2 XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  rcases h with ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ |
    ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ | ⟨r1', buf', info', e', hlk, hcap, hi, hb, he⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    exact ⟨Or.inl (Or.inr (Or.inr (Or.inr ⟨t, rfl, Or.inl hl⟩))), trivial⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    exact ⟨Or.inl (Or.inr (Or.inr (Or.inr ⟨t, rfl, Or.inr hl⟩))), trivial⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    exact ⟨Or.inl (Or.inr (Or.inr (Or.inl rfl))), trivial⟩

/-- **`G2Arm` gives the lookups.** -/
theorem InvLk.ofG2 {s : S} {cptr : U64} (h : G2Arm st s cptr) : InvLk st s cptr := by
  rcases h with ⟨r1, t, buf, info, e, h1, h2, h3, h4, h5, -⟩ | ⟨r1, t, buf, info, e, h1, h2, h3, h4, h5, -⟩ |
    ⟨r1, buf, info, e, h1, h2, h3, h4, h5⟩
  · exact ⟨r1, .Thread t, buf, info, e, h1, h2, h3, h4, h5⟩
  · exact ⟨r1, .Thread t, buf, info, e, h1, h2, h3, h4, h5⟩
  · exact ⟨r1, .Domain, buf, info, e, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the G2 arms** (`tlsAct` / `flagsAct` / `domainAct` with their `…NP`; the `Send` shape). -/
theorem InvDec.ofG2 (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecG2 st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : G2Arm st s cptr) (blk : Bool) :
    ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := KDec.ofSnG2 (a := a) hA D hDec false blk false false r1 cap buf info e length er ec ei eb er2
  rcases harm with ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ |
    ⟨r1', t, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ | ⟨r1', buf', info', e', hlk, hcap, hi, hb, he⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.tlsAct hA Dp hs a hl length r1.slot blk false false false buf))
      (syscall.decode_invocation.tlsNP (st := st) (ar := ar) hA s a hl blk false false buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, hnp, fun hc => absurd hc (by simp)⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    rw [ei] at hi; cases ok_inj_ff hi
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.flagsAct hA Dp hs a hl length r1.slot blk false false false buf))
      (syscall.decode_invocation.flagsNP (st := st) (ar := ar) hA s a hl blk false false buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, fun h => hnp _ h rfl, fun hc => absurd hc (by simp)⟩
  · rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap; cases ok_inj_ff hcap
    refine WP.spec_mono (WP.spec_and (WP.spec_and KD
      (syscall.decode_invocation.domainAct hA Dp hs a info.label length r1.slot blk false false false buf))
      (syscall.decode_invocation.domainNP (st := st) (ar := ar) hA s a info.label length r1.slot e blk false false
        buf)) fun r h => ?_
    obtain ⟨r, s1, a1⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
    exact ⟨hk, hsa, fun h => hnp _ h rfl, fun hc => absurd hc (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` over the G2 gate on `SetTLSBase` / `SetFlags` / the Domain cap, from the start-state facts** (module docstring). -/
theorem syscall.syscall.sendG2.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ G2Arm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmG2)
    (Dec := fun s c => SnDecG2 st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ G2Arm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))))
      SnDecL.ofG2) (fun h => SnDecFull.toG2' h) (fun h => h.elim InvLk.ofNtfn InvLk.ofG2)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => h.elim (fun h => TlsArm.snRun hA D2 Pz2 hLk2 h)
        fun h => h.elim (fun h => FlagsArm.snRun hA D2 Pz2 hLk2 h) fun h => DomainArm.snRun hA D2 Pz2 hLk2 h)
    (fun h => syscall.syscall.sendG2.entK hA a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnG2 hA D2 h _ _ _ _)
    (fun D2 hsa h harm => harm.elim (fun hn => InvDec.ofNtfn hA D2 (KDec.ofSnG2 hA D2 h _ _ _ _) h.lk hsa hn)
      fun hg => InvDec.ofG2 hA D2 h hsa hg _)

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` over the C gate on the Notification signal and CNode `Copy` / `Mint` arms, from the start-state facts.** -/
theorem syscall.syscall.sendC.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              NtfnArm st s2 cptr ∨ CnCpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmC)
    (Dec := fun s c => SnDecC' st H Cs OS U Ac s c) (Arm := fun s c => NtfnArm st s c ∨ CnCpArm st s c) hpre
    (fun h => h.elim (fun hn => SnDecL.ofNtfn hn fun nn b rv l => Or.inl (Or.inl (Or.inl ⟨nn, b, true, rv, rfl⟩)))
      fun hc => SnDecL.ofCnCp hc fun p r g b l hl => Or.inr ⟨p, r, g, b, rfl, hl⟩)
    (fun h => SnDecFull.toC' h) (fun h => h.elim InvLk.ofNtfn InvLk.ofCnCp)
    (fun D2 Pz2 hLk2 harm => harm.elim (fun h => NtfnArm.snRun hA D2 Pz2 hLk2 h)
      fun h => CnCpArm.snRun D2 Pz2 hLk2 h)
    (fun h => syscall.syscall.sendC.entK' hA a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnC' hA D2 h _ _ _ _)
    (fun D2 hsa h harm => harm.elim (fun hn => InvDec.ofNtfn hA D2 (KDec.ofSnC' hA D2 h _ _ _ _) h.lk hsa hn)
      fun hc => InvDec.ofCnCp D2 (KDec.ofSnC' hA D2 h _ _ _ _) h.lk hsa hc)

end Fl4ProofsA64.P1.W7.R.ST
