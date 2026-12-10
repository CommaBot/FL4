import Fl4ProofsA64.P1.S1aActArm2
import Fl4ProofsA64.P1.S1aActSend
import Fl4ProofsA64.P1.S1aCnNiOfCt3
import Fl4ProofsA64.P1.S1aEntryW25S5R
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **the `Send` / `NBSend` entries keep `SchedAct` on the CNode `Copy` / `Mint` arm**.

* **`syscall.syscall.sendGen.entA`**: `send.entA` over any lookup predicate `Dec` and per-run arm fact `Arm`: the entry's `S1aStepEnt`
  (from a hook `hEnt`), `SchedAct` and `CurRun` at the exit, given the decode hooks `hKD` (`KDec`) and `hInv` (`InvDec`).
* **`InvDec.ofCnCp`**: the decode hook of `S1aActInv` on the CNode `Copy` / `Mint` arm (`cnode4Act`, `cnNP`; the call shape is not used).
* **`syscall.syscall.sendC3.entA`**: `Send` / `NBSend` over the C3 gate with the arm fact `CnCpArm` per run.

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
theorem SnDecL.ofCnCp {s : S} {cptr : U64} (h : CnCpArm st s cptr) : SnDecL st SnArmC3 XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', p, rr, gs, g, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := h
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap
  cases ok_inj_ff hcap
  rw [ei] at hi
  cases ok_inj_ff hi
  exact ⟨Or.inr ⟨p, rr, gs, g, rfl, hl.elim Or.inl fun h => Or.inr (Or.inl h)⟩, trivial⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the CNode `Copy` / `Mint` arm** (`cnode4Act`, `cnNP`; the `Send` shape: `call = false`). -/
theorem InvDec.ofCnCp (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecC3' st H Cs OS U Ac s cptr) (hs : SchedAct st s) (harm : CnCpArm st s cptr) (blk : Bool) :
    ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', p, rr, gs, g, buf', info', e', hlk, hcap, hi, hb, he, hl⟩ := harm
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap
  cases ok_inj_ff hcap
  rw [ei] at hi
  cases ok_inj_ff hi
  have hl4 : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint ∨
      info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate :=
    hl.elim Or.inl fun h => Or.inr (Or.inl h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (KDec.ofSnC3' hA D hDec false blk false false r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.cnode4Act Dp Pp' D.ch.sys ec hs a hl4 rfl length blk false false false buf))
    (syscall.decode_invocation.cnNP (st := st) (ar := ar) s a hl e blk false false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hk, hsa⟩, hnp⟩ := h
  exact ⟨hk, hsa, fun h => hnp _ h rfl, fun hc => absurd hc (by simp)⟩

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
    (fun D2 hsa h harm => InvDec.ofCnCp hA D2 h hsa harm _)

end Fl4ProofsA64.P1.W7.R.ST
