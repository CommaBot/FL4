/-
P1 (aarch64, A64-P1 Wave-18 slot 3): **the CNode `Copy` / `Mint` / `Move` / `Mutate` arm of `decode_invocation`** (prefix `cnmv_`).

* **`syscall.decode_invocation.cnode_armCn4`**: S1aCnV's `cnode_armCn` at the four labels (`IrqN` by S1aCnMvI's `decode_copy.irqN4`); the post is the
  same `ArmCnPost` (it carries `XV`, so `L.ksb` is kept, and the VCPU typing).

Named premises: [S] `hNI` (as S1aCnV). New file only.
-/
import Fl4ProofsA64.P1.S1aCnMvI

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Kt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 8000000 in
/-- **The CNode arm of `decode_invocation` posts `ArmCnPost`**, given `IrqN` of its run (`hirq`, at the state `s`; the five labels). -/
theorem syscall.decode_invocation.cnode_armCnIrq {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (refs : S1aRefs st OS s)
    (a : A) {lbl : U64} (hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64)
    (hirq : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      IrqN st (L.ksb s) s' ⦄) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have F : TabF st H Cs OS s := TabF.of I.del.vr q B.ly.ksw P.core0
  have arm : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
    syscall.decode_invocation.cnode_armQIKAt D P B Y I.del.vr a len blk call don fp buf hl5 hf hcap
  have img : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aSlotImage st OS s s' ⦄ :=
    syscall.decode_invocation.cnodeG (.ofSame refs fun _ _ => Or.inl rfl) a len slot cap blk call don fp buf extra hf
      (cnode.decode.s1aImage P.os P.win B.sys.stz.1.1 refs q P.ty P.ext a cap hc hl5)
  have kt : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aKtUt st OS Kt s → S1aKtUt st OS Kt s' ⦄ := by
    by_cases hK : S1aKtUt st OS Kt s
    · exact WP.spec_mono (syscall.decode_invocation.cnode_s1aKtUt D P B hK a len blk call don fp buf hl5 hf hcap)
        fun _ h _ => h
    · exact WP.spec_mono arm fun _ _ h => absurd h hK
  have cq : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      CnPQ st H Cs Ac OS s s' ⦄ := syscall.decode_invocation.cnodeG (P := CnPQ st H Cs Ac OS s)
    ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, D.bxi.blk⟩ a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_q P.os P.win q P.ty B.sys.stz.1.1 D.bxi.blk D.run P.ext a hl5 cap hc)
  have hpt : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      CapInv st (CapSrc st OS s) OS s' ⦄ :=
    syscall.decode_invocation.cnodeG (CapSrc.refl s) a len slot cap blk call don fp buf extra hf
      (cnode.decode.cnode_ciA (fun ha hf h => CapSrc.al ha hf h) P.os P.win q P.ty B.sys.stz.1.1 (CapSrc.refl s) a hl5
        cap hc P.ext)
  refine WP.spec_mono (WP.spec_and arm (WP.spec_and img (WP.spec_and kt (WP.spec_and cq (WP.spec_and hpt hirq)))))
    ?_
  rintro ⟨_, s', _⟩ ⟨⟨arm1, tab, vs⟩, imgp, ktp, ⟨⟨-, hWr⟩, hAp, hBk⟩, hP, hIr⟩
  have hV := I.del.vc
  have fu' : FrUb st Uq OS s' := arm1.frUb I.fu
  have k3 : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    WritesIn.mem_eq hWr (field_aligned (q.tcbs t ht) (by simp) (by simp))
      (cnW_ne_lnk P.os q ht (K' := 3664#u64) (Or.inl (by simp)))
  have k4 : ∀ t ∈ H.tcbs, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht =>
    WritesIn.mem_eq hWr (field_aligned (q.tcbs t ht) (K := 3672#u64) (by simp) (by simp))
      (cnW_ne_lnk P.os q ht (K' := 3672#u64) (Or.inr (by simp)))
  refine ⟨⟨arm1, tab, vs⟩, imgp, ktp, hBk, ⟨hAp, ⟨arm1.2.2.2.1, hP⟩, tab.toDel⟩, ⟨vs, fun Ub' hf => arm1.frUb hf⟩, ?_, ?_⟩
  · refine VcTy.ofRB I.vty hWr.1 (fun b hb => ?_) k3 k4 fun t ht _ => runBuf_ofFr I.del.heap arm1.1 fu' (hV.bcov t ht)
    obtain ⟨hal, hΩ, -⟩ := I.vty.w hb
    exact WritesIn.mem_eq hWr hal (cnW_ne_vc q hV F hΩ hb)
  · rw [hWr.1]; exact hIr


set_option maxHeartbeats 8000000 in
/-- **The CNode `Copy` / `Mint` / `Move` / `Mutate` arm of `decode_invocation` posts `ArmCnPost`** (module docstring; [S] `hNI`). -/
theorem syscall.decode_invocation.cnode_armCn4 {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (refs : S1aRefs st OS s)
    (hNI : ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄)
    (a : A) {lbl : U64} (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  exact syscall.decode_invocation.cnode_armCnIrq I D P B Y hcap refs a (by tauto) hf len blk call don fp buf
    (syscall.decode_invocation.cnodeG I.irq a len slot cap blk call don fp buf extra hf
      (cnode.decode.copyG (Dq := fun x => x ∈ OS ∧ ¬ IslN (L.ksb s) x) I.irq a hl4 cap
        (fun i d => WP.spec_mono (WP.spec_and (lookup_tgt_in P.ty cap hc i d) (hNI i d))
          fun _ ⟨h1, h2⟩ x e => ⟨h1 x e, h2 x e⟩)
        fun dest ⟨hd, hnd⟩ => cnode.decode_copy.irqN4 P.os P.win q P.ty B.sys.stz.1.1 I.del.irq I.irq P.ext hl4 hd hnd))

end Fl4ProofsA64.P1.W7.R.ST
