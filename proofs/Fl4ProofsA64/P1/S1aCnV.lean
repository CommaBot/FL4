/-
P1 (aarch64, A64-P1 Wave-17 slot 2): **the CNode `Copy` / `Mint` arm of `decode_invocation` with the VCPU typing and `IrqN`** (prefix `cnv_`).

* **`syscall.decode_invocation.cnode_armCn`**: MdbCnArmQ's `cnode_armQIKAt` (`ArmQIAt ∧ TabKeep ∧ ArmVsK`) with the slot image
  (`cnode.decode.s1aImage`), the `S1aKtUt` carry (`cnode_s1aKtUt`), `BlkOK … Ac` and `ApMap` (`cnode_q`'s `CnPQ`), the cap-source carry,
  `XC` / `XV` (`FrUb` by `ArmQIAt.frUb`), **`VcTy` at the end** (the footprint keeps the VCPU words; the run frame's `RunBuf` is re-derived
  from `SysL` / `FrUb`, `runBuf_ofFr`, since a copy may write any buffer slot) and **`IrqN`** (`cnode.decode_copy.irqN`: a copy writes only the
  `Null` destination, never an IRQ-node slot, and the source keeps its cap or becomes a full `Untyped`).
* `VcTy.ofRB`, `cnW_ne_vc` / `cnW_ne_lnk` (the decode's footprint misses the VCPU words and the threads' VCPU links).

Named premises: [S] `hNI` (the target lookup of the invoked CNode cap returns no IRQ-node slot; the IRQ node is no user-reachable
CNode object); [P] none. New file only.
-/
import Fl4ProofsA64.P1.S1aCSendEV
import Fl4ProofsA64.P1.S1aR2CnodeImage
import Fl4ProofsA64.P1.S1aKtUt
import Fl4ProofsA64.P1.MdbCnArmQ
import Fl4ProofsA64.P1.S1aStepFix
import Fl4ProofsA64.P1.MdbFpuL

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Kt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-! ## `VcTy` after a footprint that misses the VCPU words -/

/-- **`VcTy` along a step keeping the VCPU words and the links, the run frame re-derived** (`VcTy.of_capw` with `buf` given). -/
theorem VcTy.ofRB {s s' : S} (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (k1 : L.ksb s' = L.ksb s) (k2 : ∀ b, VcW Vc b → L.mem s' b = L.mem s b)
    (k3 : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (k4 : ∀ t ∈ H.tcbs, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t))
    (hb : ∀ t ∈ H.tcbs, L.mem s' (runVcpuA t) ≠ 0#u64 → RunBuf st Ub s' t) :
    VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s' := by
  refine ⟨fun v hv => ?_, fun t ht => ?_, fun t ht => ?_, fun b hb' => (h.usr b hb').ksb k1,
    fun t ht hne => hb t ht hne, fun b hb' o ho => by rw [k1]; exact h.ks b hb' o ho⟩
  · have o := h.obj v hv
    unfold VcObj at o ⊢
    rw [k2 _ (vcw_of (o := vcpu.TCB) hv (by simp [vcpu.TCB]) (by simp [vcpu.TCB])),
      k2 _ (vcw_of (o := vcpu.RUN_CALLER) hv (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]))]
    exact o
  · rw [k3 t ht]; exact h.bnd t ht
  · rw [k4 t ht]; exact h.run t ht

/-- **The run frame of a buffer slot from `SysL` and `FrUb`** (`runBuf_of`'s body at an arbitrary state). -/
theorem runBuf_ofFr {s : S} {y : U64} (hH : HeapOK H) (B : SysL st H Cs OS ia ie s) (hf : FrUb st Ub OS s)
    (hx : sbWordA y ∈ OS) : RunBuf st Ub s y := by
  intro ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  subst hdev
  rw [capA_eq] at hcap
  have hcap0 := okinj hcap
  have hp : FrAt H ptr bits := B.sys.fr _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits
  intro i hi
  obtain ⟨hal', hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  exact hf _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits _ hal' hin.1 hin.2

/-- **A VCPU word is outside the CNode decode's footprint.** -/
theorem cnW_ne_vc {Scs : Set U64} {Z : U64 → Nat} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) (hV : VcOK H.tcbs Scs Z OS Vc Ub) (F : TabF st H Cs OS s)
    {b : U64} (hvw : b ∈ H.omega) (hb : VcW Vc b) : ¬ CnW st ∅ {b | InOS OS b} ∅ s b := by
  have ho := q.omega _ hvw
  rintro ((⟨t, ht, -⟩ | ⟨hin, -⟩) | e | e)
  · exact absurd ht (Set.notMem_empty _)
  · exact hV.os b hb hin
  · exact out_ne_field (y := L.curW s) (K := 3328#u64) ho q.curT (q.tcbs _ q.curT) (by simp) (by rw [e, stA_eq])
  · refine out_ne_node ho F.cur F.ncur ?_ (by rw [e])
    simp

/-- **A thread's VCPU-link word is outside the CNode decode's footprint.** -/
theorem cnW_ne_lnk {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {Sg : Set U64}
    (hO : OSOK H.tcbs H.omega Sg OS)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) {t K' : U64} (ht : t ∈ H.tcbs)
    (hK : K'.val = 3664 ∨ K'.val = 3672) : ¬ CnW st ∅ {b | InOS OS b} ∅ s (wa t K') := by
  have hta := q.tcbs t ht
  have hK1 : K'.val < 4096 := by omega
  have hal : Aligned (wa t K') := field_aligned hta hK1 (by omega)
  rintro ((⟨t', ht', -⟩ | ⟨hin, -⟩) | e | e)
  · exact absurd ht' (Set.notMem_empty _)
  · exact capw_ne_hi q (os_capw hO hal (Or.inr ⟨hin, Set.notMem_empty _⟩)) ht (K := K') (by omega) hK1 rfl
  · exact field_ne hta (q.tcbs (L.curW s) q.curT) hK1 (K2 := 3328#u64) (by simp)
      (fun _ => by rcases hK with h | h <;> simp [h]) (by rw [e, stA_eq])
  · exact node_ne_field (q.nodes _ q.cur) (o := layout.node.SCHED_ACTION) (by simp) ht hta hK1 e.symm

/-! ## `IrqN` through a CNode copy -/

/-- Copy / Mint are not Move / Mutate. -/
theorem lbl_mv_ne {lbl : U64} (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hm : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate) : False := by
  rcases hl with rfl | rfl <;> rcases hm with h | h <;> revert h <;>
    first | decide | (simp only [fl4_abi.label.CNodeCopy, fl4_abi.label.CNodeMint, fl4_abi.label.CNodeMove,
      fl4_abi.label.CNodeMutate]; decide) | simp [fl4_abi.label.CNodeCopy, fl4_abi.label.CNodeMint,
      fl4_abi.label.CNodeMove, fl4_abi.label.CNodeMutate]

/-- **A copy's `insert_with_cap` step keeps `IrqN`** (the destination was `Null` and is no IRQ-node slot; the source keeps its cap
or is made a full `Untyped`). -/
theorem cpInsI {D : Set U64} {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (hm : MdbST st OS s) (hIO : IrqOK OS D (L.ksb s)) (hN : IrqN st (L.ksb s) s) {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (hd : dest ∈ OS)
    (hnd : ¬ IslN (L.ksb s) dest) :
    CpIns st OS s lbl len buf dest (IrqN st (L.ksb s)) := by
  intro s2 v nc k2 _ hv hs0 hd0 he hn0
  have hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hw2 := cnode.copied_cap.wf (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblF hl4 hwf he) hwf
  rw [he, WP.spec_ok] at hw2
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨-, nn⟩ := (hm.mdbS.keep k2).lnk hO hv
  refine WP.spec_mono (WP.spec_and
    (cdt.insert_with_cap.lrF hO (LR.self s2) hv hd hsd (hO.canon hW hd) (k2.capA hv) hs0 (hw2 nc false rfl).2 nn)
    (cdt.insert_with_cap.srcF hO hv hd hsd (k2.capA hv) (hw2 nc false rfl).2 nn)) ?_
  rintro s' ⟨⟨-, -, -, -, -, ek, -⟩, full⟩ i hi c hc
  have hy := hIO.1 i hi
  have hyd : irqSlotA (L.ksb s) i ≠ dest := fun e => hnd ⟨i, hi, e.symm⟩
  rw [capA_eq] at hc
  have hc' := okinj hc
  have h0 : IrqNt (capA st s (irqSlotA (L.ksb s) i)) := hN i hi _ (capA_eq s _)
  by_cases hys : irqSlotA (L.ksb s) i = v
  · rw [hys] at h0 hc'
    rcases full with e | ⟨p, b, i0, e0, i1, h1, -, -⟩
    · rw [e] at hc'; rw [← hc']; exact h0
    · rw [h1] at h0; rcases h0 with ⟨n, b0, b1, b2, h⟩ | h <;> cases h
  · rw [← hc', ek _ hy hys hyd, k2.capA hy]; exact h0

/-- **A copy's decode keeps `IrqN`.** -/
theorem cnode.decode_copy.irqN {D : Set U64} {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s)
    (hm : MdbST st OS s) (hIO : IrqOK OS D (L.ksb s)) (hN : IrqN st (L.ksb s) s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {lbl len buf dest : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (hd : dest ∈ OS) (hnd : ¬ IslN (L.ksb s) dest) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => IrqN st (L.ksb s) r.2 ⦄ := by
  have hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  refine cnode.decode_copy.genR hO q hN
    (fun sl hsl hs0 i d => lookup_src_in hT _ (RootOK.of_slot hT (hx sl hsl hs0) (capA_eq s sl)) i d) ?_
    ((cpInsI hO hW hm hIO hN hl hd hnd).toR _)
  intro s2 v nc er k2 _ hv hs0 hd0 he hn0
  exfalso
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hm2 := cnode.copied_cap.lblT hl4 hwf he
  exact lbl_mv_ne hl hm2

/-! ## The arm -/

variable (st) in
/-- **The CNode `Copy` / `Mint` arm's post**: `ArmQIAt ∧ TabKeep ∧ ArmVsK`, the slot image, the `S1aKtUt` carry, `BlkOK`, `XC` / `XV`,
the VCPU typing and `IrqN` at the end (module docstring). -/
def ArmCnPost (H : Heap) (Cs OS Vc Uq Kt : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeep st s q ∧ ArmVsK st H OS Vc s q) ∧ S1aSlotImage st OS s q ∧
    (S1aKtUt st OS Kt s → S1aKtUt st OS Kt q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ XC st OS Vc s q ∧ XV st H OS Vc s q ∧
    VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq q ∧ IrqN st (L.ksb q) q

set_option maxHeartbeats 8000000 in
/-- **The CNode `Copy` / `Mint` arm of `decode_invocation` posts `ArmCnPost`** (module docstring; [S] `hNI`). -/
theorem syscall.decode_invocation.cnode_armCn {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (refs : S1aRefs st OS s)
    (hNI : ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmCnPost st H Cs OS Vc Uq Kt ia ie Ac s s' ⦄ := by
  have hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  have hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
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
  have hirq : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      IrqN st (L.ksb s) s' ⦄ :=
    syscall.decode_invocation.cnodeG I.irq a len slot cap blk call don fp buf extra hf
      (cnode.decode.copyG (Dq := fun x => x ∈ OS ∧ ¬ IslN (L.ksb s) x) I.irq a hl4 cap
        (fun i d => WP.spec_mono (WP.spec_and (lookup_tgt_in P.ty cap hc i d) (hNI i d))
          fun _ ⟨h1, h2⟩ x e => ⟨h1 x e, h2 x e⟩)
        fun dest ⟨hd, hnd⟩ => cnode.decode_copy.irqN P.os P.win q P.ty B.sys.stz.1.1 I.del.irq I.irq P.ext hl hd hnd)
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

end Fl4ProofsA64.P1.W7.R.ST
