/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB CopyRegisters (register part) at the record: the register transfer**.

* `ArchOnlyA`, `mapMx_archA`, `copyBlock_archA`: the spec's copy transfer (frame registers, `FaultIP -> NextIP`, GP registers)
  changes the destination TCB's architecture part only (the pinned state `updKSc σ dest {y with tcbArch := g}`).
* **`JStage3A.copyRegs_stepA`**: the concrete transfer (optional frame loop + `NextIP` copy, optional GP loop) on a destination
  other than the current thread keeps the record (`of_plainTcbA` + `tcbCopyRegisters_viewsTransferA`); writes are `PlainRegW`.

Named premises: [S] none beyond the arm's; [J] `hVcpu` (the concrete bound-VCPU link). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegWriteA
import Fl4ProofsA64.P3.TcbCopyViewA
import Fl4ProofsA64.P3.TcbInvokeCopySpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64
open Fl4Spec (NonDet)

noncomputable section

/-- The spec state `σ` differs from `σ0` only in the architecture part (VCPU link kept) of the TCB `x` at `d`. -/
def ArchOnlyA (σ0 : State Unit) (d : ObjRef) (x : Tcb) (σ : State Unit) : Prop :=
  ∃ g : ArchTcb, g.tcbVcpu = x.tcbArch.tcbVcpu ∧ σ = updKSc σ0 d (.tcb { x with tcbArch := g })

theorem updK_updKSc_idemA (σ0 : State Unit) (d : ObjRef) (o1 o2 : KernelObject) :
    Notif.updK (updKSc σ0 d o1) d o2 = updKSc σ0 d o2 := by
  unfold Notif.updK updKSc
  simp only [Function.update_idem]

theorem ArchOnlyA.refl {σ0 : State Unit} {d : ObjRef} {x : Tcb} (hk : σ0.kheap d = some (.tcb x)) :
    ArchOnlyA σ0 d x σ0 := by
  refine ⟨x.tcbArch, rfl, ?_⟩
  unfold updKSc
  have e : Function.update σ0.kheap d (some (.tcb { x with tcbArch := x.tcbArch })) = σ0.kheap := by
    rw [show some (KernelObject.tcb { x with tcbArch := x.tcbArch }) = σ0.kheap d from by rw [hk]]
    exact Function.update_eq_self _ _
  rw [e]

theorem ArchOnlyA.kheap_dest {σ0 : State Unit} {d : ObjRef} {x : Tcb} {σ : State Unit} (h : ArchOnlyA σ0 d x σ) :
    ∃ g, g.tcbVcpu = x.tcbArch.tcbVcpu ∧ σ.kheap d = some (.tcb { x with tcbArch := g }) := by
  obtain ⟨g, hv, rfl⟩ := h
  exact ⟨g, hv, by simp [updKSc]⟩

theorem ArchOnlyA.kheap_other {σ0 : State Unit} {d s : ObjRef} {x : Tcb} {σ : State Unit} (h : ArchOnlyA σ0 d x σ)
    (hne : s ≠ d) : σ.kheap s = σ0.kheap s := by
  obtain ⟨g, -, rfl⟩ := h
  simp [updKSc, Function.update_of_ne hne]

/-- One register copy changes the destination's architecture part only. -/
theorem copyRegister_archA {σ0 : State Unit} {d s : ObjRef} {x xs : Tcb} (hs : σ0.kheap s = some (.tcb xs))
    {g : Bool} {r : Register} {σ σ1 : State Unit} (h : ArchOnlyA σ0 d x σ)
    (h1 : ((), σ1) ∈ (tcbCopyRegisterA d s g r σ).1) : ArchOnlyA σ0 d x σ1 := by
  obtain ⟨g', hv', hkd⟩ := h.kheap_dest
  obtain ⟨xs', hks⟩ : ∃ xs', σ.kheap s = some (.tcb xs') := by
    by_cases e : s = d
    · subst e; exact ⟨_, hkd⟩
    · exact ⟨xs, by rw [h.kheap_other e]; exact hs⟩
  unfold tcbCopyRegisterA at h1
  rw [Notif.nd_bind_one (asUser_getRegister_eqA hks r), Notif.asUser_setRegister_eq r _ hkd] at h1
  have e1 : σ1 = _ := (Prod.mk.inj (Set.mem_singleton_iff.1 h1)).2
  obtain ⟨g0, hv0, hσ⟩ := h
  refine ⟨(Notif.setReg { x with tcbArch := g' } r
    (fl4SanitiseRegister g r (xs'.tcbArch.tcbContext.userRegs r))).tcbArch, hv', ?_⟩
  rw [e1, hσ, updK_updKSc_idemA]
  rfl

/-- The spec's `mapMx` of register copies keeps the shape. -/
theorem mapMx_archA {σ0 : State Unit} {d s : ObjRef} {x xs : Tcb} (hs : σ0.kheap s = some (.tcb xs)) {g : Bool}
    (rs : List Register) :
    ∀ {σ σ1 : State Unit}, ArchOnlyA σ0 d x σ →
      ((), σ1) ∈ (NonDet.mapMx (tcbCopyRegisterA d s g) rs σ).1 → ArchOnlyA σ0 d x σ1 := by
  induction rs with
  | nil =>
    intro σ σ1 h h1
    have e : NonDet.mapMx (tcbCopyRegisterA d s g) [] σ = ({((), σ)}, False) := rfl
    rw [e] at h1
    have := (Prod.mk.inj (Set.mem_singleton_iff.1 h1)).2
    rw [this]; exact h
  | cons r rs ih =>
    intro σ σ1 h h1
    obtain ⟨⟨u, σm⟩, hm, hrest⟩ := h1
    exact ih (copyRegister_archA hs h hm) hrest

/-- The spec's copy transfer (frame, `NextIP`, GP) keeps the shape. -/
theorem copyBlock_archA {σ0 : State Unit} {d s : ObjRef} {x xs : Tcb} (hk : σ0.kheap d = some (.tcb x))
    (hs : σ0.kheap s = some (.tcb xs)) (g : Bool) (frame gp : Bool) {σ1 : State Unit}
    (h1 : ((), σ1) ∈ ((do
        NonDet.when frame (do
          NonDet.mapMx (tcbCopyRegisterA d s g) frameRegisters
          let pc ← asUser d getRestartPC
          asUser d (setNextPC pc))
        NonDet.when gp (NonDet.mapMx (tcbCopyRegisterA d s g) gpRegisters)) σ0).1) :
    ArchOnlyA σ0 d x σ1 := by
  obtain ⟨⟨u, σF⟩, hF, hG⟩ := h1
  have hFr : ArchOnlyA σ0 d x σF := by
    unfold NonDet.when at hF
    by_cases hf : frame = true
    · rw [if_pos hf] at hF
      obtain ⟨⟨u2, σM⟩, hM, hN⟩ := hF
      have hM' := mapMx_archA hs frameRegisters (ArchOnlyA.refl hk) hM
      obtain ⟨g', hv', hkd⟩ := hM'.kheap_dest
      have e : (do
          let word ← asUser d getRestartPC
          asUser d (setNextPC word)) σM =
          ({((), Notif.updK σM d (.tcb (Notif.setReg { x with tcbArch := g' } .nextIP
            ({ x with tcbArch := g' }.tcbArch.tcbContext.userRegs .faultIP))))}, False) := by
        change ((asUser d (getRegister .faultIP)) >>= fun word => asUser d (setRegister .nextIP word)) σM = _
        rw [Notif.nd_bind_one (asUser_getRegister_eqA hkd .faultIP)]
        exact Notif.asUser_setRegister_eq .nextIP _ hkd
      have hN' : ((), σF) ∈ ((do
          let word ← asUser d getRestartPC
          asUser d (setNextPC word)) σM).1 := hN
      rw [e] at hN'
      have e1 := (Prod.mk.inj (Set.mem_singleton_iff.1 hN')).2
      obtain ⟨g0, hv0, hσM⟩ := hM'
      refine ⟨(Notif.setReg { x with tcbArch := g' } .nextIP
        ({ x with tcbArch := g' }.tcbArch.tcbContext.userRegs .faultIP)).tcbArch, hv', ?_⟩
      rw [e1, hσM, updK_updKSc_idemA]
      rfl
    · rw [if_neg hf] at hF
      have := (Prod.mk.inj (Set.mem_singleton_iff.1 hF)).2
      rw [this]; exact ArchOnlyA.refl hk
  have hG' : ((), σ1) ∈ (NonDet.when gp (NonDet.mapMx (tcbCopyRegisterA d s g) gpRegisters) σF).1 := hG
  unfold NonDet.when at hG'
  by_cases hg : gp = true
  · rw [if_pos hg] at hG'
    exact mapMx_archA hs gpRegisters hFr hG'
  · rw [if_neg hg] at hG'
    have := (Prod.mk.inj (Set.mem_singleton_iff.1 hG')).2
    rw [this]; exact hFr


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The CopyRegisters register transfer at the record** (module docstring). -/
theorem JStage3A.copyRegs_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {dest src p : U64} (frame gp : Bool) (ht : dest ∈ Z.T) (hs : src ∈ Z.T) (hne : dest ≠ L.curW s)
    {y xs : Tcb} (hy : σ.kheap (specPtr dest) = some (.tcb y)) (hsrc : σ.kheap (specPtr src) = some (.tcb xs))
    (hVcpu : vcpu.bound st s dest = ok p) :
    (do
      let sFrame ← if frame then do
        let s' ← tcb.copy_registers_loop0 st s dest src 0#u64
        let pc := L.mem s' (Endp.regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (Endp.regA dest layout.reg.NEXT_IP) pc)
        else ok s
      if gp then tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame) ⦃ s' => ∃ σ',
      ((), σ') ∈ ((do
        NonDet.when frame (do
          NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters
          let pc ← asUser (specPtr dest) getRestartPC
          asUser (specPtr dest) (setNextPC pc))
        NonDet.when gp
          (NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) gpRegisters)) σ).1 ∧
      ArchOnlyA σ (specPtr dest) y σ' ∧ WritesIn st s s' (PlainRegW Z.T) ∧ L.curW s' = L.curW s ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ' m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a σ' m) ⦄ := by
  have hP := J.iplaced
  have hT : TcbPlaced Z.T := hP.e.tcb
  have hta : TcbAddr dest := hP.e.tcb dest ht
  have V0 : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ :=
    ⟨⟨Z.Q, Z.R, J.sr⟩, J.ntfn, J.ep, J.reply, J.mcp, J.yieldRel⟩
  have hViews := tcbCopyRegisters_viewsTransferA hP J.ipcPlace V0 ht hs hVcpu frame gp
  have hPlain : (do
      let sFrame ← if frame then do
        let s' ← tcb.copy_registers_loop0 st s dest src 0#u64
        let pc := L.mem s' (Endp.regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (Endp.regA dest layout.reg.NEXT_IP) pc)
        else ok s
      if gp then tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame) ⦃ sG =>
        WritesIn st s sG (PlainRegW Z.T) ⦄ := by
    refine WP.spec_bind (Pₘ := fun sF => WritesIn st s sF (PlainRegW Z.T)) ?_ fun sF wF => ?_
    · by_cases hf : frame = true
      · rw [if_pos hf]
        refine WP.spec_bind (tcb.copy_registers_loop0.plainA hT ht (WritesIn.refl _ _)) fun s1 w1 => ?_
        have hlt : (regIdxA .nextIP).val < 37 := regIdxA_lt _
        have al : Aligned (Endp.regA dest layout.reg.NEXT_IP) := by
          have eN : layout.reg.NEXT_IP = regIdxA .nextIP := by
            unfold layout.reg.NEXT_IP layout.reg.ELR_EL1
            rfl
          rw [eN]; exact (Endp.regA_tf hta hlt).1
        have vb : (Endp.regA dest layout.reg.NEXT_IP).val = dest.val + 256 + 8 * (regIdxA .nextIP).val := by
          have eN : layout.reg.NEXT_IP = regIdxA .nextIP := by
            unfold layout.reg.NEXT_IP layout.reg.ELR_EL1
            rfl
          rw [eN]; exact Endp.regA_val hta hlt
        refine (WP.spec_ok _).2 ?_
        refine (w1.trans (writesIn_wr al)).mono fun b hb => hb.elim id fun hb => ?_
        exact ⟨dest, ht, by rw [hb, vb]; omega, by rw [hb, vb]; omega⟩
      · rw [if_neg hf]
        exact (WP.spec_ok _).2 (WritesIn.refl _ _)
    · by_cases hg : gp = true
      · rw [if_pos hg]
        exact tcb.copy_registers_loop1.plainA hT ht wF
      · rw [if_neg hg]
        exact (WP.spec_ok _).2 wF
  refine WP.spec_mono (WP.spec_and hViews hPlain) ?_
  rintro s' ⟨⟨σ', hmem, V'⟩, w⟩
  obtain ⟨g, hv, hσ'⟩ := copyBlock_archA hy hsrc (p != 0#u64) frame gp hmem
  subst hσ'
  have w' : WritesIn st s s' (XferFoot H.tcbs ∅) := by
    rw [J.tcbs]; exact WritesIn.plain_xferA hT w
  have hblk := blk_rf (BXI.blk J.sys.ent.bxi) w'
  refine ⟨_, hmem, ⟨g, hv, rfl⟩, w, hblk.2.2.1, hblk.1, fun sysl symL userOK j7 => ?_⟩
  exact J.of_plainTcbA ht hy g hv w hblk.1 sysl symL userOK j7 V'.ep V'.ntfn

end

end

end Fl4ProofsA64.P3
