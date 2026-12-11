/-
P4 (DESIGN.md §9), S3a, AArch64: **the IPC buffer a transfer writes** (l4v `lookup_ipc_buffer_has_auth`,
`auth_ipc_buffers`) and the fault reply's register writes.

* `lookupIpcBuffer_recv`: what a receive-side `lookupIpcBuffer` returns, for any thread: the buffer does not wrap, it is
  contained in the thread's `authIpcBuffers` (so it is `XferA`'s `B` and `IntegrityMem.ipcBuf`'s range), and the thread's
  label has `write` over it.
* `fl4HandleFaultReply_xfer`: only the faulted thread's registers change.

Hypotheses of `lookupIpcBuffer_recv`, about the entry state: the thread's IPC buffer address is `2^msgAlignBits`-aligned
(S3a **G14**: to become a derived invariant field), and the frame cap in its buffer slot does not wrap the address space
(`FrameNoWrapA` of the S2f line). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.AcIpcMsg

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem tcbCnodeMap_ipcframe (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 2) = some x.tcbIpcframe := by
  have h0 : ¬ tcbCnodeIndex 2 = tcbCnodeIndex 0 := by decide
  have h1 : ¬ tcbCnodeIndex 2 = tcbCnodeIndex 1 := by decide
  have h2 : ¬ tcbCnodeIndex 2 = tcbCnodeIndex 5 := by decide
  have h3 : ¬ tcbCnodeIndex 2 = tcbCnodeIndex 4 := by decide
  have h4 : ¬ tcbCnodeIndex 2 = tcbCnodeIndex 3 := by decide
  simp [tcbCnodeMap, Function.update_apply, h0, h1, h2, h3, h4]

/-- An aligned buffer address masked into a frame leaves room for the whole buffer. -/
theorem ipcOffset_bound (x : Word) (sz : VMPageSize) (hal : x.toNat % 2 ^ msgAlignBits = 0) :
    (x &&& mask (pageBitsForSize sz)).toNat + 2 ^ msgAlignBits ≤ 2 ^ pageBitsForSize sz := by
  rw [msgAlignBits_eq] at hal ⊢
  have key : ∀ k, 10 ≤ k → (mask k : Word).toNat = 2 ^ k - 1 → (x &&& mask k).toNat + 2 ^ 10 ≤ 2 ^ k := by
    intro k hk hm
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hd : 2 ^ 10 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    have h0 : (x.toNat % 2 ^ k) % 2 ^ 10 = 0 := by rw [Nat.mod_mod_of_dvd _ hd]; exact hal
    have hlt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨b, hb⟩ := hd
    rw [ha, hb] at hlt ⊢
    have : a < b := Nat.lt_of_mul_lt_mul_left hlt
    have : 2 ^ 10 * (a + 1) ≤ 2 ^ 10 * b := Nat.mul_le_mul_left _ this
    omega
  cases sz
  · have e : pageBitsForSize .x64SmallPage = 12 := rfl
    rw [e]; exact key 12 (by omega) (by decide)
  · have e : pageBitsForSize .x64LargePage = 21 := rfl
    rw [e]; exact key 21 (by omega) (by decide)
  · have e : pageBitsForSize .x64HugePage = 30 := rfl
    rw [e]; exact key 30 (by omega) (by decide)

theorem lookupIpcBuffer_ro (b : Bool) (t : ObjRef) : IsRO (lookupIpcBuffer b t : SMonad Z (Option ObjRef)) := by
  unfold lookupIpcBuffer
  refine roBind _ _ (h1 := inferInstance) (h2 := fun p => ?_)
  refine roBind _ _ (h1 := roPure _) (h2 := fun sl => ?_)
  refine roBind _ _ (h1 := roGetCap _) (h2 := fun c => ?_)
  split
  · split
    · exact roPure _
    · exact roPure _
  · exact roPure _

theorem lookupIpcBuffer_recv' {σ : State Z} {t : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((lookupIpcBuffer true t : SMonad Z (Option ObjRef)) σ).1) {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) (hal : tcb.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md mt, tcb.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    x.2 = σ ∧ ∀ b, x.1 = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ptrRange b msgAlignBits ⊆ authIpcBuffers σ t ∧
      (PasRefined aag σ → ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .write, aag.objAbs a) ∈ aag.policy) := by
  refine ⟨(lookupIpcBuffer_ro (Z := Z) true t).ro σ x h, fun b hb => ?_⟩
  unfold lookupIpcBuffer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbIpcBuffer t)).ro σ y1 hy1
  have v1 : y1.1 = tcb.tcbIpcBuffer := by
    unfold threadGet at hy1
    obtain ⟨z, hz, h2⟩ := bind_mem hy1
    unfold NonDet.getsThe at hz
    have hg : getTcb t σ = some tcb := getTcb_eq.mpr hk
    simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hz
    have e := pure_mem h2
    rw [e, hz]
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hc, -⟩ := getCap_memC hy3
  have hcap : capsOfState σ (t, tcbCnodeIndex 2) = some tcb.tcbIpcframe := by
    simp only [capsOfState, hk, capOf]
    exact tcbCnodeMap_ipcframe tcb
  have hc' : capsOfState σ (t, tcbCnodeIndex 2) = some y3.1 := by
    have : capsOfState y1.2 (t, tcbCnodeIndex 2) = some y3.1 := hc
    rwa [e1] at this
  have ec : y3.1 = tcb.tcbIpcframe := by
    rw [hcap] at hc'
    exact (Option.some.inj hc').symm
  have none_case : ∀ {τ : State Z}, x ∈ ((pure none : SMonad Z (Option ObjRef)) τ).1 → False := by
    intro τ hn
    rw [pure_mem hn] at hb
    cases hb
  rw [ec] at h3
  have frame : ∃ p R mt vms md, tcb.tcbIpcframe = .archObjectCap (.pageCap false p R mt vms md) ∧
      (vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬(true : Bool) = true) ∧
      x ∈ ((pure (some (p + (y1.1 &&& mask (pageBitsForSize vms)))) : SMonad Z (Option ObjRef)) y3.2).1 := by
    cases hfr : tcb.tcbIpcframe with
    | archObjectCap ac =>
      rw [hfr] at h3
      cases ac with
      | pageCap dev p R mt vms md =>
        cases dev with
        | true =>
          by_cases hR : vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬(true : Bool) = true
          · have hRO : vmReadOnly ⊆ R := by
              rcases hR with h | ⟨h, _⟩
              · exact fun a ha => h (by simp [vmReadWrite, vmReadOnly] at ha ⊢; simp [ha])
              · exact h
            exact absurd ((hnw p R vms true md mt hfr).1 hRO) (by decide)
          · dsimp only at h3
            rw [if_neg hR] at h3
            exact (none_case h3).elim
        | false =>
          dsimp only at h3
          by_cases hR : vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬(true : Bool) = true
          · rw [if_pos hR] at h3
            exact ⟨p, R, mt, vms, md, rfl, hR, h3⟩
          · rw [if_neg hR] at h3
            exact (none_case h3).elim
      | _ => exact (none_case h3).elim
    | _ =>
      rw [hfr] at h3
      exact (none_case h3).elim
  obtain ⟨p, R, mt, vms, md, hfr, hR, h3⟩ := frame
  have ex := pure_mem h3
  have eb : b = p + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize vms)) := by
    rw [ex] at hb
    have := (Option.some.inj hb).symm
    rw [this, v1]
  have hw : Rights.allowWrite ∈ R := by
    rcases hR with h | ⟨_, h⟩
    · exact h (by simp [vmReadWrite])
    · exact absurd rfl h
  have hno := (hnw p R vms false md mt hfr).2
  have hoff := ipcOffset_bound tcb.tcbIpcBuffer vms hal
  have hpos : 0 < 2 ^ msgAlignBits := Nat.two_pow_pos _
  have hbn : b.toNat = p.toNat + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize vms)).toNat := by
    rw [eb, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, ?_, fun hp a ha => ?_⟩
  · have htcb : tcbOf σ t = some tcb := by unfold tcbOf; rw [hk]
    unfold authIpcBuffers
    simp only [htcb, hfr, if_pos hw]
    rw [eb]
  · have hin : a ∈ ptrRange p (pageBitsForSize vms) := by
      obtain ⟨a1, a2⟩ := ha
      exact ⟨by omega, by omega⟩
    rw [hfr] at hcap
    exact hp.objs t .write a (.caps (t, tcbCnodeIndex 2) _ a .write hcap
      (by simpa [objRefsAc, archObjRefsAc] using hin)
      (by simp [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth, hw]))

theorem lookupIpcBuffer_recv {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((lookupIpcBuffer true t : SMonad Z (Option ObjRef)) σ).1) {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) (hal : tcb.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md mt, tcb.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    x.2 = σ ∧ ∀ b, x.1 = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ptrRange b msgAlignBits ⊆ authIpcBuffers σ t ∧
      ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .write, aag.objAbs a) ∈ aag.policy :=
  let r := lookupIpcBuffer_recv' (aag := aag) h hk hal hnw
  ⟨r.1, fun b hb => ⟨(r.2 b hb).1, (r.2 b hb).2.1, (r.2 b hb).2.2 hp⟩⟩

/-! ### The fault reply -/

/-- A user-context computation that changes registers only. -/
def UserRegsOnly {α : Type} (f : UserMonad α) : Prop := ∀ uc, ∀ y ∈ (f uc).1, y.2.userFpuState = uc.userFpuState

theorem UserRegsOnly.zipSet {α : Type} (g : Register → α → Word) :
    ∀ (rs : List Register) (vs : List α), UserRegsOnly (NonDet.zipWithMx (fun r v => setRegister r (g r v)) rs vs)
  | [], _, uc, y, hy => by
    have : y = ((), uc) := by unfold NonDet.zipWithMx at hy; exact hy
    rw [this]
  | _ :: _, [], uc, y, hy => by
    have : y = ((), uc) := by unfold NonDet.zipWithMx at hy; exact hy
    rw [this]
  | r :: rs, v :: vs, uc, y, hy => by
    unfold NonDet.zipWithMx at hy
    obtain ⟨z, hz, h1⟩ := hy
    simp only [setRegister, NonDet.modify, Set.mem_singleton_iff] at hz
    have e := UserRegsOnly.zipSet g rs vs z.2 y h1
    rw [e, hz]

theorem asUser_regs_xfer (t : ObjRef) (B : Set ObjRef) {α : Type} {f : UserMonad α} (hf : UserRegsOnly f)
    {σ : State Z} {x : α × State Z} (h : x ∈ ((asUser t f : SMonad Z α) σ).1) : XferA t B σ x.2 := by
  obtain ⟨tcb, uc', hk, hm, hh, he⟩ := asUser_memX h
  have e : uc'.userFpuState = (archTcbContextGet tcb.tcbArch).userFpuState := hf _ _ hm
  have ea : archTcbContextSet uc' tcb.tcbArch = setRegs tcb.tcbArch uc'.userRegs := by
    obtain ⟨fpu, regs⟩ := uc'
    simp only at e
    subst e
    rfl
  rw [he]
  exact
    { heap := Or.inr ⟨tcb, uc'.userRegs, hk, by
        show x.2.kheap = _
        rw [hh, ea]⟩
      cdt := rfl, orig := rfl, irqNode := rfl, irqState := rfl, rq := rfl, relq := rfl, arch := rfl
      mach := MemOnly.refl _, mem := fun _ _ => rfl }

theorem fl4HandleFaultReply_xfer (B : Set ObjRef) {σ : State Z} {f : Fault} {t : ObjRef} {label : Data}
    {msg : List Data} {x : Bool × State Z}
    (h : x ∈ ((handleFaultReply f t label msg : SMonad Z Bool) σ).1) : XferA t B σ x.2 := by
  have info : IsRO (archGetSanitiseRegisterInfo t : SMonad Z Bool) := by
    unfold archGetSanitiseRegisterInfo
    exact roPure _
  have common : ∀ (rs : List Register),
      x ∈ ((do
        let g ← archGetSanitiseRegisterInfo t
        asUser t <| NonDet.zipWithMx (fun r v => setRegister r <| sanitiseRegister g r v) rs msg
        return decide (label = 0) : SMonad Z Bool) σ).1 → XferA t B σ x.2 := by
    intro rs hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 := info.ro σ y1 hy1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have X := asUser_regs_xfer t B (UserRegsOnly.zipSet _ _ _) hy2
    rw [e1] at X
    rw [pure_mem h2]
    exact X
  cases f with
  | capFault c rp lf =>
    unfold handleFaultReply at h
    exact XferA.of_eq (by rw [pure_mem h])
  | unknownSyscallException n => unfold handleFaultReply at h; exact common _ h
  | userException e c => unfold handleFaultReply at h; exact common _ h
  | timeout b => unfold handleFaultReply at h; exact common _ h
  | archFault af =>
    unfold handleFaultReply handleArchFaultReply at h
    exact XferA.of_eq (by rw [pure_mem h])

end

end Fl4Proofs.P4
