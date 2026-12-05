/-
P3 (aarch64, A64-P3 Stage 3 assembly): **`DecErrSpecA` for every cap**, from the per-group pieces
(`DecErrSpecA.of_groups`, `rest_of`): `JSyscallA.decErrSpecA`.

Named premises: the union of the pieces', none new. [P] `ArchTotal`, `ArchPlat`, `ArchKeepsA`, `MaxSpi`, `IrqPlatA`,
`ScCfgTimeAgreeA`, `VcpuPlatAgreeA`, `VcpuArchKeepsA`, `A64FrameMasks`, `hfan`, `hv`, `S2IpaE`, `numDomains = 1`;
[S] `numNodes = 1`, `hCs`, `hCsN`, the VCPU `hNoS2` / `hAgreeWS` / `hAgreeRun`; [J] `hsb`, `hYAs`, `hFI`, `hcO`, `hD`,
`hPtMap`, `hFrMap`, `hFrSub`, `hAsidAssign`. Taken from the record here: `PtCapInA`, `hvcR`, the Domain piece's
schedule facts.

New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrCnA
import Fl4ProofsA64.P3.Stage3DecErrPtA
import Fl4ProofsA64.P3.Stage3DecErrDomA
import Fl4ProofsA64.P3.Stage3DecErrIrqA
import Fl4ProofsA64.P3.Stage3DecErrScA
import Fl4ProofsA64.P3.Stage3DecErrScCapA
import Fl4ProofsA64.P3.Stage3DecErrUtA
import Fl4ProofsA64.P3.Stage3DecErrVsA
import Fl4ProofsA64.P3.Stage3DecErrTcbA
import Fl4ProofsA64.P3.Stage3DecErrVcpuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu
  Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`DecErrSpecA` for every cap kind** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.decErrSpecA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR) (hIP : IrqPlatA st ar)
    (hT : ScCfgTimeAgreeA ar a) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (hv : ∃ vi, ar.virtualization a = ok vi ∧ (vi = 0#u64 ↔ fl4A64Virt = false))
    (hIpa : S2IpaE ar a) (hnum : numDomains = 1)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsb : ∀ x0 : U64, x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb → sb.val < 64)
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hFI : FinInvA Z.th (L.mem s) σ Z.G) (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (hPtMap : ∀ (cap : capability.Cap) (lbl ptr : U64) (mp : Bool) (asid va : U64), cap = .PageTable ptr mp asid va →
      lbl = fl4_abi.label.ARMPageTableMap →
      UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    (hFrMap : ∀ (cap : capability.Cap) (lbl fp : U64) (sz : capability.FrameSize) (rt : U64) (dev mp e : Bool)
      (asid va : U64), cap = .Frame fp sz rt dev mp e asid va → lbl = fl4_abi.label.ARMPageMap → FrPlA sz fp mp asid)
    (hFrSub : ∀ (cap : capability.Cap) (lbl : U64) (cte : CslotPtr) (fp : U64) (sz : capability.FrameSize) (rt : U64)
      (dev mp e : Bool) (asid va : U64), cap = .Frame fp sz rt dev mp e asid va →
      lbl = fl4_abi.label.ARMPageDeriveSubframe → sz = capability.FrameSize.Large → dev = false →
      (fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp) ∧
      ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
        OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s) w)) →
        isFrameA (capAtA (L.mem s) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch)
    (hAsidAssign : ∀ (cap : capability.Cap) (lbl p base : U64), cap = .AsidPool p base →
      lbl = fl4_abi.label.ARMASIDPoolAssign →
      ∀ u ∈ OS, ∀ k root oldAsid oldVa, capA st s u = assignUnmappedA k root oldAsid oldVa →
        UnmRootAssignA k (L.mem s) σ root)
    (hNoS2 : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r d mp ept asid va, capA st s (exAtA e 0) = .Frame p sz r d mp ept asid va → ept = false)
    (hAgreeWS : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r mp ept asid va off mask, capA st s (exAtA e 0) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    (hAgreeRun : ∀ buf, msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ∀ p sz r mp ept asid va off mask, capA st s (sbWordA (L.curW s)) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecA st ar Z.th s a σ calling blocking donate cptr := by
  have hcurT : L.curW s ∈ Z.T := J.sr.curT
  have J3 := J.toJStage3A
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
  have hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64 := fun v hv K _ hK => by
    have hpl := J3.vcPlacedA W
    have h0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    refine ⟨?_, (hpl.disj_tcb v hv _ hcurT 24#u64 K (by decide) (by omega)).symm⟩
    have := (hpl.disj_tcb v hv _ hcurT 0#u64 K (by decide) (by omega)).symm
    rwa [h0] at this
  refine DecErrSpecA.of_groups (DecErrSpecPA.untyped hA J hfm hfan hv) (DecErrSpecPA.cnode hA J)
    (DecErrSpecPA.schedCtl hA hT J hsb)
    (DecErrSpecPA.archVs K J hvcR hYAs hIpa J.ptCapIn hFI hcO hD hPtMap hFrMap hFrSub hAsidAssign)
    (DecErrSpecPA.rest_of J.j.1.place ?_)
  intro info buf r1 e x s' a' mi sl c excaps buffer args h1' h2 h3 h4 hd hne hR
  -- the open Rest caps: page tables, Domain, IRQControl, Thread, SchedContext, VCPU
  intro hlab hsl hcr hok hab hbv gmi ggc glb gex gmrs
  have go' : ∀ {P : capability.Cap → Prop}, DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr P →
      P (capA st s r1.slot) → ∃ (e2 : error.SysError) (e' : Fl4SpecA64.SyscallError), x = .Sys e2 ∧
        VsErrRelA x e' ∧ (.error e', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := fun Q h =>
    Q info buf r1 e x s' a' mi sl c excaps buffer args h1' h2 h3 h4 hd hne h hlab hsl hcr hok hab hbv gmi ggc glb gex gmrs
  obtain ⟨hrest, hs, hi⟩ := hR
  have hwf := hcr.1
  cases hc : capA st s r1.slot with
  | PageTable => exact go' (DecErrSpecPA.pageTable K J hvcR hYAs hIpa J.ptCapIn hFI hcO hD hPtMap) (by rw [hc]; trivial)
  | Domain => exact go' (DecErrSpecPA.domain J hnum) (by rw [hc]; trivial)
  | IrqControl => exact go' (DecErrSpecPA.irqControl hM hIP J) (by rw [hc]; trivial)
  | Thread => exact go' (DecErrSpecPA.thread hA J hCs h1 hPl) (by rw [hc]; trivial)
  | SchedContext => exact go' (DecErrSpecPA.schedContext J hCs h1) (by rw [hc]; trivial)
  | Vcpu => exact go' (DecErrSpecPA.vcpu hP hAK J hCs hCsN h1 hNoS2 hAgreeWS hAgreeRun) (by rw [hc]; trivial)
  | Untyped => exact absurd (Or.inl (by rw [hc]; trivial)) hrest
  | CNode => exact absurd (Or.inr (Or.inl (by rw [hc]; trivial))) hrest
  | SchedControl => exact absurd (Or.inr (Or.inr (Or.inl (by rw [hc]; trivial)))) hrest
  | IrqHandler => exact absurd (show IrqHandlerCapA (capA st s r1.slot) by rw [hc]; trivial) hi
  | _ =>
    first
    | exact absurd (show SimpleCapA (capA st s r1.slot) by rw [hc]; trivial) hs
    | exact absurd (Or.inr (Or.inr (Or.inr (show VsCapA (capA st s r1.slot) by
        rw [hc]; exact ⟨trivial, fun h => h⟩)))) hrest

end

end

end Fl4ProofsA64.P3.ReplyErr
