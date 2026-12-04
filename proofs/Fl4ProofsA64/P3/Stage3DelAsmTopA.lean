/-
P3 (AArch64, delete hooks, contract §96): **the twin tops** of CNode Delete / Revoke at a syscall entry, with the S4
VCPU finaliser hook discharged (`Vcpu.vcpuHookA`, through `DelS4A.ofHookA`).

* **`JSyscallA.delHypsTopA`**: `DelHypsA` at a syscall entry's own state.
* **`JSyscallA.cnodeDeleteAsmA`** / **`JSyscallA.cnodeRevokeAsmA`**: the twin tops from the syscall record, the
  platform premises and the decode-site facts.

Named premises: `DelPlatA` ([P]; `numNodes1` / `numDomains1` [S]), `ArchPlat` [P], `hCl` [P] (the clock relation at
entry), `hCs` [S]; [J] decode-site facts: those of `JSyscallA.cnodeDeleteA` / `cnodeRevokeA`; `PlainStore` (the Frame
hook). New module.
-/
import Fl4ProofsA64.P3.VcpuDelFinHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

/-- **`DelHypsA` at a syscall entry's own state.** -/
theorem JSyscallA.delHypsTopA [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have hY : PtHA H Z.Y := by
    intro y hy
    obtain ⟨q', z, hq', h1, h2⟩ := J.setsInH.roots y (Or.inr hy)
    obtain ⟨g1, g2, -, -⟩ := root_pageA J.sys.ent.heap hq' h1 h2 (Or.inl rfl)
    exact ⟨q', z, hq', g1, g2⟩
  exact delHypsA_topA hPl P s (DelFootA.of_entA J.toJEntA) J.toJStage3A.offAsE
    (fun y hy j hj => ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw hY hy hj) hCs
    (DelS4A.ofHookA (Vcpu.vcpuHookA s P hCs))

set_option maxHeartbeats 4000000 in
/-- **CNode Delete at a syscall entry**, from the platform premises. -/
theorem JSyscallA.cnodeDeleteAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) :=
  JSyscallA.cnodeDeleteA s a σ m P.total hPl J hsl hcov hext hSC hvs hvc hT hsub hnul site hCan
    (J.delHypsTopA hPl P hCs)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext hT hCl x hkx)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv hcap excaps hdec

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke at a syscall entry**, from the platform premises. -/
theorem JSyscallA.cnodeRevokeAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) :=
  JSyscallA.cnodeRevokeA s a σ m P.total hPl J hsl hcov hext hSC hvs hvc hT hsub hnul site hCan
    (J.delHypsTopA hPl P hCs)
    (fun _ _ _ _ _ hW => hW.1.2.1.2.1)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext hT hCl x hkx)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv hcap excaps hdec

end

end

end Fl4ProofsA64.P3
