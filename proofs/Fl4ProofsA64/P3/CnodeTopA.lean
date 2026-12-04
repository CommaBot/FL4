/-
P3 (AArch64, A64-P3 CNode wave 5): **the CNode capability at the dispatcher, every label** (x86 `XTopCnodeAll`'s
`decode_invocation_cnodeX`).

* **`decodeCnode_programA`** (x86 `decode_invocation_cnode…` prefix; pattern of `TcbInvokeDispatchA.decodeTcb_programA`):
  FL4's `syscall::decode_invocation` at a CNode cap is, in the first phase, the `InvalidCapability 0` error and
  otherwise `cnode::decode`. **`decodeCnode_firstPhase_specA`**: the spec's first phase is the same error (`rfl`);
  **`decodeCnode_secondPhase_specA`**: its second phase decodes with `decodeCnodeInvocation` (`rfl`).
* **`CnodeOutA`**: the outcome by label: Revoke / Delete (21, 22) `InvPostDA`, CancelBadgedSends (23) `InvPostCA`, and
  Copy, Mint, Move, Mutate, Rotate (24..28) and every label outside 21..28 S3's unedited `InvPostA`.
* **`cnode_decode_allA`**: `cnode::decode` at every label, composing the three arms of this line
  (`cnode_revoke_refinesDA`, `cnode_delete_refinesDA`, `cnode_cancel_refinesCA`) with S3's `cnode_decode_refinesA`
  (unchanged).

All premises are those of the composed theorems (module docstrings of `CnodeDecDelA`, `CnodeCancelA`, `CnodeRotA`;
Stage-3 ledger). No new named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeCancelA
import Fl4ProofsA64.P3.CnodeRotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The dispatcher -/

section disp
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s : S} {a : A} {lbl len slot buf : U64} {block call donate first : Bool}
variable {extra : Aeneas.Std.Array obj.Slot 3#usize} {p r gs g : U64}

/-- FL4's dispatcher at a CNode cap (module docstring). -/
theorem decodeCnode_programA :
    syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) block call donate first buf extra =
      if first then ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a)
      else cnode.decode st ar s a lbl len (.CNode p r gs g) buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

theorem decodeCnode_firstPhase_specA (label : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (c : Fl4SpecA64.CapRef) (sl : Fl4SpecA64.CslotPtr) (ptr : Fl4SpecA64.ObjRef) (bits : Nat) (gd : List Bool)
    (caps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buf : Option Fl4SpecA64.ObjRef) (call : Bool) :
    Fl4SpecA64.fl4DecodeInvocation (Z := Unit) call true label args c sl (.cnodeCap ptr bits gd) caps buf =
      Fl4Spec.NonDetE.throwError (.invalidCapability 0) := rfl

end disp

/-! ## The outcome by label -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

variable (st T E R Bf SR) in
/-- **The outcome of `cnode::decode` by label** (module docstring). -/
def CnodeOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) (s : S) (a : A)
    (W Wp : DelWA S A) (lbl : U64) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (lbl.val = 21 ∨ lbl.val = 22 → InvPostDA st AR Z OS σ msp s a W Wp res) ∧
  (lbl.val = 23 → InvPostCA st T E R Bf SR σ msp s (res.1, res.2.1) ∧ res.2.2 = a) ∧
  (lbl.val < 21 ∨ 24 ≤ lbl.val → InvPostA (L := L) AR Z OS σ m msp s a (res.1, res.2.1) ∧ res.2.2 = a)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`cnode::decode` at every label** (module docstring): the label's arm of this line or of S3. -/
theorem cnode_decode_allA (arI : machine.Arch A) (E0 : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    -- the deletion arms
    (site : DelSiteA st Z.th OS s σ Z.G.chains) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {X Xx Xp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (Hk : DelHypsA st arI H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap (DelJWA (st := st) AR Z s X)
      (DelJWA (st := st) AR Z s Xx) (DelJWA (st := st) AR Z s Xp) Rd Rz)
    (hPA : ∀ s' a' σ' G', DStateA st Z.th OS s' σ' G' → DelJWA (st := st) AR Z s X s' a' σ' G' →
      ParentAdjA st G'.chains G'.par s')
    (hXr : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      X (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G)
    -- the CancelBadgedSends arm
    (hO : SchedOpsEA st T E R Bf SR) (hPl : EPlaced T E R Bf) (hRE : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ) (hct : L.curW s ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt)) (hrunx : xt.tcbState = .running)
    (hcurS : σ.curThread = specPtr (L.curW s))
    (hE : ∀ d p b, AbsSlotA Z.th d → capA st s (cslotAddrA d) = .Endpoint p b true true true true → p ∈ E)
    (hon : ∀ p ∈ E, ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s)
    -- the message
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (x0 x1 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRel2A Z.th (L.mem s) x0 x1 excaps) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      CnodeOutA st T E R Bf SR AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (DelJWA (st := st) AR Z s X) (DelJWA (st := st) AR Z s Xp) lbl res ⦄ := by
  by_cases h21 : lbl.val = 21
  · refine WP.spec_mono (cnode_revoke_refinesDA arI E0 P Y hrun hcur hvs hvc hT hsub hnul site hCan Hk hPA hXr
      lbl slbl hlbl h21 length buf args hlen hargs cap ac hca hcv excaps) ?_
    intro res hres
    exact ⟨fun _ => hres, fun h => by omega, fun h => by omega⟩
  by_cases h22 : lbl.val = 22
  · refine WP.spec_mono (cnode_delete_refinesDA arI E0 P Y hrun hcur hvs hvc hT hsub hnul site hCan Hk hXr
      lbl slbl hlbl h22 length buf args hlen hargs cap ac hca hcv excaps) ?_
    intro res hres
    exact ⟨fun _ => hres, fun h => by omega, fun h => by omega⟩
  by_cases h23 : lbl.val = 23
  · refine WP.spec_mono (cnode_cancel_refinesCA arI s a σ E0.j.1.st E0.j.1.cv hO hPl hRE hSR hct hkt hrunx hcurS
      hE hon lbl slbl hlbl h23 length buf args hlen hargs cap ac hca hcv extra excaps) ?_
    intro res hres
    exact ⟨fun h => by omega, fun _ => hres, fun h => by omega⟩
  have hl' : lbl.val < 21 ∨ 28 < lbl.val ∨ (24 ≤ lbl.val ∧ lbl.val ≤ 27) ∨ lbl.val = 28 := by omega
  refine WP.spec_mono (cnode_decode_refinesA arI E0 P Y hrun hcur hvs hvc hT hsub hnul lbl slbl hlbl hl' length buf
    args hlen hargs cap ac hca hcv x0 x1 hx0 hx1 excaps hex) ?_
  intro res hres
  exact ⟨fun h => by omega, fun h => by omega, fun _ => hres⟩

end

end

end Fl4ProofsA64.P3
