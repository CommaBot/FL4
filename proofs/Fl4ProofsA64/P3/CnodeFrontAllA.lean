/-
P3 (AArch64, A64-P3 Stage-3 integration step 3): **the CNode decode from the front end at every label** —
`cnode_decode_allA` (`P3/CnodeTopA`) with its label, argument and extra-cap hypotheses discharged from
`JAtZA.frontJ` / `JAtZA.argsJ` / `ExtraOKA.rel2` (as `P3/CnodeFrontA` does for labels 24..28). The label is
selected by `CnodeOutA`'s arms, so this is also the front end of Revoke / Delete / CancelBadgedSends (21..23).

* **`cnode_decode_frontAllA`**.

Premises: those of `cnode_decode_allA` (decode-site `DelSiteA` [J] and hooks, Stage-3 ledger) and FrontEndExtraA's
`RegViewA` / `BufViewA`. No new named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.CnodeTopA
import Fl4ProofsA64.P3.CnodeFrontA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`cnode::decode` at every label from the front end** (module docstring). -/
theorem cnode_decode_frontAllA (arI : machine.Arch A) (E0 : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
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
    -- the message, from the front end
    (hRV : RegViewA (L.mem s) σ (L.curW s))
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {mi : Fl4SpecA64.MessageInfo}
    (hmi : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False))
    {buf : U64} {buffer : Option Fl4SpecA64.ObjRef}
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (hr2 : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok extra))
    {exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (her : (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr (L.curW s)) buffer mi).run σ = ({(.ok exs, σ)}, False))
    {argsU : List U64}
    (hmrs : Fl4SpecA64.getMrs (Z := Unit) (specPtr (L.curW s)) buffer mi σ = ({(argsU.map UScalar.bv, σ)}, False))
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap) :
    cnode.decode st arI s a info.label (msgLenA info buf) cap buf extra ⦃ res =>
      CnodeOutA st T E R Bf SR AR Z OS σ m
        (Fl4SpecA64.decodeCnodeInvocation (Fl4SpecA64.fl4SpecLabel mi.miLabel) (argsU.map UScalar.bv) ac
          (exs.map Prod.fst)) s a
        (DelJWA (st := st) AR Z s X) (DelJWA (st := st) AR Z s Xp) info.label res ⦄ := by
  obtain ⟨hLb, hXO⟩ := E0.j.1.frontJ hRV hinfo hmi hBV hr2 her
  obtain ⟨hLen, hArgs, -⟩ := E0.j.1.argsJ hRV hinfo hmi hBV hmrs
  have hex := ExtraOKA.rel2 E0.j.1.place (hXO extra exs rfl rfl)
  obtain ⟨sl, hsl, hdec⟩ := cnode_canonA info.label
  rw [← hLb, hdec]
  exact cnode_decode_allA arI E0 P Y hrun hcur hvs hvc hT hsub hnul site hCan Hk hPA hXr hO hPl hRE hSR hct hkt
    hrunx hcurS hE hon info.label sl hsl (msgLenA info buf) buf argsU hLen hArgs cap ac hca hcv (exAtA extra 0)
    (exAtA extra 1) (exAtA_idx0 extra) (exAtA_idx1 extra) _ hex

end

end

end Fl4ProofsA64.P3
