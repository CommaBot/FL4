/-
P3 (aarch64, A64-P3 Stage 3, T3 step 2): **the extended frame-map core at a syscall entry** (`Stage3T3ArmsA`).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; the arm's; `hinv` (decode site).
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3MapExtCoreA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **Extended frame map (core)**, at a syscall entry; `hinv`: the decode-site equation of the invocation. -/
theorem JSyscallA.frameMapExtCoreA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {fp rt asid0 va0 : U64}
    {sz : capability.FrameSize}
    {dev mp e0 : Bool}
    {c : capability.Cap}
    {newSC : Fl4SpecA64.ArchCap}
    {q j w : U64}
    {x : Fl4SpecA64.Tcb}
    {s2 s3 : S}
    {a3 : A}
    {σ2 : Fl4SpecA64.State Unit}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e0 asid0 va0)
    (hc : ∃ mp' e' a' v', c = .Frame fp sz rt dev mp' e' a' v' ∧
      (e' = false ∨ ∀ t ∈ Z.T, sbWordA t ≠ cslotAddrA cte))
    (hEnc : CapRt.EncWf c)
    (hca : CapRelA c (.archObjectCap newSC))
    (hok : CapObjOkA Z c)
    (hq : XqA Z q)
    (hj : j.val < 512)
    (hal : Aligned (peAF q j))
    (sl : Fl4SpecA64.ExtSlot)
    (pte : Fl4SpecA64.PTE)
    (hk : σ.kheap σ.curThread = some (.tcb x))
    (hsc : obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART) c = ok s2)
    (hσ2 : ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap newSC) cte
      (stUpdA σ σ.curThread x .restart)).1)
    (hwP : ExtWordWriteA (st := st) s2 s3 (peAF q j) w)
    (J3 : JAtZAX (L := L) AR Z s3 a3 (extSlotWriteX σ2 sl pte) m)
    (hsl : ExtSlotOkX σ2 sl)
    (ev : ∀ (Pt Pp' Tb' Hr Te Kt : Set U64) (Lv' Re bits : U64 → Nat),
      S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits hPl.ipa s →
      (Ub : Set U64) → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      s3 = s ∨ ∃ tag f, S1aFrameMap st OS Pt Pp' hPl.ipa tag s s3 (cslotAddrA cte) f)
    (hunm : ∀ s1 : S, OSKeep st OS s s1 → L.ksb s1 = L.ksb s → L.cpu s1 = L.cpu s →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a
        (stUpdA σ σ.curThread x .restart) m →
      ∀ Pt : Set U64, (∀ p, SchedPageA st Z OS s1 p → p ∈ Pt) →
      (∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) → capA st s1 u = c) →
      (∀ p ∈ Pt, ∀ i : U64, i.val < 512 → peAF p i ≠ peAF q j → L.mem s3 (peAF p i) = L.mem s1 (peAF p i)) →
      L.ksb s3 = L.ksb s1 → L.cpu s3 = L.cpu s1 →
      (∀ p ao, p ≠ extSlotObjX sl → (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj ao) →
        (extSlotWriteX σ2 sl pte).kheap p = some (.archObj ao)) →
      UnmPtSpecA st Z m OS s3 (extSlotWriteX σ2 sl pte))
    {ex : Aeneas.Std.Array obj.Slot 3#usize} {callD : Bool} {lenD bufD : U64}
    (hinv : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap lenD (cslotAddrA cte)
      (.Frame fp sz rt dev mp e0 asid0 va0) false callD false false bufD ex = ok (core.result.Result.Ok (), s3, a3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (([] : List Fl4SpecA64.Data), extSlotWriteX σ2 sl pte) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.map newSC cte pte sl) (stUpdA σ σ.curThread x .restart)).1 ∧
      ∃ Ac' : Set U64, JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 (extSlotWriteX σ2 sl pte) m ∧
        Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) (extSlotWriteX σ2 sl pte) := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len (cslotAddrA cte) (.Frame fp sz rt dev mp e0 asid0 va0) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageMap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.frameMapExtCoreA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (hK := hK) (hT := hT) (cte := cte) (hab := hab) (hcap := hcap) (hc := hc) (hEnc := hEnc) (hca := hca) (hok := hok) (hq := hq) (hj := hj) (hal := hal) (sl := sl) (pte := pte) (hk := hk) (hsc := hsc) (hσ2 := hσ2) (hwP := hwP) (J3 := J3) (hsl := hsl) (ev := ev) (hunm := hunm)
    (fin := D hinv _)

end

end

end

end Fl4ProofsA64.P3
