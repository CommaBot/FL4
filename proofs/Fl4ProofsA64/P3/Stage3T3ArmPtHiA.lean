/-
P3 (aarch64, Stage 4, line vsx-B, CP B1): **the high-window page-table map at a syscall entry** (`Stage3T3ArmsA`'s
twin of `Stage3T3ArmHiA`): `decPt_hiA` (`decode_page_table` with a `HighVSpace` extra cap is `map_high_page_table`) and
`JSyscallA.ptMapHiA`, whose final-state facts come from `decodeFinA`.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; the arm's; `hinv` (decode site).
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmPtMapHiA
import Fl4ProofsA64.P3.Stage3T3DecEqA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A page-table map with a `HighVSpace` extra cap** is `map_high_page_table`. -/
theorem decPt_hiA {ar : machine.Arch A} {s : S} {a : A} {length slot buf x0 vaddr ptr asid va p1 asid1 : U64}
    {mp1 : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 2#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (hc : obj.Slot.cap st x0 s = ok (.HighVSpace p1 mp1 asid1)) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length slot (.PageTable ptr false asid va)
        buf extra =
      (do let (r, s1) ← vspace.map_high_page_table st s slot ptr (.HighVSpace p1 mp1 asid1) vaddr
          ok (r, s1, a)) := by
  have hne : ¬ fl4_abi.label.ARMPageTableMap = fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  unfold vspace.decode_page_table
  simp only [cur_thread_ok, bind_ok, hne, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hx, if_pos hlen, h0,
    hc]

set_option maxHeartbeats 4000000 in
/-- **Page-table map into a high window**, at a syscall entry. -/
theorem JSyscallA.ptMapHiA
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s s3 : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {ptr asid0 va0 : U64} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (length buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64)
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 2#u64)
    (p1 asid1 : U64) (mp1 : Bool) (h16 : asid1.val < 2 ^ 16) (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
    (vaddr : U64) (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) vaddr.bv)).run σ)
    (hres : vspace.map_high_page_table st s (cslotAddrA cte) ptr (.HighVSpace p1 mp1 asid1) vaddr =
      ok (core.result.Result.Ok (), s3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nL : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := insert ptr Z.S1, Lv := Function.update Z.Lv ptr nL } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D' : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap len (cslotAddrA cte)
        (.PageTable ptr false asid0 va0) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov ((capAtA_eq (st := st) _ _).symm.trans hcap) hext hSC
      (lbl := fl4_abi.label.ARMPageTableMap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  have hinv : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr false asid0 va0) false false false false buf extra = ok (core.result.Result.Ok (), s3, a) := by
    rw [decInv_ptA ar s a _ length _ ptr false asid0 va0 false false false false buf extra,
      decPt_hiA hx hlen h0 (by rw [capA_eq, hx0c]), hres]
    first | (simp only [bind_ok]; done) | (simp only [bind_ok]; rfl) | simp [bind_ok]
  exact JStage3A.ptMapHiA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (hTO := hTO)
    (hEO := hEO) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (cte := cte) (hab := hab)
    (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (vp := p1) (vasid := asid1) (vaddr := vaddr) (vmp := mp1)
    (hvwf := h16) (hD := hD) (hres := hres)
    (fin := fun _ _ σ3 _ _ _ => D' hinv σ3)

end

end

end Fl4ProofsA64.P3
