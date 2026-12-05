/-
P3 (aarch64, Stage 4, line vsx-B, CP B2): **the Stage-2 page-table map at a syscall entry** (`Stage3T3ArmPtHiA`'s
twin): `decPt_s2A` (`decode_page_table` with an `Ept` extra cap is `ept::map_table`) and `JSyscallA.ptMapS2A`, whose
final-state facts come from `decodeFinA`.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `S2IpaE`, `hIpa47`; the arm's; `hinv` (decode site).
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmPtMapS2A
import Fl4ProofsA64.P3.Stage3T3ArmPtHiA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A page-table map with an `Ept` extra cap** is `ept::map_table`. -/
theorem decPt_s2A {ar : machine.Arch A} {s : S} {a : A} {length slot buf x0 vaddr ptr asid va vp vasid vva : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 2#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (hc : obj.Slot.cap st x0 s = ok (.Ept vp 0#u64 true vasid vva))
    (hrt : ept.root st s (.Ept vp 0#u64 true vasid vva) 1#u64 = ok (core.result.Result.Ok (vp, vasid))) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length slot (.PageTable ptr false asid va)
        buf extra = ept.map_table st ar s a vp vasid vaddr ptr slot := by
  have hne : ¬ fl4_abi.label.ARMPageTableMap = fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  unfold vspace.decode_page_table
  simp only [cur_thread_ok, bind_ok, hne, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hx, if_pos hlen, h0,
    hc, show vspace.is_valid_vtable_root (.Ept vp 0#u64 true vasid vva) = ok true from rfl, hrt,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Page-table map into a Stage-2 root**, at a syscall entry. -/
theorem JSyscallA.ptMapS2A
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s s3 : S} {a a3 : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {ptr asid0 va0 : U64} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hIpa : S2IpaE ar a) (hIpa47 : s2IpaLimit.toNat < 2 ^ 47)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (length buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64)
    (hx : vspace.extra extra 0#usize = ok (some x0)) (hlen : length ≥ 2#u64)
    (vp vasid vva : U64) (ha16 : vasid.val < 65536) (hx0c : capA st s x0 = .Ept vp 0#u64 true vasid vva)
    (vaddr : U64) (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) vaddr.bv)).run σ)
    (hrt : ept.root st s (.Ept vp 0#u64 true vasid vva) 1#u64 = ok (core.result.Result.Ok (vp, vasid)))
    (hres : ept.map_table st ar s a vp vasid vaddr ptr (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3))
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : ExtVSpaceInvocation) (σ3 : Fl4SpecA64.State Unit)
      (Ac' Tb' : Set U64) (Lv' : U64 → Nat) (nS : Nat),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (.ok (.extVSpace iv), σ) ∈ D.1 ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈
        (Fl4SpecA64.performExtVSpace (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr nS } H OS U Ac' Pp Tb' Lv' ia ie N E
        Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m ∧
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
      (.PageTable ptr false asid0 va0) false false false false buf extra = ok (core.result.Result.Ok (), s3, a3) := by
    rw [decInv_ptA ar s a _ length _ ptr false asid0 va0 false false false false buf extra,
      decPt_s2A hx hlen h0 (by rw [capA_eq, hx0c]) hrt, hres]
  exact JStage3A.ptMapS2A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (hTO := hTO)
    (hEO := hEO) (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (hIpa := hIpa) (hIpa47 := hIpa47)
    (cte := cte) (hab := hab) (hcap := hcap) (UP := UP) (hS2 := hS2) (hY := hY) (vp := vp) (vasid := vasid)
    (vva := vva) (vaddr := vaddr) (ha16 := ha16) (hD := hD) (hrt := hrt) (hres := hres)
    (fin := fun _ _ σ3 _ _ _ => D' hinv σ3)

end

end

end Fl4ProofsA64.P3
