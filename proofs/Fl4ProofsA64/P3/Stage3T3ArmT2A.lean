/-
P3 (AArch64, vsx line C): **the T2 unmap shrink at a syscall entry** — `JSyscallA.ptUnmapT2A`, the T3 wrapper of
`JStage3A.ptUnmapT2A` (`P3/Stage3ArmPtUnmT2A`), and `J7A.shrinkT2A` (J7 at the shrunk ghost `T2 \ {ptr}`: only the
`link` clause reads `T2`).

Named premises: [J] `hUniq` (`JStage3A.ptUnmapT2A`); `hno` (no other slot names the table: derived at the site from
the finality test, `P3/Stage3ScopeArmsA`). New module.
-/
import Fl4ProofsA64.P3.Stage3T3ArmsA
import Fl4ProofsA64.P3.Stage3ArmPtUnmT2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **J7 at a smaller `T2`**: only the `link` clause reads it. -/
theorem J7A.shrinkT2A {R : Set U64 → JSlotA S} {Z : XSetsA} {T2' : Set U64} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (hT : T2' ⊆ Z.T2)
    (hR : ∀ Pt, R Pt Z H OS s σ m → R Pt { Z with T2 := T2' } H OS s σ m) (h : J7A st R Z H OS s σ m) :
    J7A st R { Z with T2 := T2' } H OS s σ m := by
  obtain ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, link, sa, fu, ual, vcu, r⟩ := h
  exact ⟨Pt, Ub, vr, pn, ac, cc, vc, df, hi, fun p hp => link p (SchedPageA.shrinkT2A st hT hp), sa, fu, ual,
    vcu, hR Pt r⟩

set_option maxHeartbeats 4000000 in
/-- **Page-table unmap of a Stage-2 table (`ptr ∈ Z.T2`)**, at a syscall entry; the ghost `T2` loses `ptr`. -/
theorem JSyscallA.ptUnmapT2A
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
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (K : ArchKeepsA ar AR)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s))
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a)
    (length buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr)
    (hab : AbsSlotA Z.th cte)
    (ptr asid va : U64)
    (hpT : ptr ∈ Z.T2)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (k : Fl4SpecA64.ExtRootKind)
    (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
    (hUniq : ∀ (s2 : S) (a2 : A),
      vspace.unmap_page_table st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a asid va ptr = ok (s2, a2) →
      ∀ w, S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ w →
        dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 0 = true →
        dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 1 = true →
        dTabA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) = ptr → L.mem s2 w = 0#u64)
    (hcov : SlotCov st OS s (cslotAddrA cte))
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with T2 := Z.T2 \ {ptr} } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : (cslotAddrA cte) ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len (cslotAddrA cte) (.PageTable ptr true asid va) bB bC bD bF buf' ex = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hcap) hext hSC (lbl := fl4_abi.label.ARMPageTableUnmap) (by simp [DecArmS1aEnt, DecArmQH])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  refine JStage3A.ptUnmapT2A (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (K := K) (hnvm := hnvm) (hTO := hTO) (hEO := hEO) (hK := hK) (hT := hT) (hIpa := hIpa) (length := length) (buf := buf) (ex := ex) (cte := cte) (hab := hab) (ptr := ptr) (asid := asid) (va := va) (hpT := hpT) (hcap := hcap) (hf := hf) (k := k) (hkR := hkR) (hkR1 := hkR1) (hno := hno) (hUniq := hUniq)
    (fin := fun _ _ σ3 _ _ hd _ => by
      obtain ⟨Ac', h1, h2, h3, h4, h5⟩ := D (bB := false) (bC := false) (bD := false) (bF := false)
        ((decInv_ptA ar s a _ length _ ptr true asid va false false false false buf ex).trans hd) σ3
      exact ⟨Ac', h1, h2, h3, h4, J7A.shrinkT2A (fun _ hx => hx.1) (fun _ h => h) h5⟩)


end

end

end Fl4ProofsA64.P3
