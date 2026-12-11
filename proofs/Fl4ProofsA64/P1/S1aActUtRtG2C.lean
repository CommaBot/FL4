import Fl4ProofsA64.P1.S1aActUtRtG2B

/-!
P1 (aarch64, Wave 36 slot 1): **the chain over the grown heap after the creation of a Thread** (`S1aChainD.ofGrowTcb`, `S1aRtEnd.chainD_tcb`; as `ofGrowSc` / `chainD_sc` of `S1aActUtRtG1`).

The pieces are those of `S1aActUtRtG2A` (the creation-end facts) and `S1aActUtRtG2B` (slot typing, `SysPlace`, `VcTy`, the cap invariants over `OS ∪ NewSl`); here they are assembled into `S1aChainD … q` over `H'` with the slot set `s1aRtSlots OS1 …`.
Premises: `inWin : RtWin p sb` (the new TCBs' slots are canonical) and `hz` (the new TCBs' `BOUND_VCPU` / `RUN_VCPU` words are zero at `q`: the `RtTCB` arm of `RtFam`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section chain
variable {Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **The chain with `DelIn` after an SC creation without a reset** (module docstring). -/
theorem S1aChainD.ofGrowTcb {U0 Ac0 Ac' : Set U64} {s q s1 : S} {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {Hr' : Set U64}
    (E : S1aRtIn st H Cs OS U0 Ac0 s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (hr1 : H1 = H) (inWin : RtWin p sb)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hP : SlotPlaced H OS)
    (hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val)
    (hos : OSOK H'.tcbs H'.omega H'.frame (s1aRtSlots OS1 dev nt us aligned win))
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o))
    (hz : ∀ j, j < win.val → L.mem q (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
      L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64)
    (hvk : VsKeep st (L.ksb s) Pt s q)
    (sys' : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) (sym' : SymL st H' Cs q)
    (blk' : BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' q)
    (col' : S1aArmCol st H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Ub q)
    (kc' : S1aCapCol st H' (s1aRtSlots OS1 dev nt us aligned win) Ub q)
    (df' : DevFrAl st (s1aRtSlots OS1 dev nt us aligned win) q)
    (r2' : S1aR2 st H' (s1aRtSlots OS1 dev nt us aligned win) Pt Pp Tb Hr' Te Kt Lv Re bits n q)
    (sep' : S1aKtUt st (s1aRtSlots OS1 dev nt us aligned win) Kt q)
    (hik' : S1aHiK st (s1aRtSlots OS1 dev nt us aligned win) Kt KLv q) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb Hr' Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have U := E.creation
  have X := E.kept
  have hksb : L.ksb q = L.ksb s := U.ksb
  have hkw := E.sys.ly.ksw
  have hdel : DelS ar H' (s1aRtSlots OS1 dev nt us aligned win)
      (OSN (s1aRtSlots OS1 dev nt us aligned win) (L.ksb q)) Vc Uq Pt (L.ksb q) := by
    rw [hksb]
    exact U.delS_tcb X hnt hr1 hks hkw hP D0.ch.hks E.heapOK hos (fun b hb => (D0.I.vty.w hb).2.1) D0.ch.del inWin
  have hts := U.tcbSlots X D0.ch.ts
  have hfu := E.frUb_tcb hnt D0.ch.fu
  have hvcc := E.vcCap_tcb hnt D0.ch.vcc
  have hirq : IrqN st (L.ksb q) q := by
    rw [hksb]
    have hI : ∀ i : U64, i.val < 5376 → irqSlotA (L.ksb s) i ∈ OS1 := fun i hi => by
      rcases U.irqSlots X (Or.inl hr1) hks hkw hP D0.ch.hks D0.ch.del.irq.1 i hi with h | h
      · exact h
      · exfalso
        have hd : dev = false := h.1
        obtain ⟨r1, r2⟩ := U.newSl_region X h
        have hv := irqSlotA_val' hkw hi
        rcases hks hd with g | g <;> omega
    exact E.irqN rfl hI D0.I.irq
  have hvty : VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Uq q :=
    VcTy.grow_tcb E hnt hr1 D0.I.vty D0.ch.del.vc D0.ch.del.ub hbnd hrun hvcw hz
  have hty : Ty q := DelIn.ty_of_vsKeep D0.I hvk D0.I.ty
  exact
    { ch := S1aChain.ofParts hdel hfu hvcc sys' sym' blk' D0.ch.hc0 hts
        (by rw [hksb]; exact U.heapKsOff X (hks) D0.ch.hks) col' kc' df' r2' sep' hik'
      I := DelIn.ofGrow D0.I hksb hdel hts hvty hty hirq hvcc hfu }


set_option maxHeartbeats 16000000 in
/-- **The chain over the grown heap from the bundle**, for an SC creation. -/
theorem S1aRtEnd.chainD_tcb (hA : P0.ArchTotal ar) (KT : KTab ar Kt KLv)
    {U0 Ac0 Ac' OS1 : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {H' : Heap} {s1 q : S} {lo hi : Nat} {aligned nt us dest off win : U64}
    (E : S1aRtEnd st H Cs OS Vc Ub U0 Ac0 s ia ie slot p sb fi dev extra H' OS1 Ac' s1 q lo hi aligned nt us dest off
      win)
    (D0 : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (masks : A64FrameMasks st s) (hsp : SlotPlaced H OS)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {a a' : A} {lbl len buf : U64} {res : core.result.Result Unit error.Exc}
    (run : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra = ok (res, q, a'))
    (hnt : nt.val = 1) (inWin : RtWin p sb)
    (hz : ∀ j, j < win.val → L.mem q (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
      L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64) :
    S1aChainD st ar H' Cs (s1aRtSlots OS1 dev nt us aligned win) Vc Uq Ub Pt Pp Tb
      (HvRt st (s1aRtSlots OS1 dev nt us aligned win) q) Te Kt Lv Re bits KLv n ia ie Ac' K Ty q := by
  have rt := E.rt
  have D := rt.pre
  have P := rt.place
  have source := rt.source
  have B := D0.ch.sys
  have vr := D0.ch.del.vr
  have h := D0.ch.r2
  have sep := D0.ch.sep
  have U := rt.creation
  have X := rt.kept
  have capSource := rt.sourceCap
  have V := B.sys.stz.1.2.2.1
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  have hp0 : dev = false → 0 < p.val := fun hd => by
    subst hd
    exact B.ly.ut0 slot P.src p sb fi capSource
  -- what this execution keeps
  have words := untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf
  have writes := untyped.decode.tabK hA D P B source masks vr a lbl len buf
  have active := untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf
  have fresh := untyped.decode.newHighInit hA KT D P B source masks a lbl len buf
  have keep := untyped.decode.keepOldHi hA D P B source masks vr h.footprint
    (show HvPt st Pt OS s from fun y hy t m asid cap =>
      h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩) a lbl len buf
  have fresh1 := untyped.decode.newHighInit hA (Kt1.ktab KT) D P B source masks a lbl len buf
  have tcbKeep := untyped.decode.keepTcbWords hA D P B source masks hsp D0.ch.hks (T0 := H.tcbs)
    (Set.Subset.refl _) (ut_hresT_fresh V P.src capSource hfresh) a lbl len buf
  have vcpuKeep := untyped.decode.keepVcpuWords hA D P B source masks D0.I.vty D0.ch.del.vc D0.ch.col.vh
    (ut_hresV_fresh V P.src capSource hfresh D0.ch.col.vh) a lbl len buf
  have tableKeep := untyped.decode.vsKeepF hA D P B source masks vr h.footprint hfresh a lbl len buf
  rw [run, WP.spec_ok] at words writes active fresh keep fresh1 tcbKeep vcpuKeep tableKeep
  obtain ⟨roots, paths⟩ := active
  have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ g => g
  obtain ⟨_, _, _, kinds, _, _⟩ := E.sys.sys.stz.1.1.mdbS
  -- no HighVSpace root is created
  have init : WinHi st q aligned nt us win.val := fun g => by omega
  have headers : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q :=
    U.hiCap511 X B.ly.ksw init keep h.highHeaders
  have ksOff : HeapKsOff H' (L.ksb s) := U.heapKsOff X offState D0.ch.hks
  have tables := UtEnd.ptCapHG D P B source U X rt.window rt.reset h.pageTables h.footprint
  have r2 := rt.r2 h sep words tab roots paths fresh kinds E.sys.sys.fr headers ksOff tables
  have sep' := U.s1aKtUt X B.ly.ksw capSource sep
  have hik' := rt.hiK h D0.ch.hik words fresh1 (Kt1.sub KT)
  have df' := UtEnd.devFrN D P B source U X rt.window D0.ch.df
  have hole' : ∀ q' k, H q' = some k → q'.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q'.val := fun q' k hq => U.hole q' k hq
  have hoff := PtHG.offHole h.footprint hole'
  have hTeH := h.core.heap
  have hTe1 : ∀ p0 ∈ Te, H' p0 = some (.other (bits p0)) := fun p0 hp => U.grow p0 _ (hTeH p0 hp).1
  have hTe2 : ∀ p0 ∈ Te, p0.val + 2 ^ bits p0 ≤ lo ∨ hi ≤ p0.val := fun p0 hp => by
    have := hole' p0 _ (hTeH p0 hp).1
    simpa [HKind.bits] using this
  rw [s1aRtPt_tcb hnt hoff, s1aRtTb_tcb hnt hoff h.place.tables, s1aRtTe_en hTe1 hTe2, s1aRtLv_tcb hnt] at r2
  exact S1aChainD.ofGrowTcb rt hnt rfl inWin D0 hsp offState (rt.osokEnd hp0) (fun t ht => (tcbKeep t ht).1)
    (fun t ht => (tcbKeep t ht).2) vcpuKeep hz tableKeep E.sys E.sym E.blk E.col E.kc df' r2 sep' hik'


end chain

end Fl4ProofsA64.P1.W7.R.ST
