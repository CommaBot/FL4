/-
P3 (aarch64, A64 P7, line `rich`, E5): **the VS arms `ptUnmapT2A` and `frameMapS2A` at `w1r`** (the arms `ptMapHiA` /
`ptMapS2A` are E5b's, `P3/A64WitRichVsMapA`).

* `hnoRich`: `hno` of `JStage3A.ptUnmapT2A`: no slot of `richOS` other than slot `55 + nc` holds a cap to the mapped Stage-2
  table `T2n`.

Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichVsRdA
import Fl4ProofsA64.P3.A64WitVsArmsA
import Fl4ProofsA64.P3.A64WitRichStage3A
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitRichVsMapA
import Fl4ProofsA64.P3.Stage3T3ArmT2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section arms
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

local notation "SR" => richS kb ib nc r now mt sl uw

/-- **`hno` at `w1r`**: no other slot of `richOS` holds a cap to the mapped Stage-2 table. -/
theorem hnoRich : ∀ y ∈ richOS kb ib nc, y ≠ rsV (53 + nc + 2) → ∀ (mp : Bool) (a0 v0' : U64),
    capA bst SR y ≠ .PageTable (bwv T2n) mp a0 v0' := by
  intro y hy hne mp a0 v0' h
  have h128 := P.w0.nc128
  rcases capR_split P hy with ⟨hy', e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, hi, -, e⟩ | ⟨-, e⟩
  · rw [e] at h
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy' with e | ⟨k, hk, hx, e, -⟩
    · rw [e] at h
      rcases w1OS_val P hy' with ⟨t, c, i, hT, hc, et, hi, ex, -⟩ | ⟨i, hi, ex, -⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, ex, -⟩
      · have : y ∈ bootOS kb ib nc := Or.inl ⟨t, hT, i, hi, ex⟩
        rw [cap_idle P this] at h
        cases h
      · rw [ex, cap_rt P hi] at h
        split_ifs at h <;> cases h
      · rw [cap_root P hi ex] at h
        exact capOf_ne_t2 hL hK P i mp a0 v0' h
      · have : y ∈ bootOS kb ib nc := Or.inr ⟨j, hj, ex⟩
        rw [cap_idle P this] at h
        cases h
    · rw [e] at h
      have k2 : k ≠ 2 := fun k2 => hne (UScalar.eq_of_val_eq (by rw [rsV_val (by omega), hx, k2]; omega))
      interval_cases k
      · cases h
      · cases h
      · exact k2 rfl
      · have := (capability.Cap.PageTable.inj h).1
        have := congrArg UScalar.val this
        rw [vUP, vT2] at this
        omega
      · cases h
  · rw [e] at h
    interval_cases k <;> first | cases h | (simp [vcC] at h)
  · rw [e] at h
    first | cases h | (simp [devC] at h)
  · rw [e] at h
    cases h
  · rw [e] at h
    first | cases h | (simp [tvC] at h)

end arms

end

end Fl4ProofsA64.P3.Wit

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit

noncomputable section
open Classical

section s2
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw

/-- **`hno` at the post-`schedule` rich state** (the caps of `OS` are kept by the nine witness words). -/
theorem hnoS2 {ar : machine.Arch Unit} {n : U64}
    (J : JStage3EntryA bst (A := Unit) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1)
      w1U (richH KB IB 1).scs w1Pp richTbS richLvS
      (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) ()
      (richSUA KB IB 1 now mt sl uw) (richMA IB 1)) :
    ∀ y ∈ richOS KB IB 1, y ≠ rsV (53 + 1 + 2) → ∀ (mp : Bool) (a0 v0' : U64),
      capA bst S2 y ≠ .PageTable (bwv T2n) mp a0 v0' := by
  intro y hy hne mp a0 v0'
  rw [(osk2 (c0 := c0) J).capA hy]
  exact hnoRich layA layK lay1 y hy hne mp a0 v0'

end s2

end

end Fl4ProofsA64.P3.Wit.RP

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section t2
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => richWS c0 1 r now mt sl uw

/-- **`hf` at the post-`schedule` state**: the mapped-table slot has no CDT neighbour. -/
theorem finalT2S2 : cdt.is_final_capability bst S2 (rsV (53 + 1 + 2)) = ok true := by
  have xv : (rsV (53 + 1 + 2)).val = newLo 1 + 64 := by have := rsV_val (j := 53 + 1 + 2) (by omega); omega
  have word : ∀ o : U64, o.val < 32 → bL.mem S2 (wa (rsV (53 + 1 + 2)) o) = newSlotW (64 + o.val) := by
    intro o ho
    have v : (wa (rsV (53 + 1 + 2)) o).val = newLo 1 + (32 * 2 + o.val) := by
      rw [wadd_val (by omega)]; omega
    rw [RP.mem2 (by unfold WitW; omega), richMem_new (k := 2) (o := o.val) (by omega) ho (by omega) (by omega)]
  have prev : obj.Slot.prev bst (rsV (53 + 1 + 2)) S2 = ok 0#u64 := by
    rw [slot_prev_eq, word 16#u64 (by simp)]; rfl
  have next : obj.Slot.next bst (rsV (53 + 1 + 2)) S2 = ok 0#u64 := by
    have nw : obj.Slot.next_word bst (rsV (53 + 1 + 2)) S2 = ok (bwv (3 * P48n)) := by
      unfold obj.Slot.next_word
      have e : (layout.cte.NEXT : U64) = 24#u64 := by simp [layout.cte.NEXT]
      simp only [lift, bind_ok, e, bL.read_eq]
      rw [word 24#u64 (by simp)]; rfl
    unfold obj.Slot.next
    rw [nw, bind_ok]
    have m : (obj.MDB_PTR_MASK : U64) = 281474976710655#u64 := by simp [obj.MDB_PTR_MASK]
    unfold obj.sext48
    simp only [lift, bind_ok, m]
    rw [show (bwv (3 * P48n) &&& 281474976710655#u64) = 0#u64 from rfl,
      show (0#u64 &&& 140737488355328#u64) = 0#u64 from rfl, if_neg (by decide)]
    simp only [bind_ok]
  unfold cdt.is_final_capability
  rw [capA_eq (st := bst), bind_ok]
  unfold cdt.is_final_capability_with_cap
  rw [prev, bind_ok]
  simp only [obj.Slot.is_null, decide_true, bind_ok, ↓reduceIte, Bool.false_eq_true, next]

/-- A spec pointer off the six overwritten objects reads `w1v`'s heap at the post-`schedule` state. -/
theorem kh_old (x : U64) (hTV : x.val ≠ TVn) (hVR : x.val ≠ VRn) (hVB : x.val ≠ VBn) (hRT : x.val ≠ RTb)
    (hRR : x.val ≠ RRb) (hFR : x.val ≠ FRn) :
    (richWSA c0 KB IB 1 now mt sl uw).kheap (specPtr x) = w1vKA KB IB 1 now mt sl (specPtr x) := by
  have n : ∀ y : U64, x.val ≠ y.val → specPtr x ≠ specPtr y := fun y hy e => hy (congrArg UScalar.val (specPtr_inj e))
  show Function.update _ _ _ (specPtr x) = _
  rw [Function.update_of_ne (n _ (by rw [vRT']; exact hRT))]
  unfold richKA
  rw [if_neg (n _ (by rw [vTV]; exact hTV)), if_neg (n _ (by rw [vVR]; exact hVR)),
    if_neg (n _ (by rw [vVB]; exact hVB)), if_neg (n _ (by rw [vRT']; exact hRT)),
    if_neg (n _ (by rw [vRR]; exact hRR)), if_neg (n _ (by rw [vFR]; exact hFR))]

/-- **`hkR` at the post-`schedule` state**: ASID 2's root is the Stage-2 root. -/
theorem kind2 : Fl4SpecA64.asidRootKind (richWSA c0 KB IB 1 now mt sl uw) (BitVec.ofNat 16 (2#u64 : U64).val) =
    some Fl4SpecA64.ExtRootKind.stage2 := by
  have two : BitVec.ofNat 16 (2#u64 : U64).val = (2 : BitVec 16) := rfl
  have pool : w1vPoolA (Fl4SpecA64.asidLowBitsOf 2) = some (.asidPoolVSpace (specPtr (bwv S2n))) := by
    unfold w1vPoolA; rw [if_pos (by decide)]
  have tab : (richWSA c0 KB IB 1 now mt sl uw).archState.armAsidTable (Fl4SpecA64.asidHighBitsOf 2) =
      some (specPtr (bwv PLb)) := by
    show w1AsidA (Fl4SpecA64.asidHighBitsOf 2) = _
    unfold w1AsidA; rw [if_pos (by decide)]
  have kpl : (richWSA c0 KB IB 1 now mt sl uw).kheap (specPtr (bwv PLb)) = some (.archObj (.asidPool w1vPoolA)) := by
    rw [kh_old _ (by rw [vPL]; omega) (by rw [vPL]; omega) (by rw [vPL]; omega) (by rw [vPL]; omega)
      (by rw [vPL]; omega) (by rw [vPL]; omega)]
    exact w1vK_pl
  have k : (richWSA c0 KB IB 1 now mt sl uw).kheap (specPtr (bwv S2n)) =
      some (.archObj (.ext (.stage2Root w1vEsA))) := by
    rw [kh_old _ (by rw [vS2]; omega) (by rw [vS2]; omega) (by rw [vS2]; omega) (by rw [vS2]; omega)
      (by rw [vS2]; omega) (by rw [vS2]; omega)]
    exact w1vK_s2
  have v : Fl4SpecA64.vspaceForAsid 2 (richWSA c0 KB IB 1 now mt sl uw) = some (specPtr (bwv S2n)) := by
    rw [vspaceForAsid_posA (by decide), specVsA_eqA tab kpl, pool]
    rfl
  rw [two]
  unfold Fl4SpecA64.asidRootKind
  rw [v]
  unfold Option.map Fl4SpecA64.rootKindAt Fl4SpecA64.extObjAt
  simp only [k]

end t2

/-- `ptUnmapT2`'s message (the arm reads no register). -/
abbrev MsgT2 : WitMsg := ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

theorem absRr56 : AbsSlotA (richThA KB IB 1) (w1RrSlotA (53 + 1 + 2)) :=
  rich_absLift layA layK lay1 ⟨bwv RRn, rfl, Or.inl (by
    rw [show (w1RrSlotA (53 + 1 + 2)).2.length = 13 from length_bitsOfA (53 + 1 + 2) 13]; exact w1ThA_rr)⟩

/-- **`ptUnmapT2` end to end at the rich post-`schedule` state.** [P] the arch premises, with `ArchKeepsA` of the arch with
the one kernel table (its flushes keep the trivial root relation and `hw_access_flag` is the platform's). -/
theorem rich_ptUnmapT2_wit (ar : machine.Arch Unit) (hA : P0.ArchTotal (w1Ar ar)) (hM : MaxSpi (w1Ar ar))
    (hPl : ArchPlat (w1Ar ar)) (hn : hPl.ipa.val = 40) (K : ArchKeepsA (w1Ar ar) (fun _ _ => True))
    (hIpa : S2IpaE (w1Ar ar) ()) (r now mt sl : U64) (uw : U64 → U64)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ∃ (s3 : BS) (a3 : Unit) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      JStage3A bst (fun _ _ => True)
        { richWZA KB IB 1 with T2 := XSetsA.T2 (richWZA KB IB 1) \ {bwv T2n} }
        (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U Ac' w1Pp richTbS richLvS (IB : U64).val
        ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (Fl4ProofsA64.P3.Endp.w1SchedScCoreA IB) 1 (J5A bst)
        (J7A bst (J7R2A bst (w1Ar ar) hPl.ipa)) s3 a3 σ3 (richMA IB 1) := by
  have J := RP.rich_syscallA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) MsgT2 ar hPl.ipa h1 hsl hr hI hn
  have J0 := rich_jStage3EntryA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar hPl.ipa h1 hsl hr hI hn
  have c := cteV layA layK lay1 (j := 53 + 1 + 2) (by norm_num)
  obtain ⟨x, s3, a3, σ3, Ac', -, -, -, -, J3, -⟩ := JSyscallA.ptUnmapT2A (hA := hA) (hM := hM) (hPl := hPl)
    (J := J) (hfm := rfl) (K := K) (hnvm := hnvm2) (hTO := J.toJStage3A.tabS1) (hEO := J.toJStage3A.tabExt)
    (hK := J.toJStage3A.ksbAligned) (hT := J.toJStage3A.offAsE) (hIpa := hIpa) (length := 0#u64) (buf := 0#u64)
    (ex := extraV 0#u64) (cte := w1RrSlotA (53 + 1 + 2)) (hab := absRr56) (ptr := bwv T2n) (asid := 2#u64) (va := 0#u64)
    (hpT := rfl)
    (hcap := by rw [c.2.1]; exact cap2_new (k := 2) (by norm_num))
    (hf := by rw [c.2.1]; exact finalT2S2)
    (k := Fl4SpecA64.ExtRootKind.stage2) (hkR := kind2) (hkR1 := fun e => by cases e)
    (hno := fun y hy hne => by
      rw [c.2.1] at hne
      exact RP.hnoS2 (c0 := MsgT2) J0 y hy hne)
    (hcov := by rw [c.2.1]; exact slotCov2 (by norm_num))
    (hext := fun x hx hne => absurd (extra1 _ x hx hne) hne)
    (hSC := fun x hx hne => absurd (extra1 _ x hx hne) hne)
  exact ⟨s3, a3, σ3, Ac', J3⟩

end

end Fl4ProofsA64.P3.Wit
