import Fl4ProofsA64.P3.S1aMainSeg7
import Fl4ProofsA64.P3.S1aMainUsrApart

/-!
P3 (aarch64, W36 slot 5): **the user step of step 7 (`Usr7`)**: the mapped IPC page and the one word the step writes (the prefix's `FAULT_IP`).
* `usr7_of`: the same facts as `usr6_of`;
* `usr7_of_step3`: from the step-3 record `tcbG g H' q t`, with `HeapOK` / `SlotPlaced` read off the exit state;
* `step3_usr_facts`: the record facts those lemmas (and `usrApart_of`) ask, from `MainOldY2Post` and `Step3PostG`.
Premises: hypotheses only. No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "RT" => (bwv RTb)

theorem usr7_of {g1 : S1aG BS} {p : MainP} {z : BS} (hok : HeapOK g1.H) (hsp : SlotPlaced g1.H g1.OS)
    (hr : g1.H p.r = some .tcb) (hT : TcbAddr p.r) (hH : g1.H (bwv IPb) = some (.other 12))
    (hsl : slotIdx RT 2#u64 ∈ g1.OS)
    (hc : capA bst z (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 0#u64) : Usr7 g1 p z := by
  refine { page := ?_, os := ?_ }
  · refine ⟨⟨bwv IPb, slotIdx RT 2#u64, .Small, 3#u64, false, false, 0#u64, 0#u64, 12#u64, hH, hsl, hc, rfl, by simp, ?_⟩⟩
    intro q hq
    exact absurd hq List.not_mem_nil
  · intro b hb
    have key : p.r.val + 224 ≤ b.val ∧ b.val < p.r.val + 4096 := by
      rcases hb with ⟨q, hq, -⟩ | ⟨q, hq, -⟩ | e
      · exact absurd hq List.not_mem_nil
      · exact absurd hq List.not_mem_nil
      · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
        have := congrArg UScalar.val e
        omega
    exact os_apart_tcb hok hsp hr key.1 key.2

theorem usr7_of_step3 {g g1 : S1aG BS} {H' : Heap} {q z : BS} {t : U64} {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64}
    {ia ie : Nat} {K : capability.Cap → Prop} {sl : U64} (hg : g1 = tcbG g H' q t) (hOS : g.OS = w1OS KB IB 1)
    (hIP : g.H (bwv IPb) = some (.other 12)) (hheap : ∀ x, x ≠ t → g1.H x = g.H x) (ht : UTb + 128 ≤ t.val)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty z)
    (R : RunCtx bst g1.H.tcbs (bwv RTb) (bwv SCb) (bwv RRb) (bwv IPb) z) :
    Usr7 g1 (mainBootP t sl) z := by
  have h := heap_slots_of_exit exit
  exact usr7_of h.1 h.2 R.inT R.taddr (ipbPage_step3 hheap hIP ht) (slot2_step3 hg hOS) R.ibcap

/-- **The five facts `usrApart_of` / `usr6_of_step3` / `usr7_of_step3` ask of the step-3 record**, from `main_run_3_of`'s
`MainOldY2Post` (record `g` after step 2) and `Step3PostG` (record `g3` after step 3). -/
theorem step3_usr_facts {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {n : U64} {a0 : Wit2.WA} {Pp : Set U64}
    {H0 : Heap} {OS1 : Set U64} {q0 : BS} {aligned nt us win : U64} {g : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : Wit2.WA} {y2 : BS} {a4 : Wit2.WA}
    (P : MainOldY2Post r mt sl uw Re bits n a0 Pp H0 OS1 q0 aligned nt us win g res s' a' a1 a2 y2 a4)
    {Kt : Set U64} {Re3 KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g3 : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c sc cn ib t : U64} {cf : Tcb3Cfg} {s y : BS} {b b' : Wit2.WA}
    {q : BS} {H' : Heap} {b1 bd : Wit2.WA}
    (S : Step3PostG Kt Re3 KLv n0 ia ie K g g3 extra slot c sc cn ib (bwv UTb) 128#u64 t cf s y b b' q H' b1 bd) :
    g3 = tcbG g H' q t ∧ g.OS = w1OS KB IB 1 ∧ g.Uq = w1Ub ∧ g.H (bwv IPb) = some (.other 12) ∧
      (∀ x, x ≠ t → g3.H x = g.H x) ∧ UTb + 128 ≤ t.val := by
  obtain ⟨hOS, hUq, hIP⟩ := usrFacts_y2 P
  obtain ⟨⟨-, -, -, -, p3⟩, -, -, hg⟩ := S
  have h := p3.addr.2.1
  rw [vUT] at h
  exact ⟨hg, hOS, hUq, hIP, p3.heap.2.2, by simpa using h⟩

end

end Fl4ProofsA64.P3.Wit
