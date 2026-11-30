/-
# P1 (AArch64): helpers of the ReplyRecv footprint chain (line a64lr)

Single-declaration ports, each naming its x86_64 source, of the helpers the generated `P1/FastRRFoot.lean`
(x86_64 `P1/FastRRFoot.lean`) takes from x86_64 `P1/FastFaultInv.lean` and `P1/FastFinInv.lean`. Those two
modules are the fault fast path's (their AArch64 bodies differ: `set_mrs_fault`, `lookup_ipc_buffer`,
`set_fault`), and `port_p2_a64.py`'s `drop` cannot split their multi-declaration paragraphs, so the ten
declarations the chain uses are re-checked here over `Fl4CoreA64` with x86_64's text:

* x86_64 `P1/FastFaultInv.lean`: `rTcbA_val0`, `tcbw_ne`, `rr_node_outside_sc` (x86_64 `node_outside_sc`;
  renamed, line P2-A64T declares `Fl4ProofsA64.P1.node_outside_sc` in `P2/FootTimerIrqPre.lean`);
* x86_64 `P1/FastFinInv.lean`: `is_hp_unfold`, `is_hp_of_le`, `le_of_is_hp` (`is_highest_prio` from the
  bitmap), `FinKeep` (what the general path keeps) and `FinKeep.tw`, `NoDue.agree`, `rel_head` (F4: the release head's SC).

The values `cur_domain_ok`, `here_facts`, … of x86_64 `FastFaultInv` are AArch64's `P2/AccessSched.lean`'s.
No premises.
-/
import Fl4ProofsA64.P1.FastFin
import Fl4ProofsA64.P1.QueueEntryGaps4
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T U : Set U64}

/-- The reply's `TCB` word's value (x86_64 `P1/FastFaultInv.lean`). -/
theorem rTcbA_val0 (r : U64) : (rTcbA r).val = r.val := by
  unfold rTcbA layout.reply.TCB
  have := r.hBounds
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] at this ⊢
  all_goals omega

/-- Two TCB words differ when their objects or their offsets differ (x86_64 `P1/FastFaultInv.lean`). -/
theorem tcbw_ne {y y' K K' : U64} (hy : TcbAddr y) (hy' : TcbAddr y') (hK : K.val < 4096) (hK' : K'.val < 4096)
    (h : y ≠ y' ∨ K.val ≠ K'.val) : core.num.U64.wrapping_add y K ≠ core.num.U64.wrapping_add y' K' := by
  intro e
  have e' := congrArg UScalar.val e
  rw [tcb_wadd_val hy hK, tcb_wadd_val hy' hK'] at e'
  have a1 := hy.align; have a2 := hy'.align
  rcases h with h | h
  · exact h (UScalar.eq_of_val_eq (by omega))
  · omega

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- A node word is outside every SC whose words are `Ω` words (x86_64 `node_outside_sc`,
`P1/FastFaultInv.lean`). -/
theorem rr_node_outside_sc {T Cs Ω : Set U64} {s : S} {sc : U64} {sb : Nat} {off : U64}
    (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs) (hΩ : ∀ a ∈ Ω, OutsideObjs st T Cs s a)
    (scW : ∀ b, Aligned b → InSC sc sb b → b ∈ Ω) (ho : off.val < 4288) (h8 : off.val % 8 = 0) :
    Outside (L.nodeAt s (L.cpu s) off) sc sb := by
  by_contra hc
  unfold Outside at hc
  have hm := scW _ (nodeAt_aligned hN ho h8) ⟨by omega, by omega⟩
  have := (hΩ _ hm).2.2 _ hcC
  rw [nodeAt_val hN ho] at this hc
  omega

/-! ## `is_highest_prio` from the bitmap (x86_64 `P1/FastFinInv.lean`) -/

theorem is_hp_unfold (s : S) (dom p : U64) : sched.is_highest_prio st s dom p =
    (if L.l1W s (L.cpu s) = 0#u64 then ok true else do let q ← sched.highest_prio st s dom; ok (p >= q)) := by
  unfold sched.is_highest_prio
  rw [bitmap_dom_one]; simp only [bind_ok]
  rw [L.cur_cpu_eq]; simp only [bind_ok]
  rw [eq_of_spec_fd l1_off_zero]; simp only [bind_ok]
  rw [eq_of_spec_fd (obj.node_get.spec (L := L) s _ _)]; simp only [bind_ok]
  rfl

/-- `is_highest_prio p` holds at any state whose bitmap marks no priority
above `p`. -/
theorem is_hp_of_le {T : Set U64} {Y : S} {NE : U64 → Prop} {p : U64} (dom : U64)
    (hN : NodePlaced st T Y (L.cpu Y)) (hB : BitmapOK st Y (L.cpu Y) NE)
    (hle : ∀ p' : U64, p'.val < 256 → NE p' → p'.val ≤ p.val) :
    sched.is_highest_prio st Y dom p = ok true := by
  rw [is_hp_unfold]
  by_cases h0 : L.l1W Y (L.cpu Y) = 0#u64
  · rw [if_pos h0]
  rw [if_neg h0]
  obtain ⟨q, hq, hq1, hq2, -⟩ := spec_ex_fd (sched.highest_prio.spec (T := T) Y dom NE hN hB h0)
  rw [hq]; simp only [bind_ok]
  have := hle q hq1 hq2
  congr 1
  simp only [ge_iff_le, decide_eq_true_eq]
  exact this

/-- An accepted `is_highest_prio p` bounds every priority the bitmap marks. -/
theorem le_of_is_hp {T : Set U64} {s : S} {NE : U64 → Prop} {dom p : U64}
    (hN : NodePlaced st T s (L.cpu s)) (hB : BitmapOK st s (L.cpu s) NE)
    (h : sched.is_highest_prio st s dom p = ok true) :
    ∀ p' : U64, p'.val < 256 → NE p' → p'.val ≤ p.val := by
  intro p' hp' hne
  have hl2 := (hB.l2 p' hp').2 hne
  have hw : L.l2W s (L.cpu s) (p'.val / 64) ≠ 0#u64 := (ne_zero_iff_bit _).2 ⟨_, by omega, hl2⟩
  have hl1b := (hB.l1 (p'.val / 64) (by omega)).2 ⟨by omega, hw⟩
  have hl1ne : L.l1W s (L.cpu s) ≠ 0#u64 := by
    intro e; rw [e] at hl1b; simp at hl1b
  obtain ⟨q, hq, hq1, -, hq3⟩ := spec_ex_fd (sched.highest_prio.spec (T := T) s dom NE hN hB hl1ne)
  rw [is_hp_unfold, if_neg hl1ne, hq] at h
  simp only [bind_ok] at h
  have hqp : q ≤ p := by
    have := ok_inj_ff h
    simpa using this
  have := hq3 p' hp' hne
  have hqp' : q.val ≤ p.val := hqp
  omega

/-- **What the general fault path keeps from the entry state `s` to `Y`**
(`s15` after `unblock_sporadic`, or `s15` with the action set): the node words
but `SCHED_ACTION` / `REPROGRAM`, the TCB words above the user context but the
state / reply / fault / Ep-link words, the `Ω` words but the reply's TCB word
and the handler's SC ring (x86_64 `P1/FastFinInv.lean`). -/
structure FinKeep (T Ω : Set U64) (s Y : S) (r dsc : U64) (sb : Nat) : Prop where
  ksb : L.ksb Y = L.ksb s
  cpu : L.cpu Y = L.cpu s
  node : ∀ off : U64, off.val < 4288 → off.val % 8 = 0 → off.val ≠ 16 → off.val ≠ 56 →
    L.mem Y (L.nodeAt s (L.cpu s) off) = L.mem s (L.nodeAt s (L.cpu s) off)
  tcb : ∀ y ∈ T, ∀ K : U64, 3328 < K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3360 → K.val ≠ 3376 →
    K.val ≠ 3384 → K.val ≠ 3392 → K.val ≠ 3400 → K.val ≠ 3496 → K.val ≠ 3504 →
    L.mem Y (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)
  omg : ∀ b ∈ Ω, b ≠ rTcbA r → ¬ InRing dsc sb b → L.mem Y b = L.mem s b

/-- `FinKeep`'s TCB clause at the offsets the scheduler reads (x86_64 `P1/FastFinInv.lean`). -/
theorem FinKeep.tw {T Ω : Set U64} {s Y : S} {r dsc : U64} {sb : Nat} (K : FinKeep (L := L) T Ω s Y r dsc sb)
    {y : U64} (hy : y ∈ T) (Kv : U64)
    (hK : Kv.val = 3432 ∨ Kv.val = 3448 ∨ Kv.val = 3464 ∨ Kv.val = 3480 ∨ Kv.val = 3488 ∨ Kv.val = 3520 ∨
      Kv.val = 3528 ∨ Kv.val = 3592) :
    L.mem Y (core.num.U64.wrapping_add y Kv) = L.mem s (core.num.U64.wrapping_add y Kv) :=
  K.tcb y hy Kv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)


/-- **`NoDue` only reads seven words** (x86_64 `P1/FastFinInv.lean`). -/
theorem NoDue.agree {s Y : S} (h : NoDue (L := L) s) (hk : L.ksb Y = L.ksb s) (hc : L.cpu Y = L.cpu s)
    (eTM : L.mem Y (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))
    (eCT : L.mem Y (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME))
    (eTD : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      L.mem Y (tdA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) =
        L.mem s (tdA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))))
    (eRH : L.mem Y (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))
    (eSC : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ≠ 0#u64 →
      L.mem Y (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))) =
        L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))
    (eHD : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ≠ 0#u64 →
      L.mem Y (headA (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))) =
        L.mem s (headA (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))))
    (eRT : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ≠ 0#u64 →
      L.mem Y (rtA (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))
        (L.rhead s (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)))))) =
      L.mem s (rtA (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))
        (L.rhead s (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))))))) :
    NoDue (L := L) Y := by
  have eN : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt s (L.cpu s) o := fun o => by rw [hc, nodeAt_of_ksb hk]
  obtain ⟨h1, h2⟩ := h
  unfold NoDue
  simp only [LawfulStore.curTime, LawfulStore.nodeA, LawfulStore.refill, LawfulStore.rhead] at h2 ⊢
  simp only [eN]
  rw [eTM, eCT, eRH]
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · by_cases h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64
      · exact Or.inl h0
      · right; rw [eTD h0]; exact h1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · by_cases h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64
      · exact Or.inl h0
      · right
        have e2 := eHD h0
        unfold LawfulStore.rhead at eRT
        rw [eSC h0, e2, eRT h0]; exact h2

/-- **The release queue's head is a TCB whose SC is well formed and lies
apart from the reply object and from the handler's SC** (F4: the handler is
not released, and an SC names its TCB back, `ScExtra0.bound`; x86_64 `P1/FastFinInv.lean`). -/
theorem rel_head {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {dest r : U64}
    (hSQ : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hX0 : ScExtra0 st T Cs Scs Nt s) (hO : ObjsOK st Ω Sg Rp Scs Nt Z s) (hr : r ∈ Rp)
    (hdT : dest ∈ T) (hsc : L.mem s (scA dest) ≠ 0#u64)
    (hnr : (L.mem s (inqA dest) &&& sched.Q_RELEASE) = 0#u64)
    (h0 : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ≠ 0#u64) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ∈ T ∧
      ∃ zc, RefillsWF st s (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)))) zc ∧
        ∀ b, Aligned b → InSC (L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)))) zc b →
          b ∈ Ω ∧ b ≠ rTcbA r ∧ ¬ InRing (L.mem s (scA dest)) (Z (L.mem s (scA dest))) b := by
  have hq := hSQ.release _ hSQ.cur
  have hhd : (R (L.cpu s)).headD 0#u64 = L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) := hq.head.symm
  have hmem : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) ∈ R (L.cpu s) := by
    rw [← hhd]
    cases e : R (L.cpu s) with
    | nil => rw [e] at hhd; exact absurd hhd.symm h0
    | cons x xs => simp
  have hrT := hq.mem _ hmem
  have haff := hSQ.inR _ hSQ.cur _ hmem
  have hrel := (hSQ.released _ hrT).2 (by rw [haff]; exact hmem)
  have hsc0 := hB.r _ hrT hrel
  have hact := hB.sact _ hrT (Or.inr (Or.inl hrel)) hsc0
  obtain ⟨hcS, hback, -⟩ := hX0.bound _ hrT hsc0
  have hdsc := (hX0.bound dest hdT hsc).1
  have hWF := (hS.all _ hcS).1 ((hS.act _ hcS).1 hact)
  refine ⟨hrT, _, hWF, fun b hb hin => ⟨hS.sub _ ((hS.all _ hcS).2.2 b hb hin), ?_, ?_⟩⟩
  · intro e
    have := hO.rpSc r hr _ hcS
    rw [e] at hin
    unfold InSC at hin; rw [rTcbA_val0] at hin; omega
  · intro hR
    have hne : L.mem s (scA (L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))) ≠ L.mem s (scA dest) := by
      intro e
      obtain ⟨-, hb2, -⟩ := hX0.bound dest hdT hsc
      rw [← e, hback] at hb2
      rw [hb2] at hrel; exact hrel hnr
    have := hO.scDisj _ hcS _ hdsc hne
    unfold InRing at hR; unfold InSC at hin; omega

end

end Fl4ProofsA64.P1
