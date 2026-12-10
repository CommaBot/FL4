import Fl4ProofsA64.P1.S1aActPst
import Fl4ProofsA64.P1.S1aCSched

/-!
P1 (aarch64, A64-P1 Wave-26 slot 4): **`SchedAct` through `awaken`** (the resume branch of `schedule`).

* **`sched.awaken_loop.schedAct`**: `SchedAct s → awaken_loop ⦃ SchedAct ⦄`, with the hypotheses of `sched.awaken_loop.sch`. Each round
  releases the head `h` of the release queue (`release_remove.schedAct`) and calls `possible_switch_to h`
  (`possible_switch_to.schedAct'`): at the resume action with a non-idle current thread, `SchedAct` says the current thread is out of
  the release queue while `h` is in it, so `h` is another thread.
* **`timer.remove.schedAct`**: `timer::remove` writes timer words only (`timer.remove.tw`), none of the five words `SchedAct` reads.
* **`timer.fire.schedAct`**, **`sched.awaken.schedAct`**: each round of `fire` is `timer::remove`, the bound notification's
  `send_signal` and the `REPROGRAM` write.

Premises: `hSig`, `send_signal` keeps `SchedAct` under the hypotheses of `notification.send_signal.dmd` (a hypothesis of `fire` and
`awaken`, to be instantiated at integration); [J] `RunVcpuInv`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64}

/-- **The release-queue loop of `awaken` keeps `SchedAct`** (also returns `.sch`'s post, for the caller). -/
theorem sched.awaken_loop.schedAct (s : S) (fuel : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (hs : SchedAct st s) :
    sched.awaken_loop st s fuel ⦃ s' => SchedAct st s' ∧ Post st T Cs Ω H Sg Ac s s' ∧ L.curW s' = L.curW s ⦄ := by
  unfold sched.awaken_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => SchedAct st x.1 ∧ Post st T Cs Ω H Sg Ac s x.1 ∧ L.curW x.1 = L.curW s)
  · rintro ⟨s1, fu⟩ ⟨hs1, ⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ec1⟩
    have hS1 := hS.fr f1
    dsimp only
    unfold sched.awaken_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨hs1, ⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ec1⟩
    step as ⟨fuel1, ef1⟩
    step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
    step with obj.node_get.spec as ⟨i1, ei1⟩
    step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
    split
    · exact (WP.spec_ok _).2 ⟨hs1, ⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ec1⟩
    rename_i hb
    step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
    step with sporadic.ready.spec as ⟨b1, eb1⟩
    split <;> try (exact (WP.spec_ok _).2 ⟨hs1, ⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ec1⟩)
    have hR := h1.release _ h1.cur
    have hhead : i1 = (L.relQ s1 (L.cpu s1)).head := by subst_vars; rfl
    have hne : i1 ≠ 0#u64 := by simpa [b_post] using hb
    have hmem : i1 ∈ R1 (L.cpu s1) := by
      rw [hhead, hR.head] at hne ⊢
      cases hR' : R1 (L.cpu s1) with
      | nil => rw [hR'] at hne; exact absurd rfl hne
      | cons x xs => simp
    have hT1 : i1 ∈ T := h1.memTR h1.cur hmem
    have hrel : (L.mem s1 (inqA i1) &&& sched.Q_RELEASE) ≠ 0#u64 :=
      (h1.released i1 hT1).2 (by rw [h1.inR _ h1.cur i1 hmem]; exact hmem)
    refine WP.spec_bind (WP.spec_and (sched.release_remove.sch s1 i1 Q1 R1 h1 hB1 hS1 hT1)
      (sched.release_remove.schedAct s1 i1 Q1 R1 h1 hS1 hT1 hs1)) ?_
    rintro s2 ⟨⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, ea2, ec2, hst2⟩, hs2⟩
    have hrun : Runnable (L.mem s2 (stA i1)) := by
      rw [hst2 i1 hT1]; exact h1.runR _ h1.cur i1 hmem
    have hta : L.mem s2 (scA i1) ≠ 0#u64 → L.mem s2 (scA i1) ∈ Ac := fun h0 => by
      rw [f2.sc i1 hT1] at h0 ⊢; exact hB1.sact i1 hT1 (Or.inr (Or.inl hrel)) h0
    have hside : L.actionW s2 = 0#u64 → L.idleW s2 ≠ L.curW s2 → L.curW s2 ≠ i1 := fun h0 hn e => by
      rw [ea2] at h0
      rw [f2.idle, ec2] at hn
      rw [ec2] at e
      exact hrel (e ▸ (hs1 h0 hn).2.2)
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.sch s2 i1 Q2 R2 h2 hB2 (hS1.fr f2) hT1 hrun hta)
      (sched.possible_switch_to.schedAct' s2 i1 Q2 R2 h2 hB2 (hS1.fr f2) hT1 hrun hta hs2 hside)) ?_
    rintro s3 ⟨⟨⟨hi3, hB3, f3⟩, ec3, -⟩, hs3⟩
    simp only [WP.spec_ok]
    exact ⟨hs3, ⟨hi3, hB3, f1.trans (f2.trans f3)⟩, ec3.trans (ec2.trans ec1), by omega⟩
  · exact ⟨hs, ⟨⟨Q, R, h⟩, hB, Fr.refl _ _⟩, rfl⟩

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs Ac : Set U64} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`timer::remove` keeps `SchedAct`.** -/
theorem timer.remove.schedAct {s : S} (t : U64) (h : BK s) (ht : t ∈ H.tcbs) (hs : SchedAct st s) :
    timer.remove st s t ⦃ s' => SchedAct st s' ⦄ := by
  have q := h.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ H.tcbs := q.curT
  have hI : TInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := h
  refine WP.spec_mono (timer.remove.tw s t hI ht) fun s' hh => ?_
  have w := hh.2
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 104 → o.val ≠ 112 →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 h1 h2 => by
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact TW.keep_node hI w ho h8 h1 h2
  have ea : L.actionW s' = L.actionW s := by
    unfold LawfulStore.actionW
    exact nd _ (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW
    exact nd _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega) (by rw [curth0]; omega)
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    exact nd _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega) (by rw [idle8]; omega)
  have fld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa (L.curW s) K) = L.mem s (wa (L.curW s) K) := fun K hK h8 hout => by
    refine w.mem_eq (field_aligned (q.tcbs _ hcT) hK h8) ?_
    rintro (⟨y, hy, K', hK1, hK2, e⟩ | ⟨c, hc, o, ho, e⟩)
    · exact field_ne (K1 := K) (K2 := K') (q.tcbs _ hcT) (q.tcbs y hy) hK (by omega) (fun _ => by omega) e
    · exact node_ne_field (q.nodes c hc) (by omega) hcT (q.tcbs _ hcT) hK e.symm
  refine hs.ofKey ?_
  simp only [ActKey, ea, ec, ei]
  rw [stA_eq, inqA_eq, fld 3328#u64 (by decide) (by decide) (by decide), fld 3592#u64 (by decide) (by decide) (by decide)]

set_option maxHeartbeats 8000000 in
/-- **`timer::fire` keeps `SchedAct`**, given that `send_signal` does (`hSig`). -/
theorem timer.fire.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hRV : RunVcpuInv st H.tcbs s)
    (hSig : ∀ (s : S) (a : A) (n badge : U64), (BK s) → n ∈ H.ntfns → H n = some .ntfn → SymL st H Cs s →
      ValidReplies st H s → (∀ y ∈ H.tcbs, Blocked (L.mem s (stA y)) → L.mem s (runVcpuA y) = 0#u64) →
      SchedAct st s → notification.send_signal st ar s a n badge ⦃ s' _ => SchedAct st s' ⦄)
    (hs : SchedAct st s) :
    timer.fire st ar s a ⦃ s' _ => SchedAct st s' ∧ (BK s') ⦄ := by
  unfold timer.fire
  refine WP.spec_bind (L.cur_cpu_spec s) fun c _ => ?_
  refine WP.spec_bind (obj.node_get.spec s c _) fun now _ => ?_
  unfold timer.fire_loop
  apply loop.spec_decr_nat (measure := fun x => 32 - x.2.2.val)
    (inv := fun x => SchedAct st x.1 ∧ (BK x.1) ∧ SymL st H Cs x.1 ∧ ValidReplies st H x.1 ∧
      RunVcpuInv st H.tcbs x.1)
  · rintro ⟨s1, a1, i1⟩ ⟨hs1, h1, Y1, V1, r1⟩
    simp only at hs1 h1 Y1 V1 r1
    unfold timer.fire_loop.body
    dsimp only
    split
    · rename_i hi
      have hi32 : i1.val < 32 := by simpa using hi
      step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
      step with obj.node_get.spec as ⟨t, et⟩
      step with obj.Tcb.is_null.spec as ⟨b, eb⟩
      split
      · exact (WP.spec_ok _).2 ⟨hs1, h1⟩
      rename_i hb
      have ht0 : t ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      obtain ⟨⟨Q1, R1, h1q⟩, -, hX1, -, -⟩ := id h1
      have htT : t ∈ H.tcbs := by
        have := hX1.2.2.tm.min _ h1q.cur
        rw [← ec] at this; rw [← et] at this
        rcases this with e | e
        · exact absurd e ht0
        · exact e
      step with obj.Tcb.timer_deadline.val as ⟨d, ed⟩
      split
      · exact (WP.spec_ok _).2 ⟨hs1, h1⟩
      step with obj.Tcb.timer_badge.val as ⟨bd, ebd⟩
      refine WP.spec_bind (WP.spec_and (WP.spec_and (timer.remove.dmd 0#u64 t h1 h0 Y1 V1 htT)
        (timer.remove.rvi s1 t h1 r1 htT)) (timer.remove.schedAct t h1 htT hs1)) fun s2 hh2 => ?_
      obtain ⟨⟨⟨d2, b2⟩, r2⟩, hs2⟩ := hh2
      step with obj.Tcb.bound_ntfn.val as ⟨n, en⟩
      refine WP.spec_bind (Pₘ := fun r : S × A => SchedAct st r.1 ∧ (BK r.1) ∧ SymL st H Cs r.1 ∧
        ValidReplies st H r.1 ∧ RunVcpuInv st H.tcbs r.1) ?_ ?_
      · split
        · rename_i hn0
          have hn0' : L.mem s2 (boundA t) ≠ 0#u64 := by rw [← en]; exact bne_ne hn0
          have hn : n ∈ H.ntfns := by rw [en]; exact b2.2.2.1.2.2.bnd t htT hn0'
          have hH : H n = some .ntfn := hn
          refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
            (notification.send_signal.dmd hA a1 n bd b2 hn hH h0 d2.sym d2.vr (fun y hy hb => r2.blocked hy hb))
            (notification.send_signal.tinv0 hA s2 a1 n bd b2 hn hH r2))
            (notification.send_signal.rvi hA s2 a1 n bd b2 hn hH r2))
            (hSig s2 a1 n bd b2 hn hH d2.sym d2.vr (fun y hy hb => r2.blocked hy hb) hs2)) fun r hr => ?_
          obtain ⟨s3, a3⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          obtain ⟨⟨⟨d3, b3⟩, r3⟩, hs3⟩ := hr
          exact ⟨hs3, b3, d3.sym, d3.vr, r3⟩
        · exact (WP.spec_ok _).2 ⟨hs2, b2, d2.sym, d2.vr, r2⟩
      rintro ⟨s3, a3⟩ ⟨hs3, b3, Y3, V3, r3⟩
      simp only at hs3 b3 Y3 V3 r3
      try simp only [WP.uncurry'_pair]
      step with LawfulStore.cur_cpu_spec as ⟨c3, ec3⟩
      step with obj.node_set.spec as ⟨s4, es4⟩
      step as ⟨i4, ei4⟩
      try simp only [WP.spec_ok]
      subst es4 ec3
      have q3 := b3.1.choose_spec.choose_spec
      have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
      obtain ⟨d4, b4⟩ := nodeW_step 0#u64 b3 h0 Y3 V3 (by rw [rp]; unfold LowFree; omega)
        (by rw [rp]; omega) (by rw [rp]; omega)
        (writesIn_wr (nodeAt_aligned (q3.nodes _ q3.cur) (by rw [rp]; omega) (by rw [rp])))
      exact ⟨hs3.wrReprogram q3.tcbs q3.curT (q3.nodes _ q3.cur) (q3.nodes _ q3.cur), b4, d4.sym, d4.vr,
        reprogram.rvi b3 r3, by omega⟩
    · exact (WP.spec_ok _).2 ⟨hs1, h1⟩
  · exact ⟨hs, h, Y, VR, hRV⟩

/-- **`awaken` keeps `SchedAct`**, given that `send_signal` does (`hSig`). -/
theorem sched.awaken.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hRV : RunVcpuInv st H.tcbs s)
    (hSig : ∀ (s : S) (a : A) (n badge : U64), (BK s) → n ∈ H.ntfns → H n = some .ntfn → SymL st H Cs s →
      ValidReplies st H s → (∀ y ∈ H.tcbs, Blocked (L.mem s (stA y)) → L.mem s (runVcpuA y) = 0#u64) →
      SchedAct st s → notification.send_signal st ar s a n badge ⦃ s' _ => SchedAct st s' ⦄)
    (hs : SchedAct st s) :
    sched.awaken st ar s a ⦃ s' _ => SchedAct st s' ⦄ := by
  unfold sched.awaken
  refine WP.spec_bind (timer.fire.schedAct hA a h h0 Y VR hRV hSig hs) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨hs1, b1⟩ := hh
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hSg⟩ := id b1
  refine WP.spec_bind (sched.awaken_loop.schedAct s1 _ Q R q hB hSg hs1) fun s2 W2 => ?_
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact W2.1

end Fl4ProofsA64.P1.W7.R.ST
