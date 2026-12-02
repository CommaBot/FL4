/-
P3 (AArch64): the views of `sched.restart`'s first steps.

* **`isStopped_eqA`**: `sched.is_stopped` is the spec's `¬runnable ∧ ¬idle` test, from `StEqA`.
* **`restartStateIpcA`**: `set_thread_state t TS_RESTART` of a thread with no pending IPC keeps the
  endpoint and notification relations and the reply stack (the `Restart` twin of
  `suspendInactiveIpcA`).

No named premise.
-/
import Fl4ProofsA64.P3.TcbSuspendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **`is_stopped` is the spec's stopped test** (module docstring). -/
theorem isStopped_eqA {s : S} {σ : State Unit} {T : Set U64} (hst : StEqA T (L.mem s) σ) {t : U64}
    (ht : t ∈ T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    ∃ b, sched.is_stopped st s t = ok b ∧
      (b = true ↔ (¬runnable x.tcbState = true ∧ ¬idle x.tcbState)) := by
  have hw : (L.mem s (stA t)).val = tsCodeA x.tcbState := hst t ht x hk
  have hread := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)
  have c0 : sched.TS_INACTIVE.val = 0 := by unfold sched.TS_INACTIVE; rfl
  have c3 : sched.TS_BLOCKED_ON_RECV.val = 3 := by unfold sched.TS_BLOCKED_ON_RECV; rfl
  have c4 : sched.TS_BLOCKED_ON_SEND.val = 4 := by unfold sched.TS_BLOCKED_ON_SEND; rfl
  have c5 : sched.TS_BLOCKED_ON_REPLY.val = 5 := by unfold sched.TS_BLOCKED_ON_REPLY; rfl
  have c6 : sched.TS_BLOCKED_ON_NTFN.val = 6 := by unfold sched.TS_BLOCKED_ON_NTFN; rfl
  have v : ∀ w k : U64, w = k ↔ w.val = k.val := fun w k => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  unfold sched.is_stopped sched.is_blocked
  rw [hread]
  simp only [bind_ok]
  generalize L.mem s (stA t) = w at hw ⊢
  simp only [v w, c0, c3, c4, c5, c6, hw]
  rcases hts : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨e⟩ <;>
    first
    | (simp [tsCodeA, runnable, idle]; done)
    | (cases e; simp [tsCodeA, runnable, idle, ExtThreadState.runnable]; done)

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- `set_thread_state t Restart` keeps the endpoint and notification relations and the reply
stack, for a thread with no pending IPC. -/
theorem restartStateIpcA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {p0 : ObjRef}
    {stack : U64 → List U64} (H : SchedSRB st { Z with Q := Q, R := RR } m κ s σ p0)
    (hst : StEqA Z.T (L.mem s) σ)
    (RN : NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hfree : IpcFreeA x.tcbState) :
    sched.set_thread_state st s t sched.TS_RESTART ⦃ s' =>
      NtfnStateRel N Z.T (L.mem s') (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) ∧
      EpStateRel Z.T E R Bf (L.mem s') (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) ∧
      ReplyStackRelA (L.mem s') R Z.C
        (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) (scNameA m) stack ⦄ := by
  have PE := hP.e
  have hta := PE.tcb t ht
  have hcode : (L.mem s (stA t)).val = tsCode x.tcbState := (HE.at_tcb ht hk).st
  obtain ⟨f1, f2, f3, f4⟩ := hfree
  have h3 : (L.mem s (stA t)).val ≠ 3 := by
    rw [hcode]; intro h
    obtain ⟨e, r, d, h⟩ := tsCode_three h
    exact f2 _ _ _ h
  have h4 : (L.mem s (stA t)).val ≠ 4 := by
    rw [hcode]; intro h
    obtain ⟨e, d, h⟩ := tsCode_four h
    exact f1 _ _ h
  have h6 : (L.mem s (stA t)).val ≠ 6 := by
    rw [hcode]; intro h
    obtain ⟨n, h⟩ := tsCode_six' h
    exact f3 _ h
  have hqE := notqE_of_code HE h3 h4
  have hqN := notqN_of_code RN h6
  obtain ⟨E1, -, -⟩ := write_state_rel PE s σ HE ht hk hqE .restart (by decide) sched.TS_RESTART
    (by unfold sched.TS_RESTART; rfl)
  obtain ⟨hw, hoth⟩ := twr_wr (st := st) hP.n ht (K := 3328#u64) (Or.inl rfl) s sched.TS_RESTART
  rw [← stA_eq] at hw hoth
  have hx := RN.at_tcb ht hk
  have RN1 : NtfnStateRel N Z.T (L.mem (L.wr s (stA t) sched.TS_RESTART))
      (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) := by
    refine RN.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hqN) ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wr_eq (foot_st hP.n ht).1]; unfold sched.TS_RESTART; rfl
    · intro n hn; cases hn
    · show (L.mem _ (badgeRegA t)).bv = badgeOf x
      rw [badgeRegA_eq, hoth _ (by simp) (by simp) (by simp), ← badgeRegA_eq]; exact hx.badge
    · show (L.mem _ (prioA t)).val = x.tcbPriority.toNat
      rw [prioA_eq', hoth _ (by simp) (by simp) (by simp), ← prioA_eq']; exact hx.prio
  have hal : Aligned (stA t) := (foot_st hP.n ht).1
  have w1 : WritesIn st s (L.wr s (stA t) sched.TS_RESTART) (· = stA t) := writesIn_wr hal
  have hsv : (stA t).val = t.val + 3328 := val_st (hP.n.tcb t ht)
  have HS1 : ReplyStackRelA (L.mem (L.wr s (stA t) sched.TS_RESTART)) R Z.C
      (updK σ (specPtr t) (.tcb { x with tcbState := .restart })) (scNameA m) stack := by
    refine HS.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, ?_, rfl⟩) (fun d _ y hy => ⟨y, ?_, rfl⟩)
    · have n := replyNextPlaceA (Z := Z) PE hd
      have p := replyPrevPlaceA (Z := Z) PE hd
      have := PE.rt d hd t ht
      exact ⟨w1.mem_eq n.1 (fun e => by have := congrArg UScalar.val e; omega),
        w1.mem_eq p.1 (fun e => by have := congrArg UScalar.val e; omega)⟩
    · rw [updK_kheap, Function.update_of_ne (fun e => by rw [e, hk] at hy; cases hy)]; exact hy
    · by_cases e : specPtr d = specPtr t
      · rw [e, updK_kheap, Function.update_self] at hy; cases hy
      · rw [updK_kheap, Function.update_of_ne e] at hy; exact hy
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t sched.TS_RESTART) ?_
  intro s1 hs1
  subst hs1
  refine WP.spec_mono (schedule_tcb_act (st := st) (L.wr s (stA t) sched.TS_RESTART) t) ?_
  intro s' h
  have hσk : (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)).kheap =
      (updK σ (specPtr t) (.tcb { x with tcbState := .restart })).kheap := by
    unfold stsActA
    split <;> rfl
  have KN : Notif.KView (updK σ (specPtr t) (.tcb { x with tcbState := .restart }))
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) :=
    Notif.KView.stsAct _ _
  have KE : Endp.KView (updK σ (specPtr t) (.tcb { x with tcbState := .restart }))
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) :=
    KView.stsAct' _ _
  have HS2 : ReplyStackRelA (L.mem (L.wr s (stA t) sched.TS_RESTART)) R Z.C
      (stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .restart })) (specPtr t)) (scNameA m) stack :=
    HS1.frame (fun _ _ => ⟨rfl, rfl⟩) (fun c _ y k hy => ⟨y, k, by rw [hσk]; exact hy, rfl⟩)
      (fun d _ y hy => ⟨y, by rw [hσk] at hy; exact hy, rfl⟩)
  rcases h with rfl | rfl
  · exact ⟨RN1.frame hP.n (fun _ _ _ => rfl) KN, E1.frame PE (fun _ _ _ => rfl) KE, HS2⟩
  · obtain ⟨s2, hs2⟩ : ∃ s2, s2 = L.wr s (stA t) sched.TS_RESTART := ⟨_, rfl⟩
    have hA : actA (L := L) s2 = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
      show L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = _
      rw [hs2, nodeAt_of_ksb w1.1, w1.2.1]
    have hAal : Aligned (actA (L := L) s2) := by
      rw [hA]
      exact nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])
    rw [← hs2] at RN1 E1 HS2 ⊢
    have w2 := writesIn_wr (st := st) (s := s2) (v := sched.ACTION_CHOOSE_NEW) hAal
    have hn := H.node_in H.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    -- the action word is outside every object
    have off : ∀ (p b : U64) (k : ObjKindA), Z.th p = some k → k ≠ .cnode 0 → p.val ≤ b.val →
        b.val < p.val + k.size → b ≠ actA (L := L) s2 := by
      intro p b k hp hne hlo hhi e
      have hK := H.place.ks p k hp (fun irq => hne (H.place.irqK hp irq))
      rw [e, hA] at hlo hhi
      omega
    refine ⟨RN1.frame hP.n (fun b hb hf => w2.mem_eq hb fun e => ?_) KN,
      E1.frame PE (fun b hb hf => w2.mem_eq hb fun e => ?_) KE,
      HS2.frame (fun d hd => ?_) (fun c _ y k hy => ⟨y, k, hy, rfl⟩) (fun d _ y hy => ⟨y, hy, rfl⟩)⟩
    · rcases hf with ⟨n, hnN, g1, g2⟩ | ⟨u, hu, hf⟩
      · exact off n b _ (P.notification n hnN) (by intro h; cases h) g1 (by change b.val < n.val + 64; omega) e
      · have hua := hP.n.tcb u hu
        have hval : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨
            b.val = u.val + 3448 ∨ b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
          rcases hf with h | h | h | h | h | h <;>
            rw [h] <;>
            simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
              Notif.prevEp_eq] <;>
            rw [Notif.tfield_val hua] <;> simp
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) (by omega) (by change b.val < u.val + 4096; omega) e
    · rcases hf with ⟨ep, hep, g⟩ | ⟨r, hr, g⟩ | ⟨u, hu, g | g⟩ | g
      · exact off ep b _ (P.endpoint ep hep) (by intro h; cases h) (by omega)
          (by change b.val < ep.val + 16; omega) e
      · exact off r b _ (P.reply r hr) (by intro h; cases h) (by omega)
          (by change b.val < r.val + 32; omega) e
      · have g1 := g.1
        have g2 := g.2
        unfold TOffN at g2
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) g1 (by change b.val < u.val + 4096; omega) e
      · unfold TL at g
        exact off u b _ ((H.thT u).2 hu) (by intro h; cases h) (by omega)
          (by change b.val < u.val + 4096; omega) e
      · obtain ⟨p, len, hp, g1, g2⟩ := P.buffer b g
        exact off p b _ hp (by intro h; cases h) g1 g2 e
    · have n := replyNextPlaceA (Z := Z) PE hd
      have p := replyPrevPlaceA (Z := Z) PE hd
      exact ⟨w2.mem_eq n.1 (off d _ _ (P.reply d hd) (by intro h; cases h) (by omega)
          (by change _ < d.val + 32; omega)),
        w2.mem_eq p.1 (off d _ _ (P.reply d hd) (by intro h; cases h) (by omega)
          (by change _ < d.val + 32; omega))⟩

end

end

end Fl4ProofsA64.P3.Endp
