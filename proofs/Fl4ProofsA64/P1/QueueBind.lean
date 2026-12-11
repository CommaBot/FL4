-- AArch64 port of Fl4Proofs.P1.QueueBind (proofs/scratch/a64/port.py): the x86_64 text, re-checked
-- over Fl4CoreA64. Edits beyond the renaming are marked `-- a64:`.
/-
P1: `bind_tcb` (seL4 `schedContext_bindTCB`) keeps `BlkOK`.  Its two writes
(the thread's `SC` field, then the SC's `TCB` word) leave the same words as
`donate`'s (in the other order), so `donate_pair` applies through `agree_all`.

a64: AArch64 `migrate_tcb` needs the migrated thread's `RUN_VCPU` word 0 (`RunVcpu`, `migrate_tail`), so
`bind_tcb.blk` takes `hrv` (caller-level, like `hrv0` in `QueueFinal`). `tcs_tail` takes it at its state `s1`
(`hrv1`) and carries it over `set_mcp` (a field write) and `set_priority` (`sched.set_priority.rv`, proved here).
`tcb.thread_control_sched.blk` takes it at entry (`hrv`) plus named premise **[J] `hinstR`**: the fault-handler
`install_tcb_cap` keeps the target's `RUN_VCPU` word. `install_tcb_cap` is *not* a cap-slot-only write: its
`cdt.delete` of the old fault-handler cap may finalise an endpoint (`cancel_all_ipc`: thread states, queue
words, the scheduler action). None of those writes `RUN_VCPU`, but the proof needs the `cdt.delete` /
finalise chain (x86_64 `QueueDelete`, not yet ported), so it is a premise here, separate from `hinst`.
-/
import Fl4ProofsA64.P1.QueueTcbInv
import Fl4ProofsA64.P1.RunVcpuKeep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}

/-- The invariants only read words: a state that agrees with one meeting them
on every aligned word (and on `ksb` and the CPU) meets them too. -/
theorem agree_all {X : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {d : U64} (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s)
    (hX : XInvW st T Cs Ω Sg Rp Scs Nt Z d s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s)
    (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s) (hm : ∀ b, Aligned b → L.mem s' b = L.mem s b) :
    SchedQueuesInvX st T Cs Ω H X s' Q R ∧ BoundInv st T Ac s' ∧ XInvW st T Cs Ω Sg Rp Scs Nt Z d s' ∧
      SCsOK st T Ω Sg Scs Z Ac s' ∧ SgOK st Ω Sg s' := by
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  have w : WritesIn st s s' (L.Free s Ω Cs) := ⟨hk, hc, fun b hb _ => hm b hb⟩
  have fa : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
    fun y hy K hK hK8 => hm _ (field_aligned (hT y hy) hK hK8)
  have f : Fr st T Sg s s' := by
    refine ⟨hk, hc, fun b hb => hm b (h.omega _ (hSg.sub b hb)).1, fun y hy => by
        rw [scA_eq]; exact fa y hy _ (by simp) (by simp), ?_,
      fun y hy => fa y hy _ (by simp) (by simp), fun y hy => by rw [stA_eq]; exact fa y hy _ (by simp) (by simp),
      fun y hy => fa y hy _ (by simp) (by simp), fun y hy K h1 h2 h3 => fa y hy K (by omega) h3,
      fun c hc' o ho => hm _ (nodeAt_aligned hc' (by omega) (by omega)),
      fun y hy => fa y hy _ (by simp) (by simp), ?_, fun y hy => fa y hy _ (by simp) (by simp)⟩
    rotate_right
    · unfold LawfulStore.idleW; rw [hc, nodeAt_of_ksb hk]
      exact hm _ (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    unfold LawfulStore.cscW LawfulStore.nodeA LawfulStore.nodeAt
    rw [hk, hc]
    exact hm _ (by
      have := nodeAt_aligned hN (off := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])
        (by simp [layout.node.CUR_SC])
      exact this)
  exact ⟨inv_of_free h w, hB.free h w, hX.fr f, hS.fr f, hSg.fr f⟩

/-- `bind_tcb`'s two writes agree with `donate_pair`'s. -/
theorem bind_swap {s : S} {sc t : U64} (ha : Aligned (scA t)) (hb : Aligned (scTcbA sc))
    (hne : (scA t).val ≠ (scTcbA sc).val) (b : U64) (hb' : Aligned b) :
    L.mem (L.wr (L.wr s (scA t) sc) (scTcbA sc) t) b = L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) b := by
  rw [L.mem_wr_val hb hb', L.mem_wr_val ha hb', L.mem_wr_val ha hb', L.mem_wr_val hb hb']
  split_ifs with h1 h2 <;> first | rfl | omega

/-- **`migrate_tcb`'s footprint keeps the node's `CUR_THREAD` and `IDLE_THREAD` words and every `IN_QUEUES` field**
(it writes the thread's affinity and debug-list words only). -/
theorem migrate_keep_ci {s s' : S} {t : U64} (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (hc : L.cpu s ∈ Cs) (ht : t ∈ T) (hw : WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b)) :
    L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧ ∀ y ∈ T, L.mem s' (inqA y) = L.mem s (inqA y) := by
  have hnd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 h88 => by
    rw [hw.2.1, nodeAt_of_ksb hw.1]
    refine hw.mem_eq (nodeAt_aligned (hN _ hc) ho h8) ?_
    rintro (h | h)
    · exact node_ne_field (hN _ hc) ho ht (hT t ht) (K := 3520#u64) (by simp) (h.trans (affA_eq t))
    · exact notDbgW_node hT hN hc ho h88 h
  refine ⟨by unfold LawfulStore.curW; exact hnd _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega),
    by unfold LawfulStore.idleW; exact hnd _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega),
    fun y hy => ?_⟩
  rw [inqA_eq]
  refine hw.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) ?_
  rintro (h | h)
  · exact field_ne (K2 := 3520#u64) (hT y hy) (hT t ht) (by simp) (by simp) (fun _ => by simp) (h.trans (affA_eq t))
  · exact notDbgW_field hT hN hy (by simp) ⟨by simp, by simp⟩ h

/-- **`bind_tcb` up to the sporadic unblock check, with a free tail `K`** (the two writes, `migrate_tcb`, the
conditional `unblock_check`): the middle state `s4` is `BlkOK`, the thread's `SC` is `sc`, and the scheduler's
`SCHED_ACTION`, `CUR_THREAD`, `IDLE_THREAD` words and the current thread's `STATE` and `IN_QUEUES` words are as in `s`.
The tail `K` (`resume` and the enqueue) is any continuation proved from those facts (Rule-R split of
`schedcontext.bind_tcb.blk`; no premises). -/
theorem schedcontext.bind_tcb.pre {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) (hsc : sc ∈ Scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac)
    (hrv : L.mem s (runVcpuA t) = 0#u64)
    (K : S → A → Result (S × A)) (P : S × A → Prop)
    (hK : ∀ (s4 : S) (a1 : A), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4 → L.mem s4 (scA t) = sc →
      L.actionW s4 = L.actionW s → L.curW s4 = L.curW s → L.idleW s4 = L.idleW s →
      L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) → L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) →
      K s4 a1 ⦃ r => P r ⦄) :
    (do
      let s1 ← obj.Tcb.set_sc st t s sc
      let s2 ← obj.Sc.set_tcb st sc s1 t
      let i ← obj.Sc.cpu st sc s2
      let (s3, a1) ← smp.migrate_tcb st ar s2 a t i
      let b ← sporadic.sc_sporadic st s3 sc
      let s4 ←
        if b then
          do
          let b1 ← sporadic.sc_active st s3 sc
          if b1 then
            let s5 ← sched.cur_sc st s3
            let b2 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc s5
            if b2 then sporadic.unblock_check st s3 sc else ok s3
          else ok s3
        else ok s3
      K s4 a1) ⦃ r => P r ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hT := h0.tcbs
  have hta := hT t ht
  have hO := hX.1
  have hv0 := sc_facts hO hsc
  have hm : scTcbA sc ∈ Ω := hSg.sub _ (hO.fixW sc hsc).1
  have ho := h0.omega _ hm
  -- facts about `t` and `sc` before
  have htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by
    by_contra hq; exact hB.q t ht hq ht0
  have htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hq; exact hB.r t ht hq ht0
  have hna : L.actionW s ≠ t := fun e => hB.act (e ▸ ht) (by rw [e]; exact ht0)
  have hnb : ∀ y ∈ T, L.mem s (scA y) ≠ sc := fun y hy e => by
    obtain ⟨-, h2, -⟩ := hX.2.2.bound y hy (by rw [e]; exact hsc0)
    rw [e, hc0] at h2; exact (hT y hy).ne0 (by rw [← h2]; rfl)
  have hdisj : sc ≠ L.cscW s → ∀ b, InSC sc (Z sc) b → Outside b (L.cscW s) (Z (L.cscW s)) := by
    intro hne b hb
    have := hO.scDisj sc hsc _ hX.2.2.cur hne
    unfold Outside; unfold InSC at hb; omega
  have hcore := hX.2.2.core sc hsc
  have hsA : Sch st s t → sc ∈ Ac := by
    rintro (e | e | e | e | ⟨e1, e2⟩ | e)
    · exact absurd htq e
    · exact absurd htr e
    · exact absurd e hna
    · exact absurd (by rw [e]; exact ht0) hB.idle
    · exact absurd (by rw [e2]; exact ht0) (hB.resume e1)
    · exact hbA e
  -- the two writes
  step with obj.Tcb.set_sc.wr as ⟨s1, e1⟩
  step with obj.Sc.set_tcb.wr as ⟨s2, e2⟩
  subst e1 e2
  obtain ⟨p8, pB, pX, pS, pSg, -, pfl, pcore, psc, ptc, pact⟩ :=
    donate_pair h0 hB hX.x0 hX.2.2.tsc.x hX.2.2.aff ht0 hS hSg ht hsc hsc0 hnb hcore hdisj hsA
      (fun e => hB.idle (by rw [e]; exact ht0))
  have hsw := bind_swap (L := L) (s := s) (scA_aligned hta) ho.1
    (fun e => out_ne_field (K := 3464#u64) ho ht hta (by simp) e)
  obtain ⟨h2, hB2, hX2, hS2, hSg2⟩ := agree_all p8 pB pX pS pSg (by simp) (by simp) hsw
  set s2 := L.wr (L.wr s (scA t) sc) (scTcbA sc) t with hs2
  have fl2 : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 3464) →
      L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
    fun y hy K hK hK8 hne => (hsw _ (field_aligned (hT y hy) hK hK8)).trans (pfl y hy K hK hK8 hne)
  have sc2 : L.mem s2 (scA t) = sc := (hsw _ (scA_aligned hta)).trans psc
  have core2 : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    (hsw _ (h0.omega _ ((objs_omega hO hSg.sub).2 sc hsc).2.1).1).trans pcore
  have ea2 : L.actionW s2 = L.actionW s := by
    have e : L.actionW s2 = L.actionW (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) := by
      unfold LawfulStore.actionW
      rw [show L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION =
        L.nodeAt (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (L.cpu (L.wr (L.wr s (scTcbA sc) t) (scA t) sc))
          layout.node.SCHED_ACTION by simp [hs2, nodeAt_wr]]
      exact hsw _ (nodeAt_aligned (p8.nodes _ p8.cur) (by rw [act_val]; omega) (by rw [act_val]))
    rw [e, pact]
  have iq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact fl2 t ht _ (by simp) (by simp) (fun _ => by simp)
  have w2 : WritesIn st s s2 (fun b => b = scA t ∨ b = scTcbA sc) :=
    (writesIn_wr (v := sc) (scA_aligned hta)).trans (writesIn_wr (v := t) ho.1)
  have nd2 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho8 h8 => by
    rw [w2.2.1, nodeAt_of_ksb w2.1]
    refine w2.mem_eq (nodeAt_aligned (h0.nodes _ h0.cur) ho8 h8) ?_
    rintro (e | e)
    · exact node_ne_field (h0.nodes _ h0.cur) ho8 ht hta (K := 3464#u64) (by simp) (e.trans (scA_eq t))
    · exact out_ne_node (h0.omega _ hm) h0.cur (h0.nodes _ h0.cur) ho8 (congrArg UScalar.val e)
  have ec2 : L.curW s2 = L.curW s := by
    unfold LawfulStore.curW; exact nd2 _ (by rw [curth0]; omega) (by rw [curth0])
  have ei2 : L.idleW s2 = L.idleW s := by
    unfold LawfulStore.idleW; exact nd2 _ (by rw [idle8]; omega) (by rw [idle8])
  have hct : L.curW s ∈ T := h0.curT
  have stc2 : L.mem s2 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
    rw [stA_eq]; exact fl2 _ hct _ (by simp) (by simp) (fun _ => by simp)
  have iqc2 : L.mem s2 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
    rw [inqA_eq]; exact fl2 _ hct _ (by simp) (by simp) (fun _ => by simp)
  -- migration
  step with obj.Sc.cpu.spec as ⟨cpu, ecpu⟩
  have hc' : cpu ∈ Cs := by rw [ecpu, core2]; exact hcore
  have hrv2 : L.mem s2 (runVcpuA t) = 0#u64 := (fl2 t ht 3672#u64 (by simp) (by simp) (fun _ => by simp)).trans hrv
  refine WP.spec_bind (WP.spec_and (migrate_tail hA s2 a sc t cpu Q R h2 hB2 hX2 hS2 hSg2 ht (by rw [iq2]; exact htq)
    (by rw [iq2]; exact htr) hc' hsc (fun _ => by rw [sc2, ecpu]) hrv2)
    (smp.migrate_tcb.frame hA s2 a t cpu h2.tcbs h2.nodes
      ⟨hX2.1.2.2.tm.dn, hX2.1.2.2.tm.dp, hX2.1.2.2.tm.dh⟩ (h2.aff t ht) hc' ht hrv2)) ?_
  rintro ⟨s3, a1⟩ ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, st3, -, -, sc3, -, ea3⟩, mw3, -, -⟩
  try simp only [WP.uncurry'_pair]
  rw [sc2] at sc3
  obtain ⟨ec3, ei3, iq3⟩ := migrate_keep_ci h2.tcbs h2.nodes h2.cur ht mw3
  have ec3' : L.curW s3 = L.curW s := ec3.trans ec2
  have ei3' : L.idleW s3 = L.idleW s := ei3.trans ei2
  have stc3 : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (st3 _ hct).trans stc2
  have iqc3 : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := (iq3 _ hct).trans iqc2
  -- the sporadic unblock check
  step with sporadic.sc_sporadic.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun s4 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4 ∧ L.mem s4 (scA t) = sc ∧
      L.actionW s4 = L.actionW s ∧ L.curW s4 = L.curW s ∧ L.idleW s4 = L.idleW s ∧
      L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) ∧ L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s))) ?_ ?_
  · have ok3 : (ok s3 : Result S) ⦃ s4 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4 ∧ L.mem s4 (scA t) = sc ∧
      L.actionW s4 = L.actionW s ∧ L.curW s4 = L.curW s ∧ L.idleW s4 = L.idleW s ∧
      L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) ∧ L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) ⦄ :=
      (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, sc3, by rw [ea3, ea2], ec3', ei3', stc3, iqc3⟩
    split
    · step with sporadic.sc_active.val as ⟨b1, eb1⟩
      split
      · rename_i hb1
        step with sched.cur_sc.spec as ⟨c4, _⟩
        step with sc_ne.spec as ⟨b2⟩
        split
        · refine WP.spec_mono (sporadic.unblock_check.all s3 t sc h3 hB3 hX3 hS3 hSg3 ht sc3.symm hsc0
            ((hS3.act sc hsc).2 (eb1 hb1))) fun s4 hh => ?_
          obtain ⟨h4, hB4, hX4, hS4, hSg4, ea4, ec4, ei4, f4, -⟩ := hh
          exact ⟨⟨⟨Q3, R3, h4⟩, hB4, hX4, hS4, hSg4⟩, by rw [scA_eq, f4 t ht _ (by simp) (by simp), ← scA_eq]; exact sc3,
            by rw [ea4, ea3, ea2], by rw [ec4, ec3'], by rw [ei4, ei3'],
            by rw [stA_eq, f4 _ hct _ (by simp) (by simp), ← stA_eq]; exact stc3,
            by rw [inqA_eq, f4 _ hct _ (by simp) (by simp), ← inqA_eq]; exact iqc3⟩
        · exact ok3
      · exact ok3
    · exact ok3
  rintro s4 ⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩, sc4, ea4, ec4, ei4, stc4, iqc4⟩
  exact hK s4 a1 ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ sc4 ea4 ec4 ei4 stc4 iqc4

/-- seL4 `schedContext_bindTCB` of an SC bound to no thread and a thread with
no SC.  A thread with no SC is `Sch` only if blocked (on IPC, a notification
or a reply); then the SC must be active (the decode checks that a blocked
thread's SC is released). -/
theorem schedcontext.bind_tcb.blk {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) (hsc : sc ∈ Scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac)
    (hrv : L.mem s (runVcpuA t) = 0#u64) :  -- a64: `t` runs no VCPU (`migrate_tail`)
    schedcontext.bind_tcb st ar s a sc t ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ⦄ := by
  have hna : L.actionW s ≠ t := fun e => h.2.1.act (e ▸ ht) (by rw [e]; exact ht0)
  unfold schedcontext.bind_tcb
  refine schedcontext.bind_tcb.pre hA s a sc t h ht hsc hsc0 ht0 hc0 hbA hrv _ _ ?_
  rintro s4 a1 ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ sc4 ea4 - - - -
  -- resume
  have tc4 : L.mem s4 (scTcbA sc) = t := by
    have := (hX4.2.2.bound t ht (by rw [sc4]; exact hsc0)).2.1; rwa [sc4] at this
  refine WP.spec_bind (schedcontext.resume.all hA s4 a1 sc Q4 R4 h4 hB4 hX4 hSg4 hS4 fun _ _ => ?_) ?_
  · rw [tc4]
    exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 sc hsc).2.1, hX4.2.2.core sc hsc,
      by rw [ea4]; exact hna⟩
  rintro ⟨s5, a2⟩ ⟨Q5, R5, h5, hB5, hX5, hSg5, f5⟩
  have hS5 := hS4.fr f5
  try simp only [WP.uncurry'_pair]
  -- enqueue if schedulable
  step with sched.is_schedulable.spec' as ⟨b3, eb3⟩
  split
  · rename_i hb3
    obtain ⟨hrun, hbd, hrl, hrm⟩ := eb3 hb3
    have hA5 : L.mem s5 (scA t) ∈ Ac := (hS5.act _ (hX5.2.2.bound t ht hbd).1).2 hrm
    refine WP.spec_bind (sched.enqueue.sch s5 t Q5 R5 h5 hB5 hSg5 ht (fun _ => hrl) (fun _ => hrun)
      (fun _ => hbd) (fun _ => hA5)) ?_
    rintro s6 ⟨⟨⟨Q6, R6, h6⟩, hB6, f6⟩, -, -, -⟩
    refine WP.spec_bind (sched.reschedule_required.sch s6 Q6 R6 h6 hB6 (hSg5.fr f6)) ?_
    rintro s7 ⟨⟨⟨Q7, R7, h7⟩, hB7, f7⟩, -, -, -⟩
    exact (WP.spec_ok _).2 ⟨⟨Q7, R7, h7⟩, hB7, (hX5.fr f6).fr f7, (hS5.fr f6).fr f7, (hSg5.fr f6).fr f7⟩
  · exact (WP.spec_ok _).2 ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩

theorem cur_wr_field {s : S} {t K v : U64} (hN : NodePlaced st T s (L.cpu s)) (ht : t ∈ T) (hta : TcbAddr t)
    (hK : K.val < 4096) (hK8 : K.val % 8 = 0) :
    L.curW (L.wr s (core.num.U64.wrapping_add t K) v) = L.curW s := by
  unfold LawfulStore.curW
  simp only [LawfulStore.cpu_wr, nodeAt_wr]
  exact L.mem_wr_ne (field_aligned hta hK hK8) (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
    (fun e => node_ne_field hN (by rw [curth0]; omega) ht hta hK (UScalar.eq_of_val_eq e).symm)

/-! ## a64: `set_priority` keeps every `RUN_VCPU` word -/

theorem sched.reschedule_required.rv0 {X : Set U64} (s : S) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) :
    sched.reschedule_required st s ⦃ s' => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  unfold sched.reschedule_required
  step with sched.action.spec as ⟨act, act_post⟩
  refine WP.spec_bind (Pₘ := fun s1 => L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
      ∀ y ∈ T, L.mem s1 (runVcpuA y) = L.mem s (runVcpuA y)) ?_ ?_
  · split
    · split
      · rename_i h1 h2
        have hT : act ∈ T := by
          rcases h.action with e | e | e
          · rw [← act_post] at e; exfalso; rw [e, resume_val] at h1; simp at h1
          · rw [← act_post] at e; exfalso; rw [e, choose_val] at h2; simp at h2
          · rw [← act_post] at e; exact e
        step with sched.is_schedulable.spec as ⟨b, hb⟩
        split
        · have hc := h.aff act hT
          have hp := h.prio act hT
          refine WP.spec_mono (sched.enqueue.foot s act _ h.tcbs hT hp (h.nodes _ hc) (h.nodes _ h.cur)
            ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ hT h0 hc hp)) fun s1 hh => ?_
          have hW : ∀ w ∈ act :: Q (L.mem s (affA act)) (L.mem s (prioA act)), w ∈ T := by
            intro w hw; rcases List.mem_cons.1 hw with rfl | hw
            · exact hT
            · exact h.memT hc hp hw
          exact ⟨hh.1.1, hh.1.2.1, fun y hy => field_qfoot h.tcbs hW (h.nodes _ hc) (h.nodes _ h.cur) hT hh.1 hy
            (K := 3672#u64) (by simp) (by simp) (by simp) (fun _ => by simp)⟩
        · exact (WP.spec_ok _).2 ⟨rfl, rfl, fun _ _ => rfl⟩
      · exact (WP.spec_ok _).2 ⟨rfl, rfl, fun _ _ => rfl⟩
    · exact (WP.spec_ok _).2 ⟨rfl, rfl, fun _ _ => rfl⟩
  · rintro s1 ⟨k1, c1, e1⟩
    refine WP.spec_mono (sched.set_action.spec s1 _) fun s2 e2 => ?_
    subst e2
    intro y hy
    have hN : NodePlaced st T s1 (L.cpu s1) := by rw [c1]; exact (h.nodes _ h.cur).ksb k1
    exact (L.mem_wr_ne (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val]))
      (field_aligned (K := 3672#u64) (h.tcbs y hy) (by simp) (by simp))
      (fun e => node_ne_field hN (by rw [act_val]; omega) hy (h.tcbs y hy) (by simp) (UScalar.eq_of_val_eq e))).trans
      (e1 y hy)

section rv
variable {X : Set U64}

theorem dpe_rv (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hnr : ∀ c ∈ Cs, t ∉ R c) (hrun : Runnable (L.mem s (stA t))) :
    (do
      let s1 ← sched.dequeue st s t
      let s2 ← obj.Tcb.set_prio st t s1 prio
      let s3 ← sched.enqueue st s2 t
      sched.reschedule_required st s3) ⦃ s' => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hR1 := h.ready _ hc
  refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s t Q R h ht)
    (sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur) (hR1.1.rel _ hp)
      (h.queued t ht).1)) ?_
  rintro s1 ⟨h1, hw1, -⟩
  have hW1 : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  have r1 : ∀ y ∈ T, L.mem s1 (runVcpuA y) = L.mem s (runVcpuA y) := fun y hy =>
    field_qfoot h.tcbs hW1 (h.nodes _ hc) (h.nodes _ h.cur) ht hw1 hy (K := 3672#u64) (by simp) (by simp) (by simp)
      (fun _ => by simp)
  obtain ⟨hsb1, -, -⟩ := ext_qfoot h.tcbs hW1 (h.nodes _ hc) (h.nodes _ h.cur) ht hc h.cur hw1
  have hq1 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by
    by_contra hcn
    exact notQ_after_dequeue h ht _ (h1.aff t ht) _ (h1.prio t ht) ((h1.queued t ht).1 hcn)
  step with obj.Tcb.set_prio.spec as ⟨s2, s2_post⟩
  subst s2_post
  have r2 : ∀ y ∈ T, L.mem (L.wr s1 (prioA t) prio) (runVcpuA y) = L.mem s1 (runVcpuA y) := fun y hy =>
    (RvSt.wr_field (st := st) (s := s1) (v := prio) h.tcbs ht (K := 3448#u64) (by simp) (by simp) (by simp) (by simp) y hy).2
  have h2 := inv_wr_prio h1 ht hq1 hv
  have hr2 : (L.mem (L.wr s1 (prioA t) prio) (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hcn
    exact hnr _ (h2.aff t ht) ((h2.released t ht).1 hcn)
  have hrun2 : Runnable (L.mem (L.wr s1 (prioA t) prio) (stA t)) := by
    rw [(prio_wr_eps (prio := prio) h1 ht).2, (hsb1 t ht).1]
    exact hrun
  refine WP.spec_bind (WP.spec_and (sched.enqueue.inv _ t _ R h2 ht (fun _ => hr2) (fun _ => hrun2))
    (sched.enqueue.fld _ t h2 ht (K := 3672#u64) (by simp) (by simp) (by simp) (by simp))) ?_
  rintro s3 ⟨h3, f3⟩
  exact WP.spec_mono (sched.reschedule_required.rv0 s3 h3)
    fun s' f4 y hy => (f4 y hy).trans ((f3 y hy).trans ((r2 y hy).trans (r1 y hy)))

theorem blocked_rv (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htX : t ∉ X) (hb : Blocked (L.mem s (stA t)))
    (reorder : S → U64 → obj.Tcb → Result S)
    (hfoot : ∀ (s : S) (ep : U64) (xs : List U64), TcbPlaced T → EpPlaced T ep →
      QueueRel (L.mem s) T .Ep (L.epQ s ep) xs → t ∈ xs → reorder s ep t ⦃ s' => WritesIn st s s' (EpFoot xs ep) ⦄) :
    (do
      let s1 ← obj.Tcb.set_prio st t s prio
      let i ← obj.Tcb.block_obj st t s1
      reorder s1 i t) ⦃ s' => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  have hT := h.tcbs
  step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
  subst s1_post
  have r1 : ∀ y ∈ T, L.mem (L.wr s (prioA t) prio) (runVcpuA y) = L.mem s (runVcpuA y) := fun y hy =>
    (RvSt.wr_field (st := st) (s := s) (v := prio) hT ht (K := 3448#u64) (by simp) (by simp) (by simp) (by simp) y hy).2
  have h1 := inv_wr_prio h ht hq0 hv
  obtain ⟨hbl, hstt⟩ := prio_wr_eps (prio := prio) h ht
  obtain ⟨E, EQ, hEW⟩ := h1.eps
  obtain ⟨heE, htm⟩ := hEW.2.2.2.2.1 t ht htX (by rw [hstt]; exact hb)
  obtain ⟨hE, -, hq⟩ := hEW.1 _ heE
  step with obj.Tcb.block_obj.spec as ⟨i, i_post⟩
  subst i_post
  exact WP.spec_mono (hfoot _ _ _ h1.tcbs hE hq htm) fun s2 hw y hy =>
    ((epfoot_keep h1 hEW heE hq.mem hw).1 y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)).trans (r1 y hy)

theorem running_rv (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hrun : Runnable (L.mem s (stA t)))
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    (do
      let b ← sched.queued st s t
      if b = true then do
        let s1 ← sched.dequeue st s t
        let s2 ← obj.Tcb.set_prio st t s1 prio
        let s3 ← sched.enqueue st s2 t
        sched.reschedule_required st s3
      else do
        let t1 ← sched.cur_thread st s
        let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t1
        if b1 = true then do
          let s1 ← sched.dequeue st s t
          let s2 ← obj.Tcb.set_prio st t s1 prio
          let s3 ← sched.enqueue st s2 t
          sched.reschedule_required st s3
        else obj.Tcb.set_prio st t s prio) ⦃ s' => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  step with sched.queued.spec as ⟨b, b_post⟩
  split
  · have hq1 : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 := by
      intro hc; have := ‹b = true›; rw [b_post] at this; exact of_decide_eq_true this hc
    have htq := (h.queued t ht).1 hq1
    exact dpe_rv s t prio Q R h ht hv (fun c hc => h.QR (h.aff t ht) (h.prio t ht) htq hc) hrun
  · step with sched.cur_thread.spec as ⟨t1, t1_post⟩
    step with tcb_eq.blk as ⟨b1, b1_post⟩
    split
    · have e : t = t1 := by simpa [b1_post] using ‹b1 = true›
      have hr0 := hcur (e.trans t1_post)
      exact dpe_rv s t prio Q R h ht hv (fun c hc => h.notR ht hr0 hc) hrun
    · step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
      subst s1_post
      rename_i y hy
      exact (RvSt.wr_field (st := st) (s := s) (v := prio) h.tcbs ht (K := 3448#u64) (by simp) (by simp) (by simp)
        (by simp) y hy).2

end rv

/-- a64: seL4 `setPriority` keeps every `RUN_VCPU` word. -/
theorem sched.set_priority.rv (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.set_priority st s t prio ⦃ s' => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  unfold sched.set_priority
  step with obj.Tcb.state.spec as ⟨sv, sv_post⟩
  subst sv_post
  split
  · exact running_rv s t prio Q R h ht hv (Or.inl ‹_›) hcur
  · split
    · exact running_rv s t prio Q R h ht hv (Or.inr (Or.inl ‹_›)) hcur
    · split
      · exact running_rv s t prio Q R h ht hv (Or.inr (Or.inr ‹_›)) hcur
      · have hnr : ¬ Runnable (L.mem s (stA t)) := by rintro (e | e | e) <;> contradiction
        have hq0 := notQ_of_not_runnable h ht hnr
        have fe := fun (s : S) ep xs hT hE hq hm => endpoint.reorder_ep.foot (st := st) (T := T) s ep t xs hT hE hq hm
        have fn := fun (s : S) ep xs hT hE hq hm =>
          notification.reorder_ntfn.foot (st := st) (T := T) s ep t xs hT hE hq hm
        split
        · exact blocked_rv s t prio Q R h ht hv hq0 (by simp) (Or.inr (Or.inl ‹_›)) _ fe
        · split
          · exact blocked_rv s t prio Q R h ht hv hq0 (by simp) (Or.inl ‹_›) _ fe
          · split
            · exact blocked_rv s t prio Q R h ht hv hq0 (by simp) (Or.inr (Or.inr ‹_›)) _ fn
            · step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
              subst s1_post
              rename_i y hy
              exact (RvSt.wr_field (st := st) (s := s) (v := prio) h.tcbs ht (K := 3448#u64) (by simp) (by simp)
                (by simp) (by simp) y hy).2

/-- The scheduling half of `thread_control_sched` after the fault-handler
install: `MCP`, priority, then binding the SC or unbinding the thread's SC.
`s0` is the state the caller's facts are about; `s1` keeps what `PFr`
keeps, the current thread, and drops release flags only. -/
theorem tcs_tail {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s0 s1 : S) (a1 : A)
    (target : obj.Tcb) (mcp prio : U64) (sc : obj.Sc) (flags : U64)
    (h1 : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1) (ht : target ∈ T) (pf : PFr st T Sg s0 s1)
    (ec : L.curW s1 = L.curW s0)
    (hrel : (L.mem s1 (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64 → (L.mem s0 (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64)
    (hprio : (flags &&& tcb.SCHED_UPDATE_PRIO) ≠ 0#u64 → prio.val < 256 ∧ (target = L.curW s0 →
      (L.mem s0 (inqA target) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s0 (scA target) ≠ 0#u64 ∧
        L.mem s0 (scA target) ∈ Ac))
    (hbind : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc ≠ 0#u64 → sc ∈ Scs ∧ L.mem s0 (scA target) = 0#u64 ∧
      L.mem s0 (scTcbA sc) = 0#u64 ∧ (BlockedR (L.mem s0 (stA target)) → sc ∈ Ac))
    (hunb : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc = 0#u64 → L.actionW s0 ≠ target ∧ L.idleW s0 ≠ target)
    (hrv1 : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc ≠ 0#u64 → L.mem s1 (runVcpuA target) = 0#u64) :  -- a64
    (do
      let i1 ← lift (flags &&& tcb.SCHED_UPDATE_MCP)
      let s3 ←
        if i1 != 0#u64
        then obj.Tcb.set_mcp st target s1 mcp
        else ok s1
      let i2 ← lift (flags &&& tcb.SCHED_UPDATE_PRIO)
      let s4 ←
        if i2 != 0#u64
        then sched.set_priority st s3 target prio
        else ok s3
      let i3 ← lift (flags &&& tcb.SCHED_UPDATE_SC)
      if i3 != 0#u64
      then
        let b ← obj.Sc.is_null sc
        if b
        then
          let i4 ← obj.Tcb.sc st target s4
          let b1 ← obj.Sc.is_null i4
          if b1
          then ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s4, a1)
          else
            let s5 ← schedcontext.unbind_tcb st s4 i4
            ok (core.result.Result.Ok (), s5, a1)
        else
          let (s5, a2) ← schedcontext.bind_tcb st ar s4 a1 sc target
          ok (core.result.Result.Ok (), s5, a2)
      else ok (core.result.Result.Ok (), s4, a1)) ⦃ r => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ⦄ := by
  have hT := h1.1.choose_spec.choose_spec.tcbs
  have hta := hT target ht
  simp only [lift, Aeneas.Std.bind_ok]
  -- `MCP`
  refine WP.spec_bind (Pₘ := fun s3 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 ∧ PFr st T Sg s0 s3 ∧
      L.curW s3 = L.curW s0 ∧
      ((L.mem s3 (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64 → (L.mem s0 (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64) ∧
      L.mem s3 (runVcpuA target) = L.mem s1 (runVcpuA target))
    ?_ ?_
  · split
    · refine WP.spec_mono (obj.Tcb.set_mcp.wr s1 target mcp) fun s' e => ?_
      subst e
      obtain ⟨Q1, R1, h1'⟩ := h1.1
      have hN := h1'.nodes _ h1'.cur
      refine ⟨(plainW_all (K := 3440#u64) (v := mcp) h1 ht (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).1,
        pf.trans (PFr.of_fr (fr_field (K := 3440#u64) h1' h1.2.2.2.2 ht (by simp) (by simp) (by simp))
          (Or.inl (act_wr_field hN ht hta rfl (by simp) (by simp)))),
        (cur_wr_field hN ht hta (by simp) (by simp)).trans ec, fun hf => hrel ?_,
        (RvSt.wr_field (st := st) (s := s1) (v := mcp) hT ht (K := 3440#u64) (by simp) (by simp) (by simp) (by simp) target ht).2⟩
      rwa [inqA_eq, L.mem_wr_ne (field_aligned (K := 3440#u64) hta (by simp) (by simp))
        (field_aligned (K := 3592#u64) hta (by simp) (by simp))
        (fun e => field_ne (K1 := 3440#u64) (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
          (UScalar.eq_of_val_eq e)), ← inqA_eq] at hf
    · exact (WP.spec_ok _).2 ⟨h1, pf, ec, hrel, rfl⟩
  rintro s3 ⟨h3, pf3, ec3, hrel3, rv3⟩
  -- priority
  refine WP.spec_bind (Pₘ := fun s4 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s4 ∧ PFr st T Sg s0 s4 ∧
      L.mem s4 (runVcpuA target) = L.mem s1 (runVcpuA target)) ?_ ?_
  · split
    · rename_i hf
      obtain ⟨hv, hc⟩ := hprio (by simpa using hf)
      have hcur3 : target = L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.CUR_THREAD) → target = L.curW s0 :=
        fun e => e.trans ec3
      have hcr : target = L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.CUR_THREAD) →
          (L.mem s3 (inqA target) &&& sched.Q_RELEASE) = 0#u64 := fun e => by
        by_contra hn; exact hrel3 hn (hc (hcur3 e)).1
      obtain ⟨Q3, R3, h3q⟩ := h3.1
      refine WP.spec_mono (WP.spec_and (sched.set_priority.blk s3 target prio h3 ht hv hcr
        (fun e => by rw [pf3.sc target ht]; exact (hc (hcur3 e)).2.1)
        (fun e => by rw [pf3.sc target ht]; exact (hc (hcur3 e)).2.2))
        (sched.set_priority.rv s3 target prio Q3 R3 h3q ht hv hcr)) fun s4 hh =>
        ⟨hh.1.1, pf3.trans hh.1.2.2, (hh.2 target ht).trans rv3⟩
    · exact (WP.spec_ok _).2 ⟨h3, pf3, rv3⟩
  rintro s4 ⟨h4, pf4, rv4⟩
  -- the SC
  split
  · rename_i hfs
    have hfs' : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 := by simpa using hfs
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · rename_i hb
      have hsc0 : sc = 0#u64 := by simpa [eb] using hb
      obtain ⟨hna, hid⟩ := hunb hfs' hsc0
      step with obj.Tcb.sc.spec as ⟨i4, ei4⟩
      step with obj.Sc.is_null.spec as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 h4
      · rename_i hb1
        have hi0 : i4 ≠ 0#u64 := fun e => hb1 (by rw [eb1, e]; rfl)
        obtain ⟨hiS, hit, -⟩ := h4.2.2.1.2.2.bound target ht (by rw [← ei4]; exact hi0)
        rw [← ei4] at hiS hit
        have hT4 := h4.1.choose_spec.choose_spec.tcbs
        refine WP.spec_bind (schedcontext.unbind_tcb.blk s4 i4 h4 hiS hi0 (fun _ => ?_) (fun _ => ?_))
          fun s5 hh => (WP.spec_ok _).2 hh.1
        · rw [hit]
          rcases pf4.act with e | e
          · rw [e]; exact hna
          · rw [e]; exact fun e' => notT_small hT4 (by simp) (e' ▸ ht)
        · rw [hit, pf4.idle]; exact hid
    · rename_i hb
      have hsc0 : sc ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      obtain ⟨hsc, ht0, hc0, hbA⟩ := hbind hfs' hsc0
      refine WP.spec_bind (schedcontext.bind_tcb.blk hA s4 a1 sc target h4 ht hsc hsc0
        (by rw [pf4.sc target ht]; exact ht0)
        (by rw [pf4.sig _ (h4.2.2.1.1.fixW sc hsc).1]; exact hc0)
        (fun hb' => hbA (by rw [← pf4.st target ht]; exact hb')) (rv4.trans (hrv1 hfs' hsc0))) fun r hr => ?_
      obtain ⟨s5, a2⟩ := r
      exact (WP.spec_ok _).2 hr
  · exact (WP.spec_ok _).2 h4

/-- seL4 `TCB_SetSchedParams`'s scheduling step (`thread_control_sched`):
the fault handler is installed (`install_tcb_cap`, a hypothesis: it keeps
the invariants and the scheduling words), then `MCP`, priority and SC.
a64: `hrv` (the target runs no VCPU when an SC is bound) and named premise **[J] `hinstR`**: the
fault-handler `install_tcb_cap` keeps the target's `RUN_VCPU` word (see the module docstring). -/
theorem tcb.thread_control_sched.blk {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (target : obj.Tcb) (slot : obj.Slot) (fh : capability.Cap × obj.Slot) (mcp prio : U64) (sc : obj.Sc)
    (flags : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : target ∈ T)
    (hinst : tcb.install_tcb_cap st ar s a target slot layout.tcb.SLOT_FAULT_HANDLER fh.1 fh.2 ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ∧ PFr st T Sg s r.2.1 ∧ L.curW r.2.1 = L.curW s ∧
      ((L.mem r.2.1 (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64 →
        (L.mem s (inqA target) &&& sched.Q_RELEASE) ≠ 0#u64) ⦄)
    (hprio : (flags &&& tcb.SCHED_UPDATE_PRIO) ≠ 0#u64 → prio.val < 256 ∧ (target = L.curW s →
      (L.mem s (inqA target) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA target) ≠ 0#u64 ∧
        L.mem s (scA target) ∈ Ac))
    (hbind : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc ≠ 0#u64 → sc ∈ Scs ∧ L.mem s (scA target) = 0#u64 ∧
      L.mem s (scTcbA sc) = 0#u64 ∧ (BlockedR (L.mem s (stA target)) → sc ∈ Ac))
    (hunb : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc = 0#u64 → L.actionW s ≠ target ∧ L.idleW s ≠ target)
    (hrv : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc ≠ 0#u64 → L.mem s (runVcpuA target) = 0#u64)
    (hinstR : tcb.install_tcb_cap st ar s a target slot layout.tcb.SLOT_FAULT_HANDLER fh.1 fh.2 ⦃ r =>
      L.mem r.2.1 (runVcpuA target) = L.mem s (runVcpuA target) ⦄) :
    tcb.thread_control_sched st ar s a target slot fh mcp prio sc flags ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ⦄ := by
  unfold tcb.thread_control_sched
  simp only [lift, Aeneas.Std.bind_ok]
  split
  · obtain ⟨c, sl⟩ := fh
    refine WP.spec_bind (WP.spec_and hinst hinstR) ?_
    rintro ⟨r, s2, a1⟩ ⟨⟨h2, pf2, ec2, hrel2⟩, er2⟩
    simp only [uncurry_apply_pair] at h2 pf2 ec2 hrel2 er2 ⊢
    cases r with
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      have := tcs_tail hA s s2 a1 target mcp prio sc flags h2 ht pf2 ec2 hrel2 hprio hbind hunb
        (fun h1 h2 => er2.trans (hrv h1 h2))
      simp only [lift, Aeneas.Std.bind_ok] at this
      exact this
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Aeneas.Std.bind_ok, WP.spec_ok]
      exact WP.spec_bind (Pₘ := fun _ => True) (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).2 trivial)
        fun _ _ => (WP.spec_ok _).2 trivial) fun _ _ => (WP.spec_ok _).2 h2
  · have := tcs_tail hA s s a target mcp prio sc flags h ht (PFr.refl _ _) rfl id hprio hbind hunb hrv
    simp only [lift, Aeneas.Std.bind_ok] at this
    exact this

end

end Fl4ProofsA64.P1
