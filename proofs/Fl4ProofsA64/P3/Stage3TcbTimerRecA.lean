/-
P3 (aarch64, A64-P3 Stage 4, tcbtimer): **the record across `timer.insert`** (TCB SetTimer).

FL4's TCB timers have no spec counterpart (`Ext/Timer`), but `timer.insert t d bd` also writes the current core's
`REPROGRAM` word, and the spec's `reprogramTimer` bit mirrors it (`SchedSRA`'s `repr`).
`timer.insert.foot` (P1) puts the writes in `TW` and the current core's `REPROGRAM` word.

* `TDRA`: the `TDWA` words and the current core's `REPROGRAM` word (`RPWA`).
* `JStage3A.td_*A`: a `TDRA` word misses every word the record reads other than the three node words
  (the `tw_*A` of `Stage3FireTwinsA` and the `rp_*A` of `Stage3FireReprA`, combined).
* `JStage3A.sr_tdrA`: `SchedSRA` across `TDRA` writes with the spec's `reprogramTimer := pb`, `pb` the new word's bit
  (`SchedSRN.rebuildG` with the explicit `hrepr`).
* `JStage3A.rec_tdrA`: the record across `TDRA` writes, given P1's `BlkOK` at the end; the spec state is
  `{ σ with reprogramTimer := pb }`.

No new premise. New module.
-/
import Fl4ProofsA64.P3.Stage3FireTwinsA
import Fl4ProofsA64.P3.Stage3FireReprA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- The timer and debug-list words together with the current core's `REPROGRAM` word. -/
def TDRA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (s : S) (b : U64) : Prop :=
  TDWA st Z s b ∨ RPWA st s b

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

section
variable (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
include J

theorem JStage3A.td_tcbA {b : U64} (hb : TDRA st Z s b) {u : U64} (hu : u ∈ Z.T) (h1 : u.val ≤ b.val)
    (h2 : b.val < u.val + 3528 ∨ (u.val + 3592 ≤ b.val ∧ b.val < u.val + 4096)) : False := by
  rcases hb with hb | hb
  · exact J.tw_tcbA hb hu h1 h2
  · exact J.rp_tcbA hb hu h1 (by omega)

theorem JStage3A.td_tcbKA {u : U64} (hu : u ∈ Z.T) {K : U64} (hK : K.val < 4096) (hK' : K.val < 3528 ∨ 3592 ≤ K.val)
    (hb : TDRA st Z s (wa u K)) : False := by
  rcases hb with hb | hb
  · exact J.tw_tcbKA hu hK hK' hb
  · exact J.rp_tcbKA hu hK hb

theorem JStage3A.td_ipcA {b : U64} (hb : TDRA st Z s b) (h : IpcObjWA N E Rp b) : False := by
  rcases hb with hb | hb
  · exact J.tw_ipcObjA hb h
  · exact J.rp_ipcA hb h

theorem JStage3A.td_bufA {b : U64} (hb : TDRA st Z s b) (h : BufW Bf b) : False := by
  rcases hb with hb | hb
  · exact J.tw_bufA hb h
  · exact J.rp_bufA hb h

theorem JStage3A.td_ksLowA {b : U64} (hb : TDRA st Z s b) (h1 : (L.ksb s).val ≤ b.val)
    (h2 : b.val < (L.ksb s).val + 223488) : False := by
  rcases hb with hb | hb
  · exact J.tw_ksLowA hb h1 h2
  · have := J.rp_valA hb
    omega

theorem JStage3A.td_scA {b : U64} (hb : TDRA st Z s b) (h : ScFootA Z.C m σ b) : False := by
  rcases hb with hb | hb
  · exact J.tw_scA hb h
  · have hksz : ksSizeA = 788736 := rfl
    have := J.sr.scp.ks_out h
    have := J.rp_valA hb
    omega

theorem JStage3A.td_nodeA {b : U64} (hb : TDRA st Z s b) {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288)
    (h0 : o.val ≠ 88) (h1 : o.val ≠ 104) (h2 : o.val ≠ 112) (h3 : o.val ≠ 56) (e : b = L.nodeAt s c o) : False := by
  rcases hb with hb | hb
  · exact J.tw_nodeA hb hc ho h0 h1 h2 e
  · obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
    have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
    have hcl2 : (L.cpu s).val < 128 := by have := (hcs (L.cpu s)).1 J.sr.sch.cpuCs; omega
    have hr56 : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
    have hv2 := nodeAt_valSc (s := s) J.sr.ksFit hcl2 (o := layout.node.REPROGRAM) (by omega)
    have ee : L.nodeAt s c o = L.nodeAt s (L.cpu s) layout.node.REPROGRAM := e.symm.trans hb
    have := congrArg UScalar.val ee
    omega

end

set_option maxHeartbeats 2000000 in
/-- **`SchedSRA` across `TDRA` writes** (module docstring). -/
theorem JStage3A.sr_tdrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {pb : Bool} (w : WritesIn st s s' (TDRA st Z s))
    (hpb : pb = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64)) :
    SchedSRA st Z m κ s' { σ with reprogramTimer := pb } := by
  have H := J.sr
  have kp : ∀ b, Aligned b → (TDRA st Z s b → False) → L.mem s' b = L.mem s b :=
    fun b hb hn => w.mem_eq hb hn
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h1 h8 h2 =>
    kp _ (field_aligned (H.core.tcbs t ht) h1 h8) (J.td_tcbKA ht h1 h2)
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 → o.val ≠ 104 → o.val ≠ 112 →
      o.val ≠ 56 → L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) :=
    fun c hc o ho h8 h0 h1 h2 h3 => kp _ (nodeAt_aligned (H.core.nodes c hc) ho h8) fun hb =>
      J.td_nodeA hb hc ho h0 h1 h2 h3 rfl
  have hkb := H.ksb_al
  have hf := H.ksFit
  have gK : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    exact kp _ (by unfold Aligned; rw [hv]; omega) fun hb => J.td_ksLowA hb (by omega) (by omega)
  have scK : ∀ b, Aligned b → ScFootA Z.C m σ b → L.mem s' b = L.mem s b :=
    fun b hb hs => kp b hb fun h => J.td_scA h hs
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree w.1 (fun y hy => ⟨tK y hy 3480#u64 (by simp) (by simp) (by simp),
        tK y hy 3488#u64 (by simp) (by simp) (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by omega) (by omega) (by omega) (by omega))
      (fun y hy => tK y hy 3592#u64 (by simp) (by simp) (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp) (by simp) (by simp))
      (fun y hy => tK y hy 3448#u64 (by simp) (by simp) (by simp))
  have e3464 : ∀ t ∈ Z.T, L.mem s' (scA t) = L.mem s (scA t) :=
    fun t ht => tK t ht 3464#u64 (by simp) (by simp) (by simp)
  refine ⟨H.toSchedSRN.rebuildG (Q' := Z.Q) (R' := Z.R) w.1 w.2.1
    (fun c hc o h1 h2 _ e56 => nK c hc o (by omega) h2 (by omega) (by omega) (by omega) e56) gK
    (fun t ht K hK => by
      rcases hK with rfl | rfl | rfl
      · exact tK t ht _ (by simp) (by simp) (by simp)
      · exact tK t ht _ (by simp) (by simp) (by simp)
      · exact tK t ht _ (by simp) (by simp) (by simp))
    (H.scr.frame scK (fun _ _ => rfl)) (ScPlacedA.of_kheap H.scp (fun _ _ => rfl)) (fun t ht x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by
      obtain ⟨x, h1, h3⟩ := H.sch.tcb t ht
      exact ⟨x, h1, by rw [e3464 t ht]; exact h3⟩)
    (fun t ht h => by
      rw [e3464 t ht] at h ⊢
      exact H.rest.scMem t ht h)
    (SFixA.refl σ) hpb ?_ H.actOn (H.inv.of_kheap rfl rfl) hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun c hc => scK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2), H.rd⟩
  · rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
    exact H.sch.act

set_option maxHeartbeats 2000000 in
/-- **The record across `TDRA` writes** (module docstring). -/
theorem JStage3A.rec_tdrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {pb : Bool} (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (w0 : WritesIn st s s' (TDRA st Z s))
    (hpb : pb = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s') :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a
      { σ with reprogramTimer := pb } m := by
  have H2 : SchedSRA st Z m κ s' { σ with reprogramTimer := pb } := J.sr_tdrA w0 hpb
  have hP := J.iplaced
  have kp : ∀ b, Aligned b → (TDRA st Z s b → False) → L.mem s' b = L.mem s b :=
    fun b hb hn => w0.mem_eq hb hn
  have tK : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h8 h2 =>
    kp _ (field_aligned (J.sr.core.tcbs u hu) h1 h8) (J.td_tcbKA hu h1 h2)
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w0.mono fun b hb => by
    rcases hb with (⟨y, hy, K, k1, k2, rfl⟩ | ⟨c, hc, o, ho, rfl⟩) | hb
    · have hfit := (J.sr.core.tcbs y hy).fits
      have hv : ∀ K' : U64, K'.val < 4096 → (wa y K').val = y.val + K'.val := fun K' h => by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have v1 := hv K (by omega)
      have v2 := hv 3664#u64 (by simp)
      have v3 := hv 3672#u64 (by simp)
      have c1 : (3664#u64 : U64).val = 3664 := by simp
      have c2 : (3672#u64 : U64).val = 3672 := by simp
      refine Or.inl (Or.inr ⟨y, hy, by omega, by omega, fun e => ?_, fun e => ?_⟩)
      · have := congrArg UScalar.val e
        omega
      · unfold runVcpuA at e
        have := congrArg UScalar.val e
        omega
    · exact Or.inl (Or.inl (Or.inr (Or.inl (J.sr.node_sks hc (by omega)))))
    · rw [hb]
      exact Or.inl (Or.inl (Or.inr (Or.inl (J.sr.node_sks J.sr.sch.cpuCs (by simp [layout.node.REPROGRAM])))))
  have kb : L.ksb s' = L.ksb s := w.1
  have HS : SpecSchedA σ { σ with reprogramTimer := pb } :=
    ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have SSz : SSzA σ { σ with reprogramTimer := pb } := SSzA.refl σ
  have rv : RvSt st Z.T s s' := fun y hy =>
    ⟨by rw [stA_eq]; exact tK y hy _ (by simp) (by simp) (by simp),
     by unfold runVcpuA; exact tK y hy _ (by simp) (by simp) (by simp)⟩
  have rv' : RunVcpuInv st Z.T s' := J.runVcpu.rvSt rv
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨Q0, R0, h⟩ := blk'.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H2.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') { σ with reprogramTimer := pb } := by
    refine J.ep.frame hP.e (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl⟩, fun p x hk => ⟨x, hk, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rcases hf with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, ⟨h1, h2⟩ | h⟩ | h
    · exact J.td_ipcA htw (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact J.td_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · unfold TOffN at h2
      exact J.td_tcbA htw hu h1 (Or.inl (by omega))
    · unfold TL at h
      exact J.td_tcbA htw hu (by omega) (Or.inl (by omega))
    · exact J.td_bufA htw h
  have ntfn : NtfnStateRel N Z.T (L.mem s') { σ with reprogramTimer := pb } := by
    refine J.ntfn.frame hP.n (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl, rfl, rfl⟩⟩
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, e⟩
    · exact J.td_ipcA htw (Or.inl ⟨q, hq, h1, by omega⟩)
    · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [tBlockA_eq] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [badgeRegA_eq] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [prioA_eq'] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [nextEp_eq] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
      · rw [prevEp_eq] at htw; exact J.td_tcbKA hu (by simp) (Or.inl (by simp)) htw
  have reply : ReplyStackRelA (L.mem s') Rp Z.C { σ with reprogramTimer := pb } (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x n hk => ⟨x, n, hk, rfl⟩) (fun r _ x hk => ⟨x, hk, rfl⟩)
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o o1 o2
      have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine kp _ ?_ fun htw => J.td_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
      show (wa r o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have buf : BufCover st Z.T Bf s' { σ with reprogramTimer := pb } :=
    J.bufCover_wA w0 (fun u hu K hK htw => J.td_tcbKA hu (by omega) (Or.inl (by omega)) htw)
      (fun q z h => ⟨z, h, rfl, rfl⟩)
  have mcp : McpRelA Z.T m (L.mem s') { σ with reprogramTimer := pb } :=
    J.mcp.congrA (fun u hu => ⟨tK u hu 3440#u64 (by simp) (by simp) (by simp),
      tK u hu 3456#u64 (by simp) (by simp) (by simp)⟩) (fun u hu x hx => ⟨x, hx, rfl, rfl⟩)
  have yr : YieldRelA Z.T Z.C m (L.mem s') { σ with reprogramTimer := pb } := by
    have k : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) :=
      fun u hu => tK u hu 3472#u64 (by simp) (by simp) (by simp)
    refine ⟨fun u hu => ?_, fun u hu hnz => ?_, fun c hc y n hy p hp => ?_⟩
    · obtain ⟨x, hx, he⟩ := J.yieldRel.tcb u hu
      exact ⟨x, hx, by rw [k u hu]; exact he⟩
    · rw [k u hu] at hnz ⊢
      exact J.yieldRel.toSc u hu hnz
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc y n hy p hp
      exact ⟨u, hu, e1, by rw [k u hu]; exact e2⟩
  have bq : BlkQueuedA Z.T E N (L.mem s') { σ with reprogramTimer := pb } :=
    J.blkQ.keepA (fun u hu => by rw [Notif.tBlockA_eq]; exact tK u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u hu x' hx' => Or.inr ⟨x', hx', rfl⟩) (fun _ _ h => h) (fun _ _ h => h)
  have j := J.j57_stepNWA w { σ with reprogramTimer := pb }
  exact JStage3A.of_schedWrN (blkQ := bq) (symL := symL) (schedValid := { J.schedValid with }) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
      (s' := s') (a' := a) (σ' := { σ with reprogramTimer := pb }) w HS SSz (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩) rfl J.j.1.ar (fun _ _ => rfl) J.bufAl
      ⟨J.ent_stepNWA w blk', sysl⟩ sq poolOff H2 J.scCov ep ntfn reply buf J.idleNoFault mcp yr { J.sinv with irqN := by cases J.sinv.irqN; constructor <;> assumption } { J.sidle with } rv'
      j.1 j.2


end

end

end Fl4ProofsA64.P3
