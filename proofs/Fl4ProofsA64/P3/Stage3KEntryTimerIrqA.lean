/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the record across the timer IRQ arm's writes**,
`REPROGRAM := 1` and `ARMED := 0` (`interrupt.handle_interrupt` at a timer line; spec `reprogramTimer := true`).
Generated from `P3/Stage3FireReprA` by `handoff/tools/gen_kentry2_timerirq.py`: edit the generator, not this file.
No new premise.
-/
import Fl4ProofsA64.P3.Stage3FireReprA
import Fl4ProofsA64.P3.ScSchedWordsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- The current core's `REPROGRAM` and `ARMED` words. -/
def TWWA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (b : U64) : Prop :=
  b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨ b = L.nodeAt s (L.cpu s) layout.node.ARMED

/-- The store after the timer IRQ arm's two writes. -/
def twStA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) : S :=
  L.wr (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64)
    (L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64)
      (L.cpu (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64)) layout.node.ARMED) 0#u64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

section
variable (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
include J

theorem JStage3A.tmw_valA {b : U64} (hb : TWWA st s b) :
    (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 := by
  obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
  have hcl : (L.cpu s).val < 128 := by have := (hcs _).1 J.sr.sch.cpuCs; omega
  have hr : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have ha : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
  have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl (o := layout.node.REPROGRAM) (by omega)
  have hw := nodeAt_valSc (s := s) J.sr.ksFit hcl (o := layout.node.ARMED) (by omega)
  rcases hb with hb | hb <;> rw [hb] <;> omega

theorem JStage3A.tmw_tcbA {b : U64} (hb : TWWA st s b) {u : U64} (hu : u ∈ Z.T) (h1 : u.val ≤ b.val)
    (h2 : b.val < u.val + 4096) : False := by
  have hks := J.sr.tcb_ks hu
  have hksz : ksSizeA = 788736 := rfl
  have := J.tmw_valA hb
  omega

theorem JStage3A.tmw_tcbKA {u : U64} (hu : u ∈ Z.T) {K : U64} (hK : K.val < 4096) (hb : TWWA st s (wa u K)) :
    False := by
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  exact J.tmw_tcbA hb hu (by omega) (by omega)

theorem JStage3A.tmw_ipcA {b : U64} (hb : TWWA st s b) (h : IpcObjWA N E Rp b) : False := by
  have other : ∀ {e : U64} {len : Nat}, Z.th e = some (.other len) → e.val ≤ b.val → b.val < e.val + len → False := by
    intro e len he h1 h2
    have P := J.sr.place
    have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
    have hksz : ksSizeA = 788736 := rfl
    have hsz : ObjKindA.size (.other len) = len := rfl
    have := J.tmw_valA hb
    omega
  rcases h with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
  · exact other (J.ipcPlace.notification q hq) h1 h2
  · exact other (J.ipcPlace.endpoint q hq) h1 h2
  · exact other (J.ipcPlace.reply q hq) h1 h2

theorem JStage3A.tmw_bufA {b : U64} (hb : TWWA st s b) (h : BufW Bf b) : False := by
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b h
  have P := J.sr.place
  have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
  have hksz : ksSizeA = 788736 := rfl
  have hsz : ObjKindA.size (.other len) = len := rfl
  have := J.tmw_valA hb
  omega

end

set_option maxHeartbeats 1000000 in
/-- **The record across the timer IRQ arm's writes** (`REPROGRAM := 1`, `ARMED := 0`). -/
theorem JStage3A.timerIrq_recA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (twStA st s))
    (sysl : SysL st H Z.Cs OS ia ie (twStA st s))
    (symL : SymL st H Z.Cs (twStA st s)) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
      (twStA st s) a { σ with reprogramTimer := true } m := by
  have ne : layout.node.ARMED ≠ layout.node.REPROGRAM := by
    unfold layout.node.ARMED layout.node.REPROGRAM; decide
  have Y1 : YieldQueueRelA (st := st) Z m κ (L.wr s (L.nodeA s layout.node.REPROGRAM) 1#u64)
      { σ with reprogramTimer := true } := by
    have h := (writeSchedulerTimerA J.yieldQueueA (o := layout.node.REPROGRAM) (Or.inl rfl) 1#u64).1
    have e1 : decide ((1#u64 : U64) ≠ 0#u64) = true :=
      decide_eq_true fun e => by
        have := congrArg UScalar.val e
        simp at this
    rw [if_pos rfl, e1] at h
    exact h
  have H2 : SchedSRA st Z m κ (twStA st s) { σ with reprogramTimer := true } := by
    have h := (writeSchedulerTimerA Y1 (o := layout.node.ARMED) (Or.inr rfl) 0#u64).1
    rw [if_neg ne] at h
    exact h.sched
  have hA := J.sr.toSchedSRN.reprA.1
  set s1 := L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64 with hs1
  have ec : L.cpu s1 = L.cpu s := by rw [hs1]; simp only [LawfulStore.cpu_wr]
  have eA : L.nodeAt s1 (L.cpu s1) layout.node.ARMED = L.nodeAt s (L.cpu s) layout.node.ARMED := by
    have k : L.ksb s1 = L.ksb s := (writesIn_wr (st := st) (v := 1#u64) (s := s) hA).1
    rw [ec]; unfold LawfulStore.nodeAt; (try unfold LawfulStore.nodeBase); rw [k]
  have hB : Aligned (L.nodeAt s (L.cpu s) layout.node.ARMED) := by
    obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
    have hcl : (L.cpu s).val < 128 := by have := (hcs _).1 J.sr.sch.cpuCs; omega
    have ha : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
    have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl (o := layout.node.ARMED) (by omega)
    have hkb := J.sr.toSchedSRN.ksb_al
    unfold Aligned at hkb ⊢; omega
  have e2 : twStA st s = L.wr s1 (L.nodeAt s (L.cpu s) layout.node.ARMED) 0#u64 := by
    unfold twStA; rw [← hs1, eA]
  have w0 : WritesIn st s (twStA st s) (TWWA st s) := by
    rw [e2]
    exact ((writesIn_wr (st := st) (v := 1#u64) (s := s) hA).trans
      (writesIn_wr (st := st) (v := 0#u64) (s := s1) hB)).mono fun _ h => h
  generalize hs' : twStA st s = s' at blk' sysl symL H2 w0 ⊢
  have hP := J.iplaced
  have kp : ∀ b, Aligned b → (TWWA st s b → False) → L.mem s' b = L.mem s b :=
    fun b hb hn => w0.mem_eq hb hn
  have tK : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3592 ≤ K.val) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h8 h2 =>
    kp _ (field_aligned (J.sr.core.tcbs u hu) h1 h8) (J.tmw_tcbKA hu h1)
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w0.mono fun b hb => by
    rcases hb with hb | hb <;> rw [hb]
    · exact Or.inl (Or.inl (Or.inr (Or.inl (J.sr.node_sks J.sr.sch.cpuCs (by simp [layout.node.REPROGRAM])))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (J.sr.node_sks J.sr.sch.cpuCs (by simp [layout.node.ARMED])))))
  have kb : L.ksb s' = L.ksb s := w.1
  have HS : SpecSchedA σ { σ with reprogramTimer := true } :=
    ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have SSz : SSzA σ { σ with reprogramTimer := true } := SSzA.refl σ
  have rv : RvSt st Z.T s s' := fun u hu => by
    constructor
    · rw [stA_eq]; exact tK u hu 3328#u64 (by simp) (by simp) (by simp)
    · rw [show runVcpuA u = core.num.U64.wrapping_add u 3672#u64 from rfl]
      exact tK u hu 3672#u64 (by simp) (by simp) (by simp)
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
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') { σ with reprogramTimer := true } := by
    refine J.ep.frame hP.e (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl⟩, fun p x hk => ⟨x, hk, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rcases hf with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, ⟨h1, h2⟩ | h⟩ | h
    · exact J.tmw_ipcA htw (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact J.tmw_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · unfold TOffN at h2
      exact J.tmw_tcbA htw hu h1 (by omega)
    · unfold TL at h
      exact J.tmw_tcbA htw hu (by omega) (by omega)
    · exact J.tmw_bufA htw h
  have ntfn : NtfnStateRel N Z.T (L.mem s') { σ with reprogramTimer := true } := by
    refine J.ntfn.frame hP.n (fun b hb hf => kp b hb fun htw => ?_)
      ⟨fun p x hk => hk, fun p x hk => ⟨x, hk, rfl, rfl, rfl⟩⟩
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, e⟩
    · exact J.tmw_ipcA htw (Or.inl ⟨q, hq, h1, by omega⟩)
    · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq] at htw; exact J.tmw_tcbKA hu (by simp) htw
      · rw [tBlockA_eq] at htw; exact J.tmw_tcbKA hu (by simp) htw
      · rw [badgeRegA_eq] at htw; exact J.tmw_tcbKA hu (by simp) htw
      · rw [prioA_eq'] at htw; exact J.tmw_tcbKA hu (by simp) htw
      · rw [nextEp_eq] at htw; exact J.tmw_tcbKA hu (by simp) htw
      · rw [prevEp_eq] at htw; exact J.tmw_tcbKA hu (by simp) htw
  have reply : ReplyStackRelA (L.mem s') Rp Z.C { σ with reprogramTimer := true } (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x n hk => ⟨x, n, hk, rfl⟩) (fun r _ x hk => ⟨x, hk, rfl⟩)
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o o1 o2
      have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine kp _ ?_ fun htw => J.tmw_ipcA htw (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
      show (wa r o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have buf : BufCover st Z.T Bf s' { σ with reprogramTimer := true } :=
    J.bufCover_wA w0 (fun u hu K hK htw => J.tmw_tcbKA hu (by omega) htw)
      (fun q z h => ⟨z, h, rfl, rfl⟩)
  have mcp : McpRelA Z.T m (L.mem s') { σ with reprogramTimer := true } := fun u hu => by
    obtain ⟨x, hx, he⟩ := J.mcp u hu
    have e : L.mem s' (mcpA u) = L.mem s (mcpA u) := tK u hu 3440#u64 (by simp) (by simp) (by simp)
    exact ⟨x, hx, by rw [e]; exact he⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s') { σ with reprogramTimer := true } := by
    have k : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) :=
      fun u hu => tK u hu 3472#u64 (by simp) (by simp) (by simp)
    refine ⟨fun u hu => ?_, fun u hu hnz => ?_, fun c hc y n hy p hp => ?_⟩
    · obtain ⟨x, hx, he⟩ := J.yieldRel.tcb u hu
      exact ⟨x, hx, by rw [k u hu]; exact he⟩
    · rw [k u hu] at hnz ⊢
      exact J.yieldRel.toSc u hu hnz
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc y n hy p hp
      exact ⟨u, hu, e1, by rw [k u hu]; exact e2⟩
  have bq : BlkQueuedA Z.T E N (L.mem s') { σ with reprogramTimer := true } :=
    J.blkQ.keepA (fun u hu => by rw [Notif.tBlockA_eq]; exact tK u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u hu x' hx' => Or.inr ⟨x', hx', rfl⟩) (fun _ _ h => h) (fun _ _ h => h)
  have j := J.j57_stepNWA w { σ with reprogramTimer := true }
  exact JStage3A.of_schedWrN (blkQ := bq) (symL := symL) (schedValid := { J.schedValid with }) J (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
      (s' := s') (a' := a) (σ' := { σ with reprogramTimer := true }) w HS SSz (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl⟩) rfl J.j.1.ar (fun _ _ => rfl) J.bufAl
      ⟨J.ent_stepNWA w blk', sysl⟩ sq poolOff H2 J.scCov ep ntfn reply buf J.idleNoFault mcp yr { J.sinv with irqN := by cases J.sinv.irqN; constructor <;> assumption } { J.sidle with } rv'
      j.1 j.2

end

end

end Fl4ProofsA64.P3
