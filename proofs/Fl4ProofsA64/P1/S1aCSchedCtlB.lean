/-
P1 (aarch64, A64-P1 completion, stage 1 (a13), part 3): **the SC's core write and the thread's migration as one
`DMV` step** (`configure_flags`: `set_cpu`, then `migrate_tcb` of its thread), as MdbSspBind's `bind_tcb.dmv` head.

* **`cf_cpuMig.dmv`**: from a `BlkOK` state, the write of the SC's `CORE` word and `migrate_tcb` of its thread is a
  `DMV i target` step with `BlkOK` at its end: `migrate_tcb` by QueueScBindV's `migrate_tail_fV` and MdbSspMig's
  `symV`, liveness by MdbSspBind's `LvK.of_migV` / `DonK.of_migV`, the debug-list members live before.
* **`DMR.ofDMVlive`**: a `DMV i p` step whose `i` is live before is a `DMR p p` step.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCSchedCtlA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- A `DMV i p` step whose `i` is live before is a `DMR p p` step. -/
theorem DMR.ofDMVlive {i p : U64} {s s' : S} (d : DMV st H Cs Vc i p s s') (hi : LiveQ st H Cs s i) :
    DMR st H Cs Vc p p s s' :=
  ⟨d.w.mono fun _ h => Or.inl h, fun x hx _ hl => by
    by_cases e : x = i
    · subst e; exact hi
    · exact d.lv x e hx hl, d.idle, d.isc, d.vr, d.sym⟩

/-- A `DMD p` step is a `DMR p p` step. -/
theorem DMR.ofDMD {p : U64} {s s' : S} (d : DMD st H Cs p s s') : DMR st H Cs Vc p p s s' :=
  DMV.toR (DMD.toV d)

set_option maxHeartbeats 8000000 in
/-- **`set_cpu` and `migrate_tcb` as one `DMV i target` step** (module docstring). -/
theorem cf_cpuMig.dmv (hA : P0.ArchTotal ar) {s : S} (a : A) (target i cpu : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hi : i ∈ H.tcbs) (htS : target ∈ H.scs) (hTA : target ∈ Ac)
    (hcpu : cpu ∈ Cs) (hsci : L.mem s (scA i) = target) (hu : ∀ y ∈ H.tcbs, L.mem s (scA y) = target → y = i)
    (htq : (L.mem s (inqA i) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA i) &&& sched.Q_RELEASE) = 0#u64)
    (hrv : L.mem s (runVcpuA i) ≠ 0#u64 → L.mem s (runVcpuA i) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    smp.migrate_tcb st ar (L.wr s (scCoreA target) cpu) a i cpu ⦃ s' _ =>
      (BK s') ∧ L.actionW s' = L.actionW s ∧ L.mem s' (scA i) = target ∧ L.mem s' (scCoreA target) = cpu ∧
        DMV st H Cs Vc i target s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hO := hX.1
  have hT := q.tcbs
  have hta := hT i hi
  obtain ⟨hP, hzz⟩ := hO.sc target htS
  have hsg : scCoreA target ∈ H.frame := (hO.fixW target htS).2
  have hm : scCoreA target ∈ H.omega := hSg.sub _ hsg
  have hal : Aligned (scCoreA target) := (q.omega _ hm).1
  set s2 := L.wr s (scCoreA target) cpu with hs2
  have W2 : WritesIn st s s2 (fun b => b = scCoreA target) := writesIn_wr hal
  have G2 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.sc target 72) s s2 :=
    LvF.ofNSc C (W2.mono fun b hb => by
      rw [hb]
      exact NScW.ofSCo htS hP hzz (by simp [layout.sc.CORE])
        ⟨by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE],
          fun e => absurd e (by simp [layout.sc.CORE])⟩)
  obtain ⟨h3, ea2, -, -, fl3⟩ := scword_blkW (d := i) (a := scCoreA target) (v := cpu) h htS hTA (Or.inl (scCoreA_val hP hzz))
    (fun _ => ⟨hcpu, fun t ht hne e => hne (hu t ht e)⟩)
  obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := h3
  have C2 : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s2 := C.of_lv G2
  have D2 : DbgS st H.tcbs Cs s2 := Y.dbg.lv hz G2 fun _ _ hk => (hk : False).elim
  have z2 : DbgTz st H.tcbs Cs s2 := DbgTz.lv hz G2 fun _ _ hk => (hk : False).elim
  have rv2 : L.mem s2 (runVcpuA i) = L.mem s (runVcpuA i) := by
    unfold runVcpuA
    exact L.mem_wr_ne hal (field_aligned (K := 3672#u64) hta (by simp) (by simp))
      (fun e => out_ne_field (q.omega _ hm) hi hta (K := 3672#u64) (by simp) e.symm)
  have k2s : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  have hpo2 : L.mem s2 (runVcpuA i) ≠ 0#u64 → VcWords H.omega H.frame (L.mem s2 (runVcpuA i)) := fun hnz => by
    rw [rv2]; exact hVc _ (hrv (by rw [← rv2]; exact hnz))
  have howV : L.mem s2 (runVcpuA i) ≠ 0#u64 → ownA (L.mem s2 (runVcpuA i)) ∈ H.omega ∧
      ownA (L.mem s2 (runVcpuA i)) ∉ H.frame := fun hnz => ⟨(ownA_vc (hpo2 hnz)).2.1, (ownA_vc (hpo2 hnz)).2.2⟩
  have co2 : L.mem s2 (scCoreA target) = cpu := L.mem_wr_same hal
  refine WP.spec_mono (WP.spec_and (migrate_tail_fV hA s2 a target i cpu Q2 R2 q2 hB2 hX2 hS2 hSg2 hi
    (by rw [(fl3 i hi).2.2]; exact htq) (by rw [(fl3 i hi).2.2]; exact htr) hcpu htS
    (fun _ => by rw [(fl3 i hi).1, hsci]; exact co2) hpo2)
    (smp.migrate_tcb.symV hA s2 a i cpu q2.tcbs q2.nodes z2 D2 (q2.aff i hi) hcpu hi q2.omega hpo2)) ?_
  rintro ⟨s3, a1⟩ ⟨⟨⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩, -, -, -, sc3, -, ea3⟩, D3, K3, z3, w3⟩
  have BK3 : BK s3 := ⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩
  have dk : DonK st H.tcbs H.replies H.scs s s3 :=
    (DonK.of_lv G2 (fun _ _ hk => (hk : False).elim) (fun c k hk => by rw [hk.2]; decide)
      fun _ _ hk => (hk : False).elim).trans (DonK.of_migV C2 hi howV w3)
  have Y3 : SymL st H Cs s3 := ⟨D3, YieldS.yk Y.yld hX.2.2.yt dk.toYKeep⟩
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun x => x = i ∨ x = target ∨ DbgIT st H.tcbs Cs s x) s s3 :=
    (LvK.ofLv G2 (fun _ _ hk => (hk : False).elim) (fun c k hk => Or.inr (Or.inl hk.1))
      (fun _ _ hk => (hk : False).elim) (fun _ hk => (hk : False).elim)).trans
    ((LvK.of_migV C2 hi howV w3 K3).mono fun x hx => by
      rcases hx with e | hx
      · exact Or.inl e
      · exact Or.inr (Or.inr (DbgIT.lv G2 (fun _ _ hk => (hk : False).elim) hx)))
  have WA : WritesIn st s s3 (fun b => b = scCoreA target ∨ (b = affA i ∨ DbgW st H.tcbs Cs s2 b ∨
      (L.mem s2 (runVcpuA i) ≠ 0#u64 ∧ b = ownA (L.mem s2 (runVcpuA i))))) := W2.trans w3
  have EM : EpM st H s s3 := EpM.ofK (ep_keptX h WA fun b _ hb => by
    rcases hb with rfl | (rfl | (⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩) | ⟨h0', rfl⟩)
    · exact Or.inl hm
    · exact Or.inr (Or.inl ⟨i, hi, 3520#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s2, k2s, rfl⟩))
    · exact Or.inl (howV h0').1)
  have M := NzX.ofLvK (E := fun x => x = i ∨ x = target ∨ x = 0#u64 ∨ LiveQ st H Cs s x)
    (K.mono fun x hx => by
      rcases hx with e | e | hq
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · by_cases q0 : x = 0#u64
        · exact Or.inr (Or.inr (Or.inl q0))
        · exact Or.inr (Or.inr (Or.inr (LiveW.q (Or.inl ⟨DbgIT.mem hz hq q0, Or.inr (Or.inr (Or.inr hq))⟩)))))
    (fun e he _ => EM.1 e he) (fun n hn _ => EM.2 n hn)
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  have isc3 : L.mem s3 (scA (L.idleW s3)) = L.mem s (scA (L.idleW s)) := by
    rw [dk.idle]
    have e1 : L.mem s2 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) :=
      G2.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => (hk : False).elim
    refine Eq.trans ?_ e1
    have hia := hT _ hI
    refine w3.mem_eq (scA_aligned hia) ?_
    rintro (e | hd | ⟨h0', e⟩)
    · exact field_ne (K1 := 3464#u64) (K2 := 3520#u64) hia hta (by simp) (by simp) (fun _ => by simp) e
    · exact notDbgW_field (K := 3464#u64) hT q2.nodes hI (by simp) ⟨by simp, by simp⟩ hd
    · exact out_ne_field (K := 3464#u64) (q.omega _ (howV h0').1) hI hia (by simp)
        (congrArg UScalar.val e)
  have co3 : L.mem s3 (scCoreA target) = cpu := by
    have := (q3.omega _ hm).1
    refine Eq.trans (w3.mem_eq hal ?_) co2
    rintro (e | hd | ⟨h0', e⟩)
    · exact out_ne_field (q.omega _ hm) hi hta (K := 3520#u64) (by simp) (congrArg UScalar.val e).symm
    · rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · exact out_ne_field (q.omega _ hm) hy (hT y hy) (K := 3576#u64) (by simp) (congrArg UScalar.val e).symm
      · exact out_ne_field (q.omega _ hm) hy (hT y hy) (K := 3584#u64) (by simp) (congrArg UScalar.val e).symm
      · exact out_ne_node (q2.omega _ hm) hc (q2.nodes c hc) (by rw [debug_val]; omega) (congrArg UScalar.val e).symm
    · exact (howV h0').2 (e ▸ hsg)
  have wO : WritesIn st s s3 (SspWO st H Cs Vc s) :=
    SspWO.trans (((W2.mono fun b hb => by
        rw [hb]; exact Or.inl (Or.inr (Or.inr (Or.inl hsg)))) : WritesIn st s s2 (SspWO st H Cs Vc s)))
      (w3.mono fun b hb => by
        rcases hb with rfl | hd | ⟨h0', rfl⟩
        · exact Or.inl (Or.inl ⟨i, hi, 3520#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr ⟨_, by rw [rv2]; exact hrv (by rw [← rv2]; exact h0'), rfl⟩))
  refine ⟨BK3, ea3.trans ea2, sc3.trans ((fl3 i hi).1.trans hsci), co3,
    { w := SspW.trans (((W2.mono fun b hb => ?_) : WritesIn st s s2 (SspW st H Cs Vc s)))
        (w3.mono fun b hb => ?_)
      lv := fun x hxt hxs hl => ?_, idle := dk.idle, isc := isc3, vr := VR.donK hX.2.1 dk, sym := Y3, wo := wO }⟩
  · rw [hb]; exact Or.inl (Or.inr (Or.inr (Or.inl hsg)))
  · rcases hb with rfl | hd | ⟨h0', rfl⟩
    · exact Or.inl (Or.inl ⟨i, hi, 3520#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨_, by rw [rv2]; exact hrv (by rw [← rv2]; exact h0'), vcpu.OWNER_CPU,
        by simp [vcpu.OWNER_CPU], by simp [vcpu.OWNER_CPU], rfl⟩)
  · by_cases hq : LiveQ st H Cs s x
    · exact hq
    · exact LvM.ofNzX M Y Y3 hz h0 x (fun e => by
        rcases e with e | e | e | e
        · exact hxt e
        · exact hxs e
        · exact LiveQ.ne0 h0 hl e
        · exact hq e) hl

end Fl4ProofsA64.P1.W7.R.ST
