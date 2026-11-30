/-
# P2 (localvm, line P2-LVM gen 1): **`localvm.finish` on the guarded store after a step** (once, for any state)

The VM local paths end with `finish` (`schedule`, `activate_thread`, `vcpu.check`) at a state `X` reached from the
entry `s` by a step that kept the scheduler's words. `local_vm_exit`'s walks prove this inline at their own states
(`vexit_accG_np` / `vexit_accG_pW`); here it is stated once over the state `X`:

* `lvm_relRd`: the release head's words at any `Y` keeping the node's release head, every thread's SC word and every
  SC's words are `IrqRd` words of `s` (`resume_hsw_hfr`'s `hrs`);
* **`lvm_finishQ`**: at `X` with the kernel base and the core of `s`, this core's node words but `CUR_TIME` /
  `CONSUMED`, every thread's words but the current thread's registers and `STATE`, every SC's words, the quiet
  schedule facts (no due timer, `RelNone`, `RESUME_CURRENT`) and the current thread not restarting, `finish` on any
  `GRd` / `GWr` store answering the `IrqRd` reads and the `IrqWr` writes of `s` is the real one, given that the last
  `vcpu.check` is (`hvc`, at every state `schedTail` can reach from `X` writing only outside the current thread's TCB,
  this core's `CUR_THREAD` and the caller's `Bx`-complement).

No named premises.
-/
import Fl4Proofs.P2.AccessLvmEnterD
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **The release head's words at `Y`** (module docstring). -/
theorem lvm_relRd {s Y : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w) (kY : L.ksb Y = L.ksb s) (cY : L.cpu Y = L.cpu s)
    (eh : L.mem Y (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD))
    (sY : ∀ y ∈ T, L.mem Y (scA y) = L.mem s (scA y))
    (gY : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem Y b = L.mem s b)
    (h1 : L.mem Y (rhA (L := L) Y) ≠ 0#u64) :
    L.mem Y (rhA (L := L) Y) ∈ T ∧ R (scA (L.mem Y (rhA (L := L) Y))) ∧
    SCq st Y Ω (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) (Z (L.mem Y (scA (L.mem Y (rhA (L := L) Y))))) ∧
    L.rmax Y (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) ≠ 0#u64 ∧
    (∀ b, InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) (Z (L.mem Y (scA (L.mem Y (rhA (L := L) Y))))) b →
      Aligned b → R b) ∧
    (L.mem Y (scA (L.mem Y (rhA (L := L) Y))) ≠ L.cscW s → ∀ b,
      InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) (Z (L.mem Y (scA (L.mem Y (rhA (L := L) Y))))) b →
      Outside b (L.cscW s) (Z (L.cscW s))) := by
  have e0 : L.mem Y (rhA (L := L) Y) = L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) := by
    show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
    rw [cY, nodeAt_of_ksb kY, eh]
  rw [e0] at h1 ⊢
  obtain ⟨q1, -, -, q4, q5⟩ := rel_facts hI h1
  rw [sY _ q1]
  have hq := scq_of hI.2.2.1.1 hI.2.2.2.2 q4
  refine ⟨q1, gRd _ (by rw [scA_eq]; exact field_aligned (hI.1.choose_spec.choose_spec.tcbs _ q1) (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))),
    scq_agree' hq (fun b hb hin => gY _ q4 b hb hin), ?_,
    fun b hb ha => gRd _ ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr hb⟩)))), fun hn b hb => ?_⟩
  · unfold LawfulStore.rmax
    rw [gY _ q4 _ hq.2.2.2.2 hq.2.2.2.1]
    exact q5
  · have := hI.2.2.1.1.scDisj _ q4 _ hI.2.2.1.2.2.cur hn
    unfold Outside; unfold InSC at hb; omega

set_option maxHeartbeats 4000000 in
/-- **`finish` after a step that kept the scheduler's words** (module docstring). -/
theorem lvm_finishQ {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s X : S} {a : A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hsct : L.mem s (scA (L.curW s)) = L.cscW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (hmx0 : L.rmax s (L.cscW s) ≠ 0#u64)
    (kX : L.ksb X = L.ksb s) (cX : L.cpu X = L.cpu s)
    (ndX : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      L.mem X (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o))
    (tfX : ∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
      L.mem X (core.num.U64.wrapping_add z K) = L.mem s (core.num.U64.wrapping_add z K))
    (scX : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem X b = L.mem s b)
    (hTX : L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem X (L.nodeAt X (L.cpu X) layout.node.CUR_TIME) <
        L.mem X (tdA (L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN))))
    (hRX : RelNone st X) (hactX : L.actionW X = sched.ACTION_RESUME_CURRENT)
    (hnr : L.mem X (stA (L.curW s)) ≠ sched.TS_RESTART)
    {Bx : U64 → Prop} (hBn : ∀ o : U64, o.val < 4288 → Bx (L.nodeAt s (L.cpu s) o))
    (hBs : ∀ b, Aligned b → InSC (L.cscW s) (Z (L.cscW s)) b → Bx b)
    (hvc : ∀ (Y : S) (a' : A), WritesIn st X Y (fun b => ((∀ K : U64, K.val < 4096 →
        b ≠ core.num.U64.wrapping_add (L.curW s) K) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∧ Bx b) →
      vcpu.check gS ar Y a' (L.curW s) = vcpu.check st ar Y a' (L.curW s)) :
    localvm.finish gS ar X a = localvm.finish st ar X a := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  obtain ⟨nR, cR, scR, rMx, rCore⟩ := lvm_curRd hI gRd
  have eXN : ∀ o, L.nodeAt X (L.cpu X) o = L.nodeAt s (L.cpu s) o := fun o => by rw [cX, nodeAt_of_ksb kX]
  have hcurX : L.curW X = L.curW s := by
    unfold LawfulStore.curW
    rw [eXN]
    exact ndX _ (by rw [curth_val]; omega) (by rw [curth_val]) (by rw [curth_val]; omega) (by rw [curth_val]; omega)
  have hcsX : L.cscW X = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [eXN]
    exact ndX _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC])
  have tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → 3328 < K.val →
      L.mem X (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K h1 h2 h3 => tfX _ hcT K h1 h2 (fun _ => Or.inr h3)
  have scXc : L.mem X (scA (L.curW s)) = L.cscW s := by
    rw [scA_eq, tK _ (by simp) (by simp) (by simp), ← scA_eq]; exact hsct
  have scKX : ∀ y ∈ T, L.mem X (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact tfX y hy _ (by simp) (by simp) (fun _ => Or.inr (by simp))
  have hNX : NodePlaced st T X (L.cpu X) := by rw [cX]; exact hN.ksb kX
  have hcCX : L.cpu X ∈ Cs := by rw [cX]; exact hcC
  have hOX : ∀ b ∈ Ω, OutsideObjs st T Cs X b := fun b hb => (h0.omega b hb).ksb kX
  have hcqX : SCq st X Ω (L.cscW s) (Z (L.cscW s)) := scq_agree' hcq (fun b hb hin => scX _ hcs b hb hin)
  have nW : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → W (L.nodeAt s (L.cpu s) o) := fun o h1 h2 =>
    gWr _ (nodeAt_aligned hN h1 h2) (Or.inl ⟨o, h1, h2, rfl⟩) (fun e => by
      rw [stA_eq] at e; exact node_ne_field hN h1 hcT ht' (by simp) e)
  have cW : ∀ K : U64, 256 ≤ K.val → K.val < 3328 → K.val % 8 = 0 →
      W (core.num.U64.wrapping_add (L.curW s) K) := fun K h1 h2 h3 =>
    gWr _ (field_aligned ht' (by omega) h3) (Or.inr (Or.inl ⟨K, h1, by omega, h3, rfl⟩)) (fun e => by
      rw [stA_eq] at e
      exact tcb_word_ne ht' ht' (by omega) (by simp) (fun _ h => by simp at h; omega) e)
  have hScW : ScAcc R W (L.cscW s) (Z (L.cscW s)) := ⟨fun b ha hb => scR b hb ha, fun b h1 h2 =>
    gWr _ h1 (Or.inr (Or.inr (Or.inl h2))) (fun e => by
      rw [stA_eq] at e
      exact out_ne_field (h0.omega b (hcq.2.1 b h1 ⟨by have := h2.1; omega, h2.2⟩)) hcT ht' (by simp)
        (congrArg UScalar.val e).symm),
    gWr _ hcq.2.2.1.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun e => by
      rw [stA_eq] at e
      exact out_ne_field (h0.omega _ (hcq.2.1 _ hcq.2.2.1.2 hcq.2.2.1.1)) hcT ht' (by simp)
        (congrArg UScalar.val e).symm)⟩
  obtain ⟨rSt, rSc, rIq, rYt⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧ R (inqA (L.curW s)) ∧
      R (yieldA (L.curW s)) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ?_, ?_, ?_⟩ <;>
      exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rFi : R (regA (L.curW s) layout.reg.FAULT_IP) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hK' : K.val = 392 := by rw [hK]; simp [layout.reg.FAULT_IP]
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have wNx : W (regA (L.curW s) layout.reg.NEXT_IP) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])
    have hK' : K.val = 368 := by rw [hK]; simp [layout.reg.NEXT_IP]
    rw [e]; exact cW K (by omega) (by omega) (by omega)
  have ndRW : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      R (L.nodeAt X (L.cpu X) o) ∧ W (L.nodeAt X (L.cpu X) o) := fun o h1 h2 => by
    rw [eXN]; exact ⟨nR o h1 h2, nW o h1 h2⟩
  have ehX : L.mem X (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) :=
    ndX _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
  have tmX : L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) ≠ 0#u64 →
      L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) ∈ T ∧
      R (tdA (L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN))) := by
    have et : L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) =
        L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) := by
      rw [eXN]
      exact ndX _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
    rw [et]
    intro hne
    have q1 := (tmin_facts (BXI.blk hI) hcC hne).1
    exact ⟨q1, gRd _ (field_aligned (hT _ q1) (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, Or.inl ⟨3528#u64, by simp, rfl⟩⟩)))))⟩
  have hres := resume_hsw_hfr (gS := gS) ar hA X a (zc := Z (L.cscW s)) hcCX hNX hT hOX
    (by rw [hcurX]; exact hcT) (by rw [hcurX, hcsX]; exact scXc) (by rw [hcsX]; exact hcqX)
    (by rw [hcsX]; unfold LawfulStore.rmax; rw [scX _ hcs _ hcq.2.2.2.2 hcq.2.2.2.1]; exact hmx0)
    ndRW (by rw [hcsX]; exact hScW) (by rw [hcurX]; exact rSc) (by rw [kX]; exact hD2)
    (fun hne => by
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := lvm_relRd hI gRd kX cX ehX scKX scX hne
      exact ⟨_, q1, q2, q3, q4, q5, by rw [hcsX]; exact q6, fun e => by rw [e, hcsX]⟩)
    (fun hne => tmX hne)
  have gsc : sched.schedule gS ar X a = sched.schedule st ar X a :=
    sched.schedule.guard_nodue ar X a ndRW (fun hne => (tmX hne).2) hTX
      (fun hne => by
        obtain ⟨-, q2, q3, q4, q5, -⟩ := lvm_relRd hI gRd kX cX ehX scKX scX hne
        exact ⟨q2, PathObl.ScAcc.head (W := fun _ => True)
          ⟨fun b ha hb => q5 b hb ha, fun _ _ _ => trivial, trivial⟩ (q3.1 q4)⟩)
      hRX hactX hres.1 hres.2
  refine localvm.finish.guardP ar X a gsc fun s4 a4 esc => ?_
  have hfp := schedTail_fp ar hA X a (zc := Z (L.cscW s))
    (B := fun b => ((∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add (L.curW s) K) ∧
      b ≠ L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∧ Bx b)
    hcCX hNX hT hOX (by rw [hcurX]; exact hcT) (by rw [hcurX, hcsX]; exact scXc) (by rw [hcsX]; exact hcqX)
    (fun o ho h8 hz => by
      rw [eXN]
      refine ⟨⟨fun K hK => node_ne_field hN ho hcT ht' hK, fun e => hz ?_⟩, hBn o ho⟩
      have e' := congrArg UScalar.val e
      rw [nodeAt_val hN ho, nodeAt_val hN (by rw [curth_val]; omega), curth_val] at e'
      omega)
    (fun b hb hin => by
      rw [hcsX] at hin
      have ho := h0.omega b (hcq.2.1 b hb hin)
      exact ⟨⟨fun K hK e => out_ne_field ho hcT ht' hK (congrArg UScalar.val e).symm,
        fun e => out_ne_node ho hcC hN (by rw [curth_val]; omega) (congrArg UScalar.val e).symm⟩, hBs b hb hin⟩)
  rw [← schedule_resume ar X a hTX hRX hactX, esc, WP.spec_ok] at hfp
  have w := hfp
  have k4 : L.ksb s4 = L.ksb s := w.1.trans kX
  have c4 : L.cpu s4 = L.cpu s := w.2.1.trans cX
  have e4N : ∀ o, L.nodeAt s4 (L.cpu s4) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c4, nodeAt_of_ksb k4]
  have hcur4 : L.curW s4 = L.curW s := by
    have m4 : L.mem s4 (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) =
        L.mem X (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
      w.mem_eq (nodeAt_aligned hN (by rw [curth_val]; omega) (by rw [curth_val])) (fun hb => hb.1.2 rfl)
    have hc := hcurX
    unfold LawfulStore.curW at hc ⊢
    rw [eXN] at hc
    rw [e4N, m4]
    exact hc
  have tK4 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s4 (core.num.U64.wrapping_add (L.curW s) K) = L.mem X (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K hK h8 => w.mem_eq (field_aligned ht' hK h8) (fun hb => hb.1.1 K hK rfl)
  have hy4 : L.mem s4 (yieldA (L.curW s)) = 0#u64 := by
    unfold yieldA
    rw [tK4 _ (by simp) (by simp), tK _ (by simp) (by simp) (by simp)]
    exact hy0
  have hnr4 : L.mem s4 (stA (L.curW s)) ≠ sched.TS_RESTART := by
    rw [stA_eq, tK4 _ (by simp) (by simp), ← stA_eq]; exact hnr
  have sc4 : L.mem s4 (scA (L.curW s)) = L.cscW s := by
    rw [scA_eq, tK4 _ (by simp) (by simp), ← scA_eq]; exact scXc
  have nrm4 : NodeSt (L := L) R W s4 := by
    unfold PathObl.NodeSt
    rw [e4N, e4N]
    exact ⟨nR _ (by rw [curth_val]; omega) (by rw [curth_val]), nR _ (by rw [act_val]; omega) (by rw [act_val]),
      nW _ (by rw [act_val]; omega) (by rw [act_val])⟩
  refine ⟨activate_thread.gw ar s4 a4 hcur4 ht' hy4 nrm4 rYt rSt rFi wNx (fun hr => absurd hr hnr4) rSc
    (by rw [sc4]; exact rMx) rIq, fun s5 a5 e5 => ?_⟩
  rw [activate_id ar s4 a4 (by rw [hcur4]; exact hy4) (by rw [hcur4]; exact hnr4)] at e5
  obtain ⟨rfl, rfl⟩ : s4 = s5 ∧ a4 = a5 := by
    have e := ok_inj_ff e5
    simp only [Prod.mk.injEq] at e
    exact e
  refine ⟨by rw [e4N]; exact nR _ (by rw [curth_val]; omega) (by rw [curth_val]), fun t' et => ?_⟩
  rw [cur_thread_ok, hcur4] at et
  rw [← ok_inj_ff et]
  exact hvc s4 a4 w

end

end Fl4Proofs.P2
