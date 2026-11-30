/-
# P2 (localvm, line P2-LVM gen 4): **the VM local paths' prefix facts and their guarded `finish` after a frame**

The SysVMEnter and VCPU-invocation local paths (`P2/AccessLvmEnterA.lean`, `P2/AccessLvmInvA.lean`) share their
head and prefix (`syscall_prefix`, the budget and wake checks) and end with `finish`. Stated once here:

* `lvm_pre`: after `syscall_prefix` at the entry `s` (P1's `BXI`): the kernel base and the core kept, every thread
  word but the caller's `FAULT_IP` kept, this core's node words but `CUR_TIME` / `CONSUMED` kept, `Ω` kept, `BXI`
  again, the words outside every object kept, the current thread and SC kept (`set_timer_prefix`,
  `prefix_writes`);
* `lvm_headRd`: at an entry whose `sched_quiet` check passed with the current thread on the current SC, the action
  is `RESUME_CURRENT`, the SC's `REFILL_MAX` is nonzero and its head words are readable at every state keeping the
  SCs (`RdHead`);
* **`lvm_finishW`**: `finish` on a guarded store after a step from the post-prefix state `s1` (the wake check
  passed there) to `X` writing only words `D` outside this core's node, every thread's words but the current
  thread's registers / `STATE` (offsets `256 … 3328`) and every SC: `lvm_finishQ` with its frame premises derived.

No named premises.
-/
import Fl4Proofs.P2.AccessLvmEnterF
import Fl4Proofs.P2.AccessIoMid
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (ScAcc RdHead)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **After `syscall_prefix`** (module docstring). -/
theorem lvm_pre (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (epre : localvm.syscall_prefix st ar s a (L.curW s) = ok (s1, a1)) :
    L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
    (∀ {u K : U64}, u ∈ T → K.val < 4096 → K.val % 8 = 0 → (u = L.curW s → K.val ≠ 392) →
      L.mem s1 (core.num.U64.wrapping_add u K) = L.mem s (core.num.U64.wrapping_add u K)) ∧
    (∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      L.mem s1 (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o)) ∧
    (∀ b ∈ Ω, L.mem s1 b = L.mem s b) ∧ BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ∧
    (∀ b, OutsideObjs st T Cs s b → L.mem s1 b = L.mem s b) ∧ L.curW s1 = L.curW s ∧ L.cscW s1 = L.cscW s := by
  have h0 := hI.1.choose_spec.choose_spec
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have epre' := epre
  unfold localvm.syscall_prefix at epre'
  obtain ⟨nx, -, epre'⟩ := bind_eq_ok epre'
  try simp only [lift, bind_ok] at epre'
  obtain ⟨s0, es0, eu⟩ := bind_eq_ok epre'
  obtain ⟨k1, c1, uK, hnode1, agΩ1, hB1⟩ := set_timer_prefix ar hA hI rfl (cur_thread_ok s) es0 eu
  have wP := PathObl.prefix_writes ar hA h0.tcbs hN h0.curT es0 eu
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  refine ⟨k1, c1, uK, hnode1, agΩ1, hB1, fun b hb => PathObl.pre_out wP hN hcC h0.curT h0.tcbs hb, ?_, ?_⟩
  · unfold LawfulStore.curW
    rw [e1N]
    exact hnode1 _ (by rw [curth_val]; omega) (by rw [curth_val]) (by rw [curth_val]; omega)
      (by rw [curth_val]; omega)
  · unfold LawfulStore.cscW LawfulStore.nodeA
    rw [e1N]
    exact hnode1 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC])

/-- **The head's scheduler facts** (module docstring). -/
theorem lvm_headRd {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w) (hsct : L.mem s (scA (L.curW s)) = L.cscW s)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true) :
    L.actionW s = sched.ACTION_RESUME_CURRENT ∧ L.rmax s (L.cscW s) ≠ 0#u64 ∧
      ∀ Y : S, (∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem Y b = L.mem s b) →
        RdHead (L := L) R Y (L.cscW s) := by
  have hcT : L.curW s ∈ T := hI.1.choose_spec.choose_spec.curT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  have hact0 : L.actionW s = sched.ACTION_RESUME_CURRENT := sq_true eq
  have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := hI.2.1.resume (hact0.trans resume_val)
  have hAc : L.cscW s ∈ Ac := by
    rw [← hsct]
    exact hI.2.1.sact _ hcT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact0.trans resume_val, rfl⟩))))) hsc0
  have hmx0 : L.rmax s (L.cscW s) ≠ 0#u64 := (hI.2.2.2.2.act _ hcs).1 hAc
  obtain ⟨-, -, scR, -, -⟩ := lvm_curRd hI gRd
  have hSc : ScAcc R (fun _ => True) (L.cscW s) (Z (L.cscW s)) :=
    ⟨fun b ha hb => scR b hb ha, fun _ _ _ => trivial, trivial⟩
  exact ⟨hact0, hmx0, fun Y ag => hSc.head ((scq_agree' hcq (fun b hb hin => ag _ hcs b hb hin)).1 (by
    unfold LawfulStore.rmax; rw [ag _ hcs _ hcq.2.2.2.2 hcq.2.2.2.1]; exact hmx0))⟩

set_option maxHeartbeats 4000000 in
/-- **`finish` after a frame from the post-prefix state, guarded** (module docstring). -/
theorem lvm_finishW {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s1 X : S} {a a1 a3 : A} {now : U64} {D : U64 → Prop}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hsct : L.mem s (scA (L.curW s)) = L.cscW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)
    (epre : localvm.syscall_prefix st ar s a (L.curW s) = ok (s1, a1)) (enow : sched.cur_time st s1 = ok now)
    (eaq : localvm.awaken_quiet st s1 (L.cpu s) now = ok true) (w : WritesIn st s1 X D)
    (dF : ∀ b, D b → (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b) ∧
      (∀ z ∈ T, ∀ K : U64, K.val < 4096 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
        core.num.U64.wrapping_add z K ≠ b) ∧ (∀ c ∈ Scs, ¬ InSC c (Z c) b))
    (hnr : L.mem X (stA (L.curW s)) ≠ sched.TS_RESTART)
    {Bx : U64 → Prop} (hBn : ∀ o : U64, o.val < 4288 → Bx (L.nodeAt s (L.cpu s) o))
    (hBs : ∀ b, Aligned b → InSC (L.cscW s) (Z (L.cscW s)) b → Bx b)
    (hvc : ∀ (Y : S) (a' : A), WritesIn st X Y (fun b => ((∀ K : U64, K.val < 4096 →
        b ≠ core.num.U64.wrapping_add (L.curW s) K) ∧ b ≠ L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∧ Bx b) →
      vcpu.check gS ar Y a' (L.curW s) = vcpu.check st ar Y a' (L.curW s)) :
    localvm.finish gS ar X a3 = localvm.finish st ar X a3 := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  obtain ⟨k1, c1, uK, hnode1, agΩ1, hB1, -, -, -⟩ := lvm_pre ar hA hI epre
  obtain ⟨hact0, hmx0, -⟩ := lvm_headRd (R := R) hI gRd hsct eq
  obtain ⟨edue, erel⟩ := aq_true eaq
  have agS1 : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem s1 b = L.mem s b := fun c hc b hb hin =>
    agΩ1 b ((scq_of hI.2.2.1.1 hI.2.2.2.2 hc).2.1 b hb hin)
  have kX : L.ksb X = L.ksb s := w.1.trans k1
  have cX : L.cpu X = L.cpu s := w.2.1.trans c1
  have nd1X : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X (L.nodeAt s (L.cpu s) o) = L.mem s1 (L.nodeAt s (L.cpu s) o) := fun o ho h8 =>
    w.mem_eq (nodeAt_aligned hN ho h8) (fun hb => (dF _ hb).1 o ho rfl)
  have tX1 : ∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
      L.mem X (core.num.U64.wrapping_add z K) = L.mem s1 (core.num.U64.wrapping_add z K) :=
    fun z hz K hK h8 hne => w.mem_eq (field_aligned (hT z hz) hK h8) (fun hb => (dF _ hb).2.1 z hz K hK hne rfl)
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have nd1X' : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X (L.nodeAt s1 (L.cpu s1) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := fun o ho h8 => by
    rw [e1N]; exact nd1X o ho h8
  have tdX : ∀ y ∈ T, L.mem X (tdA y) = L.mem s1 (tdA y) := fun y hy =>
    tX1 y hy 3528#u64 (by simp) (by simp) (fun _ => Or.inr (by simp))
  have scKX : ∀ y ∈ T, L.mem X (scA y) = L.mem s1 (scA y) := fun y hy =>
    tX1 y hy 3464#u64 (by simp) (by simp) (fun _ => Or.inr (by simp))
  have hcC1 : L.cpu s1 ∈ Cs := by rw [c1]; exact hcC
  have hm1 := (TInv.tm (BXI.blk hB1)).min _ hcC1
  have hnow : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_TIME) = now := by
    rw [cur_time_ok] at enow; exact ok_inj_ff enow
  have hTX : L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem X (L.nodeAt X (L.cpu X) layout.node.CUR_TIME) <
        L.mem X (tdA (L.mem X (L.nodeAt X (L.cpu X) layout.node.TIMER_MIN))) := by
    have ndX3 := nodue_ag (Y := X) w.1 w.2.1 hm1
      (nd1X' _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tdX
      (td_false (by rw [c1]; exact edue))
    have hct : L.mem X (L.nodeAt X (L.cpu X) layout.node.CUR_TIME) = now := by
      rw [w.2.1, nodeAt_of_ksb w.1, nd1X' _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact hnow
    rw [hct]; exact ndX3
  have ndX : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      L.mem X (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 h40 h48 =>
    (nd1X o ho h8).trans (hnode1 o ho h8 h40 h48)
  have hactX : L.actionW X = sched.ACTION_RESUME_CURRENT := by
    have e := hact0
    unfold LawfulStore.actionW at e ⊢
    rw [cX, nodeAt_of_ksb kX,
      ndX _ (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)]
    exact e
  exact lvm_finishQ (gS := gS) (a := a3) ar hA hI gRd gWr hD2 hsct hy0 hmx0 kX cX ndX
    (fun z hz K hK h8 hne => (tX1 z hz K hK h8 hne).trans (uK hz hK h8 (fun e => by have := hne e; omega)))
    (fun c hc b hb hin => (w.mem_eq hb (fun hd => (dF _ hd).2.2 c hc hin)).trans (agS1 c hc b hb hin)) hTX
    (rel_ag hB1 w.1 w.2.1 nd1X' scKX (fun c hc b hb hin => w.mem_eq hb (fun hd => (dF _ hd).2.2 c hc hin))
      (rel_false (by rw [c1]; exact erel)))
    hactX hnr hBn hBs hvc

end

end Fl4Proofs.P2
