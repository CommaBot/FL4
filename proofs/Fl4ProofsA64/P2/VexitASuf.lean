/-
# P2 (AArch64 vcpu run, line P2-A64V gen 5): the budget is still sufficient after the exit's `complete_run`

The exit checks `sporadic.sufficient st ar X1 a1 csc (consumed X1)` after `update_timestamp` (state `X1`, Arch state
`a1`); its accepted tail then runs `complete_run` (to `(s2, a2)`) and `check_budget` at `(s2, a2)`. To use P2-A64T's
`Fl4ProofsA64.P2.sched.check_budget.guard_suf` there, the second check must take the sufficient branch too
(`hsuf`). This module proves it:

* **`WcetConst ar`** [P]: `kernel_wcet_ticks` does not depend on the Arch state (it is a boot constant), so
  `sporadic.min_budget ar a2 = sporadic.min_budget ar a1` although `complete_run` changed the Arch state
  (`vcpu_flush_state`);
* `vxa_suff_congr`: `sufficient` at two states and Arch states agreeing on the SC's head index and head refill;
* `CrF U vc ct n` and **`vxa_crun_fw`**: `complete_run ct` writes only `CrW U vc ct` (P2-A64's set of the run
  frame `U`, `RUN_CALLER`, `RUN_VCPU`, `ct`'s registers), `ct`'s `STATE` and this core's `SCHED_ACTION` word `n`
  (P1's `read_state_to_frame.fw`, `vck_regs`, `sts_fine`, `vck_vm_tail`; `set_vm_root` keeps the store);
* `vxa_crf_keep` / `vxa_crf_node`: such a step keeps every aligned word outside user memory, the VCPUs, the
  current thread and `n`, and this core's node words other than `SCHED_ACTION`;
* **`vxa_hsuf`**: `guard_suf`'s `hsuf` at `(s2, a2)` from the exit's own check at `(X1, a1)`.

Premise: `WcetConst` [P] (only `vxa_suff_congr` / `vxa_hsuf` use it: the exit's accepted half). Everything else is
hypotheses (`VBase`, `XKeep`, the run frame `U` in user memory, `vc` a VCPU of the layout).

Gen 7: `vxa_hsufK2` (gen 6, moved here from `P2/VexitAHvcR.lean`, statement unchanged) is the keep-fact form;
`vxa_hsuf` is its corollary (`vxa_crf_node` / `vxa_crf_keep` give the keeps).
-/
import Fl4ProofsA64.P2.VexitAFin
import Fl4ProofsA64.P1.QueueSlotTyDec
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu)

/-- **[P] The kernel's WCET in ticks is an Arch constant**: `machine.Arch.kernel_wcet_ticks` answers the same at
every Arch state. fl4-arch-aarch64 (`crates/fl4-arch-aarch64/src/arch.rs:95-97`): `kernel_wcet_ticks` returns
`timer::us_to_ticks(timer::KERNEL_WCET_US)`, a boot constant (the timer frequency is read once at boot); x86_64's
platform model fixes the same constant (`Fl4Proofs/P2/LocPlatModel.lean`: `kernel_wcet_ticks := fun _ => ok
⟨Fl4Spec.kernelWCETTicks⟩`). Used for the exit's accepted half (`vxa_hsuf`); reusable for `decode_run`. -/
def WcetConst {A : Type} (ar : machine.Arch A) : Prop :=
  ∀ a a' : A, ar.kernel_wcet_ticks a = ar.kernel_wcet_ticks a'

section suf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}

/-- `sufficient` reads the SC's head refill and the WCET only. -/
theorem vxa_suff_congr (hw : WcetConst ar) {X Y : S} (a b : A) (sc : obj.Sc) (u : U64)
    (hh : L.rhead Y sc = L.rhead X sc)
    (hr : L.refill Y sc (L.rhead X sc) = L.refill X sc (L.rhead X sc)) :
    sporadic.sufficient st ar Y b sc u = sporadic.sufficient st ar X a sc u := by
  unfold sporadic.sufficient sporadic.capacity sporadic.min_budget
  rw [eq_of_spec_fd (sporadic.head.spec (L := L) Y sc), eq_of_spec_fd (sporadic.head.spec (L := L) X sc), hh, hr,
    hw b a]

end suf

/-! ## `complete_run`'s write set -/

section fw
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

/-- What `complete_run ct` writes: `CrW U vc ct`, `ct`'s `STATE` and the node word `n` (`SCHED_ACTION`). -/
def CrF (U : Set U64) (vc ct n b : U64) : Prop :=
  CrW U vc ct b ∨ b = stA ct ∨ b = n

set_option maxHeartbeats 4000000 in
/-- **`complete_run ct`, generic in its last step**: any `P` that holds at `X1` (when `RUN_VCPU` is null) and after `set_thread_state ct
RUNNING` at every state reached from `X1` by `CrW` writes holds after `complete_run` (`set_vm_root` keeps the
store). -/
theorem vxa_crun_fwG (hA : P0.ArchTotal ar) {U : Set U64} (X1 : S) (a1 : A) (ct stop w1 w2 w3 : U64)
    (hta : TcbAddr ct) (hbuf : RunBuf st U X1 ct) (hal : ∀ b ∈ U, Aligned b)
    (hcA : Aligned (core.num.U64.wrapping_add (L.mem X1 (runVcpuA ct)) vcpu.RUN_CALLER)) {P : S → Prop}
    (h0 : L.mem X1 (runVcpuA ct) = 0#u64 → P X1)
    (hP : ∀ s10, WritesIn st X1 s10 (CrW U (L.mem X1 (runVcpuA ct)) ct) →
      sched.set_thread_state st s10 ct sched.TS_RUNNING ⦃ s11 => P s11 ⦄) :
    vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3 ⦃ s' _ => P s' ⦄ := by
  have aR : Aligned (core.num.U64.wrapping_add ct 3672#u64) := field_aligned hta (by simp) (by simp)
  unfold vcpu.complete_run
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq, L.write_eq]
  by_cases hv0 : L.mem X1 (core.num.U64.wrapping_add ct 3672#u64) = 0#u64
  · rw [if_pos hv0]; exact (WP.spec_ok _).2 (h0 hv0)
  rw [if_neg hv0]
  refine WP.spec_bind (hA.vcpu_flush_state _ _ _) fun a2 _ => ?_
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st X1 s2 (· ∈ U)) ?_ fun s2 wc => ?_
  · split
    · have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
        simp [obj.Tcb.slot, lift, sbWordA]
      rw [hs, bind_ok]
      refine WP.spec_bind (spec_eq' (P0.obj.Slot.cap.p0 st (sbWordA ct) X1 L.total)) fun c hc0 => ?_
      obtain ⟨hc, -⟩ := hc0
      cases c
      all_goals try exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      rename_i ptr size rights dev c1 c2 c3 c4
      refine WP.spec_bind (spec_eq' (P0.capability.FrameSize.bits.p0 size)) fun bits ⟨hbits, _⟩ => ?_
      have h63 : (bits &&& 63#u64).val < 64 := by
        rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)
      refine WP.spec_bind (spec_eq' (P0.one_shift_positive _ h63)) fun sz ⟨hsz, _⟩ => ?_
      by_cases hd : dev = true
      · rw [if_pos hd]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      rw [if_neg hd]
      split
      · rename_i hrw
        split
        · rename_i ho
          split
          · rename_i hlt
            have hlt' : (L.mem X1 (core.num.U64.wrapping_add (L.mem X1 (core.num.U64.wrapping_add ct 3672#u64))
                vcpu.RUN_OFFSET)).val < sz.val := hlt
            step as ⟨i7, hi7⟩
            split
            · rename_i hge
              have hge' : 1024 ≤ i7.val := by scalar_tac
              have hF := hbuf ptr size rights dev c1 c2 c3 c4 bits sz hc (by simpa using hd) hrw hbits hsz
                ho hlt' (by unfold runOffA runVcpuA; omega)
              exact vcpu.read_state_to_frame.fw hA X1 a2 _ _ _ hF hal
            · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
          · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
        · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
    · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  have wd := (wc.trans (writesIn_wr (v := 0#u64) hcA)).trans (writesIn_wr (v := 0#u64) aR)
  refine vck_regs _ ct stop w1 w2 w3 hta fun s10 w10 => ?_
  have w4 := wd.trans w10
  refine WP.spec_bind (hP s10 (w4.mono fun b hb => ?_)) fun s11 h11 => vck_vm_tail hA s11 a2 ct h11
  rcases hb with ((hu | e) | e) | hr
  · exact Or.inl hu
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr hr))

/-- **`complete_run ct`'s write set** (module docstring). -/
theorem vxa_crun_fw (hA : P0.ArchTotal ar) {T U : Set U64} (X1 : S) (a1 : A) (ct stop w1 w2 w3 : U64)
    (hta : TcbAddr ct) (hN : NodePlaced st T X1 (L.cpu X1)) (hbuf : RunBuf st U X1 ct)
    (hal : ∀ b ∈ U, Aligned b)
    (hcA : Aligned (core.num.U64.wrapping_add (L.mem X1 (runVcpuA ct)) vcpu.RUN_CALLER)) :
    vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3 ⦃ s' _ => WritesIn st X1 s'
      (CrF U (L.mem X1 (runVcpuA ct)) ct (L.nodeAt X1 (L.cpu X1) layout.node.SCHED_ACTION)) ⦄ :=
  vxa_crun_fwG ar hA X1 a1 ct stop w1 w2 w3 hta hbuf hal hcA (fun _ => WritesIn.refl _ _) fun s10 w10 => by
    have hN10 : NodePlaced st T s10 (L.cpu s10) := by rw [w10.2.1]; exact hN.ksb w10.1
    have e10 : L.nodeAt s10 (L.cpu s10) layout.node.SCHED_ACTION =
        L.nodeAt X1 (L.cpu X1) layout.node.SCHED_ACTION := by
      rw [w10.2.1, nodeAt_of_ksb w10.1]
    refine WP.spec_mono (W7.R.ST.sts_fine s10 ct sched.TS_RUNNING hN10 hta) fun s11 w11 => ?_
    refine (w10.trans w11).mono fun b hb => ?_
    rcases hb with h | e | e
    · exact Or.inl h
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (e.trans e10))

end fw

/-! ## What such a step keeps -/

section keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

/-- A `CrF` step keeps every aligned word outside user memory and the VCPUs (region `.none`), the current
thread's region and the node word `n`. -/
theorem vxa_crf_keep (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {U : Set U64}
    (hUu : ∀ b ∈ U, b ∈ K.user) {vc : U64} (hvK : vc ∈ K.vcpus) (hf : vc.val + 4096 ≤ 2 ^ 64)
    {X1 s2 : S} {n : U64} (w : WritesIn st X1 s2 (CrF U vc (L.curW s) n)) {b : U64} (ha : Aligned b)
    (h1 : region K.toKLayout b ≠ .none) (h2 : region K.toKLayout b ≠ .tcb (L.curW s)) (h3 : b ≠ n) :
    L.mem s2 b = L.mem X1 b := by
  have ht := P.hT _ P.cT
  refine w.2.2 b ha ?_
  rintro ((hu | e | e | ⟨K', k1, k2, -, e⟩) | e | e)
  · exact h1 (P.lay.base.user _ (hUu _ hu)).1
  · have hv : (core.num.U64.wrapping_add vc vcpu.RUN_CALLER).val = vc.val + 24 := by
      rw [vlj_wa_val (p := vc) (o := vcpu.RUN_CALLER) (by simp; omega)]; simp
    have hin : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) := ⟨hvK, by unfold InW; omega⟩
    exact h1 (by rw [e]; exact hK.none _ _ hin)
  · exact h2 (by rw [e]; exact P.lay.base.tcbw _ ht 3672#u64 (by simp) (by simp))
  · exact h2 (by rw [e]; exact P.lay.base.tcbw _ ht K' (by omega) (by omega))
  · exact h2 (by rw [e, stA_eq]; exact P.lay.base.tcbw _ ht 3328#u64 (by simp) (by simp))
  · exact h3 e

/-- ... in particular this core's node words other than `SCHED_ACTION`, at a state that kept the entry's base. -/
theorem vxa_crf_node (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {U : Set U64}
    (hUu : ∀ b ∈ U, b ∈ K.user) {vc : U64} (hvK : vc ∈ K.vcpus) (hf : vc.val + 4096 ≤ 2 ^ 64)
    {X1 s2 : S} (hk : XKeep (st := st) (K := K) s X1)
    (w : WritesIn st X1 s2 (CrF U vc (L.curW s) (L.nodeAt X1 (L.cpu X1) layout.node.SCHED_ACTION)))
    {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0) (hsa : o.val ≠ layout.node.SCHED_ACTION.val) :
    L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem X1 (L.nodeAt X1 (L.cpu X1) o) := by
  have e2 : L.nodeAt s2 (L.cpu s2) o = L.nodeAt X1 (L.cpu X1) o := by rw [w.2.1, nodeAt_of_ksb w.1]
  rw [e2, hk.nodeAt]
  have hr := P.nodeReg o ho
  refine vxa_crf_keep hK P hUu hvK hf w (nodeAt_aligned P.np ho h8) (by rw [hr]; simp)
    (fun e => by rw [hr] at e; cases e) ?_
  rw [hk.nodeAt]
  intro e
  have e' := congrArg UScalar.val e
  rw [nodeAt_val P.np ho, nodeAt_val P.np (by simp [layout.node.SCHED_ACTION])] at e'
  omega

end keep

/-! ## `hsuf` -/

section hsuf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
variable {A : Type} {ar : machine.Arch A}

/-- **The budget is still sufficient after `complete_run`**, from keep facts: the `CUR_SC` / `CONSUMED` node
words and the current SC's words (gen 6's `vxa_hsufK2`, moved here in gen 7; gen 5's `vxa_hsuf` and gen 6's
`vxa_hsufK` are its corollaries). -/
theorem vxa_hsufK2 (hw : WcetConst ar) (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {X1 s2 : S} {a1 a2 : A} (hk : XKeep (st := st) (K := K) s X1)
    (k2 : L.ksb s2 = L.ksb s) (c2 : L.cpu s2 = L.cpu s)
    (kC : L.mem s2 (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = L.mem X1 (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    (kM : L.mem s2 (L.nodeAt s (L.cpu s) layout.node.CONSUMED) =
      L.mem X1 (L.nodeAt s (L.cpu s) layout.node.CONSUMED))
    (kS : ∀ b, Aligned b → region K.toKLayout b = .sc (L.cscW s) → L.mem s2 b = L.mem X1 b)
    (hs1 : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true) :
    ∀ sc c, sched.cur_sc st s2 = ok sc → sched.consumed st s2 = ok c →
      sporadic.sufficient st ar s2 a2 sc c = ok true := by
  intro sc c esc ec
  have hsc : sc = L.cscW s2 := ok_inj_ff (esc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)))
  have hc : c = L.mem s2 (cnA (L := L) s2) := ok_inj_ff (ec.symm.trans (consumed_ok s2))
  subst hsc hc
  have e2 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c2, nodeAt_of_ksb k2]
  have ecs : L.cscW s2 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [e2, kC]
    exact hk.node _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
  have ecn : L.mem s2 (cnA (L := L) s2) = L.mem X1 (cnA (L := L) X1) := by
    show L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) = L.mem X1 (L.nodeAt X1 (L.cpu X1) layout.node.CONSUMED)
    rw [e2, hk.nodeAt]
    exact kM
  rw [ecs, ecn]
  have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
  obtain ⟨-, hwd⟩ := P.scHead hK (Locks := fun _ _ => False) hcur ((P.bxi.2.2.2.2.act _ hcur).1 P.csc)
    (by rw [← scCore_fld]; exact P.cscCore)
  have kp : ∀ b, (b = headA (L.cscW s) ∨ b = rtA (L.cscW s) (L.rhead s (L.cscW s)) ∨
      b = raA (L.cscW s) (L.rhead s (L.cscW s))) → L.mem s2 b = L.mem X1 b ∧ L.mem X1 b = L.mem s b := by
    intro b hb
    obtain ⟨ha, hr⟩ := hwd b hb
    exact ⟨kS b ha hr, hk.far b ha (by rw [hr]; simp) (by rw [hr]; simp)⟩
  have eh1 : L.rhead X1 (L.cscW s) = L.rhead s (L.cscW s) := (kp _ (Or.inl rfl)).2
  have eh2 : L.rhead s2 (L.cscW s) = L.rhead X1 (L.cscW s) := (kp _ (Or.inl rfl)).1
  have erf : L.refill s2 (L.cscW s) (L.rhead X1 (L.cscW s)) = L.refill X1 (L.cscW s) (L.rhead X1 (L.cscW s)) := by
    unfold LawfulStore.refill
    rw [eh1, (kp _ (Or.inr (Or.inl rfl))).1, (kp _ (Or.inr (Or.inr rfl))).1]
  rw [vxa_suff_congr hw a1 a2 _ _ eh2 erf]
  exact hs1

/-- **The budget is still sufficient after `complete_run`** (`guard_suf`'s `hsuf` at `(s2, a2)`), from the exit's
own check at `(X1, a1)` and `WcetConst` [P]. -/
theorem vxa_hsuf (hw : WcetConst ar) (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {U : Set U64} (hUu : ∀ b ∈ U, b ∈ K.user) {vc : U64} (hvK : vc ∈ K.vcpus) (hf : vc.val + 4096 ≤ 2 ^ 64)
    {X1 s2 : S} {a1 a2 : A} (hk : XKeep (st := st) (K := K) s X1)
    (w : WritesIn st X1 s2 (CrF U vc (L.curW s) (L.nodeAt X1 (L.cpu X1) layout.node.SCHED_ACTION)))
    (hs1 : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true) :
    ∀ sc c, sched.cur_sc st s2 = ok sc → sched.consumed st s2 = ok c →
      sporadic.sufficient st ar s2 a2 sc c = ok true := by
  have kN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.SCHED_ACTION.val →
      L.mem s2 (L.nodeAt s (L.cpu s) o) = L.mem X1 (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8 hsa
    have e := vxa_crf_node hK P hUu hvK hf hk w ho h8 hsa
    rwa [w.2.1, nodeAt_of_ksb w.1, hk.nodeAt] at e
  refine vxa_hsufK2 hw hK P hk (w.1.trans hk.ksb) (w.2.1.trans hk.cpu)
    (kN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION]))
    (kN _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
      (by simp [layout.node.CONSUMED, layout.node.SCHED_ACTION])) ?_ hs1
  intro b ha hr
  refine vxa_crf_keep hK P hUu hvK hf w ha (by rw [hr]; simp) (by rw [hr]; simp) ?_
  intro e
  rw [e, hk.nodeAt, P.nodeReg _ (by simp [layout.node.SCHED_ACTION])] at hr
  cases hr

end hsuf

end Fl4ProofsA64.P2.PathObl
