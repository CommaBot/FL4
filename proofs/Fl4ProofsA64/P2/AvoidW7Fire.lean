/-
# P2 (AArch64 integration): **the timer interrupt's fire case at the rule-7 / rule-8 cut** (`FW7` as a theorem)

`irq_avoidW7` (`P2/AvoidW7A.lean`) proves the quiet and round-robin runs of the timer interrupt at the cut sets
`rs7 Vc (rsW K vcpuOf (MaxR …))` / `wsW K Vc vcpuOf (MaxW …)` and asks the fire case as `FW7`. Here the fire case is
proved from `irq_localPathG4`'s entry premises (`P2/TmFireLP4.lean`), re-running its two fire runs at the cut:

* `fire_rd_ngR`, `fire_rd_n7`, `fire_wr_ncW`: no `FireRd` word is a rule-8 / rule-7 lock word, no `FireWr` word a
  rule-7 / rule-8 word (`irq_rd_ngR`'s case split: the current thread unbound, the armed threads' timer fields and the
  due thread's notification outside rule 8's offsets);
* `vc_reg`: a local thread's word at a register offset is no rule-8 lock word when its `VCPU` word is zero at the
  entry or it is the current thread (`VcEnt.vof` / `VcEnt.ctub`): the antecedent of the narrowed `rL` / `wL` / `StW`
  (P2-A64X gen 3, `P2/FootTimerFireWf.lean`);
* `slotV_cut`, `slotH_cut`: the VSpace / HIGH_VSPACE slot words a switch reads lie in slot regions;
* `fire_rd7`, `irq_accG_fire_cut`, `fire_tail_cut`: `fire_ok`'s reads, the shared prefix of the fire runs and
  the fire tails' common premises at the cut;
* **`irq_acc_fire_nwC`** / **`irq_acc_fire_wk2C`**: `irq_acc_fire_nw` / `irq_acc_fire_wk2` at the cut sets (the
  reads of `fire_ok` by `fire_rdG`, whose TCB reads lie at offsets 1672 and above; the kernel-state and ASID words by
  `VcOut`);
* **`irq_fw7`**: `irq_avoidW7`'s `FW7` for `irq_localPathG4`'s fire case;
* **`irq_avoidW7G4`**: `AvoidW7` for `irq_localPathG4` (= `irq_avoidW7` with `FW7 := irq_fw7`).

(P2-A64X gen 21) **`irq_fw7P`**: `irq_fw7`'s body at one entry state (for `P2/CutTmP.lean`); `irq_fw7` is its instance.

Premises: `irq_localPathG4`'s (`hA`, `hK`, `hUO`, `hm` [P], `hEU` [J], `hlk` [P], `hPL` [P], `hOL` [J], `hUB` [J],
`hSL` [J], `hRVe` [J]), `VcNone` [J], and at each entry `VcEnt` (`vof` [J], `ctub` [P]) and `VcOut` [J]. No [W].
-/
import Fl4ProofsA64.P2.AvoidW7A
import Fl4ProofsA64.P2.TmFireLP4
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Fire-case words at the cut -/

section words
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {irq : U64}

/-- **No word of `FireRd` is a rule-8 lock word** (the current thread unbound). -/
theorem fire_rd_ngR {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hVn : VcNone K Vc)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hc : vcpuOf (L.curW s) = 0#u64) {w : U64}
    (h : FireRd st T Z s w) : ¬ GRegA K vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  rcases h with h | ⟨y, hy, -, k, h1, h2, -, rfl⟩ | ⟨hne, hb, k, hk, -, rfl⟩
  · exact irq_rd_ngR hVn hI hL hY hc h
  · exact hL.ngR_tcb h0.tcbs hy (by omega) (by omega) (Or.inr (by unfold RegOffA FpOffA; omega))
  · obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    exact ngR_of_ne fun t => by rw [hY.ntw _ hNt k hk]; intro e; cases e

/-- **No word of `FireRd` is a rule-7 lock word.** -/
theorem fire_rd_n7 {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hVn : VcNone K Vc)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) {w : U64} (h : FireRd st T Z s w) : ¬ V7A Vc w := by
  have h0 := hI.1.choose_spec.choose_spec
  rcases h with h | ⟨y, hy, -, k, h1, h2, -, rfl⟩ | ⟨hne, hb, k, hk, -, rfl⟩
  · exact irq_rd_n7 hVn hI hL hY h
  · exact hL.n7_tcb hVn hy (by omega) (by omega)
  · obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    exact n7_of_ne hVn (by rw [hY.ntw _ hNt k hk]; intro e; cases e)

/-- **No word of `FireWr` is a rule-7 / rule-8 word** (the current thread unbound). -/
theorem fire_wr_ncW {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hVn : VcNone K Vc)
    (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s) (hc : vcpuOf (L.curW s) = 0#u64) {w : U64}
    (h : FireWr st T Z s w) : NcW K Vc vcpuOf w := by
  have h0 := hI.1.choose_spec.choose_spec
  rcases h with h | ⟨y, hy, -, k, h1, h2, -, rfl⟩ | ⟨hne, hb, k, hk, -, -, rfl⟩
  · exact irq_wr_ncW hVn hI hL hc h
  · exact hL.ncW_tcb hVn h0.tcbs hy (by omega) (by omega) (Or.inr (by unfold GuestOffA RegOffA FpOffA; omega))
  · obtain ⟨q1, -⟩ := tmin_facts (BXI.blk hI) h0.cur hne
    have hNt := hI.2.2.1.2.2.bnd _ q1 hb
    exact ncW_of_ne hVn (fun t => by rw [hY.ntw _ hNt k hk]; intro e; cases e)
      (by rw [hY.ntw _ hNt k hk]; intro e; cases e)

/-- A local thread with a zero `VCPU` word at the entry, or the current thread, has no bound VCPU (`VcEnt`). -/
theorem vc0_of (hK : RegionOK K) {s : S} (hL : StLay K st T Scs Z s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    {y : U64} (hy : y ∈ T) (h : L.mem s (vcA y) = 0#u64 ∨ y = L.curW s) : vcpuOf y = 0#u64 := by
  rcases h with h | rfl
  · rw [← hQ.vof y (hK.tcbOf y _ (hL.tcb y hy 3328#u64 (by simp) (by simp)))]; exact h
  · exact hQ.ctub

/-- **A register word of a local thread with a zero `VCPU` word, or of the current thread, is no rule-8 lock word**
(the antecedent of the narrowed `rL` / `wL` / `StW`, read through `VcEnt`). -/
theorem vc_reg (hK : RegionOK K) {s : S} (hL : StLay K st T Scs Z s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    {y k : U64} (hy : y ∈ T)
    (hv : k.val < 552 ∨ (1088 ≤ k.val ∧ k.val < 1672) → L.mem s (vcA y) = 0#u64 ∨ y = L.curW s) :
    vcpuOf y = 0#u64 ∨ ¬ RegOffA k.val := by
  by_cases hr : RegOffA k.val
  · exact Or.inl (vc0_of hK hL hQ hy (hv (by unfold RegOffA FpOffA at hr; omega)))
  · exact Or.inr hr

/-- `vc_reg` for a write (`STATE` excluded). -/
theorem vc_guest (hK : RegionOK K) {s : S} (hL : StLay K st T Scs Z s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    {y k : U64} (hy : y ∈ T) (h3 : k.val ≠ 3328)
    (hv : k.val < 552 ∨ (1088 ≤ k.val ∧ k.val < 1672) → L.mem s (vcA y) = 0#u64 ∨ y = L.curW s) :
    vcpuOf y = 0#u64 ∨ ¬ GuestOffA k.val :=
  Or.imp_right (fun h g => Or.elim g h h3) (vc_reg hK hL hQ hy hv)

/-- The VSpace slot words of a local thread are no rule-7 / rule-8 lock words (slot regions). -/
theorem slotV_cut (hVn : VcNone K Vc) {s : S} (hT : TcbPlaced T) (hSL : SlotLayV K st T s) {y : U64}
    (hy : LocT st T s y) :
    (¬ GRegA K vcpuOf (vtA y) ∧ ¬ V7A Vc (vtA y)) ∧
      (¬ GRegA K vcpuOf (core.num.U64.wrapping_add (vtA y) 8#u64) ∧
        ¬ V7A Vc (core.num.U64.wrapping_add (vtA y) 8#u64)) := by
  have hy' := hT y hy.1
  have one : ∀ k : U64, (k.val = 32 ∨ k.val = 40) →
      ¬ GRegA K vcpuOf (core.num.U64.wrapping_add y k) ∧ ¬ V7A Vc (core.num.U64.wrapping_add y k) := fun k hk => by
    obtain ⟨p, hr, -, -⟩ := hSL y hy k hk
    exact ⟨ngR_of_ne (fun t => by rw [hr]; intro e; cases e), n7_of_ne hVn (by rw [hr]; intro e; cases e)⟩
  have e1 : vtA y = core.num.U64.wrapping_add y 32#u64 := by
    apply UScalar.eq_of_val_eq
    rw [vtA_valF hy', tcb_wadd_val hy' (by simp)]; simp
  have e2 : core.num.U64.wrapping_add (vtA y) 8#u64 = core.num.U64.wrapping_add y 40#u64 := by
    rw [e1]; exact wadd_wadd hy' (by simp) (by simp) (by simp)
  rw [e2, e1]
  exact ⟨one _ (Or.inl (by simp)), one _ (Or.inr (by simp))⟩

/-- The HIGH_VSPACE slot words of a local thread are no rule-7 / rule-8 lock words (slot regions). -/
theorem slotH_cut (hVn : VcNone K Vc) {s : S} (hT : TcbPlaced T) (hSH : SlotLayH K st T s) {y : U64}
    (hy : LocT st T s y) :
    (¬ GRegA K vcpuOf (hvA y) ∧ ¬ V7A Vc (hvA y)) ∧
      (¬ GRegA K vcpuOf (core.num.U64.wrapping_add (hvA y) 8#u64) ∧
        ¬ V7A Vc (core.num.U64.wrapping_add (hvA y) 8#u64)) := by
  have hy' := hT y hy.1
  have one : ∀ k : U64, (k.val = 192 ∨ k.val = 200) →
      ¬ GRegA K vcpuOf (core.num.U64.wrapping_add y k) ∧ ¬ V7A Vc (core.num.U64.wrapping_add y k) := fun k hk => by
    obtain ⟨p, hr, -, -⟩ := hSH y hy k hk
    exact ⟨ngR_of_ne (fun t => by rw [hr]; intro e; cases e), n7_of_ne hVn (by rw [hr]; intro e; cases e)⟩
  have e2 : core.num.U64.wrapping_add (hvA y) 8#u64 = core.num.U64.wrapping_add y 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd hy' (by simp) (by simp) (by simp)
  rw [e2, hvA_eq]
  exact ⟨one _ (Or.inl (by simp)), one _ (Or.inr (by simp))⟩

end words

/-! ## The fire runs at the cut -/

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A) {m : U64 → U64}

/-- `fire_ok` reads within the cut (`fire_rdG`: its TCB reads lie at offsets 1672 and above). -/
theorem fire_rd7 (hK : RegionOK K) (hVn : VcNone K Vc) {irq : U64} {s s1 : S} {lk : S → U64 → Prop}
    {W : U64 → Prop} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)
    (hY : IrqLay K st Nt irq s) (hVo : VcOut Vc (L.ksb s) (L.mem s)) (hNt : ∀ n ∈ Nt, H n = some .ntfn)
    (k1 : L.ksb s1 = L.ksb s) (c1 : L.cpu s1 = L.cpu s)
    (m1 : ∀ b, Aligned b → b ≠ ctA (L := L) s → b ≠ cnA (L := L) s → L.mem s1 b = L.mem s b)
    {tip p : localtimer.TimerIrqPlan} (etip : localtimer.plan_objects st s = ok tip)
    (esp : localtimer.same_plan tip p = ok true) (ct : obj.Tcb) (now : U64) :
    localtimer.fire_ok (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) W) s1 (L.cpu s) ct p now =
      localtimer.fire_ok st s1 (L.cpu s) ct p now :=
  fire_rdG hK hI hL hY.ntw
    (fun _ hp ha hr ho => ⟨⟨⟨hp, ha, hL.nu hr⟩, fun ⟨t, ht, _, hg⟩ => by
      have := ho t ht; unfold RegOffA FpOffA at hg; omega⟩, n7_of_ne hVn hr⟩)
    ⟨⟨⟨rperm_none hL.dom _, hL.domA, hL.domU⟩, ngR_none hL.dom⟩, hVo.n7 (by simp [layout.ks.CUR_DOMAIN])⟩
    hNt k1 c1 m1 etip esp ct now

set_option maxHeartbeats 4000000 in
/-- **The fire case's prefix at the cut** (`irq_accG_fire_pre` at `rs7 ∘ rsW` / `wsW`: the interrupt's words and
`fire_ok`'s reads, `fire_rd7`); the tail after `handle_interrupt` is the caller's (`gT`). -/
theorem irq_accG_fire_cut (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) {s s' : S} {a a' : A}
    {irq : U64} {p : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s) (hY : IrqLay K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hVo : VcOut Vc (L.ksb s) (L.mem s)) (hq : IrqFire st ar s a)
    (gT : IrqOk st s → ∀ s1 a1 x s2 a2 s3 a3 now, sched.update_timestamp st ar s a = ok (s1, a1) →
      sched.cur_time st s1 = ok now → localtimer.fire_ok st s1 (L.cpu s) (L.curW s) p now = ok true →
      sched.check_budget st ar s1 a1 = ok (x, s2, a2) →
      interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →
      FireTailG st (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s3 a3)
    (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (true, s', a')) :
    localtimer.handle_timer_irq_local (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq p =
      ok (true, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  have hc0 := hQ.ctub
  have hb := irq_lt_of_acc ar h
  have h0 := hI.1.choose_spec.choose_spec
  obtain ⟨-, -, -, tip, -, -, -, -, -, -, -, -, -, -, etip, eb, -⟩ := fire_eqs ar hA hq h
  refine irq_accG_fire_pre (gS := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
    (R := rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (W := wsW K Vc vcpuOf (MaxW K st lk s)) ar hA hI hq
    (fun hok w ha hw => ⟨⟨⟨irq_rd_own hK hI hL hY hAff hok hw, ha, irq_rd_nu hI hL hY hw⟩,
      irq_rd_ngR hVn hI hL hY hc0 hw⟩, irq_rd_n7 hVn hI hL hY hw⟩)
    (fun hok w ha hw _ => ⟨⟨irq_wr_own hI hL hok hw, ha⟩, irq_wr_ncW hVn hI hL hc0 hw⟩)
    (fun _ i hi => ⟨⟨⟨rperm_none (hY.iq hb i hi).2 _, (hY.iq hb i hi).1, hY.iqU hb i hi⟩,
      ngR_none (hY.iq hb i hi).2⟩, hVo.n7 (state_off_lt hb hi)⟩)
    (fun _ => ⟨⟨⟨rperm_none hL.dom _, hL.domA, hL.domU⟩, ngR_none hL.dom⟩, hVo.n7 (by simp [layout.ks.CUR_DOMAIN])⟩)
    (fun _ => ⟨⟨⟨rperm_none hL.dtm _, hL.dtmA, hL.dtmU⟩, ngR_none hL.dtm⟩, hVo.n7 (by simp [layout.ks.DOMAIN_TIME])⟩)
    ?_ gT h
  intro _ s1' a1' now' eu' _
  obtain ⟨n1, -, er⟩ := ut_now ar hA (h0.nodes _ h0.cur) eu'
  simp only at er
  exact fire_rd7 hK hVn hI hL hY hVo hNt (by rw [er, utW_ksb]) (by rw [er, utW_cpu])
    (fun b hb h1 h2 => by rw [er]; exact utW_mem (h0.nodes _ h0.cur) n1 hb h1 h2) etip eb _ _

/-- **The fire tails' common premises at the cut**: `FireRd` / `FireWr` words, `DOMAIN_TIME`, the current
thread's `STATE` write and the armed threads' `TIMER_HEIGHT` / `TIMER_DEADLINE` writes. -/
theorem fire_tail_cut (hK : RegionOK K) (hVn : VcNone K Vc) {irq : U64} {s : S} {lk : S → U64 → Prop}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s) (hY : IrqLay K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hVo : VcOut Vc (L.ksb s) (L.mem s)) (hok : IrqOk st s)
    (hTm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) :
    (∀ w, Aligned w → FireRd st T Z s w → rs7 Vc (rsW K vcpuOf (MaxR K st lk s)) w) ∧
    (∀ w, Aligned w → FireWr st T Z s w → w ≠ stA (L.curW s) → wsW K Vc vcpuOf (MaxW K st lk s) w) ∧
    rs7 Vc (rsW K vcpuOf (MaxR K st lk s)) (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ∧
    (∀ X, L.mem X (stA (L.curW s)) = sched.TS_RESTART → L.mem X (affA (L.curW s)) = L.cpu s →
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))).write X (stA (L.curW s)) sched.TS_RUNNING =
        st.write X (stA (L.curW s)) sched.TS_RUNNING) ∧
    (∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y →
      (L.mem X (tdA y) ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val ∧ v.val >>> 8 = (L.cpu s).val) →
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))).write X (thA y) v =
        st.write X (thA y) v) ∧
    (∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y → L.mem X (affA y) = L.cpu s → L.mem s (affA y) = L.cpu s →
      (L.mem X (tdA y) ≠ 0#u64 ∨ v ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val) →
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))).write X (tdA y) v =
        st.write X (tdA y) v) := by
  have hc0 := hQ.ctub
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned (hT _ h0.curT) (by simp) (by simp)
  have wS : IrqWr st Z s (stA (L.curW s)) := Or.inr (Or.inl ⟨3328#u64, by simp, by simp, by simp, stA_eq _⟩)
  have tk : ∀ y ∈ T, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → NcW K Vc vcpuOf (core.num.U64.wrapping_add y k) :=
    fun y hy k h1 h2 => hL.ncW_tcb hVn hT hy (by omega) (by omega) (Or.inr (by unfold GuestOffA RegOffA FpOffA; omega))
  refine ⟨fun w ha hw => ⟨⟨⟨fire_rd_own hK hI hL hY hAff hok hTm hw, ha, fire_rd_nu hI hL hY hw⟩,
      fire_rd_ngR hI hVn hL hY hc0 hw⟩, fire_rd_n7 hI hVn hL hY hw⟩,
    fun w ha hw _ => ⟨⟨fire_wr_own hK hI hL hY hok hTm hw, ha⟩, fire_wr_ncW hI hVn hL hY hc0 hw⟩,
    ⟨⟨⟨rperm_none hL.dtm _, hL.dtmA, hL.dtmU⟩, ngR_none hL.dtm⟩, hVo.n7 (by simp [layout.ks.DOMAIN_TIME])⟩,
    fun X _ _ => PathObl.GWr.write (g := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
      ⟨⟨irq_wr_own hI hL hok wS, aS⟩, irq_wr_ncW hVn hI hL hc0 wS⟩ X _,
    fun X y v hy ha _ => PathObl.GWr.write
      (g := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
      ⟨⟨held_core (ftree_own hL hT hy ha (k := 3568#u64) (by simp) (by simp) (by simp)),
        field_aligned (hT y hy) (by simp) (by simp)⟩, tk y hy 3568#u64 (by simp) (by simp)⟩ X v,
    fun X y v hy ha _ _ _ => PathObl.GWr.write
      (g := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
      ⟨⟨held_core (ftree_own hL hT hy ha (k := 3528#u64) (by simp) (by simp) (by simp)),
        field_aligned (hT y hy) (by simp) (by simp)⟩, tk y hy 3528#u64 (by simp) (by simp)⟩ X v⟩

set_option maxHeartbeats 4000000 in
/-- **A fire-case run that wakes nobody, at the cut sets** (`irq_acc_fire_nw` at `rs7 ∘ rsW` / `wsW`). -/
theorem irq_acc_fire_nwC (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) {s s' : S} {a a' : A}
    {irq : U64} {p : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s) (hY : IrqLay K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hVo : VcOut Vc (L.ksb s) (L.mem s)) (hq : IrqFire st ar s a) (hNW : NoWake st s)
    (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (true, s', a')) :
    localtimer.handle_timer_irq_local (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq p =
      ok (true, s', a') := by
  obtain ⟨mx, now, i2, tip, x, s1, s2, s3, a1, a2, a3, emx, hle, ei1, etip, eb, eok, eq, eu, enow, erel, ei2, eb4,
    edue, efo, ecb, ehi⟩ := fire_eqs ar hA hq h
  refine irq_accG_fire_cut ar hA hK hVn hE hY hAff hNt hQ hVo hq ?_ h
  intro hok s1' a1' x' s2' a2' s3' a3' now' eu' enow' efo' ecb' ehi'
  rw [eu] at eu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff eu')
  rw [enow] at enow'
  obtain rfl := ok_inj_ff enow'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fire_tail_cut (lk := lk) hK hVn hE.inv hE.lay hY hAff hQ hVo hok
    (fire_tmHere etip eb efo)
  exact fire_tail_nw (gS := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
    (R := rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (W := wsW K Vc vcpuOf (MaxW K st lk s)) ar hA hE.inv hNt hok
    c1 c2 c3 c4 c5 c6
    hNW etip eb eq eok eu enow erel ei2 eb4 edue efo' ecb' emx hle ei1 ehi'

set_option maxHeartbeats 16000000 in
/-- **A waking fire-case run, at the cut sets** (`irq_acc_fire_wk2` at `rs7 ∘ rsW` / `wsW`): the narrowed `rL` /
`wL` / `StW` are cut words by `vc_reg` / `vc_guest`. -/
theorem irq_acc_fire_wk2C (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) {s s' : S} {a a' : A}
    {irq : U64} {p : localtimer.TimerIrqPlan} {lk : S → U64 → Prop} {U : Set U64}
    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s) (hY : IrqLay K st Nt irq s)
    (hAff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (hOL : ObjLay K H Rp) (hPL : PlanLk lk p)
    (hBA : ∀ s1 a1 x s2 a2 s3 a3, sched.update_timestamp st ar s a = ok (s1, a1) →
      sched.check_budget st ar s1 a1 = ok (x, s2, a2) → interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →
      BufAt st T Cs H Sg Scs Z U s3)
    (hSL : SlotLayV K st T s) (hSH : SlotLayH K st T s)
    (hRVr : ∀ s1 a1 x s2 a2 s3 a3, sched.update_timestamp st ar s a = ok (s1, a1) →
      sched.check_budget st ar s1 a1 = ok (x, s2, a2) → interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →
      RunVcpuInv st T s3)
    (hRVs : RunVcpuInv st T s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hVo : VcOut Vc (L.ksb s) (L.mem s))
    (hq : IrqFire st ar s a) (hW : ¬ NoWake st s)
    (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (true, s', a')) :
    localtimer.handle_timer_irq_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq p =
        ok (true, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  have hc0 := hQ.ctub
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hX := hI.2.2.1
  obtain ⟨mx, now, i2, tip, x, s1, s2, s3, a1, a2, a3, emx, hle, ei1, etip, eb, eok, eq, eu, enow, erel, ei2, eb4,
    edue, efo, ecb, ehi⟩ := fire_eqs ar hA hq h
  obtain ⟨hPE, hPR⟩ := plan_pe_pr hI etip eb
  have hTm := fire_tmHere etip eb efo
  obtain ⟨hTM0, hpN⟩ := plan_ntfn etip eb efo
  have hTMs := tmin_facts (BXI.blk hI) h0.cur hTM0
  have hB0 : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 := fun e =>
    hW (Or.inl e)
  have hNN : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ∈ Nt :=
    hX.2.2.bnd _ hTMs.1 hB0
  have pn0 : p.ntfn ≠ 0#u64 := by rw [hpN]; exact hB0
  have sV := fun y (hy : LocT st T s y) => slotV_cut (vcpuOf := vcpuOf) hVn hT hSL hy
  have sH := fun y (hy : LocT st T s y) => slotH_cut (vcpuOf := vcpuOf) hVn hT hSH hy
  -- the cut words of an object region other than a TCB's
  have objC : ∀ {b o : U64}, region K b = .obj o →
      (¬ GRegA K vcpuOf b ∧ ¬ V7A Vc b) ∧ NcW K Vc vcpuOf b := fun hr =>
    ⟨⟨ngR_of_ne (fun t => by rw [hr]; intro e; cases e), n7_of_ne hVn (by rw [hr]; intro e; cases e)⟩,
      ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e)⟩
  refine irq_accG_fire_cut ar hA hK hVn hE hY hAff hNt hQ hVo hq ?_ h
  intro hok s1' a1' x' s2' a2' s3' a3' now' eu' enow' efo' ecb' ehi'
  rw [eu] at eu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff eu')
  rw [enow] at enow'
  obtain rfl := ok_inj_ff enow'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fire_tail_cut (lk := lk) hK hVn hI hL hY hAff hQ hVo hok hTm
  exact fire_tail_wk2 (gS := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
    (R := rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (W := wsW K Vc vcpuOf (MaxW K st lk s)) (Lk := lk s) (U := U)
    ar hA hI hNt hok c1 c2 c3 c4 c5 c6
    hW hAff
    (fun y hy k h1 h2 h3 ht hg hv => ⟨⟨⟨loc_rd_own hI hL (Or.inr (Or.inl ⟨y, hy, k, h1, h2, h3, ht, hg, rfl⟩)),
        field_aligned (hT y hy.1) h2 h3, hL.nu_tcb hy.1 h1 h2⟩, hL.ngR_tcb hT hy.1 h1 h2 (vc_reg hK hL hQ hy.1 hv)⟩,
      hL.n7_tcb hVn hy.1 h1 h2⟩)
    (fun y hy k h1 h2 h3 hga ht hg h7 _ hv =>
      ⟨⟨loc_wr_own hI hL (Or.inr (Or.inl ⟨y, hy, k, h1, h2, h3, hga, ht, hg, rfl⟩)),
        field_aligned (hT y hy.1) h2 h3⟩, hL.ncW_tcb hVn hT hy.1 h1 h2 (vc_guest hK hL hQ hy.1 h7 hv)⟩)
    (fun q hq hcq b ha hb => ⟨⟨⟨loc_rd_own hI hL (Or.inr (Or.inr ⟨q, hq, hcq, hb⟩)), ha, hL.nu_sc hq hb⟩,
      ngR_of_ncW (hL.ncW_sc (Vc := Vc) hVn hq hb)⟩, n7_of_ncW (hL.ncW_sc (vcpuOf := vcpuOf) hVn hq hb)⟩)
    (fun q hq hcq b ha hb h16 => ⟨⟨loc_wr_own hI hL (Or.inr (Or.inr ⟨q, hq, hcq, hb, h16⟩)), ha⟩,
      hL.ncW_sc hVn hq hb⟩)
    (fun y hy hqs hlk k hk => by
      have o := lkw_own hI hL (Lk := lk s) (fun _ h => h) (Or.inl ⟨y, hy, hqs, hlk, k, hk, rfl⟩)
      have ha := field_aligned (hT y hy) (K := k) (by omega) (by omega)
      exact ⟨⟨⟨⟨o.2, ha, hL.nu_held o.1⟩,
          hL.ngR_tcb hT hy (by omega) (by omega) (Or.inr (by unfold RegOffA FpOffA; omega))⟩,
        hL.n7_tcb hVn hy (by omega) (by omega)⟩,
        ⟨⟨o.1, ha⟩, hL.ncW_tcb hVn hT hy (by omega) (by omega) (Or.inr (by unfold GuestOffA RegOffA FpOffA; omega))⟩⟩)
    ⟨⟨⟨rperm_none hL.dom _, hL.domA, hL.domU⟩, ngR_none hL.dom⟩, hVo.n7 (by simp [layout.ks.CUR_DOMAIN])⟩
    (fun X y v hy hv _ _ _ => PathObl.GWr.write
      (g := guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s)))
      ⟨⟨loc_wr_own hI hL (Or.inr (Or.inl ⟨y, hy, 3328#u64, by simp, by simp, by simp,
        by unfold GateField; simp, by unfold TimerField; simp, by unfold GField; simp, stA_eq _⟩)),
        by rw [stA_eq]; exact field_aligned (hT y hy.1) (by simp) (by simp)⟩,
        by rw [stA_eq]
           exact hL.ncW_tcb hVn hT hy.1 (k := 3328#u64) (by simp) (by simp)
             (Or.inl (vc0_of hK hL hQ hy.1 hv))⟩ X v)
    ((hPL s).1 pn0) (hPL s).2.1
    (fun k h1 h2 h3 => by
      obtain ⟨p1, p2⟩ := hX.1.ntP _ hNN
      have hr := hY.ntw _ hNN k h1
      refine ⟨⟨fire_wr_own hK hI hL hY hok hTm (Or.inr (Or.inr ⟨hTM0, hB0, k, h1, h2, h3, by rw [hpN]⟩)), ?_⟩, ?_⟩
      · rw [hpN]; unfold Aligned; rw [ntfn_word_val p1 p2 h1]; omega
      · rw [hpN]; exact ncW_of_ne hVn (fun t => by rw [hr]; intro e; cases e) (by rw [hr]; intro e; cases e))
    (fun hep k h1 h2 => by
      obtain ⟨hH, hal⟩ := hPE hep
      have hr := hOL.1 _ hH k h1
      have o := lkw_own hI hL (Lk := lk s) (fun _ h => h) (Or.inr ⟨p.ep, (hPL s).2.1 hep, hr⟩)
      exact ⟨⟨⟨⟨o.2, hal k h1 h2, hL.nu_held o.1⟩, (objC hr).1.1⟩, (objC hr).1.2⟩,
        ⟨⟨o.1, hal k h1 h2⟩, (objC hr).2⟩⟩)
    (fun hr => by
      obtain ⟨hR, hal⟩ := hPR hr
      have hrg : region K (rTcbA p.reply) = .obj p.reply := by
        unfold rTcbA; exact hOL.2 _ hR _ (by simp [layout.reply.TCB])
      have o := lkw_own hI hL (Lk := lk s) (w := rTcbA p.reply) (fun _ h => h)
        (Or.inr ⟨p.reply, (hPL s).2.2 hr, hrg⟩)
      exact ⟨⟨o.1, hal⟩, (objC hrg).2⟩)
    etip eb eq eok eu enow erel ei2 eb4 edue efo' ecb' emx hle ei1 ehi' (hBA _ _ _ _ _ _ _ eu ecb' ehi')
      (hRVr _ _ _ _ _ _ _ eu ecb' ehi') hE.asid
      (fun y hy => ⟨⟨⟨(slot_maxRV hT hSL hL.user hy).1, (sV y hy).1.1⟩, (sV y hy).1.2⟩,
        ⟨⟨(slot_maxRV hT hSL hL.user hy).2, (sV y hy).2.1⟩, (sV y hy).2.2⟩⟩)
      ⟨⟨⟨rperm_none hY.kr.2 _, hY.kr.1, hY.krU⟩, ngR_none hY.kr.2⟩, hVo.n7 (o := layout.ks.KERNEL_ROOT) (by simp)⟩
      (fun hi hhi => ⟨⟨⟨⟨rperm_none (hY.tab hi hhi).1.2 _, (hY.tab hi hhi).1.1, (hY.tabU hi hhi).1⟩,
          ngR_none (hY.tab hi hhi).1.2⟩, hVo.n7at hhi⟩,
        fun lo hlo hne => ⟨⟨⟨rperm_none ((hY.tab hi hhi).2 lo hlo hne).2 _, ((hY.tab hi hhi).2 lo hlo hne).1,
          (hY.tabU hi hhi).2 lo hlo hne⟩, ngR_none ((hY.tab hi hhi).2 lo hlo hne).2⟩, hVo.n7pool hhi hne hlo⟩⟩)
      (fun y hy => ⟨⟨⟨(slot_maxRH hT hSH hL.user hy).1, (sH y hy).1.1⟩, (sH y hy).1.2⟩,
        ⟨⟨(slot_maxRH hT hSH hL.user hy).2, (sH y hy).2.1⟩, (sH y hy).2.2⟩⟩)
      hRVs

end acc

/-! ## `FW7` and `AvoidW7` for `irq_localPathG4` -/

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **An accepted fire-case run on the cut guard**, at one entry state (P2-A64X gen 21: the body of `irq_fw7`,
stated pointwise so that it can be taken at another layout, `P2/CutTmP.lean`). -/
theorem irq_fw7P (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) (hPL : PlanLk lk pl)
    (hOL : ObjLay K H Rp) {s s1 : S} {a a1 : A} (hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s)
    (hUB : ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : SlotLay K st T s) (hRV : RunVcpuInv st T s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hVo : VcOut Vc (L.ksb s) (L.mem s)) (hf : IrqFire st ar s a)
    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1)) :
    localtimer.handle_timer_irq_local
      (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
        ok (true, s1, a1) := by
  by_cases hnw : NoWake st s
  · exact irq_acc_fire_nwC ar hA hK hVn hE.k hE.ent.ly hE.ent.aff hE.ent.nth hQ hVo hf hnw h
  · obtain ⟨U, hU, hb⟩ := hUB
    exact irq_acc_fire_wk2C ar hA hK hVn hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL
      (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) hSL.v hSL.h
      (irq_rvi_run ar hA hE.ent.inv hRV hf h) hRV hQ hVo hf hnw h

/-- **`FW7` for `irq_localPathG4`** (module docstring): an accepted fire-case run is the run on the cut guard. -/
theorem irq_fw7 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) (hPL : PlanLk lk pl)
    (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s) :
    ∀ s a s1 a1, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → VcEnt K vcpuOf (L.mem s) (L.curW s) →
      VcOut Vc (L.ksb s) (L.mem s) → IrqFire st ar s a →
      localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1) →
      localtimer.handle_timer_irq_local
        (guard st (rs7 Vc (rsW K vcpuOf (MaxR K st lk s))) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq pl =
          ok (true, s1, a1) := by
  intro s a s1 a1 hE hQ hVo hf h
  exact irq_fw7P ar hA hK hVn hPL hOL hE (hUB s hE) (hSL s hE) (hRVe s hE) hQ hVo hf h

/-- **`AvoidW7` for `irq_localPathG4`**: `irq_avoidW7` with its fire case `FW7` proved (`irq_fw7`). No [W]. -/
theorem irq_avoidW7G4 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s)
    (hVn : VcNone K Vc) :
    AvoidW7 K Vc vcpuOf (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
      ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe) := by
  unfold irq_localPathG4
  exact irq_avoidW7 ar hA hK hUO hm hEU hlk _ _ hVn (irq_fw7 ar hA hK hVn hPL hOL hUB hSL hRVe)

end top

end
end Fl4ProofsA64.P2.AvoidWA
