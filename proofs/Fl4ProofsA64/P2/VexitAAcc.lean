/-
# P2 (AArch64 vcpu run, line P2-A64V gen 3): the exit's accepted half up to the `schedule` boundary

`vexitA_gs_of` (`P2/VexitAWalk.lean`) asks the accepted tails `vxTail` / `vxTailH` (`complete_run`,
`check_budget`, `localvm.finish`) to run the same on the guarded store at the post-`update_timestamp` state `X1`
(`hfin` / `hfinH`, i.e. the [W] premise `VxAcc` of `vxa_localPath`). This module proves the two steps before
`finish` on any store answering as `st` on `VxRS K Locks s` and writing as `st` on `VxWS K Locks s` (the sets at
the entry state `s`), reusing P2-A64's generated / shared guards (`AccessVcpuRun.vcpu.complete_run.guard`,
`AccessVcpu`'s `NodeSt`, `AccessLeaf`'s node and STATE guards, `AccessSched.sporadic.sufficient.guard`), and stops
at the `finish` (= `schedule`, `activate_thread`, `vcpu.check`) call:

* generic guards: **`sched.schedule_tcb.guardC`** / **`sched.set_thread_state.guardC`** (a null SC: no
  `REFILL_MAX` read, via `sched.is_schedulable.guardC`), **`crunTail.guardA`** (`complete_run`'s tail:
  `set_thread_state RUNNING`, `cur_thread`, `set_vm_root`, the last a hypothesis), **`sched.check_budget.guardS`**
  (sufficient budget: `check_budget` reads `CUR_SC`, `CONSUMED`, the refill head; `is_cur_domain_expired` reads
  nothing with one domain);
* the exit's words under rules 7 and 8: `VBase.ctWR` (a word of the current, unbound thread outside the gate,
  timer and queue-link fields: its home core's), `VBase.nodeWR`, `VBase.tslotR` (its own capability slots, the
  gate's), `VxPre.vcWR` (a non-binding word of `vc`: `lock vc`), `VxPre.gregR` (a register of `vc`'s bound guest:
  `lock vc`, rule 8);
* **`vxa_crun`**: `complete_run ct` at `X1` runs the same on the guarded store (every hypothesis of
  `vcpu.complete_run.guard` discharged from `VxPre`, `XKeep s X1` and the facts below);
* **`vxa_tail_of`** / **`vxa_tailH_of`**: `hfin` / `hfinH`'s equations from the `complete_run` step, the
  `check_budget` step and the remaining `finish` step (`hfn`).

Hypotheses of `vxa_crun` beyond `VxPre`: `hub` [P] (the current thread has no bound VCPU: fl4-kernel `entry.rs`
routes `bound ≠ 0` to the gate, as `VrPre.ctub`), `hf` (`vfit_of`, P1's `VcOK.fit`), `hgb` (`gbind_of`: the
guest's `VCPU` names `vc`; [J] `VcBack`), the run frame `U` (`RunBuf` at `X1`, user words: P1's `VcTy.buf` with
`Ub = K.user`), and `hvr` [W] (`set_vm_root ct` at the post-`set_thread_state` states: `VmRootR (VxRS …)`, which
needs a `TabRd` fact as A64 `VmPre.tab` [J]). Remaining for `hfin` beyond this module: `hsuf` (the budget is still
sufficient after `complete_run`: its write set, P1's `vcpu.complete_run.vw`, misses `CUR_SC`, `CONSUMED` and the
SC words, at a `Cur0` state) and `hfn` (`finish` at the resume state, the A64T-generated `schedule` guards).
-/
import Fl4ProofsA64.P2.VcpuLayJ
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField tcbOwner slotOwner TcbSlot)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special GuestW VcpuGate rpermV_of_own
  wpermV_of_own)

/-! ## Generic guards -/

section gen
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable {A : Type} (ar : machine.Arch A)

/-- `schedule_tcb` with a possibly null SC. -/
theorem sched.schedule_tcb.guardC (s : S) (t : obj.Tcb) (hn : NodeSt (L := L) R W s)
    (h1 : R (stA t)) (h2 : R (scA t)) (h3 : L.mem s (scA t) ≠ 0#u64 → R (maxA (L.mem s (scA t))))
    (h4 : R (inqA t)) :
    sched.schedule_tcb gS s t = sched.schedule_tcb st s t := by
  obtain ⟨hc, ha, hwa⟩ := hn
  unfold sched.schedule_tcb
  rw [sched.cur_thread.guard (gS := gS) s hc, sched.action.guard (gS := gS) s ha,
    sched.is_schedulable.guardC (gS := gS) s t h1 h2 h3 h4, sched.set_action.guard (gS := gS) s _ hwa]

/-- `set_thread_state` with a possibly null SC. -/
theorem sched.set_thread_state.guardC (s : S) (t : obj.Tcb) (v : U64) (hn : NodeSt (L := L) R W s)
    (hw : W (stA t)) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : L.mem (L.wr s (stA t) v) (scA t) ≠ 0#u64 → R (maxA (L.mem (L.wr s (stA t) v) (scA t))))
    (h4 : R (inqA t)) :
    sched.set_thread_state gS s t v = sched.set_thread_state st s t v := by
  unfold sched.set_thread_state
  rw [obj.Tcb.set_state.guardV t s v (SWr.of_W hw), eq_of_spec_fd (obj.Tcb.set_state.spec s t v)]
  simp only [bind_ok]
  exact sched.schedule_tcb.guardC (L.wr s (stA t) v) t hn.wr h1 h2 h3 h4

/-- **`complete_run`'s tail** (`crunTail`): `set_thread_state RUNNING`, `cur_thread`, `set_vm_root` (`hk`). -/
theorem crunTail.guardA (X : S) (a : A) (ct : U64) (hn : NodeSt (L := L) R W X) (hw : W (stA ct))
    (h1 : R (stA ct)) (h2 : R (scA ct))
    (h3 : L.mem (L.wr X (stA ct) sched.TS_RUNNING) (scA ct) ≠ 0#u64 →
      R (maxA (L.mem (L.wr X (stA ct) sched.TS_RUNNING) (scA ct))))
    (h4 : R (inqA ct))
    (hk : ∀ s11, sched.set_thread_state st X ct sched.TS_RUNNING = ok s11 →
      R (L.nodeAt s11 (L.cpu s11) layout.node.CUR_THREAD) ∧
        vspace.set_vm_root gS ar s11 a ct = vspace.set_vm_root st ar s11 a ct) :
    crunTail ar gS X a ct = crunTail ar st X a ct := by
  unfold crunTail
  rw [sched.set_thread_state.guardC X ct _ hn hw h1 h2 h3 h4]
  refine bind_guard_congr rfl fun s11 e => ?_
  obtain ⟨hc, hv⟩ := hk s11 e
  rw [sched.cur_thread.guard (gS := gS) s11 hc]
  refine bind_guard_congr rfl fun t _ => bind_guard_congr rfl fun b _ => ?_
  by_cases hb : b = true
  · rw [if_pos hb, if_pos hb]; exact hv
  · rw [if_neg hb, if_neg hb]

/-- **`check_budget` with a sufficient budget** reads `CUR_SC`, `CONSUMED` and the current SC's refill head. -/
theorem sched.check_budget.guardS (s : S) (a : A)
    (h1 : R (L.nodeAt s (L.cpu s) layout.node.CUR_SC)) (h2 : R (L.nodeAt s (L.cpu s) layout.node.CONSUMED))
    (h3 : ∀ sc, sched.cur_sc st s = ok sc → RdHead (L := L) R s sc)
    (hsuf : ∀ sc c, sched.cur_sc st s = ok sc → sched.consumed st s = ok c →
      sporadic.sufficient st ar s a sc c = ok true) :
    sched.check_budget gS ar s a = sched.check_budget st ar s a := by
  unfold sched.check_budget
  rw [sched.cur_sc.guard (gS := gS) s h1]
  refine bind_guard_congr rfl fun sc esc => ?_
  rw [sched.consumed.guard (gS := gS) s h2]
  refine bind_guard_congr rfl fun c ec => ?_
  rw [sporadic.sufficient.guard (gS := gS) ar s a sc c (h3 sc esc), hsuf sc c esc ec]
  simp only [bind_ok, ↓reduceIte, sched.is_cur_domain_expired, if_neg num_domains_one]

end gen

/-! ## The exit's words under rules 7 and 8 -/

section words
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

/-- A word of the current, unbound thread outside the gate, timer and queue-link fields: its home core's. -/
theorem VBase.ctWR (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hub : K.vcpuOf (L.curW s) = 0#u64) {off : U64} (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (h8 : off.val % 8 = 0) (hg : ¬ GateField off.val) (htm : ¬ TimerField off.val) (hG : ¬ GField off.val) :
    VxWS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) ∧
      VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) := by
  have ht := P.hT _ P.cT
  have hta := P.lay.base.tcbA _ ht
  have hr : region K.toKLayout (core.num.U64.wrapping_add (L.curW s) off) = .tcb (L.curW s) :=
    P.lay.base.tcbw _ ht off h1 h2
  have ha : Aligned (core.num.U64.wrapping_add (L.curW s) off) := field_aligned hta h2 h8
  have hs : ¬ Special K (core.num.U64.wrapping_add (L.curW s) off) := by
    rintro (⟨v, hv⟩ | ⟨t', hr', hvc, -⟩)
    · rw [hK.none v _ hv] at hr; cases hr
    · rw [hr] at hr'; cases hr'; exact hvc hub
  have ho : own K.toKLayout (L.mem s) (fld (L.curW s) off) = .core (L.cpu s) := by
    rw [P.ownTcb hK ht h1 h2]
    simp only [tcbOwner, if_neg hg, if_neg htm, if_neg hG]
    have e := P.curAff
    unfold affA at e
    rw [show fld (L.curW s) OwnMap.oAFFINITY = core.num.U64.wrapping_add (L.curW s) 3520#u64 from rfl, e]
  have ho' : own K.toKLayout (L.mem s) (core.num.U64.wrapping_add (L.curW s) off) = .core (L.cpu s) := ho
  refine ⟨⟨ha, Or.inr (wpermV_of_own hs ?_)⟩, ⟨ha, P.notUser hK (by rw [hr]; simp), rpermV_of_own hs (Or.inl ?_)⟩⟩
  · show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _); rw [ho']; rfl
  · show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _); rw [ho']; rfl

/-- A word of this core's node: this core's. -/
theorem VBase.nodeWR (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (o : U64)
    (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    VxWS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) ∧ VxRS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) := by
  have hr := P.nodeReg o ho
  have hs : ¬ Special K (L.nodeAt s (L.cpu s) o) :=
    P.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)
  refine ⟨⟨nodeAt_aligned P.np ho h8, Or.inr (wpermV_of_own hs ?_)⟩, P.rdNode hK o ho h8⟩
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
  simp only [own, hr]; rfl

/-- A word among the first 16 bytes of one of the current thread's own capability slots: the gate's. -/
theorem VBase.tslotR (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {i sl b : U64}
    (hsl : obj.Tcb.slot (L.curW s) i = ok sl) (hi : i.val < 6) (hb : InW sl 16 b) (ha : Aligned b) :
    VxRS (st := st) K Locks s b := by
  obtain ⟨hp, hts⟩ := P.lay.base.tslot _ (P.hT _ P.cT) i sl hsl hi
  have hr := P.lay.base.slotw sl hp b ⟨hb.1, by have := hb.2; omega⟩
  refine P.rdOwn hK ha (P.notUser hK (by rw [hr]; simp))
    (P.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) (Or.inr ?_)
  have ho : ¬ 16 ≤ b.val - sl.val := by have := hb.1; have := hb.2; omega
  show own K.toKLayout (L.mem s) b = .gate
  simp only [own, hr, slotOwner, if_neg ho, if_pos hts]

/-- A non-binding word of the run VCPU `vc`: `lock vc`, held (rule 7). -/
theorem VxPre.vcWR (hK : RegionOKV K) (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hf : vc.val + 4096 ≤ 2 ^ 64) (hv0 : vc ≠ 0#u64) {o : U64} (ho : 0 < o.val) (ho' : o.val < 4096)
    (h8 : o.val % 8 = 0) :
    VxWS (st := st) K Locks s (core.num.U64.wrapping_add vc o) ∧
      VxRS (st := st) K Locks s (core.num.U64.wrapping_add vc o) := by
  have hvK := P.vcK hv0
  have hval : (core.num.U64.wrapping_add vc o).val = vc.val + o.val := vlj_wa_val (by omega)
  have hin : InVcpu K vc (core.num.U64.wrapping_add vc o) := ⟨hvK, by unfold InW; omega⟩
  have hA := P.lay.vA vc hvK
  have hng : ¬ VcpuGate ((core.num.U64.wrapping_add vc o).val - vc.val) := by unfold VcpuGate; omega
  have ha : Aligned (core.num.U64.wrapping_add vc o) := by unfold Aligned at *; omega
  exact ⟨⟨ha, Or.inr (OwnMapV.wpermV_vcpu hK hin hng (P.lkv hv0))⟩,
    ⟨ha, P.lay.vuser _ _ hin, OwnMapV.rpermV_vcpu hK hin hng (P.lkv hv0)⟩⟩

/-- A register of `vc`'s bound guest: `lock vc`, held (rule 8). -/
theorem VxPre.gregR (hK : RegionOKV K) (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {g : U64}
    (hv0 : vc ≠ 0#u64) (hgt : K.heap g = some .tcb) (hgv : K.vcpuOf g = vc) {j : U64} (hj : j.val < 37) :
    VxRS (st := st) K Locks s (regA g j) := by
  have hgta := P.lay.base.tcbA _ hgt
  obtain ⟨o, ho, e⟩ := regA_eq hgta (r := j) (by omega)
  rw [e]
  have hr : region K.toKLayout (fld g o) = .tcb g := P.lay.base.tcbw _ hgt o (by omega) (by omega)
  refine ⟨field_aligned hgta (by omega) (by omega), P.notUser hK (b := fld g o) (by rw [hr]; simp), ?_⟩
  have hl : Locks s (K.vcpuOf g) := by rw [hgv]; exact P.lkv hv0
  exact OwnMapV.rpermV_greg hK hgt (by rw [hgv]; exact hv0) ⟨by omega, by omega⟩ hl

end words

/-! ## `complete_run` at the post-timestamp state -/

section crun
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

theorem vxa_val (t o : U64) (ht : TcbAddr t) (ho : o.val < 4096) :
    (core.num.U64.wrapping_add t o).val = t.val + o.val := tcb_wadd_val ht ho

/-- A word of `CrW U vc ct` is none of the current thread's words at offsets `3328 ≤ off < 4096`, `off ≠ 3672`. -/
theorem vxa_notCrW (hK : RegionOKV K) (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {U : Set U64}
    (hUu : ∀ b ∈ U, b ∈ K.user) (hf : vc.val + 4096 ≤ 2 ^ 64) (hv0 : vc ≠ 0#u64) {off : U64}
    (h1 : 3328 ≤ off.val) (h2 : off.val < 4096) (h3 : off.val ≠ 3672) :
    ¬ CrW U vc (L.curW s) (core.num.U64.wrapping_add (L.curW s) off) := by
  have ht := P.hT _ P.cT
  have hta := P.lay.base.tcbA _ ht
  have hr : region K.toKLayout (core.num.U64.wrapping_add (L.curW s) off) = .tcb (L.curW s) :=
    P.lay.base.tcbw _ ht off (by omega) h2
  rintro (hu | e | e | ⟨K', k1, k2, -, e⟩)
  · have := (P.lay.base.user _ (hUu _ hu)).1
    rw [hr] at this; cases this
  · have hv : (core.num.U64.wrapping_add vc vcpu.RUN_CALLER).val = vc.val + 24 := by
      rw [vlj_wa_val (p := vc) (o := vcpu.RUN_CALLER) (by simp; omega)]; simp
    have hin : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) := ⟨P.vcK hv0, by unfold InW; omega⟩
    have hn := hK.none _ _ hin
    rw [← e] at hn
    rw [hr] at hn; cases hn
  · have e' := congrArg UScalar.val e
    unfold runVcpuA at e'
    rw [vxa_val _ _ hta h2, vxa_val _ _ hta (by simp)] at e'
    have k : (3672#u64).val = 3672 := by simp
    omega
  · have e' := congrArg UScalar.val e
    rw [vxa_val _ _ hta h2, vxa_val _ _ hta (by omega)] at e'
    omega

set_option maxHeartbeats 4000000 in
/-- **`complete_run ct` at the post-timestamp state runs the same on the guarded store** (module docstring). -/
theorem vxa_crun (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st (VxWS (st := st) K Locks s)]
    (hub : K.vcpuOf (L.curW s) = 0#u64) (hf : vc.val + 4096 ≤ 2 ^ 64)
    (hgb : L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc)
    (h0 : vc ≠ 0#u64) {X1 : S} (hk : XKeep (st := st) (K := K) s X1) (a1 : A) (stop w1 w2 w3 : U64)
    {U : Set U64} (hbuf : RunBuf st U X1 (L.curW s)) (hUu : ∀ b ∈ U, b ∈ K.user) (hal : ∀ b ∈ U, Aligned b)
    (hvr : ∀ X a', WritesIn st X1 X (CrW U vc (L.curW s)) → ∀ s11,
      sched.set_thread_state st X (L.curW s) sched.TS_RUNNING = ok s11 →
      vspace.set_vm_root gS ar s11 a' (L.curW s) = vspace.set_vm_root st ar s11 a' (L.curW s)) :
    vcpu.complete_run gS ar X1 a1 (L.curW s) stop w1 w2 w3 = vcpu.complete_run st ar X1 a1 (L.curW s) stop w1 w2 w3 := by
  have B := P.toVBase
  have htT := B.cT
  have ht := P.hT _ htT
  have hta := P.lay.base.tcbA _ ht
  have haff := P.curAff
  have hvK := P.vcK h0
  have hvA := P.lay.vA vc hvK
  obtain ⟨⟨Q, Rq, hSQ⟩, -⟩ := P.bxi
  have hTp : TcbPlaced T := hSQ.tcbs
  -- the current thread's home words
  have cw : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VxWS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) ∧
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) :=
    fun off a b c d e f => B.ctWR hK hub a b c d e f
  -- the VCPU's binding word and its value at `X1`
  have evt : core.num.U64.wrapping_add vc vcpu.TCB = vc := vtcb_self vc
  have hvr0 : region K.toKLayout vc = .none := hK.none _ _ (OwnMapV.vtcb_in hvK)
  have egst : L.mem X1 vc = L.mem s vc :=
    hk.far vc hvA (by rw [hvr0]; simp) (by rw [hvr0]; simp)
  have hrv : L.mem X1 (runVcpuA (L.curW s)) = vc := by
    rw [P.vcg]
    exact hk.ctw 3672#u64 (by simp) (by simp) (by simp)
  have vcw : ∀ o : U64, 0 < o.val → o.val < 4096 → o.val % 8 = 0 →
      VxWS (st := st) K Locks s (core.num.U64.wrapping_add vc o) ∧
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add vc o) :=
    fun o a b c => P.vcWR hK hf h0 a b c
  refine vcpu.complete_run.guard ar hA X1 a1 (L.curW s) vc stop w1 w2 w3 hta hrv h0
    (cw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2
    (vcw _ (by simp) (by simp) (by simp)).2 (vcw _ (by simp) (by simp) (by simp)).2 ?_ ?_ hbuf hal
    (fun b hb => ⟨hal b hb, Or.inl (hUu b hb)⟩) ?_ (vcw _ (by simp) (by simp) (by simp)).2 ?_ ?_ ?_ ?_
    (vcw _ (by simp) (by simp) (by simp)).1 ?_
    (cw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).1 ?_ ?_ ?_
  · -- the buffer slot's first word
    have hs : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    have k : (64#u64).val = 64 := by simp
    have hv : (sbWordA (L.curW s)).val = (L.curW s).val + 64 := by
      rw [sbWordA_eq, vxa_val _ _ hta (by simp), k]
    refine B.tslotR hK hs (by simp) ⟨le_refl _, by omega⟩ ?_
    rw [sbWordA_eq]; exact field_aligned hta (by simp) (by simp)
  · have hs : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    have k : (64#u64).val = 64 := by simp
    have k8 : (72#u64).val = 72 := by simp
    have hv : (sbWordA (L.curW s)).val = (L.curW s).val + 64 := by
      rw [sbWordA_eq, vxa_val _ _ hta (by simp), k]
    have hv8 : (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64).val = (L.curW s).val + 72 := by
      rw [sbWordA8_eq, vxa_val _ _ hta (by simp), k8]
    refine B.tslotR hK hs (by simp) ⟨by omega, by omega⟩ ?_
    rw [sbWordA8_eq]; exact field_aligned hta (by simp) (by simp)
  · -- the VCPU's register words
    intro idx hidx
    have hm : (core.num.U64.wrapping_mul idx 8#u64).val = idx.val * 8 := by
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
    obtain ⟨o, ho⟩ := vlj_u64 (64 + idx.val * 8) (by omega)
    have e1 : (core.num.U64.wrapping_add vc vcpu.REGS).val = vc.val + 64 := by
      rw [vlj_wa_val (p := vc) (o := vcpu.REGS) (by simp; omega)]; simp
    have e2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS)
        (core.num.U64.wrapping_mul idx 8#u64)).val = vc.val + 64 + idx.val * 8 := by
      rw [vlj_wa_val (p := core.num.U64.wrapping_add vc vcpu.REGS) (o := core.num.U64.wrapping_mul idx 8#u64)
        (by rw [e1, hm]; omega), e1, hm]
    have e3 : (core.num.U64.wrapping_add vc o).val = vc.val + o.val := vlj_wa_val (by omega)
    have e : core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS)
        (core.num.U64.wrapping_mul idx 8#u64) = core.num.U64.wrapping_add vc o := by
      apply UScalar.eq_of_val_eq
      rw [e2, e3]; omega
    rw [e]
    exact (vcw o (by omega) (by omega) (by omega)).2
  · -- the binding word
    rw [evt]; exact ⟨hvA, P.lay.vuser vc vc (OwnMapV.vtcb_in hvK), OwnMapV.rpermV_vtcb hK hvK⟩
  · rw [evt]; exact hvA
  · rw [evt]; exact fun hu => P.lay.vuser vc vc (OwnMapV.vtcb_in hvK) (hUu _ hu)
  · -- the guest's registers
    rw [evt, egst]
    intro hne j hj
    have hg0 : L.mem s vc ≠ 0#u64 := by simpa using hne
    obtain ⟨hgt, hgv⟩ := hgb hg0
    exact P.gregR hK h0 hgt hgv hj
  · exact (vcw vcpu.RUN_CALLER (by simp) (by simp) (by simp)).1.1
  · -- `ct`'s registers
    intro r hr
    obtain ⟨o, ho, e⟩ := regA_eq hta (r := r) hr
    rw [e]
    exact (cw o (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).1
  · obtain ⟨o, ho, e⟩ := regA_eq hta (r := layout.reg.NEXT_IP) (by simp)
    rw [e]
    simp at ho
    exact (cw o (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).2
  · -- the tail
    intro X a' hX
    have kX : L.ksb X = L.ksb s := hX.1.trans hk.ksb
    have cX : L.cpu X = L.cpu s := hX.2.1.trans hk.cpu
    have nX : ∀ o, L.nodeAt X (L.cpu X) o = L.nodeAt s (L.cpu s) o := fun o => by
      rw [cX, nodeAt_of_ksb kX]
    have hsa : (layout.node.SCHED_ACTION).val < 4288 ∧ (layout.node.SCHED_ACTION).val % 8 = 0 := by
      simp [layout.node.SCHED_ACTION]
    have hcu : (layout.node.CUR_THREAD).val < 4288 ∧ (layout.node.CUR_THREAD).val % 8 = 0 := by
      simp [layout.node.CUR_THREAD]
    have hn : NodeSt (L := L) (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) X := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [nX]
      · exact B.rdNode hK _ hcu.1 hcu.2
      · exact B.rdNode hK _ hsa.1 hsa.2
      · exact (B.nodeWR hK _ hsa.1 hsa.2).1
    have sta := cw layout.tcb.STATE (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField])
    -- the SC field at `X` is the entry's
    have hsc : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
      rw [scA_eq, hX.2.2 (core.num.U64.wrapping_add (L.curW s) 3464#u64) (field_aligned hta (by simp) (by simp))
        (vxa_notCrW hK P hUu hf h0 (off := 3464#u64) (by simp) (by simp) (by simp))]
      exact hk.ctw 3464#u64 (by simp) (by simp) (by simp)
    refine crunTail.guardA ar X a' (L.curW s) hn sta.1 sta.2
      (B.rdGate hK (off := 3464#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])) ?_
      (cw 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
        (by simp [GField])).2 ?_
    · have ew : L.mem (L.wr X (stA (L.curW s)) sched.TS_RUNNING) (scA (L.curW s)) =
          L.mem X (scA (L.curW s)) := by
        rw [scA_eq, stA_eq]
        have k1 : (3328#u64).val = 3328 := by simp
        have k2 : (3464#u64).val = 3464 := by simp
        refine L.mem_wr_ne (field_aligned hta (by simp) (by simp)) (field_aligned hta (by simp) (by simp)) ?_
        rw [vxa_val _ _ hta (by simp), vxa_val _ _ hta (by simp), k1, k2]; omega
      rw [ew, hsc]
      intro hne
      obtain ⟨h1, h2⟩ := B.boundSc hK htT haff hne
      exact B.rdMax hK h1 h2
    · intro s11 e11
      have hNX : NodePlaced st T X (L.cpu X) := by rw [cX]; exact B.np.ksb kX
      obtain ⟨w11, -, -⟩ := post_of_ok (sched.set_thread_state.vckW2 X (L.curW s) _ hTp hNX htT) e11
      refine ⟨?_, hvr X a' hX s11 e11⟩
      rw [w11.2.1, nodeAt_of_ksb w11.1, nX]
      exact B.rdNode hK _ hcu.1 hcu.2

end crun

/-! ## The tails up to `finish` -/

section tail
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {gS : machine.Store S}
variable {A : Type} (ar : machine.Arch A)

/-- **`hfin`'s equation** from the `complete_run` step (`hcr`, `vxa_crun`), the `check_budget` step (`hcb`,
`sched.check_budget.guardS`) and the remaining `finish` step (`hfn`). -/
theorem vxa_tail_of {X1 : S} {a1 : A} {ct stop w1 w2 w3 : U64}
    (hcr : vcpu.complete_run gS ar X1 a1 ct stop w1 w2 w3 = vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3)
    (hcb : ∀ s2 a2, vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3 = ok (s2, a2) →
      sched.check_budget gS ar s2 a2 = sched.check_budget st ar s2 a2)
    (hfn : ∀ s2 a2 x s3 a3, vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3 = ok (s2, a2) →
      sched.check_budget st ar s2 a2 = ok (x, s3, a3) → localvm.finish gS ar s3 a3 = localvm.finish st ar s3 a3) :
    vxTail ar gS X1 a1 ct stop w1 w2 w3 = vxTail ar st X1 a1 ct stop w1 w2 w3 := by
  unfold vxTail
  rw [hcr]
  refine bind_guard_congr rfl fun p2 e2 => ?_
  obtain ⟨s2, a2⟩ := p2
  try simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hcb s2 a2 e2]
  refine bind_guard_congr rfl fun p3 e3 => ?_
  obtain ⟨x, s3, a3⟩ := p3
  try simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hfn s2 a2 x s3 a3 e2 e3]

/-- **`hfinH`'s equation**: the guest's `ELR_EL1` fix-up (read `hrd`, write `hwr`), then `vxa_tail_of`'s
steps at the fixed-up state. -/
theorem vxa_tailH_of {X1 : S} {a1 : A} {ct stop w1 w2 w3 g elr : U64}
    (hrd : obj.Tcb.reg gS g X1 layout.reg.ELR_EL1 = obj.Tcb.reg st g X1 layout.reg.ELR_EL1)
    (hwr : obj.Tcb.set_reg gS g X1 layout.reg.ELR_EL1 elr = obj.Tcb.set_reg st g X1 layout.reg.ELR_EL1 elr)
    (hk : ∀ s2, (if L.mem X1 (regA g layout.reg.ELR_EL1) = core.num.U64.wrapping_sub elr 4#u64 then
        obj.Tcb.set_reg st g X1 layout.reg.ELR_EL1 elr else ok X1) = ok s2 →
      vxTail ar gS s2 a1 ct stop w1 w2 w3 = vxTail ar st s2 a1 ct stop w1 w2 w3) :
    vxTailH ar gS X1 a1 ct stop w1 w2 w3 g elr = vxTailH ar st X1 a1 ct stop w1 w2 w3 g elr := by
  have er : obj.Tcb.reg st g X1 layout.reg.ELR_EL1 = ok (L.mem X1 (regA g layout.reg.ELR_EL1)) :=
    reg_ok X1 g layout.reg.ELR_EL1
  unfold vxTailH
  rw [hrd, er]
  simp only [bind_ok, lift]
  rw [hwr]
  refine bind_guard_congr rfl fun s2 e2 => ?_
  have hv := hk s2 e2
  unfold vxTail at hv
  exact hv

end tail

end Fl4ProofsA64.P2.PathObl
