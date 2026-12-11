import Fl4ProofsA64.P3.S1aWaitBlock
import Fl4ProofsA64.P3.S1aMainStep7
import Fl4ProofsA64.P1.S1aSchedYieldEnt2
import Fl4ProofsA64.P1.QueueZombieEnc

/-!
P3 (aarch64, W36 slot 1): **the root `SysWait` on an idle endpoint that switches to `t`, as one step of the run relation** (`rc_wait_step`,
c3, mainline step 10).

The caller `r` blocks on the endpoint `e` (`syscall.dispatch_syscall.waitBlock`), `schedule` takes the one ready thread `t`
(`sched.schedule.chooseSwitchG`, blocked case), `activate_thread` and `vcpu::check` do nothing (`t` is `Running`).  Exit: `RunCtx0` of `t`,
`EpWaiter e r` (what step 11 assumes), the queue at priority 255 empty, no SC word of `Ω` changed, and the write set `WaitW`.

Premises: **[P]** `clk : ClockStill` (as `rc_yield_step`).  The rest are word and queue facts at `x`, the state after the entry prefix, and the
chain's `XInv` / `SCsOK` / `SgOK` / `BoundInv` at `x`.  The step 9 → 10 seam supplies them.  No [S]/[J].  Not covered: a bound notification, a
non-zero `CONSUMED`, a sporadic root SC, other threads in the queue.  New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- The words step 10 writes after the entry prefix: those of the blocking `SysWait` and of the switch to `t`. -/
def WaitW (st : machine.Store BS) [L : LawfulStore st] (x : BS) (r t e b : U64) : Prop :=
  WaitIpcW st x e r b ∨ ChooseSwitchW st x r t b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **Mainline step 10: the root thread `r` waits on the idle endpoint `e` and `t` runs** (module docstring). -/
theorem rc_wait_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (g : S1aG BS)
    {T Cs Ω Sg Ac Rp Scs Nt : Set U64} {Z : U64 → Nat} {H : Heap} {s x : BS} {a : WA} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo zt : Nat} {osc tsc hi ti t cn ib r tcn e cptr slot bl bd : U64} {sd cg cgr : Bool}
    (ctx : RunCtx bst T r osc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    -- the invariants
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hB : BoundInv bst T Ac x) (hS : SgOK bst Ω Sg x)
    (hX : XInv bst T Cs Ω Sg Rp Scs Nt Z x) (hSC : SCsOK bst T Ω Sg Scs Z Ac x)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs x y)
    -- the caller's SchedContext
    (hq : SCq bst x Ω osc zo) (hact : bL.rmax x osc ≠ 0#u64) (hrr : bL.rperiod x osc = 0#u64)
    (hidle : bL.mem x (bL.nodeA x layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead x osc = hi) (hti : bL.rtail x osc = ti) (hdist : hi ≠ ti)
    (hc : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : BudArchOK a x (fun m => m.val ≤ (bL.mem x (raA osc hi)).val ∧
      m.val ≤ (wa (bL.mem x (raA osc hi)) (bL.mem x (raA osc ti))).val))
    -- the endpoint
    (hlk : cspace.lookup_slot bst x r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
    (hc_ : obj.Slot.cap bst slot x = ok (.Endpoint e bd sd true cg cgr))
    (hbn : bL.mem x (boundA r) = 0#u64) (hhd : bL.mem x (epHeadA e) = 0#u64) (hts : bL.mem x (epTSA e) = 0#u64)
    (hH : H e = some .ep) (hE : EpPlaced T e)
    (heN : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ epHeadA e ∧ bL.nodeAt x (bL.cpu x) o ≠ epTSA e)
    (heΩ : epHeadA e ∉ Ω ∧ epTSA e ∉ Ω)
    -- the thread switched in
    (hQt : Q (bL.cpu x) 255#u64 = [t]) (htst : bL.mem x (stA t) = sched.TS_RUNNING)
    (htinq : bL.mem x (inqA t) = sched.Q_QUEUED) (hty : bL.mem x (yieldA t) = 0#u64) (htsc : bL.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    (htin : SCin bst x Ω tsc zt) (htr : bL.rperiod x tsc = 0#u64)
    (htI : bL.idleW x ≠ t) (htT : t ∈ T) (htflags : bL.mem x (wa t 3456#u64) = 0#u64)
    (htcn : capA bst x (slotIdx t 0#u64) = .CNode tcn 13#u64 51#u64 0#u64)
    -- the domain time
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtW : ¬ WaitIpcW bst x e r (wa (bL.ksb x) layout.ks.DOMAIN_TIME))
    (hdtA : Aligned (wa (bL.ksb x) layout.ks.DOMAIN_TIME)) :
    ∃ (b : Bool) (y : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysWait false = ok (b, y, a') ∧
      RunCtx0 bst T t tsc tcn y ∧ EpWaiter bst e r y ∧ bL.curW y ≠ bL.idleW y ∧
      SchedQueuesInv bst T Cs Ω H y (Function.update Q (bL.cpu x) (Function.update (Q (bL.cpu x)) 255#u64 [])) R ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CUR_SC) = tsc ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧
      (∀ w ∈ Ω, bL.mem y w = bL.mem x w) ∧ WritesIn bst x y (WaitW bst x r t e) := by
  have ctxx : RunCtx bst T r osc cn ib x := hx ▸ ctx.wrFip _
  have hcx : bL.curW x = r := ctxx.cur
  have hrT : r ∈ T := ctxx.inT
  have hra : TcbAddr r := h.tcbs r hrT
  have hta : TcbAddr t := h.tcbs t htT
  have htr_ : t ≠ r := fun e_ => hne (by rw [← htsc, e_, ctxx.scw])
  have hN : NodePlaced bst T x (bL.cpu x) := ctxx.placed
  have hcC : bL.cpu x ∈ Cs := h.cur
  have hact0 : bL.actionW x = sched.ACTION_RESUME_CURRENT := by
    rw [ctxx.act]; simp [sched.ACTION_RESUME_CURRENT]
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨z, wfs, disp, zSt, zBl, zRp, zAct, zN, zP, zH, zT, wz⟩ :=
    syscall.dispatch_syscall.waitBlock (ar := AR1) (st := bst) (x := x) a1 h.tcbs hrT hE hN heN hcx hcap hlk hc_ hbn hhd hts hact0
  have kz : bL.ksb z = bL.ksb x := wz.1
  have cz : bL.cpu z = bL.cpu x := wz.2.1
  -- the scheduler invariant after blocking
  have hcb : CanBlock bst T Ac x r :=
    { mem := hrT
      nb := by rw [ctxx.run]; simp [Blocked, sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN]
      nrp := by rw [ctxx.run]; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY]
      nq := by rw [ctxx.inq]; simp
      nr := by rw [ctxx.inq]; simp
      na := by rw [ctxx.act]; exact fun e_ => hra.ne0 (by rw [← e_]; rfl)
      ni := ctxx.nidle
      ac := fun _ => by
        rw [ctxx.scw]; exact hba }
  have hst0 : bL.epState x e = 0#u64 ∨ bL.epState x e = 2#u64 := by
    refine Or.inl ?_
    unfold LawfulStore.epState
    rw [hts]; apply eq_of_bv; simp only [UScalar.bv_and]; rfl
  have inv := endpoint.wait_for_sender.inv (st := bst) x r e true 0#u64 Q R h hB hX hSC hS hrT (fun _ => hcb) hH hst0
    (fun hh => absurd rfl hh)
  rw [wfs, WP.spec_ok] at inv
  obtain ⟨hz, -, -, -, -⟩ := inv
  -- what blocking leaves
  have fa : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa u K) :=
    fun u hu K hK h8 => field_aligned hu hK h8
  have nodeF : ∀ (o u K : U64), o.val < 4288 → u ∈ T → K.val < 4096 → bL.nodeAt x (bL.cpu x) o ≠ wa u K :=
    fun o u K ho hu hK => node_ne_field hN ho hu (h.tcbs u hu) hK
  have rF : ∀ K : U64, K.val < 4096 → ∀ b : U64, b = wa r K → (K.val ≠ 3328 ∧ K.val ≠ 3336 ∧ K.val ≠ 3360 ∧ K.val ≠ 3496 ∧
      K.val ≠ 3504) → ¬ WaitIpcW bst x e r b := by
    intro K hK b eb hn hw
    have fv : ∀ K' : U64, K'.val < 4096 → wa r K = wa r K' → K.val = K'.val := fun K' hK' e_ => by
      have := congrArg UScalar.val e_
      rw [field_val hra hK, field_val hra hK'] at this
      omega
    have hd := hE.disj r hrT
    have hv := field_val hra hK
    rw [eb] at hw
    rcases hw with h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_
    · rw [stA_eq] at h_; exact hn.1 (fv _ (by simp) h_)
    · exact hn.2.1 (fv _ (by simp) h_)
    · exact hn.2.2.1 (fv _ (by simp) h_)
    · exact nodeF _ r K (by rw [act_val]; omega) hrT hK h_.symm
    · exact hn.2.2.2.1 (fv 3496#u64 (by simp) h_)
    · exact hn.2.2.2.2 (fv 3504#u64 (by simp) h_)
    · have := congrArg UScalar.val h_; rw [hv, epHeadA_val] at this; omega
    · have := congrArg UScalar.val h_; rw [hv, epTSA_val hE] at this; omega
  have uF : ∀ u ∈ T, u ≠ r → ∀ K : U64, K.val < 4096 → ¬ WaitIpcW bst x e r (wa u K) := by
    intro u hu hur K hK hw
    have hua := h.tcbs u hu
    have ff : ∀ K' : U64, K'.val < 4096 → wa u K ≠ wa r K' := fun K' hK' e_ =>
      tcb_fields_ne hua hra hur hK hK' (congrArg UScalar.val e_)
    have hd := hE.disj u hu
    have hv := field_val hua hK
    rcases hw with h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_
    · rw [stA_eq] at h_; exact ff _ (by simp) h_
    · exact ff _ (by simp) h_
    · exact ff _ (by simp) h_
    · exact nodeF _ u K (by rw [act_val]; omega) hu hK h_.symm
    · exact ff 3496#u64 (by simp) h_
    · exact ff 3504#u64 (by simp) h_
    · have := congrArg UScalar.val h_; rw [hv, epHeadA_val] at this; omega
    · have := congrArg UScalar.val h_; rw [hv, epTSA_val hE] at this; omega
  have ΩF : ∀ w ∈ Ω, ¬ WaitIpcW bst x e r w := by
    intro w hw hW
    have ho := homega w hw
    have nf : ∀ K : U64, K.val < 4096 → w ≠ wa r K := fun K hK e_ =>
      out_ne_field ho hrT hra hK (congrArg UScalar.val e_.symm)
    rcases hW with h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_
    · rw [stA_eq] at h_; exact nf _ (by simp) h_
    · exact nf _ (by simp) h_
    · exact nf _ (by simp) h_
    · exact out_ne_node ho hcC hN (by rw [act_val]; omega) (congrArg UScalar.val h_.symm)
    · exact nf 3496#u64 (by simp) h_
    · exact nf 3504#u64 (by simp) h_
    · exact heΩ.1 (h_ ▸ hw)
    · exact heΩ.2 (h_ ▸ hw)
  have nF : ∀ o : U64, o.val < 4288 → o.val ≠ 16 → ¬ WaitIpcW bst x e r (bL.nodeAt x (bL.cpu x) o) := by
    intro o ho h16 hw
    rcases hw with h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_
    · rw [stA_eq] at h_; exact nodeF o r _ ho hrT (by simp) h_
    · exact nodeF o r _ ho hrT (by simp) h_
    · exact nodeF o r _ ho hrT (by simp) h_
    · exact nodeAt_ne hN ho (by rw [act_val]; omega) (by rw [act_val]; exact h16) h_
    · exact nodeF o r 3496#u64 ho hrT (by simp) h_
    · exact nodeF o r 3504#u64 ho hrT (by simp) h_
    · exact (heN o ho).1 h_
    · exact (heN o ho).2 h_
  have kΩ : ∀ w ∈ Ω, bL.mem z w = bL.mem x w := fun w hw => wz.mem_eq (homega w hw).1 (ΩF w hw)
  have kT : ∀ u ∈ T, u ≠ r → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem z (wa u K) = bL.mem x (wa u K) :=
    fun u hu hur K hK h8 => wz.mem_eq (fa u (h.tcbs u hu) K hK h8) (uF u hu hur K hK)
  have kR : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val ≠ 3328 ∧ K.val ≠ 3336 ∧ K.val ≠ 3360 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) →
      bL.mem z (wa r K) = bL.mem x (wa r K) := fun K hK h8 hn => wz.mem_eq (fa r hra K hK h8) (rF K hK _ rfl hn)
  have kN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      bL.mem z (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) :=
    fun o ho h8 h16 => wz.mem_eq (nodeAt_aligned hN ho h8) (nF o ho h16)
  have nz : ∀ o, bL.nodeAt z (bL.cpu z) o = bL.nodeAt x (bL.cpu x) o := fun o => by rw [cz, nodeAt_of_ksb kz]
  have curz : bL.curW z = r := by
    unfold LawfulStore.curW
    rw [nz, kN _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega)]; exact hcx
  have idlz : bL.idleW z = bL.idleW x := by
    unfold LawfulStore.idleW
    rw [nz, kN _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega)]
  have scZ : ∀ {sc : U64} {n_ : Nat}, RefillsWF bst x sc n_ → (∀ b, Aligned b → InSC sc n_ b → b ∈ Ω) →
      bL.rmax z sc = bL.rmax x sc ∧ bL.rperiod z sc = bL.rperiod x sc ∧ bL.rhead z sc = bL.rhead x sc ∧
        bL.rtail z sc = bL.rtail x sc := by
    intro sc n_ w m
    obtain ⟨h8, -, -⟩ := w.bounds
    obtain ⟨hsz, ep, em, eh, et, -⟩ := w.inside
    have p := m (periodA sc) (by unfold Aligned; rw [ep]; omega) ⟨by omega, by omega⟩
    have q_ := m (headA sc) (by unfold Aligned; rw [eh]; omega) ⟨by omega, by omega⟩
    have t_ := m (tailA sc) (by unfold Aligned; rw [et]; omega) ⟨by omega, by omega⟩
    have v := m (maxA sc) (by unfold Aligned; rw [em]; omega) ⟨by omega, by omega⟩
    exact ⟨kΩ _ v, kΩ _ p, kΩ _ q_, kΩ _ t_⟩
  have wfo := hq.1 hact
  have so := scZ wfo hq.2.1
  have st_ := scZ htin.1 htin.2
  have wfz : RefillsWF bst z osc zo := wfo.agree fun b hb hi' => kΩ b (hq.2.1 b hb hi')
  have scqz : SCq bst z Ω osc zo := ⟨fun _ => wfz, hq.2⟩
  have tinz : SCin bst z Ω tsc zt := htin.agree kΩ
  -- `schedule`
  have ts : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem z (wa t K) = bL.mem x (wa t K) := fun K hK h8 => kT t htT htr_ K hK h8
  have tST : bL.mem z (stA t) = sched.TS_RUNNING := by
    rw [stA_eq, ts _ (by simp) (by simp), ← stA_eq]; exact htst
  have rSC : bL.mem z (scA r) = osc := by
    rw [scA_eq, kR _ (by simp) (by simp) (by simp), ← scA_eq]; exact ctxx.scw
  have rINQ : bL.mem z (inqA r) = 0#u64 := by
    rw [inqA_eq, kR _ (by simp) (by simp) (by simp), ← inqA_eq]; exact ctxx.inq
  have sch := sched.schedule.chooseSwitchG (st := bst) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (zo := zo) (zt := zt) (l := []) (Q := Q) (R := R)
    (r := r) (t := t) (osc := osc) (tsc := tsc) (hi := hi) (ti := ti) (ar := AR1) Wit2.ar1_total z
  -- the syscall prefix
  obtain ⟨mb, emb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hmbc, hge⟩ := hbud a1 hn mb emb
  have sw := sch a1 hz (by rw [cz]; exact hQt)
    (Or.inr ⟨rfl, by
      rw [zSt]; unfold Runnable sched.TS_BLOCKED_ON_RECV sched.TS_RUNNING sched.TS_RESTART sched.TS_RUNNING_VM; simp⟩)
    (by rw [nz, kN _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])]
        exact ctxx.tmin)
    (by rw [nz, kN _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
          (by simp [layout.node.RELEASE_HEAD])]
        exact ctxx.rhd)
    (by rw [kz, wz.mem_eq hdtA hdtW]; exact hdt)
    (by unfold LawfulStore.actionW; rw [nz]; exact zAct) curz
    (by rw [nz, kN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
        exact ctxx.csc)
    (by rw [nz, kN _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]
        exact hc)
    (by rw [nz, kN _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]
        exact hidle)
    rSC hosc0
    (by rw [inqA_eq, ts _ (by simp) (by simp), ← inqA_eq]; exact htinq)
    (by rw [scA_eq, ts _ (by simp) (by simp), ← scA_eq]; exact htsc) hne
    (by rw [prioA_eq, ts _ (by simp) (by simp), ← prioA_eq]; exact hpt)
    (by rw [affA_eq, ts _ (by simp) (by simp), ← affA_eq, cz]; exact hat)
    scqz (by rw [so.1]; exact hact) (by rw [so.2.1]; exact hrr) (by rw [so.2.2.1]; exact hhi) (by rw [so.2.2.2]; exact hti)
    hdist tinz (by rw [st_.2.1]; exact htr)
  obtain ⟨⟨s1, a2⟩, esch, hp⟩ := specEx sw
  simp only [WP.uncurry'_pair] at hp
  obtain ⟨cur1, act1, inv1, it1, ir1, csc1, rep1, con1, -, -, -, om1, w1⟩ := hp
  rw [cz] at inv1
  simp only [nz] at csc1 rep1 con1 om1
  have k1 : bL.ksb s1 = bL.ksb x := w1.1.trans kz
  have c1 : bL.cpu s1 = bL.cpu x := w1.2.1.trans cz
  -- the words after `schedule`
  have fld1 : ∀ u ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 → bL.mem s1 (wa u K) = bL.mem z (wa u K) :=
    fun u hu K hK h8 hl hq_ => ChooseSwitchW.keep_field w1 h.tcbs hrT htT (hz.nodes _ hz.cur) hu hK h8 hl hq_
  have lnk : ∀ u ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val = 3496 ∨ K.val = 3504) →
      bL.mem s1 (wa u K) = bL.mem z (wa u K) := by
    intro u hu K hK h8 hv
    have hua := h.tcbs u hu
    refine w1.mem_eq (fa u hua K hK h8) ?_
    rintro (⟨w, hw, h_ | h_⟩ | h_ | ⟨o, -, ho, -, e_⟩)
    · have hwT : w ∈ T := by
        simp at hw; rcases hw with rfl | rfl <;> assumption
      have := congrArg UScalar.val h_
      rw [field_val hua hK, nextA_val (h.tcbs w hwT)] at this
      simp [nextOff] at this
      have := hua.align; have := (h.tcbs w hwT).align; omega
    · have hwT : w ∈ T := by
        simp at hw; rcases hw with rfl | rfl <;> assumption
      have := congrArg UScalar.val h_
      rw [field_val hua hK, prevA_val (h.tcbs w hwT)] at this
      simp [prevOff] at this
      have := hua.align; have := (h.tcbs w hwT).align; omega
    · have := congrArg UScalar.val h_
      rw [inqA_eq, field_val hua hK, field_val hta (by simp)] at this
      have e3 : (3592#u64 : U64).val = 3592 := rfl
      have := hua.align; have := hta.align; omega
    · rw [nz] at e_
      exact node_ne_field hN ho hu hua hK e_.symm
  have node1 : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ ChooseSwitchOff o.val →
      bL.mem s1 (bL.nodeAt x (bL.cpu x) o) = bL.mem z (bL.nodeAt x (bL.cpu x) o) := by
    intro o ho h8 hn_
    have ho' : o.val < 4288 := by omega
    refine w1.mem_eq (nodeAt_aligned hN ho' h8) ?_
    rintro (⟨w, hw, e_ | e_⟩ | e_ | ⟨o', hp_, hlt, -, e_⟩)
    · have hwT : w ∈ T := by simp at hw; rcases hw with rfl | rfl <;> assumption
      exact nodeF o w _ ho' hwT (by simp [nextOff]) e_
    · have hwT : w ∈ T := by simp at hw; rcases hw with rfl | rfl <;> assumption
      exact nodeF o w _ ho' hwT (by simp [prevOff]) e_
    · rw [inqA_eq] at e_; exact nodeF o t _ ho' htT (by simp) e_
    · rw [cz, nodeAt_of_ksb kz] at e_
      have : o.val ≠ o'.val := fun h_ => hn_ (h_ ▸ hp_)
      exact nodeAt_ne hN ho' hlt this e_
  have yt1 : bL.mem s1 (yieldA t) = 0#u64 := by
    have e_ : yieldA t = wa t 3472#u64 := rfl
    rw [e_, fld1 t htT _ (by simp) (by simp) (by simp) (by simp), ts _ (by simp) (by simp), ← e_]; exact hty
  have st1 : bL.mem s1 (stA t) = sched.TS_RUNNING := by
    rw [stA_eq, fld1 t htT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact tST
  have act : sched.activate_thread bst AR1 s1 a2 = ok (s1, a2) :=
    sched.activate_thread.id_running a2 (by rw [cur1]; exact yt1) (by rw [cur1]; exact st1)
  have chk : vcpu.check bst AR1 s1 a2 t = ok (s1, a2) := vcpu.check.running' s1 a2 t st1
  have fin : syscall.finish bst AR1 z a1 = ok (s1, a2) := by
    unfold syscall.finish
    rw [esch, bind_ok]
    simp only [uncurry_apply_pair]
    rw [act, bind_ok]
    simp only [uncurry_apply_pair]
    rw [cur_thread_ok, cur1, bind_ok]
    exact chk
  -- the syscall
  have hosc : bL.mem x (bL.nodeA x layout.node.CUR_SC) = osc := ctxx.csc
  have hbo : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := T) (sc := osc) (h := hi) (amt := bL.mem x (raA osc hi)) (mb := mb) hN hn rfl hosc
      hhi rfl emb (by rw [show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 from hc]; simp)
      (by rw [show bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 from hc]; simpa using hmbc)
  have hsys : syscall.syscall bst AR1 s a fl4_abi.syscall.SysWait false = ok (false, s1, a2) := by
    have n1 : ¬ (fl4_abi.syscall.SysWait < fl4_abi.syscall.SYSCALL_MIN) := by
      simp [fl4_abi.syscall.SysWait, fl4_abi.syscall.SYSCALL_MIN]
    have n2 : ¬ (fl4_abi.syscall.SysWait > fl4_abi.syscall.SYSCALL_MAX) := by
      simp [fl4_abi.syscall.SysWait, fl4_abi.syscall.SYSCALL_MAX]
    have c0 : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
      simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
    unfold syscall.syscall
    rw [cur_thread_ok, ctx.cur, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok, ut_set_regA]
    rw [← hx]
    simp only [bind_ok, flags_ok, hcx, ctxx.flags]
    simp only [c0, n1, n2, hbo]
    simp only [bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
    rw [disp, bind_ok]
    simp only [uncurry_apply_pair]
    rw [fin, bind_ok]
    rfl
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [ctx.cur, ctx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (fun _ _ => True) := by
    have en : bL.nodeAt s (bL.cpu s) layout.node.CONSUMED = bL.nodeA x layout.node.CONSUMED := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    have et : bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME = bL.nodeA x layout.node.CUR_TIME := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    refine rc_prefix (h := hi) (amt := bL.mem x (raA osc hi)) (mb := mb) ctx hn (by rw [← hx, et]) (by rw [← hx]; exact hhi)
      (by rw [← hx]; rfl) emb (by rw [← hx, en, hc]; simp) (by rw [← hx, en, hc]; simpa using hmbc)
      (fun _ _ => True) trivial
  have step : S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty
      extra gslot s s1 := by
    refine S1aStepAny.sys (S1aEntryOK.recvF (blk := true) (rep := false) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) nvm ?_) hsys
    exact WP.spec_mono hpre fun _ hn_ => WP.spec_mono hn_ fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r_ hr_ => by
        obtain ⟨s2, a3⟩ := r_
        simp only [WP.uncurry'_pair] at hr_ ⊢
        exact ⟨hr_.1, trivial⟩⟩
  -- the exit
  have wy : WritesIn bst x s1 (WaitW bst x r t e) := by
    refine (wz.trans w1).mono fun b hb => ?_
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (ChooseSwitchW.ofKsb kz cz hb)
  have idl1 : bL.idleW s1 = bL.idleW x := by
    rw [← idlz]; unfold LawfulStore.idleW
    rw [c1, nodeAt_of_ksb k1, nz, node1 _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; unfold ChooseSwitchOff; omega)]
  have y1 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 → bL.mem s1 (wa t K) = bL.mem x (wa t K) :=
    fun K hK h8 hl hq_ => (fld1 t htT K hK h8 hl hq_).trans (ts K hK h8)
  have nA1 : ∀ o, bL.nodeA s1 o = bL.nodeAt x (bL.cpu x) o := fun o => by
    unfold LawfulStore.nodeA; rw [c1, nodeAt_of_ksb k1]
  have nodeX : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ ChooseSwitchOff o.val → o.val ≠ 16 →
      bL.mem s1 (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o) :=
    fun o ho h8 hn_ h16 => (node1 o ho h8 hn_).trans (kN o (by omega) h8 h16)
  have capt : capA bst s1 (slotIdx t 0#u64) = capA bst x (slotIdx t 0#u64) := by
    rw [slotIdx0]
    have e0 : wa t 0#u64 = t := by
      apply UScalar.eq_of_val_eq
      rw [field_val hta (by simp)]; simp
    have a0 := y1 0#u64 (by simp) (by simp) (by simp) (by simp)
    rw [e0] at a0
    unfold capA
    rw [a0, y1 8#u64 (by simp) (by simp) (by simp) (by simp)]
  have rc0 : RunCtx0 bst T t tsc tcn s1 :=
    { inT := htT
      taddr := hta
      cur := cur1
      nidle := by rw [idl1]; exact htI
      run := st1
      flags := (y1 3456#u64 (by simp) (by simp) (by simp) (by simp)).trans htflags
      yld := yt1
      scw := by rw [scA_eq, y1 _ (by simp) (by simp) (by simp) (by simp), ← scA_eq]; exact htsc
      inq := it1
      cnode := by rw [capt]; exact htcn
      placed := inv1.nodes _ inv1.cur
      csc := by
        show bL.mem s1 (bL.nodeA s1 layout.node.CUR_SC) = tsc
        rw [nA1]; exact csc1
      act := act1
      repr := by rw [nA1]; exact rep1
      tmin := by
        rw [nA1, nodeX _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
          (by unfold ChooseSwitchOff; simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])]
        exact ctxx.tmin
      rhd := by
        rw [nA1, nodeX _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
          (by unfold ChooseSwitchOff; simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])]
        exact ctxx.rhd }
  have fr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 → bL.mem s1 (wa r K) = bL.mem z (wa r K) :=
    fun K hK h8 hl hq_ => fld1 r hrT K hK h8 hl hq_
  have epK : ∀ b : U64, Aligned b → (b = epHeadA e ∨ b = epTSA e) → bL.mem s1 b = bL.mem z b := by
    intro b ab hb
    have hvb : e.val ≤ b.val ∧ b.val < e.val + 16 := by
      rcases hb with rfl | rfl
      · rw [epHeadA_val]; omega
      · rw [epTSA_val hE]; omega
    have nf : ∀ u ∈ T, ∀ K : U64, K.val < 4096 → b ≠ wa u K := fun u hu K hK e_ => by
      have := congrArg UScalar.val e_
      rw [field_val (h.tcbs u hu) hK] at this
      have := hE.disj u hu; omega
    refine w1.mem_eq ab ?_
    rintro (⟨w, hw, e_ | e_⟩ | e_ | ⟨o, -, ho, -, e_⟩)
    · have hwT : w ∈ T := by simp at hw; rcases hw with rfl | rfl <;> assumption
      exact nf w hwT _ (by simp [nextOff]) e_
    · have hwT : w ∈ T := by simp at hw; rcases hw with rfl | rfl <;> assumption
      exact nf w hwT _ (by simp [prevOff]) e_
    · rw [inqA_eq] at e_; exact nf t htT _ (by simp) e_
    · rw [cz, nodeAt_of_ksb kz] at e_
      rcases hb with rfl | rfl
      · exact (heN o ho).1 e_.symm
      · exact (heN o ho).2 e_.symm
  have aH : Aligned (epHeadA e) := by unfold Aligned; rw [epHeadA_val]; exact hE.align
  have aT : Aligned (epTSA e) := by unfold Aligned; rw [epTSA_val hE]; have := hE.align; omega
  have waiter : EpWaiter bst e r s1 :=
    { head := (epK _ aH (Or.inl rfl)).trans zH
      tail := (epK _ aT (Or.inr rfl)).trans zT
      next := (lnk r hrT 3496#u64 (by simp) (by simp) (by simp)).trans zN
      prev := (lnk r hrT 3504#u64 (by simp) (by simp) (by simp)).trans zP
      state := by rw [stA_eq, fr _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact zSt
      block := (fr _ (by simp) (by simp) (by simp) (by simp)).trans zBl
      reply := (fr _ (by simp) (by simp) (by simp) (by simp)).trans zRp
      inq := ir1.trans rINQ }
  exact ⟨false, s1, a2, step, hsys, rc0, waiter, by rw [cur1, idl1]; exact fun e_ => htI e_.symm, inv1, csc1, con1,
    fun w hw => (om1 w hw).trans (kΩ w hw), wy⟩

end Fl4ProofsA64.P3
