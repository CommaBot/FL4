/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`Wait` / `NBWait` on an active notification, at the record.** The caller gets
the badge and the notification becomes idle. The caller already has an SC, which is the current SC, so FL4's donation
and sporadic unblock check do nothing, and neither does the spec's tail.

* **`JSyscallA.waitActiveA`** (any `blocking`).

Every spec datum is pinned by the lookup equation, the invoked slot's cap and the spec heap at the entry state.

[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.NtfnBlockA
import Fl4ProofsA64.P1.S1aCRecv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The spec's tail of an active receive does nothing for a thread whose SC is the current SC. -/
theorem specRecvTail_curScA {τ : State Unit} {t p : ObjRef} {x : Tcb} (hk : τ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = some τ.curSc) {y : SchedContext} {k : Nat}
    (hy : τ.kheap τ.curSc = some (.schedContext y k)) : specRecvTail t p τ = ({((), τ)}, False) := by
  unfold specRecvTail maybeDonateSc
  have g := getTcbObjRef_eq (Z := Unit) Tcb.tcbSchedContext hk
  rw [hsc] at g
  have d : (do
      let scOpt ← getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t
      NonDet.when (scOpt = none) <|
        NonDet.bind (getNtfnObjRef Notification.ntfnSc p) <| NonDet.maybeM fun scPtr => do
          let scTcb ← getScObjRef SchedContext.scTcb scPtr
          NonDet.when (scTcb = none) do
            schedContextDonate scPtr t
            schedContextResume scPtr) τ = ({((), τ)}, False) := by
    rw [nd_bind_one g]
    show NonDet.when _ _ τ = _
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl
  rw [nd_bind_one d, nd_bind_one g]
  show ifCondRefillUnblockCheck (Z := Unit) (some τ.curSc) (some false) (some false) τ = _
  unfold ifCondRefillUnblockCheck NonDet.maybeM
  dsimp only
  rw [nd_bind_one (Endp.getSchedContext_eqA hy), nd_gets_bindSc, nd_pure_bind']
  unfold NonDet.when
  split
  · rename_i h
    exact absurd rfl (h.2 rfl)
  · rfl

/-! ## A passive receiver (no SC) on a notification without an SC: nothing is donated -/

/-- **A passive current thread never resumes**: with no SC, `SchedValidA` leaves a switch pending, so the scheduler
must switch away from it at the exit. -/
theorem RecvPreA.passive_noResumeA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hpas : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none) :
    σ.schedulerAction ≠ .resumeCurThread := by
  intro h
  have hidle : σ.curThread ≠ σ.idleThread := by
    intro e
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    obtain ⟨xt, hkt, -⟩ := J.ep.tcb (L.curW s) J.sr.curT
    have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    rw [← e, ct, hkt] at hy
    cases hy
    rcases J.state hkt with r | r <;> rw [r] at hs <;> cases hs
  obtain ⟨⟨x, sc, ex, es, -⟩, -⟩ := J.schedValid.act h hidle
  rw [hpas x ex] at es
  cases es

/-- The spec's donation from a notification without an SC does nothing. -/
theorem maybeDonateSc_nullA {τ : State Unit} {t p : ObjRef} {x : Tcb} (hk : τ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = none) {z : Notification} (hz : τ.kheap p = some (.notification z))
    (hzn : z.ntfnSc = none) : maybeDonateSc (Z := Unit) t p τ = ({((), τ)}, False) := by
  unfold maybeDonateSc
  have g := getTcbObjRef_eq (Z := Unit) Tcb.tcbSchedContext hk
  rw [hsc] at g
  rw [nd_bind_one g]
  show NonDet.when _ _ τ = _
  unfold NonDet.when
  rw [if_pos rfl]
  change (getNtfnObjRef (Z := Unit) Notification.ntfnSc p >>= _) τ = _
  rw [nd_bind_one (getNtfnObjRef_eqA hz _), hzn]
  rfl

/-- The spec's tail of an active receive does nothing for a passive thread on a notification without an SC. -/
theorem specRecvTail_nullA {τ : State Unit} {t p : ObjRef} {x : Tcb} (hk : τ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = none) {z : Notification} (hz : τ.kheap p = some (.notification z))
    (hzn : z.ntfnSc = none) : specRecvTail t p τ = ({((), τ)}, False) := by
  unfold specRecvTail
  have g := getTcbObjRef_eq (Z := Unit) Tcb.tcbSchedContext hk
  rw [hsc] at g
  rw [nd_bind_one (maybeDonateSc_nullA hk hsc hz hzn), nd_bind_one g]
  rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- FL4's donation from a notification without an SC does nothing. -/
theorem maybeDonate_nullA {s : S} {a : A} {t p : U64} (ht : L.mem s (scA t) = 0#u64)
    (hn : L.mem s (Notif.nScA p) = 0#u64) :
    notification.maybe_donate_sched_context st ar s a t p = ok (s, a) := by
  unfold notification.maybe_donate_sched_context
  obtain ⟨i, hi, ei⟩ := spec_existsA (obj.Tcb.sc.spec (st := st) s t)
  rw [hi, bind_ok, ei, if_pos ht]
  obtain ⟨j, hj, ej⟩ := spec_existsA (Notif.obj.Ntfn.sc.spec (st := st) s p)
  rw [hj, bind_ok, ej, hn, eq_of_spec_fd (obj.Sc.is_null.spec _), bind_ok, if_pos (by rfl)]

end

/-- A passive thread's SC word is null. -/
theorem RecvPreA.passiveWordA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hpas : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none) :
    L.mem s (scA (L.curW s)) = 0#u64 := by
  obtain ⟨x, kx, ex⟩ := J.sr.sch.tcb (L.curW s) J.sr.curT
  have hx := hpas x (by rw [J.sr.sch.curThread]; exact kx)
  rw [ex] at hx
  by_contra nz
  rw [optScA, if_neg nz] at hx
  cases hx

set_option maxHeartbeats 4000000 in
/-- **`Wait` / `NBWait` on an active notification** (module docstring). -/
theorem RecvPreA.waitActiveA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send canReply blk : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hsc : capA st s slot = .Notification p badge send true)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {b0 : Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none)
    (hown : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) ∨
      (x.ntfnSc = none ∧ ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = rsPreσA σ σ.curThread (specPtr p) y x b0) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hP := J.iplaced
  have hx := J.ntfn.at_ntfn hp hk
  set v := L.mem s (nBadgeA p) with hv
  have hb0 : v.bv = b0 := by
    have := hx.obj; rw [hact] at this; exact this.2.2
  set s1 := L.wr s (Endp.regA t layout.reg.BADGE) v with hs1
  set s2 := rsPreA st s t p with hs2
  set σ1 := updK σ (specPtr t) (.tcb (setReg xt badge_register b0)) with hσ1
  set σ2 := rsPreσA σ (specPtr t) (specPtr p) xt x b0 with hσ2
  have hta := J.sr.core.tcbs t htZ
  have hbn : badgeRegA t = Endp.regA t layout.reg.BADGE := by
    apply UScalar.eq_of_val_eq
    have := hta.fits
    have h0 : (layout.reg.BADGE).val = 0 := by simp [layout.reg.BADGE, layout.reg.X0]
    rw [badgeRegA_eq, Endp.regA_val (hP.e.tcb t htZ) (by rw [h0]; decide), h0, wa_valm,
      Nat.mod_eq_of_lt (by simp; omega)]
    simp
  obtain ⟨e1, e2, hR2, hW2, -⟩ := recv_active_prefix (st := st) hP.n J.ntfn htZ hp hk hact hkt
  -- the FL4 writes
  have hs2' : s2 = L.wr s1 (epTSA p) ((L.mem s1 (epTSA p) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) := by
    rw [hs2, rsPreA, hbn]
  have hset : obj.Ntfn.set_state st p s1 obj.NTFN_IDLE = ok s2 := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Ntfn.set_state.spec (st := st) s1 p obj.NTFN_IDLE)
    rw [hq, e, ← hs2']
  have hbv : (Endp.regA t layout.reg.BADGE).val = t.val + 256 := by
    have h0 : (layout.reg.BADGE).val = 0 := by simp [layout.reg.BADGE, layout.reg.X0]
    rw [Endp.regA_val (hP.e.tcb t htZ) (by rw [h0]; decide), h0]
  have hbal : Aligned (Endp.regA t layout.reg.BADGE) := by
    have e : Endp.regA t layout.reg.BADGE = wa t 256#u64 := by
      rw [← hbn, badgeRegA_eq]
    rw [e]; exact field_aligned hta (by simp) (by simp)
  have htsal : Aligned (epTSA p) := (foot_ts hP.n hp).1
  have htsv : p.val ≤ (epTSA p).val ∧ (epTSA p).val < p.val + 40 := by
    rw [epTSA_eq, nfield_val (hP.n.ntfn p hp) (by simp)]
    simp
  have w1 : WritesIn st s s1 (fun b => b = Endp.regA t layout.reg.BADGE) := writesIn_wr hbal
  have w2 : WritesIn st s1 s2 (fun b => b = epTSA p) := by
    rw [hs2']; exact writesIn_wr htsal
  have w : WritesIn st s s2 (fun b => b = Endp.regA t layout.reg.BADGE ∨ b = epTSA p) :=
    w1.trans w2
  have hfit := hta.fits
  have htv : ∀ O : U64, O.val < 4096 → (wa t O).val = t.val + O.val := fun O hO => by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have tcbKeep : ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → O.val ≠ 256 → L.mem s2 (wa t O) = L.mem s (wa t O) := by
    intro O h1 h2 h3
    refine w.mem_eq (field_aligned hta h1 h2) fun c => ?_
    rcases c with c | c <;> have := congrArg (fun w : U64 => w.val) c <;> simp only [htv O h1] at this
    · rw [hbv] at this; omega
    · have := hP.n.disj p hp t htZ; omega
  have hsc0 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact tcbKeep _ (by simp) (by simp) (by simp)
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have hH : H p = some .ntfn := J.utIpc.ntfn p hp
  have hnsc2 : x.ntfnSc = none → L.mem s2 (Notif.nScA p) = 0#u64 := fun h => by
    have h0 : L.mem s (Notif.nScA p) = 0#u64 := by
      have e := hx.sc.symm.trans h
      unfold optRef at e
      split_ifs at e with c
      exact c
    rw [← h0]
    refine w.mem_eq (foot_sc hP.n hp).1 fun c => ?_
    have vS : (Notif.nScA p).val = p.val + 32 := by
      rw [nScA_eq, nfield_val (hP.n.ntfn p hp) (by simp)]; simp
    rcases c with c | c
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, hbv] at e
      have := hP.n.disj p hp t htZ
      omega
    · have e := congrArg (fun w : U64 => w.val) c
      simp only [vS, epTSA_eq, nfield_val (hP.n.ntfn p hp) (K := 8#u64) (by simp)] at e
      simp at e
  have hcsc : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) →
      L.mem s2 (L.nodeA s2 layout.node.CUR_SC) = L.mem s (scA t) := fun hown => by
    have ow := J.ownWords hown
    have hcpu : L.cpu s2 = L.cpu s := w.2.1
    have hk2 : L.ksb s2 = L.ksb s := w.1
    have en : L.nodeA s2 layout.node.CUR_SC = L.nodeA s layout.node.CUR_SC := by
      unfold LawfulStore.nodeA; rw [hcpu, nodeAt_of_ksb hk2]
    rw [en, ← ow.2]
    have hcl : (L.cpu s).val < 128 := by
      obtain ⟨nn, -, hn, hcs⟩ := J.sr.csN
      have := (hcs (L.cpu s)).1 J.sr.sch.cpuCs
      omega
    have ho : (layout.node.CUR_SC).val < 4288 := by simp [layout.node.CUR_SC]
    have hnv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
    have hr : (L.ksb s).val + 223488 ≤ (L.nodeA s layout.node.CUR_SC).val ∧
        (L.nodeA s layout.node.CUR_SC).val < (L.ksb s).val + 772352 := by
      unfold LawfulStore.nodeA; rw [hnv]; omega
    have al : Aligned (L.nodeA s layout.node.CUR_SC) := by
      unfold LawfulStore.nodeA
      exact nodeAt_aligned (J.sq.nodes _ J.sq.cur) ho (by simp [layout.node.CUR_SC])
    unfold LawfulStore.cscW
    refine w.mem_eq al fun c => ?_
    rcases c with c | c
    · refine J.heap_offNodesA (p := t) (b := Endp.regA t layout.reg.BADGE) htH (by omega) (by
        rw [hbv]; simp [HKind.bits]) (c ▸ hr)
    · refine J.heap_offNodesA (p := p) (b := epTSA p) hH htsv.1 (by
        have := htsv.2; simp [HKind.bits]; omega) (c ▸ hr)
  have hsig : notification.receive_signal st ar s a t p blk = ok (s2, a) := by
    have h : notification.receive_signal st ar s a t p blk ⦃ q => q = (s2, a) ⦄ := by
      have hsa : stOf (L.mem s) p = obj.NTFN_ACTIVE := stOf_active hx.obj hact
      unfold notification.receive_signal
      step with obj.Ntfn.state.spec as ⟨st0, hst0⟩
      rw [epState_eq, hsa] at hst0
      subst hst0
      rw [if_neg (by rw [ntfn_consts.1, ntfn_consts.2.2]; decide),
        if_neg (by rw [ntfn_consts.2.1, ntfn_consts.2.2]; decide)]
      step with obj.Ntfn.badge.spec as ⟨b, hb⟩
      refine WP.spec_bind (obj.Tcb.set_reg.spec s t _ _) ?_
      rintro q rfl
      rw [hb, ← hv, ← hs1, hset, bind_ok]
      have don : notification.maybe_donate_sched_context st ar s2 a t p = ok (s2, a) := by
        rcases hown with hown | ⟨hnsc, hpas⟩
        · unfold notification.maybe_donate_sched_context
          obtain ⟨i, hi, ei⟩ := spec_existsA (obj.Tcb.sc.spec (st := st) s2 t)
          rw [hi, bind_ok, ei, hsc0, if_neg (J.ownWords hown).1]
        · exact maybeDonate_nullA (by rw [hsc0]; exact J.passiveWordA hpas) (hnsc2 hnsc)
      rw [don, bind_ok]
      obtain ⟨i, hi, ei⟩ := spec_existsA (obj.Tcb.sc.spec (st := st) s2 t)
      obtain ⟨c, hc', ec⟩ := spec_existsA (sched.cur_sc.spec (st := st) s2)
      rcases hown with hown | ⟨-, hpas⟩
      · have eic : i = c := by rw [ei, ec, hsc0]; exact (hcsc hown).symm
        simp [hi, hc', eic, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          obj.Sc.Insts.CoreCmpPartialEqSc, obj.Sc.Insts.CoreCmpPartialEqSc.eq]
      · have i0 : i = 0#u64 := by rw [ei, hsc0]; exact J.passiveWordA hpas
        simp [hi, hc', i0, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          obj.Sc.Insts.CoreCmpPartialEqSc, obj.Sc.Insts.CoreCmpPartialEqSc.eq, sc_sporadic_eq]
    obtain ⟨q, hq, e⟩ := spec_existsA h
    rw [hq, e]
  -- the bound-thread check
  have hb : L.mem s (Notif.nBoundA p) = t ∨ L.mem s (Notif.nBoundA p) = 0#u64 := by
    by_cases h0 : L.mem s (Notif.nBoundA p) = 0#u64
    · exact Or.inr h0
    · rcases hbt with h | h
      · rw [hx.bound, optRef, if_neg h0, ct] at h
        exact Or.inl (specPtr_inj (Option.some.inj h))
      · rw [hx.bound, optRef, if_neg h0] at h
        cases h
  have hfl : syscall.handle_recv st ar s a blk canReply = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨v', hv', e⟩ := spec_existsA (Notif.obj.Ntfn.bound_tcb.spec (st := st) s p)
    rw [hv', bind_ok, e]
    rcases hb with h | h
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact hsig
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hsig
  -- the spec
  have tp : specPtr t ≠ specPtr p := fun e => by rw [e, hk] at hkt; cases hkt
  obtain ⟨y, k, hy⟩ := J.sinv.curSc
  have sct : σ.curSc ≠ specPtr t := fun e => by rw [e, hkt] at hy; cases hy
  have scp : σ.curSc ≠ specPtr p := fun e => by rw [e, hk] at hy; cases hy
  have hy2 : σ2.kheap σ.curSc = some (.schedContext y k) := by
    show Function.update (Function.update σ.kheap _ _) _ _ σ.curSc = _
    rw [Function.update_of_ne scp, Function.update_of_ne sct]; exact hy
  have ht2 : σ2.kheap (specPtr t) = some (.tcb (setReg xt badge_register b0)) := by
    show Function.update (Function.update σ.kheap _ _) _ _ (specPtr t) = _
    rw [Function.update_of_ne tp, Function.update_self]
  have hrecv : ((), σ2) ∈ (receiveSignal (Z := Unit) (specPtr t)
      (absCapA (.Notification p badge send true)) blk σ).1 := by
    have eq : receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr p) badge.bv
        (rightsOfA send true false false)) blk σ = ({((), σ2)}, False) := by
      rw [receiveSignal_cap hk]
      simp only [hact]
      rw [nd_bind_one e1, nd_bind_one e2]
      rcases hown with hown | ⟨hnsc, hpas⟩
      · exact specRecvTail_curScA (τ := σ2) ht2 (hown xt hkc) hy2
      · have hn2 : σ2.kheap (specPtr p) = some (.notification (ntfnObjUpdate (fun _ => .idleNtfn) x)) := by
          show Function.update (Function.update σ.kheap _ _) _ _ (specPtr p) = _
          rw [Function.update_self]
        exact specRecvTail_nullA (τ := σ2) ht2 (hpas xt hkc) hn2 hnsc
    rw [show absCapA (.Notification p badge send true) =
      .notificationCap (specPtr p) badge.bv (rightsOfA send true false false) from rfl, eq]
    exact Set.mem_singleton _
  have hmem : ((), σ2) ∈ (handleRecv (Z := Unit) blk canReply σ).1 := by
    have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [← r.regs cap_register, regIdxA_capA]; rfl
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 : (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
        ({(.ok (absCapA (.Notification p badge send true)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ J.j.1.st J.j.1.cv t hthT _) hcap
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : absCapA (.Notification p badge send true) = ac := hrel.2
        exact he
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Notification p badge send true)), σ)}, False) := run_handleE_okA hc0
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ2), ?_, rfl⟩
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    have boundRead : (NonDetE.liftE (ε := Fault)
        (getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb (specPtr p))).run σ =
        ({(.ok x.ntfnBoundTcb, σ)}, False) := run_liftEA (getNtfnObjRef_eqA hk _)
    rw [if_pos (by simp [AllowRecv, rightsOfA]), run_bind_okA boundRead, if_pos (by rwa [ct] at hbt)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ2), hrecv, rfl⟩
  -- P1's walk
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot (fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne)
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_signal.sw (st := st) hA a t p blk I J.core0 J.ko
      (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      (show p ∈ H.ntfns from hH) hH
      (by rw [epState_eq, stOf_active hx.obj hact, ntfn_consts.2.2]; decide)
      (J.runVcpu.zero htZ J.nvm)
      (fun k hk' _ => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ntfn⟩)
    exact (post_of_okA (P := fun q => SW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hsig).1.post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.finRpA hA hPl rfl regs σ2
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  obtain ⟨Q, Rl, J1⟩ := J.toJStage3A.of_badgeSwA hA hPl rfl hc hmb hmax htu J.body.sw J.noSelf htZ hkt v
  rw [hb0, ← hs1] at J1
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    show Function.update σ.kheap _ _ (specPtr p) = _
    rw [Function.update_of_ne (Ne.symm tp)]; exact hk
  have rv : RunVcpuInv st Z.T s2 := fun u hu hne => by
    have keep : ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → L.mem s2 (wa u O) = L.mem s1 (wa u O) := fun O h1 h2 => by
      have hua := J.sr.core.tcbs u hu
      have := hua.fits
      refine w2.mem_eq (field_aligned hua h1 h2) fun c => ?_
      have e := congrArg (fun w : U64 => w.val) c
      have ev : (wa u O).val = u.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have := hP.n.disj p hp u hu
      simp only [ev] at e
      omega
    have e1' : L.mem s2 (runVcpuA u) = L.mem s1 (runVcpuA u) := keep _ (by simp) (by simp)
    have e2' : L.mem s2 (stA u) = L.mem s1 (stA u) := by rw [stA_eq]; exact keep _ (by simp) (by simp)
    rw [e2']
    exact J1.runVcpu u hu (e1' ▸ hne)
  have R' : NtfnStateRel N Z.T (L.mem s2) σ2 := by
    rw [hs2', hs1, ← hbn]; exact hR2
  obtain ⟨Q2, Rl2, J2⟩ := J1.of_ntfnObjA hc hmb hmax htu hp hk1 (fun q c => by rw [hact] at c; cases c)
    (x' := ntfnObjUpdate (fun _ => .idleNtfn) x) rfl rfl rfl
    (w2.mono fun b c => by subst c; exact ⟨htsv.1, by have := htsv.2; unfold NObjW at *; omega⟩)
    R' bxi rv sysl symL userOK j7
  refine ⟨s2, a, σ2, hfl, hmem, ⟨xt, hkc, by rw [ct]⟩, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 rfl, ?bo⟩
  refine J.body.stepEq (σ' := σ2) ((J.swBadgeA hkt b0).updOther (p := specPtr p)
      (by rw [updK_kheap, Function.update_of_ne (Ne.symm tp)]; exact hk) (fun _ c => by cases c) (fun _ _ c => by cases c)) rfl rfl rfl rfl rfl rfl (fun y' k' hz => ?_) (fun _ z hz => ?_)
  · rw [hy2] at hz
    cases hz
    exact ⟨y, hy, rfl, rfl, rfl⟩
  · change σ2.kheap σ.curThread = some (.tcb z) at hz
    rw [ct, ht2] at hz
    cases hz
    show xt.tcbState = .running ∨ xt.tcbState = .restart
    exact J.state hkt

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.waitActiveA` at a syscall entry.** -/
theorem JSyscallA.waitActiveA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send canReply blk : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hsc : capA st s slot = .Notification p badge send true)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {b0 : Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = rsPreσA σ σ.curThread (specPtr p) y x b0) :=
  RecvPreA.waitActiveA hA hPl J.toRecvPreA hCs hmb hmax htu hcap hslot hcov hsc hp hk hact hbt (Or.inl fun x hx => by obtain ⟨y, hy, e, -⟩ := J.curInv.tcb; rw [hx] at hy; cases hy; exact e)

end

end Fl4ProofsA64.P3
