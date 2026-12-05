/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`handle_recv`, the non-blocking arms with nothing to receive, at the record**:
`NBRecv` on an idle / receiving endpoint and `NBWait` on a notification that is not active. FL4 writes only the caller's
badge register (0); the spec is `do_nbrecv_failed_transfer`.

* `HRecvPostA`: what a `handle_recv` arm exports: FL4's outcome, a spec outcome of `handleRecv` with the arm's `Out`,
  the record there, `CUR_THREAD` kept, and `BodyOKA` (Plan B).
* `JStage3A.of_badgeA`: the record across the badge-register write of a thread.
* **`JSyscallA.nbRecvIdleA`**, **`JSyscallA.nbWaitIdleA`**.

Every spec datum is pinned by the lookup equations and the spec heap at the entry state.

[S] the caller has no bound notification, or one that is not active (`BndOKA`; endpoint arm); the reply object (if any) is unlinked.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPreA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.OuterEntryA
import Fl4ProofsA64.P3.EpRecvTopA
import Fl4ProofsA64.P3.EpRecvBndA
import Fl4ProofsA64.P3.NtfnRecvA
import Fl4ProofsA64.P3.Stage3WakeInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **What a `handle_recv` arm exports** (module docstring). -/
def HRecvPostA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A) (m : McState)
    (blocking canReply : Bool) (σ : State Unit) (Out : State Unit → Prop) : Prop :=
  ∃ (s' : S) (a' : A) (σ' : State Unit),
    syscall.handle_recv st ar s a blocking canReply = ok (s', a') ∧
      ((), σ') ∈ (handleRecv (Z := Unit) blocking canReply σ).1 ∧ Out σ' ∧
      A64RelS3 st AR ar nA n Cs s' a' σ' m ∧ L.curW s' = L.curW s ∧ BodyOKA σ' m

variable {st} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The saved registers `reg::CAP` and `reg::REPLY` are the spec's. -/
theorem regIdxA_capA : regIdxA cap_register = layout.reg.CAP := by
  unfold layout.reg.CAP layout.reg.X0; rfl

theorem regIdxA_replyA : regIdxA replyRegister = layout.reg.REPLY := by
  unfold layout.reg.REPLY layout.reg.X6; rfl

set_option maxHeartbeats 2000000 in
/-- **P1's invariants and J7 at a state reached by an `RpPost` walk** from the record's state, for any spec
successor. -/
theorem JStage3A.finRpA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) {s' : S}
    (regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s') (σ' : State Unit) :
    BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ SysL st H Z.Cs OS ia ie s' ∧
      SymL st H Z.Cs s' ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
      J7A st (J7R2A st ar nA) Z H OS s' σ' m := by
  subst hnA
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have d3 := (fun q => ⟨q.1, q.2, regs.2.2.2.2.1.1, regs.2.2.2.2.2⟩ :
      ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' →
        ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Z.V s s' ∧
          XferSlots2 st H OS Z.V s s')
    (ArmQIAt.ofXC (Vc := Z.V) ⟨regs.1, regs.2.1⟩ ⟨Ac, regs.2.2.1⟩ regs.2.2.2.1 regs.2.2.2.2.1.1.toVs)
  have Fx := S1aStepFix.ofXfer2 (n := hPl.ipa) d3 I.del.vr I.fu I.vcc W.col W.df W.r2 W.sep W.hiK
  have hk : L.ksb s' = L.ksb s := regs.2.2.2.2.1.1.1
  have hPN : PoolNamed st OS s' := d3.1.2.2.2.2.2.1 W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    have Fx' := Fx
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx'
    exact schedPage_ptA R' W.sp
  have bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    obtain ⟨q, b, x, sc, sg⟩ := regs.2.2.1
    exact ⟨q, b, x, sg, sc⟩
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s' σ' m :=
    J7A.of_stepFixedA Fx W.vr hk W.al W.vu hPN hsp (fun b hb o ho => by rw [hk]; exact W.ks b hb o ho)
      (J7R2K.of_stepFixedA (σ' := σ') (m := m) Fx W.ktK)
  exact ⟨bxi, regs.1, regs.2.1, J.sys.ent.user.ksb hk, j7⟩

/-- **The record across a write into thread `t`'s badge register** (module docstring). -/
theorem JStage3A.of_badgeSwA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hsw : SwA σ) (hns : σ.schedulerAction ≠ .switchThread σ.curThread)
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (v : U64) :
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) (L.wr s (Endp.regA t layout.reg.BADGE) v) a
      (updK σ (specPtr t) (.tcb (setReg xt badge_register v.bv))) m := by
  subst hnA
  set s' := L.wr s (Endp.regA t layout.reg.BADGE) v with hs'
  set x' := setReg xt badge_register v.bv with hx'
  set σ' := updK σ (specPtr t) (.tcb x') with hσ'
  have hP := J.iplaced
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta := J.sr.core.tcbs t ht
  -- the addresses
  have hbv : (Endp.regA t layout.reg.BADGE).val = t.val + 256 := by
    have h0 : (layout.reg.BADGE).val = 0 := by simp [layout.reg.BADGE, layout.reg.X0]
    rw [Endp.regA_val (hP.e.tcb t ht) (by rw [h0]; decide), h0]
  have hbal : Aligned (Endp.regA t layout.reg.BADGE) := by
    have e : Endp.regA t layout.reg.BADGE = wa t 256#u64 := by
      apply UScalar.eq_of_val_eq
      have := hta.fits
      rw [hbv, wa_valm, Nat.mod_eq_of_lt (by simp; omega)]; simp
    rw [e]; exact field_aligned hta (by simp) (by simp)
  have w1 : WritesIn st s s' (fun b => b = Endp.regA t layout.reg.BADGE) := writesIn_wr hbal
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 256 → L.mem s' b = L.mem s b := fun b hb h =>
    w1.mem_eq hb fun c => h (by rw [c, hbv])
  have tcbW : ∀ u ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → O.val ≠ 256 → L.mem s' (wa u O) = L.mem s (wa u O) := by
    intro u hu O h1 h2 h3
    have hua := J.sr.core.tcbs u hu
    have hfit := hua.fits
    have hv : (wa u O).val = u.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine off _ (field_aligned hua h1 h2) fun c => ?_
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT t).2 ht) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  -- the spec step
  have mem : ((), σ') ∈ (asUser (Z := Unit) (specPtr t) (setRegister badge_register v.bv) σ).1 := by
    rw [asUser_setRegister_eq _ _ hkt]; rfl
  have K : SIKA σ.idleThread (fun _ => False) (fun _ => False) false σ σ' := asUser_sikA _ _ σ _ mem
  have Qk : QKeepA σ σ' := asUser_qA _ _ σ _ mem
  have same : ∀ q, q ≠ specPtr t → σ'.kheap q = σ.kheap q := fun q e => by
    rw [hσ', updK_kheap, Function.update_of_ne e]
  have atp : σ'.kheap (specPtr t) = some (.tcb x') := by rw [hσ', updK_kheap, Function.update_self]
  have keepK : ∀ q ob, σ.kheap q = some ob → (∀ y, ob ≠ .tcb y) → σ'.kheap q = some ob := fun q ob h ne => by
    rw [same q fun e => by rw [e, hkt] at h; exact ne xt (Option.some.inj h).symm]
    exact h
  have backK : ∀ q ob, σ'.kheap q = some ob → (∀ y, ob ≠ .tcb y) → σ.kheap q = some ob := fun q ob h ne => by
    by_cases e : q = specPtr t
    · rw [e, atp] at h; exact absurd (Option.some.inj h).symm (ne _)
    · rwa [same q e] at h
  have tcbF : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y', σ'.kheap q = some (.tcb y') ∧
      y'.tcbState = y.tcbState ∧ y'.tcbSchedContext = y.tcbSchedContext := fun q y h => by
    by_cases e : q = specPtr t
    · rw [e, hkt] at h; cases h
      exact ⟨x', e ▸ atp, rfl, rfl⟩
    · exact ⟨y, by rw [same q e]; exact h, rfl, rfl⟩
  have tcbB : ∀ q y', σ'.kheap q = some (.tcb y') → ∃ y, σ.kheap q = some (.tcb y) ∧
      y'.tcbState = y.tcbState ∧ y'.tcbSchedContext = y.tcbSchedContext := fun q y' h => by
    by_cases e : q = specPtr t
    · rw [e, atp] at h; cases h
      exact ⟨xt, e ▸ hkt, rfl, rfl⟩
    · exact ⟨y', by rwa [same q e] at h, rfl, rfl⟩
  have HS : SpecSchedA σ σ' :=
    { kh := fun q => by
        by_cases e : q = specPtr t
        · exact Or.inr (Or.inl ⟨xt, x', e ▸ hkt, e ▸ atp, rfl, rfl, rfl⟩)
        · exact Or.inl (same q e)
      irqS := rfl
      irqN := rfl
      asid := rfl
      vcur := rfl
      cdt := rfl
      orig := rfl }
  have SSz : SSzA σ σ' := ssz_updK_tcb σ _ _
  -- FL4 / spec relations
  obtain ⟨ep, wE, hE⟩ := write_reg_rel hP.e s σ J.ep ht hkt badge_register v
  rw [regIdxA_badge] at ep wE
  have hbn : badgeRegA t = Endp.regA t layout.reg.BADGE := by
    apply UScalar.eq_of_val_eq
    have := hta.fits
    rw [badgeRegA_eq, hbv, wa_valm, Nat.mod_eq_of_lt (by simp; omega)]; simp
  have ntfn := (set_badge_reg_rel hP.n J.ntfn ht hkt v).1
  rw [hbn] at ntfn
  have ops := (ipcSchedOpsA (st := st) (ar := ar) (κ := κ) hP J.ipcPlace hc hmb hmax htu).2.2.1
  obtain ⟨Q, Rl, sr⟩ := ops.stable s s' σ σ' ⟨Z.Q, Z.R, J.sr⟩ wE hE (NoBlockE.tcbK hkt x' rfl rfl)
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w1.mono fun b h => by
    have hfit := hta.fits
    have hv : ∀ O : U64, O.val < 4096 → (wa t O).val = t.val + O.val := fun O hO => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine Or.inl (Or.inr ⟨t, ht, by rw [h, hbv]; omega, by rw [h, hbv]; omega, fun c => ?_, fun c => ?_⟩)
    · have := congrArg (fun w : U64 => w.val) (h.symm.trans c)
      simp only [hbv, hv 3664#u64 (by simp)] at this
      simp at this
    · have := congrArg (fun w : U64 => w.val) (h.symm.trans c)
      rw [show runVcpuA t = wa t 3672#u64 from rfl] at this
      simp only [hbv, hv 3672#u64 (by simp)] at this
      simp at this
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y k h => ⟨y, k, keepK _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x1 h => ⟨x1, backK _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have dis := hP.e.rt r hr t ht
    have key : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by unfold Aligned; rw [hv]; omega) (by omega)
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have sinv : SInvXA σ' m n :=
    K.sinvSw J.sinv J.sidle hsw hns (fun _ _ h => h) (fun _ _ h => h) id (fun _ h => h.elim) (fun _ h => h.elim)
      (fun _ h => h.elim) (fun _ h => h.elim) (J.sidle.rdyA J.sinv) (fun _ h => h.elim)
  have sidle : SIdleA σ' m n := K.sidle J.sidle (fun _ _ h => h) (J.sidle.rdyA J.sinv)
  have rv : RunVcpuInv st Z.T s' := fun u hu h => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := tcbW u hu _ (by simp) (by simp) (by simp)
    have e2 : L.mem s' (stA u) = L.mem s (stA u) := by
      rw [stA_eq]; exact tcbW u hu _ (by simp) (by simp) (by simp)
    rw [e2]
    exact J.runVcpu u hu (e1 ▸ h)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' :=
    J.blkQ.keepA (fun u hu => tcbW u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u _ y h => Or.inr (by
        obtain ⟨z, hz, e, -⟩ := tcbB _ _ h
        exact ⟨z, hz, e.symm⟩))
      (fun q y h => keepK q _ h (fun _ e => by cases e)) (fun q y h => keepK q _ h (fun _ e => by cases e))
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q y k h => keepK q _ h (fun _ e => by cases e))
    (fun u y h => by obtain ⟨z, hz, -, e⟩ := tcbF u y h; exact ⟨z, hz, e⟩)
    (fun u y h => tcbB u y h)
  -- P1's invariants after the write
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hH := I.del.heap
  have hO := I.del.os
  have hc0 := J.core0
  have B := J.sys.sysl
  have Y := J.symL
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s' := by
    have i0 : XKoQ st H Z.Cs OS ia ie Ac ∅ s s ∧ XV st H OS Z.V s s :=
      ⟨⟨⟨XJX.start B Y h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩
    have walk : obj.Tcb.set_reg st t s layout.reg.BADGE v ⦃ q => RpPost st H Z.Cs OS Z.V ia ie Ac s q ⦄ := by
      have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt := I.del.vr
      refine WP.spec_mono (XJX.regT (Vc := Z.V) hH hO hc0 i0.1.1.1 hvr1 htH
        (by simp [layout.reg.BADGE, layout.reg.X0])) fun q ⟨h3, k3, t3, a3⟩ => ?_
      exact RpW.post ⟨h3.sys, h3.sym, h3.blk, XC.keep (OSKeep.trans' i0.1.1.2 k3) (i0.1.2.trans t3),
        i0.2.trans (XV.keep a3 k3), (XferSlots.refl s).keep fun z hz => (OSKeep.trans' i0.1.1.2 k3).capA hz⟩
    have e : obj.Tcb.set_reg st t s layout.reg.BADGE v = ok s' := by
      obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s t layout.reg.BADGE v)
      rw [hq, e]
    exact post_of_okA (P := fun q => RpPost st H Z.Cs OS Z.V ia ie Ac s q) walk e
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.finRpA hA hPl rfl regs σ'
  refine ⟨Q, Rl, ?_⟩
  exact J.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk rfl (fun _ _ => rfl)
    bxi sysl symL userOK j7 sr ep ntfn reply K.ipcKeep
    (fun u hu O h1 h2 => tcbW u hu O (by omega) h2 (by omega))
    sinv sidle rv blkQ sv

/-- `of_badgeSwA` with no switch pending. -/
theorem JStage3A.of_badgeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (v : U64) :
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) (L.wr s (Endp.regA t layout.reg.BADGE) v) a
      (updK σ (specPtr t) (.tcb (setReg xt badge_register v.bv))) m :=
  J.of_badgeSwA hA hPl hnA hc hmb hmax htu (fun u e => absurd e (hsw u)) (hsw _) ht hkt v

/-- `SwA` across a badge-register write of the current thread. -/
theorem RecvPreA.swBadgeA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {xt : Tcb} (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt)) (v : Fl4SpecA64.Word) :
    SwA (updK σ (specPtr (L.curW s)) (.tcb (setReg xt badge_register v))) := by
  have mem : ((), updK σ (specPtr (L.curW s)) (.tcb (setReg xt badge_register v))) ∈
      (asUser (Z := Unit) (specPtr (L.curW s)) (setRegister badge_register v) σ).1 := by
    rw [asUser_setRegister_eq _ _ hkt]; rfl
  have K : SIKA σ.idleThread (fun _ => False) (fun _ => False) false σ
      (updK σ (specPtr (L.curW s)) (.tcb (setReg xt badge_register v))) := asUser_sikA _ _ σ _ mem
  exact K.swA J.body.sw (fun _ _ h => h) (fun c => by cases c) (fun _ h => h.elim)

/-- **`BodyOKA` after a badge-register write of the current thread at a syscall entry.** -/
theorem RecvPreA.bodyOK_badgeA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {xt : Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt)) :
    BodyOKA (updK σ σ.curThread (.tcb (setReg xt badge_register 0))) m := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  obtain ⟨y, hy, r⟩ := J.ep.tcb (L.curW s) J.sr.curT
  rw [← ct, hkt] at hy
  cases hy
  have hrun : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state (ct ▸ hkt)
  have sw : SwA (updK σ σ.curThread (.tcb (setReg xt badge_register 0))) := by
    rw [ct]; exact J.swBadgeA (ct ▸ hkt) 0
  refine J.body.stepEq sw rfl rfl rfl rfl rfl rfl (fun y' k h => ?_) (fun _ z hz => ?_)
  · have ne : σ.curSc ≠ σ.curThread := fun e => by
      rw [e, updK_kheap, Function.update_self] at h; cases h
    rw [updK_kheap, Function.update_of_ne ne] at h
    exact ⟨y', h, rfl, rfl, rfl⟩
  · rw [updK_kheap, Function.update_self] at hz
    cases hz
    exact hrun

/-- `RecvPreA.bodyOK_badgeA` at a syscall entry. -/
theorem JSyscallA.bodyOK_badgeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {xt : Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xt)) :
    BodyOKA (updK σ σ.curThread (.tcb (setReg xt badge_register 0))) m :=
  J.toRecvPreA.bodyOK_badgeA hkt

/-- The reply argument of a receive: none, or the looked-up reply cap of an unlinked reply object. -/
def RecvReplyPinA (s : S) (t : U64) (Rp : Set U64) (canReply : Bool) (rc : capability.Cap) : Prop :=
  (canReply = false ∧ rc = .Null) ∨
  (canReply = true ∧ ∃ r g, rc = .Reply r g ∧ r ∈ Rp ∧ L.mem s (Endp.rTcbA r) = 0#u64 ∧
    cspace.lookup_cap st s t (L.mem s (regWA t layout.reg.REPLY)) = ok (.Ok rc))

set_option maxHeartbeats 2000000 in
/-- **`NBRecv` on an endpoint with no waiting sender** (module docstring). -/
theorem RecvPreA.nbRecvIdleA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge : U64} {send grant grantReply canReply : Bool} {rc : capability.Cap}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m false canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = updK σ σ.curThread (.tcb (setReg y badge_register 0))) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hbnd := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  set s' := L.wr s (Endp.regA t layout.reg.BADGE) 0#u64 with hs'
  set σ' := updK σ (specPtr t) (.tcb (setReg xt badge_register 0)) with hσ'
  have hrc : ∃ rc' rv, ReplyArgA Rp (L.mem s) rc rc' rv ∧ rc' = absCapA rc := by
    rcases hrp with ⟨-, rfl⟩ | ⟨-, r0, g, rfl, hr, h0, -⟩
    · exact ⟨.nullCap, 0#u64, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨absCapA (.Reply r0 g), r0, Or.inr ⟨g, _, rfl, rfl, hr, h0⟩, rfl⟩
  obtain ⟨rc', rv, hra, hrc'⟩ := hrc
  have hx := J.ep.at_ep hp hk
  -- FL4: `receive_ipc`
  have hdisp : rcvDispA st ar s a t p false rv ⦃ q => q = (s', a) ⦄ := by
    have hwait : (do
        let s3 ← endpoint.wait_for_sender st s t p false rv
        ok (s3, a)) ⦃ q => q = (s', a) ⦄ := by
      unfold endpoint.wait_for_sender
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (obj.Tcb.set_reg.spec s t _ _) ?_
      rintro s1 rfl
      rw [WP.spec_ok]
    unfold rcvDispA
    step with obj.Ep.state.spec as ⟨st0, hst0⟩
    rw [epState_eq] at hst0
    cases x with
    | idleEP =>
      rw [hx.1] at hst0
      subst hst0
      rw [if_pos ep_state_vals.1.symm]
      exact hwait
    | recvEP q =>
      rw [hx.1] at hst0
      subst hst0
      rw [if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.2.symm]
      exact hwait
    | sendEP q => simp [CanBlockA] at hcb
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) false rc =
      ok (s', a) := by
    have hrcA : ReplyCapA Rp rc rc' rv := by
      rcases hra with h | ⟨b', r', h1, h2, h3, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨b', r', h1, h2, h3⟩
    have hpl : ∀ b, rc = .Reply rv b → L.mem s (Endp.rTcbA rv) = 0#u64 ∨ L.mem s (Endp.rTcbA rv) = t := by
      rcases hra with ⟨h, -, -⟩ | ⟨b', r', h1, h2, h3, h4⟩
      · intro b hb; rw [h] at hb; cases hb
      · intro b _; exact Or.inl h4
    have h : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) false rc ⦃ q =>
        q = (s', a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) hrcA hpl) ?_
      rintro q rfl
      exact rcv_body_dispFlA J.ntfn J.ep htZ hkt hbnd hdisp
    obtain ⟨q, hq, e⟩ := spec_existsA h
    rw [hq, e]
  -- FL4: `handle_recv`
  have hfl : syscall.handle_recv st ar s a false canReply = ok (s', a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    rcases hrp with ⟨rfl, rfl⟩ | ⟨rfl, r0, g, rfl, -, -, hl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hipc
    · simp only [↓reduceIte, tcb_reg_eqA, bind_ok, hl]
      exact hipc
  -- the spec
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have replyReg : (L.mem s (regWA t layout.reg.REPLY)).bv = xt.tcbArch.tcbContext.userRegs replyRegister := by
    rw [← r.regs replyRegister, regIdxA_replyA]; rfl
  have look : ∀ cp c, cspace.lookup_cap st s t cp = ok (.Ok c) → (∀ ac, CapRelA c ac → ac = absCapA c) →
      (lookupCap (Z := Unit) (specPtr t) (toBl cp.bv)).run σ = ({(.ok (absCapA c), σ)}, False) :=
      fun cp c h habs => by
    have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT cp) h
    obtain ⟨e, he, hrel⟩ := l
    cases e with
    | error _ => exact hrel.elim
    | ok ac =>
      obtain rfl := habs ac hrel
      exact he
  have repAbs : ∀ r0 g, ∀ ac, CapRelA (.Reply r0 g) ac → ac = absCapA (.Reply r0 g) :=
    fun r0 g ac h => (show absCapA (.Reply r0 g) = ac from h.2).symm
  have hspec : ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) false (absCapA rc) σ).1 := by
    obtain ⟨hsr, -⟩ := replyArg_specA J.iplaced.e J.ep hra
    have hsr' : SpecReplyPlainA σ (specPtr t) rc' (optRef rv) := by
      rcases hsr with h | ⟨r1, rr, xr, h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨r1, rr, xr, h1, h2, h3, Or.inl h4⟩
    rw [← hrc', show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ false hsr', bndOK_specA hkt hk J.ntfn hbnd (optRef rv), specDisp_waitA hcb]
    unfold receiveIpcBlocked doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nd_bind_one (asUser_setRegister_eq _ _ hkt)]
    exact Set.mem_singleton _
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) false canReply σ).1 := by
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 := look _ _ hcap fun ac h =>
      (show absCapA (.Endpoint p badge send true grant grantReply) = ac from h.2).symm
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ'), ?_, rfl⟩
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    have lift : ∀ {f : SMonad Unit Unit}, ((), σ') ∈ (f σ).1 →
        (.ok (), σ') ∈ ((NonDetE.liftE (ε := Fault) f).run σ).1 := fun h => by
      unfold NonDetE.liftE
      rw [ExceptT.run_lift]
      exact mem_bindA.2 ⟨((), σ'), h, rfl⟩
    rcases hrp with ⟨rfl, rfl⟩ | ⟨rfl, r0, g, rfl, -, -, hl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_bind_okA (run_returnOkA _ _)]
      exact lift hspec
    · simp only [↓reduceIte]
      have currentRead : (NonDet.gets fun s : State Unit => s.curThread) σ = ({(specPtr t, σ)}, False) := by
        change ({(σ.curThread, σ)}, False) = _
        rw [ct]
      have replyRead : getCapReg (Z := Unit) replyRegister σ =
          ({(toBl (L.mem s (regWA t layout.reg.REPLY)).bv, σ)}, False) := by
        unfold getCapReg NonDet.liftM
        rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← replyReg]
        rfl
      have hr1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.REPLY)).bv))).run σ =
          ({(.ok (absCapA (.Reply r0 g)), σ)}, False) := run_handleE_okA (look _ _ hl (repAbs r0 g))
      have hReply : (lookupReply (Z := Unit)).run σ = ({(.ok (absCapA (.Reply r0 g)), σ)}, False) := by
        unfold lookupReply
        rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA currentRead), ofBl_toBlA,
          run_bind_okA (by rw [ofBl_toBlA] at hr1; exact hr1)]
        rfl
      rw [run_bind_okA hReply]
      exact lift hspec
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  obtain ⟨Q, Rl, J2⟩ := J.toJStage3A.of_badgeSwA hA hPl rfl hc hmb hmax htu J.body.sw J.noSelf htZ hkt 0#u64
  refine ⟨s', a, σ', hfl, hmem, ⟨xt, hkc, by rw [ct]⟩, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 rfl, ?bo⟩
  have := J.bodyOK_badgeA hkc
  rwa [ct] at this

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.nbRecvIdleA` at a syscall entry.** -/
theorem JSyscallA.nbRecvIdleA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge : U64} {send grant grantReply canReply : Bool} {rc : capability.Cap}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m false canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = updK σ σ.curThread (.tcb (setReg y badge_register 0))) :=
  RecvPreA.nbRecvIdleA hA hPl J.toRecvPreA hCs hmb hmax htu hcap hrp hp hk hcb hbn

set_option maxHeartbeats 2000000 in
/-- **`NBWait` on a notification that is not active** (module docstring). -/
theorem RecvPreA.nbWaitIdleA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge : U64} {send canReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m false canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = updK σ σ.curThread (.tcb (setReg y badge_register 0))) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  set s' := L.wr s (Endp.regA t layout.reg.BADGE) 0#u64 with hs'
  set σ' := updK σ (specPtr t) (.tcb (setReg xt badge_register 0)) with hσ'
  have hx := J.ntfn.at_ntfn hp hk
  have hst : stOf (L.mem s) p = obj.NTFN_IDLE ∨ stOf (L.mem s) p = obj.NTFN_WAITING := by
    have h := hx.obj
    cases ho : x.ntfnObj with
    | idleNtfn => rw [ho] at h; exact Or.inl (h.1.trans ntfn_consts.1.symm)
    | waitingNtfn q => rw [ho] at h; exact Or.inr (h.1.trans ntfn_consts.2.1.symm)
    | activeNtfn b => exact absurd ho (hna b)
  have hsig : notification.receive_signal st ar s a t p false = ok (s', a) := by
    have h : notification.receive_signal st ar s a t p false ⦃ q => q = (s', a) ⦄ := by
      unfold notification.receive_signal
      step with obj.Ntfn.state.spec as ⟨st0, hst0⟩
      rw [epState_eq] at hst0
      have poll : (do
          let s1 ← obj.Tcb.set_reg st t s layout.reg.BADGE 0#u64
          ok (s1, a)) ⦃ q => q = (s', a) ⦄ := by
        refine WP.spec_bind (obj.Tcb.set_reg.spec s t _ _) ?_
        rintro s1 rfl
        rw [WP.spec_ok]
      rcases hst with h | h <;> rw [h] at hst0 <;> subst hst0
      · rw [if_pos rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact poll
      · rw [if_neg (by rw [ntfn_consts.1, ntfn_consts.2.1]; decide), if_pos rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact poll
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
  have hfl : syscall.handle_recv st ar s a false canReply = ok (s', a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨v, hv, e⟩ := spec_existsA (Notif.obj.Ntfn.bound_tcb.spec (st := st) s p)
    rw [hv, bind_ok, e]
    rcases hb with h | h
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact hsig
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hsig
  -- the spec
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) false canReply σ).1 := by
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
    have hrecv : ((), σ') ∈ (receiveSignal (Z := Unit) (specPtr t)
        (absCapA (.Notification p badge send true)) false σ).1 := by
      rw [show absCapA (.Notification p badge send true) =
        .notificationCap (specPtr p) badge.bv (rightsOfA send true false false) from rfl,
        receiveSignal_notActive hk hna]
      unfold receiveSignalBlocked doNbrecvFailedTransfer
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [nd_bind_one (asUser_setRegister_eq _ _ hkt)]
      exact Set.mem_singleton _
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ'), ?_, rfl⟩
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    have boundRead : (NonDetE.liftE (ε := Fault)
        (getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb (specPtr p))).run σ =
        ({(.ok x.ntfnBoundTcb, σ)}, False) := run_liftEA (getNtfnObjRef_eqA hk _)
    rw [if_pos (by simp [AllowRecv, rightsOfA]), run_bind_okA boundRead, if_pos (by rwa [ct] at hbt)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ'), hrecv, rfl⟩
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  obtain ⟨Q, Rl, J2⟩ := J.toJStage3A.of_badgeSwA hA hPl rfl hc hmb hmax htu J.body.sw J.noSelf htZ hkt 0#u64
  refine ⟨s', a, σ', hfl, hmem, ⟨xt, hkc, by rw [ct]⟩, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 rfl, ?bo⟩
  have := J.bodyOK_badgeA hkc
  rwa [ct] at this

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.nbWaitIdleA` at a syscall entry.** -/
theorem JSyscallA.nbWaitIdleA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge : U64} {send canReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Notification p badge send true)))
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m false canReply σ
      (fun σ' => ∃ y, σ.kheap σ.curThread = some (.tcb y) ∧
        σ' = updK σ σ.curThread (.tcb (setReg y badge_register 0))) :=
  RecvPreA.nbWaitIdleA hA hPl J.toRecvPreA hCs hmb hmax htu hcap hp hk hna hbt

end

end Fl4ProofsA64.P3
