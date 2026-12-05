/-
P3 (aarch64, A64-P3 sysfront): **the syscall entry's `FAULT_IP` write** (`kBodyA (.syscall _)` / `fl4SyscallFaultIP`).

* `JStage3A.of_faultIpWrA`: the record across a write into the current thread's `FAULT_IP` register (the clone of
  `JStage3A.of_badgeSwA` for register offset 528; the notification relation by `NtfnStateRel.frame`).
* `JSyscallA.faultIpA`: the syscall-entry record `JSyscallA` at the post-write state (σ-level fields kept).

No named premise beyond those of `of_badgeSwA` ([P] `ArchTotal`, `ArchPlat`, `hmb`, `hmax`, `htu`). New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPollA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {ar : machine.Arch A}

theorem badgeOf_setReg_neA (x : Tcb) (r : Register) (v : Word) (h : r ≠ badge_register) :
    badgeOf (setReg x r v) = badgeOf x := by
  simp [badgeOf, setReg, setRegUc, archTcbContextSet, archTcbContextGet, Function.update_of_ne (Ne.symm h)]

/-- The notification relation across a write of the `FAULT_IP` register (word `t + 528`) of a TCB. -/
theorem set_fip_ntfnRel {N T : Set U64} (hP : NPlaced T N) {s : S} {σ : State Unit}
    (hR : NtfnStateRel N T (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (v : U64) :
    NtfnStateRel N T (L.mem (L.wr s (wa t 528#u64) v))
      (updK σ (specPtr t) (.tcb (setReg x faultRegister v.bv))) := by
  refine hR.frame hP ?_ ?_
  · intro b hb hf
    refine rd_wr_ne (tword hP ht (by simp) (by simp)) hb ?_
    intro e
    rcases hf with ⟨n', hn, h1, h2⟩ | ⟨y, hy, h | h | h | h | h | h⟩
    · have := congrArg UScalar.val e
      rw [tfield_val (hP.tcb t ht) (by simp)] at this
      have d := hP.disj n' hn t ht
      simp at this
      omega
    · rw [h, stA_eq] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
    · rw [h, tBlockA_eq] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
    · rw [h, badgeRegA_eq] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
    · rw [h, prioA_eq'] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
    · rw [h, nextEp_eq] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
    · rw [h, prevEp_eq] at e
      exact absurd ((tt_eq_iff (hP.tcb t ht) (hP.tcb y hy) (by simp) (by simp)).1 e).2 (by decide)
  · constructor
    · intro p y' h
      have hne : p ≠ specPtr t := fun e => by rw [e, hk] at h; cases h
      rw [updK_kheap, Function.update_of_ne hne]; exact h
    · intro p y' h
      by_cases e : p = specPtr t
      · subst e; rw [hk] at h; cases h
        exact ⟨setReg x faultRegister v.bv, by rw [updK_kheap, Function.update_self], rfl,
          badgeOf_setReg_neA x faultRegister v.bv (by decide), rfl⟩
      · exact ⟨y', by rw [updK_kheap, Function.update_of_ne e]; exact h, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **The record across a write into thread `t`'s `FAULT_IP` register (the clone of `of_badgeSwA`)** (module docstring). -/
theorem JStage3A.of_faultIpWrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hsw : SwA σ) (hns : σ.schedulerAction ≠ .switchThread σ.curThread)
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (v : U64) :
    (∀ u ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → O.val ≠ 528 →
      L.mem (L.wr s (Endp.regA t layout.reg.FAULT_IP) v) (wa u O) = L.mem s (wa u O)) ∧
    ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) (L.wr s (Endp.regA t layout.reg.FAULT_IP) v) a
      (updK σ (specPtr t) (.tcb (setReg xt faultRegister v.bv))) m := by
  subst hnA
  set s' := L.wr s (Endp.regA t layout.reg.FAULT_IP) v with hs'
  set x' := setReg xt faultRegister v.bv with hx'
  set σ' := updK σ (specPtr t) (.tcb x') with hσ'
  have hP := J.iplaced
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta := J.sr.core.tcbs t ht
  -- the addresses
  have hbv : (Endp.regA t layout.reg.FAULT_IP).val = t.val + 528 := by
    have h0 : (layout.reg.FAULT_IP).val = 34 := by unfold layout.reg.FAULT_IP; rfl
    have hv := Endp.regA_val (hP.e.tcb t ht) (i := layout.reg.FAULT_IP) (by rw [h0]; decide)
    rw [h0] at hv; omega
  have hbal : Aligned (Endp.regA t layout.reg.FAULT_IP) := by
    have e : Endp.regA t layout.reg.FAULT_IP = wa t 528#u64 := by
      apply UScalar.eq_of_val_eq
      have := hta.fits
      rw [hbv, wa_valm, Nat.mod_eq_of_lt (by simp; omega)]; simp
    rw [e]; exact field_aligned hta (by simp) (by simp)
  have w1 : WritesIn st s s' (fun b => b = Endp.regA t layout.reg.FAULT_IP) := writesIn_wr hbal
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 528 → L.mem s' b = L.mem s b := fun b hb h =>
    w1.mem_eq hb fun c => h (by rw [c, hbv])
  have tcbW : ∀ u ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → O.val ≠ 528 → L.mem s' (wa u O) = L.mem s (wa u O) := by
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
  have mem : ((), σ') ∈ (asUser (Z := Unit) (specPtr t) (setRegister faultRegister v.bv) σ).1 := by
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
  obtain ⟨ep, wE, hE⟩ := write_reg_rel hP.e s σ J.ep ht hkt faultRegister v
  rw [show regIdxA faultRegister = layout.reg.FAULT_IP from regIdxA_faultIP] at ep wE
  have hfe : Endp.regA t layout.reg.FAULT_IP = wa t 528#u64 := by
    apply UScalar.eq_of_val_eq
    have := hta.fits
    rw [hbv, wa_valm, Nat.mod_eq_of_lt (by simp; omega)]; simp
  have ntfn := set_fip_ntfnRel hP.n J.ntfn ht hkt v
  rw [← hfe] at ntfn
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
    have walk : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v ⦃ q => RpPost st H Z.Cs OS Z.V ia ie Ac s q ⦄ := by
      have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt := I.del.vr
      refine WP.spec_mono (XJX.regT (Vc := Z.V) hH hO hc0 i0.1.1.1 hvr1 htH
        (by simp [layout.reg.FAULT_IP, layout.reg.X0])) fun q ⟨h3, k3, t3, a3⟩ => ?_
      exact RpW.post ⟨h3.sys, h3.sym, h3.blk, XC.keep (OSKeep.trans' i0.1.1.2 k3) (i0.1.2.trans t3),
        i0.2.trans (XV.keep a3 k3), (XferSlots.refl s).keep fun z hz => (OSKeep.trans' i0.1.1.2 k3).capA hz⟩
    have e : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s' := by
      obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s t layout.reg.FAULT_IP v)
      rw [hq, e]
    exact post_of_okA (P := fun q => RpPost st H Z.Cs OS Z.V ia ie Ac s q) walk e
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.finRpA hA hPl rfl regs σ'
  refine ⟨tcbW, Q, Rl, ?_⟩
  exact J.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk rfl (fun _ _ => rfl)
    bxi sysl symL userOK j7 sr ep ntfn reply K.ipcKeep
    (fun u hu O h1 h2 => tcbW u hu O (by omega) h2 (by omega))
    sinv sidle rv blkQ sv

theorem JSyscallA.faultIpA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {xt : Tcb} (hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xt)) (v : U64) :
    ∃ Q Rl, JSyscallA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) a
      (updK σ (specPtr (L.curW s)) (.tcb (setReg xt faultRegister v.bv))) m := by
  have R := J.toRecvPreA
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨tw, Q, Rl, J2⟩ := J.toJStage3A.of_faultIpWrA hA hPl hnA hc hmb hmax htu R.body.sw R.noSelf htZ hkt v
  refine ⟨Q, Rl, ?_⟩
  set t := L.curW s with ht
  set s2 := L.wr s (Endp.regA t layout.reg.FAULT_IP) v with hs2
  set x' := setReg xt faultRegister v.bv with hx'
  set σ2 := updK σ (specPtr t) (.tcb x') with hσ2
  have hcw : L.curW s2 = t := specPtr_inj (J2.sr.sch.curThread.symm.trans ct)
  have hσ2k : ∀ p, p ≠ specPtr t → σ2.kheap p = σ.kheap p := fun p e => by
    rw [hσ2, updK_kheap, Function.update_of_ne e]
  have atp : σ2.kheap (specPtr t) = some (.tcb x') := by rw [hσ2, updK_kheap, Function.update_self]
  have keepK : ∀ q ob, σ.kheap q = some ob → (∀ y, ob ≠ .tcb y) → σ2.kheap q = some ob := fun q ob h ne => by
    rw [hσ2k q fun e => by rw [e, hkt] at h; exact ne xt (Option.some.inj h).symm]; exact h
  have backK : ∀ q ob, σ2.kheap q = some ob → (∀ y, ob ≠ .tcb y) → σ.kheap q = some ob := fun q ob h ne => by
    by_cases e : q = specPtr t
    · rw [e, atp] at h; exact absurd (Option.some.inj h).symm (ne _)
    · rwa [hσ2k q e] at h
  have e1 : L.mem s2 (stA t) = L.mem s (stA t) := by
    rw [stA_eq]; exact tw t htZ _ (by simp) (by simp) (by simp)
  have e2 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact tw t htZ _ (by simp) (by simp) (by simp)
  have e3 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact tw t htZ _ (by simp) (by simp) (by simp)
  have hcsc : L.cscW s2 = L.cscW s := by
    apply scRenA_inj m (J2.sr.sch.scOff _ J2.sr.cscC) (J.sr.sch.scOff _ J.sr.cscC)
    exact J2.sr.currentScA.symm.trans ((show σ2.curSc = σ.curSc from rfl).trans J.sr.currentScA)
  have hcur : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y = xt := fun y h => by
    rw [ct, hkt] at h; exact (KernelObject.tcb.inj (Option.some.inj h)).symm
  have ct2 : σ2.curThread = specPtr t := ct
  have nt : ∀ y n, ∀ (h : σ2.kheap σ2.curSc = some (.schedContext y n)),
      σ.kheap σ.curSc = some (.schedContext y n) := fun y n h => backK _ _ h (fun _ e => by cases e)
  refine ⟨⟨J2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨tx, htx, hsc', hq⟩, ⟨y, k, hy⟩, hact, hnr⟩ := J.curInv
    obtain rfl := hcur tx htx
    refine ⟨⟨x', ct2 ▸ atp, hsc', hq⟩, ⟨y, k, keepK _ _ hy (fun _ e => by cases e)⟩, ?_, hnr⟩
    intro hn y' k' h
    exact hact hn y' k' (nt y' k' h)
  · exact fun hpos y k hy hact => J.offOK hpos y k (nt y k hy) hact
  · exact fun y k hy => J.offReady y k (nt y k hy)
  · refine ⟨fun u h => ?_, ?_⟩
    · have := J.act.symm.trans h; cases this
    · obtain ⟨ti, hti, hsci, hsti, hrq⟩ := J.actIdle.2
      by_cases e : σ.idleThread = specPtr t
      · rw [e, hkt] at hti
        obtain rfl := (KernelObject.tcb.inj (Option.some.inj hti)).symm
        exact ⟨x', by rw [show σ2.idleThread = specPtr t from e]; exact atp, hsci, hsti, hrq⟩
      · exact ⟨ti, by rw [show σ2.idleThread = σ.idleThread from rfl, hσ2k _ e]; exact hti, hsci, hsti, hrq⟩
  · exact J.curScNotIdle
  · exact J.validTime
  · refine ⟨fun u h => J.sact.f1 u h, ?_⟩
    obtain ⟨x0, hx0, hs0⟩ := J.sact.f2
    obtain rfl := hcur x0 hx0
    exact ⟨x', ct2 ▸ atp, hs0⟩
  · exact J.act
  · rw [hcw, e1]; exact J.running
  · rw [hcw, e2, hcsc]; exact J.curSc
  · rw [hcw, e3, e2]; exact J.cur


end

end Fl4ProofsA64.P3
