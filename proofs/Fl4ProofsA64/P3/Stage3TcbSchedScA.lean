/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **the SC step of SetSchedParams with a changed SC**, at the record after
`set_priority`.

`thread_control_sched` unbinds the target's SC (new SC null) or binds the new one after the fault handler, `set_mcp` and
`set_priority`; both start from the record at that state (`JStage3A.sspTailA`'s result), not the syscall entry.

* `BodyOKA.ofScStepA`: `BodyOKA` across a budget-keeping SC step (`BKeepA`), from the record's `ScInvA` / `ZeroConsA` at
  its end (`BodyEndA.ofCurBA` relative to a `BodyOKA` state instead of the entry record).
* `JStage3A.sspUnbindA`: `unbind_tcb` of the target's SC (a thread other than the caller): concrete and spec step, the
  target's SC link read by the spec, and the record plus `BodyOKA` at the end given the P1 facts there.
* `JStage3A.sspBindA`: `bind_tcb` of an unbound target and an unbound SC, the same.

Named premises: those of `JStage3A.scUnbindTcbA` / `scBindTcbA` ([P] `hmb`, [S] `h1`, `hCs`). New module.
-/
import Fl4ProofsA64.P3.Stage3ScBindArmA
import Fl4ProofsA64.P3.ScBindTopA
import Fl4ProofsA64.P3.TcbInvokeSchedSelectA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A null-cap install is the deletion alone: neither the invoked slot nor the source slot matters. -/
theorem fl4InstallTcbCap_nullA (t : ObjRef) (κ κ' a b : CslotPtr) (n : Nat) :
    fl4InstallTcbCap (Z := Unit) t κ n (some (.nullCap, a)) = fl4InstallTcbCap t κ' n (some (.nullCap, b)) := by
  unfold fl4InstallTcbCap
  simp [NonDetE.unlessE]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ σ4 : State Unit} {m : McState}

/-- **The SC change `decode_update_sc` returns** for an old SC word `old` and a selected SC word `v`: none when equal,
else the new SC (`none` for a detach). -/
def scUpdC (old v : U64) : Option (Option Fl4SpecA64.ObjRef) :=
  if old = v then none else some (if v = 0#u64 then none else some (specPtr v))

/-- **`BodyOKA` across a budget-keeping SC step** (module docstring). -/
theorem BodyOKA.ofScStepA (B : BodyOKA σ m) (K : BKeepA σ σ4) (hinv : ScInvA m σ4) (hzc : ZeroConsA σ4)
    (hsw : NoSwA σ4) (hb : CurBA σ4)
    (hrun : σ4.schedulerAction = .resumeCurThread → ∀ x, σ4.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart) : BodyOKA σ4 m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk h1 h2 => ?_, fun h x hx => ?_⟩, fun u e => absurd e (hsw u), fun h => ?_,
    fun y' k hk _ _ hc0 o ho => ?_⟩
  · have := B.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [K.time, K.ms]; exact this
  · rw [K.csc] at hk
    obtain ⟨y, hy, e1, e2⟩ := K.sc y' k hk
    have h1' : σ.curSc = idleScPtr ∨ scActive y = true := by
      rcases h1 with h | h
      · exact Or.inl (K.csc ▸ h)
      · exact Or.inr (by rw [← ha _ _ e2]; exact h)
    have h2' : σ.consumedTime ≠ 0 ∨ σ.schedulerAction = .resumeCurThread := by
      rcases h2 with h | h
      · exact Or.inl (K.used ▸ h)
      · exact Or.inr (K.act h)
    obtain ⟨R, O⟩ := B.budget y k hy h1' h2'
    constructor
    · intro z j hz
      rw [K.csc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, K.used, K.time]
      exact R y k hy
    · intro hpos z j hz hactive
      rw [K.csc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, K.used, K.time]
      rw [K.used] at hpos
      refine O hpos y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (K.csc ▸ h)
  · rcases hrun h x (K.ct ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [K.csc] at h ⊢; exact B.scNotIdle h
  · obtain ⟨xb, hxb, hbs⟩ := hb
    obtain ⟨y, j, hy, hyt⟩ := hinv.back _ _ _ hxb hbs
    rw [hk] at hy
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
    rw [hyt] at ho
    rw [← Option.some.inj ho]
    exact fun hm => hc0 (hzc _ _ hxb hbs hm)

/-- **`unbind_tcb` of the target's SC at the record** (module docstring). The target's SC word `old` is nonzero. -/
theorem JStage3A.sspUnbindA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : NoSwA σ) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (B : BodyOKA σ m) {t : U64} (ht : t ∈ Z.T)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) (htc : specPtr t ≠ σ.curThread)
    (hold : L.mem s (scA t) ≠ 0#u64) (hcb : CurBA σ)
    (hcr : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .restart) :
    ∃ s4 σ4, schedcontext.unbind_tcb st s (L.mem s (scA t)) = ok s4 ∧
      schedContextUnbindTcb (Z := Unit) (scNameA m (L.mem s (scA t))) σ = ({((), σ4)}, False) ∧
      (∃ y, σ.kheap (specPtr t) = some (.tcb y) ∧ y.tcbSchedContext = some (scNameA m (L.mem s (scA t)))) ∧
      σ4.curThread = σ.curThread ∧
      ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s4 →
        SysL st H Z.Cs OS ia ie s4 → SymL st H Z.Cs s4 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s4 →
        J7A st (J7R2A st ar nA) Z H OS s4 σ4 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s4 a σ4 m ∧ BodyOKA σ4 m := by
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  obtain ⟨x, hk, hxo⟩ := J.sr.sch.tcb t ht
  obtain ⟨hiS, hit, -⟩ := (BXI.blk J.sys.ent.bxi).2.2.1.2.2.bound t htH hold
  have hc : L.mem s (scA t) ∈ Z.C := by rw [← J.scs]; exact hiS
  have hxsc : x.tcbSchedContext = some (scNameA m (L.mem s (scA t))) := by
    rw [hxo, optScA, if_neg hold]; rfl
  have hni : NotIdleScA m (scNameA m (L.mem s (scA t))) :=
    J.sr.inv.tcbScNotIdle _ x _ hk hxsc (fun c hcn e => hidles c (by
      have h0n : 0 < n := lt_of_le_of_lt (Nat.zero_le _) J.sinv.mc.curCore_lt
      rw [h1] at hcn
      exact lt_of_lt_of_le hcn h0n) e.symm)
  have ht0 : L.mem s (scTcbA (L.mem s (scA t))) ≠ 0#u64 := by
    rw [hit]; exact (tcb_ne01Sc (J.sr.core.tcbs t ht)).1
  obtain ⟨s4, prog, σ4, Q, Rl, hspec, LI, NS, SV, hcur, OT, K⟩ :=
    exists_of_specA (J.scUnbindTcbA sact nsw hCs h1 hc hni ht0)
  have hm : ((), σ4) ∈ (schedContextUnbindTcb (Z := Unit) (scNameA m (L.mem s (scA t))) σ).1 := by
    rw [hspec]; exact rfl
  have BK : BKeepA σ σ4 :=
    (inferInstance : KPresBInst (schedContextUnbindTcb (Z := Unit) (scNameA m (L.mem s (scA t))))).pres _ _ hm
  obtain ⟨xc, hxc, hcs⟩ := hcb
  have hxc4 : σ4.kheap σ.curThread = some (.tcb xc) := OT _ _ (by rw [hit]; exact Ne.symm htc) hxc
  refine ⟨s4, σ4, prog, hspec, ⟨x, hk, hxsc⟩, hcur, fun Ac' bxi sysl symL userOK j7 => ?_⟩
  have J4 := K Ac' bxi sysl symL userOK j7
  refine ⟨Q, Rl, J4, BodyOKA.ofScStepA B BK J4.sr.inv J4.sinv.zc NS
    ⟨xc, by rw [BK.ct]; exact hxc4, by rw [BK.csc]; exact hcs⟩ fun _ x' hx' => ?_⟩
  obtain rfl := KernelObject.tcb.inj (Option.some.inj (hxc4.symm.trans hx'))
  exact hcr _ hxc

/-- **`bind_tcb` of an unbound target and an unbound SC at the record** (module docstring). -/
theorem JStage3A.sspBindA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : NoSwA σ) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (B : BodyOKA σ m) {t sc : U64} (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hni : NotIdleScA m (scNameA m sc))
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t) (htc : specPtr t ≠ σ.curThread)
    (ht0 : L.mem s (scA t) = 0#u64) (hs0 : L.mem s (scTcbA sc) = 0#u64) (hcb : CurBA σ)
    (hcr : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .restart)
    (hb : ∀ x y k, σ.kheap (specPtr t) = some (.tcb x) → σ.kheap (scNameA m sc) = some (.schedContext y k) →
      ipcQueuedThreadState x.tcbState = true → scReleased σ.curTime y = true) :
    ∃ s4 σ4, schedcontext.bind_tcb st ar s a sc t = ok (s4, a) ∧
      schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ4)}, False) ∧
      σ4.curThread = σ.curThread ∧
      ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s4 →
        SysL st H Z.Cs OS ia ie s4 → SymL st H Z.Cs s4 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s4 →
        J7A st (J7R2A st ar nA) Z H OS s4 σ4 m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s4 a σ4 m ∧ BodyOKA σ4 m := by
  have hti : specPtr t ≠ σ.idleThread := fun e => hidles m.curCore J.sinv.mc.curCore_lt (by
    rw [show σ.idleThread = m.idleThreadOf m.curCore from J.sinv.view] at e; exact e.symm)
  obtain ⟨xc, hxc, hcs⟩ := hcb
  obtain ⟨⟨s4, a4⟩, prog, ea, σ4, Q, Rl, hspec, LI, NS, SV, RY, OT, K⟩ :=
    exists_of_specA (J.scBindTcbA sact nsw hCs h1 hmb hc ht hni hti hidles ht0 hs0 ⟨xc, hxc, hcs⟩ hb)
  simp only at ea
  subst a4
  have hm : ((), σ4) ∈ (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t) σ).1 := by
    rw [hspec]; exact rfl
  have BK : BKeepA σ σ4 :=
    (inferInstance : KPresBInst (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t))).pres _ _ hm
  have hxc4 : σ4.kheap σ.curThread = some (.tcb xc) := OT _ _ (Ne.symm htc) hxc
  refine ⟨s4, σ4, prog, hspec, BK.ct, fun Ac' bxi sysl symL userOK j7 => ?_⟩
  have J4 := K Ac' bxi sysl symL userOK j7
  refine ⟨Q, Rl, J4, BodyOKA.ofScStepA B BK J4.sr.inv J4.sinv.zc NS
    ⟨xc, by rw [BK.ct]; exact hxc4, by rw [BK.csc]; exact hcs⟩ fun _ x' hx' => ?_⟩
  obtain rfl := KernelObject.tcb.inj (Option.some.inj (hxc4.symm.trans hx'))
  exact hcr _ hxc

/-- **What an accepted `sched_params_sc` says about the SC change** (module docstring): the null selection is for a thread
other than the caller; a selected SC `v` is a non-idle SC of the record that the target already holds, or that the target
may take (it has none, `v` has no thread), and a blocked target's wait is over (`v` released). -/
theorem JSyscallA.scParamsFactsA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {scSlot v t : U64} (htT : t ∈ Z.T) (hOS : scSlot ∈ OS)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) :
    (v = 0#u64 → t ≠ L.curW s) ∧
    (v ≠ 0#u64 → v ∈ Z.C ∧ NotIdleScA m (scNameA m v) ∧ ∃ z k, σ.kheap (scNameA m v) = some (.schedContext z k) ∧
      (L.mem s (scA t) = v ∨ (L.mem s (scA t) = 0#u64 ∧ z.scTcb = none)) ∧
      ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ipcQueuedThreadState x.tcbState = true →
        scReleased σ.curTime z = true) := by
  obtain ⟨u, hk, hks⟩ := J.sr.sch.tcb t htT
  have hold : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
  have hbl := Sched.bind_isBlockedA (st := st) (J.stEqA _ htT u hk)
  have hcapA : obj.Slot.cap st scSlot s = ok (capA st s scSlot) := capA_eq (st := st) s scSlot
  by_cases h0 : capA st s scSlot = .Null
  · rw [tcbSchedParamsSc_nullA (h0 ▸ hcapA)] at hsc
    by_cases hc : t = L.curW s
    · rw [if_pos hc] at hsc; cases ok_inj_ff hsc
    · rw [if_neg hc] at hsc
      have v0 : v = 0#u64 := (core.result.Result.Ok.inj (ok_inj_ff hsc)).symm
      exact ⟨fun _ => hc, fun h => absurd v0 h⟩
  by_cases hS : ∃ p b, capA st s scSlot = .SchedContext p b
  swap
  · have hk' : ∀ p b, capA st s scSlot ≠ .SchedContext p b := fun p b c => hS ⟨p, b, c⟩
    rw [tcbSchedParamsSc_badCapA hcapA h0 hk'] at hsc
    cases ok_inj_ff hsc
  obtain ⟨p, b, hq⟩ := hS
  have hH : H p = some (.sc b.val) := (J.capTy _ hOS).2.2.2.1 p b hq
  have hp : p ∈ Z.C := by rw [← J.scs]; exact ⟨_, hH⟩
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hci : specPtr p ≠ m.idleScOf m.curCore := T0.ciSc _ hOS p b hq
  have hname : scNameA m p = specPtr p := by unfold scNameA; exact if_neg hci
  have hni : NotIdleScA m (scNameA m p) := by
    rw [hname]
    refine ⟨J.sr.sch.scOff p hp hci, fun c hcN => ?_⟩
    have hcc : m.curCore = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (T0.curCore_lt hCs) h1)
    have hc1 : c = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hcN h1)
    rw [hc1.trans hcc.symm]
    exact hci
  obtain ⟨z, k, hz, hzr⟩ := J.sr.scr.sc p hp
  have hrel := Sched.bind_scReleasedA J.sr.toSchedSRN hp hz
  rw [tcbSchedParamsSc_contextA (show obj.Slot.cap st scSlot s = ok (.SchedContext p b) by rw [hcapA, hq]) hold] at hsc
  have rel : (do
      let blocked ← sched.is_blocked st s t
      if blocked then
        let released ← sporadic.sc_released st s p
        if released then ok (.Ok p) else error.illegal obj.Sc
      else ok (.Ok p)) = ok (core.result.Result.Ok v) →
      v = p ∧ (ipcQueuedThreadState u.tcbState = true → scReleased σ.curTime z = true) := by
    intro h
    rw [hbl, bind_ok] at h
    cases hb : ipcQueuedThreadState u.tcbState
    · rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      exact ⟨(core.result.Result.Ok.inj (ok_inj_ff h)).symm, fun c => absurd c Bool.false_ne_true⟩
    · rw [hb] at h
      simp only [ite_true] at h
      rw [hrel, bind_ok] at h
      cases hrl : scReleased σ.curTime z
      · rw [hrl] at h
        simp only [Bool.false_eq_true, ite_false, error.illegal] at h
        cases ok_inj_ff h
      · rw [hrl] at h
        simp only [ite_true] at h
        exact ⟨(core.result.Result.Ok.inj (ok_inj_ff h)).symm, fun _ => rfl⟩
  have hvp : v = p ∧ (ipcQueuedThreadState u.tcbState = true → scReleased σ.curTime z = true) ∧
      (L.mem s (scA t) = p ∨ (L.mem s (scA t) = 0#u64 ∧ z.scTcb = none)) := by
    by_cases h1' : L.mem s (scA t) = p
    · rw [if_pos h1'] at hsc
      exact ⟨(rel hsc).1, (rel hsc).2, Or.inl h1'⟩
    rw [if_neg h1'] at hsc
    by_cases h2 : L.mem s (scA t) = 0#u64
    · rw [if_pos h2, show obj.Sc.tcb st p s = ok (L.mem s (scTcbA p)) from eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s p),
        bind_ok] at hsc
      split at hsc
      · rename_i hb0
        exact ⟨(rel hsc).1, (rel hsc).2, Or.inr ⟨h2, by rw [hzr.tcb, ← scTcbA_eqSc, hb0, optRefS_zero]⟩⟩
      · simp only [error.illegal] at hsc
        cases ok_inj_ff hsc
    · rw [if_neg h2] at hsc
      simp only [error.illegal] at hsc
      cases ok_inj_ff hsc
  obtain ⟨vp, hB, hch⟩ := hvp
  subst vp
  refine ⟨fun h => absurd h (J.scNZ v hp), fun _ => ⟨hp, hni, z, k, hz, hch, fun x hx hq' => ?_⟩⟩
  rw [hk] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx).symm
  exact hB hq'

end

end

end Fl4ProofsA64.P3
