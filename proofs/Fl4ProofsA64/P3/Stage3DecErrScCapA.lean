/-
P3 (aarch64, A64-P3 Lift 1b, batch a, Rest part B): **`DecErrSpecPA` for SchedContext caps**.

`schedcontext.decode` first stalls the SC's bound thread (a no-op, `JSyscallA.stallSitesA`), then errs only by
`truncated`, `invalid_cap 1` and `illegal`; the spec's `decodeSchedContextInvocation` returns the same error from the
related words (SC `tcb` / `ntfn`, TCB `sc` / state / priority / MCP / yield target, notification `sc`, `released`).

Premises: the syscall record `J`; [S] `hCs`, `numNodes = 1` (as `DecErrKeepA.of_arch`). No new named premise. New
module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.Stage3DecErrMiscA
import Fl4ProofsA64.P3.Stage3StallA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.ScBindTopA
import Fl4ProofsA64.P3.ScUnbTopA
import Fl4ProofsA64.P3.ScYieldTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The SchedContext caps. -/
def ScObjCapA : capability.Cap → Prop
  | .SchedContext .. => True
  | _ => False

theorem labNA_scObjA :
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .schedContextBind) → n = 37)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .schedContextUnbind) → n = 38)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .schedContextUnbindObject) → n = 39)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .schedContextConsumed) → n = 40)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .schedContextYieldTo) → n = 41)) := by
  set_option maxRecDepth 8000 in decide

theorem labNA_scObjAtA :
    labNA 37 = .spec (.genInvocationLabel .schedContextBind) ∧
    labNA 38 = .spec (.genInvocationLabel .schedContextUnbind) ∧
    labNA 39 = .spec (.genInvocationLabel .schedContextUnbindObject) ∧
    labNA 40 = .spec (.genInvocationLabel .schedContextConsumed) ∧
    labNA 41 = .spec (.genInvocationLabel .schedContextYieldTo) := by
  decide

section spec
variable {σ : Fl4SpecA64.State Unit} {α : Type}

private theorem run_whenE_throwA {P : Prop} [Decidable P] (h : P) (e : SyscallError)
    (f : Unit → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) SyscallError α) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.whenE
  rw [if_pos h]
  exact run_bind_errorD (s' := σ) (e := e) rfl f

private theorem whenE_skipA {P : Prop} [Decidable P] (h : ¬ P) (e : SyscallError)
    (f : Unit → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) SyscallError α) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f) = f () := by
  simp [NonDetE.whenE, h, NonDetE.returnOk]

private theorem scReleased_getA {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : scActive x = true → x.scRefills ≠ []) :
    getScReleased (Z := Unit) p σ = ({(scReleased σ.curTime x, σ)}, False) := by
  have hr : scActive x = true → readScRefillReady (Z := Unit) p σ = some (refillReady σ.curTime (refillHd x)) := by
    intro ha
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Lookup.asks (fun s : State Unit => s.curTime) σ)
      (fun ct => Lookup.oreturn (refillReady ct h) σ)) = _
    rw [readRefillHead_eqA hk (hne ha)]; rfl
  have ha : readScActive (Z := Unit) p σ = some (scActive x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Lookup.oreturn (scActive sc) σ) = _
    rw [readSchedContext_eqA hk]; rfl
  have e : readScReleased (Z := Unit) p σ = some (scReleased σ.curTime x) := by
    show Option.bind (readScActive p σ) (fun a => (if a then readScRefillReady p else Lookup.oreturn false) σ) = _
    rw [ha]
    cases h : scActive x
    · simp [scReleased, h, Lookup.oreturn]
    · simp [scReleased, h, hr h]
  simp [getScReleased, NonDet.getsThe, e, NonDet.assertOpt]; rfl

end spec

section conc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem sc_extra_capA (s : S) (e : Aeneas.Std.Array obj.Slot 3#usize) :
    schedcontext.extra_cap st s e 0#usize =
      ok (if exAtA e 0 = 0#u64 then none else some (capA st s (exAtA e 0))) := by
  unfold schedcontext.extra_cap
  rw [if_neg (by decide), exAtA_idx0, bind_ok]
  by_cases h : exAtA e 0 = 0#u64
  · simp [obj.Slot.is_null, h]
  · simp [obj.Slot.is_null, h, capA_eq]

private theorem sc_is_blockedA {s : S} {t : U64} {ts : ThreadState}
    (hst : (L.mem s (stA t)).val = tsCodeA ts) :
    sched.is_blocked st s t = ok (ipcQueuedThreadState ts) := by
  unfold sched.is_blocked
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok]
  have e : ∀ k : U64, L.mem s (stA t) = k ↔ tsCodeA ts = k.val :=
    fun k => ⟨fun h => h ▸ hst.symm, fun h => UScalar.eq_of_val_eq (hst.trans h)⟩
  have e5 : sched.TS_BLOCKED_ON_REPLY = 5#u64 := by unfold sched.TS_BLOCKED_ON_REPLY; rfl
  obtain ⟨-, -, h3, h4, h6⟩ := ts_vals
  simp only [e, h3, h4, h6, e5]
  cases ts <;> simp [tsCodeA, ipcQueuedThreadState]

private theorem sc_releasedA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    sporadic.sc_released st s sc = ok (scReleased σ.curTime x) := by
  obtain ⟨y, k, hy, hx⟩ := H.scr.sc sc hc
  rw [hk] at hy; cases hy
  have ha : sporadic.sc_active st s sc = ok (scActive x) := by
    unfold sporadic.sc_active
    rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s sc), bind_ok]
    congr 1
    apply decide_eq_decide.2
    rw [gt_iff_valSc, hx.max]
    rfl
  unfold sporadic.sc_released
  rw [ha, bind_ok]
  by_cases h : scActive x = true
  · rw [if_pos h, scReleased, h, Bool.true_and]
    have hReady := getScRefillReady_eqA hk (H.inv.ne hk h)
    exact eq_of_spec_fd (WP.spec_mono (ready_refinesA H.scr H.sch.time hc hk h) fun b hb =>
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hReady.symm.trans hb)))).1.symm)
  · have h0 : scActive x = false := (Bool.not_eq_true _) ▸ h
    rw [if_neg h, scReleased, h0, Bool.false_and]

end conc

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 8000000 in
/-- **`DecErrSpecPA` for SchedContext caps** (module docstring). -/
theorem DecErrSpecPA.schedContext
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr ScObjCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd _ hP hlab hsl hcr hok hab _ _ _ _ _ _
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have hstall := (J.stallSitesA hCs h1 Q.hOS).2
  have hOS := Q.hOS
  have errOf : ∀ {y : error.Exc} {s1 : S} {a1 : A},
      (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y s1 a1 h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  have noOk : ∀ {s1 : S} {a1 : A},
      (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) ≠
        ok (.Err x, s', a') := by
    intro s1 a1 h
    cases (Prod.mk.inj (okinj h)).1
  generalize hcp : capA st s r1.slot = cp at hd hP hcr
  obtain ⟨sc, b, rfl⟩ : ∃ sc b, cp = .SchedContext sc b := by
    cases cp <;> first | exact ⟨_, _, rfl⟩ | exact hP.elim
  obtain ⟨i, hi, hs⟩ := hstall sc b hcp
  have hi' : obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Sc.tcb.spec s sc)
  obtain rfl : i = L.mem s (scTcbA sc) := okinj (hi.symm.trans hi')
  -- the SC and its spec object
  have hH : H sc = some (.sc b.val) := (J.capTy _ hOS).2.2.2.1 sc b hcp
  have hC : sc ∈ Z.C := by
    rw [← J.scs]; exact ⟨_, hH⟩
  have T := J.toJStage3A.toTA J.sact J.noSwitch
  have hnm : scNameA m sc = specPtr sc := if_neg (T.ciSc _ hOS sc b hcp)
  obtain ⟨y, k, hk, hy⟩ := J.sr.scr.sc sc hC
  rw [hnm] at hk
  have hct : L.curW s ∈ Z.T := J.sr.curT
  have hcur : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have gcur : NonDet.gets (fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(specPtr (L.curW s), σ)}, False) := by
    rw [← hcur]; rfl
  have hscT : obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) := hi'
  have hyT : y.scTcb = optRefS (L.mem s (scTcbA sc)) := by rw [hy.tcb, scTcbA_eqSc]
  have hscN : obj.Sc.ntfn st sc s = ok (L.mem s (scWA sc 40#u64)) := by
    refine eq_of_spec_fd (show obj.Sc.ntfn st sc s ⦃ v => v = L.mem s (scWA sc 40#u64) ⦄ from ?_)
    unfold obj.Sc.ntfn scWA layout.sc.NTFN
    step*
    simp_all
  have hc2 : c = absCapA (.SchedContext sc b) := hcr.2.symm
  have wrap : ∀ (e' : SyscallError), VsErrRelA x e' →
      (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro e' hrel hm
    rw [hc2]
    exact decErr_ofA hrel (decodeSc_errorA hm)
  have ill : ∀ {s1 : S} {a1 : A},
      (error.illegal Unit >>= fun r => ok (r, s1, a1)) = ok (.Err x, s', a') →
      (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error .illegalOperation, σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro s1 a1 h hm
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    unfold error.illegal at hr
    cases okinj hr
    exact wrap .illegalOperation (Or.inl (by rw [errOf h]; trivial)) hm
  have inv1 : ∀ {s1 : S} {a1 : A},
      (error.invalid_cap Unit 1#u64 >>= fun r => ok (r, s1, a1)) = ok (.Err x, s', a') →
      (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error (.invalidCapability 1), σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro s1 a1 h hm
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    unfold error.invalid_cap at hr
    cases okinj hr
    exact wrap (.invalidCapability 1) (Or.inr ⟨1#u64, errOf h, by simp⟩) hm
  have trunc : ∀ {s1 : S} {a1 : A},
      (error.truncated Unit >>= fun r => ok (r, s1, a1)) = ok (.Err x, s', a') →
      (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error .truncatedMessage, σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro s1 a1 h hm
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    unfold error.truncated at hr
    cases okinj hr
    exact wrap .truncatedMessage (Or.inl (by rw [errOf h]; trivial)) hm
  have gate : ∀ (g : Fl4SpecA64.GenInvocationLabels), g ≠ .invalidInvocation → ∀ (k : Nat), k < 74 →
      labNA k = .spec (.genInvocationLabel g) →
      (∀ n, n < 74 → labNA n = .spec (.genInvocationLabel g) → n = k) → ∀ (w : U64), w.val = k →
      (genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = g ↔ info.label = w) := by
    intro g hg k hk h1' h2 w hw
    rw [hlab, genIff_labelA g hg k hk h1' h2, u64_eq_iffA, hw]
  have gB := gate .schedContextBind (by decide) 37 (by decide) labNA_scObjAtA.1 labNA_scObjA.1
    _ Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedContextBind.val_eq
  have gU := gate .schedContextUnbind (by decide) 38 (by decide) labNA_scObjAtA.2.1 labNA_scObjA.2.1
    _ Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedContextUnbind.val_eq
  have gO := gate .schedContextUnbindObject (by decide) 39 (by decide) labNA_scObjAtA.2.2.1 labNA_scObjA.2.2.1
    _ Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedContextUnbindObject.val_eq
  have gC := gate .schedContextConsumed (by decide) 40 (by decide) labNA_scObjAtA.2.2.2.1 labNA_scObjA.2.2.2.1
    _ Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedContextConsumed.val_eq
  have gY := gate .schedContextYieldTo (by decide) 41 (by decide) labNA_scObjAtA.2.2.2.2 labNA_scObjA.2.2.2.2
    _ Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedContextYieldTo.val_eq
  -- the first extra cap, on both sides
  have hex : (excaps = [] ∧ exAtA e 0 = 0#u64) ∨ ∃ cap slot rest, excaps = (cap, slot) :: rest ∧
      exAtA e 0 ≠ 0#u64 ∧ IsSlotA Z.th (exAtA e 0) ∧ CapRelA (capA st s (exAtA e 0)) cap := by
    obtain ⟨-, hsrc, hz⟩ := hok
    cases excaps with
    | nil => exact Or.inl ⟨rfl, hz 0 (by simp) (by omega)⟩
    | cons p rest =>
      obtain ⟨hne, hS, -, hcy, -⟩ := srcOK_factsA J.j.1.place (hsrc 0 (by simp))
      rw [capAtA_eq (st := st)] at hcy
      exact Or.inr ⟨p.1, p.2, rest, rfl, hne, hS, hcy⟩
  unfold syscall.decode_invocation at hd
  simp only [cur_thread_ok, bind_ok, Bool.false_eq_true, ↓reduceIte] at hd
  unfold schedcontext.decode at hd
  rw [hscT, bind_ok, hs, bind_ok] at hd
  simp only [uncurry_apply_pair, cur_thread_ok, bind_ok, sc_extra_capA] at hd
  by_cases lC : info.label = fl4_abi.label.SchedContextConsumed
  · rw [if_pos lC] at hd
    obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s4, -, hd⟩ := bind_eq_ok hd
    exact absurd hd noOk
  rw [if_neg lC] at hd
  have other : ∀ (k0 : capability.Cap) (cap : Fl4SpecA64.Cap), CapRelA k0 cap →
      (∀ p, k0 ≠ .Thread p) → (∀ p bd sn rc, k0 ≠ .Notification p bd sn rc) →
      (∀ p, cap ≠ .threadCap p) ∧ (∀ p bd rs, cap ≠ .notificationCap p bd rs) := by
    intro k0 cap h hT hN
    rcases h.2.eq_or_pt with h' | ⟨_, _, _, h'⟩
    · rw [h']
      cases k0
      case Thread p => exact absurd rfl (hT p)
      case Notification p bd sn rc => exact absurd rfl (hN p bd sn rc)
      all_goals exact ⟨fun _ h => by simp [absCapA] at h, fun _ _ _ h => by simp [absCapA] at h⟩
    · rw [h']
      exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  by_cases lB : info.label = fl4_abi.label.SchedContextBind
  · rw [if_pos lB] at hd
    have hg := gB.2 lB
    have spec : ∀ e', (decodeSchedContextBind (Z := Unit) (specPtr sc) (excaps.map Prod.fst)).run σ =
          ({(.error e', σ)}, False) →
        (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
          (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) := by
      intro e' h
      unfold decodeSchedContextInvocation
      rw [hg]; exact h
    rcases hex with ⟨hnil, h0⟩ | ⟨cap, slot, rest, hcons, hne, hS, hcy⟩
    · rw [if_pos h0] at hd
      refine trunc hd (spec _ ?_)
      rw [hnil]
      unfold decodeSchedContextBind
      exact run_whenE_throwA rfl _ _
    rw [if_neg hne] at hd
    have cv := J.toJStage3A.capValidA hS
    have hxOS := (J.toJStage3A.slotW_of hS).1
    have kind := J.capTy _ hxOS
    have enter : (decodeSchedContextBind (Z := Unit) (specPtr sc) (excaps.map Prod.fst)).run σ =
        (decodeSchedContextBind (Z := Unit) (specPtr sc) (cap :: rest.map Prod.fst)).run σ := by rw [hcons]; rfl
    generalize hk0 : capA st s (exAtA e 0) = k0 at hd hcy cv kind
    have gsc0 := Sched.getSchedContext_eqA hk
    by_cases hT : ∃ t, k0 = .Thread t
    · obtain ⟨t, rfl⟩ := hT
      have hcap : cap = .threadCap (specPtr t) := by
        rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
        · exact h
        · have := hcy.2; rw [h] at this; simp [CapEqA, absCapA] at this
      have ht : t ∈ Z.T := (J.sr.thT t).1 cv
      obtain ⟨xt, hxt, hxsc⟩ := J.sr.sch.tcb t ht
      have hst := Sched.SchedRelA.stEq J.j.1.sch t ht xt hxt
      have htsc : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
      have gsc : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) σ = ({(xt.tcbSchedContext, σ)}, False) :=
        threadGet_eqSc _ hxt
      have gst : getThreadState (Z := Unit) (specPtr t) σ = ({(xt.tcbState, σ)}, False) := threadGet_eqSc _ hxt
      dsimp only at hd
      rw [hscT, bind_ok] at hd
      by_cases c1 : L.mem s (scTcbA sc) = 0#u64
      swap
      · rw [if_pos (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextBind
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [run_bind_okA (run_liftEA gsc0), hcap]
        dsimp only
        exact run_whenE_throwA (by rw [hyT, optRefS_ne c1]; simp) _ _
      rw [if_neg (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1]), htsc, bind_ok] at hd
      have e1 : ¬ y.scTcb ≠ none := by rw [hyT, c1, optRefS_zero]; simp
      by_cases c2 : L.mem s (scA t) = 0#u64
      swap
      · rw [if_pos (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextBind
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [run_bind_okA (run_liftEA gsc0), hcap]
        dsimp only
        rw [whenE_skipA e1, run_bind_okA (run_liftEA gsc)]
        exact run_whenE_throwA (by rw [hxsc]; simp [optScA, c2]) _ _
      rw [if_neg (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2]), sc_is_blockedA hst, bind_ok] at hd
      have e2 : ¬ xt.tcbSchedContext ≠ none := by rw [hxsc]; simp [optScA, c2]
      have hk' : σ.kheap (scNameA m sc) = some (.schedContext y k) := by rw [hnm]; exact hk
      rw [sc_releasedA J.sr.toSchedSRN hC hk'] at hd
      have grl := scReleased_getA hk (J.sr.inv.ne hk)
      by_cases c3 : ipcQueuedThreadState xt.tcbState = true
      · rw [if_pos c3, bind_ok] at hd
        by_cases c4 : scReleased σ.curTime y = true
        · rw [if_pos c4] at hd
          obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
          obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
          obtain ⟨⟨s4, a3⟩, -, hd⟩ := bind_eq_ok hd
          exact absurd hd noOk
        rw [if_neg c4] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextBind
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [run_bind_okA (run_liftEA gsc0), hcap]
        dsimp only
        rw [whenE_skipA e1, run_bind_okA (run_liftEA gsc), whenE_skipA e2, run_bind_okA (run_liftEA gst),
          run_bind_okA (run_liftEA grl)]
        exact run_whenE_throwA ⟨c3, c4⟩ _ _
      · rw [if_neg c3] at hd
        obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
        obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
        obtain ⟨⟨s4, a3⟩, -, hd⟩ := bind_eq_ok hd
        exact absurd hd noOk
    by_cases hN : ∃ p bd sn rc, k0 = .Notification p bd sn rc
    · obtain ⟨p, bd, sn, rc, rfl⟩ := hN
      obtain ⟨rs, hcap⟩ : ∃ rs, cap = .notificationCap (specPtr p) bd.bv rs := by
        rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
        · exact ⟨_, h⟩
        · have := hcy.2; rw [h] at this; simp [CapEqA, absCapA] at this
      have hpN : p ∈ N := J.ipcHeapCov.ntfn p (kind.2.1 p bd sn rc rfl)
      obtain ⟨z, hz, hzs⟩ := notifScWord hpN J.ntfn J.sr.inv (T.curCore_lt hCs)
      have hnsc : obj.Ntfn.sc st p s = ok (L.mem s (nScSc p)) := eq_of_spec_fd (obj.Ntfn.sc.spec (L := L) s p)
      dsimp only at hd
      rw [hscN, bind_ok] at hd
      by_cases c1 : L.mem s (scWA sc 40#u64) = 0#u64
      swap
      · rw [if_pos (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextBind
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [run_bind_okA (run_liftEA gsc0), hcap]
        dsimp only
        exact run_whenE_throwA (by rw [hy.ntfn, optRefS_ne c1]; simp) _ _
      rw [if_neg (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1]), hnsc, bind_ok] at hd
      have e1 : ¬ y.scNtfn ≠ none := by rw [hy.ntfn, c1, optRefS_zero]; simp
      by_cases c2 : L.mem s (nScSc p) = 0#u64
      swap
      · rw [if_pos (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextBind
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [run_bind_okA (run_liftEA gsc0), hcap]
        dsimp only
        rw [whenE_skipA e1, run_bind_okA (run_liftEA (getNtfnSc_eqSc hz))]
        exact run_whenE_throwA (by rw [hzs]; simp [optScA, c2]) _ _
      rw [if_neg (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2])] at hd
      obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
      obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
    have o := other k0 cap hcy (fun p h => hT ⟨p, h⟩) (fun p bd sn rc h => hN ⟨p, bd, sn, rc, h⟩)
    have bad : (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error (.invalidCapability 1), σ)}, False) := by
      refine spec _ ?_
      rw [enter]
      unfold decodeSchedContextBind
      rw [whenE_skipA (by simp)]
      simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
      rw [run_bind_okA (run_liftEA gsc0)]
      cases cap
      case threadCap p => exact absurd rfl (o.1 p)
      case notificationCap p bd rs => exact absurd rfl (o.2 p bd rs)
      all_goals exact run_bind_errorD (s' := σ) (e := Fl4SpecA64.SyscallError.invalidCapability 1) rfl _
    cases k0
    case Thread p => exact absurd ⟨p, rfl⟩ hT
    case Notification p bd sn rc => exact absurd ⟨p, bd, sn, rc, rfl⟩ hN
    all_goals exact inv1 hd bad
  rw [if_neg lB] at hd
  by_cases lO : info.label = fl4_abi.label.SchedContextUnbindObject
  · rw [if_pos lO] at hd
    have hg := gO.2 lO
    have spec : ∀ e', (decodeSchedContextUnbindObject (Z := Unit) (specPtr sc) (excaps.map Prod.fst)).run σ =
          ({(.error e', σ)}, False) →
        (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
          (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) := by
      intro e' h
      unfold decodeSchedContextInvocation
      rw [hg]; exact h
    rcases hex with ⟨hnil, h0⟩ | ⟨cap, slot, rest, hcons, hne, hS, hcy⟩
    · rw [if_pos h0] at hd
      refine trunc hd (spec _ ?_)
      rw [hnil]
      unfold decodeSchedContextUnbindObject
      exact run_whenE_throwA rfl _ _
    rw [if_neg hne] at hd
    have enter : (decodeSchedContextUnbindObject (Z := Unit) (specPtr sc) (excaps.map Prod.fst)).run σ =
        (decodeSchedContextUnbindObject (Z := Unit) (specPtr sc) (cap :: rest.map Prod.fst)).run σ := by rw [hcons]; rfl
    generalize hk0 : capA st s (exAtA e 0) = k0 at hd hcy
    by_cases hT : ∃ t, k0 = .Thread t
    · obtain ⟨t, rfl⟩ := hT
      have hcap : cap = .threadCap (specPtr t) := by
        rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
        · exact h
        · have := hcy.2; rw [h] at this; simp [CapEqA, absCapA] at this
      have gt := getScTcb_eqSc hk
      dsimp only at hd
      rw [hscT, bind_ok] at hd
      by_cases c1 : L.mem s (scTcbA sc) = t
      swap
      · rw [if_pos (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextUnbindObject
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [hcap]
        dsimp only
        rw [run_bind_okA (run_liftEA gt)]
        exact run_whenE_throwA (by
          rw [hyT]
          intro h
          by_cases z : L.mem s (scTcbA sc) = 0#u64
          · rw [z, optRefS_zero] at h; cases h
          · rw [optRefS_ne z] at h; exact c1 (specPtr_inj (Option.some.inj h))) _ _
      rw [if_neg (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
      by_cases c2 : t = L.curW s
      swap
      · rw [if_neg c2] at hd
        obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
        obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
        exact absurd hd noOk
      rw [if_pos c2] at hd
      have tne : t ≠ 0#u64 := by
        intro h
        exact (J.sr.core.tcbs _ hct).ne0 (by rw [← c2, h]; rfl)
      refine ill hd ?_
      refine spec _ ?_
      rw [enter]
      unfold decodeSchedContextUnbindObject
      rw [whenE_skipA (by simp)]
      simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
      rw [hcap]
      dsimp only
      rw [run_bind_okA (run_liftEA gt), whenE_skipA (by rw [hyT, c1, optRefS_ne tne]; simp),
        run_bind_okA (run_liftEA gcur)]
      exact run_whenE_throwA (by rw [c2]) _ _
    by_cases hN : ∃ p bd sn rc, k0 = .Notification p bd sn rc
    · obtain ⟨p, bd, sn, rc, rfl⟩ := hN
      obtain ⟨rs, hcap⟩ : ∃ rs, cap = .notificationCap (specPtr p) bd.bv rs := by
        rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
        · exact ⟨_, h⟩
        · have := hcy.2; rw [h] at this; simp [CapEqA, absCapA] at this
      dsimp only at hd
      rw [hscN, bind_ok] at hd
      by_cases c1 : L.mem s (scWA sc 40#u64) = p
      swap
      · rw [if_pos (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
        refine ill hd ?_
        refine spec _ ?_
        rw [enter]
        unfold decodeSchedContextUnbindObject
        rw [whenE_skipA (by simp)]
        simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
        rw [hcap]
        dsimp only
        rw [run_bind_okA (run_liftEA (getScNtfn_eqA hk))]
        exact run_whenE_throwA (by
          rw [hy.ntfn]
          intro h
          by_cases z : L.mem s (scWA sc 40#u64) = 0#u64
          · rw [z, optRefS_zero] at h; cases h
          · rw [optRefS_ne z] at h; exact c1 (specPtr_inj (Option.some.inj h))) _ _
      rw [if_neg (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
      obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
      obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
    have o := other k0 cap hcy (fun p h => hT ⟨p, h⟩) (fun p bd sn rc h => hN ⟨p, bd, sn, rc, h⟩)
    have bad : (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
        (excaps.map Prod.fst)).run σ = ({(.error (.invalidCapability 1), σ)}, False) := by
      refine spec _ ?_
      rw [enter]
      unfold decodeSchedContextUnbindObject
      rw [whenE_skipA (by simp)]
      simp only [NonDetE.returnOk, ndE_pure_bindA, List.head?_cons, Sched.the_someA]
      cases cap
      case threadCap p => exact absurd rfl (o.1 p)
      case notificationCap p bd rs => exact absurd rfl (o.2 p bd rs)
      all_goals exact run_bind_errorD (s' := σ) (e := Fl4SpecA64.SyscallError.invalidCapability 1) rfl _
    cases k0
    case Thread p => exact absurd ⟨p, rfl⟩ hT
    case Notification p bd sn rc => exact absurd ⟨p, bd, sn, rc, rfl⟩ hN
    all_goals exact inv1 hd bad
  rw [if_neg lO] at hd
  by_cases lU : info.label = fl4_abi.label.SchedContextUnbind
  · rw [if_pos lU, hscT, bind_ok] at hd
    by_cases c1 : L.mem s (scTcbA sc) = L.curW s
    swap
    · rw [if_neg c1] at hd
      obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
      obtain ⟨⟨s3, a2⟩, -, hd⟩ := bind_eq_ok hd
      obtain ⟨s4, -, hd⟩ := bind_eq_ok hd
      obtain ⟨s5, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
    rw [if_pos c1] at hd
    refine ill hd ?_
    unfold decodeSchedContextInvocation
    rw [gU.2 lU]
    dsimp only
    rw [run_bind_okA (run_liftEA (Sched.getSchedContext_eqA hk)), run_bind_okA (run_liftEA gcur)]
    refine run_whenE_throwA ?_ _ _
    rw [hyT, c1, optRefS_ne]
    intro h
    exact (J.sr.core.tcbs _ hct).ne0 (by rw [h]; rfl)
  rw [if_neg lU] at hd
  by_cases lY : info.label = fl4_abi.label.SchedContextYieldTo
  · have spec : ∀ e', (decodeSchedContextYieldTo (Z := Unit) (specPtr sc)).run σ = ({(.error e', σ)}, False) →
        (decodeSchedContextInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) (specPtr sc)
          (excaps.map Prod.fst)).run σ = ({(.error e', σ)}, False) := by
      intro e' h
      unfold decodeSchedContextInvocation
      rw [gY.2 lY]; exact h
    have gt := getScTcb_eqSc hk
    rw [if_pos lY, hscT, bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec (L.mem s (scTcbA sc))), bind_ok] at hd
    by_cases c1 : L.mem s (scTcbA sc) = 0#u64
    · rw [if_pos (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
      refine ill hd (spec _ ?_)
      unfold decodeSchedContextYieldTo
      rw [run_bind_okA (run_liftEA gt)]
      exact run_whenE_throwA (by rw [hyT, c1, optRefS_zero]) _ _
    rw [if_neg (by first | simpa using c1 | simpa [UScalar.eq_equiv] using c1 | simp [c1])] at hd
    have htb : y.scTcb = some (specPtr (L.mem s (scTcbA sc))) := by rw [hyT, optRefS_ne c1]
    have skip1 : (decodeSchedContextYieldTo (Z := Unit) (specPtr sc)).run σ =
        (NonDetE.whenE (some (specPtr (L.mem s (scTcbA sc))) = some (specPtr (L.curW s)))
            (NonDetE.throwError .illegalOperation) >>= fun _ =>
          NonDetE.liftE (threadGet (Z := Unit) Tcb.tcbPriority (specPtr (L.mem s (scTcbA sc)))) >>= fun prios =>
          NonDetE.liftE (threadGet (Z := Unit) Tcb.tcbMcpriority (specPtr (L.curW s))) >>= fun ctMcp =>
          NonDetE.whenE (prios > ctMcp) (NonDetE.throwError .illegalOperation) >>= fun _ =>
          NonDetE.liftE (threadGet (Z := Unit) Tcb.tcbYieldTo (specPtr (L.curW s))) >>= fun ytPtr =>
          NonDetE.whenE (ytPtr ≠ none) (NonDetE.throwError .illegalOperation) >>= fun _ =>
          NonDetE.returnOk (SchedContextInvocation.invokeSchedContextYieldTo (specPtr sc))).run σ := by
      unfold decodeSchedContextYieldTo
      rw [run_bind_okA (run_liftEA gt), htb, whenE_skipA (by simp), run_bind_okA (run_liftEA gcur)]
      simp only [Sched.the_someA]
    have htne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq (L.mem s (scTcbA sc)) (L.curW s) =
        ok (decide (L.mem s (scTcbA sc) = L.curW s)) := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
      by_cases h : L.mem s (scTcbA sc) = L.curW s <;> simp [h]
    rw [htne, bind_ok] at hd
    by_cases c2 : L.mem s (scTcbA sc) = L.curW s
    · rw [if_pos (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2])] at hd
      refine ill hd (spec _ ?_)
      rw [skip1]
      exact run_whenE_throwA (by rw [c2]) _ _
    rw [if_neg (by first | simpa using c2 | simpa [UScalar.eq_equiv] using c2 | simp [c2])] at hd
    have e2 : ¬ some (specPtr (L.mem s (scTcbA sc))) = some (specPtr (L.curW s)) :=
      fun h => c2 (specPtr_inj (Option.some.inj h))
    have hH' : sc ∈ H.scs := by rw [J.scs]; exact hC
    have ht : L.mem s (scTcbA sc) ∈ Z.T := J.tcbs ▸ T.blkA.2.2.1.2.2.yt.1 sc hH' c1
    obtain ⟨xt, hxt, -, -, htP⟩ := J.sr.rest.prio _ ht
    obtain ⟨xc, hxc, hmc, -⟩ := J.mcp _ hct
    obtain ⟨xy, hxy, hyl⟩ := J.yieldRel.tcb _ hct
    rw [hxc] at hxy
    cases hxy
    rw [eq_of_spec_fd (obj.Tcb.prio.spec s (L.mem s (scTcbA sc))), bind_ok, obj.Tcb.mcp.specA, bind_ok] at hd
    have gp := threadGet_eqSc (σ := σ) Tcb.tcbPriority hxt
    have gm := threadGet_eqSc (σ := σ) Tcb.tcbMcpriority hxc
    have gy := threadGet_eqSc (σ := σ) Tcb.tcbYieldTo hxc
    have hlt : L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)) ↔
        xt.tcbPriority > xc.tcbMcpriority := by
      rw [GT.gt, GT.gt, BitVec.lt_def, ← htP, ← hmc, ← UScalar.lt_equiv]
    by_cases c3 : L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s))
    · rw [if_pos c3] at hd
      refine ill hd (spec _ ?_)
      rw [skip1, whenE_skipA e2, run_bind_okA (run_liftEA gp), run_bind_okA (run_liftEA gm)]
      exact run_whenE_throwA (hlt.1 c3) _ _
    rw [if_neg c3, eq_of_spec_fd (obj.Tcb.yield_to.spec s (L.curW s)), bind_ok] at hd
    by_cases c4 : L.mem s (yieldA (L.curW s)) = 0#u64
    · rw [if_neg (by first | simpa using c4 | simpa [UScalar.eq_equiv] using c4 | simp [c4])] at hd
      obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
      obtain ⟨⟨s3, a2⟩, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
    rw [if_pos (by first | simpa using c4 | simpa [UScalar.eq_equiv] using c4 | simp [c4])] at hd
    refine ill hd (spec _ ?_)
    rw [skip1, whenE_skipA e2, run_bind_okA (run_liftEA gp), run_bind_okA (run_liftEA gm),
      whenE_skipA (mt hlt.2 c3), run_bind_okA (run_liftEA gy)]
    exact run_whenE_throwA (by rw [hyl]; simp [optScA, c4]) _ _
  rw [if_neg lY] at hd
  refine ill hd ?_
  unfold decodeSchedContextInvocation
  have n1 := mt gC.1 lC
  have n2 := mt gB.1 lB
  have n3 := mt gO.1 lO
  have n4 := mt gU.1 lU
  have n5 := mt gY.1 lY
  revert n1 n2 n3 n4 n5
  cases genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) <;> intros <;> first | rfl | contradiction

end

end

end Fl4ProofsA64.P3.ReplyErr
