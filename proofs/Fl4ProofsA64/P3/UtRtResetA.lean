/-
P3 (aarch64, A64-P3 Untyped, the reset wired into `untyped::decode`): **a retype that resets its untyped first**.

* `utRetype_splitA`: FL4's `retype` with `reset` is `reset_untyped` followed by `retype` without it.
* `utInvoke_resetErrA`, `utInvoke_resetOkA`: the same split of spec `invoke_untyped`.
* `UtRstReadyA`: the record and the decode-site facts the reset reads, at one state.
* `utRetype_resetA`: with `reset`, a RAM untyped. Unused: nothing changes. Used, below a chunk: the record holds on
  the dropped sets, the free index is 0. Used, a chunk or more: the same, or preempted. Each `Ok` case goes on with
  the creation (`retype` without reset) from the reset state, which the caller proves (continuation form).
* `utDecode_resetA`: when the untyped has no CDT child, `untyped::decode` refines `fl4DecodeUntypedInvocationVirt`
  up to `set_thread_state Restart` followed by `retype` with `reset`, in `utRetype_resetA`'s form.

Not covered here: the creation after a reset, and a device untyped's reset (`utRetype_resetA` is for RAM).

Named premises:
* [J] `hready`: `UtRstReadyA` holds again after the caller's restart. **The record has no restart step yet**
  (producer: the merge line's record-across-steps work).
* [J] inside `UtRstReadyA`: `symL`, 
  [S] `othT`, `othC` (B).
* [J] `hpp` (J8, `UtResetA`; `UtPpHookA.utPp_hookA` gives it), with the carried predicate `T` (`hT`, `hT0`).
* [P] `hPost`, `hchunk`, `hn`, `hfm`, `hvirt`, `hfan`.
-/
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtRtDecSiteA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

omit L in
/-- **FL4's `retype` with `reset`** is `reset_untyped`, then `retype` without it. -/
theorem utRetype_splitA (ar : machine.Arch A) (s : S) (a : A) (slot : obj.Slot) (base nt us dest off win : U64)
    (dev : Bool) :
    untyped.retype st ar s a slot true base nt us dest off win dev =
      (do
        let (r, s1, a1) ← untyped.reset_untyped st ar s a slot
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          untyped.retype st ar s1 a1 slot false base nt us dest off win dev
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
            (core.convert.FromSame error.Exc) residual
          ok (r1, s1, a1)) := by
  unfold untyped.retype
  simp only [↓reduceIte, Bool.false_eq_true]
  rfl

/-- A preempted reset preempts the spec's invocation. -/
theorem utInvoke_resetErrA {sl : CslotPtr} {base rb : Fl4SpecA64.Word} {t : ApiObjectType} {sz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ σ' : State Unit}
    (h : (.error (), σ') ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1) :
    (.error (), σ') ∈ ((fl4InvokeUntyped (Z := Unit) (.retype sl true base rb t sz slots dev)).run σ).1 := by
  rw [utInvoke_eqA]
  exact mem_bindE_errD h

/-- A finished reset leaves the spec's invocation at the body, from the reset state. -/
theorem utInvoke_resetOkA {sl : CslotPtr} {base rb : Fl4SpecA64.Word} {t : ApiObjectType} {sz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ σ' σ'' : State Unit}
    (h : (.ok (), σ') ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1)
    (hb : ((), σ'') ∈ (utRtBodyA sl base rb t sz slots dev σ').1) :
    (.ok (), σ'') ∈ ((fl4InvokeUntyped (Z := Unit) (.retype sl true base rb t sz slots dev)).run σ).1 := by
  rw [utInvoke_eqA]
  refine mem_bindE_okD (a := ()) (s' := σ') h ?_
  exact mem_liftED hb

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState}

/-- **The record and the decode-site facts the reset reads** (module docstring). -/
structure UtRstReadyG (st : machine.Store S) [L : LawfulStore st] (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap)
    (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (nA : U64) (m : McState) (Ud Acd Rq Nt : Set U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (x p sb fi : U64) (dev : Bool) (s : S) (a : A) (σ : State Unit) : Prop where
  rec_ : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m
  /-- (F1–F2) the pending switch and the current thread's state. -/
  sact : SActA σ
  dec : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi dev) ex
  place : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x
  cap : obj.Slot.cap st x s = ok (.Untyped p sb fi dev)
  noch : cdt.ensure_no_children st s x = ok (.Ok ())
  symL : SymL st H Z.Cs s
  othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val
  othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val

/-- `UtRstReadyG` at a RAM untyped (the name the RAM reset path uses). -/
abbrev UtRstReadyA (st : machine.Store S) [L : LawfulStore st] (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap)
    (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (nA : U64) (m : McState) (Ud Acd Rq Nt : Set U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (x p sb fi : U64) (s : S) (a : A) (σ : State Unit) : Prop :=
  UtRstReadyG (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex x p sb fi false s a σ

variable {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **A retype that resets its RAM untyped first** (module docstring). -/
theorem utRetype_resetA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A} {σ : State Unit}
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex (cslotAddrA cte)
      p sb fi s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (Rpre : U64 → S → A → State Unit → Prop)
    (T : A → State Unit → Prop)
    (hT : ∀ (a : A) (σ σ' : State Unit), T a σ → UtCnStepA σ σ' → σ'.machineState = σ.machineState → T a σ')
    (hT0 : T a (utDelStA (specPtr p) sb.val σ))
    (hpp : (fi ≠ 0#u64 ∧ 16 ≤ sb.val) → ∀ (Rq' Nt' : Set U64) (o : U64), o ≠ 0#u64 → PPHypUtA st ar (dropSetA (utDA p sb.val) OS)
      (fun s a σ => UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
        (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s a σ o ∧ T a σ)
      (Rpre o))
    (base nt us dest off win : U64)
    (K : core.result.Result Unit error.Exc × S × A → Prop)
    -- an unused untyped: the creation from the same state
    (hnoop : fi = 0#u64 → untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s, a) →
      (.ok (), σ) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      untyped.retype st ar s a (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- used, below a chunk
    (hsmall : fi ≠ 0#u64 → sb.val < 16 → ∀ (s3 : S) (σ3 : State Unit),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a) →
      (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a σ3 (dropMA (utDA p sb.val) m) →
      SymL st (dropHA (utDA p sb.val) H) Z.Cs s3 → capA st s3 (cslotAddrA cte) = .Untyped p sb 0#u64 false →
      UtKeepCurA σ σ3 →
      untyped.retype st ar s3 a (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- used, a chunk or more
    (hbig : fi ≠ 0#u64 → 16 ≤ sb.val → ∀ (s3 : S) (a3 : A) (σ3 : State Unit) (Rq' Nt' : Set U64),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3) →
      (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
        (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s3 a3 σ3 0#u64 → T a3 σ3 →
      untyped.retype st ar s3 a3 (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- preempted
    (hpre : ∀ (s3 : S) (a3 : A) (σ3 : State Unit) (o : U64),
      (.error (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 → Rpre o s3 a3 σ3 →
      K (.Err .Preempted, s3, a3)) :
    untyped.retype st ar s a (cslotAddrA cte) true base nt us dest off win false ⦃ r => K r ⦄ := by
  have J := Y.rec_
  have hcx : capA st s (cslotAddrA cte) = .Untyped p sb fi false := okinj ((capA_eq s _).symm.trans Y.cap)
  rw [utRetype_splitA]
  by_cases h0 : fi = 0#u64
  · have hc0 : capA st s (cslotAddrA cte) = .Untyped p sb 0#u64 false := by rw [hcx, h0]
    have e : untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s, a) :=
      ut_reset_noopA (st := st) (ar := ar) hc0
    rw [e, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine hnoop h0 e ?_
    have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
    obtain ⟨ac, hg, hr⟩ := J.j.1.st.getAbsA hab
    have eac : ac = .untypedCap false (specPtr p) sb.val fi.val := by
      have h := hr.2
      rw [show capAtA (L.mem s) (cslotAddrA cte) = capA st s (cslotAddrA cte) from rfl, hcx] at h
      exact (show absCapA (.Untyped p sb fi false) = ac from h).symm
    rw [eac] at hg
    refine ut_reset_noop_memA (cap := .untypedCap false (specPtr p) sb.val fi.val) hg ?_
    show fi.val = 0
    rw [h0]; rfl
  by_cases hs : sb.val < 16
  · obtain ⟨s3, σ3, e, hm, J3, Y3, hc3, kp⟩ := utReset_smallA ar J Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn
      cte hq hth rfl (hPost h0) h0 hs hchunk
    rw [e, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact hsmall h0 hs s3 σ3 e hm J3 Y3 hc3 kp
  · have hb : 16 ≤ sb.val := by omega
    have R := utReset_bigA ar Y.sact J Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn cte hq hth rfl
      (hPost h0) Rpre T hT hT0 (hpp ⟨h0, hb⟩) h0 hb hchunk
    obtain ⟨⟨r1, s3, a3⟩, eR, h⟩ := spec_exists_dut R
    rw [eR, bind_ok]
    rcases h with ⟨hok, σ3, Rq', Nt', hm, I, TI⟩ | ⟨herr, σ3, o, hm, hR⟩
    · dsimp only at hok I TI
      subst hok
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact hbig h0 hb s3 a3 σ3 Rq' Nt' eR hm I TI
    · dsimp only at herr hR
      subst herr
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (WP.spec_ok _).2 (hpre s3 a3 σ3 o hm hR)

/-! ## The decode -/

variable {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {dev : Bool}

/-- **The decode of a retype that resets** (module docstring): the CDT has no child of the untyped, so FL4 and the
spec decode a `retype` with `reset`; what is left is the restarted caller's `retype` (`hQ`, discharged by
`utRetype_resetA`), from the state after FL4's `set_thread_state Restart`, with the spec's. -/
theorem utDecode_resetA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi dev) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi dev))
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hfm : A64FrameMasks st s)
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hnochild : ¬ ∃ x, σ.cdt x = some sl)
    (Q : UntypedInvocation → core.result.Result Unit error.Exc × S × A → Prop)
    (hQ : ∀ (aligned nt us dest off win : U64) (t : ApiObjectType) (r : Nat) (xT : Tcb) (fiv : U64),
      UtCtxA st Z.th s σ sl p sb fi dev nt us dest off win t r true fiv →
      UtArgs st s ex (cslotAddrA sl) p sb fi dev true aligned nt us dest off win →
      σ.kheap σ.curThread = some (.tcb xT) →
      JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie (L.wr s (stA (L.curW s)) sched.TS_RESTART) a
        (stUpdA σ σ.curThread xT .restart) m →
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) →
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) →
      untyped.retype st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) true aligned nt us dest off
        win dev ⦃ res =>
        Q (.retype sl true (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest r off.val win.val) dev) res ⦄) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi dev) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi dev)) (exs.map Prod.fst)) s a Q res ⦄ := by
  have Je := J.toJEntA
  have hV : SlotsValidA Z.th (L.mem s) := Je.j.1.cv
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hR := Je.j.1.st
  have hC := Je.j.1.cdt
  have hP := Je.j.1.place
  have hO := Je.sys.ent.os
  have hTr : TreeA st OS Z.G.chains Z.G.par s := hC.tree.grow hsub fun x hx hn => hnul x hx hn
  have hAs : AbsSlotA Z.th sl := by
    obtain ⟨q, e, hq⟩ := hsrc
    exact ⟨q, e, Or.inl hq⟩
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot hP)
  have R := UtDecP.of_live D Je.sys.sysl.sys P hcapF Je.sys.sysl.ln Je.sys.sysl.vr Je.sys.sysl.ly
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi dev := R.cap
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true :=
    Je.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hcap]; rfl)
  have hsb : sb.val ≤ 39 := J.utBlk _ hsO p sb fi dev hcap
  refine untyped_decode_refinesA ar Z.th s a σ Z.G hR hV hP hO hTr hC hsub hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs sl hAs hsO p sb fi dev hcap hrv hsb R.utv.2.2 ex exs hex Q ?_
  intro nt us dest off win t r reset fiv _ X hU
  have hres : reset = true := by
    rw [X.resetEq]
    exact decide_eq_true hnochild
  subst hres
  generalize (⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ : U64) = aligned at hU ⊢
  obtain ⟨Rp', Nt', extra', sp', hPpl⟩ := RS.pl
  obtain ⟨xT, hkT, hst, -, E1, Y1, hOS1, -, -⟩ := Je.restartA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
  rw [hst, bind_ok]
  exact hQ aligned nt us dest off win t r xT fiv X hU hkT E1 Y1 hOS1

end

end

end Fl4ProofsA64.P3
