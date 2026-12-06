/-
P3 (aarch64, A64-P3 Untyped, reset path): **the decode-level top theorem of a RAM retype that resets**:
`untyped::decode` refines the spec, and the whole record `JStage3A` holds after every outcome: after every outcome of
the spec's `invoke_untyped` body that follows a successful `reset_untyped_cap`, and after a preempted reset (over the
dropped sets).

* **`utRt_j7RstA`**: P1's creation top after a reset at the retype level (`untyped.retype.s1aTopRst`) with the `J7A`
  hook (`utRt_j7RetA` for the reset path).
* **`utDecode_recResetA`**: `utDecode_resetPostA`'s proof with `utRt_j7RstA` and `utCreate_recRstA` at each of the
  three creations (unused untyped, small reset, chunked reset).

For an outcome `r` of the body the record holds at `utInvStA … r.2` (membership `UtInvVcA`, `P3/UtApRec6A`).

Premises: those of `utDecode_resetPostA`. New theorems only.
-/
import Fl4ProofsA64.P1.S1aKtRetype
import Fl4ProofsA64.P3.UtRtRecRstA
import Fl4ProofsA64.P3.UtRtResetCrtA
import Fl4ProofsA64.P3.UtRtResetNpA
import Fl4ProofsA64.P3.UtRtNewPlaceA
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P1.S1aRtTopRst

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **P1's creation top after a reset, at the retype level, with `J7A`** (module docstring). -/
theorem utRt_j7RstA (hA : P0.ArchTotal ar) {H : Heap} {Z : XSetsA}
    {OS U Ac Pp0 Tb0 Ud Acd : Set U64} {Lv0 : U64 → Nat} {ia ie : Nat} {s s2 s3 : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : U64}
    (I : SysInvA st H Z.Cs OS U Ac Pp0 Tb0 Lv0 ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false)
      extra)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot) (Y : SymL st H Z.Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (J : J7A st (J7R2A st ar n) Z H OS s σ m) (ko : HeapKsOff H (L.ksb s))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2) {a a3 : A}
    {aligned nt us dest off win : U64}
    (hU : UtArgs st s extra slot p sb fi false true aligned nt us dest off win)
    (eres : untyped.reset_untyped st ar s2 a slot = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ H' : Heap,
      untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
        ∃ lo hi : Nat, UtEnd st H Z.Cs OS s slot p sb false (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) H'
          (OffR p.val (p.val + 2 ^ sb.val) OS) s3 r.2.1 lo hi aligned nt us dest off win ⦄ ∧
      untyped.retype st ar s3 a3 slot false aligned nt us dest off win false ⦃ r =>
        ∃ (Vn : Set U64) (lo hi : Nat),
          S1aRtIn st H Z.Cs OS Ud Acd s ia ie slot p sb fi false extra (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
            H' (OffR p.val (p.val + 2 ^ sb.val) OS) s3 r.2.1 lo hi aligned nt us dest off win ∧
          ArmQIVAt st H Z.Cs OS ia ie s H'
            (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) Vn r.2.1 ∧
          HeapKsOff H' (L.ksb s) ∧
          ∀ (Z' : XSetsA) (σ' : Fl4SpecA64.State Unit) (m' : Fl4SpecA64.McState),
            UtJ7SplitA st Z Z' (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) s r.2.1 slot p
              sb nt us aligned win.val →
              J7A st (J7R2A st ar n) Z' H'
                (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) r.2.1 σ' m' ⦄ := by
  obtain ⟨Pt, Ub0, vr0, pools, C0, K0, vc, frame, hic0, sched, apart, frub, alub, vcub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits,
    h, sep, KLv, ktab, hik⟩ := J
  have vr := utAlUb_vrA vr0
  have C := utAlUb_colA C0
  have K := utAlUb_capA K0
  have al := utAlUb_alA Ub0
  have B := I.sysl
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have offState : (false : Bool) = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun _ =>
    (R.stz.2.2 slot R.src p sb fi R.cap).2
  obtain ⟨-, -, -, -, -, -, -, H', hNew, hHH', hHn, hEx⟩ :
      UtAr (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb 0#u64 false aligned nt us dest off win :=
    R.arith _ _ _ _ _ _ _ hU
  refine ⟨H', WP.spec_mono (utEnd_resetA hA R B.ly e a a3 hU eres hHH' hEx hHn) fun _ h => ⟨_, _, h⟩, ?_⟩
  refine WP.spec_mono (WP.spec_and (untyped.retype.s1aTopRst D P B hcap e hU eres hA Y vr pools C K al vc h sep ktab
    hNew hHH' hEx hHn) (untyped.retype.newHighInitRst D P B hcap e hU eres hA (Kt1.ktab ktab))) ?_
  rintro ⟨r, q, a'⟩ ⟨⟨Vn, Vc'', rt, arm, tab, hsub, h4, h5, h6, words, roots, paths, fresh, keep, init⟩, fr1⟩
  have E := rt.creation
  have X := rt.kept
  have after : SysL st H' Z.Cs (s1aRtSlots (OffR p.val (p.val + 2 ^ sb.val) OS) false nt us aligned win) ia ie q :=
    arm.1
  obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
  have ks' := E.heapKsOff X offState ko
  have devs := UtEnd.devFrN D P B hcap E X rt.window frame
  have hic := E.hiCap511 X B.ly.ksw init keep hic0
  have tables := UtEnd.ptCapHG D P B hcap rt.creation rt.kept rt.window rt.reset h.pageTables h.footprint
  have R2 := rt.r2 h sep words tab roots paths fresh kinds after.sys.fr hic ks' tables
  refine ⟨Vn, _, _, rt, arm, ks', fun Z' σ' m' F => ?_⟩
  exact utRt_j7MadeA rt vr C K al sched apart h sep (arm.2.2.2.2.2.2.1 pools) h5 h6 devs hic R2 rfl F
    (utAlUb_frA frub) (fun b hb m => vcub b hb m.1) ktab hik words fr1

end top

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The record after a creation over the sets `Z0` and view `m0`: the spec body has an outcome from `σ3`, and the record
holds for every one. -/
def UtRstRecA (AR : A → HwRootA → Prop) (Z0 : XSetsA) (m0 : McState) (sl : CslotPtr) (p aligned nt us dest off
    win : U64) (t : ApiObjectType) (rd : Nat) (σ3 : State Unit) (s' : S) (a' : A) (Lv : U64 → Nat) (ia ie n : Nat)
    (ar : machine.Arch A) (nA : U64) (st' : machine.Store S) [LawfulStore st'] : Prop :=
  (∃ r, r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false
    σ3).1) ∧
  ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false σ3).1,
    UtInvVcA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2 ∧
    UtKeepA σ3 (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) ∧
    ∃ (H'' : Heap) (OS'' U'' Ac' Pp'' Tb'' N'' E'' Rp'' : Set U64) (Bf'' : Set (U64 × Fl4SpecA64.Word))
        (stack'' : U64 → List U64) (κ'' : U64 → U64),
      JStage3A (S := S) st' AR (utRecZA Z0 (cslotAddrA sl) nt us aligned dest off win) H'' OS'' U'' Ac' Pp'' Tb'' Lv ia
        ie N'' E'' Rp'' Bf'' stack'' κ'' n (J5A st') (J7A st' (J7R2A st' ar nA)) s' a'
        (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2)
        (utRtMA m0 (UtOfTyA 1 nt us aligned win.val))

set_option maxHeartbeats 4000000 in
/-- **The decode-level top, with a reset, over how the reset returns**: `hrst` splits `retype` with `reset` into the
creation after an unused untyped's no-op and the creation over the dropped sets, and says what `W` holds of the reset's
exit. (`utDecode_recResetA`: no chunk loop; `utDecode_recResetBigA`: a completed chunk loop.) -/
theorem utDecode_recResetGenA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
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
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the decode-site's own state has no other core's current thread or SC in the region either
    (othT0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the reset
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (W : Tcb → A → State Unit → Prop)
    (hrst : ∀ (xT : Tcb), σ.kheap σ.curThread = some (.tcb xT) →
      UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n nA m U Ac H.replies H.ntfns
        (Array.repeat 3#usize 0#u64) (cslotAddrA sl) p sb fi (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread xT .restart) →
      ∀ (base nt us dest off win : U64) (K : core.result.Result Unit error.Exc × S × A → Prop),
      -- an unused untyped: the creation from the same state
      (fi = 0#u64 →
        untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
          ok (core.result.Result.Ok (), L.wr s (stA (L.curW s)) sched.TS_RESTART, a) →
        (.ok (), stUpdA σ σ.curThread xT .restart) ∈
          ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 →
        W xT a (stUpdA σ σ.curThread xT .restart) →
        untyped.retype st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) false base nt us dest off
          win false ⦃ r => K r ⦄) →
      -- a used one: over the dropped sets
      (fi ≠ 0#u64 → ∀ (s3 : S) (a3 : A) (σ3 : State Unit),
        untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
          ok (core.result.Result.Ok (), s3, a3) →
        (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 →
        JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
          (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
          (dropSetA (utDA p sb.val) Rq) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s3 a3 σ3 (dropMA (utDA p sb.val) m) →
        W xT a3 σ3 →
        untyped.retype st ar s3 a3 (cslotAddrA sl) false base nt us dest off win false ⦃ r => K r ⦄) →
      untyped.retype st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) true base nt us dest off win
        false ⦃ r => K r ⦄)
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl true base retypeBase t us slots false ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ (aligned nt usF dest off win : U64) (rd : Nat),
              UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt usF dest off win ∧
              base = specPtr p ∧ retypeBase = specPtr aligned ∧ us = usF.val ∧
              slots = windowSlotsA dest rd off.val win.val ∧
              (res.1 = .Ok () ∧ ∃ σ3,
                  (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
                  (∃ a3, W xT a3 σ3) ∧
                  ∃ (Z0 : XSetsA) (m0 : McState),
                    (Z0 = Z ∧ m0 = m ∨ Z0 = dropZA (utDA p sb.val) Z ∧ m0 = dropMA (utDA p sb.val) m) ∧
                    UtRstRecA AR Z0 m0 sl p aligned nt usF dest off win t rd σ3 res.2.1 res.2.2 Lv ia ie n ar nA st)) res ⦄ := by
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  obtain ⟨qc, hq, hth⟩ := hsrc
  have hAs : AbsSlotA Z.th sl := ⟨qc, hq, Or.inl hth⟩
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot J.j.1.place)
  have R := UtDecP.of_live D J.sys.sysl.sys P hcapF J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi false := R.cap
  refine utDecode_resetA J ex sl ⟨qc, hq, hth⟩ D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf args hlen
    hargs exs hex hnochild _ ?_
  intro aligned nt us dest off win t rd xT fiv X hU hkT _ _ _
  obtain ⟨x0, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, eal, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨⟨⟩, he⟩ := he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrs0, -⟩ := id hU
  have he0 := hrs0.1 rfl
  -- the record and the reset's inputs at the restarted state
  obtain ⟨y, hk, hst, -, Y⟩ := utRstReady_restartA sact J D P hcapF he RS.sym RS.run RS.cur RS.vs RS.vc othT othC
  obtain rfl : y = xT := by
    have h := hk.symm.trans hkT
    injection h with h
    injection h
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs2
  set σ2 := stUpdA σ σ.curThread y .restart with hσ2
  have J2 := Y.rec_
  have e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 := hst
  -- the drop's facts at the decode's state
  have C0 := utDropC_of J D P hcapF he RS.sym othT0 othC0 hn
  -- the new base and the window
  have CA := CrtA.of_args R hU
  have hus : us.val < 64 := X.size.1
  have hnn : nt.val < 15 := CA.hn
  have hp0 : 0 < p.val := J.sys.sysl.ly.ut0 _ hsO p sb fi hcap
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit R.utv.1 (by have := R.utv.2.1; omega) p.bv.isLt
  have hArU : UtAr (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb 0#u64 false aligned nt us dest off win :=
    R.arith _ _ _ _ _ _ _ hU
  have hA0 : p.val + (0#u64 : U64).val ≤ aligned.val := hArU.2.2.2.1
  have hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := hArU.2.2.2.2.1
  have hb0 : 0 < aligned.val := by omega
  have hal8 : aligned.val % 8 = 0 := hArU.2.1
  have hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans hAw hpfit
  have hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0 := by
    obtain ⟨-, -, ev⟩ := untyped.retype_size.okA ers
    rw [ev] at eal hv64
    simp only [↓reduceIte] at eal
    have fw : (core.num.U64.wrapping_add p 0#u64).val = p.val := by
      rw [wa_valP, show (0#u64 : U64).val = 0 from rfl]
      refine Nat.mod_eq_of_lt ?_
      have := p.bv.isLt
      simpa using this
    have hw1 : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val :=
      Nat.le_mul_of_pos_left _ (by have := X.window.1; omega)
    have g := align_up_valA hv64 (by rw [fw]; omega) eal
    rw [g]
    exact Nat.mul_mod_left _ _
  -- a new `HighVSpace` window is in the kernel window: its untyped is ([J] `utWin`)
  have hkw' : nt.val = 14 → 18446603336221196288 ≤ aligned.val := fun _ => by
    have w := (J.utWin _ hsO p sb fi hcap).1
    have e : layout.PPTR_BASE.val = 18446603336221196288 := by simp [layout.PPTR_BASE]
    have : p.val ≤ aligned.val := by simpa using hA0
    omega
  have kb2 : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  -- the arithmetic's grown heap
  obtain ⟨-, -, -, -, -, -, -, H', -, hHH', hHn, hEx⟩ := id hArU
  -- the drop's slot facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnd0, -⟩ := R.restart e he0
  have F := DropF.of R (R.drop rfl he0) hnd0
  obtain ⟨-, -, -, -, -, -, vc, -⟩ := id J.j7
  have vcD : VcCap st (dropSetA (utDA p sb.val) Z.V) OS s := fun y hy v hc => by
    have yD : y ∈ dropSetA (utDA p sb.val) OS := by
      rw [← C0.slotsB]
      exact F.nn y hy (by rw [hc]; exact fun h => by cases h)
    exact ⟨vc y hy v hc, C0.vcpuN y yD v hc⟩
  have holeD : ∀ q k, dropHA (utDA p sb.val) H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val := by
    rw [← C0.heapB]; exact F.hole
  -- the creation over the dropped sets, after a used untyped's reset
  have drop : ∀ (s3 : S) (a3 : A) (σ3 : State Unit),
      untyped.reset_untyped st ar s2 a (cslotAddrA sl) = ok (core.result.Result.Ok (), s3, a3) →
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rq) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 σ3 (dropMA (utDA p sb.val) m) →
      untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false ⦃ res =>
        res.1 = .Ok () ∧ UtRstRecA AR (dropZA (utDA p sb.val) Z) (dropMA (utDA p sb.val) m) sl p aligned nt us dest off
          win t rd σ3 res.2.1 res.2.2 Lv ia ie n ar nA st ⦄ := by
    intro s3 a3 σ3 eres J3
    obtain ⟨C1, -, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
    have kb3 : L.ksb s3 = L.ksb s := hw1.1.trans kb2
    rw [C0.heapB, C0.slotsB] at C1
    have C : CrtP st (dropHA (utDA p sb.val) H) Z.Cs (dropHA (utDA p sb.val) H).frame (dropSetA (utDA p sb.val) OS) s3
        (cslotAddrA sl) p sb 0#u64 false aligned nt us dest off win :=
      { heap := C1.heap, os := J3.sys.ent.os, stz := C1.stz, fr := C1.fr, cz := C1.cz, src := C1.src, cap := C1.cap,
        hn := C1.hn, hus := C1.hus, hz := C1.hz, ar := C1.ar, core0 := C1.core0, n0 := C1.n0,
        nc := fun hb => capw_ne_node J3.sq hb C1.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) rfl,
        hd := C1.hd, dO := C1.dO, dn := C1.dn, dc := C1.dc, zO := C1.zO }
    obtain ⟨hdest, hrd, hrd0, yc, rr, gs, g, ySlot, ycap⟩ := X.cnode
    have yS' : IsSlotA (dropThA (utDA p sb.val) Z.th) yc := by
      by_contra h
      have := C0.gone yc (hsub yc ySlot) ySlot h
      rw [this] at ycap
      cases ycap
    have destK : specPtr dest ∉ utDA p sb.val := by
      have := C0.noCap yc yS'
      rw [show capAtA (L.mem s) yc = capA st s yc from rfl, ycap] at this
      exact this
    have X' : UtCtxA st (dropZA (utDA p sb.val) Z).th s σ sl p sb fi false nt us dest off win t rd true fiv :=
      { X with cnode := ⟨dropThA_someA.2 ⟨destK, hdest⟩, hrd, hrd0, yc, rr, gs, g, yS', ycap⟩ }
    obtain ⟨J2d, -, Cl0, -, hth', -⟩ := utReset_startA J D P hcapF he RS.sym othT0 othC0 hn sl hq hth rfl
    obtain ⟨hPd, hno⟩ := utRt_newPlaceGenA (Z0 := dropZA (utDA p sb.val) Z) (H0 := dropHA (utDA p sb.val) H)
      J2d.j.1.place (UtClrA.mono Cl0 (by have := hA0; omega) (by have := hAw; omega)) J.sys.ent.ksw
      (J.utWin _ hsO p sb fi hcap) (utWinZ_decA C.hn X.size.1 C.hz hpf hal2) (by have := hA0; omega) hAw C.hn X.size.1 hb0
    obtain ⟨H', hUe, hJ7⟩ := utRt_j7RstA hA J.sys D P RS.sym hcapF J.j7 J.ko e hU eres
    rw [C0.heapB, C0.slotsB] at hUe hJ7
    obtain ⟨offr, offr2⟩ := utRt_offSetsA (st := st) (s := s) (slot := cslotAddrA sl) (p := p) (sb := sb) J3.setsInH
      J3.sys.ent.heap holeD
    refine WP.spec_mono (WP.spec_and (utCreate_recRstA hA J J3 C X' hcap ⟨qc, hq, hth'⟩ hUe hb0 hal8 hpf hal2
      (by rw [kb3]; exact hPd) hno hVP hKt hK0 hkw' (Z0 := dropZA (utDA p sb.val) Z) rfl (fun _ h => h.1)
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) offr offr2 vcD) hJ7) fun res g => ?_
    obtain ⟨⟨hok, K⟩, Vn, lo, hi, rt, arm, ko', j7at⟩ := g
    have ne := utRt_neA J3 C.src C.cap (utWinZ_decA C.hn X'.size.1 C.hz hpf hal2) C.ar.2.2.2.1 C.ar.2.2.2.2.1
      X'.ty X'.size.1 ⟨qc, hq, hth'⟩ (utWindow_lengthA dest rd off.val win.val)
      (fun d hd => let ⟨q, e, hq', _⟩ := (utCtx_dstLenA X').1 d hd; ⟨q, e, hq'⟩) (specPtr p)
    refine ⟨hok, ne, fun r hr => ?_⟩
    obtain ⟨vm, kp', Ac', g⟩ := K r hr _ Vn _ _ lo hi _ rt arm ko' j7at
    exact ⟨vm, kp', _, _, _, _, _, _, _, _, _, _, _, _, g⟩
  refine hrst y hkT Y aligned nt us dest off win _ ?hnoop ?hdrop
  case hdrop =>
    intro _ s3 a3 σ3 eres hm J3 hW
    refine WP.spec_mono (drop s3 a3 σ3 eres J3) fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      h.1, σ3, hm, ⟨a3, hW⟩, _, _, Or.inr ⟨rfl, rfl⟩, h.2⟩
  case hnoop =>
    intro h0 eres hm hW
    obtain ⟨C1, -, -⟩ := utCrtP_resetA hA R e a a hU eres
    have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb 0#u64 false := by
      rw [← h0]; exact okinj ((capA_eq s2 _).symm.trans Y.cap)
    have offH : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val := by
      intro q k hk
      have g := J2.sys.sysl.sys.stz.1.2.2.1 (cslotAddrA sl) hsO p sb 0#u64 hc2 q k hk
      simpa using g
    have eH : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = H := by
      funext q
      unfold Heap.drop
      cases hk : H q with
      | none => split_ifs <;> rfl
      | some k =>
        have nR : ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := fun hR => by
          unfold RegionD MeetsR at hR
          rw [hk] at hR
          simp only [Option.elim] at hR
          have := offH q k hk
          omega
        rw [ite_eq_right nR]
    have eO : OffR p.val (p.val + 2 ^ sb.val) OS = OS := by
      refine Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨Pt, Ub7, vr, pool, armc, capc, vcc, frd, hic, sched, apart, frub, alub, vcub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2,
        kt, hkl⟩ := J2.j7
      obtain ⟨-, q, k, hk, h1, h2, -, -⟩ := armc.case.slot z h
      have := offH q k hk
      have := Nat.two_pow_pos sb.val
      omega
    rw [eH, eO] at C1
    obtain ⟨H', hUe, hJ7⟩ := utRt_j7RstA hA J.sys D P RS.sym hcapF J.j7 J.ko e hU eres
    rw [eH, eO] at hUe hJ7
    have hfi0 : fi.val = 0 := by rw [h0]; rfl
    obtain ⟨hPk, hno⟩ := utRt_newPlaceGenA (Z0 := Z) (H0 := H) J.j.1.place
      (utRt_winClrA J hsO hcap (by have := hA0; omega) hAw) J.sys.ent.ksw (J.utWin _ hsO p sb fi hcap)
      (utWinZ_decA C1.hn X.size.1 C1.hz hpf hal2) (by have := hA0; omega) hAw C1.hn X.size.1 hb0
    obtain ⟨offr, offr2⟩ := utRt_offSetsA (st := st) (s := s) (slot := cslotAddrA sl) (p := p) (sb := sb) J2.setsInH
      J2.sys.ent.heap offH
    refine WP.spec_mono (WP.spec_and (utCreate_recRstA hA J J2 C1 X hcap ⟨qc, hq, hth⟩ hUe hb0 hal8 hpf hal2
      (by rw [kb2]; exact hPk) hno hVP hKt hK0 hkw' (Z0 := Z) rfl subset_rfl subset_rfl subset_rfl subset_rfl
      subset_rfl subset_rfl offr offr2 vc) hJ7) fun res g => ?_
    obtain ⟨⟨hok, K⟩, Vn, lo, hi, rt, arm, ko', j7at⟩ := g
    refine ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      ⟨hok, σ2, hm, ⟨a, hW⟩, Z, m, Or.inl ⟨rfl, rfl⟩,
        utRt_neA J2 C1.src C1.cap (utWinZ_decA C1.hn X.size.1 C1.hz hpf hal2) C1.ar.2.2.2.1 C1.ar.2.2.2.2.1
          X.ty X.size.1 ⟨qc, hq, hth⟩ (utWindow_lengthA dest rd off.val win.val)
          (fun d hd => let ⟨q, e, hq', _⟩ := (utCtx_dstLenA X).1 d hd; ⟨q, e, hq'⟩) (specPtr p),
        fun r hr => ?_⟩⟩
    obtain ⟨vm, kp', Ac', g⟩ := K r hr _ Vn _ _ lo hi _ rt arm ko' j7at
    exact ⟨vm, kp', _, _, _, _, _, _, _, _, _, _, _, _, g⟩
set_option maxHeartbeats 4000000 in
/-- **The decode-level top, with a reset** (module docstring). -/
theorem utDecode_recResetA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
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
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the decode-site's own state has no other core's current thread or SC in the region either
    (othT0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the reset
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    -- [S] the reset never runs the chunk loop: nothing to clear, or a block below the chunk size
    (hS : sb.val < 16 ∨ fi = 0#u64)
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl true base retypeBase t us slots false ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ (aligned nt usF dest off win : U64) (rd : Nat),
              UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt usF dest off win ∧
              base = specPtr p ∧ retypeBase = specPtr aligned ∧ us = usF.val ∧
              slots = windowSlotsA dest rd off.val win.val ∧
              (res.1 = .Ok () ∧ ∃ σ3,
                  (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
                  UtKeepCurA (stUpdA σ σ.curThread xT .restart) σ3 ∧
                  ∃ (Z0 : XSetsA) (m0 : McState),
                    (Z0 = Z ∧ m0 = m ∨ Z0 = dropZA (utDA p sb.val) Z ∧ m0 = dropMA (utDA p sb.val) m) ∧
                    UtRstRecA AR Z0 m0 sl p aligned nt usF dest off win t rd σ3 res.2.1 res.2.2 Lv ia ie n ar nA st)) res ⦄ := by
  refine WP.spec_mono (utDecode_recResetGenA hA sact J ex sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs exs hex hnochild othT othC othT0 othC0 hn
    (fun xT _ σ3 => UtKeepCurA (stUpdA σ σ.curThread xT .restart) σ3) ?_ hVP hKt hK0) fun res h => h.imp id fun ⟨inv, r, g⟩ => ⟨inv, r, ?_⟩
  · intro xT _ Y base nt us dest off win K hnoop hdrop
    refine utRetype_resetNpA ar sl hsrc.choose_spec.1 hsrc.choose_spec.2 Y hn hPost hchunk hS base nt us dest off win K
      (fun h0 e hm => hnoop h0 e hm (UtKeepCurA.refl _))
      (fun h0 _ s3 σ3 e hm J3 _ _ kp => hdrop h0 s3 a σ3 e hm J3 kp)
  · obtain ⟨b1, b2, t, us, slots, e1, xT, hkT, aligned, nt, usF, dest, off, win, rd, hU, e2, e3, e4, e5, hok, σ3, hm,
      ⟨_, kp⟩, rest⟩ := g
    exact ⟨b1, b2, t, us, slots, e1, xT, hkT, aligned, nt, usF, dest, off, win, rd, hU, e2, e3, e4, e5, hok, σ3, hm, kp,
      rest⟩


end

end

end Fl4ProofsA64.P3
