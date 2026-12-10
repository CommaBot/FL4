/-
P3 (aarch64, Stage 6 `dev`, D3): **the decode-level top theorem of a device Untyped retype that resets**
(`utDecode_recResetA` at `dev = true`, no chunk loop):
`untyped::decode` refines the spec's `fl4DecodeUntypedInvocationVirt`, and for every outcome of the spec's `invoke_untyped`
body that follows a successful `reset_untyped_cap`, the whole record `JStage3A` holds at the sets `utDevZA` (only the CDT
ghost grows), the same heap, slots and user words. The reset changes only the view (`Bf`, `m`): they are the decode's
(an unused untyped) or `utBfOffA`/`dropBfA`, `dropMA` (a used one, `utReset_devA`).

`utDecode_recDevRstA` is `utDecode_resetA` (the decode refinement, `dev`-generic) + `utRetype_resetDevA` (the reset)
+ `utRt_j7RstDevA` and `utCreate_recDevA` (the creation from the reset's exit `s3`, `σ3`).

Premises: those of `utDecode_recResetA` minus `hVP`, `hKt`, `hK0`, `hPost`, `hchunk`, `hS`; [S] `othT`, `othC` (the
other cores' current thread and SC are off the region, at the restart state and at the decode's state), [P] `hn`.
New theorem only.
-/
import Fl4ProofsA64.P3.UtDecRecDevA
import Fl4ProofsA64.P3.UtDevRstRetA
import Fl4ProofsA64.P3.UtRtResetDevA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section site
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The record after a device creation that follows a reset: the spec body has an outcome from `σ3`, and the record holds
for every one, over the sets `utDevZA` and the reset's view `Bf3`, `m3`. -/
def UtDevRstRecA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rq : Set U64) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (ar : machine.Arch A)
    (nA : U64) (st : machine.Store S) [LawfulStore st] (sl : CslotPtr) (p aligned dest off win : U64)
    (t : ApiObjectType) (us : Nat) (rd : Nat) (σ3 : State Unit) (s' : S) (a' : A)
    (Bf3 : Set (U64 × Fl4SpecA64.Word)) (m3 : McState) : Prop :=
  (∃ r, r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us (windowSlotsA dest rd off.val win.val) true σ3).1) ∧
  ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us (windowSlotsA dest rd off.val win.val) true σ3).1,
    UtInvVcA t (specPtr aligned) us (windowSlotsA dest rd off.val win.val) r.2 ∧
    UtKeepA σ3 (utInvStA t (specPtr aligned) us (windowSlotsA dest rd off.val win.val) r.2) ∧
    ∃ Ac', JStage3A st AR (utDevZA Z (cslotAddrA sl) dest off win) H OS U Ac' Pp Tb Lv ia ie N E Rq Bf3 stack κ n
      (J5A st) (J7A st (J7R2A st ar nA)) s' a' (utInvStA t (specPtr aligned) us (windowSlotsA dest rd off.val win.val) r.2)
      m3

set_option maxHeartbeats 8000000 in
/-- **The decode-level top on a device Untyped that resets** (module docstring). -/
theorem utDecode_recDevRstA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi true) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi true))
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
    (hn : nA.val = fl4A64Platform.s2IpaBits) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi true) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl true base retypeBase t us slots true ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ (aligned nt usF dest off win : U64) (rd : Nat),
              UtArgs st s ex (cslotAddrA sl) p sb fi true true aligned nt usF dest off win ∧
              base = specPtr p ∧ retypeBase = specPtr aligned ∧ us = usF.val ∧
              slots = windowSlotsA dest rd off.val win.val ∧
              (res.1 = .Ok () ∧ ∃ σ3,
                  (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
                  UtKeepCurA (stUpdA σ σ.curThread xT .restart) σ3 ∧
                  ∃ (Bf3 : Set (U64 × Fl4SpecA64.Word)) (m3 : McState),
                    ((Bf3 = Bf ∧ m3 = m) ∨ (Bf3 = utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf) ∧
                      m3 = dropMA (utDA p sb.val) m)) ∧
                    UtDevRstRecA AR Z H OS U Ac Pp Tb Lv ia ie N E Rq stack κ n ar nA st sl p aligned dest off win t
                      usF.val rd σ3 res.2.1 res.2.2 Bf3 m3)) res ⦄ := by
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  obtain ⟨qc, hq, hth⟩ := hsrc
  have hAs : AbsSlotA Z.th sl := ⟨qc, hq, Or.inl hth⟩
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot J.j.1.place)
  have R := UtDecP.of_live D J.sys.sysl.sys P hcapF J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi true := R.cap
  refine utDecode_resetA J ex sl ⟨qc, hq, hth⟩ D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf args hlen
    hargs exs hex hnochild _ ?_
  intro aligned nt us dest off win t rd xT fiv X hU hkT _ _ _
  obtain ⟨x0, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, eal, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨⟨⟩, he⟩ := he
  obtain ⟨y, hk, hst, -, Y⟩ := utRstReady_restartA sact J D P hcapF he RS.sym RS.run RS.cur RS.vs RS.vc othT othC
  obtain rfl : y = xT := by
    have h := hk.symm.trans hkT
    injection h with h
    injection h
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs2
  set σ2 := stUpdA σ σ.curThread y .restart with hσ2
  have J2 := Y.rec_
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit R.utv.1 (by have := R.utv.2.1; omega) p.bv.isLt
  have CA := CrtA.of_args R hU
  -- the creation from the reset's exit `s3`, `σ3`
  have crt : ∀ (s3 : S) (σ3 : State Unit) (Bf3 : Set (U64 × Fl4SpecA64.Word)) (m3 : McState),
      untyped.reset_untyped st ar s2 a (cslotAddrA sl) = ok (core.result.Result.Ok (), s3, a) →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf3 stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m3 →
      untyped.retype st ar s3 a (cslotAddrA sl) false aligned nt us dest off win true ⦃ res =>
        res.1 = .Ok () ∧ UtDevRstRecA AR Z H OS U Ac Pp Tb Lv ia ie N E Rq stack κ n ar nA st sl p aligned dest off win
          t us.val rd σ3 res.2.1 res.2.2 Bf3 m3 ⦄ := by
    intro s3 σ3 Bf3 m3 eres J3
    obtain ⟨C3, keep, hw1⟩ := utCrtP_resetDevA R hst a a hU eres
    obtain ⟨hdev, hal8, hfi3, hA0, hAw, -⟩ := id C3.ar
    have hci : capA st s3 (cslotAddrA sl) = .Untyped p sb 0#u64 true := C3.cap
    have hw0 := (J3.devWin _ hsO).1 p sb 0#u64 hci
    have hp0 : 0 < p.val := by
      have e : layout.PPTR_BASE.val = 18446603336221196288 := by simp [layout.PPTR_BASE]
      omega
    have hb0 : 0 < aligned.val := by
      have h1 : p.val ≤ aligned.val := by simpa using hA0
      omega
    have hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans hAw CA.pf
    have hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0 := by
      obtain ⟨-, -, ev⟩ := untyped.retype_size.okA ers
      rw [ev] at eal hv64
      simp only [↓reduceIte] at eal
      have fw : (core.num.U64.wrapping_add p 0#u64).val = p.val := by
        rw [wa_valP, show (0#u64 : U64).val = 0 from rfl]
        refine Nat.mod_eq_of_lt ?_
        have := p.bv.isLt
        simpa using this
      have hw1' : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val :=
        Nat.le_mul_of_pos_left _ (by have := X.window.1; omega)
      have g := align_up_valA hv64 (by rw [fw]; omega) eal
      rw [g]
      exact Nat.mul_mod_left _ _
    have hno := (utRt_newPlaceGenA J3.j.1.place (utDev_winClrA J3.devUtOff hsO hci hA0 hAw) J3.sys.ent.ksw hw0
      (utWinZ_decA C3.hn X.size.1 C3.hz hpf hal2) hA0 hAw C3.hn X.size.1 hb0).2
    obtain ⟨H', hUe, hJ7⟩ := utRt_j7RstDevA hA J.sys D P RS.sym hcapF J.j7 J.ko hst hU eres
    refine WP.spec_mono (WP.spec_and
      (utCreate_recDevA hA J3 C3 X hcap ⟨qc, hq, hth⟩ hUe hb0 hal8 hpf hal2 hno) hJ7) fun res g => ?_
    obtain ⟨⟨hok, ne, K⟩, Vn, lo, hi, rt, arm, ko', j7at⟩ := g
    refine ⟨hok, ne, fun r hr => ?_⟩
    exact K r hr H' Vn _ _ lo hi _ s rt arm ko' j7at
  refine utRetype_resetDevA ar sl hq hth Y hn aligned nt us dest off win _ ?hnoop ?hdev
  case hnoop =>
    intro h0 eres hm
    refine WP.spec_mono (crt s2 σ2 Bf m eres J2) fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl, h.1, σ2, hm,
      UtKeepCurA.refl _, Bf, m, Or.inl ⟨rfl, rfl⟩, h.2⟩
  case hdev =>
    intro h0 s3 σ3 eres hm J3 Y3 hc3 kp
    refine WP.spec_mono (crt s3 σ3 _ _ eres J3) fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl, h.1, σ3, hm, kp,
      _, _, Or.inr ⟨rfl, rfl⟩, h.2⟩

end site

end

end Fl4ProofsA64.P3
