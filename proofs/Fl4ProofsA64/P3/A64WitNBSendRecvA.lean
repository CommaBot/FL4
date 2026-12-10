/-
P3 (aarch64, A64-P3 non-vacuity witness, line witrc, part 4): **the combined witness at `NBSendRecv`.**

`NBSendRecv` reads its destination cptr from `x8` (`NBSEND_RECV_DEST`), which is `0` at `witSc cFail` (`witRegs` sets `x0..x6` only). The root CNode's guard
(51 zero bits) matches `0`, the 13 index bits are `0`, so the CSpace walk **succeeds** at root CNode slot `0`, which is a `Null` cap (`fixC 0`). The first
half is therefore **`FirstScopeA.failDecode` with `FirstFailA.null`**: the decode error `invalidCapability 0` is swallowed (`first_phase = true`,
`calling = false`), the state is unchanged, and the receive half is the cap-fault arm at the same state, as for `ReplyRecv` (`P3/A64WitRcCombA`).
* `syscall_errEqA`, `JSyscallA.firstFailRunA`: a swallowed first half has the **one** spec outcome `(.ok (), σ)` (`firstFailA` gives membership only);
* `wit_x8Word`, `wit_slot0`, `wit_slot0_cap`, `wit_nbPfx`: the `x8` word, the walk of cptr `0`, its `Null` cap, and the `FirstPfxA` prefix (the message info is
  the Send witness's: one extra cap, whose cptr word `IPb + 976` is `2`: the witness premise `hcap0`);
* `wit_combScopeNB`, `wit_comb_topNB`: `CombScopeA` and `kernelEntryComb_recGA` at the combined witness (`wit_comb_topW` with the call `NBSendRecv`).
Named premises: `OpaqueWA` [P], the witness parameters, `hcap0` (witness fact on the user words). No [J], no oracle premise. New module.
-/
import Fl4ProofsA64.P3.A64WitCombWaitA
import Fl4ProofsA64.P3.A64WitCopyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-! ## A swallowed first half has one spec outcome -/

section generic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- `syscall` along a successful front end and a decode error that the error handler swallows: exactly one outcome. -/
theorem syscall_errEqA {α β γ : Type} {mF : FMonad Unit α} {hF : Fl4SpecA64.Fault → SMonad Unit γ}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit γ} {mFin : β → PMonad Unit γ}
    {σ : Fl4SpecA64.State Unit} {x : α} {e' : SyscallError} {v : γ} (h1 : mF.run σ = ({(.ok x, σ)}, False))
    (h2 : (mE x).run σ = ({(.error e', σ)}, False)) (h : hE e' σ = ({(v, σ)}, False)) :
    (syscall mF hF mE hE mFin).run σ = ({(.ok v, σ)}, False) := by
  unfold syscall withoutPreemption
  rw [run_bind_okA (run_liftEA (show (ExceptT.run mF : SMonad Unit _) σ = ({(.ok x, σ)}, False) from h1))]
  dsimp only
  rw [run_bind_okA (run_liftEA (show (ExceptT.run (mE x) : SMonad Unit _) σ = ({(.error e', σ)}, False) from h2))]
  dsimp only
  exact run_liftEA h

set_option maxHeartbeats 2000000 in
/-- **A failing first half (`FirstFailA`) at `first_phase = true` has the one spec outcome `(.ok (), σ)`.** -/
theorem JSyscallA.firstFailRunA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize} (P : FirstPfxA st s cptr info buf r1 e) {c : capability.Cap}
    (hcap : capA st s r1.slot = c) (hf : FirstFailA c) :
    (fl4HandleInvocationR (Z := Unit) rep false false true true (Fl4SpecA64.toBl cptr.bv)).run σ =
      ({(.ok (), σ)}, False) := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨mi, sl, c', excaps, buffer, argsU, F⟩ := J.frontJA P.einfo P.ebuf P.elr P.eex
  have gmi := F.pin.hmi
  have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ =
      ({(.ok (sl, c', excaps, buffer), σ)}, False) := by
    have htZ : L.curW s ∈ Z.T := J.sr.curT
    have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
    obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv _ hth cptr)
    have el : lr = .Ok r1 := okinj (elr'.symm.trans P.elr)
    subst el
    cases se with
    | error _ => exact hrel.1.elim
    | ok v =>
      obtain ⟨sl', rest⟩ := v
      obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
      obtain ⟨c'', -, hgc⟩ := J.j.1.st.slot_capA hp1 hp
      have e1 : sl' = sl := cslotAddrA_inj J.j.1.place ⟨p, hp1, Or.inl hp⟩ F.pin.habs
        (hsl.symm.trans F.pin.hslot)
      subst e1
      have e2 : c'' = c' := single_fstA (hgc.symm.trans F.pin.hcap)
      subst e2
      rw [← ct] at hse
      unfold frontSpecA
      rw [run_bind_okA (lcs_okA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse hgc)]
      dsimp only
      rw [run_bind_okA (run_liftEA F.pin.hbuf), run_bind_okA F.pin.hex]
      rfl
  have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [fl4HandleInvocationR_firstA, run_bind_okA (run_liftEA gc)]
  unfold withoutPreemption
  rw [run_bind_okA (run_liftEA gmi)]
  have cEq : absCapA c = c' := by
    have h2 : CapEqA (capA st s r1.slot) c' := F.cap.2
    rw [hcap] at h2
    cases hf <;> exact h2
  refine syscall_errEqA (e' := .invalidCapability 0) front ?_ ?_
  · dsimp only
    rw [run_bind_okA (run_liftEA F.pin.hargs)]
    rw [← cEq, decodeFail_specA hf]
  · unfold Fl4Spec.NonDet.when
    rw [if_neg Bool.false_ne_true]
    try rfl

end generic

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-! ## The witness: cptr `0` names the `Null` slot 0 -/

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S3" => witSc cFail r wNow mt sl uw
local notation "RT" => (bwv RTb)

/-- **The `x8` word of the combined witness is `0`.** -/
theorem wit_x8Word :
    bL.mem S3 (regWA (bL.curW S3) layout.reg.NBSEND_RECV_DEST) = 0#u64 := by
  rw [curW2]
  have e : layout.reg.NBSEND_RECV_DEST = 8#u64 := by simp [layout.reg.NBSEND_RECV_DEST, layout.reg.X8]
  rw [e, wit_regWord (c0 := cFail) 8#u64 (by simp)]
  simp [witRtW, rtW, cFail, WitMsg.fail]

/-- The message info word of the failing-cptr message is the Send witness's: label 24, one extra cap, length 5. -/
theorem wit_msgInfoF : msg.msg_info bst S3 RT =
    ok { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW cFail (256 + 8 * (1#u64 : U64).val) = 98437#u64 := by simp [witRtW, cFail, WitMsg.fail]
  have s12 : (98437#u64 : U64) >>> 12#i32 = ok 24#u64 := by rfl
  have s9 : (98437#u64 : U64) >>> 9#i32 = ok 192#u64 := by rfl
  have s7 : (98437#u64 : U64) >>> 7#i32 = ok 769#u64 := by rfl
  have m1 : (192#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (769#u64 : U64) &&& 3#u64 = 1#u64 := by rfl
  have m3 : (98437#u64 : U64) &&& 127#u64 = 5#u64 := by rfl
  have le : ¬ (5#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 (c0 := cFail) 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

/-- **The CSpace walk of cptr `0` succeeds at root CNode slot `0`.** -/
theorem wit_slot0 : cspace.lookup_slot bst S3 RT 0#u64 = ok (.Ok { slot := bwv RRb, bits_left := 0#u64 }) :=
  wit_lookupSlot (c0 := cFail) (cptr := 0#u64) (by simp) (slot := bwv RRb) (by rw [bwv_val (by omega)]; simp)

/-- **Root CNode slot `0` is `Null`.** -/
theorem wit_slot0_cap : capA bst S3 (bwv RRb) = .Null := by
  rw [capS2_rs (c0 := cFail) (i := 0) (by omega) (by rw [bwv_val (by omega)])]
  unfold BootWit.capOf
  rw [slotC_lo (by omega)]
  rfl

/-- **The prefix of `handle_invocation` at `x8 = 0`.** -/
theorem wit_nbPfx (hcap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) :
    FirstPfxA bst S3 0#u64 { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }
      (bwv IPb) { slot := bwv RRb, bits_left := 0#u64 } witExtra where
  einfo := by rw [curW2]; exact wit_msgInfoF
  ebuf := by rw [curW2]; exact wit_ipcBuffer
  elr := by rw [curW2]; exact wit_slot0
  eex := by rw [curW2]; exact wit_extraCapsG (c0 := cFail) hcap0

/-! ## The combined scope at `NBSendRecv` -/

/-- **`CombScopeA` at the post-budget state of the combined witness** (`NBSendRecv`): the first half is `failDecode` on the `Null` cap of slot `0`
(a no-op), the receive half is the cap-fault arm at the same state. -/
theorem wit_combScopeNB {Z : XSetsA} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : RcJ Z cFail r wNow mt sl uw ab τ) (rep : Bool) (hcap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) :
    CombScopeA bst Wit2.AR1 (w1OS KB IB 1) ∅ ∅ ∅ Z.T rep .sysNBSendRecv (witSc cFail r wNow mt sl uw) ab τ := by
  have hc : CombCptrA bst (witSc cFail r wNow mt sl uw) .sysNBSendRecv = 0#u64 := by
    unfold CombCptrA
    rw [if_pos rfl]
    exact wit_x8Word
  have P := wit_nbPfx (r := r) (mt := mt) (sl := sl) hcap0
  refine ⟨?_, fun receiveReply _ s3 σ3 e1 e2 => ?_⟩
  · rw [hc]
    exact .failDecode P wit_slot0_cap .null
  · rw [hc] at e1 e2
    obtain ⟨e1', -⟩ := Jr.firstFailA rep P wit_slot0_cap .null
    obtain ⟨-, h2⟩ := Prod.mk.inj (ok_inj_ff (e1.symm.trans e1'))
    obtain ⟨hs, -⟩ := Prod.mk.inj h2
    rw [Jr.firstFailRunA rep P wit_slot0_cap .null] at e2
    obtain ⟨-, hs3⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 e2)
    subst hs
    subst hs3
    exact .capFaultNull (wit_lookupCap_fail (c0 := cFail) rfl) wit_faultCap (wit_faultHandler_null Jr)

set_option maxHeartbeats 4000000 in
/-- **`kernelEntryComb_recGA` at the combined witness** (`NBSendRecv`): the premises and the conclusion at one state. -/
theorem wit_comb_topNB (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hcap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysNBSendRecv) :
    ∃ Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep .sysNBSendRecv))) number rep .sysNBSendRecv,
      kCodeA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBSendRecv) ⦃ out =>
        StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep .sysNBSendRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
              (.syscall number rep .sysNBSendRecv))))
          (witSAc cFail wNow mt sl uw) out ⦄ := by
  let Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep .sysNBSendRecv))) number rep .sysNBSendRecv :=
    { plain := ⟨fun _ => rfl⟩
      hM := Wit2.ar1_spi
      hPl := Wit2.ar1_plat
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := Or.inr (Or.inl rfl)
      run := wit_kRunsC number rep _ hnum (Or.inr (Or.inl rfl))
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC _ eb _ Jr _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witSc cFail r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        exact wit_combScopeNB Jr rep hcap0
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep .sysNBSendRecv) }
  exact ⟨Hy, Hy.concl⟩

end

end Fl4ProofsA64.P3.Wit
