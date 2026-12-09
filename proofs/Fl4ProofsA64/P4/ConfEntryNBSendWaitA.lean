/-
P4 (DESIGN.md §9), confidentiality **W15-S1b, AArch64: `NBSendWait` at the pair** (`ConfEntryNBSendWaitA`; prefix `cerw_`; over `ConfEntryReplyRecvA`,
P3's `A64WitCombWaitA`).

`NBSendWait` at `witSAc cFail` is `ReplyRecv` with `handle_recv true false` as the second half: the first half reads the REPLY cptr (`x6 = 8192`), fails
the walk and is a no-op (`cerr_first`); the receive half is `cerc_handleRecv` with `canReply = false`, the cap-fault arm with a `Null` handler.
`cerw_body` is the entry body (`cefcB`), `witPair_nbSendWait_closed` the closed pair: `wit_comb_topW`, `conf2_spec`, `cerc_detEmb`, `cerc_hEV`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module; nothing in the existing files is edited.
-/
import Fl4ProofsA64.P4.ConfEntryReplyRecvA
import Fl4ProofsA64.P3.A64WitCombWaitA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-! ### The entry body -/

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

/-- **The entry body of `NBSendWait` at the pair's states**: one outcome, `cefcB`. -/
theorem cerw_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) (rep : Bool) :
    Outs (cercBd (Z := Z) rep .sysNBSendWait) s {((), cefcB (witTcbA cFail) s)} := by
  obtain ⟨-, hkh, -⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have hct0 : s.curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hct : (tsS s).curThread = specPtr (bwv RTb) := hct0
  have hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA cFail)) := by
    have := congrArg AbstractState.kheap hW
    rw [show s.kheap = (witSAc cFail wNow m sl uw).kheap from this]
    exact cerc_rt m
  have hk' : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA cFail)) := by rw [hct, hkh]; exact cerc_rt m
  have hact : (tsS s).schedulerAction = .resumeCurThread := (congrArg AbstractState.schedulerAction hW).trans rfl
  have hev : Outs (ExceptT.run (fl4HandleEvent rep (.syscallEvent .sysNBSendWait) : PMonad Z Unit)) s
      {(.ok (), cefcB (witTcbA cFail) s)} := by
    unfold fl4HandleEvent
    refine outsE_bind_ok (outsE_lift (cerc_ok O hsl hW)) ?_
    unfold NonDetE.whenE
    rw [if_pos rfl]
    unfold fl4HandleSyscall fl4HandleSyscallWith
    dsimp only
    refine outsE_bind_ok (outsE_lift (cerr_getCapReg hk' cerr_replyReg)) ?_
    refine outsE_bind_ok (cerr_first hk' cerc_ctable rep) ?_
    exact outsE_lift (cerc_handleRecv hk' cerc_hc3 cerc_ctable cerc_capReg hact true false)
  unfold cercBd
  refine Outs.bind1 (Outs.gets' _ s) ?_
  refine Outs.bind1 (cerc_ip_id (t := s.curThread) (by rw [hct0]; exact hk)) ?_
  refine Outs.bind1 (outsE_handleE_ok hev) ?_
  exact Outs.pure' _ _

end

/-! ### The closed pair -/

section
variable {sl : U64} {uw : U64 → U64}

/-- **The closed Rust-level two-run non-interference theorem of `NBSendWait`** (REPLY and CAP cptrs both failing; first half a no-op, receive half the
cap-fault arm, no handler): P3's `wit_comb_topW` at both Rust stores `witSc cFail … mt` / `mt'`, `conf2_spec` at the policy `aagW` and label `mid`, `DetEmb`
(`cerc_detEmb`) and `hEV` (`cerc_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_nbSendWait_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysNBSendWait) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBSendWait)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBSendWait)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysNBSendWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBSendWait)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysNBSendWait) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBSendWait)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  refine ⟨cerc_rust_ne h, cerc_refined _, cerc_refined _, cerc_reads, cerc_affects, ?_⟩
  obtain ⟨-, H₁⟩ := wit_comb_topW (r := r) (mt := mt) (uw := uw) O hsl hr a ha number rep .sysNBSendWait (Or.inr rfl) hnum
  obtain ⟨-, H₂⟩ := wit_comb_topW (r := r) (mt := mt') (uw := uw) O hsl hr a' ha' number rep .sysNBSendWait (Or.inr rfl) hnum
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z),
      s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState →
      Outs (cercBd (Z := Z) rep .sysNBSendWait) s {((), cefcB (witTcbA cFail) s)} := fun s hW => cerw_body O hsl hW rep
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysNBSendWait) (hb (m := mt)) _)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysNBSendWait) (hb (m := mt')) _)
    (cerc_hEV O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysNBSendWait) (hb (m := mt)) (hb (m := mt')) aagW Lb3.mid
      cerc_reads cerc_affects _ _)

end

end

end Fl4ProofsA64.P4
