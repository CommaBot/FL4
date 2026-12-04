/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **record facts the receiver-present IPC arms share.**

* **`JStage3A.repOKA`**: a receive-blocked thread's reply object names it back (`RepOKA`), from P1's
  `ReplyInv0.recv` and the endpoint relation.
* **`JStage3A.replyIsolatedA`**: a reply whose thread is not blocked on reply is on no reply stack and has null
  stack links (`ReplyIsolatedA`), from P1's `ValidReplies` (`rnext` / `rprev` name blocked replies, `screp` the
  stack head) and the reply-stack relation.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.EpCancelIpcA
import Fl4ProofsA64.P3.IpcScPopReadA
import Fl4ProofsA64.P3.UtClosA
import Fl4ProofsA64.P3.Stage3SysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **A receive-blocked thread's reply object names it** (module docstring). -/
theorem JStage3A.repOKA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {d : U64} (hd : d ∈ Z.T) :
    RepOKA σ (specPtr d) := by
  intro x hx ep r dd hs
  obtain ⟨y, hy, rel⟩ := J.ep.tcb d hd
  rw [hx] at hy
  cases hy
  have e1 := (rel.recv ep (some r) dd hs).1
  obtain ⟨hw0, hwt⟩ := optRef_some e1
  have hst : L.mem s (stA d) = sched.TS_BLOCKED_ON_RECV := by
    apply UScalar.eq_of_val_eq
    rw [rel.st, hs]
    unfold sched.TS_BLOCKED_ON_RECV
    rfl
  have R : ReplyInv st H.tcbs H.replies H.scs s := J.sys.ent.bxi.2.2.1.2.1
  have hdT : d ∈ H.tcbs := by rw [J.tcbs]; exact hd
  have eqa : tReplyA d = replyA d := rfl
  rw [eqa] at hw0 hwt
  obtain ⟨hrR, hrt⟩ := R.recv d hdT hst hw0
  have hRp : L.mem s (replyA d) ∈ Rp := J.ipcHeapCov.reply _ hrR
  obtain ⟨xr, hk, h⟩ := J.ep.reply _ hRp
  have hd0 : d ≠ 0#u64 := ne0_of_heap J.sys.sysl.ly.h0 (show H d = some .tcb from hdT)
  refine ⟨xr, by rw [← hwt]; exact hk, ?_⟩
  have h' : xr.replyTcb = optRef d := h.trans (congrArg optRef hrt)
  rw [h', optRef_ne hd0]

/-- **A reply whose thread is not blocked on reply is isolated** (module docstring). -/
theorem JStage3A.replyIsolatedA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {r : U64} (hr : r ∈ Rp)
    (hnb : L.mem s (stA (L.mem s (Endp.rTcbA r))) ≠ sched.TS_BLOCKED_ON_REPLY) :
    ReplyIsolatedA (L.mem s) Z.C stack r := by
  have VR : ValidReplies st H s := J.sys.sysl.vr
  have R : ReplyInv st H.tcbs H.replies H.scs s := J.sys.ent.bxi.2.2.1.2.1
  have nR : ¬ RBlk st s r := fun h => hnb h.blk
  have inH : ∀ q ∈ Rp, q ∈ H.replies := fun q hq => J.utIpc.reply q hq
  have ev : ∀ q ∈ Rp, q &&& ~~~1#u64 = q ∧ headBit q = false := fun q hq =>
    ut_even_maskA (by have := (J.iplaced.e.rep q hq).1; omega)
  have r0 : r ≠ 0#u64 := fun e => (J.iplaced.e.rep r hr).2.1 (by rw [e]; rfl)
  have notin : ∀ c ∈ Z.C, r ∉ stack c := by
    intro c hc hm
    obtain ⟨-, hmem, -, hw⟩ := J.reply.stackRel c hc
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    cases i with
    | zero =>
      have w := (hw 0 hi).2
      rw [e] at w
      simp only at w
      have cal : c.val % 8 = 0 := J.toJEntA.scAl c hc
      have ce : c.val % 2 = 0 := by omega
      have hb : headBit (L.mem s (rNextA r)) = true := by
        rw [w, ← mask1_of_even ce]; exact Fl4ProofsA64.P1.nx_head1 c
      have hp : L.mem s (rNextA r) &&& ~~~1#u64 = c := by rw [w]; exact replyHeadMaskA ce
      have c0 : c ≠ 0#u64 := J.scNZ c hc
      have hh := R.head r (inH r hr) hb (by rw [hp]; exact c0)
      rw [hp] at hh
      have cS : c ∈ H.scs := by rw [J.scs]; exact hc
      have := VR.screp c cS (by rw [hh]; exact r0)
      rw [hh] at this
      exact nR this
    | succ j =>
      have hj : j < (stack c).length := by omega
      have w := (hw j hj).1
      rw [List.getD_eq_getElem _ _ hi, e] at w
      have qR : (stack c)[j] ∈ Rp := hmem _ (List.getElem_mem hj)
      have := VR.rprev _ (inH _ qR) (by rw [w, (ev r hr).1]; exact r0)
      rw [w, (ev r hr).1] at this
      exact nR this
  obtain ⟨-, hn, hp⟩ := J.reply.detached r hr notin
  refine ⟨notin, ?_, ?_⟩
  · by_contra h
    obtain ⟨qR, -, hq⟩ := hn h
    have := VR.rprev _ (inH _ qR) (by rw [hq, (ev r hr).1]; exact r0)
    rw [hq, (ev r hr).1] at this
    exact nR this
  · by_contra h
    obtain ⟨qR, -, hq⟩ := hp h
    have := VR.rnext _ (inH _ qR) (by rw [hq, (ev r hr).1]; exact r0) (by rw [hq]; exact (ev r hr).2)
    rw [hq, (ev r hr).1] at this
    exact nR this

end

end

end Fl4ProofsA64.P3
