/-
P4 (DESIGN.md §9), confidentiality **C3d, `replyRemove`: the reply stack of a returned scheduling context** (l4v
`reply_remove_reads_respects`, `reply_unlink_sc`): the Reply object `r` is the head of the stack of the context `sc`; the head is
popped, the next Reply object (if any) is linked to `sc`, `r` forgets `sc`. The state function `unlinkScHead` has an outcome equation
(`replyUnlinkSc_head_eq`) and an equivalence lemma (`unlinkScHead_equiv`: the context is observed, so the tails agree). The context's
return to the caller (`schedContextDonate`) is `donStep` of `ConfDonate`. `scWithReply` is pinned by the invariant that exactly one context
holds `r` (`scWithReply_pin`, `ConfReplyXfer`). No premises beyond the heads' fields. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyXfer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- `reply_unlink_sc sc r` for `r` the head of `sc`'s stack `r :: tl`. -/
def unlinkScHead (σ : State Z) (sc r : ObjRef) (c : SchedContext) (n : Nat) (tl : List ObjRef) : State Z :=
  let σ1 := updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)
  let σ2 := match tl with
    | [] => σ1
    | r' :: _ => updK σ1 r' (.reply { replyAt σ1 r' with replySc := some sc })
  updK σ2 r (.reply { replyAt σ2 r with replySc := none })

theorem replyUnlinkSc_head_eq {σ : State Z} {sc r : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) (hy : σ.kheap r = some (.reply y))
    (hys : y.replySc = some sc) (hnx : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y')) :
    replyUnlinkSc (Z := Z) sc r σ = ({((), unlinkScHead σ sc r c n tl)}, False) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have hll : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Z) sc) σ = ({(c.scReplies, σ)}, False) := by
    unfold NonDet.liftM
    rw [nd_bind_one' (getSchedContext_eq' hsc)]
    rfl
  have hy1 : (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)).kheap r = some (.reply y) := by
    rw [updK_kheap, Function.update_of_ne rsc]; exact hy
  have ey1 : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r = y := by simp only [replyAt, hy1]
  unfold replyUnlinkSc
  rw [nd_bind_one hll, nd_bind_one (getReply_eq hy)]
  dsimp only
  rw [hl]
  have hhd : the (r :: tl).head? = r := rfl
  rw [if_pos hhd, nd_bind_one (assert_true hys σ), nd_bind_one (updateSchedContext_eq _ hsc)]
  cases tl with
  | nil =>
    simp only [List.tail_cons, nd_pure_bind']
    rw [setReplySc_eq' none hy1]
    unfold unlinkScHead
    dsimp only
    rw [ey1]
  | cons r' rs =>
    obtain ⟨hr'r, y', hy'⟩ := hnx r' rs rfl
    have r'sc : r' ≠ sc := fun e => by rw [e, hsc] at hy'; cases hy'
    have hy1' : (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)).kheap r' = some (.reply y') := by
      rw [updK_kheap, Function.update_of_ne r'sc]; exact hy'
    have ey1' : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' = y' := by simp only [replyAt, hy1']
    have hy2 : (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
        (.reply { y' with replySc := some sc })).kheap r = some (.reply y) := by
      rw [updK_kheap, Function.update_of_ne hr'r.symm]; exact hy1
    simp only [List.tail_cons]
    rw [nd_bind_one (setReplySc_eq' (some sc) hy1'), setReplySc_eq' none hy2]
    unfold unlinkScHead
    dsimp only
    have ey2 : replyAt (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
        (.reply { y' with replySc := some sc })) r = y := by simp only [replyAt, hy2]
    rw [ey1', ey2]

theorem write_reply_none_equiv {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {r : ObjRef} {ys yt : Reply} (hs : s.kheap r = some (.reply ys)) (ht : t.kheap r = some (.reply yt))
    (e : aag.canRead r ∨ aag.canAffect l r → ys = yt) :
    ReadsEquiv aag (updK s r (.reply { replyAt s r with replySc := none })) (updK t r (.reply { replyAt t r with replySc := none })) ∧
      AffectsEquiv aag l (updK s r (.reply { replyAt s r with replySc := none })) (updK t r (.reply { replyAt t r with replySc := none })) := by
  have es : replyAt s r = ys := by simp only [replyAt, hs]
  have et : replyAt t r = yt := by simp only [replyAt, ht]
  rw [es, et]
  exact write2_equiv hI hA r (NonArch.reply { ys with replySc := none }) (NonArch.reply { yt with replySc := none })
    fun h => by rw [e h]

/-- **`reply_unlink_sc` of the head keeps the equivalences**: the context `sc` is observed, so both runs have the same stack. -/
theorem unlinkScHead_equiv {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc r : ObjRef} {cs ct : SchedContext} {n m : Nat} {tl : List ObjRef} (hobs : aag.canRead sc)
    (hcs : s.kheap sc = some (.schedContext cs n)) (hct : t.kheap sc = some (.schedContext ct m))
    {ys yt : Reply} (hys : s.kheap r = some (.reply ys)) (hyt : t.kheap r = some (.reply yt))
    (hnxs : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', s.kheap r' = some (.reply y'))
    (hnxt : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', t.kheap r' = some (.reply y')) :
    ReadsEquiv aag (unlinkScHead s sc r cs n tl) (unlinkScHead t sc r ct m tl) ∧
      AffectsEquiv aag l (unlinkScHead s sc r cs n tl) (unlinkScHead t sc r ct m tl) := by
  have ecs : cs = ct ∧ n = m := by
    have e := kheap_eq_of_obs hI hA (Or.inl hobs : aag.canRead sc ∨ aag.canAffect l sc)
    rw [hcs, hct] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    exact e
  obtain ⟨rfl, rfl⟩ := ecs
  have rsc : r ≠ sc := fun e => by rw [e, hcs] at hys; cases hys
  have eyy : aag.canRead r ∨ aag.canAffect l r → ys = yt := fun h => by
    have c := kheap_eq_of_obs hI hA h
    rw [hys, hyt] at c
    simp only [Option.some.injEq, KernelObject.reply.injEq] at c
    exact c
  have w1 := write2_equiv hI hA sc (NonArch.schedContext (scRepliesUpdate List.tail cs) n)
    (NonArch.schedContext (scRepliesUpdate List.tail cs) n) fun _ => rfl
  cases tl with
  | nil =>
    unfold unlinkScHead
    dsimp only
    exact write_reply_none_equiv w1.1 w1.2 (by rw [updK_kheap, Function.update_of_ne rsc]; exact hys)
      (by rw [updK_kheap, Function.update_of_ne rsc]; exact hyt) eyy
  | cons r' rs =>
    obtain ⟨hr'r, y's, hy's⟩ := hnxs r' rs rfl
    obtain ⟨-, y't, hy't⟩ := hnxt r' rs rfl
    have r'sc : r' ≠ sc := fun e => by rw [e, hcs] at hy's; cases hy's
    have es : replyAt (updK s sc (.schedContext (scRepliesUpdate List.tail cs) n)) r' = y's := by
      simp only [replyAt, updK_kheap, Function.update_of_ne r'sc, hy's]
    have et : replyAt (updK t sc (.schedContext (scRepliesUpdate List.tail cs) n)) r' = y't := by
      simp only [replyAt, updK_kheap, Function.update_of_ne r'sc, hy't]
    have w2 := write2_equiv w1.1 w1.2 r' (NonArch.reply { y's with replySc := some sc }) (NonArch.reply { y't with replySc := some sc })
      fun h => by
        have c := kheap_eq_of_obs hI hA h
        rw [hy's, hy't] at c
        simp only [Option.some.injEq, KernelObject.reply.injEq] at c
        rw [c]
    unfold unlinkScHead
    dsimp only
    rw [es, et]
    exact write_reply_none_equiv w2.1 w2.2 (by rw [updK_kheap, Function.update_of_ne hr'r.symm, updK_kheap, Function.update_of_ne rsc]; exact hys)
      (by rw [updK_kheap, Function.update_of_ne hr'r.symm, updK_kheap, Function.update_of_ne rsc]; exact hyt) eyy

end

end Fl4ProofsA64.P4
