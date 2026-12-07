/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a Call that donates its scheduling context** (`replyPush … canDonate = true`):
`bindScReply` (the context's reply stack gets the Reply object) then `schedContextDonate` (`ConfDonate`), then the receiver runs
(`ConfSendDonate`). The receiver is the Call's partner `d` with its Reply object `r` (`CallHead`).

**Scope preconditions ([S], fields of `DonCallHead`)**: `quiet` = `NoSwitch` (removal line not yet set); `ctx`'s non-sporadic context
(**removed by round 2 `ConfRefill`**); `ctx`'s **`FreshStack`**: the context's Reply stack is empty (a non-empty one rewrites the
head Reply object, which needs the reply-stack read rule and its policy edges; removal line not yet set). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem setReplySc_eq' {σ : State Unit} {p : ObjRef} {x : Reply} (v : Option ObjRef) (hk : σ.kheap p = some (.reply x)) :
    setReplyObjRef (Z := Unit) replyScUpdate p v σ = ({((), updK σ p (.reply { x with replySc := v }))}, False) := by
  show updateSkObjRef KernelObject.reply replyScUpdate p v σ = _
  unfold updateSkObjRef
  rw [nd_bind_one (getReply_eq hk)]
  exact setReply_eq _ hk

/-- `bindScReply sc r` on a context with an empty reply stack. -/
def bindStep (σ : State Unit) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : State Unit :=
  updK (updK σ sc (.schedContext { c with scReplies := [r] } n)) r (.reply { y with replySc := some sc })

theorem bindScReply_eq {σ : State Unit} {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hs : c.scReplies = []) (hy : σ.kheap r = some (.reply y)) :
    bindScReply (Z := Unit) sc r σ = ({((), bindStep σ sc r c n y)}, False) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc) σ = ({(c.scReplies, σ)}, False) := by
    unfold NonDet.liftM
    rw [nd_bind_one' (getSchedContext_eq' hsc)]
    rfl
  unfold bindScReply
  rw [nd_bind_one hl]
  dsimp only
  rw [hs]
  simp only [nd_pure_bind']
  refine (nd_bind_one (updateSchedContext_eq _ hsc) _).trans ?_
  have hy' : (updK σ sc (.schedContext (scRepliesUpdate (fun _ => [r]) c) n)).kheap r = some (.reply y) := by
    rw [updK_kheap, Function.update_of_ne rsc]; exact hy
  exact (setReplySc_eq' _ hy').trans rfl

theorem blockStep_noSwitch {σ : State Unit} (h : NoSwitch σ) (t : ObjRef) (x : Tcb) (ts : ThreadState) :
    NoSwitch (blockStep σ t x ts) := by
  intro a ha
  unfold blockStep at ha
  split_ifs at ha <;> first | exact h a ha | cases ha

theorem blockStep_cur (σ : State Unit) (t : ObjRef) (x : Tcb) (ts : ThreadState) : (blockStep σ t x ts).curThread = σ.curThread := by
  unfold blockStep
  split_ifs <;> rfl

/-! ### `replyPush` that donates -/

theorem replyPushStep_eq {u : State Unit} {p r : ObjRef} {x : Tcb} {y : Reply} (hp : u.kheap p = some (.tcb x))
    (hy : u.kheap r = some (.reply y)) :
    replyPushStep u p r = blockStep (updK u r (.reply { y with replyTcb := some p })) p x (.blockedOnReply r) := by
  have ex : tcbAt u p = x := by simp only [tcbAt, hp]
  have ey : replyAt u r = y := by simp only [replyAt, hy]
  unfold replyPushStep; rw [ex, ey]

/-- The heap after `replyPushStep`: the context, the Reply object, the caller and the callee. -/
theorem replyPushStep_k {u : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {x xd : Tcb} {y : Reply}
    (hp : u.kheap p = some (.tcb x)) (hd : u.kheap d = some (.tcb xd)) (hy : u.kheap r = some (.reply y))
    (hsc : u.kheap sc = some (.schedContext c n)) (pd : p ≠ d) :
    (replyPushStep u p r).kheap sc = some (.schedContext c n) ∧
      (replyPushStep u p r).kheap r = some (.reply { y with replyTcb := some p }) ∧
      (replyPushStep u p r).kheap p = some (.tcb { x with tcbState := .blockedOnReply r }) ∧
      (replyPushStep u p r).kheap d = some (.tcb xd) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have sp : sc ≠ p := fun e => by rw [e, hp] at hsc; cases hsc
  have sr : sc ≠ r := fun e => by rw [e, hy] at hsc; cases hsc
  rw [replyPushStep_eq hp hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockStep_kheap, Function.update_of_ne sp, updK_kheap, Function.update_of_ne sr]; exact hsc
  · rw [blockStep_kheap, Function.update_of_ne pr.symm, updK_kheap, Function.update_self]
  · rw [blockStep_kheap, Function.update_self]
  · rw [blockStep_kheap, Function.update_of_ne pd.symm, updK_kheap, Function.update_of_ne dr]; exact hd

/-- The heap after `bindStep`: the context's stack is `[r]`, the caller and callee are untouched. -/
theorem bindStep_k {u : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {y : Reply} {x xd : Tcb}
    (sr : sc ≠ r) (pr : p ≠ r) (sp : sc ≠ p) (dr : d ≠ r) (sd : sc ≠ d)
    (hp : u.kheap p = some (.tcb x)) (hd : u.kheap d = some (.tcb xd)) :
    (bindStep u sc r c n y).kheap sc = some (.schedContext { c with scReplies := [r] } n) ∧
      (bindStep u sc r c n y).kheap p = some (.tcb x) ∧ (bindStep u sc r c n y).kheap d = some (.tcb xd) := by
  unfold bindStep
  refine ⟨?_, ?_, ?_⟩
  · rw [updK_kheap, Function.update_of_ne sr, updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne pr, updK_kheap, Function.update_of_ne sp.symm]; exact hp
  · rw [updK_kheap, Function.update_of_ne dr, updK_kheap, Function.update_of_ne sd.symm]; exact hd

/-- The state after `replyPush p d r true` that donates the context `sc` (empty stack) of `p` to `d`; `xp`, `xd`, `y` the old TCBs and Reply. -/
def replyDonStep (σ : State Unit) (p d r sc : ObjRef) (c : SchedContext) (n : Nat) (xp xd : Tcb) (y : Reply) : State Unit :=
  donStep (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) sc d p { c with scReplies := [r] } n
    { xp with tcbState := .blockedOnReply r } xd

theorem replyPush_don_eq {σ : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hxp : xp.tcbSchedContext = some sc) (hd : σ.kheap d = some (.tcb xd))
    (hxd : xd.tcbSchedContext = none) (hy : σ.kheap r = some (.reply y)) (hsc : σ.kheap sc = some (.schedContext c n))
    (hcp : c.scTcb = some p) (hs : c.scReplies = []) (pd : p ≠ d) (hq : NoSwitch σ) :
    replyPush (Z := Unit) p d r true σ = ({((), replyDonStep σ p d r sc c n xp xd y)}, False) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have sp : sc ≠ p := fun e => by rw [e, hp] at hsc; cases hsc
  have sd : sc ≠ d := fun e => by rw [e, hd] at hsc; cases hsc
  have sr : sc ≠ r := fun e => by rw [e, hy] at hsc; cases hsc
  have k : (updK σ r (.reply { y with replyTcb := some p })).kheap p = some (.tcb xp) := by
    rw [updK_kheap, Function.update_of_ne pr, hp]
  have hS := replyPushStep_eq hp hy
  obtain ⟨k3sc, k3r, k3p, k3d⟩ := replyPushStep_k hp hd hy hsc pd
  have nq3 : NoSwitch (replyPushStep σ p r) := by
    rw [hS]; exact blockStep_noSwitch (σ := updK σ r (.reply { y with replyTcb := some p })) hq _ _ _
  have nq4 : NoSwitch (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) := nq3
  obtain ⟨ksc4, kp4, kd4⟩ := bindStep_k (c := c) (n := n) (y := { y with replyTcb := some p }) sr pr sp dr sd k3p k3d
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq hp), nd_bind_one (getTcbObjRef_eq hd), nd_bind_one (setReplyTcb_eq (some p) hy),
    nd_bind_one (setThreadState_block_eq (ts := .blockedOnReply r) k rfl), hxp, hxd]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩]
  rw [← hS]
  refine (nd_bind_one (bindScReply_eq k3sc hs k3r) _).trans ?_
  exact schedContextDonate_eq ksc4 hcp kp4 kd4 pd nq4

/-- **`replyDonStep` keeps the equivalences**: the caller `p` is readable; the Reply object, the context and the callee are written
with the same object when observed. -/
theorem replyDonStep_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {p d r sc : ObjRef} {cs ct : SchedContext} {n m : Nat} {xps xpt xds xdt : Tcb} {ys yt : Reply} (hp : aag.canRead p)
    (pd : p ≠ d) (hps : s.kheap p = some (.tcb xps)) (hpt : t.kheap p = some (.tcb xpt))
    (hds : s.kheap d = some (.tcb xds)) (hdt : t.kheap d = some (.tcb xdt))
    (hys : s.kheap r = some (.reply ys)) (hyt : t.kheap r = some (.reply yt))
    (hss : s.kheap sc = some (.schedContext cs n)) (hst : t.kheap sc = some (.schedContext ct m)) :
    ReadsEquiv aag (replyDonStep s p d r sc cs n xps xds ys) (replyDonStep t p d r sc ct m xpt xdt yt) ∧
      AffectsEquiv aag l (replyDonStep s p d r sc cs n xps xds ys) (replyDonStep t p d r sc ct m xpt xdt yt) := by
  have exp : xps = xpt := by
    have c := kheap_eq_of_obs hI hA (Or.inl hp)
    rw [hps, hpt] at c
    simpa using c
  subst exp
  have pr : p ≠ r := fun e => by rw [e, hys] at hps; cases hps
  have dr : d ≠ r := fun e => by rw [e, hys] at hds; cases hds
  have sp : sc ≠ p := fun e => by rw [e, hps] at hss; cases hss
  have sd : sc ≠ d := fun e => by rw [e, hds] at hss; cases hss
  have sr : sc ≠ r := fun e => by rw [e, hys] at hss; cases hss
  have W1 := write2_equiv hI hA r (NonArch.reply { ys with replyTcb := some p }) (NonArch.reply { yt with replyTcb := some p })
    fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hys, hyt] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have W2 : ReadsEquiv aag (replyPushStep s p r) (replyPushStep t p r) ∧ AffectsEquiv aag l (replyPushStep s p r) (replyPushStep t p r) := by
    rw [replyPushStep_eq hps hys, replyPushStep_eq hpt hyt]
    exact blockStep_equiv W1.1 W1.2 _ (by rw [updK_kheap, Function.update_of_ne pr]; exact hps)
      (by rw [updK_kheap, Function.update_of_ne pr]; exact hpt)
  have W3 := write2_equiv W2.1 W2.2 sc (NonArch.schedContext { cs with scReplies := [r] } n)
    (NonArch.schedContext { ct with scReplies := [r] } m) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hss, hst] at c
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at c
      obtain ⟨rfl, rfl⟩ := c
      rfl
  have W4 := write2_equiv W3.1 W3.2 r (NonArch.reply { { ys with replyTcb := some p } with replySc := some sc })
    (NonArch.reply { { yt with replyTcb := some p } with replySc := some sc }) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hys, hyt] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  obtain ⟨a1, a2, -, a4⟩ := replyPushStep_k (c := cs) (n := n) (xd := xds) hps hds hys hss pd
  obtain ⟨b1, b2, -, b4⟩ := replyPushStep_k (c := ct) (n := m) (xd := xdt) hpt hdt hyt hst pd
  obtain ⟨s1, s2, s3⟩ := bindStep_k (c := cs) (n := n) (y := { ys with replyTcb := some p }) sr pr sp dr sd
    (replyPushStep_k hps hds hys hss pd).2.2.1 a4
  obtain ⟨t1, t2, t3⟩ := bindStep_k (c := ct) (n := m) (y := { yt with replyTcb := some p }) sr pr sp dr sd
    (replyPushStep_k hpt hdt hyt hst pd).2.2.1 b4
  exact donStep_equiv W4.1 W4.2 hp s2 t2 s1 t1 s3 t3

end

end Fl4ProofsA64.P4
