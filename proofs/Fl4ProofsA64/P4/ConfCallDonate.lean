/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a Call that donates its scheduling context** (`replyPush … canDonate = true`):
`bindScReply` (the context's reply stack gets the Reply object) then `schedContextDonate` (`ConfDonate`), then the receiver runs
(`ConfSendDonate`). The receiver is the Call's partner `d` with its Reply object `r` (`CallHead`).

**Scope preconditions ([S], fields of `DonCallHead`)**: `quiet` = `NoSwitch` (removal line not yet set); `ctx`'s non-sporadic context
(**to be removed by `ConfRefill` (deferred, not yet written)**). **`FreshStack` is removed (C3d)**: the context's Reply stack may be non-empty
(`StackOk r c σ`: its head is another existing Reply object); `bindScReply` clears the old head's context link (`clearOld`), and the
equivalence needs the context readable (so both runs have the same stack: `replyDonStep_equiv`). No [J]/[P]/[W].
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

/-- The old stack of the context `c` is well-formed for pushing `r`: its head is another Reply object that exists in `σ`. -/
def StackOk (r : ObjRef) (c : SchedContext) (σ : State Unit) : Prop :=
  ∀ r0 rs, c.scReplies = r0 :: rs → r0 ≠ r ∧ ∃ y0, σ.kheap r0 = some (.reply y0)

/-- `bind_sc_reply`: the old head loses its context link. -/
def clearOld (σ : State Unit) (c : SchedContext) : State Unit :=
  match c.scReplies with
  | [] => σ
  | r0 :: _ => updK σ r0 (.reply { replyAt σ r0 with replySc := none })

/-- `bindScReply sc r`: the old head (if any) forgets the context, `r` is pushed and linked. -/
def bindStep (σ : State Unit) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : State Unit :=
  updK (updK (clearOld σ c) sc (.schedContext { c with scReplies := r :: c.scReplies } n)) r (.reply { y with replySc := some sc })

theorem clearOld_kheap {σ : State Unit} {c : SchedContext} {x : ObjRef} (hx : ∀ r0 rs, c.scReplies = r0 :: rs → x ≠ r0) :
    (clearOld σ c).kheap x = σ.kheap x := by
  unfold clearOld
  cases h : c.scReplies with
  | nil => rfl
  | cons r0 rs => dsimp only; rw [updK_kheap, Function.update_of_ne (hx r0 rs h)]

theorem bindScReply_eq {σ : State Unit} {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hs : StackOk r c σ) (hy : σ.kheap r = some (.reply y)) :
    bindScReply (Z := Unit) sc r σ = ({((), bindStep σ sc r c n y)}, False) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc) σ = ({(c.scReplies, σ)}, False) := by
    unfold NonDet.liftM
    rw [nd_bind_one' (getSchedContext_eq' hsc)]
    rfl
  unfold bindScReply
  rw [nd_bind_one hl]
  unfold bindStep clearOld
  cases hc : c.scReplies with
  | nil =>
    simp only [nd_pure_bind']
    refine (nd_bind_one (updateSchedContext_eq _ hsc) _).trans ?_
    have hy' : (updK σ sc (.schedContext (scRepliesUpdate (fun _ => r :: c.scReplies) c) n)).kheap r = some (.reply y) := by
      rw [updK_kheap, Function.update_of_ne rsc]; exact hy
    rw [hc] at hy'
    exact (setReplySc_eq' _ hy').trans rfl
  | cons r0 rs =>
    obtain ⟨r0r, y0, hy0⟩ := hs r0 rs hc
    have r0sc : r0 ≠ sc := fun e => by rw [e, hsc] at hy0; cases hy0
    have hy0' : replyAt σ r0 = y0 := by simp only [replyAt, hy0]
    simp only [nd_pure_bind']
    rw [nd_bind_one (setReplySc_eq' none hy0)]
    have hsc1 : (updK σ r0 (.reply { y0 with replySc := none })).kheap sc = some (.schedContext c n) := by
      rw [updK_kheap, Function.update_of_ne r0sc.symm]; exact hsc
    refine (nd_bind_one (updateSchedContext_eq _ hsc1) _).trans ?_
    have hy' : (updK (updK σ r0 (.reply { y0 with replySc := none })) sc
        (.schedContext (scRepliesUpdate (fun _ => r :: c.scReplies) c) n)).kheap r = some (.reply y) := by
      rw [updK_kheap, Function.update_of_ne rsc, updK_kheap, Function.update_of_ne r0r.symm]; exact hy
    rw [hc] at hy'
    rw [hy0']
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

theorem clearOld_sa (σ : State Unit) (c : SchedContext) :
    (clearOld σ c).schedulerAction = σ.schedulerAction ∧ (clearOld σ c).curThread = σ.curThread := by
  unfold clearOld
  cases c.scReplies <;> exact ⟨rfl, rfl⟩

theorem bindStep_noSwitch {σ : State Unit} (h : NoSwitch σ) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) :
    NoSwitch (bindStep σ sc r c n y) := fun a ha => by
  have e : (bindStep σ sc r c n y).schedulerAction = σ.schedulerAction := (clearOld_sa σ c).1
  rw [e] at ha
  exact h a ha

theorem bindStep_cur (σ : State Unit) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) :
    (bindStep σ sc r c n y).curThread = σ.curThread := (clearOld_sa σ c).2

theorem StackOk.pushed {r : ObjRef} {c : SchedContext} {σ : State Unit} (hs : StackOk r c σ) {p : ObjRef} {x : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb x)) (hy : σ.kheap r = some (.reply y)) : StackOk r c (replyPushStep σ p r) := by
  intro r0 rs h
  obtain ⟨r0r, y0, hy0⟩ := hs r0 rs h
  have r0p : r0 ≠ p := fun e => by rw [e, hp] at hy0; cases hy0
  refine ⟨r0r, y0, ?_⟩
  rw [replyPushStep_eq hp hy, blockStep_kheap, Function.update_of_ne r0p, updK_kheap, Function.update_of_ne r0r]
  exact hy0

/-- The heap after `bindStep`: the context's stack gains `r`, the caller and callee are untouched. -/
theorem bindStep_k {u : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {y : Reply} {x xd : Tcb}
    (sr : sc ≠ r) (pr : p ≠ r) (sp : sc ≠ p) (dr : d ≠ r) (sd : sc ≠ d)
    (hn : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, u.kheap r0 = some (.reply y0))
    (hp : u.kheap p = some (.tcb x)) (hd : u.kheap d = some (.tcb xd)) :
    (bindStep u sc r c n y).kheap sc = some (.schedContext { c with scReplies := r :: c.scReplies } n) ∧
      (bindStep u sc r c n y).kheap p = some (.tcb x) ∧ (bindStep u sc r c n y).kheap d = some (.tcb xd) := by
  unfold bindStep
  refine ⟨?_, ?_, ?_⟩
  · rw [updK_kheap, Function.update_of_ne sr, updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne pr, updK_kheap, Function.update_of_ne sp.symm,
      clearOld_kheap (fun r0 rs h e => by obtain ⟨y0, hy0⟩ := hn r0 rs h; rw [← e, hp] at hy0; cases hy0)]
    exact hp
  · rw [updK_kheap, Function.update_of_ne dr, updK_kheap, Function.update_of_ne sd.symm,
      clearOld_kheap (fun r0 rs h e => by obtain ⟨y0, hy0⟩ := hn r0 rs h; rw [← e, hd] at hy0; cases hy0)]
    exact hd

/-- The state after `replyPush p d r true` that donates the context `sc` of `p` to `d`; `xp`, `xd`, `y` the old TCBs and Reply. -/
def replyDonStep (σ : State Unit) (p d r sc : ObjRef) (c : SchedContext) (n : Nat) (xp xd : Tcb) (y : Reply) : State Unit :=
  donStep (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) sc d p { c with scReplies := r :: c.scReplies } n
    { xp with tcbState := .blockedOnReply r } xd

theorem replyPush_don_eq {σ : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hxp : xp.tcbSchedContext = some sc) (hd : σ.kheap d = some (.tcb xd))
    (hxd : xd.tcbSchedContext = none) (hy : σ.kheap r = some (.reply y)) (hsc : σ.kheap sc = some (.schedContext c n))
    (hcp : c.scTcb = some p) (hs : StackOk r c σ) (pd : p ≠ d) (hq : NoSwitch σ) :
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
  have nq4 : NoSwitch (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) := bindStep_noSwitch nq3 _ _ _ _ _
  obtain ⟨ksc4, kp4, kd4⟩ := bindStep_k (c := c) (n := n) (y := { y with replyTcb := some p }) sr pr sp dr sd
    (fun r0 rs h => (hs.pushed hp hy r0 rs h).2) k3p k3d
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq hp), nd_bind_one (getTcbObjRef_eq hd), nd_bind_one (setReplyTcb_eq (some p) hy),
    nd_bind_one (setThreadState_block_eq (ts := .blockedOnReply r) k rfl), hxp, hxd]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩]
  rw [← hS]
  refine (nd_bind_one (bindScReply_eq k3sc (hs.pushed hp hy) k3r) _).trans ?_
  exact schedContextDonate_eq ksc4 hcp kp4 kd4 pd nq4

/-- `clear_old` keeps the equivalences when the context (hence its stack) is the same in both runs. -/
theorem clearOld_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {c : SchedContext} (hs : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, s.kheap r0 = some (.reply y0))
    (ht : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, t.kheap r0 = some (.reply y0)) :
    ReadsEquiv aag (clearOld s c) (clearOld t c) ∧ AffectsEquiv aag l (clearOld s c) (clearOld t c) := by
  unfold clearOld
  cases h : c.scReplies with
  | nil => exact ⟨hI, hA⟩
  | cons r0 rs =>
    obtain ⟨ys, hys⟩ := hs r0 rs h
    obtain ⟨yt, hyt⟩ := ht r0 rs h
    dsimp only
    have es : replyAt s r0 = ys := by simp only [replyAt, hys]
    have et : replyAt t r0 = yt := by simp only [replyAt, hyt]
    rw [es, et]
    exact write2_equiv hI hA r0 (NonArch.reply { ys with replySc := none }) (NonArch.reply { yt with replySc := none })
      fun hh => by
        have e := kheap_eq_of_obs hI hA hh
        rw [hys, hyt] at e
        simp only [Option.some.injEq, KernelObject.reply.injEq] at e
        rw [e]

/-- **`replyDonStep` keeps the equivalences**: the caller `p` and the context `sc` are readable (so both runs have the same stack); the
Reply object and the callee are written with the same object when observed. -/
theorem replyDonStep_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {p d r sc : ObjRef} {cs ct : SchedContext} {n m : Nat} {xps xpt xds xdt : Tcb} {ys yt : Reply} (hp : aag.canRead p)
    (hscr : aag.canRead sc)
    (pd : p ≠ d) (hps : s.kheap p = some (.tcb xps)) (hpt : t.kheap p = some (.tcb xpt))
    (hds : s.kheap d = some (.tcb xds)) (hdt : t.kheap d = some (.tcb xdt))
    (hys : s.kheap r = some (.reply ys)) (hyt : t.kheap r = some (.reply yt))
    (hss : s.kheap sc = some (.schedContext cs n)) (hst : t.kheap sc = some (.schedContext ct m))
    (hks : StackOk r cs s) (hkt : StackOk r ct t) :
    ReadsEquiv aag (replyDonStep s p d r sc cs n xps xds ys) (replyDonStep t p d r sc ct m xpt xdt yt) ∧
      AffectsEquiv aag l (replyDonStep s p d r sc cs n xps xds ys) (replyDonStep t p d r sc ct m xpt xdt yt) := by
  have exp : xps = xpt := by
    have c := kheap_eq_of_obs hI hA (Or.inl hp)
    rw [hps, hpt] at c
    simpa using c
  subst exp
  have ecs : cs = ct ∧ n = m := by
    have e := kheap_eq_of_obs hI hA (Or.inl hscr : aag.canRead sc ∨ aag.canAffect l sc)
    rw [hss, hst] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    exact e
  obtain ⟨rfl, rfl⟩ := ecs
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
  have Wc := clearOld_equiv W2.1 W2.2 (fun r0 rs h => (hks.pushed hps hys r0 rs h).2) (fun r0 rs h => (hkt.pushed hpt hyt r0 rs h).2)
  have W3 := write2_equiv Wc.1 Wc.2 sc (NonArch.schedContext { cs with scReplies := r :: cs.scReplies } n)
    (NonArch.schedContext { cs with scReplies := r :: cs.scReplies } n) fun _ => rfl
  have W4 := write2_equiv W3.1 W3.2 r (NonArch.reply { { ys with replyTcb := some p } with replySc := some sc })
    (NonArch.reply { { yt with replyTcb := some p } with replySc := some sc }) fun h => by
      have c := kheap_eq_of_obs hI hA h
      have e : ys = yt := by simpa [hys, hyt] using c
      rw [e]
  obtain ⟨a1, a2, -, a4⟩ := replyPushStep_k (c := cs) (n := n) (xd := xds) hps hds hys hss pd
  obtain ⟨b1, b2, -, b4⟩ := replyPushStep_k (c := cs) (n := n) (xd := xdt) hpt hdt hyt hst pd
  obtain ⟨s1, s2, s3⟩ := bindStep_k (c := cs) (n := n) (y := { ys with replyTcb := some p }) sr pr sp dr sd
    (fun r0 rs h => (hks.pushed hps hys r0 rs h).2) (replyPushStep_k hps hds hys hss pd).2.2.1 a4
  obtain ⟨t1, t2, t3⟩ := bindStep_k (c := cs) (n := n) (y := { yt with replyTcb := some p }) sr pr sp dr sd
    (fun r0 rs h => (hkt.pushed hpt hyt r0 rs h).2) (replyPushStep_k hpt hdt hyt hst pd).2.2.1 b4
  exact donStep_equiv W4.1 W4.2 hp s2 t2 s1 t1 s3 t3

theorem replyDonStep_other {σ : State Unit} {p d r sc x : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hx : x ≠ p) (hxd : x ≠ d) (hxr : x ≠ r) (hxs : x ≠ sc) (hcl : ∀ r0 rs, c.scReplies = r0 :: rs → x ≠ r0) :
    (replyDonStep σ p d r sc c n xp xd y).kheap x = σ.kheap x := by
  unfold replyDonStep donStep bindStep
  rw [updK_kheap, Function.update_of_ne hxd, updK_kheap, Function.update_of_ne hxs, donMid_kheap, Function.update_of_ne hx,
    updK_kheap, Function.update_of_ne hxr, updK_kheap, Function.update_of_ne hxs, clearOld_kheap hcl]
  unfold replyPushStep
  rw [blockStep_kheap, Function.update_of_ne hx, updK_kheap, Function.update_of_ne hxr]

/-! ### The donating Call -/

/-- `CallHead`, the sender `p` owns the context `sc` (not sporadic, empty reply stack); the receiver is not the current thread. -/
structure DonCallHead (p e d r : ObjRef) (grant : Bool) (sc : ObjRef) (σ : State Unit) : Prop extends CallHead p e d r grant σ where
  owns : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some p ∧ c.scSporadic = false ∧ StackOk r c σ
  quiet : NoSwitch σ
  dcur : d ≠ σ.curThread

/-- The state after the donating Call. -/
def callDonStep (σ : State Unit) (p e d r : ObjRef) (badge : Badge) (sc : ObjRef) : State Unit :=
  let σ2 := unlinkStep (xferStep σ p e d badge) d r
  runSwStep (replyDonStep σ2 p d r sc (scAt σ2 sc).1 (scAt σ2 sc).2 (tcbAt σ2 p) (tcbAt σ2 d) (replyAt σ2 r)) d
    { tcbAt σ2 d with tcbSchedContext := some sc }

theorem unl_other {σ : State Unit} {d r y : ObjRef} (hd : y ≠ d) (hr : y ≠ r) :
    (unlinkStep σ d r).kheap y = σ.kheap y := by
  unfold unlinkStep; rw [blockStep_kheap, Function.update_of_ne hd, updK_kheap, Function.update_of_ne hr]

/-- The heap facts of the donating Call after the unlink, and its outcome in terms of them. -/
theorem callDon_facts {p e d r sc : ObjRef} {cg : Bool} {σ : State Unit} (h : DonCallHead p e d r cg sc σ) (badge : Badge) :
    ∃ c n xp xd y, (unlinkStep (xferStep σ p e d badge) d r).kheap sc = some (.schedContext c n) ∧ c.scTcb = some p ∧
      c.scSporadic = false ∧ StackOk r c (unlinkStep (xferStep σ p e d badge) d r) ∧
      (unlinkStep (xferStep σ p e d badge) d r).kheap p = some (.tcb xp) ∧
      xp.tcbSchedContext = some sc ∧ xp.tcbFault = none ∧ (unlinkStep (xferStep σ p e d badge) d r).kheap d = some (.tcb xd) ∧
      xd.tcbSchedContext = none ∧ (unlinkStep (xferStep σ p e d badge) d r).kheap r = some (.reply y) ∧
      callDonStep σ p e d r badge sc = runSwStep (replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y) d
        { xd with tcbSchedContext := some sc } := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hcp, hsp, hs⟩ := h.ctx
  obtain ⟨-, xs, xr1, hks, hkr1, hf, -⟩ := h.xfer
  have pd : p ≠ d := h.xfer.1
  have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
  obtain ⟨x2, hx2, -, hsc2⟩ := ha.dest
  obtain ⟨x, y, hxd, hyr, rd⟩ := call_side h.toCallHead badge
  rw [hx2] at hxd
  have hxx := KernelObject.tcb.inj (Option.some.inj hxd)
  subst hxx
  have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have sd : sc ≠ d := fun c => by rw [c, hkr1] at hsc; cases hsc
  have se : sc ≠ e := fun c => by rw [c, hq] at hsc; cases hsc
  have hp1 : (xferStep σ p e d badge).kheap p = some (.tcb xs) := (ha.rest p pd pe).trans hks
  have hsc1 : (xferStep σ p e d badge).kheap sc = some (.schedContext c n) := (ha.rest sc sd se).trans hsc
  have rp : r ≠ p := fun c => by rw [c, hp1] at hyr; cases hyr
  have sr : sc ≠ r := fun c => by rw [c, hyr] at hsc1; cases hsc1
  have hp2 : (unlinkStep (xferStep σ p e d badge) d r).kheap p = some (.tcb xs) := (unl_other pd rp.symm).trans hp1
  have hsc2' : (unlinkStep (xferStep σ p e d badge) d r).kheap sc = some (.schedContext c n) := (unl_other sd sr).trans hsc1
  have et : tcbAt (xferStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have er : replyAt (xferStep σ p e d badge) r = y := by simp only [replyAt, hyr]
  have hd2 : (unlinkStep (xferStep σ p e d badge) d r).kheap d = some (.tcb { x2 with tcbState := .inactive }) := by
    unfold unlinkStep; rw [blockStep_kheap, Function.update_self, et]
  have hy2 : (unlinkStep (xferStep σ p e d badge) d r).kheap r = some (.reply { y with replyTcb := none }) := by
    unfold unlinkStep; rw [blockStep_kheap, Function.update_of_ne rd, updK_kheap, Function.update_self, er]
  have hsU : StackOk r c (unlinkStep (xferStep σ p e d badge) d r) := fun r0 rs h0 => by
    obtain ⟨r0r, y0, hy0⟩ := hs r0 rs h0
    refine ⟨r0r, y0, ?_⟩
    have r0d : r0 ≠ d := fun e' => by rw [e', hkr1] at hy0; cases hy0
    have r0e : r0 ≠ e := fun e' => by rw [e', hq] at hy0; cases hy0
    rw [unl_other r0d r0r, ha.rest r0 r0d r0e]; exact hy0
  refine ⟨c, n, xs, { x2 with tcbState := .inactive }, { y with replyTcb := none }, hsc2', hcp, hsp, hsU, hp2, h.owns xs hks, hf,
    hd2, hsc2, hy2, ?_⟩
  have e1 : tcbAt (unlinkStep (xferStep σ p e d badge) d r) p = xs := by simp only [tcbAt, hp2]
  have e2 : tcbAt (unlinkStep (xferStep σ p e d badge) d r) d = { x2 with tcbState := .inactive } := by simp only [tcbAt, hd2]
  have e3 : replyAt (unlinkStep (xferStep σ p e d badge) d r) r = { y with replyTcb := none } := by simp only [replyAt, hy2]
  simp only [callDonStep, scAt_eq hsc2', e1, e2, e3]

theorem sendIpc_calldon_out {p e d r sc : ObjRef} {cg : Bool} {σ : State Unit} (h : DonCallHead p e d r cg sc σ)
    (cgr : Bool) (hg : cg = true ∨ cgr = true) (block : Bool) (badge : Badge) :
    sendIpc (Z := Unit) block true badge cg cgr true p e σ = ({((), callDonStep σ p e d r badge sc)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, -, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨hul, -, -⟩ := call_facts h.toCallHead badge
  obtain ⟨c, n, xp, xd, y, hsc2, hcp, hsp, hs, hp2, hxp, hxf, hd2, hxd, hy2, es⟩ := callDon_facts h badge
  have pd : p ≠ d := h.xfer.1
  have sd : sc ≠ d := fun e' => by rw [e', hd2] at hsc2; cases hsc2
  have hq1 : NoSwitch (unlinkStep (xferStep σ p e d badge) d r) := by
    unfold unlinkStep
    exact blockStep_noSwitch (σ := updK (xferStep σ p e d badge) r (.reply { replyAt (xferStep σ p e d badge) r with replyTcb := none })) h.quiet _ _ _
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by rw [getTcbObjRef_eq hd2, hxd]
  have fp : threadGet (Z := Unit) Tcb.tcbFault p (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by rw [← hxf]; exact threadGet_eq _ hp2
  have push := replyPush_don_eq hp2 hxp hd2 hxd hy2 hsc2 hcp hs pd hq1
  have kd : (replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y).kheap d =
      some (.tcb { xd with tcbSchedContext := some sc }) := donStep_kd _ _ _ _ _ _ _ _
  have ksc : (replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y).kheap sc =
      some (.schedContext { { c with scReplies := r :: c.scReplies } with scTcb := some d } n) := by
    unfold replyDonStep donStep bindStep
    rw [updK_kheap, Function.update_of_ne sd, updK_kheap, Function.update_self]
  have nq3 : NoSwitch (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) := by
    rw [replyPushStep_eq hp2 hy2]
    exact blockStep_noSwitch (σ := updK (unlinkStep (xferStep σ p e d badge) d r) r (.reply { y with replyTcb := some p })) hq1 _ _ _
  have nq : NoSwitch (replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y) :=
    donMid_noSwitch (σ := bindStep (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) sc r c n { y with replyTcb := some p })
      (bindStep_noSwitch nq3 _ _ _ _ _) p _
  have dc : d ≠ (replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y).curThread := by
    show d ≠ (donMid (bindStep (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r) sc r c n _) p _).curThread
    rw [donMid_cur, bindStep_cur]
    show d ≠ (replyPushStep (unlinkStep (xferStep σ p e d badge) d r) p r).curThread
    rw [replyPushStep_eq hp2 hy2, blockStep_cur]
    show d ≠ (unlinkStep (xferStep σ p e d badge) d r).curThread
    unfold unlinkStep
    rw [blockStep_cur]
    exact h.dcur
  have run := runSw_out (c := { { c with scReplies := r :: c.scReplies } with scTcb := some d }) kd dc rfl ksc hsp nq
  rw [es]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := Unit) d r') (some r)
    (xferStep σ p e d badge) = ({((), unlinkStep (xferStep σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one fp]
  rw [if_pos (Or.inl trivial), if_pos ⟨hg, Option.some_ne_none r⟩]
  rw [nd_bind_one (show replyPush (Z := Unit) p d (the (some r)) true (unlinkStep (xferStep σ p e d badge) d r) =
    ({((), replyDonStep (unlinkStep (xferStep σ p e d badge) d r) p d r sc c n xp xd y)}, False) from push)]
  exact run

/-- **A Call that donates its scheduling context to a waiting receiver respects reads** (registers only, receiver linked to its
Reply object, no scheduling context; `NoSwitch`, non-sporadic context; the context `sc` is readable, so both runs have the same reply stack). -/
theorem sendIpc_calldon_reads_respects (aag : PASA L) (l : L) (p e d r sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (block : Bool) (badge : Badge) (cg cgr : Bool) (hg : cg = true ∨ cgr = true) :
    ReadsRespects aag l (DonCallHead p e d r cg sc) (sendIpc block true badge cg cgr true p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => callDonStep σ p e d r badge sc)
    (fun σ h => congrArg Prod.fst (sendIpc_calldon_out h cgr hg block badge)) (fun s t hI hA hs ht => ?_)
  have u := call_unlink_equiv badge hI hA hp hs.toCallHead ht.toCallHead
  obtain ⟨c, n, xp, xd, y, hsc, -, -, hks, hp2, -, -, hd2, -, hy2, es⟩ := callDon_facts hs badge
  obtain ⟨c', n', xp', xd', y', hsc', -, -, hkt, hp2', -, -, hd2', -, hy2', et⟩ := callDon_facts ht badge
  rw [es, et]
  have R := replyDonStep_equiv u.1 u.2 hp hscr hs.toCallHead.xfer.1 hp2 hp2' hd2 hd2' hy2 hy2' hsc hsc' hks hkt
  exact runSw_equiv R.1 R.2 hd (donStep_kd _ _ _ _ _ _ _ _) (donStep_kd _ _ _ _ _ _ _ _)

end

end Fl4ProofsA64.P4
