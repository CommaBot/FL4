/-
P4 (DESIGN.md §9), confidentiality **C4 witness W1: a CNode `move` between two slots of the subject's CNode** (decode side `ConfDecodeCNode`, execution side
`ConfInvCNodeMove`).

The states are `jS (fMv o)`: the subject's thread `1` has the CNode `4` as CSpace root, the CNode `4` holds the endpoint cap `capU` in slot `[false]` and `nullCap` in `[true]`
(`csF`), the runs differ in the hidden notification `0`. The invocation is `moveCall capU (4,[false]) (4,[true])`:
* **decode**: `decodeCnodeInvocation_sim` applies to the pair (its premises hold: the invoked cap and the extra cap are the CNode root of the subject's thread,
  held in the thread's own slot): the decoder behaves identically in the two runs. The decoded *value* is not computed here (declared: it would need the concrete
  `resolveAddressBits` of the 64-bit cptr; `moveCall` is given as the invocation, as `performInvocation` receives it).
* **execute**: `capMove` has an outcome in both runs (`capMove_mem_of`: the two `setCap`s of E2's `capMove_decomp`, run forwards), both outcomes are `PasRefined`
  (`WitSt` of the post-state), `ReadsEquiv`, `AffectsEquiv` (`capMove_rr`) and different (the hidden notification still differs).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCNodeMove
import Fl4ProofsA64.P4.ConfDecodeCNode
import Fl4ProofsA64.P4.ConfWitUnwrap
import Fl4ProofsA64.P4.ConfWitOut
import Fl4ProofsA64.P4.ConfWitVar
import Fl4ProofsA64.P4.ConfWitLab

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- **`capMove` run forwards**: from the two `setCap`s to its outcome (E2's `capMove_decomp` is the converse). -/
theorem capMove_mem_of {σ s1 s2 : State Unit} {newCap : Cap} {src dest : CslotPtr}
    (h1 : ((), s1) ∈ ((setCap newCap dest : SMonad Unit Unit) σ).1) (h2 : ((), s2) ∈ ((setCap .nullCap src : SMonad Unit Unit) s1).1) :
    ((), mvS s2 src dest) ∈ ((capMove newCap src dest : SMonad Unit Unit) σ).1 := by
  unfold capMove
  refine mem_bindA.2 ⟨((), s1), h1, mem_bindA.2 ⟨((), s2), h2, ?_⟩⟩
  refine mem_bindA.2 ⟨(s2.cdt src, s2), rfl, mem_bindA.2 ⟨(s2.cdt dest, s2), rfl, mem_bindA.2 ⟨(s2.cdt, s2), rfl,
    mem_bindA.2 ⟨(s2.cdt src, s2), rfl, mem_bindA.2 ⟨(_, s2), rfl, ?_⟩⟩⟩⟩⟩
  refine mem_bindA.2 ⟨_, mem_bindA.2 ⟨(s2, s2), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨_, doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨(_, _), rfl, ?_⟩
  refine mem_bindA.2 ⟨_, mem_bindA.2 ⟨(_, _), rfl, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨(_, _), rfl, rfl⟩


/-! ### The states -/

def tM : Tcb := { tcbF .running none with tcbCtable := .cnodeCap 4 1 gU }

theorem tM_wit : WitTcb tM :=
  { c1 := Or.inr ⟨4, 1, gU, rfl, by decide⟩, c2 := rfl, c3 := Or.inl rfl, c4 := rfl, c5 := rfl, c6 := rfl, c7 := rfl,
    sc := (fun _ h => nomatch h), vcpu := rfl, run := rfl, dom := rfl, st := stAuth_none (Or.inl rfl),
    rr := fun _ _ _ h => (nomatch h), bn := fun _ h => (nomatch h), buf := by simp [tM, tcbF, defaultTcb] }

/-- The base family with the CNode `4` as the subject thread's CSpace root. -/
def fMv (o : Notification) : WFam := { fBase o with t1 := tM }

theorem fMv_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fMv o) :=
  { n0 := ho, n6 := rfl, t1 := tM_wit, t5 := wt_inact, rp := rfl, rpt := fun _ h => (nomatch h) }

def srcM : CslotPtr := (4, [false])
def destM : CslotPtr := (4, [true])

/-- The CNode after the move: `capU` in `[true]`, `nullCap` in `[false]`. -/
def cs1 : CnodeContents := Function.update csF [true] (some capU)
def csM : CnodeContents := Function.update cs1 [false] (some .nullCap)

theorem cs1_wf : wellFormedCnodeN 1 cs1 := wf_updA capU csF_wf rfl

def mvS1 (o : Notification) : State Unit :=
  { jS (fMv o) with kheap := Function.update (jS (fMv o)).kheap 4 (some (.cnode 1 cs1)) }

def mvS2 (o : Notification) : State Unit :=
  { mvS1 o with kheap := Function.update (mvS1 o).kheap 4 (some (.cnode 1 csM)) }

/-- The state after the move. -/
def mvPost (o : Notification) : State Unit := mvS (mvS2 o) srcM destM

theorem mv_mem (o : Notification) :
    ((), mvPost o) ∈ ((capMove capU srcM destM : SMonad Unit Unit) (jS (fMv o))).1 := by
  have k4 : (jS (fMv o)).kheap 4 = some (.cnode 1 csF) := by simp [jS_kheap, jK]
  have h1 := setCap_cnode_memA (σ := jS (fMv o)) (p := 4) (idx := [true]) capU k4 csF_wf rfl
  have k4' : (mvS1 o).kheap 4 = some (.cnode 1 cs1) := by simp [mvS1]
  have h2 := setCap_cnode_memA (σ := mvS1 o) (p := 4) (idx := [false]) .nullCap k4' cs1_wf rfl
  exact capMove_mem_of (s1 := mvS1 o) (s2 := mvS2 o) h1 h2

theorem cdtMv_none (src dest : CslotPtr) : cdtMv (fun _ => none) src dest = fun _ => none := by
  funext r
  simp only [cdtMv, Function.update_apply]
  split_ifs <;> simp_all

theorem mvPost_witSt (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (mvPost o) := by
  have S := jS_witSt (fMv_ok o (ntfn_ok ho))
  have hO : WitObj 4 (.cnode 1 csM) := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, csM, rfl, by decide, fun l c hc => ?_⟩))))
    simp only [csM, cs1, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inl rfl)
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc)
  exact (S.upd 4 hO).of_eq (σ' := mvPost o) (by
      simp [mvPost, mvS, mvS2, mvS1, updK, Function.update_idem]) (by
      simp [mvPost, mvS, mvS2, mvS1, updK, jS, cdtMv_none]) rfl rfl

theorem mvPost_k0 (o : Notification) : (mvPost o).kheap 0 = some (.notification o) := by
  simp [mvPost, mvS, mvS2, mvS1, jS_kheap, jK, fMv, fBase, Function.update_of_ne]

/-- **W1** (one-label policy): the move of the endpoint cap from `[false]` to `[true]` of the subject's CNode, in two runs that differ in the hidden notification `0`. -/
theorem move_witness :
    PasRefined (wAag gF ExL.lo) (jS (fMv nIdle)) ∧ PasRefined (wAag gF ExL.lo) (jS (fMv nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (jS (fMv nIdle)) (jS (fMv nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (jS (fMv nIdle)) (jS (fMv nAct)) ∧
    jS (fMv nIdle) ≠ jS (fMv nAct) ∧
    ((), mvPost nIdle) ∈ ((capMove capU srcM destM : SMonad Unit Unit) (jS (fMv nIdle))).1 ∧
    ((), mvPost nAct) ∈ ((capMove capU srcM destM : SMonad Unit Unit) (jS (fMv nAct))).1 ∧
    PasRefined (wAag gF ExL.lo) (mvPost nIdle) ∧ PasRefined (wAag gF ExL.lo) (mvPost nAct) ∧
    ReadsEquiv (wAag gF ExL.lo) (mvPost nIdle) (mvPost nAct) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (mvPost nIdle) (mvPost nAct) ∧
    mvPost nIdle ≠ mvPost nAct := by
  obtain ⟨hR, hA, hne⟩ := jS_pair (fMv nIdle) (o := nIdle) (o' := nAct) pair_ne
  have rr := capMove_rr (wAag gF ExL.lo) ExL.lo hR hA (newCap := capU) (src := srcM) (dest := destM)
    (lo_owned (by decide) |> canRead_of_owned) (lo_owned (by decide) |> canRead_of_owned) rfl (mv_mem nIdle) (mv_mem nAct)
  refine ⟨wit_refined (jS_witSt (fMv_ok nIdle (ntfn_ok (Or.inl rfl)))), wit_refined (jS_witSt (fMv_ok nAct (ntfn_ok (Or.inr rfl)))),
    hR, hA, hne, mv_mem nIdle, mv_mem nAct, wit_refined (mvPost_witSt nIdle (Or.inl rfl)), wit_refined (mvPost_witSt nAct (Or.inr rfl)),
    rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp only [mvPost_k0] at this
  exact pair_ne (by simpa using this)

/-- **The decoder applies to the pair**: `decodeCnodeInvocation` of the subject's CNode root and the extra cap (the same root, held in the thread's own slot) behaves
identically in the two runs, for every label and argument list. -/
theorem move_decode (label : Data) (args : List Data) :
    NdSimE (decodeCnodeInvocation label args (.cnodeCap 4 1 gU) [.cnodeCap 4 1 gU] : SEMonad Unit CnodeInvocation)
      (jS (fMv nIdle)) (jS (fMv nAct)) := by
  obtain ⟨hR, hA, -⟩ := jS_pair (fMv nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hex : ∀ c ∈ [Cap.cnodeCap 4 1 gU], ∃ ptr : CslotPtr, (wAag gF ExL.lo).objAbs ptr.1 = (wAag gF ExL.lo).subject ∧
      capsOfState (jS (fMv nIdle)) ptr = some c := by
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨(1, tcbCnodeIndex 0), lo_owned (by decide), by
      simp [capsOfState, jS_kheap, jK, fMv, tM, capOf, tcbCnodeMap_ctableB]⟩
  exact decodeCnodeInvocation_sim (wAag gF ExL.lo) ExL.lo (jS_refined (fMv_ok nIdle (ntfn_ok (Or.inl rfl))))
    (jS_refined (fMv_ok nAct (ntfn_ok (Or.inr rfl)))) hR hA label args
    (fun o r g h => by cases h; exact lo_owned (by decide)) hex


/-! ### The two-label policy: the moved cap names an endpoint of another label -/

theorem tiM {Q : Auth → Prop} : TI Q 1 tM := ⟨fun o a m => by simp [tM, tcbF, tcbStToAuth] at m, fun _ => rfl, Or.inr ⟨rfl, 1, gU, rfl⟩⟩

theorem tiInact {Q : Auth → Prop} : TI Q 5 (tcbF .inactive none) := ⟨fun o a m => by simp [tcbF, tcbStToAuth] at m, fun _ => rfl, Or.inl rfl⟩

theorem fMv_good {Q : Auth → Prop} (o : Notification) : Good Q (jS (fMv o)) :=
  jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) tiM tiInact

/-- Replacing a CNode by one whose endpoint caps have no `Grant` keeps `Good`. -/
theorem Good.upd_cn {Q : Auth → Prop} {σ : State Unit} (G : Good Q σ) {p : ObjRef} {n : Nat} {cs' : CnodeContents} (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hc : ∀ l e b R, cs' l = some (.endpointCap e b R) → Rights.allowGrant ∉ R) : Good Q (updK σ p (.cnode n cs')) where
  nrr := fun t x ep r pl hk => G.nrr t x ep r pl (by
    rw [updK_kheap] at hk
    by_cases e : t = p
    · subst e; rw [Function.update_self] at hk; cases hk
    · rwa [Function.update_of_ne e] at hk)
  tcb := fun t x hk => G.tcb t x (by
    rw [updK_kheap] at hk
    by_cases e : t = p
    · subst e; rw [Function.update_self] at hk; cases hk
    · rwa [Function.update_of_ne e] at hk)
  q2 := by rw [updK_kheap, Function.update_of_ne (Ne.symm hp2)]; exact G.q2
  t5 := by rw [updK_kheap, Function.update_of_ne (Ne.symm hp5)]; exact G.t5
  cn := fun p' n' cs'' l e b R hk hc' => by
    rw [updK_kheap] at hk
    by_cases e' : p' = p
    · subst e'; rw [Function.update_self] at hk; cases hk; exact hc l e b R hc'
    · rw [Function.update_of_ne e'] at hk; exact G.cn p' n' cs'' l e b R hk hc'

theorem mvPost_good {Q : Auth → Prop} (o : Notification) : Good Q (mvPost o) := by
  have G := (fMv_good (Q := Q) o).upd_cn (p := 4) (n := 1) (cs' := csM) (by decide) (by decide) (fun l e b R h => by
    simp only [csM, cs1, Function.update_apply, csF] at h
    split_ifs at h
    all_goals first | (cases h; done) | (cases h; simp [rwF]))
  exact G.congr (by simp [mvPost, mvS, mvS2, mvS1, updK, Function.update_idem])

/-- **W1, cross-label**: the same move under the two-label policy `aag3` (the endpoint `2` the cap names has the label `mid`, the hidden notification `0` is `hi`). -/
theorem move_witness3 :
    PasRefined aag3 (jS (fMv nIdle)) ∧ PasRefined aag3 (jS (fMv nAct)) ∧
    ReadsEquiv aag3 (jS (fMv nIdle)) (jS (fMv nAct)) ∧ AffectsEquiv aag3 Lb3.lo (jS (fMv nIdle)) (jS (fMv nAct)) ∧
    jS (fMv nIdle) ≠ jS (fMv nAct) ∧
    ((), mvPost nIdle) ∈ ((capMove capU srcM destM : SMonad Unit Unit) (jS (fMv nIdle))).1 ∧
    ((), mvPost nAct) ∈ ((capMove capU srcM destM : SMonad Unit Unit) (jS (fMv nAct))).1 ∧
    PasRefined aag3 (mvPost nIdle) ∧ PasRefined aag3 (mvPost nAct) ∧
    ReadsEquiv aag3 (mvPost nIdle) (mvPost nAct) ∧ AffectsEquiv aag3 Lb3.lo (mvPost nIdle) (mvPost nAct) ∧
    mvPost nIdle ≠ mvPost nAct := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen aag3 Lb3.lo rfl A3.hidden (fMv nIdle) (o := nIdle) (o' := nAct) pair_ne
  have h4 : aag3.canRead 4 := canRead_of_owned (by simp [aagB])
  have rr := capMove_rr aag3 Lb3.lo hR hA (newCap := capU) (src := srcM) (dest := destM) h4 h4 rfl (mv_mem nIdle) (mv_mem nAct)
  refine ⟨A3.refined _ (jS_witSt (fMv_ok nIdle (ntfn_ok (Or.inl rfl)))) (fMv_good nIdle),
    A3.refined _ (jS_witSt (fMv_ok nAct (ntfn_ok (Or.inr rfl)))) (fMv_good nAct), hR, hA, hne, mv_mem nIdle, mv_mem nAct,
    A3.refined _ (mvPost_witSt nIdle (Or.inl rfl)) (mvPost_good nIdle), A3.refined _ (mvPost_witSt nAct (Or.inr rfl)) (mvPost_good nAct),
    rr.1, rr.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp only [mvPost_k0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
