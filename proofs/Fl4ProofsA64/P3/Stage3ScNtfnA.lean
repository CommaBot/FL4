/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **SchedContext Bind / UnbindObject of a notification at the record**.

* **`scNtfnLink_refKA`**, **`SchedValidA.refKA`**: the SC–notification link step (`scNtfnLinkStA`) is a `RefK` step,
  and `SchedValidA` survives every `RefK` step.
* **`JStage3A.scNtfnLink_stepA`**: `bind_ntfn` of an unlinked SC and notification (`b = true`), or `unbind_ntfn` of a
  linked pair (`b = false`), keeps the record (`of_ipcStepA`).
* **`JSyscallA.scBindNtfnA`** / **`JSyscallA.scUnbindNtfnA`**: `decode_invocation` on a SchedContext cap with the
  Bind / UnbindObject label and a notification cap at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall). The decode succeeds (`he`, `hn`, `hn'`); the `Err` returns are not lifted.
New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3TcbF0A
import Fl4ProofsA64.P3.DelNtfnUnlinkA
import Fl4ProofsA64.P3.DelNtfnEntA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.ScDecodeOpA
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.ScIdleA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The SC–notification link step is a `RefK` step. -/
theorem scNtfnLink_refKA {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat} {xn : Notification}
    (hs : σ.kheap p = some (.schedContext xs ns)) (hn : σ.kheap q = some (.notification xn)) (b : Bool) :
    RefK σ (scNtfnLinkStA σ p q xs ns xn b) := by
  have hpq : p ≠ q := fun e => by rw [e] at hs; rw [hs] at hn; cases hn
  refine ⟨rfl, fun r => ?_, fun hr y n g => ?_⟩
  swap
  · change (refillHd y).rTime ≤ σ.curTime
    by_cases e1 : idleScPtr = p
    · have g' : (scNtfnLinkStA σ p q xs ns xn b).kheap idleScPtr = some (.schedContext y n) := g
      unfold scNtfnLinkStA at g'
      rw [e1] at g'
      simp only [updKSc_kheap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at g'
      obtain ⟨rfl, rfl⟩ := g'
      exact hr xs ns (by rw [e1]; exact hs)
    · by_cases e2 : idleScPtr = q
      · have g' : (scNtfnLinkStA σ p q xs ns xn b).kheap idleScPtr = some (.schedContext y n) := g
        unfold scNtfnLinkStA at g'
        rw [e2] at g'
        simp only [updKSc_kheap, Function.update_of_ne (Ne.symm hpq), Function.update_self] at g'
        cases g'
      · have g' : (scNtfnLinkStA σ p q xs ns xn b).kheap idleScPtr = some (.schedContext y n) := g
        unfold scNtfnLinkStA at g'
        simp only [updKSc_kheap, Function.update_of_ne e1, Function.update_of_ne e2] at g'
        exact hr y n g'
  unfold scNtfnLinkStA
  simp only [updKSc_kheap, Function.update_apply]
  by_cases h1 : r = p
  · subst h1
    rw [if_pos rfl, hs]
    exact .sc _ _ _ ⟨rfl, rfl, rfl, id⟩
  · rw [if_neg h1]
    by_cases h2 : r = q
    · subst h2
      rw [if_pos rfl, hn]
      exact .ntfn _ _
    · rw [if_neg h2]
      exact .same _

/-- `SchedValidA` across a `RefK` step (states, SCs of TCBs and SC budgets kept). -/
theorem SchedValidA.refKA {σ σ' : State Unit} (h : SchedValidA σ) (R : RefK σ σ') : SchedValidA σ' := by
  have e := R.1
  have hq : σ'.readyQueues = σ.readyQueues := by rw [e]
  have hr : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have ha : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  have hc : σ'.curThread = σ.curThread := by rw [e]
  have hi : σ'.idleThread = σ.idleThread := by rw [e]
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, hy, hact⟩ => by
    obtain ⟨y', hy', E⟩ := (R.2.1 p).scF hy
    refine ⟨y', k, hy', ?_⟩
    simp only [scActive] at hact ⊢
    rw [E.2.2.1]
    exact hact
  have hf : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧
      x'.tcbSchedContext = x.tcbSchedContext := fun t x hx => by
    obtain ⟨y, hy, E⟩ := (R.2.1 t).tcbF hx
    exact ⟨y, hy, E.2.1⟩
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x' sc e1 e2 e3 => ?_, fun t ht => ?_⟩
  · rw [hq] at hm
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.rq d p t hm
    obtain ⟨x', e', es'⟩ := hf t x e
    exact ⟨⟨x', sc, e', es'.trans es, act _ a⟩, by rw [hr]; exact n⟩
  · rw [ha] at e1
    rw [hc, hi] at e2
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.act e1 e2
    obtain ⟨x', e', es'⟩ := hf _ x e
    rw [hc, hr]
    exact ⟨⟨x', sc, e', es'.trans es, act _ a⟩, n⟩
  · obtain ⟨x, e, E⟩ := (R.2.1 t).tcbB e1
    exact act _ (h.blk t x sc e (E.1 ▸ e2) (E.2.1 ▸ e3))
  · rw [hr] at ht
    obtain ⟨x, sc, e, es, a⟩ := h.rls t ht
    obtain ⟨x', e', es'⟩ := hf t x e
    exact ⟨x', sc, e', es'.trans es, act _ a⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The FL4 program of the link step. -/
def scLinkProgA (st : machine.Store S) (s : S) (sc p : U64) (b : Bool) : Result S :=
  if b then schedcontext.bind_ntfn st s sc p else schedcontext.unbind_ntfn st s sc

/-- The spec program of the link step. -/
def scLinkSpecA (sc p : ObjRef) (b : Bool) : SMonad Unit Unit :=
  if b then schedContextBindNtfn sc p else schedContextUnbindNtfn sc

set_option maxHeartbeats 4000000 in
/-- **The SC–notification link step at the record** (module docstring). -/
theorem JStage3A.scNtfnLink_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {sc p : U64} (hc : sc ∈ Z.C) (hpN : p ∈ N) (b : Bool) (hni : b = true → NotIdleScA m (scNameA m sc))
    (hw : if b then L.mem s (nScSc p) = 0#u64 ∧ L.mem s (scWA sc 40#u64) = 0#u64
      else L.mem s (scWA sc 40#u64) = p) :
    ∃ s' σ', scLinkProgA st s sc p b = ok s' ∧
      scLinkSpecA (scNameA m sc) (specPtr p) b σ = ({((), σ')}, False) ∧
      (∃ xs ns xn, σ.kheap (scNameA m sc) = some (.schedContext xs ns) ∧ σ.kheap (specPtr p) = some (.notification xn) ∧
        σ' = scNtfnLinkStA σ (scNameA m sc) (specPtr p) xs ns xn b) ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ' m →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s' a σ' m) := by
  have T := J.toTA sact nsw
  have hP := J.iplaced
  have hcH : sc ∈ H.scs := by rw [J.scs]; exact hc
  have hpH : p ∈ H.ntfns := J.utIpc.ntfn p hpN
  have sc0 : sc ≠ 0#u64 := J.scNZ sc hc
  have p0 : p ≠ 0#u64 := J.sr.place.nz p _ (J.ipcPlace.notification p hpN)
  have hna := hP.n.ntfn p hpN
  have eS : nScSc p = Notif.nScA p := rfl
  have aN : Aligned (nScSc p) := by
    rw [eS, Notif.nScA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
  have vN : (nScSc p).val = p.val + 32 := by
    rw [eS, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  have hout : ¬ SReadA st Z m s σ (nScSc p) := T.nScSc_offReadA hpN
  obtain ⟨xs, ns, hks, hxs⟩ := J.sr.scr.sc sc hc
  obtain ⟨xn, hkn, hrel⟩ := J.ntfn.ntfn p hpN
  have h40 := hxs.hdr (K := 40#u64) (by simp) (by simp)
  have obj40 : ScObjA sc ns (scWA sc 40#u64) := hxs.in_obj h40.2
  have mw40 : MWrA (st := st) Z m σ s (scWA sc 40#u64) := mwr_scObj hc hks obj40
  have f40 : ScFootA Z.C m σ (scWA sc 40#u64) := ⟨sc, hc, xs, ns, hks, obj40⟩
  have e40 : scNtfnA sc = scWA sc 40#u64 := by unfold scNtfnA scWA layout.sc.NTFN; rfl
  have hpq : specPtr p ≠ scNameA m sc := by intro e; rw [e, hks] at hkn; cases hkn
  set nv : U64 := if b then sc else 0#u64 with hnv
  set sv : U64 := if b then p else 0#u64 with hsv
  set s' := L.wr (L.wr s (nScSc p) nv) (scWA sc 40#u64) sv with hs'
  set σ' := scNtfnLinkStA σ (scNameA m sc) (specPtr p) xs ns xn b with hσ'
  -- the program, the spec step, the scheduler relation and `BlkOK`
  have hsc0 : L.mem s (nScSc p) ≠ 0#u64 → L.mem s (nScSc p) = sc := by
    cases b
    · intro h0
      have hw' : L.mem s (scNtfnA sc) = p := e40 ▸ hw
      have := T.blkA.2.2.1.2.2.bs.sn sc hcH sc0 (by rw [hw']; exact p0)
      rw [hw'] at this
      exact this
    · intro h0; exact absurd hw.1 h0
  have prog : scLinkProgA st s sc p b = ok s' := by
    unfold scLinkProgA
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold schedcontext.unbind_ntfn
      rw [eq_of_spec_fd (P1.obj.Sc.is_null.spec sc), bind_ok, decide_eq_false sc0, if_neg Bool.false_ne_true,
        eq_of_spec_fd (obj.Sc.ntfn.valA (L := L) s sc), bind_ok, hw, show (p != 0#u64) = true from bne_iff_ne.2 p0,
        if_pos rfl, eq_of_spec_fd (obj.Ntfn.set_sc.wr (st := st) s p 0#u64), bind_ok,
        eq_of_spec_fd (obj.Sc.set_ntfn.wr (st := st) _ sc 0#u64), e40]
      rfl
    · simp only [↓reduceIte]
      unfold schedcontext.bind_ntfn
      rw [eq_of_spec_fd (obj.Ntfn.set_sc.wr (st := st) s p sc), bind_ok,
        eq_of_spec_fd (obj.Sc.set_ntfn.wr (st := st) _ sc p), e40]
      rfl
  have spec : scLinkSpecA (scNameA m sc) (specPtr p) b σ = ({((), σ')}, False) := by
    unfold scLinkSpecA
    cases b
    · have hn : xs.scNtfn = some (specPtr p) := by rw [hxs.ntfn, hw, optRefS_ne p0]
      exact schedContextUnbindNtfn_someA hks hkn hn
    · exact schedContextBindNtfn_eqA hks hkn
  have SR : SchedSRA st Z m κ s' σ' := by
    cases b
    · obtain ⟨s2, e2, σ2, hsp, sr, -, -⟩ := exists_of_specA (sc_unbind_ntfn_someA J.sr hc sc0 p0 aN hout hw hkn)
      have e2' : s2 = s' := by
        have := prog
        unfold scLinkProgA at this
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [e2] at this
        exact ok_inj_ff this
      have eσ : σ2 = σ' := by
        have := hsp.symm.trans spec
        have h1 : ((), σ2) ∈ ({((), σ')} : Set (Unit × State Unit)) := by rw [← (Prod.mk.inj this).1]; exact rfl
        exact (Prod.mk.inj h1).2
      rw [← e2', ← eσ]
      exact sr
    · obtain ⟨s2, e2, σ2, hsp, sr, -, -⟩ := exists_of_specA (sc_bind_ntfnA J.sr hc sc0 p0 aN hout (hni rfl) hkn)
      have e2' : s2 = s' := by
        have := prog
        unfold scLinkProgA at this
        simp only [↓reduceIte] at this
        rw [e2] at this
        exact ok_inj_ff this
      have eσ : σ2 = σ' := by
        have := hsp.symm.trans spec
        have h1 : ((), σ2) ∈ ({((), σ')} : Set (Unit × State Unit)) := by rw [← (Prod.mk.inj this).1]; exact rfl
        exact (Prod.mk.inj h1).2
      rw [← e2', ← eσ]
      exact sr
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have hb := BXI.blk J.sys.ent.bxi
    have h := prog
    unfold scLinkProgA at h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have q := schedcontext.unbind_ntfn.blk (st := st) s sc hb (fun _ => hcH)
      rw [h, WP.spec_ok] at q
      exact q.1
    · simp only [↓reduceIte] at h
      have q := schedcontext.bind_ntfn.blk (st := st) s sc p hb hcH sc0 hpH hw.1 (e40 ▸ hw.2)
      rw [h, WP.spec_ok] at q
      exact q
  refine ⟨s', σ', prog, spec, ⟨xs, ns, xn, hks, hkn, rfl⟩, blk', fun sysl symL userOK j7 => ?_⟩
  -- the footprint
  have w12 : WritesIn st s s' (fun c => c = nScSc p ∨ c = scWA sc 40#u64) :=
    ((writesIn_wr aN).trans (writesIn_wr h40.1)).mono fun _ h => h
  have off : ∀ c : U64, Aligned c → c ≠ nScSc p → c ≠ scWA sc 40#u64 → L.mem s' c = L.mem s c :=
    fun c hc' n1 n2 => w12.mem_eq hc' fun h => h.elim n1 n2
  have thOff : ∀ q k, Z.th q = some k → (scWA sc 40#u64).val < q.val ∨ q.val + k.size ≤ (scWA sc 40#u64).val :=
    fun q k hq => J.sr.scp.th_out f40 hq
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K k1 k2
    have hua : TcbAddr u := J.sr.core.tcbs u hu
    have hv := Notif.tfield_val hua k1
    refine off _ (field_aligned hua k1 k2) (fun e => ?_) (fun e => ?_)
    · have := congrArg UScalar.val e
      rw [hv, vN] at this
      have := hP.n.disj p hpN u hu
      omega
    · have h := thOff u .tcb ((J.sr.thT u).2 hu)
      rw [← e, hv] at h
      have sz : ObjKindA.size .tcb = 4096 := rfl
      omega
  have bnd : L.mem s' (Notif.nBoundA p) = L.mem s (Notif.nBoundA p) := by
    have f := Notif.foot_bound hP.n hpN
    refine off _ f.1 (fun e => ?_) (fun e => ?_)
    · have := congrArg UScalar.val e
      rw [vN, Notif.nBoundA_eq, Notif.nfield_val hna (by simp)] at this
      simp at this
    · have h := thOff p _ (J.ipcPlace.notification p hpN)
      have v := Notif.nfield_val hna (K := 24#u64) (by simp)
      rw [← e, Notif.nBoundA_eq, v] at h
      simp only [ObjKindA.size] at h
      simp at h
  have offN : ∀ c, Notif.NFoot N Z.T c → c ≠ scWA sc 40#u64 := by
    intro c hb e
    rcases hb with ⟨q, hq, h1, h2⟩ | ⟨t, ht, h⟩
    · have := thOff q _ (J.ipcPlace.notification q hq)
      rw [← e] at this
      simp only [ObjKindA.size] at this
      omega
    · have hta := hP.n.tcb t ht
      have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => Notif.tfield_val hta hK
      have rng : t.val ≤ c.val ∧ c.val < t.val + 4096 := by
        rcases h with h | h | h | h | h | h <;> rw [h]
        · rw [stA_eq, v _ (by simp)]; simp
        · rw [Notif.tBlockA_eq, v _ (by simp)]; simp
        · rw [Notif.badgeRegA_eq, v _ (by simp)]; simp
        · rw [Notif.prioA_eq', v _ (by simp)]; simp
        · rw [Notif.nextEp_eq, v _ (by simp)]; simp
        · rw [Notif.prevEp_eq, v _ (by simp)]; simp
      have := thOff t .tcb ((J.sr.thT t).2 ht)
      rw [← e] at this
      have sz : ObjKindA.size .tcb = 4096 := rfl
      omega
  -- the spec state
  set x' : Notification := { xn with ntfnSc := if b then some (scNameA m sc) else none } with hx'
  set σm := updKSc σ (specPtr p) (.notification x') with hσm
  have eσ2 : σ' = updKSc σm (scNameA m sc) (.schedContext { xs with scNtfn := if b then some (specPtr p) else none } ns) :=
    rfl
  have ksm : σm.kheap (scNameA m sc) = some (.schedContext xs ns) := by
    rw [hσm, updKSc_kheap, Function.update_of_ne hpq.symm]; exact hks
  have key : ∀ q, σ'.kheap q =
      if q = scNameA m sc then some (.schedContext { xs with scNtfn := if b then some (specPtr p) else none } ns)
      else if q = specPtr p then some (.notification x') else σ.kheap q := by
    intro q
    simp only [hσ', scNtfnLinkStA, updKSc_kheap, Function.update_apply, hx']
  have keepO : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → (∀ z, o ≠ .notification z) →
      σ'.kheap q = some o := fun q o h n1 n2 => by
    rw [key, if_neg (fun e => by rw [e, hks] at h; exact n1 xs ns (Option.some.inj h).symm),
      if_neg (fun e => by rw [e, hkn] at h; exact n2 xn (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → (∀ z, o ≠ .notification z) →
      σ.kheap q = some o := fun q o h n1 n2 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _ _)
    · split at h
      · exact absurd (Option.some.inj h).symm (n2 _)
      · exact h
  -- the relations
  have R1 : NtfnStateRel N Z.T (L.mem s') σm := by
    refine NtfnStateRel.relinkA J.ntfn hP.n hpN (x' := x') hkn rfl (fun c hb f _ ne => off c hb (fun e => ne (e.trans eS))
      (offN c f)) (by rw [bnd]; exact hrel.bound) (by rw [bnd]; exact hrel.bound_mem) ?_
    have hm : L.mem s' (Notif.nScA p) = nv := by
      rw [← eS]
      have : L.mem s' (nScSc p) = L.mem (L.wr s (nScSc p) nv) (nScSc p) := by
        refine (writesIn_wr (s := L.wr s (nScSc p) nv) (v := sv) h40.1).mem_eq aN fun e => ?_
        exact hout (e ▸ Or.inr (Or.inr (Or.inr (Or.inr f40))))
      rw [this, L.mem_wr_same aN]
    rw [hm, hx']
    cases b
    · simp [hnv, Notif.optRef_zero]
    · simp only [↓reduceIte, hnv]
      rw [Notif.optRef_ne sc0, scNameA_eq_of_notIdle (hni rfl)]
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    rw [eσ2]
    exact R1.frame hP.n (fun _ _ _ => rfl) (ntfnKView_updA ksm (fun _ e => by cases e) (fun _ e => by cases e))
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    have k1 : Endp.KView σ σm := endpKView_updA hkn (fun _ e => by cases e) (fun _ e => by cases e)
      (fun _ e => by cases e)
    have k2 : Endp.KView σm σ' := by
      rw [eσ2]
      exact endpKView_updA ksm (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    have k : Endp.KView σ σ' := by
      refine ⟨fun q x h => k2.1 q x (k1.1 q x h), fun q x h => ?_, fun q x h => ?_, k2.2.2.2.trans k1.2.2.2⟩
      · obtain ⟨y, hy, e⟩ := k1.2.1 q x h
        obtain ⟨z, hz, f⟩ := k2.2.1 q y hy
        exact ⟨z, hz, f.trans e⟩
      · obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := k1.2.2.1 q x h
        obtain ⟨z, hz, f1, f2, f3, f4, f5⟩ := k2.2.2.1 q y hy
        exact ⟨z, hz, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5⟩
    refine J.ep.frameX hP.e (fun c hb f => off c hb (fun e => ?_) (fun e => ?_)) k
    · exact nw_not_efoot hP hpN (a := c) (by rw [e, vN]; omega) (by rw [e, vN]; omega) f.1
    · exact endpFootOffWrite J.sr.toSchedSRN J.ipcPlace f.1 (e ▸ mw40)
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ?_)
      (fun r _ x h => ⟨x, backO _ _ h (fun _ _ e => by cases e) (fun _ e => by cases e), rfl⟩)
    · have dis := hP.nr p hpN r hr
      have hro := thOff r _ (J.ipcPlace.reply r hr)
      simp only [ObjKindA.size] at hro
      have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
        intro O hO
        have hv : (wa r O).val = r.val + O.val := by
          rw [wa_valm]; exact Nat.mod_eq_of_lt (by have := hP.e.rep r hr; omega)
        refine off _ (by have := hP.e.rep r hr; unfold Aligned; rw [hv]; omega) (fun e => ?_) (fun e => ?_)
        · have := congrArg UScalar.val e; rw [hv, vN] at this; omega
        · rw [e] at hv; omega
      exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
    · rw [key] at *
      split
      · rename_i e
        rw [e, hks] at h
        cases h
        exact ⟨_, _, rfl, rfl⟩
      · split
        · rename_i _ e
          rw [e, hkn] at h
          cases h
        · exact ⟨z, k, h, rfl⟩
  have K : IpcKeepA σ σ' := by
    refine ⟨fun q z h => ⟨z, keepO q _ h (fun _ _ e => by cases e) (fun _ e => by cases e), rfl, rfl, rfl, rfl,
      rfl⟩, fun q z k h => ?_, fun q z k h => ?_⟩
    · rw [key]
      split
      · rename_i e
        rw [e, hks] at h
        cases h
        exact ⟨_, _, rfl, rfl⟩
      · split
        · rename_i _ e
          rw [e, hkn] at h
          cases h
        · exact ⟨z, k, h, rfl⟩
    · rw [key] at h
      split at h
      · rename_i e
        cases h
        exact ⟨xs, ns, e ▸ hks, rfl⟩
      · split at h
        · cases h
        · exact ⟨z, k, h, rfl⟩
  have RK : RefK σ σ' := scNtfnLink_refKA hks hkn b
  have LI := LoopInvA.refK ⟨J.sinv, J.sidle, sact⟩ RK
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw u hu 3672#u64 (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    have tb : ∀ u ∈ Z.T, L.mem s' (tBlockA u) = L.mem s (tBlockA u) := fun u hu => by
      rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp)
    refine ⟨fun u hu w h e hb => ?_, fun u hu w h q hb => ?_⟩
    · have hz := backO _ _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
      obtain ⟨c, o, ho, hm⟩ := J.blkQ.ep u hu w hz e hb
      exact ⟨by rw [tb u hu]; exact c, o, keepO _ _ ho (fun _ _ e => by cases e) (fun _ e => by cases e), hm⟩
    · have hz := backO _ _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
      obtain ⟨c, o, l, ho, hl, hm⟩ := J.blkQ.ntfn u hu w hz q hb
      refine ⟨by rw [tb u hu]; exact c, ?_⟩
      by_cases e : q = specPtr p
      · subst e
        rw [hkn] at ho
        cases ho
        exact ⟨x', l, by rw [key, if_neg hpq, if_pos rfl], hl, hm⟩
      · have e' : q ≠ scNameA m sc := fun e2 => by rw [e2, hks] at ho; cases ho
        exact ⟨o, l, by rw [key, if_neg e', if_neg e]; exact ho, hl, hm⟩
  have F : SchedFrameA σ σ' := by
    have f1 : SchedFrameA σ σm := SchedFrameA.upd_simple hkn (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
      (fun _ _ e => by cases e)
    have f2 : SchedFrameA σm σ' := by rw [eσ2]; exact SchedFrameA.upd_sc ksm
    exact PreO.trans f1 f2
  have wr : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w12.mono fun c h => by
    rcases h with e | e
    · rw [e]; exact nScSc_stepNA hpN hna.fits
    · rw [e]; exact Or.inl (Or.inl mw40)
  refine ⟨Z.Q, Z.R, ?_⟩
  have Qk : QKeepA σ σ' := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.schedContext xs ns, by rw [e]; exact hks, QObjA.ofSc fun hr => ⟨hr, id⟩⟩
    · split at h
      · rename_i e
        cases h
        exact ⟨.notification xn, by rw [e]; exact hkn, QObjA.ofNtfn (List.Sublist.refl _)⟩
      · exact ⟨o, h, QObjA.refl o⟩
  exact J.of_ipcStepA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wr F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 SR ep ntfn reply K
    (fun u hu O h h8 => tw u hu O (by omega) h8) LI.sinv LI.sidle rv blkQ (J.schedValid.refKA RK)

/-- The entry facts shared by the two SC arms: restart, the SC and notification, the quiet stall, the two link words
moved across the caller's Restart. -/
theorem JSyscallA.scLinkEntryA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot sc sz p badge : U64} {send recv : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv))) :
    ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread xc .restart)}, False) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread xc .restart) m ∧
      SActA (stUpdA σ σ.curThread xc .restart) ∧
      (∀ u, (stUpdA σ σ.curThread xc .restart).schedulerAction ≠ .switchThread u) ∧
      sc ∈ Z.C ∧ p ∈ N ∧ scNameA m sc = specPtr sc ∧ NotIdleScA m (scNameA m sc) ∧
      obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) ∧
      (if L.mem s (scTcbA sc) != 0#u64 then smp.remote_tcb_stall st ar s a (L.mem s (scTcbA sc)) else ok (s, a)) =
        ok (s, a) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (nScSc p) = L.mem s (nScSc p) ∧
      L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scWA sc 40#u64) = L.mem s (scWA sc 40#u64) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  have hc : sc ∈ Z.C := by rw [← J.scs]; exact hcH
  have hpN : p ∈ N := by
    have q := schedcontext.extra_cap.slot (J.decPreA hslot hext) (WritesIn.refl s _)
    rw [he, WP.spec_ok] at q
    obtain ⟨x, hx, hx0, hxc, -⟩ := q _ rfl
    exact J.ipcHeapCov.ntfn p ((T0.capTy x (hext x hx hx0)).2.1 p badge send recv hxc)
  have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
  have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
  have hni : NotIdleScA m (scNameA m sc) := by
    rw [hname]
    refine ⟨J.sr.sch.scOff sc hc hci, fun c hcN => ?_⟩
    have hcc : m.curCore = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (T0.curCore_lt hCs) h1)
    have hc1 : c = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hcN h1)
    have e : c = m.curCore := hc1.trans hcc.symm
    rw [e]
    exact hci
  have htSc : obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) := eq_of_spec_fd (P1.obj.Sc.tcb.spec s sc)
  have hstall : (if L.mem s (scTcbA sc) != 0#u64 then smp.remote_tcb_stall st ar s a (L.mem s (scTcbA sc))
      else ok (s, a)) = ok (s, a) := by
    by_cases h0 : L.mem s (scTcbA sc) = 0#u64
    · rw [h0]; rfl
    · have ht : L.mem s (scTcbA sc) ∈ Z.T := by rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH h0
      rw [if_pos (bne_iff_ne.2 h0)]
      exact T0.stall_singleA hCs h1 ht
  have hct : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hct (by simp) (by simp)
  have vS : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, Notif.tfield_val hct (by decide : (3328#u64 : U64).val < 4096)]; rfl
  have hna := J.iplaced.n.ntfn p hpN
  have aN : Aligned (nScSc p) := by
    rw [show nScSc p = Notif.nScA p from rfl, Notif.nScA_eq]; exact Notif.nfield_aligned hna (by simp) (by simp)
  have vN : (nScSc p).val = p.val + 32 := by
    rw [show nScSc p = Notif.nScA p from rfl, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  obtain ⟨xs, ns, hks, hxs⟩ := J.sr.scr.sc sc hc
  have h40 := hxs.hdr (K := 40#u64) (by simp) (by simp)
  have f40 : ScFootA Z.C m σ (scWA sc 40#u64) := ⟨sc, hc, xs, ns, hks, hxs.in_obj h40.2⟩
  have sact1 : SActA (stUpdA σ σ.curThread xc .restart) :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [stUpdA, setObjA, Function.update_self],
      Or.inr (Or.inl rfl)⟩⟩
  refine ⟨xc, hkc, hst, hsp, J1, sact1, fun u h => J.noSwitch u h, hc, hpN, hname, hni, htSc, hstall, ?_, ?_⟩
  · refine mem_wr_ne' aS aN fun e => ?_
    have := congrArg UScalar.val e
    rw [vS, vN] at this
    have := J.iplaced.n.disj p hpN (L.curW s) J.sr.curT
    have a1 : (L.curW s).val % 4096 = 0 := hct.align
    omega
  · refine mem_wr_ne' aS h40.1 fun e => ?_
    have h := J.sr.scp.th_out f40 ((J.sr.thT _).2 J.sr.curT)
    rw [← e, vS] at h
    have sz : ObjKindA.size .tcb = 4096 := rfl
    omega

set_option maxHeartbeats 2000000 in
/-- **SchedContext Bind of a notification at a syscall entry** (module docstring). -/
theorem JSyscallA.scBindNtfnA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextBind)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
    (hn : obj.Sc.ntfn st sc s = ok 0#u64) (hn' : obj.Ntfn.sc st p s = ok 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextBind (specPtr sc)
        (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, hkc, hst, hsp, J1, sact1, nsw1, hc, hpN, hname, hni, htSc, hstall, eN, e40⟩ :=
    J.scLinkEntryA hCs h1 hslot hcov hcap hext he
  have w1 : L.mem s (nScSc p) = 0#u64 := by
    have h := eq_of_spec_fd (ntfn_sc_specSc (L := L) s p)
    rw [hn'] at h
    exact (ok_inj_ff h).symm
  have w2 : L.mem s (scWA sc 40#u64) = 0#u64 := by
    have h := eq_of_spec_fd (obj.Sc.ntfn.valA (L := L) s sc)
    rw [hn] at h
    exact (ok_inj_ff h).symm
  obtain ⟨s', σ', prog, spec, EE, -, K⟩ := J1.scNtfnLink_stepA sact1 nsw1 hc hpN true (fun _ => hni)
    (by simp only [↓reduceIte]; exact ⟨eN.trans w1, e40.trans w2⟩)
  unfold scLinkProgA at prog
  unfold scLinkSpecA at spec
  simp only [↓reduceIte] at prog spec
  rw [hname] at spec
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s', a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      sc_decode_bind_ntfn_eqA htSc hstall (cur_thread_ok s) he hn hn', hst, bind_ok, prog, bind_ok]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ' m
  obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
  obtain ⟨xs0, ns0, xn0, hks0, hkn0, hσ'⟩ := EE
  refine ⟨xc, _, σ', s', hkc, rfl, hsp, ?_, hdec, Q, Rl, J2, (by rw [hσ']; exact Sched.BodyEndA.ofScNtfn J hkc hks0 hkn0)⟩
  change (do schedContextBindNtfn (Z := Unit) (specPtr sc) (specPtr p); pure ([] : List Data)) _ = _
  rw [nd_bind_oneSc spec]
  rfl

set_option maxHeartbeats 2000000 in
/-- **SchedContext UnbindObject of its notification at a syscall entry** (module docstring). -/
theorem JSyscallA.scUnbindNtfnA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextUnbindObject)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
    (hn : obj.Sc.ntfn st sc s = ok p) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (specPtr sc)
        (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, hkc, hst, hsp, J1, sact1, nsw1, hc, hpN, hname, hni, htSc, hstall, -, e40⟩ :=
    J.scLinkEntryA hCs h1 hslot hcov hcap hext he
  have w2 : L.mem s (scWA sc 40#u64) = p := by
    have h := eq_of_spec_fd (obj.Sc.ntfn.valA (L := L) s sc)
    rw [hn] at h
    exact (ok_inj_ff h).symm
  obtain ⟨s', σ', prog, spec, EE, -, K⟩ := J1.scNtfnLink_stepA sact1 nsw1 hc hpN false (fun h => by cases h)
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact e40.trans w2)
  unfold scLinkProgA at prog
  unfold scLinkSpecA at spec
  simp only [Bool.false_eq_true, ↓reduceIte] at prog spec
  rw [hname] at spec
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s', a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      sc_decode_unbind_object_ntfn_eqA htSc hstall (cur_thread_ok s) he hn, hst, bind_ok, prog, bind_ok]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ' m
  obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
  obtain ⟨xs0, ns0, xn0, hks0, hkn0, hσ'⟩ := EE
  refine ⟨xc, _, σ', s', hkc, rfl, hsp, ?_, hdec, Q, Rl, J2, (by rw [hσ']; exact Sched.BodyEndA.ofScNtfn J hkc hks0 hkn0)⟩
  change (do schedContextUnbindNtfn (Z := Unit) (specPtr sc); pure ([] : List Data)) _ = _
  rw [nd_bind_oneSc spec]
  rfl

end

end

end Fl4ProofsA64.P3
