/-
P3 (aarch64, A64-P3 Stage 3, scbind): **SchedContext Unbind** at the record and at a syscall entry.

* `scUnbind_specA`: the spec's three steps keep `SchedValidA`, the current thread's TCB (it is not the SC's) and the
  current SC's budget (`BKeepA`).
* **`JStage3A.scUnbindA`**: `unbind_all_tcbs; unbind_ntfn; unbind_reply` refines the three steps and keeps the record;
  the SC's reply stack becomes empty (`JStage3TA.scUnb_schedA` then `JStage3TA.rec_scEndA`).
* **`JSyscallA.scUnbindArmA`**: `decode_invocation` on a SchedContext cap with the Unbind label.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`). Decode-site
case hypotheses: the decoder's check that the SC's thread is not the current one (`htw`, `hne`). New module.
-/
import Fl4ProofsA64.P3.Stage3ScBindArmA
import Fl4ProofsA64.P3.DelScRecA
import Fl4ProofsA64.P3.Stage3DelSvScA
import Fl4ProofsA64.P3.Stage3TcbResumeRqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

instance (p : ObjRef) : KPresBInst (schedContextUnbindAllTcbs (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindAllTcbs; kbres⟩
instance (p : ObjRef) : KPresBInst (schedContextUnbindNtfn (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindNtfn doUnbindNtfnSc NonDet.maybeM; kbres⟩
instance (p : ObjRef) : KPresBInst (schedContextUnbindReply (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindReply; kbres⟩

/-- `unbind_all_tcbs` keeps every TCB but the SC's thread's. -/
theorem unbindAll_othA {σ σ' : State Unit} {p : ObjRef} {x : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k))
    (hr : ((), σ') ∈ (schedContextUnbindAllTcbs (Z := Unit) p σ).1) :
    ∀ q z, x.scTcb ≠ some q → σ.kheap q = some (.tcb z) → σ'.kheap q = some (.tcb z) := by
  intro q z hq hz
  unfold schedContextUnbindAllTcbs at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk)] at hr
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hc
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hc.1
    exact unbindTcb_othA hk ht hr q z (fun e => hq (by rw [ht, e])) hz
  · have e : ((), σ') = ((), σ) := hr
    cases e
    exact hz

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The Unbind steps at the record** (module docstring). -/
theorem JStage3A.scUnbindA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : NoSwA σ)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {p : U64} (hp : p ∈ Z.C) (hni : specPtr p ≠ m.idleScOf m.curCore) :
    (do
      let (s1, a1) ← schedcontext.unbind_all_tcbs st ar s a p
      let s2 ← schedcontext.unbind_ntfn st s1 p
      let s3 ← schedcontext.unbind_reply st s2 p
      ok (s3, a1)) ⦃ r => r.2 = a ∧ ∃ σ' Q Rl,
      invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (specPtr p)) σ = ({([], σ')}, False) ∧
      NoSwA σ' ∧ SchedValidA σ' ∧ BKeepA σ σ' ∧
      (∀ q z, L.mem s (scTcbA p) = 0#u64 ∨ q ≠ specPtr (L.mem s (scTcbA p)) → σ.kheap q = some (.tcb z) →
        σ'.kheap q = some (.tcb z)) ∧
      ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.1 →
        SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
        J7A st (J7R2A st ar nA) Z H OS r.1 σ' m →
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf
          (Function.update stack p []) κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 a σ' m ⦄ := by
  have T := J.toTA sact nsw
  have hnm : scNameA m p = specPtr p := if_neg hni
  have hni' : scNameA m p ≠ idleScPtr := by rw [hnm]; exact J.sr.sch.scOff p hp hni
  obtain ⟨xs, ns, hk, hx⟩ := J.sr.scr.sc p hp
  refine WP.spec_mono (T.scUnb_schedA hp hni hA hCs h1) ?_
  rintro ⟨s3, a3⟩ ⟨ea, s1, s2, σ1, σ2, σ3, Q1, R1, x1, x2, n1, F1, sp1, S1, hk1, sp2, K2, hk2, desc2, w02, kb02, z02,
    sp3, H3, w3, z3, L3, -, -, hrp, hhead, desc3, -, -, M3, R3⟩
  dsimp only at ea H3 w3 hrp M3 R3 ⊢
  have m1 : ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ).1 := by rw [sp1]; exact rfl
  have m2 : ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1).1 := by rw [sp2]; exact rfl
  have m3 : ((), σ3) ∈ (schedContextUnbindReply (Z := Unit) (scNameA m p) σ2).1 := by rw [sp3]; exact rfl
  have rep1 := unbindAllTcbs_repA hk m1
  have o2 : ∀ r o, σ1.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ z, o ≠ .notification z) →
      σ2.kheap r = some o := by
    intro r o h hs hnn
    rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, hxn, e⟩
    · rw [e]; exact h
    · have a' : r ≠ scNameA m p := fun e => by rw [e, hk1] at h; cases h; exact hs _ _ rfl
      have b : r ≠ specPtr (L.mem s1 (scWA p 40#u64)) := fun e => by rw [e, hxn] at h; cases h; exact hnn _ rfl
      rw [e]
      unfold scNtfnLinkStA
      rw [updKSc_kheap, Function.update_of_ne a', updKSc_kheap, Function.update_of_ne b]; exact h
  -- the spec side
  have sv : SchedValidA σ3 := by
    have A1 := unbindAll_unbound (scNameA m p) hni' σ ⟨J.schedValid, Sched.JStage3A.rqDomPrioA J, fun u xu hu hb => by
      obtain ⟨y, k, hy, hyt⟩ := J.sr.inv.back _ _ _ hu hb
      exact ⟨y, k, hy, hyt⟩⟩ ((), σ1) m1
    have A2 := HT.unbound_tp (scNameA m p) (m := schedContextUnbindNtfn (Z := Unit) (scNameA m p))
      (by unfold schedContextUnbindNtfn doUnbindNtfnSc NonDet.maybeM; tpres) σ1 A1 ((), σ2) m2
    exact (HT.unbound_tp (scNameA m p) (m := schedContextUnbindReply (Z := Unit) (scNameA m p))
      (by unfold schedContextUnbindReply; tpres) σ2 A2 ((), σ3) m3).1
  have nsw3 : NoSwA σ3 := fun u c => by
    refine S1.ns nsw u ?_
    rw [← show σ2.schedulerAction = σ1.schedulerAction by rw [K2.1], ← L3.2]; exact c
  have BK : BKeepA σ σ3 :=
    PreO.trans ((inferInstance : KPresBInst (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p))).pres σ _ m1)
      (PreO.trans ((inferInstance : KPresBInst (schedContextUnbindNtfn (Z := Unit) (scNameA m p))).pres σ1 _ m2)
        ((inferInstance : KPresBInst (schedContextUnbindReply (Z := Unit) (scNameA m p))).pres σ2 _ m3))
  have oth : ∀ q z, L.mem s (scTcbA p) = 0#u64 ∨ q ≠ specPtr (L.mem s (scTcbA p)) → σ.kheap q = some (.tcb z) →
      σ3.kheap q = some (.tcb z) := by
    intro q z hq hz
    have a1 := unbindAll_othA hk m1 q z (fun e => by
      rw [hx.tcb, ← scTcbA_eqSc] at e
      by_cases h0 : L.mem s (scTcbA p) = 0#u64
      · rw [h0, optRefS_zero] at e; cases e
      · rw [optRefS_ne h0] at e
        exact hq.elim h0 fun c => c (Option.some.inj e).symm) hz
    exact desc3.1 q _ (o2 q _ a1 (fun _ _ e => by cases e) (fun _ e => by cases e)) (fun _ _ e => by cases e)
      (fun _ e => by cases e)
  have inv : invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (specPtr p)) σ = ({([], σ3)}, False) := by
    rw [← hnm]
    change (do schedContextUnbindAllTcbs (Z := Unit) (scNameA m p)
               schedContextUnbindNtfn (scNameA m p)
               schedContextUnbindReply (scNameA m p)
               pure ([] : List Data)) σ = _
    rw [nd_bind_oneSc sp1, nd_bind_oneSc sp2, nd_bind_oneSc sp3]
    rfl
  refine ⟨ea, σ3, Q1, R1, inv, nsw3, sv, BK, oth, fun Ac' bxi sysl symL userOK j7 => ?_⟩
  -- the end state against the start (`ScEndGA`)
  have hP := T.iplaced
  have wr : WritesIn st s s3 (ScFinWA st Z m σ s (L.mem s1 (scWA p 40#u64)) (L.mem s2 (scReplyA p)) 0#u64) := by
    refine (w02.trans w3).mono fun b hb => ?_
    rcases hb with hb | hb
    · rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
    · rcases hb with hb | hb
      · exact Or.inl (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 hb)
      · exact Or.inr (Or.inr (Or.inl hb))
  have ntf : L.mem s1 (scWA p 40#u64) ≠ 0#u64 →
      L.mem s1 (scWA p 40#u64) ∈ N ∧ L.mem s3 (nScSc (L.mem s1 (scWA p 40#u64))) = 0#u64 := by
    intro h0
    rcases desc2 with ⟨c, -⟩ | ⟨-, qN, z0, -⟩
    · exact absurd c h0
    refine ⟨qN, ?_⟩
    have v : (nScSc (L.mem s1 (scWA p 40#u64))).val = (L.mem s1 (scWA p 40#u64)).val + 32 := by
      have e : ∀ q, nScSc q = Notif.nScA q := fun _ => rfl
      rw [e, Notif.nScA_eq, Notif.nfield_val (hP.n.ntfn _ qN) (by simp)]; simp
    have al : Aligned (nScSc (L.mem s1 (scWA p 40#u64))) := by
      have e : ∀ q, nScSc q = Notif.nScA q := fun _ => rfl
      rw [e, Notif.nScA_eq]; exact Notif.nfield_aligned (hP.n.ntfn _ qN) (by simp) (by simp)
    have hw : IpcObjWA N E Rp (nScSc (L.mem s1 (scWA p 40#u64))) := Or.inl ⟨_, qN, by omega, by omega⟩
    rw [w3.mem_eq al ?_, z0]
    rintro (h' | ⟨h0', h'⟩)
    · exact T.ipc_offMA hw (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 h')
    · have hr := (hrp h0').1
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      obtain ⟨-, -, rfit⟩ := hP.e.rep _ hr
      have vr : (rNextA (L.mem s2 (scReplyA p))).val = (L.mem s2 (scReplyA p)).val + 16 := by
        have e : rNextA (L.mem s2 (scReplyA p)) = wa (L.mem s2 (scReplyA p)) layout.reply.NEXT := by
          unfold rNextA; rfl
        rw [e, wa_valm, n16]; exact Nat.mod_eq_of_lt (by omega)
      have := hP.nr _ qN _ hr
      have := congrArg (fun w : U64 => w.val) h'
      simp only [v, vr] at this
      omega
  have tcbE : ∀ r z, σ.kheap r = some (.tcb z) → ∃ y o, σ3.kheap r = some (.tcb y) ∧
      ((0#u64 ≠ 0#u64 ∧ r = specPtr 0#u64 → y = { yieldDoneA z 0 with tcbSchedContext := o }) ∧
        (¬ (0#u64 ≠ 0#u64 ∧ r = specPtr 0#u64) → y = { z with tcbSchedContext := o })) := by
    intro r z h
    obtain ⟨y1, h1', o, e1⟩ := F1.keep.tcb r z h
    have h2 := o2 r _ h1' (fun _ _ e => by cases e) (fun _ e => by cases e)
    exact ⟨y1, o, desc3.1 r _ h2 (fun _ _ e => by cases e) (fun _ e => by cases e), fun c => absurd rfl c.1,
      fun _ => e1⟩
  have epE : ∀ r z, σ.kheap r = some (.endpoint z) → σ3.kheap r = some (.endpoint z) := fun r z h => by
    have h1' := F1.keep.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    exact desc3.1 r _ (o2 r _ h1' (fun _ _ e => by cases e) (fun _ e => by cases e)) (fun _ _ e => by cases e)
      (fun _ e => by cases e)
  have ntE : ∀ r z, σ.kheap r = some (.notification z) → ∃ o,
      σ3.kheap r = some (.notification { z with ntfnSc := o }) ∧
      (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64)) → o = none) ∧
      (¬ (L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64))) → o = z.ntfnSc) := by
    intro r z h
    have h1' := F1.keep.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    have a' : r ≠ scNameA m p := fun e => by rw [e, hk1] at h1'; cases h1'
    have done2 : ∀ w : Notification, σ2.kheap r = some (.notification w) → σ3.kheap r = some (.notification w) :=
      fun w h2 => desc3.1 r _ h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
    by_cases c : L.mem s1 (scWA p 40#u64) ≠ 0#u64 ∧ r = specPtr (L.mem s1 (scWA p 40#u64))
    · rcases desc2 with ⟨c0, -⟩ | ⟨-, -, -, xn, hxn, e⟩
      · exact absurd c0 c.1
      have : xn = z := by
        rw [← c.2, h1'] at hxn
        cases hxn; rfl
      subst this
      refine ⟨none, done2 _ ?_, fun _ => rfl, fun n => absurd c n⟩
      rw [e]
      unfold scNtfnLinkStA
      rw [updKSc_kheap, Function.update_of_ne a', updKSc_kheap, ← c.2, Function.update_self]
      rfl
    · refine ⟨z.ntfnSc, done2 _ ?_, fun c' => absurd c' c, fun _ => rfl⟩
      rcases desc2 with ⟨-, e⟩ | ⟨h0, -, -, xn, -, e⟩
      · rw [e]; exact h1'
      · rw [e]
        unfold scNtfnLinkStA
        rw [updKSc_kheap, Function.update_of_ne a', updKSc_kheap, Function.update_of_ne (fun e' => c ⟨h0, e'⟩)]
        exact h1'
  have reE : ∀ r z, σ.kheap r = some (.reply z) → ∃ o, σ3.kheap r = some (.reply { z with replySc := o }) ∧
      (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p)) → o = none) ∧
      (¬ (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = specPtr (L.mem s2 (scReplyA p))) → o = z.replySc) := by
    intro r z h
    have h1' := F1.keep.obj r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
    exact desc3.2.1 r z (o2 r _ h1' (fun _ _ e => by cases e) (fun _ e => by cases e))
  have scE : ∀ r y k, σ.kheap r = some (.schedContext y k) → ∃ y', σ3.kheap r = some (.schedContext y' k) ∧
      (r = scNameA m p → y'.scReplies = []) ∧ (r ≠ scNameA m p → y'.scReplies = y.scReplies) := by
    intro r y k h
    obtain ⟨y1, h1', e1⟩ := rep1 r y k h
    obtain ⟨y2, h2, e2⟩ : ∃ y2, σ2.kheap r = some (.schedContext y2 k) ∧ y2.scReplies = y1.scReplies := by
      rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, hxn, e⟩
      · exact ⟨y1, by rw [e]; exact h1', rfl⟩
      · have b : r ≠ specPtr (L.mem s1 (scWA p 40#u64)) := fun e' => by rw [e', hxn] at h1'; cases h1'
        by_cases a' : r = scNameA m p
        · subst a'
          have exy : y1 = x1 ∧ k = n1 := by rw [h1'] at hk1; simpa using hk1
          rw [exy.1, exy.2]
          refine ⟨{ x1 with scNtfn := none }, ?_, rfl⟩
          rw [e]
          unfold scNtfnLinkStA
          rw [updKSc_kheap, Function.update_self]
          rfl
        · refine ⟨y1, ?_, rfl⟩
          rw [e]
          unfold scNtfnLinkStA
          rw [updKSc_kheap, Function.update_of_ne a', updKSc_kheap, Function.update_of_ne b]
          exact h1'
    obtain ⟨y3, h3, a3', b3⟩ := desc3.2.2 r y2 k h2
    exact ⟨y3, h3, a3', fun c => (b3 c).trans (e2.trans e1)⟩
  have END : ScEndGA st Z N Rp m s s3 σ σ3 (L.mem s1 (scWA p 40#u64)) (L.mem s2 (scReplyA p)) 0#u64 0 :=
    ⟨wr, ntf, fun h0 => ⟨(hrp h0).1, (hrp h0).2.1⟩, fun h => absurd rfl h, tcbE, epE, ntE, reE, M3, R3⟩
  -- the reply stacks
  have hRp : L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp := fun c => (hrp c).1
  have vnext : ∀ r ∈ Rp, (rNextA r).val = r.val + 16 := fun r hr => (replyNextPlaceA (Z := Z) hP.e hr).2
  have vq : L.mem s1 (scWA p 40#u64) ≠ 0#u64 →
      (nScSc (L.mem s1 (scWA p 40#u64))).val = (L.mem s1 (scWA p 40#u64)).val + 32 := fun c => by
    have e : ∀ q, nScSc q = Notif.nScA q := fun _ => rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val (hP.n.ntfn _ (ntf c).1) (by simp)]; simp
  have hsub : ∀ c, ∀ r ∈ Function.update stack p [] c, r ∈ stack c := by
    intro c r hr
    by_cases e : c = p
    · subst e; rw [Function.update_self] at hr; cases hr
    · rwa [Function.update_of_ne e] at hr
  have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) (Function.update stack p []) := by
    have rw8 : ∀ r ∈ Rp, ∀ c : U64, c.val = r.val + 8 ∨ (c.val = r.val + 16 ∧
          ¬ (L.mem s2 (scReplyA p) ≠ 0#u64 ∧ r = L.mem s2 (scReplyA p))) → Aligned c → L.mem s3 c = L.mem s c := by
      intro r hr c hc al
      obtain ⟨r32, -, -⟩ := hP.e.rep r hr
      have hw : IpcObjWA N E Rp c := Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)
      refine END.wr.mem_eq al ?_
      rintro (x | ⟨c0, x⟩ | ⟨c0, x⟩ | ⟨c0, -⟩)
      · exact T.ipc_offMA hw x
      · have v : c.val = (L.mem s1 (scWA p 40#u64)).val + 32 := by rw [x, vq c0]
        have := hP.nr _ (ntf c0).1 r hr
        omega
      · have v : c.val = (L.mem s2 (scReplyA p)).val + 16 := by rw [x, vnext _ (hRp c0)]
        obtain ⟨h32, -, -⟩ := hP.e.rep _ (hRp c0)
        rcases hc with hc | ⟨hc, hn⟩
        · omega
        · exact hn ⟨c0, UScalar.eq_of_val_eq (by omega)⟩
      · exact c0 rfl
    have al : ∀ r ∈ Rp, ∀ c : U64, c.val = r.val + 8 ∨ c.val = r.val + 16 → Aligned c := by
      intro r hr c hc
      obtain ⟨r32, -, -⟩ := hP.e.rep r hr
      show c.val % 8 = 0
      omega
    have vprev : ∀ r ∈ Rp, (rPrevA r).val = r.val + 8 := fun r hr => (replyPrevPlaceA (Z := Z) hP.e hr).2
    have hh : (stack p).head?.map specPtr = optRefS (L.mem s2 (scReplyA p)) := by
      obtain ⟨⟨y, k', hy, hl⟩, -⟩ := J.reply.stackRel p hp
      rw [hk] at hy
      cases hy
      obtain ⟨y1, e1, r1⟩ := rep1 _ _ _ hk
      have e2 : x2.scReplies = xs.scReplies := by
        rcases desc2 with ⟨-, e⟩ | ⟨-, -, -, xn, -, e⟩
        · rw [e, e1] at hk2
          cases hk2; exact r1
        · have h2 := hk2
          rw [e] at h2
          unfold scNtfnLinkStA at h2
          rw [updKSc_kheap, Function.update_self] at h2
          rw [e1] at hk1
          cases h2
          cases hk1
          exact r1
      rw [← hhead, e2, hl, List.head?_map]
    refine ReplyStackRelA.unbindHeadA J.reply (fun d hd => replyPointerNonzeroA (Z := Z) hP.e hd)
      (fun d hd => by have := (hP.e.rep d hd).1; omega) hp hh
      (fun d hd => rw8 d hd _ (Or.inl (vprev d hd)) (al d hd _ (Or.inl (vprev d hd))))
      (fun d hd c => rw8 d hd _ (Or.inr ⟨vnext d hd, c⟩) (al d hd _ (Or.inr (vnext d hd))))
      (fun c => (END.rep c).2) ?_ ?_ (fun d hd => ?_) (fun d hd x' hx' => ?_)
    · obtain ⟨y, hy, e, -⟩ := scE _ _ _ hk
      exact ⟨y, ns, hy, e rfl⟩
    · intro c hc ne x' k' hx'
      obtain ⟨y, hy, -, e⟩ := scE _ _ _ hx'
      exact ⟨y, k', hy, e fun x => ne (J.sr.scp.inj c hc p hp x)⟩
    · obtain ⟨x', hx', -⟩ := J.ep.reply d hd
      exact ⟨x', hx'⟩
    · exact END.re _ _ hx'
  have F : SchedFrameA σ σ3 :=
    PreO.trans ((inferInstance : SPresInst (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p))).pres σ ((), σ1) m1)
      (PreO.trans ((inferInstance : SPresInst (schedContextUnbindNtfn (Z := Unit) (scNameA m p))).pres σ1 ((), σ2) m2)
        ((inferInstance : SPresInst (schedContextUnbindReply (Z := Unit) (scNameA m p))).pres σ2 ((), σ3) m3))
  have Qk : QKeepA σ σ3 := ((Sched.qk_of m1).trans (Sched.qk_of m2)).trans (Sched.qk_of m3)
  have bk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 :=
    ⟨bxi.1, bxi.2.1, bxi.2.2.1, bxi.2.2.2.2, bxi.2.2.2.1⟩
  obtain ⟨J', w, -, -⟩ := T.rec_scEndA bk H3 L3.1 nsw3 F Qk END hsub reply ⟨xs, ns, hk⟩ (fun _ _ => rfl)
  exact J.of_stepStkA (Q := Q1) (Rl := R1) (curOf := Z.curOf) (curScOf := Z.curScOf) w F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) bxi sysl symL userOK j7 J'.sr J'.ep J'.ntfn J'.reply
    (fun r hr hd c hc h => J.deadExt.reply r hr hd c hc (hsub c r h)) J'.bufCover J'.bufAl J'.idleNoFault J'.mcp
    J'.yieldRel J'.sinv J'.sidle J'.runVcpu J'.blkQ sv

set_option maxHeartbeats 4000000 in
/-- **SchedContext Unbind at a syscall entry** (module docstring). -/
theorem JSyscallA.scUnbindArmA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf sc sz t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextUnbind)
    (htw : obj.Sc.tcb st sc s = ok t) (hne : t ≠ L.curW s) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (specPtr sc)) σ1 = ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl Ac' stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, hkc, hst, hsp, J1, sact1, nsw1, -, hc, hname, hni, far⟩ := J.scTcbEntryA hCs h1 hslot hcov hcap hext
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hni0 : specPtr sc ≠ m.idleScOf m.curCore := by
    have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
    exact T0.ciSc slot hslot sc sz hcap
  have w0 : L.mem s (scTcbA sc) = t := by
    have h := eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc)
    rw [htw] at h
    exact (ok_inj_ff h).symm
  have hstall : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a) := by
    by_cases t0 : t = 0#u64
    · rw [if_neg (by simp [t0])]
    · rw [if_pos (bne_iff_ne.2 t0)]
      have hcH : sc ∈ H.scs := by rw [J.scs]; exact hc
      have ht : t ∈ Z.T := by
        rw [← J.tcbs, ← w0]; exact J.sys.ent.bxi.2.2.1.2.2.yt.1 sc hcH (by rw [w0]; exact t0)
      exact T0.stall_singleA hCs h1 ht
  obtain ⟨y, k, hky, hy⟩ := J.sr.scr.sc sc hc
  have hscur : scNameA m sc ≠ σ.curThread := fun e => by
    rw [e, hkc] at hky; cases hky
  have hs1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scTcbA sc) = t := by
    obtain ⟨z, j, hz, hzR⟩ := J1.sr.scr.sc sc hc
    rw [far _ hscur, hky] at hz
    cases hz
    have e1 := hzR.tcb
    rw [hy.tcb, ← scTcbA_eqSc] at e1
    exact (scOpt_injA e1).symm.trans w0
  have R := J1.scUnbindA sact1 nsw1 hA hCs h1 hc hni0
  obtain ⟨⟨s2, a2⟩, prog, ea, σ2, Q, Rl, hspec, NS, SV, BK, OT, K⟩ := exists_of_specA R
  simp only at ea
  subst a2
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      sc_decode_unbind_eqA htw hstall (cur_thread_ok s) htw hne, hst, bind_ok]
    refine (scUnb3_assocA (schedcontext.unbind_all_tcbs st ar (LawfulStore.wr st s (stA (LawfulStore.curW s)) sched.TS_RESTART) a sc)
      (fun s3 => schedcontext.unbind_ntfn st s3 sc) (fun s4 => schedcontext.unbind_reply st s4 sc)
      (fun s3 a2 => ok (core.result.Result.Ok (T := Unit) (E := _) (), s3, a2))).trans ?_
    exact (congrArg (fun x => Std.bind x fun r => ok (core.result.Result.Ok (), r.1, r.2)) prog).trans (bind_ok _ _)
  obtain ⟨-, Ac', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have J2 := K Ac' bxi sysl symL userOK j7
  have htc : t ≠ 0#u64 → specPtr t ≠ σ.curThread := fun _ e => hne (specPtr_inj (e.trans J.sr.sch.curThread))
  have hoth : σ2.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    refine OT _ _ ?_ (by simp only [stUpdA, setObjA, Function.update_self])
    rw [hs1]
    by_cases t0 : t = 0#u64
    · exact Or.inl t0
    · exact Or.inr (Ne.symm (htc t0))
  exact ⟨xc, _, σ2, s2, hkc, rfl, hsp, hspec, hdec, Q, Rl, Ac', _, J2,
    Sched.BodyEndA.ofScTcbA J hkc BK hoth NS J2.sr.inv J2.sinv.zc⟩

end

end

end Fl4ProofsA64.P3
