/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S3a: `invokeSchedContext`, the `unbind` arm** (`schedContextUnbindAllTcbs; schedContextUnbindNtfn; schedContextUnbindReply`).

`unbindAll` is the existing `schedContextUnbindTcb_rr` when the context has a thread (and is not the idle context), else a no-op (the guard reads the observed context). `unbindNtfn` is `ConfInvSc`'s. `unbindReply` reads the context's reply stack (equal in both runs) and clears the head
reply's `replySc` and the stack: two writes on an observed reply and an observed context. The intermediate preconditions are derived (`unbPre_all`, `unbPre_ntfn`: the writes touch only the thread, the context and the notification, whose kinds differ from the reply's and the notification's),
not assumed. `UnbPre aag sc`: the context is observed with `ScuPre` for its thread, its notification and its head reply are observed objects of their kind. No [J]/[W], no `∀ σ` hook.
-/
import Fl4ProofsA64.P4.ConfInvSc
import Fl4ProofsA64.P4.ConfCallDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The context, and its notification / head reply as observed objects of their kind. -/
def NR (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ (∀ n, c.scNtfn = some n → aag.canRead n ∧ ∃ y, σ.kheap n = some (.notification y)) ∧
    ∀ r, c.scReplies.head? = some r → aag.canRead r ∧ ∃ z, σ.kheap r = some (.reply z)

def UnbPre (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  NR aag sc σ ∧ ∀ c m, σ.kheap sc = some (.schedContext c m) → c.scTcb ≠ none → sc ≠ idleScPtr → ScuPre aag sc σ

theorem unbindAll_cases {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m))
    {x : Unit × State DetExt} (hx : x ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) σ).1) :
    (c.scTcb ≠ none ∧ sc ≠ idleScPtr → x ∈ ((schedContextUnbindTcb sc : SMonad DetExt Unit) σ).1) ∧
      (¬ (c.scTcb ≠ none ∧ sc ≠ idleScPtr) → x = ((), σ)) := by
  unfold schedContextUnbindAllTcbs at hx
  rw [nd_bind_one (getSchedContext_eq' hs)] at hx
  unfold NonDet.when at hx
  by_cases h : c.scTcb ≠ none ∧ sc ≠ idleScPtr
  · rw [if_pos h] at hx; exact ⟨fun _ => hx, fun hn => absurd h hn⟩
  · rw [if_neg h] at hx; exact ⟨fun hh => absurd hh h, fun _ => Set.mem_singleton_iff.mp hx⟩

/-- The unbind of the thread keeps every object that is neither a TCB nor a context. -/
theorem scu_other {σ : State DetExt} {sc t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hs : σ.kheap sc = some (.schedContext c n))
    (hk : σ.kheap t = some (.tcb x)) {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko) (h1 : ∀ a, ko ≠ .tcb a)
    (h2 : ∀ a b, ko ≠ .schedContext a b) : (scuStep σ sc t c n x).kheap p = some ko := by
  have e1 : p ≠ sc := fun e => h2 _ _ (by rw [e, hs] at h; exact (Option.some.inj h).symm)
  have e2 : p ≠ t := fun e => h1 _ (by rw [e, hk] at h; exact (Option.some.inj h).symm)
  rw [scuStep, updK_kheap, Function.update_of_ne e1, donMid_kheap, Function.update_of_ne e2]; exact h

/-- After `unbindAll` the context, its notification and its head reply are still observed objects of their kind. -/
theorem unbPre_all {aag : PASA L} {sc : ObjRef} {σ : State DetExt} (hp : UnbPre aag sc σ) {y : Unit × State DetExt}
    (hy : y ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) σ).1) : NR aag sc y.2 := by
  obtain ⟨hN, hT⟩ := hp
  obtain ⟨c, m, hs, hn, hr⟩ := hN
  have hc := unbindAll_cases hs hy
  by_cases h : c.scTcb ≠ none ∧ sc ≠ idleScPtr
  · obtain ⟨c', n, tt, x, hs', hct, hk, -, hq⟩ := hT c m hs h.1 h.2
    rw [hs] at hs'; obtain ⟨rfl, rfl⟩ : c = c' ∧ m = n := by simpa using hs'
    rw [schedContextUnbindTcb_eq hs hct hk hq] at hc
    obtain rfl := Set.mem_singleton_iff.mp (hc.1 h)
    refine ⟨scTcbUpdate (fun _ => none) c, m, by simp [scuStep], fun n' h' => ?_, fun r h' => ?_⟩
    · obtain ⟨h1, z, hz⟩ := hn n' h'
      exact ⟨h1, z, scu_other hs hk hz (fun _ => KernelObject.noConfusion) (fun _ _ => KernelObject.noConfusion)⟩
    · obtain ⟨h1, z, hz⟩ := hr r h'
      exact ⟨h1, z, scu_other hs hk hz (fun _ => KernelObject.noConfusion) (fun _ _ => KernelObject.noConfusion)⟩
  · rw [hc.2 h]; exact ⟨c, m, hs, hn, hr⟩

/-- The context and its head reply. -/
def RP (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ ∀ r, c.scReplies.head? = some r → aag.canRead r ∧ ∃ z, σ.kheap r = some (.reply z)

theorem unbPre_ntfn {aag : PASA L} {sc : ObjRef} {σ : State DetExt} (hp : NR aag sc σ) {y : Unit × State DetExt}
    (hy : y ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) σ).1) : RP aag sc y.2 := by
  obtain ⟨c, m, hs, hn, hr⟩ := hp
  rcases hc : c.scNtfn with _ | n
  · rw [unbindNtfn_none hs hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨c, m, hs, hr⟩
  · obtain ⟨-, yn, hk⟩ := hn n hc
    rw [unbindNtfn_some hs hk hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    refine ⟨scNtfnUpdate (fun _ => none) c, m, by simp [nbStep], fun r h' => ?_⟩
    obtain ⟨h1, z, hz⟩ := hr r h'
    have e1 : r ≠ sc := fun e => by rw [e, hs] at hz; cases hz
    have e2 : r ≠ n := fun e => by rw [e, hk] at hz; cases hz
    exact ⟨h1, z, by rw [nbStep, updK_kheap, Function.update_of_ne e1, updK_kheap, Function.update_of_ne e2]; exact hz⟩

/-! ### The reply stack -/

def urStep (σ : State DetExt) (sc r : ObjRef) (c : SchedContext) (m : Nat) (z : Reply) : State DetExt :=
  updK (updK σ r (.reply { z with replySc := none })) sc (.schedContext (scRepliesUpdate (fun _ => []) c) m)

theorem unbindReply_eq {σ : State DetExt} {sc r : ObjRef} {c : SchedContext} {m : Nat} {z : Reply} {rs : List ObjRef}
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap r = some (.reply z)) (hc : c.scReplies = r :: rs) :
    schedContextUnbindReply (Z := DetExt) sc σ = ({((), urStep σ sc r c m z)}, False) := by
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := DetExt) sc) σ = ({(c.scReplies, σ)}, False) := by
    show (getSchedContext (Z := DetExt) sc >>= fun x => pure (SchedContext.scReplies x)) σ = _
    rw [nd_bind_one (getSchedContext_eq' hs)]; rfl
  unfold schedContextUnbindReply
  rw [nd_bind_one hl, hc]
  unfold NonDet.unless
  rw [if_neg (by simp)]
  have e : the (r :: rs).head? = r := rfl
  rw [e, nd_bind_one (setReplySc_eq' none hk)]
  have ne : sc ≠ r := fun e => by rw [e, hk] at hs; cases hs
  exact updateSchedContext_eq _ (by rw [updK_kheap, Function.update_of_ne ne]; exact hs)

theorem unbindReply_nil {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) (hc : c.scReplies = []) :
    schedContextUnbindReply (Z := DetExt) sc σ = ({((), σ)}, False) := by
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := DetExt) sc) σ = ({(c.scReplies, σ)}, False) := by
    show (getSchedContext (Z := DetExt) sc >>= fun x => pure (SchedContext.scReplies x)) σ = _
    rw [nd_bind_one (getSchedContext_eq' hs)]; rfl
  unfold schedContextUnbindReply
  rw [nd_bind_one hl, hc]
  unfold NonDet.unless
  rw [if_pos rfl]; rfl

theorem schedContextUnbindReply_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : RP aag sc s) (hpt : RP aag sc t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindReply sc : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextUnbindReply sc : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, m, hs, hr⟩ := hps
  obtain ⟨c', m', ht, hr'⟩ := hpt
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases hc : c.scReplies with _ | ⟨r, rs⟩
  · rw [unbindReply_nil hs hc] at hx
    rw [unbindReply_nil ht hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hI, hA⟩
  · obtain ⟨h1, z, hk⟩ := hr r (by rw [hc]; rfl)
    obtain ⟨-, z', hk'⟩ := hr' r (by rw [hc]; rfl)
    have e2 := kheap_eq_of_obs hI hA (Or.inl h1 : aag.canRead r ∨ aag.canAffect l r)
    rw [hk, hk'] at e2
    obtain rfl : z = z' := KernelObject.reply.inj (Option.some.inj e2)
    rw [unbindReply_eq hs hk hc] at hx
    rw [unbindReply_eq ht hk' hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    have w1 := write2_equiv hI hA r (NonArch.reply { z with replySc := none }) (NonArch.reply { z with replySc := none }) fun _ => rfl
    exact write2_equiv w1.1 w1.2 sc (NonArch.schedContext (scRepliesUpdate (fun _ => []) c) m) (NonArch.schedContext (scRepliesUpdate (fun _ => []) c) m) fun _ => rfl

/-- **`invokeSchedContext` respects the equivalence, `unbind` arm.** -/
theorem invokeSchedContextUnbind_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : UnbPre aag sc s) (hpt : UnbPre aag sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextUnbind sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextUnbind sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hx : x ∈ ((do schedContextUnbindAllTcbs sc; schedContextUnbindNtfn sc; schedContextUnbindReply sc; return [] : SMonad DetExt (List Data)) s).1 := hx
  have hy : y ∈ ((do schedContextUnbindAllTcbs sc; schedContextUnbindNtfn sc; schedContextUnbindReply sc; return [] : SMonad DetExt (List Data)) t).1 := hy
  obtain ⟨a1, ha1, hx⟩ := bind_mem_inv hx
  obtain ⟨b1, hb1, hy⟩ := bind_mem_inv hy
  obtain ⟨a2, ha2, hx⟩ := bind_mem_inv hx
  obtain ⟨b2, hb2, hy⟩ := bind_mem_inv hy
  obtain ⟨a3, ha3, hx⟩ := bind_mem_inv hx
  obtain ⟨b3, hb3, hy⟩ := bind_mem_inv hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  -- stage 1: both runs see the same context, hence the same guard
  obtain ⟨c, m, hs, -⟩ := hps.1
  obtain ⟨c', m', ht, -⟩ := hpt.1
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have c1 := unbindAll_cases hs ha1
  have d1 := unbindAll_cases ht hb1
  have E1 : ReadsEquiv aag a1.2 b1.2 ∧ AffectsEquiv aag l a1.2 b1.2 := by
    by_cases h : c.scTcb ≠ none ∧ sc ≠ idleScPtr
    · exact schedContextUnbindTcb_rr aag l hI hA hsr (hps.2 c m hs h.1 h.2) (hpt.2 c m ht h.1 h.2) (c1.1 h) (d1.1 h)
    · rw [c1.2 h, d1.2 h]; exact ⟨hI, hA⟩
  have E2 := schedContextUnbindNtfn_rr aag l E1.1 E1.2 hsr (by obtain ⟨c0, m0, h0, h1, -⟩ := unbPre_all hps ha1; exact ⟨c0, m0, h0, h1⟩)
    (by obtain ⟨c0, m0, h0, h1, -⟩ := unbPre_all hpt hb1; exact ⟨c0, m0, h0, h1⟩) ha2 hb2
  have E3 := schedContextUnbindReply_rr aag l E2.1 E2.2 hsr (unbPre_ntfn (unbPre_all hps ha1) ha2) (unbPre_ntfn (unbPre_all hpt hb1) hb2) ha3 hb3
  exact ⟨rfl, E3.1, E3.2⟩


end

end Fl4ProofsA64.P4
