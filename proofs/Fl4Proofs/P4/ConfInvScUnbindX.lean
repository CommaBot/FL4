/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `invokeSchedContext`, the `unbind` arm** (A64 `ConfInvScUnbind`):
`schedContextUnbindAllTcbs`, `schedContextUnbindNtfn`, `schedContextUnbindReply`. The intermediate preconditions are derived, not assumed.
Premises, single-state: [S] `UnbPreX` (the context, its notification and its head reply are readable objects of their kind; `ScuPreX` when a
thread is bound). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScBindX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The context, and its notification / head reply as observed objects of their kind. -/
def NRX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ (∀ n, c.scNtfn = some n → aag.canRead n ∧ ∃ y, σ.kheap n = some (.notification y)) ∧
    ∀ r, c.scReplies.head? = some r → aag.canRead r ∧ ∃ z, σ.kheap r = some (.reply z)

def UnbPreX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  NRX aag sc σ ∧ ∀ c m, σ.kheap sc = some (.schedContext c m) → c.scTcb ≠ none → sc ≠ σ.idleSc → ScuPreX aag sc σ

theorem unbindAll_casesX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m))
    {x : Unit × State DetExt} (hx : x ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) σ).1) :
    (c.scTcb ≠ none ∧ sc ≠ σ.idleSc → x ∈ ((schedContextUnbindTcb sc : SMonad DetExt Unit) σ).1) ∧
      (¬ (c.scTcb ≠ none ∧ sc ≠ σ.idleSc) → x = ((), σ)) := by
  unfold schedContextUnbindAllTcbs at hx
  rw [nd_bind_one (xsc_getSc hs), nd_gets_bind] at hx
  unfold NonDet.when at hx
  by_cases h : c.scTcb ≠ none ∧ sc ≠ σ.idleSc
  · rw [if_pos h] at hx; exact ⟨fun _ => hx, fun hn => absurd h hn⟩
  · rw [if_neg h] at hx; exact ⟨fun hh => absurd hh h, fun _ => Set.mem_singleton_iff.mp hx⟩

/-- After `unbindAll` the context, its notification and its head reply are still observed objects of their kind. -/
theorem unbPre_allX {aag : PASX L} {sc : ObjRef} {σ : State DetExt} (hp : UnbPreX aag sc σ) {y : Unit × State DetExt}
    (hy : y ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) σ).1) : NRX aag sc y.2 := by
  obtain ⟨hN, hT⟩ := hp
  obtain ⟨c, m, hs, hn, hr⟩ := hN
  have hc := unbindAll_casesX hs hy
  by_cases h : c.scTcb ≠ none ∧ sc ≠ σ.idleSc
  swap
  · rw [hc.2 h]; exact ⟨c, m, hs, hn, hr⟩
  obtain ⟨⟨c', n, tp, x, hs', hct, hk, -⟩, hsw, hswsc⟩ := hT c m hs h.1 h.2
  rw [hs] at hs'
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  obtain ⟨a, ha, fa⟩ := scu_runX hs hct hk (hc.1 h)
  have ak : a.2.kheap = σ.kheap := by
    rcases when_memS ha with ⟨-, h1⟩ | ⟨-, e1⟩
    · exact (rescheduleRequired_rrX aag aag.subject (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag aag.subject σ) hsw hswsc h1 h1).2.2.1
    · rw [e1]
  rw [fa ak]
  have other : ∀ p ko, σ.kheap p = some ko → (∀ z, ko ≠ .tcb z) → (∀ z w, ko ≠ .schedContext z w) →
      (scuStepX a.2 sc tp c m x).kheap p = some ko := fun p ko hp h1 h2 => by
    have e1 : p ≠ sc := fun e => h2 _ _ (by rw [e, hs] at hp; exact (Option.some.inj hp).symm)
    have e2 : p ≠ tp := fun e => h1 _ (by rw [e, hk] at hp; exact (Option.some.inj hp).symm)
    rw [scuStepX, updK_kheap, Function.update_of_ne e1, xsc_unbindFrom_kheap, Function.update_of_ne e2, ak]; exact hp
  refine ⟨scTcbUpdate (fun _ => none) c, m, by simp [scuStepX], fun n' h' => ?_, fun r h' => ?_⟩
  · obtain ⟨h1, z, hz⟩ := hn n' h'
    exact ⟨h1, z, other _ _ hz (fun _ => KernelObject.noConfusion) (fun _ _ => KernelObject.noConfusion)⟩
  · obtain ⟨h1, z, hz⟩ := hr r h'
    exact ⟨h1, z, other _ _ hz (fun _ => KernelObject.noConfusion) (fun _ _ => KernelObject.noConfusion)⟩

/-- The context and its head reply. -/
def RPX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m, σ.kheap sc = some (.schedContext c m) ∧ ∀ r, c.scReplies.head? = some r → aag.canRead r ∧ ∃ z, σ.kheap r = some (.reply z)

theorem unbPre_ntfnX {aag : PASX L} {sc : ObjRef} {σ : State DetExt} (hp : NRX aag sc σ) {y : Unit × State DetExt}
    (hy : y ∈ ((schedContextUnbindNtfn sc : SMonad DetExt Unit) σ).1) : RPX aag sc y.2 := by
  obtain ⟨c, m, hs, hn, hr⟩ := hp
  rcases hc : c.scNtfn with _ | n
  · rw [unbindNtfn_noneX hs hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨c, m, hs, hr⟩
  · obtain ⟨-, yn, hk⟩ := hn n hc
    rw [unbindNtfn_someX hs hk hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    refine ⟨scNtfnUpdate (fun _ => none) c, m, by simp [nbStepX], fun r h' => ?_⟩
    obtain ⟨h1, z, hz⟩ := hr r h'
    have e1 : r ≠ sc := fun e => by rw [e, hs] at hz; cases hz
    have e2 : r ≠ n := fun e => by rw [e, hk] at hz; cases hz
    exact ⟨h1, z, by rw [nbStepX, updK_kheap, Function.update_of_ne e1, updK_kheap, Function.update_of_ne e2]; exact hz⟩

/-! ### The reply stack -/

def urStepX (σ : State DetExt) (sc r : ObjRef) (c : SchedContext) (m : Nat) (z : Reply) : State DetExt :=
  updK (updK σ r (.reply { z with replySc := none })) sc (.schedContext (scRepliesUpdate (fun _ => []) c) m)

theorem unbindReply_eqX {σ : State DetExt} {sc r : ObjRef} {c : SchedContext} {m : Nat} {z : Reply} {rs : List ObjRef}
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap r = some (.reply z)) (hc : c.scReplies = r :: rs) :
    schedContextUnbindReply (Z := DetExt) sc σ = ({((), urStepX σ sc r c m z)}, False) := by
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := DetExt) sc) σ = ({(c.scReplies, σ)}, False) := by
    show (getSchedContext (Z := DetExt) sc >>= fun x => pure (SchedContext.scReplies x)) σ = _
    rw [nd_bind_one (xsc_getSc hs)]; rfl
  unfold schedContextUnbindReply
  rw [nd_bind_one hl, hc]
  unfold NonDet.unless
  rw [if_neg (by simp)]
  have e : the (r :: rs).head? = r := rfl
  have sr : (setReplyObjRef replyScUpdate r none : SMonad DetExt Unit) σ = ({((), updK σ r (.reply { z with replySc := none }))}, False) := by
    unfold setReplyObjRef updateSkObjRef
    exact (nd_bind_one (Fl4Proofs.P3.Endp.getReply_eq hk) _).trans (Fl4Proofs.P3.Endp.setReply_eq _ hk)
  rw [e, nd_bind_one sr]
  have ne : sc ≠ r := fun e => by rw [e, hk] at hs; cases hs
  exact xsc_updSc _ (by rw [updK_kheap, Function.update_of_ne ne]; exact hs)

theorem unbindReply_nilX {σ : State DetExt} {sc : ObjRef} {c : SchedContext} {m : Nat} (hs : σ.kheap sc = some (.schedContext c m)) (hc : c.scReplies = []) :
    schedContextUnbindReply (Z := DetExt) sc σ = ({((), σ)}, False) := by
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := DetExt) sc) σ = ({(c.scReplies, σ)}, False) := by
    show (getSchedContext (Z := DetExt) sc >>= fun x => pure (SchedContext.scReplies x)) σ = _
    rw [nd_bind_one (xsc_getSc hs)]; rfl
  unfold schedContextUnbindReply
  rw [nd_bind_one hl, hc]
  unfold NonDet.unless
  rw [if_pos rfl]; rfl

theorem schedContextUnbindReply_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : RPX aag sc s) (hpt : RPX aag sc t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindReply sc : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextUnbindReply sc : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, hs, hr⟩ := hps
  obtain ⟨c', m', ht, hr'⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases hc : c.scReplies with _ | ⟨r, rs⟩
  · rw [unbindReply_nilX hs hc] at hx
    rw [unbindReply_nilX ht hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hI, hA⟩
  · obtain ⟨h1, z, hk⟩ := hr r (by rw [hc]; rfl)
    obtain ⟨-, z', hk'⟩ := hr' r (by rw [hc]; rfl)
    have e2 := kheap_obsX hI hA (Or.inl h1 : aag.canRead r ∨ aag.canAffect l r)
    rw [hk, hk'] at e2
    obtain rfl : z = z' := KernelObject.reply.inj (Option.some.inj e2)
    rw [unbindReply_eqX hs hk hc] at hx
    rw [unbindReply_eqX ht hk' hc] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    have w1 := xcb_reads_write hI (p := r) (ko := .reply { z with replySc := none }) (ko' := .reply { z with replySc := none })
      trivial trivial (fun _ => rfl)
    have v1 := xcb_affects_write hA (p := r) (ko := .reply { z with replySc := none }) (ko' := .reply { z with replySc := none })
      trivial trivial (fun _ => rfl)
    exact ⟨xcb_reads_write w1 (p := sc) (ko := .schedContext (scRepliesUpdate (fun _ => []) c) m)
        (ko' := .schedContext (scRepliesUpdate (fun _ => []) c) m) trivial trivial (fun _ => rfl),
      xcb_affects_write v1 (p := sc) (ko := .schedContext (scRepliesUpdate (fun _ => []) c) m)
        (ko' := .schedContext (scRepliesUpdate (fun _ => []) c) m) trivial trivial (fun _ => rfl)⟩

/-- **`schedContextUnbindAllTcbs` respects the equivalence**: both runs see the same context, hence take the same guard. -/
theorem schedContextUnbindAllTcbs_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {sc : ObjRef} (hsr : aag.canRead sc) (hps : UnbPreX aag sc s) (hpt : UnbPreX aag sc t)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((schedContextUnbindAllTcbs sc : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, hs, -⟩ := hps.1
  obtain ⟨c', m', ht, -⟩ := hpt.1
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [hs, ht] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have c1 := unbindAll_casesX hs hx
  have d1 := unbindAll_casesX ht hy
  rw [← hI.idleSc] at d1
  by_cases h : c.scTcb ≠ none ∧ sc ≠ s.idleSc
  · exact schedContextUnbindTcb_rrX aag l hI hA hsr (hps.2 c m hs h.1 h.2) (hpt.2 c m ht h.1 (hI.idleSc ▸ h.2)) (c1.1 h) (d1.1 h)
  · rw [c1.2 h, d1.2 h]; exact ⟨hI, hA⟩

/-- **`invokeSchedContext` respects the equivalence, `unbind` arm.** -/
theorem invokeSchedContextUnbind_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : UnbPreX aag sc s) (hpt : UnbPreX aag sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextUnbind sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextUnbind sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have hx : x ∈ ((do schedContextUnbindAllTcbs sc; schedContextUnbindNtfn sc; schedContextUnbindReply sc; return [] : SMonad DetExt (List Data)) s).1 := hx
  have hy : y ∈ ((do schedContextUnbindAllTcbs sc; schedContextUnbindNtfn sc; schedContextUnbindReply sc; return [] : SMonad DetExt (List Data)) t).1 := hy
  obtain ⟨a1, ha1, hx⟩ := bind_mem hx
  obtain ⟨b1, hb1, hy⟩ := bind_mem hy
  obtain ⟨a2, ha2, hx⟩ := bind_mem hx
  obtain ⟨b2, hb2, hy⟩ := bind_mem hy
  obtain ⟨a3, ha3, hx⟩ := bind_mem hx
  obtain ⟨b3, hb3, hy⟩ := bind_mem hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  have E1 := schedContextUnbindAllTcbs_rrX aag l hI hA hsr hps hpt ha1 hb1
  have E2 := schedContextUnbindNtfn_rrX aag l E1.1 E1.2 hsr (by obtain ⟨c0, m0, h0, h1, -⟩ := unbPre_allX hps ha1; exact ⟨c0, m0, h0, h1⟩)
    (by obtain ⟨c0, m0, h0, h1, -⟩ := unbPre_allX hpt hb1; exact ⟨c0, m0, h0, h1⟩) ha2 hb2
  have E3 := schedContextUnbindReply_rrX aag l E2.1 E2.2 hsr (unbPre_ntfnX (unbPre_allX hps ha1) ha2) (unbPre_ntfnX (unbPre_allX hpt hb1) hb2) ha3 hb3
  exact ⟨rfl, E3.1, E3.2⟩


end

end Fl4Proofs.P4
