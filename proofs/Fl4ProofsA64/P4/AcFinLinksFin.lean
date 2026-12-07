/-
P4 (DESIGN.md §9), S2f, AArch64: **`Links` across the cap writes of `recDel` and the notification unbind** (`P4/AcFinLinks`).
`finStable_links`: `setCap`, `emptySlot`, `capSwapForDelete` and the preemption point keep `Links`; `Links.maybeUnbindNtfn`:
`schedContextMaybeUnbindNtfn` of a cap-named notification keeps it (the two writes are proved as a pair). `FinK''` is
`FinK' ∧ Links`. No premises.
-/
import Fl4ProofsA64.P4.AcFinLinks
import Fl4ProofsA64.P4.AcFinNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The link fields of `BRL`. -/
structure LK0 (σ σ' : State Unit) : Prop where
  sc : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scNtfn = y.scNtfn
  scF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scNtfn = y.scNtfn
  nt : ∀ p z', σ'.kheap p = some (.notification z') →
    ∃ z, σ.kheap p = some (.notification z) ∧ z'.ntfnSc = z.ntfnSc
  ntF : ∀ p z, σ.kheap p = some (.notification z) →
    ∃ z', σ'.kheap p = some (.notification z') ∧ z'.ntfnSc = z.ntfnSc

/-- `LK0` and the yield fields. -/
structure LK (σ σ' : State Unit) : Prop extends LK0 σ σ' where
  yk : YK σ σ'

theorem LK0.trans {σ σ' σ'' : State Unit} (a : LK0 σ σ') (b : LK0 σ' σ'') : LK0 σ σ'' where
  sc p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := b.sc p y k h
    obtain ⟨y0, k0, h0, e0⟩ := a.sc p y1 k1 h1
    exact ⟨y0, k0, h0, e1.trans e0⟩
  scF p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := a.scF p y k h
    obtain ⟨y2, k2, h2, e2⟩ := b.scF p y1 k1 h1
    exact ⟨y2, k2, h2, e2.trans e1⟩
  nt p z h := by
    obtain ⟨z1, h1, e1⟩ := b.nt p z h
    obtain ⟨z0, h0, e0⟩ := a.nt p z1 h1
    exact ⟨z0, h0, e1.trans e0⟩
  ntF p z h := by
    obtain ⟨z1, h1, e1⟩ := a.ntF p z h
    obtain ⟨z2, h2, e2⟩ := b.ntF p z1 h1
    exact ⟨z2, h2, e2.trans e1⟩

theorem LK.trans {σ σ' σ'' : State Unit} (a : LK σ σ') (b : LK σ' σ'') : LK σ σ'' :=
  { toLK0 := a.toLK0.trans b.toLK0, yk := a.yk.trans b.yk }

theorem LK0.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hsc : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scNtfn = y.scNtfn)
    (hscF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scNtfn = y.scNtfn)
    (hnt : ∀ z', new = .notification z' → ∃ z, old = .notification z ∧ z'.ntfnSc = z.ntfnSc)
    (hntF : ∀ z, old = .notification z → ∃ z', new = .notification z' ∧ z'.ntfnSc = z.ntfnSc) :
    LK0 σ (updHeap σ p new) where
  sc q y' k' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨y, k, ho, es⟩ := hsc y' k' (Option.some.inj h)
      exact ⟨y, k, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨y', k', h, rfl⟩
  scF q y k h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', k', hn', es⟩ := hscF y k (Option.some.inj h)
      exact ⟨y', k', by rw [upd_eq, hn'], es⟩
    · exact ⟨y, k, by rw [upd_ne e]; exact h, rfl⟩
  nt q z' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨z, ho, es⟩ := hnt z' (Option.some.inj h)
      exact ⟨z, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨z', h, rfl⟩
  ntF q z h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨z', hn', es⟩ := hntF z (Option.some.inj h)
      exact ⟨z', by rw [upd_eq, hn'], es⟩
    · exact ⟨z, by rw [upd_ne e]; exact h, rfl⟩

theorem LK.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hsc : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scNtfn = y.scNtfn)
    (hscF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scNtfn = y.scNtfn)
    (hnt : ∀ z', new = .notification z' → ∃ z, old = .notification z ∧ z'.ntfnSc = z.ntfnSc)
    (hntF : ∀ z, old = .notification z → ∃ z', new = .notification z' ∧ z'.ntfnSc = z.ntfnSc)
    (hyk : YK σ (updHeap σ p new)) : LK σ (updHeap σ p new) :=
  { toLK0 := LK0.write hold hsc hscF hnt hntF, yk := hyk }

theorem LK.of_setCap {σ : State Unit} {c : Cap} {slot : CslotPtr} {x : Unit × State Unit}
    (h : x ∈ ((setCap c slot : SMonad Unit Unit) σ).1) : LK σ x.2 := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem h
  rw [e]
  exact LK.write hk (fun _ _ e => by subst e; simp only [CapSlotUpd] at hup)
    (fun _ _ e => by subst e; simp only [CapSlotUpd] at hup)
    (fun _ e => by subst e; simp only [CapSlotUpd] at hup) (fun _ e => by subst e; simp only [CapSlotUpd] at hup)
    (YK.write hk
      (fun x' e => by
        subst e
        cases ko with
        | tcb t =>
          obtain ⟨i, hi, -, rfl⟩ := hup
          exact ⟨t, rfl, by interval_cases i <;> rfl⟩
        | _ => simp only [CapSlotUpd] at hup)
      (fun x e => by
        subst e
        cases ko' with
        | tcb t' =>
          obtain ⟨i, hi, -, rfl⟩ := hup
          exact ⟨_, rfl, by interval_cases i <;> rfl⟩
        | _ => simp only [CapSlotUpd] at hup)
      (fun _ _ e => by subst e; simp only [CapSlotUpd] at hup)
      (fun _ _ e => by subst e; simp only [CapSlotUpd] at hup))

theorem Links.of_LK0 {σ σ' : State Unit} (h : Links σ) (r : LK0 σ σ') (hc : CapKeepS σ σ') (hy : YL σ') : Links σ' where
  yl := hy
  scNtfn sc y' k' n h1 hne h2 := by
    obtain ⟨y, k, h0, e⟩ := r.sc sc y' k' h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc y k n h0 hne (e.symm.trans h2)
    obtain ⟨z', hz', e'⟩ := r.ntF n z hz
    exact ⟨z', hz', e'.trans hs⟩
  ntfnSc p nm z' sc y' k' h1 h2 h3 := by
    obtain ⟨b, rr, av⟩ := nm
    have nm0 : NamedNtfn σ p := ⟨b, rr, hc _ (Or.inl (Or.inr (Or.inl ⟨p, b, rr, rfl⟩))) av⟩
    obtain ⟨z, hz, e⟩ := r.nt p z' h1
    obtain ⟨y, k, hy, e2⟩ := r.sc sc y' k' h3
    exact e2.trans (h.ntfnSc p nm0 z sc y k hz (e.symm.trans h2) hy)
  noIdleSc sc n av := h.noIdleSc sc n (hc _ (Or.inr ⟨sc, n, rfl⟩) av)

theorem Links.of_LK {σ σ' : State Unit} (h : Links σ) (r : LK σ σ') (hc : CapKeepS σ σ') : Links σ' :=
  h.of_LK0 r.toLK0 hc (h.yl.keep r.yk)

/-! ## The recursion's cap writes -/

theorem Links.capSwap {σ : State Unit} (h : Links σ) {c1 c2 : Cap} {s1 s2 : CslotPtr} {x : Unit × State Unit}
    (h1 : Avail σ c1) (h2 : Avail σ c2)
    (hx : x ∈ ((Fl4SpecA64.capSwap c1 s1 c2 s2 : SMonad Unit Unit) σ).1) : Links x.2 := by
  unfold Fl4SpecA64.capSwap at hx
  obtain ⟨⟨u1, t1⟩, w1, g1⟩ := bind_mem hx
  obtain ⟨⟨u2, t2⟩, w2, g2⟩ := bind_mem g1
  obtain ⟨o1, a1⟩ := setCap_keep w1
  obtain ⟨o2, a2⟩ := setCap_keep w2
  have lk : LK σ t2 := (LK.of_setCap w1).trans (LK.of_setCap w2)
  have cap : CapKeepS σ t2 := fun c _ hav => by
    rcases a2 c hav with rfl | h'
    · exact h1
    rcases a1 c h' with rfl | h''
    · exact h2
    · exact h''
  refine (h.of_LK lk cap).of_BRL (BRL.of_kheap ?_)
  obtain ⟨y3, w3, g3⟩ := bind_mem g2
  have e3 : y3 = (t2.cdt s1, t2) := w3
  subst e3
  obtain ⟨y4, w4, g4⟩ := bind_mem g3
  have e4 : y4 = (t2.cdt s2, t2) := w4
  subst e4
  obtain ⟨y5, w5, g5⟩ := bind_mem g4
  have e5 : y5 = (t2.cdt, t2) := w5
  subst e5
  obtain ⟨y6, w6, g6⟩ := bind_mem g5
  have e6 := pure_mem w6
  subst e6
  obtain ⟨⟨u7, t7⟩, w7, g7⟩ := bind_mem g6
  have e7 := setCdt_mem w7
  cases e7
  obtain ⟨⟨u8, t8⟩, w8, g8⟩ := bind_mem g7
  obtain ⟨e, e8⟩ := doExtendedOp_mem w8
  cases e8
  obtain ⟨y9, w9, g9⟩ := bind_mem g8
  have e9 : y9 = (_, _) := w9
  subst e9
  obtain ⟨⟨u10, t10⟩, w10, g10⟩ := bind_mem g9
  have e10 := setOriginal_mem w10
  cases e10
  have e11 := setOriginal_mem g10
  rw [e11]

theorem Links.capSwapForDelete {σ : State Unit} (h : Links σ) {s1 s2 : CslotPtr} {x : Unit × State Unit}
    (hx : x ∈ ((Fl4SpecA64.capSwapForDelete s1 s2 : SMonad Unit Unit) σ).1) : Links x.2 := by
  unfold Fl4SpecA64.capSwapForDelete NonDet.when at hx
  by_cases hne : s1 ≠ s2
  · rw [if_pos hne] at hx
    obtain ⟨⟨c1, t1⟩, w1, g1⟩ := bind_mem hx
    have a1 := getCap_avail w1
    obtain ⟨-, e1⟩ := getCap_memC w1
    dsimp only at e1 g1 a1
    subst e1
    obtain ⟨⟨c2, t2⟩, w2, g2⟩ := bind_mem g1
    have a2 := getCap_avail w2
    obtain ⟨-, e2⟩ := getCap_memC w2
    dsimp only at e2 g2 a2
    subst e2
    exact h.capSwap a1 a2 g2
  · rw [if_neg hne] at hx
    have e : x = ((), σ) := hx
    subst e
    exact h

/-- **`Links` is stable** under the cap writes of `recDel` and its preemption points. -/
theorem finStable_links {L : Type} (aag : PASA L) : FinStable aag (fun σ => Links σ) where
  setCap σ c slot x _ h hz _ hx := h.of_BRL (KB.setCapQ c slot hz.not_namesQS σ x hx)
  empty σ slot cl x _ h _ hx := h.of_BRL (KB.emptySlot slot cl σ x hx)
  swap σ s1 s2 x _ h _ _ hx := h.capSwapForDelete hx
  preempt σ y h hy := h.of_BRL (BRL.of_kheap (preemptionPoint_khe σ y hy).1)

/-! ## The notification unbind (the pair of writes) -/

/-- **The pair of writes of `doUnbindNtfnSc`** keeps `Links`: the notification `n` and the context `sc` name each other. -/
theorem Links.doUnbindNtfnSc {σ : State Unit} (h : Links σ) {n sc : ObjRef} {nt : Notification}
    (hk : σ.kheap n = some (.notification nt)) (hsc : nt.ntfnSc = some sc)
    (hP2 : ∀ y k, σ.kheap sc = some (.schedContext y k) → y.scNtfn = some n)
    {x : Unit × State Unit} (h1 : x ∈ ((Fl4SpecA64.doUnbindNtfnSc n sc : SMonad Unit Unit) σ).1) : Links x.2 := by
  unfold Fl4SpecA64.doUnbindNtfnSc setNtfnObjRef updateSkObjRef setScObjRef at h1
  obtain ⟨⟨u1, s1⟩, h2, h3⟩ := bind_mem h1
  obtain ⟨⟨nt', s0'⟩, hg', g'⟩ := bind_mem h2
  obtain ⟨hk', es'⟩ := getNotification_mem hg'
  dsimp only at hk' es' g'
  subst es'
  have hnn : nt' = nt := by
    rw [hk] at hk'
    exact (KernelObject.notification.inj (Option.some.inj hk')).symm
  subst hnn
  obtain ⟨old, hk'', e1⟩ := setNotification_mem g'
  have hoo : old = nt' := by
    rw [hk] at hk''
    exact (KernelObject.notification.inj (Option.some.inj hk'')).symm
  subst hoo
  cases e1
  unfold Fl4SpecA64.updateSchedContext at h3
  obtain ⟨y2, hy2, g2⟩ := bind_mem h3
  obtain ⟨ko, hko, e2⟩ := getObject_memC hy2
  subst e2
  cases ko with
  | schedContext sc' k =>
    dsimp only at g2
    unfold setSchedContext at g2
    obtain ⟨_, _, e3⟩ := setObject_memC g2
    subst e3
    have hsn : sc ≠ n := by
      rintro rfl
      rw [upd_eq] at hko
      cases hko
    have hsk : s0'.kheap sc = some (.schedContext sc' k) := by
      rw [upd_ne hsn] at hko
      exact hko
    have capA : CapKeepS s0' (updHeap s0' n (.notification (ntfnScUpdate (fun _ => none) old))) :=
      fun c _ hav => avail_write (new := .notification (ntfnScUpdate (fun _ => none) old)) hk
        ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav
    have capB : CapKeepS (updHeap s0' n (.notification (ntfnScUpdate (fun _ => none) old)))
        (updHeap (updHeap s0' n (.notification (ntfnScUpdate (fun _ => none) old))) sc
          (.schedContext (scNtfnUpdate (fun _ => none) sc') k)) :=
      fun c _ hav => avail_write (new := .schedContext (scNtfnUpdate (fun _ => none) sc') k) hko
        ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q y' k' n' h1 hne h2
      by_cases hq : q = sc
      · subst hq
        rw [upd_eq] at h1
        have := (KernelObject.schedContext.inj (Option.some.inj h1)).1
        subst this
        simp [scNtfnUpdate] at h2
      · rw [upd_ne hq] at h1
        by_cases hqn : q = n
        · subst hqn
          rw [upd_eq] at h1
          cases h1
        · rw [upd_ne hqn] at h1
          obtain ⟨z, hz, hzs⟩ := h.scNtfn q y' k' n' h1 hne h2
          have hn'sc : n' ≠ sc := by
            rintro rfl
            rw [hsk] at hz
            cases hz
          by_cases hnn : n' = n
          · subst hnn
            rw [hk] at hz
            cases hz
            exact absurd (Option.some.inj (hzs.symm.trans hsc)) hq
          · exact ⟨z, by rw [upd_ne hn'sc, upd_ne hnn]; exact hz, hzs⟩
    · intro p nm z sc2 y k2 hz1 hz2 hz3
      obtain ⟨b, rr, av⟩ := nm
      have nm0 : NamedNtfn s0' p := ⟨b, rr, capA _ (Or.inl (Or.inr (Or.inl ⟨p, b, rr, rfl⟩)))
        (capB _ (Or.inl (Or.inr (Or.inl ⟨p, b, rr, rfl⟩))) av)⟩
      have hps : p ≠ sc := by
        rintro rfl
        rw [upd_eq] at hz1
        cases hz1
      rw [upd_ne hps] at hz1
      by_cases hpn : p = n
      · subst hpn
        rw [upd_eq] at hz1
        have := KernelObject.notification.inj (Option.some.inj hz1)
        subst this
        simp [ntfnScUpdate] at hz2
      · rw [upd_ne hpn] at hz1
        by_cases hs2 : sc2 = sc
        · subst hs2
          rw [upd_eq] at hz3
          have := (KernelObject.schedContext.inj (Option.some.inj hz3)).1
          subst this
          have P2n := hP2 sc' k hsk
          have P2p := h.ntfnSc p nm0 z sc2 sc' k hz1 hz2 hsk
          exact absurd (Option.some.inj (P2n.symm.trans P2p)).symm hpn
        · rw [upd_ne hs2] at hz3
          by_cases hs2n : sc2 = n
          · subst hs2n
            rw [upd_eq] at hz3
            cases hz3
          · rw [upd_ne hs2n] at hz3
            exact h.ntfnSc p nm0 z sc2 y k2 hz1 hz2 hz3
    · intro sc2 n2 av
      exact h.noIdleSc sc2 n2 (capA _ (Or.inr ⟨sc2, n2, rfl⟩) (capB _ (Or.inr ⟨sc2, n2, rfl⟩) av))
    · exact h.yl.keep ((YK.write hk (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
        (fun _ _ e => by cases e)).trans
        (YK.write hko (fun _ e => by cases e) (fun _ e => by cases e)
          (fun y2 k2 e => by cases e; exact ⟨sc', k, rfl, rfl⟩) (fun y2 k2 e => by cases e; exact ⟨_, _, rfl, rfl⟩)))
  | _ => simp [NonDet.fail] at g2


theorem Links.maybeUnbindNtfn {σ : State Unit} (h : Links σ) {n : ObjRef} (hn : NamedNtfn σ n)
    {x : Unit × State Unit} (hx : x ∈ ((Fl4SpecA64.schedContextMaybeUnbindNtfn n : SMonad Unit Unit) σ).1) :
    Links x.2 := by
  unfold Fl4SpecA64.schedContextMaybeUnbindNtfn getNtfnObjRef getSkObjRef at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es hy'
  subst es
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hsc : nt.ntfnSc with
  | none =>
    rw [hsc] at h1
    have e : x = ((), s0) := h1
    subst e
    exact h
  | some sc =>
    rw [hsc] at h1
    exact Links.doUnbindNtfnSc h hk hsc (fun y k hy => h.ntfnSc n hn nt sc y k hk hsc hy) h1

/-- **`schedContextUnbindNtfn`** of a context no cap-free idle exception applies to (`sc ≠ idle_sc_ptr`). -/
theorem Links.unbindNtfn {σ : State Unit} (h : Links σ) {sc : ObjRef} (hne : sc ≠ idleScPtr)
    {x : Unit × State Unit} (hx : x ∈ ((Fl4SpecA64.schedContextUnbindNtfn sc : SMonad Unit Unit) σ).1) :
    Links x.2 := by
  unfold Fl4SpecA64.schedContextUnbindNtfn getScObjRef at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨⟨scv, s0⟩, hg, hy'⟩ := bind_mem hy
  unfold Fl4SpecA64.getSchedContext at hg
  obtain ⟨⟨ko, sa⟩, hg1, hg2⟩ := bind_mem hg
  obtain ⟨ko', hko, e⟩ := getObject_memC hg1
  cases e
  dsimp only at hg2
  cases ko with
  | schedContext sc0 k =>
    have e0 := pure_mem hg2
    cases e0
    have e := pure_mem hy'
    subst e
    dsimp only at h1
    cases hn : scv.scNtfn with
    | none =>
      rw [hn] at h1
      have e := pure_mem (show x ∈ ((Pure.pure () : SMonad Unit Unit) _).1 from h1)
      subst e
      exact h
    | some n =>
      rw [hn] at h1
      obtain ⟨z, hz, hzs⟩ := h.scNtfn sc scv k n hko hne hn
      exact Links.doUnbindNtfnSc h hz hzs (fun y2 k2 hy2 => by
        rw [hko] at hy2
        have := (KernelObject.schedContext.inj (Option.some.inj hy2)).1
        subst this
        exact hn) h1
  | _ => simp [NonDet.fail] at hg2

end

end Fl4ProofsA64.P4
