/-
# P2 (sync, Track D-a2a): **the replay record under stale reads** (`InvRU`; DESIGN §9 item 4, Half 1)

`InvR` (`Fl4P2Base/SerialR.lean`) pins every readable word at the start (`AdmR`); `StepR`'s stale reads may return
any value of a user word, readable yet untracked. This module rebuilds the record in a new file with `AdmRU U`
(pinned off `U` only) and a value-carrying `racyRU`: `LocRecU`, `InvRU`, **`InvRU.stepR`**, `hw`, `leave_run`.
Side conditions of `stepR` (derived from the layout, `U = K.user`; no premise): `hUW` (a started path writes no word
of `U`), `hRU` (a `rd` is of no word of `U`).
-/
import Fl4P2Base.SerialR
import Fl4P2Base.SafeW

namespace Fl4ProofsA64.P2.SerialRU
open Fl4Proofs.P2.Serial

noncomputable section

variable {A V C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]

def AdmRU (U : A → Prop) (s0 : Cfg A V C L) (d : C) (ν : A → V) : Prop :=
  (∀ x, Perm s0 d x → ¬ U x → ν x = s0.mem x) ∧
    (∀ x, (s0.ko x = .gate ∨ s0.ko x = .core d) → s0.cls x (ν x) = s0.cls x (s0.mem x))

structure LocRecU (U : A → Prop) (s : Cfg A V C L) (d : C) (e : RecD A V C L) (q : Prog A V L) (W : Set A) :
    Prop where
  run : ∀ ν, AdmRU U e.s0 d ν → (∀ x ∈ e.P, ν x = e.ρ x) →
    ∀ m', RunD q (mix W s.mem ν) m' → RunD e.b ν m'
  once : ∀ ν, AdmRU U e.s0 d ν → (∀ x ∈ e.P, ν x = e.ρ x) → OnceD e.P q (mix W s.mem ν)
  adm : AdmRU U e.s0 d e.ρ
  perm : ∀ x, Perm s d x ↔ Perm e.s0 d x
  ko : s.ko = e.s0.ko
  cls : s.cls = e.s0.cls
  stab : ∀ x, x ∉ W → Perm s d x → s.mem x = e.s0.mem x
  clsM : ∀ x, x ∉ W → (s.ko x = .gate ∨ s.ko x = .core d) → s.cls x (s.mem x) = s.cls x (e.s0.mem x)

def RecOKU (U : A → Prop) (s : Cfg A V C L) (R : C → Option (RecD A V C L)) : Prop :=
  ∀ d e, R d = some e → ∃ p0 q W, s.ph d = .loc p0 q W ∧ LocRecU U s d e q W

structure InvRU (U : A → Prop) (m0 : A → V) (s : Cfg A V C L) (H : A → V) (R : C → Option (RecD A V C L)) :
    Prop where
  inv : InvH m0 s H
  recs : RecOKU U s R

def StartOnceU (U : A → Prop) (s : Cfg A V C L) (c : C) : Prop :=
  ∀ p0 k W, s.ph c = .loc p0 (.start k) W → ∀ ν, AdmRU U s c ν → OnceD ∅ k ν

open Classical in
def racyRU (U : A → Prop) (s : Cfg A V C L) (c : C) (e : RecD A V C L) (a : A) (v : V) : RecD A V C L :=
  { e with ρ := if Perm s c a ∧ ¬ U a then e.ρ else Function.update e.ρ a v, P := insert a e.P }

variable {U : A → Prop}

theorem racyRU_pos {s : Cfg A V C L} {c : C} {e : RecD A V C L} {a : A} {v : V} (hp : Perm s c a ∧ ¬ U a) :
    (racyRU U s c e a v).ρ = e.ρ := if_pos hp

theorem racyRU_neg {s : Cfg A V C L} {c : C} {e : RecD A V C L} {a : A} {v : V} (hp : ¬ (Perm s c a ∧ ¬ U a)) :
    (racyRU U s c e a v).ρ = Function.update e.ρ a v := if_neg hp

section rec
variable {s s' : Cfg A V C L} {c d : C} {e : RecD A V C L} {q : Prog A V L} {W : Set A}
theorem LocRecU.frame (I : LocRecU U s d e q W) (hp : ∀ x, Perm s' d x ↔ Perm s d x) (hko : s'.ko = s.ko)
    (hcl : s'.cls = s.cls)
    (hm : ∀ x, s'.mem x ≠ s.mem x → ¬ Perm s d x ∧ x ∉ W ∧
      ((s.ko x = .gate ∨ s.ko x = .core d) → s.cls x (s'.mem x) = s.cls x (s.mem x))) :
    LocRecU U s' d e q W := by
  have hmix : ∀ ν : A → V, mix W s'.mem ν = mix W s.mem ν := by
    intro ν; funext x
    by_cases hx : x ∈ W
    · rw [mix_mem hx, mix_mem hx]
      by_contra hne; exact (hm x hne).2.1 hx
    · rw [mix_nmem hx, mix_nmem hx]
  refine ⟨fun ν h1 h2 m' hr => I.run ν h1 h2 m' (by rw [← hmix ν]; exact hr),
    fun ν h1 h2 => by rw [hmix ν]; exact I.once ν h1 h2, I.adm, fun x => (hp x).trans (I.perm x),
    hko.trans I.ko, hcl.trans I.cls, fun x hx hpx => ?_, fun x hx hk => ?_⟩
  · have hpx' := (hp x).mp hpx
    have he : s'.mem x = s.mem x := by
      by_contra hne; exact (hm x hne).1 hpx'
    rw [he]; exact I.stab x hx hpx'
  · rw [hko] at hk; rw [hcl]
    by_cases hne : s'.mem x = s.mem x
    · rw [hne]; exact I.clsM x hx hk
    · rw [(hm x hne).2.2 hk]; exact I.clsM x hx hk
theorem LocRecU.val (I : LocRecU U s c e q W) {ν : A → V} (hν : AdmRU U e.s0 c ν) {a : A} (hp : Perm s c a) (hu : ¬ U a) :
    mix W s.mem ν a = s.mem a := by
  by_cases haW : a ∈ W
  · exact mix_mem haW
  · rw [mix_nmem haW, hν.1 a ((I.perm a).mp hp) hu, I.stab a haW hp]
theorem racyRU_P {a : A} {v : V} (ha : a ∉ e.P) {ν : A → V}
    (hρ : ∀ x ∈ (racyRU U s c e a v).P, ν x = (racyRU U s c e a v).ρ x) : ∀ x ∈ e.P, ν x = e.ρ x := by
  intro x hx
  have hxa : x ≠ a := by rintro rfl; exact ha hx
  rw [hρ x (Set.mem_insert_of_mem a hx)]
  by_cases hp : Perm s c a ∧ ¬ U a
  · rw [racyRU_pos hp]
  · rw [racyRU_neg hp, Function.update_of_ne hxa]
theorem LocRecU.racyRU_val (I : LocRecU U s c e q W) (hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x) {a : A} {v : V}
    {ν : A → V} (hv : (Perm s c a ∧ ¬ U a) → v = s.mem a) (hν : AdmRU U e.s0 c ν)
    (hρ : ∀ x ∈ (racyRU U s c e a v).P, ν x = (racyRU U s c e a v).ρ x) : mix W s.mem ν a = v := by
  by_cases hp : Perm s c a ∧ ¬ U a
  · rw [hv hp]; exact I.val hν hp.1 hp.2
  · have haW : a ∉ W := fun h => hp (hW a h)
    rw [mix_nmem haW, hρ a (Set.mem_insert a e.P), racyRU_neg hp, Function.update_self]
theorem LocRecU.racyRU_adm (I : LocRecU U s c e q W) (hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x) (a : A) {v : V}
    (hvc : (s.ko a = .gate ∨ s.ko a = .core c) → s.cls a v = s.cls a (s.mem a)) :
    AdmRU U e.s0 c (racyRU U s c e a v).ρ := by
  by_cases hp : Perm s c a ∧ ¬ U a
  · rw [racyRU_pos hp]; exact I.adm
  · rw [racyRU_neg hp]
    have haW : a ∉ W := fun h => hp (hW a h)
    refine ⟨fun x hx hxu => ?_, fun x hx => ?_⟩
    · have hxa : x ≠ a := by rintro rfl; exact hp ⟨(I.perm x).mpr hx, hxu⟩
      rw [Function.update_of_ne hxa]; exact I.adm.1 x hx hxu
    · by_cases hxa : x = a
      · subst hxa
        rw [Function.update_self]
        have h1 := I.clsM x haW (by rw [I.ko]; exact hx)
        have h2 := hvc (by rw [I.ko]; exact hx)
        rw [I.cls] at h1 h2
        exact h2.trans h1
      · rw [Function.update_of_ne hxa]; exact I.adm.2 x hx
variable {p0 : Prog A V L} {a : A} {k : V → Prog A V L}
theorem LocRecU.rd (I : LocRecU U s c e (.rd a k) W) (hp : Perm s c a) (hu : ¬ U a) :
    LocRecU U { s with ph := Function.update s.ph c (.loc p0 (k (s.mem a)) W) } c e (k (s.mem a)) W := by
  refine ⟨fun ν hν hρ m' hr => I.run ν hν hρ m' (.rd ?_), fun ν hν hρ => ?_, I.adm, I.perm, I.ko, I.cls,
    I.stab, I.clsM⟩
  · change RunD (k (s.mem a)) (mix W s.mem ν) m' at hr
    rw [I.val hν hp hu]; exact hr
  · have h := onceD_rd.mp (I.once ν hν hρ)
    rw [I.val hν hp hu] at h; exact h
theorem LocRecU.rds (I : LocRecU U s c e (.rds a k) W) (hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x) {v : V}
    (hv : (Perm s c a ∧ ¬ U a) → v = s.mem a)
    (hvc : (s.ko a = .gate ∨ s.ko a = .core c) → s.cls a v = s.cls a (s.mem a)) :
    LocRecU U { s with ph := Function.update s.ph c (.loc p0 (k v) W) } c (racyRU U s c e a v) (k v) W := by
  have ha : a ∉ e.P := (onceD_rds.mp (I.once e.ρ I.adm (fun _ _ => rfl))).1
  refine ⟨fun ν hν hρ m' hr => I.run ν hν (racyRU_P ha hρ) m' (.rds ?_), fun ν hν hρ => ?_,
    I.racyRU_adm hW a hvc, I.perm, I.ko, I.cls, I.stab, I.clsM⟩
  · change RunD (k v) (mix W s.mem ν) m' at hr
    rw [I.racyRU_val hW hv hν hρ]; exact hr
  · have h := (onceD_rds.mp (I.once ν hν (racyRU_P ha hρ))).2
    rw [I.racyRU_val hW hv hν hρ] at h; exact h
theorem LocRecU.rdc {K : V → V → Prop} (I : LocRecU U s c e (.rdc a K k) W) (hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x) :
    LocRecU U { s with ph := Function.update s.ph c (.loc p0 (k (s.mem a)) W) } c (racyRU U s c e a (s.mem a))
      (k (s.mem a)) W := by
  have ha : a ∉ e.P := (onceD_rdc.mp (I.once e.ρ I.adm (fun _ _ => rfl))).1
  refine ⟨fun ν hν hρ m' hr => ?_, fun ν hν hρ => ?_,
    I.racyRU_adm hW a (fun _ => rfl), I.perm, I.ko, I.cls, I.stab, I.clsM⟩
  · have h := onceD_rdc.mp (I.once ν hν (racyRU_P ha hρ))
    refine I.run ν hν (racyRU_P ha hρ) m' (.rdc h.2.1 ?_)
    change RunD (k (s.mem a)) (mix W s.mem ν) m' at hr
    rw [I.racyRU_val hW (fun _ => rfl) hν hρ]; exact hr
  · have h := (onceD_rdc.mp (I.once ν hν (racyRU_P ha hρ))).2.2
    rw [I.racyRU_val hW (fun _ => rfl) hν hρ] at h; exact h
theorem LocRecU.wr {v : V} {k : Prog A V L} (I : LocRecU U s c e (.wr a v k) W)
    (hmv : ∀ x, s.own (Function.update s.mem a v) x ≠ s.own s.mem x →
      Held s.lk c (s.own s.mem x) ∧ Held s.lk c (s.own (Function.update s.mem a v) x)) :
    LocRecU U { s with mem := Function.update s.mem a v,
                         ph := Function.update s.ph c (.loc p0 k (insert a W)) } c e k (insert a W) := by
  refine ⟨fun ν hν hρ m' hr => I.run ν hν hρ m' (.wr ?_), fun ν hν hρ => ?_, I.adm,
    fun x => (perm_wr_own hmv x).trans (I.perm x), I.ko, I.cls, fun x hx hpx => ?_, fun x hx hk => ?_⟩
  · change RunD k (mix (insert a W) (Function.update s.mem a v) ν) m' at hr
    rw [mix_upd]; exact hr
  · have h := onceD_wr.mp (I.once ν hν hρ)
    rw [mix_upd] at h; exact h
  · have hxa : x ≠ a := fun h => hx (by rw [h]; exact Set.mem_insert a W)
    have hxW : x ∉ W := fun h => hx (Set.mem_insert_of_mem a h)
    change Function.update s.mem a v x = _
    rw [Function.update_of_ne hxa]; exact I.stab x hxW ((perm_wr_own hmv x).mp hpx)
  · have hxa : x ≠ a := fun h => hx (by rw [h]; exact Set.mem_insert a W)
    have hxW : x ∉ W := fun h => hx (Set.mem_insert_of_mem a h)
    change s.cls x (Function.update s.mem a v x) = _
    rw [Function.update_of_ne hxa]; exact I.clsM x hxW hk
theorem LocRecU.start {k : Prog A V L} (hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x) (hO : ∀ ν, AdmRU U s c ν → OnceD ∅ k ν) :
    LocRecU U { s with ph := Function.update s.ph c (.loc p0 k W) } c (startR s k) k W := by
  have hmix : ∀ ν, AdmRU U s c ν → mix W s.mem ν = ν := fun ν hν => funext fun x => by
    by_cases hx : x ∈ W
    · rw [mix_mem hx, hν.1 x (hW x hx).1 (hW x hx).2]
    · rw [mix_nmem hx]
  refine ⟨fun ν hν _ m' hr => ?_, fun ν hν _ => ?_, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ => Iff.rfl,
    rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · change RunD k (mix W s.mem ν) m' at hr
    rw [hmix ν hν] at hr; exact hr
  · change OnceD ∅ k (mix W s.mem ν)
    rw [hmix ν hν]; exact hO ν hν
theorem LocRecU.other {m0 H : A → V} (I : InvH m0 s H) (hal : Allowed s c) (h : Step s c s')
    (hdc : d ≠ c) (hd : s.ph d = .loc p0 q W) (R : LocRecU U s d e q W) :
    s'.ph d = .loc p0 q W ∧ LocRecU U s' d e q W := by
  have hU : ∀ X : Phase A V L, Function.update s.ph c X d = .loc p0 q W := fun X => by
    rw [Function.update_of_ne hdc]; exact hd
  have tr0 : ∀ s'' : Cfg A V C L, s''.mem = s.mem → s''.lk = s.lk → s''.own = s.own →
      s''.ko = s.ko → s''.cls = s.cls → LocRecU U s'' d e q W := by
    intro s'' h1 h2 h3 h4 h5
    refine R.frame (fun x => ?_) h4 h5 (fun x hx => absurd (by rw [h1]) hx)
    unfold Perm; rw [h1, h2, h3]
  cases h with
  | arm _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | enter _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | back _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rd _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rds _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rdc _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | start _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | take _ _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | scan _ _ _ _ => exact ⟨hd, tr0 _ rfl rfl rfl rfl rfl⟩
  | drain _ _ _ => exact ⟨hd, tr0 _ rfl rfl rfl rfl rfl⟩
  | serial _ _ _ _ _ hg _ _ => exact absurd (by rw [hd]; trivial) (I.clo hg d)
  | lock b _ hb =>
    exact ⟨hU _, R.frame (fun x => or_congr (held_lock_iff hdc hb _) Iff.rfl) rfl rfl
      (fun x hx => absurd rfl hx)⟩
  | leave _ =>
    exact ⟨hU _, R.frame (fun x => or_congr (held_release_iff hdc _) Iff.rfl) rfl rfl
      (fun x hx => absurd rfl hx)⟩
  | @wr p1 a v k W1 hc =>
    simp only [Allowed, hc] at hal
    obtain ⟨hb, hmv, hcl⟩ := hal
    refine ⟨hU _, R.frame (fun x => perm_wr_other hdc hmv x) rfl rfl (fun x hx => ?_)⟩
    have hxa : x = a := by
      by_contra hne; exact hx (Function.update_of_ne hne _ _)
    subst hxa
    refine ⟨fun hp => held_disj (Ne.symm hdc) hb hp,
      fun hxW => held_disj (Ne.symm hdc) hb (Or.inl ((I.loc d p0 q W hd).held x hxW)), fun hk => ?_⟩
    change s.cls x (Function.update s.mem x v x) = _
    rw [Function.update_self]
    rcases hcl with h1 | h1 | h1
    · exact h1
    · exfalso
      rcases hk with h2 | h2 <;> rw [h1] at h2
      · cases h2
      · exact hdc (ClsOwner.core.inj h2).symm
    · exfalso
      rcases hk with h2 | h2 <;> rw [h1] at h2 <;> cases h2
theorem LocRecU.otherR {m0 H : A → V} {p0 : Prog A V L} (I : InvH m0 s H) (hal : Allowed s c)
    (h : StepR U s c s') (hdc : d ≠ c) (hd : s.ph d = .loc p0 q W) (R : LocRecU U s d e q W) :
    s'.ph d = .loc p0 q W ∧ LocRecU U s' d e q W := by
  cases h with
  | step h => exact LocRecU.other I hal h hdc hd R
  | rdsW _ _ _ _ _ | rdsC _ _ _ _ _ =>
    exact ⟨(Function.update_of_ne hdc _ _).trans hd, R.frame (fun x => Iff.rfl) rfl rfl (fun x hx => absurd rfl hx)⟩
theorem LocRecU.hw {m0 H : A → V} (R : LocRecU U s d e q W) (I : InvH m0 s H) {a : A} {x : V} {l : L}
    (h : HwWr s a x l) (hd : s.ph d = .loc p0 q W) : LocRecU U (hwCfg s a x) d e q W := by
  refine R.frame (fun y => ?_) rfl rfl (fun y hy => ?_)
  · change (Held s.lk d (s.own (Function.update s.mem a x) y) ∨
      s.own (Function.update s.mem a x) y = .gate) ↔ Perm s d y
    rw [h.keep]; exact Iff.rfl
  · have hya : y = a := by
      by_contra hne; exact hy (Function.update_of_ne hne _ _)
    subst hya
    refine ⟨fun hp => h.ne_of_perm hp rfl,
      fun hyW => h.ne_of_held ((I.loc d p0 q W hd).held y hyW) rfl, fun hk => ?_⟩
    rw [h.ko] at hk; rcases hk with hk | hk <;> cases hk
end rec
/-! ## The invariant -/
theorem InvRU.stepR {m0 H : A → V} {s s' : Cfg A V C L} {R : C → Option (RecD A V C L)} {c : C}
    (I : InvRU U m0 s H R) (hal : Allowed s c) (h : StepR U s c s') (hS : StartOnceU U s c)
    (hUW : ∀ p0 q W, s.ph c = .loc p0 q W → ∀ x ∈ W, ¬ U x)
    (hRU : ∀ p0 a k W, s.ph c = .loc p0 (.rd a k) W → ¬ U a) :
    ∃ H' R', InvRU U m0 s' H' R' ∧ (s'.log = s.log → H' = H) ∧
      (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) ∧
      (∀ d, d ≠ c → R' d = R d) ∧ RecFrom s c R (R' c) := by
  obtain ⟨IH, IR⟩ := I
  have fin : ∀ (H' : A → V) (o : Option (RecD A V C L)), InvH m0 s' H' →
      (∀ e', o = some e' → ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRecU U s' c e' q W) →
      (s'.log = s.log → H' = H) →
      (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) → RecFrom s c R o →
      ∃ H' R', InvRU U m0 s' H' R' ∧ (s'.log = s.log → H' = H) ∧
        (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) ∧
        (∀ d, d ≠ c → R' d = R d) ∧ RecFrom s c R (R' c) := by
    intro H' o IH' ho h1 h2 h3
    refine ⟨H', Function.update R c o, ⟨IH', fun d e' hd => ?_⟩, h1, h2,
      fun d hdc => Function.update_of_ne hdc _ _, by rw [Function.update_self]; exact h3⟩
    by_cases hdc : d = c
    · rw [hdc, Function.update_self] at hd; rw [hdc]; exact ho e' hd
    · rw [Function.update_of_ne hdc] at hd
      obtain ⟨p0, q, W, hph, hr⟩ := IR d e' hd
      obtain ⟨h1', h2'⟩ := LocRecU.otherR IH hal h hdc hph hr
      exact ⟨p0, q, W, h1', h2'⟩
  have nk : ∀ e', (none : Option (RecD A V C L)) = some e' →
      ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRecU U s' c e' q W := fun _ h => by cases h
  have nf : RecFrom s c R none := fun _ h => by cases h
  cases h with
  | step h =>
    cases h with
    | arm p hc =>
      exact fin H none (inv_phase IH (Phase.arm_not_loc p) (by rw [hc]; exact Phase.idle_not_loc)) nk
        (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | enter hc hg =>
      exact fin H none (inv_enter IH hc hg) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | back hc _ =>
      exact fin H none (inv_phase IH Phase.idle_not_loc (by rw [hc]; exact Phase.arm_not_loc _)) nk
        (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | @rd p0 a k W hc =>
      simp only [Allowed, hc] at hal
      refine fin H (R c) (inv_rd IH hc hal) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e', he, rfl, rfl⟩)
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e' he
      rw [hc] at hph; cases hph
      exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rd hal (hRU p0 a k W hc)⟩
    | @rds p0 a k W hc =>
      have hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x := fun x hx =>
        ⟨Or.inl ((IH.loc c p0 _ W hc).held x hx), hUW p0 _ W hc x hx⟩
      cases hRc : R c with
      | none => exact fin H none (inv_rds IH hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
        rw [hc] at hph; cases hph
        refine fin H (some (racyRU U s c e a (s.mem a))) (inv_rds IH hc) (fun e' he => ?_) (fun _ => rfl)
          (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
        · cases he; exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rds hW (fun _ => rfl) (fun _ => rfl)⟩
        · cases he; rfl
        · cases he; rfl
    | @rdc p0 a K k W hc =>
      simp only [Allowed, hc] at hal
      have hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x := fun x hx =>
        ⟨Or.inl ((IH.loc c p0 _ W hc).held x hx), hUW p0 _ W hc x hx⟩
      cases hRc : R c with
      | none =>
        exact fin H none (inv_rdc IH hc hal.1 hal.2) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
        rw [hc] at hph; cases hph
        refine fin H (some (racyRU U s c e a (s.mem a))) (inv_rdc IH hc hal.1 hal.2) (fun e' he => ?_) (fun _ => rfl)
          (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
        · cases he; exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rdc hW⟩
        · cases he; rfl
        · cases he; rfl
    | @start p0 k W hc =>
      have hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x := fun x hx =>
        ⟨Or.inl ((IH.loc c p0 _ W hc).held x hx), hUW p0 _ W hc x hx⟩
      exact fin H (some (startR s k)) (inv_start IH hc)
        (fun e' he => by cases he; exact ⟨p0, k, W, Function.update_self .., LocRecU.start hW (hS p0 k W hc)⟩)
        (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim)
        (fun e' he => by cases he; exact Or.inr ⟨p0, W, hc, rfl⟩)
    | @wr p0 a v k W hc =>
      simp only [Allowed, hc] at hal
      obtain ⟨hb, hmv, hcl⟩ := hal
      refine fin H (R c) (inv_wr IH hc hb hmv hcl) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e', he, rfl, rfl⟩)
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e' he
      rw [hc] at hph; cases hph
      exact ⟨p0, k, insert a W, Function.update_self .., hr.wr hmv⟩
    | lock b hc hb =>
      exact fin H none (inv_lock IH hc b hb) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | @leave p0 W hc =>
      exact fin (mix W s.mem H) none (inv_leave IH hc) nk
        (fun hl => absurd (congrArg List.length hl) (by simp))
        (fun p0' W' h' _ => by rw [hc] at h'; cases h'; rfl) nf
    | take p hc _ =>
      exact fin H none (inv_take IH p hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | scan e _ _ hd =>
      exact fin H none (inv_scan IH e hd) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | drain _ hg hall =>
      exact fin H none (inv_drain IH hg hall) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | serial keep own' cls' ko' _ hg hc hr =>
      exact fin _ none (inv_serial IH keep own' cls' ko' hg hr) nk
        (fun hl => absurd (congrArg List.length hl) (by simp))
        (fun p0' W' h' _ => by rw [hc] at h'; cases h') nf
  | @rdsW p0 a k W v hc hpu hg hcr =>
    have hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x := fun x hx =>
      ⟨Or.inl ((IH.loc c p0 _ W hc).held x hx), hUW p0 _ W hc x hx⟩
    cases hRc : R c with
    | none => exact fin H none (inv_rdsW IH v hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
      rw [hc] at hph; cases hph
      refine fin H (some (racyRU U s c e a v)) (inv_rdsW IH v hc) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
      · cases he
        exact ⟨p0, k v, W, Function.update_self .., hr.rds hW
          (fun hp => by rcases hpu with h | h; exacts [absurd hp.1 h, absurd h hp.2])
          (fun hk => by rcases hk with h | h; exacts [absurd h hg, absurd h hcr])⟩
      · cases he; rfl
      · cases he; rfl
  | @rdsC p0 a k W v hc hpu hk hcl =>
    have hW : ∀ x ∈ W, Perm s c x ∧ ¬ U x := fun x hx =>
      ⟨Or.inl ((IH.loc c p0 _ W hc).held x hx), hUW p0 _ W hc x hx⟩
    cases hRc : R c with
    | none => exact fin H none (inv_rdsW IH v hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
      rw [hc] at hph; cases hph
      refine fin H (some (racyRU U s c e a v)) (inv_rdsW IH v hc) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
      · cases he
        exact ⟨p0, k v, W, Function.update_self .., hr.rds hW
          (fun hp => by rcases hpu with h | h; exacts [absurd hp.1 h, absurd h hp.2]) (fun _ => hcl)⟩
      · cases he; rfl
      · cases he; rfl
theorem InvRU.hw {m0 H : A → V} {s : Cfg A V C L} {R : C → Option (RecD A V C L)} (I : InvRU U m0 s H R)
    {a : A} {x : V} {l : L} (h : HwWr s a x l) : InvRU U m0 (hwCfg s a x) (Function.update H a x) R := by
  refine ⟨inv_hw I.inv h, fun d e hd => ?_⟩
  obtain ⟨p0, q, W, hph, hr⟩ := I.recs d e hd
  exact ⟨p0, q, W, hph, hr.hw I.inv h hph⟩
/-- **At `leave`, the body is one deterministic run** from the admissible read memory `ρ`. -/
theorem InvRU.leave_run {m0 H : A → V} {s : Cfg A V C L} {R : C → Option (RecD A V C L)} {c : C}
    {p0 : Prog A V L} {W : Set A} {e : RecD A V C L} (I : InvRU U m0 s H R) (hc : s.ph c = .loc p0 .done W)
    (hR : R c = some e) : RunD e.b e.ρ (mix W s.mem e.ρ) ∧ AdmRU U e.s0 c e.ρ := by
  obtain ⟨p0', q, W', hph, hr⟩ := I.recs c e hR
  rw [hc] at hph; cases hph
  exact ⟨hr.run e.ρ hr.adm (fun _ _ => rfl) _ (.done _), hr.adm⟩
end
end Fl4ProofsA64.P2.SerialRU
