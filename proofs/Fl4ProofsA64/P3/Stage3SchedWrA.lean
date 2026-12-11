/-
P3 (aarch64, A64-P3 Stage-3 integration; `stage3-schedpres-contract.md` §5, ruling of 2026-12-03 00:33Z C):
**`JStage3A` across a scheduler step**.

* **`SchedStepWA`**: the write set of a scheduler step, `MWrA` together with the per-step TCB words `TcbStepWA`
  (every word of a TCB of `Z.T` from offset 224, so the state word 3328 and the registers, except the two VCPU links).
* **`stepW_off…A`**: the written words miss the `OS` slots, the typed heap's slots, the IRQ-state words and every
  VSpace / Stage-2 / unmapped-table / VCPU word the relation reads.
* **`JStage3A.of_schedWr`** (J7 = `J7A`): the record at the post state. The caller supplies what the step changes
  (P1's `SysInvA` / queues / pool placement, the scheduler, IPC, MCS and `SInvXA` relations, J5, J7 and the spec
  step `SpecSchedA`); every other field is carried over.

No new premise.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P3.Stage3SchedPresA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The per-step TCB words: everything from offset 224 of a TCB of `T` but the two VCPU links. -/
def TcbStepWA (T : Set U64) (b : U64) : Prop :=
  ∃ t ∈ T, t.val + 224 ≤ b.val ∧ b.val < t.val + 4096 ∧ b ≠ wa t 3664#u64 ∧ b ≠ runVcpuA t

/-- **The write set of a scheduler step** (module docstring). -/
def SchedStepWA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  MWrA (st := st) Z m σ s b ∨ TcbStepWA Z.T b

/-- A written word is an SC word, a kernel-state scheduler word or a per-step TCB word. -/
theorem stepW_casesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b : U64} (h : SchedStepWA (st := st) Z m σ s b) :
    ScFootA Z.C m σ b ∨ SKsA (L.ksb s) b ∨ TcbStepWA Z.T b := by
  rcases h with (h | h | ⟨u, hu, e⟩) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
    have hfit := (H.core.tcbs u hu).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := by
      intro K hK; rw [wa_valm]; omega
    have key : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3664 → K.val ≠ 3672 → b = wa u K →
        u.val + 224 ≤ b.val ∧ b.val < u.val + 4096 ∧ b ≠ wa u 3664#u64 ∧ b ≠ runVcpuA u := by
      intro K h1 h2 h3 h4 e
      subst e
      refine ⟨by rw [hv K h2]; omega, by rw [hv K h2]; omega, fun c => ?_, fun c => ?_⟩
      · have := congrArg UScalar.val c
        rw [hv K h2, hv _ (by simp)] at this
        simp at this
        omega
      · unfold runVcpuA at c
        have := congrArg UScalar.val c
        rw [hv K h2, hv _ (by simp)] at this
        simp at this
        omega
    rcases e with e | e | e | e
    · exact key 3464#u64 (by simp) (by simp) (by simp) (by simp) e
    · exact key 3480#u64 (by simp) (by simp) (by simp) (by simp) e
    · exact key 3488#u64 (by simp) (by simp) (by simp) (by simp) e
    · exact key 3592#u64 (by simp) (by simp) (by simp) (by simp) e
  · exact Or.inr (Or.inr h)

section off
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
  (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

/-- An SC word lies inside its heap SC object (`scSize`). -/
theorem JStage3A.scFoot_heapA {b : U64} (h : ScFootA Z.C m σ b) :
    ∃ c ∈ Z.C, ∃ z, H c = some (.sc z) ∧ InSC c (H.scBits c) b := by
  obtain ⟨c, hc, x, k, hk, h1, h2⟩ := h
  have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
  obtain ⟨z, hz⟩ := hcH
  refine ⟨c, hc, z, hz, h1, lt_of_lt_of_le h2 ?_⟩
  have := (J.scSize c hc x k hk).1
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) this) _

/-- A word of a heap object that is no state-block `other` region is off the 128 nodes. -/
theorem JStage3A.heap_offNodesA {p b : U64} {k : HKind} (hp : H p = some k) (h1 : p.val ≤ b.val)
    (h2 : b.val < p.val + 2 ^ k.bits) :
    ¬ ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := by
  rintro ⟨n1, n2⟩
  by_cases ho : ∃ z, k = .other z
  · obtain ⟨z, rfl⟩ := ho
    simp only [HKind.bits] at h2
    rcases J.ko.2 p z hp with h | h | h | h <;> omega
  · have := J.ko.1 p k hp (fun z e => ho ⟨z, e⟩)
    omega

/-- **A heap word outside the SCs and the kernel globals is not written.** -/
theorem JStage3A.omega_offStepA {b : U64} (hΩ : b ∈ H.omega)
    (hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) b)
    (hg : ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b) : ¬ SchedStepWA (st := st) Z m σ s b := by
  intro hw
  obtain ⟨Q, R', q⟩ := J.sys.ent.bxi.1
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, h1, h2, -⟩
  · obtain ⟨c, hc, z, hz, hin⟩ := J.scFoot_heapA h
    exact hsc c ⟨z, hz⟩ hin
  · have h' : ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 224) ∨
        ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := by
      unfold SKsA at h; omega
    rcases h' with ⟨h1, h2⟩ | h
    · refine hg ⟨BitVec.ofNat 64 (b.val - (L.ksb s).val)⟩ ?_ ?_
      all_goals
        have e : (⟨BitVec.ofNat 64 (b.val - (L.ksb s).val)⟩ : U64).val = b.val - (L.ksb s).val := by
          show (BitVec.ofNat 64 _).toNat = _
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      · omega
      · exact UScalar.eq_of_val_eq (by rw [wa_valm, e]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · obtain ⟨-, p, k, hp, -, hin⟩ := hΩ
      exact J.heap_offNodesA hp hin.1 hin.2 h
  · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have := (q.omega b hΩ).2.1 t htH
    omega

/-- **The VSpace, Stage-2 and unmapped-table words are not written** (`VrOK` at `J7A`'s link). -/
theorem JStage3A.vsr_offStepA {Pt Ub : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt) {b : U64} (h : VsR (L.ksb s) Pt b)
    (hna : ¬ AsW (L.ksb s) b) : ¬ SchedStepWA (st := st) Z m σ s b :=
  J.omega_offStepA (vr.om b h) (vr.sc b h) (vr.ks b h)

/-- (record edit #8b-B1) An `OS` slot word is off the domain-schedule words. -/
theorem JStage3A.os_domA {y b : U64} (hy : y ∈ OS) (h1 : y.val ≤ b.val) (h2 : b.val < y.val + 32)
    (hd : DomW (L.ksb s) b) : False := by
  obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit
  exact J.sys.sysl.ly.kslo o ho y hy (by rw [eo]; exact ⟨h1, h2⟩)

/-- (record edit #8b-B1) **A cap-slot word is off the domain-schedule words**. -/
theorem JStage3A.capw_domA {b : U64} (hc : W7.CapW H.tcbs {b | InOS OS b} ∅ b) (hd : DomW (L.ksb s) b) : False := by
  obtain ⟨Q, R', q⟩ := J.sys.ent.bxi.1
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  rcases hc with ⟨t, ht, K, hK, e⟩ | ⟨⟨y, hy, y1, y2⟩, -⟩
  · have ev : b.val = t.val + K.val := by rw [e]; exact field_val (q.tcbs t ht) (K := K) (by omega)
    have := J.sr.tcb_ks (show t ∈ Z.T by rw [← J.tcbs]; exact ht)
    unfold DomW at hd
    unfold ksSizeA at this
    omega
  · exact J.os_domA hy y1 y2 hd

/-- **An `OS` slot word is not written.** -/
theorem JStage3A.os_offStepA {b : U64} (hb : Aligned b) (h : InOS OS b) : ¬ SchedStepWA (st := st) Z m σ s b := by
  intro hw
  obtain ⟨Q, R', q⟩ := J.sys.ent.bxi.1
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have cap : W7.CapW H.tcbs H.omega H.frame b := inOS_capw J.sys.ent.os hb h
  obtain ⟨y, hy, y1, y2⟩ := h
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, h1, h2, -⟩
  · obtain ⟨c, hc, z, hz, c1, c2⟩ := J.scFoot_heapA h
    have := J.ap.sca y hy c ⟨z, hz⟩
    omega
  · have h' : ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 224) ∨
        ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := by
      unfold SKsA at h; omega
    rcases h' with ⟨h1, h2⟩ | h
    · have e : (⟨BitVec.ofNat 64 (b.val - (L.ksb s).val)⟩ : U64).val = b.val - (L.ksb s).val := by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have eb : wa (L.ksb s) ⟨BitVec.ofNat 64 (b.val - (L.ksb s).val)⟩ = b :=
        UScalar.eq_of_val_eq (by rw [wa_valm, e]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact J.sys.sysl.ly.kslo _ (by rw [e]; omega) y hy (by rw [eb]; exact ⟨y1, y2⟩)
    · rcases cap with ⟨t, ht, K, hK, e⟩ | ⟨hΩ, -⟩
      · have ev : b.val = t.val + K.val := by rw [e]; exact field_val (q.tcbs t ht) (K := K) (by omega)
        have := J.heap_offNodesA (p := t) (b := b) (k := .tcb) ht (by omega)
          (by simp only [HKind.bits]; omega)
        exact this h
      · obtain ⟨-, p, k, hp, -, hin⟩ := hΩ
        exact J.heap_offNodesA hp hin.1 hin.2 h
  · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hf := tcb4096 (q.tcbs t htH)
    have eK : (⟨BitVec.ofNat 64 (b.val - t.val)⟩ : U64).val = b.val - t.val := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine capw_ne_hi q cap htH (K := ⟨BitVec.ofNat 64 (b.val - t.val)⟩) (by omega) (by omega) ?_
    exact UScalar.eq_of_val_eq (by rw [field_val (q.tcbs t htH) (by omega), eK]; omega)

/-- `OSKeep` across a scheduler step. -/
theorem JStage3A.osKeep_stepA {s' : S} (w : WritesIn st s s' (SchedStepWA (st := st) Z m σ s)) :
    OSKeep st OS s s' := by
  intro y hy
  have hfit := J.sys.ent.os.fit y hy
  have al0 := J.sys.ent.os.al0 hy
  have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
    intro o o1 o2
    have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
    exact w.mem_eq hal (J.os_offStepA hal ⟨y, hy, by omega, by omega⟩)
  have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
    key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩

/-- **A word inside a slot of the typed heap is not written.** -/
theorem JStage3A.slot_offStepA {y b : U64} (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) :
    ¬ SchedStepWA (st := st) Z m σ s b := by
  intro hw
  have P := J.sr.place
  have obj : ∃ p k, Z.th p = some k ∧ p.val ≤ y.val ∧ y.val + 32 ≤ p.val + k.size ∧
      (k = .tcb → y.val + 32 ≤ p.val + 224) := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
      exact ⟨p, k, hk, by omega, by omega, fun e => by
        rw [e, hr] at hk; cases hk⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV P ht hi
      have : i < 7 := hi
      exact ⟨p, k, hk, by omega, by omega, fun _ => by omega⟩
  obtain ⟨p, k, hk, p1, p2, pt⟩ := obj
  have hksz : ksSizeA = 788736 := rfl
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx b ha).1 p k hk
    omega
  · have hin : IrqNodeA (L.ksb s) p →
        (L.ksb s).val + 43232 ≤ b.val ∧ b.val < (L.ksb s).val + 215264 := by
      intro hn
      have ek := P.irqK hk hn
      subst ek
      obtain ⟨i, hi, rfl⟩ := hn
      have ev := irqSlotA_val J.sr.ksFit hi
      have : ObjKindA.size (.cnode 0) = 32 := rfl
      omega
    by_cases hn : IrqNodeA (L.ksb s) p
    · have := hin hn
      unfold SKsA at h; omega
    · have := P.ks p k hk hn
      unfold SKsA at h; omega
  · have hth := (J.sr.thT t).2 ht
    by_cases e : p = t
    · subst e
      rw [hth] at hk
      cases hk
      have := pt rfl
      omega
    · have := P.apart p t k .tcb hk hth e
      have : ObjKindA.size .tcb = 4096 := rfl
      omega

/-- A word of a TCB of `Z.T` at a VCPU link is not written. -/
theorem JStage3A.link_offStepA {t K : U64} (ht : t ∈ Z.T) (hK : K = 3664#u64 ∨ K = 3672#u64) :
    ¬ SchedStepWA (st := st) Z m σ s (wa t K) := by
  intro hw
  have hfit := (J.sr.core.tcbs t ht).fits
  have hKv : K.val = 3664 ∨ K.val = 3672 := by rcases hK with rfl | rfl <;> simp
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨u, hu, u1, u2, n1, n2⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx _ ha).1 t _ hth
    have : ObjKindA.size .tcb = 4096 := rfl
    omega
  · have := J.sr.tcb_ks ht
    unfold SKsA at h
    unfold ksSizeA at this; omega
  · by_cases e : u = t
    · subst e
      rcases hK with rfl | rfl
      · exact n1 rfl
      · exact n2 rfl
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth e
      have : ObjKindA.size .tcb = 4096 := rfl
      omega

/-- An IRQ-state word is not written. -/
theorem JStage3A.irq_offStepA {i : U64} (hi : i.val < 5376) :
    ¬ SchedStepWA (st := st) Z m σ s (irqWordA (L.ksb s) i) := by
  intro hw
  have hv := irqWordA_val J.sr.ksFit hi
  have hksz : ksSizeA = 788736 := rfl
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx _ ha).2
    omega
  · unfold SKsA at h; omega
  · have := J.sr.tcb_ks ht
    omega

/-- An ASID-table word is not written. -/
theorem JStage3A.asid_offStepA {b : U64} (h1 : (L.ksb s).val + 772352 ≤ b.val)
    (h2 : b.val < (L.ksb s).val + 773376) : ¬ SchedStepWA (st := st) Z m σ s b := by
  intro hw
  have hksz : ksSizeA = 788736 := rfl
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx _ ha).2
    omega
  · unfold SKsA at h; omega
  · have := J.sr.tcb_ks ht
    omega

/-- (record edit #8b-B1) A domain-schedule word is not written. -/
theorem JStage3A.dom_offStepA {b : U64} (hd : DomW (L.ksb s) b) : ¬ SchedStepWA (st := st) Z m σ s b := by
  intro hw
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at hd
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx _ ha).2
    omega
  · unfold SKsA at h; omega
  · have := J.sr.tcb_ks ht
    omega

/-! ### Words off the domain-schedule words `DomW` (the advancing `schedule`'s wider write set) -/

/-- A word off the first `223488` bytes of the kernel-state block is off `DomW`. -/
theorem JStage3A.omega_domA {b : U64} (hg : ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b) : ¬ DomW (L.ksb s) b := by
  intro hd
  obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit
  exact hg o (by omega) eo

/-- A word inside a typed slot is off `DomW`. -/
theorem JStage3A.slot_domA {y b : U64} (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) :
    ¬ DomW (L.ksb s) b := by
  intro hd
  have P := J.sr.place
  obtain ⟨p, k, hk, p1, p2⟩ : ∃ p k, Z.th p = some k ∧ p.val ≤ y.val ∧ y.val + 32 ≤ p.val + k.size := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
      exact ⟨p, k, hk, by omega, by omega⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV P ht hi
      have : i < 7 := hi
      exact ⟨p, k, hk, by omega, by omega⟩
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at hd
  by_cases hn : IrqNodeA (L.ksb s) p
  · have ek := P.irqK hk hn
    subst ek
    obtain ⟨i, hi, rfl⟩ := hn
    have ev := irqSlotA_val J.sr.ksFit hi
    have : ObjKindA.size (.cnode 0) = 32 := rfl
    omega
  · have := P.ks p k hk hn
    omega

/-- A word of a TCB of `T` is off `DomW`. -/
theorem JStage3A.tcbK_domA {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) : ¬ DomW (L.ksb s) (wa t K) := by
  intro hd
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have := J.sr.tcb_ks ht
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at hd
  omega

/-- An IRQ-state word is off `DomW`. -/
theorem JStage3A.irq_domA {i : U64} (hi : i.val < 5376) : ¬ DomW (L.ksb s) (irqWordA (L.ksb s) i) := by
  intro hd
  have hv := irqWordA_val J.sr.ksFit hi
  unfold DomW at hd
  omega

/-- `OSKeep` across a scheduler step that may advance the domain schedule. -/
theorem JStage3A.osKeep_stepDA {s' : S}
    (w : WritesIn st s s' (fun b => SchedStepWA (st := st) Z m σ s b ∨ DomW (L.ksb s) b)) :
    OSKeep st OS s s' := by
  intro y hy
  have hfit := J.sys.ent.os.fit y hy
  have al0 := J.sys.ent.os.al0 hy
  have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
    intro o o1 o2
    have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
    exact w.mem_eq hal fun h => h.elim (J.os_offStepA hal ⟨y, hy, by omega, by omega⟩)
      (J.os_domA hy (by omega) (by omega))
  have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
    key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩

/-- (record edit B2) The current core's IPI-pair words are not written. -/
theorem JStage3A.ipi_offStepA {o : U64} (ho : o.val = 120 ∨ o.val = 128) :
    ¬ SchedStepWA (st := st) Z m σ s (L.nodeAt s (L.cpu s) o) := by
  intro hw
  have hksz : ksSizeA = 788736 := rfl
  obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
  rcases stepW_casesA J.sr.toSchedSRN hw with h | h | ⟨t, ht, t1, t2, -⟩
  · obtain ⟨c, hc, x, n', hx, ha⟩ := h
    have := (J.sr.scp.out c hc x n' hx _ ha).2
    omega
  · unfold SKsA at h; omega
  · have := J.sr.tcb_ks ht
    omega

/-- (record edit B2) An IPI-pair word is no cap-slot word. -/
theorem JStage3A.ipi_capwA {o : U64} (ho : o.val = 120 ∨ o.val = 128)
    (h : W7.CapW H.tcbs {b | InOS OS b} ∅ (L.nodeAt s (L.cpu s) o)) : False := by
  obtain ⟨Q, R', q⟩ := J.sys.ent.bxi.1
  have hal : Aligned (L.nodeAt s (L.cpu s) o) := nodeAt_aligned (J.sr.core.nodes _ J.sr.sch.cpuCs) (by omega) (by omega)
  exact capw_ne_node q (os_capw J.sys.ent.os hal h) J.sr.sch.cpuCs (show o.val < 4288 by omega) rfl

/-- (record edit B2) An IPI-pair word is no word of a heap object. -/
theorem JStage3A.ipi_omegaA {o : U64} (ho : o.val = 120 ∨ o.val = 128)
    (hΩ : L.nodeAt s (L.cpu s) o ∈ H.omega) : False := by
  obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
  obtain ⟨-, p, k, hp, -, hin⟩ := hΩ
  exact J.heap_offNodesA hp hin.1 hin.2 (by omega)

/-- (record edit B2) **`ipiZero` across a write off the IPI-pair words.** -/
theorem JStage3A.ipiKeepOf {s' : S} {W : U64 → Prop} (w : WritesIn st s s' W)
    (hW : ∀ o : U64, (o.val = 120 ∨ o.val = 128) → ¬ W (L.nodeAt s (L.cpu s) o)) :
    Sched.SilentScheduleIpiA (st := st) s' :=
  J.ipiZero.keepW w.1 w.2.1 fun o ho =>
    w.mem_eq (nodeAt_aligned (J.sr.core.nodes _ J.sr.sch.cpuCs) (by omega) (by omega)) (hW o ho)

/-- (record edit F4) **The `KERNEL_ROOT` word is the spec's global user VSpace** (`NdOKA.kroot`): the tie `execIdle` /
`execThread` need (`vspace::set_kernel_vm_root` reads that word, `kernelRootWritesA σ` names the spec's). -/
theorem JStage3A.kroot :
  specPtr (L.mem s (Fl4ProofsA64.P1.krA (L := L) s)) = σ.archState.armUsGlobalVspace :=
  J.domOK.kroot

end off

/-- A word at or above the ASID table is off `DomW`. -/
theorem asid_domA {k b : U64} (h1 : k.val + 772352 ≤ b.val) : ¬ DomW k b := by
  intro hd
  unfold DomW at hd
  omega

/-- The footprint reads `Z`'s scheduler ghosts and the state's block base and core only. -/
theorem footA_schedA {Z : XSetsA} {Q : U64 → U64 → List U64} {Rl : U64 → List U64}
    {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s s' : S} (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s) {w : U64}
    (h : FootA (L := L) { { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } with S1 := ∅ } s' w) :
    FootA (L := L) { Z with S1 := ∅ } s w := by
  have hn := fun c o => nodeAt_ksb (L := L) hk c o
  cases h with
  | slot y w hy hw => exact .slot y w hy hw
  | nslot w h =>
    refine .nslot w ?_
    cases h with
    | node c _ hcm ho => simp only [hn] at ho; exact .node c _ hcm ho
    | cur _ ho => simp only [hc, hn] at ho; exact .cur _ ho
    | tcb t _ ht ho => exact .tcb t _ ht ho
    | sc c hcm => exact .sc c hcm
    | vcpu v _ hv hw => exact .vcpu v _ hv hw
    | irq i hi => rw [hk]; exact .irq i hi
    | cur2 _ ho => simp only [hc, hn] at ho; exact .cur2 _ ho
    | glob _ ho => rw [hk] at ho; exact .glob _ ho
    | tcb2 t _ ht ho => exact .tcb2 t _ ht ho
    | sc2 c hcm => exact .sc2 c hcm
    | vs _ hb => rw [hk] at hb; exact .vs _ hb
    | ext _ hb => exact .ext _ hb

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a scheduler step that may advance the domain schedule**: `of_schedWr` with the queue relation
without its `dom` field, `domOK` at the new state as a hypothesis, and the write set widened by the
domain-schedule words `DomW` (`next_domain`). -/
theorem JStage3A.of_schedWrD {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (w : WritesIn st s s' (fun b => SchedStepWA (st := st) Z m σ s b ∨ DomW (L.ksb s) b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepN σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k) (bufAl : UtBufAlA Z.T σ')
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (hdom : Sched.NdOKA (st := st) s' σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack κ n J5 (J7A st Rj) s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  have osk := J.osKeep_stepDA w
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
    unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
  have keep : ∀ b, Aligned b → ¬ SchedStepWA (st := st) Z m σ s b → ¬ DomW (L.ksb s) b → L.mem s' b = L.mem s b :=
    fun b hb hn hd => w.mem_eq hb fun h => h.elim hn hd
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, apart, -⟩ := J.j7
  have P := J.sr.place
  have hT : ∀ t ∈ Z.T, t ∈ H.tcbs := fun t ht => by rw [J.tcbs]; exact ht
  -- the page words
  have page : ∀ p, SchedPageA st Z OS s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ AsW (L.ksb s) (wa p o) →
      L.mem s' (wa p o) = L.mem s (wa p o) := fun p hp o o1 o2 na => by
    have hv : VsR (L.ksb s) Pt (wa p o) := Or.inl ⟨p, link p hp, o, o1, o2, rfl⟩
    exact keep _ (vr.al _ hv) (J.vsr_offStepA vr hv na) (J.omega_domA (vr.ks _ hv))
  have vsr : ∀ b, VsR (L.ksb s) Pt b → L.mem s' b = L.mem s b := fun b hb => by
    refine keep _ (vr.al _ hb) ?_ (J.omega_domA (vr.ks b hb))
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepA (by omega) (by omega)
    · exact J.vsr_offStepA vr hb h
  have vsfoot : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine vsr b ?_
    rcases hb.vsR with ⟨p, hp, h⟩ | h
    · refine Or.inl ⟨p, link p ?_, h⟩
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · exact Or.inr h
  have word : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → L.mem s' (peAF p i) = L.mem s (peAF p i) :=
    fun p hp i hi => by
      refine vsr _ (Or.inl ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩)
      · rw [wm8_valA hi]; omega
      · rw [wm8_valA hi]; omega
  have extfoot : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b := fun b hb => by
    cases hb with
    | s2lo r i hr hi => exact word r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
    | s2hi r i hr hi => exact word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
    | s2pt t i ht hi => exact word t (Or.inr (Or.inr (Or.inl ht))) i hi
    | wl0 y hy => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
    | wlo y i hy hi => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)
  -- the VCPU words
  have vcw : ∀ v ∈ Z.V, ∀ o : U64, o.val = 0 ∨ o.val = 24 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho
    have hH := arm.vh v hv
    have hfit := J.sys.ent.heap.fits v _ hH
    have hal := J.sys.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
    have inObj : InObj v (.other 12) (wa v o) := by
      unfold InObj; simp only [HKind.bits]; omega
    have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := fun g hg e =>
      apart _ ⟨v, hv, o, by omega, by omega, rfl⟩ g hg e
    refine keep _ al (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ ?_ hg)
      (J.omega_domA hg)
    rintro c ⟨z, hz⟩ ⟨c1, c2⟩
    have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
    have := J.sys.ent.heap.disj v _ c _ hH hz ne
    simp only [HKind.bits] at this
    rw [e] at c2
    omega
  have vcwAll : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 ∧ o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ⟨ho1, ho2⟩
    have hH := arm.vh v hv
    have hfit := J.sys.ent.heap.fits v _ hH
    have hal := J.sys.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
    have inObj : InObj v (.other 12) (wa v o) := by
      unfold InObj; simp only [HKind.bits]; omega
    have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := fun g hg e =>
      apart _ ⟨v, hv, o, by omega, by omega, rfl⟩ g hg e
    refine keep _ al (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ ?_ hg)
      (J.omega_domA hg)
    rintro c ⟨z, hz⟩ ⟨c1, c2⟩
    have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
    have := J.sys.ent.heap.disj v _ c _ hH hz ne
    simp only [HKind.bits] at this
    rw [e] at c2
    omega
  have slotw : ∀ y, IsSlotA Z.th y → ∀ x, (x = y ∨ x = wa y 8#u64 ∨ x = wa y 16#u64 ∨ x = wa y 24#u64) →
      L.mem s' x = L.mem s x := by
    intro y hy x hx
    obtain ⟨a32, f32⟩ := hy.al32 P
    have hv : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have key : x.val % 8 = 0 ∧ y.val ≤ x.val ∧ x.val < y.val + 32 := by
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      all_goals
        rw [hv _ (by simp)]; simp; omega
    exact keep _ key.1 (J.slot_offStepA hy key.2.1 key.2.2) (J.slot_domA hy key.2.1 key.2.2)
  have cnw : ∀ y, SlotWA Z.th y → IsSlotA Z.th y := fun y hy => by
    rcases hy with h | h
    · exact h
    · obtain ⟨p, r, hp, idx, hl, rfl⟩ := h
      obtain ⟨e, hb, -⟩ := cn_slotV P hp hl
      exact ⟨p, Or.inl ⟨r, hp, blvA idx, hb, e⟩⟩
  have tcbl : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    have hta := J.sr.core.tcbs t ht
    refine keep _ (field_aligned (K := K) hta ?_ ?_) (J.link_offStepA ht hK)
      (J.tcbK_domA ht (by rcases hK with rfl | rfl <;> simp))
    all_goals rcases hK with rfl | rfl <;> simp
  have mem : SchedKeepMemA (st := st) Z s s' :=
    { ksb := hk
      cpu := hc
      slot := fun y hy x hx => slotw y (cnw y hy) x hx
      tcbW := fun t ht => ⟨tcbl t ht _ (Or.inl rfl), tcbl t ht _ (Or.inr rfl)⟩
      vcW := fun v hv => by
        have e0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
        have h0 := vcw v hv 0#u64 (Or.inl (by simp))
        rw [e0] at h0
        exact ⟨h0, vcw v hv _ (Or.inr (by simp))⟩
      irqW := fun i hi => by
        refine keep _ ?_ (J.irq_offStepA hi) (J.irq_domA hi)
        have := irqWordA_val J.sr.ksFit hi
        have := J.sr.toSchedSRN.ksb_al
        show _ % 8 = 0
        omega
      vs := vsfoot
      ext := extfoot }
  -- the node cursors
  have nodes : ∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T ∧ L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C ∧
      L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T := by
    intro c hcs
    refine ⟨?_, ?_, ?_⟩
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) :=
        specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs))
      rw [e]; exact J.j.1.idleT c hcs
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) :=
        specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs))
      rw [e]; exact J.j.1.idleC c hcs
    · by_cases h : c = L.cpu s
      · have := sr.curT
        unfold LawfulStore.curW at this
        rw [hc, ← h] at this
        exact this
      · have hne : c.val ≠ m.curCore := fun e => h (UScalar.eq_of_val_eq (e.trans J.sr.sch.core))
        have h1 := sr.sch.curOfW c hcs
        rw [show ({ Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } : XSetsA).curOf = curOf from rfl,
          hcurOf _ hne] at h1
        have e : L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) :=
          specPtr_inj (h1.symm.trans (J.sr.sch.curOfW c hcs))
        rw [e]; exact J.j.1.curT c hcs
  have st' : StEqA Z.T (L.mem s') σ' := fun _ ht _ hx => (ep.at_tcb ht hx).st
  have jx := JAtZAX.of_sched J.j (a' := a') (Q := Q) (R := Rl) (curOf := curOf) (curScOf := curScOf) mem HS har
    (sr.sch.withSt st') sr.rest (fun c h => (nodes c h).1) (fun c h => (nodes c h).2.1)
    (fun c h => (nodes c h).2.2) sr.cscAll
  have free : ∀ dev x, UtFreeA st OS s' dev x → UtFreeA st OS s dev x := by
    rintro dev x ⟨u, hu, q, b, fi, d, hcap, h⟩
    exact ⟨u, hu, q, b, fi, d, (capE u hu).symm.trans hcap, h⟩
  have dead : ∀ k p, DeadA st OS k s' p → DeadA st OS k s p := fun k p h u hu hp => by
    have := h u hu
    rw [capE u hu] at this
    exact this hp
  have nsc : ∀ {p : Fl4SpecA64.ObjRef}, σ.kheap p = none → σ'.kheap p = none := fun {p} h => by
    rcases HS.kh p with e | ⟨x, _, e1, -⟩ | ⟨o, o', e1, -, -⟩
    · rw [e]; exact h
    · rw [h] at e1; cases e1
    · rw [h] at e1; cases e1
  have keepE : ∀ {q : Fl4SpecA64.ObjRef} {e : Fl4SpecA64.ExtArchObj Fl4SpecA64.PTE},
      σ.kheap q = some (.archObj (.ext e)) → σ'.kheap q = some (.archObj (.ext e)) := fun h1 =>
    HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
  have unmS2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v → UnmS2RootA st s σ p →
      UnmS2RootA st s' σ' p := by
    intro u hu p a v hc U
    obtain ⟨es, h1, h2⟩ := U.spec
    refine { inv := fun i hi => ?_, spec := ⟨es, keepE h1, h2⟩ }
    by_cases hlo : i.val < 512
    · rw [word p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨a, v, hc⟩))⟩))))))) i hlo]
      exact U.inv i hi
    · obtain ⟨j, hj, e⟩ := peAF_hiA p i (by omega) hi
      rw [e, word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a, v, hc, rfl⟩)))⟩))))))) j hj, ← e]
      exact U.inv i hi
  have unmHv : ∀ u ∈ OS, ∀ y a, capA st s u = .HighVSpace y false a → UnmHiRootA st s σ y →
      UnmHiRootA st s' σ' y := by
    intro u hu y a hc U
    obtain ⟨l1, h1, h2⟩ := U.spec
    exact { inv := fun i hi => by
              rw [word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hc, rfl⟩)))⟩))))))) i hi]
              exact U.inv i hi
            spec := ⟨l1, keepE h1, h2⟩ }
  have unm : ∀ ty p, SchedPageA st Z OS s p → UnmTabA st Z m s σ ty p →
      UnmTabA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m s' σ' ty p := by
    intro ty p hp U1
    obtain ⟨tb, h1, h2, h3⟩ := U1.spec
    exact
      { inv := fun i hi => by rw [word p hp i hi]; exact U1.inv i hi
        spec := ⟨tb, HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, h3⟩
        off := ⟨fun i hi h => U1.off.mem i hi (footA_schedA hk hc h), U1.off.obj⟩ }
  exact
    { sys := sys
      j := jx
      tcbs := J.tcbs
      scs := J.scs
      sq := sq
      ap := by
        have e : L.ksb s' = L.ksb s := hk
        rw [e]; exact { J.ap with }
      pp := J.pp
      s1 := J.s1
      ko := by rw [hk]; exact J.ko
      ptH := J.ptH
      tabInj := by rw [HS.asid]; exact J.tabInj
      poolOff := poolOff
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc osk
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor osk
      vsVc := by rw [hk]; exact J.vsVc
      sr := sr
      scCov := scCov
      scSize := fun c hcm x k h => by
        obtain ⟨y, hy⟩ := SSz _ x k h
        exact J.scSize c hcm y k hy
      ep := ep
      ntfn := ntfn
      reply := reply
      bufCover := bufCover
      bufNative := fun t ht => by
        have hsl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) :=
          ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by unfold tcbSlotsA; omega, rfl⟩⟩
        have e : capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
            capAtA (L.mem s) (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) := by
          unfold capAtA
          rw [slotw _ hsl _ (Or.inl rfl), slotw _ hsl _ (Or.inr (Or.inl rfl))]
        rw [e]; exact J.bufNative t ht
      iplaced := J.iplaced
      ipcPlace := J.ipcPlace
      idleNoFault := idleNoFault
      mcp := mcp
      yieldRel := yieldRel
      sinv := sinv
      setsInH := { J.setsInH with }
      utIpc := J.utIpc
      ipcTh := J.ipcTh
      deadExt :=
        { vcpu := fun v hv hd x hx => J.deadExt.vcpu v hv (dead _ v hd) x
            (HS.back hx (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
          reply := fun r hr hd => J.deadExt.reply r hr (dead _ r hd)
          asid := fun i p h hd => J.deadExt.asid i p (by rw [HS.asid] at h; exact h) (dead _ p hd)
          tvcpu := fun t ht hd => by
            rw [tcbl t ht 3664#u64 (Or.inl rfl)]
            exact J.deadExt.tvcpu t ht (dead _ t hd)
          vcDeadRun := fun v hv hd => by
            rw [vcw v hv 24#u64 (Or.inr (by simp))]
            exact J.deadExt.vcDeadRun v hv (dead _ v hd)
          replyTcb := fun r hr hd x hx => by
            obtain ⟨y, hy, k⟩ := Qk.rt _ x hx
            exact k (J.deadExt.replyTcb r hr (dead _ r hd) y hy) }
      specFree :=
        { heap := fun p h => nsc (J.specFree.heap p (free _ _ h))
          cdt := fun x y h p hf => J.specFree.cdt x y (by rw [HS.cdt] at h; exact h) p (free _ _ hf)
          orig := fun x h p hf => J.specFree.orig x (by rw [HS.orig] at h; exact h) p (free _ _ hf) }
      utBlk := fun u hu q b fi d h => J.utBlk u hu q b fi d ((capE u hu).symm.trans h)
      unmPt :=
        { pt := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inl ⟨_, _, _, h0⟩⟩))))))) (J.unmPt.pt u hu p asid va h0)
          vs := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inr (Or.inl ⟨_, _, h0⟩)⟩))))))) (J.unmPt.vs u hu p asid h0)
          s2 := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unmS2 u hu p asid va h0 (J.unmPt.s2 u hu p asid va h0)
          hv := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unmHv u hu p asid h0 (J.unmPt.hv u hu p asid h0) }
      tabS1 := fun q hq =>
        ⟨fun i hi h => (J.tabS1 q hq).mem i hi (footA_schedA hk hc h), (J.tabS1 q hq).obj⟩
      tabExt :=
        ⟨fun q hq i hi h => J.tabExt.mem q hq i hi (by
          exact footA_schedA (Z := extZA Z) hk hc h), J.tabExt.obj⟩
      specZero := fun x h => by rw [hum]; exact J.specZero x (free _ _ h)
      origLive := fun x h => J.origLive x (by rw [HS.orig] at h; exact h)
      nullOrig := fun sl h => by
        rw [HS.orig]
        exact J.nullOrig sl (by rw [← SpecSchedA.specCapAt HS sl]; exact h)
      thPos := fun p z h => J.thPos p z h
      frBase := J.frBase.keepOS osk
      devFr := J.devFr.keepA capE fun p dev pg h => HS.keep h (fun _ e => by cases e)
        (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
      finCov := J.finCov.keepA
        (fun q r cs h => HS.back h (fun _ e => by cases e)
          (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
        (fun q x h => HS.tcbBack h)
      idleAll := J.idleAll.keepA
        (fun c hcs => specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs)))
        (fun c hcs => specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs)))
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := J.zombieNoVcpu.keepA capE J.zombieTcb
        fun t ht => tcbl t (J.tcbs ▸ ht) 3664#u64 (Or.inl rfl)
      zombieTcb := J.zombieTcb.keepA capE
      bufOff := J.bufOff.keepA (Z := Z) (Z' := { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf })
        hk rfl rfl rfl rfl rfl rfl rfl capE
      vsOk := by
        have e := (utVsPt_keepA J.sys.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (J.omega_domA (J.vsOk.ks b hb))
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepA (by omega) (by omega)
          · exact J.vsr_offStepA J.vsOk hb h)).2
        unfold UtVsOkA
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.vsOk
      domOK := hdom
      ipiZero := J.ipiKeepOf w fun o ho h => h.elim (J.ipi_offStepA ho) fun hd => by
        obtain ⟨hv, -⟩ := J.sr.toSchedSRN.ipi_val ho
        unfold DomW at hd
        omega
      bufVs := by
        have e := (utVsPt_keepA J.sys.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (J.omega_domA (J.vsOk.ks b hb))
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepA (by omega) (by omega)
          · exact J.vsr_offStepA J.vsOk hb h)).2
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.bufVs
      bufAl := bufAl
      zombieBnd := J.zombieBnd.keepA capE
      devUtOff := J.devUtOff.keepA (Z := Z) capE hk (fun _ _ h => h) rfl
      sidle := sidle
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) (fun v hv => vcw v hv 24#u64 (Or.inr (by simp)))
        (fun v hv => by
          have h0 := vcw v hv 0#u64 (Or.inl (by simp))
          rwa [wa_zeroVcA] at h0)
        (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
      vcSym1 := J.vcSym1.keepA J.vcRun (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) (fun v hv => by
        have h0 := vcw v hv 0#u64 (Or.inl (by simp))
        rwa [wa_zeroVcA] at h0)
      runVcpu := runVcpu
      vcSym2 := J.vcSym2.keepA J.vcRun (fun v hv => vcw v hv 24#u64 (Or.inr (by simp)))
        (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
      blkQ := blkQ
      heapWin := J.heapWin
      coresAll := J.coresAll
      ptCapIn := PtCapInA.of_capsA J.ptCapIn rfl (fun _ h => h) (fun _ h => h)
        (fun y hy => Or.inl (by
          unfold capAtA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]))
      symL := symL
      fhOK := fun t ht => by
        have hy := isSlot_fhA ((J.sr.thT t).2 ht)
        have e : capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
            capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := by
          unfold capA; rw [slotw _ hy _ (Or.inl rfl), slotw _ hy _ (Or.inr (Or.inl rfl))]
        rw [e]; exact J.fhOK t ht
      vfh := J.vfh.keepW (fun t ht => (J.sr.thT t).2 ht) fun y hy => by
        unfold capA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]
      zwf := DelInvA.keepW J.zwf fun y hy => by
        unfold capA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]
      schedValid := schedValid
      utWin := J.utWin.keepA capE
      devWin := J.devWin.keepA capE
      vcBack := vcBack_keepA J.vcRun.vtcb (fun v hv => by
          have h0 := vcw v hv 0#u64 (Or.inl (by simp))
          rwa [wa_zeroVcA] at h0) (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) J.vcBack
      runBack := runBack_keepA J.vcRun.run (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
        (fun v hv => vcw v hv 24#u64 (Or.inr (by simp))) J.runBack
      vcSnap := J.vcSnap.keepA (fun v hv o h1 h2 => vcwAll v hv o ⟨h1, h2⟩)
        (fun v _ x hx => HS.back hx (fun _ e => by cases e)
          (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
      vcOS := J.vcOS
      userFr := J.userFr.keepA capE (fun _ _ e => e) fun p dev pg h => HS.keep h (fun _ e => by cases e)
        (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
      frTh := J.frTh.keepA capE fun _ _ e => e
      bfSpec := J.bfSpec
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_sub Qk.prio Qk.ep Qk.ntfn
      activeReplyScs := J.activeReplyScs.of_keep Qk.sc
      j5 := j5
      j7 := j7 }

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a scheduler step** (module docstring). -/
theorem JStage3A.of_schedWr {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (w : WritesIn st s s' (SchedStepWA (st := st) Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k) (bufAl : UtBufAlA Z.T σ')
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack κ n J5 (J7A st Rj) s' a' σ' m :=
  JStage3A.of_schedWrD J (w.mono fun _ h => Or.inl h) HS SSz Qk.toN hum har hcurOf bufAl sys sq poolOff sr scCov ep ntfn reply bufCover idleNoFault
    mcp yieldRel sinv sidle runVcpu blkQ symL schedValid j5 j7
    (J.domOK.keepS J.sr.toSchedSRN Qk.dom w.1 w.2.1 (fun b hb hd => w.mem_eq hb (J.dom_offStepA hd)))

end

end

end Fl4ProofsA64.P3
