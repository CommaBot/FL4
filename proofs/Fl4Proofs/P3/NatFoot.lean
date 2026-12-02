/-
P3 (line mmuAD, gen 42b45): **the native step footprint** (toward `tcb_finalise`'s native tail at `VmEptState`,
XTopJointFinThreadU's `JAtZB.finThreadTail`).

* **`ZvK σ σ'`** (moved here from P3/JAtZV3FaultRecvB, statements unchanged, with `ZvK.trans`, `ZvK.of_kheap`,
  `zvk_upd`): arch objects kept, sizes kept, no new `runningVM` thread, no new or changed VCPU object.
  **`ZvChg`** / **`natK_kh`**: a spec frame whose objects are kept or changed in place by a `ZvChg` change (same size,
  no arch object on either side, no new `runningVM`) is a `ZvK` step; **`natK_tkw`** / **`natK_tk`**: an `ScTKw` step.
* **`NatK σ σ'`**: `ZvK` and `ArchBack` (no arch object appears or changes); `NatK.trans`, `NatK.of_kheap`.
* **`NatW Z s σ`**: the other subsystems' words at `(s, σ)` (`OObj`) or a core's timer-tree head word (`TmNode`,
  offsets 104 / 112 of any of the 64 nodes: `timer::remove` writes every core's), none a TCB's VCPU word (`tVcpuA`).
  **`NatFoot Z s σ s' σ'`**: the slots kept, FL4's writes from `s` to `s'` in `NatW Z s σ`, and `NatK σ σ'`.
  `NatFoot.ofW` / `ofWS` / `ofT` / `ofK` (a step's footprint), `NatFoot.trans` (SC sizes at the start, `oobj_back`),
  `NatFoot.cast` (only the object sets are read, so `Z.mv G V` is `Z`),
  `JAtZB.natTrans`, `JAtZB.extN` (`JExt` across it: the slots and the VCPU words kept), `JAtZB.toJN` (`JAtZB` after a
  `NatFoot` step from a `JAtZ` state is `JAtZ`).
* **`oobj_back`**: `OObj` at a later state is `OObj` at an earlier one with the same `ksb` and the SCs of `C` kept with
  their size (P3/JAtZV3's `oobj_anchor` is its `VmKStep` corollary).

No named premise. No existing statement changed.

(gen 42b46, the Architect's ruling (i) for the `tcb_finalise` top) **`NatW` excludes the VCPU-list head word**
`P1.vHeadA st s` (`ksb + 80`, a `KsW` / `OObj` word that no native step writes): `NatW Z s σ b` is now `(OObj ∨
TmNode) ∧ (∀ t ∈ Z.T, b ≠ tVcpuA t) ∧ b ≠ P1.vHeadA st s`, so `VList` and `VcpuCore` can be rebuilt after a `NatFoot`
step. `NatFoot.ofWS` / `ofW` / `ofT` take that fact of their words (`hh`); `NatFoot.trans` carries it (`ksb` kept).
Each leaf footprint's lemma is at this level now: **`vHead_val`** (moved from P3/XTopJointFinVt),
**`JAtZB.tfoot_nh`** (from P3/JAtZBYield), **`JAtZB.finW_nh`** (from P3/JAtZV3Sched), **`JAtZB.cnW_nh`** (from
P3/JAtZV3FaultBlk), statements unchanged; P3/XTopJointRemove gets `JAtZB.rmW_nh` (from P3/JAtZV3FaultDon),
P3/XTopJointFinThread the new `JAtZB.dbgWc_nh` and `JAtZB.tw_nh`.
-/
import Fl4Proofs.P3.XTopJointStep
import Fl4Proofs.P3.IpcSignalBound
import Fl4Proofs.P3.XTopDbg
import Fl4Proofs.P1.QueueFinIo
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
open Fl4Proofs.P3.Sched

/-- **What `JAtZV3.ofBS` asks of the spec step** (module docstring). -/
def ZvK (σ σ' : Fl4Spec.State Unit) : Prop :=
  (∀ p ao, σ.kheap p = some (.archObj ao) → σ'.kheap p = σ.kheap p) ∧
  (∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ Fl4Spec.objBits ko' = Fl4Spec.objBits ko) ∧
  (∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
    ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM) ∧
  (∀ p (vs : Fl4Spec.VcpuState), σ'.kheap p = some (.archObj (.vcpu vs)) →
    σ.kheap p = some (.archObj (.vcpu vs)))

variable {σ σ1 σ2 σ3 : Fl4Spec.State Unit}

theorem ZvK.trans (h1 : ZvK σ1 σ2) (h2 : ZvK σ2 σ3) : ZvK σ1 σ3 := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨fun p ao hp => ?_, fun o ko hk => ?_, fun o x hk hx => ?_, fun p vs hp => d1 p vs (d2 p vs hp)⟩
  · have e1 := a1 p ao hp
    rw [a2 p ao (by rw [e1]; exact hp), e1]
  · obtain ⟨k2, hk2, e2⟩ := b2 o ko hk
    obtain ⟨k1, hk1, e1⟩ := b1 o k2 hk2
    exact ⟨k1, hk1, e2.trans e1⟩
  · obtain ⟨x2, hk2, hx2⟩ := c2 o x hk hx
    exact c1 o x2 hk2 hx2

theorem ZvK.of_kheap (h : σ2.kheap = σ1.kheap) : ZvK σ1 σ2 :=
  ⟨fun _ _ _ => by rw [h], fun o ko hk => ⟨ko, by rw [← h]; exact hk, rfl⟩,
    fun o x hk hx => ⟨x, by rw [← h]; exact hk, hx⟩, fun p vs hp => by rw [← h]; exact hp⟩

/-- One object rewritten (module docstring). -/
theorem zvk_upd {c : Fl4Spec.ObjRef} {o o' : Fl4Spec.KernelObject} (hk : σ.kheap c = some o)
    (hb : Fl4Spec.objBits o' = Fl4Spec.objBits o) (hna : ∀ ao, o ≠ .archObj ao) (hno : ∀ ao, o' ≠ .archObj ao)
    (hr : ∀ y, o' = .tcb y → y.tcbState = .runningVM → ∃ x, o = .tcb x ∧ x.tcbState = .runningVM) :
    ZvK σ (Notif.updK σ c o') := by
  refine ⟨fun p ao hp => ?_, fun q ko hq => ?_, fun q x' hq hx => ?_, fun p vs hp => ?_⟩
  · have hpc : p ≠ c := fun e => by rw [e, hk] at hp; exact hna ao (Option.some.inj hp)
    simp [Notif.updK, hpc]
  · by_cases e : q = c
    · subst e
      simp only [Notif.updK, Function.update_self, Option.some.injEq] at hq
      subst hq
      exact ⟨o, hk, hb⟩
    · exact ⟨ko, by simpa [Notif.updK, e] using hq, rfl⟩
  · by_cases e : q = c
    · subst e
      simp only [Notif.updK, Function.update_self, Option.some.injEq] at hq
      obtain ⟨x, rfl, hx0⟩ := hr x' hq hx
      exact ⟨x, hk, hx0⟩
    · exact ⟨x', by simpa [Notif.updK, e] using hq, hx⟩
  · by_cases e : p = c
    · subst e
      simp only [Notif.updK, Function.update_self, Option.some.injEq] at hp
      exact absurd hp (hno _)
    · simpa [Notif.updK, e] using hp


/-- No arch object appears or changes (FL4's native steps write none). -/
def ArchBack (σ σ' : Fl4Spec.State Unit) : Prop :=
  ∀ p ao, σ'.kheap p = some (.archObj ao) → σ.kheap p = some (.archObj ao)

/-- **The spec side of a native step** (module docstring): `ZvK` and no new or changed arch object. -/
abbrev NatK (σ σ' : Fl4Spec.State Unit) : Prop := ZvK σ σ' ∧ ArchBack σ σ'

theorem NatK.trans (h1 : NatK σ1 σ2) (h2 : NatK σ2 σ3) : NatK σ1 σ3 :=
  ⟨h1.1.trans h2.1, fun p ao hp => h1.2 p ao (h2.2 p ao hp)⟩

theorem NatK.of_kheap (h : σ2.kheap = σ1.kheap) : NatK σ1 σ2 :=
  ⟨ZvK.of_kheap h, fun p ao hp => by rw [← h]; exact hp⟩

/-- A change of one spec object that `ZvK` allows in place (module docstring). -/
def ZvChg (o o' : Fl4Spec.KernelObject) : Prop :=
  Fl4Spec.objBits o' = Fl4Spec.objBits o ∧ (∀ ao, o ≠ .archObj ao) ∧ (∀ ao, o' ≠ .archObj ao) ∧
    (∀ y, o' = .tcb y → y.tcbState = .runningVM → ∃ x, o = .tcb x ∧ x.tcbState = .runningVM)

/-- **A frame of in-place `ZvChg` changes is a `ZvK` step** (module docstring). -/
theorem natK_kh {R : Fl4Spec.ObjRef → Fl4Spec.KernelObject → Fl4Spec.KernelObject → Prop}
    (hR : ∀ p o o', R p o o' → ZvChg o o')
    (h : ∀ p, σ2.kheap p = σ1.kheap p ∨ ∃ o o', σ1.kheap p = some o ∧ σ2.kheap p = some o' ∧ R p o o') :
    NatK σ1 σ2 := by
  refine ⟨⟨fun p ao hp => ?_, fun q ko' hq => ?_, fun q x' hq hx => ?_, fun p vs hp => ?_⟩, fun p ao hp => ?_⟩
  · rcases h p with e | ⟨o, o', h1, -, hc⟩
    · exact e
    · rw [hp] at h1; cases h1; exact absurd rfl ((hR _ _ _ hc).2.1 ao)
  · rcases h q with e | ⟨o, o', h1, h2, hc⟩
    · exact ⟨ko', by rw [← e]; exact hq, rfl⟩
    · rw [hq] at h2; cases h2; exact ⟨o, h1, (hR _ _ _ hc).1⟩
  · rcases h q with e | ⟨o, o', h1, h2, hc⟩
    · exact ⟨x', by rw [← e]; exact hq, hx⟩
    · rw [hq] at h2
      cases h2
      obtain ⟨x, rfl, hx0⟩ := (hR _ _ _ hc).2.2.2 x' rfl hx
      exact ⟨x, h1, hx0⟩
  · rcases h p with e | ⟨o, o', h1, h2, hc⟩
    · rw [← e]; exact hp
    · rw [hp] at h2; cases h2; exact absurd rfl ((hR _ _ _ hc).2.2.1 _)
  · rcases h p with e | ⟨o, o', h1, h2, hc⟩
    · rw [← e]; exact hp
    · rw [hp] at h2; cases h2; exact absurd rfl ((hR _ _ _ hc).2.2.1 _)

/-- A TCB changed into a TCB whose state is not newly `runningVM`. -/
theorem zvChg_tcb {x y : Fl4Spec.Tcb} (h : y.tcbState = .runningVM → x.tcbState = .runningVM) :
    ZvChg (.tcb x) (.tcb y) :=
  ⟨rfl, fun _ e => (by cases e), fun _ e => (by cases e), fun y' e hy => by
    cases e; exact ⟨x, rfl, h hy⟩⟩

/-- An SC changed into an SC of the same size. -/
theorem zvChg_sc {x y : Fl4Spec.SchedContext} {n : Nat} : ZvChg (.schedContext x n) (.schedContext y n) :=
  ⟨rfl, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem zvChg_ntfn {x y : Fl4Spec.Notification} : ZvChg (.notification x) (.notification y) :=
  ⟨rfl, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem zvChg_ep {x y : Fl4Spec.Endpoint} : ZvChg (.endpoint x) (.endpoint y) :=
  ⟨rfl, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem zvChg_reply {x y : Fl4Spec.Reply} : ZvChg (.reply x) (.reply y) :=
  ⟨rfl, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- (mmuAD gen 42b76) **A spec heap step of `OTK` changes is a `ZvK` step** when no thread of `P` (whose state may
change) ends `runningVM`: `natK_tkw`'s proof, asking only the heap clause (`ScTKw.kh`, `SchStep.kh`). -/
theorem natK_otk {P : Fl4Spec.ObjRef → Prop} (h : ∀ p, Sched.OTK (P p) (σ1.kheap p) (σ2.kheap p))
    (hP : ∀ p, P p → ∀ y, σ2.kheap p = some (.tcb y) → y.tcbState ≠ .runningVM) : NatK σ1 σ2 :=
  natK_kh (R := fun _ o o' => ZvChg o o') (fun _ _ _ h => h) fun p => by
    have k := h p
    cases e1 : σ1.kheap p with
    | none =>
      cases e2 : σ2.kheap p with
      | none => exact Or.inl rfl
      | some b => rw [e1, e2] at k; exact k.elim
    | some a =>
      cases e2 : σ2.kheap p with
      | none => rw [e1, e2] at k; exact k.elim
      | some b =>
        rw [e1, e2] at k
        change Sched.TKObj (P p) a b at k
        rcases k with rfl | ⟨x, y, rfl, rfl, -, hs⟩ | ⟨x, y, n, rfl, rfl⟩ | ⟨x, y, rfl, rfl, -⟩ | ⟨x, y, rfl, rfl, -⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨_, _, rfl, rfl, zvChg_tcb fun hy => ?_⟩
          rcases hs with hs | ⟨hp, -, -⟩
          · rw [← hs]; exact hy
          · exact absurd hy (hP p hp y e2)
        · exact Or.inr ⟨_, _, rfl, rfl, zvChg_sc⟩
        · exact Or.inr ⟨_, _, rfl, rfl, zvChg_ntfn⟩
        · exact Or.inr ⟨_, _, rfl, rfl, zvChg_reply⟩

/-- **An SC-code spec step is a `ZvK` step** when no thread of `P` (whose state may change) ends `runningVM`
(`natK_otk` at `ScTKw.kh`). -/
theorem natK_tkw {P : Fl4Spec.ObjRef → Prop} (h : Sched.ScTKw P σ1 σ2)
    (hP : ∀ p, P p → ∀ y, σ2.kheap p = some (.tcb y) → y.tcbState ≠ .runningVM) : NatK σ1 σ2 :=
  natK_otk h.kh hP

/-- `natK_tkw` with no thread-state change. -/
theorem natK_tk (h : Sched.ScTKw (fun _ => False) σ1 σ2) : NatK σ1 σ2 :=
  natK_tkw h fun _ hp => hp.elim

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

/-- **`OObj` at a later state is `OObj` at an earlier one** (module docstring). -/
theorem oobj_back {N T C E R : Set U64} {Bw : Set (U64 × Fl4Spec.Word)} {c : U64} {s sA : S}
    {σ σA : Fl4Spec.State Unit} (hk : L.ksb s = L.ksb sA)
    (hC : ∀ q ∈ C, ∀ x n, σ.kheap q.bv = some (.schedContext x n) → ∃ x', σA.kheap q.bv = some (.schedContext x' n))
    {b : U64} (h : Vs.OObj st N T C E R Bw c s σ b) : Vs.OObj st N T C E R Bw c sA σA b := by
  have hn : L.nodeBase s c = L.nodeBase sA c := by
    rw [show L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 from rfl,
      show L.nodeBase sA c = (L.ksb sA).val + 13568 + c.val * 4288 from rfl, hk]
  unfold Vs.OObj at h ⊢
  rw [hn, hk] at h
  rcases h with h | h | h | h | h | h | ⟨sc, hsc, x, n, hx, hso⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · obtain ⟨x', hx'⟩ := hC sc hsc x n hx
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sc, hsc, x', n, hx', hso⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- A timer-tree head word of a core's node (offsets 104 and 112; `timer::remove` writes every core's). -/
def TmNode (s : S) (b : U64) : Prop :=
  ∃ c : U64, c.val < 64 ∧ (b.val = L.nodeBase s c + 104 ∨ b.val = L.nodeBase s c + 112)

/-- **FL4's words a native step may write** (module docstring). -/
def NatW (Z : XSets) (s : S) (σ : Fl4Spec.State Unit) (b : U64) : Prop :=
  (Vs.OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b ∨ TmNode (L := L) s b) ∧ (∀ t ∈ Z.T, b ≠ tVcpuA t) ∧
    b ≠ P1.vHeadA st s

/-- **The native step footprint from `(s, σ)`** (module docstring): the slots kept, FL4's writes in `NatW`, the spec
step `NatK`. -/
structure NatFoot (Z : XSets) (s : S) (σ : Fl4Spec.State Unit) (s' : S) (σ' : Fl4Spec.State Unit) : Prop where
  ss : SlotsSame Z.th (L.mem s) (L.mem s')
  fw : P1.WritesIn st s s' (NatW (L := L) Z s σ)
  fk : NatK σ σ'

variable {Z : XSets} {s s1 s2 : S} {σ σ1 σ2 : Fl4Spec.State Unit}

theorem NatFoot.refl (Z : XSets) (s : S) (σ : Fl4Spec.State Unit) : NatFoot (L := L) Z s σ s σ :=
  ⟨SlotsSame.refl _ _, P1.WritesIn.refl _ _, NatK.of_kheap rfl⟩

/-- A step's footprint with the slots kept, its words in `OObj` or timer heads and off the VCPU words and the
VCPU-list head. -/
theorem NatFoot.ofWS {W : U64 → Prop} (hss : SlotsSame Z.th (L.mem s) (L.mem s1)) (hw : P1.WritesIn st s s1 W)
    (hO : ∀ b, W b → Vs.OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b ∨ TmNode (L := L) s b)
    (hv : ∀ b, W b → ∀ t ∈ Z.T, b ≠ tVcpuA t) (hh : ∀ b, W b → b ≠ P1.vHeadA st s) (hK : NatK σ σ1) :
    NatFoot (L := L) Z s σ s1 σ1 :=
  ⟨hss, hw.mono fun b hb => ⟨hO b hb, hv b hb, hh b hb⟩, hK⟩

/-- **`NatFoot.trans`** (module docstring): the SCs of `Z.C` at the start fix the sizes `OObj` reads later. -/
theorem NatFoot.trans (hC : ∀ q ∈ Z.C, ∃ y n, σ.kheap q.bv = some (.schedContext y n))
    (F1 : NatFoot (L := L) Z s σ s1 σ1) (F2 : NatFoot (L := L) Z s1 σ1 s2 σ2) : NatFoot (L := L) Z s σ s2 σ2 :=
  ⟨F1.ss.trans F2.ss, (F1.fw.trans F2.fw).mono fun b h => h.elim id fun h => ⟨h.1.imp (oobj_back F1.fw.1
      (fun q hq x n hx => by
        obtain ⟨y, n0, hy⟩ := hC q hq
        obtain ⟨ko, hko, hb⟩ := F1.fk.1.2.1 _ _ hx
        rw [hy] at hko
        cases hko
        have e : n0 = n := by simp only [Fl4Spec.objBits] at hb; omega
        subst e
        exact ⟨y, hy⟩)) (fun ⟨c, hc, hb⟩ => ⟨c, hc, by
          rw [show L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 from rfl, ← F1.fw.1]; exact hb⟩), h.2.1,
        fun e => h.2.2 (e.trans (by unfold P1.vHeadA; rw [F1.fw.1]))⟩,
    F1.fk.trans F2.fk⟩

/-- A native step changing no FL4 word. -/
theorem NatFoot.ofK (hs : s1 = s) (hK : NatK σ σ1) : NatFoot (L := L) Z s σ s1 σ1 := by
  subst hs; exact ⟨SlotsSame.refl _ _, P1.WritesIn.refl _ _, hK⟩

/-- `NatFoot` reads only `Z`'s object sets and typed heap (`F.cast` for `Z.mv G V`). -/
theorem NatFoot.cast {Z' : XSets} (F : NatFoot (L := L) Z' s σ s1 σ1)
    (hz : NatW (L := L) Z' = NatW (L := L) Z := by rfl) (hth : Z'.th = Z.th := by rfl) :
    NatFoot (L := L) Z s σ s1 σ1 :=
  ⟨hth ▸ F.ss, hz ▸ F.fw, F.fk⟩

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {s s1 : S} {a : A} {σ σ1 : Fl4Spec.State Unit}

/-- A step's footprint inside `OObj` and off the VCPU words and the VCPU-list head (the slots kept:
`XTopAt.slotsSame_of`). -/
theorem NatFoot.ofW (hX : XTopAt (L := L) AR Z s a σ) {W : U64 → Prop} (hw : P1.WritesIn st s s1 W)
    (hO : ∀ b, W b → Vs.OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b) (hv : ∀ b, W b → ∀ t ∈ Z.T, b ≠ tVcpuA t)
    (hh : ∀ b, W b → b ≠ P1.vHeadA st s) (hK : NatK σ σ1) : NatFoot (L := L) Z s σ s1 σ1 :=
  NatFoot.ofWS (hX.slotsSame_of hw hO) hw (fun b hb => Or.inl (hO b hb)) hv hh hK

/-- A `TFoot` step's footprint (`tfoot_oobj`, `tfoot_nv`; the head word by `JAtZB.tfoot_nh`). -/
theorem NatFoot.ofT (hX : XTopAt (L := L) AR Z s a σ)
    (hw : P1.WritesIn st s s1 (Sched.TFoot st Z.T Z.N Z.C Z.c s σ))
    (hh : ∀ b, Sched.TFoot st Z.T Z.N Z.C Z.c s σ b → b ≠ P1.vHeadA st s) (hK : NatK σ σ1) :
    NatFoot (L := L) Z s σ s1 σ1 :=
  NatFoot.ofW hX hw (fun _ h => Sched.tfoot_oobj hX.fin.1.1.1 h) (fun _ h => tfoot_nv hX.fin.1.1.1 h) hh hK

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- `NatFoot.trans` from a `JAtZB` start (its SCs, `SchedRel`). -/
theorem JAtZB.natTrans (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s1 s2 : S} {σ1 σ2 : Fl4Spec.State Unit}
    (F1 : NatFoot (L := L) Z s σ s1 σ1) (F2 : NatFoot (L := L) Z s1 σ1 s2 σ2) : NatFoot (L := L) Z s σ s2 σ2 :=
  F1.trans (fun q hq => by
    obtain ⟨Q, R0, -, hs⟩ := J.xtop.fin.1.1.1.lists
    obtain ⟨y, n, hk, -⟩ := hs.scs q hq
    exact ⟨y, n, hk⟩) F2

/-- **`JExt` across a native step** (the slots and the VCPU words kept). -/
theorem JAtZB.extN (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σ' : Fl4Spec.State Unit}
    (F : NatFoot (L := L) Z s σ s' σ') (E : JExt (L := L) Z.th s) : JExt (L := L) Z.th s' :=
  E.ss F.ss (J.vkeep_of F.fw fun _ h => h.2.1)

/-- **`JAtZB` after a native step from a `JAtZ` state is `JAtZ`** (`JAtZB.extN`). -/
theorem JAtZB.toJN {Z' : XSets} {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A}
    {σ' : Fl4Spec.State Unit} (B' : JAtZB (L := L) arI AR Z' H Cs Ac' Lst' D' s' a' σ')
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) (F : NatFoot (L := L) Z s σ s' σ')
    (hth : Z'.th = Z.th := by rfl) :
    JAtZ (L := L) arI AR Z' H Cs Ac' Lst' D' s' a' σ' :=
  B'.toJAtZ (by rw [hth]; exact J.toB.extN F J.ext)

end

section
/-! ## The VCPU-list head word (gen 42b46) -/

/-- The value of the VCPU list's head word (`VCPU_HEAD`, offset 80 of the
kernel-state block; moved here from P3/XTopJointFinVt in gen 42b46). -/
theorem vHead_val {kb : U64} (hf : kb.val + 13568 ≤ 2 ^ 64) :
    (core.num.U64.wrapping_add kb layout.ks.VCPU_HEAD).val = kb.val + 80 := by
  simp [core.num.U64.wrapping_add_val_eq, layout.ks.VCPU_HEAD, U64.size_def, U64.numBits]; omega

end

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Ipc
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- **A `TFoot` word is not the VCPU-list head word** (moved here from P3/JAtZBYield in gen 42b46). -/
theorem JAtZB.tfoot_nh (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64}
    (h : Sched.TFoot st Z.T Z.N Z.C Z.c s σ b) : b ≠ P1.vHeadA st s := by
  intro e
  subst e
  have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val J.kern.ksbFit
  rcases Sched.tfoot_tcb J.xtop.fin.1.1.1 h with ⟨y, hy, g1, g2⟩ | ⟨g1, g2⟩ | ⟨n, hn, g1, g2⟩ |
      ⟨sc, hsc, x, n, hk, hso⟩
  · have d := J.kern.hks y _ (J.zH.1 y hy) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    omega
  · have hnb : L.nodeBase s Z.c = (L.ksb s).val + 13568 + Z.c.val * 4288 := rfl
    omega
  · have d := J.kern.hks n _ (J.zH.2.2.2 n hn) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    omega
  · obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hH := (hJ.sc sc x n (J.c0 sc hsc) hk).2
    have d := J.kern.hks sc _ hH (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    unfold Sched.ScObj at hso
    omega

/-- **A `FinW` word is not the VCPU-list head word** (moved here from P3/JAtZV3Sched in gen 42b46). -/
theorem JAtZB.finW_nh (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64}
    (h : Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ b) : b ≠ P1.vHeadA st s := by
  rcases h with hk | ⟨y, hy, K, h1, h2, -, -, -, e⟩
  · exact J.tfoot_nh (Or.inl hk)
  · intro eb
    subst eb
    have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val J.kern.ksbFit
    have d := J.kern.hks y _ (J.zH.1 y hy) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    omega

/-- **A `CnW` word is not the VCPU-list head word** (moved here from P3/JAtZV3FaultBlk in gen 42b46). -/
theorem JAtZB.cnW_nh (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64}
    (h : CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c s σ b) : b ≠ P1.vHeadA st s := by
  rcases h with hf | ⟨e, he, hb⟩ | ⟨r, hr, hb⟩
  · exact J.finW_nh hf
  · intro eb
    subst eb
    have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val J.kern.ksbFit
    have d := J.kern.hks e _ (J.zH.2.1 e he) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    unfold Endp.EW at hb
    omega
  · intro eb
    subst eb
    have hvh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val J.kern.ksbFit
    have d := J.kern.hks r _ (J.zH.2.2.1 r hr) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at d
    omega

end

end

end Fl4Proofs.P3
