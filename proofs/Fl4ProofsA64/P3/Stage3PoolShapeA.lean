/-
P3 (aarch64, Stage 5, line pool, group A): **the spec, IPC and scheduler fields of the record after
`ARMASIDControlMakePool`**, from the shared context `PoolCtxA`.

Group A of the four field-group modules: 36 `JStage3A` fields (spec group, IPC group, scheduler group, `blkQ`, `bfSpec`,
`curVcpuNone`), as `PoolShapeOutA`. It reads only the spec side and the cap split, from `PoolCtxA` and the post-restart
dropped record `J` (all the field-group modules run on `J1 = of_restartCurA` of the dropped record).

Named inputs (all derived by the assembly, none new): `hK` (`OSKeep` across the restart write), `hR` (the dropped spec
heap is empty on the pool page: `σ1 = stUpdA (detype D σ0) …`) and `hdr` [W] (the destination CNode's radix is not `0`, so it
is no IRQ node: from the decode site's CNode cap and `CapValidA`).
-/
import Fl4ProofsA64.P3.Stage3PoolCoreA
import Fl4ProofsA64.P3.Stage3PoolIpcA
import Fl4ProofsA64.P3.Stage3PoolCapsA
import Fl4ProofsA64.P3.Stage3PoolSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {nA : U64}
variable {AR : A → HwRootA → Prop} {Zd Zn : XSetsA} {Hd : Heap} {OSd U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s s5 : S} {a : A} {σ1 σ' : State Unit} {m m' : McState} {parent dest : CslotPtr}
  {frame fi i base : U64}

/-- **The group's output**: the spec, IPC and scheduler fields of the grown record `Zn`. -/
structure PoolShapeOutA (st : machine.Store S) [L : LawfulStore st] (Zd Zn : XSetsA) (Hd : Heap) (OSd : Set U64)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (s5 : S) (σ' : State Unit) (m' : McState) : Prop where
  spec : UtAsmSpecOutA st Zn OSd ia ie s5 σ' m'
  ipc : UtAsmIpcOutA st Zd.T Zd.C Zd.th Hd N E Rp Bf stack n s5 σ' m'
  sched : UtAsmSchedOutA st Zn κ s5 σ' m' n
  blkQ : BlkQueuedA Zd.T E N (L.mem s5) σ'
  bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1
  curVcpuNone : σ'.archState.armCurrentVcpu = none

/-- The cap split of the slot set after MakePool. -/
theorem poolShape_slotsA
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    {s1 : S} (hK : OSKeep st OSd s s1) :
    PoolSlotsA st OSd OSd s1 s5 (cslotAddrA parent) (cslotAddrA dest) frame base := by
  intro u hu
  by_cases hx : u = cslotAddrA parent
  · exact Or.inr (Or.inl ⟨hx, hx ▸ C.expo.capP⟩)
  by_cases hv : u = cslotAddrA dest
  · exact Or.inr (Or.inr ⟨hv, hv ▸ C.expo.capD⟩)
  exact Or.inl ⟨hu, hx, hv, (C.expo.capK u hu hx hv).trans (hK.capA hu).symm⟩


/-- **The spec outcome of MakePool, explicitly** (module docstring): the five spec steps as updates of `σ1`. The pool
page is empty before and holds the new ASID pool after; the CNodes change in the parent's and destination's slots only;
the CDT, the original-cap map and the ASID table change at the destination and the new table index only. -/
structure PoolSpecShapeA (σ1 σ' : State Unit) (parent dest : CslotPtr) (frame i base : U64) : Prop where
  fresh : σ1.kheap (specPtr frame) = none
  pool : σ'.kheap (specPtr frame) = some (.archObj (.asidPool fun _ => none))
  cn : ∀ q r cs, σ1.kheap q = some (.cnode r cs) → ∃ cs', σ'.kheap q = some (.cnode r cs') ∧ ∀ idx,
    cs' idx = if q = dest.1 ∧ idx = dest.2 then some (absCapA (.AsidPool frame base)) else
      if q = parent.1 ∧ idx = parent.2 then some (absCapA (.Untyped frame 12#u64 4096#u64 false)) else cs idx
  nc : ∀ q, q ≠ specPtr frame → (∀ r cs, σ1.kheap q ≠ some (.cnode r cs)) → σ'.kheap q = σ1.kheap q
  wf : ∀ q n, (∃ cs, σ'.kheap q = some (.cnode n cs) ∧ wellFormedCnodeN n cs) ↔
    (∃ cs, σ1.kheap q = some (.cnode n cs) ∧ wellFormedCnodeN n cs)
  um : ∀ w, σ'.machineState.underlyingMemory w = σ1.machineState.underlyingMemory w ∨
    (σ'.machineState.underlyingMemory w = 0 ∧ specPtr frame ≤ w ∧ w ≤ specPtr frame + 2 ^ pageBits - 1)
  glob : SpecGlobA σ1 { σ' with machineState := σ1.machineState, archState := σ1.archState }
  cdt : ∃ b : Bool, σ'.cdt = Function.update σ1.cdt dest (if b then some parent else σ1.cdt parent)
  orig : ∃ v : Bool, σ'.isOriginalCap = Function.update σ1.isOriginalCap dest v
  tab : σ'.archState = { σ1.archState with
    armAsidTable := Function.update σ1.archState.armAsidTable (BitVec.ofNat 7 i.val) (some (specPtr frame)) }

theorem poolSpecShapeA
    (E : MakePoolExpoA st Hd OSd s s5 σ1 σ' parent dest frame i base)
    (hR : ∀ p ∈ utDA frame 12, σ1.kheap p = none) (hfr : specPtr frame ∈ utDA frame 12)
    (hP : ∃ r cs, σ1.kheap parent.1 = some (.cnode r cs)) (hD : ∃ r cs, σ1.kheap dest.1 = some (.cnode r cs)) :
    PoolSpecShapeA σ1 σ' parent dest frame i base := by
  obtain ⟨ms', ko3, σ5, hms, S1, S2, W1, W2, hk3, ⟨ko5, b, v, h5, hk5⟩, h'⟩ := E.spec
  obtain ⟨rP, csP, hkP⟩ := hP
  obtain ⟨rD, csD, hkD⟩ := hD
  have fresh : σ1.kheap (specPtr frame) = none := hR _ hfr
  have h2 : ∀ q, (poolDelA σ1 ms' frame).kheap q = σ1.kheap q := fun q => by
    unfold poolDelA Fl4SpecA64.detype
    dsimp only
    split_ifs with h
    · exact (hR q h).symm
    · rfl
  have hdf : dest.1 ≠ specPtr frame := fun e => by rw [e, fresh] at hkD; cases hkD
  have hpf : parent.1 ≠ specPtr frame := fun e => by rw [e, fresh] at hkP; cases hkP
  have e3 : ko3 = .cnode rP (Function.update csP parent.2 (some (absCapA (.Untyped frame 12#u64 4096#u64 false)))) :=
    hk3 rP csP ((h2 _).trans hkP)
  have K : ∀ q, σ'.kheap q = if q = dest.1 then some ko5 else
      if q = specPtr frame then some (.archObj (.asidPool fun _ => none)) else
        if q = parent.1 then some ko3 else σ1.kheap q := by
    intro q
    have : σ'.kheap q = Function.update (Function.update (Function.update (poolDelA σ1 ms' frame).kheap parent.1
        (some ko3)) (specPtr frame) (some (.archObj (.asidPool fun _ => none)))) dest.1 (some ko5) q := by
      rw [h', h5]; rfl
    rw [this]
    simp only [Function.update_apply, h2]
  have k4 : (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame).kheap dest.1 =
      if dest.1 = parent.1 then some ko3 else σ1.kheap dest.1 := by
    simp only [poolRetA, setObjA, Function.update_apply, hdf, h2, if_false]
  have kD : ∃ cs5, ko5 = .cnode rD cs5 ∧ ∀ idx, cs5 idx =
      if idx = dest.2 then some (absCapA (.AsidPool frame base)) else
        if dest.1 = parent.1 ∧ idx = parent.2 then some (absCapA (.Untyped frame 12#u64 4096#u64 false)) else csD idx := by
    by_cases hdp : dest.1 = parent.1
    · have hr : rD = rP ∧ csD = csP := by
        rw [hdp, hkP] at hkD
        injection hkD with h1
        injection h1 with h2 h3
        exact ⟨h2.symm, h3.symm⟩
      obtain ⟨h1, h2'⟩ := hr
      subst h1 h2'
      have := hk5 rD _ (show (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame).kheap dest.1 =
        some (.cnode rD (Function.update csD parent.2 (some (absCapA (.Untyped frame 12#u64 4096#u64 false))))) by
          rw [k4, if_pos hdp, e3])
      exact ⟨_, this, fun idx => by simp [Function.update_apply, hdp]⟩
    · have := hk5 rD csD (by rw [k4, if_neg hdp]; exact hkD)
      exact ⟨_, this, fun idx => by simp [Function.update_apply, hdp]⟩
  have cn : ∀ q r cs, σ1.kheap q = some (.cnode r cs) → ∃ cs', σ'.kheap q = some (.cnode r cs') ∧ ∀ idx,
      cs' idx = if q = dest.1 ∧ idx = dest.2 then some (absCapA (.AsidPool frame base)) else
        if q = parent.1 ∧ idx = parent.2 then some (absCapA (.Untyped frame 12#u64 4096#u64 false)) else cs idx := by
    intro q r cs hq
    have hqf : q ≠ specPtr frame := fun e => by rw [e, fresh] at hq; cases hq
    by_cases hqd : q = dest.1
    · subst hqd
      rw [hkD] at hq
      injection hq with h1
      injection h1 with h2 h3
      subst h2 h3
      obtain ⟨cs5, he, hf⟩ := kD
      refine ⟨cs5, ?_, fun idx => ?_⟩
      · rw [K, if_pos rfl, he]
      · rw [hf idx]
        by_cases hi : idx = dest.2 <;> simp [hi]
    · by_cases hqp : q = parent.1
      · subst hqp
        rw [hkP] at hq
        injection hq with h1
        injection h1 with h2 h3
        subst h2 h3
        refine ⟨Function.update csP parent.2 (some (absCapA (.Untyped frame 12#u64 4096#u64 false))), ?_, fun idx => ?_⟩
        · rw [K, if_neg hqd, if_neg hqf, if_pos rfl, e3]
        · simp [Function.update_apply, hqd]
      · exact ⟨cs, by rw [K, if_neg hqd, if_neg hqf, if_neg hqp]; exact hq, fun idx => by simp [hqd, hqp]⟩
  have nc : ∀ q, q ≠ specPtr frame → (∀ r cs, σ1.kheap q ≠ some (.cnode r cs)) → σ'.kheap q = σ1.kheap q := by
    intro q hqf hn
    have hqd : q ≠ dest.1 := fun e => hn _ _ (e ▸ hkD)
    have hqp : q ≠ parent.1 := fun e => hn _ _ (e ▸ hkP)
    rw [K, if_neg hqd, if_neg hqf, if_neg hqp]
  have w1 : ∀ q n, (∃ cs, (setObjA (poolDelA σ1 ms' frame) parent.1 ko3).kheap q = some (.cnode n cs) ∧
      wellFormedCnodeN n cs) ↔ (∃ cs, σ1.kheap q = some (.cnode n cs) ∧ wellFormedCnodeN n cs) := fun q n => by
    have := W1 q n
    simp only [h2] at this
    exact this
  have w2 : ∀ q n, (∃ cs, (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame).kheap q =
      some (.cnode n cs) ∧ wellFormedCnodeN n cs) ↔ (∃ cs, (setObjA (poolDelA σ1 ms' frame) parent.1 ko3).kheap q =
      some (.cnode n cs) ∧ wellFormedCnodeN n cs) := by
    intro q n
    by_cases hq : q = specPtr frame
    · subst hq
      constructor
      · rintro ⟨cs, h, -⟩
        simp [poolRetA] at h
      · rintro ⟨cs, h, -⟩
        simp [setObjA, Function.update_apply, h2, fresh, hpf.symm] at h
    · have : (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame).kheap q =
          (setObjA (poolDelA σ1 ms' frame) parent.1 ko3).kheap q := by
        simp only [poolRetA, Function.update_apply, if_neg hq]
      rw [this]
  have hker : ∀ q, σ'.kheap q = σ5.kheap q := fun q => by rw [h']; rfl
  have k1 : SpecGlobKeyA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) = SpecGlobKeyA (poolDelA σ1 ms' frame) :=
    S1.toSpecGlobA.key
  have k2 : SpecGlobKeyA σ5 = SpecGlobKeyA (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame) :=
    S2.toSpecGlobA.key
  have k0 : SpecGlobKeyA (poolDelA σ1 ms' frame) = SpecGlobKeyA σ1 := rfl
  have kk : SpecGlobKeyA σ5 = SpecGlobKeyA σ1 := k2.trans (k1.trans k0)
  refine
    { fresh := fresh
      pool := by rw [K, if_neg hdf.symm, if_pos rfl]
      cn := cn
      nc := nc
      wf := fun q n => by
        simp only [hker]
        exact (W2 q n).trans ((w2 q n).trans (w1 q n))
      um := fun w => by
        have e : σ'.machineState = ms' := by rw [h', h5]; rfl
        rw [e]; exact hms w
      glob := SpecGlobA.ofKey ((show SpecGlobKeyA { σ' with machineState := σ1.machineState, archState := σ1.archState }
        = SpecGlobKeyA σ5 by rw [h', h5]; rfl).trans kk)
      cdt := ⟨b, by rw [h', h5]; rfl⟩
      orig := ⟨v, by rw [h', h5]; rfl⟩
      tab := by rw [h', h5]; rfl }

end

end

end Fl4ProofsA64.P3
