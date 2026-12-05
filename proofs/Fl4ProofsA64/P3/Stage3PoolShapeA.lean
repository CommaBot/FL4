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
import Fl4ProofsA64.P3.CnSlotSbA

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


/-- A CNode of the old heap is unique: two contents at one address and radix are equal. -/
theorem poolShape_cnUniq {σ : State Unit} {q : ObjRef} {r : Nat} {cs cs0 : CnodeContents}
    (h : σ.kheap q = some (.cnode r cs)) (h0 : σ.kheap q = some (.cnode r cs0)) : cs = cs0 := by
  rw [h] at h0
  have := Option.some.inj h0
  injection this

theorem specCapAtA_cnodeA {σ : State Unit} {sl : CslotPtr} {r : Nat} {cs : CnodeContents}
    (h : σ.kheap sl.1 = some (.cnode r cs)) :
    specCapAtA σ sl = if wellFormedCnodeN r cs then cs sl.2 else none := by
  unfold specCapAtA
  rw [h]

/-- A cap of the grown spec outside the parent and destination slots is the old one. -/
theorem poolShape_capKeepA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) {sl : CslotPtr}
    (hp : sl ≠ parent) (hd : sl ≠ dest) : specCapAtA σ' sl = specCapAtA σ1 sl := by
  have hd' : ¬ (sl.1 = dest.1 ∧ sl.2 = dest.2) := fun ⟨a, b⟩ => hd (Prod.ext a b)
  have hp' : ¬ (sl.1 = parent.1 ∧ sl.2 = parent.2) := fun ⟨a, b⟩ => hp (Prod.ext a b)
  by_cases hc : ∃ r cs, σ1.kheap sl.1 = some (.cnode r cs)
  · obtain ⟨r, cs, hq⟩ := hc
    obtain ⟨cs', h1, hf⟩ := Sh.cn sl.1 r cs hq
    have e : cs' sl.2 = cs sl.2 := by rw [hf sl.2, if_neg hd', if_neg hp']
    have hw : wellFormedCnodeN r cs' ↔ wellFormedCnodeN r cs := by
      constructor
      · intro hw
        obtain ⟨cs0, h0, hw0⟩ := (Sh.wf sl.1 r).1 ⟨cs', h1, hw⟩
        rw [poolShape_cnUniq hq h0]; exact hw0
      · intro hw
        obtain ⟨cs0, h0, hw0⟩ := (Sh.wf sl.1 r).2 ⟨cs, hq, hw⟩
        rw [poolShape_cnUniq h1 h0]; exact hw0
    rw [specCapAtA_cnodeA h1, specCapAtA_cnodeA hq]
    simp only [hw, e]
  · by_cases hf : sl.1 = specPtr frame
    · unfold specCapAtA
      rw [hf, Sh.pool, Sh.fresh]
    · unfold specCapAtA
      rw [Sh.nc sl.1 hf (fun r cs e => hc ⟨r, cs, e⟩)]

/-- The new caps: the destination holds the pool cap, the parent the full untyped cap. -/
theorem poolShape_capNewA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) (hne : parent ≠ dest)
    {rD rP : Nat} {csD csP : CnodeContents} (hkD : σ1.kheap dest.1 = some (.cnode rD csD))
    (hkP : σ1.kheap parent.1 = some (.cnode rP csP)) :
    (∀ c, specCapAtA σ' dest = some c → c = absCapA (.AsidPool frame base)) ∧
    (∀ c, specCapAtA σ' parent = some c → c = absCapA (.Untyped frame 12#u64 4096#u64 false)) := by
  constructor
  · intro c h
    obtain ⟨cs', h1, hf⟩ := Sh.cn dest.1 rD csD hkD
    rw [specCapAtA_cnodeA h1] at h
    by_cases w : wellFormedCnodeN rD cs'
    · rw [if_pos w, hf dest.2, if_pos ⟨rfl, rfl⟩] at h
      exact (Option.some.inj h).symm
    · rw [if_neg w] at h; cases h
  · intro c h
    obtain ⟨cs', h1, hf⟩ := Sh.cn parent.1 rP csP hkP
    have hpd : ¬ (parent.1 = dest.1 ∧ parent.2 = dest.2) := fun ⟨a, b⟩ => hne (Prod.ext a b)
    rw [specCapAtA_cnodeA h1] at h
    by_cases w : wellFormedCnodeN rP cs'
    · rw [if_pos w, hf parent.2, if_neg hpd, if_pos ⟨rfl, rfl⟩] at h
      exact (Option.some.inj h).symm
    · rw [if_neg w] at h; cases h

theorem noIdle_asidPoolA (m : McState) (n : Nat) (frame base : U64) :
    NoIdleCapV m n (absCapA (.AsidPool frame base)) :=
  ⟨fun c _ e => by simp [absCapA] at e, fun b e => by simp [absCapA] at e,
    fun p asid va e => by simp [absCapA] at e⟩

theorem noIdle_untypedA (m : McState) (n : Nat) (frame : U64) (fi : U64) :
    NoIdleCapV m n (absCapA (.Untyped frame 12#u64 fi false)) :=
  ⟨fun c _ e => by simp [absCapA] at e, fun b e => by simp [absCapA] at e,
    fun p asid va e => by simp [absCapA] at e⟩

theorem poolShape_newCapA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) (hne : parent ≠ dest)
    {rD rP : Nat} {csD csP : CnodeContents} (hkD : σ1.kheap dest.1 = some (.cnode rD csD))
    (hkP : σ1.kheap parent.1 = some (.cnode rP csP)) (m : McState) (n : Nat) :
    ∀ sl, (∃ sl0, specCapAtA σ' sl = specCapAtA σ1 sl0) ∨ ∀ c, specCapAtA σ' sl = some c → NoIdleCapV m n c := by
  intro sl
  obtain ⟨hA, hU⟩ := poolShape_capNewA Sh hne hkD hkP
  by_cases hd : sl = dest
  · right
    intro c h
    rw [hd] at h
    rw [hA c h]; exact noIdle_asidPoolA m n frame base
  by_cases hp : sl = parent
  · right
    intro c h
    rw [hp] at h
    rw [hU c h]; exact noIdle_untypedA m n frame 4096#u64
  · left
    exact ⟨sl, poolShape_capKeepA Sh hp hd⟩

/-- The original-cap clause. -/
theorem poolShape_origA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) (hne : parent ≠ dest) {s1 : S}
    {rD rP : Nat} {csD csP : CnodeContents} (hkD : σ1.kheap dest.1 = some (.cnode rD csD))
    (hkP : σ1.kheap parent.1 = some (.cnode rP csP)) {th : TypedHeapA}
    (hS : SpecFreeA st OSd s1 σ1) (hAP : AbsSlotA th parent) (hAD : AbsSlotA th dest) :
    ∀ sl, σ'.isOriginalCap sl = true →
      (σ1.isOriginalCap sl = true ∧ specCapAtA σ' sl = specCapAtA σ1 sl) ∨
        ((∀ q : U64, UtFreeA st OSd s1 (fun _ => True) q.val → sl.1 ≠ specPtr q) ∧ AbsSlotA th sl ∧
          specCapAtA σ' sl ≠ some .nullCap) := by
  intro sl h
  obtain ⟨v, hv⟩ := Sh.orig
  obtain ⟨hA, hU⟩ := poolShape_capNewA Sh hne hkD hkP
  rw [hv, Function.update_apply] at h
  have free : ∀ (c : CslotPtr), σ1.kheap c.1 ≠ none → ∀ q : U64, UtFreeA st OSd s1 (fun _ => True) q.val →
      c.1 ≠ specPtr q := fun c hc q hq e => hc (by rw [e]; exact hS.heap q hq)
  by_cases hd : sl = dest
  · right
    refine ⟨free sl (by rw [hd, hkD]; simp), hd ▸ hAD, fun hh => ?_⟩
    rw [hd] at hh
    have := hA _ hh
    simp [absCapA] at this
  · rw [if_neg hd] at h
    by_cases hp : sl = parent
    · right
      refine ⟨free sl (by rw [hp, hkP]; simp), hp ▸ hAP, fun hh => ?_⟩
      rw [hp] at hh
      have := hU _ hh
      simp [absCapA] at this
    · left
      exact ⟨h, poolShape_capKeepA Sh hp hd⟩

/-- The heap clause of `PoolStepA`: the changed objects are CNodes. -/
theorem poolShape_khA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) :
    ∀ p, p ≠ specPtr frame → σ'.kheap p = σ1.kheap p ∨
      ∃ r cs cs', σ1.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs') ∧
        (wellFormedCnodeN r cs' → wellFormedCnodeN r cs) := by
  intro p hp
  by_cases h : ∃ r cs, σ1.kheap p = some (.cnode r cs)
  · obtain ⟨r, cs, hq⟩ := h
    obtain ⟨cs', h1, -⟩ := Sh.cn p r cs hq
    refine Or.inr ⟨r, cs, cs', hq, h1, fun hw => ?_⟩
    obtain ⟨cs0, h0, hw0⟩ := (Sh.wf p r).1 ⟨cs', h1, hw⟩
    rw [poolShape_cnUniq hq h0]; exact hw0
  · exact Or.inl (Sh.nc p hp (fun r cs e => h ⟨r, cs, e⟩))

/-- The memory clause of `PoolStepA`: only page bytes are zeroed. -/
theorem poolShape_umA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) (hp : frame.val + 2 ^ 12 ≤ 2 ^ 64)
    (hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64) :
    ∀ w, σ'.machineState.underlyingMemory w = σ1.machineState.underlyingMemory w ∨
      (σ'.machineState.underlyingMemory w = 0 ∧ ∃ q : U64, w = specPtr q ∧ frame.val ≤ q.val ∧
        q.val < frame.val + 4096) := by
  intro w
  rcases Sh.um w with h | ⟨h0, h1, h2⟩
  · exact Or.inl h
  · right
    refine ⟨h0, fl4Ptr w, (specPtr_fl4Ptr w).symm, ?_⟩
    have hm : specPtr (fl4Ptr w) ∈ utDA frame 12 := by
      rw [specPtr_fl4Ptr]
      exact ⟨h1, h2⟩
    have := (utD_memA (by norm_num) hp hsp (fl4Ptr w)).1 hm
    omega

/-- The CDT clause of `PoolStepA`. -/
theorem poolShape_cdtA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) {OS : Set U64} {s1 : S}
    (hS : SpecFreeA st OS s1 σ1) {rD rP : Nat} {csD csP : CnodeContents}
    (hkD : σ1.kheap dest.1 = some (.cnode rD csD)) (hkP : σ1.kheap parent.1 = some (.cnode rP csP)) :
    ∀ c d, σ'.cdt c = some d → σ1.cdt c = some d ∨
      ∀ q : U64, UtFreeA st OS s1 (fun _ => True) q.val → c.1 ≠ specPtr q ∧ d.1 ≠ specPtr q := by
  intro c d h
  obtain ⟨b, hb⟩ := Sh.cdt
  rw [hb, Function.update_apply] at h
  by_cases hc : c = dest
  · right
    intro q hq
    have hdn : c.1 ≠ specPtr q := fun e => by
      have := hS.heap q hq
      rw [← e, hc, hkD] at this
      cases this
    rw [if_pos hc] at h
    by_cases hb' : b
    · rw [if_pos hb'] at h
      have hd := Option.some.inj h
      subst hd
      exact ⟨hdn, fun e => by
        have := hS.heap q hq
        rw [← e, hkP] at this
        cases this⟩
    · rw [if_neg hb'] at h
      exact ⟨hdn, (hS.cdt parent d h q hq).2⟩
  · left
    rw [if_neg hc] at h
    exact h

/-- The ASID table stays injective. -/
theorem poolShape_tabInjA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base)
    (hI : ∀ i j r, σ1.archState.armAsidTable i = some r → σ1.archState.armAsidTable j = some r → i = j)
    (hnot : ∀ k : BitVec 7, σ1.archState.armAsidTable k ≠ some (specPtr frame)) :
    ∀ i' j r, σ'.archState.armAsidTable i' = some r → σ'.archState.armAsidTable j = some r → i' = j := by
  intro i' j r h1 h2
  rw [Sh.tab] at h1 h2
  simp only [Function.update_apply] at h1 h2
  by_cases a1 : i' = BitVec.ofNat 7 i.val <;> by_cases a2 : j = BitVec.ofNat 7 i.val
  · exact a1.trans a2.symm
  · rw [if_pos a1] at h1
    rw [if_neg a2] at h2
    rw [← Option.some.inj h1] at h2
    exact absurd h2 (hnot j)
  · rw [if_neg a1] at h1
    rw [if_pos a2] at h2
    rw [← Option.some.inj h2] at h1
    exact absurd h1 (hnot i')
  · rw [if_neg a1] at h1
    rw [if_neg a2] at h2
    exact hI i' j r h1 h2

/-- The IRQ node clause of `PoolStepA`. -/
theorem poolShape_irqA (Sh : PoolSpecShapeA σ1 σ' parent dest frame i base) (hI : SpecIrqA σ1)
    {rD rP : Nat} {csD csP : CnodeContents} (hkD : σ1.kheap dest.1 = some (.cnode rD csD))
    (hwD : wellFormedCnodeN rD csD) (hrD : rD ≠ 0) (hkP : σ1.kheap parent.1 = some (.cnode rP csP))
    (hwP : wellFormedCnodeN rP csP) {fi : U64}
    (hcP : csP parent.2 = some (absCapA (.Untyped frame 12#u64 fi false))) : SpecIrqA σ' := by
  have hn : σ'.interruptIrqNode = σ1.interruptIrqNode := Sh.glob.irqN
  have hnp : ∀ irq : Irq, σ1.interruptIrqNode irq ≠ parent.1 := by
    intro irq e
    by_cases hlt : irq.toNat < fl4IrqCount
    · have := hI.slot irq hlt _ parent.2 _ (by rw [e]; exact hkP) (show capOf (.cnode rP csP) parent.2 = _ from hcP)
      rcases this with g | ⟨_, _, _, g⟩ <;> simp [absCapA] at g
    · exact hI.node.2 irq (by omega) rP ⟨csP, by rw [e]; exact hkP, hwP⟩
  have hnd : ∀ irq : Irq, σ1.interruptIrqNode irq ≠ dest.1 := by
    intro irq e
    by_cases hlt : irq.toNat < fl4IrqCount
    · obtain ⟨cs0, h0, -⟩ := hI.node.1.2 irq hlt
      rw [e, hkD] at h0
      have := Option.some.inj h0
      injection this with h1
      exact hrD h1
    · exact hI.node.2 irq (by omega) rD ⟨csD, by rw [e]; exact hkD, hwD⟩
  refine ⟨⟨⟨?_, fun irq hlt => ?_⟩, fun irq hge k => ?_⟩, fun irq hlt o b a ho hcap => ?_,
    fun q o b a ho hcap => ?_⟩
  · intro i' j hi hj e
    rw [hn] at e
    exact hI.node.1.1 i' j hi hj e
  · rw [hn]
    obtain ⟨cs0, h0, hw0⟩ := hI.node.1.2 irq hlt
    exact (Sh.wf _ 0).2 ⟨cs0, h0, hw0⟩
  · rw [hn]
    intro hh
    exact hI.node.2 irq hge k ((Sh.wf _ k).1 hh)
  · rw [hn] at ho
    obtain ⟨cs0, h0, hw0⟩ := hI.node.1.2 irq hlt
    obtain ⟨cs', h1, hf⟩ := Sh.cn _ 0 cs0 h0
    rw [h1] at ho
    have eo := (Option.some.inj ho).symm
    subst eo
    have e1 : ¬ (σ1.interruptIrqNode irq = dest.1 ∧ b = dest.2) := fun ⟨h, _⟩ => hnd irq h
    have e2 : ¬ (σ1.interruptIrqNode irq = parent.1 ∧ b = parent.2) := fun ⟨h, _⟩ => hnp irq h
    change cs' b = some a at hcap
    rw [hf b, if_neg e1, if_neg e2] at hcap
    exact hI.slot irq hlt _ b a h0 (show capOf (.cnode 0 cs0) b = _ from hcap)
  · rw [hn]
    by_cases hqf : q = specPtr frame
    · rw [hqf, Sh.pool] at ho
      have eo := (Option.some.inj ho).symm
      subst eo
      simp [capOf] at hcap
    · by_cases hc : ∃ r cs, σ1.kheap q = some (.cnode r cs)
      · obtain ⟨r, cs, hq⟩ := hc
        obtain ⟨cs', h1, hf⟩ := Sh.cn q r cs hq
        rw [h1] at ho
        have eo := (Option.some.inj ho).symm
        subst eo
        change cs' b = some a at hcap
        rw [hf b] at hcap
        by_cases e1 : q = dest.1 ∧ b = dest.2
        · rw [if_pos e1] at hcap
          have := Option.some.inj hcap
          subst this
          rintro ⟨irq, -, n', g, hg⟩
          simp [absCapA] at hg
        · rw [if_neg e1] at hcap
          by_cases e2 : q = parent.1 ∧ b = parent.2
          · rw [if_pos e2] at hcap
            have := Option.some.inj hcap
            subst this
            rintro ⟨irq, -, n', g, hg⟩
            simp [absCapA] at hg
          · rw [if_neg e2] at hcap
            exact hI.ref q (.cnode r cs) b a hq (show capOf (.cnode r cs) b = _ from hcap)
      · rw [Sh.nc q hqf (fun r cs e => hc ⟨r, cs, e⟩)] at ho
        exact hI.ref q o b a ho hcap


variable {J7 : JSlotA S}

/-- **Group A: the spec, IPC and scheduler fields of the record after MakePool** (module docstring). `J` is the dropped
record after the caller's restart write (`s1`, `JStage3A.of_restartCurA`), `hK` the `OSKeep` of that write, `hR` the
dropped spec heap's emptiness on the pool page, `hdr` [W] the destination CNode's radix. -/
theorem poolShapeFullA
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    {s1 : S} (hs1 : s1 = L.wr s (stA (L.curW s)) sched.TS_RESTART)
    (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a σ1 m')
    (hK : OSKeep st OSd s s1) (hR : ∀ p ∈ utDA frame 12, σ1.kheap p = none) (hdr : dest.2.length ≠ 0) :
    PoolShapeOutA st Zd Zn Hd OSd ia ie N E Rp Bf stack κ n s5 σ' m' ∧
      PoolSpecShapeA σ1 σ' parent dest frame i base ∧
      PoolStepA st Zd Hd OSd s1 s5 σ1 σ' m' n (cslotAddrA parent) (cslotAddrA dest) frame fi i := by
  have e12 : (12#u64 : U64).val = 12 := rfl
  have hK' : OSKeep st OSd s1 s := fun y hy =>
    ⟨(hK y hy).1.symm, (hK y hy).2.1.symm, (hK y hy).2.2.1.symm, (hK y hy).2.2.2.symm⟩
  have hks1 : L.ksb s1 = L.ksb s := by rw [hs1]; exact L.ksb_wr _ _ _
  have hxO : cslotAddrA parent ∈ OSd := J.j5.2.1 _ (C.absP.isSlot J.j.1.place)
  have hcp1 : capA st s1 (cslotAddrA parent) = .Untyped frame 12#u64 fi false := by
    rw [hK.capA hxO]; exact C.hcp
  obtain ⟨pp, hpe, hpt⟩ := C.holdP
  obtain ⟨pd, hde, hdt⟩ := C.holdD
  obtain ⟨csP, hkP0, hwP, -⟩ := J.j.1.st.cnode pp _ hpt
  obtain ⟨csD, hkD0, hwD, -⟩ := J.j.1.st.cnode pd _ hdt
  have hkP : σ1.kheap parent.1 = some (.cnode parent.2.length csP) := by rw [hpe]; exact hkP0
  have hkD : σ1.kheap dest.1 = some (.cnode dest.2.length csD) := by rw [hde]; exact hkD0
  have hne : parent ≠ dest := by
    intro e
    have h := C.hcd
    rw [← e, C.hcp] at h
    cases h
  -- the pool page lies in the kernel window
  have hwin := J.utWin (cslotAddrA parent) hxO frame 12#u64 fi hcp1
  have hbase : layout.PPTR_BASE.val = 18446603336221196288 := by unfold layout.PPTR_BASE; rfl
  rw [hbase, e12] at hwin
  have hp : frame.val + 2 ^ 12 ≤ 2 ^ 64 := by omega
  have hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64 := by rw [specPtr_toNat]; omega
  have hfr : specPtr frame ∈ utDA frame 12 := (utD_memA (by norm_num) hp hsp frame).2 ⟨le_refl _, by omega⟩
  have Sh := poolSpecShapeA C.expo hR hfr ⟨_, csP, hkP⟩ ⟨_, csD, hkD⟩
  -- the parent's cap in the spec
  have hcapP : csP parent.2 = some (absCapA (.Untyped frame 12#u64 fi false)) := by
    obtain ⟨a0, ha0, hr⟩ := ut_absRelA J.j.1.st C.absP
    have h2 := hr.2
    change CapEqA (capA st s1 (cslotAddrA parent)) a0 at h2
    rw [hcp1] at h2
    rw [specCapAtA_cnodeA hkP, if_pos hwP] at ha0
    have h3 : absCapA (.Untyped frame 12#u64 fi false) = a0 := h2
    rw [ha0, h3]
  have hZn : ({ Zd with th := Zd.th, Pp := Zn.Pp, G := Zn.G } : XSetsA) = Zn := by rw [C.zn]
  -- the step
  have hnot : ∀ k : BitVec 7, σ1.archState.armAsidTable k ≠ some (specPtr frame) := by
    intro k hk
    have hkv : k.toNat < 128 := k.isLt
    let hi : U64 := ⟨BitVec.ofNat 64 k.toNat⟩
    have hhi : hi.val = k.toNat := by
      show (BitVec.ofNat 64 k.toNat).toNat = _
      rw [BitVec.toNat_ofNat]; omega
    have t := J.j.1.vs.table hi (by omega)
    have kk : BitVec.ofNat 7 hi.val = k := by
      apply BitVec.eq_of_toNat_eq
      rw [hhi, BitVec.toNat_ofNat]; omega
    rw [kk, hk] at t
    by_cases h0 : L.mem s1 (atAF (L.ksb s1) hi) = 0#u64
    · rw [optPtrA, if_pos h0] at t; cases t
    · rw [optPtrA, if_neg h0] at t
      have e := specPtr_inj (Option.some.inj t)
      have hmem := J.j.1.vs.tmem hi (by omega) h0
      obtain ⟨f, hf, -⟩ := J.j.1.vs.pool _ hmem
      rw [← e, Sh.fresh] at hf
      cases hf
  have P : PoolStepA st Zd Hd OSd s1 s5 σ1 σ' m' n (cslotAddrA parent) (cslotAddrA dest) frame fi i :=
    { mem := hxO
      cap := hcp1
      slot := C.absP.isSlot J.j.1.place
      sub := J.j5.2.1
      vsb := fun t ht e => cnSlot_ne_sbA J.j.1.place hde hdt (ut_tcbThA J ht).1 e.symm
      hi := C.hi
      disj := fun q bytes h => ObjAllocA.disjoint_of_drop J.toJEntA.objAlloc hxO hcp1 C.dd h
      w := by rw [hks1, hs1]; exact C.expo.w1
      capK := fun y hy hx hv => (C.expo.capK y hy hx hv).trans (hK.capA hy).symm
      fresh := Sh.fresh
      pool := Sh.pool
      kh := poolShape_khA Sh
      glob := Sh.glob
      um := poolShape_umA Sh hp hsp
      cdt := poolShape_cdtA Sh J.specFree hkD hkP
      tabInj := poolShape_tabInjA Sh J.toJEntA.tabInj hnot
      irq := poolShape_irqA Sh J.sinv.irqN hkD hwD hdr hkP hwP hcapP
      newCap := poolShape_newCapA Sh hne hkD hkP m' n }
  have F := poolShape_slotsA C hK
  have hrev0 : obj.Slot.revocable st (cslotAddrA parent) s = ok true :=
    (UtRev.keep J.sys.sysl.sys.stz.1.2.1 hK') _ hxO (by rw [C.hcp]; rfl)
  have hoth : ∀ u ∈ OSd, u ≠ cslotAddrA parent → ∀ q b f d, capA st s1 u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val) := by
    intro u hu hux q b f d hc
    have hcc := pool_utOther (x := cslotAddrA parent) J.sys.sysl.sys hxO hcp1
      (fun G par hT y => cdt.ensure_no_children.noDesc J.sys.ent.os (hT.keepO hK') hxO C.hcp hrev0 C.hnc y)
      hu hux hc
    rw [e12] at hcc
    rcases hcc with (g | g) | g
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr g)
    · exact Or.inr ⟨g.1, by omega⟩
  have hpl : PlaceA Zd.th (L.ksb s5) := by rw [P.w.1]; exact J.j.1.place
  have horig := poolShape_origA Sh hne hkD hkP (th := Zd.th) J.specFree C.absP C.absD
  obtain ⟨hsp', hipc, hsch, hblk⟩ := poolRt_asmIpcSchedA (th' := Zd.th) (Pp' := Zn.Pp) (G' := Zn.G) (H' := Hd)
    J P F hoth (fun _ _ h => h) (fun _ _ h => Or.inl h) J.j.1.thT hpl horig (fun _ h => h) (fun _ h => h)
    (fun _ h => h)
  rw [hZn] at hsp' hsch
  exact
    ⟨{ spec := hsp'
       ipc := hipc
       sched := hsch
       blkQ := hblk
       bfSpec := J.bfSpec
       curVcpuNone := by rw [Sh.tab]; exact J.curVcpuNone }, Sh, P⟩

/-- **Group A** (statement unchanged): the shape output of `poolShapeFullA`. -/
theorem poolShapeA
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    {s1 : S} (hs1 : s1 = L.wr s (stA (L.curW s)) sched.TS_RESTART)
    (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a σ1 m')
    (hK : OSKeep st OSd s s1) (hR : ∀ p ∈ utDA frame 12, σ1.kheap p = none) (hdr : dest.2.length ≠ 0) :
    PoolShapeOutA st Zd Zn Hd OSd ia ie N E Rp Bf stack κ n s5 σ' m' :=
  (poolShapeFullA C hs1 J hK hR hdr).1

end

end

end Fl4ProofsA64.P3
