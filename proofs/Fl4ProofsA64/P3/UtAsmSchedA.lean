/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the scheduler record after a creation**: `sr`, `scCpu`,
`scNZ`, `vcRun`, `vcSym1`, `vcSym2`, `runVcpu`, `blkQ`, `sidle`, from the record before it. What is left in `UtAsmSchedInA` is about the creation itself;
the assembly supplies it.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullSchedA
import Fl4ProofsA64.P3.Stage3A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- **F3–F6 after a creation**: new objects are no idle objects, a new SC is bound to no thread, a new spec cap is
no cap to an idle thread or to the idle SC. -/
theorem utRt_sidleA {σ σ' : State Unit} {m m' : McState} {n : Nat} {P : ObjRef → Prop} {d : KernelObject}
    (h : SIdleA σ m n) (O : UtNewObjA σ σ' P d) (hidt : m'.idleThreadOf = m.idleThreadOf)
    (hid : σ'.idleThread = σ.idleThread) (hP : ¬ P idleScPtr)
    (hds : ∀ y k, d = .schedContext y k → y.scTcb = none)
    (hcap : ∀ sl, (∃ sl0, specCapAtA σ' sl = specCapAtA σ sl0) ∨ ∀ a, specCapAtA σ' sl = some a → NoIdleCapV m n a) :
    SIdleA σ' m' n := by
  have vt : ∀ c < n, vtCapA σ' (m'.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m'.idleThreadOf c) = none := by
    intro c hc
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    rw [hidt]
    exact idleVtSameA (by rw [hx]; exact O.keep _ _ hx (fun _ _ e => by cases e)) (h.idleSlot c hc) (h.idleBound c hc)
  refine ⟨fun c hc => ?_, fun y k hy => ?_, fun p y k hy he => ?_, fun sl => ?_, fun y k hy => ?_,
    fun c hc => (vt c hc).1, fun c hc => (vt c hc).2⟩
  rotate_left 4
  · rw [O.glob.time]
    rcases O.back _ _ hy (fun _ _ e => by cases e) with g | ⟨g, -⟩
    · exact h.f7 y k g
    · exact absurd g hP
  · obtain ⟨x, hx, hs⟩ := h.f3 c hc
    exact ⟨x, by rw [hidt]; exact O.keep _ _ hx (fun _ _ e => by cases e), hs⟩
  · rcases O.back _ _ hy (fun _ _ e => by cases e) with g | ⟨g, -⟩
    · exact h.f4 y k g
    · exact absurd g hP
  · rcases O.back _ _ hy (fun _ _ e => by cases e) with g | ⟨-, e⟩
    · exact h.f5 p y k g (by rw [← hid]; exact he)
    · rw [hds y k e.symm] at he
      cases he
  · rcases hcap sl with ⟨sl0, e⟩ | g
    · rw [e, hidt]
      exact h.f6 sl0
    · rw [hidt]
      exact ⟨fun c hc e => (g _ e).1 c hc rfl, fun b e => (g _ e).2.1 b rfl, fun a e => (g _ e).2.2⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m m' : McState}
  {Tn Cn En Nn : Set U64} {P : ObjRef → Prop} {d : KernelObject}

/-- The creation's side of these fields. -/
structure UtAsmSchedInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (s s' : S) (σ σ' : State Unit)
    (m m' : McState) (Tn Cn : Set U64) (P : ObjRef → Prop) (d : KernelObject) (n : Nat) : Prop where
  spec : UtNewObjA σ σ' P d
  eT : Z'.T = Z.T ∪ Tn
  eC : Z'.C = Z.C ∪ Cn
  eCs : Z'.Cs = Z.Cs
  eQ : Z'.Q = Z.Q
  eR : Z'.R = Z.R
  subV : Z.V ⊆ Z'.V
  hks : L.ksb s' = L.ksb s
  hcpu : L.cpu s' = L.cpu s
  hids : m'.idleScOf = m.idleScOf
  hidt : m'.idleThreadOf = m.idleThreadOf
  hcc : m'.curCore = m.curCore
  sch : SchedRelA (L := L) Z'.T Z'.C Z'.Cs Z'.curOf Z'.curScOf s' σ' m'
  rest : SchedRestA (L := L) Z' s' σ' m'
  thT : ∀ t, Z'.th t = some .tcb ↔ t ∈ Z'.T
  place : PlaceA Z'.th (L.ksb s')
  /- kept words -/
  hm : ∀ w, Aligned w → SReadA st Z m s σ w → w ≠ nwA st s → L.mem s' w = L.mem s w
  hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
    L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)
  /- new TCBs and SCs -/
  hTd : ∀ t ∈ Tn, t ∉ Z.T
  hTa : ∀ t ∈ Tn, TcbAddr t
  hTnode : ∀ c ∈ Z.Cs, ∀ t ∈ Tn, t.val + 2 ^ 12 ≤ L.nodeBase s' c ∨ L.nodeBase s' c + 4288 ≤ t.val
  hTw : ∀ t ∈ Tn, L.mem s' (affA t) = 0#u64 ∧ L.mem s' (prioA t) = 0#u64 ∧ L.mem s' (inqA t) = 0#u64
  newSc : UtNewScA st Z'.th Z.C Cn m s s' σ σ'
  hdt : ∀ x, d = .tcb x → x.tcbSchedContext = none ∧ x.tcbState = .inactive ∧ x.tcbFault = none
  hds : ∀ y k, d = .schedContext y k → scActive y = false ∧ y.scTcb = none
  hdn : ∀ x, d = .notification x → x.ntfnSc = none
  /-- a new SC is at a nonzero address. -/
  scNe : ∀ c ∈ Cn, c ≠ 0#u64
  /- the VCPU binding words: old ones are kept, new ones are zero -/
  tvk : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  tvn : ∀ t ∈ Tn, L.mem s' (wa t 3664#u64) = 0#u64
  vcw : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) ∨ L.mem s' (wa v 24#u64) = 0#u64
  vcw0 : ∀ v ∈ Z'.V, v ∈ Z.V ∨ L.mem s' v = 0#u64
  /- the idle objects and the new spec caps -/
  idle : σ'.idleThread = σ.idleThread
  idleSc : ¬ P idleScPtr
  newCap : ∀ sl, (∃ sl0, specCapAtA σ' sl = specCapAtA σ sl0) ∨ ∀ c, specCapAtA σ' sl = some c → NoIdleCapV m n c
  /- the other binding words and the block words: old ones are kept, a new TCB's `RUN_VCPU` is zero -/
  vk : ∀ v ∈ Z.V, L.mem s' v = L.mem s v
  runk : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)
  runn : ∀ t ∈ Tn, L.mem s' (runVcpuA t) = 0#u64
  stk : ∀ t ∈ Z.T, L.mem s' (stA t) = L.mem s (stA t)
  tbk : ∀ t ∈ Z.T, L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t)
  newT : ∀ t ∈ Tn, P (specPtr t)

/-- The scheduler fields of the grown record. -/
structure UtAsmSchedOutA (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (κ' : U64 → U64) (s' : S)
    (σ' : State Unit) (m' : McState) (n : Nat) : Prop where
  sr : SchedSRA st Z' m' κ' s' σ'
  scCpu : ∀ c ∈ Z'.C, (κ' c).val < Fl4SpecA64.fl4A64Platform.numNodes
  scNZ : ∀ c ∈ Z'.C, c ≠ 0#u64
  vcRun : VcRunA st Z'.T Z'.V s'
  sidle : SIdleA σ' m' n
  vcSym1 : VcSym1A st Z'.T s'
  vcSym2 : VcSym2A st Z'.V s'
  runVcpu : RunVcpuInv st Z'.T s'

theorem utRt_asmSchedA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (K : UtAsmSchedInA st Z Z' s s' σ σ' m m' Tn Cn P d n) :
    UtAsmSchedOutA st Z' (fun c => if c ∈ Cn then 0#u64 else κ c) s' σ' m' n ∧
      BlkQueuedA Z'.T (E ∪ En) (N ∪ Nn) (L.mem s') σ' := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro t ht x hx e hb
    rw [K.eT] at ht
    rcases ht with old | new
    · obtain ⟨y0, hy0, -⟩ := J.ep.tcb t old
      have back : σ.kheap (specPtr t) = some (.tcb x) := by
        rcases K.spec.back _ _ hx (fun _ _ g => by cases g) with g | ⟨g, -⟩
        · exact g
        · rw [K.spec.fresh _ g] at hy0; cases hy0
      obtain ⟨a0, y, hy, mem⟩ := J.blkQ.ep t old x back e hb
      exact ⟨by rw [K.tbk t old]; exact Or.inl a0, y, K.spec.keep _ _ hy (fun _ _ g => by cases g), mem⟩
    · have g := K.spec.new _ (K.newT t new)
      rw [hx] at g
      have st := (K.hdt x (Option.some.inj g).symm).2.1
      rw [st] at hb
      simp [Fl4SpecA64.epBlocked] at hb
  · intro t ht x hx w hb
    rw [K.eT] at ht
    rcases ht with old | new
    · obtain ⟨y0, hy0, -⟩ := J.ntfn.tcb t old
      have back : σ.kheap (specPtr t) = some (.tcb x) := by
        rcases K.spec.back _ _ hx (fun _ _ g => by cases g) with g | ⟨g, -⟩
        · exact g
        · rw [K.spec.fresh _ g] at hy0; cases hy0
      obtain ⟨a0, y, l, hy, ho, mem⟩ := J.blkQ.ntfn t old x back w hb
      exact ⟨by rw [K.tbk t old]; exact Or.inl a0, y, l, K.spec.keep _ _ hy (fun _ _ g => by cases g), ho, mem⟩
    · have g := K.spec.new _ (K.newT t new)
      rw [hx] at g
      have st := (K.hdt x (Option.some.inj g).symm).2.1
      rw [st] at hb
      cases hb
  refine
    { sr := ?sr, scCpu := ?scCpu, scNZ := ?scNZ, vcRun := ?vcRun, sidle := ?sidle, vcSym1 := ?s1, vcSym2 := ?s2,
      runVcpu := ?rv }
  case s1 =>
    intro t ht h0
    rw [K.eT] at ht
    rcases ht with old | new
    · rw [K.tvk t old] at h0 ⊢
      rcases J.vcRun.tcb t old with e | mem
      · exact absurd e h0
      · rw [K.vk _ mem]
        exact J.vcSym1 t old h0
    · exact absurd (K.tvn t new) h0
  case s2 =>
    intro v hv h0
    rcases K.vcw v hv with ⟨old, e⟩ | z
    · rw [e] at h0 ⊢
      rcases J.vcRun.vcpu v old with z | mem
      · exact absurd z h0
      · rw [K.runk _ mem]
        exact J.vcSym2 v old h0
    · exact absurd z h0
  case rv =>
    intro t ht h
    rw [K.eT] at ht
    rcases ht with old | new
    · rw [K.runk t old] at h
      rw [K.stk t old]
      exact J.runVcpu t old h
    · exact absurd (K.runn t new) h
  case sr =>
    exact utRt_fullSchedSRA J.sr K.spec K.eT K.eC K.eCs K.eQ K.eR K.hks K.hcpu K.hids K.hidt K.hcc K.sch K.rest K.thT
      K.place K.hm K.hnode K.hTd K.hTa K.hTnode K.hTw K.newSc K.hdt (fun y k e => (K.hds y k e).1) K.hdn
  case scCpu =>
    intro c hc
    by_cases g : c ∈ Cn
    · simp only [g, ↓reduceIte]
      exact Fl4SpecA64.fl4A64Platform.numNodes_pos
    · simp only [g, ↓reduceIte]
      rw [K.eC] at hc
      exact J.scCpu c (hc.resolve_right g)
  case scNZ =>
    intro c hc
    rw [K.eC] at hc
    exact hc.elim (J.scNZ c) (K.scNe c)
  case vcRun =>
    constructor
    · intro t ht
      rw [K.eT] at ht
      rcases ht with old | new
      · rw [K.tvk t old]
        exact (J.vcRun.tcb t old).imp id (fun g => K.subV g)
      · exact Or.inl (K.tvn t new)
    · intro v hv
      rcases K.vcw v hv with ⟨old, e⟩ | z
      · rw [e, K.eT]
        exact (J.vcRun.vcpu v old).imp id Or.inl
      · exact Or.inl z
    · intro v hv
      rcases K.vcw0 v hv with old | z
      · rw [K.vk v old, K.eT]
        exact (J.vcRun.vtcb v old).imp id Or.inl
      · exact Or.inl z
    · intro t ht
      rw [K.eT] at ht
      rcases ht with old | new
      · rw [K.runk t old]
        exact (J.vcRun.run t old).imp id (fun g => K.subV g)
      · exact Or.inl (K.runn t new)
    · intro t ht h0
      rw [K.eT] at ht
      rcases ht with old | new
      · rw [K.tvk t old] at h0
        rw [K.runk t old]
        exact J.vcRun.disj t old h0
      · exact absurd (K.tvn t new) h0
  case sidle => exact utRt_sidleA J.sidle K.spec K.hidt K.idle K.idleSc (fun y k e => (K.hds y k e).2) K.newCap

end

end

end Fl4ProofsA64.P3
