/-
P3 (AArch64, shared by the delete hooks and the merge line's D8 / T1): **`JStage3A` across VSpace table / pool /
ASID-table word writes**, the VSpace sibling of `Stage3SchedWrNA`'s `JStage3A.of_schedWrN`.

* The write set is any `P` whose words are `VsR` words (`VrOK`'s table pages `Pt` and the ASID table): one word, a
  flush loop, a table being zeroed. `vsW_pageA` / `vsW_asidA` build that fact.
* **`VsSpecA σ σ'`**: the spec step changes only non-VCPU arch objects, the machine's opaque part, the VMID fields and
  removes ASID-table entries (`DelAsidSpecA`'s `VmA`, pool updates, `dropPoolA`).
* **`JStage3A.of_vsWrite`**: the whole record at `{Z with hw}`. The caller gives the joint relation `JAtZAX` at the
  new state (e.g. `delete_asid_jA`, `delete_asid_pool_jA`), `sys` / `sq` / `poolOff` (P1 whole-function theorems),
  `unmPt` and the modular slots `j5` / `j7`. Everything else is carried here.

Lemma hypothesis **`hdp`**: the spec data pages are kept (`VsSpecA` lets arch objects change; `devFr`).

Lemma hypothesis not given by the record: **`hbf`** (no written word is a word of a tracked IPC buffer of `Bf`). It is
automatic for ASID-table words (`vsW_asid_bufA`); for table / pool words no record fact separates them from `Bf`.

No existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3SchedWrNA
import Fl4ProofsA64.P3.DelAsidSpecA
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.VsRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The spec side of a VSpace word write** (module docstring). -/
structure VsSpecA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  eq : σ' = { σ with
    kheap := σ'.kheap
    machineState := { σ.machineState with machineStateRest := σ'.machineState.machineStateRest }
    archState := { σ.archState with
      armAsidTable := σ'.archState.armAsidTable, armAsidMap := σ'.archState.armAsidMap
      armVmidTable := σ'.archState.armVmidTable, armNextVmid := σ'.archState.armNextVmid } }
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨ ∃ a a', σ.kheap p = some (.archObj a) ∧ σ'.kheap p = some (.archObj a') ∧
    (∀ v, a ≠ .vcpu v) ∧ (∀ v, a' ≠ .vcpu v)
  asid : ∀ i p, σ'.archState.armAsidTable i = some p → σ.archState.armAsidTable i = some p

/-- (record edit #8b-B1) A `VsSpecA` step keeps the domain schedule. -/
theorem VsSpecA.domk {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') : DomKeepA σ σ' :=
  ⟨congrArg (·.domainIndex) H.eq, congrArg (·.domainStartIndex) H.eq, congrArg (·.domainList) H.eq,
    congrArg (·.archState.armUsGlobalVspace) H.eq⟩

/-- A `VsSpecA` step keeps `arm_current_vcpu`. -/
theorem VsSpecA.vcur {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') :
    σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu := by
  have e := congrArg (fun τ => τ.archState.armCurrentVcpu) H.eq
  exact e

/-- A `VmA` step is a `VsSpecA` step. -/
theorem VsSpecA.of_vmA {σ σ' : Fl4SpecA64.State Unit} (h : VmA σ σ') : VsSpecA σ σ' := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := h
  exact ⟨rfl, fun _ => Or.inl rfl, fun _ _ h => h⟩

theorem VsSpecA.keep {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') {p : Fl4SpecA64.ObjRef}
    {o : Fl4SpecA64.KernelObject} (h : σ.kheap p = some o) (hn : ∀ a, o ≠ .archObj a) : σ'.kheap p = some o := by
  rcases H.kh p with e | ⟨a, _, e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hn a)

theorem VsSpecA.back {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') {p : Fl4SpecA64.ObjRef}
    {o : Fl4SpecA64.KernelObject} (h : σ'.kheap p = some o) (hn : ∀ a, o ≠ .archObj a) : σ.kheap p = some o := by
  rcases H.kh p with e | ⟨_, a', -, e1, -⟩
  · rw [← e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hn a')

/-- (record edit #8) A VSpace word write keeps the queue invariants' ingredients. -/
theorem QKeepA.of_vsA {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') : QKeepA σ σ' := by
  refine ⟨fun t x hx => ⟨x, H.back hx (fun _ e => by cases e), rfl⟩, fun p x' hp => ?_,
    fun p x' hp => ?_, fun p y k hp => ?_,
    fun p y hp => ⟨y, H.back hp (fun _ e => by cases e), id⟩,
    H.domk⟩
  · exact ⟨x', H.back hp (fun _ e => by cases e), List.Sublist.refl _⟩
  · exact ⟨x', H.back hp (fun _ e => by cases e), List.Sublist.refl _⟩
  · exact ⟨y, k, H.back hp (fun _ e => by cases e), fun r => ⟨r, id⟩⟩

theorem VsSpecA.none {σ σ' : Fl4SpecA64.State Unit} (H : VsSpecA σ σ') {p : Fl4SpecA64.ObjRef}
    (h : σ.kheap p = .none) : σ'.kheap p = .none := by
  rcases H.kh p with e | ⟨a, _, e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; cases e1

theorem specCapAtA_vsA {σ σ' : Fl4SpecA64.State Unit} (HS : VsSpecA σ σ') (sl : Fl4SpecA64.CslotPtr) :
    specCapAtA σ' sl = specCapAtA σ sl := by
  unfold specCapAtA
  rcases HS.kh sl.1 with e | ⟨_, _, e1, e2, -⟩
  · rw [e]
  · rw [e1, e2]

/-- **F3–F6 across a VSpace step** (only non-VCPU arch objects change). -/
theorem SIdleA.vsA {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    (HS : VsSpecA σ σ') : SIdleA σ' m n where
  f3 := fun c hc => by
    obtain ⟨x, hx, hs⟩ := h.f3 c hc
    exact ⟨x, HS.keep hx (fun _ e => by cases e), hs⟩
  f4 := fun y k hy => h.f4 y k (HS.back hy (fun _ e => by cases e))
  f5 := fun p y k hy he => by
    have e : σ'.idleThread = σ.idleThread := by rw [HS.eq]
    exact h.f5 p y k (HS.back hy (fun _ e => by cases e)) (by rw [← e]; exact he)
  f6 := h.f6.of_eq (specCapAtA_vsA HS)
  f7 := fun y k hy => by
    have e : σ'.curTime = σ.curTime := by rw [HS.eq]
    rw [e]; exact h.f7 y k (HS.back hy (fun _ e => by cases e))
  idleSlot := fun c hc => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    exact (idleVtSameA (by rw [hx]; exact HS.keep hx (fun _ e => by cases e)) (h.idleSlot c hc) (h.idleBound c hc)).1
  idleBound := fun c hc => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    exact (idleVtSameA (by rw [hx]; exact HS.keep hx (fun _ e => by cases e)) (h.idleSlot c hc) (h.idleBound c hc)).2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A word of a scheduler-or-VSpace table page is a `VsR` word. -/
theorem vsW_pageA {Z : XSetsA} {OS : Set U64} {s : S} {Pt : Set U64}
    (link : ∀ p, SchedPageA st Z OS s p → p ∈ Pt) {p : U64} (hp : SchedPageA st Z OS s p) {i : U64}
    (hi : i.val < 512) : VsR (L.ksb s) Pt (peAF p i) := by
  refine Or.inl ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩
  all_goals rw [wm8_valA hi]; omega

/-- An ASID-table word is a `VsR` word. -/
theorem vsW_asidA {kb : U64} {Pt : Set U64} {i : U64} (hi : i.val < 128) : VsR kb Pt (atAF kb i) :=
  Or.inr (asW_iff_atAF.2 ⟨i, hi, rfl⟩)

/-- A tracked buffer word is no ASID-table word: it lies in a typed-heap `other` object off the kernel-state block. -/
theorem vsW_asid_bufA {th : TypedHeapA} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {kb : U64}
    (P : PlaceA th kb) (Pl : IpcSchedPlacementA th N E Rp Bf) (hfit : kb.val + 788736 ≤ 2 ^ 64) {i : U64}
    (hi : i.val < 128) :
    ¬ BufW Bf (atAF kb i) := by
  intro h
  obtain ⟨p, len, hp, h1, h2⟩ := Pl.buffer _ h
  have := P.ks p _ hp (fun hn => by have := P.irqK hp hn; cases this)
  have hsz : ObjKindA.size (.other len) = len := rfl
  have hksz : ksSizeA = 788736 := rfl
  have hv := atAF_valA hfit hi
  omega

/-- A VCPU's `RUN_CALLER` word is aligned. -/
theorem vcAl24A {v : U64} (h : Aligned v) : Aligned (wa v 24#u64) := by
  unfold Aligned at h ⊢
  rw [wa_valm, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 2 ^ 64)]
  have e : (24#u64 : U64).val = 24 := by simp
  rw [e]; omega

set_option maxHeartbeats 1000000 in
theorem SchedValidA.ofVs {σ σ' : Fl4SpecA64.State Unit} (h : SchedValidA σ) (HS : VsSpecA σ σ') :
    SchedValidA σ' := by
  have g : σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧
      σ'.schedulerAction = σ.schedulerAction ∧ σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧
      σ'.curSc = σ.curSc := by
    rw [HS.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  refine h.congr g1 g2 g3 g4 g5 g6 (fun p y k e => ?_) (fun t x e => ?_) (fun t x' e => ?_)
  · rcases HS.kh p with e1 | ⟨a, a', e1, -⟩
    · rw [e1]; exact e
    · rw [e] at e1; cases e1
  · rcases HS.kh t with e1 | ⟨a, a', e1, -⟩
    · exact ⟨x, by rw [e1]; exact e, rfl⟩
    · rw [e] at e1; cases e1
  · rcases HS.kh t with e1 | ⟨a, a', -, e2, -⟩
    · exact ⟨x', by rw [← e1]; exact e, rfl, rfl⟩
    · rw [e] at e2; cases e2

/-- **`JStage3A` across VSpace table / pool / ASID-table word writes** (module docstring). -/
theorem JStage3A.of_vsWrite {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {hw : HwRootA} {P : U64 → Prop} (w : WritesIn st s s' P)
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b)
    (hbf : ∀ b, P b → ¬ BufW Bf b) (HS : VsSpecA σ σ')
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (jx : JAtZAX (L := L) AR { Z with hw := hw } s' a' σ' m)
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s')
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv s')
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb Lv s') b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS s')
    (unmPt : UnmPtSpecA st { Z with hw := hw } m OS s' σ')
    (j5 : J5 { Z with hw := hw } H OS s' σ' m)
    (j7 : J7A st Rj { Z with hw := hw } H OS s' σ' m)
    (symL : SymL st H Z.Cs s') (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) :
    JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  have V : ∀ b, P b → VsR (L.ksb s) Pt b := hP Pt Ub vr link
  have keep : ∀ b, Aligned b → ¬ P b → L.mem s' b = L.mem s b := fun b hb hn => w.mem_eq hb hn
  obtain ⟨Qb, Rb, q⟩ := J.sys.ent.bxi.1
  have hT : ∀ t ∈ Z.T, t ∈ H.tcbs := fun t ht => by rw [J.tcbs]; exact ht
  have Pl := J.sr.place
  have hf := J.sr.ksFit
  have hksz : ksSizeA = 788736 := rfl
  -- what a written word is off
  have offT : ∀ b, P b → ∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
    have := (q.omega b (vr.om b (V b hb))).2.1 t (hT t ht)
    omega
  have offI : ∀ b, P b → ¬ IpcObjWA N E Rp b := fun b hb => J.ipc_omegaA (vr.om b (V b hb)) (vr.sg b (V b hb))
  have offOS : ∀ b, P b → ¬ InOS OS b := fun b hb => vr.os b (V b hb)
  have offSC : ∀ b, P b → ¬ ScFootA Z.C m σ b := fun b hb h => by
    obtain ⟨c, hcC, z, hz, hin⟩ := J.scFoot_heapA h
    exact vr.sc b (V b hb) c ⟨z, hz⟩ hin
  have offN : ∀ b, P b → ¬ ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := fun b hb => by
    obtain ⟨-, p, k, hp, -, hin⟩ := vr.om b (V b hb)
    exact J.heap_offNodesA hp hin.1 hin.2
  -- the TCB words
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have hta := J.sr.core.tcbs t (ht)
    have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
    refine keep _ (field_aligned hta (by omega) h8) (fun h => ?_)
    have := offT _ h t ht
    omega
  have osk : OSKeep st OS s s' := by
    intro y hy
    have al0 := J.sys.ent.os.al0 hy
    have hfit := J.sys.ent.os.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact keep _ (J.sys.ent.os.al hy o1 o2) (fun h => offOS _ h ⟨y, hy, by omega, by omega⟩)
    have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
      key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
    unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
  -- the spec side
  have kT : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x h =>
    HS.keep h (fun _ e => by cases e)
  have bT : ∀ p x, σ'.kheap p = some (.tcb x) → σ.kheap p = some (.tcb x) := fun p x h =>
    HS.back h (fun _ e => by cases e)
  have kS : ∀ p x k, σ.kheap p = some (.schedContext x k) → σ'.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.keep h (fun _ e => by cases e)
  have bS : ∀ p x k, σ'.kheap p = some (.schedContext x k) → σ.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.back h (fun _ e => by cases e)
  have gl : SFixA σ σ' := by rw [HS.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have act : σ'.schedulerAction = σ.schedulerAction := by rw [HS.eq]
  have rq : σ'.readyQueues = σ.readyQueues := by rw [HS.eq]
  have rl : σ'.releaseQueue = σ.releaseQueue := by rw [HS.eq]
  have um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [HS.eq]
  have hcdt : σ'.cdt = σ.cdt := by rw [HS.eq]
  have horig : σ'.isOriginalCap = σ.isOriginalCap := by rw [HS.eq]
  have SS : SStepA σ σ' :=
    { fix := gl
      act := act
      rq := rq
      rel := rl
      sc := fun p x k h => (kS p x k h).trans h.symm
      tcb := fun p x h => ⟨x, kT p x h, rfl, rfl, rfl⟩
      scBack := fun p x k h => (bS p x k h).trans h.symm
      tcbBack := fun p y h => ⟨y, bT p y h⟩
      ntfnBack := fun p y h => ⟨y, HS.back h (fun _ e => by cases e), rfl⟩ }
  have NB : NoBlockESc σ σ' := fun p x y h1 h2 => by
    rw [kT p x h1] at h2
    cases h2
    exact Or.inl ⟨rfl, id⟩
  -- the scheduler relation
  have sr0 : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable w (fun b hb hr => ?_) SS NB
    rcases hr with ⟨c, hcs, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
    · have hin := J.sr.toSchedSRN.node_in hcs ho
      obtain ⟨nn, -, hn, hcs'⟩ := J.sr.csN
      have hcl : c.val < 128 := by have := (hcs' c).1 hcs; omega
      have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
      exact offN b hb (by rw [e, hv]; omega)
    · exact vr.ks b (V b hb) 8#u64 (by simp) e.symm
    · exact vr.ks b (V b hb) 16#u64 (by simp) e.symm
    · have hta := J.sr.core.tcbs t ht
      have hKv : K.val + 8 ≤ 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
      have := offT b hb t ht
      rw [e, hv] at this
      omega
    · exact offSC b hb h
  have sr : SchedSRA st { Z with hw := hw } m κ s' σ' :=
    ⟨{ sr0.toSchedSRN with rest := { sr0.rest with } }, sr0.rd⟩
  -- the IPC relations
  have ef : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb h
    refine keep b hb (fun hp => ?_)
    rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h⟩ | h
    · exact offI b hp (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact offI b hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · have := offT b hp t ht
      rcases h with ⟨h1, h2⟩ | h
      · unfold TOffN at h2; omega
      · unfold TL at h; omega
    · exact hbf b hp h
  have ekv : Endp.KView σ σ' :=
    ⟨fun p x h => HS.keep h (fun _ e => by cases e), fun p x h => ⟨x, HS.keep h (fun _ e => by cases e), rfl⟩,
      fun p x h => ⟨x, kT p x h, rfl, rfl, rfl, rfl, rfl⟩, um⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame J.iplaced.e ef ekv
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine J.ntfn.frame J.iplaced.n (fun b hb h => keep b hb (fun hp => ?_))
      ⟨fun p x h => HS.keep h (fun _ e => by cases e), fun p x h => ⟨x, kT p x h, rfl, rfl, rfl⟩⟩
    rcases h with ⟨nn, hn, h1, h2⟩ | ⟨t, ht, h⟩
    · exact offI b hp (Or.inl ⟨nn, hn, h1, by omega⟩)
    · have hta := J.sr.core.tcbs t ht
      have := offT b hp t ht
      have fv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => tfield_val hta hK
      have inT : t.val ≤ b.val ∧ b.val < t.val + 4096 := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [stA_eq, fv _ (by simp)]; simp
        · unfold tBlockA; rw [fv _ (by simp)]; simp
        · rw [badgeRegA_eq, fv _ (by simp)]; simp
        · unfold prioA; rw [fv _ (by simp)]; simp
        · rw [nextA_val hta]; simp [nextOff]
        · rw [prevA_val hta]; simp [prevOff]
      omega
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x k h => ⟨x, k, kS _ _ _ h, rfl⟩)
      (fun r _ x' h => ⟨x', HS.back h (fun _ e => by cases e), rfl⟩)
    have hr3 := J.iplaced.e.rep r hr
    have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o ho
      have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine keep _ (by unfold Aligned; rw [hv]; omega) (fun hp => ?_)
      exact offI _ hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have bufCover : BufCover st Z.T Bf s' σ' := by
    intro t ht x b sb v hx hb hl
    have hib : IbSame (L := L) s s' t := by
      refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
      · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover t ht x b sb v (bT _ _ hx) hb hl
  have mcp : McpRelA Z.T m (L.mem s') σ' := fun t ht => by
    obtain ⟨x, hx, e, hf⟩ := J.mcp t ht
    refine ⟨x, kT _ _ hx, ?_, fun g => (hf g).keep ?_ rfl⟩
    · unfold mcpA at e ⊢
      rw [tw t ht _ (by simp) (by simp)]
      exact e
    · unfold flagsA
      exact tw t ht _ (by simp) (by simp)
  have ye : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht => by
    unfold yieldA; exact tw t ht _ (by simp) (by simp)
  have yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J.yieldRel.tcb t ht
      exact ⟨x, kT _ _ hx, by rw [ye t ht]; exact e⟩
    · rw [ye t ht] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc t ht h
      exact ⟨hC, y, k, kS _ _ _ hy, e⟩
    · obtain ⟨t, ht, e1, e2⟩ := J.yieldRel.frm c hcc y k (bS _ _ _ h) p hp
      exact ⟨t, ht, e1, by rw [ye t ht]; exact e2⟩
  have idleNoFault : IdleNoFaultA m σ' := fun c hcn => by
    obtain ⟨x, hx, e⟩ := J.idleNoFault c hcn
    exact ⟨x, kT _ _ hx, e⟩
  have irqN : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [HS.eq]
  have capNone : ∀ p o b c, σ'.kheap p = some o → Fl4SpecA64.capOf o b = some c → σ.kheap p = some o := by
    intro p o b c h e
    refine HS.back h (fun x ex => ?_)
    subst ex
    cases e
  have table : ∀ k p, Fl4SpecA64.capTableAt k p σ' ↔ Fl4SpecA64.capTableAt k p σ := fun k p =>
    ⟨fun ⟨cs, h, w⟩ => ⟨cs, HS.back h (fun _ e => by cases e), w⟩,
      fun ⟨cs, h, w⟩ => ⟨cs, HS.keep h (fun _ e => by cases e), w⟩⟩
  have irq : SpecIrqA σ' :=
    { node := by
        have h := J.sinv.irqN.node
        unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 at h ⊢
        simp only [irqN, table]; exact h
      slot := fun i hi o b c h e =>
        J.sinv.irqN.slot i hi o b c (by rw [irqN] at h; exact capNone _ _ _ _ h e) e
      ref := fun p o b c h e => by
        rw [irqN]; exact J.sinv.irqN.ref p o b c (capNone _ _ _ _ h e) e }
  have sinv : SInvXA σ' m n := by
    have S := J.sinv
    have ct : σ'.curThread = σ.curThread := gl.curThread
    have it : σ'.idleThread = σ.idleThread := gl.idleThread
    have cs : σ'.curSc = σ.curSc := gl.curSc
    have CF := CurFactsA.back (σ := σ) (σ' := σ') ⟨S.zc, S.rlsRun, S.curScReady⟩ (fun t h => by rw [rl] at h; exact h)
      (by rw [HS.eq]) cs (by rw [HS.eq]) (fun t x h => ⟨x, bT _ _ h, rfl⟩) (fun t x h _ => ⟨x, kT _ _ h, id⟩)
      (fun y k h => ⟨y, bS _ _ _ h, fun a => ⟨a, id⟩⟩)
    exact
      { mc := S.mc
        view := by show σ'.idleThread = _; rw [it]; exact S.view
        curTcb := by
          obtain ⟨x, hx⟩ := S.curTcb
          exact ⟨x, by rw [ct]; exact kT _ _ hx⟩
        idleTcb := by
          obtain ⟨x, hx, e⟩ := S.idleTcb
          exact ⟨x, by rw [it]; exact kT _ _ hx, e⟩
        onlyIdle := fun t x h e => S.onlyIdle t x (bT _ _ h) e
        idleSc := by
          obtain ⟨x, y, k, h1, h2, h3, h4⟩ := S.idleSc
          exact ⟨x, y, k, by rw [it]; exact kT _ _ h1, h2, kS _ _ _ h3, by rw [it]; exact h4⟩
        curSc := by
          obtain ⟨y, k, h⟩ := S.curSc
          exact ⟨y, k, by rw [cs]; exact kS _ _ _ h⟩
        ctQ := fun ha d p => by rw [ct, rq]; exact S.ctQ (act.symm.trans ha) d p
        idleQ := fun d p c hcn => by rw [rq]; exact S.idleQ d p c hcn
        rq := fun d p t h => by
          rw [rq] at h
          obtain ⟨x, hx, e⟩ := S.rq d p t h
          exact ⟨x, kT _ _ hx, e⟩
        rls := fun t h => by
          rw [rl] at h
          obtain ⟨x, hx⟩ := S.rls t h
          exact ⟨x, kT _ _ hx⟩
        rpos := fun p y k h e => S.rpos p y k (bS _ _ _ h) e
        zc := CF.1
        rlsRun := CF.2.1
        curScReady := CF.2.2
        faultSt := fun p x h f => S.faultSt p x (bT _ _ h) f
        irqN := irq }
  have bufNative : BufNativeA Z.T (L.mem s') :=
    J.bufNative.writesIn J.iplaced.e.tcb w (fun t ht K hK h => by
      have hta := J.sr.core.tcbs t ht
      have hKv : K.val < 4096 := by rcases hK with rfl | rfl <;> simp
      have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
      have := offT _ h t ht
      omega)
  have dead : ∀ k p, DeadA st OS k s' p → DeadA st OS k s p := fun k p h u hu hp => by
    have := h u hu
    rw [capE u hu] at this
    exact this hp
  have free : ∀ dev x, UtFreeA st OS s' dev x → UtFreeA st OS s dev x := by
    rintro dev x ⟨u, hu, qq, b, fi, d, hcap, h⟩
    exact ⟨u, hu, qq, b, fi, d, (capE u hu).symm.trans hcap, h⟩
  have sca : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA
    rcases HS.kh sl.1 with e | ⟨_, _, e1, e2, -⟩
    · rw [e]
    · rw [e1, e2]
  exact
    { sys := sys
      j := jx
      tcbs := J.tcbs
      scs := J.scs
      sq := sq
      ap := by rw [show L.ksb s' = L.ksb s from hk]; exact { J.ap with }
      pp := J.pp
      s1 := J.s1
      ko := by rw [show L.ksb s' = L.ksb s from hk]; exact J.ko
      ptH := J.ptH
      tabInj := fun i j p h1 h2 => J.tabInj i j p (HS.asid _ _ h1) (HS.asid _ _ h2)
      poolOff := poolOff
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc osk
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor osk
      vsVc := by rw [show L.ksb s' = L.ksb s from hk]; exact J.vsVc
      sr := sr
      scCov := fun p x k h => J.scCov p x k (bS _ _ _ h)
      scSize := fun c hcm x k h => J.scSize c hcm x k (bS _ _ _ h)
      ep := ep
      ntfn := ntfn
      reply := reply
      bufCover := bufCover
      bufNative := bufNative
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
        { vcpu := fun v hv hd x hx => by
            refine J.deadExt.vcpu v hv (dead _ v hd) x ?_
            rcases HS.kh (specPtr v) with e | ⟨_, a2, -, e2, -, nv⟩
            · rw [← e]; exact hx
            · rw [hx] at e2; cases e2; exact absurd rfl (nv x)
          reply := fun r hr hd => J.deadExt.reply r hr (dead _ r hd)
          asid := fun i p h hd => J.deadExt.asid i p (HS.asid _ _ h) (dead _ p hd)
          tvcpu := fun t ht hd => by
            rw [tw t ht 3664#u64 (by simp) (by simp)]
            exact J.deadExt.tvcpu t ht (dead _ t hd)
          vcDeadRun := fun v hv hd => by
            rw [keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩)]
            exact J.deadExt.vcDeadRun v hv (dead _ v hd)
          replyTcb := fun r hr hd x hx => by
            obtain ⟨y, hy, k⟩ := (QKeepA.of_vsA HS).rt _ x hx
            exact k (J.deadExt.replyTcb r hr (dead _ r hd) y hy) }
      specFree :=
        { heap := fun p h => HS.none (J.specFree.heap p (free _ _ h))
          cdt := fun x y h p hf => J.specFree.cdt x y (by rw [hcdt] at h; exact h) p (free _ _ hf)
          orig := fun x h p hf => J.specFree.orig x (by rw [horig] at h; exact h) p (free _ _ hf) }
      utBlk := fun u hu qq b fi d h => J.utBlk u hu qq b fi d ((capE u hu).symm.trans h)
      unmPt := unmPt
      tabS1 := fun qq hq =>
        ⟨fun i hi h => (J.tabS1 qq hq).mem i hi
          (footA_schedA (Z := Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
            (FootA.monoA (Z := { { Z with hw := hw } with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
          (J.tabS1 qq hq).obj⟩
      tabExt :=
        ⟨fun qq hq i hi h => J.tabExt.mem qq hq i hi
          (footA_schedA (Z := extZA Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
            (FootA.monoA (Z := extZA { Z with hw := hw }) rfl rfl (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
          J.tabExt.obj⟩
      specZero := fun x h => by rw [um]; exact J.specZero x (free _ _ h)
      origLive := fun x h => J.origLive x (by rw [horig] at h; exact h)
      nullOrig := fun sl h => by
        rw [horig]
        exact J.nullOrig sl (by rw [← sca sl]; exact h)
      thPos := fun p z h => J.thPos p z h
      frBase := J.frBase.keepA capE
      devFr := J.devFr.keepA capE hdp
      vsOk := vsOk'
      bufAl := fun t ht y h => J.bufAl t ht y (HS.back h (fun _ e => by cases e))
      zombieBnd := J.zombieBnd.keepA capE
      devUtOff := J.devUtOff.keepA (Z := Z) capE hk (fun _ _ h => h) rfl
      sidle := J.sidle.vsA HS
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA (fun t ht => tw t ht 3664#u64 (by simp) (by simp)) (fun v hv =>
        keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))
        (fun v hv => keep _ (J.ap.vcAl v hv) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩))
        (fun t ht => tw t ht 3672#u64 (by simp) (by simp))
      vcSym1 := J.vcSym1.keepA J.vcRun (fun t ht => tw t ht 3664#u64 (by simp) (by simp)) (fun v hv =>
        keep _ (J.ap.vcAl v hv) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩))
      runVcpu := J.runVcpu.keep (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp))
        (fun y hy => tw y hy 3672#u64 (by simp) (by simp))
      vcSym2 := J.vcSym2.keepA J.vcRun (fun v hv =>
        keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))
        (fun t ht => tw t ht 3672#u64 (by simp) (by simp))
      blkQ := J.blkQ.keepA (fun t ht => tw t ht 3336#u64 (by simp) (by simp))
        (fun t _ x' h => Or.inr ⟨x', bT _ x' h, rfl⟩)
        (fun p y h => HS.keep h (fun _ e => by cases e)) (fun p y h => HS.keep h (fun _ e => by cases e))
      finCov := J.finCov.keepA (fun q r cs h => HS.back h (fun _ e => by cases e))
        (fun q x h => ⟨x, bT q x h⟩)
      idleAll := J.idleAll.keepA
        (fun c hcs => specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs)))
        (fun c hcs => specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs)))
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := J.zombieNoVcpu.keepA capE J.zombieTcb
        fun t ht => tw t (J.tcbs ▸ ht) 3664#u64 (by simp) (by simp)
      zombieTcb := J.zombieTcb.keepA capE
      bufOff := J.bufOff.keepA (Z := Z) (Z' := { Z with hw := hw })
        hk rfl rfl rfl rfl rfl rfl rfl capE
      heapWin := J.heapWin
      coresAll := J.coresAll
      ptCapIn := PtCapInA.of_capsA J.ptCapIn rfl (fun _ h => h) (fun _ h => h)
        (fun y hy => Or.inl (capE y (hsub y hy)))
      symL := symL
      fhOK := fun t ht => by
        rw [capE _ (hsub _ (isSlot_fhA ((J.sr.thT t).2 ht)))]; exact J.fhOK t ht
      zwf := DelInvA.keepW J.zwf fun y hy => capE y (hsub y hy)
      schedValid := J.schedValid.ofVs HS
      utWin := J.utWin.keepA capE
      devWin := J.devWin.keepA capE
      vcBack := vcBack_keepA J.vcRun.vtcb
        (fun v hv => keep _ (J.ap.vcAl v hv) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩))
        (fun t ht => tw t ht 3664#u64 (by simp) (by simp)) J.vcBack
      runBack := runBack_keepA J.vcRun.run (fun t ht => tw t ht 3672#u64 (by simp) (by simp))
        (fun v hv => keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))
        J.runBack
      vcSnap := J.vcSnap.keepA (fun v hv o h1 h2 => keep _ (by
          have := J.ap.vcAl v hv
          unfold Aligned at this ⊢
          rw [wa_valm, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 2 ^ 64)]; omega)
          (fun hp => vr.vc _ (V _ hp) ⟨v, hv, o, h1, h2, rfl⟩))
        (fun v _ x hx => by
          rcases HS.kh (specPtr v) with e | ⟨_, a2, -, e2, -, nv⟩
          · rw [← e]; exact hx
          · rw [hx] at e2; cases e2; exact absurd rfl (nv x))
      vcOS := J.vcOS
      userFr := J.userFr.keepA capE hdp
      frTh := J.frTh.keepA capE fun _ _ e => e
      bfSpec := J.bfSpec
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_q (QKeepA.of_vsA HS)
      activeReplyScs := J.activeReplyScs.of_q (QKeepA.of_vsA HS)
      domOK := J.domOK.keepS J.sr.toSchedSRN HS.domk hk hc (fun b hb hd => w.mem_eq hb (fun hp => by obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit; exact vr.ks b (V b hp) o (by omega) eo))
      ipiZero := J.ipiKeepOf w fun o ho hp => J.ipi_omegaA ho (vr.om _ (V _ hp))
      bufVs := bufVs'
      j5 := j5
      j7 := j7 }

end

end

end Fl4ProofsA64.P3
