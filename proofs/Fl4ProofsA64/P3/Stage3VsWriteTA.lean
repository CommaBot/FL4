/-
P3 (AArch64, delete hooks E4, Option T): **`JStage3TA` across VSpace table / pool / ASID-table word writes**:
`P3/Stage3VsWriteA`'s `JStage3A.of_vsWrite` and the record lemmas it uses, for the per-step record `JStage3TA`
(`P3/Stage3TA`; `sys` there was `ent` here: the caller gives `EntryInvA` after the write). Proofs copied verbatim by
`handoff/tools/gen_vswta.sh` (`copy_ta.py`: `JStage3A` → `JStage3TA`, `.sys.ent` → `.ent`).
No named premise. New module.
-/
import Fl4ProofsA64.P3.DelJ7LA
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.Stage3VsWriteA
import Fl4ProofsA64.P3.Stage3SchedWrTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`SActA` across a VSpace step** (only non-VCPU arch objects change). -/
theorem SActA.vsA {σ σ' : Fl4SpecA64.State Unit} (h : SActA σ) (HS : VsSpecA σ σ') : SActA σ' where
  f1 := fun u e => by
    have e1 : σ'.schedulerAction = σ.schedulerAction := by rw [HS.eq]
    have e2 : σ'.curThread = σ.curThread := by rw [HS.eq]
    have e3 : σ'.idleThread = σ.idleThread := by rw [HS.eq]
    rw [e2, e3]
    exact h.f1 u (e1 ▸ e)
  f2 := by
    obtain ⟨x, hx, hs⟩ := h.f2
    have e2 : σ'.curThread = σ.curThread := by rw [HS.eq]
    exact ⟨x, by rw [e2]; exact HS.keep hx (fun _ e => by cases e), hs⟩

section offTA
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
  (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R) s a σ m)
include J

/-- An SC word lies inside its heap SC object (`scSize`). -/
theorem JStage3TA.scFoot_heapA {b : U64} (h : ScFootA Z.C m σ b) :
    ∃ c ∈ Z.C, ∃ z, H c = some (.sc z) ∧ InSC c (H.scBits c) b := by
  obtain ⟨c, hc, x, k, hk, h1, h2⟩ := h
  have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
  obtain ⟨z, hz⟩ := hcH
  refine ⟨c, hc, z, hz, h1, lt_of_lt_of_le h2 ?_⟩
  have := (J.scSize c hc x k hk).1
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) this) _

/-- A word of a heap object that is no state-block `other` region is off the 128 nodes. -/
theorem JStage3TA.heap_offNodesA {p b : U64} {k : HKind} (hp : H p = some k) (h1 : p.val ≤ b.val)
    (h2 : b.val < p.val + 2 ^ k.bits) :
    ¬ ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := by
  rintro ⟨n1, n2⟩
  by_cases ho : ∃ z, k = .other z
  · obtain ⟨z, rfl⟩ := ho
    simp only [HKind.bits] at h2
    rcases J.ko.2 p z hp with h | h | h | h <;> omega
  · have := J.ko.1 p k hp (fun z e => ho ⟨z, e⟩)
    omega

/-- An IPC word lies in an endpoint, notification or reply heap object. -/
theorem JStage3TA.ipc_hobjA {b : U64} (h : IpcObjWA N E Rp b) :
    ∃ p k, H p = some k ∧ (k = .ep ∨ k = .ntfn ∨ k = .reply) ∧ InObj p k b := by
  rcases h with ⟨n, hn, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨r, hr, h1, h2⟩
  · exact ⟨n, .ntfn, J.utIpc.ntfn n hn, Or.inr (Or.inl rfl), h1, by simpa [HKind.bits] using h2⟩
  · exact ⟨e, .ep, J.utIpc.ep e he, Or.inl rfl, h1, by simpa [HKind.bits] using h2⟩
  · exact ⟨r, .reply, J.utIpc.reply r hr, Or.inr (Or.inr rfl), h1, by simpa [HKind.bits] using h2⟩

/-- An IPC word is not in `H.omega ∖ H.frame` (the CSpace, VSpace, table and VCPU words). -/
theorem JStage3TA.ipc_omegaA {b : U64} (hΩ : b ∈ H.omega) (hF : b ∉ H.frame) : ¬ IpcObjWA N E Rp b := by
  intro h
  obtain ⟨p, k, hp, hk, hin⟩ := J.ipc_hobjA h
  obtain ⟨hal, q, kq, hq, hkq, hinq⟩ := hΩ
  by_cases e : q = p
  · subst e; rw [hp] at hq; cases hq
    rcases hk with rfl | rfl | rfl
    · rcases hkq with hh | ⟨z, hh⟩ | ⟨z, hh⟩ | ⟨hh, -⟩ <;> cases hh
    · rcases hkq with hh | ⟨z, hh⟩ | ⟨z, hh⟩ | ⟨-, hw⟩ <;> try cases hh
      exact hF ⟨hal, q, .ntfn, hp, Or.inr (Or.inr ⟨rfl, hw⟩), hin⟩
    · exact hF ⟨hal, q, .reply, hp, Or.inl rfl, hin⟩
  · have := J.ent.heap.disj p k q kq hp hq (Ne.symm e)
    unfold InObj at hin hinq
    omega

end offTA

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across VSpace table / pool / ASID-table word writes** (module docstring). -/
theorem JStage3TA.of_vsWrite {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st Rj) s a σ m)
    {hw : HwRootA} {P : U64 → Prop} (w : WritesIn st s s' P)
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b)
    (hbf : ∀ b, P b → ¬ BufW Bf b) (HS : VsSpecA σ σ')
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (jx : JAtZAX (L := L) AR { Z with hw := hw } s' a' σ' m)
    (ent : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s')
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv s')
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb Lv s') b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS s')
    (unmPt : UnmPtSpecA st { Z with hw := hw } m OS s' σ')
    (j5 : J5 { Z with hw := hw } H OS s' σ' m)
    (j7 : J7LA st Rj { Z with hw := hw } H OS s' σ' m) :
    JStage3TA st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st Rj) s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  have V : ∀ b, P b → VsR (L.ksb s) Pt b := hP Pt Ub vr link
  have keep : ∀ b, Aligned b → ¬ P b → L.mem s' b = L.mem s b := fun b hb hn => w.mem_eq hb hn
  obtain ⟨Qb, Rb, q⟩ := J.ent.bxi.1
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
    have al0 := J.ent.os.al0 hy
    have hfit := J.ent.os.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact keep _ (J.ent.os.al hy o1 o2) (fun h => offOS _ h ⟨y, hy, by omega, by omega⟩)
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
    { ent := ent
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
      sidle := J.sidle.vsA HS
      runVcpu := J.runVcpu.keep (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp))
        (fun y hy => tw y hy 3672#u64 (by simp) (by simp))
      vr := J.vr_keepA (fun r hr => keep _ (J.rTcbValA hr).2 (fun hp => by
          have hv := (J.rTcbValA hr).1
          exact offI _ hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))))
        (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp))
      ciSc := fun u hu p b h => J.ciSc u hu p b ((capE u hu).symm.trans h)
      noSwitch := fun u e => J.noSwitch u (by rw [act] at e; exact e)
      sact := J.sact.vsA HS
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
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA (fun t ht => tw t ht 3664#u64 (by simp) (by simp)) (fun v hv =>
        keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))
        (fun v hv => keep _ (J.ap.vcAl v hv) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩))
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
