/-
P3 (AArch64, delete hooks E4, Option T): **the per-step record `JStage3TA` across the deletion loop's slot writes**.

The loop's swap, zombie write and emptying write only cap-slot words (`W7.CapW H.tcbs {InOS OS} ∅`: `OS` slot words and
the TCBs' seven cap slots below offset 224) with a slot-only spec step (`SpecSlotA`). **`JStage3TA.of_slotW`** carries
every non-cap field of the record across such a write:

* a written (aligned) word lies in a heap TCB below offset 224 or in an `other` heap object (**`capw_inObjA`**,
  from `os_capw`), so it is apart from every SC, endpoint, notification and reply object and from the TCB fields
  from 224 (**`capw_apartA`**), and from the node words (`capw_ne_node`);
* the state-block globals the scheduler relation reads are off the slot words by the decode-site footprint
  (`hN`, `DelFootA.off`);
* the spec side is `SpecSlotA.sstepA` / `.kviewA` (`P3/IpcXferOrthA`) and TCBs equal up to their caps (`tcbNcA`).

The fields that read caps (the dead / free / original-cap facts, the IPC buffer slot, `objAlloc`, `idleAnchor`,
`finCov`, `sinv` (the IRQ node), `j5` / `j7`, ...) and the relation `j` are hypotheses, proved per step.

The reachable VSpace words (`vsOk`: `VrOK` over the narrowed `ent.vs`, D1b) are off the slot words
(`JStage3TA.vsr_offCapWA`): the two temporary hypotheses `hvsW` / `halv` are gone. The new D1b fields `zombieBnd` and
`devUtOff` read caps and are hypotheses, proved per step (`UtZombieA.ofSrcA`, `DevUtOffA.fromA`).
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3VsWriteTA
import Fl4ProofsA64.P3.Stage3SchedWrTA
import Fl4ProofsA64.P3.IpcXferOrthA
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.DelSactSlotA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## Where a slot word lies -/

theorem wa_val_tcbA {H : Heap} (hH : HeapOK H) {t K : U64} (ht : H t = some .tcb) (hK : K.val < 4096) :
    (wa t K).val = t.val + K.val := by
  have hf := hH.fits t _ ht
  simp only [HKind.bits] at hf
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

/-- **An aligned slot word lies in a heap TCB below offset 224 or in an `other` heap object.** -/
theorem capw_inObjA {H : Heap} {OS : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {b : U64}
    (hb : Aligned b) (h : W7.CapW H.tcbs {b | InOS OS b} ∅ b) :
    ∃ p k, H p = some k ∧ InObj p k b ∧ ((k = .tcb ∧ b.val < p.val + 224) ∨ ∃ z, k = .other z) := by
  rcases os_capw hO hb h with ⟨t, ht, K, hK, e⟩ | ⟨⟨-, p, k, hp, hk, hin⟩, hF⟩
  · have ht' : H t = some .tcb := ht
    have hv := wa_val_tcbA hH ht' (K := K) (by omega)
    subst e
    exact ⟨t, .tcb, ht', ⟨by omega, by simp only [HKind.bits]; omega⟩, Or.inl ⟨rfl, by omega⟩⟩
  · refine ⟨p, k, hp, hin, Or.inr ?_⟩
    rcases hk with rfl | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨rfl, hw⟩
    · exact absurd ⟨hb, p, .reply, hp, Or.inl rfl, hin⟩ hF
    · exact absurd ⟨hb, p, .sc z, hp, Or.inr (Or.inl ⟨z, rfl⟩), hin⟩ hF
    · exact ⟨z, rfl⟩
    · exact absurd ⟨hb, p, .ntfn, hp, Or.inr (Or.inr ⟨rfl, hw⟩), hin⟩ hF

/-- **A slot word is apart from every heap object but a TCB (below 224) or an `other` object.** -/
theorem capw_apartA {H : Heap} {OS : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {b : U64}
    (hb : Aligned b) (h : W7.CapW H.tcbs {b | InOS OS b} ∅ b) {q : U64} {k' : HKind} (hq : H q = some k')
    (hin : InObj q k' b) (hk : (k' ≠ .tcb ∧ ∀ z, k' ≠ .other z) ∨ (k' = .tcb ∧ q.val + 224 ≤ b.val)) : False := by
  obtain ⟨p, k, hp, hinp, hkp⟩ := capw_inObjA hH hO hb h
  by_cases e : p = q
  · subst e
    rw [hp] at hq
    cases hq
    rcases hkp with ⟨rfl, h2⟩ | ⟨z, rfl⟩
    · rcases hk with ⟨h1, -⟩ | ⟨-, h3⟩
      · exact h1 rfl
      · omega
    · rcases hk with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1 z rfl
      · cases h1
  · have := hH.disj p k q k' hp hq e
    unfold InObj at hinp hin
    omega

/-- The TCB fields from offset 224 are off the slot words. -/
theorem capw_tcbHiA {H : Heap} {OS : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {b : U64}
    (hb : Aligned b) (h : W7.CapW H.tcbs {b | InOS OS b} ∅ b) {t : U64} (ht : H t = some .tcb)
    (h1 : t.val + 224 ≤ b.val) (h2 : b.val < t.val + 4096) : False :=
  capw_apartA hH hO hb h ht ⟨by omega, by simp only [HKind.bits]; omega⟩ (Or.inr ⟨rfl, h1⟩)

/-- A word of a heap object of kind SC / endpoint / notification / reply is off the slot words. -/
theorem capw_objOffA {H : Heap} {OS : Set U64} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {b : U64}
    (hb : Aligned b) (h : W7.CapW H.tcbs {b | InOS OS b} ∅ b) {q : U64} {k' : HKind} (hq : H q = some k')
    (hin : InObj q k' b) (hk : k' = .ep ∨ k' = .ntfn ∨ k' = .reply ∨ ∃ z, k' = .sc z) : False := by
  refine capw_apartA hH hO hb h hq hin (Or.inl ⟨?_, fun z e => ?_⟩)
  · rintro rfl; rcases hk with h | h | h | ⟨z, h⟩ <;> cases h
  · subst e; rcases hk with h | h | h | ⟨z', h⟩ <;> cases h

/-- An aligned write of slot words, as a write set of aligned slot words (for P1's `W7.blk_of_capw`). -/
theorem writesIn_alA {s s' : S} {P : U64 → Prop} (w : WritesIn st s s' P) :
    WritesIn st s s' (fun b => Aligned b ∧ P b) :=
  ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩

/-- **A VSpace word of the reachable set is no slot word** (`VrOK`: placed in an `other` object, off the `OS`
slots). -/
theorem JStage3TA.vsr_offCapWA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {Pt Ub : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt) {b : U64} (h : VsR (L.ksb s) Pt b) :
    ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
  rintro (⟨t, ht, K, hK, e⟩ | ⟨hb, -⟩)
  · obtain ⟨Q, R', q⟩ := J.ent.bxi.1
    have hΩ := vr.om b h
    have := (q.omega b hΩ).2.1 t ht
    have hv := wa_val_tcbA J.ent.heap (show H t = some .tcb from ht) (K := K) (by omega)
    rw [e, hv] at this
    omega
  · exact vr.os b h hb

/-- `FootNA` does not read the loop's ghost, queues or hardware root. -/
theorem footNA_loopA {Z : XSetsA} {G : MdbGhostA} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {hw : HwRootA} {s : S} {b : U64} (h : FootNA (L := L) { Z with G := G, Q := Q, R := R, hw := hw } s b) :
    FootNA (L := L) Z s b := by
  cases h with
  | node c w hc hw => exact .node c b hc hw
  | cur w hw => exact .cur b hw
  | tcb t w ht hw => exact .tcb t b ht hw
  | sc c hc => exact .sc c hc
  | vcpu v w hv hw => exact .vcpu v b hv hw
  | irq i hi => exact .irq i hi
  | cur2 w hw => exact .cur2 b hw
  | glob w hw => exact .glob b hw
  | tcb2 t w ht hw => exact .tcb2 t b ht hw
  | sc2 c hc => exact .sc2 c hc
  | vs w hw => exact .vs b hw
  | ext w hw => exact .ext b hw

/-! ## The record across slot writes -/

/-- (record edit #8b-B1) The loop's J7 carries `J7PpA`'s facts. -/
instance J7LA.ppA (R : Set U64 → JSlotA S) : J7PpA st (J7LA st R) :=
  ⟨fun _ _ _ _ _ _ h => by
    obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, r⟩ := h
    exact ⟨Pt, Ub, vr, arm, link, vcks⟩⟩

set_option maxHeartbeats 1000000 in
/-- The IPC placement at fewer tracked buffers. -/
theorem Endp.IPlacedA.monoBfA {N T E R : Set U64} {Bf Bf' : Set (U64 × Fl4SpecA64.Word)}
    (h : Endp.IPlacedA N T E R Bf) (sub : Bf' ⊆ Bf) : Endp.IPlacedA N T E R Bf' := by
  have bw : ∀ w, BufW Bf' w → BufW Bf w := fun w ⟨bp, hbp, rest⟩ => ⟨bp, sub hbp, rest⟩
  exact
    { n := h.n
      e :=
        { tcb := h.e.tcb
          ep := h.e.ep
          rep := h.e.rep
          et := h.e.et
          rt := h.e.rt
          er := h.e.er
          balign := fun w g => h.e.balign w (bw w g)
          bt := fun w g => h.e.bt w (bw w g)
          be := fun w g => h.e.be w (bw w g)
          br := fun w g => h.e.br w (bw w g)
          binj := fun bp hbp bq hbq => h.e.binj bp (sub hbp) bq (sub hbq) }
      ne := h.ne
      nr := h.nr
      nb := fun q hq w g => h.nb q hq w (bw w g) }

/-- The scheduler placement at fewer tracked buffers. -/
theorem Endp.IpcSchedPlacementA.monoBfA {th : TypedHeapA} {N E R : Set U64} {Bf Bf' : Set (U64 × Fl4SpecA64.Word)}
    (h : IpcSchedPlacementA th N E R Bf) (sub : Bf' ⊆ Bf) : IpcSchedPlacementA th N E R Bf' :=
  { notification := h.notification
    endpoint := h.endpoint
    reply := h.reply
    buffer := fun w ⟨bp, hbp, rest⟩ => h.buffer w ⟨bp, sub hbp, rest⟩ }

/-- **`JStage3TA` across a write of slot words** (module docstring). -/
theorem JStage3TA.of_slotW {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st Rj) s a σ m)
    {Bf' : Set (U64 × Fl4SpecA64.Word)} (sub : Bf' ⊆ Bf)
    {G' : MdbGhostA} (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (HS : SpecSlotA σ σ') (hm : σ'.machineState = σ.machineState)
    (hN : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (jx : JAtZAX (L := L) AR { Z with G := G' } s' a σ' m)
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (objAlloc : ObjAllocA (st := st) { Z with G := G' } H OS s')
    (idleAnchor : IdleAnchorOffA (st := st) OS s')
    (bufCover : BufCover st Z.T Bf' s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (deadExt : DeadExtA st { Z with G := G' } OS Rp stack s' σ')
    (specFree : SpecFreeA st OS s' σ')
    (utBlk : UtBlk39A st OS s')
    (unmPt : UnmPtSpecA st { Z with G := G' } m OS s' σ')
    (specZero : SpecZeroFreeA st OS s' σ')
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (frBase : FrBaseApartA st OS s')
    (devFr : DevFrDisjA st H OS s' σ')
    (finCov : FinCovA Z.th σ')
    (zombieNoVcpu : ZombieTcbNoVcpuA st OS s')
    (zombieTcb : ZombieTcbTA st H OS s')
    (bufOff : BufOffA st { Z with G := G' } OS s' Bf')
    (zombieBnd : UtZombieA st OS s')
    (devUtOff : DevUtOffA st { Z with G := G' } H OS ia ie s')
    (capTy : CapTyA st H OS s')
    (ciSc : ∀ u ∈ OS, ∀ p b, capA st s' u = .SchedContext p b → specPtr p ≠ m.idleScOf m.curCore)
    (j5 : J5 { Z with G := G' } H OS s' σ' m)
    (j7 : J7LA st Rj { Z with G := G' } H OS s' σ' m) :
    JStage3TA st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf' stack κ n J5 (J7LA st Rj) s' a σ' m := by
  have hk := w.1
  have hc := w.2.1
  have hH := J.ent.heap
  have hO := J.ent.os
  have wA := writesIn_alA w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨blk, -, -, -, -, fld, nod, -⟩ := W7.blk_of_capw (BXI.blk J.ent.bxi) wA hB
  obtain ⟨Qb, Rb, q⟩ := J.ent.bxi.1
  have keep : ∀ b, Aligned b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b → L.mem s' b = L.mem s b :=
    fun b hb hn => w.mem_eq hb hn
  have hT : ∀ t ∈ Z.T, H t = some .tcb := fun t ht => by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  -- the TCB fields from 224
  have tw : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K h0 hK h8 =>
    fld t (by rw [J.tcbs]; exact ht) K h0 (by omega) h8
  -- the spec side
  obtain ⟨SS, NB⟩ := Endp.SpecSlotA.sstepA HS
  have kS : ∀ p x k, σ.kheap p = some (.schedContext x k) → σ'.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have bS : ∀ p x k, σ'.kheap p = some (.schedContext x k) → σ.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have bT : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x) ∧ tcbNcA y = tcbNcA x := by
    intro p y h
    rcases HS.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', e1, e2, e3⟩
    · exact ⟨y, e ▸ h, rfl⟩
    · rw [h] at e2; cases e2
    · rw [h] at e2; cases e2; exact ⟨x, e1, e3⟩
  -- the scheduler relation
  have sr0 : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable wA (fun b hb hr => ?_) SS NB
    have hcw := hB b hb
    rcases hr with ⟨c, hcs, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
    · exact capw_ne_node q hcw hcs ho e
    · exact hN b (.glob b (Or.inl e)) hb.2
    · exact hN b (.glob b (Or.inr e)) hb.2
    · have hKv : 224 ≤ K.val ∧ K.val < 4096 := by
        rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact capw_ne_hi q hcw (by rw [J.tcbs]; exact ht) hKv.1 hKv.2 e
    · obtain ⟨c, -, z, hz, hin⟩ := J.scFoot_heapA h
      have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
      rw [e] at hin
      exact capw_objOffA hH hO hb.1 hb.2 hz ⟨hin.1, by simp only [HKind.bits]; exact hin.2⟩
        (Or.inr (Or.inr (Or.inr ⟨z, rfl⟩)))
  have sr : SchedSRA st { Z with G := G' } m κ s' σ' :=
    ⟨{ sr0.toSchedSRN with rest := { sr0.rest with } }, sr0.rd⟩
  -- the IPC relations
  have ipcOff : ∀ b, Aligned b → W7.CapW H.tcbs {b | InOS OS b} ∅ b → ¬ IpcObjWA N E Rp b := fun b hb h hi => by
    obtain ⟨p, k, hp, hk, hin⟩ := J.ipc_hobjA hi
    exact capw_objOffA hH hO hb h hp hin (by rcases hk with rfl | rfl | rfl <;> simp)
  have tcbOff : ∀ b, Aligned b → W7.CapW H.tcbs {b | InOS OS b} ∅ b → ∀ t ∈ Z.T,
      t.val + 224 ≤ b.val → b.val < t.val + 4096 → False := fun b hb h t ht h1 h2 =>
    capw_tcbHiA hH hO hb h (hT t ht) h1 h2
  have ef : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb h
    refine keep b hb (fun hp => ?_)
    rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h⟩ | h
    · exact ipcOff b hb hp (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact ipcOff b hb hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · rcases h with ⟨h1, h2⟩ | h
      · unfold TOffN at h2; exact tcbOff b hb hp t ht (by omega) (by omega)
      · unfold TL at h; exact tcbOff b hb hp t ht (by omega) (by omega)
    · rcases hp with ⟨t, ht, K, hK, e⟩ | ⟨hos, -⟩
      · have ht' : t ∈ Z.T := by rw [← J.tcbs]; exact ht
        have := J.iplaced.e.bt b h t ht'
        have hv := wa_val_tcbA hH (hT t ht') (K := K) (by omega)
        rw [e, hv] at this
        omega
      · exact J.bufOff.os b h hos
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame J.iplaced.e ef (Endp.SpecSlotA.kviewA HS hm)
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine J.ntfn.frame J.iplaced.n (fun b hb h => keep b hb (fun hp => ?_))
      ⟨fun p x h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e), fun p x h => ?_⟩
    · rcases h with ⟨nn, hn, h1, h2⟩ | ⟨t, ht, h⟩
      · exact ipcOff b hb hp (Or.inl ⟨nn, hn, h1, by omega⟩)
      · have hta := J.sr.core.tcbs t ht
        have fv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => tfield_val hta hK
        have inT : t.val + 224 ≤ b.val ∧ b.val < t.val + 4096 := by
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [stA_eq, fv _ (by simp)]; simp
          · unfold tBlockA; rw [fv _ (by simp)]; simp
          · rw [badgeRegA_eq, fv _ (by simp)]; simp
          · unfold prioA; rw [fv _ (by simp)]; simp
          · rw [nextA_val hta]; simp [nextOff]
          · rw [prevA_val hta]; simp [prevOff]
        exact tcbOff b hb hp t ht inT.1 inT.2
    · obtain ⟨y, hy, e⟩ := HS.tcb h
      obtain ⟨h1, -, -, h4, h5, -⟩ := tcbNcA_eq e
      exact ⟨y, hy, h1, by unfold badgeOf; rw [h5], h4⟩
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x k h => ⟨x, k, kS _ _ _ h, rfl⟩)
      (fun r _ x' h => ⟨x', HS.back h (fun _ _ e => by cases e) (fun _ e => by cases e), rfl⟩)
    have hr3 := J.iplaced.e.rep r hr
    have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o ho
      have hv : (wa r o).val = r.val + o.val := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      have hal : Aligned (wa r o) := by unfold Aligned; rw [hv]; omega
      exact keep _ hal (fun hp => ipcOff _ hal hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)))
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have mcp : McpRelA Z.T m (L.mem s') σ' := fun t ht => by
    obtain ⟨x, hx, e, hf⟩ := J.mcp t ht
    obtain ⟨y, hy, ey⟩ := HS.tcb hx
    have hm' : y.tcbMcpriority = x.tcbMcpriority := by have h0 := congrArg Fl4SpecA64.Tcb.tcbMcpriority ey; exact h0
    have hfl : y.tcbFlags = x.tcbFlags := by have h0 := congrArg Fl4SpecA64.Tcb.tcbFlags ey; exact h0
    refine ⟨y, hy, ?_, fun g => (hf g).keep ?_ hfl⟩
    · unfold mcpA at e ⊢
      rw [tw t ht _ (by simp) (by simp) (by simp), hm']
      exact e
    · unfold flagsA
      exact tw t ht _ (by simp) (by simp) (by simp)
  have ye : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht => by
    unfold yieldA; exact tw t ht _ (by simp) (by simp) (by simp)
  have yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, ey⟩ := HS.tcb hx
      have hy' : y.tcbYieldTo = x.tcbYieldTo := by have h0 := congrArg Fl4SpecA64.Tcb.tcbYieldTo ey; exact h0
      exact ⟨y, hy, by rw [ye t ht, hy']; exact e⟩
    · rw [ye t ht] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc t ht h
      exact ⟨hC, y, k, kS _ _ _ hy, e⟩
    · obtain ⟨t, ht, e1, e2⟩ := J.yieldRel.frm c hcc y k (bS _ _ _ h) p hp
      exact ⟨t, ht, e1, by rw [ye t ht]; exact e2⟩
  have idleNoFault : IdleNoFaultA m σ' := fun c hcn => by
    obtain ⟨x, hx, e⟩ := J.idleNoFault c hcn
    obtain ⟨y, hy, ey⟩ := HS.tcb hx
    exact ⟨y, hy, by rw [← e]; have h0 := congrArg Fl4SpecA64.Tcb.tcbFault ey; exact h0⟩
  -- the entry invariants
  have vsK : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb =>
    keep b (J.vsOk.al b hb) (J.vsr_offCapWA J.vsOk hb)
  have vsT := utVsPt_keepA J.ent.vs hk vsK
  have ent : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' :=
    { heap := hH
      bxi := BlkOK.bxi blk
      os := hO
      user := J.ent.user.ksb hk
      vs := vsT.1
      ksw := by rw [hk]; exact J.ent.ksw }
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R :=
    W7.inv_of_capw J.sq wA fun b hb => (hB b hb).elim Or.inr fun h' => Or.inl (Or.inl h'.1)
  have poolOff : PoolOff st H Z.Cs OS s' := by
    refine poolOff_keepTableA (Z := Z) J.poolOff hk fun i => vsK _ (Or.inr ?_)
    obtain ⟨v1, v2, v3⟩ := AtOff.v i
    exact ⟨AtOff i, v1, v2, v3, rfl⟩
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
      tabInj := fun i j p h1 h2 => J.tabInj i j p (by rw [← HS.asid]; exact h1) (by rw [← HS.asid]; exact h2)
      poolOff := poolOff
      objAlloc := objAlloc
      idleAnchor := idleAnchor
      vsVc := by rw [show L.ksb s' = L.ksb s from hk]; exact J.vsVc
      sr := sr
      scCov := fun p x k h => J.scCov p x k (bS _ _ _ h)
      scSize := fun c hcm x k h => J.scSize c hcm x k (bS _ _ _ h)
      ep := { ep := ep.ep, reply := ep.reply, tcb := ep.tcb, buf := fun bp h => ep.buf bp (sub h) }
      ntfn := ntfn
      reply := reply
      bufCover := bufCover
      bufNative := bufNative
      iplaced := J.iplaced.monoBfA sub
      ipcPlace := J.ipcPlace.monoBfA sub
      idleNoFault := idleNoFault
      mcp := mcp
      yieldRel := yieldRel
      sinv := sinv
      sidle := sidle
      sact := J.sact.slotA HS
      setsInH := { J.setsInH with }
      utIpc := J.utIpc
      ipcTh := J.ipcTh
      deadExt := deadExt
      specFree := specFree
      utBlk := utBlk
      unmPt := unmPt
      tabS1 := fun qq hq =>
        ⟨fun i hi h => (J.tabS1 qq hq).mem i hi
          (footA_schedA (Z := Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
            (FootA.monoA (Z := { { Z with G := G' } with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
          (J.tabS1 qq hq).obj⟩
      tabExt :=
        ⟨fun qq hq i hi h => J.tabExt.mem qq hq i hi
          (footA_schedA (Z := extZA Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
            (FootA.monoA (Z := extZA { Z with G := G' }) rfl rfl (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
          J.tabExt.obj⟩
      specZero := specZero
      origLive := origLive
      nullOrig := nullOrig
      thPos := fun p z h => J.thPos p z h
      frBase := frBase
      devFr := devFr
      finCov := finCov
      idleAll := J.idleAll.keepA
        (fun c hcs => specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs)))
        (fun c hcs => specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs)))
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := zombieNoVcpu
      zombieTcb := zombieTcb
      bufOff := bufOff
      vsOk := by
        unfold UtVsOkA
        rw [show L.ksb s' = L.ksb s from hk, vsT.2]
        exact J.vsOk
      domOK := J.domOK.keepS J.sr.toSchedSRN HS.domk hk hc (fun b hb hd => w.mem_eq hb (fun h => J.capw_domA h hd))
      ipiZero := J.ipiKeepOf w fun o ho h => J.ipi_capwA ho h
      bufVs := by
        rw [show L.ksb s' = L.ksb s from hk, vsT.2]
        exact fun b ⟨bp, hbp, r⟩ => J.bufVs b ⟨bp, sub hbp, r⟩
      bufAl := fun t ht y h => by
        obtain ⟨x, hx, e⟩ := bT _ y h
        have h0 : y.tcbIpcBuffer = x.tcbIpcBuffer := by
          have h1 := congrArg Fl4SpecA64.Tcb.tcbIpcBuffer e
          exact h1
        rw [h0]; exact J.bufAl t ht x hx
      zombieBnd := zombieBnd
      devUtOff := devUtOff
      capTy := capTy
      scCpu := J.scCpu
      scNZ := J.scNZ
      runVcpu := J.runVcpu.keep (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp))
        (fun y hy => tw y hy 3672#u64 (by simp) (by simp) (by simp))
      vr := J.vr_keepA (fun r hr => keep _ (J.rTcbValA hr).2 (fun hp => ipcOff _ (J.rTcbValA hr).2 hp
          (Or.inr (Or.inr ⟨r, hr, by have := (J.rTcbValA hr).1; omega,
            by have := (J.rTcbValA hr).1; omega⟩))))
        (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp))
      ciSc := ciSc
      noSwitch := fun u e => J.noSwitch u (by rw [HS.act] at e; exact e)
      vcRun := J.vcRun.keepA (fun t ht => tw t ht 3664#u64 (by simp) (by simp) (by simp)) (fun v hv =>
        keep _ (vcAl24A (J.ap.vcAl v hv)) (fun hp => hp.elim (J.ap.vc v hv _ (Or.inr rfl)).2
          (fun hp => (J.ap.vc v hv _ (Or.inr rfl)).1 hp.1)))
        (fun v hv => keep v (J.ap.vcAl v hv) (fun hp => hp.elim (J.ap.vc v hv _ (Or.inl rfl)).2
          (fun hp => (J.ap.vc v hv _ (Or.inl rfl)).1 hp.1)))
        (fun t ht => tw t ht 3672#u64 (by simp) (by simp) (by simp))
      blkQ := J.blkQ.keepA (fun t ht => tw t ht 3336#u64 (by simp) (by simp) (by simp))
        (fun t _ x' h => Or.inr (by
          obtain ⟨x, hx, e⟩ := bT _ x' h
          exact ⟨x, hx, (tcbNcA_eq e).1.symm⟩))
        (fun p y h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
        (fun p y h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_q (QKeepA.of_slotA HS)
      activeReplyScs := J.activeReplyScs.of_q (QKeepA.of_slotA HS)
      j5 := j5
      j7 := j7 }

end

end

end Fl4ProofsA64.P3
