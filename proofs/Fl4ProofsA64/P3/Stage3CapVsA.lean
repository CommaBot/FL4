/-
P3 (AArch64, merge line, D8 step 5, Architect option A): **the spec side of a whole cap-writing arm** — one
slot-only step (`SpecSlotA`: the `setCap`) followed by VSpace changes (`VsSpecA`: arch objects other than VCPUs,
the opaque machine part), with the ASID table kept — as one relation `CapVsSpecA`, and its consequences for the
record (`SStepA`, `NoBlockESc`, `Endp.KView`, object keeping). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapFrameA
import Fl4ProofsA64.P3.Stage3CapSlotA
import Fl4ProofsA64.P3.Stage3VsCloseA
import Fl4ProofsA64.P3.IpcXferOrthA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **A slot step followed by a VSpace step** (module docstring). -/
structure CapVsSpecA (σ σ' : Fl4SpecA64.State Unit) : Prop extends SpecGlobA σ σ' where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    (∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∨
    (∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ tcbNcA x' = tcbNcA x) ∨
    ∃ a a', σ.kheap p = some (.archObj a) ∧ σ'.kheap p = some (.archObj a') ∧ (∀ v, a ≠ .vcpu v) ∧ (∀ v, a' ≠ .vcpu v)
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

/-- Compose the two steps (the ASID table kept). -/
theorem CapVsSpecA.of_steps {σ σc σ' : Fl4SpecA64.State Unit} (h1 : SpecSlotA σ σc) (h2 : VsSpecA σc σ')
    (ha : σ'.archState.armAsidTable = σc.archState.armAsidTable) (hm : σc.machineState = σ.machineState) :
    CapVsSpecA σ σ' := by
  have e := h2.eq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1.domk.trans h2.domk⟩, fun p => ?_, ?_⟩
  · rw [e]; exact h1.cur
  · rw [e]; exact h1.idle
  · rw [e]; exact h1.csc
  · rw [e]; exact h1.act
  · rw [e]; exact h1.time
  · rw [e]; exact h1.irqS
  · rw [e]; exact h1.irqN
  · rw [e]; exact h1.rq
  · rw [e]; exact h1.rls
  · rw [e]; exact h1.cons
  · rw [e]; exact h1.repr
  · rw [e]; exact h1.dom
  · rw [e]; exact h1.domT
  · exact ha.trans h1.asid
  · exact h2.vcur.trans h1.vcur
  · rcases h2.kh p with e2 | ⟨a, a', e1, e2, n1, n2⟩
    · rcases h1.kh p with e1 | ⟨r, cs, cs', f1, f2⟩ | ⟨x, x', f1, f2, g1⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (Or.inl ⟨r, cs, cs', f1, e2.trans f2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, x', f1, e2.trans f2, g1⟩))
    · rcases h1.kh p with e1' | ⟨r, cs, cs', f1, f2⟩ | ⟨x, x', f1, f2, g1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨a, a', e1'.symm.trans e1, e2, n1, n2⟩))
      · rw [f2] at e1; cases e1
      · rw [f2] at e1; cases e1
  · rw [e]; show σc.machineState.underlyingMemory = _; rw [hm]

section api
variable {σ σ' : Fl4SpecA64.State Unit}

theorem CapVsSpecA.keep (H : CapVsSpecA σ σ') {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : σ.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) (ht : ∀ x, ko ≠ .tcb x)
    (ha : ∀ a, ko ≠ .archObj a) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩ | ⟨a, a', e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hk r cs)
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ht x)
  · rw [h] at e1; exact absurd (Option.some.inj e1) (ha a)

theorem CapVsSpecA.back (H : CapVsSpecA σ σ') {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : σ'.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) (ht : ∀ x, ko ≠ .tcb x)
    (ha : ∀ a, ko ≠ .archObj a) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩ | ⟨a, a', -, e2, -⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (hk r cs')
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ht x')
  · rw [h] at e2; exact absurd (Option.some.inj e2) (ha a')

theorem CapVsSpecA.tcb (H : CapVsSpecA σ σ') {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (h : σ.kheap p = some (.tcb x)) : ∃ x', σ'.kheap p = some (.tcb x') ∧ tcbNcA x' = tcbNcA x := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨y, y', e1, e2, hy⟩ | ⟨a, a', e1, -⟩
  · exact ⟨x, by rw [e]; exact h, rfl⟩
  · rw [h] at e1; cases e1
  · rw [h] at e1
    obtain rfl : x = y := by injection e1 with e1; injection e1
    exact ⟨y', e2, hy⟩
  · rw [h] at e1; cases e1

theorem CapVsSpecA.tcbBack (H : CapVsSpecA σ σ') {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.Tcb}
    (h : σ'.kheap p = some (.tcb y)) : ∃ x, σ.kheap p = some (.tcb x) ∧ tcbNcA y = tcbNcA x := by
  rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', e1, e2, e3⟩ | ⟨a, a', -, e2, -⟩
  · exact ⟨y, e ▸ h, rfl⟩
  · rw [h] at e2; cases e2
  · rw [h] at e2; cases e2; exact ⟨x, e1, e3⟩
  · rw [h] at e2; cases e2

theorem CapVsSpecA.sstepA (h : CapVsSpecA σ σ') : SStepA σ σ' ∧ NoBlockESc σ σ' := by
  have nc := fun p x (hx : σ.kheap p = some (.tcb x)) => h.tcb hx
  refine ⟨⟨⟨h.cur, h.csc, h.idle, h.time, h.cons, h.repr, h.dom, h.domT⟩, h.act, h.rq, h.rls,
    fun p x n hx => (h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)).trans hx.symm,
    fun p x hx => ?_,
    fun p x n hx => (h.back hx (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)).trans hx.symm,
    fun p y hy => ?_,
    fun p y hy => ⟨y, h.back hy (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩⟩, ?_⟩
  · obtain ⟨y, hy, e⟩ := nc p x hx
    obtain ⟨-, h2, h3, h4, -, -⟩ := tcbNcA_eq e
    exact ⟨y, hy, h2, h3, h4⟩
  · obtain ⟨x, hx, -⟩ := h.tcbBack hy
    exact ⟨x, hx⟩
  · intro p x y hx hy
    obtain ⟨y', hy', e⟩ := nc p x hx
    rw [hy] at hy'
    cases hy'
    have hs := (tcbNcA_eq e).1
    have hf : y.tcbFault = x.tcbFault := by have := congrArg Tcb.tcbFault e; exact this
    exact Or.inl ⟨hs, fun hc => by rwa [hs, hf] at hc⟩

theorem CapVsSpecA.kviewA (h : CapVsSpecA σ σ') : Endp.KView σ σ' := by
  refine ⟨fun p x hx => h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e),
    fun p x hx => ⟨x, h.keep hx (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩,
    fun p x hx => ?_, h.um⟩
  obtain ⟨z', e2, e3⟩ := h.tcb hx
  obtain ⟨h1, -, -, h4, h5, -⟩ := tcbNcA_eq e3
  have hf : z'.tcbFault = x.tcbFault := by have := congrArg Tcb.tcbFault e3; exact this
  have hn : z'.tcbBoundNotification = x.tcbBoundNotification := by
    have := congrArg Tcb.tcbBoundNotification e3; exact this
  exact ⟨z', e2, h1, by rw [h5], h4, hf, hn⟩

end api

local notation "wa" => core.num.U64.wrapping_add

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a whole cap-writing arm with a two-way ghost update**: as `of_capVsA`, but the final record
holds at new relation ghosts `S1'`, `Zl'` (`XSetsA.Lv`), `T2'`, `Sh2'` and new record tables `Tb'` / depths `Lv'`
(arbitrary: a map grows them, an unmap shrinks them, ASID assign inserts roots). `Pp`, `X`, `Y`, `th`, `G` and the
scheduler / IPC ghosts are kept. The fields that read these ghosts are hypotheses at the final state. -/
theorem JStage3A.of_capVsGA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Ac' Pp Tb : Set U64}
    {Lv Lv' Zl' Sh2' : U64 → Nat} {Tb' S1' T2' : Set U64} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σc σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {hw : HwRootA} {P : U64 → Prop}
    (w : WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b))
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b)
    (hbf : ∀ b, P b → ¬ BufW Bf b)
    (HS1 : SpecSlotA σ σc) (hm1 : σc.machineState = σ.machineState) (HS2 : VsSpecA σc σ')
    (hasid : σ'.archState.armAsidTable = σc.archState.armAsidTable)
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (hN : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (jx : JAtZAX (L := L) AR { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } s' a' σ' m)
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb' Lv' ia ie s')
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb' Lv' s')
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb' Lv' s') b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sinv : SInvXA σ' m n)
    (objAlloc : ObjAllocA (st := st) { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS s')
    (idleAnchor : IdleAnchorOffA (st := st) OS s')
    (bufCover : BufCover st Z.T Bf s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (deadExt : DeadExtA st { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } OS Rp stack s' σ')
    (specFree : SpecFreeA st OS s' σ')
    (utBlk : UtBlk39A st OS s')
    (unmPt : UnmPtSpecA st { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } m OS s' σ')
    (specZero : SpecZeroFreeA st OS s' σ')
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (frBase : FrBaseApartA st OS s')
    (devFr : DevFrDisjA st H OS s' σ')
    (finCov : FinCovA Z.th σ')
    (zombieNoVcpu : ZombieTcbNoVcpuA st OS s')
    (zombieTcb : ZombieTcbTA st H OS s')
    (bufOff : BufOffA st { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } OS s' Bf)
    (zombieBnd : UtZombieA st OS s')
    (devUtOff : DevUtOffA st { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS ia ie s')
    (sidle : SIdleA σ' m n)
    (capTy : CapTyA st H OS s')
    (vcRun : VcRunA st Z.T Z.V s')
    (vcSym1 : VcSym1A st Z.T s') (vcSym2 : VcSym2A st Z.V s')
    (symL : SymL st H Z.Cs s')
    (zwf : DelInvA st Z.th s')
    (fhOK : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh : VfhA st Z.T s')
    (ptCapIn : PtCapInA { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } (L.mem s'))
    (utWin : UtWinCapA st OS s') (devWin : DevWinCapA st OS s') (userFr : UserFrSpecA st H OS s' σ') (frTh : FrThA st Z.th OS s')
    (j5 : J5 { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS s' σ' m)
    (j7 : J7A st Rj { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS s' σ' m)
    (ap' : SlotApA { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS (L.ksb s'))
    (s1' : S1' ⊆ Tb')
    (ptH' : PtHA H (Z.Pp ∪ S1'))
    (setsInH' : SetsInHA { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H)
    (vsVc' : ∀ b, VsFootA Z.Pp S1' Z.Y (L.ksb s') b → ¬ VcW Z.V b)
    (tabS1' : ∀ q ∈ S1', TabOffA (L := L) { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } m s' q)
    (tabExt' : ExtTabOffA (L := L) { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } m s') :
    JStage3A st AR { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } H OS U Ac' Pp Tb' Lv' ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a' σ' m := by
  have HS : CapVsSpecA σ σ' := CapVsSpecA.of_steps HS1 HS2 hasid hm1
  have hk := w.1
  have vk : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (core.num.U64.wrapping_add v o) = L.mem s (core.num.U64.wrapping_add v o) := by
    obtain ⟨Pt7, Ub7, vr7, -, arm7, -, -, -, -, link7, -⟩ := J.j7
    intro v hv o h1 h2
    obtain ⟨al, nw⟩ := vcw_notCapWA J.sys.ent.heap arm7.vh J.vcOS hv h1 h2
    exact w.mem_eq al (fun hb => hb.elim nw (fun hp => vr7.vc _ (hP Pt7 Ub7 vr7 link7 _ hp) ⟨v, hv, o, h1, h2, rfl⟩))
  have hc := w.2.1
  have hH := J.sys.ent.heap
  have hO := J.sys.ent.os
  obtain ⟨Qb, Rb, q⟩ := J.sys.ent.bxi.1
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  have V : ∀ b, P b → VsR (L.ksb s) Pt b := hP Pt Ub vr link
  have keep : ∀ b, Aligned b → ¬ (W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b) → L.mem s' b = L.mem s b :=
    fun b hb hn => w.mem_eq hb hn
  have hT : ∀ t ∈ Z.T, H t = some .tcb := fun t ht => by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have hB : ∀ b, Aligned b → W7.CapW H.tcbs {b | InOS OS b} ∅ b → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb h => os_capw hO hb h
  -- P is off the record's words
  have offT : ∀ b, P b → ∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
    have := (q.omega b (vr.om b (V b hb))).2.1 t (J.tcbs ▸ ht)
    omega
  have offI : ∀ b, P b → ¬ IpcObjWA N E Rp b := fun b hb => J.ipc_omegaA (vr.om b (V b hb)) (vr.sg b (V b hb))
  have offSC : ∀ b, P b → ¬ ScFootA Z.C m σ b := fun b hb h => by
    obtain ⟨c, hcC, z, hz, hin⟩ := J.scFoot_heapA h
    exact vr.sc b (V b hb) c ⟨z, hz⟩ hin
  have offN : ∀ b, P b → ¬ ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := fun b hb => by
    obtain ⟨-, p, k, hp, -, hin⟩ := vr.om b (V b hb)
    exact J.heap_offNodesA hp hin.1 hin.2
  have ipcOff : ∀ b, Aligned b → (W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b) → ¬ IpcObjWA N E Rp b := by
    intro b hb hp hi
    rcases hp with h | h
    · obtain ⟨p, k, hp, hk, hin⟩ := J.ipc_hobjA hi
      exact capw_objOffAG hH hO hb h hp hin (by rcases hk with rfl | rfl | rfl <;> simp)
    · exact offI b h hi
  have tcbOff : ∀ b, Aligned b → (W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b) → ∀ t ∈ Z.T,
      t.val + 224 ≤ b.val → b.val < t.val + 4096 → False := by
    intro b hb hp t ht h1 h2
    rcases hp with h | h
    · exact capw_tcbHiAG hH hO hb h (hT t ht) h1 h2
    · have := offT b h t ht
      omega
  have tw : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K h0 hK h8
    have hta := J.sr.core.tcbs t ht
    have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
    refine keep _ (field_aligned hta (by omega) h8) (fun hp => tcbOff _ (field_aligned hta (by omega) h8) hp t ht
      (by omega) (by omega))
  -- the spec side
  obtain ⟨SS, NB⟩ := HS.sstepA
  have kS : ∀ p x k, σ.kheap p = some (.schedContext x k) → σ'.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
  have bS : ∀ p x k, σ'.kheap p = some (.schedContext x k) → σ.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.back h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
  have bT : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x) ∧ tcbNcA y = tcbNcA x :=
    fun p y h => HS.tcbBack h
  have wA : WritesIn st s s' (fun b => Aligned b ∧ (W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b)) :=
    ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  -- the scheduler relation
  have sr0 : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable wA (fun b hb hr => ?_) SS NB
    rcases hb.2 with hcw0 | hpP
    · have hcw := hB b hb.1 hcw0
      rcases hr with ⟨c, hcs, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
      · exact capw_ne_node q hcw hcs ho e
      · exact hN b (.glob b (Or.inl e)) hcw0
      · exact hN b (.glob b (Or.inr e)) hcw0
      · have hKv : 224 ≤ K.val ∧ K.val < 4096 := by
          rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact capw_ne_hi q hcw (by rw [J.tcbs]; exact ht) hKv.1 hKv.2 e
      · obtain ⟨c, -, z, hz, hin⟩ := J.scFoot_heapA h
        have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
        rw [e] at hin
        exact capw_objOffAG hH hO hb.1 hcw0 hz ⟨hin.1, by simp only [HKind.bits]; exact hin.2⟩
          (Or.inr (Or.inr (Or.inr ⟨z, rfl⟩)))
    · rcases hr with ⟨c, hcs, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
      · have hin := J.sr.toSchedSRN.node_in hcs ho
        obtain ⟨nn, -, hn, hcs'⟩ := J.sr.csN
        have hcl : c.val < 128 := by have := (hcs' c).1 hcs; omega
        have hv := nodeAt_valSc (s := s) J.sr.ksFit hcl ho
        exact offN b hpP (by rw [e, hv]; omega)
      · exact vr.ks b (V b hpP) 8#u64 (by simp) e.symm
      · exact vr.ks b (V b hpP) 16#u64 (by simp) e.symm
      · have hta := J.sr.core.tcbs t ht
        have hKv : K.val + 8 ≤ 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        have := offT b hpP t ht
        rw [e, hv] at this
        omega
      · exact offSC b hpP h
  have sr : SchedSRA st { Z with hw := hw, S1 := S1', Lv := Zl', T2 := T2', Sh2 := Sh2' } m κ s' σ' :=
    ⟨{ sr0.toSchedSRN with rest := { sr0.rest with } }, sr0.rd⟩
  -- the IPC relations
  have ef : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb h
    refine keep b hb (fun hp => ?_)
    rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h⟩ | h
    · exact ipcOff b hb hp (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
    · exact ipcOff b hb hp (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
    · rcases h with ⟨h1, h2⟩ | h
      · unfold TOffN at h2; exact tcbOff b hb hp t ht (by omega) (by omega)
      · unfold TL at h; exact tcbOff b hb hp t ht (by omega) (by omega)
    · rcases hp with hp | hp
      · rcases hp with ⟨t, ht, K, hK, e⟩ | ⟨hos, -⟩
        · have ht' : t ∈ Z.T := by rw [← J.tcbs]; exact ht
          have := J.iplaced.e.bt b h t ht'
          have hv := wa_val_tcbAG hH (hT t ht') (K := K) (by omega)
          rw [e, hv] at this
          omega
        · exact J.bufOff.os b h hos
      · exact hbf b hp h
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame J.iplaced.e ef HS.kviewA
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine J.ntfn.frame J.iplaced.n (fun b hb h => keep b hb (fun hp => ?_))
      ⟨fun p x h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e),
        fun p x h => ?_⟩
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
      (fun r _ x' h => ⟨x', HS.back h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩)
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
  exact
    { sys := sys
      j := jx
      tcbs := J.tcbs
      scs := J.scs
      sq := sq
      ap := ap'
      pp := J.pp
      s1 := s1'
      ko := by rw [show L.ksb s' = L.ksb s from hk]; exact J.ko
      ptH := ptH'
      tabInj := fun i j p h1 h2 => J.tabInj i j p (by rw [← HS.asid]; exact h1) (by rw [← HS.asid]; exact h2)
      poolOff := poolOff
      objAlloc := objAlloc
      idleAnchor := idleAnchor
      vsVc := vsVc'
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
      setsInH := setsInH'
      utIpc := J.utIpc
      ipcTh := J.ipcTh
      deadExt := deadExt
      specFree := specFree
      utBlk := utBlk
      unmPt := unmPt
      tabS1 := tabS1'
      tabExt := tabExt'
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
      vsOk := vsOk'
      bufAl := fun t ht y h => by
        obtain ⟨x, hx, e⟩ := bT _ y h
        have h0 : y.tcbIpcBuffer = x.tcbIpcBuffer := by
          have h1 := congrArg Fl4SpecA64.Tcb.tcbIpcBuffer e
          exact h1
        rw [h0]; exact J.bufAl t ht x hx
      zombieBnd := zombieBnd
      devUtOff := devUtOff
      sidle := sidle
      capTy := capTy
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := vcRun
      vcSym1 := vcSym1
      runVcpu := J.runVcpu.keep (fun y hy => by rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp))
        (fun y hy => tw y hy 3672#u64 (by simp) (by simp) (by simp))
      vcSym2 := vcSym2
      blkQ := J.blkQ.keepA (fun t ht => tw t ht 3336#u64 (by simp) (by simp) (by simp))
        (fun t _ x' h => Or.inr (let ⟨x, hx, e⟩ := bT _ x' h; ⟨x, hx, (tcbNcA_eq e).1.symm⟩))
        (fun p y h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)) (fun p y h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e))
      heapWin := J.heapWin
      coresAll := J.coresAll
      ptCapIn := ptCapIn
      symL := symL
      fhOK := fhOK
      vfh := vfh
      zwf := zwf
      schedValid := (J.schedValid.ofSlot HS1).ofVs HS2
      utWin := utWin
      devWin := devWin
      vcBack := vcBack_keepA J.vcRun.vtcb (fun v hv => by
          have h0 := vk v hv 0#u64 (by simp) (by simp)
          rwa [wa_zeroVcA] at h0) (fun t ht => tw t ht 3664#u64 (by simp) (by simp) (by simp)) J.vcBack
      runBack := runBack_keepA J.vcRun.run (fun t ht => tw t ht 3672#u64 (by simp) (by simp) (by simp))
        (fun v hv => vk v hv 24#u64 (by simp) (by simp)) J.runBack
      vcSnap := J.vcSnap.keepA vk (fun v _ x hx => by
        rcases HS.kh (specPtr v) with e | ⟨_, _, _, -, e2⟩ | ⟨_, _, -, e2, -⟩ | ⟨_, a2, -, e2, -, nv⟩
        · rw [← e]; exact hx
        · rw [hx] at e2; cases e2
        · rw [hx] at e2; cases e2
        · rw [hx] at e2; cases e2; exact absurd rfl (nv x))
      vcOS := J.vcOS
      userFr := userFr
      frTh := frTh
      bfSpec := J.bfSpec
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_q ((QKeepA.of_slotA HS1).trans (QKeepA.of_vsA HS2))
      activeReplyScs := J.activeReplyScs.of_q ((QKeepA.of_slotA HS1).trans (QKeepA.of_vsA HS2))
      domOK := J.domOK.keepS J.sr.toSchedSRN HS.domk hk hc (fun b hb hd => w.mem_eq hb (fun h => h.elim (fun h => J.capw_domA h hd) (fun hp => by obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit; exact vr.ks b (V b hp) o (by omega) eo)))
      ipiZero := J.ipiKeepOf w fun o ho h => h.elim (fun h => J.ipi_capwA ho h) (fun hp => J.ipi_omegaA ho (vr.om _ (V _ hp)))
      bufVs := bufVs'
      j5 := j5
      j7 := j7 }

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a whole cap-writing arm**: the invoked cap slot's two words and `P` (VSpace table / pool / ASID
words), entry to final, with no intermediate record. The spec side is the slot step `σ → σc` and the VSpace step
`σc → σ'`. The fields that read caps or tables are the arm's hypotheses at the final state. -/
theorem JStage3A.of_capVsA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Ac' Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σc σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {hw : HwRootA} {P : U64 → Prop}
    (w : WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b))
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b)
    (hbf : ∀ b, P b → ¬ BufW Bf b)
    (HS1 : SpecSlotA σ σc) (hm1 : σc.machineState = σ.machineState) (HS2 : VsSpecA σc σ')
    (hasid : σ'.archState.armAsidTable = σc.archState.armAsidTable)
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (hN : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (jx : JAtZAX (L := L) AR { Z with hw := hw } s' a' σ' m)
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s')
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv s')
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb Lv s') b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sinv : SInvXA σ' m n)
    (objAlloc : ObjAllocA (st := st) { Z with hw := hw } H OS s')
    (idleAnchor : IdleAnchorOffA (st := st) OS s')
    (bufCover : BufCover st Z.T Bf s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (deadExt : DeadExtA st { Z with hw := hw } OS Rp stack s' σ')
    (specFree : SpecFreeA st OS s' σ')
    (utBlk : UtBlk39A st OS s')
    (unmPt : UnmPtSpecA st { Z with hw := hw } m OS s' σ')
    (specZero : SpecZeroFreeA st OS s' σ')
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (frBase : FrBaseApartA st OS s')
    (devFr : DevFrDisjA st H OS s' σ')
    (finCov : FinCovA Z.th σ')
    (zombieNoVcpu : ZombieTcbNoVcpuA st OS s')
    (zombieTcb : ZombieTcbTA st H OS s')
    (bufOff : BufOffA st { Z with hw := hw } OS s' Bf)
    (zombieBnd : UtZombieA st OS s')
    (devUtOff : DevUtOffA st { Z with hw := hw } H OS ia ie s')
    (sidle : SIdleA σ' m n)
    (capTy : CapTyA st H OS s')
    (vcRun : VcRunA st Z.T Z.V s')
    (vcSym1 : VcSym1A st Z.T s') (vcSym2 : VcSym2A st Z.V s')
    (symL : SymL st H Z.Cs s')
    (zwf : DelInvA st Z.th s')
    (fhOK : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh : VfhA st Z.T s')
    (ptCapIn : PtCapInA { Z with hw := hw } (L.mem s'))
    (utWin : UtWinCapA st OS s') (devWin : DevWinCapA st OS s') (userFr : UserFrSpecA st H OS s' σ') (frTh : FrThA st Z.th OS s')
    (j5 : J5 { Z with hw := hw } H OS s' σ' m)
    (j7 : J7A st Rj { Z with hw := hw } H OS s' σ' m) :
    JStage3A st AR { Z with hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  exact JStage3A.of_capVsGA (J := J) (hw := hw) (P := P) (S1' := Z.S1) (Zl' := Z.Lv) (T2' := Z.T2) (Sh2' := Z.Sh2)
    (Tb' := Tb) (Lv' := Lv) (Ac' := Ac') (a' := a') (σc := σc) (σ' := σ') (s' := s')
    (w := w)
    (hP := hP)
    (hbf := hbf)
    (HS1 := HS1)
    (hm1 := hm1)
    (HS2 := HS2)
    (hasid := hasid)
    (hdp := hdp)
    (hN := hN)
    (jx := jx)
    (sys := sys)
    (vsOk' := vsOk') (bufVs' := bufVs')
    (sq := sq)
    (poolOff := poolOff)
    (sinv := sinv)
    (objAlloc := objAlloc)
    (idleAnchor := idleAnchor)
    (bufCover := bufCover)
    (bufNative := bufNative)
    (deadExt := deadExt)
    (specFree := specFree)
    (utBlk := utBlk)
    (unmPt := unmPt)
    (specZero := specZero)
    (origLive := origLive)
    (nullOrig := nullOrig)
    (frBase := frBase)
    (devFr := devFr)
    (finCov := finCov)
    (zombieNoVcpu := zombieNoVcpu)
    (zombieTcb := zombieTcb)
    (bufOff := bufOff)
    (zombieBnd := zombieBnd)
    (devUtOff := devUtOff)
    (sidle := sidle)
    (capTy := capTy)
    (vcRun := vcRun)
    (vcSym1 := vcSym1)
    (vcSym2 := vcSym2)
    (symL := symL) (zwf := zwf) (fhOK := fhOK) (vfh := vfh) (ptCapIn := ptCapIn) (utWin := utWin) (devWin := devWin) (userFr := userFr) (frTh := frTh)
    (j5 := j5)
    (j7 := j7)
    (ap' := by rw [show L.ksb s' = L.ksb s from hk]; exact { J.ap with })
    (s1' := J.s1) (ptH' := J.ptH) (setsInH' := { J.setsInH with })
    (vsVc' := by rw [show L.ksb s' = L.ksb s from hk]; exact J.vsVc)
    (tabS1' := fun qq hq =>
      ⟨fun i hi h => (J.tabS1 qq hq).mem i hi
        (footA_schedA (Z := Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
          (FootA.monoA (Z := { { Z with hw := hw } with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
        (J.tabS1 qq hq).obj⟩)
    (tabExt' :=
      ⟨fun qq hq i hi h => J.tabExt.mem qq hq i hi
        (footA_schedA (Z := extZA Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
          (FootA.monoA (Z := extZA { Z with hw := hw }) rfl rfl (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
        J.tabExt.obj⟩)

end main

end

end Fl4ProofsA64.P3
