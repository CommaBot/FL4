/-
P3 (AArch64, merge line, D8 step 5 (ii), 1b): **`JStage3A.of_capVsFrameA`** — the in-place cap-write wrapper over the
whole-arm transport `JStage3A.of_capVsA` (`P3/Stage3CapVsA`).

An arm that rewrites one cap slot in place (`MapAlikeA c c0`: a frame / page-table / Pml4 / Ept / high-VSpace cap whose
mapping data change) and then writes VSpace words (`VsSpecA`: leaf entries, a table zeroing, pool words) supplies only the
**post-state facts of the VSpace part** (`CapVsFinA`: the write set `P` with its `VsR` fact, `hbf`, the spec step, the
joint relation `JAtZAX` at the final state, `sys` / `vsOk` / `sq` / `poolOff`, the IPC-buffer facts, `unmPt`, `bufOff`,
`j7`). Everything that only *reads caps* (`objAlloc`, `idleAnchor`, `utBlk`, `deadExt`, `specFree`, `specZero`,
`frBase`, `devFr`, `zombie*`, `devUtOff`, `j5`, `nullOrig`, `origLive`, `finCov`, `sinv`) is derived here from
`MapAlikeA` at every `OS` slot, as `of_capFrame` does for the in-place class, plus small VSpace lifts of the spec facts
(`SInvXA.vsA`, `DeadExtA.vsA`, `SpecFreeA.vsA`, `FinCovA.vsA`, `specCapAtA_vsA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapVsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## VSpace lifts of the spec facts -/

section lifts
variable {σ σ' : Fl4SpecA64.State Unit}

theorem FinCovA.vsA {th : TypedHeapA} (HS : VsSpecA σ σ') (h : FinCovA th σ) : FinCovA th σ' :=
  h.keepA (fun q r cs h => HS.back h (fun _ e => by cases e)) (fun q x h => ⟨x, HS.back h (fun _ e => by cases e)⟩)

theorem SInvXA.vsA {m : Fl4SpecA64.McState} {n : Nat} (HS : VsSpecA σ σ') (S : SInvXA σ m n) : SInvXA σ' m n := by
  have kT : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x h =>
    HS.keep h (fun _ e => by cases e)
  have bT : ∀ p x, σ'.kheap p = some (.tcb x) → σ.kheap p = some (.tcb x) := fun p x h =>
    HS.back h (fun _ e => by cases e)
  have kS : ∀ p x k, σ.kheap p = some (.schedContext x k) → σ'.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.keep h (fun _ e => by cases e)
  have bS : ∀ p x k, σ'.kheap p = some (.schedContext x k) → σ.kheap p = some (.schedContext x k) :=
    fun p x k h => HS.back h (fun _ e => by cases e)
  have gl : SFixA σ σ' := by rw [HS.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rq : σ'.readyQueues = σ.readyQueues := by rw [HS.eq]
  have act : σ'.schedulerAction = σ.schedulerAction := by rw [HS.eq]
  have rl : σ'.releaseQueue = σ.releaseQueue := by rw [HS.eq]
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
        have h := S.irqN.node
        unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 at h ⊢
        simp only [irqN, table]; exact h
      slot := fun i hi o b c h e =>
        S.irqN.slot i hi o b c (by rw [irqN] at h; exact capNone _ _ _ _ h e) e
      ref := fun p o b c h e => by
        rw [irqN]; exact S.irqN.ref p o b c (capNone _ _ _ _ h e) e }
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

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem DeadExtA.vsA {Z : XSetsA} {OS Rp : Set U64} {stack : U64 → List U64} {s : S} (HS : VsSpecA σ σ')
    (h : DeadExtA st Z OS Rp stack s σ) : DeadExtA st Z OS Rp stack s σ' where
  vcpu := fun v hv hd x hx => by
    refine h.vcpu v hv hd x ?_
    rcases HS.kh (specPtr v) with e | ⟨_, a2, -, e2, -, nv⟩
    · rw [← e]; exact hx
    · rw [hx] at e2; cases e2; exact absurd rfl (nv x)
  reply := h.reply
  asid := fun i p hh hd => h.asid i p (HS.asid _ _ hh) hd
  tvcpu := h.tvcpu
  vcDeadRun := h.vcDeadRun
  replyTcb := fun r hr hd x hx => by
    obtain ⟨y, hy, k⟩ := (QKeepA.of_vsA HS).rt _ x hx
    exact k (h.replyTcb r hr hd y hy)

theorem SpecFreeA.vsA {OS : Set U64} {s : S} (HS : VsSpecA σ σ') (h : SpecFreeA st OS s σ) :
    SpecFreeA st OS s σ' where
  heap := fun p hf => HS.none (h.heap p hf)
  cdt := fun x y hx p hf => h.cdt x y (by have e : σ'.cdt = σ.cdt := by rw [HS.eq]
                                          rw [e] at hx; exact hx) p hf
  orig := fun x hx p hf => h.orig x (by have e : σ'.isOriginalCap = σ.isOriginalCap := by rw [HS.eq]
                                        rw [e] at hx; exact hx) p hf

end
end lifts

/-! ## The wrapper -/

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **What an in-place cap-and-VSpace arm supplies at the final state** (module docstring): the VSpace part after the
cap write `s2`. -/
structure CapVsFinA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (Bf : Set (U64 × Fl4SpecA64.Word)) (Rj : Set U64 → JSlotA S) (s s2 s' : S) (a' : A)
    (σ2 σ' : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (hw : HwRootA) (P : U64 → Prop) : Prop where
  w : WritesIn st s2 s' P
  hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
    (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b
  hbf : ∀ b, P b → ¬ BufW Bf b
  HS : VsSpecA σ2 σ'
  hasid : σ'.archState.armAsidTable = σ2.archState.armAsidTable
  hdp : ∀ p dev pg, σ2.kheap p = some (.archObj (.dataPage dev pg)) → σ'.kheap p = some (.archObj (.dataPage dev pg))
  jx : JAtZAX (L := L) AR { Z with hw := hw } s' a' σ' m
  sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s'
  vsOk : UtVsOkA st H OS Z.V Pp Tb Lv s'
  bufVs : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb Lv s') b
  sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R
  poolOff : PoolOff st H Z.Cs OS s'
  bufCover : BufCover st Z.T Bf s' σ'
  bufNative : BufNativeA Z.T (L.mem s')
  unmPt : UnmPtSpecA st { Z with hw := hw } m OS s' σ'
  bufOff : BufOffA st { Z with hw := hw } OS s' Bf
  j7 : J7A st Rj { Z with hw := hw } H OS s' σ' m
  symL : SymL st H Z.Cs s'

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across an in-place cap write followed by VSpace word writes** (module docstring). -/
theorem JStage3A.of_capVsFrameA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {Q : S → A → Fl4SpecA64.State Unit → HwRootA → Prop} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Rj : Set U64 → JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c : capability.Cap} {sc : Fl4SpecA64.Cap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c sc) (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hcn : c ≠ .Null)
    (hc0 : capA st s (cslotAddrA cte) ≠ .Null) (hM : MapAlikeA c (capA st s (cslotAddrA cte)))
    (hok : CapObjOkA Z c) (hirq : CapOkA σ.interruptIrqNode cte sc) (hsci : NoIdleCapV m n sc)
    (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c)
    (hpt : ∀ p0 a0' v0', c ≠ .PageTable p0 true a0' v0')
    (arm : ∀ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 → ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 →
      SpecSlotA σ σ2 → WritesIn st s s2 (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b) →
      JAtZAX (L := L) AR Z s2 a σ2 m → capA st s2 (cslotAddrA cte) = c →
      ∃ (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit) (hw : HwRootA) (P : U64 → Prop) (Ac' : Set U64),
        CapVsFinA st AR Z H OS U Ac' Pp Tb Lv ia ie Bf Rj s s2 s' a' σ2 σ' m hw P ∧ Q s' a' σ' hw)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hptw : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ (s2 : S) (σ2 : Fl4SpecA64.State Unit) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit) (hw : HwRootA)
      (P : U64 → Prop) (Ac' : Set U64),
      obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 ∧ ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 ∧
      SpecSlotA σ σ2 ∧ VsSpecA σ2 σ' ∧ CapVsSpecA σ σ' ∧
      WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b) ∧
      JStage3A st AR { Z with hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s' a' σ' m ∧
      Q s' a' σ' hw := by
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hH := J.sys.ent.heap
  obtain ⟨s2, σ2, hs2, hσ2, HS, w, jx, -⟩ :=
    J.j.of_setcapA hO hsub hoff hal cte hab hEnc hca hT hnul hcn hc0 hM.ua hok hptc hrt hptw
  have hx : cslotAddrA cte ∈ OS := hsub _ (hab.isSlot J.j.1.place)
  obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
  have hMs : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s u) := fun u hu => by
    by_cases e : u = cslotAddrA cte
    · subst e; rw [hcx]; exact hM
    · rw [hco u hu e]; exact .refl _
  obtain ⟨hcdt, horig, hms⟩ := setCap_keepsA hσ2
  obtain ⟨s', a', σ', hw, P, Ac', F, hQ⟩ := arm s2 σ2 hs2 hσ2 HS w jx hcx
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  obtain ⟨Qb, Rb, q⟩ := J.sys.ent.bxi.1
  have V : ∀ b, P b → VsR (L.ksb s) Pt b := F.hP Pt Ub vr link
  have wT : WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ P b) := w.trans F.w
  have offOS : ∀ b, P b → ¬ InOS OS b := fun b hb => vr.os b (V b hb)
  -- the OS slot words after the VSpace writes
  have osk2 : OSKeep st OS s2 s' := by
    intro y hy
    have al0 := hO.al0 hy
    have hfit := hO.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s2 (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact F.w.mem_eq (hO.al hy o1 o2) (fun h => offOS _ h ⟨y, hy, by omega, by omega⟩)
    have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
      key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩
  have capE2 : ∀ u ∈ OS, capA st s' u = capA st s2 u := fun u hu => by
    unfold capA; rw [(osk2 u hu).1, (osk2 u hu).2.1]
  have hMs' : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u) := fun u hu => by
    rw [capE2 u hu]; exact hMs u hu
  -- the link words
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨blk, -, -, -, -, fld, nod, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have twH : ∀ t ∈ H.tcbs, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    fld t ht 3664#u64 (by simp) (by simp) (by simp)
  obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
  have es2 : L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1 = s2 :=
    okinj ((set_cap_eq (st := st) (s := s) (x := cslotAddrA cte) hen).symm.trans hs2)
  have hl2 : ∀ u ∈ OS, L.mem s2 (wa u 16#u64) = L.mem s (wa u 16#u64) ∧ L.mem s2 (wa u 24#u64) = L.mem s (wa u 24#u64) :=
    fun u hu => by rw [← es2]; exact set_cap_links hO hx u hu
  have hl : ∀ u ∈ OS, L.mem s' (wa u 16#u64) = L.mem s (wa u 16#u64) ∧ L.mem s' (wa u 24#u64) = L.mem s (wa u 24#u64) :=
    fun u hu => ⟨((osk2 u hu).2.2.1).trans (hl2 u hu).1, ((osk2 u hu).2.2.2).trans (hl2 u hu).2⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have mem : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hTr.lk.members y).1 hy).1
  have irqC : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => ⟨(hMs' y (mem y hy)).back_eq (e := .IrqHandler i) trivial,
      (hMs' y (mem y hy)).fwd_eq (e := .IrqHandler i) trivial⟩
  have j5 : J5A st { Z with hw := hw } H OS s' σ' m :=
    ⟨⟨MdbInvA.mapA hTr.lk hTr.tree J.j5.1.1 hMs' hl, IrqRunA.keepIrq J.j5.1.2.1 irqC,
      HandlersActiveA.keepIrq J.j5.1.2.2 (fun y hy i h => (irqC y hy i).1 h) wT.1 (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        rw [eI]
        exact wT.mem_eq (hal _ (.irq i hi)) (fun hp => hp.elim (hoff _ (.irq i hi)) (fun hp =>
          vr.ks _ (V _ hp) (irqOffA i) (by rw [irqOffA_val hi]; omega) rfl)))⟩, J.j5.2.1,
      fun y hy hn => by
        have ne : y ≠ cslotAddrA cte := fun e => hn (e ▸ hab.isSlot J.j.1.place)
        rw [capE2 y hy, hco y hy ne]; exact J.j5.2.2 y hy hn⟩
  -- the TCB VCPU words
  have twH' : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht => by
    have ht' : H t = some .tcb := ht
    have hv := wa_val_tcbAG hH ht' (K := 3664#u64) (by simp)
    have h1 := hH.align t _ ht'
    simp only [HKind.bits] at h1
    have hal3 : Aligned (wa t 3664#u64) := by
      unfold Aligned; rw [hv]; simp; omega
    rw [F.w.mem_eq hal3 (fun hp => by
      have := (q.omega _ (vr.om _ (V _ hp))).2.1 t ht
      have hv2 : (wa t 3664#u64).val = t.val + 3664 := by rw [hv]; simp
      omega)]
    exact twH t ht
  have tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    twH' t (by rw [J.tcbs]; exact ht)
  have twR : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := fun t htZ => by
    have ht : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
    have ht' : H t = some .tcb := ht
    have hv := wa_val_tcbAG hH ht' (K := 3672#u64) (by simp)
    have h1 := hH.align t _ ht'
    simp only [HKind.bits] at h1
    have hal3 : Aligned (wa t 3672#u64) := by
      unfold Aligned; rw [hv]; simp; omega
    unfold runVcpuA
    rw [F.w.mem_eq hal3 (fun hp => by
      have := (q.omega _ (vr.om _ (V _ hp))).2.1 t ht
      have hv2 : (wa t 3672#u64).val = t.val + 3672 := by rw [hv]; simp
      omega)]
    exact fld t ht 3672#u64 (by simp) (by simp) (by simp)
  -- the spec side
  have W := setCap_wfA sc cte σ ((), σ2) hσ2
  have um2 : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
    have e : σ'.machineState.underlyingMemory = σ2.machineState.underlyingMemory := by rw [F.HS.eq]
    rw [e, hms]
  have horig' : σ'.isOriginalCap = σ.isOriginalCap := by
    have e : σ'.isOriginalCap = σ2.isOriginalCap := by rw [F.HS.eq]
    rw [e, horig]
  have hcdt' : σ'.cdt = σ.cdt := by
    have e : σ'.cdt = σ2.cdt := by rw [F.HS.eq]
    rw [e, hcdt]
  have hdp' : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)) :=
    fun p dev pg h => F.hdp p dev pg (HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
  have sinv : SInvXA σ' m n :=
    (J.sinv.of_fr (setCap_ndr sc cte σ ((), σ2) hσ2)
      (setCap_irq hirq σ rfl J.sinv.irqN ((), σ2) hσ2).2).vsA F.HS
  have nul : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false := by
    have n2 := nullOrig_setCapA hσ2 (CapRelA.ne_null hca hcn) HS W horig J.nullOrig
    intro sl h
    rw [horig']
    have h2 := n2 sl (by rw [← specCapAtA_vsA F.HS sl]; exact h)
    rw [← horig]; exact h2
  have hms' : σ2.machineState = σ.machineState := hms
  have zwf2 : DelInvA st Z.th s' := fun y hy p0 zt k h =>
    J.zwf y hy p0 zt k ((hMs' y (hsub y hy)).back_eq (e := .Zombie p0 zt k) trivial h)
  have kfh : ∀ t ∈ Z.T, slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∈ OS := fun t ht =>
    hsub _ (isSlot_fhA ((J.sr.thT t).2 ht))
  have fh2 : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := fun t ht => by
    rcases J.fhOK t ht with e | ⟨ep, b0, b1, b2, b3, b4, e, he⟩
    · exact Or.inl ((hMs' _ (kfh t ht)).fwd_eq (e := .Null) trivial e)
    · exact Or.inr ⟨ep, b0, b1, b2, b3, b4,
        (hMs' _ (kfh t ht)).fwd_eq (e := .Endpoint ep b0 b1 b2 b3 b4) trivial e, he⟩
  have vf2 : VfhA st Z.T s' := J.vfh.of_fwd (th := Z.th) (OS := OS) (fun t ht => (J.sr.thT t).2 ht) hsub
    fun y hy c hc e => by
      rcases hc with rfl | ⟨ep, b0, b1, b2, b3, b4, rfl⟩
      · exact (hMs' y hy).fwd_eq (e := .Null) trivial e
      · exact (hMs' y hy).fwd_eq (e := .Endpoint ep b0 b1 b2 b3 b4) trivial e
  have pt2 : PtCapInA { Z with hw := hw } (L.mem s') := fun y hy p0 a0' v0' h => by
    change capA st s' y = _ at h
    rw [capE2 y (hsub y hy)] at h
    by_cases e : y = cslotAddrA cte
    · rw [e, hcx] at h
      exact absurd h (hpt p0 a0' v0')
    · rw [hco y (hsub y hy) e] at h
      exact J.ptCapIn y hy p0 a0' v0' h
  have fin := JStage3A.of_capVsA (symL := F.symL) (zwf := zwf2) (fhOK := fh2) (vfh := vf2) (ptCapIn := pt2) (J := J) (hw := hw) (P := P) (w := wT) F.hP F.hbf HS hms' F.HS F.hasid hdp' hoff
    F.jx F.sys F.vsOk F.bufVs F.sq F.poolOff sinv
    (ObjAllocA.mapA hMs' (fun _ _ h => h) J.objAlloc) (IdleAnchorOffA.mapA hMs' J.idleAnchor)
    F.bufCover F.bufNative
    (DeadExtA.mapA (Z := Z) (Z' := { Z with hw := hw }) hMs' HS rfl rfl rfl tw
      (fun v hv => wT.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => hp.elim
        (hoff _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))) J.deadExt |>.vsA F.HS)
    ((SpecFreeA.mapA hMs' HS hcdt horig J.specFree).vsA F.HS) (UtBlk39A.mapA hMs' J.utBlk) F.unmPt
    (SpecZeroFreeA.mapA hMs' um2 J.specZero) (fun sl h => J.origLive sl (by rw [← horig']; exact h)) nul
    (FrBaseApartA.mapA hMs' (fun u hu => revA_of_wordA (hl u hu).2) J.frBase) (DevFrDisjA.mapA hMs' hdp' J.devFr)
    ((FinCovA.ofWfA J.finCov HS W).vsA F.HS)
    (ZombieTcbNoVcpuA.mapA hMs' J.zombieTcb twH' J.zombieNoVcpu) (ZombieTcbTA.mapA hMs' J.zombieTcb) F.bufOff
    (UtZombieA.mapA hMs' J.zombieBnd)
    (DevUtOffA.mapA (Z := Z) (Z' := { Z with hw := hw }) hMs' wT.1 (fun _ _ h => h) rfl J.devUtOff)
    ((J.sidle.slotA HS (fun sl a h => (specCapAtA_setCapA hσ2 HS W sl a h).imp_right fun (e : a = sc) => by rw [e]; exact hsci)
      (IdleSlotNewA.of_inplaceA J.sidle J.j.1.st hab hc0 hσ2 HS W)).vsA F.HS)
    (CapTyA.mapA hMs' J.capTy)
    (J.vcRun.keepA tw (fun v hv => wT.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => hp.elim
      (hoff _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩)))
      (fun v hv => wT.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (fun hp => hp.elim
      (hoff _ (.vcpu v _ hv (Or.inl rfl))) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩)))
      twR)
    (J.vcSym1.keepA J.vcRun tw fun v hv => wT.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (fun hp => hp.elim
      (hoff _ (.vcpu v _ hv (Or.inl rfl))) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 0#u64, by simp, by simp, (wa_zeroVcA v).symm⟩)))
    (J.vcSym2.keepA J.vcRun (fun v hv => wT.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => hp.elim
      (hoff _ (.vcpu v _ hv (Or.inr rfl))) (fun hp => vr.vc _ (V _ hp) ⟨v, hv, 24#u64, by simp, by simp, rfl⟩))) twR)
    (UtWinCapA.mapA hMs' J.utWin) (DevWinCapA.mapA hMs' J.devWin) (UserFrSpecA.mapA hMs' hdp' J.userFr) (FrThA.mapA hMs' (fun _ _ e => e) J.frTh)
    j5 F.j7
  exact ⟨s2, σ2, s', a', σ', hw, P, Ac', hs2, hσ2, HS, F.HS, CapVsSpecA.of_steps HS F.HS F.hasid hms', wT, fin, hQ⟩

end main

end

end Fl4ProofsA64.P3
