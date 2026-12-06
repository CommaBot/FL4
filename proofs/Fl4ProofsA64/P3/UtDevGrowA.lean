/-
P3 (AArch64, Stage 6 `dev`, D2): **`JStage3A` across the creation of device data pages**: the spec heap grows by
`dataPage` objects at addresses no record object names, the concrete state is the same.

* `DpGrowA σ σ' P d`: `σ'` is `σ` off the addresses `P`, where `σ` is free and `σ'` holds the data page `d`; the
  globals, the machine state, the CDT and the original-cap map are kept.
* **`JStage3A.of_dpGrowA`**: the record at `σ` gives the record at `σ'`. The fields reading the spec heap keep their
  objects (`DpGrowA.keep`) and see no new kind but a data page (`DpGrowA.back`); the free-part clause and the
  device-frame clause are hypotheses (the new pages are not free and device frames name them).

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.UtFullIpcA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.Stage3SortA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **A growth by data pages** (module docstring). -/
structure DpGrowA (σ σ' : State Unit) (P : ObjRef → Prop) (d : KernelObject) : Prop where
  off : ∀ q, ¬ P q → σ'.kheap q = σ.kheap q
  fresh : ∀ q, P q → σ.kheap q = none
  new : ∀ q, P q → σ'.kheap q = some d
  glob : SpecGlobA σ σ'
  ms : σ'.machineState = σ.machineState
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  dp : (∃ q, P q) → ∃ dv pg, d = .archObj (.dataPage dv pg)

section grow
variable {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (G : DpGrowA σ σ' P d)
include G

theorem DpGrowA.keep {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko) : σ'.kheap p = some ko := by
  by_cases hp : P p
  · rw [G.fresh p hp] at h; cases h
  · rw [G.off p hp]; exact h

theorem DpGrowA.back {p : ObjRef} {ko : KernelObject} (h : σ'.kheap p = some ko)
    (hk : ∀ dv pg, ko ≠ .archObj (.dataPage dv pg)) : σ.kheap p = some ko := by
  by_cases hp : P p
  · rw [G.new p hp] at h
    obtain ⟨dv, pg, hd⟩ := G.dp ⟨p, hp⟩
    exact absurd ((Option.some.inj h).symm.trans hd) (hk dv pg)
  · rw [← G.off p hp]; exact h

theorem DpGrowA.toNew : UtNewObjA σ σ' P d where
  fresh := G.fresh
  new := G.new
  keep := fun p ko h _ => G.keep h
  back := fun p ko h _ => by
    by_cases hp : P p
    · exact Or.inr ⟨hp, Option.some.inj ((h.symm.trans (G.new p hp)))⟩
    · exact Or.inl (by rw [← G.off p hp]; exact h)
  glob := G.glob
  um := by rw [G.ms]

theorem DpGrowA.sstepA : SStepA σ σ' ∧ NoBlockESc σ σ' := by
  have H := G.glob
  refine ⟨⟨⟨H.cur, H.csc, H.idle, H.time, H.cons, H.repr, H.dom, H.domT⟩, H.act, H.rq, H.rls,
    fun p x n hx => (G.keep hx).trans hx.symm,
    fun p x hx => ⟨x, G.keep hx, rfl, rfl, rfl⟩,
    fun p x n hx => (G.back hx (fun _ _ e => by cases e)).trans hx.symm,
    fun p y hy => ⟨y, G.back hy (fun _ _ e => by cases e)⟩,
    fun p y hy => ⟨y, G.back hy (fun _ _ e => by cases e), rfl⟩⟩, ?_⟩
  intro p x y hx hy
  have e := G.keep hx
  rw [hy] at e
  cases (Option.some.inj e)
  exact Or.inl ⟨rfl, fun hc => hc⟩

theorem DpGrowA.schedSame : SchedSameA σ σ' where
  kh := fun p ko hs => ⟨fun h => G.back h (by rcases hs with ⟨x, rfl⟩ | ⟨y, k, rfl⟩ <;> intro _ _ e <;> cases e),
    fun h => G.keep h⟩
  cur := G.glob.cur
  idle := G.glob.idle
  csc := G.glob.csc
  rq := G.glob.rq
  rls := G.glob.rls
  time := G.glob.time
  cons := G.glob.cons

theorem DpGrowA.qkeep : QKeepA σ σ' :=
  ⟨fun t y h => ⟨y, G.back h (fun _ _ e => by cases e), rfl⟩,
    fun p x' h => ⟨x', G.back h (fun _ _ e => by cases e), List.Sublist.refl _⟩,
    fun p x' h => ⟨x', G.back h (fun _ _ e => by cases e), List.Sublist.refl _⟩,
    fun p y k h => ⟨y, k, G.back h (fun _ _ e => by cases e), fun r => ⟨r, id⟩⟩,
    fun p y h => ⟨y, G.back h (fun _ _ e => by cases e), id⟩, G.glob.domk⟩

theorem DpGrowA.specCapA {sl : CslotPtr} {a : Cap} (h : specCapAtA σ' sl = some a) :
    specCapAtA σ sl = some a := by
  unfold specCapAtA at h ⊢
  cases hk : σ'.kheap sl.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    have hnd : ∀ dv pg, ko ≠ .archObj (.dataPage dv pg) := by
      rintro dv pg rfl
      simp at h
    rw [G.back hk hnd]
    exact h

theorem DpGrowA.specCapK {sl : CslotPtr} {a : Cap} (h : specCapAtA σ sl = some a) :
    specCapAtA σ' sl = some a := by
  unfold specCapAtA at h ⊢
  cases hk : σ.kheap sl.1 with
  | none => rw [hk] at h; cases h
  | some ko => rw [hk] at h; rw [G.keep hk]; exact h

end grow

section rec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across the creation of device data pages** (module docstring). -/
theorem JStage3A.of_dpGrowA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {P : ObjRef → Prop} {d : KernelObject}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    (G : DpGrowA σ σ' P d) (hrel : ∀ q, P q → ¬ RelPA Z m q)
    (hI : SpecIrqA σ')
    (specFree : SpecFreeA st OS s σ')
    (j5 : J5 Z H OS s σ' m) (j7 : J7A st Rj Z H OS s σ' m) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ' m := by
  obtain ⟨SS, NB⟩ := G.sstepA
  have SSm : SpecSameA Z m σ σ' :=
    { toSpecGlobA := G.glob
      kh := fun p hp => G.off p (fun hP => hrel p hP hp)
      ext := fun p ko h he => G.back h (by
        rintro dv pg rfl
        rcases he with ⟨x, e⟩ | ⟨es, e⟩ | ⟨l1, e⟩ <;> cases e)
      cdt := G.cdt
      orig := G.orig }
  have kt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x h => G.keep h
  have ks : ∀ p x k, σ.kheap p = some (.schedContext x k) → σ'.kheap p = some (.schedContext x k) :=
    fun p x k h => G.keep h
  have bs : ∀ p x k, σ'.kheap p = some (.schedContext x k) → σ.kheap p = some (.schedContext x k) :=
    fun p x k h => G.back h (fun _ _ e => by cases e)
  have bt : ∀ p x, σ'.kheap p = some (.tcb x) → σ.kheap p = some (.tcb x) :=
    fun p x h => G.back h (fun _ _ e => by cases e)
  have sinv : SInvXA σ' m n := J.sinv.of_spec G.schedSame G.glob.act hI
  exact
    { J with
      j := J.j.of_spec SSm
      tabInj := fun i j p h1 h2 => J.tabInj i j p (by rw [← G.glob.asid]; exact h1) (by rw [← G.glob.asid]; exact h2)
      sr := J.sr.stable (W := fun _ => False) (WritesIn.refl s (fun _ => False)) (fun _ h => h.elim) SS NB
      scCov := fun p x k h => J.scCov p x k (bs _ _ _ h)
      scSize := fun c hc x k h => J.scSize c hc x k (bs _ _ _ h)
      bufCover := fun t ht x b sb w hx hb hl => J.bufCover t ht x b sb w (bt _ _ hx) hb hl
      ep := J.ep.frame J.iplaced.e (fun _ _ _ => rfl) G.toNew.epView
      ntfn := J.ntfn.frame J.iplaced.n (fun _ _ _ => rfl) G.toNew.ntfnView
      reply := J.reply.frame (fun r hr => ⟨rfl, rfl⟩) (fun c _ x k h => ⟨x, k, ks _ _ _ h, rfl⟩)
        (fun r _ x' h => ⟨x', G.back h (fun _ _ e => by cases e), rfl⟩)
      idleNoFault := fun c hc => by
        obtain ⟨x, hx, e⟩ := J.idleNoFault c hc
        exact ⟨x, kt _ _ hx, e⟩
      mcp := fun t ht => by
        obtain ⟨x, hx, e, hf⟩ := J.mcp t ht
        exact ⟨x, kt _ _ hx, e, hf⟩
      yieldRel :=
        ⟨fun t ht => by
            obtain ⟨x, hx, e⟩ := J.yieldRel.tcb t ht
            exact ⟨x, kt _ _ hx, e⟩,
          fun t ht h => by
            obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc t ht h
            exact ⟨hC, y, k, ks _ _ _ hy, e⟩,
          fun c hcc y k h p hp => J.yieldRel.frm c hcc y k (bs _ _ _ h) p hp⟩
      sinv := sinv
      deadExt :=
        { vcpu := fun v hv hd x hx => J.deadExt.vcpu v hv hd x (G.back hx (fun _ _ e => by cases e))
          reply := J.deadExt.reply
          asid := fun i p hi hd => J.deadExt.asid i p (by rw [← G.glob.asid]; exact hi) hd
          tvcpu := J.deadExt.tvcpu
          vcDeadRun := J.deadExt.vcDeadRun
          replyTcb := fun r hr hd x hx => J.deadExt.replyTcb r hr hd x (G.back hx (fun _ _ e => by cases e)) }
      specFree := specFree
      unmPt :=
        { pt := fun u hu p asid va hc => by
            obtain ⟨hi, ⟨t, e, h1, h2⟩, ho⟩ := J.unmPt.pt u hu p asid va hc
            exact ⟨hi, ⟨t, G.keep e, h1, h2⟩, ho⟩
          vs := fun u hu p asid hc => by
            obtain ⟨hi, ⟨t, e, h1, h2⟩, ho⟩ := J.unmPt.vs u hu p asid hc
            exact ⟨hi, ⟨t, G.keep e, h1, h2⟩, ho⟩
          s2 := fun u hu p asid va hc => by
            obtain ⟨hi, ⟨es, e, h2⟩⟩ := J.unmPt.s2 u hu p asid va hc
            exact ⟨hi, ⟨es, G.keep e, h2⟩⟩
          hv := fun u hu p asid hc => by
            obtain ⟨hi, ⟨l1, e, h2⟩⟩ := J.unmPt.hv u hu p asid hc
            exact ⟨hi, ⟨l1, G.keep e, h2⟩⟩ }
      specZero := fun w hf => by rw [G.ms]; exact J.specZero w hf
      origLive := fun sl h => J.origLive sl (by rw [← G.orig]; exact h)
      nullOrig := fun sl h => by
        rw [G.orig]
        exact J.nullOrig sl (G.specCapA h)
      devFr := fun y hy p size rights mapped ept asid va hc k hk => by
        obtain ⟨h1, dev, pg, h2⟩ := J.devFr y hy p size rights mapped ept asid va hc k hk
        exact ⟨h1, dev, pg, G.keep h2⟩
      finCov :=
        { cnode := fun q r cs hk hw => J.finCov.cnode q r cs (G.back hk (fun _ _ e => by cases e)) hw
          tcb := fun q x hk => J.finCov.tcb q x (G.back hk (fun _ _ e => by cases e)) }
      sidle :=
        { f3 := fun c hc => by
            obtain ⟨x, hx, e⟩ := J.sidle.f3 c hc
            exact ⟨x, kt _ _ hx, e⟩
          f4 := fun y k h => J.sidle.f4 y k (bs _ _ _ h)
          f5 := fun p y k h e => J.sidle.f5 p y k (bs _ _ _ h) (by rw [G.glob.idle] at e; exact e)
          f6 := fun sl => ⟨fun c hc h => (J.sidle.f6 sl).1 c hc (G.specCapA h),
            fun b h => (J.sidle.f6 sl).2.1 b (G.specCapA h), fun a h => (J.sidle.f6 sl).2.2 a (G.specCapA h)⟩
          f7 := fun y k h => by rw [G.glob.time]; exact J.sidle.f7 y k (bs _ _ _ h)
          idleSlot := fun c hc => by
            have e := J.sidle.idleSlot c hc
            obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc
            unfold vtCapA at e ⊢
            rw [hx] at e
            rw [kt _ _ hx]
            exact e
          idleBound := fun c hc => by
            have e := J.sidle.idleBound c hc
            obtain ⟨x, hx, -⟩ := J.sidle.f3 c hc
            unfold vcpuOfA at e ⊢
            rw [hx] at e
            rw [kt _ _ hx]
            exact e }
      bufAl := fun t ht y h => J.bufAl t ht y (bt _ _ h)
      blkQ := J.blkQ.keepA (fun _ _ => rfl) (fun t _ x' h => Or.inr ⟨x', bt _ _ h, rfl⟩) (fun p y h => G.keep h)
        (fun p y h => G.keep h)
      schedValid := J.schedValid.congr G.glob.rq G.glob.rls G.glob.act G.glob.cur G.glob.idle G.glob.csc
        (fun p y k e => ks p y k e) (fun t x e => ⟨x, kt t x e, rfl⟩) (fun t x' e => ⟨x', bt t x' e, rfl, rfl⟩)
      vcSnap := J.vcSnap.keepA (fun _ _ _ _ _ => rfl) (fun v _ x hx => G.back hx (fun _ _ e => by cases e))
      userFr := fun y hy p size rights mapped ept asid va hc => by
        obtain ⟨b, pg, hb, hk, h1, h2⟩ := J.userFr y hy p size rights mapped ept asid va hc
        exact ⟨b, pg, hb, G.keep hk, h1, h2⟩
      curVcpuNone := G.glob.vcur.trans J.curVcpuNone
      ipcSorted := J.ipcSorted.of_q G.qkeep
      activeReplyScs := J.activeReplyScs.of_q G.qkeep
      domOK := J.domOK.keepS J.sr.toSchedSRN G.glob.domk rfl rfl (fun _ _ _ => rfl)
      j5 := j5
      j7 := j7 }

end rec

end

end Fl4ProofsA64.P3
