/-
P3 (aarch64, A64-P3 Untyped): **the record across the spec's `vcpu::init` step** (`utVcInitA`), field by field. FL4's
state is unchanged: the step rewrites new default VCPU objects to `fl4_vcpu_init default_vcpu`, which keeps their
(absent) thread and run caller.

* `UtVcStepA σ τ`: every spec object is as in `σ`, or was `default_vcpu` and is `fl4_vcpu_init default_vcpu`; the
  globals, the CDT, the original-cap map, the arch state and user memory are kept. `utVcStepA_of`.
* `utVc_*`: the fields of `JStage3A` that read the spec state.

The relation between FL4's words and the new spec VCPU registers is `VcpuStateSnapA` (`utRt_vcSnapA`, `P3/UtApRec6A`).
No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtFrA
import Fl4ProofsA64.P3.UtVcInitA
import Fl4ProofsA64.P3.FrameA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec's `vcpu::init` step (module docstring). -/
structure UtVcStepA (σ τ : State Unit) : Prop extends SpecGlobA σ τ where
  kh : ∀ p, τ.kheap p = σ.kheap p ∨
    (σ.kheap p = some (.archObj (.vcpu defaultVcpu)) ∧ τ.kheap p = some (.archObj (.vcpu (fl4VcpuInit defaultVcpu))))
  um : τ.machineState.underlyingMemory = σ.machineState.underlyingMemory
  cdt : τ.cdt = σ.cdt
  orig : τ.isOriginalCap = σ.isOriginalCap
  arch : τ.archState = σ.archState

theorem utVcStepA_of {Q : ObjRef → Prop} {σ : State Unit}
    (h : ∀ p, Q p → σ.kheap p = some (.archObj (.vcpu defaultVcpu))) : UtVcStepA σ (utVcInitA Q σ) := by
  refine ⟨SpecGlobA.ofKey rfl, fun p => ?_, rfl, rfl, rfl, rfl⟩
  by_cases q : Q p
  · exact Or.inr ⟨h p q, utVcInit_vcpuA q (h p q)⟩
  · exact Or.inl (utVcInit_offA q)

namespace UtVcStepA

variable {σ τ : State Unit}

theorem same (H : UtVcStepA σ τ) {p : ObjRef} (h : ∀ x, σ.kheap p ≠ some (.archObj (.vcpu x))) :
    τ.kheap p = σ.kheap p := by
  rcases H.kh p with e | ⟨e, -⟩
  · exact e
  · exact absurd e (h _)

theorem keep (H : UtVcStepA σ τ) {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko)
    (hk : ∀ x, ko ≠ .archObj (.vcpu x)) : τ.kheap p = some ko := by
  rw [H.same (fun x e => by rw [h] at e; exact hk x (Option.some.inj e))]; exact h

theorem back (H : UtVcStepA σ τ) {p : ObjRef} {ko : KernelObject} (h : τ.kheap p = some ko)
    (hk : ∀ x, ko ≠ .archObj (.vcpu x)) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨-, e⟩
  · rw [← e]; exact h
  · rw [h] at e; exact absurd (Option.some.inj e) (hk _)

theorem none (H : UtVcStepA σ τ) {p : ObjRef} (h : σ.kheap p = Option.none) : τ.kheap p = Option.none := by
  rw [H.same (fun x e => by rw [h] at e; cases e)]; exact h

/-- A VCPU object after was one before, with the same thread and run caller. -/
theorem vcpuBack (H : UtVcStepA σ τ) {p : ObjRef} {y : Vcpu} (h : τ.kheap p = some (.archObj (.vcpu y))) :
    ∃ x, σ.kheap p = some (.archObj (.vcpu x)) ∧ y.vcpuTcb = x.vcpuTcb ∧
      y.vcpuExt.runCaller = x.vcpuExt.runCaller := by
  rcases H.kh p with e | ⟨e1, e2⟩
  · exact ⟨y, e ▸ h, rfl, rfl⟩
  · rw [h] at e2
    have : y = fl4VcpuInit defaultVcpu := by
      injection e2 with e2; injection e2 with e2; injection e2
    subst this
    exact ⟨_, e1, rfl, rfl⟩

theorem vcpuKeep (H : UtVcStepA σ τ) {p : ObjRef} {x : Vcpu} (h : σ.kheap p = some (.archObj (.vcpu x))) :
    ∃ y, τ.kheap p = some (.archObj (.vcpu y)) ∧ y.vcpuTcb = x.vcpuTcb ∧
      y.vcpuExt.runCaller = x.vcpuExt.runCaller := by
  rcases H.kh p with e | ⟨e1, e2⟩
  · exact ⟨x, e.trans h, rfl, rfl⟩
  · have : x = defaultVcpu := by
      rw [h] at e1
      injection e1 with e1; injection e1 with e1; injection e1
    subst this
    exact ⟨_, e2, rfl, rfl⟩

theorem sched (H : UtVcStepA σ τ) : SchedSameA σ τ := by
  refine ⟨fun p ko hko => ?_, H.cur, H.idle, H.csc, H.rq, H.rls, H.time, H.cons⟩
  have hk : ∀ x, ko ≠ .archObj (.vcpu x) := fun x e => by
    rcases hko with ⟨y, e'⟩ | ⟨y, k, e'⟩ <;> rw [e'] at e <;> cases e
  exact ⟨fun h => H.back h hk, fun h => H.keep h hk⟩

theorem sstep (H : UtVcStepA σ τ) : SStepA σ τ := by
  refine ⟨⟨H.cur, H.csc, H.idle, H.time, H.cons, H.repr, H.dom, H.domT⟩, H.act, H.rq, H.rls, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x n h; rw [h]; exact H.keep h (fun _ e => by cases e)
  · intro p x h; exact ⟨x, H.keep h (fun _ e => by cases e), rfl, rfl, rfl⟩
  · intro p x n h; rw [h]; exact H.back h (fun _ e => by cases e)
  · intro p y h; exact ⟨y, H.back h (fun _ e => by cases e)⟩
  · intro p y h; exact ⟨y, H.back h (fun _ e => by cases e), rfl⟩

theorem noBlock (H : UtVcStepA σ τ) : NoBlockESc σ τ := by
  intro p x y hx hy
  have := (H.keep hx (fun _ e => by cases e)).symm.trans hy
  cases this
  exact Or.inl ⟨rfl, id⟩

theorem specCapAt (H : UtVcStepA σ τ) (sl : CslotPtr) : specCapAtA τ sl = specCapAtA σ sl := by
  unfold specCapAtA
  rcases H.kh sl.1 with e | ⟨e1, e2⟩
  · rw [e]
  · rw [e1, e2]

theorem qkeep (H : UtVcStepA σ τ) : QKeepA σ τ :=
  ⟨fun _ y h => ⟨y, H.back h (fun _ e => by cases e), rfl⟩,
    fun _ x h => ⟨x, H.back h (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun _ x h => ⟨x, H.back h (fun _ e => by cases e), List.Sublist.refl _⟩,
    fun _ y k h => ⟨y, k, H.back h (fun _ e => by cases e), fun r => ⟨r, id⟩⟩,
    fun _ y h => ⟨y, H.back h (fun _ e => by cases e), id⟩, H.domk⟩

end UtVcStepA

section fields
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ τ : State Unit} {m : McState}
  (H : UtVcStepA σ τ)
include H

theorem utVc_jatA (J : JAtZAX (L := L) AR Z s a σ m) : JAtZAX (L := L) AR Z s a τ m := by
  obtain ⟨J, V, X, Y⟩ := J
  have hT : TcbKeepA Z.T σ τ := fun t _ x e => ⟨x, H.keep e (fun _ h => by cases h), rfl⟩
  have hC : ∀ c ∈ Z.C, τ.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    obtain ⟨y, n, e, -⟩ := J.sch.sc c hc
    rw [e]; exact H.keep e (fun _ h => by cases h)
  have J' : JAtZA (L := L) AR Z s a τ m :=
    { J with
      st :=
        { cnode := fun p r hp => by
            obtain ⟨cs, h, rest⟩ := J.st.cnode p r hp
            exact ⟨cs, H.keep h (fun _ e => by cases e), rest⟩
          tcb := fun t ht => by
            obtain ⟨x, h, rest⟩ := J.st.tcb t ht
            exact ⟨x, H.keep h (fun _ e => by cases e), rest⟩ }
      cdt :=
        { J.cdt with
          cdt := by rw [H.cdt]; exact J.cdt.cdt
          cdt_slot := by rw [H.cdt]; exact J.cdt.cdt_slot
          orig := by rw [H.orig]; exact J.cdt.orig }
      sch := J.sch.of_spec hT hC H.toSpecGlobA
      irq := J.irq.of_spec H.toSpecGlobA
      rest := J.rest.of_spec hT hC H.toSpecGlobA
      vs := J.vs.of_spec (by rw [H.arch]) fun p hp => H.same fun x e => by
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have g := J.vs.pool q hq; rw [e] at g; simp at g
        · have g := J.vs.pt q hq; rw [e] at g; simp at g
        · have g := J.vs.high q hq; rw [e] at g; simp at g
      ext := J.ext.of_spec (by rw [H.arch]) fun q hq => H.same fun x e => by
        rcases hq with hq | hq | hq
        · have g := J.vs.pool q hq; rw [e] at g; simp at g
        · have g := J.ext.s2root q hq; rw [e] at g; simp at g
        · have g := J.ext.s2pt q hq; rw [e] at g; simp at g
      vsu := J.vsu.of_frame J.ext.xal (fun _ _ => rfl) ⟨by rw [H.arch], fun p hp => H.same fun x e => by
        obtain ⟨_, k, -⟩ := J.vs.pool p hp
        rw [e] at k; cases k⟩ (PtClosedA.refl _ _ _ _) }
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun p y e => ?_, fun t ht => ?_, V.cap⟩
    · obtain ⟨x, h, h1, h2⟩ := V.obj v hv
      obtain ⟨y, g, g1, g2⟩ := H.vcpuKeep h
      exact ⟨y, g, g1.trans h1, g2.trans h2⟩
    · obtain ⟨x, g, -, -⟩ := H.vcpuBack e
      exact V.back p x g
    · obtain ⟨x, h, rest⟩ := V.tcb t ht
      exact ⟨x, H.keep h (fun _ e => by cases e), rest⟩
  · refine ⟨fun r hr => ?_, fun p es e => X.back p es (H.back e (fun _ h => by cases h)), X.cap⟩
    obtain ⟨es, h⟩ := X.obj r hr
    exact ⟨es, H.keep h (fun _ e => by cases e)⟩
  · refine ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (H.back e (fun _ h => by cases h)), Y.cap⟩
    obtain ⟨l1, h⟩ := Y.obj r hr
    exact ⟨l1, H.keep h (fun _ e => by cases e)⟩

theorem utVc_schedSRA {κ : U64 → U64} (h : SchedSRA st Z m κ s σ) : SchedSRA st Z m κ s τ :=
  h.stable (WritesIn.refl (st := st) s (fun _ => False)) (fun _ f _ => f) H.sstep H.noBlock

theorem utVc_epA {E Rp : Set U64} {Bf : Set (U64 × Word)} (h : EpStateRel Z.T E Rp Bf (L.mem s) σ)
    (hP : EPlaced Z.T E Rp Bf) : EpStateRel Z.T E Rp Bf (L.mem s) τ :=
  h.frame hP (fun _ _ _ => rfl)
    ⟨fun p x hk => H.keep hk (fun _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ e => by cases e), rfl⟩,
      fun p x hk => ⟨x, H.keep hk (fun _ e => by cases e), rfl, rfl, rfl, rfl, rfl⟩, H.um⟩

theorem utVc_ntfnA {N : Set U64} (h : NtfnStateRel N Z.T (L.mem s) σ) (hP : NPlaced Z.T N) :
    NtfnStateRel N Z.T (L.mem s) τ :=
  h.frame hP (fun _ _ _ => rfl)
    ⟨fun p x hk => H.keep hk (fun _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ e => by cases e), rfl, rfl, rfl⟩⟩

theorem utVc_replyA {Rp C : Set U64} {scRef : U64 → ObjRef} {stack : U64 → List U64}
    (h : ReplyStackRelA (L.mem s) Rp C σ scRef stack) : ReplyStackRelA (L.mem s) Rp C τ scRef stack :=
  h.frame (fun _ _ => ⟨rfl, rfl⟩) (fun c _ x n hk => ⟨x, n, H.keep hk (fun _ e => by cases e), rfl⟩)
    (fun r _ x hk => ⟨x, H.back hk (fun _ e => by cases e), rfl⟩)

theorem utVc_scCovA {C : Set U64} (h : ScCovA C m σ) : ScCovA C m τ :=
  fun p x n hk => h p x n (H.back hk (fun _ e => by cases e))

theorem utVc_scSizeA {C : Set U64} {f : U64 → Nat}
    (h : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) → n + minSchedContextBits ≤ f c ∧
      (NotIdleScA m (scNameA m c) → n + minSchedContextBits = f c)) :
    ∀ c ∈ C, ∀ x n, τ.kheap (scNameA m c) = some (.schedContext x n) → n + minSchedContextBits ≤ f c ∧
      (NotIdleScA m (scNameA m c) → n + minSchedContextBits = f c) :=
  fun c hc x n hk => h c hc x n (H.back hk (fun _ e => by cases e))

theorem utVc_bufCoverA {T : Set U64} {Bf : Set (U64 × Word)} (h : BufCover st T Bf s σ) : BufCover st T Bf s τ :=
  fun t ht x b sb w hx hb hl => h t ht x b sb w (H.back hx (fun _ e => by cases e)) hb hl

theorem utVc_idleNoFaultA (h : IdleNoFaultA m σ) : IdleNoFaultA m τ := fun c hc => by
  obtain ⟨x, hx, hf⟩ := h c hc
  exact ⟨x, H.keep hx (fun _ e => by cases e), hf⟩

theorem utVc_mcpA {T : Set U64} (h : McpRelA T m (L.mem s) σ) : McpRelA T m (L.mem s) τ := fun t ht => by
  obtain ⟨x, hx, he, hf⟩ := h t ht
  exact ⟨x, H.keep hx (fun _ e => by cases e), he, hf⟩

theorem utVc_yieldA {T C : Set U64} (h : YieldRelA T C m (L.mem s) σ) : YieldRelA T C m (L.mem s) τ := by
  refine ⟨fun t ht => ?_, fun t ht hnz => ?_, fun c hc y n hy p hp => ?_⟩
  · obtain ⟨x, hx, he⟩ := h.tcb t ht
    exact ⟨x, H.keep hx (fun _ e => by cases e), he⟩
  · obtain ⟨hc, y, n, hy, hf⟩ := h.toSc t ht hnz
    exact ⟨hc, y, n, H.keep hy (fun _ e => by cases e), hf⟩
  · exact h.frm c hc y n (H.back hy (fun _ e => by cases e)) p hp

theorem utVc_irqA (h : SpecIrqA σ) : SpecIrqA τ := by
  have nc : ∀ p o b c, τ.kheap p = some o → capOf o b = some c → σ.kheap p = some o := fun p o b c g e =>
    H.back g (fun x ex => by rw [ex] at e; cases e)
  refine ⟨?_, fun irq hi o b c g e => ?_, fun p o b c g e => ?_⟩
  · have ct : ∀ k p, capTableAt k p τ ↔ capTableAt k p σ := fun k p => by
      refine ⟨fun ⟨cs, g, w⟩ => ⟨cs, H.back g (fun _ e => by cases e), w⟩,
        fun ⟨cs, g, w⟩ => ⟨cs, H.keep g (fun _ e => by cases e), w⟩⟩
    have n := h.node
    unfold IrqNodeFl4 validIrqNodeFl4 irqNodeDomFl4 at n ⊢
    simp only [H.irqN, ct]
    exact n
  · rw [H.irqN] at g
    exact h.slot irq hi o b c (nc _ _ _ _ g e) e
  · rw [H.irqN]; exact h.ref p o b c (nc _ _ _ _ g e) e

theorem utVc_sinvA {n : Nat} (h : SInvXA σ m n) : SInvXA τ m n := h.of_spec H.sched H.act (utVc_irqA H h.irqN)

theorem utVc_deadExtA {OS Rp : Set U64} {stack : U64 → List U64} (h : DeadExtA st Z OS Rp stack s σ) :
    DeadExtA st Z OS Rp stack s τ :=
  { h with
    vcpu := fun v hv d y e => by
      obtain ⟨x, g, g1, -⟩ := H.vcpuBack e
      rw [g1]; exact h.vcpu v hv d x g
    asid := by rw [H.arch]; exact h.asid
    replyTcb := fun r hr d x e => h.replyTcb r hr d x (H.back e (fun _ e => by cases e)) }

theorem utVc_specFreeA {OS : Set U64} (h : SpecFreeA st OS s σ) : SpecFreeA st OS s τ :=
  ⟨fun p hp => H.none (h.heap p hp), by rw [H.cdt]; exact h.cdt, by rw [H.orig]; exact h.orig⟩

theorem utVc_unmTabA {ty : PtType} {p : U64} (h : UnmTabA st Z m s σ ty p) : UnmTabA st Z m s τ ty p := by
  obtain ⟨t, h1, h2⟩ := h.spec
  exact ⟨h.inv, ⟨t, H.keep h1 (fun _ e => by cases e), h2⟩, h.off⟩

theorem utVc_unmPtA {OS : Set U64} (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s τ := by
  refine ⟨fun u hu p asid va c => utVc_unmTabA H (h.pt u hu p asid va c),
    fun u hu p asid c => utVc_unmTabA H (h.vs u hu p asid c), fun u hu p asid va c => ?_, fun u hu p asid c => ?_⟩
  · have g := h.s2 u hu p asid va c
    obtain ⟨es, h1, h2⟩ := g.spec
    exact ⟨g.inv, es, H.keep h1 (fun _ e => by cases e), h2⟩
  · have g := h.hv u hu p asid c
    obtain ⟨l1, h1, h2⟩ := g.spec
    exact ⟨g.inv, l1, H.keep h1 (fun _ e => by cases e), h2⟩

theorem utVc_specZeroA {OS : Set U64} (h : SpecZeroFreeA st OS s σ) : SpecZeroFreeA st OS s τ :=
  fun w hw => by rw [H.um]; exact h w hw

theorem utVc_origLiveA {th : TypedHeapA} (h : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA th sl) :
    ∀ sl, τ.isOriginalCap sl = true → AbsSlotA th sl := by rw [H.orig]; exact h

theorem utVc_nullOrigA (h : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false) :
    ∀ sl, specCapAtA τ sl = some .nullCap → τ.isOriginalCap sl = false := fun sl c => by
  rw [H.specCapAt] at c; rw [H.orig]; exact h sl c

theorem utVc_devFrA {Hp : Heap} {OS : Set U64} (h : DevFrDisjA st Hp OS s σ) : DevFrDisjA st Hp OS s τ :=
  DevFrDisjA.keepA (fun _ _ => rfl) (fun _ _ _ g => H.keep g (fun _ e => by cases e)) h

theorem utVc_userFrA {Hp : Heap} {OS : Set U64} (h : UserFrSpecA st Hp OS s σ) : UserFrSpecA st Hp OS s τ :=
  h.keepA (fun _ _ => rfl) (fun _ _ e => e) (fun _ _ _ g => H.keep g (fun _ e => by cases e))

theorem utVc_finCovA {th : TypedHeapA} (h : FinCovA th σ) : FinCovA th τ :=
  ⟨fun q r cs g w => h.cnode q r cs (H.back g (fun _ e => by cases e)) w,
    fun q x g => h.tcb q x (H.back g (fun _ e => by cases e))⟩

theorem utVc_bufAlA {T : Set U64} (h : UtBufAlA T σ) : UtBufAlA T τ :=
  fun t ht y g => h t ht y (H.back g (fun _ e => by cases e))

theorem utVc_sidleA {n : Nat} (h : SIdleA σ m n) : SIdleA τ m n where
  f3 := fun c hc => by
    obtain ⟨x, hx, g⟩ := h.f3 c hc
    exact ⟨x, H.keep hx (fun _ e => by cases e), g⟩
  f4 := fun y k hy => h.f4 y k (H.back hy (fun _ e => by cases e))
  f5 := fun p y k hy he => h.f5 p y k (H.back hy (fun _ e => by cases e)) (by rw [← H.idle]; exact he)
  f6 := h.f6.of_eq H.specCapAt
  f7 := fun y k hy => by rw [H.time]; exact h.f7 y k (H.back hy (fun _ e => by cases e))
  idleSlot := fun c hc => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    exact (idleVtSameA (by rw [hx]; exact H.keep hx (fun _ e => by cases e)) (h.idleSlot c hc) (h.idleBound c hc)).1
  idleBound := fun c hc => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc
    exact (idleVtSameA (by rw [hx]; exact H.keep hx (fun _ e => by cases e)) (h.idleSlot c hc) (h.idleBound c hc)).2

theorem utVc_blkQA {T E N : Set U64} (h : BlkQueuedA T E N (L.mem s) σ) : BlkQueuedA T E N (L.mem s) τ := by
  refine ⟨fun t ht x hx e hb => ?_, fun t ht x hx p hb => ?_⟩
  · obtain ⟨g, y, hy, mem⟩ := h.ep t ht x (H.back hx (fun _ e => by cases e)) e hb
    exact ⟨g, y, H.keep hy (fun _ e => by cases e), mem⟩
  · obtain ⟨g, y, q, hy, rest⟩ := h.ntfn t ht x (H.back hx (fun _ e => by cases e)) p hb
    exact ⟨g, y, q, H.keep hy (fun _ e => by cases e), rest⟩

theorem utVc_schedValidA (h : SchedValidA σ) : SchedValidA τ :=
  h.congr H.rq H.rls H.act H.cur H.idle H.csc (fun p y k g => H.keep g (fun _ e => by cases e))
    (fun t y g => ⟨y, H.keep g (fun _ e => by cases e), rfl⟩)
    (fun t y g => ⟨y, H.back g (fun _ e => by cases e), rfl, rfl⟩)

end fields

end

end Fl4ProofsA64.P3
