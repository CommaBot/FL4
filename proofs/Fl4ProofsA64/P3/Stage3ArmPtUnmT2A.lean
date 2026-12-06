/-
P3 (AArch64, vsx line C): **the T2 unmap shrink** — generic lemmas for dropping a Stage-2 table `p` from the ghost `T2`
after `ARMPageTableUnmap` of its (final) mapped page-table cap, and the arm `JStage3A.ptUnmapT2A` (module end).

* `S2EntryA`, `S2ReachA.backE`, `ExtVsRelA.shrinkT2E`: `ExtVsRelA` at `T2 \ {p}` from `ExtVsRelA` at `T2` when no
  reachable valid table descriptor names `p`.
* `JAtZAX.shrinkT2A`: `JAtZAX` at `{ Z with T2 := T2' }` (only `ext` reads `T2`).
* Monotonicity of the `T2`-reading records (`FootA`, `RelPA`, `TabOffA`, `ExtTabOffA`, `SchedPageA`, `UnmPtSpecA`,
  `BufOffA`, `SetsInHA`, `JointObjectA`, `ExtFootE`) under `T2' ⊆ T2`, and `TabOffA.ofExtT2` (the unmapped table is off the
  shrunk footprint).

Named premise (arm): [J] `hUniq` = `PtUniqT2A`, a **candidate record invariant** ("a mapped table is referenced by
exactly one reachable entry"; see `JStage3A.ptUnmapT2A`). New module.
-/
import Fl4ProofsA64.P3.Stage3ArmPtUnmXA
import Fl4ProofsA64.P3.VsUniqT2ShrinkA
import Fl4ProofsA64.P3.Stage3ArmPtMapA
import Fl4ProofsA64.P3.VsUnmapWalkS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section uniq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **[J] `PtUniqT2A`** — **candidate record invariant** ("a mapped table is referenced by exactly one reachable
entry"): at the restart state of an `ARMPageTableUnmap` of the Stage-2 table `ptr`, a valid table descriptor named
`ptr` that is reachable from an active Stage-2 root at `σ` is zeroed by the unmap run. Guarded by the reached run and
by reachability; it is the arm premise `hUniq` of `JStage3A.ptUnmapT2A`. -/
def PtUniqT2A (ar : machine.Arch A) (Z : XSetsA) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (asid va ptr : U64) :
    Prop :=
  ∀ (s2 : S) (a2 : A),
    vspace.unmap_page_table st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a asid va ptr = ok (s2, a2) →
    ∀ w, S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) σ w →
      dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 0 = true →
      dBitA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) 1 = true →
      dTabA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) w) = ptr → L.mem s2 w = 0#u64

end uniq

/-- Reachability at fewer tables, at a state whose valid descriptors are the old ones, is old reachability. -/
theorem S2ReachA.backE {Pp X T2 T2' : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (hT : T2' ⊆ T2) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hA : ∀ r, ActiveS2RootA Pp X σ' r → ActiveS2RootA Pp X σ r)
    (hM : ∀ q ∈ S2PgE X T2, ∀ j : U64, j.val < 512 → mem' (peAF q j) ≠ 0#u64 →
      mem (peAF q j) = mem' (peAF q j)) {t : U64} (h : S2ReachA Pp X T2' Sh2 mem' σ' t) :
    S2ReachA Pp X T2 Sh2 mem σ t := by
  have hMr : ∀ r ∈ X, ∀ i : U64, i.val < 1024 → (mem' (peAF r i) &&& 3#u64) = 3#u64 →
      mem (peAF r i) = mem' (peAF r i) := fun r hr i hi h3 => by
    obtain ⟨q, j, hq, hj, e⟩ := rootWordE (hxal r hr) hi
    rw [e] at h3 ⊢
    exact hM q (Or.inr ⟨r, hr, hq⟩) j hj (fun h0 => by rw [h0] at h3; exact absurd h3 (by decide))
  induction h with
  | root hr => exact .root (hA _ hr)
  | @stepRoot r i hr hi h3 hd =>
    have e := hMr r hr.1 i (by have := s2GeomNumE.2.2.1; omega) h3
    rw [← e]
    exact .stepRoot (hA r hr) hi (by rw [e]; exact h3) (by rw [e]; exact hT hd)
  | @stepPt t i _ ht h12 hi h3 hd ih =>
    have e := hM t (Or.inl (hT ht)) i hi (fun h0 => by rw [h0] at h3; exact absurd h3 (by decide))
    rw [← e]
    exact .stepPt ih (hT ht) h12 hi (by rw [e]; exact h3) (by rw [e]; exact hT hd)

/-- **`ExtVsRelA` at `T2 \ {p}`**: no reachable valid table descriptor names `p`. -/
theorem ExtVsRelA.shrinkT2E {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {p : U64}
    (hno : ∀ w, S2EntryA Pp X (T2 \ {p}) Sh2 mem σ w → dBitA (mem w) 0 = true → dBitA (mem w) 1 = true →
      dTabA (mem w) ≠ p) :
    ExtVsRelA Pp Tb X Y (T2 \ {p}) Sh2 mem σ := by
  have hS : ∀ q, q ∈ S2PgE X (T2 \ {p}) → q ∈ S2PgE X T2 := fun q hq => by
    rcases hq with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  refine ⟨fun r hr => ?_, fun t ht => ?_, fun t ht => E.tsh t ht.1, E.wl0, E.wlo, E.xal,
    fun t ht => E.tal t ht.1, fun q hq => E.pgd q (hS q hq), fun t ht r hr => E.t2x t ht.1 r hr, E.ypg, E.ypp⟩
  · obtain ⟨es, hk, hd⟩ := E.s2root r hr
    refine ⟨es, hk, fun hact i hi hi2 => ?_⟩
    obtain ⟨h1, h2⟩ := hd hact i hi hi2
    refine ⟨h1.mono (fun hb0 hb1 _ hg => ⟨⟨hg.1, fun e => ?_⟩, hg.2⟩), h2⟩
    exact hno (peAF r i) (Or.inl ⟨r, i, hact, hi2, rfl⟩) hb0 hb1 (Set.mem_singleton_iff.1 e)
  · obtain ⟨pt, hk, hty, hd⟩ := E.s2pt t ht.1
    refine ⟨pt, hk, hty, fun hreach i hi => ?_⟩
    have hr2 : S2ReachA Pp X T2 Sh2 mem σ t :=
      S2ReachA.backE (show T2 \ {p} ⊆ T2 from fun _ hx => hx.1) E.xal (fun _ h => h) (fun _ _ _ _ _ => rfl) hreach
    obtain ⟨h1, h2⟩ := hd hr2 i hi
    refine ⟨h1.mono (fun hb0 hb1 h12 hg => ⟨⟨hg.1, fun e => ?_⟩, hg.2⟩), h2⟩
    exact hno (peAF t i) (Or.inr ⟨t, i, hreach, ht, h12, hi, rfl⟩) hb0 hb1 (Set.mem_singleton_iff.1 e)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`JAtZAX` at a smaller `T2`** (only `ext` reads it). -/
theorem JAtZAX.shrinkT2A {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {T2' : Set U64} (J : JAtZAX (L := L) AR Z s a σ m) (hT : T2' ⊆ Z.T2)
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y T2' Z.Sh2 (L.mem s) σ) :
    JAtZAX (L := L) AR { Z with T2 := T2' } s a σ m :=
  ⟨({ J.1 with ext := ER, vsu := J.1.vsu.shrinkT2 J.1.ext hT, rest := ⟨J.1.rest.rq, J.1.rest.rqDom, J.1.rest.rel, J.1.rest.consumed, J.1.rest.repr,
      J.1.rest.curDom, J.1.rest.domTime, J.1.rest.prio, J.1.rest.scMem, J.1.rest.refillMax⟩ } :
      JAtZA (L := L) AR { Z with T2 := T2' } s a σ m),
    ⟨J.2.1.obj, J.2.1.back, J.2.1.tcb, J.2.1.cap⟩, ⟨J.2.2.1.obj, J.2.2.1.back, J.2.2.1.cap⟩,
    ⟨J.2.2.2.obj, J.2.2.2.back, J.2.2.2.cap⟩⟩

/-! ## Monotonicity under `T2' ⊆ T2` -/

theorem RelPA.monoA2 {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {p : Fl4SpecA64.ObjRef} (hth : Z'.th = Z.th)
    (hT : Z'.T ⊆ Z.T) (hC : Z'.C ⊆ Z.C) (hV : Z'.V ⊆ Z.V) (hX : Z'.X ⊆ Z.X) (hY : Z'.Y ⊆ Z.Y)
    (hP : Z'.Pp ⊆ Z.Pp) (hS : Z'.S1 ⊆ Z.S1) (h2 : Z'.T2 ⊆ Z.T2) (h : RelPA Z' m p) : RelPA Z m p := by
  rcases h with ⟨q, hq, e⟩ | ⟨t, ht, e⟩ | ⟨c, hc, e⟩ | ⟨v, hv, e⟩ | ⟨r, hr, e⟩ | ⟨r, hr, e⟩ | ⟨q, hq, e⟩ |
    ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · exact Or.inl ⟨q, by rw [← hth]; exact hq, e⟩
  · exact Or.inr (Or.inl ⟨t, hT ht, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hC hc, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hV hv, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hX hr, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hY hr, e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hP hq, e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hS hq, e⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, h2 hq, e⟩)))))))

variable {Z : XSetsA} {T2' : Set U64}

theorem FootA.shrinkT2A {s : S} {w : U64} (hT : T2' ⊆ Z.T2) (h : FootA (L := L) { Z with T2 := T2' } s w) :
    FootA (L := L) Z s w :=
  FootA.monoA (Z := { Z with T2 := T2' }) rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) hT h

theorem TabOffA.shrinkT2A {m : Fl4SpecA64.McState} {s : S} {q : U64} (hT : T2' ⊆ Z.T2)
    (h : TabOffA (L := L) Z m s q) : TabOffA (L := L) { Z with T2 := T2' } m s q :=
  ⟨fun i hi hf => h.mem i hi (FootA.monoA (Z := { { Z with T2 := T2' } with S1 := ∅ }) rfl rfl (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) hT hf),
    fun q' hq => h.obj q' (RelPA.monoA2 (Z := { Z with S1 := ∅ }) (Z' := { { Z with T2 := T2' } with S1 := ∅ })
      rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) hT hq)⟩

theorem ExtTabOffA.shrinkT2A {m : Fl4SpecA64.McState} {s : S} (hT : T2' ⊆ Z.T2)
    (h : ExtTabOffA (L := L) Z m s) : ExtTabOffA (L := L) { Z with T2 := T2' } m s :=
  ⟨fun q hq i hi hf => h.mem q (hq.imp (fun h' => by
      rcases h' with h' | h'
      · exact Or.inl (hT h')
      · exact Or.inr h') id) i hi hf,
    fun p hp => h.obj p (hp.imp id (fun h' => h'.imp id (fun h'' => hT h'')))⟩

theorem ExtFootE.shrinkT2A {X Y T2 T2' : Set U64} {b : U64} (hT : T2' ⊆ T2) (h : ExtFootE X Y T2' b) :
    ExtFootE X Y T2 b := by
  cases h with
  | s2lo r i hr hi => exact .s2lo r i hr hi
  | s2hi r i hr hi => exact .s2hi r i hr hi
  | s2pt t i ht hi => exact .s2pt t i (hT ht) hi
  | wl0 y hy => exact .wl0 y hy
  | wlo y i hy hi => exact .wlo y i hy hi

theorem FootNA.shrinkT2A {s : S} {w : U64} (hT : T2' ⊆ Z.T2) (h : FootNA (L := L) { Z with T2 := T2' } s w) :
    FootNA (L := L) Z s w := by
  cases h with
  | node c w hc hw => exact .node c w hc hw
  | cur w h => exact .cur w h
  | tcb t w ht hw => exact .tcb t w ht hw
  | sc c hc => exact .sc c hc
  | vcpu v w hv hw => exact .vcpu v w hv hw
  | irq i hi => exact .irq i hi
  | cur2 w h => exact .cur2 w h
  | glob w h => exact .glob w h
  | tcb2 t w ht hw => exact .tcb2 t w ht hw
  | sc2 c hc => exact .sc2 c hc
  | vs w h => exact .vs w h
  | ext w h => exact .ext w (ExtFootE.shrinkT2A hT h)

variable (st) in
theorem SchedPageA.shrinkT2A {OS : Set U64} {s : S} {q : U64} (hT : T2' ⊆ Z.T2)
    (h : SchedPageA st { Z with T2 := T2' } OS s q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (hT h)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem JointObjectA.shrinkT2A {H : Heap} {p : U64} {bytes : Nat} (hT : T2' ⊆ Z.T2)
    (h : JointObjectA { Z with T2 := T2' } H p bytes) : JointObjectA Z H p bytes := by
  rcases h with ⟨hb, h⟩ | h | h | h
  · rcases h with h | h | h | h | h
    · exact Or.inl ⟨hb, Or.inl h⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inl (hT h)))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem SetsInHA.shrinkT2A {H : Heap} (hT : T2' ⊆ Z.T2) (h : SetsInHA Z H) : SetsInHA { Z with T2 := T2' } H :=
  ⟨fun p hp => h.pages p (by
      rcases hp with ((hp | hp) | hp) | hp
      · exact Or.inl (Or.inl (Or.inl hp))
      · exact Or.inl (Or.inl (Or.inr hp))
      · exact Or.inl (Or.inr (hT hp))
      · exact Or.inr hp), h.roots⟩

theorem UnmPtSpecA.shrinkT2A {m : Fl4SpecA64.McState} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (hT : T2' ⊆ Z.T2) (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st { Z with T2 := T2' } m OS s σ :=
  ⟨fun u hu p asid va hc => let t := h.pt u hu p asid va hc; ⟨t.inv, t.spec, t.off.shrinkT2A hT⟩,
    fun u hu p asid hc => let t := h.vs u hu p asid hc; ⟨t.inv, t.spec, t.off.shrinkT2A hT⟩, h.s2, h.hv⟩

theorem BufOffA.shrinkT2A {OS : Set U64} {s : S} {Bf : Set (U64 × Fl4SpecA64.Word)} (hT : T2' ⊆ Z.T2)
    (h : BufOffA st Z OS s Bf) : BufOffA st { Z with T2 := T2' } OS s Bf :=
  ⟨h.os, h.vs, fun b hb p hp => h.page b hb p (SchedPageA.shrinkT2A st hT hp), h.vcw, h.pin⟩

end

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 1000000 in
/-- **`setcap_core2A` at a smaller `T2`**: the entry record and the site are at `Z`, the joint relation at
`{ Z with T2 := T2' }` (`T2' ⊆ Z.T2`; the footprint facts come down by `FootNA.shrinkT2A`). -/
theorem setcap_core2TA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {T2' : Set U64} (hT2 : T2' ⊆ Z.T2)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR { Z with T2 := T2' } s2 a σ2 m) (hk : OSKeep st OS s s2) (hks : L.ksb s2 = L.ksb s)
    (hcpu : L.cpu s2 = L.cpu s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c0 c : capability.Cap}
    {sc : Fl4SpecA64.Cap} (hcap : capA st s (cslotAddrA cte) = c0) (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hua : UA c c0) (hok : CapObjOkA { Z with T2 := T2' } c) (hcn : c ≠ .Null) (hc0 : c0 ≠ .Null)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hptc : PtSrcA Z.th Z.S1 T2' (L.mem s2) c)
    (hrt : RootSetA (capAtA (L.mem s2) (cslotAddrA cte)) c := by root_nr)
    (hptw : PtSetE Z.th (L.mem s2) (cslotAddrA cte) c := by pt_nr) :
    ∃ s3 σ3, obj.Slot.set_cap st (cslotAddrA cte) s2 c = ok s3 ∧
      (∃ c', CapEqA c0 c' ∧ (c', σ2) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ2).1) ∧
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ2).1 ∧ SpecSlotA σ2 σ3 ∧
      JAtZAX (L := L) AR { Z with T2 := T2' } s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  have hN := bxi_nodes E.sys.ent.bxi
  have e0 : capA st s2 (cslotAddrA cte) = c0 := (hk.capA hos).trans hcap
  obtain ⟨c', hg, -, hc'⟩ := StateRelA.getAbsA J2.1.st hab
  have e1 : capAtA (L.mem s2) (cslotAddrA cte) = c0 := e0
  rw [e1] at hc'
  obtain ⟨s3, σ3, hsc, hσ3, HS, -, J3, T3⟩ := J2.of_setcapA E.sys.ent.os RS.sub
    (fun b hb => footNOff_ksA hks hcpu (footN_offA E) b (hb.shrinkT2A hT2))
    (fun b hb => footNAl_ksA hks hcpu (FootNA.aligned E.j.1 hN E.scAl E.ap.vcAl) b (hb.shrinkT2A hT2))
    cte hab hEnc hca (hT.keepO hk) (fun y hy hn => by rw [hk.capA hy]; exact hnul y hy hn) hcn
    (by rw [e0]; exact hc0) (by rw [e0]; exact hua) hok hptc hrt hptw
  exact ⟨s3, σ3, hsc, ⟨c', hc', hg⟩, hσ3, HS, J3, T3⟩


theorem ArchInvA.notPool {o : Fl4SpecA64.ArchKernelObj} {f : Fl4SpecA64.AsidPool}
    (h : ArchInvA o (.asidPool f)) : False := by
  cases o with
  | asidPool g => simp [ArchInvA] at h
  | pageTable t => obtain ⟨t', e, -⟩ := ArchInvA.pt h; cases e
  | dataPage dv sz => simp [ArchInvA] at h
  | vcpu v => simp [ArchInvA] at h
  | ext x =>
    cases x with
    | stage2Root e => obtain ⟨e', e2, -⟩ := ArchInvA.s2 h; cases e2
    | highVSpace e => obtain ⟨e', e2, -⟩ := ArchInvA.hi h; cases e2

/-- The footprint of `{ Z with S1 := ∅ }` is that of `extZA Z`, an Ext word, or a window's level-1 page word. -/
theorem FootA.splitExtA {Z : XSetsA} {s : S} {w : U64} (h : FootA (L := L) { Z with S1 := ∅ } s w) :
    FootA (L := L) (extZA Z) s w ∨ ExtFootE Z.X Z.Y Z.T2 w ∨
      ∃ y ∈ Z.Y, ∃ i : U64, i.val < 512 ∧ w = peAF (wa y 4096#u64) i := by
  cases h with
  | slot y w hy hw => exact Or.inl (.slot y w hy hw)
  | nslot w h =>
    cases h with
    | node c w hc hw => exact Or.inl (.nslot w (.node c w hc hw))
    | cur w hw => exact Or.inl (.nslot w (.cur w hw))
    | tcb t w ht hw => exact Or.inl (.nslot w (.tcb t w ht hw))
    | sc c hc => exact Or.inl (.nslot _ (.sc c hc))
    | vcpu v w hv hw => exact Or.inl (.nslot w (.vcpu v w hv hw))
    | irq i hi => exact Or.inl (.nslot _ (.irq i hi))
    | cur2 w hw => exact Or.inl (.nslot w (.cur2 w hw))
    | glob w hw => exact Or.inl (.nslot w (.glob w hw))
    | tcb2 t w ht hw => exact Or.inl (.nslot w (.tcb2 t w ht hw))
    | sc2 c hc => exact Or.inl (.nslot _ (.sc2 c hc))
    | vs w hw =>
      cases hw with
      | asid hi h => exact Or.inl (.nslot _ (.vs _ (.asid hi h)))
      | pool p lo hp h => exact Or.inl (.nslot _ (.vs _ (.pool p lo hp h)))
      | pt p i hp h => exact absurd hp (Set.notMem_empty _)
      | high y i hy h => exact Or.inr (Or.inr ⟨y, hy, i, h, rfl⟩)
    | ext w hw => exact Or.inr (Or.inl hw)

/-- **The unmapped Stage-2 table is off the shrunk footprint**: its pages are distinct from every other Stage-2 /
window page of the relation (`t2x`, `pgd`, `tal`), and off the rest of the footprint (`ExtTabOffA`). -/
theorem TabOffA.ofExtT2 {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} {mem : U64 → U64}
    {σ : Fl4SpecA64.State Unit} {p : U64} (hEO : ExtTabOffA (L := L) Z m s)
    (E : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 mem σ) (hyal : ∀ y ∈ Z.Y, 8192 ∣ y.val) (hp : p ∈ Z.T2) :
    TabOffA (L := L) { Z with T2 := Z.T2 \ {p} } m s p := by
  have hpa : 4096 ∣ p.val := E.tal p hp
  have hy4 : ∀ y ∈ Z.Y, 4096 ∣ y.val := fun y hy => Nat.dvd_trans (by norm_num) (hyal y hy)
  have hpY : p ∉ Z.Y := (E.pgd p (Or.inl hp)).2
  refine ⟨fun i hi hf => ?_, fun q hq hqe => ?_⟩
  · rcases FootA.splitExtA (Z := { Z with T2 := Z.T2 \ {p} }) hf with h | h | ⟨y, hy, j, hj, e⟩
    · exact hEO.mem p (Or.inl (Or.inl hp)) i hi h
    · have key : ∀ b, ExtFootE Z.X Z.Y (Z.T2 \ {p}) b → b = peAF p i → False := by
        intro b hb
        cases hb with
        | s2lo r j hr hj =>
          exact fun e => pgNeE hpa (al4kE (E.xal r hr)) hi hj (E.t2x p hp r hr).1 e.symm
        | s2hi r j hr hj =>
          exact fun e => pgNeE hpa (al4kHiE (E.xal r hr)) hi hj (E.t2x p hp r hr).2 e.symm
        | s2pt t j ht hj =>
          exact fun e => pgNeE hpa (E.tal t ht.1) hi hj (fun e' => ht.2 e'.symm) e.symm
        | wl0 y hy =>
          exact fun e => pgNeE hpa (hy4 y hy) hi (by decide) (fun e' => hpY (by rw [e']; exact hy)) e.symm
        | wlo y j hy hj =>
          exact fun e => pgNeE hpa (hy4 y hy) hi (by omega) (fun e' => hpY (by rw [e']; exact hy)) e.symm
      exact key _ h rfl
    · exact pgNeE hpa (al4kHiE (hyal y hy)) hi hj
        (fun e' => (E.pgd p (Or.inl hp)).1 (by
          show p ∈ VsPtA Z.Pp Z.S1 Z.Y
          exact Or.inr (Or.inr ⟨y, hy, e'⟩))) e
  · subst hqe
    rcases hq with ⟨q', hq', e⟩ | ⟨t, ht, e⟩ | ⟨c, hc, e⟩ | ⟨v, hv, e⟩ | ⟨r, hr, e⟩ | ⟨y, hy, e⟩ |
      ⟨q', hq', e⟩ | ⟨q', hq', e⟩ | ⟨t, ht, e⟩
    · exact hEO.obj p (Or.inr (Or.inr hp)) (Or.inl ⟨q', hq', e⟩)
    · exact hEO.obj p (Or.inr (Or.inr hp)) (Or.inr (Or.inl ⟨t, ht, e⟩))
    · exact hEO.obj p (Or.inr (Or.inr hp)) (Or.inr (Or.inr (Or.inl ⟨c, hc, e⟩)))
    · exact hEO.obj p (Or.inr (Or.inr hp)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, e⟩))))
    · exact (E.t2x p hp r hr).1 (specPtr_inj e).symm
    · exact hpY ((specPtr_inj e) ▸ hy)
    · exact hEO.obj p (Or.inr (Or.inr hp))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q', hq', e⟩)))))))
    · exact absurd hq' (Set.notMem_empty _)
    · exact ht.2 (specPtr_inj e)

theorem SchedPageA.backPtT2A {Z : XSetsA} {T2' OS : Set U64} {s s' : S} {q x p : U64}
    (hnew : capA st s' x = .PageTable p false 0#u64 0#u64)
    (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u) (hp : p ∈ Z.T2) (hT : T2' ⊆ Z.T2)
    (h : SchedPageA st { Z with T2 := T2' } OS s' q) : SchedPageA st Z OS s q := by
  have h := SchedPageA.shrinkT2A st hT h
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · by_cases e : u = x
    · subst e
      rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩ <;>
        rw [hnew] at h <;> cases h
      exact Or.inr (Or.inr (Or.inl hp))
    · rw [hkeep u hu e] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))))))

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageTableUnmap` arm of a final mapped page-table cap of a Stage-2 table
(`ptr ∈ Z.T2`)**: FL4's decode succeeds, the spec performs `performExtVSpace`'s `tableUnmap` (512 invalid `storePte`s,
the cap write), and the record holds at the final state **with the ghost `T2` shrunk to `Z.T2 \ {ptr}`** (so J9's
`UnmTabA.off` of the new unmapped cap's table holds). The final-state facts owed at T3 (`SysL`, `BXI` at some `Ac'`,
`UserOK`, J7 at the shrunk ghost) are the arm hypothesis `fin`.

* `hno` (derived at the site, `JSyscallA.finPtOtherA`): no other slot names the table (the cap is final).
* **[J] `hUniq`** (case premise, guarded by the reached run: the unmap run `vspace.unmap_page_table` from the restart
  state returns `(s2, a2)`; the word is an entry of a table reachable from an active Stage-2 root at the entry
  state `σ`): a reachable valid table descriptor naming `ptr` is zeroed by the unmap (the unique-reference fact J7's
  `S2Ty` does not give; the reachability guard is needed for stale roots after `delete_asid`). -/
theorem JStage3A.ptUnmapT2A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (length buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (ptr asid va : U64)
    (hpT : ptr ∈ Z.T2)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (k : Fl4SpecA64.ExtRootKind) (hkR : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some k)
    (hkR1 : k ≠ .stage1)
    (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') →
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) { Z with T2 := Z.T2 \ {ptr} } H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with T2 := Z.T2 \ {ptr} } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hp4 : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (J.j.1.ext.tal ptr hpT)
  have hT' : Z.T2 \ {ptr} ⊆ Z.T2 := fun _ hx => hx.1
  have hxp : XqA Z ptr := Or.inl (Or.inl hpT)
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks hcpu
  have c1 : capA st s1 (cslotAddrA cte) = .PageTable ptr true asid va := (hOS1.capA hx).trans hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .PageTable ptr true asid va := c1
  rw [c1'] at hrel0
  obtain ⟨h16a, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s1) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.PageTable ptr false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.PageTable ptr false 0#u64 0#u64)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨show (0#u64 : U64).val < 2 ^ 16 by simp, rfl⟩
  have hok : CapObjOkA Z (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := J1.j5.2.2
  have hTr0 : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hpOS := VsPgOffOSA.of_apA E1.ap
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧ CapRelA (capAtA (L.mem s1) (cslotAddrA cte)) ac := by
      obtain ⟨o, idx⟩ := cte
      obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hab
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk, -, hr⟩ := J1.j.1.st.cnode p _ hc
        obtain ⟨ac, hac, hrel⟩ := hr idx rfl
        exact ⟨_, ac, hk, hac, hrel⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk, hr⟩ := J1.j.1.st.tcb p ht
        obtain ⟨ac, hac, hrel⟩ := hr i hi
        refine ⟨_, ac, hk, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    obtain ⟨o, ac, hko, hco, hrel⟩ := obj
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · cases hrel.2
    · cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  have hno1 : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s1 y ≠ .PageTable ptr mp a0 v0 :=
    fun y hy e mp a0 v0 h => hno y hy e mp a0 v0 ((hOS1.capA hy).symm.trans h)
  have main := J1.of_capVsFrameGA (hS := fun _ h => h)
    (hptw := PtSetE.unmapHolder (by rw [capAtA_eq]; exact c1) (fun y hy hne mp a v => hno1 y (RS.sub y hy) hne mp a v))
    (hT2 := fun y hy e p0 a0' v0' hc hp0 => ⟨hp0, fun h => by
      have e0 := Set.mem_singleton_iff.1 h
      subst e0
      exact hno1 y (RS.sub y hy) e true a0' v0' hc⟩)
    (hpt := fun _ _ _ h => by cases h) (S1' := Z.S1) (T2' := Z.T2 \ {ptr}) (Zl' := Z.Lv) (Sh2' := Z.Sh2)
    (Tb' := Tb) (Lv' := Lv)
    (Q := fun s' a' σ' hw => vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length
        (cslotAddrA cte) (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s', a') ∧
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k (.pageTableCap
        (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .PageTable ptr false 0#u64 0#u64) (by rw [c1]; exact .pt ..) hok hirq hsci (Pj := False) (fun h => h.elim)
    (fun s2 σ2 hs2 hσ2 HSs w jxP hst2 hcx => by
      have hkR' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some k := by
        rw [asidRootKind_stUpdA hk]; exact hkR
      obtain ⟨σu, fk, hfk, hperfE, hU, QU, IU⟩ := perform_tabUnmapXB (ar := ar) (a := a) E1.j.1.vs E1.j.1.ext
        (by rw [hks]; exact hK) (by rw [hks]; exact hT) E1.j.2.2.1.obj hIpa h16 va ptr k hkR' hkR1 cte
      obtain ⟨s2u, fa, hfl, hu, J2, hk2, hks2, hcpu2, hcase⟩ := unmap_post2JA hfk E1.j
        (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks hcpu)
        (hEO.of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      have hks2' : L.ksb s2u = L.ksb s := hks2.trans hks
      have hcpu2' : L.cpu s2u = L.cpu s := hcpu2.trans hcpu
      have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2u c o) :=
        fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
      obtain ⟨t', hty', hinv', hrun0, hz0, J5, hk3, hks3, hcpu3⟩ := zero_post2A J2
        (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks2' hcpu2')
        (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK) (by rw [hks2']; exact hT) hO hpOS (Or.inr hpT)
      have UQz : UnQ σu (ptSetA σu (specPtr ptr) t') := by
        have hm0 := OutQ.mapMx UnQ.refl trQ (fun sl => storePte_unQ .normalPtT sl)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu ((), ptSetA σu (specPtr ptr) t')
        rw [hrun0] at hm0
        exact hm0 (Set.mem_singleton _)
      have Q5 : QvA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := QU.trans UQz.1
      have I5 : InvXA (stUpdA σ σ.curThread x .restart) (ptSetA σu (specPtr ptr) t') := IU.trans UQz.2.toX
      obtain ⟨a', hfa', hAR⟩ := spec_ex_fd (hfl.arA K J5.1.ar)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hzGz : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          VsZ st (L.ksb s1) Pt' s1 (L.zr s2u ptr 4096#u64) := fun Pt' hal b hb => by
        have hb1 := hal b hb
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, j, hq, hj, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF q j = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hrelZ : ∀ q, XqA Z q → ∀ j : U64, j.val < 512 →
          L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = L.mem s1 (peAF q j) ∨ L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = 0#u64 := fun q hq j hj =>
        hzGz Pt vr.al _ (Or.inl ⟨q, link q hq.sched, core.num.U64.wrapping_mul j 8#u64,
          by rw [wm8_valA hj]; omega, by rw [wm8_valA hj]; omega, rfl⟩)
      have hs5Z : ∀ q, XqA Z q → ∀ j : U64, j.val < 512 →
          L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = 0#u64 ∨ L.mem (L.zr s2u ptr 4096#u64) (peAF q j) = L.mem s2u (peAF q j) := by
        intro q hq j hj
        have hv : VsR (L.ksb s1) Pt (peAF q j) := Psp _ ⟨q, j, hq, hj, rfl⟩
        have hb1 := vr.al _ hv
        exact zr_caseA (st := st) (s := s2u) hp4 hb1
      have hATz : (ptSetA σu (specPtr ptr) t').archState.armAsidTable = σ.archState.armAsidTable := by
        exact Q5.asidTable
      have hpoolZ : ∀ (p : U64) f, (ptSetA σu (specPtr ptr) t').kheap (specPtr p) = some (.archObj (.asidPool f)) →
          σ.kheap (specPtr p) = some (.archObj (.asidPool f)) := fun p f hk6 => by
        have h1 := hk6
        have h2 : (stUpdA σ σ.curThread x .restart).kheap (specPtr p) = some (.archObj (.asidPool f)) := by
          rcases I5 (specPtr p) with e | ⟨o, o', a0, b0, hn⟩
          · exact e.symm.trans h1
          · rw [h1] at b0
            have e2 : o' = .asidPool f := by
              have := Option.some.inj b0
              injection this with h4
              exact h4.symm
            subst e2
            exact (ArchInvA.notPool hn).elim
        exact stUpd_back h2 (fun y e => by cases e)
      have hActZ : ∀ r, ActiveS2RootA Z.Pp Z.X (ptSetA σu (specPtr ptr) t') r → ActiveS2RootA Z.Pp Z.X σ r :=
        fun r ⟨hr, asid', p, f, h0, hp, ht, hk6, hf'⟩ =>
          ⟨hr, asid', p, f, h0, hp, by rw [← hATz]; exact ht, hpoolZ p f hk6, hf'⟩
      have hMqZ : ∀ q ∈ S2PgE Z.X Z.T2, ∀ j : U64, j.val < 512 → L.mem (L.zr s2u ptr 4096#u64) (peAF q j) ≠ 0#u64 →
          L.mem s1 (peAF q j) = L.mem (L.zr s2u ptr 4096#u64) (peAF q j) := fun q hq j hj hne => by
        rcases hrelZ q (Or.inl hq) j hj with e | e
        · exact e.symm
        · exact absurd e hne
      have hzd0 : dBitA (0#u64) 0 = false := by unfold dBitA; rfl
      have hunm : vspace.unmap_page_table st ar s1 a asid va ptr = ok (s2u, a') := by
        rw [hu, hfa', bind_ok]
      have hno5Z : ∀ w, S2EntryA Z.Pp Z.X (Z.T2 \ {ptr}) Z.Sh2 (L.mem (L.zr s2u ptr 4096#u64)) (ptSetA σu (specPtr ptr) t') w →
          dBitA (L.mem (L.zr s2u ptr 4096#u64) w) 0 = true → dBitA (L.mem (L.zr s2u ptr 4096#u64) w) 1 = true → dTabA (L.mem (L.zr s2u ptr 4096#u64) w) ≠ ptr := by
        intro w hw hb0 hb1' hn
        have M5ne : L.mem (L.zr s2u ptr 4096#u64) w ≠ 0#u64 := fun h0 => by rw [h0, hzd0] at hb0; cases hb0
        have key : ∃ q j : U64, q ∈ S2PgE Z.X Z.T2 ∧ j.val < 512 ∧ w = peAF q j ∧
            S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s1) σ w := by
          rcases hw with ⟨r, i, hact, hi, hwe⟩ | ⟨t, i, hreach, ht', h12, hi, hwe⟩
          · obtain ⟨q, j, hq, hj, e⟩ := rootWordE (J.j.1.ext.xal r hact.1)
              (show i.val < 1024 by have := s2GeomNumE.2.2.1; omega)
            exact ⟨q, j, Or.inr ⟨r, hact.1, hq⟩, hj, hwe.trans e, Or.inl ⟨r, i, hActZ r hact, hi, hwe⟩⟩
          · refine ⟨t, i, Or.inl ht'.1, hi, hwe, Or.inr ⟨t, i, ?_, ht'.1, h12, hi, hwe⟩⟩
            exact S2ReachA.backE hT' J.j.1.ext.xal hActZ (fun q hq j hj hne => hMqZ q hq j hj hne) hreach
        obtain ⟨q, j, hXq, hj, hwq, hent⟩ := key
        have M5q : L.mem (L.zr s2u ptr 4096#u64) (peAF q j) ≠ 0#u64 := by rw [← hwq]; exact M5ne
        have e1 : L.mem s1 w = L.mem (L.zr s2u ptr 4096#u64) w := by rw [hwq]; exact hMqZ q hXq j hj M5q
        have hentS : S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s1) (stUpdA σ σ.curThread x .restart) w :=
          S2EntryA.of_frame (Y := Z.Y) (σ' := σ) (σ := stUpdA σ σ.curThread x .restart) J1.j.1.ext.xal (fun _ _ => rfl) rfl
            (fun p hp => by
              obtain ⟨g, hkg, -⟩ := J.j.1.vs.pool p hp
              have hn' : specPtr p ≠ σ.curThread := fun e => by rw [e, hk] at hkg; cases hkg
              simp [stUpdA, setObjA, Function.update_of_ne hn']) hent
        have hsl : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot J1.j.1.place
        have h3w : (L.mem s1 w &&& 3#u64) = 3#u64 := by rw [e1]; exact (and3_bits_sh _).2 ⟨hb0, hb1'⟩
        have hdw : dTabA (L.mem s1 w) = ptr := by rw [e1]; exact hn
        obtain ⟨rr, hrr, hWk⟩ := J1.j.1.vsu.t2 _ hsl ptr asid va c1' hpT w hentS h3w hdw
        have hu0 : L.mem s2u w = 0#u64 := unmap_page_table_zeroA J1.j.1.vs J1.j.1.ext E1.j.2.2.1.obj hIpa h16
          J1.j.1.vsu.inj2 hrr hpT hentS h3w hdw hWk hunm
        rcases hs5Z q (Or.inl hXq) j hj with e5 | e5
        · exact M5ne (by rw [hwq]; exact e5)
        · exact M5ne (by rw [hwq, e5, ← hwq]; exact hu0)
      have ER' := ExtVsRelA.shrinkT2E J5.1.ext hno5Z
      have J5' := J5.shrinkT2A hT' ER'
      have hok' : CapObjOkA { Z with T2 := Z.T2 \ {ptr} } (.PageTable ptr false 0#u64 0#u64) :=
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), trivial⟩
      obtain ⟨s5, σ6, hsc, -, hσ6, HSu, J6, T6⟩ := setcap_core2TA hT' E0 RS J5' 
        ((hOS1.trans' hk2).trans' hk3) (hks3.trans hks2') (hcpu3.trans hcpu2') cte hab hcap hEnc hca
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok' (fun h => by cases h) (fun h => by cases h) hTr0 hnul0
        (PtSrcA.unmPtA (fun h => h.2 rfl))
        (hptw := PtSetE.unmapHolder (by rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA hx, hcap]) (fun y hy hne mp a v => by
          rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA (RS.sub y hy)]; exact hno y (RS.sub y hy) hne mp a v))
      have hperf : (([] : List Fl4SpecA64.Data), σ6) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k
          (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte)
          (stUpdA σ σ.curThread x .restart)).1 := by
        rw [hperfE, nd_bind_oneD hrun0]
        exact ⟨((), σ6), hσ6, rfl⟩
      have J6' := J6.of_arA hAR
      have hdec' : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
          (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s5, a') := by
        rw [pt_unmap_eqA ar s a length (cslotAddrA cte) ptr asid va buf ex hf, heq, bind_ok]
        refine (then_setcapA (then_zeroA hu ptr) hsc).trans ?_
        rw [hfa', bind_ok]
      obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x s5 σ6 a' hk hdec' hperf
      have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
      have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
      obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
      have hpl : ptr.val < 2 ^ 64 := ptr.bv.isLt
      have hfit : ptr.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by
        show ptr.val + 4096 ≤ 2 ^ 64; simp only [Nat.reducePow] at hpl ⊢; omega
      have wU : WritesIn st s1 s2u (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) := by
        rcases hcase with rfl | ⟨q, j, hq, hj, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨q, j, hq, hj, hb⟩
      have wZ : WritesIn st s2u (L.zr s2u ptr 4096#u64) (fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) :=
        WritesIn.monoA (writesIn_zrV (st := st) (s := s2u) (show ptr.val % 8 = 0 by omega) (by simp) hfit) fun b hb h => by
          obtain ⟨i, hi, e⟩ := peAF_ofRangeA hp4 hb h.1 h.2
          exact ⟨ptr, i, hxp, hi, e⟩
      have wV := wU.trans1 wZ
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wV
      have hk3' : L.ksb s5 = L.ksb s1 := wS.1.trans (hks3.trans hks2)
      have hcpu5 : L.cpu s5 = L.cpu s1 := wS.2.1.trans (hcpu3.trans hcpu2)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → VsR (L.ksb s1) Pt b :=
        fun b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link hq.sched hj
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s5 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨q, j, hq, hj, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF q j = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsK : ∀ b, AsW (L.ksb s1) b → L.mem s5 b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j := fun ⟨q, j, hq, hj, e⟩ =>
          hq.offAs hT hj (by rw [← e, ← hks]; exact hb)
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
        exact (wS.mem_eq (vo.al b (Or.inr hb)) hns).trans (wV.mem_eq (vo.al b (Or.inr hb)) hnP)
      have vsT := VsTyR.zeroStepA hk3' hAsK (hzG _ vo.al vo.os) J1.sys.ent.vs
      have osk3 : OSKeep st OS s2 s5 :=
        osKeep_ofA hO fun w' hw' hin => w2.mem_eq hw' (fun hp => vr.os w' (Psp w' hp) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s5 u = capA st s2 u := fun u hu => osk3.capA hu
      have hnew : capA st s5 (cslotAddrA cte) = .PageTable ptr false 0#u64 0#u64 := by rw [capE3 _ hx, hcx]
      have hkeep : ∀ u ∈ OS, u ≠ cslotAddrA cte → capA st s5 u = capA st s1 u := fun u hu e => by
        rw [capE3 u hu, hco u hu e]
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact .pt ..
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have HS2 : VsSpecA σ2 σ6 := (VsSpecA.of_invX Q5 I5).setCapCommA hσ2 hσ6
      have offT : ∀ b, (∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) → ∀ t ∈ Z.T,
          b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
        have := (q.omega b (vr.om b (Psp b hb))).2.1 t hth
        omega
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s5 (wa t K) = L.mem s2 (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine w2.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have := offT _ h t ht
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2 s5 t := fun t ht => by
        refine ⟨tw t ht _ (by simp) (by simp), ?_, ?_⟩
        · rw [sbWordA_eq]; exact tw t ht _ (by simp) (by simp)
        · rw [sbWordA8_eq]; exact tw t ht _ (by simp) (by simp)
      have hj7' := hj7
      obtain ⟨Pt', Ub', vr', -, ac', -⟩ := hj7'
      have hBw : ∀ b, ((∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j) ∨ SlotWordA (cslotAddrA cte) b) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hp | hsl
        · exact Or.inl (Or.inl (vr.om b (Psp b hp)))
        · have hal : Aligned b := by rcases hsl with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal (Or.inr ⟨slotWord_inOS hO hx hsl, Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
      have hsp : ∀ q', SchedPageA st { Z with T2 := Z.T2 \ {ptr} } OS s5 q' → SchedPageA st Z OS s1 q' :=
        fun q' h => SchedPageA.backPtT2A (Z := Z) hnew hkeep hpT hT' h
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := s5) J1 hk3' hcpu5
      -- the new cap's table
      have hz5 : ∀ i : U64, i.val < 512 → L.mem s5 (peAF ptr i) = 0#u64 := fun i hi => by
        have hv : VsR (L.ksb s1) Pt (peAF ptr i) := vsW_pageA link hxp.sched hi
        rw [wS.mem_eq (vr.al _ hv) (fun h => vr.os _ hv (slotWord_inOS hO hx h))]
        exact hz0 i hi
      have htab : UnmTabA st { Z with T2 := Z.T2 \ {ptr} } m s5 σ6 .normalPtT ptr := by
        refine ⟨fun i hi => by rw [hz5 i hi]; unfold dBitA; rfl, ⟨t', ?_, hty', hinv'⟩,
          (TabOffA.ofExtT2 hEO E1.j.1.ext J.j.1.vs.yal hpT).of_ksA (hk3'.trans hks) (hcpu5.trans hcpu)⟩
        have h1 : (ptSetA σu (specPtr ptr) t').kheap (specPtr ptr) = some (.archObj (.pageTable t')) := by
          rw [ptSetA_kheap, if_pos rfl]
        exact HSu.keep h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
      refine ⟨s5, a', σ6, Z.hw, fun b => ∃ q j : U64, XqA Z q ∧ j.val < 512 ∧ b = peAF q j, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨q, j, hq, hj, e⟩ => by rw [e]; exact vsW_pageA link'' hq.sched hj,
          fun b ⟨q, j, hq, hj, e⟩ hbuf => J1.bufOff.page b hbuf q hq.sched
            (core.num.U64.wrapping_mul j 8#u64) (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J6', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3']; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3' vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3' vsT.2,
          W7.inv_of_capw J1.sq (wV.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7,
          fun h p0 bytes hp0 => h p0 bytes (JointObjectA.shrinkT2A (Z := Z) hT' hp0),
          fun h => ⟨h.vcpu, h.reply, h.asid, h.tvcpu, h.vcDeadRun, h.replyTcb⟩,
          fun h => ⟨fun u hu q0 b0 fi hc p0 bytes hp0 =>
            h.obj u hu q0 b0 fi hc p0 bytes (JointObjectA.shrinkT2A (Z := Z) hT' hp0), h.ks, h.idle, h.sep⟩,
          fun h => h,
          ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, G.1.vs, fun b hb => G.1.ext b (ExtFootE.shrinkT2A hT' hb)⟩,
          J1.s1, J1.ptH, SetsInHA.shrinkT2A (Z := Z) hT' G.2.2.1, G.2.2.2.1,
          fun q hq => TabOffA.shrinkT2A (Z := Z) hT' (G.2.2.2.2.1 q hq),
          ExtTabOffA.shrinkT2A (Z := Z) hT' G.2.2.2.2.2, hsy⟩, hdec', hperf, rfl⟩
      · rw [setCap_archA hσ6, setCap_archA hσ2]; exact Q5.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : (ptSetA σu (specPtr ptr) t').kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases I5 p with e | ⟨o, o', a0, b0, hn⟩
          · exact e.trans h1
          · rw [h1] at a0
            have h3 : o = .dataPage dv pg := by
              have := Option.some.inj a0
              injection this with h4
              exact h4.symm
            subst h3
            exact absurd hn (by simp [ArchInvA])
        exact HSu.keep h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st hst2 (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, hnew] at h; cases h
          · rw [hkeep _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact UnmPtSpecA.ofPtUnmMA (Z := { Z with T2 := Z.T2 \ {ptr} }) (Pt := Pt) hnew hkeep
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          (fun q hq => link q (SchedPageA.shrinkT2A st hT' hq)) hk3' hcpu5 I5
          (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
          htab (J1.unmPt.shrinkT2A hT')
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3']; exact J1.bufOff.vs b hb,
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩



end arm

end

end Fl4ProofsA64.P3
