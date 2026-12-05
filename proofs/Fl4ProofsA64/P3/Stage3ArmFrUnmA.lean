/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageUnmap` arm of an unmapped frame cap**. The arm is
the caller's Restart followed by the in-place cap write that clears the map data (no VSpace word is written), so the
closure is `of_restartCurA` then `of_capFrame`. Both the old and the new cap are unmapped frames, which R2 does not
read: **J7 is derived** (`J7A.ofUnmFrA`, `S1aR2.ofImage`), as are the IPC-buffer fields, J9 (`unmPt`) and the buffer
placement. The only arm hypothesis is `SysL` at the final state (discharged once at T3).

No named premise. New module; changed statement: `JStage3A.of_capFrame`'s `arm` argument now also receives the
spec slot step and the FL4 write set.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3CapFrameA
import Fl4ProofsA64.P3.Stage3CapSlotA
import Fl4ProofsA64.P3.Stage3CapBufA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.UnmapL4vJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **An unmapped frame cap rewritten as an unmapped frame cap** at slot `x`, the other `OS` slots, the link words,
the kernel base and the `VsR` words of `Pt` kept. -/
structure UnmFrWrA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) (x p : U64)
    (sz : capability.FrameSize) (r : U64) (d e : Bool) (a v : U64) : Prop where
  hx : x ∈ OS
  old : capA st s x = .Frame p sz r d false e a v
  new : capA st s' x = .Frame p sz r d false false 0#u64 0#u64
  keep : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y
  nx : ∀ y ∈ OS, NxA st s' y = NxA st s y
  ksb : L.ksb s' = L.ksb s

namespace UnmFrWrA
variable {OS : Set U64} {s s' : S} {x p : U64} {sz : capability.FrameSize} {r : U64} {d e : Bool} {a v : U64}

theorem alike (W : UnmFrWrA st OS s s' x p sz r d e a v) : ∀ y ∈ OS, MapAlikeA (capA st s' y) (capA st s y) :=
  fun y hy => by
    by_cases h : y = x
    · subst h; rw [W.new, W.old]; exact .frame ..
    · rw [W.keep y hy h]; exact .refl _

/-- A cap that is no unmapped frame is at the same slot before and after. -/
theorem back (W : UnmFrWrA st OS s s' x p sz r d e a v) {y : U64} (hy : y ∈ OS) {c : capability.Cap}
    (h : capA st s' y = c) (hc : ∀ p sz r d e a v, c ≠ .Frame p sz r d false e a v) : capA st s y = c := by
  by_cases e' : y = x
  · subst e'; exact absurd (h.symm.trans W.new) (hc _ _ _ _ _ _ _)
  · rw [← W.keep y hy e']; exact h

theorem forth (W : UnmFrWrA st OS s s' x p sz r d e a v) {y : U64} (hy : y ∈ OS) {c : capability.Cap}
    (h : capA st s y = c) (hc : ∀ p sz r d e a v, c ≠ .Frame p sz r d false e a v) : capA st s' y = c := by
  by_cases e' : y = x
  · subst e'; exact absurd (h.symm.trans W.old) (hc _ _ _ _ _ _ _)
  · rw [W.keep y hy e']; exact h

theorem image (W : UnmFrWrA st OS s s' x p sz r d e a v) (R : S1aRefs st OS s) : S1aSlotImage st OS s s' := by
  have nr : ∀ p sz r d e a v, ¬ S1aR2Reads (.Frame p sz r d false e a v) := fun _ _ _ _ _ _ _ h => by
    exact Bool.false_ne_true h
  refine ⟨fun y hy h => ?_, fun y hy h => ?_, fun y hy z hz k ky kz n => ?_⟩
  · exact ⟨y, hy, W.back hy rfl fun _ _ _ _ _ _ _ q => nr _ _ _ _ _ _ _ (q ▸ h)⟩
  · exact ⟨y, hy, W.forth hy rfl fun _ _ _ _ _ _ _ q => nr _ _ _ _ _ _ _ (q ▸ h)⟩
  · have key : ∀ w ∈ OS, s1aTableKey (capA st s' w) = some k → capA st s w = capA st s' w := fun w hw q =>
      W.back hw rfl fun _ _ _ _ _ _ _ f => by rw [f] at q; cases q
    have ey := key y hy ky
    have ez := key z hz kz
    exact R.unique y hy z hz k (ey ▸ ky) (ez ▸ kz) (ey ▸ n)

/-- **A frame fact that ignores the mapping data** is kept at some slot. -/
theorem frameAt (W : UnmFrWrA st OS s s' x p sz r d e a v) {y : U64} (hy : y ∈ OS) {q : U64}
    {sz' : capability.FrameSize} {r' : U64} {x1 x2 : Bool} {x3 x4 : U64}
    (h : capA st s y = .Frame q sz' r' false x1 x2 x3 x4) :
    ∃ y1 x2' x3' x4', ∃ x1' : Bool, y1 ∈ OS ∧ capA st s' y1 = .Frame q sz' r' false x1' x2' x3' x4' := by
  by_cases e' : y = x
  · subst e'
    rw [W.old] at h
    injection h with h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨y, false, 0#u64, 0#u64, false, hy, W.new⟩
  · exact ⟨y, x2, x3, x4, x1, hy, by rw [W.keep y hy e']; exact h⟩

theorem frameBack (W : UnmFrWrA st OS s s' x p sz r d e a v) {y : U64} (hy : y ∈ OS) {q : U64}
    {sz' : capability.FrameSize} {r' : U64} {x1 x2 : Bool} {x3 x4 : U64}
    (h : capA st s' y = .Frame q sz' r' false x1 x2 x3 x4) :
    ∃ y1 x2' x3' x4', ∃ x1' : Bool, y1 ∈ OS ∧ capA st s y1 = .Frame q sz' r' false x1' x2' x3' x4' := by
  by_cases e' : y = x
  · subst e'
    rw [W.new] at h
    injection h with h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨y, e, a, v, false, hy, W.old⟩
  · exact ⟨y, x2, x3, x4, x1, hy, by rw [← W.keep y hy e']; exact h⟩

theorem inU (W : UnmFrWrA st OS s s' x p sz r d e a v) (q b i : U64) (dv : Bool) (z : U64) :
    InU st OS s' (.Untyped q b i dv) z ↔ InU st OS s (.Untyped q b i dv) z := by
  unfold InU
  refine and_congr_right fun hz => ?_
  by_cases e' : z = x
  · subst e'; rw [W.new, W.old]; exact Iff.of_eq rfl
  · rw [W.keep z hz e']

theorem capCol (W : UnmFrWrA st OS s s' x p sz r d e a v) {H : Heap} {Ub : Set U64} (C : S1aCapCol st H OS Ub s) :
    S1aCapCol st H OS Ub s' := by
  have fw : FrameWords st OS s' = FrameWords st OS s := by
    ext b
    constructor
    · rintro ⟨ha, y, hy, q, sz', r', x1, x2, x3, x4, bits, hc, hr⟩
      obtain ⟨y1, x2', x3', x4', x1', hy1, h1⟩ := W.frameBack hy hc
      exact ⟨ha, y1, hy1, q, sz', r', x1', x2', x3', x4', bits, h1, hr⟩
    · rintro ⟨ha, y, hy, q, sz', r', x1, x2, x3, x4, bits, hc, hr⟩
      obtain ⟨y1, x2', x3', x4', x1', hy1, h1⟩ := W.frameAt hy hc
      exact ⟨ha, y1, hy1, q, sz', r', x1', x2', x3', x4', bits, h1, hr⟩
  have ut : ∀ u ∈ OS, ∀ q b i, capA st s' u = .Untyped q b i false → capA st s u = .Untyped q b i false :=
    fun u hu q b i h => W.back hu h fun _ _ _ _ _ _ _ f => by cases f
  refine ⟨fun b hb => ?_, ?_, fun y hy q sz' r' x1 x2 x3 x4 h => ?_⟩
  · obtain ⟨y, hy, q, sz', r', x1, x2, x3, x4, bits, hc, hr⟩ := C.uf b hb
    obtain ⟨y1, x2', x3', x4', x1', hy1, h1⟩ := W.frameAt hy hc
    exact ⟨y1, hy1, q, sz', r', x1', x2', x3', x4', bits, h1, hr⟩
  · show UserOffUt st OS (FrameWords st OS s') s'
    rw [fw]
    refine ⟨fun u hu q b i hc => C.uo.1 u hu q b i (ut u hu q b i hc), fun u hu q b i hc hn => ?_⟩
    refine C.uo.2 u hu q b i (ut u hu q b i hc) fun hI => hn ?_
    rw [W.nx u hu]
    exact (W.inU q b i false _).2 hI
  · obtain ⟨y1, x2', x3', x4', x1', hy1, h1⟩ := W.frameBack hy h
    exact C.fo y1 hy1 q sz' r' x1' x2' x3' x4' h1

theorem schedPage (W : UnmFrWrA st OS s s' x p sz r d e a v) {Z : XSetsA} {q : U64}
    (h : SchedPageA st Z OS s' q) : SchedPageA st Z OS s q := by
  unfold SchedPageA at h ⊢
  rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, ?_⟩))))))
    rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩
    · exact Or.inl ⟨m, a', v', W.back hu h fun _ _ _ _ _ _ _ f => by cases f⟩
    · exact Or.inr (Or.inl ⟨m, a', W.back hu h fun _ _ _ _ _ _ _ f => by cases f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a', v', W.back hu h fun _ _ _ _ _ _ _ f => by cases f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q', a', v', W.back hu h (fun _ _ _ _ _ _ _ f => by cases f), e'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a', W.back hu h (fun _ _ _ _ _ _ _ f => by cases f), e'⟩)))

end UnmFrWrA

/-- **J7 across an unmapped-frame cap rewrite** (module docstring). -/
theorem J7A.ofUnmFrA {ar : machine.Arch A} {nA : U64} {Z : XSetsA} {H : Heap} {OS : Set U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {x p : U64} {sz : capability.FrameSize} {r : U64}
    {d e : Bool} {a v : U64} (W : UnmFrWrA st OS s s' x p sz r d e a v)
    (vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s s')
    (h : J7A st (J7R2A st ar nA) Z H OS s σ m) : J7A st (J7R2A st ar nA) Z H OS s' σ' m := by
  obtain ⟨Pt, Ub, vr, pn, col, cc, vc, da, -, link, vcw, fu, ual, vcu, Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, kt,
    KLv, ktK, hik⟩ := h
  have mem := vk Pt Ub vr
  have tw : ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) := fun j => by
    rw [W.ksb]; exact mem _ (Or.inr (asW_at _ j))
  have R2 := S1aR2.ofImage r2 W.ksb mem (W.image r2.capRefs.refs)
  have ci : ∀ {P : capability.Cap → Prop}, P (.Frame p sz r d false false 0#u64 0#u64) → CapInv st P OS s →
      CapInv st P OS s' := fun {P} hP h y hy => by
    by_cases e' : y = x
    · subst e'; rw [W.new]; exact hP
    · rw [W.keep y hy e']; exact h y hy
  refine ⟨Pt, Ub, by rw [W.ksb]; exact vr, ?_, col.ofTab ⟨W.ksb, tw⟩, W.capCol cc,
    ci (fun _ h => by cases h) vc, ci ?_ da, R2.highHeaders,
    fun q hq => link q (W.schedPage hq), by rw [W.ksb]; exact vcw, ci ?_ fu, ual, vcu, Pp, Tb, Hr, Te, Kt, Lv, Re, bits,
    R2,
    S1aKtUt.ofRanges kt (fun y hy q b i dv hc => ⟨y, hy, q, b, i, dv,
      W.back hy hc (fun _ _ _ _ _ _ _ f => by cases f), le_refl _, le_refl _⟩), KLv, ktK,
    S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep r2 mem, fun y hy R m a c => by
      have c' : capA st s' y = capA st s y := by
        by_cases e' : y = x
        · subst e'; rw [W.new] at c; cases c
        · exact W.keep y hy e'
      exact ⟨y, hy, m, a, c'.symm.trans c⟩⟩⟩
  · intro j
    have h0 := pn j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [tw j]
    refine (WP.spec_ok _).2 fun hne => ?_
    obtain ⟨y, hy, b, hc⟩ := (WP.spec_ok _).1 h0 hne
    exact ⟨y, hy, b, W.forth hy hc fun _ _ _ _ _ _ _ f => by cases f⟩
  · have old := da x W.hx
    rw [W.old] at old
    intro q sz' r' m' e' a' v' h
    injection h with h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact old _ _ _ _ _ _ _ rfl
  · have old := fu x W.hx
    rw [W.old] at old
    intro q sz' r' x1 x2 x3 x4 h
    injection h with h1 h2 h3 h4
    subst h1 h2 h4
    exact old _ _ _ _ _ _ _ rfl

/-- **J9 across an unmapped-frame cap rewrite.** -/
theorem UnmPtSpecA.ofUnmFrA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {x p : U64} {sz : capability.FrameSize} {r : U64} {d e : Bool} {a v : U64}
    (W : UnmFrWrA st OS s s' x p sz r d e a v) (HS : SpecSlotA σ σ') (hcpu : L.cpu s' = L.cpu s)
    {Pt : Set U64} (mem : VsKeep st (L.ksb s) Pt s s') (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have word : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 → L.mem s' (peAF q i) = L.mem s (peAF q i) := fun q hq i hi =>
    mem _ (Or.inl ⟨q, hq, core.num.U64.wrapping_mul i 8#u64, by rw [wm8_valA hi]; omega,
      by rw [wm8_valA hi]; omega, rfl⟩)
  have kk : ∀ q ao, σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao) := fun q ao h =>
    HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    exact ⟨fun i hi => by rw [word q hq i hi]; exact h.inv i hi, ⟨t, kk _ _ k1, k2, k3⟩,
      h.off.of_ksA W.ksb hcpu⟩
  have bk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d e a v, c ≠ .Frame p sz r d false e a v) →
      capA st s u = c := fun u hu c h n => W.back hu h n
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have o := bk u hu _ hc (fun _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) (h.pt u hu q asid va o)
  · have o := bk u hu _ hc (fun _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs u hu q asid o)
  · have o := bk u hu _ hc (fun _ _ _ _ _ _ _ f => by cases f)
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun i hi => ?_, es, kk _ _ k1, k2⟩
    by_cases hlo : i.val < 512
    · rw [word q l0 i hlo]; exact h0.inv i hi
    · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
      have := h0.inv i hi
      rw [ej] at this ⊢
      rw [word _ l1 j hj]; exact this
  · have o := bk u hu _ hc (fun _ _ _ _ _ _ _ f => by cases f)
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    exact ⟨fun i hi => by rw [word _ l1 i hi]; exact h0.inv i hi, l, kk _ _ k1, k2⟩

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across the `ARMPageUnmap` arm of an unmapped frame cap** (module docstring): FL4's decode succeeds,
the spec takes the Restart and the cap write, and the record holds at the final state. -/
theorem JStage3A.frameUnmapUA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (length buf : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev false isEpt asid va)
    (symL : ∀ s2, obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s2 → SysL st H Z.Cs OS ia ie s2) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev false isEpt asid va) call buf ex = ok (core.result.Result.Ok (), s2, a) ∧
      ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt)
        (frameSizeOfA sz) dev none)) cte (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have Je := J.toJEntA
  obtain ⟨x, hk, heq, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have c1 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) =
      .Frame fp sz rt dev false isEpt asid va := (hOS1.capA hx).trans hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte) =
      .Frame fp sz rt dev false isEpt asid va := c1
  rw [c1'] at hrel0
  obtain ⟨⟨hr1, hr3, -, hov⟩, -⟩ := hrel0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) :=
    CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by
    cases isEpt <;> (simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩)
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
    J1.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧
        CapRelA (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) ac := by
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
    · cases isEpt <;> cases hrel.2
    · cases isEpt <;> cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  obtain ⟨s2, σ2, hs2, hσ2, HSsk, -, J2⟩ := J1.of_capFrame (hpt := fun _ _ _ h => by cases h) RS.sub
    (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .Frame fp sz rt dev false false 0#u64 0#u64) (by rw [c1]; exact .frame ..) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (fun s2 σ2 hs2 hσ2 HS w jx hc2 => by
      obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
      obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
      have es2 : L.wr (L.wr (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) w0)
          (wa (cslotAddrA cte) 8#u64) w1 = s2 :=
        okinj ((set_cap_eq (st := st) (s := L.wr s (stA (L.curW s)) sched.TS_RESTART) (x := cslotAddrA cte)
          hen).symm.trans hs2)
      have W : UnmFrWrA st OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 (cslotAddrA cte) fp sz rt dev isEpt
          asid va :=
        ⟨hx, c1, hcx, hco, fun y hy => by unfold NxA; rw [← es2, (set_cap_links hO hx y hy).2], w.1⟩
      have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub
          (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) Pt →
          VsKeep st (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) Pt
            (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 := fun Pt Ub vr =>
        VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      have wA : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2
          (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (ibWordA t) :=
        fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have R1 := J1.j.1.st
      have R2 := jx.1.st
      refine
        { sysl := sysl s2 hs2
          symL := symL s2 hs2
          unmPt := UnmPtSpecA.ofUnmFrA W HS w.2.1 (vk Pt Ub vr) link J1.unmPt
          bufOff := ?_
          bufCover := BufCover.mapA J1.bufCover J1.bufNative R1 R2 (fun t ht => (J1.j.1.thT t).2 ht) HS ib
            (fun t ht => W.alike _ (sbS t ht))
          bufNative := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, hcx] at h; cases h; rfl
            · rw [hco _ (sbS t ht) e1] at h
              have hn := J1.bufNative t ht
              rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
              exact hn)
          j7 := J7A.ofUnmFrA W vk J1.j7 }
      exact ⟨J1.bufOff.os, fun b hb => by rw [W.ksb]; exact J1.bufOff.vs b hb,
        fun b hb q hq => J1.bufOff.page b hb q (W.schedPage hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => ⟨ht, hO, by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, c1] at e; cases e; exact ⟨_, _, _, _, _, by rw [e1]; exact hcx⟩
            · exact ⟨r, x1, x2, x3, x4, by rw [hco _ hO e1]; exact e⟩⟩⟩)
  refine ⟨x, s2, σ2, hk, ?_, hσ2, J2, Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσ2).2.2⟩
  rw [page_unmapU_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev isEpt call buf ex, heq, bind_ok, hs2,
    bind_ok]

end

end

end Fl4ProofsA64.P3
