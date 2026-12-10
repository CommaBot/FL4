/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageTableUnmap` arm of a final page-table cap mapped on a
Stage-1 root or on none** (`pt_unmapS1_decJA`'s arm; ASID 0 included: `vspaceForAsid 0 = none`), for a table of the
relation's Stage-1 tables (`ptr ∈ Z.S1`, the first branch of `PtCapInA`).

FL4 unmaps first (one zero write into a Stage-1 table, or nothing), zeroes the 512 words of the table and then rewrites
the slot; the spec runs l4v's `unmap_page_table`, the 512 `store_pte`s and the cache clean (each an `UnQ` step) and
the cap write. As for the mapped frame (`Stage3ArmFrUnmMA`) this is a zero step moved across the slot write
(`WritesIn.setCapCommA`, `VsSpecA.setCapCommA`), closed by `of_capVsFrameA`.

* `unmapPageTable_unQ`, `OutQ.mapMx`: the spec side is `UnQ`.
* `zero_post2A`: `zero_postA` with the cleared table exported.
* `UnmPtSpecA.ofPtUnmMA`, `SchedPageA.backPtA`: J9 and the scheduler pages across the rewrite to an unmapped table cap
  whose table was just cleared (`UnmTabA` of the new cap: the zeroed words, the spec table, `TabOffA` from `hTO`).
* **`JStage3A.ptUnmapS1A`**: the arm hypothesis `fin` is the final-state facts owed by T3 (`SysL`, `BXI` at some
  `Ac'`, `UserOK`, J7); `vs`, `vsOk`, `sq`, `unmPt`, the IPC-buffer fields and `poolOff` are derived.

Not covered: the `ptr ∈ Z.T2` branch of `PtCapInA` (J9's `UnmTabA.off` needs `TabOffA`, which a table of `Z.T2`
violates while `Z.T2` is kept; see the report).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrUnmMA
import Fl4ProofsA64.P3.UnmapPtS1JA
import Fl4ProofsA64.P3.Stage3ShrinkS1A
import Fl4ProofsA64.P3.VsUnmapHitS1A
import Fl4ProofsA64.P3.Stage3CapVsFrameGA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side -/

section spec
open Fl4Spec

theorem OutQ.mapMx {Q : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit → Prop} {α β : Type}
    (hr : ∀ σ, Q σ σ) (ht : ∀ a b c, Q a b → Q b c → Q a c) {f : α → NonDet (Fl4SpecA64.State Unit) β}
    (hf : ∀ a, OutQ Q (f a)) : ∀ l : List α, OutQ Q (NonDet.mapMx f l)
  | [] => OutQ.one hr fun _ => ⟨(), rfl⟩
  | x :: xs => OutQ.bind ht (hf x) fun _ => OutQ.mapMx hr ht hf xs

theorem invTlb_unQ (asid : Fl4SpecA64.Asid) : OutQ UnQ (Fl4SpecA64.invalidateTlbByAsid (Z := Unit) asid) := by
  unfold Fl4SpecA64.invalidateTlbByAsid Fl4SpecA64.loadVmid
  refine OutQ.bind trQ (OutQ.bind trQ (OutQ.gets UnQ.refl _) fun _ => OutQ.pure UnQ.refl _) fun o => ?_
  cases o with
  | none => exact OutQ.pure UnQ.refl _
  | some _ => exact doMachineOp_unQ _

theorem ptLookupN_unQ : ∀ (n : Nat) (level : Fl4SpecA64.VmLevel) (pt : Fl4SpecA64.ObjRef)
    (v : Fl4SpecA64.VSpaceRef) (t : Fl4SpecA64.ObjRef),
    OutQ UnQ (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) n level pt v t).run
  | 0, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    exact OutQ.ebind trQ (OutQ.unlessE UnQ.refl (OutQ.throw UnQ.refl _)) fun _ => OutQ.throw UnQ.refl _
  | n + 1, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    refine OutQ.ebind trQ (OutQ.unlessE UnQ.refl (OutQ.throw UnQ.refl _)) fun _ => ?_
    refine OutQ.ebind trQ (OutQ.retOk UnQ.refl _) fun _ => ?_
    refine OutQ.ebind trQ (OutQ.liftE (OutQ.getsThe UnQ.refl _)) fun _ => ?_
    refine OutQ.ebind trQ (OutQ.unlessE UnQ.refl (OutQ.throw UnQ.refl _)) fun _ => ?_
    refine OutQ.ebind trQ (OutQ.retOk UnQ.refl _) fun ptr => ?_
    by_cases hp : ptr = t
    · rw [if_pos hp]; exact OutQ.retOk UnQ.refl _
    · rw [if_neg hp]; exact ptLookupN_unQ n _ _ _ _

/-- **l4v's `unmap_page_table` is a `UnQ` step.** -/
theorem unmapPageTable_unQ (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) (pt : Fl4SpecA64.ObjRef) :
    OutQ UnQ (Fl4SpecA64.unmapPageTable (Z := Unit) asid v pt) := by
  unfold Fl4SpecA64.unmapPageTable Fl4SpecA64.ptLookupFromLevel
  refine OutQ.catch trQ ?_ fun _ => OutQ.pure UnQ.refl _
  refine OutQ.ebind trQ (findVs_unQ _) fun _ => ?_
  refine OutQ.ebind trQ (ptLookupN_unQ _ _ _ _ _) fun x => ?_
  obtain ⟨slot, level⟩ := x
  refine OutQ.ebind trQ (OutQ.liftE (storePte_unQ _ _)) fun _ => ?_
  refine OutQ.ebind trQ (OutQ.liftE (doMachineOp_unQ _)) fun _ => ?_
  exact OutQ.liftE (invTlb_unQ _)

end spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **`zero_postA`, with the cleared table exported.** -/
theorem zero_post2A {s2 : S} {σu : Fl4SpecA64.State Unit} (J2 : JAtZAX (L := L) AR Z s2 a σu m)
    (hfa : ∀ w, FootA (L := L) Z s2 w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q)
    (hEO : ExtTabOffA (L := L) Z m s2) (hK : Aligned (L.ksb s2)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2))
    {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) (hpOS : VsPgOffOSA Z OS) {ptr : U64}
    (hp : (ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr) ∨ ptr ∈ Z.T2) :
    ∃ t', Fl4SpecA64.ptType t' = .normalPtT ∧
      (∀ i : U64, i.val < 512 → Fl4SpecA64.ptApply t' i.bv = .invalidPTE) ∧
      Fl4Spec.NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu =
        ({((), ptSetA σu (specPtr ptr) t')}, False) ∧
      (∀ i : U64, i.val < 512 → L.mem (L.zr s2 ptr 4096#u64) (peAF ptr i) = 0#u64) ∧
      JAtZAX (L := L) AR Z (L.zr s2 ptr 4096#u64) a (ptSetA σu (specPtr ptr) t') m ∧
      OSKeep st OS s2 (L.zr s2 ptr 4096#u64) ∧ L.ksb (L.zr s2 ptr 4096#u64) = L.ksb s2 ∧
      L.cpu (L.zr s2 ptr 4096#u64) = L.cpu s2 := by
  have hp4 : ptr.val % 4096 = 0 := by
    rcases hp with ⟨h, -⟩ | h
    · exact J2.1.vs.al_mod h
    · exact Nat.mod_eq_zero_of_dvd (J2.1.ext.tal ptr h)
  obtain ⟨t', hty, hinv, hrun0, hz, VR, ER⟩ := zero_relA J2.1.vs J2.1.ext hK hT hp
  refine ⟨t', hty, hinv, hrun0, hz,
    J2.of_zeroA hfa hTO hEO (by rcases hp with ⟨h, -⟩ | h; exact Or.inl h; exact Or.inr h) hp4 VR ER,
    osKeep_ofA hO fun w hw hin => ?_, L.ksb_zr _ _ _, L.cpu_zr _ _ _⟩
  rw [zr_wrsA hp4 s2 hw, mem_wrsA hp4 hw _ (fun j h => List.mem_range.1 h), if_neg]
  rintro ⟨j, hj, e⟩
  have hj' := List.mem_range.1 hj
  exact hpOS ptr (ujA j) (by rw [ujA_val hj']; exact hj')
    (by rcases hp with ⟨h, -⟩ | h; exact Or.inr (Or.inr h); exact Or.inl (Or.inl h)) (e ▸ hin)

/-- An aligned word of a 4096-aligned page is one of its 512 entries. -/
theorem peAF_ofRangeA {p b : U64} (hp : p.val % 4096 = 0) (hb : Aligned b) (h1 : p.val ≤ b.val)
    (h2 : b.val < p.val + 4096) : ∃ i : U64, i.val < 512 ∧ b = peAF p i := by
  have hpl : p.val < 2 ^ 64 := p.bv.isLt
  have hfit : p.val + 4096 ≤ 2 ^ 64 := by simp only [Nat.reducePow] at hpl ⊢; omega
  have hb8 : b.val % 8 = 0 := hb
  refine ⟨ujA ((b.val - p.val) / 8), by rw [ujA_val (by omega)]; omega, UScalar.eq_of_val_eq ?_⟩
  rw [peAF_valA hfit (by rw [ujA_val (by omega)]; omega), ujA_val (by omega)]
  omega

/-- A word after `zero(p, 4096)`: `0` or kept. -/
theorem zr_caseA {s : S} {p b : U64} (hp : p.val % 4096 = 0) (hb : Aligned b) :
    L.mem (L.zr s p 4096#u64) b = 0#u64 ∨ L.mem (L.zr s p 4096#u64) b = L.mem s b := by
  have hpl : p.val < 2 ^ 64 := p.bv.isLt
  have h4 : (4096#u64 : U64).val = 4096 := rfl
  have hfit : p.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by rw [h4]; simp only [Nat.reducePow] at hpl ⊢; omega
  rw [L.mem_zr s p 4096#u64 b (show p.val % 8 = 0 by omega) (by simp) hfit hb]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **J9 across the unmap of a mapped table**: the slot `x` rewritten to an unmapped table cap of `p` (whose table is
`UnmTabA` after), the other slots kept, page-table entries invalidated. -/
theorem UnmPtSpecA.ofPtUnmMA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σu σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {Pt : Set U64} {x p : U64}
    (hnew : capA st s' x = .PageTable p false 0#u64 0#u64)
    (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u)
    (hword : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 →
      L.mem s' (peAF q i) = L.mem s (peAF q i) ∨ L.mem s' (peAF q i) = 0#u64)
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt) (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (UI : InvXA σ σu) (hset : ∀ q ao, σu.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    (htab : UnmTabA st Z m s' σ' .normalPtT p)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have hz0 : dBitA (0#u64) 0 = false := by unfold dBitA; rfl
  have dz : ∀ (w w' : U64), dBitA w 0 = false → (w' = w ∨ w' = 0#u64) → dBitA w' 0 = false := fun w w' h0 e => by
    rcases e with rfl | rfl
    · exact h0
    · exact hz0
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    refine ⟨fun i hi => dz _ _ (h.inv i hi) (hword q hq i hi), ?_, h.off.of_ksA hk hcpu⟩
    rcases UI (specPtr q) with e | ⟨o, o', a0, b0, hn⟩
    · exact ⟨t, hset _ _ (e.trans k1), k2, k3⟩
    · rw [k1] at a0
      have h1 : o = .pageTable t := by
        have := Option.some.inj a0
        injection this with h2
        exact h2.symm
      subst h1
      obtain ⟨t0', e0, ty0, ap0⟩ := ArchInvA.pt hn
      subst e0
      refine ⟨t0', hset _ _ b0, ty0.trans k2, fun i hi => ?_⟩
      rcases ap0 i.bv with h2 | h2
      · rw [h2]; exact k3 i hi
      · exact h2
  have s2k : ∀ q es, σ.kheap (specPtr q) = some (.archObj (.ext (.stage2Root es))) →
      (∀ i : Fin 1024, es i = .invalidPTE) →
      ∃ es', σ'.kheap (specPtr q) = some (.archObj (.ext (.stage2Root es'))) ∧ ∀ i : Fin 1024, es' i = .invalidPTE := by
    intro q es k1 k2
    rcases UI (specPtr q) with e | ⟨o, o', a0, b0, hn⟩
    · exact ⟨es, hset _ _ (e.trans k1), k2⟩
    · rw [k1] at a0
      have h1 : o = .ext (.stage2Root es) := by
        have := Option.some.inj a0
        injection this with h2
        exact h2.symm
      subst h1
      obtain ⟨e', e0, he⟩ := ArchInvA.s2 hn
      subst e0
      exact ⟨e', hset _ _ b0, fun i => by rcases he i with h2 | h2; rw [h2]; exact k2 i; exact h2⟩
  have hik : ∀ q l, σ.kheap (specPtr q) = some (.archObj (.ext (.highVSpace l))) →
      (∀ i : Fin 512, l i = .invalidPTE) →
      ∃ l', σ'.kheap (specPtr q) = some (.archObj (.ext (.highVSpace l'))) ∧ ∀ i : Fin 512, l' i = .invalidPTE := by
    intro q l k1 k2
    rcases UI (specPtr q) with e | ⟨o, o', a0, b0, hn⟩
    · exact ⟨l, hset _ _ (e.trans k1), k2⟩
    · rw [k1] at a0
      have h1 : o = .ext (.highVSpace l) := by
        have := Option.some.inj a0
        injection this with h2
        exact h2.symm
      subst h1
      obtain ⟨e', e0, he⟩ := ArchInvA.hi hn
      subst e0
      exact ⟨e', hset _ _ b0, fun i => by rcases he i with h2 | h2; rw [h2]; exact k2 i; exact h2⟩
  have old : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ q a v, c ≠ .PageTable q false a v) → capA st s u = c :=
    fun u hu c hc hn => by
      by_cases e : u = x
      · subst e; exact absurd (hc.symm.trans hnew) (hn _ _ _)
      · rw [← hkeep u hu e]; exact hc
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · by_cases e : u = x
    · subst e
      rw [hnew] at hc
      injection hc with h1
      subst h1
      exact htab
    · rw [hkeep u hu e] at hc
      exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inl ⟨_, _, _, hc⟩⟩)))))))) (h.pt u hu q asid va hc)
  · have o := old u hu _ hc (fun _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs u hu q asid o)
  · have o := old u hu _ hc (fun _ _ _ f => by cases f)
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, o⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, o, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va o
    obtain ⟨es, k1, k2⟩ := h0.spec
    obtain ⟨es', k1', k2'⟩ := s2k q es k1 k2
    refine ⟨fun i hi => ?_, es', k1', k2'⟩
    by_cases hlo : i.val < 512
    · exact dz _ _ (h0.inv i hi) (hword q l0 i hlo)
    · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
      have := h0.inv i hi
      rw [ej] at this ⊢
      exact dz _ _ this (hword _ l1 j hj)
  · have o := old u hu _ hc (fun _ _ _ f => by cases f)
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    obtain ⟨l', k1', k2'⟩ := hik q l k1 k2
    exact ⟨fun i hi => dz _ _ (h0.inv i hi) (hword _ l1 i hi), l', k1', k2'⟩

/-- **The scheduler pages across the rewrite to an unmapped table cap of a Stage-1 table.** -/
theorem SchedPageA.backPtA {Z : XSetsA} {OS : Set U64} {s s' : S} {q x p : U64}
    (hnew : capA st s' x = .PageTable p false 0#u64 0#u64)
    (hkeep : ∀ u ∈ OS, u ≠ x → capA st s' u = capA st s u) (hp : p ∈ Z.S1)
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
  · by_cases e : u = x
    · subst e
      rcases h with ⟨m, a', v', h⟩ | ⟨m, a', h⟩ | ⟨a', v', h⟩ | ⟨q', a', v', h, e'⟩ | ⟨y, a', h, e'⟩ <;>
        rw [hnew] at h <;> cases h
      exact Or.inr (Or.inl hp)
    · rw [hkeep u hu e] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))))))

set_option maxHeartbeats 1000000 in
/-- **`setcap_core2A` at the shrunk Stage-1 ghost** (`ptUnmapS1A`: `S1` shrinks to `S1'` after the zero and before the
cap write; the S1 twin of `setcap_core2TA`). -/
theorem setcap_core2SA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    {S1' : Set U64} (hS : S1' ⊆ Z.S1)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR { Z with S1 := S1' } s2 a σ2 m) (hk : OSKeep st OS s s2) (hks : L.ksb s2 = L.ksb s)
    (hcpu : L.cpu s2 = L.cpu s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c0 c : capability.Cap}
    {sc : Fl4SpecA64.Cap} (hcap : capA st s (cslotAddrA cte) = c0) (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hua : UA c c0) (hok : CapObjOkA { Z with S1 := S1' } c) (hcn : c ≠ .Null) (hc0 : c0 ≠ .Null)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hptc : PtSrcA Z.th S1' Z.T2 (L.mem s2) c)
    (hrt : RootSetA (capAtA (L.mem s2) (cslotAddrA cte)) c := by root_nr)
    (hptw : PtSetE Z.th (L.mem s2) (cslotAddrA cte) c := by pt_nr) :
    ∃ s3 σ3, obj.Slot.set_cap st (cslotAddrA cte) s2 c = ok s3 ∧
      (∃ c', CapEqA c0 c' ∧ (c', σ2) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ2).1) ∧
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ2).1 ∧ SpecSlotA σ2 σ3 ∧
      JAtZAX (L := L) AR { Z with S1 := S1' } s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  have hN := bxi_nodes E.sys.ent.bxi
  have e0 : capA st s2 (cslotAddrA cte) = c0 := (hk.capA hos).trans hcap
  obtain ⟨c', hg, -, hc'⟩ := StateRelA.getAbsA J2.1.st hab
  have e1 : capAtA (L.mem s2) (cslotAddrA cte) = c0 := e0
  rw [e1] at hc'
  obtain ⟨s3, σ3, hsc, hσ3, HS, -, J3, T3⟩ := J2.of_setcapA E.sys.ent.os RS.sub
    (fun b hb => footNOff_ksA hks hcpu (footN_offA E) b (FootNA.shrinkS1A hS hb))
    (fun b hb => footNAl_ksA hks hcpu (FootNA.aligned E.j.1 hN E.scAl E.ap.vcAl) b (FootNA.shrinkS1A hS hb))
    cte hab hEnc hca (hT.keepO hk) (fun y hy hn => by rw [hk.capA hy]; exact hnul y hy hn) hcn
    (by rw [e0]; exact hc0) (by rw [e0]; exact hua) hok hptc hrt hptw
  exact ⟨s3, σ3, hsc, ⟨c', hc', hg⟩, hσ3, HS, J3, T3⟩

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageTableUnmap` arm of a final page-table cap of a Stage-1 table mapped on a Stage-1
root or on none** (module docstring): FL4's decode succeeds, the spec performs l4v's `perform_pt_inv_unmap`, and the
record holds at the final state. The final-state facts owed at T3 (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7) are the
arm hypothesis `fin`. -/
theorem JStage3A.ptUnmapS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (ptr asid va : U64)
    (hpS : ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr)
    (hcap : capA st s (cslotAddrA cte) = .PageTable ptr true asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA cte) = ok true)
    (hno : ∀ y ∈ OS, y ≠ cslotAddrA cte → ∀ (mp : Bool) (a0 v0 : U64), capA st s y ≠ .PageTable ptr mp a0 v0)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') →
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
        (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with S1 := Z.S1 \ {ptr} } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  have hp4 : ptr.val % 4096 = 0 := J.j.1.vs.al_mod hpS.1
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
  have hS' : Z.S1 \ {ptr} ⊆ Z.S1 := fun _ h => h.1
  have hlv : Z.Lv ptr ≠ 0 := Nat.pos_iff_ne_zero.1 hpS.2
  have hok' : CapObjOkA { Z with S1 := Z.S1 \ {ptr} } (.PageTable ptr false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  have main := J1.of_capVsFrameGA
    (hS := fun y hy e p0 a0' v0' hc hq => ⟨⟨hq.1, fun h => by
      have e0 := Set.mem_singleton_iff.1 h
      subst e0
      exact hno1 y (RS.sub y hy) e true a0' v0' hc⟩, hq.2⟩)
    (hptw := PtSetE.unmapHolder (by rw [capAtA_eq]; exact c1) (fun y hy hne mp a v => hno1 y (RS.sub y hy) hne mp a v))
    (hT2 := fun _ _ _ _ _ _ _ h => h)
    (hpt := fun _ _ _ h => by cases h) (S1' := Z.S1 \ {ptr}) (T2' := Z.T2) (Zl' := Z.Lv) (Sh2' := Z.Sh2)
    (Tb' := Tb) (Lv' := Lv)
    (Q := fun s' a' σ' hw => vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length
        (cslotAddrA cte) (.PageTable ptr true asid va) buf ex = ok (core.result.Result.Ok (), s', a') ∧
      ((), σ') ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap (specPtr ptr)
        .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .PageTable ptr false 0#u64 0#u64) (by rw [c1]; exact .pt ..) hok hirq hsci (Pj := False) (fun h => h.elim)
    (fun s2 σ2 hs2 hσ2 HSs w jxP hst2 hcx => by
      have hS1' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = none ∨
          Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .stage1 := by
        rw [asidRootKind_stUpdA hk]; exact hS1
      have hU := unmap_page_tableA (ar := ar) (a := a) E1.j.1.vs (by rw [hks]; exact hK)
        (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj h16
        (hs1_ofE hS1') va ptr
      obtain ⟨s2u, fa, σu, hfa, hu, hσu, J2, hk2, hks2, hcpu2, UQ, hcase⟩ := unmap_post2A
        (unmapPageTable_kmA _ _ _) (unmapPageTable_unQ _ _ _) E1.j (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl)
        (fun q hq => (hTO q hq).of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      have hks2' : L.ksb s2u = L.ksb s := hks2.trans hks
      have hcpu2' : L.cpu s2u = L.cpu s := hcpu2.trans hcpu
      have hN2 : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s2u c o) :=
        fun c hc o h1 h2 => by rw [nodeAt_ksb hks2]; exact hN c hc o h1 h2
      obtain ⟨t', hty', hinv', hrun0, hz0, J4, hk3, hks3, hcpu3⟩ := zero_post2A J2
        (FootA.aligned J2.1 hN2 E1.scAl E1.ap.vcAl) (fun q hq => (hTO q hq).of_ksA hks2' hcpu2')
        (hEO.of_ksA hks2' hcpu2') (by rw [hks2']; exact hK) (by rw [hks2']; exact hT) hO hpOS (Or.inl hpS)
      obtain ⟨a', hfa', hAR⟩ : ∃ a', fa = ok a' ∧ AR a' Z.hw := by
        rcases hfa with rfl | rfl
        · exact ⟨a, rfl, J4.1.ar⟩
        · exact spec_ex_fd (K.invAsid a Z.hw asid J4.1.ar)
      have hpl : ptr.val < 2 ^ 64 := ptr.bv.isLt
      have hfit : ptr.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by
        show ptr.val + 4096 ≤ 2 ^ 64; simp only [Nat.reducePow] at hpl ⊢; omega
      have wU : WritesIn st s1 s2u (fun b => ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) := by
        rcases hcase with rfl | ⟨p, hp, i, hi, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨p, hp, i, hi, hb⟩
      have wZ : WritesIn st s2u (L.zr s2u ptr 4096#u64) (fun b => ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) :=
        WritesIn.monoA (writesIn_zrV (st := st) (s := s2u) (show ptr.val % 8 = 0 by omega) (by simp) hfit) fun b hb h => by
          obtain ⟨i, hi, e⟩ := peAF_ofRangeA hp4 hb h.1 h.2
          exact ⟨ptr, hpS.1, i, hi, e⟩
      have wV := wU.trans1 wZ
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) → VsR (L.ksb s1) Pt b :=
        fun b ⟨p, hp, i, hi, e⟩ => by rw [e]; exact vsW_pageA link (Or.inr (Or.inl hp)) hi
      have hzGz : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          VsZ st (L.ksb s1) Pt' s1 (L.zr s2u ptr 4096#u64) := fun Pt' hal b hb => by
        have hb1 := hal b hb
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨p, hp, i, hi, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF p i = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsKz : ∀ b, AsW (L.ksb s1) b → L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i := fun ⟨p, hp, i, hi, e⟩ =>
          hT p i hi (Or.inr (Or.inr (Or.inl hp))) (by rw [← e, ← hks]; exact hb)
        exact wV.mem_eq (vo.al b (Or.inr hb)) hnP
      have hpoolNe : ∀ p' ∈ Z.Pp, ∀ q ∈ Z.S1, p' ≠ q := fun p' hp' q hq e => by
        subst e
        obtain ⟨f', h1, -⟩ := J1.j.1.vs.pool p' hp'
        obtain ⟨t0, h2, -⟩ := J1.j.1.vs.pt p' hq
        rw [h1] at h2; cases h2
      have hVsR : ∀ t, S1TabA Z.S1 Z.Y t → ∀ i : U64, i.val < 512 → VsR (L.ksb s1) Pt (peAF t i) := fun t ht i hi => by
        rcases ht with ht | ⟨y, hy, rfl⟩
        · exact vsW_pageA link (Or.inr (Or.inl ht)) hi
        · exact vsW_pageA link (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))))) hi
      have hZ5 := hzGz Pt vr.al
      have hm5z : ∀ b, S1EntryA Z.Pp Z.S1 Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb s1) b →
          L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b ∨ NotTabA (L.mem (L.zr s2u ptr 4096#u64) b) := by
        rintro b ⟨tag, sh, t, i, -, htb, -, hi, rfl⟩
        rcases hZ5 _ (hVsR t htb i hi) with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h]; decide)
      have hA5z : ∀ b, AsidWordsA Z.Pp (L.ksb s1) b → L.mem (L.zr s2u ptr 4096#u64) b = L.mem s1 b := by
        rintro b (⟨hi', hh, rfl⟩ | ⟨p', lo, hp', hl, rfl⟩)
        · exact hAsKz _ (atAF_asWA hh)
        · have hv' : VsR (L.ksb s1) Pt (peAF p' lo) := vsW_pageA link (Or.inl hp') hl
          have hnP : ¬ ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ peAF p' lo = peAF p i := fun ⟨q, hq, j, hj, e⟩ =>
            pgNeE (J1.j.1.vs.pal p' hp') (J1.j.1.vs.al q hq) hl hj (hpoolNe p' hp' q hq) e
          exact wV.mem_eq (vr.al _ hv') hnP
      have hks4 : L.ksb (L.zr s2u ptr 4096#u64) = L.ksb s1 := hks3.trans hks2
      have hnoZ : ∀ w', S1EntryA Z.Pp (Z.S1 \ {ptr}) Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb (L.zr s2u ptr 4096#u64)) w' →
          (L.mem (L.zr s2u ptr 4096#u64) w' &&& 3#u64) = 3#u64 → dTabA (L.mem (L.zr s2u ptr 4096#u64) w') ≠ ptr := by
        intro w' hw' hv hd
        have hT1 : Z.S1 \ {ptr} ⊆ Z.S1 := fun _ h => h.1
        rw [hks4] at hw'
        obtain ⟨tag, sh, t, i, hpath5, htb, h12, hi, hwe⟩ := hw'.monoS1 hT1
        subst hwe
        have hent5 : S1EntryA Z.Pp Z.S1 Z.Y (L.mem (L.zr s2u ptr 4096#u64)) (L.ksb s1) (peAF t i) :=
          ⟨tag, sh, t, i, hpath5, htb, h12, hi, rfl⟩
        have hpath1 : VsPathA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) tag sh t := hpath5.shrink hA5z hm5z
        have hf : L.mem (L.zr s2u ptr 4096#u64) (peAF t i) = L.mem s1 (peAF t i) := eqOfValidA (hm5z _ hent5) hv
        have hv1 : (L.mem s1 (peAF t i) &&& 3#u64) = 3#u64 := by rw [← hf]; exact hv
        have hd1 : dTabA (L.mem s1 (peAF t i)) = ptr := by rw [← hf]; exact hd
        have hent1 : S1EntryA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) (peAF t i) :=
          ⟨tag, sh, t, i, hpath1, htb, h12, hi, rfl⟩
        obtain ⟨raw, hact, hrest⟩ := J1.j.1.vsu.s1 (cslotAddrA cte) (hab.isSlot J.j.1.place) ptr asid va c1' hpS.1
          tag sh t i hpath1 htb h12 hi hv1 hd1
        rcases hrest with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
        · have hit := unmap_page_table_hitA (ar := ar) (s := s1) (a := a) E1.j.1.vs J1.j.1.vsu.forest
            (by rw [hks]; exact hK)
            (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj h16
            (hs1_ofE hS1') va ptr hact h0 hws hent1 hv1 hd1
          have h1 : (do let a1 ← ar.invalidate_asid a asid; ok (L.wr s1 (peAF t i) 0#u64, a1) : Result (S × A)) =
              ok (s2u, a') := by
            rw [← hit, hu, hfa', bind_ok]
          obtain ⟨a1, -, h2⟩ := bind_eq_ok h1
          have hs2u : L.wr s1 (peAF t i) 0#u64 = s2u := congrArg Prod.fst (okinj h2)
          have hal := peAF_alignedA (S1TabA.mod4k J1.j.1.vs htb) hi
          have e5 : L.mem (L.zr s2u ptr 4096#u64) (peAF t i) = 0#u64 := by
            rcases zr_caseA (st := st) (s := s2u) hp4 hal with e | e
            · exact e
            · rw [e, ← hs2u]; exact L.mem_wr_same hal
          rw [e5] at hv
          exact absurd hv (by decide)
        · exfalso
          have hvr := vspaceForAsid_of_activeA J1.j.1.vs h16 hact
          have hst := hs1_ofE hS1' _ hvr
          obtain ⟨l1, hk1, -⟩ := J1.j.1.vs.high (untagA raw) hy2
          rw [rootKind_highA hk1] at hst
          cases hst
      have J4s := J4.shrinkS1A hlv hnoZ
      obtain ⟨-, ⟨⟨⟨⟩, σ5⟩, h5⟩, h5m⟩ := doMachineOp_okA (mop := Fl4SpecA64.cleanCacheRange_PoU (specPtr ptr)
        (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)) (Fl4SpecA64.addrFromPPtr (specPtr ptr)))
        (machineOpLift_okA _) (ptSetA σu (specPtr ptr) t')
      have hm5 := h5m _ h5
      have J5 := J4s.of_msA (σ' := σ5) hm5
      have UQz : UnQ σu (ptSetA σu (specPtr ptr) t') := by
        have hm0 := OutQ.mapMx UnQ.refl trQ (fun sl => storePte_unQ .normalPtT sl)
          (Fl4SpecA64.uptoEnumStep (specPtr ptr) (specPtr ptr + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr ptr + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σu ((), ptSetA σu (specPtr ptr) t')
        rw [hrun0] at hm0
        exact hm0 (Set.mem_singleton _)
      have UQc : UnQ (ptSetA σu (specPtr ptr) t') σ5 := doMachineOp_unQ _ _ ((), σ5) h5
      have UQ5 : UnQ (stUpdA σ σ.curThread x .restart) σ5 := UQ.trans (UQz.trans UQc)
      have hk5 : (σ5.kheap : _) = (ptSetA σu (specPtr ptr) t').kheap := by
        obtain ⟨ms, e⟩ := hm5
        have e' : σ5 = _ := e
        rw [e']
      obtain ⟨s5, σ6, hsc, ⟨c', heq', hg⟩, hσ6, HSu, J6, T6⟩ := setcap_core2SA hS' E0 RS J5
        ((hOS1.trans' hk2).trans' hk3) (hks3.trans hks2') (hcpu3.trans hcpu2') cte hab hcap hEnc hca
        (hptw := PtSetE.unmapHolder (by rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA hx, hcap]) (fun y hy hne mp a v => by
          rw [capAtA_eq, ((hOS1.trans' hk2).trans' hk3).capA (RS.sub y hy)]; exact hno y (RS.sub y hy) hne mp a v))
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩ hok' (fun h => by cases h) (fun h => by cases h) hTr0 hnul0
        (PtSrcA.unmPtA ⟨fun h => h.2 rfl, fun h => (E0.j.1.ext.pgd ptr (Or.inl h)).1 (Or.inr (Or.inl hpS.1))⟩)
      obtain ⟨asid', va', rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp heq'
      have hperf := perfPtUnmapN_memA (p := specPtr ptr) (asid := BitVec.ofNat 16 asid.val) (v := va.bv) (cte := cte)
        (σz := ptSetA σu (specPtr ptr) t')
        (ac := .pageTableCap (specPtr ptr) .normalPtT (some (asid', va'))) hσu hrun0 h5 hg rfl hσ6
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
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wV
      have hk3' : L.ksb s5 = L.ksb s1 := wS.1.trans (hks3.trans hks2)
      have hcpu5 : L.cpu s5 = L.cpu s1 := wS.2.1.trans (hcpu3.trans hcpu2)
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s5 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases zr_caseA (st := st) (s := s2u) hp4 hb1 with e | e
        · exact Or.inr e
        · rw [e]
          rcases hcase with rfl | ⟨p, hp, i, hi, hal', rfl⟩
          · exact Or.inl rfl
          · by_cases e : peAF p i = b
            · subst e; exact Or.inr (L.mem_wr_same hal')
            · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsK : ∀ b, AsW (L.ksb s1) b → L.mem s5 b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i := fun ⟨p, hp, i, hi, e⟩ =>
          hT p i hi (Or.inr (Or.inr (Or.inl hp))) (by rw [← e, ← hks]; exact hb)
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
      have HS2 : VsSpecA σ2 σ6 := (VsSpecA.of_unQ UQ5).setCapCommA hσ2 hσ6
      have offT : ∀ b, (∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) → ∀ t ∈ Z.T,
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
      have hBw : ∀ b, ((∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) ∨ SlotWordA (cslotAddrA cte) b) →
          L.Free s1 H.omega Z.Cs b ∨ W7.TLow H.tcbs b := fun b hb => by
        rcases hb with hp | hsl
        · exact Or.inl (Or.inl (vr.om b (Psp b hp)))
        · have hal : Aligned b := by rcases hsl with rfl | rfl; exact al_x; exact al_x8
          exact (os_capw hO hal (Or.inr ⟨slotWord_inOS hO hx hsl, Set.notMem_empty _⟩)).elim Or.inr
            fun h' => Or.inl (Or.inl h'.1)
      have hsp : ∀ q', SchedPageA st { Z with S1 := Z.S1 \ {ptr} } OS s5 q' → SchedPageA st Z OS s1 q' := fun q' h =>
        SchedPageA.backPtA hnew hkeep hpS.1 (SchedPageA.shrinkS1A st hS' h)
      have G := JStage3A.keepGhostA (hw := Z.hw) (s' := s5) J1 hk3' hcpu5
      -- the new cap's table
      have hz5 : ∀ i : U64, i.val < 512 → L.mem s5 (peAF ptr i) = 0#u64 := fun i hi => by
        have hv : VsR (L.ksb s1) Pt (peAF ptr i) := vsW_pageA link (Or.inr (Or.inl hpS.1)) hi
        rw [wS.mem_eq (vr.al _ hv) (fun h => vr.os _ hv (slotWord_inOS hO hx h))]
        exact hz0 i hi
      have htab : UnmTabA st { Z with S1 := Z.S1 \ {ptr} } m s5 σ6 .normalPtT ptr := by
        refine ⟨fun i hi => by rw [hz5 i hi]; unfold dBitA; rfl, ⟨t', ?_, hty', hinv'⟩,
          (TabOffA.shrinkS1A (hTO ptr hpS.1)).of_ksA (hk3'.trans hks) (hcpu5.trans hcpu)⟩
        have h1 : σ5.kheap (specPtr ptr) = some (.archObj (.pageTable t')) := by
          rw [hk5, ptSetA_kheap, if_pos rfl]
        exact HSu.keep h1 (fun _ _ e => by cases e) (fun _ e => by cases e)
      refine ⟨s5, a', σ6, Z.hw, fun b => ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨p, hp, i, hi, e⟩ => by rw [e]; exact vsW_pageA link'' (Or.inr (Or.inl hp)) hi,
          fun b ⟨p, hp, i, hi, e⟩ hbuf => J1.bufOff.page b hbuf p (Or.inr (Or.inl hp))
            (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J6', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3']; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3' vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3' vsT.2,
          W7.inv_of_capw J1.sq (wV.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, J7A.shrinkS1A hS' (fun _ h => h) hj7,
          fun h p0 bytes hp0 => h p0 bytes (JointObjectA.monoS1A hS' hp0),
          fun h => { h with },
          fun h => ⟨fun u hu q0 b0 fi hc p0 bytes hp0 =>
            h.obj u hu q0 b0 fi hc p0 bytes (JointObjectA.monoS1A hS' hp0), h.ks, h.idle, h.sep⟩,
          fun h => h,
          ⟨G.1.sca, G.1.irqSt, G.1.vcAl, G.1.vc, fun b hb => G.1.vs b (VsFootA.monoS1 hS' hb), G.1.ext⟩,
          fun _ h => J1.s1 h.1, fun q hq => J1.ptH q (by rcases hq with h | h; exact Or.inl h; exact Or.inr h.1),
          SetsInHA.shrinkS1A hS' G.2.2.1, fun b hb => G.2.2.2.1 b (VsFootA.monoS1 hS' hb),
          fun q hq => TabOffA.shrinkS1A (G.2.2.2.2.1 q hq.1), ExtTabOffA.shrinkS1A G.2.2.2.2.2, hsy⟩, hdec', hperf, rfl⟩
      · rw [setCap_archA hσ6, setCap_archA hσ2]; exact UQ5.1.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : σ5.kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases UQ5.2 p with e | ⟨t0, t0', a0, -⟩
          · exact e.trans h1
          · rw [h1] at a0
            have h3 := Option.some.inj a0
            injection h3 with h3
            cases h3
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
      · exact UnmPtSpecA.ofPtUnmMA (Z := { Z with S1 := Z.S1 \ {ptr} }) (Pt := Pt) hnew hkeep
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          (fun q hq => link q (SchedPageA.shrinkS1A st hS' hq)) hk3' hcpu5 UQ5.2.toX
          (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e))
          htab J1.unmPt.shrinkS1A
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3']; exact fun h' => J1.bufOff.vs b hb (VsFootA.monoS1 hS' h'),
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
