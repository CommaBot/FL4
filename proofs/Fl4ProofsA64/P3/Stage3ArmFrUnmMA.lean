/-
P3 (AArch64, merge line, D8 step 5 (ii)): **closing the `ARMPageUnmap` arm of a mapped frame cap on a Stage-1 root or
on none** (`page_unmapS1_decJA`'s arm: FL4's `unmap_page` against l4v's `unmap_page`, then the cap write).

FL4 unmaps first (a zero write into one Stage-1 table, or nothing) and then rewrites the slot; the record's wrapper
`JStage3A.of_capVsFrameA` is slot-first. The two commute: the slot words and the written table word are disjoint
(`WritesIn.setCapCommA`), and on the spec side the unmap is a `VsSpecA` step (`P3/Stage3UnmapSpecA`) that
`VsSpecA.setCapCommA` moves across the `set_cap`.

* `unmap_post2A`: `unmap_postS1JA` with the written word, the spec relation `UnQ` and the FL4 state's shape exported.
* `WritesIn.setCapCommA`, `BufCover.vsA`, `slotWord_inOS`, `setcap_core2A`.
* `UnmPtSpecA.ofFrUnmMA`: J9 across the cap rewrite and the table invalidation.
* **`JStage3A.frameUnmapS1A`**: restart, `of_capVsFrameA`. The arm hypotheses are the final-state facts owed by T3
  (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7); everything else (`vs`, `vsOk`, `sq`, `unmPt`, the IPC-buffer fields,
  `poolOff`) is derived here.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrUnmA
import Fl4ProofsA64.P3.Stage3CapVsFrameA
import Fl4ProofsA64.P3.Stage3UnmapExtSpecA
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P3.UnmapL4vJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-! ## Helpers -/

/-- **`unmap_postS1JA`, with the shape of the unmap exported** (module docstring). -/
theorem unmap_post2A {fl : Result A} {u : Result (S × A)} {mm : Fl4SpecA64.SMonad Unit Unit} (hmm : OutKmA mm)
    (hqv : OutQ UnQ mm) (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS)
    (hpOS : VsPgOffOSA Z OS) (h : UnmapRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y σ st s a fl u (mm σ)) :
    ∃ (s2 : S) (fa : Result A) (σu : Fl4SpecA64.State Unit), (fa = ok a ∨ fa = fl) ∧
      u = (do let a1 ← fa; ok (s2, a1)) ∧ ((), σu) ∈ (mm σ).1 ∧ JAtZAX (L := L) AR Z s2 a σu m ∧
      OSKeep st OS s s2 ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧ UnQ σ σu ∧
      (s2 = s ∨ ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ Aligned (peAF p i) ∧ s2 = L.wr s (peAF p i) 0#u64) := by
  rcases UnmapRelA.extE J.1.vs J.1.ext h with ⟨hu, hW⟩ |
      ⟨slot, ⟨p, hp, i, hi, rfl⟩, hu, ⟨-, ⟨⟨⟨⟩, σu⟩, hx0⟩, h3⟩, h4⟩
  · exact ⟨s, ok a, σ, Or.inl rfl, by rw [hu, bind_ok], by rw [hW]; exact Set.mem_singleton _, J,
      fun y _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, UnQ.refl σ, Or.inl rfl⟩
  · have hal : Aligned (peAF p i) := peAF_alignedA (J.1.vs.al_mod hp) hi
    exact ⟨_, fl, σu, Or.inr rfl, hu, hx0,
      J.of_s1ClearA hfa hTO hp hi (hmm σ _ hx0) (h3 _ hx0).2 (h3 _ hx0).1 (h4 _ hx0),
      osKeep_ofA hO fun w hw hin => by
        rw [L.mem_wr _ _ _ _ hal hw, if_neg fun (e : peAF p i = w) => hpOS p i hi (Or.inr (Or.inr hp)) (e ▸ hin)],
      L.ksb_wr _ _ _, L.cpu_wr _ _ _, hqv σ _ hx0, Or.inr ⟨p, hp, i, hi, hal, rfl⟩⟩

/-- **The two writes commute**: a write set `A` before a `set_cap` is the write set after it. -/
theorem WritesIn.setCapCommA {s1 s2u s2 s3 : S} {x : U64} {c : capability.Cap} {w0 w1 : U64} {A : U64 → Prop}
    (hx : Aligned x) (hx8 : Aligned (wa x 8#u64)) (hen : capability.Cap.encode c = ok (w0, w1))
    (hs2 : obj.Slot.set_cap st x s1 c = ok s2) (hs3 : obj.Slot.set_cap st x s2u c = ok s3)
    (h : WritesIn st s1 s2u A) : WritesIn st s2 s3 A := by
  have e2 : L.wr (L.wr s1 x w0) (wa x 8#u64) w1 = s2 := okinj ((set_cap_eq (st := st) (s := s1) hen).symm.trans hs2)
  have e3 : L.wr (L.wr s2u x w0) (wa x 8#u64) w1 = s3 := okinj ((set_cap_eq (st := st) (s := s2u) hen).symm.trans hs3)
  subst e2 e3
  refine ⟨?_, ?_, fun b hb hn => ?_⟩
  · simp only [L.ksb_wr]; exact h.1
  · simp only [L.cpu_wr]; exact h.2.1
  · simp only [L.mem_wr _ _ _ _ hx8 hb, L.mem_wr _ _ _ _ hx hb]
    rw [h.2.2 b hb hn]

/-- The words of a cap slot of `OS` lie in `OS`. -/
theorem slotWord_inOS {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {x b : U64} (hx : x ∈ OS) (h : SlotWordA x b) :
    InOS OS b := by
  have hfit := hO.fit x hx
  rcases h with rfl | rfl
  · exact ⟨_, hx, Nat.le_refl _, by omega⟩
  · have h8 : (8#u64 : U64).val = 8 := by simp
    have hv : (wa x 8#u64).val = x.val + 8 := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨x, hx, by omega, by omega⟩

/-- **The IPC-buffer cover across a VSpace step** that keeps the buffer words of every TCB. -/
theorem BufCover.vsA {T : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (h : BufCover st T Bf s σ) (HS : VsSpecA σ σ') (hib : ∀ t ∈ T, IbSame (L := L) s s' t) :
    BufCover st T Bf s' σ' := by
  intro t ht x b sb v hx hb hl
  rw [lookup_ipc_buffer_sameA (hib t ht)] at hl
  exact h t ht x b sb v (HS.back hx (fun _ e => by cases e)) hb hl

variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 1000000 in
/-- **`setcap_coreA`, with the spec slot step and the write set exported.** -/
theorem setcap_core2A (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hk : OSKeep st OS s s2) (hks : L.ksb s2 = L.ksb s)
    (hcpu : L.cpu s2 = L.cpu s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c0 c : capability.Cap}
    {sc : Fl4SpecA64.Cap} (hcap : capA st s (cslotAddrA cte) = c0) (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hua : UA c c0) (hok : CapObjOkA Z c) (hcn : c ≠ .Null) (hc0 : c0 ≠ .Null)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s2) c)
    (hrt : RootSetA (capAtA (L.mem s2) (cslotAddrA cte)) c := by root_nr)
    (hptw : PtSetE Z.th (L.mem s2) (cslotAddrA cte) c := by pt_nr) :
    ∃ s3 σ3, obj.Slot.set_cap st (cslotAddrA cte) s2 c = ok s3 ∧
      (∃ c', CapEqA c0 c' ∧ (c', σ2) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ2).1) ∧
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ2).1 ∧ SpecSlotA σ2 σ3 ∧
      JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  have hN := bxi_nodes E.sys.ent.bxi
  have e0 : capA st s2 (cslotAddrA cte) = c0 := (hk.capA hos).trans hcap
  obtain ⟨c', hg, -, hc'⟩ := StateRelA.getAbsA J2.1.st hab
  have e1 : capAtA (L.mem s2) (cslotAddrA cte) = c0 := e0
  rw [e1] at hc'
  obtain ⟨s3, σ3, hsc, hσ3, HS, -, J3, T3⟩ := J2.of_setcapA E.sys.ent.os RS.sub
    (footNOff_ksA hks hcpu (footN_offA E)) (footNAl_ksA hks hcpu (FootNA.aligned E.j.1 hN E.scAl E.ap.vcAl))
    cte hab hEnc hca (hT.keepO hk) (fun y hy hn => by rw [hk.capA hy]; exact hnul y hy hn) hcn
    (by rw [e0]; exact hc0) (by rw [e0]; exact hua) hok hptc hrt hptw
  exact ⟨s3, σ3, hsc, ⟨c', hc', hg⟩, hσ3, HS, J3, T3⟩


/-- **J9 across the unmap of a mapped frame** (the cap rewrite to an unmapped frame, entries of tables and Ext roots
invalidated). -/
theorem UnmPtSpecA.ofFrUnmMA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σu σ' : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {Pt : Set U64}
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
      capA st s u = c)
    (hword : ∀ q ∈ Pt, ∀ i : U64, i.val < 512 →
      L.mem s' (peAF q i) = L.mem s (peAF q i) ∨ L.mem s' (peAF q i) = 0#u64)
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt) (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (UI : InvXA σ σu) (hset : ∀ q ao, σu.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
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
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, o⟩⟩)))))))) (h.pt u hu q asid va o)
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, o⟩)⟩)))))))) (h.vs u hu q asid o)
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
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
  · have o := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, o, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid o
    obtain ⟨l, k1, k2⟩ := h0.spec
    obtain ⟨l', k1', k2'⟩ := hik q l k1 k2
    exact ⟨fun i hi => dz _ _ (h0.inv i hi) (hword _ l1 i hi), l', k1', k2'⟩

/-- A `set_cap` keeps the arch state of the spec. -/
theorem setCap_archA {cap : Fl4SpecA64.Cap} {sl : Fl4SpecA64.CslotPtr} {σ σ' : Fl4SpecA64.State Unit}
    (h : ((), σ') ∈ (Fl4SpecA64.setCap (Z := Unit) cap sl σ).1) : σ'.archState = σ.archState := by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨o, o', -, -, e⟩ := setCap_objA h
  have h2 : σ'.archState = _ := congrArg (fun x : Fl4SpecA64.State Unit => x.archState) e
  exact h2

/-- **J2 across a table-entry zeroing and `set_cap`**: the `SchedPageA` pages after a rewrite that adds no table cap. -/
theorem SchedPageA.backA {Z : XSetsA} {OS : Set U64} {s s' : S} {q : U64}
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
      capA st s u = c)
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
    · exact Or.inl ⟨m, a', v', hbk u hu _ h fun _ _ _ _ _ _ _ _ f => by cases f⟩
    · exact Or.inr (Or.inl ⟨m, a', hbk u hu _ h fun _ _ _ _ _ _ _ _ f => by cases f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a', v', hbk u hu _ h fun _ _ _ _ _ _ _ _ f => by cases f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q', a', v', hbk u hu _ h (fun _ _ _ _ _ _ _ _ f => by cases f), e'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a', hbk u hu _ h (fun _ _ _ _ _ _ _ _ f => by cases f), e'⟩)))

set_option maxHeartbeats 8000000 in
/-- **`JStage3A` across the `ARMPageUnmap` arm of a mapped frame cap on a Stage-1 root or on none** (module docstring):
FL4's decode succeeds, the spec performs l4v's `unmap_page` and the cap write, and the record holds at the final state.
The final-state facts owed at T3 (`SysL`, `BXI` at some `Ac'`, `UserOK`, J7) are the arm hypothesis `fin`. -/
theorem JStage3A.frameUnmapS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (K : ArchKeepsA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (fp rt asid va : U64) (sz : capability.FrameSize)
    (dev : Bool) (h0 : asid ≠ 0#u64)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false asid va)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit) (a' : A),
      σ.kheap σ.curThread = some (.tcb x) →
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') →
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 →
      ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (a' : A) (σ3 : Fl4SpecA64.State Unit) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a' σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have E0 := J.toJEntA
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hks : L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.cpu s := L.cpu_wr _ _ _
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at heq J1 hOS1 hks hcpu
  have c1 : capA st s1 (cslotAddrA cte) = .Frame fp sz rt dev true false asid va := (hOS1.capA hx).trans hcap
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem s1) (cslotAddrA cte) = .Frame fp sz rt dev true false asid va := c1
  rw [c1'] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨h16a, -⟩, hov⟩, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  have hEnc0 : CapRt.EncWf (capAtA (L.mem s1) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  simp only [CapRt.EncWf] at hEnc0
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hEnc0.1, hEnc0.2.1, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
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
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) := by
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
  have hsci : NoIdleCapV m n (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  have main := J1.of_capVsFrameA (hpt := fun _ _ _ h => by cases h)
    (Q := fun s' a' σ' hw => vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false asid va) call buf ex = ok (core.result.Result.Ok (), s', a') ∧
      (([] : List Fl4SpecA64.Data), σ') ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 asid.val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧ hw = Z.hw)
    RS.sub (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .Frame fp sz rt dev false false 0#u64 0#u64) (by rw [c1]; exact .frame ..) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (fun s2 σ2 hs2 hσ2 HSs w jx hcx => by
      have hS1' : Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = none ∨
          Fl4SpecA64.asidRootKind (stUpdA σ σ.curThread x .restart) (BitVec.ofNat 16 asid.val) = some .stage1 := by
        rw [asidRootKind_stUpdA hk]; exact hS1
      have hU := unmap_pageA (ar := ar) (a := a) E1.j.1.vs (by rw [hks]; exact hK)
        (fun p hp i hi => by rw [hks]; exact hT p i hi (Or.inr (Or.inr (Or.inl hp)))) E1.j.2.2.1.obj sz h16
        (hs1_ofE hS1') va fp
      obtain ⟨s2u, fa, σu, hfa, hu, hσu, J2, hk2, hks2, hcpu2, UQ, hcase⟩ := unmap_post2A
        (unmapPage_kmA _ _ _ _) (unmapPage_unQ _ _ _ _) E1.j (FootA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl)
        (fun q hq => (hTO q hq).of_ksA hks hcpu) E1.sys.ent.os hpOS hU
      obtain ⟨s3, σ3, hsc, ⟨_, heq', hg⟩, hσ3, HSu, J3, T3⟩ := setcap_core2A E0 RS J2 (hOS1.trans' hk2)
        (hks2.trans hks) (hcpu2.trans hcpu) cte hab hcap hEnc hca (UA.of_shapeA rfl fun h => by cases h) hok
        (fun h => by cases h) (fun h => by cases h) hTr0 hnul0 (PtSrcA.nopt fun _ _ _ _ h => by cases h)
      rw [← heq'] at hg
      obtain ⟨a', hfa', hAR⟩ : ∃ a', fa = ok a' ∧ AR a' Z.hw := by
        rcases hfa with rfl | rfl
        · exact ⟨a, rfl, J3.1.ar⟩
        · exact spec_ex_fd (K.invPage a Z.hw asid va J3.1.ar)
      have J3' := J3.of_arA hAR
      have hdec' : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
          (.Frame fp sz rt dev true false asid va) call buf ex = ok (core.result.Result.Ok (), s3, a') := by
        rw [page_unmap_eqA ar s a length (cslotAddrA cte) fp rt asid va sz dev false call buf ex h0, heq, bind_ok,
          if_neg Bool.false_ne_true]
        refine (then_setcapA hu hsc).trans ?_
        rw [hfa', bind_ok]
      have hperf' := perfPgUnmapM_memA (R := vmRightsOfA rt) (dev := dev) hσu hg hσ3
      obtain ⟨Ac', hsl, hsy, hbx, hus, hj7⟩ := fin x s3 σ3 a' hk hdec' hperf'
      have al_x : Aligned (cslotAddrA cte) := hO.al0 hx
      have al_x8 : Aligned (wa (cslotAddrA cte) 8#u64) := hO.al hx (k := 8#u64) (by simp) (by simp)
      obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
      have wU : WritesIn st s1 s2u (fun b => ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) := by
        rcases hcase with rfl | ⟨p, hp, i, hi, hal, rfl⟩
        · exact WritesIn.refl _ _
        · exact (writesIn_wr hal).mono fun b hb => ⟨p, hp, i, hi, hb⟩
      have wS := writesIn_setCapA al_x al_x8 hsc
      have w2 := WritesIn.setCapCommA al_x al_x8 hen hs2 hsc wU
      have hk3 : L.ksb s3 = L.ksb s1 := wS.1.trans hks2
      have hcpu3 : L.cpu s3 = L.cpu s1 := wS.2.1.trans hcpu2
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      obtain ⟨Qb, Rb, q⟩ := J1.sys.ent.bxi.1
      have vo : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s1) (utVsPtA st Pp Tb Lv s1) := J1.vsOk
      have Psp : ∀ b, (∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) → VsR (L.ksb s1) Pt b :=
        fun b ⟨p, hp, i, hi, e⟩ => by rw [e]; exact vsW_pageA link (Or.inr (Or.inl hp)) hi
      have hzG : ∀ Pt' : Set U64, (∀ b, VsR (L.ksb s1) Pt' b → Aligned b) →
          (∀ b, VsR (L.ksb s1) Pt' b → ¬ InOS OS b) → VsZ st (L.ksb s1) Pt' s1 s3 := fun Pt' hal hos b hb => by
        have hb1 := hal b hb
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => hos b hb (slotWord_inOS hO hx h)
        rw [wS.mem_eq hb1 hns]
        rcases hcase with rfl | ⟨p, hp, i, hi, hal', rfl⟩
        · exact Or.inl rfl
        · by_cases e : peAF p i = b
          · subst e; exact Or.inr (L.mem_wr_same hal')
          · exact Or.inl (L.mem_wr_ne hal' hb1 (fun h => e (UScalar.eq_of_val_eq h)))
      have hAsK : ∀ b, AsW (L.ksb s1) b → L.mem s3 b = L.mem s1 b := fun b hb => by
        have hnP : ¬ ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i := fun ⟨p, hp, i, hi, e⟩ =>
          hT p i hi (Or.inr (Or.inr (Or.inl hp))) (by rw [← e, ← hks]; exact hb)
        have hns : ¬ SlotWordA (cslotAddrA cte) b := fun h => vo.os b (Or.inr hb) (slotWord_inOS hO hx h)
        exact (wS.mem_eq (vo.al b (Or.inr hb)) hns).trans (wU.mem_eq (vo.al b (Or.inr hb)) hnP)
      have vsT := VsTyR.zeroStepA hk3 hAsK (hzG _ vo.al vo.os) J1.sys.ent.vs
      have osk3 : OSKeep st OS s2 s3 :=
        osKeep_ofA hO fun w' hw' hin => w2.mem_eq hw' (fun hp => vr.os w' (Psp w' hp) hin)
      obtain ⟨hcx', hco⟩ := capA_setCapA hO hx hEnc hs2
      have capE3 : ∀ u ∈ OS, capA st s3 u = capA st s2 u := fun u hu => osk3.capA hu
      have hbk : ∀ u ∈ OS, ∀ c, capA st s3 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
          capA st s1 u = c := fun u hu c hc hn => by
        by_cases e : u = cslotAddrA cte
        · subst e
          rw [capE3 _ hx, hcx] at hc
          exact absurd hc.symm (hn _ _ _ _ _ _ _ _)
        · rw [capE3 u hu, hco u hu e] at hc
          exact hc
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s1 u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact .frame ..
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st s1 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s1 (ibWordA t) := fun t ht =>
        fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      have HS2 : VsSpecA σ2 σ3 := (VsSpecA.of_unQ UQ).setCapCommA hσ2 hσ3
      have offT : ∀ b, (∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i) → ∀ t ∈ Z.T,
          b.val < t.val ∨ t.val + 4096 ≤ b.val := fun b hb t ht => by
        have hth : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
        have := (q.omega b (vr.om b (Psp b hb))).2.1 t hth
        omega
      have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
          L.mem s3 (wa t K) = L.mem s2 (wa t K) := by
        intro t ht K hK' h8
        have hta := J1.sr.core.tcbs t ht
        have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
        refine w2.mem_eq (field_aligned hta (by omega) h8) (fun h => ?_)
        have := offT _ h t ht
        omega
      have hib : ∀ t ∈ Z.T, IbSame (L := L) s2 s3 t := fun t ht => by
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
      have hsp : ∀ q', SchedPageA st Z OS s3 q' → SchedPageA st Z OS s1 q' := fun q' h => SchedPageA.backA hbk h
      refine ⟨s3, a', σ3, Z.hw, fun b => ∃ p ∈ Z.S1, ∃ i : U64, i.val < 512 ∧ b = peAF p i, Ac',
        ⟨w2, fun Pt'' Ub'' vr'' link'' b ⟨p, hp, i, hi, e⟩ => by rw [e]; exact vsW_pageA link'' (Or.inr (Or.inl hp)) hi,
          fun b ⟨p, hp, i, hi, e⟩ hbuf => J1.bufOff.page b hbuf p (Or.inr (Or.inl hp))
            (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega)
            (by rw [e]; rfl),
          HS2, ?_, ?_, J3', ⟨⟨J1.sys.ent.heap, hbx, hO, hus, vsT.1, by rw [hk3]; exact J1.sys.ent.ksw⟩, hsl⟩,
          UtVsOkA.zeroStepA hk3 vsT.2 J1.vsOk, bufVs_subA J1.bufVs hk3 vsT.2,
          W7.inv_of_capw J1.sq (wU.trans wS) hBw, ac'.case.po,
          ?_, ?_, ?_, ?_, hj7, hsy⟩, hdec', hperf', rfl⟩
      · rw [setCap_archA hσ3, setCap_archA hσ2]; exact UQ.1.asidTable
      · intro p dv pg h
        have h1 : (stUpdA σ σ.curThread x .restart).kheap p = some (.archObj (.dataPage dv pg)) :=
          HSs.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
        have h2 : σu.kheap p = some (.archObj (.dataPage dv pg)) := by
          rcases UQ.2 p with e | ⟨t0, t0', a0, -⟩
          · exact e.trans h1
          · rw [h1] at a0
            have h3 := Option.some.inj a0
            injection h3 with h3
            cases h3
        exact HSu.keep h2 (fun _ _ e => by cases e) (fun _ e => by cases e)
      · exact BufCover.vsA (BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st (fun t ht => (J1.j.1.thT t).2 ht)
          HSs ib (fun t ht => hMs2 _ (sbS t ht))) HS2 hib
      · exact BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
          by_cases e1 : sbWordA t = cslotAddrA cte
          · rw [e1, capE3 _ hx, hcx] at h; cases h; rfl
          · rw [capE3 _ (sbS t ht), hco _ (sbS t ht) e1] at h
            have hn := J1.bufNative t ht
            rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
            exact hn)
      · exact UnmPtSpecA.ofFrUnmMA (Pt := Pt) hbk
          (fun q' hq i hi => hzG Pt vr.al vr.os _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
            by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
          link hk3 hcpu3 UQ.2.toX (fun q' ao h => HSu.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)) J1.unmPt
      · exact ⟨J1.bufOff.os, fun b hb => by rw [hk3]; exact J1.bufOff.vs b hb,
          fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepM fun u hu => by rw [capE3 u hu]; exact hMs2 u hu⟩)
  obtain ⟨s2, σ2, s3, a3, σ3, hw, P, Ac', hs2, hσk, HSsk, HSvk, HSc, wT, Jf, hdec, hperf, hhw⟩ := main
  subst hhw
  exact ⟨x, s3, a3, σ3, Ac', hk, hset, hdec, hperf, Jf,
    (Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσk).2.2).trans (Sched.BodyKeepA.ofVs HSvk)⟩

end

end

end Fl4ProofsA64.P3
