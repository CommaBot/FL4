/-
P3 (AArch64, delete hooks): **FL4's `delete_asid` at the joint relation** (`vspace.rs` `delete_asid`: the flush of the
root's kind, the pool entry cleared, `set_vm_root` of the current thread) against l4v `delete_asid`.

* `delPoolWord_offA` / `pool_write_jointA`: `P3/VsAssignA`'s `JEntA.poolWord_offA` / `assign_write_jointA` with the
  decode-site `RsSiteA` replaced by its only used part, the slot coverage `hsub` (copied: a deletion's current thread
  need not be runnable);
* `JAtZAX.of_vmA` / `JAtZAX.of_hwA`: the relation across `VmA` (`set_vm_root`'s spec side) and a new hardware root;
* **`delete_asid_jA`**: either nothing happens on both sides, or one pool entry is cleared and the spec's pool entry
  removed (up to `VmA`), with `JAtZAX` after at some hardware root.

Hypotheses: `hsplit` (the entry naming the root's object is the root's own tagged word: the kinds are apart), `hcur`
(the current thread is a TCB). [P] `ArchKeepsA`, `DelArchA`, `P0.ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.VsAssignA
import Fl4ProofsA64.P3.VsUniqClearA
import Fl4ProofsA64.P3.DelAsidSpecA
import Fl4ProofsA64.P3.DelRecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Frame
open Fl4ProofsA64.P1.W7.R.ST
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- P1 placement, the heap relation, and the VCPU frame place a pool word off the non-VSpace footprint. -/
theorem delPoolWord_offA (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {p i : U64} (hp : p ∈ Z.Pp) (hi : i.val < 512)
    (w : PoolW st H Z.Cs OS s (peAF p i)) :
    ¬ FootA (L := L) { extZA Z with Pp := ∅ } s (peAF p i) := by
  have hpf := E.ap.vs _ (.pool p i hp hi)
  have hfit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := E.ent.ksw
  have hKs (off : U64) (ho : off.val < 788736) : peAF p i ≠ wa (L.ksb s) off := by
    intro e
    have h := w.ks.2
    rw [e, wadd_val (by omega)] at h
    omega
  have hNode (c : U64) (hc : c ∈ Z.Cs) (off : U64) (ho : off.val < 4288) :
      peAF p i ≠ L.nodeAt s c off := by
    intro e
    have h := w.ks.1 c hc
    rw [e, nodeAt_val (E.sq.nodes c hc) ho] at h
    omega
  have hTcb (t : U64) (ht : t ∈ Z.T) (off : U64) (ho : off.val < 4096) : peAF p i ≠ wa t off := by
    rw [← E.tcbs] at ht
    intro e
    have h := hpf.2 t ht
    have hf := (E.sq.tcbs t ht).fits
    simp only [Nat.reducePow] at hf
    rw [e, wadd_val (by omega)] at h
    omega
  have hSc (c : U64) (hc : c ∈ Z.C) (off : U64) (ho : off.val < 128) : peAF p i ≠ wa c off := by
    rw [← E.scs] at hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨q, z, hq, hle, hpg⟩ := E.ptH p (Or.inl hp)
    have hne : q ≠ c := fun e => by rw [e, hb] at hq; cases hq
    have hdis := E.ent.heap.disj q _ c _ hq hb hne
    have hqfit := E.ent.heap.fits q _ hq
    have hcfit := E.ent.heap.fits c _ hb
    have hs : 128 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (E.ent.heap.scmin c _ hb)
    simp only [HKind.bits] at hdis hqfit hcfit
    intro e
    have hv := congrArg UScalar.val e
    rw [peAF_valA (by omega) hi, wadd_val (by omega)] at hv
    omega
  have hSlot (y : U64) (hy : SlotWA Z.th y) (off : U64) (ho : off.val < 32) : peAF p i ≠ wa y off := by
    have hy0 : IsSlotA Z.th y := by
      rcases hy with hy | ⟨q, r, hq, idx, hl, rfl⟩
      · exact hy
      · have hab : AbsSlotA Z.th (specPtr q, idx) := ⟨q, rfl, Or.inl (by rw [hl]; exact hq)⟩
        exact hab.isSlot E.j.1.place
    obtain ⟨q, k, j, hq, hSize, hv, _⟩ := slotW_valA E.j.1.place hy
    have hf := E.j.1.place.fit q k hq
    intro e
    exact w.os y (hsub y hy0) (by rw [e, wadd_val (by omega)]; omega)
  intro h
  generalize heq : peAF p i = waddr at h
  cases h with
  | slot y _ hy he =>
    rw [← heq] at he
    rcases he with e | e | e | e
    · have hh := hSlot y hy 0#u64 (by decide)
      exact hh (e.trans (by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp))
    · exact hSlot y hy 8#u64 (by decide) e
    · exact hSlot y hy 16#u64 (by decide) e
    · exact hSlot y hy 24#u64 (by decide) e
  | nslot b h =>
    cases h with
    | node c _ hc he =>
      rw [← heq] at he
      rcases he with h | h | h | h
      · exact hNode c hc _ (by simp [layout.node.CUR_THREAD]) h
      · exact hNode c hc _ (by simp [layout.node.IDLE_THREAD]) h
      · exact hNode c hc _ (by simp [layout.node.CUR_SC]) h
      · exact hNode c hc _ (by simp [layout.node.IDLE_SC]) h
    | cur _ he =>
      rw [← heq] at he
      rcases he with h | h
      · exact hNode _ E.sq.cur _ (by simp [layout.node.SCHED_ACTION]) h
      · exact hNode _ E.sq.cur _ (by simp [layout.node.CUR_TIME]) h
    | tcb t _ ht he =>
      rw [← heq] at he
      rcases he with h | h | h | h | h
      · rw [stA_eq] at h; exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
    | sc c hc => exact hSc c hc 24#u64 (by decide) heq
    | vcpu v _ hv he =>
      rw [← heq] at he
      apply E.vsVc _ (.pool p i hp hi)
      rcases he with e | e
      · exact ⟨v, hv, 0#u64, by decide, by decide, e.trans (by
          apply UScalar.eq_of_val_eq; rw [wa_valm]; simp)⟩
      · exact ⟨v, hv, 24#u64, by decide, by decide, e⟩
    | irq j hj =>
      have e := irqWordA_val (kb := L.ksb s) hfit hj
      have h := w.ks.2
      rw [heq, e] at h
      omega
    | cur2 _ he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hNode _ E.sq.cur _ (by simp [layout.node.CONSUMED]) e
      · exact hNode _ E.sq.cur _ (by simp [layout.node.REPROGRAM]) e
    | glob _ he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hKs 8#u64 (by decide) e
      · exact hKs 16#u64 (by decide) e
    | tcb2 t _ ht he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hTcb t ht _ (by decide) e
      · exact hTcb t ht _ (by decide) e
    | sc2 c hc => exact hSc c hc 72#u64 (by decide) heq
    | vs _ he =>
      cases he with
      | asid j hj => exact E.vsLeafA.2.2 p hp i hi (by rw [heq]; exact atAF_asWA hj)
      | pool q _ hq _ => exact Set.notMem_empty q hq
      | pt q _ hq _ => exact Set.notMem_empty q hq
      | high q _ hq _ => exact Set.notMem_empty q hq
    | ext _ he => exact extFoot_emptyE he


/-- The physical and abstract pool writes preserve the joint relation and the existing CDT. -/
theorem pool_write_jointA (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J : JAtZAX (L := L) AR Z s2 a σ2 m) (hks : L.ksb s2 = L.ksb s) (hc : L.cpu s2 = L.cpu s)
    {p i word : U64} (hp : p ∈ Z.Pp) (hi : i.val < 512) (w : PoolW st H Z.Cs OS s (peAF p i))
    {f : Fl4SpecA64.AsidPool} (hk : σ2.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hkind : EntKindA Z.S1 Z.Lv Z.X Z.Y word)
    (hzero : L.mem s2 (atAF (L.ksb s2) 0#u64) = p → i ≠ 0#u64)
    (hunmVs : (tagA word = 0 → word ≠ 0#u64 →
        ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (untagA word) j)) 0 = false) ∧
        ∀ t, σ2.kheap (specPtr (untagA word)) = some (.archObj (.pageTable t)) →
          ∀ j : U64, j.val < 512 → Fl4SpecA64.ptApply t j.bv = .invalidPTE)) ∧
      (tagA word = 2 →
        ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (wa (untagA word) 4096#u64) j)) 0 = false) ∧
        ∀ l1, σ2.kheap (specPtr (untagA word)) = some (.archObj (.ext (.highVSpace l1))) →
          ∀ j : Fin 512, l1 j = .invalidPTE)))
    (hunmS2 : tagA word = 1 →
      ((∀ j : U64, j.val < 1024 → dBitA (L.mem s2 (peAF (untagA word) j)) 0 = false) ∧
      ∀ es, σ2.kheap (specPtr (untagA word)) = some (.archObj (.ext (.stage2Root es))) →
        ∀ j : Fin 1024, es j = .invalidPTE))
    (hw0 : word = 0#u64) :
    let σ3 := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))
    let s3 := L.wr s2 (peAF p i) word
    JAtZAX (L := L) AR Z s3 a σ3 m ∧ OSKeep st OS s2 s3 ∧ TyKeepA σ2 σ3 := by
  dsimp only
  have hOff := delPoolWord_offA E hsub hp hi w
  have hall := FootA.aligned J.1 (fun c hc' off ho hal => by
    rw [nodeAt_ksb hks]; exact bxi_nodes E.ent.bxi c hc' off ho hal) E.scAl E.ap.vcAl
  have hmem : ∀ b, Aligned b → b ≠ peAF p i → L.mem (L.wr s2 (peAF p i) word) b = L.mem s2 b :=
    fun b hb hn => mem_wr_ne' w.al hb hn.symm
  have Hm : SameA (L := L) { extZA Z with Pp := ∅ } s2 (L.wr s2 (peAF p i) word) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb => hmem b (hall b
      (FootA.monoA (Z := { extZA Z with Pp := ∅ }) (Z' := Z) rfl rfl
        (fun _ e => e) (fun _ e => e) (fun _ e => e)
        (fun _ e => (Set.notMem_empty _ e).elim) (fun _ e => (Set.notMem_empty _ e).elim)
        (fun _ e => (Set.notMem_empty _ e).elim) (fun _ e => (Set.notMem_empty _ e).elim)
        (fun _ e => (Set.notMem_empty _ e).elim) hb)) (fun e =>
      hOff (e ▸ hb.of_ksA hks.symm hc.symm))⟩
  have hn : ¬ AsW (L.ksb s2) (peAF p i) := by rw [hks]; exact E.vsLeafA.2.2 p hp i hi
  have hVR := J.1.vs.of_storePoolA hp hi hk hkind hzero J.1.ext.ypp hn
    (fun b hb => hmem b (hall b (.nslot b (.vs b hb)))) (L.mem_wr_same w.al) hunmVs
  have pal := Nat.mod_eq_zero_of_dvd (J.1.vs.pal p hp)
  have hExt (b : U64) (hb : ExtFootE Z.X Z.Y Z.T2 b) : b ≠ peAF p i := by
    obtain ⟨q, j, hj, rfl, hq, htype⟩ := hb.pgE J.1.ext J.1.vs.yal
    intro h
    have e := (peAF_injA (Nat.mod_eq_zero_of_dvd hq) pal hj hi h).1
    subst q
    rcases htype with hq' | hq'
    · exact (J.1.ext.pgd p hq').1 (Or.inl hp)
    · exact J.1.ext.ypg p hq' (Or.inl hp)
  have hkh (q : Fl4SpecA64.ObjRef) (hq : q ≠ specPtr p) :
      (poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))).kheap q = σ2.kheap q := by
    simp [poolSetA, setObjA, Function.update_of_ne hq]
  have hnot (q : Fl4SpecA64.ObjRef) {o : Fl4SpecA64.KernelObject} (hq : σ2.kheap q = some o)
      (hn' : o ≠ .archObj (.asidPool f)) : q ≠ specPtr p :=
    fun e => hn' (Option.some.inj (hq.symm.trans (e ▸ hk)))
  have hER := J.1.ext.of_storePoolE (Lv := Z.Lv) (i := i) hp hk hkind
    (fun b hb => hmem b (hall b (.nslot b (.ext b hb))) (hExt b hb)) hunmS2
  have hVU := VsUniqA.of_clearPool (mem' := L.mem (L.wr s2 (peAF p i) word))
    (σ' := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)))
    J.1.vsu J.1.vs J.1.ext hp hi hk (J.1.vs.pool_offA J.1.ext.ypp hp hi hn)
    (fun b hb hne => hmem b (hall b (.nslot b (.vs b hb))) hne)
    (fun b hb => hmem b (hall b (.nslot b (.ext b hb))) (hExt b hb))
    ((L.mem_wr_same w.al).trans hw0) (by subst hw0; simp [poolSetA, setObjA, poolEntA])
    (fun q hq => poolSetA_get hq) rfl (fun y hy => Hm.cap (Or.inl hy))
  refine ⟨J.of_sameVsA (σ' := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)))
      (P0 := ∅) Hm (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl)
      (fun q r hq => ?_) (fun q hq => ?_) (fun t ht => ?_) (fun c hc' => ?_) (fun v hv => ?_)
      rfl rfl (fun q v h => ?_) (fun q es h => ?_) (fun q l1 h => ?_)
      (fun _ h1 h2 => ⟨h1, h2⟩) (by rw [L.ksb_wr]; exact hVR) hER (by rw [L.ksb_wr]; exact hVU),
    osKeep_tabWriteA E.ent.os (fun ⟨y, hy, ho⟩ => w.os y hy ho) hmem,
    TyKeepA.upd hk (fun _ _ e => by cases e) (fun _ e => by cases e)⟩
  · obtain ⟨cs, he, _, _⟩ := J.1.st.cnode q r hq
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _⟩ := J.1.st.tcb q hq
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _, _⟩ := J.1.sch.tcb t ht
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, n, he, _⟩ := J.1.sch.sc c hc'
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _, _⟩ := J.2.1.obj v hv
    exact hkh _ (hnot _ he (by intro e; cases e))
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · rwa [hkh q e] at h
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · exact J.2.2.1.back q es (by rwa [hkh q e] at h)
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · exact J.2.2.2.back q l1 (by rwa [hkh q e] at h)


theorem JAtZAX.of_vmA (J : JAtZAX (L := L) AR Z s a σ m) {σ' : Fl4SpecA64.State Unit} (h : VmA σ σ') :
    JAtZAX (L := L) AR Z s a σ' m := by
  obtain ⟨mr, am, vt, nv, rfl⟩ := h
  exact J.of_spec { toSpecGlobA := (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl), kh := fun _ _ => rfl, ext := fun _ _ e _ => e,
                    cdt := rfl, orig := rfl }

theorem JAtZAX.of_hwA (J : JAtZAX (L := L) AR Z s a σ m) {a' : A} {hw : HwRootA} (h : AR a' hw) :
    JAtZAX (L := L) AR { Z with hw := hw } s a' σ m :=
  ⟨{ J.1 with ar := h, rest := { J.1.rest with } }, { J.2.1 with }, { J.2.2.1 with }, { J.2.2.2 with }⟩

theorem updKSc_selfA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.KernelObject}
    (h : σ.kheap q = some o) : Sched.updKSc σ q o = σ := by
  unfold Sched.updKSc
  have : Function.update σ.kheap q (some o) = σ.kheap := by
    funext p
    by_cases e : p = q
    · subst e; simp [h]
    · simp [e]
  rw [this]

/-- **`delete_asid` at the joint relation** (module docstring). -/
theorem delete_asid_jA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (K : ArchKeepsA ar AR) {Clock : A → Fl4SpecA64.MachineState → Prop} (D : DelArchA st ar AR Clock)
    (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    {asid root ptr : U64} (h16 : asid.val < 2 ^ 16) (hroot : untagA root = ptr)
    {x : Fl4SpecA64.Tcb} (hcur : σ.kheap σ.curThread = some (.tcb x))
    (hsplit : ∀ p ∈ Z.Pp, ActivePoolA (L.mem s) (L.ksb s) p → ∀ w, L.mem s (peAF p (asid &&& 511#u64)) = w →
      w ≠ 0#u64 → untagA w = ptr → w = root) :
    vspace.delete_asid st ar s a asid root ⦃ r => ∃ σ' hw,
      ((), σ') ∈ (Fl4SpecA64.deleteAsid (Z := Unit) (asidOfA asid) (specPtr ptr) σ).1 ∧
      JAtZAX (L := L) AR { Z with hw := hw } r.1 r.2 σ' m ∧
      ((r.1 = s ∧ σ' = σ) ∨ ∃ p ∈ Z.Pp, ActivePoolA (L.mem s) (L.ksb s) p ∧ ∃ f f', σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
        r.1 = L.wr s (peAF p (asid &&& 511#u64)) 0#u64 ∧
        VmA (Sched.updKSc σ (specPtr p) (.archObj (.asidPool
          f'))) σ') ⦄ := by
  have same : ∀ (hs : ((), σ) ∈ (Fl4SpecA64.deleteAsid (Z := Unit) (asidOfA asid) (specPtr ptr) σ).1),
      ∃ σ' hw, ((), σ') ∈ (Fl4SpecA64.deleteAsid (Z := Unit) (asidOfA asid) (specPtr ptr) σ).1 ∧
        JAtZAX (L := L) AR { Z with hw := hw } s a σ' m ∧
        ((s = s ∧ σ' = σ) ∨ ∃ p ∈ Z.Pp, ActivePoolA (L.mem s) (L.ksb s) p ∧ ∃ f f', σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
          s = L.wr s (peAF p (asid &&& 511#u64)) 0#u64 ∧
          VmA (Sched.updKSc σ (specPtr p) (.archObj (.asidPool
            f'))) σ') :=
    fun hs => ⟨σ, Z.hw, hs, E.j, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨i, ei, vi⟩ := shrA asid 9#u64 512 (by decide) rfl
  have hv127 : (i &&& 127#u64).val = asid.val / 512 := by
    rw [and_maskA i 7 _ rfl, vi]
    have e : (2 : Nat) ^ 7 = 128 := rfl
    rw [e]; omega
  have hlt : (i &&& 127#u64).val < 128 := by omega
  have ht := E.j.1.vs.table _ hlt
  rw [hv127, ← asidHi_eqA h16] at ht
  change Fl4SpecA64.poolForAsid (asidOfA asid) σ = _ at ht
  unfold vspace.delete_asid
  rw [asidLowA, ei, bind_ok, asid_table_eq, bind_ok]
  obtain ⟨pool, hpool⟩ : ∃ p, L.mem s (atAF (L.ksb s) (i &&& 127#u64)) = p := ⟨_, rfl⟩
  have hP0 := E.j.1.vs.tmem _ hlt
  rw [hpool] at ht hP0 ⊢
  by_cases hp0 : pool = 0#u64
  · rw [if_pos hp0, WP.spec_ok]
    rw [hp0, optPtrA_zero] at ht
    exact same (deleteAsid_noneA ht)
  rw [if_neg hp0]
  rw [optPtrA_ne hp0] at ht
  have hP : pool ∈ Z.Pp := hP0 hp0
  have hactP : ActivePoolA (L.mem s) (L.ksb s) pool := ⟨hp0, i &&& 127#u64, hlt, hpool⟩
  obtain ⟨f, hk, hf⟩ := E.j.1.vs.pool pool hP
  have hlov : (asid &&& 511#u64).val = asid.val % 512 := by
    rw [and_maskA asid 9 _ rfl]; rfl
  have hlo : (asid &&& 511#u64).val < 512 := by omega
  have hbits : Fl4SpecA64.asidLowBitsOf (asidOfA asid) = BitVec.ofNat 9 (asid &&& 511#u64).val := by
    apply BitVec.eq_of_toNat_eq
    rw [hlov]
    simp [Fl4SpecA64.asidLowBitsOf, Fl4SpecA64.ucast, asidOfA, Fl4SpecA64.asidLowLen, Fl4SpecA64.asidLowBits,
      Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen]
  have hent := hf hactP _ hlo
  rw [← hbits] at hent
  simp only [lift, bind_ok, L.read_eq]
  change (if L.mem s (peAF pool (asid &&& 511#u64)) = root then _ else _) ⦃ _ => _ ⦄
  by_cases hw : L.mem s (peAF pool (asid &&& 511#u64)) = root
  swap
  · rw [if_neg hw, WP.spec_ok]
    refine same (deleteAsid_otherA ht hk fun he => hw ?_)
    rw [hent] at he
    unfold poolEntA at he
    split at he
    · cases he
    · rename_i hne
      injection he with he; injection he with he
      exact hsplit pool hP hactP _ rfl hne (specPtr_inj he)
  rw [if_pos hw]
  have hflush : ∀ fa : Result A,
      (fa = ar.invalidate_stage2_vmid a asid ∨ (∃ y, fa = ar.invalidate_high_vspace a y) ∨
        fa = ar.invalidate_asid a asid) → fa ⦃ a1 => AR a1 Z.hw ⦄ := by
    rintro fa (rfl | ⟨y, rfl⟩ | rfl)
    · exact K.invS2Vmid a _ asid E.j.1.ar
    · exact K.invHiVs a _ y E.j.1.ar
    · exact K.invAsid a _ asid E.j.1.ar
  refine WP.spec_bind (Pₘ := fun a1 => AR a1 Z.hw) ?_ fun a1 ha1 => ?_
  · split
    · exact hflush _ (Or.inl rfl)
    · split
      · exact hflush _ (Or.inr (Or.inl ⟨_, rfl⟩))
      · exact hflush _ (Or.inr (Or.inr rfl))
  have hW : PoolW st H Z.Cs OS s (peAF pool (asid &&& 511#u64)) := by
    have h := E.poolOff (i &&& 127#u64)
    rw [asid_table_eq, WP.spec_ok] at h
    have e : (i &&& 127#u64) &&& 127#u64 = i &&& 127#u64 :=
      UScalar.eq_of_val_eq (by rw [and_maskA _ 7 _ rfl]; exact Nat.mod_eq_of_lt hlt)
    rw [e, hpool] at h
    exact h hp0 asid
  by_cases hr0 : root = 0#u64
  · -- the entry already holds 0: FL4 writes 0 again, l4v's `delete_asid` finds another entry
    have hmem0 : L.mem s (peAF pool (asid &&& 511#u64)) = 0#u64 := hw.trans hr0
    refine WP.spec_bind (L.write_spec s _ 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (sched.cur_thread.spec _) fun ct _ => ?_
    refine WP.spec_mono (WP.spec_and (vspace.set_vm_root.same hA _ a1 ct) (D.vmRoot _ a1 _ ct ha1)) ?_
    rintro r ⟨hs, hw', har⟩
    have hall := FootA.aligned E.j.1 (fun c hc' off ho hal => bxi_nodes E.ent.bxi c hc' off ho hal) E.scAl E.ap.vcAl
    have J0 : JAtZAX (L := L) AR Z (L.wr s (peAF pool (asid &&& 511#u64)) 0#u64) a σ m :=
      E.j.of_mem ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb => by
        by_cases e : b = peAF pool (asid &&& 511#u64)
        · subst e; rw [L.mem_wr_same hW.al, hmem0]
        · exact mem_wr_ne' hW.al (hall b hb) (Ne.symm e)⟩
    refine ⟨σ, hw', deleteAsid_otherA ht hk (fun he => ?_), ?_,
      Or.inr ⟨pool, hP, hactP, f, f, hk, hs, ?_⟩⟩
    · rw [hent, hmem0, poolEntA_zero] at he; cases he
    · rw [hs]; exact J0.of_hwA har
    · rw [updKSc_selfA hk]; exact vmA_refl σ
  have hzero : L.mem s (atAF (L.ksb s) 0#u64) = pool → (asid &&& 511#u64) ≠ 0#u64 := by
    intro h0 hl
    have h := E.j.1.vs.asid0 (by rw [h0]; exact hp0)
    rw [h0] at h
    rw [hl] at hw
    exact hr0 (hw.symm.trans h)
  have J := pool_write_jointA E hsub (s2 := s) (σ2 := σ) E.j rfl rfl (p := pool) (i := asid &&& 511#u64)
    (word := 0#u64) hP hlo hW hk (Or.inl rfl) hzero
    ⟨fun _ h => (h rfl).elim, fun h => by simp [tagA] at h⟩ (fun h => by simp [tagA] at h) rfl
  dsimp only at J
  obtain ⟨J, -, -⟩ := J
  rw [poolEntA_zero, ← hbits] at J
  refine WP.spec_bind (L.write_spec s _ 0#u64) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (sched.cur_thread.spec _) fun ct _ => ?_
  refine WP.spec_mono (WP.spec_and (vspace.set_vm_root.same hA _ a1 ct) (D.vmRoot _ a1 _ ct ha1)) ?_
  rintro r ⟨hs, hw', har⟩
  obtain ⟨σ', hmem, hvm⟩ := deleteAsid_hitA (pt := specPtr ptr) ht hk
    (by rw [hent, hw]; unfold poolEntA; rw [if_neg hr0, hroot]) hcur
  refine ⟨σ', hw', hmem, ?_, Or.inr ⟨pool, hP, hactP, f, _, hk, hs, hvm⟩⟩
  rw [hs]
  exact (J.of_vmA hvm).of_hwA har

end Frame

end

end Fl4ProofsA64.P3
