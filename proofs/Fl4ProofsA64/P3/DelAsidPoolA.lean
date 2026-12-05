/-
P3 (AArch64, delete hooks): **the joint relation across clearing one ASID-table word** (`vspace.set_asid_table s i 0`,
the table entry `i` removed on the spec side: `dropPoolA`), and **FL4's `delete_asid_pool` at the joint relation**.

* `AtOffA`: the ASID-table word `atAF ksb i` is off every non-VSpace footprint word (the nodes, IRQ words, globals,
  TCBs, SCs, slots, VCPU words) and off every pool / table / window / Stage-2 word (`OffAsE`, window words
  `hYAs`): the placement facts `JAtZAX.of_sameVsA` cannot use, because every footprint contains the ASID words;
* `VsRelA.of_clearA` / `ExtVsRelA.of_clearA`: both relations across the removal (reachability only shrinks);
* **`JAtZAX.of_tabClearA`**: `JAtZAX` at the same ghosts after the write of `0` and `dropPoolA`;
* **`delete_asid_pool_jA`**: nothing happens on both sides, or the installed pool's table entry is cleared (up to
  `VmA`) with `JAtZAX` after at some hardware root.

Hypotheses: `hsub` (slots are in `OS`), `hT` / `hYAs` (VS / Stage-2 / window pages are off the ASID-table block, as
the VS tops). [P] `ArchKeepsA`, `DelArchA`, `P0.ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.DelAsidA
import Fl4ProofsA64.P3.ScSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Clear
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The ASID-table word `i` is off every other footprint word** (module docstring). -/
structure AtOffA (Z : XSetsA) (s : S) (i : U64) : Prop where
  node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → L.nodeAt s c o ≠ atAF (L.ksb s) i
  irq : ∀ k : U64, k.val < 5376 → irqWordA (L.ksb s) k ≠ atAF (L.ksb s) i
  glob : ∀ o : U64, o.val < 772352 → wa (L.ksb s) o ≠ atAF (L.ksb s) i
  tcb : ∀ t ∈ Z.T, ∀ w : U64, t.val ≤ w.val → w.val < t.val + 4096 → w ≠ atAF (L.ksb s) i
  sc : ∀ c ∈ Z.C, ∀ w : U64, c.val ≤ w.val → w.val < c.val + 128 → w ≠ atAF (L.ksb s) i
  slot : ∀ y, SlotWA Z.th y → ∀ o : U64, o.val < 32 → wa y o ≠ atAF (L.ksb s) i
  vcpu : ∀ v ∈ Z.V, v ≠ atAF (L.ksb s) i ∧ wa v 24#u64 ≠ atAF (L.ksb s) i
  pg : ∀ q j : U64, j.val < 512 → (q ∈ S2PgE Z.X Z.T2 ∨ q ∈ VsPtA Z.Pp Z.S1 Z.Y) → peAF q j ≠ atAF (L.ksb s) i
  extW : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → b ≠ atAF (L.ksb s) i

theorem atOffA (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j)) {i : U64} (hi : i.val < 128) :
    AtOffA (L := L) Z s i := by
  have hksFit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := E.j.1.ksFit
  have hAtVal := atAF_valA hksFit hi
  have hAsI : AsW (L.ksb s) (atAF (L.ksb s) i) := atAF_asWA hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc o ho e
    obtain ⟨n, _, hn128, hcs⟩ := E.j.1.csN
    have hcLt : c.val < 128 := by have := (hcs c).1 hc; omega
    have hnv := Fl4ProofsA64.P3.Sched.nodeAt_valSc hksFit hcLt ho (s := s)
    have hev := congrArg UScalar.val e
    rw [hnv, hAtVal] at hev
    omega
  · intro k hk e
    have hv := irqWordA_val hksFit hk
    have hev := congrArg UScalar.val e
    rw [hv, hAtVal] at hev
    omega
  · intro o ho e
    have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
    have hev := congrArg UScalar.val e
    rw [hv, hAtVal] at hev
    omega
  · intro t ht w h1 h2 e
    have hht : t ∈ H.tcbs := E.tcbs.symm ▸ ht
    have hk := E.ko.1 t .tcb hht (fun _ h => by cases h)
    simp [HKind.bits] at hk
    have hev := congrArg UScalar.val e
    rw [hAtVal] at hev
    omega
  · intro c hc w h1 h2 e
    obtain ⟨z, hz⟩ : c ∈ H.scs := E.scs.symm ▸ hc
    have hk := E.ko.1 c (.sc z) hz (fun _ h => by cases h)
    have hb7 := E.ent.heap.scmin c z hz
    have : 128 ≤ 2 ^ z := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hb7
    simp [HKind.bits] at hk
    have hev := congrArg UScalar.val e
    rw [hAtVal] at hev
    omega
  · intro y hy o ho e
    have hy0 : IsSlotA Z.th y := by
      rcases hy with hy | ⟨q, r, hq, idx, hl, rfl⟩
      · exact hy
      · have hab : AbsSlotA Z.th (specPtr q, idx) := ⟨q, rfl, Or.inl (by rw [hl]; exact hq)⟩
        exact hab.isSlot E.j.1.place
    obtain ⟨q, k, j, hq, hSize, hv, _⟩ := slotW_valA E.j.1.place hy
    have hf := E.j.1.place.fit q k hq
    have hyw : (wa y o).val = y.val + o.val := by
      rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
    have hev := congrArg UScalar.val e
    exact (E.ap.vs _ (.asid i hi)).1 ⟨y, hsub y hy0, by omega, by omega⟩
  · intro v hv
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have hwa0 : wa v 0#u64 = v := UScalar.eq_of_val_eq (by
        rw [wa_valP, show (0#u64 : U64).val = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by simpa using v.hBounds)])
      exact E.vsVc _ (.asid i hi) ⟨v, hv, 0#u64, by decide, by decide, by rw [hwa0]; exact e.symm⟩
    · exact E.vsVc _ (.asid i hi) ⟨v, hv, 24#u64, by decide, by decide, e.symm⟩
  · intro q j hj hq e
    exact hT q j hj hq (e ▸ hAsI)
  · intro b hb
    cases hb with
    | s2lo r j hr hj => intro e; exact hT r j hj (Or.inl (Or.inr ⟨r, hr, Or.inl rfl⟩)) (by rw [e]; exact hAsI)
    | s2hi r j hr hj =>
      intro e; exact hT (wa r 4096#u64) j hj (Or.inl (Or.inr ⟨r, hr, Or.inr rfl⟩)) (by rw [e]; exact hAsI)
    | s2pt t j ht hj => intro e; exact hT t j hj (Or.inl (Or.inl ht)) (by rw [e]; exact hAsI)
    | wl0 y hy => intro e; exact hYAs y hy 511#u64 (by decide) (by rw [e]; exact hAsI)
    | wlo y j hy hj => intro e; exact hYAs y hy j (by omega) (by rw [e]; exact hAsI)

/-- **`VsRelA` across removing the table entry `i`** (module docstring): the entry's word is `0`, the other
footprint words kept; reachability only shrinks. -/
theorem VsRelA.of_clearA {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem mem' : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {i : U64} (hi : i.val < 128)
    (hk : ksb.val + 788736 ≤ 2 ^ 64)
    (hmem : ∀ b, VsFootA Pp Tb Y ksb b → b ≠ atAF ksb i → mem' b = mem b)
    (h0 : mem' (atAF ksb i) = 0#u64)
    (hpg : ∀ q j : U64, j.val < 512 → (q ∈ Pp ∨ q ∈ Tb ∨ ∃ y ∈ Y, q = wa y 4096#u64) →
      peAF q j ≠ atAF ksb i) :
    VsRelA Pp Tb Lv X Y mem' ksb (dropPoolA σ (BitVec.ofNat 7 i.val)) := by
  have hneAt : ∀ j : U64, j.val < 128 → j ≠ i → atAF ksb j ≠ atAF ksb i := by
    intro j hj hne e
    have hv := congrArg UScalar.val e
    rw [atAF_valA hk hj, atAF_valA hk hi] at hv
    exact hne (UScalar.eq_of_val_eq (by omega))
  have hat : ∀ j : U64, j.val < 128 → j ≠ i → mem' (atAF ksb j) = mem (atAF ksb j) :=
    fun j hj hne => hmem _ (.asid j hj) (hneAt j hj hne)
  have hpl : ∀ p ∈ Pp, ∀ lo : U64, lo.val < 512 → mem' (peAF p lo) = mem (peAF p lo) :=
    fun p hp lo hlo => hmem _ (.pool p lo hp hlo) (hpg p lo hlo (Or.inl hp))
  have hActP : ∀ p, ActivePoolA mem' ksb p → ActivePoolA mem ksb p := by
    rintro p ⟨hpne, hj, hhj, htab⟩
    by_cases he : hj = i
    · rw [he, h0] at htab; exact absurd htab.symm hpne
    · exact ⟨hpne, hj, hhj, by rw [← hat hj hhj he]; exact htab⟩
  have hActR : ∀ asid raw, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw := by
    rintro asid raw ⟨hj, lo, hhj, hlo, ha', pool, hp, hpne, htab, hw, hrne⟩
    by_cases he : hj = i
    · rw [he, h0] at htab; exact absurd htab.symm hpne
    · exact ⟨hj, lo, hhj, hlo, ha', pool, hp, hpne, by rw [← hat hj hhj he]; exact htab,
        by rw [← hpl pool hp lo hlo]; exact hw, hrne⟩
  have hActH : ∀ y, ActiveHighRootA mem' ksb Pp y → ActiveHighRootA mem ksb Pp y := by
    rintro y ⟨asid, raw, ha, htag, hy⟩
    exact ⟨asid, raw, hActR asid raw ha, htag, hy⟩
  have hPath : ∀ {tag sh q}, VsPathA Pp Tb Y mem' ksb tag sh q → VsPathA Pp Tb Y mem ksb tag sh q := by
    intro tag sh q hp
    induction hp with
    | native ha htag htb => exact .native (hActR _ _ ha) htag htb
    | high ha htag hy => exact .high (hActR _ _ ha) htag hy
    | @child tag t j sh _ htY h12 hj h3 ih =>
      have hpe : mem' (peAF t j) = mem (peAF t j) := by
        rcases htY with ht | ⟨y, hy, rfl⟩
        · exact hmem _ (.pt t j ht hj) (hpg t j hj (Or.inr (Or.inl ht)))
        · exact hmem _ (.high y j hy hj) (hpg _ j hj (Or.inr (Or.inr ⟨y, hy, rfl⟩)))
      rw [hpe] at h3 ⊢
      exact .child ih htY h12 hj h3
  have hReach : ∀ q, VsReachA Pp Tb Y mem' ksb q → VsReachA Pp Tb Y mem ksb q := by
    rintro q ⟨tag, sh, htag, hp⟩
    exact ⟨tag, sh, htag, hPath hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, R.lv, R.al, R.pal, R.yal, R.ytb⟩
  · intro hj hhj
    by_cases he : hj = i
    · rw [he]
      simp only [dropPoolA, Function.update_self, h0, optPtrA_zero]
    · have hneBv : BitVec.ofNat 7 hj.val ≠ BitVec.ofNat 7 i.val := fun e => he (UScalar.eq_of_val_eq (by
        have h1 := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1))
      simp only [dropPoolA, Function.update_of_ne hneBv]
      rw [hat hj hhj he]
      exact R.table hj hhj
  · intro hj hhj hne
    by_cases he : hj = i
    · rw [he] at hne; exact absurd h0 hne
    · rw [hat hj hhj he] at hne ⊢
      exact R.tmem hj hhj hne
  · intro p hp
    obtain ⟨f, hkf, hf⟩ := R.pool p hp
    exact ⟨f, hkf, fun ha lo hlo => by rw [hpl p hp lo hlo]; exact hf (hActP p ha) lo hlo⟩
  · intro p hp ha lo hlo
    rw [hpl p hp lo hlo]
    exact R.kind p hp (hActP p ha) lo hlo
  · intro hne
    by_cases h0i : i = 0#u64
    · rw [h0i] at h0; exact absurd h0 hne
    · have hne0 : (0#u64 : U64) ≠ i := Ne.symm h0i
      rw [hat 0#u64 (by decide) hne0] at hne ⊢
      have hp0 := R.tmem 0#u64 (by decide) hne
      rw [hpl _ hp0 0#u64 (by decide)]
      exact R.asid0 hne
  · intro p hp
    obtain ⟨t, hkt, hty, hpe⟩ := R.pt p hp
    exact ⟨t, hkt, hty, fun hr j hj => by
      rw [hmem _ (.pt p j hp hj) (hpg p j hj (Or.inr (Or.inl hp)))]
      exact hpe (hReach p hr) j hj⟩
  · intro y hy
    obtain ⟨l1, hkl, hpe⟩ := R.high y hy
    exact ⟨l1, hkl, fun ha j hj => by
      rw [hmem _ (.high y j hy hj) (hpg _ j hj (Or.inr (Or.inr ⟨y, hy, rfl⟩)))]
      exact hpe (hActH y ha) j hj⟩

/-- **`ExtVsRelA` across removing a table entry**: the Stage-2 words kept; reachability only shrinks. -/
theorem ExtVsRelA.of_clearA {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (hj : BitVec 7)
    (hmem : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (dropPoolA σ hj) := by
  have E1 := E.of_mem hmem
  have hact : ∀ r, ActiveS2RootA Pp X (dropPoolA σ hj) r → ActiveS2RootA Pp X σ r := by
    rintro r ⟨hr, asid, p, f, ha0, hp, htab, hkh, hf⟩
    by_cases he : Fl4SpecA64.asidHighBitsOf asid = hj
    · simp only [dropPoolA, he, Function.update_self] at htab
      cases htab
    · simp only [dropPoolA, Function.update_of_ne he] at htab
      exact ⟨hr, asid, p, f, ha0, hp, htab, hkh, hf⟩
  have hreach : ∀ q, S2ReachA Pp X T2 Sh2 mem' (dropPoolA σ hj) q → S2ReachA Pp X T2 Sh2 mem' σ q := by
    intro q hq
    induction hq with
    | root ha => exact .root (hact _ ha)
    | stepRoot ha hi h3 ht2 => exact .stepRoot (hact _ ha) hi h3 ht2
    | stepPt _ ht h12 hi h3 ht2 ih => exact .stepPt ih ht h12 hi h3 ht2
  refine ⟨fun r hr => ?_, fun t ht => ?_, E1.tsh, E1.wl0, E1.wlo, E1.xal, E1.tal, E1.pgd, E1.t2x, E1.ypg, E1.ypp⟩
  · obtain ⟨es, hk, he⟩ := E1.s2root r hr
    exact ⟨es, hk, fun ha => he (hact r ha)⟩
  · obtain ⟨pt, hk, hty, he⟩ := E1.s2pt t ht
    exact ⟨pt, hk, hty, fun hr => he (hreach t hr)⟩

/-- **`JAtZAX` across clearing the ASID-table word `i`** (module docstring): the word becomes `0`, the spec's
table entry is removed (`dropPoolA`), the ghosts are unchanged. -/
theorem JAtZAX.of_tabClearA (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j)) {i : U64} (hi : i.val < 128) :
    JAtZAX (L := L) AR Z (L.wr s (atAF (L.ksb s) i) 0#u64) a (dropPoolA σ (BitVec.ofNat 7 i.val)) m := by
  have A := atOffA E hsub hT hYAs hi
  have J := E.j
  obtain ⟨J0, V, X0, Y0⟩ := J
  have hal := FootA.aligned J0 (fun c hc' off ho hal => bxi_nodes E.ent.bxi c hc' off ho hal) E.scAl E.ap.vcAl
  have hAtAl : Aligned (atAF (L.ksb s) i) := hal _ (.nslot _ (.vs _ (.asid i hi)))
  set s' := L.wr s (atAF (L.ksb s) i) 0#u64 with hs'
  have hks : L.ksb s' = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu s' = L.cpu s := L.cpu_wr _ _ _
  have hksFit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J0.ksFit
  have hAt0 : L.mem s' (atAF (L.ksb s) i) = 0#u64 := L.mem_wr_same hAtAl
  have hfr : ∀ b, FootA (L := L) Z s b → b ≠ atAF (L.ksb s) i → L.mem s' b = L.mem s b :=
    fun b hb hne => mem_wr_ne' hAtAl (hal b hb) hne.symm
  have hfn : ∀ b, FootNA (L := L) Z s b → b ≠ atAF (L.ksb s) i → L.mem s' b = L.mem s b :=
    fun b hb hne => hfr b (.nslot b hb) hne
  have hwa0 : ∀ y : U64, wa y 0#u64 = y := fun y =>
    UScalar.eq_of_val_eq (by
      rw [wa_valP, show (0#u64 : U64).val = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by simpa using y.hBounds)])
  have hSl : ∀ y, SlotWA Z.th y → L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64) := by
    intro y hy
    refine ⟨hfr y (.slot y y hy (Or.inl rfl)) ?_, hfr _ (.slot y _ hy (Or.inr (Or.inl rfl))) (A.slot y hy 8#u64 (by decide)),
      hfr _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl)))) (A.slot y hy 16#u64 (by decide)),
      hfr _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl)))) (A.slot y hy 24#u64 (by decide))⟩
    have := A.slot y hy 0#u64 (by decide)
    rwa [hwa0] at this
  have hcap : ∀ y, SlotWA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨e1, e2, -, -⟩ := hSl y hy
    unfold capAtA; rw [e1, e2]
  have hrev : ∀ y, SlotWA Z.th y → revA (L.mem s') y = revA (L.mem s) y := fun y hy => by
    obtain ⟨-, -, -, e4⟩ := hSl y hy
    unfold revA; rw [e4]
  -- the node, current-core, TCB and SC words
  have hnode : ∀ c ∈ Z.Cs, ∀ o : U64,
      (o = layout.node.CUR_THREAD ∨ o = layout.node.IDLE_THREAD ∨ o = layout.node.CUR_SC ∨ o = layout.node.IDLE_SC) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := fun c hc o ho => by
    rw [nodeAt_ksb hks]
    have hoLt : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;>
        simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC]
    exact hfn _ (.node c _ hc (by rcases ho with rfl | rfl | rfl | rfl <;> simp)) (A.node c hc o hoLt)
  have hcur : ∀ o : U64,
      (o = layout.node.SCHED_ACTION ∨ o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨ o = layout.node.REPROGRAM) →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho => by
    rw [hcpu, nodeAt_ksb hks]
    have hoLt : o.val < 4288 := by
      rcases ho with rfl | rfl | rfl | rfl <;>
        simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME, layout.node.CONSUMED, layout.node.REPROGRAM]
    have hfnA : FootNA (L := L) Z s (L.nodeAt s (L.cpu s) o) := by
      rcases ho with rfl | rfl | rfl | rfl
      · exact .cur _ (Or.inl rfl)
      · exact .cur _ (Or.inr rfl)
      · exact .cur2 _ (Or.inl rfl)
      · exact .cur2 _ (Or.inr rfl)
    exact hfn _ hfnA (A.node _ J0.sch.cpuCs o hoLt)
  have htcb : ∀ t ∈ Z.T, ∀ w : U64, (w = stA t ∨ w = scA t ∨ w = affA t ∨ w = wa t 3664#u64 ∨ w = runVcpuA t ∨
      w = prioA t ∨ w = domA t) → L.mem s' w = L.mem s w := fun t ht w hw => by
    have hfit := E.j.1.place.fit t .tcb ((E.j.1.thT t).2 ht)
    have hwb : t.val ≤ w.val ∧ w.val < t.val + 4096 := by
      simp only [ObjKindA.size] at hfit
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hstLt : layout.tcb.STATE.val < 4096 := by simp [layout.tcb.STATE]
        rw [stA, wa_valP, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [scA, wa_valP, show (3464#u64 : U64).val = 3464 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [affA, wa_valP, show (3520#u64 : U64).val = 3520 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [wa_valP, show (3664#u64 : U64).val = 3664 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · unfold runVcpuA; rw [wa_valP, show (3672#u64 : U64).val = 3672 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [prioA, wa_valP, show (3448#u64 : U64).val = 3448 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [domA, wa_valP, show (3432#u64 : U64).val = 3432 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hfnA : FootNA (L := L) Z s w := by
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .tcb t _ ht (Or.inl rfl)
      · exact .tcb t _ ht (Or.inr (Or.inl rfl))
      · exact .tcb t _ ht (Or.inr (Or.inr (Or.inl rfl)))
      · exact .tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact .tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact .tcb2 t _ ht (Or.inl rfl)
      · exact .tcb2 t _ ht (Or.inr rfl)
    exact hfn w hfnA (A.tcb t ht w hwb.1 hwb.2)
  have hsc : ∀ c ∈ Z.C, L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) ∧
      L.mem s' (wa c 72#u64) = L.mem s (wa c 72#u64) := fun c hc => by
    obtain ⟨z, hz⟩ : c ∈ H.scs := E.scs.symm ▸ hc
    have hfit := E.ent.heap.fits c (.sc z) hz
    have hb7 := E.ent.heap.scmin c z hz
    have h128 : 128 ≤ 2 ^ z := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hb7
    simp only [HKind.bits] at hfit
    have hw24 : (wa c 24#u64).val = c.val + 24 := by
      rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hw72 : (wa c 72#u64).val = c.val + 72 := by
      rw [wa_valP, show (72#u64 : U64).val = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hfn _ (.sc c hc) (A.sc c hc _ (by omega) (by omega)),
      hfn _ (.sc2 c hc) (A.sc c hc _ (by omega) (by omega))⟩
  have hSch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' (dropPoolA σ (BitVec.ofNat 7 i.val)) m :=
    { core := by rw [hcpu]; exact J0.sch.core
      cpuCs := by rw [hcpu]; exact J0.sch.cpuCs
      curOfW := fun c hc => by rw [hnode c hc _ (Or.inl rfl)]; exact J0.sch.curOfW c hc
      curScOfW := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inr (Or.inl rfl)))]; exact J0.sch.curScOfW c hc
      cur := J0.sch.cur
      csc := J0.sch.csc
      idle := by
        unfold LawfulStore.idleW
        rw [hcpu, hnode _ J0.sch.cpuCs _ (Or.inr (Or.inl rfl))]
        exact J0.sch.idle
      idleOf := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inl rfl))]; exact J0.sch.idleOf c hc
      idleScOf := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inr (Or.inr rfl)))]; exact J0.sch.idleScOf c hc
      act := by unfold LawfulStore.actionW; rw [hcur _ (Or.inl rfl)]; exact J0.sch.act
      time := by unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcur _ (Or.inr (Or.inl rfl))]; exact J0.sch.time
      aff := fun t ht => by rw [htcb t ht _ (Or.inr (Or.inr (Or.inl rfl)))]; exact J0.sch.aff t ht
      affT := J0.sch.affT
      tcb := fun t ht => by
        rw [htcb t ht _ (Or.inl rfl), htcb t ht _ (Or.inr (Or.inl rfl))]
        exact J0.sch.tcb t ht
      sc := fun c hc => by rw [(hsc c hc).1]; exact J0.sch.sc c hc
      scOff := J0.sch.scOff }
  have hIrq : IrqRelA (L.mem s') (L.ksb s') (dropPoolA σ (BitVec.ofNat 7 i.val)) :=
    { st := fun k hk => by
        rw [hks, hfn _ (.irq k hk) (A.irq k hk)]
        exact J0.irq.st k hk
      node := fun k hk => by rw [hks]; exact J0.irq.node k hk
      nodeHi := fun k hk => by rw [hks]; exact J0.irq.nodeHi k hk }
  have hRest : SchedRestA (L := L) Z s' (dropPoolA σ (BitVec.ofNat 7 i.val)) m :=
    { rq := by rw [hcpu]; exact J0.rest.rq
      rqDom := J0.rest.rqDom
      rel := by rw [hcpu]; exact J0.rest.rel
      consumed := by rw [hcur _ (Or.inr (Or.inr (Or.inl rfl)))]; exact J0.rest.consumed
      repr := by rw [hcur _ (Or.inr (Or.inr (Or.inr rfl)))]; exact J0.rest.repr
      curDom := by
        rw [hks, hfn _ (.glob _ (Or.inl rfl)) (A.glob 8#u64 (by decide))]
        exact J0.rest.curDom
      domTime := by
        rw [hks, hfn _ (.glob _ (Or.inr rfl)) (A.glob 16#u64 (by decide))]
        exact J0.rest.domTime
      prio := fun t ht => by
        rw [htcb t ht _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          htcb t ht _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
        exact J0.rest.prio t ht
      scMem := fun t ht => by rw [htcb t ht _ (Or.inr (Or.inl rfl))]; exact J0.rest.scMem t ht
      refillMax := fun c hc => by rw [(hsc c hc).2]; exact J0.rest.refillMax c hc }
  have hSt : StateRelA Z.th (L.mem s') (dropPoolA σ (BitVec.ofNat 7 i.val)) := by
    refine ⟨fun p r hp => ?_, fun p hp => ?_⟩
    · obtain ⟨cs, h1, h2, h3⟩ := J0.st.cnode p r hp
      refine ⟨cs, h1, h2, fun idx hl => ?_⟩
      obtain ⟨ac, e, hr⟩ := h3 idx hl
      exact ⟨ac, e, by rw [hcap _ (Or.inr ⟨p, r, hp, idx, hl, rfl⟩)]; exact hr⟩
    · obtain ⟨x, h1, h2⟩ := J0.st.tcb p hp
      refine ⟨x, h1, fun j hj => ?_⟩
      obtain ⟨ac, e, hr⟩ := h2 j hj
      exact ⟨ac, e, by rw [hcap _ (Or.inl ⟨p, Or.inr ⟨hp, j, hj, rfl⟩⟩)]; exact hr⟩
  have hCdt : CdtRelA st Z.th s' (dropPoolA σ (BitVec.ofNat 7 i.val)) Z.G :=
    CdtRelA.mkA (treeA_of_mem J0.cdt.tree fun y hy => hSl y (Or.inl hy)) J0.cdt.cdt J0.cdt.cdt_slot
      (fun sl hs => by rw [hrev _ (absSlot_w hs)]; exact J0.cdt.orig sl hs) J0.cdt.par_slot J0.cdt.po
  have hVs : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') (dropPoolA σ (BitVec.ofNat 7 i.val)) := by
    rw [hks]
    exact J0.vs.of_clearA hi hksFit (fun b hb hne => hfr b (.nslot b (.vs b hb)) hne) hAt0
      (fun q j hj hq => A.pg q j hj (Or.inr hq))
  have hExt : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (dropPoolA σ (BitVec.ofNat 7 i.val)) :=
    J0.ext.of_clearA _ (fun b hb => hfn b (.ext b hb) (A.extW b hb))
  have J' : JAtZA (L := L) AR Z s' a (dropPoolA σ (BitVec.ofNat 7 i.val)) m :=
    { st := hSt
      cdt := hCdt
      sch := hSch
      ar := J0.ar
      place := by rw [hks]; exact J0.place
      irq := hIrq
      rest := hRest
      thT := J0.thT
      csN := J0.csN
      idleT := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inl rfl))]; exact J0.idleT c hc
      idleC := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inr (Or.inr rfl)))]; exact J0.idleC c hc
      curT := fun c hc => by rw [hnode c hc _ (Or.inl rfl)]; exact J0.curT c hc
      cscC := fun c hc => by rw [hnode c hc _ (Or.inr (Or.inr (Or.inl rfl)))]; exact J0.cscC c hc
      ksFit := by rw [hks]; exact J0.ksFit
      scOffD := J0.scOffD
      cv := fun y hy => by rw [hcap y (Or.inl hy)]; exact J0.cv y hy
      pml := fun y hy q mp asid e => by
        rw [hcap y (Or.inl hy)] at e
        exact J0.pml y hy q mp asid e
      vs := hVs
      ext := hExt
      vsu := by
        rw [hks]
        exact VsUniqA.of_clearTab (mem' := L.mem s') (σ' := dropPoolA σ (BitVec.ofNat 7 i.val)) J0.vsu J0.vs J0.ext hi
          hksFit (fun b hb hne => hfr b (.nslot b (.vs b hb)) hne) hAt0 (fun q j hj hq => A.pg q j hj (Or.inr hq))
          (fun b hb => hfn b (.ext b hb) (A.extW b hb))
          (fun k q h => by
            simp only [dropPoolA] at h
            by_cases e : k = BitVec.ofNat 7 i.val
            · rw [e, Function.update_self] at h; cases h
            · rwa [Function.update_of_ne e] at h)
          (fun q => rfl) (fun y hy => hcap y (Or.inl hy)) }
  refine ⟨J', ⟨fun v hv' => ?_, fun q x e => V.back q x e, fun t ht => ?_,
    fun y hy q e => V.cap y hy q (by rw [← hcap y (Or.inl hy)]; exact e)⟩,
    ⟨fun r hr => X0.obj r hr, fun q es e => X0.back q es e,
      fun y hy q l mp asid va e => X0.cap y hy q l mp asid va (by rw [← hcap y (Or.inl hy)]; exact e)⟩,
    ⟨fun r hr => Y0.obj r hr, fun q l1 e => Y0.back q l1 e,
      fun y hy q mp asid e => Y0.cap y hy q mp asid (by rw [← hcap y (Or.inl hy)]; exact e)⟩⟩
  · obtain ⟨x, e, h1, h2⟩ := V.obj v hv'
    obtain ⟨n0, n24⟩ := A.vcpu v hv'
    rw [hfn v (.vcpu v v hv' (Or.inl rfl)) n0, hfn _ (.vcpu v (wa v 24#u64) hv' (Or.inr rfl)) n24]
    exact ⟨x, e, h1, h2⟩
  · obtain ⟨x, e, h1, h2⟩ := V.tcb t ht
    rw [htcb t ht _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), htcb t ht _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    exact ⟨x, e, h1, h2⟩

/-- **The 512-entry flush loop keeps the arch relation** (`ArchKeepsA`; arch-only). -/
theorem delPool_loopA {ar : machine.Arch A} (K : ArchKeepsA ar AR) (hw : HwRootA) (s : S) (base pool : U64)
    (a0 : A) (h0 : AR a0 hw) :
    vspace.delete_asid_pool_loop st ar s a0 base pool 0#u64 ⦃ a1 => AR a1 hw ⦄ := by
  unfold vspace.delete_asid_pool_loop
  apply loop.spec_decr_nat (measure := fun x : A × U64 => 512 - x.2.val)
    (inv := fun x : A × U64 => AR x.1 hw ∧ x.2.val ≤ 512)
  · rintro ⟨a1, i⟩ ⟨hA, hi⟩
    unfold vspace.delete_asid_pool_loop.body
    dsimp only
    by_cases hlt : i < 512#u64
    · rw [if_pos hlt]
      have hiLt : i.val < 512 := hlt
      have hm : (i * 8#u64) ⦃ i1 => i1.val = 8 * i.val ⦄ := by step as ⟨i1, h⟩; omega
      obtain ⟨i1, hi1, hi1v⟩ := spec_ex_fd hm
      rw [hi1, bind_ok]
      simp only [lift, bind_ok, L.read_eq]
      refine WP.spec_bind (Pₘ := fun a' => AR a' hw) ?_ fun a' ha' => ?_
      · split
        · exact K.invS2Vmid a1 hw _ hA
        · split
          · exact K.invHiVs a1 hw _ hA
          · split
            · exact K.invAsid a1 hw _ hA
            · exact (WP.spec_ok _).2 hA
      · have hinc : (i + 1#u64) ⦃ i1 => i1.val = i.val + 1 ⦄ := by step as ⟨i1, hi1⟩; omega
        obtain ⟨i1, hi1Ok, hi1Val⟩ := spec_ex_fd hinc
        rw [hi1Ok, bind_ok, WP.spec_ok]
        refine ⟨⟨ha', ?_⟩, ?_⟩ <;> (dsimp only; omega)
    · rw [if_neg hlt, WP.spec_ok]
      exact hA
  · exact ⟨h0, by show (0#u64 : U64).val ≤ 512; decide⟩

/-- **`delete_asid_pool` at the joint relation** (module docstring). -/
theorem delete_asid_pool_jA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (K : ArchKeepsA ar AR)
    {Clock : A → Fl4SpecA64.MachineState → Prop} (D : DelArchA st ar AR Clock) (E : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    {base pool : U64} (h16 : base.val < 2 ^ 16) (hb0 : base.val % 512 = 0) (hpool0 : pool ≠ 0#u64)
    (hin : ∀ i : U64, i.val < 128 → base.val = i.val * 512 → L.mem s (atAF (L.ksb s) i) = pool)
    {x : Fl4SpecA64.Tcb} (hcur : σ.kheap σ.curThread = some (.tcb x)) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => ∃ σ' hw,
      ((), σ') ∈ (Fl4SpecA64.deleteAsidPool (Z := Unit) (asidOfA base) (specPtr pool) σ).1 ∧
      JAtZAX (L := L) AR { Z with hw := hw } r.1 r.2 σ' m ∧
      (∃ i : U64, i.val < 128 ∧ base.val = i.val * 512 ∧ pool ∈ Z.Pp ∧
        r.1 = L.wr s (atAF (L.ksb s) i) 0#u64 ∧
        VmA (dropPoolA σ (BitVec.ofNat 7 i.val)) σ') ⦄ := by
  obtain ⟨i, ei, vi⟩ := shrA base 9#u64 512 (by decide) rfl
  have hlt : i.val < 128 := by omega
  have hiand : i &&& 127#u64 = i :=
    UScalar.eq_of_val_eq (by rw [and_maskA i 7 _ rfl]; exact Nat.mod_eq_of_lt hlt)
  have hhi : Fl4SpecA64.asidHighBitsOf (asidOfA base) = BitVec.ofNat 7 i.val := by
    rw [vi]; exact asidHi_eqA h16
  have hlow : Fl4SpecA64.asidLowBitsOf (asidOfA base) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [Fl4SpecA64.asidLowBitsOf, Fl4SpecA64.ucast, asidOfA, Fl4SpecA64.asidLowLen, Fl4SpecA64.asidLowBits,
      Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen]
    omega
  have ht := E.j.1.vs.table i hlt
  unfold vspace.delete_asid_pool
  rw [asidLowA, ei, bind_ok, asid_table_eq, hiand, bind_ok]
  by_cases hne : L.mem s (atAF (L.ksb s) i) = pool
  swap
  · exact absurd (hin i hlt (by omega)) hne
  have hP : pool ∈ Z.Pp := hne ▸ E.j.1.vs.tmem i hlt (by rw [hne]; exact hpool0)
  have hspT : σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf (asidOfA base)) = some (specPtr pool) := by
    rw [hhi, ht, hne, optPtrA_ne hpool0]
  obtain ⟨f, hk, -⟩ := E.j.1.vs.pool pool hP
  rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hne)]
  refine WP.spec_bind (Pₘ := fun a1 => AR a1 Z.hw) (delPool_loopA K Z.hw s base pool a E.j.1.ar) fun a1 ha1 => ?_
  rw [bind_ok, vspace.set_asid_table.eq, bind_ok]
  have hAtEq : wa (L.ksb s) (AtOff i) = atAF (L.ksb s) i := by
    unfold AtOff atAF
    rw [hiand]
  rw [hAtEq]
  have J := JAtZAX.of_tabClearA E hsub hT hYAs hlt
  refine WP.spec_bind (sched.cur_thread.spec _) fun ct _ => ?_
  refine WP.spec_mono (WP.spec_and (vspace.set_vm_root.same hA _ a1 ct) (D.vmRoot _ a1 _ ct ha1)) ?_
  rintro r ⟨hs, hw', har⟩
  obtain ⟨σ', hmem, hvm⟩ := deleteAsidPool_hitA hlow hspT hk hcur
  rw [hhi] at hvm
  have hbi : base.val = i.val * 512 := by omega
  refine ⟨σ', hw', hmem, ?_, i, hlt, hbi, hP, hs, hvm⟩
  rw [hs]
  exact (J.of_vmA hvm).of_hwA har

end Clear

end

end Fl4ProofsA64.P3
