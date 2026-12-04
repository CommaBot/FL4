/-
P3 (AArch64, merge line, D8 step 4, Architect option (a)): **per-arm write footprints of the VSpace operations**,
and the `of_vsWrite` wrapper they feed.

* The footprints are pure program facts (`op … = ok r → …`); they use no refinement hypothesis, so each one is
  conjoined with the existing arm theorem by `spec_with_eqA`. `ArchTopPostA` / `ArchDecTopPostA` are untouched.
* A mapping arm writes, after the caller's Restart (`JStage3A.of_restartCurA`), the invoked cap slot (`SlotWordA`:
  two words, the cap-write family of D8 step 5) and table words. A flush arm writes nothing after the Restart.
* **`VsWordA`**: a word of a scheduler-or-VSpace table page (`SchedPageA`) or of the ASID table. **`JStage3A.of_vsWordsA`**
  is `of_vsWrite` for such words: its `hP` comes from the J7 link and its `hbf` from `JStage3A.bufOff`.

No existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3VsWriteA
import Fl4ProofsA64.P1.MdbRstD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A total spec together with an equational fact about the same run. -/
theorem spec_with_eqA {α : Type} {x : Result α} {P Q : α → Prop} (h : x ⦃ P ⦄) (q : ∀ r, x = ok r → Q r) :
    x ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨r, e, hp⟩ := spec_ex_fd h
  rw [e]
  exact (WP.spec_ok _).2 ⟨hp, q r e⟩

/-- The two words of a cap slot. -/
def SlotWordA (slot b : U64) : Prop := b = slot ∨ b = wa slot 8#u64

/-- A word of a scheduler-or-VSpace table page, or of the ASID table. -/
def VsWordA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (OS : Set U64) (s : S) (b : U64) : Prop :=
  (∃ p, SchedPageA st Z OS s p ∧ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa p o) ∨
    ∃ i : U64, i.val < 128 ∧ b = atAF (L.ksb s) i

/-- An entry word of a table page is a `VsWordA` word. -/
theorem vsWord_entryA {Z : XSetsA} {OS : Set U64} {s : S} {p i : U64} (hp : SchedPageA st Z OS s p)
    (hi : i.val < 512) : VsWordA st Z OS s (peAF p i) := by
  refine Or.inl ⟨p, hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩
  all_goals rw [wm8_valA hi]; omega

/-- **`of_vsWrite` for `VsWordA` write sets** (module docstring). -/
theorem JStage3A.of_vsWordsA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {hw : HwRootA} {P : U64 → Prop} (w : WritesIn st s s' P) (hP : ∀ b, P b → VsWordA st Z OS s b)
    (HS : VsSpecA σ σ')
    (hdp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (jx : JAtZAX (L := L) AR { Z with hw := hw } s' a' σ' m)
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s')
    (vsOk' : UtVsOkA st H OS Z.V Pp Tb Lv s')
    (bufVs' : ∀ b, BufW Bf b → ¬ VsR (L.ksb s') (utVsPtA st Pp Tb Lv s') b)
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R)
    (poolOff : PoolOff st H Z.Cs OS s')
    (unmPt : UnmPtSpecA st { Z with hw := hw } m OS s' σ')
    (j5 : J5 { Z with hw := hw } H OS s' σ' m)
    (j7 : J7A st Rj { Z with hw := hw } H OS s' σ' m)
    (symL : SymL st H Z.Cs s') (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) :
    JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s' a' σ' m := by
  refine J.of_vsWrite w (fun Pt Ub _ link b hb => ?_) (fun b hb => ?_) HS hdp jx sys vsOk' bufVs' sq poolOff unmPt j5 j7 symL hsub
  · rcases hP b hb with ⟨p, hp, o, h1, h2, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨p, link p hp, o, h1, h2, rfl⟩
    · exact vsW_asidA hi
  · rcases hP b hb with ⟨p, hp, o, h1, h2, rfl⟩ | ⟨i, hi, rfl⟩
    · exact fun h => J.bufOff.page _ h p hp o h1 h2 rfl
    · exact vsW_asid_bufA J.sr.place J.ipcPlace J.sr.ksFit hi

/-! ## Primitive footprints -/

theorem writesIn_writeA {s s' : S} {x v : U64} (hx : Aligned x) (h : st.write s x v = ok s') :
    WritesIn st s s' (fun b => b = x) := by
  rw [L.write_eq] at h
  rw [← ok_inj_ff h]
  exact writesIn_wr hx

theorem writesIn_setCapA {s s' : S} {x : U64} {c : capability.Cap} (hx : Aligned x) (hx8 : Aligned (wa x 8#u64))
    (h : obj.Slot.set_cap st x s c = ok s') : WritesIn st s s' (SlotWordA x) := by
  have := obj.Slot.set_cap.wrx (st := st) (s := s) hx hx8 c
  rw [h, WP.spec_ok] at this
  exact this

theorem writesIn_zeroPageA {s s' : S} {p : U64} (hp : Aligned p) (hfit : p.val + 4096 ≤ 2 ^ 64)
    (h : st.zero s p 4096#u64 = ok s') :
    WritesIn st s s' (fun b => p.val ≤ b.val ∧ b.val < p.val + 4096) := by
  rw [L.zero_eq] at h
  rw [← ok_inj_ff h]
  refine ⟨L.ksb_zr _ _ _, L.cpu_zr _ _ _, fun b hb hn => ?_⟩
  have e : (4096#u64 : U64).val = 4096 := by simp
  exact LawfulStore.mem_zr_out hp (by rw [e]) (by rw [e]; exact hfit) hb (by rw [e]; omega)

/-! ## The arms -/

/-- **`ept.map_table`**: after the Restart, the invoked slot and the looked-up stage-2 entry. -/
theorem ept_map_table_footA {ar : machine.Arch A} {s : S} {a : A} {root asid ipa pt slot : U64}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64))
    (hal : ∀ bits lu, ar.s2_ipa_bits a = ok bits → ept.lookup_slot st s root ipa bits = ok lu → Aligned lu.slot)
    {r : core.result.Result Unit error.Exc × S × A} (h : ept.map_table st ar s a root asid ipa pt slot = ok r) :
    r.1 = .Ok () → ∃ bits lu s1, ar.s2_ipa_bits a = ok bits ∧ ept.lookup_slot st s root ipa bits = ok lu ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      WritesIn st s1 r.2.1 (fun b => SlotWordA slot b ∨ b = lu.slot) := by
  intro hr
  unfold ept.map_table at h
  obtain ⟨bits, hbits, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨e, he, h⟩ := bind_eq_ok h
    rw [← ok_inj_ff h] at hr
    simp only [error.invalid_arg] at he
    rw [← ok_inj_ff he] at hr
    cases hr
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨i7, -, h⟩ := bind_eq_ok h
  obtain ⟨base, -, h⟩ := bind_eq_ok h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨i8, -, h⟩ := bind_eq_ok h
  obtain ⟨i9, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  rw [← ok_inj_ff hct] at hs1
  exact ⟨bits, lu, s1, hbits, hlu, hs1,
    (writesIn_setCapA hx hx8 hs2).trans (writesIn_writeA (hal bits lu hbits hlu) hs3)⟩

/-- **`vspace.map_high_page_table`**: after the Restart, the invoked slot and the looked-up entry. -/
theorem map_high_pt_footA {s : S} {slot ptr vaddr : U64} {vcap : capability.Cap}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64))
    (hal : ∀ root lu, vspace.lookup_pt_slot st s root vaddr = ok lu → Aligned lu.slot)
    {r : core.result.Result Unit error.Exc × S} (h : vspace.map_high_page_table st s slot ptr vcap vaddr = ok r) :
    r.1 = .Ok () → ∃ root lu s1, vspace.lookup_pt_slot st s root vaddr = ok lu ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      WritesIn st s1 r.2 (fun b => SlotWordA slot b ∨ b = lu.slot) := by
  intro hr
  unfold vspace.map_high_page_table at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  obtain ⟨rc, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases cf with ⟨root, asid⟩ | residual
  swap
  · rcases residual with v | e
    · cases v
    · have h0 : (do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
            (core.convert.FromSame error.Exc) (core.result.Result.Err e)
          ok (r1, s)) = ok r := h
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h0
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hy
      obtain ⟨f, -, hf⟩ := bind_eq_ok hy
      rw [← ok_inj_ff h1, ← ok_inj_ff hf] at hr; cases hr
  try dsimp only at h
  split at h
  · obtain ⟨e, he, h⟩ := bind_eq_ok h
    simp only [error.invalid_arg] at he
    rw [← ok_inj_ff h, ← ok_inj_ff he] at hr; cases hr
  split at h
  · obtain ⟨e, he, h⟩ := bind_eq_ok h
    simp only [error.invalid_arg] at he
    rw [← ok_inj_ff h, ← ok_inj_ff he] at hr; cases hr
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨base, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨i7, -, h⟩ := bind_eq_ok h
  obtain ⟨i8, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  rw [← ok_inj_ff hct] at hs1
  exact ⟨root, lu, s1, hlu, hs1, (writesIn_setCapA hx hx8 hs2).trans (writesIn_writeA (hal root lu hlu) hs3)⟩

/-- **`ept.unmap_table`**: nothing, or the one entry the walk found. -/
theorem ept_unmap_table_footA {ar : machine.Arch A} {s : S} {a : A} {asid ipa pt : U64}
    (hal : ∀ table shift mask rem slot, ept.unmap_table_loop st s ipa pt table shift mask rem = ok (some slot) →
      Aligned slot)
    {r : S × A} (h : ept.unmap_table st ar s a asid ipa pt = ok r) :
    r.1 = s ∨ ∃ table shift mask rem slot, ept.unmap_table_loop st s ipa pt table shift mask rem = ok (some slot) ∧
      WritesIn st s r.1 (fun b => b = slot) := by
  unfold ept.unmap_table at h
  obtain ⟨rf, -, h⟩ := bind_eq_ok h
  rcases rf with r1 | e
  swap
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨g, -, h⟩ := bind_eq_ok h
  obtain ⟨rem, -, h⟩ := bind_eq_ok h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  rcases found with _ | slot
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨a1, -, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  exact Or.inr ⟨_, _, _, _, slot, hf, writesIn_writeA (hal _ _ _ _ _ hf) hs1⟩

/-- **`ept.unmap`**: nothing, or the looked-up leaf entry. -/
theorem ept_unmap_footA {ar : machine.Arch A} {s : S} {a : A} {asid ipa ptr shift : U64} {tb : Bool}
    (hal : ∀ root bits lu, ept.lookup_slot st s root ipa bits = ok lu → Aligned lu.slot)
    {r : S × A} (h : ept.unmap st ar s a asid ipa ptr shift tb = ok r) :
    r.1 = s ∨ ∃ root bits lu, ept.lookup_slot st s root ipa bits = ok lu ∧
      WritesIn st s r.1 (fun b => b = lu.slot) := by
  unfold ept.unmap at h
  obtain ⟨rf, -, h⟩ := bind_eq_ok h
  rcases rf with r1 | e
  swap
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  split at h
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  split at h
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨a1, -, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  exact Or.inr ⟨r1, i, lu, hlu, writesIn_writeA (hal _ _ _ hlu) hs1⟩

/-- **`vspace.unmap_page`**: nothing, or the looked-up page entry. -/
theorem unmap_page_footA {ar : machine.Arch A} {s : S} {a : A} {size : capability.FrameSize} {asid vaddr pptr : U64}
    (hal : ∀ root lu, vspace.lookup_pt_slot st s root vaddr = ok lu → Aligned lu.slot)
    {r : S × A} (h : vspace.unmap_page st ar s a size asid vaddr pptr = ok r) :
    r.1 = s ∨ ∃ root lu, vspace.lookup_pt_slot st s root vaddr = ok lu ∧
      WritesIn st s r.1 (fun b => b = lu.slot) := by
  unfold vspace.unmap_page at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  rcases o with _ | ⟨root, high⟩
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  split at h
  · exact Or.inl (by rw [← ok_inj_ff h])
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have key : r.1 = s1 := by
    split at h
    all_goals
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
  rw [key]
  exact Or.inr ⟨root, lu, hlu, writesIn_writeA (hal _ _ hlu) hs1⟩

/-- **`vspace.unmap_page_table`**: nothing, or one entry found by a stage-2 or stage-1 walk. -/
theorem unmap_page_table_footA {ar : machine.Arch A} {s : S} {a : A} {asid vaddr pt : U64}
    (hal2 : ∀ table shift mask rem slot, ept.unmap_table_loop st s vaddr pt table shift mask rem = ok (some slot) →
      Aligned slot)
    (hal1 : ∀ table shift level slot, vspace.unmap_page_table_loop st s vaddr pt table shift level = ok (some slot) →
      Aligned slot)
    {r : S × A} (h : vspace.unmap_page_table st ar s a asid vaddr pt = ok r) :
    r.1 = s ∨ ∃ slot, ((∃ table shift mask rem, ept.unmap_table_loop st s vaddr pt table shift mask rem =
          ok (some slot)) ∨
        ∃ table shift level, vspace.unmap_page_table_loop st s vaddr pt table shift level = ok (some slot)) ∧
      WritesIn st s r.1 (fun b => b = slot) := by
  unfold vspace.unmap_page_table at h
  obtain ⟨rf, -, h⟩ := bind_eq_ok h
  rcases rf with r1 | e
  swap
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨tag, -, h⟩ := bind_eq_ok h
  split at h
  · rcases ept_unmap_table_footA hal2 h with e | ⟨t, sh, mk, rm, slot, hf, w⟩
    · exact Or.inl e
    · exact Or.inr ⟨slot, Or.inl ⟨t, sh, mk, rm, hf⟩, w⟩
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨root, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨table, shift, level⟩, -, h⟩ := bind_eq_ok h
  try dsimp only at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  rcases found with _ | slot
  · exact Or.inl (by rw [← ok_inj_ff h])
  try dsimp only at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  have key : r.1 = s1 := by
    split at h
    all_goals
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
  rw [key]
  exact Or.inr ⟨slot, Or.inr ⟨_, _, _, hf⟩, writesIn_writeA (hal1 _ _ _ _ hf) hs1⟩

/-- **`ept.install_s2_leaf`**: only the looked-up entry (break-before-make writes it twice). -/
theorem install_s2_leaf_footA {ar : machine.Arch A} {s : S} {a : A} {lu : ept.S2Slot}
    {e root asid ipa ptr attr : U64} {dev : Bool} (hal : Aligned lu.slot)
    {r : S × A} (h : ept.install_s2_leaf st ar s a lu e root asid ipa ptr dev attr = ok r) :
    WritesIn st s r.1 (fun b => b = lu.slot) := by
  have two : ∀ s1 s2 : S, ∀ v w : U64, st.write s lu.slot v = ok s1 → st.write s1 lu.slot w = ok s2 →
      WritesIn st s s2 (fun b => b = lu.slot) := fun s1 s2 v w h1 h2 =>
    ((writesIn_writeA hal h1).trans (writesIn_writeA hal h2)).mono (fun _ hb => hb.elim id id)
  unfold ept.install_s2_leaf at h
  obtain ⟨old, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · split at h
    · obtain ⟨i, -, h⟩ := bind_eq_ok h
      obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨a1, -, h⟩ := bind_eq_ok h
        rw [← ok_inj_ff h]
        exact writesIn_writeA hal hs1
      · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨a1, -, h⟩ := bind_eq_ok h
        obtain ⟨a2, -, h⟩ := bind_eq_ok h
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
        rw [← ok_inj_ff h]
        exact two _ _ _ _ hs1 hs2
    · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      obtain ⟨a2, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact two _ _ _ _ hs1 hs2
  · obtain ⟨a1, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rw [← ok_inj_ff h]
    exact writesIn_writeA hal hs1

/-- The shared tail of `ept.map_frame`: the slot write, then the leaf install. -/
theorem map_frame_tail_footA {ar : machine.Arch A} {s1 : S} {a : A} {lu : ept.S2Slot} {slot : U64}
    {e root asid ipa ptr attr : U64} {dev : Bool} {c : capability.Cap}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : Aligned lu.slot)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : (do
      let s2 ← obj.Slot.set_cap st slot s1 c
      let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa ptr dev attr
      ok (core.result.Result.Ok (), s3, a1)) = ok r) :
    WritesIn st s1 r.2.1 (fun b => SlotWordA slot b ∨ b = lu.slot) := by
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨⟨s3, a1⟩, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  exact (writesIn_setCapA hx hx8 hs2).trans (install_s2_leaf_footA hal hs3)

/-- **`ept.map_frame`**: after the Restart, the invoked slot and the looked-up leaf entry. -/
theorem ept_map_frame_footA {ar : machine.Arch A} {s : S} {a : A} {root asid ipa vm attr ptr rights masid mva slot : U64}
    {size : capability.FrameSize} {dev : Bool}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64))
    (hal : ∀ bits lu, ept.lookup_slot st s root ipa bits = ok lu → Aligned lu.slot)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : ept.map_frame st ar s a root asid ipa vm attr ptr size rights dev masid mva slot = ok r) :
    r.1 = .Ok () → ∃ bits lu s1, ept.lookup_slot st s root ipa bits = ok lu ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      WritesIn st s1 r.2.1 (fun b => SlotWordA slot b ∨ b = lu.slot) := by
  intro hr
  have bad2 : ∀ x : core.result.Result Unit error.Exc,
      error.invalid_arg Unit 0#u64 = ok x → (x, s, a) = r → False := fun x hx e => by
    simp only [error.invalid_arg] at hx
    rw [← e, ← ok_inj_ff hx] at hr; cases hr
  unfold ept.map_frame at h
  obtain ⟨shift, -, h⟩ := bind_eq_ok h
  obtain ⟨bits, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [← ok_inj_ff h] at hr; cases hr
  have tail : ∀ (lu : ept.S2Slot), ept.lookup_slot st s root ipa bits = ok lu → ∀ (e : U64) (ct : U64),
      sched.cur_thread st s = ok ct → ∀ s1, sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      ∀ c : capability.Cap, (do
        let s2 ← obj.Slot.set_cap st slot s1 c
        let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa ptr dev attr
        ok (core.result.Result.Ok (), s3, a1)) = ok r →
      ∃ bits lu s1, ept.lookup_slot st s root ipa bits = ok lu ∧
        sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
        WritesIn st s1 r.2.1 (fun b => SlotWordA slot b ∨ b = lu.slot) := by
    intro lu hlu e ct hct s1 hs1 c hc
    rw [cur_thread_ok] at hct
    rw [← ok_inj_ff hct] at hs1
    exact ⟨bits, lu, s1, hlu, hs1, map_frame_tail_footA hx hx8 (hal _ _ hlu) hc⟩
  split at h
  · split at h
    · obtain ⟨x, hx', h⟩ := bind_eq_ok h
      simp only [error.invalid_cap] at hx'
      rw [← ok_inj_ff h, ← ok_inj_ff hx'] at hr; cases hr
    split at h
    · obtain ⟨x, hx', h⟩ := bind_eq_ok h
      exact (bad2 x hx' (ok_inj_ff h)).elim
    obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    obtain ⟨cr, -, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨ct, hct, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    split at h
    all_goals try split at h
    all_goals exact tail lu hlu e ct hct s1 hs1 _ h
  · obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨i6, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    obtain ⟨i7, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨x, hx', h⟩ := bind_eq_ok h
      exact (bad2 x hx' (ok_inj_ff h)).elim
    split at h
    · obtain ⟨x, hx', h⟩ := bind_eq_ok h
      exact (bad2 x hx' (ok_inj_ff h)).elim
    obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    obtain ⟨cr, -, h⟩ := bind_eq_ok h
    obtain ⟨i8, -, h⟩ := bind_eq_ok h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨ct, hct, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    split at h
    all_goals try split at h
    all_goals exact tail lu hlu e ct hct s1 hs1 _ h

/-- **The `ARMPageTableUnmap` arm of `decode_page_table`**: after the Restart, the entry the unmap walk found, the
unmapped table's page, and the invoked slot. -/
theorem pt_unmap_footA {ar : machine.Arch A} {s : S} {a : A} {length slot buf ptr asid vaddr : U64} {mapped : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hp : Aligned ptr) (hfit : ptr.val + 4096 ≤ 2 ^ 64)
    (hal2 : ∀ s1 table shift mask rem x, ept.unmap_table_loop st s1 vaddr ptr table shift mask rem = ok (some x) →
      Aligned x)
    (hal1 : ∀ s1 table shift level x, vspace.unmap_page_table_loop st s1 vaddr ptr table shift level = ok (some x) →
      Aligned x)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length slot
      (.PageTable ptr mapped asid vaddr) buf ex = ok r) :
    r.1 = .Ok () → ∃ s1, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      ∃ s2 : S, (s2 = s1 ∨ ∃ x, ((∃ table shift mask rem, ept.unmap_table_loop st s1 vaddr ptr table shift mask rem =
              ok (some x)) ∨
            ∃ table shift level, vspace.unmap_page_table_loop st s1 vaddr ptr table shift level = ok (some x)) ∧
          WritesIn st s1 s2 (fun b => b = x)) ∧
        WritesIn st s2 r.2.1 (fun b => (ptr.val ≤ b.val ∧ b.val < ptr.val + 4096) ∨ SlotWordA slot b) := by
  intro hr
  unfold vspace.decode_page_table at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  try dsimp only at h
  rw [if_pos rfl] at h
  obtain ⟨fin, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · rw [← ok_inj_ff h] at hr; cases hr
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff hct] at hs1
  obtain ⟨⟨s2, a1⟩, hs2, h⟩ := bind_eq_ok h
  try dsimp only at h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  refine ⟨s1, hs1, ?_⟩
  have fin3 := writesIn_setCapA hx hx8 hs3
  split at hs2
  · obtain ⟨⟨s4, a2⟩, hu, hs2⟩ := bind_eq_ok hs2
    try dsimp only at hs2
    obtain ⟨s5, hz, hs2⟩ := bind_eq_ok hs2
    have e := ok_inj_ff hs2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    refine ⟨s4, ?_, (writesIn_zeroPageA hp hfit hz).trans fin3⟩
    rcases unmap_page_table_footA (hal2 s1) (hal1 s1) hu with e | ⟨x, hx', w⟩
    · exact Or.inl e
    · exact Or.inr ⟨x, hx', w⟩
  · have e := ok_inj_ff hs2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact ⟨s1, Or.inl rfl, fin3.mono (fun _ h => Or.inr h)⟩

/-- An error-returning step of a decoder: the outcome is not `Ok`. -/
theorem errStep_footA {α : Type} {f : Result (core.result.Result Unit error.Exc)} {s : S} {a : α}
    (hf : ∀ x, f = ok x → x ≠ .Ok ()) {r : core.result.Result Unit error.Exc × S × α}
    (h : (do let x ← f; ok (x, s, a)) = ok r) (hr : r.1 = .Ok ()) : False := by
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h] at hr
  exact hf x hx hr

theorem invCap_neA {n : U64} : ∀ x, error.invalid_cap Unit n = ok x → x ≠ .Ok () := fun x h e => by
  simp only [error.invalid_cap] at h; rw [← ok_inj_ff h] at e; cases e

theorem invArg_neA {n : U64} : ∀ x, error.invalid_arg Unit n = ok x → x ≠ .Ok () := fun x h e => by
  simp only [error.invalid_arg] at h; rw [← ok_inj_ff h] at e; cases e

theorem illegal_neA : ∀ x, error.illegal Unit = ok x → x ≠ .Ok () := fun x h e => by
  simp only [error.illegal] at h; rw [← ok_inj_ff h] at e; cases e

theorem trunc_neA : ∀ x, error.truncated Unit = ok x → x ≠ .Ok () := fun x h e => by
  simp only [error.truncated] at h; rw [← ok_inj_ff h] at e; cases e

theorem range_neA {lo hi : U64} : ∀ x, error.range Unit lo hi = ok x → x ≠ .Ok () := fun x h e => by
  simp only [error.range] at h; rw [← ok_inj_ff h] at e; cases e

/-- **`decode_vspace_flush`** (the VSpace-root flush arm): an accepted flush writes only the caller's Restart. -/
theorem vsFlush_footA {ar : machine.Arch A} {s : S} {a : A} {lbl length buf : U64} {cap : capability.Cap}
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_vspace_flush st ar s a lbl length cap buf = ok r) :
    r.1 = .Ok () → sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok r.2.1 := by
  intro hr
  unfold vspace.decode_vspace_flush at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at h
  split at h
  · exact (errStep_footA trunc_neA h hr).elim
  obtain ⟨start, -, h⟩ := bind_eq_ok h
  obtain ⟨en, -, h⟩ := bind_eq_ok h
  split at h
  · exact (errStep_footA invArg_neA h hr).elim
  split at h
  · exact (errStep_footA illegal_neA h hr).elim
  cases cap
  case Pml4 ptr b asid =>
    dsimp only at h
    split at h
    swap
    · exact (errStep_footA invCap_neA h hr).elim
    obtain ⟨rv, -, h⟩ := bind_eq_ok h
    rcases rv with r1 | lf
    swap
    · rw [← ok_inj_ff h] at hr; cases hr
    dsimp only at h
    split at h
    · exact (errStep_footA invCap_neA h hr).elim
    obtain ⟨lu, -, h⟩ := bind_eq_ok h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    swap
    · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact hs1
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨mk, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨i3, -, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨i6, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨i7, -, h⟩ := bind_eq_ok h
      obtain ⟨i8, -, h⟩ := bind_eq_ok h
      obtain ⟨i9, -, h⟩ := bind_eq_ok h
      exact (errStep_footA range_neA h hr).elim
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨i7, -, h⟩ := bind_eq_ok h
      split at h
      · exact (errStep_footA illegal_neA h hr).elim
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i8, -, h⟩ := bind_eq_ok h
      obtain ⟨i9, -, h⟩ := bind_eq_ok h
      obtain ⟨ps, -, h⟩ := bind_eq_ok h
      obtain ⟨i10, -, h⟩ := bind_eq_ok h
      obtain ⟨i11, -, h⟩ := bind_eq_ok h
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact hs1
    · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i7, -, h⟩ := bind_eq_ok h
      obtain ⟨i8, -, h⟩ := bind_eq_ok h
      obtain ⟨ps, -, h⟩ := bind_eq_ok h
      obtain ⟨i9, -, h⟩ := bind_eq_ok h
      obtain ⟨i10, -, h⟩ := bind_eq_ok h
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact hs1
  all_goals exact (errStep_footA invCap_neA h hr).elim

/-- The word an ASID assignment writes in the pool page. -/
def PoolWordA (pool b : U64) : Prop := ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa pool o

/-- The shared tail of `ASIDPoolAssign`: the root cap write, then the pool entry. -/
theorem asidAssign_tail_footA {s1 : S} {a : A} {x pool asid v : U64} {sc : Result S}
    (hsc : ∀ s2, sc = ok s2 → WritesIn st s1 s2 (SlotWordA x))
    (hal : ∀ b, PoolWordA pool b → Aligned b) {r : core.result.Result Unit error.Exc × S × A}
    (h : (do
      let s2 ← sc
      let i2 ← lift (asid &&& 511#u64)
      let i3 ← i2 * 8#u64
      let i4 ← lift (core.num.U64.wrapping_add pool i3)
      let i5 ← lift v
      let s3 ← st.write s2 i4 i5
      ok (core.result.Result.Ok (), s3, a)) = ok r) :
    WritesIn st s1 r.2.1 (fun b => SlotWordA x b ∨ PoolWordA pool b) := by
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  have e2 : i2.val ≤ 511 := by
    simp only [lift] at hi2
    rw [← ok_inj_ff hi2]
    have : (asid &&& 511#u64).val ≤ (511#u64 : U64).val := by
      simp only [UScalar.val_and]; exact Nat.and_le_right
    simpa using this
  have e3 : i3.val = i2.val * 8 := by
    obtain ⟨z, hz, hzv⟩ := spec_ex_fd (U64.mul_spec (x := i2) (y := 8#u64) (by scalar_tac))
    rw [hz] at hi3
    rw [← ok_inj_ff hi3]
    simpa using hzv
  have hw : PoolWordA pool i4 := by
    simp only [lift] at hi4
    exact ⟨i3, by omega, by omega, (ok_inj_ff hi4).symm⟩
  exact ((hsc s2 hs2).trans (writesIn_writeA (hal _ hw) hs3)).mono fun b hb => hb.imp id fun e => by rw [e]; exact hw

/-- **`ARMASIDPoolAssign`** (`vspace.decode` on an ASID-pool cap): after the Restart, the root cap's slot and the
pool entry. -/
theorem asidAssign_footA {ar : machine.Arch A} {s : S} {a : A} {length slot ptr base buf : U64} {call : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : ∀ x, vspace.extra ex 0#usize = ok (some x) → Aligned x ∧ Aligned (wa x 8#u64))
    (hal : ∀ b, PoolWordA ptr b → Aligned b) {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode st ar s a fl4_abi.label.ARMASIDPoolAssign length slot (.AsidPool ptr base) call buf ex = ok r) :
    r.1 = .Ok () → ∃ x s1, vspace.extra ex 0#usize = ok (some x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      WritesIn st s1 r.2.1 (fun b => SlotWordA x b ∨ PoolWordA ptr b) := by
  intro hr
  unfold vspace.decode at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at h
  dsimp only at h
  rw [if_neg (by simp)] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rcases o with _ | x
  · exact (errStep_footA trunc_neA h hr).elim
  dsimp only at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨hx1, hx2⟩ := hx x ho
  have done : ∀ s1 (sc : Result S) (asid v : U64), sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 →
      (∀ s2, sc = ok s2 → WritesIn st s1 s2 (SlotWordA x)) → (do
        let s2 ← sc
        let i2 ← lift (asid &&& 511#u64)
        let i3 ← i2 * 8#u64
        let i4 ← lift (core.num.U64.wrapping_add ptr i3)
        let i5 ← lift v
        let s3 ← st.write s2 i4 i5
        ok (core.result.Result.Ok (), s3, a)) = ok r →
      ∃ x s1, vspace.extra ex 0#usize = ok (some x) ∧
        sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
        WritesIn st s1 r.2.1 (fun b => SlotWordA x b ∨ PoolWordA ptr b) := fun s1 sc asid v h1 hsc ht =>
    ⟨x, s1, ho, h1, asidAssign_tail_footA hsc hal ht⟩
  have capw : ∀ (s1 : S) (c1 c2 c3 : capability.Cap) (p q : Prop) [Decidable p] [Decidable q], ∀ s2,
      (if p then obj.Slot.set_cap st x s1 c1 else if q then obj.Slot.set_cap st x s1 c2
        else obj.Slot.set_cap st x s1 c3) = ok s2 → WritesIn st s1 s2 (SlotWordA x) := by
    intro s1 c1 c2 c3 p q _ _ s2 e
    split at e
    · exact writesIn_setCapA hx1 hx2 e
    split at e
    all_goals exact writesIn_setCapA hx1 hx2 e
  have pe : ∀ (pool : U64), ¬ (pool != ptr) = true → pool = ptr := fun pool h =>
    UScalar.eq_of_val_eq (by simpa using h)
  cases c
  case Pml4 ptr1 b b2 =>
    dsimp only at h
    split at h
    · exact (errStep_footA invCap_neA h hr).elim
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨pool, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    by_cases hp : (pool != ptr) = true
    · rw [if_pos hp] at h
      exact (errStep_footA invCap_neA h hr).elim
    rw [if_neg hp] at h
    rw [pe _ hp] at h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    obtain ⟨asid, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    exact done s1 _ asid _ hs1 (capw s1 _ _ _ _ _) h
  case Ept ptr1 i b b2 b3 =>
    dsimp only at h
    split at h
    swap
    · exact (errStep_footA invCap_neA h hr).elim
    split at h
    · exact (errStep_footA invCap_neA h hr).elim
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨pool, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    by_cases hp : (pool != ptr) = true
    · rw [if_pos hp] at h
      exact (errStep_footA invCap_neA h hr).elim
    rw [if_neg hp] at h
    rw [pe _ hp] at h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    obtain ⟨asid, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    exact done s1 _ asid _ hs1 (capw s1 _ _ _ _ _) h
  case HighVSpace ptr1 b b2 =>
    dsimp only at h
    split at h
    · exact (errStep_footA invCap_neA h hr).elim
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨pool, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    by_cases hp : (pool != ptr) = true
    · rw [if_pos hp] at h
      exact (errStep_footA invCap_neA h hr).elim
    rw [if_neg hp] at h
    rw [pe _ hp] at h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [← ok_inj_ff h] at hr; cases hr
    obtain ⟨asid, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    exact done s1 _ asid _ hs1 (capw s1 _ _ _ _ _) h
  all_goals exact (errStep_footA invCap_neA h hr).elim

end

end

end Fl4ProofsA64.P3
