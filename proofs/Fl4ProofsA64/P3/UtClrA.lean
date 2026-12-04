/-
P3 (aarch64, A64-P3 Untyped, chunk steps): **where the record reads, and that a clear region holds none of it**.

* `UtClrA`: a region `[lo, hi)` holding no joint object, off the cores' nodes and the kernel-state block.
* `utDrop_clrA`: the record after the dead-object drop is clear on the retyped untyped.
* `ut_rd_regionA`, `ut_foot_regionA`: no word of `UtRdA` or `FootA` lies in a clear region.
* `ut_rd_slotA`: neither word of an untyped's cap is a word of `UtRdA`.

No named premise. New lemmas only.
-/
import Fl4ProofsA64.P3.UtDropCA
import Fl4ProofsA64.P3.UtFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A clear region** (module docstring). -/
structure UtClrA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (H : Heap) (s : S) (lo hi : Nat) :
    Prop where
  obj : ∀ q bytes, JointObjectA Z H q bytes → q.val + bytes ≤ lo ∨ hi ≤ q.val
  nodes : ∀ c ∈ Z.Cs, L.nodeBase s c + 4288 ≤ lo ∨ hi ≤ L.nodeBase s c
  ks : (L.ksb s).val + 788736 ≤ lo ∨ hi ≤ (L.ksb s).val

/-- A word inside a joint object is not in a clear region. -/
theorem UtClrA.inObj {Z : XSetsA} {H : Heap} {s : S} {lo hi : Nat} (C : UtClrA st Z H s lo hi) {q a : U64}
    {bytes : Nat} (h : JointObjectA Z H q bytes) (h1 : q.val ≤ a.val) (h2 : a.val < q.val + bytes) :
    ¬ (lo ≤ a.val ∧ a.val < hi) := by
  rcases C.obj q bytes h with g | g <;> omega

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {p sb fi : U64}

/-- **The dropped record is clear on the retyped untyped.** -/
theorem utDrop_clrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) (hfi : fi.val ≤ 2 ^ sb.val)
    {D : Set ObjRef} (hD : ∀ z : U64, specPtr z ∈ D ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val)
    (hnodes : ∀ c ∈ Z.Cs, L.nodeBase s c + 4288 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ L.nodeBase s c)
    (hks : (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val) :
    UtClrA st (dropZA D Z) (dropHA D H) s p.val (p.val + 2 ^ sb.val) := by
  refine ⟨fun q bytes h => ?_, hnodes, hks⟩
  have h' : JointObjectA Z H q bytes ∧ specPtr q ∉ D := by
    rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨kind, h, e⟩ | ⟨k, h, e⟩
    · rcases h with h | h | h | h | h
      · exact ⟨Or.inl ⟨e, Or.inl h.1⟩, h.2⟩
      · exact ⟨Or.inl ⟨e, Or.inr (Or.inl h.1)⟩, h.2⟩
      · exact ⟨Or.inl ⟨e, Or.inr (Or.inr (Or.inl h.1))⟩, h.2⟩
      · exact ⟨Or.inl ⟨e, Or.inr (Or.inr (Or.inr (Or.inl h.1)))⟩, h.2⟩
      · refine ⟨Or.inl ⟨e, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩, fun hd => ?_⟩
        have h1 := (hD q).1 hd
        rw [h] at h1
        rcases J.idleAnchor x hx p sb fi false hc with g | g <;> omega
    · rcases h with h | h
      · exact ⟨Or.inr (Or.inl ⟨e, Or.inl h.1⟩), h.2⟩
      · exact ⟨Or.inr (Or.inl ⟨e, Or.inr h.1⟩), h.2⟩
    · obtain ⟨k1, k2⟩ := dropThA_someA.1 h
      exact ⟨Or.inr (Or.inr (Or.inl ⟨kind, k2, e⟩)), k1⟩
    · obtain ⟨k1, k2⟩ := dropHA_someA.1 h
      exact ⟨Or.inr (Or.inr (Or.inr ⟨k, k2, e⟩)), k1⟩
  have out : ¬ (p.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) := fun g => h'.2 ((hD q).2 g)
  rcases J.objAlloc q bytes h'.1 x hx p sb fi false hc with g | g | g
  · exact Or.inl g
  · exact Or.inr g
  · by_cases hb : bytes = 0
    · omega
    · exact absurd ⟨g.1, by omega⟩ out

/-! ## Where the record reads -/

/-- The kinds of word the record reads outside the cap slots. -/
inductive UtWhereA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (H : Heap) (m : McState) (s : S)
    (σ : State Unit) (a : U64) : Prop
  | tcb (t : U64) : t ∈ Z.T → t.val + 224 ≤ a.val → a.val < t.val + 4096 → UtWhereA st Z H m s σ a
  | ibuf (t : U64) : t ∈ Z.T → a = sbWordA t ∨ a = wa (sbWordA t) 8#u64 → UtWhereA st Z H m s σ a
  | other (q : U64) (len : Nat) : Z.th q = some (.other len) → q.val ≤ a.val → a.val < q.val + len →
      UtWhereA st Z H m s σ a
  | sc (c : U64) (x : SchedContext) (k : Nat) : c ∈ Z.C → σ.kheap (scNameA m c) = some (.schedContext x k) →
      ScObjA c k a → UtWhereA st Z H m s σ a
  | node (c o : U64) : c ∈ Z.Cs → o.val < 4288 → a = L.nodeAt s c o → UtWhereA st Z H m s σ a
  | glob (o : U64) : o.val = 8 ∨ o.val = 16 → a = wa (L.ksb s) o → UtWhereA st Z H m s σ a

variable (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
include J

theorem ut_tcbThA {t : U64} (ht : t ∈ Z.T) : Z.th t = some .tcb ∧ t.val + 4096 ≤ 2 ^ 64 := by
  have h := (J.j.1.thT t).2 ht
  exact ⟨h, J.j.1.place.fit t _ h⟩

theorem ut_tcbFieldA {t K : U64} (ht : t ∈ Z.T) (h1 : 224 ≤ K.val) (h2 : K.val < 4096) :
    UtWhereA st Z H m s σ (wa t K) := by
  have hf := (ut_tcbThA J ht).2
  have e : (wa t K).val = t.val + K.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  exact .tcb t ht (by omega) (by omega)

/-- **Every word of `UtRdA` is of one of these kinds.** -/
theorem ut_rd_whereA {b : U64} (h : UtRdA st Z N E Rp Bf m s σ b) : UtWhereA st Z H m s σ b := by
  have tf : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → UtWhereA st Z H m s σ (wa t K) :=
    fun t ht K h1 h2 => ut_tcbFieldA J ht h1 h2
  have other : ∀ q len, Z.th q = some (.other len) → ∀ c : U64, q.val ≤ c.val → c.val < q.val + len →
      UtWhereA st Z H m s σ c := fun q len h c h1 h2 => .other q len h h1 h2
  rcases h with h | h | h | ⟨r, hr, h⟩ | ⟨t, ht, h⟩
  · rcases h with ⟨c, hc, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
    · exact .node c o hc ho e
    · exact .glob 8#u64 (Or.inl rfl) e
    · exact .glob 16#u64 (Or.inr rfl) e
    · rw [e]
      rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tf t ht _ (by simp) (by simp)
    · obtain ⟨c, hc, x, k, hk, ha⟩ := h
      exact .sc c x k hc hk ha
  · rcases h with ⟨e, he, hv⟩ | ⟨r, hr, hv⟩ | ⟨t, ht, hv⟩ | hv
    · exact other e _ (J.ipcPlace.endpoint e he) b (by omega) (by omega)
    · exact other r _ (J.ipcPlace.reply r hr) b (by omega) (by omega)
    · have hf := (ut_tcbThA J ht).2
      rcases hv with ⟨h1, h2⟩ | h2
      · refine .tcb t ht ?_ ?_ <;> (unfold TOffN at h2; omega)
      · unfold TL at h2
        refine .tcb t ht ?_ ?_ <;> omega
    · obtain ⟨q, len, h1, h2, h3⟩ := J.ipcPlace.buffer b hv
      exact other q len h1 b h2 h3
  · rcases h with ⟨c, hc, h1, h2⟩ | ⟨t, ht, e⟩
    · exact other c _ (J.ipcPlace.notification c hc) b h1 (by omega)
    · rcases e with e | e | e | e | e | e <;> rw [e]
      · rw [stA_eq]; exact tf t ht _ (by simp) (by simp)
      · exact tf t ht 3336#u64 (by simp) (by simp)
      · have eb : badgeRegA t = wa t 256#u64 := by
          unfold badgeRegA layout.tcb.REGS layout.reg.BADGE layout.reg.X0
          apply UScalar.eq_of_val_eq
          simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
        rw [eb]; exact tf t ht _ (by simp) (by simp)
      · exact tf t ht 3448#u64 (by simp) (by simp)
      · exact tf t ht 3496#u64 (by simp) (by simp)
      · exact tf t ht 3504#u64 (by simp) (by simp)
  · have hth := J.ipcPlace.reply r hr
    have hf := J.j.1.place.fit r _ hth
    simp only [ObjKindA.size] at hf
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    rcases h with e | e <;> rw [e]
    · exact other r _ hth _ (by omega) (by omega)
    · exact other r _ hth _ (by omega) (by omega)
  · rcases h with e | e | e | e | e | e | e
    · rw [e]; exact tf t ht 3440#u64 (by simp) (by simp)
    · rw [e]; exact tf t ht 3472#u64 (by simp) (by simp)
    · exact .ibuf t ht (Or.inl e)
    · exact .ibuf t ht (Or.inr e)
    · rw [e]; exact tf t ht 3512#u64 (by simp) (by simp)
    · rw [e]; exact tf t ht 3664#u64 (by simp) (by simp)
    · rw [e]; exact tf t ht 3456#u64 (by simp) (by simp)

theorem ut_sbValA {t : U64} (ht : t ∈ Z.T) :
    (sbWordA t).val = t.val + 64 ∧ (wa (sbWordA t) 8#u64).val = t.val + 72 := by
  have hf := (ut_tcbThA J ht).2
  have e : sbWordA t = wa t 64#u64 := by
    unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE
    apply UScalar.eq_of_val_eq
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  have e1 : (sbWordA t).val = t.val + 64 := by
    rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
  refine ⟨e1, ?_⟩
  rw [wa_valP, e1]; exact Nat.mod_eq_of_lt (by simp; omega)

/-- A word of one of these kinds is in no clear region. -/
theorem ut_where_regionA {lo hi : Nat} (C : UtClrA st Z H s lo hi) {b : U64} (h : UtWhereA st Z H m s σ b) :
    ¬ (lo ≤ b.val ∧ b.val < hi) := by
  have tj : ∀ q k, Z.th q = some k → JointObjectA Z H q k.size := fun q k h =>
    Or.inr (Or.inr (Or.inl ⟨k, h, rfl⟩))
  cases h with
  | tcb t ht h1 h2 =>
    exact C.inObj (tj t _ (ut_tcbThA J ht).1) (by omega) (by simp only [ObjKindA.size]; omega)
  | ibuf t ht e =>
    have v := ut_sbValA J ht
    refine C.inObj (tj t _ (ut_tcbThA J ht).1) ?_ ?_
    · rcases e with e | e <;> rw [e] <;> omega
    · simp only [ObjKindA.size]; rcases e with e | e <;> rw [e] <;> omega
  | other q len hq h1 h2 => exact C.inObj (tj q _ hq) h1 h2
  | sc c x k hc hk ha =>
    have hsz := (J.scSize c hc x k hk).1
    have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
    obtain ⟨h1, h2⟩ := ha
    refine C.inObj (JointObjectA.of_sc hcH) h1 (lt_of_lt_of_le h2 ?_)
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hsz) _
  | node c o hc ho e =>
    have v : b.val = L.nodeBase s c + o.val := by rw [e]; exact nodeAt_val (J.sq.nodes c hc) ho
    rcases C.nodes c hc with g | g <;> omega
  | glob o ho e =>
    have hk : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have v : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    rcases C.ks with g | g <;> omega

theorem ut_rd_regionA {lo hi : Nat} (C : UtClrA st Z H s lo hi) {b : U64} (h : UtRdA st Z N E Rp Bf m s σ b) :
    ¬ (lo ≤ b.val ∧ b.val < hi) :=
  ut_where_regionA J C (ut_rd_whereA J h)

/-- **Neither word of an untyped's cap is a word of `UtRdA`.** -/
theorem ut_rd_slotA {x p sb fi : U64} {d : Bool} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p sb fi d)
    (hxs : IsSlotA Z.th x) {b : U64} (hb : b = x ∨ b = wa x 8#u64) : ¬ UtRdA st Z N E Rp Bf m s σ b := by
  intro h
  have P := J.j.1.place
  obtain ⟨a32, f32⟩ := hxs.al32 P
  have v8 : (wa x 8#u64).val = x.val + 8 := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
  have hbv : x.val ≤ b.val ∧ b.val < x.val + 16 := by rcases hb with e | e <;> rw [e] <;> omega
  -- the slot's object
  have obj : ∃ q k, Z.th q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + k.size ∧
      (k = .tcb → x.val + 32 ≤ q.val + 224) ∧ ∀ len, k ≠ .other len := by
    obtain ⟨q, ⟨r, hr, i, hi, e⟩ | ⟨ht, i, hi, e⟩⟩ := hxs
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
      have ek : k = .cnode r := Option.some.inj (hk.symm.trans hr)
      subst ek
      rw [← e] at hv
      exact ⟨q, _, hr, by omega, by omega, (fun h => by cases h), fun _ h => by cases h⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV P ht hi
      have ek : k = .tcb := Option.some.inj (hk.symm.trans ht)
      subst ek
      rw [← e] at hv
      have : i < 7 := hi
      exact ⟨q, _, ht, by omega, by omega, fun _ => by omega, fun _ h => by cases h⟩
  obtain ⟨q, k, hq, q1, q2, qt, qo⟩ := obj
  have apart : ∀ q' k', Z.th q' = some k' → q' ≠ q → q'.val ≤ b.val → b.val < q'.val + k'.size → False := by
    intro q' k' hq' ne h1 h2
    rcases P.apart q' q k' k hq' hq ne with g | g <;> omega
  have hw := ut_rd_whereA J h
  cases hw with
  | tcb t ht h1 h2 =>
    have htt := (ut_tcbThA J ht).1
    by_cases e : t = q
    · subst e
      have ek : k = .tcb := Option.some.inj (hq.symm.trans htt)
      have := qt ek
      omega
    · exact apart t _ htt e (by omega) (by simp only [ObjKindA.size]; omega)
  | ibuf t ht e =>
    have v := ut_sbValA J ht
    have htt := (ut_tcbThA J ht).1
    have hxsb : x = sbWordA t := by
      have ta := P.align t _ htt
      simp only [ObjKindA.size] at ta
      apply UScalar.eq_of_val_eq
      rcases e with e | e
      · have := congrArg UScalar.val e
        rcases hb with g | g <;> (have := congrArg UScalar.val g; omega)
      · have := congrArg UScalar.val e
        rcases hb with g | g <;> (have := congrArg UScalar.val g; omega)
    have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hbc := J.sys.sysl.bh x hx ⟨t, htH, hxsb.symm⟩
    rw [hcx] at hbc
    rcases hbc with h | ⟨ptr, size, rights, x1, x2, x3, x4, h⟩ <;> cases h
  | other q' len hq' h1 h2 =>
    refine apart q' _ hq' (fun e => ?_) h1 (by simpa only [ObjKindA.size] using h2)
    rw [e] at hq'
    exact qo len (Option.some.inj (hq.symm.trans hq'))
  | sc c y k' hc hk ha =>
    rcases (J.sr.scp.out c hc y k' hk b ha).1 q k hq with g | g <;> omega
  | node c o hc ho e =>
    obtain ⟨⟨Q, R, qi⟩, -⟩ := J.sys.ent.bxi
    have hO := J.sys.ent.os
    have cw : W7.CapW H.tcbs H.omega H.frame b := by
      rcases hb with g | g <;> rw [g]
      · exact hO.cw0 hx
      · exact hO.cw hx (by simp) (by simp)
    exact capw_ne_node qi cw hc ho e
  | glob o ho e =>
    have hk : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have v : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    refine J.sys.sysl.ly.kslo o (by omega) x hx ⟨?_, ?_⟩
    · rw [← e]; omega
    · rw [← e]; omega

/-! ## `JAtZAX`'s footprint -/

/-- **No word of `FootA` lies in a clear region.** -/
theorem ut_foot_regionA {lo hi : Nat} (C : UtClrA st Z H s lo hi) {b : U64} (h : FootA (L := L) Z s b) :
    ¬ (lo ≤ b.val ∧ b.val < hi) := by
  have P := J.j.1.place
  have tj : ∀ q k, Z.th q = some k → JointObjectA Z H q k.size := fun q k h =>
    Or.inr (Or.inr (Or.inl ⟨k, h, rfl⟩))
  have hk : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have ksw : ∀ c : U64, (L.ksb s).val ≤ c.val → c.val < (L.ksb s).val + 788736 → ¬ (lo ≤ c.val ∧ c.val < hi) :=
    fun c h1 h2 => by rcases C.ks with g | g <;> omega
  have tf : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → ¬ (lo ≤ (wa t K).val ∧ (wa t K).val < hi) :=
    fun t ht K h1 h2 => ut_where_regionA J C (ut_tcbFieldA J ht h1 h2)
  have node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → ¬ (lo ≤ (L.nodeAt s c o).val ∧ (L.nodeAt s c o).val < hi) :=
    fun c hc o ho => ut_where_regionA J C (.node c o hc ho rfl)
  have scw : ∀ c ∈ Z.C, ∀ K : U64, K.val < 128 → ¬ (lo ≤ (wa c K).val ∧ (wa c K).val < hi) := by
    intro c hc K hK
    have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
    obtain ⟨z, hz⟩ := id hcH
    have hz7 := J.sys.ent.heap.scmin c z hz
    have hf := J.sys.ent.heap.fits c _ hz
    simp only [HKind.bits] at hf
    have h128 : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide : 0 < 2) hz7
    have v : (wa c K).val = c.val + K.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    exact C.inObj (JointObjectA.of_sc hcH) (by omega) (by rw [e]; omega)
  -- a word of a 4 KiB page that is a joint object
  have page : ∀ (q i : U64), JointObjectA Z H q 4096 → q.val + 4096 ≤ 2 ^ 64 → i.val < 512 →
      ¬ (lo ≤ (peAF q i).val ∧ (peAF q i).val < hi) := by
    intro q i hj hf hi'
    have v : (peAF q i).val = q.val + 8 * i.val := by
      unfold peAF
      rw [wa_valP, wm8_valA hi']; exact Nat.mod_eq_of_lt (by omega)
    exact C.inObj hj (by omega) (by omega)
  have hpg : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.T2 → JointObjectA Z H q 4096 ∧ q.val + 4096 ≤ 2 ^ 64 := by
    intro q hq
    refine ⟨Or.inl ⟨rfl, ?_⟩, ?_⟩
    · rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨r, z, hr, h1, h2⟩ := J.setsInH.pages q (by
        rcases hq with h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h))
      have := J.sys.ent.heap.fits r _ hr
      simp only [HKind.bits] at this
      omega
  -- a word of a root pair
  have pair : ∀ (q i : U64), q ∈ Z.X ∨ q ∈ Z.Y → i.val < 512 →
      (¬ (lo ≤ (peAF q i).val ∧ (peAF q i).val < hi)) ∧
        ¬ (lo ≤ (peAF (wa q 4096#u64) i).val ∧ (peAF (wa q 4096#u64) i).val < hi) := by
    intro q i hq hi'
    have hj : JointObjectA Z H q 8192 := Or.inr (Or.inl ⟨rfl, hq⟩)
    obtain ⟨r, z, hr, h1, h2⟩ := J.setsInH.roots q hq
    have := J.sys.ent.heap.fits r _ hr
    simp only [HKind.bits] at this
    have e4 : (wa q 4096#u64).val = q.val + 4096 := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have v : (peAF q i).val = q.val + 8 * i.val := by
      unfold peAF
      rw [wa_valP, wm8_valA hi']; exact Nat.mod_eq_of_lt (by omega)
    have v' : (peAF (wa q 4096#u64) i).val = q.val + 4096 + 8 * i.val := by
      unfold peAF
      rw [wa_valP, wm8_valA hi', e4]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨C.inObj hj (by omega) (by omega), C.inObj hj (by omega) (by omega)⟩
  cases h with
  | slot y w hy hw =>
    have hy' : IsSlotA Z.th y := by
      rcases hy with h | ⟨q, r, hq, idx, hl, rfl⟩
      · exact h
      · obtain ⟨e, hb, -⟩ := cn_slotV P hq hl
        exact ⟨q, Or.inl ⟨r, hq, blvA idx, hb, e⟩⟩
    obtain ⟨q, k, hq, q1, q2⟩ := ut_ownerA P (th' := Z.th) (fun _ _ h => h) hy'
    obtain ⟨a32, f32⟩ := hy'.al32 P
    have v : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have key : ∀ c : U64, (c = y ∨ c = wa y 8#u64 ∨ c = wa y 16#u64 ∨ c = wa y 24#u64) →
        y.val ≤ c.val ∧ c.val < y.val + 32 := by
      intro c hc
      rcases hc with rfl | rfl | rfl | rfl
      · omega
      all_goals rw [v _ (by simp)]; simp
    have hb := key _ hw
    exact C.inObj (tj q _ hq) (by omega) (by omega)
  | nslot _ hn =>
    cases hn with
    | node c _ hc ho =>
      rcases ho with rfl | rfl | rfl | rfl <;>
        exact node c hc _ (by simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC,
          layout.node.IDLE_SC])
    | cur _ ho =>
      rcases ho with rfl | rfl <;>
        exact node _ J.j.1.sch.cpuCs _ (by simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME])
    | tcb t _ ht ho =>
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · rw [stA_eq]; exact tf t ht _ (by simp) (by simp)
      · exact tf t ht 3464#u64 (by simp) (by simp)
      · exact tf t ht 3520#u64 (by simp) (by simp)
      · exact tf t ht 3664#u64 (by simp) (by simp)
      · exact tf t ht 3672#u64 (by simp) (by simp)
    | sc c hc => exact scw c hc 24#u64 (by simp)
    | vcpu v _ hv hw =>
      have hj : JointObjectA Z H v 4096 := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩
      obtain ⟨r, z, hr, h1, h2⟩ := J.setsInH.pages v (Or.inr hv)
      have := J.sys.ent.heap.fits r _ hr
      simp only [HKind.bits] at this
      have e24 : (wa v 24#u64).val = v.val + 24 := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
      rcases hw with rfl | rfl
      · exact C.inObj hj (le_refl _) (by omega)
      · exact C.inObj hj (by omega) (by omega)
    | irq i hi' =>
      have v := irqWordA_val (show (L.ksb s).val + 788736 ≤ 2 ^ 64 from hk) hi'
      exact ksw _ (by omega) (by omega)
    | cur2 _ ho =>
      rcases ho with rfl | rfl <;>
        exact node _ J.j.1.sch.cpuCs _ (by simp [layout.node.CONSUMED, layout.node.REPROGRAM])
    | glob _ ho =>
      rcases ho with rfl | rfl
      · exact ut_where_regionA J C (.glob 8#u64 (Or.inl rfl) rfl)
      · exact ut_where_regionA J C (.glob 16#u64 (Or.inr rfl) rfl)
    | tcb2 t _ ht ho =>
      rcases ho with rfl | rfl
      · exact tf t ht 3448#u64 (by simp) (by simp)
      · exact tf t ht 3432#u64 (by simp) (by simp)
    | sc2 c hc => exact scw c hc 72#u64 (by simp)
    | vs _ hv =>
      cases hv with
      | asid h hlt =>
        have v : (atAF (L.ksb s) h).val = (L.ksb s).val + (772352 + 8 * h.val) := by
          unfold atAF
          have e8 : (8#u64 : U64).val = 8 := rfl
          have e7 : (772352#u64 : U64).val = 772352 := rfl
          have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
          rw [wa_valP, wa_valP, core.num.U64.wrapping_mul_val_eq, e7, e8, hsz]
          omega
        exact ksw _ (by omega) (by omega)
      | pool q i hq hi' => exact page q i (hpg q (Or.inl hq)).1 (hpg q (Or.inl hq)).2 hi'
      | pt q i hq hi' => exact page q i (hpg q (Or.inr (Or.inl hq))).1 (hpg q (Or.inr (Or.inl hq))).2 hi'
      | high y i hy hi' => exact (pair y i (Or.inr hy) hi').2
    | ext _ he =>
      cases he with
      | s2lo r i hr hi' => exact (pair r i (Or.inl hr) hi').1
      | s2hi r i hr hi' => exact (pair r i (Or.inl hr) hi').2
      | s2pt t i ht hi' => exact page t i (hpg t (Or.inr (Or.inr ht))).1 (hpg t (Or.inr (Or.inr ht))).2 hi'
      | wl0 y hy => exact (pair y 511#u64 (Or.inr hy) (by simp)).1
      | wlo y i hy hi' => exact (pair y i (Or.inr hy) (by omega)).1

end

end

end Fl4ProofsA64.P3
