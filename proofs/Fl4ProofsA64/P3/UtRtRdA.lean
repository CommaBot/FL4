/-
P3 (aarch64, A64-P3 Untyped, full-record post): **a creation keeps every word the record reads beyond `JAtZAX`'s
footprint** (`UtRdA`: scheduler, SC, endpoint, reply, notification and TCB words).

* **`utRt_rdOffA`**: a word of `UtRdA` is off the `OS` slots, the TCB debug links and node 0's debug head, given
  that it is no TCB's buffer-slot word (other words) or not the debug head (scheduler words).
* **`utRt_rdKeptA`**: across the creation's write frame (`utRetype_frameA`) such a word is kept. The buffer-slot
  words are read through the slot's cap (`CrtE.keep`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtKeptA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A word off the `OS` slots, off every TCB's debug link and other than node 0's debug head. -/
def UtOffSlA (st : machine.Store S) [LawfulStore st] (H : Heap) (OS : Set U64) (s : S) (b : U64) : Prop :=
  ¬ InOS OS b ∧ (∀ u ∈ H.tcbs, b ≠ dpA u) ∧ b ≠ nwA st s

/-- The words of `UtRdA` beyond the scheduler's. -/
def UtRdBA (st : machine.Store S) [LawfulStore st] (Z : XSetsA) (N E Rp : Set U64) (Bf : Set (U64 × Word))
    (a : U64) : Prop :=
  EFoot Z.T E Rp Bf a ∨ NFoot N Z.T a ∨ (∃ r ∈ Rp, a = rNextA r ∨ a = rPrevA r) ∨
    ∃ t ∈ Z.T, a = mcpA t ∨ a = yieldA t ∨ a = sbWordA t ∨ a = wa (sbWordA t) 8#u64 ∨ a = wa t 3512#u64 ∨
      a = wa t 3664#u64 ∨ a = flagsA t

variable (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
include J

private theorem utRt_dpValA {u : U64} (hu : u ∈ H.tcbs) : (dpA u).val = u.val + 3584 := by
  have := J.sys.ent.heap.fits u .tcb hu
  simp only [HKind.bits] at this
  unfold dpA
  rw [wa_valP, show (3584#u64 : U64).val = 3584 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

private theorem utRt_nwValA : (nwA st s).val = (L.ksb s).val + 223576 := by
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  rw [nodeAt_val (J.sq.nodes 0#u64 h0) (by rw [debug_val]; omega), debug_val]
  unfold LawfulStore.nodeBase
  simp

/-- A word outside the node area is not the debug head. -/
private theorem utRt_neNwA {b : U64} (h : b.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ b.val) :
    b ≠ nwA st s := fun e => by
  rw [e, utRt_nwValA J] at h
  omega

/-- A high field word of a related TCB, other than its debug link. -/
theorem utRt_tcbOffA {t b : U64} (ht : t ∈ Z.T) (hal : Aligned b) (h1 : t.val + 224 ≤ b.val)
    (h2 : b.val < t.val + 4096) (h3 : b.val ≠ t.val + 3584) : UtOffSlA st H OS s b := by
  have hH := J.sys.ent.heap
  have htH : H t = some .tcb := by
    have h : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact h
  have f0 := hH.fits t _ htH
  have d0 := J.ko.1 t .tcb htH (fun y e => by cases e)
  rw [show HKind.tcb.bits = 12 from rfl] at d0 f0
  refine ⟨fun h => ?_, fun u hu e => ?_, utRt_neNwA J (by rcases d0 with g | g <;> omega)⟩
  · obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
    obtain ⟨K, hK⟩ : ∃ K : U64, K.val = b.val - t.val :=
      ⟨⟨BitVec.ofNat 64 (b.val - t.val)⟩, by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
    have f := hH.fits t _ htH
    simp only [HKind.bits] at f
    have e : b = wa t K := by
      apply UScalar.eq_of_val_eq
      rw [wa_valP, hK, Nat.mod_eq_of_lt (by omega)]
      omega
    exact capw_ne_hi q (inOS_capw J.sys.ent.os hal h) htH (K := K) (by omega) (by omega) e
  · have g := congrArg UScalar.val e
    rw [utRt_dpValA J hu] at g
    by_cases eu : t = u
    · subst eu; omega
    · have := hH.disj t _ u _ htH hu eu
      simp only [HKind.bits] at this
      omega

/-- A word of an endpoint, notification, reply or SC object. -/
theorem utRt_objOffSlA {q b : U64} {k : HKind} (hq : H q = some k)
    (hk : k = .ep ∨ k = .ntfn ∨ k = .reply ∨ ∃ z, k = .sc z) (hal : Aligned b) (h1 : q.val ≤ b.val)
    (h2 : b.val < q.val + 2 ^ k.bits) : UtOffSlA st H OS s b := by
  have hH := J.sys.ent.heap
  have uniq : ∀ q' k', H q' = some k' → q'.val ≤ b.val → b.val < q'.val + 2 ^ k'.bits → q' = q ∧ k' = k := by
    intro q' k' hq' g1 g2
    by_cases e : q' = q
    · subst e
      exact ⟨rfl, Option.some.inj (hq'.symm.trans hq)⟩
    · rcases hH.disj q' k' q k hq' hq e with g | g <;> omega
  have ntcb : k ≠ .tcb := by
    rcases hk with rfl | rfl | rfl | ⟨z, rfl⟩ <;> exact fun h => by cases h
  have noT : ∀ u ∈ H.tcbs, u.val ≤ b.val → b.val < u.val + 4096 → False := by
    intro u hu g1 g2
    exact ntcb (uniq u .tcb hu g1 (by simpa [HKind.bits] using g2)).2.symm
  have d0 := J.ko.1 q k hq (fun y e => by
    rcases hk with g | g | g | ⟨z, g⟩ <;> rw [g] at e <;> cases e)
  refine ⟨fun h => ?_, fun u hu e => ?_, utRt_neNwA J (by rcases d0 with g | g <;> omega)⟩
  · rcases inOS_capw J.sys.ent.os hal h with ⟨u, hu, K, hK, e⟩ | ⟨⟨-, q', k', hq', hc, hin⟩, nf⟩
    · have f := hH.fits u .tcb hu
      simp only [HKind.bits] at f
      have v : b.val = u.val + K.val := by
        rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      exact noT u hu (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := uniq q' k' hq' hin.1 hin.2
      refine nf ⟨hal, q', k', hq', ?_, hin⟩
      rcases hc with c | c | ⟨z, c⟩ | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · subst c
        rcases hk with g | g | g | ⟨y, g⟩ <;> cases g
      · exact Or.inr (Or.inr c)
  · have g := congrArg UScalar.val e
    rw [utRt_dpValA J hu] at g
    exact noT u hu (by omega) (by omega)

theorem utRt_nodeOffA {c o b : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288) (e : b = L.nodeAt s c o)
    (hal : Aligned b) (hnw : b ≠ nwA st s) : UtOffSlA st H OS s b := by
  obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
  refine ⟨fun h => capw_ne_node q (inOS_capw J.sys.ent.os hal h) hc ho e, fun u hu e' => ?_, hnw⟩
  have nc := J.sq.nodes c hc
  have hv : b.val = L.nodeBase s c + o.val := by rw [e]; exact nodeAt_val nc ho
  have g := congrArg UScalar.val e'
  rw [utRt_dpValA J hu] at g
  have d := nc.disj u hu
  omega

theorem utRt_globOffA {o b : U64} (ho : o = 8#u64 ∨ o = 16#u64) (e : b = wa (L.ksb s) o) (hal : Aligned b) :
    UtOffSlA st H OS s b := by
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have hb : FootNA (L := L) Z s b :=
    FootNA.glob b (by rcases ho with rfl | rfl; exacts [Or.inl e, Or.inr e])
  have vo0 : o.val = 8 ∨ o.val = 16 := by rcases ho with rfl | rfl <;> simp
  have v0 : b.val = (L.ksb s).val + o.val := by
    rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun h => footN_offA J.toJEntA b hb (Or.inr ⟨h, id⟩), fun u hu e' => ?_, utRt_neNwA J (by omega)⟩
  have vo : o.val = 8 ∨ o.val = 16 := by rcases ho with rfl | rfl <;> simp
  have v : b.val = (L.ksb s).val + o.val := by
    rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have g := congrArg UScalar.val e'
  rw [utRt_dpValA J hu] at g
  have d := J.ko.1 u .tcb hu (fun y e => by cases e)
  rw [show HKind.tcb.bits = 12 from rfl] at d
  omega

theorem utRt_bufOffSlA {b : U64} (h : BufW Bf b) : UtOffSlA st H OS s b := by
  have off : b.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ b.val := by
    obtain ⟨p, len, hp, g1, g2⟩ := J.ipcPlace.buffer b h
    have ni : ¬ IrqNodeA (L.ksb s) p := by
      rintro ⟨i, hi, e⟩
      have := J.j.1.place.irq i hi
      rw [← e, hp] at this
      cases this
    have := J.j.1.place.ks p _ hp ni
    simp only [ObjKindA.size, ksSizeA] at this
    omega
  refine ⟨J.bufOff.os b h, fun u hu e => ?_, utRt_neNwA J off⟩
  have hu' : u ∈ Z.T := by rw [← J.tcbs]; exact hu
  have g := congrArg UScalar.val e
  rw [utRt_dpValA J hu] at g
  rcases J.iplaced.e.bt b h u hu' with d | d <;> omega

/-- **The words of `UtRdA` are off the slots and debug links** (module docstring). -/
theorem utRt_rdOffA {b : U64} (hal : Aligned b)
    (h : (UtRdBA st Z N E Rp Bf b ∧ ∀ t ∈ Z.T, b ≠ sbWordA t ∧ b ≠ wa (sbWordA t) 8#u64) ∨
      (SReadA st Z m s σ b ∧ b ≠ nwA st s)) : UtOffSlA st H OS s b := by
  have tf : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3584 → b = wa t K →
      UtOffSlA st H OS s b := by
    intro t ht K h1 h2 h3 e
    have f := (ut_tcbThA J ht).2
    have v : b.val = t.val + K.val := by
      rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact utRt_tcbOffA J ht hal (by omega) (by omega) (by omega)
  have ipcH : ∀ q k, H q = some k → (k = .ep ∨ k = .ntfn ∨ k = .reply ∨ ∃ z, k = .sc z) →
      q.val ≤ b.val → b.val < q.val + 2 ^ k.bits → UtOffSlA st H OS s b :=
    fun q k hq hk h1 h2 => utRt_objOffSlA J hq hk hal h1 h2
  have rw8 : ∀ r ∈ Rp, ∀ o : U64, o.val < 32 → b = wa r o → UtOffSlA st H OS s b := by
    intro r hr o ho e
    have hH := J.utIpc.reply r hr
    have f := J.sys.ent.heap.fits r _ hH
    simp only [HKind.bits] at f
    have v : b.val = r.val + o.val := by
      rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact ipcH r _ hH (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by simp only [HKind.bits]; omega)
  rcases h with ⟨h | h | ⟨r, hr, h⟩ | ⟨t, ht, h⟩, hsb⟩ | ⟨h, hnw⟩
  rotate_left 4
  · -- the scheduler and SC words
    rcases h with ⟨c, hc, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h
    · exact utRt_nodeOffA J hc ho e hal hnw
    · exact utRt_globOffA J (Or.inl rfl) e hal
    · exact utRt_globOffA J (Or.inr rfl) e hal
    · refine tf t ht K ?_ ?_ ?_ e <;> rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨c, hc, x, k, hk, ha⟩ := h
      have hsz := (J.scSize c hc x k hk).1
      have hcH : c ∈ H.scs := by rw [J.scs]; exact hc
      obtain ⟨y, hy⟩ := hcH
      have ey : H.scBits c = y := by unfold Heap.scBits; rw [hy]
      rw [ey] at hsz
      obtain ⟨g1, g2⟩ := ha
      refine ipcH c _ hy (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩))) g1 (lt_of_lt_of_le g2 ?_)
      simp only [HKind.bits]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hsz) _
  · -- the endpoint side
    rcases h with ⟨e, he, hv⟩ | ⟨r, hr, hv⟩ | ⟨t, ht, hv⟩ | hv
    · exact ipcH e _ (J.utIpc.ep e he) (Or.inl rfl) (by omega) (by simp only [HKind.bits]; omega)
    · exact ipcH r _ (J.utIpc.reply r hr) (Or.inr (Or.inr (Or.inl rfl))) (by omega)
        (by simp only [HKind.bits]; omega)
    · rcases hv with ⟨h1, h2⟩ | h2
      · refine utRt_tcbOffA J ht hal ?_ ?_ ?_ <;> (unfold TOffN at h2; omega)
      · unfold TL at h2
        refine utRt_tcbOffA J ht hal ?_ ?_ ?_ <;> omega
    · exact utRt_bufOffSlA J hv
  · -- the notification side
    rcases h with ⟨c, hc, h1, h2⟩ | ⟨t, ht, e⟩
    · exact ipcH c _ (J.utIpc.ntfn c hc) (Or.inr (Or.inl rfl)) h1 (by simp only [HKind.bits]; omega)
    · rcases e with e | e | e | e | e | e
      · rw [stA_eq] at e; exact tf t ht _ (by simp) (by simp) (by simp) e
      · exact tf t ht 3336#u64 (by simp) (by simp) (by simp) e
      · have eb : badgeRegA t = wa t 256#u64 := by
          unfold badgeRegA layout.tcb.REGS layout.reg.BADGE layout.reg.X0
          apply UScalar.eq_of_val_eq
          simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
        rw [eb] at e; exact tf t ht _ (by simp) (by simp) (by simp) e
      · exact tf t ht 3448#u64 (by simp) (by simp) (by simp) e
      · exact tf t ht 3496#u64 (by simp) (by simp) (by simp) e
      · exact tf t ht 3504#u64 (by simp) (by simp) (by simp) e
  · -- the reply links
    have e8 : rPrevA r = wa r 8#u64 := by unfold rPrevA layout.reply.PREV; rfl
    have e16 : rNextA r = wa r 16#u64 := by unfold rNextA layout.reply.NEXT; rfl
    rcases h with e | e
    · exact rw8 r hr 16#u64 (by simp) (e.trans e16)
    · exact rw8 r hr 8#u64 (by simp) (e.trans e8)
  · rcases h with e | e | e | e | e | e | e
    · exact tf t ht 3440#u64 (by simp) (by simp) (by simp) e
    · exact tf t ht 3472#u64 (by simp) (by simp) (by simp) e
    · exact absurd e (hsb t ht).1
    · exact absurd e (hsb t ht).2
    · exact tf t ht 3512#u64 (by simp) (by simp) (by simp) e
    · exact tf t ht 3664#u64 (by simp) (by simp) (by simp) e
    · exact tf t ht 3456#u64 (by simp) (by simp) (by simp) e

/-- **A creation keeps the words the record reads** (module docstring). -/
theorem utRt_rdKeptA {x p sb fi : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    {nt base z : U64} {len : Nat} (h1 : p.val + fi.val ≤ base.val)
    (h2 : base.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    {s' : S} (w : WritesIn st s s' (UtCrtWA st H OS s nt base z len)) {b : U64} (hal : Aligned b)
    (hr : (UtRdBA st Z N E Rp Bf b ∧ ∀ t ∈ Z.T, b ≠ sbWordA t ∧ b ≠ wa (sbWordA t) 8#u64) ∨
      (SReadA st Z m s σ b ∧ b ≠ nwA st s)) : L.mem s' b = L.mem s b := by
  have O := utRt_rdOffA J hal hr
  have hrd : UtRdA st Z N E Rp Bf m s σ b := hr.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
  refine w.mem_eq hal ?_
  rintro (h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩)
  · exact O.1 h
  · exact ut_rd_regionA J (utRt_winClrA J hx hc h1 h2) hrd ⟨g1, g2⟩
  · exact O.2.2 h
  · exact O.2.1 u hu h

end

end

end Fl4ProofsA64.P3
