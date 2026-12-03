/-
P3 (aarch64, A64-P3 Untyped W5): **`JAtZAX` after a RAM creation of a zeroed type** — every type but TCB, VCPU and
HighVSpace: untyped, endpoint, notification, CNode, SC, reply, frames, VSpace root, page table, Stage-2 root.

* **`utRt_zeroPostA`**: from the record at the creation's start, FL4's creation (`CrtE`, its sharp write frame),
  `StateRelA` / `CdtRelA` after it, and any outcome of the spec body, `JAtZAX` at the grown sets. The new SCs join
  `C`; the new VSpace pages `S1` / `X`.

Hypotheses: `hsub` (closure item A), the creation's window (`W`, `h1`, `h2`), `CrtE`, `w`, `hS` / `hC` (`utSite_relsA`),
`P'`, `har` (FL4's final arch state is related to the same hardware root), the invoked and destination slots' CNodes,
and the two size checks of the decode (`hr4`, `hsc`). No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtPostA
import Fl4ProofsA64.P3.UtRtGlobA
import Fl4ProofsA64.P3.UtRtCapsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

theorem utRtMA_empty (m : Fl4SpecA64.McState) : utRtMA m ∅ = m := by
  have e : (utRtMA m ∅).tcbAffinity = m.tcbAffinity := by
    funext p
    unfold utRtMA
    exact ite_eq_right (fun h => h.elim fun _ g => g.1)
  show { m with tcbAffinity := (utRtMA m ∅).tcbAffinity } = m
  rw [e]

/-- The new SCs. -/
def utCNewA (nt aligned z : U64) (win : Nat) : Set U64 := {c | nt.val = 5 ∧ c ∈ utBasesA aligned z win}

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned dest off win : U64}

/-- **`JAtZAX` after a RAM creation of a zeroed type** (module docstring). -/
theorem utRt_zeroPostA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (z1 : nt.val ≠ 1) (z12 : nt.val ≠ 12) (z14 : nt.val ≠ 14)
    (hr4 : nt.val = 4 → us.val ≠ 0) (hsc : nt.val = 5 → 7 ≤ us.val)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} {base : Word} {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length))
    {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot base (specPtr aligned) t us.val slots false σ).1)
    {G' : MdbGhostA} (hS : StateRelA (utRtThA Z.th false nt us aligned win.val) (L.mem s') r.2)
    (hC : CdtRelA st (utRtThA Z.th false nt us aligned win.val) s' r.2 G')
    (P' : PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s)) (har : AR a' Z.hw) :
    JAtZAX (L := L) AR
      (utRtZA Z G' nt us aligned win.val ∅ (utCNewA nt aligned (zA nt.val us) win.val) ∅) s' a' r.2 m := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t ↔
      UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA htt hus]
    rfl
  have thOff : ∀ q k, Z.th q = some k → ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := fun q k hq =>
    utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨q, by rw [hq]; simp, rfl⟩)
  -- the spec outcome
  obtain ⟨qS, eqS, hqS⟩ := hsrcS
  obtain ⟨csS, hkS, -, hsS⟩ := J.j.1.st.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, -⟩ := hsS srcSlot.2 rfl
  have hdc : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro d hd
    obtain ⟨q, eq, hq⟩ := hdst d hd
    obtain ⟨cs, hk, -⟩ := J.j.1.st.cnode q _ hq
    rw [eq, memA]
    exact ⟨⟨_, cs, hk⟩, thOff q _ hq⟩
  have hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    rw [eqS, memA]
    exact thOff qS _ hqS
  obtain ⟨-, hCn, hNew, hK, -, -, -⟩ := utRtBody_invA hr hkS hcapS hSa hdc
  -- an old object that is no CNode is kept
  have keep : ∀ q, t = .untyped ∨ ¬ UtNewSpA aligned (zA nt.val us) win.val q →
      ∀ ko, (∀ sz cn, ko ≠ .cnode sz cn) → ∀ u : Cap,
      let σa := setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some u)))
      σa.kheap q = some ko → σ.kheap q = some ko := by
    intro q _ ko ne u σa h
    by_cases e : q = srcSlot.1
    · have : σa.kheap q = some (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some u))) := by
        rw [e]; exact Function.update_self ..
      rw [this] at h
      exact absurd (Option.some.inj h).symm (ne _ _)
    · exact (Function.update_of_ne e ..).symm.trans h
  have hkeep : ∀ q, ¬ UtNewSpA aligned (zA nt.val us) win.val q → (∀ sz cn, σ.kheap q ≠ some (.cnode sz cn)) →
      r.2.kheap q = σ.kheap q := by
    intro q hq nc
    have e : q ≠ srcSlot.1 := fun e => nc _ _ (e ▸ hkS)
    have ea : ∀ u : Cap, (setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some u)))).kheap q =
        σ.kheap q := fun u => Function.update_of_ne e ..
    rw [hK q (Or.inr (fun h => hq ((memA q).1 h))) (fun sz cn => by rw [ea]; exact nc sz cn), ea]
  have newObj : t ≠ .untyped → ∀ j, j < win.val →
      r.2.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ.curDomain) :=
    fun ht j hj => hNew ht _ ((memA _).2 ⟨j, hj, rfl⟩)
  have back : ∀ q ko, (∀ sz cn, ko ≠ .cnode sz cn) → r.2.kheap q = some ko → σ.kheap q = some ko ∨
      (t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q ∧ ko = defaultObject t false us.val σ.curDomain) := by
    intro q ko ne h
    by_cases g : t = .untyped ∨ ¬ UtNewSpA aligned (zA nt.val us) win.val q
    · have g' : t = .untyped ∨ q ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t :=
        g.imp id (fun k m' => k ((memA q).1 m'))
      obtain ⟨u0, eu⟩ : ∃ u0 : Cap, u0 = .untypedCap false base (bitsOf capS) (unat (specPtr aligned +
          BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t us.val - base)) := ⟨_, rfl⟩
      refine Or.inl (keep q g ko ne u0 ?_)
      rw [eu]
      by_cases cn : ∃ sz c, (setObjA σ srcSlot.1 (.cnode srcSlot.2.length (Function.update csS srcSlot.2 (some
          (.untypedCap false base (bitsOf capS) (unat (specPtr aligned +
            BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t us.val - base))))))).kheap q = some (.cnode sz c)
      · obtain ⟨sz, c, k⟩ := cn
        rw [(hCn q sz c g' k).1] at h
        exact absurd (Option.some.inj h).symm (ne _ _)
      · rw [hK q g' (fun sz c k => cn ⟨sz, c, k⟩)] at h
        exact h
    · have gt : t ≠ .untyped := fun e => g (Or.inl e)
      have gq : UtNewSpA aligned (zA nt.val us) win.val q := by
        by_contra k
        exact g (Or.inr k)
      refine Or.inr ⟨gt, gq, ?_⟩
      rw [hNew gt q ((memA q).2 gq)] at h
      exact (Option.some.inj h).symm
  -- the new words are zero
  have wk : ¬ WKA nt := by
    unfold WKA
    omega
  have zw : ∀ j, j < win.val → ∀ b : U64, Aligned b → (bjA aligned (zA nt.val us) j).val ≤ b.val →
      b.val < (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val → L.mem s' b = 0#u64 := by
    intro j hj b hb g1 g2
    have v := utRt_newValA W hj
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have := W.fit
    have e : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
      have := Nat.two_pow_pos (zA nt.val us).val
      omega)
    exact Ec.zero rfl wk b hb (by omega) (by omega)
  -- a word at an offset of a new object
  have zoff : ∀ j, j < win.val → 3 ≤ (zA nt.val us).val → ∀ (b : U64) (o : Nat), o % 8 = 0 →
      o + 8 ≤ 2 ^ (zA nt.val us).val → b.val = (bjA aligned (zA nt.val us) j).val + o → L.mem s' b = 0#u64 := by
    intro j hj h3 b o o8 ob e
    have al : (bjA aligned (zA nt.val us) j).val % 8 = 0 := by
      have v := utRt_newValA W hj
      have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1'
      have := W.fit
      have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
        have := Nat.two_pow_pos (zA nt.val us).val
        omega)
      have d8 : 8 ∣ 2 ^ (zA nt.val us).val := Nat.pow_dvd_pow 2 h3
      have da : 8 ∣ aligned.val := d8.trans (Nat.dvd_of_mod_eq_zero W.al)
      rw [ev]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add da (Dvd.dvd.mul_left d8 j))
    refine zw j hj b ?_ (by omega) (by omega)
    unfold Aligned
    omega
  have hcap : ∀ y, IsSlotA (utRtThA Z.th false nt us aligned win.val) y →
      UtCapAfterA Z.th (L.mem s) (L.mem s') nt us aligned win.val y := by
    intro y hy
    by_cases old : IsSlotA Z.th y
    · by_cases ex : y = x
      · obtain ⟨nfi, e⟩ := Ec.src
        exact Or.inr (Or.inr (Or.inl ⟨p, sb, nfi, false, by rw [ex]; exact e⟩))
      · by_cases ed : ∃ j < win.val, y = djA dest off j
        · obtain ⟨j, hj, e⟩ := ed
          exact Or.inr (Or.inl ⟨j, hj, by rw [e]; exact Ec.new j hj⟩)
        · exact Or.inl ⟨old, Ec.keep y (hsub y old) ex (fun j hj e => ed ⟨j, hj, e⟩)⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨q, h⟩ := hy
      have isNew : ∀ k, utRtThA Z.th false nt us aligned win.val q = some k →
          (∀ k', Z.th q = some k' → k' ≠ k) → UtNewA false nt us aligned win.val q ∧ k = utKindA nt us := by
        intro k hk ne
        unfold utRtThA at hk
        split_ifs at hk with g
        · exact ⟨g, (Option.some.inj hk).symm⟩
        · exact absurd rfl (ne k hk)
      rcases h with ⟨rd, hq, i, hi, e⟩ | ⟨hq, i, hi, e⟩
      · have g := isNew _ hq (fun k' hk' ek => old ⟨q, Or.inl ⟨rd, by rw [hk', ek], i, hi, e⟩⟩)
        obtain ⟨⟨-, -, -, j, hj, ej⟩, ek⟩ := g
        unfold utKindA at ek
        rw [ite_eq_right z1] at ek
        split_ifs at ek with g4
        have erd : rd = us.val := by injection ek
        have ez : (zA nt.val us).val = us.val + 5 := by
          rw [zA_valA nt us hn hus, g4]
          unfold zOfA
          simp
          omega
        have sz : 2 ^ (zA nt.val us).val = 2 ^ rd * 32 := by rw [ez, erd, pow_add]; norm_num
        have v := utRt_newValA W hj
        have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at h1'
        have fit := W.fit
        have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
          have := Nat.two_pow_pos (zA nt.val us).val
          omega)
        have yv : y.val = q.val + 32 * i := by
          rw [e]
          refine slotAddrA_valN ?_
          rw [ej]
          have := Nat.two_pow_pos (zA nt.val us).val
          omega
        have y8 : (wa y 8#u64).val = y.val + 8 := by
          rw [wa_valP, show (8#u64 : U64).val = 8 from rfl]
          refine Nat.mod_eq_of_lt ?_
          rw [yv, ej]
          omega
        have h3 : 3 ≤ (zA nt.val us).val := by omega
        exact ut_capAt_zeroA _ _ (zoff j hj h3 y (32 * i) (by omega) (by omega) (by rw [yv, ej]))
          (zoff j hj h3 _ (32 * i + 8) (by omega) (by omega) (by rw [y8, yv, ej]; omega))
      · have g := isNew _ hq (fun k' hk' ek => old ⟨q, Or.inr ⟨by rw [hk', ek], i, hi, e⟩⟩)
        have ek := g.2
        unfold utKindA at ek
        rw [ite_eq_right z1] at ek
        split_ifs at ek
  have hCnb : ∀ c ∈ utCNewA nt aligned (zA nt.val us) win.val, c ∈ utBasesA aligned (zA nt.val us) win.val :=
    fun c h => h.2
  rw [← utRtMA_empty m]
  refine utRt_postA (Tn := ∅) (Cn := utCNewA nt aligned (zA nt.val us) win.val) (Vn := ∅) J hx hc W h1 h2 hn hr4 w
    hS hC P' har (utRtBody_globA hr) hkeep (fun q => ⟨fun h => h.elim, fun h => absurd h.2 z1⟩) hCnb
    (fun v h => h.elim) (fun h => absurd h z12) hcap (fun q h => h.elim) (fun c h => ?_) (fun v h => h.elim)
    (fun q h => ?_) (fun q h => ?_) (fun y h => absurd h.1 z14) (fun q y h => ?_) (fun q es h => ?_)
    (fun q l1 h => ?_)
  · obtain ⟨n5, j, hj, rfl⟩ := h
    have et : t = .schedContextObject := (objTypeOfA_some htt us.val).2.2.2.2.2.2 n5
    have ez : (zA nt.val us).val = us.val := by
      rw [zA_valA nt us hn hus, n5]
      unfold zOfA
      simp
    have big : 128 ≤ 2 ^ (zA nt.val us).val := by
      rw [ez, show (128 : Nat) = 2 ^ 7 by norm_num]
      exact Nat.pow_le_pow_right (by decide) (hsc n5)
    have h3 : 3 ≤ (zA nt.val us).val := by
      have := hsc n5
      omega
    have off : ∀ (K : U64) (k : Nat), K.val = k → k + 8 ≤ 128 →
        (wa (bjA aligned (zA nt.val us) j) K).val = (bjA aligned (zA nt.val us) j).val + k := by
      intro K k ek hk
      have v := utRt_newValA W hj
      have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1'
      have fit := W.fit
      have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
      rw [wa_valP, ek]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨zoff j hj h3 _ 24 (by omega) (by omega) (off _ 24 rfl (by omega)),
      zoff j hj h3 _ 72 (by omega) (by omega) (off _ 72 rfl (by omega)), ?_⟩
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    exact ⟨_, _, o, rfl, rfl⟩
  · obtain ⟨g, j, hj, rfl⟩ := h
    rcases g with g | g
    · have et : t = .archObject .vspaceObj := by
        rw [g] at htt
        simpa [objTypeOfA, archDataToObjType, eq_comm] using htt
      have o := newObj (by rw [et]; simp) j hj
      rw [et] at o
      rw [ite_eq_left g]
      exact ⟨_, o, rfl⟩
    · have et : t = .archObject .pageTableObj := by
        rw [g] at htt
        simpa [objTypeOfA, archDataToObjType, eq_comm] using htt
      have o := newObj (by rw [et]; simp) j hj
      rw [et] at o
      rw [ite_eq_right (by omega)]
      exact ⟨_, o, rfl⟩
  · obtain ⟨g, j, hj, rfl⟩ := h
    have et : t = .archObject (.ext .stage2VSpaceObj) := by
      rw [g] at htt
      simpa [objTypeOfA, eq_comm] using htt
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    exact ⟨_, o⟩
  · rcases back q _ (fun _ _ e => by cases e) h with k | ⟨gt, -, e⟩
    · exact Or.inl k
    · exfalso
      unfold objTypeOfA archDataToObjType at htt
      interval_cases hv : nt.val <;> simp at htt <;> subst htt <;>
        first
        | exact z1 rfl
        | exact z12 rfl
        | exact z14 rfl
        | exact absurd rfl gt
        | cases e
  · rcases back q _ (fun _ _ e => by cases e) h with k | ⟨gt, gq, e⟩
    · exact Or.inl k
    · refine Or.inr ?_
      have g13 : nt.val = 13 := by
        unfold objTypeOfA archDataToObjType at htt
        interval_cases hv : nt.val <;> simp at htt <;> subst htt <;>
          first
          | rfl
          | exact absurd rfl gt
          | cases e
      obtain ⟨j, hj, eq⟩ := gq
      exact ⟨_, ⟨g13, j, hj, rfl⟩, eq.symm⟩
  · rcases back q _ (fun _ _ e => by cases e) h with k | ⟨gt, -, e⟩
    · exact Or.inl k
    · exfalso
      unfold objTypeOfA archDataToObjType at htt
      interval_cases hv : nt.val <;> simp at htt <;> subst htt <;>
        first
        | exact z14 rfl
        | exact absurd rfl gt
        | cases e

end

end

end Fl4ProofsA64.P3
