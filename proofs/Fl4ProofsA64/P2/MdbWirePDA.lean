/-
# P2 (sync, gen 4): **the PageMap and Delete-with-PTE edit forms**, and `MdbS` of the history along an AArch64
execution of `fl4LocPB` (DESIGN §9 item 4, Half 1 (c)–(d))

`P2/MdbWireA.lean`'s `fl4LocPB_wireFam` takes the edit forms (`SlotWireP`, `P2/MdbEditA.lean`) of the two slots that
write capability slots as lemma hypotheses. This module proves them and states the wiring for `fl4LocPB` itself.

* **`pmSlotP_wire`** (PageMap). An accepted run's slot words (`pm_accSl`, `P2/MdbKeepPmA.lean`) are either the
  start's (no edited word) or the start's after the in-place write of a `Frame` cap at the plan's slot (`PmSl`). The
  edited words are the slot's two cap words. They are held at the start σ: the plan locks the slot (`pm_core`), and
  under `ownP` the cap words of a non-TCB slot holding a `Frame` cap are that slot's lock's (**`ownP_slotW`**; `ownP`
  of σ is that of σ', `ownDepP`). The successor of an `MdbS` state `v` is `v` with the same two-word write
  (`MdbS.set_frame`: `v`'s cap at the slot is σ''s, a `Frame` cap).
* **`delSlotP_wire`** (Delete-with-PTE). An accepted run's slot words (`del_accSl`) are the start's, or those of
  `cdt.empty_slot dest .Null` run from a state `x1` with the start's slot words (`DelSl`). The edited words are
  **`EsD`**: `dest`'s four words, the previous slot's `NEXT` word and the next slot's `PREV` and `NEXT` words. They are
  held at σ because the plan holds `dest` and its non-null CDT neighbours (**`del_heldP`**, from `plan_with_delF`), and
  `InvQP` gives every plan lock at σ. The successor of `v` is `empty_slot` run from `v`: it exists with `MdbS` by P1's
  `cdt.empty_slot.mdbO`, and it makes the same writes on `EsD` (**`es_sim`**). That is the congruence of `empty_slot`:
  two states equal on `EsD` stay equal there, and each keeps its own value elsewhere (`SimE`, via `set_next_eq`,
  `set_prev_eq`, `set_fb_eq_*` and `clear_eq`).
* **`serializable_fl4_localVP_mdb`**: `serializable_mdb_of` at `fl4LocPB_wireFam` with the two edit forms. An
  `ExecPA` of `fl4LocPB` keeps `InvR` with `MdbSH` of its history, which is the memory at quiescence.
  **`serializable_fl4_localVP_mdbT`**: the same from Boot's `MdbST` at the start, concluded at quiescence.

Hypothesis `hSer` of the top theorem (Architect 16:45Z / 17:41Z: per serial step, the serial-entry counterpart of
`Fl4StepPA.ser` [J]); otherwise no premise: no [J], [P] or [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.MdbWireA
import Fl4ProofsA64.P1.MdbTreeS
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA Fl4ProofsA64.P2.E2EP
open Fl4ProofsA64.P2.OwnMap (KLayout region own InW TcbSlot NullOrFrame slotOwner)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP ownP_off ownDepP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA Fl4StepPA ExecPA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv NoLoc InvR)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section
open Classical

/-! ## The congruence of `empty_slot` -/

section es
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable (st) in
/-- **Two runs side by side**: `x` and `v` are equal on `D`, and off `D` each still holds its start's value. -/
def SimE (D : U64 → Prop) (x0 v0 x v : S) : Prop :=
  (∀ b, D b → L.mem v b = L.mem x b) ∧ ∀ b, Aligned b → ¬ D b → L.mem v b = L.mem v0 b ∧ L.mem x b = L.mem x0 b

theorem SimE.wr {D : U64 → Prop} (hDa : ∀ b, D b → Aligned b) {x0 v0 x v : S} (h : SimE st D x0 v0 x v) {q : U64}
    (hq : D q) (w : U64) : SimE st D x0 v0 (L.wr x q w) (L.wr v q w) := by
  refine ⟨fun b hb => ?_, fun b hb hn => ?_⟩
  · rw [L.mem_wr _ _ _ _ (hDa q hq) (hDa b hb), L.mem_wr _ _ _ _ (hDa q hq) (hDa b hb), h.1 b hb]
  · have hne : q ≠ b := fun e => hn (e ▸ hq)
    rw [mem_wr_ne' (hDa q hq) hb hne, mem_wr_ne' (hDa q hq) hb hne]
    exact h.2 b hb hn

/-- A read-modify-write of one `D` word, run at both states. -/
theorem SimE.rmw {D : U64 → Prop} (hDa : ∀ b, D b → Aligned b) {F : S → Result S} {q : U64} {g : U64 → U64}
    (hF : ∀ s, F s = ok (L.wr s q (g (L.mem s q)))) (hq : D q) {x0 v0 x v x' v' : S} (h : SimE st D x0 v0 x v)
    (ex : F x = ok x') (ev : F v = ok v') : SimE st D x0 v0 x' v' := by
  rw [hF] at ex ev
  cases ok_inj_ff ex
  cases ok_inj_ff ev
  rw [h.1 q hq]
  exact h.wr hDa hq _

/-- `first_badged` reads the slot's `NEXT` word only. -/
theorem fb_congr {q : U64} {s s' : S} (h : L.mem s' (wa q 24#u64) = L.mem s (wa q 24#u64)) :
    obj.Slot.first_badged st q s' = obj.Slot.first_badged st q s := by
  unfold obj.Slot.first_badged obj.Slot.next_word
  simp only [lift, bind_ok, cte_next, L.read_eq, h]

/-- The `NEXT` word `set_first_badged` writes. -/
def fbG : Bool → U64 → U64
  | true, w => (w &&& ~~~ W7.R.ST.FB) ||| W7.R.ST.FB
  | false, w => (w &&& ~~~ W7.R.ST.FB) ||| 0#u64

theorem set_fb_eqG (s : S) (q : U64) (bb : Bool) :
    obj.Slot.set_first_badged st q s bb = ok (L.wr s (wa q 24#u64) (fbG bb (L.mem s (wa q 24#u64)))) := by
  cases bb
  · exact W7.R.ST.set_fb_eq_f s q
  · exact W7.R.ST.set_fb_eq_t s q

/-- **The words `empty_slot dest .Null` reads and writes** (with `dest`'s `PREV` word `pv` and `NEXT` pointer
`nx`): `dest`'s four words, `pv`'s `NEXT` word, `nx`'s `PREV` and `NEXT` words. -/
def EsD (dest pv nx b : U64) : Prop :=
  b = dest ∨ b = wa dest 8#u64 ∨ b = wa dest 16#u64 ∨ b = wa dest 24#u64 ∨ (pv ≠ 0#u64 ∧ b = wa pv 24#u64) ∨
    (nx ≠ 0#u64 ∧ (b = wa nx 16#u64 ∨ b = wa nx 24#u64))

/-- **The congruence of `empty_slot dest .Null`** (module docstring): runs from two states equal on `EsD` end equal
there, and each keeps its start's value off `EsD`. -/
theorem es_sim {dest pv nx : U64} (hDa : ∀ b, EsD dest pv nx b → Aligned b) {x v : S} {a : A}
    (hpv : L.mem x (wa dest 16#u64) = pv) (hnx : W7.R.ST.NxA st x dest = nx)
    (hag : ∀ b, EsD dest pv nx b → L.mem v b = L.mem x b) {y w : S × A}
    (hx : cdt.empty_slot st ar x a dest .Null = ok y) (hv : cdt.empty_slot st ar v a dest .Null = ok w) :
    SimE st (EsD dest pv nx) x v y.1 w.1 := by
  have S0 : SimE st (EsD dest pv nx) x v x v := ⟨hag, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have d0 : EsD dest pv nx dest := Or.inl rfl
  have d8 : EsD dest pv nx (wa dest 8#u64) := Or.inr (Or.inl rfl)
  have d16 : EsD dest pv nx (wa dest 16#u64) := Or.inr (Or.inr (Or.inl rfl))
  have d24 : EsD dest pv nx (wa dest 24#u64) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have ec : W7.R.ST.capA st v dest = W7.R.ST.capA st x dest := by
    unfold W7.R.ST.capA; rw [hag _ d0, hag _ d8]
  have ep : L.mem v (wa dest 16#u64) = pv := (hag _ d16).trans hpv
  have en : W7.R.ST.NxA st v dest = nx := by
    unfold W7.R.ST.NxA; rw [hag _ d24]; exact hnx
  unfold cdt.empty_slot at hx hv
  rw [W7.R.ST.capA_eq, bind_ok] at hx
  rw [W7.R.ST.capA_eq, bind_ok] at hv
  rw [ec] at hv
  obtain ⟨bn, ebn, hx⟩ := bind_eq_ok hx
  rw [ebn, bind_ok] at hv
  cases bn
  swap
  · simp only [↓reduceIte] at hx hv
    cases ok_inj_ff hx
    cases ok_inj_ff hv
    exact S0
  simp only [Bool.false_eq_true, ↓reduceIte] at hx hv
  rw [W7.R.ST.slot_prev_eq, bind_ok, W7.R.ST.next_eq, bind_ok] at hx
  rw [W7.R.ST.slot_prev_eq, bind_ok, W7.R.ST.next_eq, bind_ok] at hv
  rw [hpv, hnx] at hx
  rw [ep, en, fb_congr (hag _ d24)] at hv
  obtain ⟨fb, efb, hx⟩ := bind_eq_ok hx
  rw [efb, bind_ok] at hv
  obtain ⟨b1, eb1, hx⟩ := bind_eq_ok hx
  rw [eb1, bind_ok] at hv
  obtain ⟨x1, ex1, hx⟩ := bind_eq_ok hx
  obtain ⟨v1, ev1, hv⟩ := bind_eq_ok hv
  have S1 : SimE st (EsD dest pv nx) x v x1 v1 := by
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at ex1 ev1
      have hp0 : pv ≠ 0#u64 := by
        unfold obj.Slot.is_null at eb1
        have h1 := ok_inj_ff eb1
        simpa using h1
      exact S0.rmw hDa (F := fun s => obj.Slot.set_next st pv s nx)
        (g := fun w => (w &&& ~~~ obj.MDB_PTR_MASK) ||| (nx &&& obj.MDB_PTR_MASK))
        (fun s => W7.R.ST.set_next_eq s pv nx) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0, rfl⟩))))) ex1 ev1
    · simp only [↓reduceIte] at ex1 ev1
      cases ok_inj_ff ex1
      cases ok_inj_ff ev1
      exact S0
  obtain ⟨b2, eb2, hx⟩ := bind_eq_ok hx
  rw [eb2, bind_ok] at hv
  obtain ⟨x2, ex2, hx⟩ := bind_eq_ok hx
  obtain ⟨v2, ev2, hv⟩ := bind_eq_ok hv
  have S2 : SimE st (EsD dest pv nx) x v x2 v2 := by
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at ex2 ev2
      have hn0 : nx ≠ 0#u64 := by
        unfold obj.Slot.is_null at eb2
        have h1 := ok_inj_ff eb2
        simpa using h1
      have dn16 : EsD dest pv nx (wa nx 16#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn0, Or.inl rfl⟩))))
      have dn24 : EsD dest pv nx (wa nx 24#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn0, Or.inr rfl⟩))))
      obtain ⟨x3, ex3, ex2⟩ := bind_eq_ok ex2
      obtain ⟨v3, ev3, ev2⟩ := bind_eq_ok ev2
      have S3 := S1.rmw hDa (F := fun s => obj.Slot.set_prev st nx s pv) (g := fun _ => pv)
        (fun s => W7.R.ST.set_prev_eq s nx pv) dn16 ex3 ev3
      rw [fb_congr (S3.1 _ dn24)] at ev2
      obtain ⟨nfb, enfb, ex2⟩ := bind_eq_ok ex2
      rw [enfb, bind_ok] at ev2
      cases nfb
      · simp only [Bool.false_eq_true, ↓reduceIte] at ex2 ev2
        exact S3.rmw hDa (F := fun s => obj.Slot.set_first_badged st nx s fb) (g := fbG fb)
          (fun s => set_fb_eqG s nx fb) dn24 ex2 ev2
      · simp only [↓reduceIte] at ex2 ev2
        exact S3.rmw hDa (F := fun s => obj.Slot.set_first_badged st nx s true) (g := fbG true)
          (fun s => set_fb_eqG s nx true) dn24 ex2 ev2
    · simp only [↓reduceIte] at ex2 ev2
      cases ok_inj_ff ex2
      cases ok_inj_ff ev2
      exact S1
  rw [W7.R.ST.clear_eq, bind_ok, W7.R.ST.pcd_null] at hx
  rw [W7.R.ST.clear_eq, bind_ok, W7.R.ST.pcd_null] at hv
  cases ok_inj_ff hx
  cases ok_inj_ff hv
  exact (((S2.wr hDa d0 _).wr hDa d8 _).wr hDa d16 _).wr hDa d24 _

end es

/-! ## Slot words held at the start -/

section held
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The owner of a capability slot's word under `ownP`**: the slot's lock, for the words from offset 16, and below
when the slot is no TCB's own and holds a Null / Frame cap (rule 2; not a PTE word, no `Special` word). -/
theorem ownP_slotW {K : KLayoutP} (hK : RegionOKP K) {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    {s : S} (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) {q o : U64} (hq : q ∈ K.toKLayout.slots)
    (ho : o.val < 32) (hw : 16 ≤ o.val ∨ (¬ TcbSlot K.toKLayout q ∧ NullOrFrame (L.mem s q))) :
    ownP K (L.mem s) (wa q o) = .lock q := by
  have hL : Slot8 K.toKLayout := fun q hq => ⟨P.lay.slot8 q hq, P.lay.slotf q hq⟩
  have hv := slot_word_val (P.lay.slotf q hq) ho
  have hr := P.lay.slotw q hq _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  have hd : (wa q o).val - q.val = o.val := by rw [hv]; omega
  have hnp : wa q o ∉ K.ptes := fun h => by
    have h' := hK.none _ h
    rw [hr] at h'
    cases h'
  rw [ownP_off hnp, OwnMapV.ownV_off (P.slotW_nsN (nsK_of hK.base) (slotW_of hL hq ho))]
  have hown : own K.toKLayout (L.mem s) (wa q o) = slotOwner K.toKLayout (L.mem s) q o.val := by
    simp only [own, hr, hd]
  rw [hown]
  unfold slotOwner
  by_cases h16 : 16 ≤ o.val
  · rw [if_pos h16]
  · obtain ⟨hT, hn⟩ := hw.resolve_left h16
    rw [if_neg h16, if_neg hT, if_pos hn]

/-- The target a CNode cap's lookup finds is determined by the cap at the slot. -/
theorem lts_det {s : S} {sl r2 r3 cp cr cg cgb cp' cr' cg' cgb' d d' : U64}
    (h1 : obj.Slot.cap st sl s = ok (.CNode cp cr cg cgb)) (h2 : obj.Slot.cap st sl s = ok (.CNode cp' cr' cg' cgb'))
    (l1 : cspace.lookup_target_slot st s (.CNode cp cr cg cgb) r2 r3 = ok (.Ok d))
    (l2 : cspace.lookup_target_slot st s (.CNode cp' cr' cg' cgb') r2 r3 = ok (.Ok d')) : d = d' := by
  rw [h1] at h2
  have e := ok_inj_ff h2
  simp only [capability.Cap.CNode.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rw [l1] at l2
  have e2 := ok_inj_ff l2
  simp only [core.result.Result.Ok.injEq] at e2
  exact e2

/-- **The plan holds the Delete target and its CDT neighbours** (`plan_with_delF`'s `PHeld` facts at the entry). -/
theorem del_heldP {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayout} {μ : U64 → U64}
    {s : S} (hq : InvQFP st Cs Ω Sg Ac Locks p K μ s) :
    ∃ cp cr cg cgb dest : U64, obj.Slot.cap st p.slot s = ok (.CNode cp cr cg cgb) ∧
      cspace.lookup_target_slot st s (.CNode cp cr cg cgb) (L.mem s (regA (L.curW s) layout.reg.X2))
        (L.mem s (regA (L.curW s) layout.reg.X3)) = ok (.Ok dest) ∧
      (dest ≠ 0#u64 → PHeld p dest) ∧
      (L.mem s (wa dest layout.cte.PREV) ≠ 0#u64 → PHeld p (L.mem s (wa dest layout.cte.PREV))) ∧
      (∀ nx, obj.Slot.next st dest s = ok nx → nx ≠ 0#u64 → PHeld p nx) := by
  obtain ⟨⟨-, ⟨t, info, ex, et, ei, hpw⟩, harm, -⟩, -⟩ := hq
  have ht : t = L.curW s := ok_inj_ff (et.symm.trans (cur_thread_ok s))
  subst ht
  obtain ⟨hlbl, -⟩ := harm _ _ (cur_thread_ok s) ei
  rw [hlbl] at hpw
  obtain ⟨cp, cr, cg, cgb, dest, -, -, -, -, -, hcap, htg, -, hHd, hHp, hHn, -⟩ := plan_with_delF hpw
  exact ⟨cp, cr, cg, cgb, dest, hcap, htg, hHd, hHp, hHn⟩

end held

/-! ## The two edit forms -/

section edit
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}

variable (st) in
/-- **`SlotEdX`'s conclusion at one accepted run** from `σ'` to `r` (start σ, core `c`, locks `Lk`), for `ownP K`. -/
def EdAt (K : KLayoutP) (Lk : U64 → Prop) (c : U64) (σ σ' r : S) : Prop :=
  ∃ D : U64 → Prop, (∀ b, D b → HeldBy c Lk (ownP K (L.mem σ) b)) ∧
    (∀ b, Aligned b → SlotWd K.toKLayout b → ¬ D b → L.mem r b = L.mem σ' b) ∧
    ∀ v : S, W7.R.ST.MdbS st K.toKLayout.slots v →
      (∀ b, Aligned b → SlotWd K.toKLayout b → D b → L.mem v b = L.mem σ' b) →
      ∃ v' : S, W7.R.ST.MdbS st K.toKLayout.slots v' ∧ ∀ b, Aligned b → SlotWd K.toKLayout b →
        (D b → L.mem v' b = L.mem r b) ∧ (¬ D b → L.mem v' b = L.mem v b)

/-- A run keeping every slot word edits nothing. -/
theorem edAt_kept {Lk : U64 → Prop} {c : U64} {σ σ' r : S}
    (h : ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem r b = L.mem σ' b) : EdAt st K Lk c σ σ' r :=
  ⟨fun _ => False, fun _ h => h.elim, fun b hb hs _ => h b hb hs,
    fun v hM _ => ⟨v, hM, fun _ _ _ => ⟨fun h => h.elim, fun _ => rfl⟩⟩⟩

/-- **The PageMap edit form at one accepted run** (module docstring). -/
theorem pm_edit (hA : P0.ArchTotal ar) (hK : ROKP K) {e : U64 → U64} (he : EpochAP st K e) {number : I64}
    {σ σ' s' : S} {a a' : A} (hp : PmPreG st Cs Ω Sg Ac Locks p K μ σ) (hp' : PmPreG st Cs Ω Sg Ac Locks p K μ σ')
    (hag : ∀ x, Aligned x → x ∉ K.user → L.mem σ' x = L.mem σ x)
    (hr : syscall.handle_invocation_local st ar σ' a number p = ok (true, s', a')) :
    EdAt st K (Locks σ) (L.cpu σ) σ σ' s' := by
  obtain ⟨T0, Ω0, Sg0, hO⟩ := he.osok
  have hS := he.slotLay
  obtain ⟨z1, hz1, ks⟩ := pm_accSl hA hK.1 hO hS hp' hr
  rcases hz1 with k0 | ⟨c, hcf, k1⟩
  · exact edAt_kept fun b hb hs => (ks b hb hs).trans (k0 b hb hs)
  obtain ⟨fp, rt, asid, va, mp, hcs, hsl, -, -, -⟩ := pm_core hp'.1.2.1
  have h0 := hO.al0 hsl
  have h8 := hO.al hsl (k := 8#u64) (by simp) (by simp)
  have hq := hp'.1.2.1
  have Pb := hq.1.1.1
  have hOut : OutsideObjs st K.heap.tcbs Cs σ' p.slot := by
    obtain ⟨x, hx, hxs⟩ := hq.2
    obtain ⟨Cw, hroot, hcl, hC⟩ := Pb.walk
    obtain ⟨q0, r0, m0, y0, hq0, hm0, hs0⟩ := lookup_slot_cn hroot hcl hx
    rw [← hxs, hs0]
    exact (hC q0 r0 m0 y0 hq0 hm0).2.1
  have hlk : Locks σ p.slot := by
    obtain ⟨-, -, -, -, -, -, -, -, hl, -⟩ := pm_core hp.1.2.1
    exact hl (hO.nz _ hsl)
  have hown : ∀ o : U64, o.val < 32 → ownP K (L.mem σ) (wa p.slot o) = .lock p.slot := fun o ho => by
    rw [← congrFun (ownDepP hK.1 hK.2 _ _ hag) _]
    exact ownP_slotW hK.1 Pb hsl ho (Or.inr ⟨notTcbSlot_of hOut, nof_of_frame_slot hcs⟩)
  refine ⟨fun b => b = p.slot ∨ b = wa p.slot 8#u64, ?_, ?_, ?_⟩
  · rintro b (h | h) <;> rw [h]
    · have e0 := hown 0#u64 (by simp)
      rw [wadd_zero (hO.fit _ hsl)] at e0
      rw [e0]
      exact hlk
    · rw [hown 8#u64 (by simp)]
      exact hlk
  · intro b hb hs hD
    rw [ks b hb hs, k1 b hb hs, mem_wr_ne' h8 hb (fun e => hD (Or.inr e.symm)),
      mem_wr_ne' h0 hb (fun e => hD (Or.inl e.symm))]
  · intro v hM hv
    have hc : W7.R.ST.capA st v p.slot = .Frame fp .Small rt false mp false asid va := by
      have e1 := hv _ h0 (hS.base hsl).2 (Or.inl rfl)
      have e2 := hv _ h8 (hS.word hsl (k := 8#u64) (by simp) (by simp)).2 (Or.inr rfl)
      have e3 := ok_inj_ff ((W7.R.ST.capA_eq (st := st) σ' p.slot).symm.trans hcs)
      unfold W7.R.ST.capA at e3 ⊢
      rw [e1, e2]
      exact e3
    refine ⟨_, MdbS.set_frame hO hM hsl hc c hcf, fun b hb hs => ⟨fun hD => ?_, fun hD => ?_⟩⟩
    · rw [ks b hb hs, k1 b hb hs]
      exact mem_wr2_congr h0 h8 hb (hv b hb hs hD)
    · rw [mem_wr_ne' h8 hb (fun e => hD (Or.inr e.symm)), mem_wr_ne' h0 hb (fun e => hD (Or.inl e.symm))]

/-- **The Delete-with-PTE edit form at one accepted run** (module docstring; P2-Sync gen 5: at `PrePAL`). -/
theorem del_editL (hA : P0.ArchTotal ar) (hK : ROKP K) {e : U64 → U64} (he : EpochAP st K e) {number : I64}
    {σ σ' s' : S} {a a' : A} (hp : PrePAL st Cs Ω Sg Ac Locks p K μ σ) (hp' : PrePAL st Cs Ω Sg Ac Locks p K μ σ')
    (hag : ∀ x, Aligned x → x ∉ K.user → L.mem σ' x = L.mem σ x)
    (hr : syscall.handle_invocation_local st ar σ' a number p = ok (true, s', a')) :
    EdAt st K (Locks σ) (L.cpu σ) σ σ' s' := by
  obtain ⟨T0, Ω0, Sg0, hO⟩ := he.osok
  have hS := he.slotLay
  obtain ⟨z1, hz1, ks⟩ := del_accSlL hA hS hp' hr
  rcases hz1 with k0 | ⟨cp, cr, cg, cgb, dest, x1, y1, a1, a2, hcs, hlk, hd, k1, hes, k2⟩
  · exact edAt_kept fun b hb hs => (ks b hb hs).trans (k0 b hb hs)
  -- the target's facts at σ'
  obtain ⟨cp', cr', cg', cgb', dest', fp, rt, asid, va, e', Cw, hcs', hlk', hdc, -, -, -, -, -, hdO, -, hpv, hnx⟩ :=
    delEntP_ofL hp'
  have ed := lts_det hcs hcs' hlk hlk'
  rw [← ed] at hdc hdO hpv hnx
  obtain ⟨cp'', cr'', cg'', cgb'', dest'', hcs'', hlk'', hHd, hHp, hHn⟩ := del_heldP hp'.2.1
  have ed' := lts_det hcs hcs'' hlk hlk''
  rw [← ed'] at hHd hHp hHn
  obtain ⟨pv, hpvd⟩ : ∃ pv, L.mem σ' (wa dest 16#u64) = pv := ⟨_, rfl⟩
  obtain ⟨nx, hnxd⟩ : ∃ nx, W7.R.ST.NxA st σ' dest = nx := ⟨_, rfl⟩
  rw [cte_prev, hpvd] at hpv hHp
  have hnx' : obj.Slot.next st dest σ' = ok nx := by rw [← hnxd]; exact W7.R.ST.next_eq σ' dest
  have hpvK : pv ≠ 0#u64 → pv ∈ K.toKLayout.slots := fun h0 => (hpv h0).1
  have hnxK : nx ≠ 0#u64 → nx ∈ K.toKLayout.slots := fun h0 => (hnx nx hnx' h0).1
  -- the edited words
  have hDw : ∀ b, EsD dest pv nx b → Aligned b ∧ SlotWd K.toKLayout b := by
    rintro b (h | h | h | h | ⟨h0, h⟩ | ⟨h0, h | h⟩) <;> rw [h]
    · exact hS.base hd
    · exact hS.word hd (by simp) (by simp)
    · exact hS.word hd (by simp) (by simp)
    · exact hS.word hd (by simp) (by simp)
    · exact hS.word (hpvK h0) (by simp) (by simp)
    · exact hS.word (hnxK h0) (by simp) (by simp)
    · exact hS.word (hnxK h0) (by simp) (by simp)
  have hDa : ∀ b, EsD dest pv nx b → Aligned b := fun b hb => (hDw b hb).1
  have hpv1 : L.mem x1 (wa dest 16#u64) = pv := by
    have hw := hDw _ (Or.inr (Or.inr (Or.inl rfl)))
    rw [k1 _ hw.1 hw.2]
    exact hpvd
  have hnx1 : W7.R.ST.NxA st x1 dest = nx := by
    have hw := hDw _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    unfold W7.R.ST.NxA
    rw [k1 _ hw.1 hw.2]
    exact hnxd
  have Ex := es_sim hDa hpv1 hnx1 (fun _ _ => rfl) hes hes
  refine ⟨EsD dest pv nx, ?_, ?_, ?_⟩
  · -- held at σ: the plan's locks, `ownP`'s slot owners
    have PE' := hp'.2.1.1.1.1
    have held : ∀ y, PHeld p y → Locks σ y := fun y ⟨j, hj, hy⟩ => hp.2.1.1.2.2.2 j y hj hy
    have hown : ∀ q o : U64, q ∈ K.toKLayout.slots → PHeld p q → o.val < 32 →
        (16 ≤ o.val ∨ (¬ TcbSlot K.toKLayout q ∧ NullOrFrame (L.mem σ' q))) →
        HeldBy (L.cpu σ) (Locks σ) (ownP K (L.mem σ) (wa q o)) := fun q o hq hh ho hw => by
      rw [← congrFun (ownDepP hK.1 hK.2 _ _ hag) _, ownP_slotW hK.1 PE' hq ho hw]
      exact held q hh
    have hw0 : ¬ TcbSlot K.toKLayout dest ∧ NullOrFrame (L.mem σ' dest) :=
      ⟨notTcbSlot_of hdO, nof_of_frame_slot hdc⟩
    have hdH := hHd (hO.nz _ hd)
    have hnH : nx ≠ 0#u64 → PHeld p nx := fun h0 => hHn nx hnx' h0
    rintro b (h | h | h | h | ⟨h0, h⟩ | ⟨h0, h | h⟩) <;> rw [h]
    · have e0 := hown dest 0#u64 hd hdH (by simp) (Or.inr hw0)
      rwa [wadd_zero (hO.fit _ hd)] at e0
    · exact hown dest 8#u64 hd hdH (by simp) (Or.inr hw0)
    · exact hown dest 16#u64 hd hdH (by simp) (Or.inl (by simp))
    · exact hown dest 24#u64 hd hdH (by simp) (Or.inl (by simp))
    · exact hown pv 24#u64 (hpvK h0) (hHp h0) (by simp) (Or.inl (by simp))
    · exact hown nx 16#u64 (hnxK h0) (hnH h0) (by simp) (Or.inl (by simp))
    · exact hown nx 24#u64 (hnxK h0) (hnH h0) (by simp) (Or.inl (by simp))
  · intro b hb hs hD
    rw [ks b hb hs, k2 b hb hs]
    exact (Ex.2 b hb hD).2.trans (k1 b hb hs)
  · intro v hMv hv
    obtain ⟨G, hM1, hRO, hKd, hN, hCl⟩ := hMv
    obtain ⟨w, hw, hMw⟩ := spec_ex_fd (W7.R.ST.cdt.empty_slot.mdbO (ar := ar) (a := a1) (cl := .Null)
      (Pw := fun _ => False) hO hM1 hRO hKd hN hCl hd (fun _ h' => h'.elim)
      fun s7 a7 _ => by rw [W7.R.ST.pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _))
    have E := es_sim (v := v) hDa hpv1 hnx1
      (fun b hb => (hv b (hDw b hb).1 (hDw b hb).2 hb).trans (k1 b (hDw b hb).1 (hDw b hb).2).symm) hes hw
    refine ⟨w.1, hMw, fun b hb hs => ⟨fun hD => ?_, fun hD => (E.2 b hb hD).1⟩⟩
    rw [ks b hb hs, k2 b hb hs]
    exact E.1 b hD

/-- **The Delete-with-PTE edit form at one accepted run** (module docstring). -/
theorem del_edit (hA : P0.ArchTotal ar) (hK : ROKP K) {e : U64 → U64} (he : EpochAP st K e) {number : I64}
    {σ σ' s' : S} {a a' : A} (hp : PrePA st Cs Ω Sg Ac Locks p K μ σ) (hp' : PrePA st Cs Ω Sg Ac Locks p K μ σ')
    (hag : ∀ x, Aligned x → x ∉ K.user → L.mem σ' x = L.mem σ x)
    (hr : syscall.handle_invocation_local st ar σ' a number p = ok (true, s', a')) :
    EdAt st K (Locks σ) (L.cpu σ) σ σ' s' :=
  del_editL hA hK he hp.toL hp'.toL hag hr

end edit

/-! ## The two slots of `fl4LocPB` and the top theorem -/

section fl4
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The PageMap slot of `fl4LocPB` for the wiring** (`pm_edit`; declines write the `IoDS` words, no slot word). -/
theorem pmSlotP_wire (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    SlotWireP st (EpochAP st) K
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK) := by
  show SlotWireP st (EpochAP st) K (pmSlotP st ar hA hm i K m hK)
  unfold pmSlotP
  by_cases h : PmPremP st i K m
  · rw [dif_pos h]
    refine ⟨fun σ σ' a r hp _ hp' g' hag hr hac => ?_, fun s x hp hx => ?_⟩
    · obtain ⟨e0, he, -⟩ := g'
      obtain ⟨b, s', a'⟩ := r
      change b = true at hac
      subst hac
      change PmPreG st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ at hp
      change PmPreG st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ' at hp'
      change syscall.handle_invocation_local st ar σ' a i.number i.p = ok (true, s', a') at hr
      exact pm_edit hA hK he hp hp' hag hr
    · have hp' : PmPreG st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m s := hp
      have N := io_narNS hp'.1.2.1.1.1.1
      rcases hx with rfl | rfl | rfl
      · exact (N.reg hp'.1.2.1.1.1.1.tA (by simp [layout.reg.FAULT_IP])).2
      · exact (N.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
      · exact (N.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2
  · rw [dif_neg h]
    exact ⟨fun _ _ _ _ hp => hp.elim, fun _ _ hp => hp.elim⟩

/-- **The Delete-with-PTE slot of `fl4LocPB` for the wiring** (`del_edit`; declines write the `IoDS` words). -/
theorem delSlotP_wire (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) :
    SlotWireP st (EpochAP st) K
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K m hK) := by
  show SlotWireP st (EpochAP st) K (delSlotP st ar hA hm i K m hK)
  unfold delSlotP
  by_cases h : DelPremP st i K m
  · rw [dif_pos h]
    refine ⟨fun σ σ' a r hp _ hp' g' hag hr hac => ?_, fun s x hp hx => ?_⟩
    · obtain ⟨e0, he, -⟩ := g'
      obtain ⟨b, s', a'⟩ := r
      change b = true at hac
      subst hac
      change PrePA st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ at hp
      change PrePA st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ' at hp'
      change syscall.handle_invocation_local st ar σ' a i.number i.p = ok (true, s', a') at hr
      exact del_edit hA hK he hp hp' hag hr
    · have hp' : PrePA st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m s := hp
      have N := io_narNS hp'.2.1.1.1.1
      rcases hx with rfl | rfl | rfl
      · exact (N.reg hp'.2.1.1.1.1.tA (by simp [layout.reg.FAULT_IP])).2
      · exact (N.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
      · exact (N.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2
  · rw [dif_neg h]
    exact ⟨fun _ _ _ _ hp => hp.elim, fun _ _ hp => hp.elim⟩

/-- **`fl4LocPB` is a wiring family** (all eleven slots in edit form). -/
theorem fl4LocPB_wire : WireFam st (EpochAP st) (fl4LocPB st ar hA hm) :=
  fl4LocPB_wireFam st ar hA hm (fun i K m hK _ => pmSlotP_wire st ar hA hm i K m hK)
    (fun i K m hK _ => delSlotP_wire st ar hA hm i K m hK)

/-- **P1's MDB field of the history along an execution of `fl4LocPB`** (module docstring; `hSer` is the ruled
per-serial-step hypothesis). -/
theorem serializable_fl4_localVP_mdb {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPB st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_mdb_of (fl4LocPB_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h

/-- **At quiescence, from Boot's `MdbST`**: a start state with the start memory's slot words and P1's `MdbST` gives
`MdbSH` of the memory at every quiescent point of the execution. -/
theorem serializable_fl4_localVP_mdbT {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hT : ∃ v : S, (∀ b, Aligned b → SlotWd K0.toKLayout b → L.mem v b = s0.mem b) ∧
      W7.R.ST.MdbST st K0.toKLayout.slots v)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPB st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) (hq : NoLoc s) :
    MdbSH st K.toKLayout s.mem := by
  obtain ⟨v, hv, hTv⟩ := hT
  obtain ⟨H, R, -, hM, hH⟩ :=
    serializable_fl4_localVP_mdb st ar hA hm h0 hA0 hB0 hM0 ⟨v, hv, hTv.mdbS⟩ hSer h
  rw [← hH hq]
  exact hM

end fl4

end

end Fl4ProofsA64.P2.E2EVA
