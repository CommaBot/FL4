/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the table and heap bundle `UtAsmHeapInA`** of a RAM
creation without a reset, at the creation start, over the slot set `OS ∪ NewSl` (the same state and slot set as the
cap-split, scheduler and spec bundles).

* the creation-window facts: every old object, table page, footprint word and IPC-buffer word is off the window.
* `utRt_relNewA`: a spec object the grown relation names is an old one, or a new object of a type that has one.
* `utRt_heapAllA`: the bundle.

Inputs beyond the creation's end facts: the destination slots were null (`dstNull`), the grown heap's facts, the
new `HighVSpace`s' words (`UtHighZW`) and the scheduler bundle (`UtAsmSchedInA`, for the spec side).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApHeapA
import Fl4ProofsA64.P3.UtApCaps2A
import Fl4ProofsA64.P3.UtApSchedA
import Fl4ProofsA64.P3.UtRtAsidA
import Fl4ProofsA64.P3.UtRtHighWordsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi nfi : U64}
  {nt us aligned dest off win : U64} {G' : MdbGhostA}

/-- A table index's word offset in an 8 KiB root. -/
theorem utPe_val2A {q i : U64} (hq : q.val + 8192 ≤ 2 ^ 64) (hi : i.val < 1024) :
    (peAF q i).val = q.val + 8 * i.val := by
  have e : (core.num.U64.wrapping_mul i 8#u64).val = 8 * i.val := by
    have sz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, UScalar.size, UScalarTy.numBits, U64.size, U64.numBits]
    rw [core.num.U64.wrapping_mul_val_eq, sz, show (8#u64 : U64).val = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold peAF
  rw [wa_valP, e]
  exact Nat.mod_eq_of_lt (by omega)

/-- `wa` of an in-bounds offset. -/
theorem utWa_valA {q K : U64} (h : q.val + K.val < 2 ^ 64) : (wa q K).val = q.val + K.val := by
  rw [wa_valP]; exact Nat.mod_eq_of_lt h

/-- **An `OS` object cap's region is off the source's free part**, and does not wrap. -/
theorem utRt_capExtA {par : U64 → Option U64} (Ut : UtInvA st OS par s)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {u : U64} (hu : u ∈ OS) {c : capability.Cap}
    (hcu : capA st s u = c) (phys : physA c = true) (nut : isUtA c = false) {q : U64} (hq : ptrA c = q) {b : Nat}
    (hb : (sizeA c).val = b) (b64 : b < 64) :
    q.val + 2 ^ b ≤ 2 ^ 64 ∧ (q.val + 2 ^ b ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ q.val) := by
  have phys' : physA (capA st s u) = true := by rw [hcu]; exact phys
  have reg := Ut.reg u hu phys'
  have no := Ut.noov x hx p sb fi false hc u hu phys'
  rw [hcu] at reg no
  have mv : (mskA (sizeA c)).val = 2 ^ b - 1 := by
    rw [mskA_val (by omega), hb]
  have two : 0 < 2 ^ b := Nat.two_pow_pos _
  have le : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have qlt : q.val < 2 ^ 64 := by
    have := q.hBounds
    simpa using this
  have tv : topA c = (q.val + (2 ^ b - 1)) % 2 ^ 64 := by
    unfold topA
    rw [wa_valP, hq, mv]
  have bv : baseA c = q.val := by unfold baseA; rw [hq]
  have fit : q.val + 2 ^ b ≤ 2 ^ 64 := by
    by_contra g
    have e : (q.val + (2 ^ b - 1)) % 2 ^ 64 = q.val + (2 ^ b - 1) - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [tv, bv, e] at reg
    omega
  have tv' : topA c = q.val + (2 ^ b - 1) := by
    rw [tv]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fit, ?_⟩
  rcases no with (g | g) | ⟨g, -⟩
  · exact Or.inl (by rw [tv'] at g; omega)
  · exact Or.inr (by rw [bv] at g; exact g)
  · rw [nut] at g; cases g

/-- A word of an `omega` heap object is neither the debug head nor a TCB's debug link. -/
theorem utRt_omegaNeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (h : b ∈ H.omega) : b ≠ nwA st s ∧ ∀ t, H t = some .tcb → b ≠ dpA t := by
  obtain ⟨-, q, k, hq, kind, g1, g2⟩ := h
  have hH : HeapOK H := J.sys.ent.heap
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have n0 := J.sq.nodes 0#u64 h0
  have d88 : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
  have hv0 : (nwA st s).val = (L.ksb s).val + 223576 := by
    rw [nodeAt_val n0 d88, debug_val]
    unfold LawfulStore.nodeBase
    simp
  have off : b.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ b.val := by
    by_cases ho : ∃ y, k = .other y
    · obtain ⟨y, rfl⟩ := ho
      simp only [HKind.bits] at g2
      rcases J.ko.2 q y hq with g | g | g | g <;> omega
    · rcases J.ko.1 q k hq (fun y e => ho ⟨y, e⟩) with g | g <;> omega
  refine ⟨fun e => ?_, fun t ht e => ?_⟩
  · rw [e, hv0] at off
    omega
  have f := hH.fits t _ ht
  simp only [HKind.bits] at f
  have dv : (dpA t).val = t.val + 3584 := by
    unfold dpA
    rw [wa_valP, show (3584#u64 : U64).val = 3584 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have ne : q ≠ t := fun e' => by
    rw [e', ht] at hq
    have ek := (Option.some.inj hq).symm
    rw [ek] at kind
    rcases kind with g | ⟨_, g⟩ | ⟨_, g⟩ | ⟨g, -⟩ <;> cases g
  have d := hH.disj q k t .tcb hq ht ne
  rw [show HKind.tcb.bits = 12 from rfl] at d
  have := congrArg UScalar.val e
  rw [dv] at this
  omega

/-- **A creation keeps the words of an old table page off its window.** -/
theorem utRt_pgKeptA {Rj : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    {q : U64} (hq : SchedPageA st Z OS s q) (fit : q.val + 4096 ≤ 2 ^ 64)
    (off : q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val)
    (i : U64) (hi : i.val < 512) : L.mem s' (peAF q i) = L.mem s (peAF q i) := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -⟩ := J.j7
  have hv : VsR (L.ksb s) Pt (peAF q i) := by
    refine Or.inl ⟨q, link q hq, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩
    · rw [wm8_valA hi]; omega
    · rw [wm8_valA hi]; omega
  refine w.2.2 _ (vr.al _ hv) fun h => ?_
  rcases h with h | ⟨-, g1, g2⟩ | h | ⟨t, ht, h⟩
  · exact vr.os _ hv h
  · rw [peAF_valA fit hi] at g1 g2
    omega
  · exact (utRt_omegaNeA J (vr.om _ hv)).1 h
  · exact (utRt_omegaNeA J (vr.om _ hv)).2 t ht h

/-- **A spec object the grown relation names is old, or a new object** (module docstring). `Zx` is `utRtZA` with some
sets emptied; `K` says which types still name their new objects. -/
theorem utRt_relNewA {Zx Z0 : XSetsA} {Tn Cn Vn : Set U64} {K : Prop}
    (eth : Zx.th = utRtThA Z.th false nt us aligned win.val) (th0 : Z0.th = Z.th)
    (eT : Zx.T = Z.T ∪ Tn) (T0 : Z0.T = Z.T) (eC : Zx.C = Z.C ∪ Cn) (C0 : Z0.C = Z.C)
    (eV : Zx.V = Z.V ∪ Vn) (V0 : Z0.V = Z.V)
    (hX : ∀ r ∈ Zx.X, r ∈ Z0.X ∨ (K ∧ r ∈ utBasesA aligned (zA nt.val us) win.val))
    (hY : ∀ r ∈ Zx.Y, r ∈ Z0.Y ∨ (K ∧ r ∈ utBasesA aligned (zA nt.val us) win.val))
    (ePp : Zx.Pp = Z0.Pp) (eS1 : Zx.S1 = Z0.S1) (eT2 : Zx.T2 = Z0.T2)
    (kth : ∀ q, UtNewA false nt us aligned win.val q → K)
    (kT : ∀ t ∈ Tn, K ∧ t ∈ utBasesA aligned (zA nt.val us) win.val)
    (kC : ∀ c ∈ Cn, K ∧ c ∈ utBasesA aligned (zA nt.val us) win.val ∧ scNameA m c = specPtr c)
    (kV : ∀ v ∈ Vn, K ∧ v ∈ utBasesA aligned (zA nt.val us) win.val)
    {Tm : Set U64} {r : ObjRef} (h : RelPA Zx (utRtMA m Tm) r) :
    RelPA Z0 m r ∨ (K ∧ UtNewSpA aligned (zA nt.val us) win.val r) := by
  have new : ∀ q ∈ utBasesA aligned (zA nt.val us) win.val, UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := by
    rintro q ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  unfold RelPA at h ⊢
  rcases h with ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ |
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · by_cases g : UtNewA false nt us aligned win.val q
    · have g' := g
      obtain ⟨-, -, -, j, hj, e⟩ := g'
      exact Or.inr ⟨kth q g, new q ⟨j, hj, e⟩⟩
    · rw [eth, utRtTh_oldA g] at hq
      exact Or.inl (Or.inl ⟨q, by rw [th0]; exact hq, rfl⟩)
  · rw [eT] at ht
    rcases ht with ht | ht
    · exact Or.inl (Or.inr (Or.inl ⟨t, by rw [T0]; exact ht, rfl⟩))
    · exact Or.inr ⟨(kT t ht).1, new t (kT t ht).2⟩
  · rw [utRtMA_scRen]
    rw [eC] at hc
    rcases hc with hc | hc
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨c, by rw [C0]; exact hc, rfl⟩)))
    · obtain ⟨k, g, e⟩ := kC c hc
      refine Or.inr ⟨k, ?_⟩
      rw [show scRenA m c = scNameA m c from rfl, e]
      exact new c g
  · rw [eV] at hv
    rcases hv with hv | hv
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, by rw [V0]; exact hv, rfl⟩))))
    · exact Or.inr ⟨(kV v hv).1, new v (kV v hv).2⟩
  · rcases hX q hq with o | ⟨k, g⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, o, rfl⟩)))))
    · exact Or.inr ⟨k, new q g⟩
  · rcases hY q hq with o | ⟨k, g⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, o, rfl⟩))))))
    · exact Or.inr ⟨k, new q g⟩
  · rw [ePp] at hq
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩)))))))
  · rw [eS1] at hq
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))))))
  · rw [eT2] at hq
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))))))))

/-- Emptying the Stage-1 tables names no more objects. -/
theorem utRelS1_monoA {r : ObjRef} (h : RelPA { Z with S1 := ∅ } m r) : RelPA Z m r := by
  unfold RelPA at h ⊢
  rcases h with h | h | h | h | h | h | h | ⟨q, hq, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact absurd hq (Set.notMem_empty _)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- A type whose new objects are not in the typed heap. -/
def UtTabNtA (nt : U64) : Prop := nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 13 ∨ nt.val = 14

set_option maxHeartbeats 4000000 in
/-- **The table and heap bundle of a RAM creation at its start** (module docstring). -/
theorem utRt_heapAllA {Rj : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    -- the destination slots were empty
    (dstNull : ∀ j < win.val, capA st s (djA dest off j) = .Null)
    -- the revocable bits of the kept slots (J5 context, supplied by the assembly)
    (hrevK : ∀ y ∈ OS, capA st s y = capA st s' y → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    -- the grown heap
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    -- the new `HighVSpace`s' words
    (HW : nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val s')
    -- the spec body
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64) (hsc : nt.val = 5 → 7 ≤ us.val)
    {srcSlot : CslotPtr} {slots : List CslotPtr} {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ).1)
    -- the cap-split and scheduler bundles
    (I : UtAsmCapsInA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) H H' OS
      (OS ∪ NewSl false nt us aligned win) s s' x p sb fi nfi nt us aligned win.val)
    (Sch : UtAsmSchedInA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) s s' σ r.2 m
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)) (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val)
      (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain) n) :
    UtAsmHeapInA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) H H' OS
      (OS ∪ NewSl false nt us aligned win) Rp (UtOfTyA 3 nt us aligned win.val) (UtOfTyA 2 nt us aligned win.val)
      (UtOfTyA 6 nt us aligned win.val) Bf stack
      (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then [] else stack c) s s' σ r.2 m
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)) x p sb fi nt us aligned win.val := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have hH : HeapOK H := J.sys.ent.heap
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have Ut := hT.ut
  have fit := W.fit
  -- the new objects
  have bj : ∀ j < win.val, aligned.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro j hj
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have e : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
      have := Nat.two_pow_pos (zA nt.val us).val
      omega)
    omega
  have base : ∀ q ∈ utBasesA aligned (zA nt.val us) win.val, aligned.val ≤ q.val ∧
      q.val + 2 ^ (zA nt.val us).val ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro q ⟨j, hj, rfl⟩
    exact bj j hj
  have z12 : nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 12 → 2 ^ (zA nt.val us).val = 4096 := fun h => by
    rw [(utZa_pageA hn hus).1 h]; norm_num
  have z13 : nt.val = 13 ∨ nt.val = 14 → 2 ^ (zA nt.val us).val = 8192 := fun h => by
    rw [(utZa_pageA hn hus).2 h]; norm_num
  have z1 : nt.val = 1 → 2 ^ (zA nt.val us).val = 4096 := fun h => by
    have e : (zA nt.val us).val = 12 := by rw [h]; exact zA_1 us
    rw [e]; norm_num
  -- old pages and roots are off the window
  have pgFit : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.T2 ∨ q ∈ Z.V → q.val + 4096 ≤ 2 ^ 64 ∧
      (q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) := by
    intro q hq
    have hq' : q ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V := by
      rcases hq with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    obtain ⟨o, y, ho, k1, k2⟩ := J.setsInH.pages q hq'
    have f := hH.fits o _ ho
    simp only [HKind.bits] at f
    refine ⟨by omega, Cl.obj q 4096 (Or.inl ⟨rfl, ?_⟩)⟩
    rcases hq with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have rtFit : ∀ q, q ∈ Z.X ∨ q ∈ Z.Y → q.val + 8192 ≤ 2 ^ 64 ∧
      (q.val + 8192 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) := by
    intro q hq
    obtain ⟨o, y, ho, k1, k2⟩ := J.setsInH.roots q hq
    have f := hH.fits o _ ho
    simp only [HKind.bits] at f
    exact ⟨by omega, Cl.obj q 8192 (Or.inr (Or.inl ⟨rfl, hq⟩))⟩
  -- a word of a page in or off the window
  have peOff : ∀ q : U64, q.val + 4096 ≤ 2 ^ 64 →
      (q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) → ∀ i : U64,
      i.val < 512 → ¬ (aligned.val ≤ (peAF q i).val ∧
        (peAF q i).val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro q f o i hi g
    rw [peAF_valA f hi] at g
    omega
  have peIn : ∀ q : U64, aligned.val ≤ q.val → q.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val →
      ∀ i : U64, i.val < 512 → aligned.val ≤ (peAF q i).val ∧
        (peAF q i).val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro q g1 g2 i hi
    rw [peAF_valA (by omega) hi]
    omega
  -- the second page of a root
  have wa4 : ∀ q : U64, q.val + 8192 ≤ 2 ^ 64 → (wa q 4096#u64).val = q.val + 4096 := by
    intro q f
    have e : (4096#u64 : U64).val = 4096 := rfl
    rw [utWa_valA (by rw [e]; omega), e]
  -- the old footprint is off the window
  have footOff : ∀ b, FootA (L := L) Z s b →
      ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    fun b h => ut_foot_regionA J Cl h
  have footS1 : ∀ b, FootA (L := L) { Z with S1 := ∅ } s b →
      ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    fun b h => footOff b (FootA.s1_monoA h)
  -- IPC buffers are off the window
  have bufOff : ∀ b, BufW Bf b →
      ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := fun b hb =>
    ut_where_regionA J Cl (ut_rd_whereA J (N := N) (E := E) (Rp := Rp) (Bf := Bf)
      (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hb))))))
  -- the new sets by type
  have ofT : ∀ k q, q ∈ UtOfTyA k nt us aligned win.val →
      nt.val = k ∧ q ∈ utBasesA aligned (zA nt.val us) win.val := fun _ _ h => h
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  -- the spec side
  have N' := Sch.spec
  have specNew : ∀ j < win.val, t ≠ .untyped →
      r.2.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ.curDomain) := by
    intro j hj tn
    have o := N'.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨tn, j, hj, rfl⟩
    rw [utNewDA_ne tn] at o
    exact o
  have specKeep : ∀ q ko, σ.kheap q = some ko → (∀ rr cs, ko ≠ .cnode rr cs) → r.2.kheap q = some ko := N'.keep
  have ty8 : nt.val = 8 → t = .archObject .vspaceObj := fun e => by
    rw [e] at htt; simpa [objTypeOfA, archDataToObjType, eq_comm] using htt
  have ty11 : nt.val = 11 → t = .archObject .pageTableObj := fun e => by
    rw [e] at htt; simpa [objTypeOfA, archDataToObjType, eq_comm] using htt
  have ty12 : nt.val = 12 → t = .archObject .vcpuObj := fun e => by
    rw [e] at htt; simpa [objTypeOfA, archDataToObjType, eq_comm] using htt
  have ty13 : nt.val = 13 → t = .archObject (.ext .stage2VSpaceObj) := fun e => by
    rw [e] at htt; simpa [objTypeOfA, eq_comm] using htt
  have ty14 : nt.val = 14 → t = .archObject (.ext .highVSpaceObj) := fun e => by
    rw [e] at htt; simpa [objTypeOfA, eq_comm] using htt
  -- the grown sets by name
  generalize hZ' : utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
    (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val) = Z' at I Sch ⊢
  have eth : Z'.th = utRtThA Z.th false nt us aligned win.val := by rw [← hZ']; rfl
  have eT : Z'.T = Z.T ∪ UtOfTyA 1 nt us aligned win.val := by rw [← hZ']; rfl
  have eC : Z'.C = Z.C ∪ UtOfTyA 5 nt us aligned win.val := by rw [← hZ']; rfl
  have eV : Z'.V = Z.V ∪ UtOfTyA 12 nt us aligned win.val := by rw [← hZ']; rfl
  have eX : Z'.X = Z.X ∪ utXNewA nt aligned (zA nt.val us) win.val := by rw [← hZ']; rfl
  have eY : Z'.Y = Z.Y ∪ utYNewA nt aligned (zA nt.val us) win.val := by rw [← hZ']; rfl
  have eS : Z'.S1 = Z.S1 ∪ utS1NewA nt aligned (zA nt.val us) win.val := by rw [← hZ']; rfl
  have ePp : Z'.Pp = Z.Pp := by rw [← hZ']; rfl
  have eT2 : Z'.T2 = Z.T2 := by rw [← hZ']; rfl
  have eCs : Z'.Cs = Z.Cs := by rw [← hZ']; rfl
  have ksb' : L.ksb s' = L.ksb s := w.1
  have cpu' : L.cpu s' = L.cpu s := w.2.1
  -- a new slot word of the typed heap
  have slotNew : ∀ q, UtNewA false nt us aligned win.val q → ∀ y : U64, ∀ i : Nat,
      32 * i + 32 ≤ 2 ^ (zA nt.val us).val → y = slotAddrA (specPtr q) (BitVec.ofNat 64 i) →
      ∀ v : U64, (v = y ∨ v = wa y 8#u64 ∨ v = wa y 16#u64 ∨ v = wa y 24#u64) →
      aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro q ⟨-, -, -, j, hj, rfl⟩ y i hi ey v hv
    have g := bj j hj
    have yv : y.val = (bjA aligned (zA nt.val us) j).val + 32 * i := by
      rw [ey]; exact slotAddrA_valN (by omega)
    have o : ∀ K : U64, K.val ≤ 24 → (wa y K).val = y.val + K.val := fun K hK => utWa_valA (by omega)
    rcases hv with rfl | rfl | rfl | rfl
    · omega
    · have := o 8#u64 (by simp)
      have e : (8#u64 : U64).val = 8 := rfl
      omega
    · have := o 16#u64 (by simp)
      have e : (16#u64 : U64).val = 16 := rfl
      omega
    · have := o 24#u64 (by simp)
      have e : (24#u64 : U64).val = 24 := rfl
      omega
  have slotF : ∀ y, SlotWA Z'.th y → SlotWA Z.th y ∨ (¬ UtTabNtA nt ∧
      ∀ v : U64, (v = y ∨ v = wa y 8#u64 ∨ v = wa y 16#u64 ∨ v = wa y 24#u64) →
        aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro y hy
    rw [eth] at hy
    have notab : ∀ q, UtNewA false nt us aligned win.val q → ¬ UtTabNtA nt := fun q g h => by
      have := g.2.2.1
      unfold UtTabNtA at h
      omega
    have cnz : ∀ q rr, UtNewA false nt us aligned win.val q → ObjKindA.cnode rr = utKindA nt us →
        rr = us.val ∧ (zA nt.val us).val = us.val + 5 := by
      intro q rr _ ek
      unfold utKindA at ek
      split_ifs at ek with e1 e4
      cases ek
      refine ⟨rfl, ?_⟩
      rw [zA_valA nt us hn hus]; simp [zOfA, e4, Nat.add_comm]
    have cn : ∀ q rr, utRtThA Z.th false nt us aligned win.val q = some (.cnode rr) → ∀ i < 2 ^ rr,
        y = slotAddrA (specPtr q) (BitVec.ofNat 64 i) → Z.th q = some (.cnode rr) ∨ (¬ UtTabNtA nt ∧
          ∀ v : U64, (v = y ∨ v = wa y 8#u64 ∨ v = wa y 16#u64 ∨ v = wa y 24#u64) →
            aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
      intro q rr hq i hi ey
      rcases utRtTh_splitA hq with ⟨-, o⟩ | ⟨g, ek⟩
      · exact Or.inl o
      obtain ⟨er, ez⟩ := cnz q rr g ek
      refine Or.inr ⟨notab q g, slotNew q g y i ?_ ey⟩
      rw [ez, pow_add, ← er]
      omega
    rcases hy with ⟨q, ⟨rr, hq, i, hi, ey⟩ | ⟨hq, i, hi, ey⟩⟩ | ⟨q, rr, hq, idx, hl, ey⟩
    · exact (cn q rr hq i hi ey).imp (fun o => Or.inl ⟨q, Or.inl ⟨rr, o, i, hi, ey⟩⟩) id
    · rcases utRtTh_splitA hq with ⟨-, o⟩ | ⟨g, ek⟩
      · exact Or.inl (Or.inl ⟨q, Or.inr ⟨o, i, hi, ey⟩⟩)
      have e1 : nt.val = 1 := by
        unfold utKindA at ek
        split_ifs at ek with e1 e4
        exact e1
      refine Or.inr ⟨notab q g, slotNew q g y i ?_ ey⟩
      rw [z1 e1]
      unfold tcbSlotsA at hi
      omega
    · have l64 : idx.length ≤ 64 := by
        rcases utRtTh_splitA hq with ⟨-, o⟩ | ⟨g, ek⟩
        · have h := J.j.1.place.fit q _ o
          simp only [ObjKindA.size] at h
          have : 2 ^ (rr + 5) ≤ 2 ^ 64 := by omega
          have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
          omega
        · have := (cnz q rr g ek).1
          omega
      have ey' : y = slotAddrA (specPtr q) (BitVec.ofNat 64 (blvA idx)) := by
        rw [ey, ofBlA_eq l64]
      exact (cn q rr hq (blvA idx) (hl ▸ blvA_lt idx) ey').imp
        (fun o => Or.inr ⟨q, rr, o, idx, hl, ey⟩) id
  -- the new TCB, SC and VCPU words
  have tcbF : ∀ u ∈ Z'.T, u ∈ Z.T ∨ (¬ UtTabNtA nt ∧ ∀ v : U64, (v = stA u ∨ v = scA u ∨ v = affA u ∨
      v = wa u 3664#u64 ∨ v = runVcpuA u ∨ v = prioA u ∨ v = domA u) →
      aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro u hu
    rw [eT] at hu
    rcases hu with hu | hu
    · exact Or.inl hu
    obtain ⟨e1, g⟩ := ofT _ _ hu
    have gu := base u g
    have ezgu := z1 e1
    have o : ∀ K : U64, K.val < 4096 → aligned.val ≤ (wa u K).val ∧
        (wa u K).val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
      intro K hK
      rw [utWa_valA (by omega)]
      omega
    refine Or.inr ⟨fun h => by unfold UtTabNtA at h; omega, fun v hv => ?_⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [stA_eq]; exact o _ (by simp)
    · exact o 3464#u64 (by simp)
    · exact o 3520#u64 (by simp)
    · exact o 3664#u64 (by simp)
    · exact o 3672#u64 (by simp)
    · exact o 3448#u64 (by simp)
    · exact o 3432#u64 (by simp)
  have scF : ∀ c ∈ Z'.C, c ∈ Z.C ∨ (¬ UtTabNtA nt ∧ ∀ v : U64, (v = wa c 24#u64 ∨ v = wa c 72#u64) →
      aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro c hc'
    rw [eC] at hc'
    rcases hc' with hc' | hc'
    · exact Or.inl hc'
    obtain ⟨e5, g⟩ := ofT _ _ hc'
    have gu := base c g
    have big : 128 ≤ 2 ^ (zA nt.val us).val := by
      have ez : (zA nt.val us).val = us.val := by rw [zA_valA nt us hn hus, e5]; unfold zOfA; simp
      rw [ez, show (128 : Nat) = 2 ^ 7 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (hsc e5)
    have o : ∀ K : U64, K.val < 128 → aligned.val ≤ (wa c K).val ∧
        (wa c K).val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
      intro K hK
      rw [utWa_valA (by omega)]
      omega
    refine Or.inr ⟨fun h => by unfold UtTabNtA at h; omega, fun v hv => ?_⟩
    rcases hv with rfl | rfl
    · exact o 24#u64 (by simp)
    · exact o 72#u64 (by simp)
  have vcF : ∀ v ∈ Z'.V, v ∈ Z.V ∨ (¬ UtTabNtA nt ∧ ∀ b : U64, (b = v ∨ b = wa v 24#u64) →
      aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro v hv
    rw [eV] at hv
    rcases hv with hv | hv
    · exact Or.inl hv
    obtain ⟨e12, g⟩ := ofT _ _ hv
    have gu := base v g
    have ezgu := z12 (by omega)
    have e24 : (24#u64 : U64).val = 24 := rfl
    refine Or.inr ⟨fun h => by unfold UtTabNtA at h; omega, fun b hb => ?_⟩
    rcases hb with rfl | rfl
    · omega
    · rw [utWa_valA (by rw [e24]; omega), e24]
      omega
  -- the footprint splits
  have F : UtFootNewA { Z with S1 := ∅ } { Z' with S1 := ∅ }
      (fun v => (nt.val ≠ 8 ∧ nt.val ≠ 11) ∧
        aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    have nt' : ¬ UtTabNtA nt → nt.val ≠ 8 ∧ nt.val ≠ 11 := fun h => by unfold UtTabNtA at h; omega
    refine
      { slot := fun y hy => (slotF y hy).imp id (fun g v hv => ⟨nt' g.1, g.2 v hv⟩)
        cs := eCs
        pp := ePp
        t2 := eT2
        tcb := fun u hu => (tcbF u hu).imp id (fun g v hv => ⟨nt' g.1, g.2 v hv⟩)
        sc := fun c hc' => (scF c hc').imp id (fun g v hv => ⟨nt' g.1, g.2 v hv⟩)
        vcpu := fun v hv => (vcF v hv).imp id (fun g b hb => ⟨nt' g.1, g.2 b hb⟩)
        s1 := fun q hq => absurd hq (Set.notMem_empty _)
        y := fun y hy => ?_
        x := fun q hq => ?_ }
    · change y ∈ Z'.Y at hy
      rw [eY] at hy
      rcases hy with hy | ⟨e14, g⟩
      · exact Or.inl hy
      have gu := base y g
      have ezgu := z13 (Or.inr e14)
      have e4 := wa4 y (by omega)
      have k : nt.val ≠ 8 ∧ nt.val ≠ 11 := by omega
      refine Or.inr ⟨fun i hi => ⟨k, peIn _ (by omega) (by omega) i hi⟩, ⟨k, peIn y (by omega) (by omega) _ (by simp)⟩,
        fun i hi => ⟨k, peIn y (by omega) (by omega) i (by omega)⟩⟩
    · change q ∈ Z'.X at hq
      rw [eX] at hq
      rcases hq with hq | ⟨e13, g⟩
      · exact Or.inl hq
      have gu := base q g
      have ezgu := z13 (Or.inl e13)
      have e4 := wa4 q (by omega)
      have k : nt.val ≠ 8 ∧ nt.val ≠ 11 := by omega
      exact Or.inr fun i hi => ⟨⟨k, peIn q (by omega) (by omega) i hi⟩, ⟨k, peIn _ (by omega) (by omega) i hi⟩⟩
  have Fe : UtFootNewA (extZA Z) (extZA Z')
      (fun v => ¬ UtTabNtA nt ∧
        aligned.val ≤ v.val ∧ v.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    { slot := fun y hy => (slotF y hy).imp id (fun g v hv => ⟨g.1, g.2 v hv⟩)
      cs := eCs
      pp := ePp
      t2 := rfl
      tcb := fun u hu => (tcbF u hu).imp id (fun g v hv => ⟨g.1, g.2 v hv⟩)
      sc := fun c hc' => (scF c hc').imp id (fun g v hv => ⟨g.1, g.2 v hv⟩)
      vcpu := fun v hv => (vcF v hv).imp id (fun g b hb => ⟨g.1, g.2 b hb⟩)
      s1 := fun q hq => absurd hq (Set.notMem_empty _)
      y := fun y hy => absurd hy (Set.notMem_empty _)
      x := fun q hq => absurd hq (Set.notMem_empty _) }
  -- the new objects the relation names
  have kC : ∀ (K : Prop), (nt.val = 5 → K) → ∀ c ∈ UtOfTyA 5 nt us aligned win.val,
      K ∧ c ∈ utBasesA aligned (zA nt.val us) win.val ∧ scNameA m c = specPtr c := fun K k c hc' =>
    ⟨k (ofT _ _ hc').1, (ofT _ _ hc').2, Sch.newSc.nameEq c hc'⟩
  have kN : ∀ (K : Prop) (i : Nat), (nt.val = i → K) → ∀ q ∈ UtOfTyA i nt us aligned win.val,
      K ∧ q ∈ utBasesA aligned (zA nt.val us) win.val := fun K i k q hq => ⟨k (ofT _ _ hq).1, (ofT _ _ hq).2⟩
  have relS1 : ∀ q, RelPA { Z' with S1 := ∅ } (utRtMA m (UtOfTyA 1 nt us aligned win.val)) q →
      RelPA { Z with S1 := ∅ } m q ∨
        ((nt.val ≠ 8 ∧ nt.val ≠ 11) ∧ UtNewSpA aligned (zA nt.val us) win.val q) := by
    intro q h
    refine utRt_relNewA (Z := Z) (Zx := { Z' with S1 := ∅ }) (Z0 := { Z with S1 := ∅ })
      (K := nt.val ≠ 8 ∧ nt.val ≠ 11) (nt := nt) (us := us) (aligned := aligned) (win := win) eth rfl eT rfl eC rfl
      eV rfl (fun v hv => ?_) (fun v hv => ?_) ePp rfl eT2 (fun v g => ?_) (kN _ 1 (by omega)) (kC _ (by omega))
      (kN _ 12 (by omega)) h
    · change v ∈ Z'.X at hv
      rw [eX] at hv
      exact hv.imp id fun g => ⟨by have := g.1; omega, g.2⟩
    · change v ∈ Z'.Y at hv
      rw [eY] at hv
      exact hv.imp id fun g => ⟨by have := g.1; omega, g.2⟩
    · have := g.2.2.1
      omega
  have relExt : ∀ q, RelPA (extZA Z') (utRtMA m (UtOfTyA 1 nt us aligned win.val)) q →
      RelPA (extZA Z) m q ∨ (¬ UtTabNtA nt ∧ UtNewSpA aligned (zA nt.val us) win.val q) := by
    intro q h
    have k : ∀ i : Nat, i ≠ 8 → i ≠ 11 → i ≠ 13 → i ≠ 14 → nt.val = i → ¬ UtTabNtA nt := by
      intro i a b c d e g
      unfold UtTabNtA at g
      omega
    refine utRt_relNewA (Z := Z) (Zx := extZA Z') (Z0 := extZA Z) (K := ¬ UtTabNtA nt) (nt := nt) (us := us)
      (aligned := aligned) (win := win) eth rfl eT rfl eC rfl eV rfl
      (fun v hv => absurd hv (Set.notMem_empty _)) (fun v hv => absurd hv (Set.notMem_empty _)) ePp rfl rfl
      (fun v g => ?_) (kN _ 1 (k 1 (by omega) (by omega) (by omega) (by omega)))
      (kC _ (k 5 (by omega) (by omega) (by omega) (by omega)))
      (kN _ 12 (k 12 (by omega) (by omega) (by omega) (by omega))) h
    have := g.2.2.1
    unfold UtTabNtA
    omega
  -- an object the old relation names is at no new address
  have oldRel : ∀ q, RelPA Z m q → ¬ UtNewSpA aligned (zA nt.val us) win.val q := fun q h =>
    utRt_relOffA (m := m) J Cl W rfl rfl anchor h
  have newAt : ∀ q : U64, UtNewSpA aligned (zA nt.val us) win.val (specPtr q) →
      q ∈ utBasesA aligned (zA nt.val us) win.val := by
    rintro q ⟨j, hj, e⟩
    exact ⟨j, hj, ut_specPtr_injA e⟩
  -- the new Stage-1 tables are off the grown footprint
  have newTab : nt.val = 8 ∨ nt.val = 11 → ∀ q ∈ utBasesA aligned (zA nt.val us) win.val,
      TabOffA (L := L) Z' (utRtMA m (UtOfTyA 1 nt us aligned win.val)) s' q := by
    intro ty q hq
    have gq := base q hq
    have ezgq := z12 (by omega)
    refine ⟨fun i hi k => ?_, fun v hv e => ?_⟩
    · rcases utRt_footSplitA F ksb' cpu' k with o | g
      · exact footS1 _ o (peIn q (by omega) (by omega) i hi)
      · have := g.1; omega
    · rcases relS1 v hv with o | ⟨g, -⟩
      · refine oldRel v (utRelS1_monoA o) ?_
        obtain ⟨j, hj, ej⟩ := hq
        exact ⟨j, hj, e.trans (congrArg specPtr ej)⟩
      · omega
  -- an old table page off the window stays off the grown footprint
  have oldTab : ∀ q : U64, q.val + 4096 ≤ 2 ^ 64 →
      (q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) →
      TabOffA (L := L) Z m s q →
      TabOffA (L := L) Z' (utRtMA m (UtOfTyA 1 nt us aligned win.val)) s' q := by
    intro q f off O
    refine ⟨fun i hi k => ?_, fun v hv e => ?_⟩
    · rcases utRt_footSplitA F ksb' cpu' k with o | g
      · exact O.mem i hi o
      · exact peOff q f off i hi g.2
    · rcases relS1 v hv with o | ⟨-, g⟩
      · exact O.obj v o e
      · rw [e] at g
        have := base q (newAt q g)
        have := Nat.two_pow_pos (zA nt.val us).val
        omega
  -- an unmapped table of a kept cap
  have unmKept : ∀ ty q, SchedPageA st Z OS s q → q.val + 4096 ≤ 2 ^ 64 →
      (q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) →
      UnmTabA st Z m s σ ty q → UnmTabA st Z' (utRtMA m (UtOfTyA 1 nt us aligned win.val)) s' r.2 ty q := by
    intro ty q pg f off O
    obtain ⟨tb, hk, hty, he⟩ := O.spec
    refine ⟨fun i hi => ?_, ⟨tb, specKeep _ _ hk (fun _ _ e => by cases e), hty, he⟩, oldTab q f off O.off⟩
    rw [utRt_pgKeptA J w pg f off i hi]
    exact O.inv i hi
  have capExt : ∀ u ∈ OS, ∀ c, capA st s u = c → physA c = true → isUtA c = false → ∀ q : U64, ptrA c = q →
      ∀ b : Nat, (sizeA c).val = b → b < 64 → q.val + 2 ^ b ≤ 2 ^ 64 ∧
        (q.val + 2 ^ b ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) := by
    intro u hu c hcu phys nut q hq b hb b64
    obtain ⟨f, o⟩ := utRt_capExtA Ut hx hc hu hcu phys nut hq hb b64
    refine ⟨f, ?_⟩
    rcases o with o | o
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have pw12 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have pw13 : (2 : Nat) ^ 13 = 8192 := by norm_num
  have peZero : ¬ WKA nt → ∀ j < win.val, ∀ i : U64, i.val < 1024 → 8 * i.val + 8 ≤ 2 ^ (zA nt.val us).val →
      3 ≤ (zA nt.val us).val → 4096 ≤ 2 ^ (zA nt.val us).val → i.val < 512 ∨ 8192 ≤ 2 ^ (zA nt.val us).val →
      L.mem s' (peAF (bjA aligned (zA nt.val us) j) i) = 0#u64 := by
    intro wk j hj i hi ib h3 h4 f
    have g := bj j hj
    have ev : (peAF (bjA aligned (zA nt.val us) j) i).val = (bjA aligned (zA nt.val us) j).val + 8 * i.val := by
      rcases f with f | f
      · exact peAF_valA (by omega) f
      · exact utPe_val2A (by omega) hi
    exact utRt_newZeroA J hx hc W h1 h2 Ec wk hj h3 (by omega) ib ev
  have dbit0 : dBitA (0#u64) 0 = false := by decide
  have newS1 : ∀ q ∈ utS1NewA nt aligned (zA nt.val us) win.val,
      nt.val = 8 ∧ q ∈ utBasesA aligned (zA nt.val us) win.val := fun _ h => h
  refine
    { nt15 := hn
      ksb := ksb'
      cpu := cpu'
      src' := Or.inl hx
      kept := fun u hu ne nn => ⟨Or.inl hu, Ec.keep u hu ne (fun j hj e => nn (by rw [e]; exact dstNull j hj))⟩
      tcbSub := fun t h => by rw [eT]; exact Or.inl h
      heapN := fun q hq => by
        obtain ⟨e, j, hj, rfl⟩ := ofT _ _ hq
        exact hnew j hj _ (by rw [e]; rfl)
      heapE := fun q hq => by
        obtain ⟨e, j, hj, rfl⟩ := ofT _ _ hq
        exact hnew j hj _ (by rw [e]; rfl)
      heapR := fun q hq => by
        obtain ⟨e, j, hj, rfl⟩ := ofT _ _ hq
        exact hnew j hj _ (by rw [e]; rfl)
      scName := fun _ => rfl
      idleSc := fun _ => rfl
      scSplit := fun c hc' => ?_
      thSplit := fun q z h => Or.inr (utRtTh_posA J.thPos q z (by rw [eth] at h; exact h))
      ptNew := fun q hq => ?_
      pagesNew := fun q hq => ?_
      rootsNew := fun q hq => ?_
      vsVcSplit := fun b hb hv => ?_
      unmT := fun u hu q asid va e _ O => by
        have g := capExt u hu _ e (physA_of rfl) rfl q (ptrA_of rfl) 12 (by rw [sizeA_of rfl]; rfl) (by omega)
        rw [pw12] at g
        exact unmKept _ q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inl ⟨_, _, _, e⟩⟩))))))) g.1 g.2 O
      unmP := fun u hu q asid e _ O => by
        have g := capExt u hu _ e (physA_of rfl) rfl q (ptrA_of rfl) 12 (by rw [sizeA_of rfl]; rfl) (by omega)
        rw [pw12] at g
        exact unmKept _ q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inl ⟨_, _, e⟩)⟩))))))) g.1 g.2 O
      unmS := fun u hu q asid va e _ O => by
        have g := capExt u hu _ e (physA_of rfl) rfl q (ptrA_of rfl) 13 (by rw [sizeA_of rfl]; simp [fl4_abi.consts.bits.STAGE2_VSPACE, fl4_abi.consts.bits.HIGH_VSPACE]) (by omega)
        rw [pw13] at g
        have e4 := wa4 q g.1
        have pg0 : SchedPageA st Z OS s q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, e⟩))⟩))))))
        have pg1 : SchedPageA st Z OS s (wa q 4096#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, e, rfl⟩)))⟩))))))
        obtain ⟨es, hk, he⟩ := O.spec
        refine ⟨fun i hi => ?_, es, specKeep _ _ hk (fun _ _ e => by cases e), he⟩
        by_cases lo : i.val < 512
        · rw [utRt_pgKeptA J w pg0 (by omega) (by omega) i lo]
          exact O.inv i hi
        · obtain ⟨j, hj, ej⟩ := peAF_hiA q i (by omega) hi
          rw [ej, utRt_pgKeptA J w pg1 (by omega) (by omega) j hj, ← ej]
          exact O.inv i hi
      unmH := fun u hu q asid e _ O => by
        have g := capExt u hu _ e (physA_of rfl) rfl q (ptrA_of rfl) 13 (by rw [sizeA_of rfl]; simp [fl4_abi.consts.bits.STAGE2_VSPACE, fl4_abi.consts.bits.HIGH_VSPACE]) (by omega)
        rw [pw13] at g
        have e4 := wa4 q g.1
        have pg1 : SchedPageA st Z OS s (wa q 4096#u64) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, e, rfl⟩)))⟩))))))
        obtain ⟨l1, hk, he⟩ := O.spec
        refine ⟨fun i hi => ?_, l1, specKeep _ _ hk (fun _ _ e => by cases e), he⟩
        rw [utRt_pgKeptA J w pg1 (by omega) (by omega) i hi]
        exact O.inv i hi
      newT := fun e j hj => by
        have et := ty11 e
        have hq : bjA aligned (zA nt.val us) j ∈ utBasesA aligned (zA nt.val us) win.val := ⟨j, hj, rfl⟩
        have ez : (zA nt.val us).val = 12 := (utZa_pageA hn hus).1 (Or.inr (Or.inl e))
        refine ⟨fun i hi => ?_, ?_, newTab (Or.inr e) _ hq⟩
        · rw [peZero (by unfold WKA; omega) j hj i (by omega) (by rw [ez, pw12]; omega) (by omega) (by rw [ez, pw12]) (Or.inl hi)]
          exact dbit0
        · have o := specNew j hj (by rw [et]; simp)
          rw [et] at o
          exact ⟨_, o, rfl, fun _ _ => rfl⟩
      newP := fun e j hj => by
        have et := ty8 e
        have hq : bjA aligned (zA nt.val us) j ∈ utBasesA aligned (zA nt.val us) win.val := ⟨j, hj, rfl⟩
        have ez : (zA nt.val us).val = 12 := (utZa_pageA hn hus).1 (Or.inl e)
        refine ⟨fun i hi => ?_, ?_, newTab (Or.inl e) _ hq⟩
        · rw [peZero (by unfold WKA; omega) j hj i (by omega) (by rw [ez, pw12]; omega) (by omega) (by rw [ez, pw12]) (Or.inl hi)]
          exact dbit0
        · have o := specNew j hj (by rw [et]; simp)
          rw [et] at o
          exact ⟨_, o, rfl, fun _ _ => rfl⟩
      newS := fun e j hj => by
        have et := ty13 e
        have ez : (zA nt.val us).val = 13 := (utZa_pageA hn hus).2 (Or.inl e)
        have g := bj j hj
        have ezg := z13 (Or.inl e)
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [peZero (by unfold WKA; omega) j hj i hi (by rw [ez, pw13]; omega) (by omega) (by rw [ez, pw13]; omega) (Or.inr (by rw [ez, pw13]))]
          exact dbit0
        · have o := specNew j hj (by rw [et]; simp)
          rw [et] at o
          exact ⟨_, o, fun _ => rfl⟩
      newH := fun e j hj => by
        have et := ty14 e
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [((HW e) j hj).2.2 i hi]
          exact dbit0
        · have o := specNew j hj (by rw [et]; simp)
          rw [et] at o
          exact ⟨_, o, fun _ => rfl⟩
      tabFoot := ⟨_, F, fun q hq i hi g => ?_, fun q hq => ?_⟩
      tabObj := fun q hq v hv e => ?_
      extFoot := ⟨_, Fe, fun q hq i hi g => ?_, fun q hq => ?_⟩
      extObj := fun q hq h => ?_
      bufOs := fun b hb h => ?_
      bufVs := fun b hb h => ?_
      bufPg := fun b hb q hq o ho o8 e => ?_
      bufVc := fun b hb v hv o ho ho8 e => ?_
      deadV := fun v hv => ?_
      deadR := fun q hq c hc' hs => ?_
      deadY := fun q hq y e => by
        rcases hq with hq | hq
        · obtain ⟨x, hk, -⟩ := J.ep.reply q hq
          have := (specKeep _ _ hk (fun _ _ e => by cases e)).symm.trans e
          cases this
          exact Or.inl ⟨hq, hk⟩
        · obtain ⟨e6, j, hj, rfl⟩ := ofT _ _ hq
          have et : t = .replyObject := by
            rw [e6] at htt; simpa [objTypeOfA, eq_comm] using htt
          have o := specNew j hj (by rw [et]; simp)
          rw [e, et] at o
          simp only [defaultObject, Option.some.injEq, KernelObject.reply.injEq] at o
          exact Or.inr (by rw [o]; rfl)
      asid := utRtBody_asidA hr
      deadT := fun u hu => ?_
      deadW := Sch.vcw
      revK := hrevK
      frSplit := ⟨fun y => ∃ j < win.val, capA st s' y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false,
        fun y hy hk => ?_, fun y z ⟨j, _, ey⟩ ⟨l, _, ez⟩ fy kz => ?_⟩
      devSplit := fun y hy q size rights mapped ept asid va h => ?_
      devKeep := fun q hq => ?_ }
  · -- scSplit
    rw [eC] at hc'
    rcases hc' with hc' | hc'
    · obtain ⟨y, k, hk, -⟩ := J.j.1.sch.sc c hc'
      refine Or.inl ⟨hc', ?_⟩
      show r.2.kheap (scRenA m c) = σ.kheap (scRenA m c)
      rw [hk]
      exact specKeep _ _ hk (fun _ _ e => by cases e)
    · obtain ⟨e5, j, hj, ej⟩ := ofT _ _ hc'
      have et : t = .schedContextObject := (objTypeOfA_some htt us.val).2.2.2.2.2.2 e5
      refine Or.inr ⟨us.val, ?_, hsc e5, ?_⟩
      · rw [ej]; exact hnew j hj _ (by rw [e5]; rfl)
      · show r.2.kheap (scNameA m c) = _
        rw [Sch.newSc.nameEq c hc', ej]
        have o := specNew j hj (by rw [et]; simp)
        rw [et] at o
        exact o
  · -- ptNew
    rw [ePp, eS] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    obtain ⟨ty, j, hj, rfl⟩ := newS1 q hq
    refine Or.inr ⟨_, 12, hnew j hj _ (by rw [ty]; rfl), le_rfl, by norm_num⟩
  · -- pagesNew
    rw [ePp, eS, eT2, eV] at hq
    rcases hq with ((hq | hq | hq) | hq) | hq | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    · obtain ⟨ty, j, hj, rfl⟩ := newS1 q hq
      exact Or.inr ⟨_, 12, hnew j hj _ (by rw [ty]; rfl), le_rfl, by norm_num⟩
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr hq)
    · obtain ⟨e12, j, hj, rfl⟩ := ofT _ _ hq
      exact Or.inr ⟨_, 12, hnew j hj _ (by rw [e12]; rfl), le_rfl, by norm_num⟩
  · -- rootsNew
    rw [eX, eY] at hq
    rcases hq with (hq | ⟨e, j, hj, rfl⟩) | (hq | ⟨e, j, hj, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · exact Or.inr ⟨_, 13, hnew j hj _ (by rw [e]; rfl), le_rfl, by norm_num⟩
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨_, 13, hnew j hj _ (by rw [e]; rfl), le_rfl, by norm_num⟩
  · -- vsVcSplit
    rw [ePp, eS, eY] at hb
    rw [eV] at hv
    have vs : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b ∨ ((nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 14) ∧
        aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
      cases hb with
      | asid hi h => exact Or.inl (.asid hi h)
      | pool q lo hq h => exact Or.inl (.pool q lo hq h)
      | pt q i hq h =>
        rcases hq with hq | hq
        · exact Or.inl (.pt q i hq h)
        obtain ⟨ty, g⟩ := newS1 q hq
        have gq := base q g
        have ezgq := z12 (by omega)
        exact Or.inr ⟨by omega, peIn q (by omega) (by omega) i h⟩
      | high y i hy h =>
        rcases hy with hy | ⟨e14, g⟩
        · exact Or.inl (.high y i hy h)
        have gq := base y g
        have ezgq := z13 (Or.inr e14)
        have e4 := wa4 y (by omega)
        exact Or.inr ⟨by omega, peIn _ (by omega) (by omega) i h⟩
    have vc : VcW Z.V b ∨ (nt.val = 12 ∧
        aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
      obtain ⟨v, hv, o, o1, o8, e⟩ := hv
      rcases hv with hv | hv
      · exact Or.inl ⟨v, hv, o, o1, o8, e⟩
      obtain ⟨e12, g⟩ := ofT _ _ hv
      have gq := base v g
      have ezgq := z12 (by omega)
      have ev : b.val = v.val + o.val := by rw [e]; exact utWa_valA (by omega)
      exact Or.inr ⟨e12, by omega, by omega⟩
    rcases vs with vs | ⟨ty, vs⟩ <;> rcases vc with vc | ⟨ty', vc⟩
    · exact ⟨vs, vc⟩
    · exact absurd vc (footOff b (.nslot b (.vs b vs)))
    · obtain ⟨v, hv, o, o1, o8, e⟩ := vc
      have g := pgFit v (Or.inr (Or.inr (Or.inr hv)))
      have ev : b.val = v.val + o.val := by rw [e]; exact utWa_valA (by omega)
      omega
    · omega
  · -- tabFoot: no table meets the new words
    change q ∈ Z'.S1 at hq
    rw [eS] at hq
    rcases hq with hq | hq
    · have f := pgFit q (Or.inr (Or.inl hq))
      exact peOff q f.1 f.2 i hi g.2
    · have := (newS1 q hq).1
      omega
  · change q ∈ Z'.S1 at hq
    rw [eS] at hq
    rcases hq with hq | hq
    · exact Or.inl hq
    obtain ⟨ty, g⟩ := newS1 q hq
    have gq := base q g
    have ezgq := z12 (by omega)
    exact Or.inr fun i hi k => footS1 _ k (peIn q (by omega) (by omega) i hi)
  · -- tabObj
    rw [eS] at hq
    rcases hq with hq | hq
    · rcases relS1 v hv with o | ⟨-, g⟩
      · exact (J.tabS1 q hq).obj v o e
      · rw [e] at g
        have := base q (newAt q g)
        have := pgFit q (Or.inr (Or.inl hq))
        have := Nat.two_pow_pos (zA nt.val us).val
        omega
    · obtain ⟨ty, g⟩ := newS1 q hq
      rcases relS1 v hv with o | ⟨k, -⟩
      · refine oldRel v (utRelS1_monoA o) ?_
        obtain ⟨j, hj, ej⟩ := g
        exact ⟨j, hj, e.trans (congrArg specPtr ej)⟩
      · omega
  · -- extFoot: no ext table meets the new words
    have old : q ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, q = wa y 4096#u64) → q.val + 4096 ≤ 2 ^ 64 ∧
        (q.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ q.val) := by
      rintro (h | ⟨y, hy, e⟩)
      · rcases h with h | ⟨v, hv, e⟩
        · exact pgFit q (Or.inr (Or.inr (Or.inl h)))
        have f := rtFit v (Or.inl hv)
        rcases e with e | e
        · rw [e]; exact ⟨by omega, by omega⟩
        · have e4 := wa4 v f.1
          rw [e]; exact ⟨by omega, by omega⟩
      · have f := rtFit y (Or.inr hy)
        have e4 := wa4 y f.1
        rw [e]; exact ⟨by omega, by omega⟩
    have split : (q ∈ S2PgE Z.X Z.T2 ∨ ∃ y ∈ Z.Y, q = wa y 4096#u64) ∨ UtTabNtA nt := by
      rcases hq with h | ⟨y, hy, e⟩
      · rcases h with h | ⟨v, hv, e⟩
        · rw [eT2] at h; exact Or.inl (Or.inl (Or.inl h))
        rw [eX] at hv
        rcases hv with hv | ⟨e13, -⟩
        · exact Or.inl (Or.inl (Or.inr ⟨v, hv, e⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e13)))
      · rw [eY] at hy
        rcases hy with hy | ⟨e14, -⟩
        · exact Or.inl (Or.inr ⟨y, hy, e⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr e14)))
    rcases split with o | nt'
    · have f := old o
      exact peOff q f.1 f.2 i hi g.2
    · exact g.1 nt'
  · have new : ∀ v ∈ utBasesA aligned (zA nt.val us) win.val, nt.val = 13 ∨ nt.val = 14 →
        (q = v ∨ q = wa v 4096#u64) → ∀ i : U64, i.val < 512 → ¬ FootA (L := L) (extZA Z) s (peAF q i) := by
      intro v hv ty e i hi k
      have gq := base v hv
      have ezgq := z13 ty
      have e4 := wa4 v (by omega)
      refine footS1 _ (FootA.extMonoA k) (peIn q ?_ ?_ i hi) <;> rcases e with e | e <;> rw [e] <;> omega
    rcases hq with h | ⟨y, hy, e⟩
    · rcases h with h | ⟨v, hv, e⟩
      · rw [eT2] at h; exact Or.inl (Or.inl (Or.inl h))
      rw [eX] at hv
      rcases hv with hv | ⟨e13, g⟩
      · exact Or.inl (Or.inl (Or.inr ⟨v, hv, e⟩))
      · exact Or.inr (new v g (Or.inl e13) e)
    · rw [eY] at hy
      rcases hy with hy | ⟨e14, g⟩
      · exact Or.inl (Or.inr ⟨y, hy, e⟩)
      · exact Or.inr (new y g (Or.inr e14) (Or.inr e))
  · -- extObj
    have split : (q ∈ Z.X ∨ q ∈ Z.Y ∨ q ∈ Z.T2) ∨
        ((nt.val = 13 ∨ nt.val = 14) ∧ q ∈ utBasesA aligned (zA nt.val us) win.val) := by
      rcases hq with hq | hq | hq
      · rw [eX] at hq
        rcases hq with hq | ⟨e, g⟩
        · exact Or.inl (Or.inl hq)
        · exact Or.inr ⟨Or.inl e, g⟩
      · rw [eY] at hq
        rcases hq with hq | ⟨e, g⟩
        · exact Or.inl (Or.inr (Or.inl hq))
        · exact Or.inr ⟨Or.inr e, g⟩
      · rw [eT2] at hq
        exact Or.inl (Or.inr (Or.inr hq))
    rcases split with o | ⟨ty, g⟩
    · rcases relExt _ h with k | ⟨-, k⟩
      · exact J.tabExt.obj q o k
      · have gb := base q (newAt q k)
        have := Nat.two_pow_pos (zA nt.val us).val
        rcases o with o | o | o
        · have := rtFit q (Or.inl o); omega
        · have := rtFit q (Or.inr o); omega
        · have := pgFit q (Or.inr (Or.inr (Or.inl o))); omega
    · rcases relExt _ h with k | ⟨k, -⟩
      · refine oldRel _ ?_ (by obtain ⟨j, hj, ej⟩ := g; exact ⟨j, hj, congrArg specPtr ej⟩)
        exact RelPA.extMonoA k |> utRelS1_monoA
      · exact k (by unfold UtTabNtA; omega)
  · -- bufOs
    obtain ⟨y, hy, g1, g2⟩ := h
    rcases hy with hy | ⟨-, j, hj, i, kind, yv⟩
    · exact ⟨y, hy, g1, g2⟩
    have gj := bj j hj
    have le : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by
      rcases kind with ⟨e1, hi⟩ | ⟨e4, hi⟩
      · rw [z1 e1]; omega
      · have ez : (zA nt.val us).val = us.val + 5 := by
          rw [zA_valA nt us hn hus]; simp [zOfA, e4, Nat.add_comm]
        rw [ez, pow_add]
        omega
    exact absurd ⟨by omega, by omega⟩ (bufOff b hb)
  · -- bufVs
    rw [ksb', ePp, eS, eY] at h
    cases h with
    | asid hi h => exact .asid hi h
    | pool q lo hq h => exact .pool q lo hq h
    | pt q i hq h =>
      rcases hq with hq | hq
      · exact .pt q i hq h
      obtain ⟨ty, g⟩ := newS1 q hq
      have gq := base q g
      have ezgq := z12 (by omega)
      exact absurd (peIn q (by omega) (by omega) i h) (bufOff _ hb)
    | high y i hy h =>
      rcases hy with hy | ⟨e14, g⟩
      · exact .high y i hy h
      have gq := base y g
      have ezgq := z13 (Or.inr e14)
      have e4 := wa4 y (by omega)
      exact absurd (peIn _ (by omega) (by omega) i h) (bufOff _ hb)
  · -- bufPg
    have hq' : SchedPageA st Z' {u | u ∈ OS ∪ NewSl false nt us aligned win ∧ capA st s' u ≠ .Null} s' q := by
      unfold SchedPageA at hq ⊢
      rcases hq with h | h | h | h | h | h | h | ⟨u, hu, k⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, ⟨hu, fun z => ?_⟩, k⟩))))))
        rcases k with ⟨_, _, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, _, k, -⟩ | ⟨_, _, k, -⟩ <;> rw [z] at k <;> cases k
    have newPg : ∀ p ∈ UtSchedNewA nt us aligned win.val,
        aligned.val ≤ p.val ∧ p.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
      rintro p ⟨j, hj, h⟩
      have gj := bj j hj
      rcases h with ⟨ty, e⟩ | ⟨ty, e⟩ | ⟨ty, e⟩
      · have ezgj := z12 (by omega)
        rw [e]; exact ⟨gj.1, by omega⟩
      all_goals
        have ezgj := z13 (by omega)
        have e4 := wa4 (bjA aligned (zA nt.val us) j) (by omega)
        rcases e with e | e <;> rw [e] <;> omega
    rcases utRt_schedPageA (Z := Z) (OS := OS) (s := s) (nt := nt) (us := us) (aligned := aligned) (win := win.val)
      (dev := false) hn ⟨fun p h => by rw [ePp] at h; exact h, fun p h => by
          rw [eS] at h
          rcases h with h | h
          · exact Or.inl h
          obtain ⟨ty, j, hj, e⟩ := newS1 p h |>.imp id id
          exact Or.inr ⟨j, hj, Or.inl ⟨Or.inl ty, e⟩⟩,
        fun p h => by rw [eT2] at h; exact Or.inl h,
        fun v h => by
          rw [eX] at h
          rcases h with h | ⟨e13, j, hj, e⟩
          · exact Or.inl h
          exact Or.inr ⟨⟨j, hj, Or.inr (Or.inl ⟨e13, Or.inl e⟩)⟩, ⟨j, hj, Or.inr (Or.inl ⟨e13, Or.inr (by rw [e])⟩)⟩⟩,
        fun v h => by
          rw [eY] at h
          rcases h with h | ⟨e14, j, hj, e⟩
          · exact Or.inl h
          exact Or.inr ⟨⟨j, hj, Or.inr (Or.inr ⟨e14, Or.inl e⟩)⟩, ⟨j, hj, Or.inr (Or.inr ⟨e14, Or.inr (by rw [e])⟩)⟩⟩⟩
      (fun u hu => by
        obtain ⟨hu, nn⟩ := hu
        rcases I.slots u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
        · exact Or.inr (Or.inl ⟨uo, k⟩)
        · exact Or.inl ⟨_, _, _, _, k⟩
        · exact Or.inr (Or.inr ⟨j, hj, k⟩)
        · exact absurd k nn) q hq' with old | new
    · exact old
    · have g := newPg q new
      have ev : b.val = q.val + o.val := by rw [e]; exact utWa_valA (by omega)
      exact absurd ⟨by omega, by omega⟩ (bufOff b hb)
  · -- bufVc
    rw [eV] at hv
    rcases hv with hv | hv
    · exact hv
    obtain ⟨e12, g⟩ := ofT _ _ hv
    have gq := base v g
    have ezgq := z12 (by omega)
    have ev : b.val = v.val + o.val := by
      rw [e]; exact utWa_valA (by omega)
    exact absurd ⟨by omega, by omega⟩ (bufOff b hb)
  · -- deadV
    rw [eV] at hv
    rcases hv with hv | hv
    · obtain ⟨y, hk, -⟩ := J.j.2.1.obj v hv
      exact Or.inl ⟨hv, (specKeep _ _ hk (fun _ _ e => by cases e)).trans hk.symm⟩
    obtain ⟨e12, j, hj, ej⟩ := ofT _ _ hv
    refine Or.inr fun y hy => ?_
    have et := ty12 e12
    have o := specNew j hj (by rw [et]; simp)
    rw [← ej, hy, et] at o
    have e : y = defaultVcpu := by
      simp only [defaultObject, defaultArchObject, Option.some.injEq, KernelObject.archObj.injEq,
        ArchKernelObj.vcpu.injEq] at o
      exact o
    rw [e]
    rfl
  · -- deadR
    by_cases g : c ∈ UtOfTyA 5 nt us aligned win.val
    · rw [ite_eq_left g] at hs
      cases hs
    rw [ite_eq_right g] at hs
    rw [eC] at hc'
    have co : c ∈ Z.C := hc'.resolve_right g
    exact ⟨(J.reply.stackRel c co).2.1 q hs, co, hs⟩
  · -- deadT
    rw [eT] at hu
    rcases hu with hu | hu
    · exact Or.inl ⟨hu, Sch.tvk u hu⟩
    · exact Or.inr (Sch.tvn u hu)
  · -- frSplit: the slots
    rcases I.slots y hy with ⟨old, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · exact Or.inl ⟨y, old, k.symm⟩
    · rw [k] at hk
      rcases hk with hk | hk
      · cases hk
      · have := hk.2.1; simp [isUtA] at this
    · refine Or.inr ⟨⟨j, hj, k⟩, ?_⟩
      rw [k, newCapA_ptr]
      have gj := bj j hj
      have := Nat.two_pow_pos (zA nt.val us).val
      exact ⟨by omega, by omega, fun _ => utRt_newTopA hn hj (capA_ut_b hc) (by omega) h2 fit false⟩
    · rw [k] at hk
      rcases hk with hk | hk
      · cases hk
      · have h1 := hk.1
        have e := physA_eq capability.Cap.Null
        simp only [objects.cap_is_physical] at e
        rw [← okinj e] at h1
        cases h1
  · rw [ez] at kz
    rw [ey] at fy
    have := kz.2.2
    rw [utNewCap_frA nt.val (bjA aligned (zA nt.val us) l) (bjA aligned (zA nt.val us) j), fy] at this
    cases this
  · -- devSplit
    rcases I.slots y hy with ⟨old, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
    · exact Or.inl ⟨y, old, k.symm⟩
    · rw [k] at h; cases h
    · rw [k] at h; exact absurd h (utNewCap_notDevFrA _ _ _ _ _ _ _ _ _ _)
    · rw [k] at h; cases h
  · -- devKeep
    refine ⟨?_, fun dev pg h => specKeep _ _ h (fun _ _ e => by cases e)⟩
    cases h : H q with
    | some k => exact hgrow q k h
    | none =>
      cases h' : H' q with
      | none => rfl
      | some k =>
        rcases hex q k h' with old | ⟨j, hj, e, -⟩
        · rw [h] at old; cases old
        · have gj := bj j hj
          have := Nat.two_pow_pos (zA nt.val us).val
          exact absurd (by rw [e]; exact ⟨by omega, by omega⟩) hq

end

end

end Fl4ProofsA64.P3
