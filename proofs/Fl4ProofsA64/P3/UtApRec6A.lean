/-
P3 (aarch64, A64-P3 Untyped, full-record post): **the record-edit-#6 fields after a RAM creation**, from the record at
the creation start, A64 P1's creation end and the spec body's object view.

* `utRt_osFreeA`: a word of the source untyped's free part is in no `OS` slot.
* `utNewFrame_objA`: the spec object of a new non-device frame cap is a data page of the cap's size.
* `UtRec6OutA`, **`utRt_rec6A`**: `utWin` (new RAM untypeds lie inside the parent), `vcBack` / `runBack` (new VCPUs and
  TCBs have zero binding words), `vcOS`, `userFr`.
* **`utRt_vcSnapA`**: `vcSnap` after FL4's `vcpu::init` step of the spec (`utVcInitA`): a new VCPU's words are those
  of `fl4_vcpu_init default_vcpu` (`UtVcpuZW`), an old VCPU's words and spec object are kept.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRec6KeepA
import Fl4ProofsA64.P3.UtApRec5A
import Fl4ProofsA64.P3.UtRtVcpuWordsA
import Fl4ProofsA64.P3.UtRtTcbWordsA
import Fl4ProofsA64.P3.UtVcTrA
import Fl4ProofsA64.P3.UtRtFrontA
import Fl4ProofsA64.P3.UtRtSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- The spec object of a new non-device frame cap. -/
theorem utNewFrame_objA {nt us b p rights x3 x4 : U64} {size : capability.FrameSize} {x1 x2 : Bool}
    (hn : nt.val < 15) (h : newCapA nt.val b us false = .Frame p size rights false x1 x2 x3 x4)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (d : Domain) :
    t ≠ .untyped ∧ defaultObject t false us.val d = .archObj (.dataPage false (frameSizeOfA size)) := by
  generalize nt.val = k at h htt hn
  interval_cases k <;> simp [newCapA] at h <;> obtain ⟨-, rfl, -⟩ := h <;>
    simp [objTypeOfA, archDataToObjType] at htt <;> subst htt <;> exact ⟨by simp, rfl⟩

/-- A new frame cap's object kind: `utKindA` is its `other` object of the cap's full size, for a type `UtNewA` creates
objects of. -/
theorem utKind_frameA {nt us b p rights x3 x4 bits : U64} {size : capability.FrameSize} {x1 x2 : Bool}
    (hn : nt.val < 15) (h : newCapA nt.val b us false = .Frame p size rights false x1 x2 x3 x4)
    (hb : size.bits = ok bits) :
    nt.val ≠ 0 ∧ (nt.val ≠ 5 ∧ nt.val ≠ 8 ∧ nt.val ≠ 11 ∧ nt.val ≠ 13 ∧ nt.val ≠ 14) ∧
      utKindA nt us = .other (2 ^ bits.val) := by
  unfold utKindA
  generalize nt.val = k at h hn ⊢
  interval_cases k <;> simp [newCapA] at h <;> obtain ⟨-, rfl, -⟩ := h <;>
    simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp [zA]

/-- The record-edit-#6 fields of the grown record, but the VCPU snapshot. -/
structure UtRec6OutA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (H' : Heap) (OS' : Set U64) (s' : S)
    (σ' : State Unit) : Prop where
  utWin : UtWinCapA st OS' s'
  devWin : DevWinCapA st OS' s'
  vcBack : ∀ v ∈ Z'.V, L.mem s' v ≠ 0#u64 → L.mem s' (wa (L.mem s' v) 3664#u64) = v
  runBack : ∀ t ∈ Z'.T, L.mem s' (runVcpuA t) ≠ 0#u64 → L.mem s' (wa (L.mem s' (runVcpuA t)) 24#u64) = t
  vcOS : ∀ b, VcW Z'.V b → ¬ InOS OS' b
  userFr : UserFrSpecA st H' OS' s' σ'
  frTh : FrThA st Z'.th OS' s'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb Cn : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {G' : MdbGhostA}
  {slot p sb fi aligned nt us dest off win : U64}

/-- The value of a window base. -/
theorem utRt_bjvA {nt aligned z : U64} {win j : Nat} (W : UtWinZA nt aligned z win) (hj : j < win) :
    (bjA aligned z j).val = aligned.val + j * 2 ^ z.val := by
  have g : (j + 1) * 2 ^ z.val ≤ win * 2 ^ z.val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at g
  have := Nat.two_pow_pos z.val
  have := W.fit
  exact bjA_val (by omega)

/-- A word of the source's free part is in no `OS` slot. -/
theorem utRt_osFreeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hx : slot ∈ OS) (hc : capA st s slot = .Untyped p sb fi false) {b : U64} (al : Aligned b)
    (h1 : p.val + fi.val ≤ b.val) (h2 : b.val < p.val + 2 ^ sb.val) : ¬ InOS OS b := by
  rintro ⟨y, hy, g1, g2⟩
  have hO := J.sys.ent.os
  have al0 := hO.al0 hy
  unfold Aligned at al0 al
  obtain ⟨d, hd⟩ : ∃ d : U64, d.val = b.val - y.val :=
    ⟨⟨BitVec.ofNat 64 (b.val - y.val)⟩, by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := b.hBounds; simp at this; omega)⟩
  have d8 : d.val % 8 = 0 := by omega
  have ey : wa y d = b := by
    apply UScalar.eq_of_val_eq
    rw [wa_valP, hd]
    rw [Nat.mod_eq_of_lt (by have := b.hBounds; simp at this; omega)]
    omega
  exact in_free_not_capw J.sys.ent.heap J.sys.sysl.sys.stz.1.2.2.1 hx hc h1 h2
    (ey ▸ hO.cw hy (k := d) (by rw [hd]; omega) d8)

set_option maxHeartbeats 2000000 in
/-- **The record-edit-#6 fields after a RAM creation** (module docstring). -/
theorem utRt_rec6A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hx : slot ∈ OS) (hc : capA st s slot = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hus : us.val < 64)
    (Ec : CrtE st H H.frame OS s s' slot p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    (newNull : ∀ y ∈ NewSl false nt us aligned win, capA st s' y = .Null)
    (TW : nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val s')
    (VW : nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val s')
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t)
    (O : UtNewObjA σ σ' (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain))
    {H' : Heap} (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hHn : ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    UtRec6OutA st (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val) Cn
      (UtOfTyA 12 nt us aligned win.val)) H' (OS ∪ NewSl false nt us aligned win) s' σ' := by
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have footK : ∀ b : U64, FootNA (L := L) Z s b → L.mem s' b = L.mem s b := fun b h =>
    utRt_footKeptA J hx hc h1 h2 w h
  have bjv : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := fun j hj => by
    have g : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at g
    have := Nat.two_pow_pos (zA nt.val us).val
    have := W.fit
    exact ⟨bjA_val (by omega), by omega⟩
  -- a new slot lies in the window
  have newIn : ∀ y ∈ NewSl false nt us aligned win, (nt.val = 1 ∨ nt.val = 4) ∧ aligned.val ≤ y.val ∧
      y.val + 32 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro y ⟨-, j, hj, i, hi, e⟩
    have v := bjv j hj
    have inobj : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by
      rcases hi with ⟨h1', hi⟩ | ⟨h4, hi⟩
      · have z12 : (zA nt.val us).val = 12 := by rw [zA_valA nt us hn hus]; simp [zOfA, h1']
        rw [z12]; omega
      · have z5 : (zA nt.val us).val = us.val + 5 := by rw [zA_valA nt us hn hus]; simp [zOfA, h4, Nat.add_comm]
        rw [z5, Nat.pow_add]; omega
    refine ⟨hi.imp And.left And.left, ?_, ?_⟩ <;> omega
  -- a cap of a grown slot
  have caps : ∀ y ∈ OS ∪ NewSl false nt us aligned win,
      capA st s' y = .Null ∨ (∃ j < win.val, capA st s' y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ∨
        (y = slot ∧ ∃ i, capA st s' y = .Untyped p sb i false) ∨ (y ∈ OS ∧ capA st s' y = capA st s y) := by
    intro y hy
    by_cases hN : y ∈ NewSl false nt us aligned win
    · exact Or.inl (newNull y hN)
    have yO : y ∈ OS := hy.resolve_right hN
    by_cases e : y = slot
    · exact Or.inr (Or.inr (Or.inl ⟨e, by rw [e]; exact Ec.src⟩))
    by_cases g : ∃ j < win.val, y = djA dest off j
    · obtain ⟨j, hj, rfl⟩ := g
      exact Or.inr (Or.inl ⟨j, hj, Ec.new j hj⟩)
    exact Or.inr (Or.inr (Or.inr ⟨yO, Ec.keep y yO e fun j hj h => g ⟨j, hj, h⟩⟩))
  have vOld : ∀ v ∈ Z.V, H v = some (.other 12) := fun v hv =>
    (utVc_wordA J hv (o := 0#u64) (by simp) (by simp)).1
  -- an old VCPU is outside the window
  have vOut : ∀ v ∈ Z.V, v.val + 4096 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ v.val :=
    fun v hv => by
      have := Cl.obj v _ (Or.inr (Or.inr (Or.inr ⟨_, vOld v hv, rfl⟩)))
      simpa only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] using this
  have vNew : ∀ v ∈ UtOfTyA 12 nt us aligned win.val, nt.val = 12 ∧ ∃ j < win.val,
      v = bjA aligned (zA nt.val us) j ∧ v.val = aligned.val + j * 4096 ∧
        v.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro v ⟨e12, j, hj, rfl⟩
    have z12 : 2 ^ (zA nt.val us).val = 4096 := by
      rw [show (zA nt.val us).val = 12 by rw [zA_valA nt us hn hus]; simp [zOfA, e12]]
      norm_num
    have b := bjv j hj
    rw [z12] at b ⊢
    exact ⟨e12, j, hj, rfl, b.1, by omega⟩
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  refine ⟨?win, ?dev, ?back, ?run, ?os, ?fr, ?th⟩
  case win =>
    intro u hu q b f hcu
    rcases caps u hu with g | ⟨j, hj, g⟩ | ⟨-, i, g⟩ | ⟨uO, g⟩
    · rw [g] at hcu; cases hcu
    · rw [g] at hcu
      obtain ⟨e0, rfl, rfl, -⟩ := newCapA_utE hcu
      have zb : (zA nt.val b).val = b.val := by rw [zA_valA nt b hn hus]; simp [zOfA, e0]
      have v := bjv j hj
      rw [zb] at v h2
      have w0 := J.utWin slot hx p sb fi hc
      omega
    · rw [g] at hcu
      obtain ⟨e1, e2, -, -⟩ := capability.Cap.Untyped.inj hcu
      rw [← e1, ← e2]
      exact J.utWin slot hx p sb fi hc
    · rw [g] at hcu
      exact J.utWin u uO q b f hcu
  case dev =>
    intro u hu
    refine ⟨fun q b f hcu => ?_, fun p' sz r m e' a' v' hcu bits hb => ?_⟩
    · rcases caps u hu with g | ⟨j, hj, g⟩ | ⟨-, i, g⟩ | ⟨uO, g⟩
      · rw [g] at hcu; cases hcu
      · rw [g] at hcu
        obtain ⟨-, -, -, -, ed⟩ := utNewCap_untypedA hcu
        cases ed
      · rw [g] at hcu
        obtain ⟨-, -, -, e4⟩ := capability.Cap.Untyped.inj hcu
        cases e4
      · rw [g] at hcu
        exact (J.devWin u uO).1 q b f hcu
    · rcases caps u hu with g | ⟨j, hj, g⟩ | ⟨-, i, g⟩ | ⟨uO, g⟩
      · rw [g] at hcu; cases hcu
      · rw [g] at hcu
        generalize nt.val = k at hcu hn
        interval_cases k <;> simp [newCapA] at hcu
      · rw [g] at hcu; cases hcu
      · rw [g] at hcu
        exact (J.devWin u uO).2 p' sz r m e' a' v' hcu bits hb
  case back =>
    intro v hv hne
    rcases hv with old | new
    · have e0 : L.mem s' v = L.mem s v := footK _ (.vcpu v v old (Or.inl rfl))
      rw [e0] at hne ⊢
      rcases J.vcRun.vtcb v old with g | g
      · exact absurd g hne
      rw [footK _ (.tcb _ _ g (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
      exact J.vcBack v old hne
    · obtain ⟨e12, j, hj, rfl, -⟩ := vNew v new
      have z := (VW e12 j hj).1 0#u64 (Or.inl rfl)
      rw [wa_zeroVcA] at z
      exact absurd z hne
  case run =>
    intro u hu hne
    rcases hu with old | ⟨e1, j, hj, rfl⟩
    · have e0 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) :=
        footK _ (.tcb u _ old (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      rw [e0] at hne ⊢
      rcases J.vcRun.run u old with g | g
      · exact absurd g hne
      rw [footK _ (.vcpu _ _ g (Or.inr rfl))]
      exact J.runBack u old hne
    · exact absurd (TW e1 j hj _ (Or.inr (Or.inr rfl))) hne
  case os =>
    rintro b ⟨v, hv, o, o1, o8, rfl⟩ ⟨y, hy, g1, g2⟩
    rcases hv with old | new
    · obtain ⟨-, ev, -, -, -⟩ := utVc_wordA J old o1 o8
      by_cases hN : y ∈ NewSl false nt us aligned win
      · obtain ⟨-, a1, a2⟩ := newIn y hN
        have := vOut v old
        omega
      exact J.vcOS _ ⟨v, old, o, o1, o8, rfl⟩ ⟨y, hy.resolve_right hN, g1, g2⟩
    · obtain ⟨e12, j, hj, -, vv, vle⟩ := vNew v new
      have hv4 : v.val % 4096 = 0 := by
        have al := W.al
        rw [show (zA nt.val us).val = 12 by rw [zA_valA nt us hn hus]; simp [zOfA, e12]] at al
        norm_num at al
        omega
      have ev : (wa v o).val = v.val + o.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by have := W.fit; omega)
      by_cases hN : y ∈ NewSl false nt us aligned win
      · have := (newIn y hN).1
        omega
      have al : Aligned (wa v o) := by show _ % 8 = 0; omega
      exact utRt_osFreeA J hx hc al (by omega) (by omega) ⟨y, hy.resolve_right hN, g1, g2⟩
  case fr =>
    intro y hy q size rights mapped ept asid va hcy
    rcases caps y hy with g | ⟨j, hj, g⟩ | ⟨-, i, g⟩ | ⟨yO, g⟩
    · rw [g] at hcy; cases hcy
    · rw [g] at hcy
      obtain ⟨eq, nk⟩ := newCapA_frame hn hcy
      obtain ⟨tn, d⟩ := utNewFrame_objA hn hcy htt σ.curDomain
      have o := O.new (specPtr q) ⟨tn, j, hj, by rw [eq]⟩
      rw [utNewDA_ne tn, d] at o
      obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by cases size <;> exact ⟨_, rfl⟩
      have hpb : Fl4SpecA64.pageBitsForSize (frameSizeOfA size) = bits.val := by
        cases size <;> simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize, capability.FrameSize.bits] at hbits ⊢ <;>
          cases hbits <;> decide
      have hH : H' q = some (.other bits.val) := by rw [eq]; exact hHn j hj _ (nk bits hbits)
      exact ⟨q, frameSizeOfA size, by rw [hpb]; exact hH, o, le_rfl, le_rfl⟩
    · rw [g] at hcy; cases hcy
    · rw [g] at hcy
      obtain ⟨b, pg, hHb, hk, h1, h2⟩ := J.userFr y yO q size rights mapped ept asid va hcy
      exact ⟨b, pg, hHH' _ _ hHb, O.keep _ _ hk (fun _ _ e => by cases e), h1, h2⟩
  case th =>
    intro y hy q size rights x1 x2 x3 x4 bits hcy hb
    rcases caps y hy with g | ⟨j, hj, g⟩ | ⟨-, i, g⟩ | ⟨yO, g⟩
    · rw [g] at hcy; cases hcy
    · rw [g] at hcy
      obtain ⟨eq, -⟩ := newCapA_frame hn hcy
      obtain ⟨n0, n5, uk⟩ := utKind_frameA hn hcy hb
      have nw : UtNewA false nt us aligned win.val q := ⟨rfl, n0, n5, j, hj, eq⟩
      refine ⟨q, 2 ^ bits.val, ?_, le_rfl, le_rfl⟩
      show utRtThA Z.th false nt us aligned win.val q = _
      rw [utRtTh_newA nw, uk]
    · rw [g] at hcy; cases hcy
    · rw [g] at hcy
      obtain ⟨b0, len, hb0, g1, g2⟩ := J.frTh y yO q size rights x1 x2 x3 x4 bits hcy hb
      exact ⟨b0, len, utRtTh_growA thFree hb0, g1, g2⟩

set_option maxHeartbeats 1000000 in
/-- **`vcSnap` after the spec's `vcpu::init` step** (module docstring). -/
theorem utRt_vcSnapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hx : slot ∈ OS) (hc : capA st s slot = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hus : us.val < 64)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    (VW : nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val s')
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t)
    (O : UtNewObjA σ σ' (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain)) :
    VcpuStateSnapA (Z.V ∪ UtOfTyA 12 nt us aligned win.val) (L.mem s')
      (utVcInitA (UtVcSpA (UtOfTyA 12 nt us aligned win.val)) σ') := by
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have hH : HeapOK H := J.sys.ent.heap
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  refine ⟨fun v hv x hk => ?_, fun v hv x hk => ?_⟩
  rotate_left
  · by_cases new : v ∈ UtOfTyA 12 nt us aligned win.val
    · obtain ⟨e12, j, hj, rfl⟩ := new
      have et : t = .archObject .vcpuObj := by
        have h := e12 ▸ htt
        simp [objTypeOfA, archDataToObjType, eq_comm] at h
        exact h
      have tn : t ≠ .untyped := by rw [et]; simp
      have o := O.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨tn, j, hj, rfl⟩
      rw [utNewDA_ne tn, et] at o
      change σ'.kheap _ = some (.archObj (.vcpu defaultVcpu)) at o
      have hq : UtVcSpA (UtOfTyA 12 nt us aligned win.val) (specPtr (bjA aligned (zA nt.val us) j)) :=
        ⟨_, ⟨e12, j, hj, rfl⟩, rfl⟩
      rw [utVcInit_vcpuA hq o] at hk
      obtain rfl : fl4VcpuInit defaultVcpu = x := by
        injection hk with hk; injection hk with hk; injection hk
      obtain ⟨-, -, -, -, -, hmk⟩ := utVcpu_headerA
      rw [hmk]; simp
    · have old : v ∈ Z.V := hv.resolve_right new
      have nq : ¬ UtVcSpA (UtOfTyA 12 nt us aligned win.val) (specPtr v) := by
        rintro ⟨u, hu, e⟩
        exact new (specPtr_inj e ▸ hu)
      rw [utVcInit_offA nq] at hk
      obtain ⟨y, hy, -⟩ := J.j.2.1.obj v old
      have kp := O.keep _ _ hy (fun _ _ e => by cases e)
      have exy : σ.kheap (specPtr v) = some (.archObj (.vcpu x)) := by rw [hy, ← kp, hk]
      exact J.vcSnap.mask v old x exy
  by_cases new : v ∈ UtOfTyA 12 nt us aligned win.val
  · obtain ⟨e12, j, hj, rfl⟩ := new
    have et : t = .archObject .vcpuObj := by
      have h := e12 ▸ htt
      simp [objTypeOfA, archDataToObjType, eq_comm] at h
      exact h
    have tn : t ≠ .untyped := by rw [et]; simp
    have o := O.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨tn, j, hj, rfl⟩
    rw [utNewDA_ne tn, et] at o
    change σ'.kheap _ = some (.archObj (.vcpu defaultVcpu)) at o
    have hq : UtVcSpA (UtOfTyA 12 nt us aligned win.val) (specPtr (bjA aligned (zA nt.val us) j)) :=
      ⟨_, ⟨e12, j, hj, rfl⟩, rfl⟩
    rw [utVcInit_vcpuA hq o] at hk
    obtain rfl : fl4VcpuInit defaultVcpu = x := by
      injection hk with hk; injection hk with hk; injection hk
    obtain ⟨-, rz, rr⟩ := VW e12 j hj
    obtain ⟨-, -, hm, -, ho, hmk⟩ := utVcpu_headerA
    refine ⟨rr, ?_, ?_, ?_, ?_⟩
    · rw [rz _ (Or.inl rfl), hm]; rfl
    · rw [rz _ (Or.inr (Or.inl rfl)), ho]; rfl
    · rw [rz _ (Or.inr (Or.inr (Or.inl rfl))), hmk]; rfl
    · rw [rz _ (Or.inr (Or.inr (Or.inr rfl)))]; simp
  · have old : v ∈ Z.V := hv.resolve_right new
    have nq : ¬ UtVcSpA (UtOfTyA 12 nt us aligned win.val) (specPtr v) := by
      rintro ⟨u, hu, e⟩
      exact new (specPtr_inj e ▸ hu)
    rw [utVcInit_offA nq] at hk
    obtain ⟨y, hy, -⟩ := J.j.2.1.obj v old
    have kp := O.keep _ _ hy (fun _ _ e => by cases e)
    have exy : σ.kheap (specPtr v) = some (.archObj (.vcpu x)) := by rw [hy, ← kp, hk]
    have words : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := by
      intro o o1 o8
      obtain ⟨hv12, ev, al, out, -⟩ := utVc_wordA J old o1 o8
      refine w.mem_eq al ?_
      rintro (h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩)
      · exact J.vcOS _ ⟨v, old, o, o1, o8, rfl⟩ h
      · exact Cl.inObj (Or.inr (Or.inr (Or.inr ⟨_, hv12, rfl⟩))) (a := wa v o) (by omega)
          (by simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow]; omega) ⟨g1, g2⟩
      · have h0 : (0#u64 : U64) ∈ Z.Cs := by
          obtain ⟨k, hk, -, h⟩ := J.j.1.csN
          exact (h 0#u64).2 (by simpa using hk)
        have n0 := J.sq.nodes 0#u64 h0
        have d88 : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
        have hv0 : (nwA st s).val = (L.ksb s).val + 223576 := by
          rw [nodeAt_val n0 d88, debug_val]
          unfold LawfulStore.nodeBase
          simp
        rw [h, hv0] at out
        omega
      · have f := hH.fits u .tcb hu
        simp only [show HKind.tcb.bits = 12 from rfl, Nat.reducePow] at f
        have eu : (dpA u).val = u.val + 3584 := by
          unfold dpA
          rw [wa_valP, show (3584#u64 : U64).val = 3584 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have ne : v ≠ u := fun e => by
          rw [← e, hv12] at hu
          cases hu
        have d := hH.disj v _ u _ hv12 hu ne
        simp only [show (HKind.other 12).bits = 12 from rfl, show HKind.tcb.bits = 12 from rfl, Nat.reducePow] at d
        rw [h, eu] at ev
        omega
    obtain ⟨g1, g2, g3, g4, g5⟩ := J.vcSnap.snap v old x exy
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨o1, o2⟩ := snapOffA i hi
      rw [words _ o1 o2]; exact g1 i hi
    · rw [words 16#u64 (by simp) (by simp)]; exact g2
    · rw [words 32#u64 (by simp) (by simp)]; exact g3
    · rw [words 40#u64 (by simp) (by simp)]; exact g4
    · rw [words 8#u64 (by simp) (by simp)]; exact g5

/-- Every outcome of the generic invocation ending in `σ'` extends to one of `fl4InvokeUntypedA64` ending in
`utInvStA` of `σ'`. -/
def UtInvVcA (t : ApiObjectType) (retypeBase : Word) (us : Nat) (slots : List CslotPtr) (σ' : State Unit) : Prop :=
  ∀ (srcSlot : CslotPtr) (reset : Bool) (base : Word) (dev : Bool) (σa : State Unit),
    (.ok (), σ') ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot reset base retypeBase t us slots dev)).run σa).1 →
    (.ok (), utInvStA t retypeBase us slots σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit)
      (.retype srcSlot reset base retypeBase t us slots dev)).run σa).1

/-- **The `vcpu::init` step at a RAM creation's outcome**: the spec step relation of `utInvStA` (`P3/UtVcTrA`), its
membership in the A64 invocation, and `utInvStA` as the init at the new VCPUs. -/
theorem utRt_vcStepA (W : UtWinZA nt aligned (zA nt.val us) win.val) (hn : nt.val < 15) (hus : us.val < 64)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) {slots : List CslotPtr} (hlen : slots.length = win.val)
    (O : UtNewObjA σ σ' (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain)) :
    utInvStA t (specPtr aligned) us.val slots σ' = utVcInitA (UtVcSpA (UtOfTyA 12 nt us aligned win.val)) σ' ∧
      UtVcStepA σ' (utInvStA t (specPtr aligned) us.val slots σ') ∧
      UtInvVcA t (specPtr aligned) us.val slots σ' := by
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t ↔
      UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA htt hus]
    rfl
  have t12 : t = .archObject .vcpuObj ↔ nt.val = 12 := by
    have hh := htt
    generalize nt.val = k at hh hn ⊢
    interval_cases k <;> simp [objTypeOfA, archDataToObjType] at hh <;> subst hh <;> simp
  have isV : ∀ q, utVcRetQA t (specPtr aligned) us.val slots q →
      σ'.kheap q = some (.archObj (.vcpu defaultVcpu)) := by
    rintro q ⟨et, hq⟩
    have tn : t ≠ .untyped := by rw [et]; simp
    have o := O.new q ⟨tn, (memA q).1 hq⟩
    rw [utNewDA_ne tn, et] at o
    exact o
  have eQ : utVcRetQA t (specPtr aligned) us.val slots = UtVcSpA (UtOfTyA 12 nt us aligned win.val) := by
    funext q
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := (memA q).1 h.2
      exact ⟨_, ⟨t12.1 h.1, j, hj, rfl⟩, rfl⟩
    · obtain ⟨v, ⟨e12, j, hj, rfl⟩, rfl⟩ := h
      exact ⟨t12.2 e12, (memA _).2 ⟨j, hj, rfl⟩⟩
  have nd : (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t).Nodup := by
    unfold fl4RetypeAddrs
    rw [utRet_bitsA htt hus, hlen]
    refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    rw [utRet_ptrA, utRet_ptrA] at e
    have e' := congrArg UScalar.val (ut_specPtr_injA e)
    have li := List.mem_range.1 hi
    have lj := List.mem_range.1 hj
    rw [(utRt_bjvA W li), (utRt_bjvA W lj)] at e'
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (zA nt.val us).val) (by omega)
  refine ⟨by unfold utInvStA; rw [eQ], utVcStepA_of isV, fun srcSlot reset base dev σa h => ?_⟩
  unfold fl4InvokeUntypedA64
  refine mem_bindE_okD (a := ()) (s' := σ') h (mem_liftED ?_)
  unfold Fl4Spec.NonDet.when
  by_cases et : t = .archObject .vcpuObj
  · rw [ite_eq_left et]
    have e : utInvStA t (specPtr aligned) us.val slots σ' =
        utVcInitA (· ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t) σ' := by
      unfold utInvStA
      congr 1
      funext q
      exact propext ⟨And.right, fun g => ⟨et, g⟩⟩
    rw [e]
    exact utVcInit_mapMxA _ σ' nd fun q hq => isV q ⟨et, hq⟩
  · rw [ite_eq_right et]
    have e : utInvStA t (specPtr aligned) us.val slots σ' = σ' := by
      unfold utInvStA utVcInitA
      have k : (fun q => if utVcRetQA t (specPtr aligned) us.val slots q then (σ'.kheap q).map utVcObjA
          else σ'.kheap q) = σ'.kheap := by
        funext q
        exact if_neg fun g => et g.1
      rw [k]
    rw [e]
    exact Set.mem_singleton _

end

end

end Fl4ProofsA64.P3
