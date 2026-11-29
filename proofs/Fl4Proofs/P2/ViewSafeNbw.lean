/-
# P2 (line P2-NBW, generation 4): the NBWait path on a narrowed guard, and its objects pinned at a view start

The I/O port path's `ViewSafe` route (`ViewSafeIoAcc` / `ViewSafeIoDec` / `ViewSafeIoPin`) for
`syscall.handle_nbwait_local`, reusing every I/O port lemma for the shared prefix, walk and scheduler words:

* accepted runs: `AccessNbwAcc.nbw_accN` (the I/O port path's `IoNar` with `NbwNar`, the notification's words);
* declined runs at an alternative: **`nbw_decN`**, `AccessNbwRa.nbw_dec_on` on any guard `R` / `W` with
  `ViewSafeIoDec.IoNarD` (`io_alt_midDN` after the prefix, `NbwMidD.ofDN`) and the notification's `BOUND_TCB` and
  (where it is unbound or bound to the caller) `SC` in `R`; `NbwPre.bt_alt`: the alternative's `BOUND_TCB` after its
  prefix is the entry's;
* pins (`Fl4Proofs.P2.CoreView`): `nf_ntfn`, `vn_ntfn_bt` (a notification's `BOUND_TCB` is gate-owned, so the view
  keeps it with its owner whatever it holds), `not_vdec_ntfn`, and at a view start state with `NbwPre` at `userP K`:
  **`nbwNar_view`** (`NbwNar` with `NN := VN`, `NW := VNW`: the notification is unbound, or bound to the caller,
  which `io_homes` puts on `c`), **`nbwNarD_bt`** / **`nbwNarD_ns`** (the declined run's notification words in
  `VN ∧ (RS ∨ VKc)` for any `RS`).

No premise. New module; no existing statement changed.
-/
import Fl4Proofs.P2.ViewSafeIoPin
import Fl4Proofs.P2.AccessNbwRa
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap (KLayout InW GateField TimerField)

section
variable {S : Type} {st : machine.Store S} {R : U64 → Prop} [L : LawfulStore st]

/-- (P2-NBW gen 4) `NbwMidD` from `ViewSafeIoDec`'s `IoMidDN` (after the prefix from `s`). -/
theorem NbwMidD.ofDN {s s2 : S} {t n sl : U64} {C : U64 → U64 → Prop}
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o))
    (M : IoMidDN (L := L) R s s2 t C sl) (hbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB))
    (hns : L.mem s2 (ntfnBtA n) = 0#u64 ∨ L.mem s2 (ntfnBtA n) = t → R (ntfnScA n)) :
    NbwMidD (L := L) R s2 t n C sl :=
  { nd := fun o h1 h2 => by rw [M.c, nodeAt_of_ksb M.k]; exact hNd o h1 h2
    cur := M.cur, cap := M.cap, yld := M.yld, hsl := M.hsl, hR0 := M.hR0, hR8 := M.hR8, hRc := M.hRc
    hcl := M.hcl, hroot := M.hroot, hRf := M.hRf _, rh := M.rh, td := M.td, rs := M.rs, dt := M.dt, cd := M.cd
    af := M.af, dom := M.dom, sc := M.sc, inq := M.inq, bt := hbt, ns := hns }

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}

/-- (P2-NBW gen 4) **The alternative's `BOUND_TCB` after its prefix is the entry's** (the prefix writes no
notification word; the alternative agrees with the entry on `IoRS`, which holds `BOUND_TCB`). -/
theorem NbwPre.bt_alt {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {nx : U64} {s1' s2' : S} {a1 : A}
    (hs1 : obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 2#u64) = ok s1')
    (hu : sched.update_timestamp st ar s1' a = ok (s2', a1)) : L.mem s2' (ntfnBtA n) = L.mem s (ntfnBtA n) := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]
    exact G.m _ (P.io.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).1
  obtain ⟨⟨Q, Rq, hq⟩, -, -, -, -⟩ := P.io.bxi
  obtain ⟨n64, nf⟩ := P.nfit
  have hbt : InW n 64 (ntfnBtA n) := by
    unfold ntfnBtA; rw [InW, wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have abt : Aligned (ntfnBtA n) := by
    unfold Aligned ntfnBtA; rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [Al.cpu]; exact P.io.np.ksb Al.ksb
  have hcT' : L.curW s' ∈ T := by rw [hcur]; exact P.io.cT
  have hcC' : L.cpu s' ∈ Cs := by rw [Al.cpu]; exact hq.cur
  rw [← hcur] at hs1
  have w := prefix_writes ar hA P.io.tp hN' hcT' hs1 hu
  rw [pre_out w hN' hcC' hcT' P.io.tp ((P.nout _ hbt abt).ksb Al.ksb)]
  exact G.m _ P.nbt

/-- (P2-NBW gen 4) **`nbw_ra_dec` on a narrowed guard** (module docstring; `ViewSafeIoDec.io_decN`'s analog). -/
theorem nbw_decN {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {R W : U64 → Prop} (N : IoNarD (L := L) K R W s)
    (hbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB))
    (hns : L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s → R (ntfnScA n))
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) :
    syscall.handle_nbwait_local (guard st R W) ar s' a number n = ok r := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  refine nbw_dec_on hA P Al h0 hr0 h N.nd (N.cur 3456#u64 (by simp) (by simp))
    (N.reg P.io.tA (by simp [layout.reg.NEXT_IP])) N.fi (fun nx s1 s2 a1 e1 e2 => ?_)
  obtain ⟨C, sl, M⟩ := io_alt_midDN hA P.io N Al e1 e2
  exact ⟨C, sl, NbwMidD.ofDN (fun o h1 h2 => by rw [G.node]; exact (N.nd o h1 h2).1) M hbt
    (fun hb => hns (by rw [← P.bt_alt hA Al e1 e2]; exact hb))⟩

end

end Fl4Proofs.P2.PathObl

namespace Fl4Proofs.P2.CoreView
open fl4_core Fl4Proofs.P1 Fl4Proofs.P2.PathObl
open Fl4Proofs.P2.OwnMap
open Fl4Proofs.P2.OwnMapP (KLayoutP ownP RegionOKP UserOKP ownP_pte ownP_off)
open Fl4Proofs.P2.OwnMapV (ownV_off ownV_on_mem)

noncomputable section
open Classical

/-! ## Notification words -/

theorem nf_ntfn {K : KLayout} {c : U64} {ρ : U64 → U64} {b p : U64} (hr : region K b = .ntfn p)
    (ha : K.heap (ρ (fld p 24#u64)) = some .tcb → ρ (fld (ρ (fld p 24#u64)) oAFFINITY) = c) :
    NotForeign K c ρ b := by
  unfold NotForeign
  refine ⟨fun t h => ?_, fun p' h => ?_, fun d h => ?_, fun p' h => ?_⟩ <;> rw [hr] at h <;> cases h
  exact ha

/-- **A notification's `BOUND_TCB` is kept by the view, value and owner** (it is gate-owned whatever it holds). -/
theorem vn_ntfn_bt {K : KLayoutP} (hK : RegionOKP K) {c : U64} {ρ : U64 → U64} {b p : U64}
    (hr : region K.toKLayout b = .ntfn p) (ho : b.val - p.val = 24) : VN K c ρ b := by
  have e1 : view K.toKLayout c ρ b = ρ b := view_none (by simp only [repl, repl2, hr])
  refine ⟨e1, ?_⟩
  have hp : b ∉ K.ptes := fun h => by rw [hK.none _ h] at hr; cases hr
  have hv : ¬ ∃ v, Fl4Proofs.P2.OwnMapV.InVcpu K.toKLayoutV v b := by
    rintro ⟨v, hv⟩; rw [hK.base.none v _ hv] at hr; cases hr
  rw [ownP_off hp, ownP_off hp, ownV_off hv, ownV_off hv]
  simp only [own, hr, ntfnOwner, ho, if_true]

/-- A notification word other than `BOUND_TCB` decides no `VDD` owner. -/
theorem not_vdec_ntfn {K : KLayout} (hK : RegionOK K) {c : U64} {ρ : U64 → U64} {q p : U64}
    (hr : region K q = .ntfn p) (ho : q ≠ fld p 24#u64) : ¬ VDec K c ρ q := by
  rintro (⟨t, off, ht, -, ho', rfl⟩ | ⟨p', hp, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨p', b, hb, -, rfl⟩)
  · rw [(hK.tcb t ht off (decOff_list ho')).1] at hr; cases hr
  · rw [(hK.ntfn p' hp).1] at hr; cases hr; exact ho rfl
  · rw [(hK.tcb t ht _ (Or.inl rfl)).1] at hr; cases hr
  · rw [(hK.scw p' b hb).1] at hr; cases hr

/-! ## The pins at a view start state -/

section pins
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {Locks : S → U64 → Prop} {n : U64}

/-- **The notification's words at a view start state are not foreign** where it is unbound or bound to the caller,
and its `BOUND_TCB` is the view's (module docstring). -/
theorem nbw_homes {K : KLayoutP} {c : U64} {ρ : U64 → U64}
    (P : NbwPre st (Fl4Proofs.P2.E2EP.userP K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hK : RegionOKP K) (hm : ∀ x, Aligned x → x ∉ K.user → L.mem s x = view K.toKLayout c ρ x) :
    (∀ b, InW n 64 b → region K.toKLayout b = .ntfn n) ∧ ρ (fld n 24#u64) = L.mem s (ntfnBtA n) ∧
      (L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s →
        ∀ b, InW n 64 b → NotForeign K.toKLayout c ρ b) := by
  obtain ⟨n64, nf⟩ := P.nfit
  have nreg : ∀ b, InW n 64 b → region K.toKLayout b = .ntfn n := fun b hb => P.nreg b hb
  have hbt : InW n 64 (ntfnBtA n) := by
    unfold ntfnBtA; rw [InW, wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have abt : Aligned (ntfnBtA n) := by
    unfold Aligned ntfnBtA; rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have ku : ntfnBtA n ∉ K.user := fun hu => by
    have e := (P.io.lay.user _ (Or.inl (Or.inl hu))).1
    rw [P.nreg _ hbt] at e; cases e
  have eb : ρ (fld n 24#u64) = L.mem s (ntfnBtA n) := by
    have ef : ntfnBtA n = fld n 24#u64 := UScalar.eq_of_val_eq (by
      unfold ntfnBtA fld
      rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega), wadd_val' (by simp <;> omega)]
      simp [layout.ntfn.BOUND_TCB])
    have ev : view K.toKLayout c ρ (ntfnBtA n) = ρ (ntfnBtA n) := view_none (by simp only [repl, repl2, nreg _ hbt])
    rw [hm _ abt ku, ev, ef]
  refine ⟨nreg, eb, fun hb b hw => nf_ntfn (nreg b hw) fun ht => ?_⟩
  rw [eb] at ht ⊢
  rcases hb with h0 | hc
  · rw [h0] at ht; exact absurd ht P.h0
  · rw [hc]; exact (io_homes P.io hK hm).1

/-- **`NbwNar` at a view start state**: `NN := VN`, `NW := VNW` (module docstring). -/
theorem nbwNar_view {K : KLayoutP} {c : U64} {ρ : U64 → U64}
    (P : NbwPre st (Fl4Proofs.P2.E2EP.userP K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hK : RegionOKP K) (hm : ∀ x, Aligned x → x ∉ K.user → L.mem s x = view K.toKLayout c ρ x) :
    NbwNar (L := L) (VN K c ρ) (VNW K c ρ) n s := by
  have hK0 := hK.base.base
  obtain ⟨n64, nf⟩ := P.nfit
  obtain ⟨nreg, -, hnf⟩ := nbw_homes P hK hm
  have iw : ∀ o : U64, o.val < 64 → InW n 64 (core.num.U64.wrapping_add n o) := fun o ho => by
    rw [InW, wadd_val' (by omega)]; omega
  refine ⟨vn_ntfn_bt hK (nreg _ (iw _ (by simp [layout.ntfn.BOUND_TCB])))
    (by rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]), fun hb => ?_⟩
  have vn : ∀ o : U64, o.val < 64 → VN K c ρ (core.num.U64.wrapping_add n o) := fun o ho =>
    vn_of_nf hK (hnf hb _ (iw o ho))
  have ets : (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ≠ fld n 24#u64 := fun e => by
    have e' := congrArg UScalar.val e
    unfold fld at e'
    rw [wadd_val' (by simp [layout.ntfn.TAIL_STATE]; omega), wadd_val' (by simp <;> omega)] at e'
    simp [layout.ntfn.TAIL_STATE] at e'
  have hts := nreg _ (iw layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE]))
  exact ⟨vn _ (by simp [layout.ntfn.SC]), vn _ (by simp [layout.ntfn.TAIL_STATE]),
    ⟨vn _ (by simp [layout.ntfn.TAIL_STATE]), vkc_of hK0 (fun t h => by rw [hts] at h; cases h),
      not_vdec_ntfn hK0 hts ets⟩, vn _ (by simp [layout.ntfn.BADGE])⟩

/-- **The declined run's `BOUND_TCB` in `VN ∧ (RS ∨ VKc)`** (any `RS`). -/
theorem nbwNarD_bt {K : KLayoutP} {c : U64} {ρ : U64 → U64} {RS : U64 → Prop}
    (P : NbwPre st (Fl4Proofs.P2.E2EP.userP K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) (hK : RegionOKP K) :
    VN K c ρ (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) ∧
      (RS (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) ∨
        VKc K.toKLayout c ρ (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB)) := by
  obtain ⟨n64, nf⟩ := P.nfit
  have hr : region K.toKLayout (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) = .ntfn n :=
    P.nreg _ (by rw [InW, wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]; try omega)
  exact ⟨vn_ntfn_bt hK hr (by rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]),
    Or.inr (vkc_of hK.base.base (fun t h => by rw [hr] at h; cases h))⟩

/-- **The declined run's notification `SC` in `VN ∧ (RS ∨ VKc)`** where it is unbound or bound to the caller. -/
theorem nbwNarD_ns {K : KLayoutP} {c : U64} {ρ : U64 → U64} {RS : U64 → Prop}
    (P : NbwPre st (Fl4Proofs.P2.E2EP.userP K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hK : RegionOKP K) (hm : ∀ x, Aligned x → x ∉ K.user → L.mem s x = view K.toKLayout c ρ x)
    (hb : L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s) :
    VN K c ρ (ntfnScA n) ∧ (RS (ntfnScA n) ∨ VKc K.toKLayout c ρ (ntfnScA n)) := by
  obtain ⟨n64, nf⟩ := P.nfit
  obtain ⟨nreg, -, hnf⟩ := nbw_homes P hK hm
  have hw : InW n 64 (ntfnScA n) := by rw [InW, ntfnScA_val nf]; omega
  exact ⟨vn_of_nf hK (hnf hb _ hw), Or.inr (vkc_of hK.base.base (fun t h => by rw [nreg _ hw] at h; cases h))⟩

end pins

end
end Fl4Proofs.P2.CoreView
