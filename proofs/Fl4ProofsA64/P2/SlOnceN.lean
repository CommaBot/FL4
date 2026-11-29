-- GENERATED from Fl4Proofs/P2/SlOnceN.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line slhuf, gen 7): the syscall entry's runs on its read set without user words

`ReadOnce` asks `Once` for the read set `SlRS s`, which holds the user words; user words are racy whatever the
read set. A run guarded on `SlRS s ∧ NU K` (`NU K`: aligned, not a user word) makes no racy read
(`once_of_guardG`, then `once_monoR`). Guarded runs on two sets combine (`interp_guard_meet`), so it is enough
to run the arm's existing guard lemma once more at `R := NU K`, `W := ⊤`.

* `SlOF`, `slOF_of`: every entry fact of the syscall path at a bundle state with the canonical `Q`
  (`SlPre`, `SlEnt`, `SlHere`, `SlAccIn`, `SlThrIn`, `SlDecIn`), as `sl_localPathK` builds them.
* `interp_guard_meet`: a run on `guard st R1 W1` and on `guard st R2 W2` is a run on the meet.
* `scAccNU`, `rdHead_hereN`, `SlJAt.tabNU` (P3's VSpace placement: no ASID-table or pool word is a user word,
  vlift's `SlJAtZ.vsU`), `rdTabN`, `nuReg`, **`fltAcc_nuT`**: the trap arm's access facts at `NU K`.
* **`sl_trap_acc_guardN`**: an accepted trap arm runs on `guard st (NU K) ⊤`.
* **`sl_once_accN`**: an entry whose run is guarded on `SlRS s ∧ NU K` gives `Once` at every alternative.

No premises beyond the entry facts.

AArch64 copy (P2-A64S): `interp_guard_meet`, `rrDec_nu`, `sl_dec_guardN`, `sl_once_accN`; `SlOF`,
`slOF_of` and the `NU` helpers are `P2/SlNUA.lean`'s (`SlNUK` [J] for P3's `SlJAt`), `fltAcc_nuT` and
`sl_trap_acc_guardN` `P2/SlNUF.lean`'s (AArch64's `FltAcc`); x86_64's `RdTab` is inside AArch64's `VmRootR`
(`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.SlOnceL
import Fl4ProofsA64.P2.SlNUA  -- a64: x86_64 P2.SlJLk2
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.E2E (Once)

/-! ## Guarded runs meet -/

section meet
open Classical
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}

theorem interp_guard_meet {R1 W1 R2 W2 : U64 → Prop} {X : Type} (p : SProg X) (hz : NoZero p) :
    ∀ (s : S) (a : A) (r : X × S × A), interp (guard st R1 W1) ar p s a = ok r →
      interp (guard st R2 W2) ar p s a = ok r →
      interp (guard st (fun q => R1 q ∧ R2 q) (fun q => W1 q ∧ W2 q)) ar p s a = ok r := by
  induction p with
  | ret x => intro s a r h1 _; exact h1
  | err e => intro s a r h1; exact absurd h1 fail_not_ok
  | rd q k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h1
    obtain ⟨v', hv', hk'⟩ := bok.mp h2
    by_cases hq1 : R1 q
    · by_cases hq2 : R2 q
      · rw [guard_read hq1] at hv
        rw [guard_read hq2, hv] at hv'
        cases ok_inj_ff hv'
        exact bok.mpr ⟨v, by rw [guard_read (R := fun q => R1 q ∧ R2 q) ⟨hq1, hq2⟩]; exact hv,
          ih v (hz v) s a r hk hk'⟩
      · rw [guard_read_out hq2] at hv'; exact absurd hv' fail_not_ok
    · rw [guard_read_out hq1] at hv; exact absurd hv fail_not_ok
  | rdp q k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h1
    obtain ⟨v', hv', hk'⟩ := bok.mp h2
    by_cases hq1 : R1 q ∧ R1 (core.num.U64.wrapping_add q 8#u64)
    · by_cases hq2 : R2 q ∧ R2 (core.num.U64.wrapping_add q 8#u64)
      · rw [guard_read_pair hq1.1 hq1.2] at hv
        rw [guard_read_pair hq2.1 hq2.2, hv] at hv'
        cases ok_inj_ff hv'
        exact bok.mpr ⟨v, by
          rw [guard_read_pair (R := fun q => R1 q ∧ R2 q) ⟨hq1.1, hq2.1⟩ ⟨hq1.2, hq2.2⟩]; exact hv,
          ih v (hz v) s a r hk hk'⟩
      · have : (guard st R2 W2).read_pair s q = fail .panic := by
          show (if R2 q ∧ R2 (core.num.U64.wrapping_add q 8#u64) then st.read_pair s q else fail .panic) = _
          rw [if_neg hq2]
        rw [this] at hv'; exact absurd hv' fail_not_ok
    · have : (guard st R1 W1).read_pair s q = fail .panic := by
        show (if R1 q ∧ R1 (core.num.U64.wrapping_add q 8#u64) then st.read_pair s q else fail .panic) = _
        rw [if_neg hq1]
      rw [this] at hv; exact absurd hv fail_not_ok
  | wr q v k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨s1, hv, hk⟩ := bok.mp h1
    obtain ⟨s2, hv', hk'⟩ := bok.mp h2
    by_cases hq1 : W1 q
    · by_cases hq2 : W2 q
      · rw [guard_write hq1] at hv
        rw [guard_write hq2, hv] at hv'
        cases ok_inj_ff hv'
        exact bok.mpr ⟨s1, by rw [guard_write (W := fun q => W1 q ∧ W2 q) ⟨hq1, hq2⟩]; exact hv,
          ih hz s1 a r hk hk'⟩
      · rw [guard_write_out hq2] at hv'; exact absurd hv' fail_not_ok
    · rw [guard_write_out hq1] at hv; exact absurd hv fail_not_ok
  | zero q n k ih => exact absurd hz id
  | clr q n k ih => exact absurd hz id
  | ksb k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h1
    obtain ⟨v', hv', hk'⟩ := bok.mp h2
    have e : v' = v := ok_inj_ff (hv'.symm.trans hv)
    subst e
    exact bok.mpr ⟨v', hv, ih v' (hz v') s a r hk hk'⟩
  | cpu k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h1
    obtain ⟨v', hv', hk'⟩ := bok.mp h2
    have e : v' = v := ok_inj_ff (hv'.symm.trans hv)
    subst e
    exact bok.mpr ⟨v', hv, ih v' (hz v') s a r hk hk'⟩
  | masks k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h1
    obtain ⟨v', hv', hk'⟩ := bok.mp h2
    have e : v' = v := ok_inj_ff (hv'.symm.trans hv)
    subst e
    exact bok.mpr ⟨v', hv, ih v' (hz v') s a r hk hk'⟩
  | arch op k ih =>
    intro s a r h1 h2
    simp only [interp] at h1 h2 ⊢
    obtain ⟨⟨v, a'⟩, hv, hk⟩ := bok.mp h1
    obtain ⟨⟨v', a''⟩, hv', hk'⟩ := bok.mp h2
    rw [hv] at hv'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj_ff hv')
    subst e1
    subst e2
    exact bok.mpr ⟨_, hv, ih _ (hz _) s _ r hk hk'⟩

end meet

section N
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {Cs Ω U Sg Ac : Set U64}

/-! ## The entry facts -/

-- a64: dropped SlOF (AArch64 body differs)

-- a64: dropped slOF_of (AArch64 body differs)

/-! ## Words that are no user words -/

-- a64: dropped scAccNU (AArch64 body differs)

-- a64: dropped nuReg (AArch64 body differs)

-- a64: dropped nuRegs (AArch64 body differs)

-- a64: dropped rdHead_hereN (AArch64 body differs)

-- a64: dropped SlJAt.tabNU (AArch64 body differs)

-- a64: dropped rdTabN (AArch64 body differs)

-- a64: dropped fltAcc_nuT (AArch64 body differs)

-- a64: dropped sl_trap_acc_guardN (AArch64 body differs)

set_option maxHeartbeats 4000000 in
/-- **The ReplyRecv arm's declining reads at `NU K`** (`rrDR_nu`, with the current thread's `REFILL_MAX` and
the replied thread's state, fault and SC words unconditionally, its SC head from `SlHere`). -/
theorem rrDec_nu (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hS : ¬ SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDec (L := L) (NU K) X (L.curW s) found.1 found.2 := by
  have B := F.B
  have E := F.E
  have Hh := F.Hh
  have I := F.I
  have hX := B.regionOKX
  have D' := rrDR_nu ar hA B E (slSets_conv K) F.N F.Hh F.Ai hS LP
  have C := slCom_nu ar hA B E F.Hh F.Ai LP
  obtain ⟨-, hcX, aT, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have hc := E.hSt.1
  have nT : ∀ {t o : U64}, K.heap t = some .tcb → 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      o.val ≠ 528 → ¬ SlDS (L := L) s (core.num.U64.wrapping_add t o) := fun ht h1 h2 h3 h4 =>  -- a64: 392->528
    not_slDS_tcb hX E.hN E.hT E.hcT hc Hh.ksb Hh.cpu ht h1 h2 h3 h4
  obtain ⟨hz, -, -, -⟩ := Hh.csc hS
  have eS : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    aT _ E.hcT 3464#u64 (by simp) (by simp) (by simp)
  refine RrDec.of ⟨D'.nd, D'.dt, D'.cd, C.bm, D'.tm, D'.rh, D'.tSt, D'.tSc, ?_, D'.tIq, D'.tMi, D'.tBn,
    D'.tPr, ?_, D'.rRt, D'.rNx, D'.eTS⟩ ?_
  · rw [eS]
    exact nu_scw hX hz (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])
  · intro nt hnt hne
    have e1 := (eq_of_spec_fd (obj.Tcb.bound_ntfn.val X (L.curW s))).symm.trans hnt
    have en : nt = L.mem X (boundA (L.curW s)) := (ok_inj_ff e1).symm
    subst en
    exact D'.ntf (fun h0 => by rw [h0] at hne; simp at hne)
  · intro u hu hu0
    have h1 := obj.Reply.tcb.blk (st := st) X found.1
    rw [hu, WP.spec_ok, slThr_hd_rr ar hA E.hT E.hN E.hcT I hS LP] at h1
    have lv := slLive_rr (st := st) hS (by rw [← h1]; exact hu0)
    have ht := F.N.hthr lv
    rw [h1]
    have tw : ∀ o : U64, 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
        NU K (core.num.U64.wrapping_add (slThr st found.1 s) o) := fun o h1 h2 h3 => nu_tcb hX ht h1 h2 h3
    refine ⟨by rw [stA_eq]; exact tw _ (by simp) (by simp) (by simp), tw 3376#u64 (by simp) (by simp) (by simp),
      tw 3464#u64 (by simp) (by simp) (by simp), tw 3520#u64 (by simp) (by simp) (by simp),
      fun hh => ⟨tw 3432#u64 (by simp) (by simp) (by simp), tw 3592#u64 (by simp) (by simp) (by simp),
        tw 3448#u64 (by simp) (by simp) (by simp), fun usc eu hne => ?_,
        tw 3664#u64 (by simp) (by simp) (by simp)⟩⟩  -- a64: `VCPU`
    have af := I.af lv
    have hh' : L.mem s (affA (slThr st found.1 s)) = L.cpu s := by
      rw [← lp_mem ar hA E.hT E.hN E.hcT LP af.1.1 af.2, hh, hcX]
    have eU : L.mem X (scA (slThr st found.1 s)) = L.mem s (scA (slThr st found.1 s)) :=
      lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ ht 3464#u64 (by simp) (by simp) (by simp)).2.2
        (nT ht (by simp) (by simp) (by simp) (by simp))
    have e1 : usc = L.mem s (scA (slThr st found.1 s)) := by
      rw [tcb_sc_ok] at eu; rw [← ok_inj_ff eu, eU]
    subst e1
    exact rdHead_hereN ar hA hX E Hh LP (Hh.usc hS lv hh' hne)

/-- **A declined run of the syscall entry runs on `guard st (NU K) ⊤`** (`guard_dec` at `R := NU K`: the trap
arm by `fltDec_nu`, the ReplyRecv arm by `rrDec_nu`, whoever the decided thread's home). -/
theorem sl_dec_guardN (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    {a : A} {r : Bool × S × A} (h : syscall.handle_syscall_local st ar s a n found = ok r) (hn : r.1 ≠ true) :
    syscall.handle_syscall_local (guard st (NU K) (fun _ => True)) ar s a n found = ok r := by
  have E := F.E
  have hX := F.B.regionOKX
  have hp : PreDec (L := L) (NU K) (fun _ => True) s :=
    ⟨fun o h1 h2 => F.B.nuNode E.hN h1 h2, trivial, trivial,
      nu_tcb hX E.hSt.1 (o := 3456#u64) (by simp) (by simp) (by simp),
      nuReg hX E.hSt.1 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]), trivial,
      nuReg hX E.hSt.1 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩  -- a64: `X8`
  refine syscall.handle_syscall_local.guard_dec (gS := guard st (NU K) (fun _ => True)) hA E.hT E.hN E.hcT hp
    (fun X a1 csc LP hcs => ?_) (fun hS X a1 n' LP hf =>
      fastpath.fault.guard_dec (fltDec_nu ar hA F.B E F.N F.Hh F.Ai F.I hS LP) hf hn)
    (fun hS X a1 LP hf => fastpath.reply_recv_found.guard_dec (rrDec_nu ar hA F hS LP) hf hn) h
  obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have e : csc = L.cscW s := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X)] at hcs
    rw [← ok_inj_ff hcs]; exact ecs
  subst e
  exact rdHead_hereN ar hA hX E F.Hh LP F.Hh.cs

/-- **`Once` at every alternative of an entry whose run is guarded on `SlRS s ∧ NU K`** (`interp_agree`,
`once_of_guardG`, `once_monoR`). -/
theorem sl_once_accN (hm : E2E.MasksWr st) {s s' : S} {a : A} {W0 : U64 → Prop}
    (hW0 : ∀ w, W0 w → Aligned w)
    (Al : Alt st (SlRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s') {r : Bool × S × A}
    (hg : interp (guard st (fun q => SlRS (st := st) K Locks s q ∧ NU K q) W0) ar
      (R.syscall.handle_syscall_local n found) s a = ok r) :
    Once st ar (SlRS (st := st) K Locks s) (· ∈ K.user) ∅ ∅ (R.syscall.handle_syscall_local n found) s' a := by
  obtain ⟨b, s1, a1⟩ := r
  obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => hw.1.1) hW0 _ (sl_noZero n found) s s' a b s1 a1
    Al.ksb Al.cpu Al.masks (fun w hw => Al.read w hw.1) hg
  exact once_monoR (fun b hb => hb.1) _ ∅ ∅ ∅ s' a
    (once_of_guardG (fun q hq => hq.2.2) _ (sl_noZero n found) ∅ ∅ s' a _ hg') subset_rfl

end N

end Fl4ProofsA64.P2.PathObl
