-- GENERATED from Fl4Proofs/P2/AccessNbwMv.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.move` of the accepted NBWait path, and its `PathObl` (line P2-NBW)

`nbw_move`: an accepted run of `syscall.handle_nbwait_local` passes `StepOK` at every write, as the I/O port path's
`io_move` (`AccessIoMv`): the run on p2sl's checked store `gd st IoRS (PW …)` (`P2/MoveSl.lean`) ends as the real
one, and `OwnMap.move_of_gd` (the body is the generated tree, `nbw_isProg`) carries it to `mguard`.

* `NbwPre.ts_notDecW`: `n`'s `TAIL_STATE` decides nothing: of a notification's words `DecW` holds only
  `BOUND_TCB` (offset 24; `TAIL_STATE` is offset 8), and `ko` tracks no notification word (`.free`), so `PW` lets every
  state write it (`OwnMap.wall_nondec`; `SafeW` itself is unchanged: it has no notification case);
* `NbwMid.reW`: `NbwMid` for another write set holding the caller's `BADGE` and `n`'s `TAIL_STATE`;
* `nbw_acc_gd`: the accepted run on `gd` ends as the real run (`guard_acc` with `W = WAll PW`: the I/O port path's
  writes by `IoPre.mvWr`, the caller's `RUNNING` by `IoPre.mvSW`, the two receive writes above);
* **`nbw_move`**: `PathObl.move` of an accepted run;
* **`nbw_pathObl`**: `PathObl` of the NBWait path with the I/O port path's sets `IoRS` / `IoWS` / `IoDS`
  (`acc` = `nbw_acc`, `dec_alt` = `nbw_dec_alt`, `move` = `nbw_dec_alt` / `nbw_move`).

Premises: those of `NbwPre`; `RegionOK` [J], `UserOK` [J], `IoLayA` [J] of the layout; `hmA` [J]: `ko`'s memory
`m0` agrees with the entry state on every TCB's `AFFINITY` (as `io_move`).
-/
import Fl4ProofsA64.P2.AccessNbwRa
import Fl4ProofsA64.P2.AccessIoMv
import Fl4ProofsA64.P2.NbwProg  -- a64: x86_64 P2.ProgGenNbLP
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW own region RegionOK fld oAFFINITY GateField TimerField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `NbwMid` for another write set holding the caller's `BADGE` and `n`'s `TAIL_STATE`. -/
theorem NbwMid.reW {R W W' : U64 → Prop} {s s2 : S} {t n : U64} {C : U64 → U64 → Prop} {sl : U64}
    (M : NbwMid (L := L) R W s s2 t n C sl) (hb : W' (regA t layout.reg.BADGE))
    (hts : W' (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) : NbwMid (L := L) R W' s s2 t n C sl :=
  { k := M.k, c := M.c, cur := M.cur, cap := M.cap, yld := M.yld, sc := M.sc, inq := M.inq, af := M.af
    dom := M.dom, wbr := hb, hsl := M.hsl, hR0 := M.hR0, hR8 := M.hR8, hRc := M.hRc, hcl := M.hcl
    hroot := M.hroot, hRf := M.hRf, rh := M.rh, td := M.td, rs := M.rs, dt := M.dt, cd := M.cd, nbt := M.nbt
    nw := fun h => ⟨(M.nw h).1, (M.nw h).2.1, hts, (M.nw h).2.2.2⟩, aBg := M.aBg, aTs := M.aTs, hD := M.hD }

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}
variable {A : Type} {ar : machine.Arch A} {number : I64}

/-- **`n`'s `TAIL_STATE` decides nothing.** -/
theorem NbwPre.ts_notDecW {s : S} (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) (hK : RegionOK K) :
    ¬ OwnMap.DecW K (epTSA n) := by
  obtain ⟨n64, nf⟩ := P.nfit
  have hr := P.nreg _ (show InW n 64 (epTSA n) by rw [InW, epTSA_val nf]; omega)
  rintro (⟨t, off, ht, ho, e⟩ | hs | ⟨p, hp, e⟩ | ⟨p, b, hb, e⟩)
  · have h1 := (hK.tcb t ht off (by rcases ho with e | e | e | e | e <;> simp [e])).1
    rw [← e, hr] at h1; cases h1
  · rw [hK.slot _ hs] at hr; cases hr
  · obtain ⟨h1, h2⟩ := hK.ntfn p hp
    rw [← e, hr] at h1
    injection h1 with h1
    subst h1
    rw [← e, epTSA_val nf] at h2
    omega
  · have h1 := (hK.scw p b hb).1
    rw [← e, hr] at h1; cases h1

/-- **The accepted NBWait path on the checked store `gd` ends as the real run.** -/
theorem nbw_acc_gd (hA : P0.ArchTotal ar) (hK : RegionOK K) (hLA : IoLayA K) {s s' : S} {a a' : A}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {lk : U64 → Prop}
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    syscall.handle_nbwait_local (gd st (IoRS (st := st) K Locks s) (OwnMap.PW (L := L) K (L.cpu s) lk (L.mem s)))
      ar s a number n = ok (true, s', a') := by
  obtain ⟨nx, s1, s2, a1, -, hs1, hu, hh⟩ := nbw_inv h
  have w := prefix_writes ar hA P.io.tp P.io.np P.io.cT hs1 hu
  have e1 : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    w.2.2 _ (field_aligned P.io.tA (by simp) (by simp)) (preW_tcb P.io.tA P.io.np P.io.cT (K := 3464#u64) (by simp)
      (by simp))
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := by rw [← e1]; exact (here_facts hh).sc
  have hsc0 : L.mem s (scA (L.curW s)) = L.cscW s := (P.io.hcsc hsc).symm
  have hW := P.io.mvWr hK hLA (c := L.cpu s) (lk := lk) (m := L.mem s)
  obtain ⟨-, aTs, -⟩ := nbw_hD P (x := s) rfl rfl
  have wts : WAll (OwnMap.PW (L := L) K (L.cpu s) lk (L.mem s)) (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := by
    rw [← epTSA_ntfn]; exact OwnMap.wall_nondec aTs (P.ts_notDecW hK)
  exact syscall.handle_nbwait_local.guard_acc ar (fun o h1 h2 => ⟨(P.io.nd (Locks := Locks) o h1 h2).1, hW.nd o h1 h2⟩)
    (P.io.home (Locks := Locks) (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).1
    (P.io.reg (Locks := Locks) (by simp [layout.reg.NEXT_IP])).1 (hW.reg _ (by simp [layout.reg.FAULT_IP]))
    (fun nx s1 s2 a1 e1 e2 e3 => by
      obtain ⟨C, sl, M⟩ := nbw_hmid ar hA P hsc0 hsc nx s1 s2 a1 e1 e2 e3
      exact ⟨C, sl, M.reW (hW.reg _ (by simp [layout.reg.BADGE])) wts⟩)
    (nbw_hfin hA P (P.io.ent (Locks := Locks) hW) P.io.mvSW.2) h

/-- **`PathObl.move` of an accepted NBWait run** (module docstring). -/
theorem nbw_move (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K) {s s1 : S}
    {a a1 : A} (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s1, a1)) :
    syscall.handle_nbwait_local (mguard st (fun x y => StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0)
      (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a number n = ok (true, s1, a1) :=
  OwnMap.move_of_gd (F := nbwBody S number n) hK hU (nbw_isProg S number n) ar hmA
    (nbw_acc_gd (lk := Locks s) hA hK hLA P h)

/-- **`PathObl` for the NBWait path** (module docstring). -/
theorem nbw_pathObl (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLA : IoLayA K)
    {P : S → Prop} (hPE : ∀ s, P s → NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)) :
    PathObl st (fun m s a => syscall.handle_nbwait_local m ar s a number n) (fun b => b = true)
      (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) Locks P
      (IoRS (st := st) K Locks) (IoWS (st := st) K Locks) (IoDS (st := st)) := by
  refine ⟨?_, fun s a r hE h hn s' r' Al h' => nbw_dec_alt hA hK hLA (hPE s hE) h hn Al h',
    fun s x _ hx _ => hx.2.2, ?_, ?_, ?_⟩
  · rintro s a ⟨b, s1, a1⟩ hE h rfl
    exact nbw_acc hA (hPE s hE) h
  · intro s x hE hx _
    have Q := (hPE s hE).io
    rcases hx with hx | rfl | rfl | rfl
    · exact hx.2
    · exact (Q.reg (Locks := Locks) (by simp [layout.reg.FAULT_IP])).2.2
    · exact (Q.nd (Locks := Locks) _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2.2
    · exact (Q.nd (Locks := Locks) _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2.2
  · intro s x hE hx
    exact hx.elim (fun h => h.1) fun h => (IoDS.safe (hPE s hE).io h).1
  · rintro s a ⟨b, s1, a1⟩ hE h
    cases b
    · exact (nbw_dec_alt hA hK hLA (hPE s hE) h Bool.false_ne_true (Alt.refl s) h).2.2
    · exact nbw_move hA hK hU hLA (hPE s hE) (hmA s hE) h

end

end Fl4ProofsA64.P2.PathObl
