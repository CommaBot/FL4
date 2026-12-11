import Fl4ProofsA64.P3.S1aCfgSys
import Fl4ProofsA64.P3.S1aRunHw
import Fl4ProofsA64.P3.S1aRunUser

/-!
P3 (aarch64, W36 slot 4): **the user step plus the next entry, for any lists of writes** (`usrS4`, `usr_writes`, `usr_regRd`, `usr_bufRd`, `run_next_user`) — the assembly template of the main line, step independent.

`usrS4 c y bl rl` is the state after the user step (buffer words `bl`, then saved registers `rl` of the current thread `c`); `rcPre` of it is the state the next entry's prefix leaves.
* `UsrAW bl rl c`: the words written (buffer words, the registers of `rl`, and the prefix's `FAULT_IP`); `usr_writes`: `WritesIn y (rcPre (usrS4 …) c) (UsrAW …)`;
* `usr_regRd` / `usr_bufRd`: a written register / buffer word reads its value at `rcPre (usrS4 …) c`;
* `UsrPage`: the user-frame facts the buffer words need (`hW` of `S1aRunG.next`): a page object of the heap, the words in `Uq`, in the page, off every `OS` slot, and a `Frame` cap of an `OS` slot covering the page;
* **`run_next_user`**: from a run to the exit state `y` (with `SysPlace` over `g₁` at `y`, `RunCtx` of the current thread), any entry step `S1aStepAny … (usrS4 …) y'` extends the run: `S1aRunG … y'` and `S1aExitState … y'`.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **The state after the user step**: buffer words `bl`, then saved registers `rl` of thread `c`. -/
def usrS4 (c : U64) (y : BS) (bl rl : List (U64 × U64)) : BS := usrReg bst c (usrBuf bst y bl) rl

/-- **The words the user step writes, and the prefix's `FAULT_IP`**. -/
def UsrAW (bl rl : List (U64 × U64)) (c : U64) (b : U64) : Prop :=
  (∃ p ∈ bl, p.1 = b) ∨ (∃ p ∈ rl, b = Endp.regA c p.1) ∨ b = Endp.regA c layout.reg.FAULT_IP

theorem usr_writes {c : U64} (hT : TcbAddr c) {bl rl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1) (hr : ∀ p ∈ rl, p.1.val < 37) (y : BS) :
    WritesIn bst y (rcPre (usrS4 c y bl rl) c) (UsrAW bl rl c) := by
  have w1 := usrBuf_writes (st := bst) hal y
  have w2 := usrReg_writes (st := bst) hT hr (usrBuf bst y bl)
  have al : Aligned (Endp.regA c layout.reg.FAULT_IP) := by
    have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have := hT.align
    unfold Aligned; omega
  have w3 := writesIn_wr (st := bst) (s := usrS4 c y bl rl)
    (v := core.num.U64.wrapping_sub (bL.mem (usrS4 c y bl rl) (regWA c layout.reg.NEXT_IP)) 4#u64) al
  unfold rcPre
  exact ((w1.mono fun b h => Or.inl h).trans ((w2.mono fun b h => Or.inr (Or.inl h)).trans
    (w3.mono fun b h => Or.inr (Or.inr h)))).mono fun b h => h.elim id fun h => h.elim id id

/-- **A written register reads its value at `rcPre (usrS4 …) c`** (indices distinct, `< 37`, none is `FAULT_IP`). -/
theorem usr_regRd {c : U64} (hT : TcbAddr c) {bl rl : List (U64 × U64)} (hr : ∀ p ∈ rl, p.1.val < 37)
    (hnd : (rl.map Prod.fst).Nodup) (hne : ∀ p ∈ rl, p.1.val ≠ 34) (y : BS) {r v : U64} (hm : (r, v) ∈ rl) :
    bL.mem (rcPre (usrS4 c y bl rl) c) (regWA c r) = v := by
  have hr' : r.val < 37 := hr (r, v) hm
  have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have a := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
  have b := Endp.regA_val hT (i := r) hr'
  have hn : r.val ≠ 34 := hne (r, v) hm
  have hal : ∀ i : U64, i.val < 37 → Aligned (Endp.regA c i) := fun i hi => by
    have := Endp.regA_val hT (i := i) hi
    have := hT.align
    unfold Aligned; omega
  have e1 : bL.mem (rcPre (usrS4 c y bl rl) c) (regWA c r) = bL.mem (usrS4 c y bl rl) (regWA c r) := by
    unfold rcPre
    exact bL.mem_wr_ne (hal _ (by omega)) (hal _ hr') (by show (Endp.regA c layout.reg.FAULT_IP).val ≠ (Endp.regA c r).val; omega)
  rw [e1]
  unfold usrS4
  exact usrReg_mem_in (st := bst) (c := c) (rl := rl) hT hr hnd (usrBuf bst y bl) (p := (r, v)) hm

/-- **A written buffer word reads its value at `rcPre (usrS4 …) c`** (the word is no register of `c`). -/
theorem usr_bufRd {c : U64} (hT : TcbAddr c) {bl rl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1)
    (hnd : (bl.map Prod.fst).Nodup) (hr : ∀ p ∈ rl, p.1.val < 37) (hreg : ∀ p ∈ bl, ∀ i : U64, i.val < 37 → (Endp.regA c i).val ≠ p.1.val)
    (y : BS) {b v : U64} (hm : (b, v) ∈ bl) : bL.mem (rcPre (usrS4 c y bl rl) c) b = v := by
  have a : Aligned (Endp.regA c layout.reg.FAULT_IP) := by
    have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have := hT.align
    unfold Aligned; omega
  unfold rcPre
  rw [bL.mem_wr_ne a (hal (b, v) hm) (hreg (b, v) hm _ (by simp [layout.reg.FAULT_IP]))]
  unfold usrS4
  rw [usrReg_mem_out hT hr _ (hal (b, v) hm) (fun p hp e => hreg (b, v) hm p.1 (hr p hp) (congrArg UScalar.val e))]
  exact usrBuf_mem_in (st := bst) hal hnd y hm

/-- **The user-frame facts of the buffer words** (module docstring). -/
structure UsrPage (g1 : S1aG BS) (y : BS) (bl : List (U64 × U64)) : Prop where
  ex : ∃ (ptr sl : U64) (size : capability.FrameSize) (rights : U64) (x1 x2 : Bool) (x3 x4 bits : U64),
    g1.H ptr = some (.other 12) ∧ sl ∈ g1.OS ∧ capA bst y sl = .Frame ptr size rights false x1 x2 x3 x4 ∧
    capability.FrameSize.bits size = ok bits ∧ 2 ^ 12 ≤ 2 ^ bits.val ∧
    ∀ p ∈ bl, p.1 ∈ g1.Uq ∧ Aligned p.1 ∧ ptr.val ≤ p.1.val ∧ p.1.val < ptr.val + 2 ^ 12 ∧
      ∀ z ∈ g1.OS, ¬ (z.val ≤ p.1.val ∧ p.1.val < z.val + 32)

theorem UsrPage.hW {g1 : S1aG BS} {y : BS} {bl : List (U64 × U64)} (P : UsrPage g1 y bl) (hH : HeapOK g1.H) :
    ∀ b ∈ {b : U64 | ∃ p ∈ bl, p.1 = b}, b ∈ g1.Uq ∧ FrBw g1.H g1.OS b ∧ FrCw bst g1.OS y b := by
  obtain ⟨ptr, sl, size, rights, x1, x2, x3, x4, bits, hp, hsl, hc, hbits, hb, hw⟩ := P.ex
  refine hW_page (ptr := ptr) (z := 12) (y := sl) (size := size) (rights := rights) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)
    (bits := bits) hH hp (le_refl _) ?_ ?_ ?_ ?_ hsl hc hbits hb
  · rintro b ⟨p, hpm, rfl⟩; exact (hw p hpm).1
  · rintro b ⟨p, hpm, rfl⟩; exact (hw p hpm).2.1
  · rintro b ⟨p, hpm, rfl⟩; exact ⟨(hw p hpm).2.2.1, (hw p hpm).2.2.2.1⟩
  · rintro b ⟨p, hpm, rfl⟩ z hz; exact (hw p hpm).2.2.2.2 z hz

/-- **The assembly template: a run to the exit state `y`, a user step, one more entry** (module docstring). -/
theorem run_next_user {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {g g1 : S1aG BS} {s y y' : BS} {bl rl : List (U64 × U64)}
    {c sc cn ib : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (ni : bL.idleW y ≠ bL.curW y) (R : RunCtx bst g1.H.tcbs c sc cn ib y)
    (hPl : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra slot)
    (P : UsrPage g1 y bl) (hal : ∀ p ∈ bl, Aligned p.1) (hr : ∀ p ∈ rl, p.1.val < 37)
    (hAp : ∀ b, UsrAW bl rl c b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32))
    (step : S1aStepAny bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty
      extra slot (usrS4 c y bl rl) y') :
    S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y' ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y' := by
  have hW := P.hW hPl.heap
  have w : WritesIn bst y (usrBuf bst y bl) (fun b => b ∈ {b : U64 | ∃ p ∈ bl, p.1 = b}) := usrBuf_writes hal y
  have kOS : OSKeep bst g1.OS y (usrBuf bst y bl) :=
    OSKeep.ofApart hPl.os w (fun b hb z hz => hAp b (Or.inl hb) z hz)
  have hP := SysPlace.keepO hPl kOS w.1
  have u : UserRegs bst g1.H.tcbs (usrBuf bst y bl) (usrS4 c y bl rl) := usrReg_userRegs R.inT hr _
  have uv : UserVcpu bst g1.Vc (usrS4 c y bl rl) (usrS4 c y bl rl) := UserVcpu.refl _
  refine ⟨S1aRunG.next prev ni hW w hP u uv (S1aStepG.same step), ?_⟩
  have E0 := S1aExitState.user exit ni hW w hP
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  exact S1aStepG.exit Wit2.ar1_total E2 (S1aStepG.same step)

end

end Fl4ProofsA64.P3
