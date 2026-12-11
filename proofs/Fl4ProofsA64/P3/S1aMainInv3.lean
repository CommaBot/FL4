import Fl4ProofsA64.P3.S1aMainW3Apart
import Fl4ProofsA64.P3.S1aNewTcb
import Fl4ProofsA64.P3.S1aActUtKeep

/-!
P3 (aarch64, W36 slot 4): **`main_inv_3`: `MainInv` at the exit of main-line step 3** (the proof of `MainInv3Stmt`'s shape, at the boot positions).

* **`MainOld` at `y`** from `MainOld` before the step: `MainOld.of_writes` (S2) with the write set `W3`; its `hW` is `W3Geo.apart_old` (`S1aMainW3Apart`), the four changing words keep their values because `W3` misses them (same lemma).
* **`MainNew` at `y`** from `Post3`: `NewTcbZero` (`newTcbZero_of_win` from `Post3.win` and `Post3.zero`) gives the new TCB's cap slots, `STATE`, `MCP`, `SC`, `YIELD_TO`, affinity, `IN_QUEUES`, `RUN_VCPU`, `vcpu.bound`; `Post3.dom` and `MainOld.curDom` give the domain word; `Post3.cap` gives slot `1001`; `Post3.heap` gives `t ∈ H'.tcbs` and the TCB set.
Premises (named): the boot positions `W3Geo`; the entry heap's TCB set `{idl, r}` and that `t` is fresh in it (`g1.H t = none`) for the SC set to carry over; `nx ∈ w1OS` when non-null; `MainFit`; the layout facts for `t` (`MainDisj`, `IdlDisj`, `KsDisj`; from `Post3.addr` and the boot layout).
No [S]/[J]/[W] of its own. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The values of `p` as a `MainV`: `p.withV (MainV.ofP p) = p`. -/
def MainV.ofP (p : MainP) : MainV :=
  { vMcp := p.vMcp, vSc := p.vSc, vScTcb := p.vScTcb, vS0a := p.vS0a, vS0b := p.vS0b, vS1a := p.vS1a, vS1b := p.vS1b,
    vNxCn := p.vNxCn, vNxVs := p.vNxVs, vState := p.vState, vInq := p.vInq, vQ255 := p.vQ255 }

theorem MainP.withV_ofP (p : MainP) : p.withV (MainV.ofP p) = p := rfl

/-- **`MainNew` at `y` from `Post3`** (module docstring). -/
theorem mainNew_of_post3 {g1 g' : S1aG BS} {s4 y : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p : MainP} {UT nfi : U64}
    (hP : p.AtExit3) (post : Post3 g1 g' s4 y extra p.cn UT nfi p.t) (hcur : bL.mem y (wa (bL.ksb y) 8#u64) = p.dom)
    (hcpu : bL.cpu y = 0#u64) (ht : TcbAddr p.t)
    (hT : ∀ u ∈ g1.H.tcbs, u = p.idl ∨ u = p.r)
    (dRsc : MainDisj bst y p.r p.t p.rsc p.cn) (dSc : MainDisj bst y p.r p.t p.sc p.cn)
    (dIdlR : IdlDisj bst y p.idl p.r p.t p.rsc p.cn) (dIdlS : IdlDisj bst y p.idl p.r p.t p.sc p.cn)
    (ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn)
    (ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn) :
    MainNew g'.H p y := by
  obtain ⟨hMcp, hSc, hScTcb, hS0a, hS0b, hS1a, hS1b, hNxCn, hNxVs, hState, hInq, hQ⟩ := hP
  have nz : NewTcbZero bst y p.t := newTcbZero_of_win ht (by simp) post.win post.zero
  have nzw : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ TcbInitK K.val → bL.mem y (wa p.t K) = 0#u64 :=
    fun K h1 h2 h3 => nz.word h1 h2 h3
  exact
    { slNew := by simpa [mainSlot] using post.cap
      tSlot0 := by
        have := nz.slot ht (i := 0#u64) (by simp)
        rw [hS0a, hS0b]; exact this
      tSlot1 := by
        have := nz.slot ht (i := 1#u64) (by simp)
        rw [hS1a, hS1b]; exact this
      tSlot2 := nz.slot ht (i := 2#u64) (by simp)
      tSlot3 := nz.slot ht (i := 3#u64) (by simp)
      tState := by rw [hState]; exact nz.state
      tMcp := by rw [hMcp]; exact nzw 3440#u64 (by simp) (by simp) (by simp [TcbInitK])
      tSc := by rw [hSc, scA_eq]; exact nzw 3464#u64 (by simp) (by simp) (by simp [TcbInitK])
      tYield := nzw 3472#u64 (by simp) (by simp) (by simp [TcbInitK])
      tAff := by rw [affA_eq, hcpu]; exact nzw 3520#u64 (by simp) (by simp) (by simp [TcbInitK])
      tInq := by rw [hInq]; exact nzw 3592#u64 (by simp) (by simp) (by simp [TcbInitK])
      tRunVcpu := post.zero 3664#u64 (by unfold TcbZK; simp)
      tVcpu := by
        have h0 := post.zero 3664#u64 (by unfold TcbZK; simp)
        unfold vcpu.bound
        rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
        simp only [lift, bind_ok, LawfulStore.read_eq]
        rw [h0]
      tDom := by
        have := post.dom
        rw [← hcur]; exact this
      tIn := post.heap.1
      tcbs := fun u hu => by
        rw [post.heap.2.1] at hu
        rcases hu with rfl | hu
        · exact Or.inr (Or.inr rfl)
        · rcases hT u hu with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      dRsc := dRsc, dSc := dSc, dIdlR := dIdlR, dIdlS := dIdlS, ksDT := ksDT, ksCD := ksCD }

end

end Fl4ProofsA64.P3
