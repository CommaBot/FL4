import Fl4ProofsA64.P3.S1aMainOfW
import Fl4ProofsA64.P3.S1aMainRunBase

/-!
P3 (aarch64, W36 slot 2): **`MainOld.usr`: `MainOld` over the user step and the prefix's `FAULT_IP`** (`MainOld.of_writes` with `W := UsrAW …`, the parameters unchanged).
Premises: the user words are off the pinned words (`hW`) and off the four changing words (`hC`: the two root-CNode slot words `nxCn`, `nxVs`, the SC's `TCB` word, the node word of the priority-255 queue head).
No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

theorem MainOld.usr {H : Heap} {T : Set U64} {p : MainP} {y : BS} {bl rl : List (U64 × U64)}
    (inv : MainOld H p y) (hT : TcbAddr p.r) (hal : ∀ q ∈ bl, Aligned q.1) (hr : ∀ q ∈ rl, q.1.val < 37)
    (hW : ∀ b, Aligned b → UsrAW bl rl p.r b → ¬ MainPinOld p y b)
    (hC : ∀ b, Aligned b → UsrAW bl rl p.r b →
      b ≠ wa (mainSlot p.cn 2#u64) 24#u64 ∧ b ≠ wa (mainSlot p.cn 3#u64) 24#u64 ∧ b ≠ scTcbA p.sc ∧
        b ≠ bL.nodeA y (rqOff 255#u64))
    (hN : NodePlaced bst T y (bL.cpu y)) (fit : MainFit p) :
    MainOld H p (rcPre (usrS4 p.r y bl rl) p.r) := by
  have w := usr_writes hT hal hr y
  have c8 := inv.cnAl
  have s8 := inv.scAl
  have fcn := fit.cnFit
  have fsc := fit.scFit
  have alC : ∀ k : U64, k.val < 8192 → Aligned (wa (mainSlot p.cn k) 24#u64) := fun k hk => by
    have e := mainSlot_val (cn := p.cn) (k := k) (by omega) (by omega)
    have e8 : (wa (mainSlot p.cn k) 24#u64).val = (mainSlot p.cn k).val + 24 := waL _ _ 24 (by simp) (by omega)
    show (wa (mainSlot p.cn k) 24#u64).val % 8 = 0
    omega
  have alS : Aligned (scTcbA p.sc) := by
    have e : (scTcbA p.sc).val = p.sc.val + 24 := by
      unfold scTcbA layout.sc.TCB; exact waL _ _ 24 (by simp) (by omega)
    show (scTcbA p.sc).val % 8 = 0
    omega
  have h255 : (255#u64).val = 255 := by simp
  have rq := rqOff_val (p := 255#u64) (by omega)
  have alQ : Aligned (bL.nodeA y (rqOff 255#u64)) :=
    nodeAt_aligned hN (by rw [rq]; omega) (by rw [rq]; omega)
  have ch : ∀ b : U64, Aligned b → ¬ UsrAW bl rl p.r b → bL.mem (rcPre (usrS4 p.r y bl rl) p.r) b = bL.mem y b :=
    fun b ab h => w.2.2 b ab h
  have hc : bL.cpu (rcPre (usrS4 p.r y bl rl) p.r) = bL.cpu y := w.2.1
  have hk : bL.ksb (rcPre (usrS4 p.r y bl rl) p.r) = bL.ksb y := w.1
  have cc : MainChgOld (p.withV ⟨p.vMcp, p.vSc, p.vScTcb, p.vS0a, p.vS0b, p.vS1a, p.vS1b, p.vNxCn, p.vNxVs, p.vState,
      p.vInq, p.vQ255⟩) (rcPre (usrS4 p.r y bl rl) p.r) :=
    { nxCn := (ch _ (alC 2#u64 (by simp)) fun h => (hC _ (alC 2#u64 (by simp)) h).1 rfl).trans inv.nxCn
      nxVs := (ch _ (alC 3#u64 (by simp)) fun h => (hC _ (alC 3#u64 (by simp)) h).2.1 rfl).trans inv.nxVs
      scTcb := (ch _ alS fun h => (hC _ alS h).2.2.1 rfl).trans inv.scTcb
      q255 := by
        have e : (bL.rqQ (rcPre (usrS4 p.r y bl rl) p.r) (bL.cpu (rcPre (usrS4 p.r y bl rl) p.r)) 255#u64).head =
            bL.mem y (bL.nodeA y (rqOff 255#u64)) := by
          show bL.mem _ (bL.nodeAt _ (bL.cpu _) (rqOff 255#u64)) = _
          rw [hc, nodeAt_of_ksb hk]
          exact ch _ alQ fun h => (hC _ alQ h).2.2.2 rfl
        exact e.trans inv.q255 }
  exact MainOld.of_writes inv w (fun b ab hb => hW b ab hb) hN fit (fun _ h => h) cc

end Fl4ProofsA64.P3
