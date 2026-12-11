import Fl4ProofsA64.P3.S1aCfgPreMsg
import Fl4ProofsA64.P3.S1aMainUsr

/-!
P3 (aarch64, W36 slot 4): **the user step before main-line step 3 (Retype of the new TCB), and its message words** (`Msg_3`).

The root thread writes three IPC-buffer words (`IPb + 40 := 1001`, the destination slot; `IPb + 48 := 1`, the window; `IPb + 976 := 2`, the extra cap's cptr: the root CNode in slot 2) and its saved registers
`CAP := 53` (the Untyped), `MSG_INFO := 4230` (`UntypedRetype`, one extra cap, length 6), `X2 := 1` (the TCB type), `X3 = X4 = X5 := 0` (size bits, node index, node depth).
`tcb_regs` and `tcb_buf` read them back at `rcPre (usrS4 RT y tcbBl tcbRl) RT`.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "RT" => (bwv RTb)
local notation "UW5" => (bwv (IPb + 40))
local notation "UW6" => (bwv (IPb + 48))
local notation "UW122" => (bwv (IPb + 976))

def tcbBl : List (U64 × U64) := [(UW5, 1001#u64), (UW6, 1#u64), (UW122, 2#u64)]

def tcbRl : List (U64 × U64) :=
  [(layout.reg.CAP, 53#u64), (layout.reg.MSG_INFO, 4230#u64), (layout.reg.X2, 1#u64), (layout.reg.X3, 0#u64),
    (layout.reg.X4, 0#u64), (layout.reg.X5, 0#u64)]

theorem vTW5 : (UW5).val = IPb + 40 := bwv_val (by norm_num)
theorem vTW6 : (UW6).val = IPb + 48 := bwv_val (by norm_num)
theorem vTW122 : (UW122).val = IPb + 976 := bwv_val (by norm_num)

theorem tcb_rl_lt : ∀ p ∈ tcbRl, p.1.val < 37 := by
  intro p hp
  simp only [tcbRl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1,
    layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

theorem tcb_rl_ne : ∀ p ∈ tcbRl, p.1.val ≠ 34 := by
  intro p hp
  simp only [tcbRl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1,
    layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

theorem tcb_rl_nodup : (tcbRl.map Prod.fst).Nodup := by
  simp [tcbRl, layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3,
    layout.reg.X4, layout.reg.X5]

theorem tcb_bl_page : ∀ p ∈ tcbBl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096 := by
  intro p hp
  simp only [tcbBl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [vTW5]; omega
  · rw [vTW6]; omega
  · rw [vTW122]; omega

theorem tcb_bl_al : ∀ p ∈ tcbBl, Aligned p.1 := by
  intro p hp
  simp only [tcbBl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> unfold Aligned
  · rw [vTW5]
  · rw [vTW6]
  · rw [vTW122]

theorem tcb_bl_nodup : (tcbBl.map Prod.fst).Nodup := by
  have h1 : UW5 ≠ UW6 := fun e => by
    have := congrArg UScalar.val e; rw [vTW5, vTW6] at this; omega
  have h2 : UW5 ≠ UW122 := fun e => by
    have := congrArg UScalar.val e; rw [vTW5, vTW122] at this; omega
  have h3 : UW6 ≠ UW122 := fun e => by
    have := congrArg UScalar.val e; rw [vTW6, vTW122] at this; omega
  simp [tcbBl, h1, h2, h3]

/-- **A written register reads its value** (`hm` names it). -/
theorem tcb_regRd {y : BS} (hT : TcbAddr RT) {r v : U64} (hm : (r, v) ∈ tcbRl) :
    bL.mem (rcPre (usrS4 RT y tcbBl tcbRl) RT) (regWA RT r) = v :=
  usr_regRd hT tcb_rl_lt tcb_rl_nodup tcb_rl_ne y hm

/-- **A written buffer word reads its value** (the page is no register of the root thread). -/
theorem tcb_bufRd {y : BS} (hT : TcbAddr RT) {b v : U64} (hm : (b, v) ∈ tcbBl) :
    bL.mem (rcPre (usrS4 RT y tcbBl tcbRl) RT) b = v := by
  refine usr_bufRd hT tcb_bl_al tcb_bl_nodup tcb_rl_lt (fun p hp i hi e => ?_) y hm
  have a := ut_regVal i hi
  have hk := kbv
  have hib := ibv
  have := tcb_bl_page p hp
  omega

/-- **The buffer words of `Msg_3`**: words `5`, `6` and `122`. -/
theorem tcb_w {y : BS} (hT : TcbAddr RT) :
    bL.mem (rcPre (usrS4 RT y tcbBl tcbRl) RT) (bufWA (bwv IPb) 5#u64) = 1001#u64 ∧
    bL.mem (rcPre (usrS4 RT y tcbBl tcbRl) RT) (bufWA (bwv IPb) 6#u64) = 1#u64 ∧
    bL.mem (rcPre (usrS4 RT y tcbBl tcbRl) RT) (bufWA (bwv IPb) 122#u64) = 2#u64 := by
  have e5 : bufWA (bwv IPb) 5#u64 = UW5 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW5]; simp)
  have e6 : bufWA (bwv IPb) 6#u64 = UW6 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW6]; simp)
  have e122 : bufWA (bwv IPb) 122#u64 = UW122 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW122]; simp)
  rw [e5, e6, e122]
  exact ⟨tcb_bufRd hT (by simp [tcbBl]), tcb_bufRd hT (by simp [tcbBl]), tcb_bufRd hT (by simp [tcbBl])⟩

end

end Fl4ProofsA64.P3.Wit
