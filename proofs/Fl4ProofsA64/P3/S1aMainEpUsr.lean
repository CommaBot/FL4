import Fl4ProofsA64.P3.S1aMainTcbUsr
import Fl4ProofsA64.P3.S1aActUtPreDecTcb

/-!
P3 (aarch64, W36, c3, step 9): **the user step before the Endpoint retype** (`epBl`, `epRl`, `ep_regs`, `ep_w`).

The root thread writes the Retype message (`X2 = 2`, slot `1002`) into its registers and IPC buffer. The written addresses are those of the TCB step (`tcbBl`, `tcbRl`), so the side conditions follow from the `tcb_*` lemmas through the equal key lists.
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "RT" => (bwv RTb)
local notation "UW5" => (bwv (IPb + 40))
local notation "UW6" => (bwv (IPb + 48))
local notation "UW122" => (bwv (IPb + 976))

def epBl : List (U64 × U64) := [(UW5, 1002#u64), (UW6, 1#u64), (UW122, 2#u64)]

def epRl : List (U64 × U64) :=
  [(layout.reg.CAP, 53#u64), (layout.reg.MSG_INFO, 4230#u64), (layout.reg.X2, 2#u64), (layout.reg.X3, 0#u64),
    (layout.reg.X4, 0#u64), (layout.reg.X5, 0#u64)]

theorem epBl_keys : epBl.map Prod.fst = tcbBl.map Prod.fst := rfl
theorem epRl_keys : epRl.map Prod.fst = tcbRl.map Prod.fst := rfl

/-- A property of the written addresses passes between lists with the same keys. -/
theorem of_keys {l l' : List (U64 × U64)} (h : l.map Prod.fst = l'.map Prod.fst) {Q : U64 → Prop}
    (H : ∀ p ∈ l', Q p.1) : ∀ p ∈ l, Q p.1 := fun p hp => by
  have : p.1 ∈ l'.map Prod.fst := h ▸ List.mem_map_of_mem hp
  obtain ⟨p', hp', e⟩ := List.mem_map.1 this
  exact e ▸ H p' hp'

theorem ep_bl_al : ∀ p ∈ epBl, Aligned p.1 := of_keys epBl_keys tcb_bl_al
theorem ep_bl_page : ∀ p ∈ epBl, IPb ≤ p.1.val ∧ p.1.val < IPb + 4096 :=
  of_keys (Q := fun x => IPb ≤ x.val ∧ x.val < IPb + 4096) epBl_keys tcb_bl_page
theorem ep_rl_lt : ∀ p ∈ epRl, p.1.val < 37 := of_keys (Q := fun x => x.val < 37) epRl_keys tcb_rl_lt
theorem ep_rl_ne : ∀ p ∈ epRl, p.1.val ≠ 34 := of_keys (Q := fun x => x.val ≠ 34) epRl_keys tcb_rl_ne

/-- **The six registers read their values** after the user step and the `FAULT_IP` write. -/
theorem ep_regs {y : BS} (hT : TcbAddr RT) {r v : U64} (hm : (r, v) ∈ epRl) :
    bL.mem (rcPre (usrS4 RT y epBl epRl) RT) (regWA RT r) = v :=
  usr_regRd hT ep_rl_lt (epRl_keys ▸ tcb_rl_nodup) ep_rl_ne y hm

theorem ep_bufRd {y : BS} (hT : TcbAddr RT) {b v : U64} (hm : (b, v) ∈ epBl) :
    bL.mem (rcPre (usrS4 RT y epBl epRl) RT) b = v := by
  refine usr_bufRd hT ep_bl_al (epBl_keys ▸ tcb_bl_nodup) ep_rl_lt (fun p hp i hi e => ?_) y hm
  have a := ut_regVal i hi
  have hk := kbv
  have hib := ibv
  have := ep_bl_page p hp
  omega

/-- **The buffer words `5`, `6`, `122` of the message.** -/
theorem ep_w {y : BS} (hT : TcbAddr RT) :
    bL.mem (rcPre (usrS4 RT y epBl epRl) RT) (bufWA (bwv IPb) 5#u64) = 1002#u64 ∧
    bL.mem (rcPre (usrS4 RT y epBl epRl) RT) (bufWA (bwv IPb) 6#u64) = 1#u64 ∧
    bL.mem (rcPre (usrS4 RT y epBl epRl) RT) (bufWA (bwv IPb) 122#u64) = 2#u64 := by
  have e5 : bufWA (bwv IPb) 5#u64 = UW5 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW5]; simp)
  have e6 : bufWA (bwv IPb) 6#u64 = UW6 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW6]; simp)
  have e122 : bufWA (bwv IPb) 122#u64 = UW122 := UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vTW122]; simp)
  rw [e5, e6, e122]
  exact ⟨ep_bufRd hT (by simp [epBl]), ep_bufRd hT (by simp [epBl]), ep_bufRd hT (by simp [epBl])⟩

end

end Fl4ProofsA64.P3.Wit
