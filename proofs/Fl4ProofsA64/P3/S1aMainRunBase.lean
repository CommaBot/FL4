import Fl4ProofsA64.P3.S1aMainPin
import Fl4ProofsA64.P3.S1aRunUser2
import Fl4ProofsA64.P3.S1aRunMsg

/-!
P3 (aarch64, W36 slot 2): **generic seam lemmas of the four-entry main-line run** (steps 4 to 7).

* **`usr_pin`**: pinned words not written by the user step (nor the prefix's `FAULT_IP`) are still pinned at the entry state `rcPre (usrS4 …)`.
* **`usr_bufGet`**: the cptr word `i` of the IPC buffer that the user step wrote reads back through `msg.buf_get`.
* **`sysPlace_noOS`**: a step whose write set misses every `OS` slot keeps `SysPlace`.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

theorem usr_pin {c : U64} (hT : TcbAddr c) {bl rl ws : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1)
    (hr : ∀ p ∈ rl, p.1.val < 37) {y : BS} (h : Pin bst y ws) (aws : ∀ p ∈ ws, Aligned p.1)
    (hd : ∀ p ∈ ws, ¬ UsrAW bl rl c p.1) : Pin bst (rcPre (usrS4 c y bl rl) c) ws :=
  h.keepW aws (usr_writes hT hal hr y) hd

theorem buf_get_eq {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (buf i : U64) :
    msg.buf_get st s buf i = ok (L.mem s (wa buf (core.num.U64.wrapping_mul i 8#u64))) := by
  unfold msg.buf_get
  simp only [lift, bind_ok, L.read_eq]

theorem usr_bufGet {c : U64} (hT : TcbAddr c) {bl rl : List (U64 × U64)} (hal : ∀ p ∈ bl, Aligned p.1)
    (hnd : (bl.map Prod.fst).Nodup) (hr : ∀ p ∈ rl, p.1.val < 37) (hreg : ∀ p ∈ bl, ∀ i : U64, i.val < 37 → (Endp.regA c i).val ≠ p.1.val)
    (y : BS) {buf i v : U64} (hm : (wa buf (core.num.U64.wrapping_mul i 8#u64), v) ∈ bl) :
    msg.buf_get bst (rcPre (usrS4 c y bl rl) c) buf i = ok v := by
  rw [buf_get_eq]
  exact congrArg ok (usr_bufRd hT hal hnd hr hreg y hm)

theorem sysPlace_noOS {S : Type} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64}
    {x y : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (P : SysPlace st H Cs H.frame H.replies H.ntfns OS x extra slot)
    {W : U64 → Prop} (w : WritesIn st x y W) (hW : ∀ b, W b → ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32)) :
    SysPlace st H Cs H.frame H.replies H.ntfns OS y extra slot :=
  SysPlace.keepO P (OSKeep.ofApart P.os w (fun b hb z hz => hW b hb z hz)) w.1

end Fl4ProofsA64.P3
