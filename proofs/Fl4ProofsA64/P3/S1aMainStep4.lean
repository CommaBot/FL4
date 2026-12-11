import Fl4ProofsA64.P3.S1aMainStep5
import Fl4ProofsA64.P3.S1aMainWit
import Fl4ProofsA64.P1.S1aCTcbRpA

/-!
P3 (aarch64, W36 slot 2): **the disjointness, message-word and MCP premises of `syscall.syscall.setSchedParams.entryV`** (mainline step 4).

**`sspDisj`**: `hOut hRS hNS hCT hCR hCS hfoot haT haC haP hscb` from two instances of `MainDisj` (the root SC `rsc` and the new SC `sc` in the SC position) and `sc`/`rsc` disjoint.
**`msg_info_ssp`**: `hmi` from `X1 = 33154` (label 8, three extra caps, length 2). **`syscall_arg_ssp`**: `ha0`, `ha1` from `X2 = mcp`, `X3 = 255`.
**`mainDisj_sc_w1`**: the new SC's instance on the boot witness (any SC address above `UTb`). **`snMcp_of`**: `SnMcp` from a list holding every TCB and the MCP words of its members.

Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem sspDisj {x : S} {r t rsc sc cn : U64} (M : MainDisj st x r t rsc cn) (N : MainDisj st x r t sc cn)
    (d : sc.val + 128 ≤ rsc.val ∨ rsc.val + 128 ≤ sc.val) (a : sc.val % 8 = 0) :
    (∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc) ∧
    (∀ K : U64, K.val < 4096 → wa r K ≠ scTcbA sc ∧ wa r K ≠ scCoreA sc ∧ wa r K ≠ sporA sc) ∧
    (∀ o : U64, o.val < 4288 → L.nodeAt x (L.cpu x) o ≠ scTcbA sc) ∧
    (∀ K : U64, K.val < 4096 → wa t K ≠ wa rsc layout.sc.REFILL_MAX) ∧
    (∀ K : U64, K.val < 4096 → wa r K ≠ wa rsc layout.sc.REFILL_MAX) ∧
    scTcbA sc ≠ wa rsc layout.sc.REFILL_MAX ∧
    (∀ b, RcFoot st r x b → b ≠ wa t 3440#u64 ∧ b ≠ prioA t ∧ b ≠ scA t ∧ b ≠ scTcbA sc) ∧
    Aligned (scTcbA sc) ∧ Aligned (scCoreA sc) ∧ Aligned (sporA sc) ∧ sc.val + 128 ≤ 2 ^ 64 := by
  have f := N.scFit
  have g := M.scFit
  have ft := M.tt.fits
  have fr := M.tr.fits
  have eT : (scTcbA sc).val = sc.val + 24 := waL _ _ 24 (by simp [layout.sc.TCB]) (by omega)
  have eC : (scCoreA sc).val = sc.val + 16 := waL _ _ 16 (by simp [layout.sc.CORE]) (by omega)
  have eP : (sporA sc).val = sc.val + 64 := waL _ _ 64 (by simp [layout.sc.SPORADIC]) (by omega)
  have eR : (wa rsc layout.sc.REFILL_MAX).val = rsc.val + 72 := waL _ _ 72 (by simp [layout.sc.REFILL_MAX]) (by omega)
  have wt : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => waV (by omega)
  have wr : ∀ K : U64, K.val < 4096 → (wa r K).val = r.val + K.val := fun K hK => waV (by omega)
  have ne : ∀ p q : U64, p.val ≠ q.val → p ≠ q := fun p q h e => h (congrArg UScalar.val e)
  have scT := N.scT
  have scR := N.scR
  have rT := M.scT
  have rR := M.scR
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun o ho => ?_, fun K hK => ?_, fun K hK => ?_, ?_, fun b hb => ?_,
    ?_, ?_, ?_, f⟩
  · have := wt K hK; exact ⟨ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega)⟩
  · have := wr K hK; exact ⟨ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega)⟩
  · have := N.nSc o ho; exact ne _ _ (by omega)
  · have := wt K hK; exact ne _ _ (by omega)
  · have := wr K hK; exact ne _ _ (by omega)
  · exact ne _ _ (by omega)
  · have e1 : (wa t 3440#u64).val = t.val + 3440 := waL _ _ 3440 (by simp) (by omega)
    have e2 : (prioA t).val = t.val + 3448 := prioA_val M.tt
    have e3 : (scA t).val = t.val + 3464 := vScA M.tt
    have at_ := M.tt.align
    have ar := M.tr.align
    have tr := M.trne
    rcases RcFoot.val M.tr hb with ⟨K, hK, hKs⟩ | ⟨o, ho, rfl⟩
    · exact ⟨ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega)⟩
    · have n1 := M.nT o ho
      have n2 := N.nSc o ho
      exact ⟨ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega), ne _ _ (by omega)⟩
  all_goals (show _ % 8 = 0; omega)

theorem msg_info_ssp (s : S) (r : U64) (h : L.mem s (regWA r layout.reg.X1) = 33154#u64) :
    msg.msg_info st s r = ok { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 } := by
  have e : obj.Tcb.reg st r s layout.reg.MSG_INFO = ok 33154#u64 := by
    rw [← h]; unfold obj.Tcb.reg regWA layout.reg.MSG_INFO
    simp only [lift, bind_ok, L.read_eq]
  have h1 : (33154#u64 >>> 12#i32 : Result U64) = ok 8#u64 := rfl
  have h2 : (33154#u64 >>> 9#i32 : Result U64) = ok 64#u64 := rfl
  have h3 : lift (64#u64 &&& 7#u64) = ok 0#u64 := rfl
  have h4 : (33154#u64 >>> 7#i32 : Result U64) = ok 259#u64 := rfl
  have h5 : lift (259#u64 &&& 3#u64) = ok 3#u64 := rfl
  have h6 : lift (33154#u64 &&& 127#u64) = ok 2#u64 := rfl
  unfold msg.msg_info
  rw [e, bind_ok]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  simp only [h1, h2, h3, h4, h5, h6, bind_ok]
  rw [if_neg (by simp)]

theorem syscall_arg_ssp (s : S) (r buf mcp : U64) (h2 : L.mem s (regWA r layout.reg.X2) = mcp)
    (h3 : L.mem s (regWA r layout.reg.X3) = 255#u64) :
    msg.syscall_arg st s r buf 0#u64 = ok mcp ∧ msg.syscall_arg st s r buf 1#u64 = ok 255#u64 := by
  have g : ∀ i k v : U64, i < msg.N_MSG_REGISTERS → msg.msg_register i = ok k → L.mem s (regWA r k) = v →
      msg.syscall_arg st s r buf i = ok v := fun i k v hi hk h => by
    unfold msg.syscall_arg
    rw [if_pos hi, hk, bind_ok, ← h]
    unfold obj.Tcb.reg regWA
    simp only [lift, bind_ok, L.read_eq]
  exact ⟨g 0#u64 layout.reg.X2 mcp (by simp [msg.N_MSG_REGISTERS]) (by simp [msg.msg_register]) h2,
    g 1#u64 layout.reg.X3 255#u64 (by simp [msg.N_MSG_REGISTERS]) (by simp [msg.msg_register]) h3⟩

theorem snMcp_of {H : Heap} {s : S} (ys : List U64) (hT : ∀ y ∈ H.tcbs, y ∈ ys)
    (h : ∀ y ∈ ys, (L.mem s (wa y 3440#u64)).val < 256) : SnMcp st H s := fun y hy => h y (hT y hy)

end

section w
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem mainDisj_sc_w1 {t sc : U64} (ht : TcbAddr t) (hlo : UTb ≤ t.val) (slo : UTb ≤ sc.val)
    (sf : sc.val + 128 ≤ 2 ^ 64) (d : sc.val + 128 ≤ t.val ∨ t.val + 4096 ≤ sc.val) :
    MainDisj bst S1 (bwv RTb) t sc (bwv RRb) := by
  have M := mainDisj_w1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ht hlo
  have vr : (bwv RTb).val = RTb := vRT
  have vc : (bwv RRb).val = RRb := vRR
  have hn : ∀ o : U64, o.val < 4288 → (bL.nodeAt S1 (bL.cpu S1) o).val < RRb := fun o ho => by
    have e : (bL.nodeAt S1 (bL.cpu S1) o).val = kb.val + 223488 + (0#u64 : U64).val * 4288 + o.val :=
      nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (by simp) ho
    have := P.kbR
    simp at e; omega
  exact { M with
    scT := d
    scR := Or.inr (by rw [vr]; omega)
    cnSc := Or.inl (by rw [vc]; omega)
    scFit := sf
    nSc := fun o ho => Or.inl (by have := hn o ho; omega) }

end w

end Fl4ProofsA64.P3
