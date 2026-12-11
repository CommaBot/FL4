import Fl4ProofsA64.P3.S1aMainExit11

/-! P3 (aarch64, W37): **entry 11 keeps every word of an `OS` slot** (`main11_keep_os`), and so the source Untyped's facts of step 9 hold at the exit of entry 11
(`main_run_11_slot53`). Premises: the posts of entries 10 and 11. -/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P3.Endp

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA)

local notation "wa" => core.num.U64.wrapping_add
local notation "EP" => (bwv (UTb + 8192))
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

variable {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {g : S1aG BS} {y5 y9 y10 z11 : BS}
  {m0 m1 m2 m3 : U64}

theorem main11_keep_os (P10 : MainRun10Post r mt sl uw Re bits a Pp g (mainP10 sl y5) EP y9 y10)
    (P11 : MainRun11Post r mt sl uw Re bits a Pp g (mainP10 sl y5) EP 4#u64 m0 m1 m2 m3 4#u64 4#u64 y10 z11)
    (hEp : g.H EP = some .ep) {z : U64} (hz : z ∈ g.OS) {b : U64} (al : Aligned b) (l : z.val ≤ b.val) (u : b.val < z.val + 32) :
    bL.mem z11 b = bL.mem y10 b := by
  have m := P10.2.2.2.2.2
  obtain ⟨Qy, Ry, qy, -⟩ := P10.2.2.2.2.1
  have htIn : TT ∈ g.H.tcbs := m.run.inT
  have hta : TcbAddr TT := m.run.taddr
  have hrIn : RT ∈ g.H.tcbs := m.rIn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, wz⟩ := P11
  have hrl := rl11_lt 4#u64 m0 m1 m2 m3
  have wx := usr_writes (c := TT) hta (bl := []) (rl := rl11 4#u64 m0 m1 m2 m3) (by simp) hrl y10
  have wz : WritesIn bst (rcPre (usrS4 TT y10 [] (rl11 4#u64 m0 m1 m2 m3)) TT) z11
    (SendStepW (rcPre (usrS4 TT y10 [] (rl11 4#u64 m0 m1 m2 m3)) TT) EP RT TT) := wz
  generalize rcPre (usrS4 TT y10 [] (rl11 4#u64 m0 m1 m2 m3)) TT = x at wx wz
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := P10.2.1
  have hok := D.ch.del.heap
  have hsp := D.ch.col.«case».slot
  refine (wz.mem_eq al (fun hs => ?_)).trans (wx.mem_eq al ?_)
  · exact sendStep_os hok hsp D.ch.hks D.ch.sys.ly.ksw wx.1 (by rw [wx.2.1, m.cpu0]; simp) hrIn (qy.tcbs _ hrIn) htIn hta
      m.ep hEp b hs z hz ⟨l, u⟩
  · have f : ∀ i : U64, i.val < 37 → b ≠ Endp.regA TT i := fun i hi e => by
      obtain ⟨K, h1, h2, ek⟩ := regA_K hta hi
      exact os_apart_tcbw hok hsp htIn hta (by omega) h2 z hz (by rw [← ek, ← e]; exact ⟨l, u⟩)
    rintro (⟨q, hq, -⟩ | ⟨q, hq, e⟩ | e)
    · exact List.not_mem_nil hq
    · exact f _ (hrl q hq) e
    · exact f _ (by simp [layout.reg.FAULT_IP]) e

/-- **The source Untyped at the exit of entry 11** (`hOS`: from `main_run_11_exit`'s heap shape; `hEp`: from `MainRun9Post`). -/
theorem main_run_11_slot53 (P10 : MainRun10Post r mt sl uw Re bits a Pp g (mainP10 sl y5) EP y9 y10)
    (P11 : MainRun11Post r mt sl uw Re bits a Pp g (mainP10 sl y5) EP 4#u64 m0 m1 m2 m3 4#u64 4#u64 y10 z11)
    (hEp : g.H EP = some .ep) (hOS : ∀ x ∈ w1OS KB IB 1, x ∈ g.OS) :
    capA bst z11 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8208#u64 false ∧
      nxA bst z11 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1002#u64 := by
  have m := P10.2.2.2.2.2
  have v : (mainSlot (bwv RRb) 53#u64).val = RRb + 32 * 53 := by
    rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR] <;> simp
  have e : mainSlot (bwv RRb) 53#u64 = bwv (RRb + 32 * 53) :=
    UScalar.eq_of_val_eq (v.trans (bwv_val (by omega)).symm)
  have mem : mainSlot (bwv RRb) 53#u64 ∈ g.OS := e ▸ hOS _ (Or.inr ⟨53, by norm_num, bwv_val (by norm_num)⟩)
  have k : ∀ K : U64, ∀ n : Nat, K.val = n → n % 8 = 0 → n < 32 →
      bL.mem z11 (wa (mainSlot (bwv RRb) 53#u64) K) = bL.mem y10 (wa (mainSlot (bwv RRb) 53#u64) K) := fun K n eK h8 h => by
    have w : (wa (mainSlot (bwv RRb) 53#u64) K).val = RRb + 32 * 53 + n := by
      rw [waL _ _ n eK (by rw [v]; omega), v]
    exact main11_keep_os P10 P11 hEp mem (by unfold Aligned; rw [w]; omega) (by rw [w, v]; omega) (by rw [w, v]; omega)
  have k0 : bL.mem z11 (mainSlot (bwv RRb) 53#u64) = bL.mem y10 (mainSlot (bwv RRb) 53#u64) :=
    main11_keep_os P10 P11 hEp mem (by unfold Aligned; rw [v]) (le_refl _) (by omega)
  constructor
  · have h : capA bst y10 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8208#u64 false := m.slSrc
    unfold capA at h ⊢
    rw [k0, k 8#u64 8 (by simp) (by omega) (by omega)]; exact h
  · have h : nxA bst y10 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1002#u64 := m.nxSrc
    unfold nxA at h ⊢
    rw [k 24#u64 24 (by simp) (by omega) (by omega)]; exact h

end

end Fl4ProofsA64.P3.Wit
