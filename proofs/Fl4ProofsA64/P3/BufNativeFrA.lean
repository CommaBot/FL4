/-
P3 (AArch64): the IPC-buffer slot's native-frame invariant at boot and across notification and MCS writes.
Endpoint writes use `BufNativeA.ewA` in `EpSendRecvA`. IPC scheduler calls use the MCS write frame. The
slot-2 writers themselves are handled by the stage-3 joint invariant.

No named premises.
-/
import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.ScFrameA
import Fl4ProofsA64.P3.JBootW1A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Notif Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {s s' : S}

/-- The two cap words of the IPC-buffer slot lie outside the write footprint. -/
theorem BufNativeA.writesIn {T : Set U64} {W : U64 → Prop} (hNative : BufNativeA T (L.mem s))
    (hT : TcbPlaced T) (hw : WritesIn st s s' W)
    (ho : ∀ t ∈ T, ∀ K : U64, (K = 64#u64 ∨ K = 72#u64) → ¬ W (wa t K)) :
    BufNativeA T (L.mem s') := by
  apply hNative.frame
  intro t ht
  rw [sbWordA8_eq, sbWordA_eq]
  exact ⟨hw.2.2 _ (field_aligned (hT t ht) (by simp) (by simp)) (ho t ht _ (Or.inl rfl)),
    hw.2.2 _ (field_aligned (hT t ht) (by simp) (by simp)) (ho t ht _ (Or.inr rfl))⟩

/-- The cap words are below the registers and scheduler fields of any TCB. -/
theorem bufSlot_offset_neA {t u K : U64} (ht : TcbAddr t) (hu : TcbAddr u)
    (hK : K.val ≤ 72) (J : U64) (hlo : 256 ≤ J.val) (hhi : J.val < 4096) : wa t K ≠ wa u J := by
  intro h
  have he := congrArg UScalar.val ((tt_eq_iff ht hu (by omega) hhi).1 h).2
  omega

/-- Notification object and TCB field writes leave the IPC-buffer cap alone. -/
theorem BufNativeA.nwA {N T : Set U64} (hNative : BufNativeA T (L.mem s)) (P : NPlaced T N)
    (hw : WritesIn st s s' (NWrite N T)) : BufNativeA T (L.mem s') := by
  apply hNative.writesIn P.tcb hw
  intro t ht K hK
  have hKval : K.val ≤ 72 := by rcases hK with rfl | rfl <;> simp
  have hsmall : K.val < 4096 := by omega
  rintro (⟨n, hn, hlo, hhi⟩ | ⟨u, hu, h⟩)
  · have hp := P.disj n hn t ht
    rw [tw_val (P.tcb t ht) hsmall] at hlo hhi
    omega
  · have off := bufSlot_offset_neA (P.tcb t ht) (P.tcb u hu) (K := K) hKval
    rcases h with h | h | h | h | h | h
    · exact off 3328#u64 (by simp) (by simp) (h.trans (stA_eq u))
    · exact off 3336#u64 (by simp) (by simp) (h.trans (tBlockA_eq u))
    · exact off 256#u64 (by simp) (by simp) (h.trans (badgeRegA_eq u))
    · exact off 3496#u64 (by simp) (by simp) (h.trans (nextEp_eq u))
    · exact off 3504#u64 (by simp) (by simp) (h.trans (prevEp_eq u))
    · exact off 3376#u64 (by simp) (by simp) h

/-- The MCS footprint consists of the SCs, node words and scheduler fields outside the IPC-buffer cap. -/
theorem BufNativeA.mwrA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hNative : BufNativeA Z.T (L.mem s)) (H : SchedSRN st Z m κ s σ)
    (hw : WritesIn st s s' (MWrA (st := st) Z m σ s)) : BufNativeA Z.T (L.mem s') := by
  apply hNative.writesIn H.core.tcbs hw
  intro t ht K hK
  have hta := H.core.tcbs t ht
  have hth := (H.thT t).2 ht
  have hKval : K.val ≤ 72 := by rcases hK with rfl | rfl <;> simp
  have hsmall : K.val < 4096 := by omega
  have hv := tw_val hta hsmall
  apply not_mwrA (b := wa t K)
  · rintro ⟨c, hc, x, n, hx, hb⟩
    have ho := (H.scp.out c hc x n hx _ hb).1 t .tcb hth
    change (wa t K).val < t.val ∨ t.val + 4096 ≤ (wa t K).val at ho
    omega
  · intro u hu
    have off := bufSlot_offset_neA hta (H.core.tcbs u hu) (K := K) hKval
    exact ⟨off 3464#u64 (by simp) (by simp), off 3480#u64 (by simp) (by simp),
      off 3488#u64 (by simp) (by simp), off 3592#u64 (by simp) (by simp)⟩
  · have hi : ¬ IrqNodeA (L.ksb s) t := by
      rintro ⟨i, hi, rfl⟩
      rw [H.place.irq i hi] at hth
      cases hth
    have ho := H.place.ks t .tcb hth hi
    change t.val + 4096 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ t.val at ho
    omega

end Frame

section Boot
open Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- Every idle TCB's buffer cap is null at `w0`. -/
theorem w0_bufNativeA (P : BootLay kb ib nc) :
    BufNativeA (bootH kb ib nc).tcbs (bL.mem (bootS kb ib nc r now mt)) := by
  intro t ht
  have hc : capAtA (bL.mem (bootS kb ib nc r now mt)) (sbWordA t) = .Null :=
    BootWit.boot_null P _ (boot_sbW t ht)
  rw [bufSlot_eqA, hc]
  trivial

/-- The root TCB's buffer cap is a native frame and the idle TCBs' caps remain null at `w1`. -/
theorem w1_bufNativeA (P : BootLay1 kb ib nc) :
    BufNativeA (w1H kb ib nc).tcbs (w1S kb ib nc r now mt sl uw).m := by
  intro t ht
  rcases w1T P ht with hi | rfl
  · have hc : capAtA (w1S kb ib nc r now mt sl uw).m (sbWordA t) = .Null :=
      cap_idle P (boot_sbW t hi)
    rw [bufSlot_eqA, hc]
    trivial
  · rw [rt_capA P (i := 2) (by decide)]
    show false = false
    rfl

end Boot

end
end Fl4ProofsA64.P3.Endp
