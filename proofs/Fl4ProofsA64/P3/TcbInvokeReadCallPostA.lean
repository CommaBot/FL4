/-
P3 (AArch64): the concrete ReadRegisters Call reply (lookup, zero badge, payload,
message tag) refines the abstract `replyFromKernel` over the selected source
registers. [J] The caller is a live, related TCB distinct from the source, its
receive buffer is covered by the message relation (`BufCover`, `BufNativeA`) and
its physical user frames (`hu`). The caller's thread-state update is separate.
-/
import Fl4ProofsA64.P3.TcbInvokeReadReplyA
import Fl4ProofsA64.P3.TcbInvokeReadPostA
import Fl4ProofsA64.P3.EpFaultXferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}

/-- The words a ReadRegisters count `n ≤ 36` delivers have length `n`. -/
private theorem readWordsLengthA (regs : Register → Word) (n : Nat) (hN : n ≤ 36) :
    (((frameRegisters ++ gpRegisters).take n).map regs).length = n := by
  simp only [List.length_map, List.length_take, List.length_append,
    show frameRegisters.length = 17 from rfl, show gpRegisters.length = 19 from rfl]
  omega

private theorem countBvA {count : U64} {k : Nat} (h : count.val = k) (hk : k < 2 ^ 64) :
    count.bv = natToLen k := by
  apply BitVec.eq_of_toNat_eq
  unfold natToLen
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact h

theorem tcbReadRegisters_callReplyKA {X : Type} {Q : X → Prop} (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {th : TypedHeapA} (s : S) (σ : State Unit)
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hC : BufCover st T Bf s σ) (hNative : BufNativeA T (L.mem s))
    {src caller n : U64} (hs : src ∈ T) (hc : caller ∈ T) (hne : src ≠ caller)
    (htc : th caller = some .tcb) {xs xc : Tcb}
    (hks : σ.kheap (specPtr src) = some (.tcb xs)) (hkc : σ.kheap (specPtr caller) = some (.tcb xc))
    (hu : ∀ rp, ipcBufOfA true xc = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hN : n.val ≤ 36) (K : S → Result X)
    (hK : ∀ s', (∃ σ',
      replyFromKernel (specPtr caller)
        (0, ((frameRegisters ++ gpRegisters).take n.val).map xs.tcbArch.tcbContext.userRegs) σ =
          ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ∧
      (∃ xc', σ'.kheap (specPtr caller) = some (.tcb xc') ∧ xc' = { xc with tcbArch := xc'.tcbArch }) ∧
      (∀ p, p ≠ specPtr caller → σ'.kheap p = σ.kheap p)) → K s' ⦃ Q ⦄) :
    (do
      let buf ← msg.lookup_ipc_buffer st s true caller
      let sBadge ← obj.Tcb.set_reg st caller s layout.reg.BADGE 0#u64
      let (sGp, count) ← tcbReadRegisters_dataProgramA (st := st) sBadge src caller n buf
      let tag ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 count
      let sTag ← msg.set_msg_info st sGp caller tag
      K sTag) ⦃ Q ⦄ := by
  have hu' : ∀ rp, ipcBufOfA true xc = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k)
        (Notif.updK σ (specPtr caller) (.tcb (Notif.setReg xc badge_register 0))) :=
    fun rp h k hk => inUserFrame_updK hkc (fun _ h => by cases h) _ (hu rp h k hk)
  have hOther : specPtr caller ≠ specPtr src := fun h => hne (specPtr_inj h).symm
  have hksB : (Notif.updK σ (specPtr caller) (.tcb (Notif.setReg xc badge_register 0))).kheap
      (specPtr src) = some (.tcb xs) := by
    rw [Notif.updK_kheap, Function.update_of_ne (Ne.symm hOther)]
    exact hks
  have hxB : ∃ a, Notif.setReg xc badge_register 0 = { xc with tcbArch := a } := ⟨_, rfl⟩
  refine WP.spec_bind (lookup_buf_full s σ hSt htc hc hkc hC hNative true) ?_
  rintro w ⟨hw0, hwB⟩
  refine WP.spec_bind (tcbReadRegisters_badgePostA O P hc hkc hE hS) ?_
  rintro sB ⟨hsB, hBadge, hkB, hEB, hSB, hWB⟩
  obtain ⟨aB, hxBdef⟩ := hxB
  generalize hσB : Notif.updK σ (specPtr caller) (.tcb (Notif.setReg xc badge_register 0)) = σB at *
  generalize Notif.setReg xc badge_register 0 = xB at *
  have hOthers : ∀ p, p ≠ specPtr caller → σB.kheap p = σ.kheap p := by
    intro p hp
    rw [← hσB, Notif.updK_kheap, Function.update_of_ne hp]
  have hRegs : ∀ r, (L.mem sB (Endp.regA src (regIdxA r))).bv = xs.tcbArch.tcbContext.userRegs r :=
    fun r => (hEB.at_tcb hs hksB).regs r
  rcases buf_caseA hw0 hwB with ⟨hnone, rfl⟩ | ⟨bp, hbp, hsome, rfl, hbp0⟩
  · -- no receive buffer: the message is truncated to the four inline registers
    have hM := (msgLaw_nobuf O.to0 P hEB hSB hc hkB).withW P hc (Or.inl rfl)
    refine WP.spec_bind (tcbReadRegisters_dataA P hs hc hne hM hRegs hN) ?_
    rintro ⟨sGp, count⟩ ⟨hCount, hI, hWI⟩
    have hCount' : count.val = min n.val 4 := by simpa using hCount
    set ms := ((frameRegisters ++ gpRegisters).take n.val).map xs.tcbArch.tcbContext.userRegs with hms
    have hlen : ms.length = n.val := readWordsLengthA _ _ hN
    have hcountBv : count.bv = natToLen (min 4 ms.length) := by
      rw [hlen, Nat.min_comm]
      exact countBvA hCount' (by omega)
    refine tcbReadRegisters_tagPostKA O P hc
      (mrStateNA_kheap σB (specPtr caller) xB ms) hI.1 hI.2.1 count (by omega) K ?_
    rintro sT ⟨σT, hTag, hET, hST, hWT, ⟨xT, hkT, hxT⟩, hOth⟩
    refine hK sT ⟨σT, ?_, hET, hST, (hWB.trans1 hWI).trans1 hWT, ⟨xT, hkT, ?_⟩, fun p hp => ?_⟩
    · refine tcbReadRegisters_replySpecA (σBadge := σB)
        (σData := mrStateNA σB (specPtr caller) xB ms) (buf := none) (len := natToLen (min 4 ms.length)) ?_ hBadge ?_ ?_
      · rw [lookupIpcBuffer_eqA hkc true, hnone]
      · exact setMrs_eqNA hkB ms
      · rw [hcountBv] at hTag
        exact hTag
    · exact hxT.trans (by rw [hxBdef]; rfl)
    · rw [hOth p hp]
      unfold mrStateNA
      rw [Notif.updK_kheap, Function.update_of_ne hp, hOthers p hp]
  · -- a tracked receive buffer
    have hM := (msgLaw_buf O.to0 P hEB hSB hc hkB hbp hbp0).withW P hc (Or.inr ⟨bp, hbp, rfl⟩)
    refine WP.spec_bind (tcbReadRegisters_dataA P hs hc hne hM hRegs hN) ?_
    rintro ⟨sGp, count⟩ ⟨hCount, hI, hWI⟩
    have hCount' : count.val = n.val := by simpa [hbp0] using hCount
    set ms := ((frameRegisters ++ gpRegisters).take n.val).map xs.tcbArch.tcbContext.userRegs with hms
    have hlen : ms.length = n.val := readWordsLengthA _ _ hN
    have hcountBv : count.bv = natToLen (min ms.length msgMaxLength) := by
      rw [hlen, Nat.min_eq_left (show n.val ≤ msgMaxLength by unfold msgMaxLength; omega)]
      exact countBvA hCount' (by omega)
    have hal : ∀ q ∈ mrPairs ms, (bufAddr bp.2 q.1).toNat % 8 = 0 ∧
        inUserFrame (bufAddr bp.2 q.1) σB := by
      intro q hq
      have := (List.of_mem_zip hq).1
      simp [List.mem_range'] at this
      exact ⟨bufAddr_align (hEB.buf bp hbp 0#u64 (by decide)).2 _ (by omega),
        hu' bp.2 hsome _ (by omega)⟩
    refine tcbReadRegisters_tagPostKA O P hc
      (mrState_kheap σB (specPtr caller) xB bp.2 ms) hI.1 hI.2.1 count (by omega) K ?_
    rintro sT ⟨σT, hTag, hET, hST, hWT, ⟨xT, hkT, hxT⟩, hOth⟩
    refine hK sT ⟨σT, ?_, hET, hST, (hWB.trans1 hWI).trans1 hWT, ⟨xT, hkT, ?_⟩, fun p hp => ?_⟩
    · refine tcbReadRegisters_replySpecA (σBadge := σB)
        (σData := mrState σB (specPtr caller) xB bp.2 ms) (buf := some bp.2) (len := natToLen (min ms.length msgMaxLength)) ?_ hBadge ?_ ?_
      · rw [lookupIpcBuffer_eqA hkc true, hsome]
      · exact setMrs_eq hkB bp.2 ms hal
      · rw [hcountBv] at hTag
        exact hTag
    · exact hxT.trans (by rw [hxBdef]; rfl)
    · rw [hOth p hp]
      show (Notif.updK σB (specPtr caller) _).kheap p = _
      rw [Notif.updK_kheap, Function.update_of_ne hp, hOthers p hp]


end
end Fl4ProofsA64.P3
