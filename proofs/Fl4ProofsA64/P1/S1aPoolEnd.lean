/-
P1 (aarch64, A64-S1A gen 13): **the S1a column at MakePool's end** (Architect ruling for gen 13, item 2; a64 gen
148's MdbPoolA `ArmQIEnd` / `syscall.decode_invocation.makePoolLIEAt`).

MakePool's success exit ends at the pool heap `H' = PoolH (H.drop (RegionD H p (p + 2^12))) p 12` and the slot set
`OS' = OffR p (p + 2^12) OS` (a64's `ArmQIEnd` at that explicit pair, with MdbPoolN's `PoolPost`).

* **`S1aArmCol.poolEnd`**: the column `S1aArmCol st H' Cs OS' Vc Ub s'` from the decode-state column, field by field:
  * `SlotPlaced` by S1aKeep's `SlotPlaced.poolH` (`RegionIn`; `p` itself not left in the dropped heap, since every
    object at `p` meets the region);
  * `TcbSlotsOS` over `H'.tcbs` and `OffR`: a kept TCB does not meet the region, and its seven slots lie inside its
    4 KiB (as S1aTcbN's `UtEnd.tcbSlotsN`);
  * `PoolOff` from `ArmQIEnd`'s clause; `PoolObj` by S1aKeep's `PoolObj.poolH`;
  * `KsBridge` by S1aKsBr's `KsBridge.of`: S1aKeep's `HeapKsOff.poolH` (the region off the block, SysL's `stz`),
    `SlotKs.mono` (`OffR ⊆ OS`), `KsU` (kept: base kept), `TabOm` by MdbPoolT's `AsW.poolH` (from the decode's
    `VrOK`);
  * `NtOffU` by S1aKeep's `NtOffU.poolH`; `UbPoolT` by S1aUbRt's `PoolPost.ubPool` with S1aUbW's `SysL.offNoCh`
    (the childless source);
  * `VcH` at the same `Vc`: a VCPU `other 12` object meeting the 4 KiB region lies inside it, so it is `p`, where the
    new object is `other 12`; any other VCPU is kept by the drop.
* **`syscall.decode_invocation.makePool_s1aEnd`**: over `makePoolLIEAt`, the error exits keep the state; the success
  exit gives `ArmQIEnd` and the column at the pool end `(H', OS')`.

Named premises: none. Case facts: none new (the decode-state column with `S1aCapCol` and aligned `Ub`, as S1aStep).
-/
import Fl4ProofsA64.P1.S1aArmCol
import Fl4ProofsA64.P1.S1aUbRt
import Fl4ProofsA64.P1.MdbPoolA
import Fl4ProofsA64.P1.MdbEptS
import Fl4ProofsA64.P1.S1aArmTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **The S1a column at MakePool's end** (module docstring). -/
theorem S1aArmCol.poolEnd {Rp Nt Vq Uq Pt : Set U64} {s s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi i base : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vq Uq (L.ksb s) Pt)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (hx : x ∈ OS) (hcx : capA st s x = .Untyped p sb fi false) (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()))
    (Pp : PoolPost st H OS s s' x v p sb i base)
    (E : ArmQIEnd st H Cs OS Vq ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
      (OffR p.val (p.val + 2 ^ sb.val) OS) s') :
    S1aArmCol st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
      (OffR p.val (p.val + 2 ^ sb.val) OS) Vc Ub s' := by
  have h12 : sb.val = 12 := by rw [hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  have e4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have hRin := B.sys.ur.rin hx hcx
  have hks := (B.sys.stz.2.2 x hx p sb fi hcx).2
  have hk : L.ksb s' = L.ksb s := Pp.ksb
  have hfr : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p = none := by
    cases e : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p with
    | none => rfl
    | some k =>
      obtain ⟨hD, hHp⟩ := Heap.drop_eq_some.1 e
      exfalso
      apply hD
      have := @Nat.one_le_two_pow k.bits
      have := @Nat.one_le_two_pow sb.val
      simp only [RegionD, hHp, Option.elim, MeetsR]
      omega
  refine ⟨⟨SlotPlaced.poolH C.case.slot hRin hfr, ?_, E.2.2.2.2.1 C.case.po, PoolObj.poolH P.heap h12 Pp C.case.pobj⟩,
    ?_, NtOffU.poolH C.nt, Pp.ubPool h12 (SysL.offNoCh B P.os Kc.uf hal hx hcx he) C.pool, ?_⟩
  · intro t ht j hj
    obtain ⟨h0, hD⟩ := Heap.mem_tcbs_drop.1 (poolH_tcbs ht)
    have h0' : H t = some .tcb := h0
    have hf := P.heap.fits _ _ h0'
    have hv := slotIdx_valm t j hj
    simp only [HKind.bits, e4] at hf
    have hD' : ¬ MeetsR p.val (p.val + 2 ^ sb.val) t.val (t.val + 2 ^ HKind.bits .tcb) := by
      simpa only [RegionD, h0', Option.elim] using hD
    simp only [MeetsR, HKind.bits, h12, e4, not_not] at hD'
    refine ⟨C.case.ts t h0 j hj, ?_⟩
    show _ ∨ _
    simp only [h12, e4]
    rw [hv, Nat.mod_eq_of_lt (by omega)]
    omega
  · refine KsBridge.of (by rw [hk]; exact HeapKsOff.poolH ⟨C.kb.ks, C.kb.ksIn⟩ hks)
      (by rw [hk]; exact SlotKs.mono (OS := OS) C.kb.slotKs fun y hy => hy.1) (by rw [hk]; exact C.kb.ksU) ?_
    rw [hk]
    exact fun b hb => (AsW.poolH hRin hks B.ly.ksw hfr (fun b hb =>
      ⟨hvr.om b (Or.inr hb), hvr.sg b (Or.inr hb), hvr.os b (Or.inr hb)⟩) b hb).1
  · intro w hw
    have hw0 := C.vh w hw
    by_cases hwp : w = p
    · rw [hwp]
      exact (Heap.add_of_mem (N := (· = p)) (kd := .other sb.val) rfl).trans (by rw [h12])
    · have hD : ¬ RegionD H p.val (p.val + 2 ^ sb.val) w := fun hD => by
        obtain ⟨i1, i2⟩ := RegionD.inside hRin hw0 hD
        simp only [HKind.bits, h12, e4] at i2
        exact hwp (UScalar.eq_of_val_eq (by omega))
      exact (Heap.add_of_not (N := (· = p)) (kd := .other sb.val) hwp).trans ((Heap.drop_of_not hD).trans hw0)

/-- **The MakePool arm to the S1a column at its end** (module docstring; a64's `makePoolLIEAt`). -/
theorem syscall.decode_invocation.makePool_s1aEnd {Vq Uq Pt : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vq Uq (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      s' = s ∨ ∃ (H' : Heap) (OS' : Set U64), ArmQIEnd st H Cs OS Vq ia ie s H' OS' s' ∧
        S1aArmCol st H' Cs OS' Vc Ub s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.makePoolLIEAt D P B Y hvr hSC a hl len blk call don fp buf)
    fun r h => by
      obtain ⟨_, s', _⟩ := r
      rcases h with ⟨e, -⟩ | ⟨x, hx, -, p, sb, fi, hcx, hsb, he, v, i, base, Pp, E, -⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, _, E, S1aArmCol.poolEnd P B hvr C Kc hal hx hcx hsb he Pp E⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
