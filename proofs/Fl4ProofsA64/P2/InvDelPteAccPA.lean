/-
# P2 (line P2-A64I, generation 10): `acc`, the ownership obligations, `move` and `dec_alt` of the Delete PTE-arm path (AArch64)

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvDelPteAccP.lean`, `InvDelPteOblP.lean`,
`InvDelPteMoveP.lean`, `InvDelPteDecP.lean` (invj gen 7). x86_64 states them at `PreP = SlJAt ∧ InvQFP ∧ CvP` and
takes `K.vcpus = ∅` as an argument; here:

* **`PrePA`** `:= InvJA K ∧ InvQFP … ∧ GateEp K ∧ PmVs K ∧ VcKsA K ∧ VcTabA K` (the ruled start fact: the layout facts
  `InvJA`, the PTE arm's plan facts, the epoch data with the reachability convention and [P] `CurUnbound`, the [J]
  VSpace layout `PmVs`, and the [J] VCPU placements `VcKsA` / `VcTabA`, `P2/InvPmUb.lean`); **`InvRSPA` /
  `InvWSPA`**: aligned user words and the tagged `IoRSPV` / `IoWSPA` (`P2/InvDelPtePA.lean`);
* `invSeenR_ofA`, `invPsR_ofA` (the seen words and the invoked slot's cap words are `IoRSR` words), `PrePA.agT`
  (the VSpace layout, the convention and the walk-word agreement `GateAgT`), `ioRSR_inv` (`IoRSR ⊆ InvRSPA`),
  `gwr_sub`;
* **`invBlkPA`** / **`invAccPA`** (`acc`): `length ≥ 2` by `delAccPA` / `delFinR`, `length < 2` by `truncAccR` /
  `truncFinR`, through `inv_acc_genR`;
* `Alt.anti`, **`invRSPA_read_own`** (`ioRSPV_rperm`), **`invWSPA_write_own`** (the declined words by
  `IoPre.ds_notSpecial`), `invWSPA_aligned`;
* **`invBlkGdPA`** / **`invMovePA`** (`move`): the accepted run on the checked store `gd st (InvRSPA s) (PWs …)`
  (`delAcc2XR` at `X := VsX K` / `delFin2R`; the leaf write is a `PW` write, `pte_nondec`), then
  `OwnMap.run_gds_mguard` and `interp_mguard_mono` with **`stepOKV_of_stepOK hK.base`** and `stepOKP_of_stepOKV`;
* **`invDecPA`** (`dec_alt`): `inv_dec_altR` at `Alt.anti`, the `mguard` run lifted the same way.

No statement takes or reads `K.vcpus = ∅` (gen 12, Architect 05:53Z, in place): `PrePA` carries the [J] `VcKsA` /
`VcTabA` and `GateEp` no `K.vcpus = ∅`; `InvRSPA` reads `IoRSPV` (no VCPU word); `acc` by gen 11's `delAccPA` (ex
`delAccPV`) at `GateAgT`, `IoPre.ioWrDN` / `st_nsN` at `nsK_of hK.base`; `read_own` by `ioRSPV_rperm`. Changed
statements (gen 12): `InvRSPA`, `PrePA` (definitions), `ioRSPA_inv` → `ioRSPV_inv`; `vsRdA` removed (`vsRdT`);
`ioRSR_inv` moved here from `P2/InvDelPteLPA.lean` with [J] `hK`.

Hypotheses of the lemmas: [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`, [J] `hbuf` (`InvBufJ8` at the entry), [J]
`hcdt` (`InvCdtJ` at `PrePA`), `hp` (the program premise, from the tree). New module.

(P2-A64X gen 27, Architect 13:04Z) **`PrePA` gains a last conjunct `CdtAt`** (the entry's own CDT links, `InvCdtJ`'s
two clauses at that state), so `hcdt` is a lemma, **`invCdtJ_prePA`**; the lemmas keep their `hcdt` argument (statement
text unchanged). Re-indexed: `VcTabA` is now `hE.2.2.2.2.2.1`.

(P2-A64X gen 28, Architect 13:39Z) **`PrePA` gains a last conjunct `InvBufJ8`** (the entry's own IPC-buffer
placement), so `hbuf` is a lemma, **`invBufJ8_prePA`**; the lemmas keep their `hbuf` argument (statement text
unchanged). Re-indexed: `CdtAt` is now `hE.2.2.2.2.2.2.1`.
-/
import Fl4ProofsA64.P2.InvDelPtePA
import Fl4ProofsA64.P2.InvDelPteAcc2X
import Fl4ProofsA64.P2.InvAccGenR
import Fl4ProofsA64.P2.InvDelPteDecR
import Fl4ProofsA64.P2.InvPmPdw
import Fl4ProofsA64.P2.InvPmMvC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section anti
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`Alt` is antitone in the read set.** -/
theorem Alt.anti {R R' : U64 → Prop} {cls : U64 → U64 → U64} {ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64}
    {User : U64 → Prop} {s s' : S} (h : ∀ x, R' x → R x) (A : Alt st R cls ko User s s') :
    Alt st R' cls ko User s s' where
  cpu := A.cpu
  ksb := A.ksb
  masks := A.masks
  read x hx := A.read x (h x hx)
  clsEq x _ hu hk := (Classical.em (R x)).elim (fun hR => by rw [A.read x hR]) (fun hR => A.clsEq x hR hu hk)

/-- A store guarded to write `W` writes every word of a smaller `W'` as `st`. -/
theorem gwr_sub {R W W' : U64 → Prop} (h : ∀ y, W' y → W y) : GWr (guard st R W) st W' where
  write hy _ _ := guard_write (h _ hy)
  ks_base := rfl
  cur_cpu := rfl
  frame_masks := rfl

end anti

end Fl4ProofsA64.P2.PathObl

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2EV
open Fl4ProofsA64.P2.OwnMap (KLayout own region TcbSlot NullOrFrame fld)

section sets
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The AArch64 PTE-arm path's read set**: aligned user words and the narrowed `IoRSPV` (gen 12: no VCPU word;
gens 10-11: `IoRSPA`). -/
def InvRSPA (K : KLayoutP) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ (x ∈ K.user ∨ IoRSPV st K Locks s x)

variable (st) in
/-- **The AArch64 PTE-arm path's write set**: aligned user words and `IoWSPA`. -/
def InvWSPA (K : KLayoutP) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ (x ∈ K.user ∨ IoWSPA st K Locks s x)

variable (st) in
/-- (P2-A64X gen 27) **CDT link well-formedness at one state** (`InvCdtJ`'s two clauses at `s` alone): a
capability slot's non-zero `PREV` word and non-zero `NEXT` pointer are capability slots. x86_64 reads it off P3's
`SlJAt` at the entry (`invCdtJ_of`); here it is the entry's own fact, from P1's `MdbLk ∧ NullLk` at the start
(`P2/E2EPStartA.lean`, `cdtAt_of_mdb`). -/
def CdtAt (K : KLayout) (s : S) : Prop :=
  ∀ sl, sl ∈ K.slots →
    (L.mem s (core.num.U64.wrapping_add sl layout.cte.PREV) ≠ 0#u64 →
      L.mem s (core.num.U64.wrapping_add sl layout.cte.PREV) ∈ K.slots) ∧
    (∀ nx, obj.Slot.next st sl s = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)

variable (st) in
/-- **The entry states of the AArch64 PTE-arm path** (module docstring; x86_64 `PreP`; gen 12: with the [J] VCPU
placements `VcKsA` / `VcTabA`, `GateEp` without `K.vcpus = ∅`; P2-A64X gen 27: with the entry's CDT links
`CdtAt`, so that `InvCdtJ` at `PrePA` is a lemma, `invCdtJ_prePA`; P2-A64X gen 28: with the entry's IPC-buffer
placement `InvBufJ8`, last, so that the former [J] `hbuf` at `PrePA` is a lemma, `invBufJ8_prePA`). -/
def PrePA (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64)
    (s : S) : Prop :=
  InvJA (L := L) K.toKLayout s ∧ InvQFP st Cs Ω Sg Ac Locks p K.toKLayout m s ∧ GateEp st K s ∧ PmVs st K s ∧
    VcKsA K.toKLayoutV ∧ VcTabA K.toKLayoutV ∧ CdtAt st K.toKLayout s ∧ InvBufJ8 st K.toKLayout s

/-- (P2-A64X gen 27) **`InvCdtJ` at `PrePA`** (the former [J] `hcdt` of `inv_localPathPA`): `PrePA`'s `CdtAt`. -/
theorem invCdtJ_prePA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m) :=
  fun _ sl hE => hE.2.2.2.2.2.2.1 sl

/-- (P2-A64X gen 28) **`InvBufJ8` at `PrePA`** (the former [J] `hbuf` of `DelPremP`): `PrePA`'s last conjunct. -/
theorem invBufJ8_prePA {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s :=
  fun _ hE => hE.2.2.2.2.2.2.2

variable (st) in
/-- (P2-Sync gen 5) **`CdtAt` at the locked slots** (`Lk`): the two clauses of `CdtAt` for the slots the path holds
only. A start can honestly assert it from the replay history (`P2/DelLkA.lean`); `CdtAt` at every slot it cannot,
since another core may be half-way through an edit of its own locked slots. -/
def CdtAtL (K : KLayout) (Lk : U64 → Prop) (s : S) : Prop :=
  ∀ sl, sl ∈ K.slots → Lk sl →
    (L.mem s (core.num.U64.wrapping_add sl layout.cte.PREV) ≠ 0#u64 →
      L.mem s (core.num.U64.wrapping_add sl layout.cte.PREV) ∈ K.slots) ∧
    (∀ nx, obj.Slot.next st sl s = ok nx → nx ≠ 0#u64 → nx ∈ K.slots)

theorem CdtAt.toL {K : KLayout} {Lk : U64 → Prop} {s : S} (h : CdtAt st K s) : CdtAtL st K Lk s :=
  fun sl hsl _ => h sl hsl

variable (st) in
/-- (P2-Sync gen 5) **The PTE-arm entry states with `CdtAt` at the locked slots only** (`PrePA` with its `CdtAt`
conjunct weakened to `CdtAtL` at the path's locks; a parallel record, `PrePA` is unchanged). -/
def PrePAL (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (m : U64 → U64)
    (s : S) : Prop :=
  InvJA (L := L) K.toKLayout s ∧ InvQFP st Cs Ω Sg Ac Locks p K.toKLayout m s ∧ GateEp st K s ∧ PmVs st K s ∧
    VcKsA K.toKLayoutV ∧ VcTabA K.toKLayoutV ∧ CdtAtL st K.toKLayout (Locks s) s ∧ InvBufJ8 st K.toKLayout s

theorem PrePA.toL {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
    {m : U64 → U64} {s : S} (h : PrePA st Cs Ω Sg Ac Locks p K m s) : PrePAL st Cs Ω Sg Ac Locks p K m s :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h
  ⟨a, b, c, d, e, f, g.toL, i⟩

variable {K : KLayoutP} {Locks : S → U64 → Prop} {s : S} {x : U64}

theorem ioRSPV_inv (h : IoRSPV st K Locks s x) : InvRSPA st K Locks s x := ⟨h.1.1.1, Or.inr h⟩

theorem ioWSPA_inv (hU : UserOKP K) (h : IoWSPA st K Locks s x) : InvWSPA st K Locks s x :=
  ⟨ioWSPA_aligned hU h, Or.inr h⟩

end sets

section ent
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64} {s : S}

/-- (P2-Sync gen 5) **`DelEntP` at a `PrePAL` state**: `delEntP_of`'s argument, with `CdtAt` asked at the plan's
target only, which the plan holds (`del_coreP`). -/
theorem delEntP_ofL (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) : DelEntP st K.toKLayout Cs Locks p s := by
  obtain ⟨cp, cr, cg, cgb, dest, fp, rt, asid, va, e, C, hcap, -, htg, hdc, hCc, hcl, hC, hdK, hdO, hLd, hLp,
    hLn, -, hA, he, he0, hle⟩ := del_coreP hE.2.1
  have hd0 : dest ≠ 0#u64 := fun e => hE.1.slots0 (e ▸ hdK)
  obtain ⟨hcP, hcN⟩ := hE.2.2.2.2.2.2.1 dest hdK (hLd hd0)
  exact ⟨cp, cr, cg, cgb, dest, fp, rt, asid, va, e, C, hcap, htg, hdc, ⟨hA, he, he0, hle⟩, hCc, hcl, hC, hdK,
    hdO, hLd hd0, fun hp => ⟨hcP hp, hLp hp⟩, fun nx e hne => ⟨hcN nx e hne, hLn nx e hne⟩⟩

/-- (P2-Sync gen 5: stated at `PrePAL`) The seen words of the PTE arm's plan are `IoRSR` words (`dest`'s four
words, `dest` locked). -/
theorem invSeenR_ofAL (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) :
    ∀ x, SeenW p x → IoRSR st K.toKLayout Locks s x := by
  intro x hx
  obtain ⟨-, -, -, -, dest, -, -, -, -, -, -, -, -, -, -, -, -, -, hdK, -, hLd, -, -, hSn, -⟩ := del_coreP hE.2.1
  obtain ⟨o, ho, rfl⟩ := hSn x hx
  have h32 : o.val < 32 := by
    rcases ho with rfl | rfl | rfl | rfl <;> simp [layout.cte.CAP0, layout.cte.CAP1, layout.cte.PREV, layout.cte.NEXT]
  have h8 : o.val % 8 = 0 := by
    rcases ho with rfl | rfl | rfl | rfl <;> simp [layout.cte.CAP0, layout.cte.CAP1, layout.cte.PREV, layout.cte.NEXT]
  exact hE.2.1.1.1.1.lockSlotR hdK (hLd fun e => hE.1.slots0 (e ▸ hdK)) h32 h8

/-- The seen words of the PTE arm's plan are `IoRSR` words (`invSeenR_ofAL`). -/
theorem invSeenR_ofA (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) :
    ∀ x, SeenW p x → IoRSR st K.toKLayout Locks s x :=
  invSeenR_ofAL hE.toL

/-- (P2-Sync gen 5: stated at `PrePAL`) The invoked slot's two cap words are `IoRSR` words. -/
theorem invPsR_ofAL (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) :
    IoRSR st K.toKLayout Locks s p.slot ∧ IoRSR st K.toKLayout Locks s (core.num.U64.wrapping_add p.slot 8#u64) := by
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcap, hsK, -⟩ := del_coreP hE.2.1
  exact hE.2.1.1.1.1.slotR hsK (Or.inr (cap_not_nof hcap (Or.inl ⟨_, _, _, _, rfl⟩)))

/-- The invoked slot's two cap words are `IoRSR` words (`invPsR_ofAL`). -/
theorem invPsR_ofA (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) :
    IoRSR st K.toKLayout Locks s p.slot ∧ IoRSR st K.toKLayout Locks s (core.num.U64.wrapping_add p.slot 8#u64) :=
  invPsR_ofAL hE.toL

/-- (P2-Sync gen 5: stated at `PrePAL`) The VSpace layout, the convention and the walk-word agreement. -/
theorem PrePAL.agT (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) :
    ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (m1 : U64 → U64), VsLayA st K Pp Tb Lv s ∧ 0#u64 ∉ Tb ∧
      K.ptes = ptesR K m1 ∧ GateAgT st K Pp Tb m1 s := by
  obtain ⟨-, -, hG, ⟨Pp, Tb, Lv, hV, h0T⟩, -, hvt, -⟩ := hE
  obtain ⟨m1, hc, hag⟩ := hG.agT hV hvt
  exact ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩

/-- (gen 12) **The VSpace layout, the convention and the walk-word agreement at a `PrePA` state** (`PmVs`,
`GateEp.agT` at `VcTabA`; no `K.vcpus = ∅`; P2-Sync gen 5: by `PrePAL.agT`). -/
theorem PrePA.agT (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) :
    ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (m1 : U64 → U64), VsLayA st K Pp Tb Lv s ∧ 0#u64 ∉ Tb ∧
      K.ptes = ptesR K m1 ∧ GateAgT st K Pp Tb m1 s :=
  hE.toL.agT

/-- (P2-Sync gen 5: stated at `PrePAL`) Every `IoRSR` word is an `InvRSPA` word. -/
theorem ioRSR_invL (hK : RegionOKP K) (hE : PrePAL st Cs Ω Sg Ac Locks p K μ s) {x : U64}
    (h : IoRSR st K.toKLayout Locks s x) : InvRSPA st K Locks s x :=
  ioRSPV_inv (ioRSR_PV hE.2.2.1.2.choose_spec.1 hK.base hE.2.2.2.2.1 h)

/-- (gen 10 `ioRSR_inv`, moved here and given [J] `hK` in gen 12) **Every `IoRSR` word is an `InvRSPA` word** at a
`PrePA` state (`ioRSR_PV`: the convention, the rule-7 layout, `VcKsA`; P2-Sync gen 5: by `ioRSR_invL`). -/
theorem ioRSR_inv (hK : RegionOKP K) (hE : PrePA st Cs Ω Sg Ac Locks p K μ s) {x : U64}
    (h : IoRSR st K.toKLayout Locks s x) : InvRSPA st K Locks s x :=
  ioRSR_invL hK hE.toL h

end ent

/-! ## `acc` -/

section blk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (P2-A64I gen 10) **Both arms of the PTE-arm decode block on `guard st (InvRSPA s) (InvWSPA s)`**, `FinOK` over
`IoRSR s` (module docstring; P2-Sync gen 5: at `PrePAL`). Hypothesis: [J] `hbuf`. -/
theorem invBlkPAL {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    {s : S} (hE : PrePAL st Cs Ω Sg Ac Locks p K m s) (hbuf : InvBufJ8 st K.toKLayout s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) ar s2 a1
        info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s))
        (IoRSR st K.toKLayout Locks s) (InvWSPA st K Locks s) ar s z.1 z.2.1 := by
  have hq := hE.2.1
  have hG := hE.2.2.1
  have PE := hq.1.1.1
  obtain ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩ := hE.agT
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, hsK, -⟩ := del_coreP hq
  rw [(hq.1.2.2.1 (L.curW s) info (cur_thread_ok s) emi).1] at hy ⊢
  have hW : IoWr st (InvWSPA st K Locks s) K.heap.scBits s :=
    (PE.ioWrDN (nsK_of hK.base) hG.ub).mono (fun _ h => ioWSPA_inv hU h)
  have hRR : ∀ b, IoRSR st K.toKLayout Locks s b → InvRSPA st K Locks s b := fun _ h => ioRSR_invL hK hE h
  have hsw : InvWSPA st K Locks s (stA (L.curW s)) :=
    ioWSPA_inv hU (Or.inl ⟨(PE.stw (Locks := Locks)).2, PE.st_nsN (K := K.toKLayoutV) (nsK_of hK.base) hG.ub⟩)
  by_cases hlen : length < 2#u64
  · obtain ⟨hdec, hrep⟩ := truncAccR (R := InvRSPA st K Locks s)
      (gS := guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) hA PE hRR (fun _ h => ⟨h.1, Or.inl h.2⟩) hW
      (fun _ h => ⟨h.1, Or.inl h.2⟩) hcs hsK hbuf C hcap hlen hy
    refine ⟨hdec, fun z hz' => ⟨hrep z hz', ?_⟩⟩
    haveI : GRd (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) st (IoRSR st K.toKLayout Locks s) :=
      grd_sub hRR
    exact truncFinR (gS := guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) hA PE hW (SWr.of_W hsw) hcs hsK
      hbuf C hcap hlen hy hz'
  · have E := delEntP_ofL hE
    obtain ⟨hdec, hrep⟩ := haveI : (GRd (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) st
        (IoRSPV st K Locks s)) := grd_sub (fun _ h => ioRSPV_inv h)
      haveI : (GWr (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) st (IoWSPA st K Locks s)) :=
        gwr_sub (fun _ h => ioWSPA_inv hU h)
      delAccPA (gS := guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) hA hV h0T hag hc hE.2.2.2.2.1
        hE.2.2.2.2.2.1 hG.ub hK hU PE E hsK hlen C hcap hy
    refine ⟨hdec, fun z hz' => ⟨hrep z hz', ?_⟩⟩
    haveI : GRd (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) st (IoRSR st K.toKLayout Locks s) :=
      grd_sub hRR
    exact delFinR (gS := guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) hA PE hW hsw E hsK hlen
      (fun _ _ _ asid va _ _ _ => ⟨spe_ne0T hV hag h0T asid va, vsRdT hV hag hc asid va⟩)
      (fun _ _ _ he => leafVsWT hV hag he) C hcap hy hz'

/-- (P2-A64I gen 10) **Both arms of the PTE-arm decode block on `guard st (InvRSPA s) (InvWSPA s)`**, `FinOK` over
`IoRSR s` (module docstring). Hypotheses: [J] `hbuf`, [J] `hcdt`. -/
theorem invBlkPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    {s : S} (hE : PrePA st Cs Ω Sg Ac Locks p K m s) (hbuf : InvBufJ8 st K.toKLayout s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) ar s2 a1
        info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s))
        (IoRSR st K.toKLayout Locks s) (InvWSPA st K Locks s) ar s z.1 z.2.1 :=
  invBlkPAL hA hK hU hE.toL hbuf emi C hcap y hy

/-- (P2-A64I gen 10) **`acc` of the AArch64 PTE-arm path**: an accepted run on `guard st (InvRSPA s) (InvWSPA s)`
ends as the real one. Hypotheses: [J] `hK`, [J] `hU` (P2-Sync gen 5: at `PrePAL`). -/
theorem invAccPAL {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    {s s' : S} {a a' : A} (hE : PrePAL st Cs Ω Sg Ac Locks p K m s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) ar s a number p =
      ok (true, s', a') := by
  have PE := hE.2.1.1.1.1
  haveI : GRd (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) st (IoRSR st K.toKLayout Locks s) :=
    grd_sub (fun _ h => ioRSR_invL hK hE h)
  exact inv_acc_genR (W := InvWSPA st K Locks s) hA PE
    ((PE.ioWrDN (nsK_of hK.base) hE.2.2.1.ub).mono (fun _ h => ioWSPA_inv hU h))
    (invSeenR_ofAL hE) (invPsR_ofAL hE)
    (fun info nx s1 s2 a1 buf length cap emi hc' _ hk y hy =>
      invBlkPAL hA hK hU hE hE.2.2.2.2.2.2.2 emi hc' hk y hy) h

/-- (P2-A64I gen 10) **`acc` of the AArch64 PTE-arm path**: an accepted run on `guard st (InvRSPA s) (InvWSPA s)`
ends as the real one. Hypotheses: [J] `hK`, [J] `hU`, [J] `hcdt`, [J] `hbuf`. -/
theorem invAccPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hK : RegionOKP K) (hU : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s)
    {s s' : S} {a a' : A} (hE : PrePA st Cs Ω Sg Ac Locks p K m s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (guard st (InvRSPA st K Locks s) (InvWSPA st K Locks s)) ar s a number p =
      ok (true, s', a') :=
  invAccPAL hA hK hU hE.toL h

end blk

/-! ## The ownership obligations -/

section obl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}

/-- (P2-Sync gen 5: at `PrePAL`) **`read_own` of the AArch64 PTE-arm path** (`ioRSPV_rperm`: the unbound caller from `PrePA`; no `K.vcpus = ∅`). -/
theorem invRSPA_read_ownL :
    ∀ s x, PrePAL st Cs Ω Sg Ac Locks p K m s → InvRSPA st K Locks s x → ¬ x ∈ K.user →
      PathObl.RPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun _ _ hE hr hu => ioRSPV_rperm hE.2.2.1.ub (hr.2.resolve_left hu)

/-- (P2-Sync gen 5: at `PrePAL`) **`write_own` of the AArch64 PTE-arm path** (the declined words: `IoPre.ds_notSpecial`, no VCPU assumption). -/
theorem invWSPA_write_ownL (hK : RegionOKP K) :
    ∀ s x, PrePAL st Cs Ω Sg Ac Locks p K m s → (InvWSPA st K Locks s x ∨ IoDS (st := st) s x) → ¬ x ∈ K.user →
      PathObl.WPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) x := by
  intro s x hE hx hu
  rcases hx with hx | hx
  · exact ioWSPA_wperm hK (hx.2.resolve_left hu)
  · have PE := hE.2.1.1.1.1
    refine wpermP_of_V hK (OwnMapV.wpermV_of_own (PE.ds_notSpecial hK.base hE.2.2.1.ub hx) ?_)
    rcases hx with rfl | rfl | rfl
    · exact (PE.reg (Locks := Locks) (by simp [layout.reg.FAULT_IP])).2.2
    · exact (PE.nd (Locks := Locks) _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2.2
    · exact (PE.nd (Locks := Locks) _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2.2

/-- (P2-Sync gen 5: at `PrePAL`) **`aligned` of the AArch64 PTE-arm path.** -/
theorem invWSPA_alignedL :
    ∀ s x, PrePAL st Cs Ω Sg Ac Locks p K m s → (InvWSPA st K Locks s x ∨ IoDS (st := st) s x) → Aligned x :=
  fun s _ hE hx => hx.elim (fun h => h.1) (fun h => (IoDS.safe hE.2.1.1.1.1 h).1)

/-- **`read_own` of the AArch64 PTE-arm path** (`ioRSPV_rperm`: the unbound caller from `PrePA`; no `K.vcpus = ∅`). -/
theorem invRSPA_read_own :
    ∀ s x, PrePA st Cs Ω Sg Ac Locks p K m s → InvRSPA st K Locks s x → ¬ x ∈ K.user →
      PathObl.RPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun s x hE => invRSPA_read_ownL s x hE.toL

/-- **`write_own` of the AArch64 PTE-arm path** (the declined words: `IoPre.ds_notSpecial`, no VCPU assumption). -/
theorem invWSPA_write_own (hK : RegionOKP K) :
    ∀ s x, PrePA st Cs Ω Sg Ac Locks p K m s → (InvWSPA st K Locks s x ∨ IoDS (st := st) s x) → ¬ x ∈ K.user →
      PathObl.WPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun s x hE => invWSPA_write_ownL hK s x hE.toL

/-- **`aligned` of the AArch64 PTE-arm path.** -/
theorem invWSPA_aligned :
    ∀ s x, PrePA st Cs Ω Sg Ac Locks p K m s → (InvWSPA st K Locks s x ∨ IoDS (st := st) s x) → Aligned x :=
  fun s x hE => invWSPA_alignedL s x hE.toL

end obl

/-! ## `move` -/

section mv
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (P2-A64I gen 10) **Both arms of the PTE-arm decode block on the checked store `gd st (InvRSPA s) (PWs …)`**
(module docstring; P2-Sync gen 5: at `PrePAL`). Hypothesis: [J] `hbuf`. -/
theorem invBlkGdPAL {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) (hUP : UserOKP K)
    {s : S} (hE : PrePAL st Cs Ω Sg Ac Locks p K m s) (hbuf : InvBufJ8 st K.toKLayout s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s)
        (L.mem s))) ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        (IoRSR st K.toKLayout Locks s) (WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        ar s z.1 z.2.1 := by
  have hJ := hE.1
  have hq := hE.2.1
  have PE := hq.1.1.1
  have hK := hJ.regionOK
  have hU := hJ.userOK
  obtain ⟨Pp, Tb, Lv, m1, hV, h0T, hc, hag⟩ := hE.agT
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, hsK, -⟩ := del_coreP hq
  rw [(hq.1.2.2.1 (L.curW s) info (cur_thread_ok s) emi).1] at hy ⊢
  have hW := mvWrS PE hK hJ.ioLayA (c := L.cpu s) (lk := Locks s) (m := L.mem s)
  have hS0 : OwnMap.Safe0 (L.cpu s) (Locks s) (L.mem s) (L.curW s) := by
    refine ⟨?_, fun hq => absurd hq ?_⟩
    · rw [← OwnMap.affA_fld]; exact PE.curAff
    · rw [← OwnMap.stA_fld]; exact nq_run PE.run
  have hst : ∀ v, v = sched.TS_RESTART ∨ v = sched.TS_RUNNING →
      SWr (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (L.curW s) v :=
    fun v hv _ => OwnMap.gds_write_state (PE.hT _ PE.cT) hS0 (fun hq => absurd hq (nq_run hv))
  have hRR : ∀ b, IoRSR st K.toKLayout Locks s b → InvRSPA st K Locks s b := fun _ h => ioRSR_invL hKP hE h
  by_cases hlen : length < 2#u64
  · have hWu : ∀ b, UserW K.toKLayout b →
        WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)) b :=
      fun b hb _ _ => Or.inl (Or.inl ⟨hb.1, fun hd => (OwnMap.decW_ok hU hd).2 hb.2⟩)
    obtain ⟨hdec, hrep⟩ := truncAccR (R := InvRSPA st K Locks s)
      (gS := gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) hA PE
      hRR (fun _ h => ⟨h.1, Or.inl h.2⟩) hW hWu hcs hsK hbuf C hcap hlen hy
    refine ⟨hdec, fun z hz' => ⟨hrep z hz', ?_⟩⟩
    haveI : GRd (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (IoRSR st K.toKLayout Locks s) := gdr_sub hRR
    exact truncFinR hA PE hW (hst _ (Or.inr rfl)) hcs hsK hbuf C hcap hlen hy hz'
  · have E := delEntP_ofL hE
    have hwS : ∀ q o, q ∈ K.slots → Locks s q → o.val < 32 → o.val % 8 = 0 → 8 ≤ o.val →
        (16 ≤ o.val ∨ (¬ TcbSlot K.toKLayout q ∧ NullOrFrame (L.mem s q))) →
        WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)) (core.num.U64.wrapping_add q o) := by
      intro q o hq _ ho h8 h8' _
      have qf := PE.lay.slotf q hq
      have hv := Fl4ProofsA64.P1.slot_word_val qf ho
      have hr := PE.lay.slotw q hq _ (slot_inW qf ho)
      have hne : core.num.U64.wrapping_add q o ≠ q := fun e => by
        have := congrArg UScalar.val e; rw [hv] at this; omega
      have hal : Aligned (core.num.U64.wrapping_add q o) := by
        have := PE.lay.slot8 q hq; unfold Aligned; rw [hv]; omega
      exact fun _ _ => Or.inl (Or.inl ⟨hal, OwnMap.nondec_slotw hK hr hne⟩)
    have hw0 : ∀ q, q ∈ K.slots → Locks s q → ¬ TcbSlot K.toKLayout q → NullOrFrame (L.mem s q) →
        ∀ x, (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))).write
          x q 0#u64 = st.write x q 0#u64 :=
      fun q hq hl hT hn _ => OwnMap.gds_write_cap0 hq hT hl hn OwnMap.nof_zero
    -- gen 12: the walk read set off the leaves and the VCPUs' words (`X := VsX K`, `vsJXV`; gen 10: `K.ptes`)
    obtain ⟨hdec, hrep⟩ := delAcc2XR (X := VsX K) (R := InvRSPA st K Locks s)
      (gS := gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
      hA PE hW hwS hw0 hst E hsK hlen (vsJXV hV hag hc h0T hE.2.2.2.2.2.1.atW)
      (fun b h => h.elim (fun hb => ⟨(hUP.kern b hb).1, hKP.none b hb, (hUP.kern b hb).2⟩) And.left) hRR
      (fun b hv hn => ioRSPV_inv ⟨⟨VsW.ioRS hv, fun h => absurd (Or.inl h) hn, noGuestO_none hv.2.1⟩,
        fun _ hvc => hn (Or.inr ⟨hv, hvc⟩)⟩)
      (fun _ _ e he hl => ioRSPV_inv ⟨⟨VsW.ioRS (leafVsWT hV hag he), fun _ => hl,
        noGuestO_none (leafVsWT hV hag he).2.1⟩, fun hn => absurd (by rw [hc]; exact ptesR_of_speT hV hag he) hn⟩)
      (fun _ _ _ he => leafVsWT hV hag he)
      (fun _ _ e he _ _ _ => by
        have hp : e ∈ K.ptes := by rw [hc]; exact ptesR_of_speT hV hag he
        exact Or.inl (Or.inl ⟨(hUP.kern e hp).1, pte_nondec hKP hp⟩)) C hcap hy
    refine ⟨hdec, fun z hz' => ⟨hrep z hz', ?_⟩⟩
    haveI : GRd (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (IoRSR st K.toKLayout Locks s) := gdr_sub hRR
    exact delFin2R hA PE hW (hst _ (Or.inr rfl)) E hsK hlen
      (fun _ _ _ asid va _ _ _ => ⟨spe_ne0T hV hag h0T asid va, vsRdT hV hag hc asid va⟩)
      (fun _ _ _ he => leafVsWT hV hag he) C hcap hy hz'

/-- (P2-A64I gen 10) **Both arms of the PTE-arm decode block on the checked store `gd st (InvRSPA s) (PWs …)`**
(module docstring). Hypotheses: [J] `hbuf`, [J] `hcdt`. -/
theorem invBlkGdPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) (hUP : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    {s : S} (hE : PrePA st Cs Ω Sg Ac Locks p K m s) (hbuf : InvBufJ8 st K.toKLayout s)
    {a : A} {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64}
    {cap : capability.Cap} (emi : msg.msg_info st s (L.curW s) = ok info)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap) (y : (core.result.Result Unit error.Exc) × S × A)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y) :
    syscall.decode_invocation (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s)
        (L.mem s))) ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      invRep (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
      z.2.2 = core.result.Result.Ok () ∧
      FinOK (L := L) (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        (IoRSR st K.toKLayout Locks s) (WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
        ar s z.1 z.2.1 :=
  invBlkGdPAL hA hKP hUP hE.toL hbuf emi C hcap y hy

/-- (P2-A64I gen 10) **`move` of accepted AArch64 PTE-arm runs** (module docstring): no VCPU assumption — the
`mguard` run for `own` lifts by `stepOKV_of_stepOK hK.base` and `stepOKP_of_stepOKV`. Hypotheses: [J] `hKP`,
[J] `hUP`, `hp` (the program premise); P2-Sync gen 5: at any `P` inside `PrePAL`. -/
theorem invMovePAG {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) (hUP : UserOKP K)
    {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) {q : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st P (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) q)
    {s s' : S} {a a' : A} (hE0 : P s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (mguard st (fun x y => PathObl.StepOK (ownP K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a number p =
      ok (true, s', a') := by
  have hE := hP s hE0
  have hq := hE.2.1
  have PE := hq.1.1.1
  have hK := hE.1.regionOK
  have hg : syscall.handle_invocation_local
      (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) ar s a number p =
      ok (true, s', a') :=
    haveI : GRd (gd st (InvRSPA st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (IoRSR st K.toKLayout Locks s) := gdr_sub (fun _ h => ioRSR_invL hKP hE h)
    inv_acc_genR hA PE (mvWrS PE hK hE.1.ioLayA) (invSeenR_ofAL hE) (invPsR_ofAL hE)
      (fun info nx s1 s2 a1 buf length cap emi hc' _ hk y hy =>
        invBlkGdPAL hA hKP hUP hE hE.2.2.2.2.2.2.2 emi hc' hk y hy) h
  rw [inv_hp hp (Narrow.gd _ _ _) (AltOf.pre hE0) a] at hg
  rw [inv_hp hp (Narrow.mguard _ _) (AltOf.pre hE0) a]
  exact interp_mguard_mono (fun x y hs => stepOKP_of_stepOKV (stepOKV_of_stepOK hKP.base hs)) q s a _
    (OwnMap.run_gds_mguard hK hE.1.userOK hq.1.1.2 q hg)

/-- (P2-A64I gen 10) **`move` of accepted AArch64 PTE-arm runs** (module docstring): no VCPU assumption — the
`mguard` run for `own` lifts by `stepOKV_of_stepOK hK.base` and `stepOKP_of_stepOKV`. Hypotheses: [J] `hKP`,
[J] `hUP`, [J] `hcdt`, [J] `hbuf`, `hp` (the program premise). -/
theorem invMovePA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) (hUP : UserOKP K)
    (hcdt : InvCdtJ st K.toKLayout (PrePA st Cs Ω Sg Ac Locks p K m))
    (hbuf : ∀ s, PrePA st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) {q : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st (PrePA st Cs Ω Sg Ac Locks p K m) (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) q)
    {s s' : S} {a a' : A} (hE : PrePA st Cs Ω Sg Ac Locks p K m s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    syscall.handle_invocation_local (mguard st (fun x y => PathObl.StepOK (ownP K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a number p =
      ok (true, s', a') :=
  invMovePAG hA hKP hUP (fun _ h => h.toL) hp hE h

end mv

/-! ## `dec_alt` -/

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (P2-A64I gen 10) **`dec_alt` of the AArch64 PTE-arm path** (module docstring): no VCPU assumption; P2-Sync gen 5: at any `P` inside `PrePAL`. -/
theorem invDecPAG {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) {P : S → Prop} (hP : ∀ s, P s → PrePAL st Cs Ω Sg Ac Locks p K m s) {q : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st P (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) q)
    {s s' : S} {a : A} {r r' : Bool × S × A} (hE0 : P s)
    (h : syscall.handle_invocation_local st ar s a number p = ok r) (hr : r.1 ≠ true)
    (Al : Alt st (InvRSPA st K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) s s')
    (h' : syscall.handle_invocation_local st ar s' a number p = ok r') :
    r'.1 ≠ true ∧
      syscall.handle_invocation_local (guard st (fun _ => True) (IoDS (st := st) s)) ar s' a number p = ok r' ∧
      syscall.handle_invocation_local (mguard st (fun x y => PathObl.StepOK (ownP K) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a number p =
        ok r' := by
  have hE := hP s hE0
  obtain ⟨h1, h2, h3⟩ := inv_dec_altR hA hE.1.regionOK hE.1.ioLayA hE.2.1.1.1.1 (invSeenR_ofAL hE) h hr
    (Al.anti (fun x hx => ioRSR_invL hKP hE hx)) h'
  refine ⟨h1, h2, ?_⟩
  rw [inv_hp hp (Narrow.mguard _ _) ⟨s, hE0, Al⟩ a] at h3 ⊢
  exact interp_mguard_mono (fun x y hs => stepOKP_of_stepOKV (stepOKV_of_stepOK hKP.base hs)) q s' a _ h3

/-- (P2-A64I gen 10) **`dec_alt` of the AArch64 PTE-arm path** (module docstring): no VCPU assumption. -/
theorem invDecPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Cs Ω Sg Ac : Set U64}
    {Locks : S → U64 → Prop} {number : I64} {p : localinv.Plan} {K : KLayoutP} {m : U64 → U64}
    (hKP : RegionOKP K) {q : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st (PrePA st Cs Ω Sg Ac Locks p K m) (InvRSPA st K Locks) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user)) q)
    {s s' : S} {a : A} {r r' : Bool × S × A} (hE : PrePA st Cs Ω Sg Ac Locks p K m s)
    (h : syscall.handle_invocation_local st ar s a number p = ok r) (hr : r.1 ≠ true)
    (Al : Alt st (InvRSPA st K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) s s')
    (h' : syscall.handle_invocation_local st ar s' a number p = ok r') :
    r'.1 ≠ true ∧
      syscall.handle_invocation_local (guard st (fun _ => True) (IoDS (st := st) s)) ar s' a number p = ok r' ∧
      syscall.handle_invocation_local (mguard st (fun x y => PathObl.StepOK (ownP K) (OwnMap.cls K.toKLayout)
        (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a number p =
        ok r' :=
  invDecPAG hA hKP (fun _ h => h.toL) hp hE h hr Al h'

end dec

end Fl4ProofsA64.P2.E2EP
