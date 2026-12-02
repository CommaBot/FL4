/-
P1 (aarch64, gen 130): **the ASIDControl MakePool arm of `decode_invocation`** (gen-130 ruling item 5;
crates/fl4-core/src/arch/aarch64/vspace.rs 1194–1228, `vspace.decode`'s `AsidControl` arm, Funs.lean 24531–24600).

MakePool from the decode's state `s0`: the label, `extra[0]` (the untyped `x`), `extra[1]` (the root), the two
arguments, the two cap reads, the free table entry `i` (`decode_loop0`, reads only), the untyped's checks (RAM, 12
bits), `ensure_no_children x`, the target slot `v` (`lookup_target_slot`, MdbIrqC's `lookup_tgt_irq` from the root
held by the `OS` slot `extra[1]`), `ensure_empty_slot v`; then `s1 = restart`, `s2 = set_cap x (Untyped p 12 4096
false)`, `s3 = clear_free s2 p 4096`, `s4 = cdt.insert (AsidPool p base) x v`, `s5 = set_asid_table i p`.

* `poolH_tcbs`, **`cdt.insert.ksbP`** (the insert keeps the state block's base: MdbStepF's `insert_with_cap.lrF`).
* **`vspace.makePool.fin`** (the tail from the restart on): MdbPoolM's `sched.set_thread_state.poolDrop` (`PoolDrop`
  at `s1`), `obj.Slot.set_cap.poolDropR` (`SysL ∧ SymL ∧ BlkOK` at `s3` over `H.drop R` / `OffR`); MdbPoolG's
  `DropF.slotCov` (the target off the region), `InU.pool` / `TreeA.noDescN` (childlessness at `s3`; `x`'s `NEXT` kept:
  the drop writes miss `x + 24`), `SysL.growO` (the pool object, `PoolH`); MdbPoolI's `PoolIns` and
  `cdt.insert.sysLP`; MdbPoolT's `AsW.poolH` (the table words over `PoolH` from the decode's `VrOK`) and
  `vspace.set_asid_table.sysL`. Result over `PoolH (H.drop R) p 12` and `OffR`.
* Arm **`vspace.decode.makePoolL`**, `syscall.decode_invocation.makePoolL`; top **`DecArmLD10`** (`DecArmLD9` ∨
  ASIDControl MakePool) / **`syscall.decode_invocation.armLD10`** (MdbSendE's `armLD9` on the `DecArmLD9` arms,
  byte-identical; MakePool by `makePoolL` with `DelIn.del.vr` and the ruled `hSC` at `extra[0]`; the root in
  `extra[1]` needs only its `OS` slot). (gen 151) `DecArmLD10` / `armLD10` moved to MdbSendE (downstream of
  MdbSendQ, whose `…G` bodies the `SysL`-only send tops now project); statements unchanged.

* (gen 132, ruling item 1) **`ArmQ`** (`SysL ∧ SymL ∧ BlkOK` over some heap / slots / active SCs carrying the
  decode state's `VcCap`, `PoolOff`, `PoolNamed`; `ArmQ.mk` to `MkPoolQ`, `ArmQ.sysL`), **`vspace.makePool.finWE`**
  (`finW`'s body, plus `BlkOK` after the table write by QueueSlots7's `blk_capw_wr` and `VcCap` by MdbPoolN's
  `cdt.insert.osKU`), **`finE`**, **`vspace.decode.makePoolLE`**, **`syscall.decode_invocation.makePoolLE`**;
  `finW` / `makePoolLP` are now projections (statements byte-identical).
* (gen 140, Architect ruling of 05:38Z) **`vspace.decode.makePoolLIE`** / **`syscall.decode_invocation.makePoolLIE`**:
  `ArmQI` and, unless the state is unchanged (the error leaves), the source `Untyped` slot of the pool's size that
  passed `ensure_no_children` (for A64-S1A's `UbA.pool`); `makePoolLI` its projection, statement unchanged.
  (gen 141, Architect 06:13Z) Both also expose `∃ v i base, PoolPost st H OS s s' x v p sb i base` in the second
  disjunct (`vspace.makePool.finEIP`: `finEI`'s body, moved, posting `finWI`'s `PoolPost`; `finEI` its projection,
  statement unchanged).

(A64-S1A gen 41) Stronger siblings for R2: **`vspace.makePool.finWIX`** / **`finEIPAtX`** /
**`vspace.decode.makePoolLIEAtX`** / **`syscall.decode_invocation.makePoolLIEAtX`** expose `i < 128`,
`base = i * 512`, that every `OffR` slot but source and target keeps its cap, and that the source holds
`Untyped p sb 4096`; the old theorems are their projections (statements byte-identical).

(gen 147, ruling (a)) **`ArmQIAt`** (`ArmQI`'s body at the decode's own `(H, OS)`) and **`ArmQIAt.toQI`**.
(gen 160, Architect 15:34Z, item 1, in place) `ArmQIAt` gains the last clause `∀ Pt, PtCap st Pt OS s0 → PtCap st Pt
OS s` (MdbPtCapA's `PtCap`; stated for every `Pt`, so no new binder: S1A instantiates the `Pt` it passes `DelIn`; last,
so the existing projections of the other clauses are unchanged). `ArmQI` / `ArmQIEnd` are unchanged (a type-11
retype, MdbRtArm's `ArmQIV.armQI`, makes new page-table caps); hence `ArmQIAt.toQI` drops the clause and
`ArmQIAt.iff_end`'s statement carries it beside `ArmQIEnd` (the one forced statement change).
(A64-S1A gen 37, Architect ruling 01:01Z item 1, final shape) that clause is replaced by the polymorphic cap-source
clause `∀ Q : capability.Cap → Prop, CapSrcClosed Q → CapInv st Q OS s0 → CapInv st Q OS s` (MdbPtCapA's
`CapSrcClosed`; `ArmVs` frozen as committed); `ArmQIAt.ptCap` (statement unchanged) is its instance at `PtCapP Pt`;
`ArmQIAt.iff_end`'s statement carries the new clause.
(A64-S1A gen 38, Architect ruling item 1) MakePool's memory footprint: `finWI` also posts MdbPoolN's new `PoolPost`
fields `zr` / `vs` (the cleared region via `clear_free_spec`, the insert's `OffR` slot words, the table word; statement
unchanged), and **`PoolPost.armVs`** reads them as an `ArmVs` step (`VsWr`'s `zero` / `pool` records).

(gen 148, Architect 09:51Z) **MakePool's end exposed**: **`ArmQIEnd … s0 H' OS' s`** (`ArmQI`'s body at named end
witnesses; `ArmQI.iff_end`, `ArmQIAt.iff_end`, `ArmQIEnd.toQI`); **`vspace.makePool.finEIPAt`** (`finEIP`'s body,
moved: `PoolPost`, `ArmQIEnd` at `PoolH (H.drop R) p sb` / `OffR … OS`, `finWI`'s per-slot cap fact; `finEIP` its
projection); **`vspace.decode.makePoolLIEAt`** (`makePoolLIE`'s body, moved: `(s' = s ∧ ArmQIAt …) ∨ ∃ x …, PoolPost
∧ ArmQIEnd … ∧ <per-slot>`; `makePoolLIE` its projection) and **`syscall.decode_invocation.makePoolLIEAt`** (hypotheses
`makePoolLIE`'s). Statements of the existing names unchanged.

Named premises: none new (QueueDecIrq's [P] `MaxSpi`, QueueSignal's [J] `RunVcpuInv` as in `armLD9`). Case facts:
none new (`hSC`, `DelIn` as in `armLD9`).
-/
import Fl4ProofsA64.P1.MdbPoolN
import Fl4ProofsA64.P1.MdbPtCapA
import Fl4ProofsA64.P1.MdbArmVsG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- The pool heap's TCBs are the base heap's. -/
theorem poolH_tcbs {H1 : Heap} {p : U64} {sb : Nat} {t : U64} (h : t ∈ (PoolH H1 p sb).tcbs) : t ∈ H1.tcbs := by
  have h' : PoolH H1 p sb t = some .tcb := h
  rcases Heap.add_eq_some.1 h' with ⟨-, e⟩ | ⟨-, e⟩
  · cases e
  · exact e

/-- **`cdt::insert` keeps the state block's base** (MdbStepF's `insert_with_cap.lrF`: its writes are `WritesIn`). -/
theorem cdt.insert.ksbP (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s) {x y : U64} {nc : capability.Cap}
    (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y) (hsc0 : capA st s x ≠ .Null)
    (hw : CapRt.EncWf nc) : cdt.insert st s nc x y ⦃ s' => L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  exact WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc rfl hsc0 hw nn) fun _ h => h.1.1

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`finWI` with the exact cap map** (its body, moved): every `OffR` slot but the source and the
target keeps its cap, and the source holds the full `Untyped` (`insert_with_cap.srcU`, `SrcU.full`). -/
theorem vspace.makePool.finWIX {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          SysL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
            (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s5 ∧
          SymL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs s5 ∧
          PoolPost st H OS s0 s5 x v p sb i base ∧
          (∃ Ac', BlkOK st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).tcbs Cs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).omega
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).frame
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).replies
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).ntfns
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scBits Ac' s5) ∧
          (VcCap st Vc OS s0 → VcCap st Vc (OffR p.val (p.val + 2 ^ sb.val) OS) s5) ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → y ≠ v → capA st s5 y = capA st s0 y) ∧
          capA st s5 x = .Untyped p sb 4096#u64 false ∧ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS ⦄ ⦄ ⦄ ⦄ ⦄ := by
  have hn : (4096#u64).val = 2 ^ sb.val := by
    rw [hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  have hn8 : (4096#u64).val % 8 = 0 := by first | rfl | decide | simp
  have hO := P.os
  have hRin := B.sys.ur.rin hx hcx
  have hks := (B.sys.stz.2.2 x hx p sb fi hcx).2
  obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
  have hno := cdt.ensure_no_children.noKey hO hT0.utRangeOrd B.sys.stz.1.2.1 hx hcx he
  have hn0 := cdt.ensure_no_children.out hO hcx (B.sys.stz.1.2.1 x hx (by rw [hcx]; rfl)) he
  obtain ⟨z, hz, hcz⟩ := SlotCov.covZ hO P.ty B.sys.stz.1.1 hv hvc
  have hvx : v ≠ x := fun e => by rw [e, hcx] at hv0; cases hv0
  have hzx : z ≠ x := fun e => by
    have h := CovZ.ut hcz
    rw [e, hcx] at h
    simp [isUtA] at h
  have q0 := D.bxi.blk.1.choose_spec.choose_spec
  have hct : L.curW s0 ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.poolDrop D P B Y hx hxc hcx he)
    (sts_fine s0 _ sched.TS_RESTART (q0.nodes _ q0.cur) (q0.tcbs _ hct))) fun s1 ⟨⟨Dr, k1, kb1⟩, w1⟩ => ?_
  have vk1 := vsk_sts hvr q0 hct w1
  obtain ⟨Ac1, hb1⟩ := Dr.blk
  have F := DropF.of (UtDecP.ofDrop Dr.place hb1 Dr.sysl.sys Dr.run Dr.cap Dr.drop) Dr.drop Dr.nd
  have hvc1 : SlotCov st OS s1 v := by
    obtain ⟨z', hz', q, r, g, b, hc', rest⟩ := hvc
    exact ⟨z', hz', q, r, g, b, by rw [k1.capA hz', hc'], rest⟩
  have hvR := DropF.slotCov F P.heap Dr.sysl.cn (fun q r g b h => by rw [Dr.cap] at h; cases h) hv hvc1
  have hzR : z ∈ OffR p.val (p.val + 2 ^ sb.val) OS :=
    F.nn z hz (by rw [k1.capA hz]; exact fun h => CovZ.null v (h ▸ hcz))
  have hfr : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p = none := by
    cases e : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p with
    | none => rfl
    | some k =>
      have := F.hole p k e
      have := @Nat.one_le_two_pow k.bits
      have := @Nat.one_le_two_pow sb.val
      omega
  obtain ⟨v8, -, v24⟩ := vals hO hx
  refine WP.spec_mono (obj.Slot.set_cap.poolDropR Dr hn hn8) fun s2 h2 =>
    WP.spec_mono (WP.spec_and h2 (LawfulStore.clear_free_spec s2 p 4096#u64)) ?_
  rintro s3 ⟨⟨Ac3, ⟨B3, Y3, hb3⟩, hc3, hxR, w3, kc3⟩, e3⟩
  have hpa : Aligned p := F.p8
  have hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64 := F.pf
  have z3 : ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ sb.val → L.mem s3 b = 0#u64 :=
    fun b hb h1 h2 => by
      rw [e3]; exact L.mem_zr_in hpa hn8 (by rw [hn]; exact hpf) hb ⟨h1, by rw [hn]; exact h2⟩
  have hH1 : HeapOK (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) := P.heap.drop
  have hO1 : OSOK (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame
      (OffR p.val (p.val + 2 ^ sb.val) OS) :=
    (OSOK.dropR P.heap hO hRin).mono fun b hb => by
      rcases hb with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, fun hf => h2 (Heap.frame_drop_sub hf)⟩
  have hN3 : NxA st s3 x = NxA st s0 x := by
    unfold NxA
    rw [w3.mem_eq (hO.al hx (k := 24#u64) (by simp) (by simp)) ?_, (k1 x hx).2.2.2]
    rintro (⟨h1, h2⟩ | e | e)
    · rw [v24] at h1 h2
      rcases hxR.2 with g | g <;> omega
    · have := congrArg UScalar.val e; rw [v24] at this; omega
    · have := congrArg UScalar.val e; rw [v24, v8] at this; omega
  have hk30 : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → capA st s3 y = capA st s0 y :=
    fun y hy hyx => (kc3 y hy hyx).trans (k1.capA hy.1)
  have hn3 := InU.pool OffR.sub hn0 hN3 hcx hc3 hk30
  have hnd3 : ∀ G par, TreeA st (OffR p.val (p.val + 2 ^ sb.val) OS) G par s3 → ∀ y, ¬ Mdb.Desc par y x :=
    fun G par hT => hT.noDescN hxR hc3 hn3
  obtain ⟨B4, Y4, hb4, hH4, hO4, -⟩ := SysL.growO hH1 hO1 hb3 B3 Y3 hxR hc3 hn hnd3 F.hole
  have hw : CapRt.EncWf (.AsidPool p base) := by
    have w := CapRt.decodeF_encWf (L.mem s3 x).bv (L.mem s3 (wa x 8#u64)).bv
    have e : CapRt.decodeF (L.mem s3 x).bv (L.mem s3 (wa x 8#u64)).bv = .Untyped p sb 4096#u64 false := hc3
    rw [e] at w; exact w.1
  have PI : PoolIns st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
      (OffR p.val (p.val + 2 ^ sb.val) OS) s3 x v p sb 4096#u64 :=
    { src := hxR, tgt := hvR, canon := OSOK.canon hO P.win hv, cap := hc3, full := hn, bits := hsb
      null := by rw [kc3 v hvR hvx, k1.capA hv, hv0]
      nB := fun hB => by
        obtain ⟨t, ht, e⟩ := hB
        exact hvB ⟨t, (Heap.mem_tcbs_drop.1 (poolH_tcbs ht)).1, e⟩
      nE := fun hE => by
        obtain ⟨t, ht, e⟩ := hE
        exact hvE ⟨t, (Heap.mem_tcbs_drop.1 (poolH_tcbs ht)).1, e⟩
      cov := ⟨z, hzR, by rw [hk30 z hzR hzx]; exact hcz⟩
      nd := hnd3
      fresh := pool_fresh OffR.sub hno hk30 hc3
      zfr := pool_zfr B3.cn F.hole }
  have hsc0 : capA st s3 x ≠ .Null := by rw [hc3]; exact fun h => by cases h
  have source : cdt.insert st s3 (.AsidPool p base) x v ⦃ s' =>
      SrcU (capA st s' x) (.Untyped p sb 4096#u64 false) (.AsidPool p base) ⦄ := by
    unfold cdt.insert
    rw [capA_eq, bind_ok, hc3]
    exact cdt.insert_with_cap.srcU hO4 hxR hvR (Ne.symm hvx) hc3 hw (B4.sys.stz.1.1.mdbS.lnk hO4 hxR).2
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.insert.sysLP hH4 hO4 hb4.bxi B4 Y4 PI)
    (cdt.insert.osKU hO4 B4.sys.stz.1.1.mdbS hxR hvR (Ne.symm hvx) PI.canon hsc0 hw)) source) ?_
  rintro s4 ⟨⟨⟨⟨B5, Y5⟩, hb5⟩, w4, hc4, kc4, hx4⟩, full⟩
  have exactSource : capA st s4 x = .Untyped p sb 4096#u64 false := SrcU.full full hn
  have kb4 : L.ksb s4 = L.ksb s3 := w4.1
  have kb40 : L.ksb s4 = L.ksb s0 := by rw [kb4, w3.1, kb1]
  have vk4 : VsKeep st (L.ksb s0) Pt s3 s4 :=
    vsk_cw q0 hvr (w4.mono fun b hb => Or.inr ⟨let ⟨y, hy, h1, h2⟩ := hb; ⟨y, hy.1, h1, h2⟩, Set.notMem_empty _⟩)
  have hAs := AsW.poolH hRin hks B.ly.ksw hfr fun b hb =>
    ⟨hvr.om b (Or.inr hb), hvr.sg b (Or.inr hb), hvr.os b (Or.inr hb)⟩
  have hAt : ∀ j, AsW (L.ksb s0) (wa (L.ksb s0) (AtOff j)) := fun j =>
    let ⟨h1, h2, h8⟩ := AtOff.v j; ⟨AtOff j, h1, h2, h8, rfl⟩
  have hAv : ∀ j, (wa (L.ksb s0) (AtOff j)).val = (L.ksb s0).val + (AtOff j).val := fun j => by
    have := (AtOff.v j).2.1; have := B.ly.ksw; exact wadd_val (by omega)
  have hos : ∀ j, ∀ y ∈ OS, ¬ ((y.val ≤ (wa (L.ksb s0) (AtOff j)).val ∧ (wa (L.ksb s0) (AtOff j)).val < y.val + 32)) :=
    fun j y hy h => hvr.os _ (Or.inr (hAt j)) ⟨y, hy, h⟩
  have hk40 : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → y ≠ v → capA st s4 y = capA st s0 y :=
    fun y hy h1 h2 => (kc4 y hy h1 h2).trans (hk30 y hy h1)
  have h5 := vspace.set_asid_table.sysL hH4 hO4 hb5 B5 Y5 i p (by rw [kb40]; exact hAs)
  rw [vspace.set_asid_table.eq] at h5 ⊢
  rw [kb40] at h5 ⊢
  have hal := fun j => hvr.al _ (Or.inr (hAt j))
  have hcw : ∀ y ∈ OS, capA st (L.wr s4 (wa (L.ksb s0) (AtOff i)) p) y = capA st s4 y :=
    fun y hy => capA_wr_off hO hy (hal i) (hos i y hy)
  have hb6 := blk_capw_wr hb5 (hal i) (Or.inr ⟨(hAs _ (hAt i)).1, (hAs _ (hAt i)).2.1⟩) (v := p)
  have hV6 : VcCap st Vc OS s0 → VcCap st Vc (OffR p.val (p.val + 2 ^ sb.val) OS) (L.wr s4 (wa (L.ksb s0) (AtOff i)) p) := by
    intro V y hy
    rw [hcw y hy.1]
    by_cases e1 : y = v
    · rw [e1, hc4]; exact fun _ h => by cases h
    by_cases e2 : y = x
    · rw [e2]
      rcases hx4 with h | ⟨_, _, _, _, h⟩
      · rw [h, hc3]; exact VcCapP.ut _ _ _ _ _
      · rw [h]; exact VcCapP.ut _ _ _ _ _
    · rw [hk40 y hy e2 e1]; exact V y hy.1
  refine (WP.spec_ok _).2 ⟨((WP.spec_ok _).1 h5).1, ((WP.spec_ok _).1 h5).2, ?_, ⟨_, hb6⟩, hV6, ?_⟩
  have hiR : ¬ (p.val ≤ (wa (L.ksb s0) (AtOff i)).val ∧ (wa (L.ksb s0) (AtOff i)).val < p.val + 2 ^ sb.val) :=
    fun ⟨h1, h2⟩ => by
      rw [hAv] at h1 h2
      have := (AtOff.v i).1; have := (AtOff.v i).2.1
      rcases hks with g | g <;> omega
  have z4 : ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ sb.val → L.mem s4 b = 0#u64 :=
    fun b hb h1 h2 => by
      rw [w4.mem_eq hb ?_]
      · exact z3 b hb h1 h2
      · rintro ⟨y, hy, g1, g2⟩
        rcases hy.2 with g | g <;> omega
  refine ⟨hH4, by simp only [LawfulStore.ksb_wr]; exact kb40, L.mem_wr_same (hal i), fun j hj => ?_,
    by rw [hcw v hv, hc4], hvR, fun y hy hyx hyv hy0 => ?_, fun b hb h1 h2 => ?_, fun Vc' Ub' Pt' hvr' b hb => ?_⟩
  · rw [L.mem_wr_ne (hal i) (hal j) (fun e => hj (UScalar.eq_of_val_eq (by rw [hAv, hAv] at e; omega))),
      vk4 _ (Or.inr (hAt j)), w3.mem_eq (hal j) ?_, vk1 _ (Or.inr (hAt j))]
    rintro (⟨h1, h2⟩ | e | e)
    · rw [hAv] at h1 h2
      have := (AtOff.v j).1; have := (AtOff.v j).2.1
      rcases hks with g | g <;> omega
    · exact hos j x hx ⟨by rw [e], by rw [e]; omega⟩
    · exact hos j x hx ⟨by rw [e, v8]; omega, by rw [e, v8]; omega⟩
  · have hyR : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := F.nn y hy (by rw [k1.capA hy]; exact hy0)
    exact ⟨hyR, by rw [hcw y hy, hk40 y hyR hyx hyv]⟩
  · rw [L.mem_wr_ne (hal i) hb (fun e => hiR (by rw [UScalar.eq_of_val_eq e]; exact ⟨h1, h2⟩))]
    exact z4 b hb h1 h2
  · have hba := hvr'.al b hb
    by_cases hR : p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val
    · exact Or.inr (Or.inl hR)
    by_cases hI : b = wa (L.ksb s0) (AtOff i)
    · exact Or.inr (Or.inr hI)
    left
    have vk1' := vsk_sts hvr' q0 hct w1
    have vk4' : VsKeep st (L.ksb s0) Pt' s3 s4 :=
      vsk_cw q0 hvr' (w4.mono fun b hb => Or.inr ⟨let ⟨y, hy, h1, h2⟩ := hb; ⟨y, hy.1, h1, h2⟩, Set.notMem_empty _⟩)
    rw [L.mem_wr_ne (hal i) hba (fun e => hI (UScalar.eq_of_val_eq e).symm), vk4' b hb, w3.mem_eq hba ?_, vk1' b hb]
    rintro (hr | e | e)
    · exact hR hr
    · exact hvr'.os b hb ⟨x, hx, by rw [e], by rw [e]; omega⟩
    · exact hvr'.os b hb ⟨x, hx, by rw [e, v8]; omega, by rw [e, v8]; omega⟩
  · exact ⟨fun y hy hyx hyv => by rw [hcw y hy.1]; exact hk40 y hy hyx hyv, by rw [hcw x hx]; exact exactSource, hxR⟩

/-- (gen 134) **`finWE` with the post's cap map**: every `OffR` slot but the target holds its decode-state cap or an
untyped cap (the source) — what `PoolIdx` after MakePool reads (gen 132's `finWE` body, moved). -/
theorem vspace.makePool.finWI {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          SysL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
            (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s5 ∧
          SymL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs s5 ∧
          PoolPost st H OS s0 s5 x v p sb i base ∧
          (∃ Ac', BlkOK st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).tcbs Cs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).omega
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).frame
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).replies
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).ntfns
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scBits Ac' s5) ∧
          (VcCap st Vc OS s0 → VcCap st Vc (OffR p.val (p.val + 2 ^ sb.val) OS) s5) ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
            capA st s5 y = capA st s0 y ∨ ∃ p' b' i' d', capA st s5 y = .Untyped p' b' i' d') ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finWIX (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE
    hv0) fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, fun y hy hyv => by
        by_cases same : y = x
        · subst y
          exact Or.inr ⟨_, _, _, _, h5.2.2.2.2.2.2.1⟩
        · exact Or.inl (h5.2.2.2.2.2.1 y hy same hyv)⟩

/-- (gen 132) **MakePool from the caller's restart on, with its witnesses and the entry record's arm facts**:
`finW`'s post (`SysL ∧ SymL ∧ PoolPost` over the pool heap and `OffR`), `BlkOK` over the pool heap (the drop's
active SCs) and `VcCap` carried (the new pool cap and the full untyped name no VCPU; every other `OffR` cap kept;
gen 134: a projection of `finWI`). -/
theorem vspace.makePool.finWE {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          SysL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
            (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s5 ∧
          SymL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs s5 ∧
          PoolPost st H OS s0 s5 x v p sb i base ∧
          (∃ Ac', BlkOK st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).tcbs Cs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).omega
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).frame
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).replies
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scs
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).ntfns
            (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).scBits Ac' s5) ∧
          (VcCap st Vc OS s0 → VcCap st Vc (OffR p.val (p.val + 2 ^ sb.val) OS) s5) ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finWI (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE
    hv0) fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1⟩

/-- (gen 131) **MakePool from the caller's restart on, with its witnesses**: `SysL ∧ SymL` after the table write over
the pool heap `PoolH (H.drop R) p 12` and `OffR`, and MdbPoolN's `PoolPost` (the facts `PoolOff` / `PoolNamed` after
MakePool read; gen 132: from `finWE`). -/
theorem vspace.makePool.finW {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          SysL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
            (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s5 ∧
          SymL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs s5 ∧
          PoolPost st H OS s0 s5 x v p sb i base ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finWE (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE
    hv0) fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.1, h5.2.1, h5.2.2.1⟩

/-- **MakePool from the caller's restart on** (module docstring): `SysL ∧ SymL` after the table write, over the pool
heap `PoolH (H.drop R) p 12` and `OffR` (gen 131: from `finW`). -/
theorem vspace.makePool.fin {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s5 ∧ SymL st H' Cs s5 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finW (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨_, _, h5.1, h5.2.1⟩

/-- (gen 131) **The MakePool post with `PoolOff` / `PoolNamed`**: `SysL ∧ SymL` over some heap and slot set, which
carry the decode state's `PoolOff` and `PoolNamed` (MdbPoolN's `PoolPost.poolOff` / `poolNamed`). -/
def MkPoolQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s0 s : S) : Prop :=
  ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s)

/-- **MakePool from the caller's restart on, to `MkPoolQ`** (`finW` with MdbPoolN's `PoolPost` lemmas). -/
theorem vspace.makePool.finP {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          MkPoolQ st H Cs OS ia ie s0 s5 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finW (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨_, _, h5.1, h5.2.1, fun hPO => h5.2.2.poolOff B hx hcx hsb hPO,
        fun hPN => h5.2.2.poolNamed hcx hv0 hPN⟩

/-- (gen 132) **The arm post with the entry record's arm facts** (the gen-132 ruling, item 1): `SysL ∧ SymL ∧ BlkOK`
over some heap `H'`, slot set `OS'` and active SCs, which carry the decode state's `VcCap`, `PoolOff` and
`PoolNamed`. -/
def ArmQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (s0 s : S) :
    Prop :=
  ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s) ∧
    (VcCap st Vc OS s0 → VcCap st Vc OS' s) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s)

theorem ArmQ.mk {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQ st H Cs OS Vc ia ie s0 s) :
    MkPoolQ st H Cs OS ia ie s0 s :=
  let ⟨H', OS', h1, h2, _, _, h5, h6⟩ := h; ⟨H', OS', h1, h2, h5, h6⟩

theorem ArmQ.sysL {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQ st H Cs OS Vc ia ie s0 s) :
    ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s :=
  let ⟨H', OS', h1, h2, _⟩ := h; ⟨H', OS', h1, h2⟩

/-- (gen 134) **`ArmQ` with `PoolIdx`** carried (from the decode state's `PoolNamed` and `PoolIdx`). -/
def ArmQI (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (s0 s : S) :
    Prop :=
  ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s) ∧
    (VcCap st Vc OS s0 → VcCap st Vc OS' s) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s) ∧
    (PoolNamed st OS s0 → PoolIdx st OS s0 → PoolIdx st OS' s)

theorem ArmQI.q {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQI st H Cs OS Vc ia ie s0 s) :
    ArmQ st H Cs OS Vc ia ie s0 s :=
  let ⟨H', OS', h1, h2, h3, h4, h5, h6, _⟩ := h; ⟨H', OS', h1, h2, h3, h4, h5, h6⟩

/-- (gen 147, Architect 09:13Z, ruling (a)) **`ArmQI`'s body at the decode's own heap `H` and slots `OS`**: the
same-heap export of the deletion / non-retype spine (every `ArmQI` wrapper of the spine picks `H' = H`, `OS' = OS`),
so S1b / `EpochA` keep one `(H, OS)` across every serial step. `ArmQI` is its existential (`ArmQIAt.toQI`). -/
def ArmQIAt (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (s0 s : S) :
    Prop :=
  SysL st H Cs OS ia ie s ∧ SymL st H Cs s ∧
    (∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s) ∧
    (VcCap st Vc OS s0 → VcCap st Vc OS s) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H Cs OS s) ∧ (PoolNamed st OS s0 → PoolNamed st OS s) ∧
    (PoolNamed st OS s0 → PoolIdx st OS s0 → PoolIdx st OS s) ∧
    (∀ Q : capability.Cap → Prop, CapSrcClosed Q → CapInv st Q OS s0 → CapInv st Q OS s) ∧ ArmVs st H OS Vc s0 s

/-- (gen 147) `ArmQIAt` gives `ArmQI` (witnesses `H`, `OS`). -/
theorem ArmQIAt.toQI {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s) :
    ArmQI st H Cs OS Vc ia ie s0 s :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := h; ⟨H, OS, h1, h2, h3, h4, h5, h6, h7⟩

/-- (gen 160) **`ArmQIAt`'s `PtCap` clause** at a given `Pt` (S1A's `Pt`, the one it passes `DelIn`); (A64-S1A gen 37)
the cap-source clause at `PtCapP Pt` (`PtCapP.closed`). -/
theorem ArmQIAt.ptCap {H : Heap} {Cs OS Vc Pt : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    (hP : PtCap st Pt OS s0) : PtCap st Pt OS s :=
  h.2.2.2.2.2.2.2.1 (PtCapP Pt) (PtCapP.closed Pt) hP

/-- (A64-S1A gen 37) **`ArmQIAt`'s cap-source clause** at a closed class `Q`. -/
theorem ArmQIAt.capInv {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s)
    {Q : capability.Cap → Prop} (hQ : CapSrcClosed Q) (h0 : CapInv st Q OS s0) : CapInv st Q OS s :=
  h.2.2.2.2.2.2.2.1 Q hQ h0

/-- (A64-S1A gen 31) **`ArmQIAt`'s memory-frame clause** (MdbArmVs's `ArmVs`; read by `ArmVs.get`). -/
theorem ArmQIAt.vs {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} (h : ArmQIAt st H Cs OS Vc ia ie s0 s) :
    ArmVs st H OS Vc s0 s :=
  h.2.2.2.2.2.2.2.2

/-- (gen 148, Architect 09:51Z) **`ArmQI`'s body at named end witnesses `H'`, `OS'`** (MakePool's end exposed, so
S1A does not restate its spine): `ArmQI` is `∃ H' OS', ArmQIEnd …` (`ArmQI.iff_end`), `ArmQIAt` is `ArmQIEnd` at
`(H, OS)` (`ArmQIAt.iff_end`). -/
def ArmQIEnd (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (s0 : S)
    (H' : Heap) (OS' : Set U64) (s : S) : Prop :=
  SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s) ∧
    (VcCap st Vc OS s0 → VcCap st Vc OS' s) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s) ∧
    (PoolNamed st OS s0 → PoolIdx st OS s0 → PoolIdx st OS' s)

/-- (gen 148) `ArmQI` is `ArmQIEnd` at some end witnesses. -/
theorem ArmQI.iff_end {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} :
    ArmQI st H Cs OS Vc ia ie s0 s ↔ ∃ (H' : Heap) (OS' : Set U64), ArmQIEnd st H Cs OS Vc ia ie s0 H' OS' s :=
  Iff.rfl

/-- (gen 148) `ArmQIAt` is `ArmQIEnd` at the decode's own `(H, OS)`. -/
theorem ArmQIAt.iff_end {H : Heap} {Cs OS Vc : Set U64} {s0 s : S} :
    ArmQIAt st H Cs OS Vc ia ie s0 s ↔
      ArmQIEnd st H Cs OS Vc ia ie s0 H OS s ∧
        (∀ Q : capability.Cap → Prop, CapSrcClosed Q → CapInv st Q OS s0 → CapInv st Q OS s) ∧
        ArmVs st H OS Vc s0 s :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩,
    fun ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- (gen 148) `ArmQIEnd` gives `ArmQI`. -/
theorem ArmQIEnd.toQI {H H' : Heap} {Cs OS OS' Vc : Set U64} {s0 s : S}
    (h : ArmQIEnd st H Cs OS Vc ia ie s0 H' OS' s) : ArmQI st H Cs OS Vc ia ie s0 s :=
  ⟨H', OS', h⟩

/-- (A64-S1A gen 38, ruling item 1) **MakePool's footprint is an `ArmVs` step** at the decode's own `(H, OS)`: the
cleared region's words are `VsWr`'s `zero`, the new table word its `pool` (the target slot's `AsidPool` cap, the
pool's 4 KiB zero), every other placed `VsR` word kept (`PoolPost.vs`). -/
theorem PoolPost.armVs {Vc : Set U64} {s0 s : S} {x v p sb i base : U64} (Pp : PoolPost st H OS s0 s x v p sb i base)
    (hsb : sb.val = 12) (hpa : Aligned p) (hpf : p.val + 4096 ≤ 2 ^ 64) : ArmVs st H OS Vc s0 s := by
  refine ⟨Pp.ksb, fun Ub Pt hvr _ b hb => ?_⟩
  rcases Pp.vs Vc Ub Pt hvr b hb with h | ⟨h1, h2⟩ | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl (Pp.zr b (hvr.al b hb) h1 h2))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨AtOff i, (AtOff.v i).1, (AtOff.v i).2.1, (AtOff.v i).2.2, rfl⟩,
      v, Pp.vR.1, base, by rw [Pp.tabI]; exact Pp.capV, fun o ho h8 => ?_⟩))))
    rw [Pp.tabI]
    have hv : (wa p o).val = p.val + o.val := wadd_val (by omega)
    exact Pp.zr _ (by show _ % 8 = 0; rw [hv]; unfold Aligned at hpa; omega) (by rw [hv]; omega)
      (by rw [hv, hsb]; omega)

/-- (gen 132) **MakePool from the caller's restart on, to `ArmQ`** (`finWE` with MdbPoolN's `PoolPost` lemmas). -/
theorem vspace.makePool.finE {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          ArmQ st H Cs OS Vc ia ie s0 s5 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finWE (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨_, _, h5.1, h5.2.1, h5.2.2.2.1, h5.2.2.2.2,
        fun hPO => h5.2.2.1.poolOff B hx hcx hsb hPO, fun hPN => h5.2.2.1.poolNamed hcx hv0 hPN⟩

/-- (A64-S1A gen 41) **`finEIPAt` with the exact cap map** (its body, moved). -/
theorem vspace.makePool.finEIPAtX {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) (hi : i.val < 128) (hb : base.val = i.val * 512) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          PoolPost st H OS s0 s5 x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s0 (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s5 ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → y ≠ v → capA st s5 y = capA st s0 y) ∧
          capA st s5 x = .Untyped p sb 4096#u64 false ∧ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS ⦄ ⦄ ⦄ ⦄ ⦄ := by
  have hfr : ∀ c ∈ OS, ∀ q b, capA st s0 c = .AsidPool q b → q ≠ p := by
    obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
    have hno := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 hx hcx he
    intro c hc q b e hq
    have h := hno c hc (by rw [e]; exact RngKeyA.ap q b)
    rw [e, ptrA_ap, hq] at h
    have := @Nat.one_le_two_pow sb.val
    exact h ⟨le_refl _, by omega⟩
  exact WP.spec_mono (vspace.makePool.finWIX (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.2.2.1, ⟨h5.1, h5.2.1, h5.2.2.2.1, h5.2.2.2.2.1,
        fun hPO => h5.2.2.1.poolOff B hx hcx hsb hPO, fun hPN => h5.2.2.1.poolNamed hcx hv0 hPN,
        fun hPN hPI => h5.2.2.1.poolIdx (fun y hy hyv => by
          by_cases same : y = x
          · subst y
            exact Or.inr ⟨_, _, _, _, h5.2.2.2.2.2.2.1⟩
          · exact Or.inl (h5.2.2.2.2.2.1 y hy same hyv)) hfr hi hb hPN hPI⟩, h5.2.2.2.2.2⟩

/-- (gen 148, Architect 09:51Z) **`finEIP` at the named end** (`PoolH (H.drop R) p sb`, `OffR … OS`; the body of
`finEIP`, moved, with `finWI`'s per-slot cap fact): `PoolPost`, `ArmQIEnd`, every `OffR` slot but the target holding its
decode-state cap or an `Untyped` cap. -/
theorem vspace.makePool.finEIPAt {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) (hi : i.val < 128) (hb : base.val = i.val * 512) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          PoolPost st H OS s0 s5 x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s0 (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s5 ∧
          (∀ y ∈ (OffR p.val (p.val + 2 ^ sb.val) OS), y ≠ v →
            capA st s5 y = capA st s0 y ∨ ∃ p' b' i' d', capA st s5 y = .Untyped p' b' i' d') ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finEIPAtX (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0 hi
    hb) fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.1, h5.2.1, fun y hy hyv => by
        by_cases same : y = x
        · subst y
          exact Or.inr ⟨_, _, _, _, h5.2.2.2.1⟩
        · exact Or.inl (h5.2.2.1 y hy same hyv)⟩

/-- (gen 141, Architect 06:13Z) **`finEI` with the post's `PoolPost`** (the body of `finEI`, moved). -/
theorem vspace.makePool.finEIP {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) (hi : i.val < 128) (hb : base.val = i.val * 512) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          ArmQI st H Cs OS Vc ia ie s0 s5 ∧ PoolPost st H OS s0 s5 x v p sb i base ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finEIPAt (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0 hi
    hb) fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => ⟨h5.2.1.toQI, h5.1⟩

/-- (gen 134) **MakePool from the caller's restart on, to `ArmQI`** (`finWI` with MdbPoolN's `PoolPost` lemmas; the
untyped's childlessness `ensure_no_children.noKey` puts every old pool cap's pointer off the new pool). -/
theorem vspace.makePool.finEI {s0 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x v p sb fi base i : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (Y : SymL st H Cs s0) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hx : x ∈ OS) (hxc : SlotCov st OS s0 x) (hcx : capA st s0 x = .Untyped p sb fi false)
    (hsb : sb = fl4_abi.consts.bits.ASID_POOL)
    (he : cdt.ensure_no_children st s0 x = ok (core.result.Result.Ok ()))
    (hv : v ∈ OS) (hvc : SlotCov st OS s0 v) (hvB : v ∉ BufS H.tcbs) (hvE : v ∉ EptS H.tcbs)
    (hv0 : capA st s0 v = .Null) (hi : i.val < 128) (hb : base.val = i.val * 512) :
    sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART ⦃ s1 =>
      obj.Slot.set_cap st x s1 (.Untyped p sb 4096#u64 false) ⦃ s2 => st.clear_free s2 p 4096#u64 ⦃ s3 =>
        cdt.insert st s3 (.AsidPool p base) x v ⦃ s4 => vspace.set_asid_table st s4 i p ⦃ s5 =>
          ArmQI st H Cs OS Vc ia ie s0 s5 ⦄ ⦄ ⦄ ⦄ ⦄ :=
  WP.spec_mono (vspace.makePool.finEIP (base := base) (i := i) D P B Y hvr hx hxc hcx hsb he hv hvc hvB hvE hv0 hi hb)
    fun _ h1 => WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => WP.spec_mono h3 fun _ h4 =>
      WP.spec_mono h4 fun _ h5 => h5.1

/-- (A64-S1A gen 41) The free-entry scan stops at a null ASID-table entry unless the table is full. -/
theorem vspace.decode_loop0.free (s : S) : vspace.decode_loop0 st s 0#u64 ⦃ i =>
    i.val < 128 → L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64 ⦄ := by
  unfold vspace.decode_loop0
  apply loop.spec_decr_nat (measure := fun x => 128 - x.val) (inv := fun x => x.val ≤ 128)
  · intro x0 h0
    unfold vspace.decode_loop0.body
    rw [eq_of_spec_fd P0.Consts.vspace.N_ASID_POOLS.spec, bind_ok]
    split
    · rename_i hlt
      have hlt' : x0.val < 128 := by scalar_tac
      rw [vspace.asid_table.eq, bind_ok]
      split
      · step as ⟨i3, hi3⟩
        exact ⟨by omega, by omega⟩
      · rename_i full
        exact (WP.spec_ok _).2 fun _ => UScalar.eq_of_val_eq (by simpa using full)
    · rename_i stop
      exact (WP.spec_ok _).2 fun lt => absurd (show x0 < 128#usize.val by scalar_tac) (by scalar_tac)
  · simp

set_option hygiene false in
/-- An error leaf at the decode's state (gen 140: with the state unchanged). -/
local macro "pleafE" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 ⟨⟨H, OS, B, Y, ⟨Ac, D.bxi.blk⟩, id, id, id, fun _ => id⟩, Or.inl rfl⟩
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 ⟨⟨H, OS, B, Y, ⟨Ac, D.bxi.blk⟩, id, id, id, fun _ => id⟩, Or.inl rfl⟩))

set_option hygiene false in
/-- (gen 148) An error leaf at the decode's state, the state unchanged, `ArmQIAt` (`makePoolLIEAt`). -/
local macro "pleafA" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl ⟨rfl, B, Y, ⟨Ac, D.bxi.blk⟩, id, id, id, fun _ => id, fun _ _ => id, ArmVs.refl _⟩)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 (Or.inl ⟨rfl, B, Y, ⟨Ac, D.bxi.blk⟩, id, id, id, fun _ => id, fun _ _ => id, ArmVs.refl _⟩)))

set_option maxHeartbeats 4000000 in
/-- (A64-S1A gen 41) **`makePoolLIEAt` with the entry's index, base and exact cap map** (its body, moved). -/
theorem vspace.decode.makePoolLIEAtX {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      (s' = s ∧ ArmQIAt st H Cs OS Vc ia ie s s') ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, i.val < 128 ∧ base.val = i.val * 512 ∧ L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64 ∧
          PoolPost st H OS s s' x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → y ≠ v → capA st s' y = capA st s y) ∧
          capA st s' x = .Untyped p sb 4096#u64 false ∧ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS ∧ capA st s v = .Null ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  subst hl
  try dsimp only
  refine spec_ite (fun h => by simp at h) (fun _ => ?_)
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o ho => ?_
  refine WP.spec_bind (vspace.extra.memA extra 1#usize) fun o1 ho1 => ?_
  rcases o with _ | x
  · pleafA
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  try dsimp only
  rcases o1 with _ | y
  · pleafA
  obtain ⟨hym, hy0⟩ := ho1 y rfl
  have hyO : y ∈ OS := P.ext y hym hy0
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by pleafA)
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dep _ => ?_
  rw [capA_eq, bind_ok, capA_eq, bind_ok]
  refine WP.spec_bind (WP.spec_and (vspace.decode_loop0.le s) (vspace.decode_loop0.free s)) fun i ⟨hi, free⟩ => ?_
  refine WP.spec_bind P0.Consts.vspace.N_ASID_POOLS.spec fun np hnp => ?_
  subst hnp
  refine spec_ite (fun _ => by pleafA) (fun hne => ?_)
  have hi' : i.val < 128 := by
    have : i.val ≠ 128 := fun e => hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  refine WP.spec_bind (shl9_val hi') fun base hb => ?_
  generalize hc : capA st s x = cx
  cases cx
  case Untyped p sb fi dev =>
    try dsimp only
    cases dev
    · refine spec_ite (fun h => by simp at h) (fun _ => ?_)
      refine spec_ite (fun hsb => ?_) (fun _ => by pleafA)
      obtain ⟨r, er, -⟩ := spec_existsU (P0.cdt.ensure_no_children.p0 st s x hS)
      rw [er, bind_ok]
      rcases r with u | e
      swap
      · pleafA
      cases u
      simp only [irq_branch_ok, bind_ok]
      refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn _ (RootOK.of_slot P.ty hyO (capA_eq s y))
        ⟨y, hyO, rfl⟩ _ _) fun r hr => ?_
      rcases r with v | e
      swap
      · pleafA
      obtain ⟨hv, hvc, hvB, hvE⟩ := hr v rfl
      simp only [irq_branch_ok, bind_ok]
      refine WP.spec_bind (cdt.ensure_empty_slot.nullS s v) fun r1 hr1 => ?_
      rcases r1 with u1 | e
      swap
      · pleafA
      cases u1
      have hv0 := hr1 rfl
      simp only [irq_branch_ok, bind_ok]
      refine WP.spec_bind (vspace.makePool.finEIPAtX (base := base) (i := i) D P B Y hvr hxO (hSC x hxm hx0) hc hsb er
        hv hvc hvB hvE hv0 hi' hb) fun s1 h1 => ?_
      try simp only [lift, bind_ok]
      have h64 : sb.val < 64 := by rw [hsb]; first | decide | simp [fl4_abi.consts.bits.ASID_POOL]
      refine WP.spec_bind (shl1_val h64) fun i3 hi3 => ?_
      have e3 : i3 = 4096#u64 := UScalar.eq_of_val_eq (by
        rw [hi3, hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL])
      subst e3
      refine WP.spec_bind h1 fun s2 h2 => ?_
      refine WP.spec_bind h2 fun s3 h3 => ?_
      refine WP.spec_bind h3 fun s4 h4 => ?_
      refine WP.spec_bind h4 fun s5 h5 => ?_
      exact (WP.spec_ok _).2 (Or.inr ⟨x, hxO, hxm, p, sb, fi, hc, hsb, er, v, i, base, hi', hb, free hi', h5.1, h5.2.1,
        h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, hv0⟩)
    · refine spec_ite (fun _ => by pleafA) (fun h => by simp at h)
  all_goals pleafA

/-- (gen 148, Architect 09:51Z) **`makePoolLIE` with MakePool's end exposed** (the body of `makePoolLIE`, moved): the
error leaves keep the state and post `ArmQIAt`; the pool's exit names the source `x`, the target `v`, the entry `i`, the
base, `PoolPost`, `ArmQIEnd` at the end heap `PoolH (H.drop R) p sb` and slots `OffR … OS`, and `finWI`'s per-slot
cap fact. -/
theorem vspace.decode.makePoolLIEAt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      (s' = s ∧ ArmQIAt st H Cs OS Vc ia ie s s') ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, PoolPost st H OS s s' x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
            capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d') ⦄ := by
  refine WP.spec_mono (vspace.decode.makePoolLIEAtX D P B Y hvr hSC a hl len call buf) ?_
  rintro ⟨_, s', _⟩ (h | ⟨x, hx, hxm, p, sb, fi, hc, hsb, he, v, i, base, _, _, _, post, E, kept, source, _, _⟩)
  · exact Or.inl h
  refine Or.inr ⟨x, hx, hxm, p, sb, fi, hc, hsb, he, v, i, base, post, E, fun y hy hyv => ?_⟩
  by_cases same : y = x
  · subst y
    exact Or.inr ⟨_, _, _, _, source⟩
  · exact Or.inl (kept y hy same hyv)

/-- (gen 140, Architect ruling of 05:38Z) **ASIDControl MakePool to `ArmQI`, with the source's childlessness**:
`makePoolLI`'s body, moved; every exit other than the error leaves (the state unchanged) has passed
`ensure_no_children` on the `Untyped` source `x` of the pool's size (for A64-S1A's `UbA.pool`). -/
theorem vspace.decode.makePoolLIE {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ (s' = s ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, PoolPost st H OS s s' x v p sb i base) ⦄ :=
  WP.spec_mono (vspace.decode.makePoolLIEAt D P B Y hvr hSC a hl len call buf) fun _ h => by
    rcases h with ⟨e, h⟩ | ⟨x, hx, hxm, p, sb, fi, hc, hsb, he, v, i, base, hP, hE, -⟩
    · exact ⟨h.toQI, Or.inl e⟩
    · exact ⟨hE.toQI, Or.inr ⟨x, hx, hxm, p, sb, fi, hc, hsb, he, v, i, base, hP⟩⟩

/-- (gen 134) **ASIDControl MakePool to `ArmQI`** (gen 132's `makePoolLE` body, widened: the free entry `i < 128` by
`decode_loop0.le` and the `N_ASID_POOLS` check, the base `i <<< 9` by `shl9_val`). -/
theorem vspace.decode.makePoolLI {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (vspace.decode.makePoolLIE D P B Y hvr hSC a hl len call buf) fun _ h => h.1

/-- (gen 132) **ASIDControl MakePool to `ArmQ`**: `SysL ∧ SymL ∧ BlkOK` over some heap and slot set carrying the
decode state's `VcCap`, `PoolOff` and `PoolNamed` (the error leaves at the decode's own heap, slots and `Ac`; gen 134:
a projection of `makePoolLI`). -/
theorem vspace.decode.makePoolLE {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (vspace.decode.makePoolLI D P B Y hvr hSC a hl len call buf) fun _ h => h.q

/-- (gen 131) **ASIDControl MakePool to `MkPoolQ`**: `SysL ∧ SymL` over some heap and slot set carrying the decode
state's `PoolOff` and `PoolNamed` (the error leaves at the decode's own heap and slots). -/
theorem vspace.decode.makePoolLP {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      MkPoolQ st H Cs OS ia ie s s' ⦄ :=
  WP.spec_mono (vspace.decode.makePoolLE D P B Y hvr hSC a hl len call buf) fun _ h => h.mk

/-- **ASIDControl MakePool keeps `SysL ∧ SymL`** over some heap and slot set (module docstring; gen 131: from
`makePoolLP`). -/
theorem vspace.decode.makePoolL {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot .AsidControl call buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ :=
  WP.spec_mono (vspace.decode.makePoolLP D P B Y hvr hSC a hl len call buf) fun _ ⟨H', OS', h1, h2, _⟩ =>
    ⟨H', OS', h1, h2⟩

/-- (gen 132) **The `AsidControl` arm of `decode_invocation` at MakePool to `ArmQ`.** -/
theorem syscall.decode_invocation.makePoolLE {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLE D P B Y hvr hSC a hl len call buf

/-- (gen 134) **The `AsidControl` arm of `decode_invocation` at MakePool to `ArmQI`.** -/
theorem syscall.decode_invocation.makePoolLI {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLI D P B Y hvr hSC a hl len call buf

/-- (gen 148, Architect 09:51Z) **The `AsidControl` arm of `decode_invocation` at MakePool with its end exposed**
(`vspace.decode.makePoolLIEAt`; hypotheses `makePoolLIE`'s). -/
theorem syscall.decode_invocation.makePoolLIEAt {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      (s' = s ∧ ArmQIAt st H Cs OS Vc ia ie s s') ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, PoolPost st H OS s s' x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
            capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d') ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLIEAt D P B Y hvr hSC a hl len call buf

/-- (A64-S1A gen 41) The syscall level of `makePoolLIEAtX`. -/
theorem syscall.decode_invocation.makePoolLIEAtX {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      (s' = s ∧ ArmQIAt st H Cs OS Vc ia ie s s') ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, i.val < 128 ∧ base.val = i.val * 512 ∧ L.mem s (wa (L.ksb s) (AtOff i)) = 0#u64 ∧
          PoolPost st H OS s s' x v p sb i base ∧
          ArmQIEnd st H Cs OS Vc ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
            (OffR p.val (p.val + 2 ^ sb.val) OS) s' ∧
          (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ x → y ≠ v → capA st s' y = capA st s y) ∧
          capA st s' x = .Untyped p sb 4096#u64 false ∧ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS ∧ capA st s v = .Null ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLIEAtX D P B Y hvr hSC a hl len call buf

/-- (gen 140) **The `AsidControl` arm of `decode_invocation` at MakePool to `ArmQI`, with the source's
childlessness** (`vspace.decode.makePoolLIE`). -/
theorem syscall.decode_invocation.makePoolLIE {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ (s' = s ∨ ∃ x ∈ OS, x ∈ extra.val ∧ ∃ p sb fi,
        capA st s x = .Untyped p sb fi false ∧ sb = fl4_abi.consts.bits.ASID_POOL ∧
        cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        ∃ v i base, PoolPost st H OS s s' x v p sb i base) ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLIE D P B Y hvr hSC a hl len call buf

/-- (gen 131) **The `AsidControl` arm of `decode_invocation` at MakePool to `MkPoolQ`.** -/
theorem syscall.decode_invocation.makePoolLP {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      MkPoolQ st H Cs OS ia ie s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolLP D P B Y hvr hSC a hl len call buf

/-- **The `AsidControl` arm of `decode_invocation` at MakePool keeps `SysL ∧ SymL`** over some heap and slot set. -/
theorem syscall.decode_invocation.makePoolL {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.makePoolL D P B Y hvr hSC a hl len call buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
