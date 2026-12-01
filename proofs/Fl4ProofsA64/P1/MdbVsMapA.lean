/-
P1 (aarch64, gen 159): **the shared layer of the page-table write arms** (Architect ruling of 15:01Z, items 1–4) and
**Page TestAndClearAccessed to `ArmQIAt ∧ TabKeepOrZero`**, on MdbArmQH's `ArmDecHyps.vs` (`VsDecTy`) and `ptKs`.

Source (crates/fl4-core/src/arch/aarch64/vspace.rs): `frame_root` (the ASID's pool entry, tag 0 or 2),
`mapped_entry` (`lookup_pt_slot` from that root, a page descriptor of the frame), `decode_test_and_clear_accessed`
(970–989: `fetch_and(!AF)` of that descriptor, then `reply1` of the caller, which is not restarted).

* **`NotEptC`**, **`Ex0NoEpt`** (extra slot 0 null, or its cap not an `Ept` cap): the gen-159 Stage-2 exclusion of
  Page Map / PageTable Map (ruling item 2; never on `ArmDecHyps`). Since gen 162 `DecArmQH` no longer reads it; it
  stays as the case split of MdbEptMapQ's `pgMapS_armQIAt` / `ptMapS_armQIAt` (hypothesis `hEx` of MdbVsMapB's
  Stage-1 `pgMap_armQIAt` / `ptMap_armQIAt` and their `decode_*` walks). (gen 163 clean-up) `NoS2At` /
  `NoS2At.keep` retired (their only user was MdbVsMapC's retired `ptUnmap_armQIAt`).
* **`VsDecTy.keep`** (`VsDecTy` along a `VsKeep` step), **`vspace.find_asid_raw.keep`** (`find_asid_raw` reads only
  `VsR` words: equal at two states with the same `VsR` words; unused since gen 163, kept as a general lemma).
* **`vspace.frame_root.ty`** (a returned root is a level-0 table of `Tb`, as QueueS1Map's `check_vspace.ty`).
* **`ArmQIAt.ofDFBp`** (close a `DFB (curW s) ∅ (PtW Pt)` step from the decode's state: `SysL.dfB` with the `PtW Pt`
  words placed by `DelIn.del.vr`, the table words kept by `ptKs`; MdbArmDfB's `ofDFBK` with `ptKs` for the frame
  words), **`ArmQIAt.ofPtW`** (a `PtW Pt` write step from any state with `SysL ∧ SymL ∧ BlkOK`: `SysL.dfT`),
  **`ArmQIAt.thenPtW`** (an `ArmQIAt ∧ TabKeepOrZero` stretch followed by a `PtW Pt` write step).
* **`vcpu.reply1.dfKn`** (MdbVcRdL's `reply1.dfK` for a caller that is not blocked, QueueDecTcbRR's
  `running_nbr` in place of `running_bxi`).
* **`vspace.decode_test_and_clear_accessed.armQ`**, top **`syscall.decode_invocation.tca_armQIAt`** (a `Frame` cap
  at `ARMPageTestAndClearAccessed`; an `is_ept` frame is rejected by the decode itself).

(A64-S1A gen 32, F3) **`PtW.sysK`** (`ofPtW`'s body), `ofPtW` / `ofDFBp` take the step's `ArmVs`; **`ArmQIAt.thenW`**
(a stretch, then a step with no table word keeping `OS`, the composite's `ArmVs` supplied); `thenPtW` reads the
stretch's zero record and the written word's `VsWr` record (MdbArmVsV's `ArmVsZ.thenOne`); TestAndClearAccessed's
`af` record by MdbArmVsV's `ArmVs.ofOne` (the reply's `DfW` words off every placed `VsR` word).

Named premises: none. Case facts: none new (`ArmDecHyps.vs` / `ptKs` are the ruled fields).
-/
import Fl4ProofsA64.P1.MdbVsUnmQ
import Fl4ProofsA64.P1.QueueS1Map
import Fl4ProofsA64.P1.QueuePtTy
import Fl4ProofsA64.P1.MdbArmVsV
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {n : U64}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The Stage-2 exclusion of the Stage-1 Page Map / PageTable Map arms -/

/-- A cap that is not a Stage-2 (`Ept`) cap. -/
def NotEptC (c : capability.Cap) : Prop := ∀ p l m a v, c ≠ .Ept p l m a v

/-- (ruling item 2) **Extra slot 0 is null, or its cap at `s` is not an `Ept` cap** (`vspace.extra ex 0` is
`none` for a null slot). -/
def Ex0NoEpt (st : machine.Store S) (s : S) (extra : Aeneas.Std.Array obj.Slot 3#usize) : Prop :=
  ∀ x, vspace.extra extra 0#usize = ok (some x) → ∀ c, obj.Slot.cap st x s = ok c → NotEptC c

/-! ## `VsDecTy` and `find_asid_raw` across a `VsKeep` step -/

section keep
variable {kb : U64} {Pp Tb : Set U64} {Lv : U64 → Nat}

/-- **`VsDecTy` along a `VsKeep` step** (pools and tables inside `Pt`). -/
theorem VsDecTy.keep (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) {s s' : S} (h : VsDecTy st kb Pp Tb Lv s)
    (k : VsKeep st kb Pt s s') : VsDecTy st kb Pp Tb Lv s' := by
  have kp : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa p o) = L.mem s (wa p o) :=
    fun p hp o ho h8 => k _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩))
  refine ⟨VsTy.keepZ hPp hTb h.ty k.vsz, fun p hp o ho h8 hne => ?_, fun p hp o ho h8 hne h2 => ?_⟩
  · rw [kp p hp o ho h8] at hne ⊢; exact h.noTag3 p hp o ho h8 hne
  · rw [kp p hp o ho h8] at hne h2 ⊢
    have hR := (h.ty.pool p hp o ho h8 hne).2 h2
    rw [k _ (Or.inl (ptw_mono hTb ⟨_, hR.1, 4088#u64, by simp, by simp, rfl⟩))]
    exact h.high511 p hp o ho h8 hne h2

/-- **`find_asid_raw` reads only `VsR` words** (module docstring). -/
theorem vspace.find_asid_raw.keep (hPp : Pp ⊆ Pt) {s s' : S} (h : VsTy st kb Pp Tb Lv s) (hk : L.ksb s = kb)
    (hk' : L.ksb s' = kb) (k : VsKeep st kb Pt s s') (asid : U64) :
    vspace.find_asid_raw st s' asid = vspace.find_asid_raw st s asid := by
  have ht : ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) := fun j => by
    rw [hk', hk]; exact k _ (Or.inr (asW_at kb j))
  have hp : ∀ j, L.mem s (wa (L.ksb s) (AtOff j)) ≠ 0#u64 → ∀ x : U64,
      L.mem s' (wa (L.mem s (wa (L.ksb s) (AtOff j))) (core.num.U64.wrapping_mul (x &&& 511#u64) 8#u64)) =
        L.mem s (wa (L.mem s (wa (L.ksb s) (AtOff j))) (core.num.U64.wrapping_mul (x &&& 511#u64) 8#u64)) :=
    fun j hne x => by
      obtain ⟨h1, h2, h8⟩ := AtOff.v j
      have hP : L.mem s (wa (L.ksb s) (AtOff j)) ∈ Pp := by
        rw [hk] at hne ⊢; exact h.tbl _ h1 h2 h8 hne
      refine k _ (Or.inl (ptw_mono hPp ⟨_, hP, _, ?_, ?_, rfl⟩))
      · rw [mul8_val (and511 x)]; have := and511 x; omega
      · rw [mul8_val (and511 x)]; omega
  unfold vspace.find_asid_raw
  simp only [vspace.asid_table.eq, L.read_eq, lift, bind_ok, ht]
  congr 1
  funext i
  split
  · rfl
  congr 1
  funext i1
  by_cases hz : L.mem s (wa (L.ksb s) (AtOff i1)) = 0#u64
  · simp only [hz, ↓reduceIte]
  · simp only [hz, ↓reduceIte, hp i1 hz]

set_option maxHeartbeats 2000000 in
/-- **`frame_root`** (vspace.rs) returns a level-0 root of `Tb` (a tag-0 or tag-2 pool entry). -/
theorem vspace.frame_root.ty {s : S} (h : VsTy st kb Pp Tb Lv s) (hk : L.ksb s = kb) (asid : U64) :
    vspace.frame_root st s asid ⦃ r => ∀ v, r = .Ok v → v.1 ∈ Tb ∧ Lv v.1 = 0 ⦄ := by
  unfold vspace.frame_root
  refine WP.spec_bind (vspace.find_asid_raw.ty h hk asid) fun r hr => ?_
  rcases r with r1 | e
  · obtain ⟨p, hp, o, ho, h8, er, hr0⟩ := hr r1 rfl
    have hpl := h.pool p hp o ho h8 (by rw [← er]; exact hr0)
    rw [← er] at hpl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs1, rhigh]
    split
    · rename_i h0
      exact (WP.spec_ok _).2 fun v e => by cases e; exact hpl.1 h0
    · split
      · rename_i h2
        exact (WP.spec_ok _).2 fun v e => by cases e; exact hpl.2 h2
      · exact (WP.spec_ok _).2 fun v e => by cases e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 fun v e => by cases e

end keep

/-! ## Closing a `PtW Pt` footprint -/

/-- **The close of a `DFB (curW s) ∅ (PtW Pt)` step from the decode's state** (module docstring). -/
theorem ArmQIAt.ofDFBp {s s' : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (d : DFB st H Cs (L.curW s) ∅ (PtW Pt) s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (hV : ArmVs st H OS Vc s s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hSg := D.bxi.blk.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of I.del.vr q B.ly.ksw P.core0
  have hS := SysL.dfB P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb => ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩)
    (fun x hx b h1 h2 hv => I.del.vr.os b (Or.inl hv) ⟨x, hx, h1, h2⟩) B Y d
  have k : OSKeep st OS s s' := OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, -, hl, -, e⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact I.del.vr.os b (Or.inl hw) ⟨x, hx, h1, h2⟩
  refine (fun h => ⟨h.1, h.2, k⟩) (ArmQIAt.ofWK I.del.vr d.w (fun b hd => ?_) k hS hb hV)
  rcases hd with hd | hw
  · exact DfW.notAsW P.heap F I.del.vr (fun c hc => q.nodes c hc) hd
  · exact hpk b hw

/-- (A64-S1A gen 32; `ofPtW`'s body, moved) **A `PtW Pt` write step from a state with `SysL ∧ SymL ∧ BlkOK` keeps
`SysL ∧ SymL` and every `OS` word** (`SysL.dfT`). -/
theorem PtW.sysK {Vc' Ub' : Set U64} {s s' : S} {Ac0 : Set U64} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac0 s)
    (w : WritesIn st s s' (PtW Pt)) : (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := hB.1
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨hvr.om b (Or.inl hb), hvr.sg b (Or.inl hb)⟩
  have C := LvC.of_blk hB
  have d : DFB st H Cs (L.curW s) ∅ (PtW Pt) s s' := DFB.ofBw C w hBw
  have hS := SysL.dfT hH hO hB.bxi (Or.inr (LvF.ofCwN C w fun b _ hb => Or.inl (Or.inr (hBw b hb))))
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b h => Or.inl (hBw b h))
    (fun x hx b h1 h2 hv => hvr.os b (Or.inl hv) ⟨x, hx, h1, h2⟩) B Y d
    (B.ipc.keep (IbK.of_w q.tcbs w fun y hy hb => ib_out q hy (q.omega _ (hBw _ hb).1) rfl))
  exact ⟨hS, OSKeep.of_in hO w fun x hx b _ h1 h2 hF => hvr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩⟩

/-- **A `PtW Pt` write step from a state with `SysL ∧ SymL ∧ BlkOK`** (module docstring; A64-S1A gen 32: by
`PtW.sysK`, the step's `ArmVs` supplied). -/
theorem ArmQIAt.ofPtW {Vc' Ub' : Set U64} {s s' : S} {Ac0 Ac' : Set U64} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt)
    (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac0 s)
    (w : WritesIn st s s' (PtW Pt))
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (hV : ArmVs st H OS Vc s s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' :=
  let X := PtW.sysK hH hO hvr B Y hB w
  ArmQIAt.ofWK hvr w hpk X.2 X.1 hb hV

/-- (A64-S1A gen 32, F3) **An `ArmQIAt ∧ TabKeepOrZero` stretch, then a step with no table word keeping every `OS`
word**, the composite's `ArmVs` supplied (MdbArmTab's `ArmQIAt.ofW` clauses composed with the first stretch's). -/
theorem ArmQIAt.thenW {Ω Sg Scs Vc' Ub' Pt' : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {Ac' : Set U64}
    {s0 s1 s2 : S} (h1 : ArmQIAt st H Cs OS Vc ia ie s0 s1 ∧ TabKeepOrZero st s0 s1)
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub' (L.ksb s1) Pt') (w : WritesIn st s1 s2 W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s1) b) (k : OSKeep st OS s1 s2)
    (hS : SysL st H Cs OS ia ie s2 ∧ SymL st H Cs s2)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s2)
    (hV : ArmVs st H OS Vc s0 s2) : ArmQIAt st H Cs OS Vc ia ie s0 s2 ∧ TabKeepOrZero st s0 s2 :=
  have ht := tab_of_w hvr w hW
  ⟨⟨hS.1, hS.2, ⟨Ac', hb⟩, fun v => CapInv.keepO (h1.1.2.2.2.1 v) k,
    fun p => PoolOff.ofTab w.1 ht (h1.1.2.2.2.2.1 p), fun n => PoolNamed.ofTab w.1 ht k (h1.1.2.2.2.2.2.1 n),
    fun n i => PoolIdx.ofTab w.1 ht k (h1.1.2.2.2.2.2.2.1 n i),
    fun Q hQ p => CapInv.keepO (h1.1.2.2.2.2.2.2.2.1 Q hQ p) k, hV⟩, h1.2.trans (TabKeep.ofW hvr w hW).toDel⟩

/-- **An `ArmQIAt ∧ TabKeepOrZero` stretch, then a `PtW Pt` write step** (module docstring; A64-S1A gen 32, F3: the
stretch a zero step `Z` at every placement, the step one write of a word `x` ending as a `VsWr` record `hv`, by
MdbArmVsV's `ArmVsZ.thenOne`). -/
theorem ArmQIAt.thenPtW {s s2 s3 : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hpk : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (h2 : ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2) (Z : ArmVsZ st H OS Vc s s2) {x : U64}
    (hx : PtW Pt x) (w : WritesIn st s2 s3 (· = x)) (hv : L.mem s3 x = L.mem s2 x ∨ VsWr st OS (L.ksb s) s s3 x) :
    ArmQIAt st H Cs OS Vc ia ie s s3 ∧ TabKeepOrZero st s s3 := by
  obtain ⟨Ac2, hb2⟩ := h2.1.2.2.1
  have hk : L.ksb s2 = L.ksb s := h2.2.1
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s2) Pt := by rw [hk]; exact I.del.vr
  have wP : WritesIn st s2 s3 (PtW Pt) := w.mono fun b e => by rw [e]; exact hx
  have hb3 := (blk_of_capw hb2 wP fun b hb => Or.inr ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩).1
  obtain ⟨hS, k⟩ := PtW.sysK hH hO hvr h2.1.1 h2.1.2.1 hb2 wP
  exact ArmQIAt.thenW h2 hvr wP (by rw [hk]; exact hpk) k hS hb3 (ArmVsZ.thenOne Z w hv)

/-! ## The reply of a caller that is not blocked -/

/-- **`vcpu.reply1` of a thread that is not blocked keeps `BlkOK`** (module docstring). -/
theorem vcpu.reply1.dfKn {Ko : Set Nat} {s : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) {t : U64} (ht : t ∈ H.tcbs)
    (hr : ¬ BlockedR (L.mem s (stA t))) (call : Bool) (v : U64) :
    vcpu.reply1 st s t call v ⦃ s' => DF st H Cs t Ko s s' ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have C := LvC.of_blk h
  unfold vcpu.reply1
  refine WP.spec_bind (Pₘ := fun s1 => DF st H Cs t Ko s s1 ∧ WritesIn st s s1 (XferFoot H.tcbs ∅)) ?_ ?_
  · split
    · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s true _ L.total) fun b _ => ?_
      refine WP.spec_bind (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := 0#u64) C ht
        (by simp [layout.reg.BADGE, layout.reg.X0])) fun s2 ⟨d2, w2⟩ => ?_
      refine WP.spec_bind (msg.set_mr.df0 (c := t) (Ko := Ko) (v := v) (C.of_lv d2.lv) ht) ?_
      rintro ⟨n, s3⟩ ⟨d3, w3⟩
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
      unfold msg.set_msg_info
      refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun w _ => ?_
      exact WP.spec_mono (obj.Tcb.set_reg.dfX (c := t) (Ko := Ko) (v := w) ((C.of_lv d2.lv).of_lv d3.lv) ht
        (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun s4 ⟨d4, w4⟩ =>
          ⟨d2.trans (d3.trans d4), rf_trans w2 (rf_trans w3 w4)⟩
    · exact (WP.spec_ok _).2 ⟨DF.refl _, WritesIn.refl _ _⟩
  rintro s1 ⟨d1, w1⟩
  obtain ⟨b1, -, -, f1⟩ := blk_rf h w1
  have e1 : ¬ BlockedR (L.mem s1 (stA t)) := by
    rw [stA_eq, f1 _ ht _ (by simp) (by simp) (by simp), ← stA_eq]; exact hr
  exact WP.spec_mono (WP.spec_and (sched.set_thread_state.dfA s1 t _ b1 ht)
    (sched.set_thread_state.running_nbr (BlkOK.bxi b1) ht e1)) fun s2 ⟨⟨f2, l2⟩, h2⟩ =>
    ⟨d1.trans (DF.ofKL f2 l2 (tc_le _ _)), h2.blk⟩

/-! ## TestAndClearAccessed -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option maxHeartbeats 4000000 in
/-- **TestAndClearAccessed to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem vspace.decode_test_and_clear_accessed.armQ (hA : P0.ArchTotal ar) {s : S} {cap0 : capability.Cap}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap0 extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s cap0) (a : A)
    (fp : U64) (fsz : capability.FrameSize) (fr : U64) (fd fm fe : Bool) (fa fv : U64) (call : Bool) :
    vspace.decode_test_and_clear_accessed st ar s a ⟨fp, fsz, fr, fd, fm, fe, fa, fv⟩ call ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  obtain ⟨Pp, Tb, Lv, hPp, hTb, hvs⟩ := Hy.vs1
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩
  unfold vspace.decode_test_and_clear_accessed
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun _ => True) (by cases fsz <;> exact (WP.spec_ok _).2 trivial) ?_
  rintro ⟨fs, bh⟩ _
  try simp only [uncurry_apply_pair]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (hA.hw_access_flag a) fun b1 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine WP.spec_bind (vspace.frame_root.ty hvs.ty rfl fa) fun r hr => ?_
  rcases r with ⟨r1, r2⟩ | e
  swap
  · errQ
  try dsimp only
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  refine WP.spec_bind (vspace.mapped_entry.vs _ r1 (vspace.lookup_pt_slot.ty hvs.ty hrT hr0 _)) fun o ho => ?_
  rcases o with _ | x
  · errQ
  have hx : PtW Pt x.slot := ptw_mono hTb (ho x rfl)
  have hal : Aligned x.slot := I.del.vr.al _ (Or.inl hx)
  try dsimp only
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind P0.Consts.vspace.D_AF.spec fun i hi => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.fetch_and_spec s x.slot _) ?_
  rintro ⟨old, s1⟩ e1
  try simp only [uncurry_apply_pair]
  try dsimp only
  obtain ⟨hold, e1⟩ := Prod.mk.inj e1
  rw [← hold] at e1
  subst e1
  have w1 : WritesIn st s (L.wr s x.slot (old &&& ~~~i)) (PtW Pt) :=
    (writesIn_wr hal).mono fun b' e => by rw [e]; exact hx
  have d1 : DFB st H Cs (L.curW s) ∅ (PtW Pt) s (L.wr s x.slot (old &&& ~~~i)) :=
    DFB.ofBw (LvC.of_blk D.bxi.blk) w1 hBw
  have b1 := blk_capw_wr (v := old &&& ~~~i) D.bxi.blk hal (Or.inr (hBw _ hx))
  have hr1 : ¬ BlockedR (L.mem (L.wr s x.slot (old &&& ~~~i)) (stA (L.curW s))) := by
    rw [(capw_cur D.bxi.blk w1 (fun b hb => Or.inr (hBw b hb)) _ hct).2.2]; exact nbr_runnable D.run
  have tail : ∀ v, vspace.reply1 st (L.wr s x.slot (old &&& ~~~i)) (L.curW s) call v ⦃ s2 =>
      ArmQIAt st H Cs OS Vc ia ie s s2 ∧ TabKeepOrZero st s s2 ⦄ := fun v => by
    rw [vspace.reply1_eq]
    refine WP.spec_mono (vcpu.reply1.dfKn (Ko := ∅) b1 hct hr1 call v) fun s2 h2 => ?_
    -- (A64-S1A gen 32, F3) the access-flag record (`VsWr.af`) of the one written `VsR` word
    obtain ⟨Q1, Rq1, q1⟩ := b1.1
    have hk1 : L.ksb (L.wr s x.slot (old &&& ~~~i)) = L.ksb s := L.ksb_wr _ _ _
    have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb (L.wr s x.slot (old &&& ~~~i))) Pt := by
      rw [hk1]; exact I.del.vr
    have F1 : TabF st H Cs OS (L.wr s x.slot (old &&& ~~~i)) := TabF.of hvr1 q1 (by rw [hk1]; exact B.ly.ksw) P.core0
    have hxs : L.mem s2 x.slot = L.mem (L.wr s x.slot (old &&& ~~~i)) x.slot :=
      h2.1.w.mem_eq hal fun hd => DfW.notPtW q1 hvr1 hd hx
    have hV : ArmVs st H OS Vc s s2 := ArmVs.ofOne (W := DfW st H.tcbs Cs H.frame H.scBits ∅
        (L.wr s x.slot (old &&& ~~~i))) (((writesIn_wr (s := s) (v := old &&& ~~~i) hal).trans h2.1.w).mono fun b hb => hb.symm)
      (fun Ub' Pt' hvr' _ b hd hv => by
        rw [← hk1] at hvr' hv
        exact hv.elim (DfW.notPtW q1 hvr' hd) (DfW.notAsW P.heap F1 hvr1 (fun c hc => q1.nodes c hc) hd))
      (Or.inr (Or.inl (by rw [hxs, L.mem_wr_same hal, hi, andn_or_self, ← hold])))
    have h := ArmQIAt.ofDFBp I D P B Y Hy.ptKs (d1.trans (DFB.ofDF h2.1)) h2.2 hV
    exact ⟨h.1, h.2.1.toDel⟩
  split
  · exact WP.spec_bind (tail 1#u64) fun s2 h2 => (WP.spec_ok _).2 h2
  · exact WP.spec_bind (tail 0#u64) fun s2 h2 => (WP.spec_ok _).2 h2

/-- `ARMPageTestAndClearAccessed` is not a cache label. -/
theorem vspace.is_cache_label.tca :
    vspace.is_cache_label fl4_abi.label.ARMPageTestAndClearAccessed = ok false := by
  unfold vspace.is_cache_label
  simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageClean_Data,
    fl4_abi.label.ARMPageInvalidate_Data, fl4_abi.label.ARMPageCleanInvalidate_Data,
    fl4_abi.label.ARMPageUnify_Instruction]

set_option hygiene false in
local macro "lbl_neT" : tactic => `(tactic| exact lbl_ne_of_val (by
  subst hl
  simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap,
    fl4_abi.label.ARMPageGetAddress]))

/-- **A `Frame` cap at `ARMPageTestAndClearAccessed` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.tca_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {fp : U64} {fsz : capability.FrameSize} {fr : U64}
    {fd fm fe : Bool} {fa fv : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame fp fsz fr fd fm fe fa fv) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (Hy : ArmDecHyps st H Pt n s (.Frame fp fsz fr fd fm fe fa fv)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMPageTestAndClearAccessed)
    (len : U64) (blk call don fp' : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Frame fp fsz fr fd fm fe fa fv) blk call don fp' buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  have h1 : lbl ≠ fl4_abi.label.ARMPageMap := by lbl_neT
  have h2 : lbl ≠ fl4_abi.label.ARMPageUnmap := by lbl_neT
  have h3 : lbl ≠ fl4_abi.label.ARMPageGetAddress := by lbl_neT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vspace.decode
  step with sched.cur_thread.spec as ⟨ct', _⟩
  try dsimp only
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  step with sched.cur_thread.spec as ⟨ct'', _⟩
  refine spec_ite (fun hc => absurd hc h1) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h2) (fun _ => ?_)
  have h3' := h3
  rw [hl] at h3'
  rw [hl, vspace.is_cache_label.tca, bind_ok]
  refine spec_ite (fun hc => absurd hc Bool.false_ne_true) (fun _ => ?_)
  refine spec_ite (fun hc => absurd hc h3') (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun hc => absurd rfl hc)
  exact vspace.decode_test_and_clear_accessed.armQ hA I D P B Y Hy a fp fsz fr fd fm fe fa fv call

end ST
end R
end W7

end

end Fl4ProofsA64.P1
