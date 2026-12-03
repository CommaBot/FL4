/-
P1 (aarch64, gen 144): **the first deletion-family top to `ArmQI`: TCB SetHighVSpace** (Architect 07:35Z, item 3;
MdbPoolDelR's `ArmQI.ofDelR`).

* **`ArmQI.ofPR`**: `SysL ∧ SymL ∧ BlkOK`, the `VcCap` carry and MdbPoolDelR's `PoolR` give `ArmQI ∧ TabKeepOrZero`
  (`ArmQI.ofDelR` is its `DelR` instance).
* (gen 160) `cdt.insert_with_cap.poolR` takes the new cap's `PtSrc st OS s0 nc` (hypothesis `hpc`, MdbPoolDelR's
  widened `ApP`); **`TcbK.ptSrc`** (a `TcbK` cap is no page-table cap).
* The arm's steps with `PoolR`: **`cdt.insert_with_cap.poolR`** (an `OS`-slot write set; the source holds no
  `AsidPool` cap and keeps its cap or is made a full `Untyped`, the new cap is no `AsidPool` cap, the destination was
  `Null`), **`tcb.install_tcb_cap.delRP`** (MdbInsJ's `tcb.install_tcb_cap.delR` text with `cdt.delete.delRP`),
  **`tcb.restart_caller.delRP`** (MdbDelIn's `tcb.restart_caller.delR` and `PoolR.keep`: the stall and the restart
  keep every `OS` word and every `VsR` word), **`ArmQI.ofStall`** (an error leaf at the stalled state).
* Tops: **`tcb.decode_set_high_vspace.armQI`**, **`tcb.decode.highVSQ`**,
  **`syscall.decode_invocation.highVS_armQI`** (posting `ArmQI ∧ TabKeepOrZero`; MdbTcbCapL's `…sysL` texts).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofPR`**, **`ArmQIAt.ofStall`**,
**`tcb.decode_set_high_vspace.armQIAt`**, **`tcb.decode.highVSQAt`**, **`syscall.decode_invocation.highVS_armQIAt`**
post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`,
moved, and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

(A64-S1A gen 37) `insert_with_cap.poolR`'s `hpc` is `CapSrc st OS s0 nc` (the source `Untyped` branch by `CapSrc.ut`);
`install_tcb_cap` passes `CapSrc.al` of the source slot's carry (`TcbK.ptSrc` no longer used); `ArmQIAt.ofPR` takes
`PoolR.capSrc`.

(A64-S1A gen 40, Architect ruling for gen 40, R3) **`tcb.restart_caller.armVsK`**: the caller's restart after the
stall as an `ArmVsK` step with `OSKeep` (`delRP`'s keeping step before its `.toZ`).

(A64-S1A gen 41) **`cdt.insert_with_cap.armVsK`**: the insert's `OS` footprint keeps every placed `VsR` word.

Named premises: none. Case facts: MdbDelIn's `DelIn`; MdbPoolN's ruled `PoolIdx` at the decode's state; the class
fact `FinKZ` (MdbPoolDelR, discharged for `S2Q` by `finKZ_s2`).
-/
import Fl4ProofsA64.P1.MdbPoolDelR
import Fl4ProofsA64.P1.MdbInsJ
import Fl4ProofsA64.P1.MdbTcbCapL
import Fl4ProofsA64.P1.MdbDelVsZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- (gen 147, ruling (a)) **`ArmQI.ofPR` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here, `ArmQI.ofPR`
its projection). -/
theorem ArmQIAt.ofPR {s0 s : S} (hS : SysL st H Cs OS ia ie s ∧ SymL st H Cs s)
    (hb : ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s)
    (hv : VcCap st Vc OS s0 → VcCap st Vc OS s) (Q : PoolR st OS s0 s) (hV : ArmVs st H OS Vc s0 s) :
    ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s :=
  have ht := Q.2.1
  ⟨⟨hS.1, hS.2, hb, hv, PoolOff.ofTZ ht, Q.2.2,
    fun _ hPI0 => PoolIdx.of_frame ht.1 ht.old (fun y hy p b hc => Q.ap y hy p b hc) hPI0, Q.capSrc, hV⟩, ht⟩

/-- **The generic deletion-family wrapper** (module docstring). -/
theorem ArmQI.ofPR {s0 s : S} (hS : SysL st H Cs OS ia ie s ∧ SymL st H Cs s)
    (hb : ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s)
    (hv : VcCap st Vc OS s0 → VcCap st Vc OS s) (Q : PoolR st OS s0 s) :
    ArmQI st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s :=
  have ht := Q.2.1
  ⟨⟨H, OS, hS.1, hS.2, hb, hv, PoolOff.ofTZ ht, Q.2.2,
    fun _ hPI0 => PoolIdx.of_frame ht.1 ht.old (fun y hy p b hc => Q.ap y hy p b hc) hPI0⟩, ht⟩

/-- (A64-S1A gen 31) **A `DF` step from the decode's state keeps every placed `VsR` word** (MdbArmVsF's
`ArmVsK.ofDF`, its `¬ AsW` by MdbArmTab's `DfW.notAsW` at the decode's `TabF`): the stall's frame, for
`ArmQIAt.ofStall` and the restart's `ArmVsZ` carry. -/
theorem DF.armVsK {Vc' Ub' Pt' : Set U64} {Ko : Set Nat} {c : U64} {s s' : S} (hH : HeapOK H)
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (h0 : 0#u64 ∈ Cs)
    (d : DF st H Cs c Ko s s') : ArmVsK st H OS Vc s s' := by
  have q := hb.1.choose_spec.choose_spec
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw h0
  exact ArmVsK.ofDF q d fun b hd => DfW.notAsW hH F hvr (fun c hc => q.nodes c hc) hd

/-- (A64-S1A gen 31) `DF.armVsK` at the decode's state (the stall). -/
theorem ArmVsK.ofDFI {Rp Nt : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot c : U64} {Ko : Set Nat} {s s1 : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (d : DF st H Cs c Ko s s1) : ArmVsK st H OS Vc s s1 :=
  DF.armVsK P.heap D.bxi B I.del.vr P.core0 d

/-- (A64-S1A gen 31) **`insert_with_cap` keeps the deletion family's `ArmVsZ ∧ FrC` carry** (MdbArmVsG's
`ArmVsZ.thenOS`: `lrF`'s write set is `OS`-slot words; `FrC`: the destination holds a cap `FE`-derived from the
source's (`hfr`, e.g. `FrUbP.fe`), the source keeps its cap or becomes an `Untyped`, every other `OS` slot is kept). -/
theorem cdt.insert_with_cap.armVsZ {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s0 s : S} (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (hfr : ∀ Ub', FrUbP Ub' sc → FrUbP Ub' nc) (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => ArmVsZ st H OS Vc s0 s' ∧ FrC st OS s0 s' ⦄ :=
  WP.spec_mono (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw (hm.lnk hO hsrc).2)
    fun s' ⟨w, _, ed, _, _, ek, es⟩ => by
      refine ⟨Z.1.thenOS w ?_, fun Ub' hf y hy => ?_⟩
      · rintro b (⟨t, ht, -⟩ | ⟨hb, -⟩)
        · exact absurd ht (Set.notMem_empty _)
        · exact hb
      · have hf' := Z.2 Ub' hf
        by_cases a1 : y = dest
        · rw [a1, ed]; exact hfr Ub' (by rw [← hsc]; exact hf' src hsrc)
        · by_cases a2 : y = src
          · subst a2
            rcases es with e | ⟨_, _, _, _, e⟩
            · rw [e]; exact hf' y hy
            · rw [e]; exact fun _ _ _ _ _ _ _ h => by cases h
          · rw [ek y hy a2 a1]; exact hf' y hy

/-- **`insert_with_cap` keeps every placed `VsR` word**: its write footprint contains only `OS` slot words. -/
theorem cdt.insert_with_cap.armVsK {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw (hm.lnk hO hsrc).2)
    fun _ ⟨w, _, _, _, _, _, _⟩ => ⟨w.1, fun _ _ hvr _ => vsk_cw0 hvr w⟩

theorem TcbK.noAp {c : capability.Cap} (h : TcbK c) : NoAp c := by
  intro p b e
  subst e
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- (gen 160) **A `TcbK` cap is no page-table cap**, so it satisfies `PtSrc`. -/
theorem TcbK.ptSrc {OS : Set U64} {s0 : S} {c : capability.Cap} (h : TcbK c) : PtSrc st OS s0 c := by
  intro p m a v e
  subst e
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- **`insert_with_cap` keeps `PoolR`** (module docstring). -/
theorem cdt.insert_with_cap.poolR {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s0 s : S}
    {Ω' Sg' : Set U64} (hR : VrOK Ω' Sg' Scs Z OS Vc Ub (L.ksb s0) Pt) (hk : L.ksb s = L.ksb s0)
    (hm : MdbS st OS s) {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hsd : src ≠ dest) (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null)
    (hw : CapRt.EncWf nc) (hnsc : NoAp sc) (hnc : NoAp nc) (hpc : CapSrc st OS s0 nc) (hd0 : capA st s dest = .Null)
    (Q : PoolR st OS s0 s) : cdt.insert_with_cap st s nc sc src dest ⦃ s' => PoolR st OS s0 s' ⦄ :=
  WP.spec_mono (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw (hm.lnk hO hsrc).2)
    fun s' ⟨w, _, ed, _, _, ek, es⟩ => by
      have tz := tabKZ_cw hR hk w
      refine ⟨fun y hy => ⟨fun p b hc => ?_, ?_⟩, Q.2.1.trans tz,
        fun h0 => PoolNamed.of_map tz (fun y hy p b hcy _ _ => ?_) (Q.2.2 h0)⟩
      · by_cases a1 : y = dest
        · rw [a1, ed] at hc; exact absurd hc (hnc p b)
        · by_cases a2 : y = src
          · subst a2
            rcases es with e | ⟨_, _, _, _, e⟩
            · rw [e] at hc; exact Q.ap y hy p b hc
            · rw [e] at hc; cases hc
          · rw [ek y hy a2 a1] at hc; exact Q.ap y hy p b hc
      · by_cases a1 : y = dest
        · rw [a1, ed]; exact hpc
        · by_cases a2 : y = src
          · subst a2
            rcases es with e | ⟨_, _, _, _, e⟩
            · rw [e]; exact (Q.1 y hy).2
            · rw [e]; exact CapSrc.ut s0 _ _ _ _
          · rw [ek y hy a2 a1]; exact (Q.1 y hy).2
      · have a1 : y ≠ dest := fun e => by rw [e, hd0] at hcy; cases hcy
        have a2 : y ≠ src := fun e => by rw [e, hsc] at hcy; exact hnsc p b hcy
        exact ⟨y, hy, b, by rw [ek y hy a2 a1]; exact hcy⟩

set_option maxHeartbeats 4000000 in
/-- **`install_tcb_cap` keeps `DelR ∧ PoolR`** (MdbInsJ's `tcb.install_tcb_cap.delR` text). -/
theorem tcb.install_tcb_cap.delRP {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot index src : U64}
    {nc : capability.Cap}
    (ht : target ∈ H.tcbs) (hi : index.val < 7) (hi2 : index.val ≠ 2) (hslot : slot ∈ OS)
    (hsrc : src ≠ 0#u64 → src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) (hi5 : index.val ≠ 5) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ∧ PoolR st OS s0 r.2.1 ∧
        ArmVsZ st H OS Vc s0 r.2.1 ∧ FrC st OS s0 r.2.1 ⦄ := by
  have hx := R.slot I ht hi
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx)
    (cdt.delete.armVsZ I hKZ R Z.2 Z.1 hx)) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨R1, Q1⟩, Z1⟩, n1⟩
  try simp only [uncurry_apply_pair] at R1 Q1 Z1 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨R1, Q1, Z1⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target index) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 ⟨R1, Q1, Z1⟩
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨R1, Q1, Z1⟩
  rename_i hbt
  obtain ⟨hs0, hso, hst⟩ := hb hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target index := fun e => C.nn (by rw [e]; exact hy0)
  have hsO := hsrc hs0
  have hty := CapTy.of_soa hK hso ((R1.jv.1.2 src hsO).1 _ (by rw [← DPF.slot_cap_dec]; exact capA_eq s1 src))
  have hnsc : NoAp (capA st s1 src) := fun p b e => by
    rw [e] at hso
    obtain ⟨_, e'⟩ := soa_pool_r hso
    exact hK.noAp _ _ e'
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.insert_with_cap.delR I R1 hsO hx hxy (I.del.dcan _ hx) rfl hy0
    (tcb_slot_notBufS I.del.heap ht hi hi2)
    ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw hnc0 C hty
    (tcb_slot_notEptS I.del.heap ht hi hi5))
    (cdt.insert_with_cap.poolR I.del.os I.del.vr R1.jv.ksb R1.sys.sys.stz.1.1.mdbS hsO hx.1 hxy
      (I.del.dcan _ hx) rfl C.nn hw hnsc hK.noAp
      (CapSrc.al (Or.inl C.al) C.fe (Q1.1 src hsO).2) hy0 Q1))
    (cdt.insert_with_cap.armVsZ I.del.os R1.sys.sys.stz.1.1.mdbS hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw
      (fun _ => FrUbP.fe C.fe) Z1)) fun s2 h2 => ?_
  exact (WP.spec_ok _).2 ⟨h2.1.1, h2.1.2, h2.2⟩

set_option maxHeartbeats 1000000 in
/-- **The caller's restart after the stall keeps `PoolR`** beside MdbDelIn's `RsR ∧ DelR` (module docstring). -/
theorem tcb.restart_caller.delRP {s s1 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.restart_caller st s1 ⦃ s2 =>
      (RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s s2 ∧ DelR st H Cs OS Vc Ub Ac Ty ia ie s s2) ∧
        PoolR st OS s s2 ∧ ArmVsZ st H OS Vc s s2 ∧ FrC st OS s s2 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_mono (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) ?_
  rintro s2 ⟨⟨R, R2⟩, w2⟩
  have ds : DS st H.tcbs OS Vc s s2 := ds1.trans (DS.sts I.del.os I.del.vc q1 hW hct w2)
  have vk : VsKeep st (L.ksb s) Pt s s2 := vk1.trans (vsk_sts I.del.vr q1 hct w2)
  have k2 : ArmVsK st H OS Vc s1 s2 := ⟨w2.1, fun _ _ hvr _ => vsk_sts hvr q1 hct w2⟩
  have k := (ArmVsK.ofDFI I D P B d1).trans ds1.1 k2
  exact ⟨⟨R, R2⟩, PoolR.keep (PoolR.refl s) ds.1 R2.jv.ksb fun j => vk _ (Or.inr (asW_at _ j)), k.toZ,
    fun _ hf => FrUb.keepO hf ds.1⟩

/-- (A64-S1A gen 40) **The caller's restart after the stall as a keeping step**: `delRP`'s `ArmVsK` (before its
`.toZ`) with the `OS` words kept, for the non-deleting arms' exported `ArmVsK`. -/
theorem tcb.restart_caller.armVsK {s s1 : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) :
    tcb.restart_caller st s1 ⦃ s2 => ArmVsK st H OS Vc s s2 ∧ OSKeep st OS s s2 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q1.curT
  refine WP.spec_mono (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct)) fun s2 w2 => ?_
  have k2 : ArmVsK st H OS Vc s1 s2 := ⟨w2.1, fun _ _ hvr _ => vsk_sts hvr q1 hct w2⟩
  exact ⟨(ArmVsK.ofDFI I D P B d1).trans ds1.1 k2, (ds1.trans (DS.sts I.del.os I.del.vc q1 hW hct w2)).1⟩

/-- (gen 147, ruling (a)) **`ArmQI.ofStall` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`ArmQI.ofStall` its projection). -/
theorem ArmQIAt.ofStall {s s1 : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    (hS : SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1) (hK : ArmVsK st H OS Vc s s1) :
    ArmQIAt st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 :=
  ArmQIAt.ofPR hS ⟨Ac, h1.bxi.blk⟩ (fun h => h.keepO ds1.1)
    (PoolR.keep (PoolR.refl s) ds1.1 d1.1.1 fun j => vk1 _ (Or.inr (asW_at _ j))) hK.toVs

/-- **An error leaf at the stalled state** (`ArmQI.ofPR`; the stall keeps every `OS` word and every `VsR` word). -/
theorem ArmQI.ofStall {s s1 : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    (hS : SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1) :
    ArmQI st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 :=
  ArmQI.ofPR hS ⟨Ac, h1.bxi.blk⟩ (fun h => h.keepO ds1.1)
    (PoolR.keep (PoolR.refl s) ds1.1 d1.1.1 fun j => vk1 _ (Or.inr (asW_at _ j)))

set_option hygiene false in
/-- An error leaf at the stalled state (`SysL.df`, `ArmQIAt.ofStall`). -/
local macro "qleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))))

set_option maxHeartbeats 4000000 in
/-- (gen 147, ruling (a)) **`tcb.decode_set_high_vspace.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body
moved here, `tcb.decode_set_high_vspace.armQI` its projection). -/
theorem tcb.decode_set_high_vspace.armQIAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hi : layout.tcb.SLOT_HIGH_VSPACE.val < 7 := by simp [layout.tcb.SLOT_HIGH_VSPACE]
  have hi2 : layout.tcb.SLOT_HIGH_VSPACE.val ≠ 2 := by simp [layout.tcb.SLOT_HIGH_VSPACE]
  have inst : ∀ (nc : capability.Cap) (x : U64), x ≠ 0#u64 → x ∈ OS →
      (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) →
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.install_tcb_cap st ar s2 a1 t slot layout.tcb.SLOT_HIGH_VSPACE nc x) ⦃ r =>
          ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := fun nc x _ hx hnc =>
    WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun s2 ⟨⟨_, R2⟩, Q2, Z2⟩ =>
      WP.spec_mono (tcb.install_tcb_cap.delRP I hKZ hPI R2 Q2 Z2 ht hi hi2 P.src (fun _ => hx) hnc
        (by simp [layout.tcb.SLOT_HIGH_VSPACE])) fun _ h => ArmQIAt.ofDelR h.1 h.2.1 h.2.2.1.toVs
  unfold tcb.decode_set_high_vspace
  refine WP.spec_bind (tcb.extra.mem0 _) ?_
  rintro o ho
  rcases o with _ | x
  · qleaf
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  simp only
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s1 x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s1 x = cap at hwf
  cases cap <;> try qleaf
  · exact inst .Null x hx0 hxO fun h => absurd rfl h
  · rename_i ptr b asid
    dsimp only
    split
    · rename_i hb
      subst hb
      refine WP.spec_bind (P0.vspace.find_high_asid.p0 st s1 _ hS) fun r _ => ?_
      rcases r with r1 | e
      · simp only
        split
        · rw [show objects.derive_cap st s1 x (.HighVSpace ptr true asid) =
              ok (.Ok (.HighVSpace ptr true asid)) by simp [objects.derive_cap]]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          exact inst _ x hx0 hxO fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ptr, true, asid, rfl⟩))), hwf⟩
        · qleaf
      · qleaf
    · qleaf

set_option maxHeartbeats 4000000 in
/-- **SetHighVSpace after the stall to `ArmQI ∧ TabKeepOrZero`** (MdbTcbCapL's `tcb.decode_set_high_vspace.sysL`
text). -/
theorem tcb.decode_set_high_vspace.armQI {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode_set_high_vspace.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`tcb.decode.highVSQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`tcb.decode.highVSQ` its projection). -/
theorem tcb.decode.highVSQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetHighVSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hne : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by lbl_ne
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  refine spec_ite (fun hc => absurd (hl.symm.trans hc) hne) fun _ => ?_
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  unfold tcb.decode_arch
  rw [if_neg (by rw [hl]; exact hne)]
  exact tcb.decode_set_high_vspace.armQIAt I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- **TCB SetHighVSpace to `ArmQI ∧ TabKeepOrZero`** (MdbTcbCapL's `tcb.decode.highVSL` text). -/
theorem tcb.decode.highVSQ (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hl : lbl = fl4_abi.label.TCBSetHighVSpace) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (tcb.decode.highVSQAt hA I hKZ hPI D P B Y hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.highVS_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.highVS_armQI` its projection). -/
theorem syscall.decode_invocation.highVS_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetHighVSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s))
  · exact WP.spec_mono (tcb.decode.highVSQAt hA I hKZ hPI D P B Y hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-- **The Thread arm of `decode_invocation` at SetHighVSpace to `ArmQI ∧ TabKeepOrZero`** (MdbTcbCapL's
`highVS_sysL` text). -/
theorem syscall.decode_invocation.highVS_armQI (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetHighVSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.highVS_armQIAt hA I hKZ hPI D P B Y a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
