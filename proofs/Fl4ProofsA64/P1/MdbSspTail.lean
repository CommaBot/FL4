/-
P1 (aarch64, gen 149): **SetSchedParams' scheduler tail on `SysL ∧ SymL`** (gen-149 ruling, item 1; the route of
handoff §152: no `DelR` threading of the scheduler steps — `ArmQIAt` at the post-install state by MdbPoolDelR's
`ArmQIAt.ofDelR`, then the tail as MdbDfM `DMD` steps from there, `SysL.dfMDO`, and `ArmQIAt` composed).

* **`ArmQIAt.trans`** (each field chains) and **`ArmQIAt.transZ`** (with `TabKeepOrZero` then `TabKeep`).
* **`SspW H Cs Vc s0`**: the tail's words — `K8.KW … (EH H)` words, debug-list words and VCPU words (`VcW Vc`; the
  bind's `migrate_tcb` writes the run VCPU's `OWNER_CPU` word). **`ArmQIAt.ofSspW`**: from a post-install state
  (`DelR`), an `SspW` footprint with `SysL ∧ SymL` and `BlkOK` at the end gives `ArmQIAt ∧ TabKeep` (`OSKeep` by
  `kw7_not_os` / `dbg_not_capw` / `VcOK.os`; no table word by `K8.KW.notAsWE`, `TabF`, `VrOK.vc`).
* (gen 152) **`SusW`** (`SspW` with the threads' `RUN_VCPU` words, written by `vcpu::cancel_run`) and
  **`ArmQIAt.ofSusW`** (the body of `ofSspW`, moved and extended; `ofSspW` its projection, statement unchanged) —
  for TCB Suspend / ReadRegisters (MdbSusQ).
* **`SspT`** (the tail's post: `BlkOK`, `SysL ∧ SymL`, the `SspW` frame) and **`DM.relabel`** (a `DM p` step with `p`
  live before is a `DM p'` step for any `p'`).
* **`tcs_tailQ`**: QueueDecTcb2's `tcs_tail2` program on `SspT`: `set_mcp` (`DMD.ofNone`, one TCB word),
  `sched.set_priority` (MdbPrioArm's `dmK` beside QueueTcbInv's `set_priority.blk` for `PFr`), `unbind_tcb`
  (MdbDfM's `unbind_tcb.dm`, relabelled to the target: the unbound SC names the target, so it was live) as `DMD t`
  steps, one `SysL.dfMDO` (the target named by `hnt`); the bind step is the hypothesis `hbnd` (MdbSspBind).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbSspIns
import Fl4ProofsA64.P1.MdbDelVsZ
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
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- (A64-S1A gen 31) **Every clause but `ArmVs` composes**; the composite's `ArmVs` clause is supplied. -/
theorem ArmQIAt.transV {s0 s1 s2 : S} (h1 : ArmQIAt st H Cs OS Vc ia ie s0 s1)
    (h2 : ArmQIAt st H Cs OS Vc ia ie s1 s2) (hV : ArmVs st H OS Vc s0 s2) : ArmQIAt st H Cs OS Vc ia ie s0 s2 :=
  ⟨h2.1, h2.2.1, h2.2.2.1, fun v => h2.2.2.2.1 (h1.2.2.2.1 v), fun p => h2.2.2.2.2.1 (h1.2.2.2.2.1 p),
    fun n => h2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 n),
    fun n i => h2.2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 n) (h1.2.2.2.2.2.2.1 n i),
    fun Q hQ p => h2.2.2.2.2.2.2.2.1 Q hQ (h1.2.2.2.2.2.2.2.1 Q hQ p), hV⟩

/-- **`ArmQIAt` composes** (module docstring; A64-S1A gen 31, E1 ruling): the second step keeps the caps of `OS`, the
named pools' words and every `VsR` word of the first step's placements (MdbArmVs's `ArmVs.keepR` form). -/
theorem ArmQIAt.trans {s0 s1 s2 : S} (h1 : ArmQIAt st H Cs OS Vc ia ie s0 s1)
    (h2 : ArmQIAt st H Cs OS Vc ia ie s1 s2) (k : OSKeep st OS s1 s2)
    (hK : ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
      VsKeep st (L.ksb s0) Pt s1 s2)
    (hP : ∀ y ∈ OS, ∀ p base, capA st s1 y = .AsidPool p base → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s2 (wa p o) = L.mem s1 (wa p o)) : ArmQIAt st H Cs OS Vc ia ie s0 s2 :=
  h1.transV h2 (h1.vs.keepR k h2.vs.1 hK hP)

/-- `ArmQIAt ∧ TabKeepOrZero` then `ArmQIAt ∧ TabKeep` (A64-S1A gen 31, E1 ruling: the first step a zero step at
every placement carrying `FrC`, the second a keeping step with `OSKeep`). -/
theorem ArmQIAt.transZ {s0 s1 s2 : S} (h1 : ArmQIAt st H Cs OS Vc ia ie s0 s1 ∧ TabKeepOrZero st s0 s1)
    (Z : ArmVsZ st H OS Vc s0 s1 ∧ FrC st OS s0 s1)
    (h2 : ArmQIAt st H Cs OS Vc ia ie s1 s2 ∧ TabKeep st s1 s2)
    (hK : ArmVsK st H OS Vc s1 s2 ∧ OSKeep st OS s1 s2) :
    ArmQIAt st H Cs OS Vc ia ie s0 s2 ∧ TabKeepOrZero st s0 s2 :=
  ⟨h1.1.transV h2.1 (ArmVsZ.thenK Z hK.1 hK.2).1.toVs, h1.2.trans h2.2.toDel⟩

/-- **The tail's words** (module docstring). -/
def SspW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc : Set U64) (s0 : S) (b : U64) : Prop :=
  K8.KW st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 b ∨ DbgW st H.tcbs Cs s0 b ∨ VcW Vc b

theorem SspW.ksb {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : SspW st H Cs Vc s1 b) :
    SspW st H Cs Vc s0 b :=
  h.imp (K8.KW.ksb hk) (Or.imp_left (DbgW.ksb hk))

theorem SspW.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (SspW st H Cs Vc s1))
    (w2 : WritesIn st s2 s3 (SspW st H Cs Vc s2)) : WritesIn st s1 s3 (SspW st H Cs Vc s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (SspW.ksb w1.1)

/-- A `K8.FootD` footprint is an `SspW` footprint. -/
theorem SspW.ofD {s s' : S} (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s') :
    WritesIn st s s' (SspW st H Cs Vc s) :=
  WritesIn.mono f fun _ hb => hb.elim Or.inl (fun h => Or.inr (Or.inl h))

/-- (gen 152) **The suspend's words**: `SspW` and the threads' `RUN_VCPU` words (`vcpu::cancel_run`). -/
def SusW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc : Set U64) (s0 : S) (b : U64) : Prop :=
  SspW st H Cs Vc s0 b ∨ ∃ y ∈ H.tcbs, b = wa y 3672#u64

theorem SusW.ksb {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : SusW st H Cs Vc s1 b) :
    SusW st H Cs Vc s0 b :=
  h.imp (SspW.ksb hk) id

theorem SusW.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (SusW st H Cs Vc s1))
    (w2 : WritesIn st s2 s3 (SusW st H Cs Vc s2)) : WritesIn st s1 s3 (SusW st H Cs Vc s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (SusW.ksb w1.1)

/-- (A64-S1A gen 28; gen 31: moved here from MdbArmVsW) **A `SusW` word is a `TkW` word** (MdbArmVsG). -/
theorem SusW.tk {s0 : S} {b : U64} (h : SusW st H Cs Vc s0 b) : TkW st H Cs Vc s0 b := by
  rcases h with (h | h | h) | ⟨y, hy, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨y, hy, 3672#u64, by simp, e⟩))

/-- (A64-S1A gen 31; the footprint half of `ofSusW`, moved) **A `SusW` footprint from a post-install state**: no table
word, every placed `VsR` word kept (MdbArmVsG's `ArmVsK.ofFoot` with `SusW.tk`), every `OS` word kept. -/
theorem ArmVsK.ofSusW {s0 s3 s' : S} {Ac3 : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R3 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s3) (hks : HeapKsOff H (L.ksb s0)) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (SusW st H Cs Vc s3)) :
    (∀ b, SusW st H Cs Vc s3 b → ¬ AsW (L.ksb s3) b) ∧ ArmVsK st H OS Vc s3 s' ∧ OSKeep st OS s3 s' := by
  obtain ⟨Q, Rq, q⟩ := h3.1
  have hSg := h3.2.2.2.2
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := by rw [R3.jv.ksb]; exact I.del.vr
  have hks3 : HeapKsOff H (L.ksb s3) := by rw [R3.jv.ksb]; exact hks
  have F : TabF st H Cs OS s3 := TabF.of hvr q R3.sys.ly.ksw hc0
  have k : OSKeep st OS s3 s' := OSKeep.of_in I.del.os w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | hd | hv) | ⟨y, hy, e⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q hb hd
    · exact I.del.vc.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)
  have hA : ∀ b, SusW st H Cs Vc s3 b → ¬ AsW (L.ksb s3) b := fun b hd => by
    rcases hd with (hd | hd | hv) | ⟨y, hy, e⟩
    · exact fun ha => K8.KW.notAsWE I.del.heap F hvr hks3 (fun _ he => he) (fun c hc => q.nodes c hc) hd ha
    · intro ha
      rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · exact F.tcb I.del.heap hy (K := 3576#u64) (by simp) ha e.symm
      · exact F.tcb I.del.heap hy (K := 3584#u64) (by simp) ha e.symm
      · exact F.node rfl hc (q.nodes c hc) (by rw [debug_val]; omega) ha e.symm
    · exact fun ha => hvr.vc b (Or.inr ha) hv
    · exact fun ha => F.tcb I.del.heap hy (K := 3672#u64) (by simp) ha e.symm
  exact ⟨hA, ArmVsK.ofFoot (Ko := ∅) I.del.heap q w (fun b hb => Or.inr (Or.inl (SusW.tk hb))) hA, k⟩

/-- (A64-S1A gen 31) `ArmVsK.ofSusW` at an `SspW` footprint (the keeping second step of `ArmQIAt.transZ`). -/
theorem ArmVsK.ofSspW {s0 s3 s' : S} {Ac3 : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R3 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s3) (hks : HeapKsOff H (L.ksb s0)) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (SspW st H Cs Vc s3)) : ArmVsK st H OS Vc s3 s' ∧ OSKeep st OS s3 s' :=
  (ArmVsK.ofSusW I R3 hks hc0 h3 (w.mono fun _ h => Or.inl h)).2

/-- (gen 152) **`ArmQIAt ∧ TabKeep` from a post-install state across a `SusW` footprint** (`ofSspW`'s body, the
`RUN_VCPU` words added: a TCB field from offset 224, so no `OS` word — `kw7_not_os` — and no table word — `TabF.tcb`). -/
theorem ArmQIAt.ofSusW {s0 s3 s' : S} {Ac3 Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R3 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s3) (hks : HeapKsOff H (L.ksb s0)) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (SusW st H Cs Vc s3)) (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s3 s' ∧ TabKeep st s3 s' := by
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := by rw [R3.jv.ksb]; exact I.del.vr
  obtain ⟨hA, hK, k⟩ := ArmVsK.ofSusW I R3 hks hc0 h3 w
  exact ArmQIAt.ofWK hvr w hA k hS hb hK.toVs

/-- **`ArmQIAt ∧ TabKeep` from a post-install state across an `SspW` footprint** (module docstring). -/
theorem ArmQIAt.ofSspW {s0 s3 s' : S} {Ac3 Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R3 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s3) (hks : HeapKsOff H (L.ksb s0)) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s3)
    (w : WritesIn st s3 s' (SspW st H Cs Vc s3)) (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s3 s' ∧ TabKeep st s3 s' :=
  ArmQIAt.ofSusW I R3 hks hc0 h3 (w.mono fun _ h => Or.inl h) hS hb

/-- **The tail's post** (module docstring). -/
def SspT (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s3 s : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧
    (SysL st H Cs OS ia ie s ∧ SymL st H Cs s) ∧ WritesIn st s3 s (SspW st H Cs Vc s3)

/-- **A `DM p` step with `p` live before is a `DM p'` step** (module docstring). -/
theorem DM.relabel {p p' : U64} {s s' : S} (d : DM st H Cs p s s') (hp : LiveQ st H Cs s p) :
    DM st H Cs p' s s' :=
  ⟨d.w, fun q _ hl => by
    by_cases e : q = p
    · subst e; exact hp
    · exact d.lv q e hl, d.idle, d.isc, d.vr, d.sym⟩

set_option maxHeartbeats 4000000 in
/-- **SetSchedParams' scheduler tail on `SspT`** (module docstring). -/
theorem tcs_tailQ {s3 : S} (a1 : A) (target mcp prio sc flags : U64)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3)
    (B3 : SysL st H Cs OS ia ie s3) (Y3 : SymL st H Cs s3) (ht : target ∈ H.tcbs)
    (hnt : ∀ k, H target = some k → ∃ x ∈ OS, NamesA (capA st s3 x) target k)
    (hna : ∀ y ∈ H.tcbs, L.actionW s3 ≠ y) (hidle : target ≠ L.idleW s3)
    (hprio : (flags &&& tcb.SCHED_UPDATE_PRIO) ≠ 0#u64 → prio.val < 256 ∧ (target = L.curW s3 →
      (L.mem s3 (inqA target) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s3 (scA target) ≠ 0#u64 ∧
        L.mem s3 (scA target) ∈ Ac))
    (hbnd : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 → sc ≠ 0#u64 → ∀ s4 : S,
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s4 →
      DMD st H Cs target s3 s4 → PFr st H.tcbs H.frame s3 s4 → (∀ y ∈ H.tcbs, L.actionW s4 ≠ y) →
      schedcontext.bind_tcb st ar s4 a1 sc target ⦃ r => SspT st H Cs OS Vc ia ie Ac s3 r.1 ⦄) :
    (do
      let i1 ← lift (flags &&& tcb.SCHED_UPDATE_MCP)
      let s3' ←
        if i1 != 0#u64
        then obj.Tcb.set_mcp st target s3 mcp
        else ok s3
      let i2 ← lift (flags &&& tcb.SCHED_UPDATE_PRIO)
      let s4 ←
        if i2 != 0#u64
        then sched.set_priority st s3' target prio
        else ok s3'
      let i3 ← lift (flags &&& tcb.SCHED_UPDATE_SC)
      if i3 != 0#u64
      then
        let b ← obj.Sc.is_null sc
        if b
        then
          let i4 ← obj.Tcb.sc st target s4
          let b1 ← obj.Sc.is_null i4
          if b1
          then ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s4, a1)
          else
            let s5 ← schedcontext.unbind_tcb st s4 i4
            ok (core.result.Result.Ok (), s5, a1)
        else
          let (s5, a2) ← schedcontext.bind_tcb st ar s4 a1 sc target
          ok (core.result.Result.Ok (), s5, a2)
      else ok (core.result.Result.Ok (), s4, a1)) ⦃ r => SspT st H Cs OS Vc ia ie Ac s3 r.2.1 ⦄ := by
  have hT := h3.1.choose_spec.choose_spec.tcbs
  have hta := hT target ht
  have h0 : H 0#u64 = none := B3.ly.h0
  have fin : ∀ x, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x →
      DMD st H Cs target s3 x → SspT st H Cs OS Vc ia ie Ac s3 x := fun x hx d =>
    ⟨hx, SysL.dfMDO hH hO h3 hSA hnt B3 d, SspW.ofD d.w⟩
  simp only [lift, Aeneas.Std.bind_ok]
  -- `MCP`
  refine WP.spec_bind (Pₘ := fun x => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x ∧
      DMD st H Cs target s3 x ∧ PFr st H.tcbs H.frame s3 x ∧ L.curW x = L.curW s3 ∧
      L.mem x (inqA target) = L.mem s3 (inqA target) ∧ (∀ y ∈ H.tcbs, L.actionW x ≠ y)) ?_ ?_
  · split
    · refine WP.spec_mono (obj.Tcb.set_mcp.wr s3 target mcp) fun s' e => ?_
      subst e
      obtain ⟨Q1, R1, h1'⟩ := h3.1
      have hN := h1'.nodes _ h1'.cur
      have ha := field_aligned (K := 3440#u64) hta (by simp) (by simp)
      have hb' := (plainW_all (K := 3440#u64) (v := mcp) h3 ht (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)).1
      have ea := act_wr_field (v := mcp) (K := 3440#u64) hN ht hta rfl (by simp) (by simp)
      refine ⟨hb', DMD.ofNone h3 h0 Y3 B3.vr ((writesIn_wr ha).mono fun b e => by
          subst e
          exact Or.inl (Or.inl ⟨target, ht, 3440#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩,
            rfl⟩))
        ((LvF.wrT (LvC.of_blk h3) ht (K0 := 3440#u64) (v := mcp) (by simp) (by simp) (j := 3440) (by simp)).junk
          (fun _ _ e => by obtain ⟨-, rfl⟩ := e; unfold LvO; omega) (fun _ _ e => False.elim e)
          (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)),
        PFr.of_fr (fr_field (K := 3440#u64) h1' h3.2.2.2.2 ht (by simp) (by simp) (by simp)) (Or.inl ea),
        cur_wr_field hN ht hta (by simp) (by simp), ?_, fun y hy => by rw [ea]; exact hna y hy⟩
      rw [inqA_eq, L.mem_wr_ne ha (field_aligned (K := 3592#u64) hta (by simp) (by simp))
        (fun e => field_ne (K1 := 3440#u64) (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
          (UScalar.eq_of_val_eq e))]
    · exact (WP.spec_ok _).2 ⟨h3, DMD.ofNone h3 h0 Y3 B3.vr (WritesIn.refl _ _) (LvF.refl _ _), PFr.refl _ _, rfl,
        rfl, hna⟩
  rintro s3' ⟨h3', d3', pf3', ec3', eq3', na3'⟩
  -- priority
  refine WP.spec_bind (Pₘ := fun x => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x ∧
      DMD st H Cs target s3 x ∧ PFr st H.tcbs H.frame s3 x ∧ (∀ y ∈ H.tcbs, L.actionW x ≠ y)) ?_ ?_
  · split
    · rename_i hf
      obtain ⟨hv, hc⟩ := hprio (by simpa using hf)
      have hcur : target = L.mem s3' (L.nodeAt s3' (L.cpu s3') layout.node.CUR_THREAD) → target = L.curW s3 :=
        fun e => e.trans ec3'
      refine WP.spec_mono (WP.spec_and (sched.set_priority.dmK target prio h3' ht h0 d3'.vr d3'.sym hv
        (fun e => by rw [eq3']; exact (hc (hcur e)).1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.2) na3')
        (sched.set_priority.blk s3' target prio h3' ht hv
        (fun e => by rw [eq3']; exact (hc (hcur e)).1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.2))) fun s4 hh => ?_
      obtain ⟨⟨h4, d4⟩, -, -, pf4⟩ := hh
      refine ⟨h4, d3'.trans d4.toDMD, pf3'.trans pf4, fun y hy => ?_⟩
      rcases pf4.act with e | e
      · rw [e]; exact na3' y hy
      · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hy)
    · exact (WP.spec_ok _).2 ⟨h3', d3', pf3', na3'⟩
  rintro s4 ⟨h4, d4, pf4, na4⟩
  -- the SC
  split
  · rename_i hfs
    have hfs' : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 := by simpa using hfs
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · step with obj.Tcb.sc.spec as ⟨i4, ei4⟩
      step with obj.Sc.is_null.spec as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 (fin s4 h4 d4)
      · rename_i hb1
        have hi0 : i4 ≠ 0#u64 := fun e => hb1 (by rw [eb1, e]; rfl)
        obtain ⟨hiS, hit, -⟩ := h4.2.2.1.2.2.bound target ht (by rw [← ei4]; exact hi0)
        rw [← ei4] at hiS hit
        have hT4 := h4.1.choose_spec.choose_spec.tcbs
        refine WP.spec_bind (schedcontext.unbind_tcb.dm i4 h4 h0 hiS hi0 (fun _ => by rw [hit]; exact na4 target ht)
          (fun _ => by rw [hit, pf4.idle]; exact fun e => hidle e.symm) d4.vr d4.sym) fun s5 hh => ?_
        have hl : LiveQ st H Cs s4 i4 :=
          LiveQ.sc hiS (Or.inl (by rw [hit]; exact ne0_of_heap h0 ht))
        exact (WP.spec_ok _).2 (fin s5 hh.1 (d4.trans (hh.2.relabel hl).toDMD))
    · rename_i hb
      have hsc0 : sc ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      refine WP.spec_bind (hbnd hfs' hsc0 s4 h4 d4 pf4 na4) fun r hr => ?_
      obtain ⟨s5, a2⟩ := r
      exact (WP.spec_ok _).2 hr
  · exact (WP.spec_ok _).2 (fin s4 h4 d4)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
