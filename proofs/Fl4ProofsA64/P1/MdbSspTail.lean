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
import Fl4ProofsA64.P1.RunVcpuKeep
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

/-- (W23) **The VCPU `OWNER_CPU` words**: all `migrate_tcb` writes of a VCPU (MdbSspMig's `symV`). -/
def VcOwnW (Vc : Set U64) (b : U64) : Prop := ∃ v ∈ Vc, b = wa v vcpu.OWNER_CPU

theorem VcOwnW.vcW {Vc : Set U64} {b : U64} (h : VcOwnW Vc b) : VcW Vc b := by
  obtain ⟨v, hv, rfl⟩ := h
  exact vcw_of hv (by simp [vcpu.OWNER_CPU]) (by simp [vcpu.OWNER_CPU])

/-- (W23) **The tail's words, narrow**: `SspW` with the VCPU words cut down to the `OWNER_CPU` word. -/
def SspWO (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc : Set U64) (s0 : S) (b : U64) : Prop :=
  K8.KW st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 b ∨ DbgW st H.tcbs Cs s0 b ∨ VcOwnW Vc b

theorem SspWO.ksb {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0) (h : SspWO st H Cs Vc s1 b) :
    SspWO st H Cs Vc s0 b :=
  h.imp (K8.KW.ksb hk) (Or.imp_left (DbgW.ksb hk))

theorem SspWO.trans {s1 s2 s3 : S} (w1 : WritesIn st s1 s2 (SspWO st H Cs Vc s1))
    (w2 : WritesIn st s2 s3 (SspWO st H Cs Vc s2)) : WritesIn st s1 s3 (SspWO st H Cs Vc s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (SspWO.ksb w1.1)

/-- A `K8.FootD` footprint is an `SspWO` footprint. -/
theorem SspWO.ofD {s s' : S} (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s') :
    WritesIn st s s' (SspWO st H Cs Vc s) :=
  WritesIn.mono f fun _ hb => hb.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem SspWO.toW {s : S} {b : U64} (h : SspWO st H Cs Vc s b) : SspW st H Cs Vc s b :=
  h.imp id (Or.imp id VcOwnW.vcW)

/-- (W23) **The words `VcTy` reads, kept** (`VKeep` with the VCPU words but `OWNER_CPU`, which `VcObj` never reads). -/
structure VKeepO (st : machine.Store S) [L : LawfulStore st] (T Vc : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  vc : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o.val ≠ 8 → L.mem s' (wa v o) = L.mem s (wa v o)
  bnd : ∀ t ∈ T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  run : ∀ t ∈ T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)
  cap : ∀ t ∈ T, obj.Slot.cap st (sbWordA t) s' = obj.Slot.cap st (sbWordA t) s ∨
    obj.Slot.cap st (sbWordA t) s' = ok .Null

/-- (W23) **`VcTy` along a `VKeepO` step** (`VcTy.keep`'s proof). -/
theorem VcTy.keepO {s s' : S} (h : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (k : VKeepO st H.tcbs Vc s s') : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s' := by
  refine { obj := fun v hv => ?_, bnd := fun t ht => ?_, run := fun t ht => ?_,
           usr := fun b hb => (h.usr b hb).ksb k.ksb, buf := fun t ht hne => ?_,
           ks := fun b hb o ho => by rw [k.ksb]; exact h.ks b hb o ho }
  · have o := h.obj v hv
    unfold VcObj at o ⊢
    rw [k.vc v hv vcpu.TCB (by simp [vcpu.TCB]) (by simp [vcpu.TCB]) (by simp [vcpu.TCB]),
      k.vc v hv vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])]
    exact o
  · rw [k.bnd t ht]; exact h.bnd t ht
  · rw [k.run t ht]; exact h.run t ht
  · have hne0 : L.mem s (runVcpuA t) ≠ 0#u64 := by rwa [k.run t ht] at hne
    have hvc : L.mem s (runVcpuA t) ∈ Vc := (h.run t ht).resolve_left hne0
    rcases k.cap t ht with hc | hc
    · exact RunBuf.of_eq (h.buf t ht hne0) hc (k.run t ht)
        (k.vc _ hvc vcpu.RUN_OFFSET (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET]))
    · intro ptr size rights dev x1 x2 x3 x4 bits sz e1
      rw [hc] at e1
      cases okinj e1

set_option maxHeartbeats 4000000 in
/-- (W23) **An `SspWO` footprint keeps the `VcTy` words** (`VKeep.ofDmW`'s proof over the narrow footprint). -/
theorem VKeepO.ofSspWO {s s' : S} (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (w : WritesIn st s s' (SspWO st H Cs Vc s)) : VKeepO st H.tcbs Vc s s' := by
  obtain ⟨Q, R, q⟩ := h.1
  have hob := h.2.2.1.1
  have hsub := h.2.2.2.2.sub
  have hE' : ∀ e ∈ EH H, H e = some .ep ∨ H e = some .ntfn := fun _ he => he
  have o8 : vcpu.OWNER_CPU.val = 8 := by simp [vcpu.OWNER_CPU]
  have wval : ∀ v o : U64, v ∈ Vc → o.val < 4096 → (wa v o).val = v.val + o.val := fun v o hv' ho => by
    have h1 := hV.fit v hv'
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have lk : ∀ t ∈ H.tcbs, ∀ K' : U64, (K'.val = 3664 ∨ K'.val = 3672) →
      L.mem s' (wa t K') = L.mem s (wa t K') := fun t ht K' hK => by
    have hn' := lnk_not_kw8 (Scs := H.scs) (Es := EH H) q hob hsub hE' ht hK
    refine WritesIn.mem_eq w (field_aligned (q.tcbs t ht) (by omega) (by omega)) fun hF => ?_
    rcases hF with hk | hd | ⟨v, hv', e⟩
    · exact hn'.1 hk
    · exact hn'.2 hd
    · have hΩ := (hv.w (VcOwnW.vcW ⟨v, hv', rfl⟩)).2.1
      exact out_ne_field (q.omega _ hΩ) ht (q.tcbs t ht) (K := K') (by omega) (by rw [e])
  have cw : ∀ y ∈ OS, ∀ b, W7.CapW H.tcbs H.omega H.frame b → y.val ≤ b.val → b.val < y.val + 32 → Aligned b →
      L.mem s' b = L.mem s b := fun y hy b hb h1 h2 hal =>
    WritesIn.mem_eq w hal fun hF => by
      rcases hF with hk | hd | ⟨v, hv', e⟩
      · exact kw7_not_os (Es := EH H) q hsub hA hE' hy hb h1 h2 (K8.KW.to7 hk)
      · exact dbg_not_capw q hb hd
      · exact hV.os b (by rw [e]; exact VcOwnW.vcW ⟨v, hv', rfl⟩) ⟨y, hy, h1, h2⟩
  refine { ksb := w.1, vc := fun v hv' o ho h8 ho8 => ?_, bnd := fun t ht => lk t ht _ (Or.inl (by simp)),
           run := fun t ht => lk t ht 3672#u64 (Or.inr (by simp)), cap := fun t ht => Or.inl ?_ }
  · obtain ⟨hal, hΩ, hS⟩ := hv.w (vcw_of hv' ho h8)
    have hn' := vcw_not_kw8 (Scs := H.scs) (Es := EH H) q hV hE' ⟨hΩ, hS⟩ (vcw_of hv' ho h8)
    refine WritesIn.mem_eq w hal fun hF => ?_
    rcases hF with hk | hd | ⟨v2, hv2, e⟩
    · exact hn'.1 hk
    · exact hn'.2 hd
    · have e' := congrArg UScalar.val e
      rw [wval v o hv' ho, wval v2 _ hv2 (by omega), o8] at e'
      by_cases hvv : v = v2
      · subst hvv; omega
      · have hd := hV.disj v hv' v2 hv2 hvv
        omega
  · have hy := hV.bcov t ht
    obtain ⟨v8, -, -⟩ := vals hO hy
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, cw _ hy _ (hO.cw0 hy) (by omega) (by omega) (hO.al0 hy),
      cw _ hy _ (hO.cw hy (k := 8#u64) (by simp) (by simp)) (by omega) (by omega)
        (hO.al hy (k := 8#u64) (by simp) (by simp))]

/-- **The tail's post** (module docstring). -/
def SspT (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s3 s : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧
    (SysL st H Cs OS ia ie s ∧ SymL st H Cs s) ∧ WritesIn st s3 s (SspW st H Cs Vc s3)

/-- (W23) **The tail's post over the narrow footprint** (`SspT` with `SspWO`). -/
def SspTO (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s3 s : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧
    (SysL st H Cs OS ia ie s ∧ SymL st H Cs s) ∧ WritesIn st s3 s (SspWO st H Cs Vc s3)

/-- **A `DM p` step with `p` live before is a `DM p'` step** (module docstring). -/
theorem DM.relabel {p p' : U64} {s s' : S} (d : DM st H Cs p s s') (hp : LiveQ st H Cs s p) :
    DM st H Cs p' s s' :=
  ⟨d.w, fun q _ hl => by
    by_cases e : q = p
    · subst e; exact hp
    · exact d.lv q e hl, d.idle, d.isc, d.vr, d.sym⟩

/-- (W23) **The tail's post over a footprint family `Wf`** (`SspT` is `Wf := SspW …`, `SspTO` is `Wf := SspWO …`). -/
def SspTG (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64)
    (Wf : S → U64 → Prop) (s3 s : S) : Prop :=
  BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧
    (SysL st H Cs OS ia ie s ∧ SymL st H Cs s) ∧ WritesIn st s3 s (Wf s3)

/-- **`unbind_tcb` keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem schedcontext.unbind_tcb.rvst (s : S) (sc : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hsc : sc ∈ H.scs) :
    schedcontext.unbind_tcb st s sc ⦃ s' => RvSt st H.tcbs s s' ⦄ := by
  unfold schedcontext.unbind_tcb
  step with obj.Sc.tcb.spec as ⟨t, et⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · exact (WP.spec_ok _).2 (RvSt.refl _)
  rename_i hb
  have ht0 : t ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  have htT : t ∈ H.tcbs := by rw [et]; exact h.2.2.1.2.2.yt.1 sc hsc (by rw [← et]; exact ht0)
  step with sched.cur_thread.spec as ⟨t1, _⟩
  step with tcb_eq.blk as ⟨b1, _⟩
  obtain ⟨⟨Q, R, h0⟩, hB, hX, -, hSg⟩ := h
  refine WP.spec_bind (Pₘ := fun s1 => (∃ Q1 R1, SchedQueuesInv st H.tcbs Cs H.omega H s1 Q1 R1) ∧
      BoundInv st H.tcbs Ac s1 ∧ Fr st H.tcbs H.frame s s1 ∧ RvSt st H.tcbs s s1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (sched.reschedule_required.schX (Sg := H.frame) s Q R h0 hB hSg) (WP.spec_and
        (sched.reschedule_required.fldX s Q R h0 hB hSg (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
        (sched.reschedule_required.fldX s Q R h0 hB hSg (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
      rintro s1 ⟨⟨hq, hB1, f1, -⟩, fa, fb⟩
      exact ⟨hq, hB1, f1, fun y hy => ⟨by rw [stA_eq]; exact fa y hy, fb y hy⟩⟩
    · exact (WP.spec_ok _).2 ⟨⟨Q, R, h0⟩, hB, Fr.refl _ _, RvSt.refl _⟩
  rintro s1 ⟨⟨Q1, R1, h1⟩, hB1, f1, rv1⟩
  have hSg1 := hSg.fr f1
  have hc1 := h1.aff t htT
  have hp1 := h1.prio t htT
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch (Sg := H.frame) s1 t Q1 R1 h1 hB1 hSg1 htT)
    (sched.dequeue.foot s1 t _ h1.tcbs htT hp1 (h1.nodes _ hc1) (h1.nodes _ h1.cur) ((h1.ready _ hc1).1.rel _ hp1)
      (h1.queued t htT).1)) ?_
  rintro s2 ⟨⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, -, -⟩, hw2, -⟩
  have hW1 : ∀ w ∈ Q1 (L.mem s1 (affA t)) (L.mem s1 (prioA t)), w ∈ H.tcbs := fun w hw => h1.memT hc1 hp1 hw
  have rv2 : RvSt st H.tcbs s1 s2 := fun y hy => ⟨by
      rw [stA_eq]; exact field_qfoot h1.tcbs hW1 (h1.nodes _ hc1) (h1.nodes _ h1.cur) htT hw2 hy (by simp) (by simp)
        (by simp) (fun _ => by simp),
    field_qfoot h1.tcbs hW1 (h1.nodes _ hc1) (h1.nodes _ h1.cur) htT hw2 hy (K := 3672#u64) (by simp) (by simp)
      (by simp) (fun _ => by simp)⟩
  have hSg2 := hSg1.fr f2
  have hc2 := h2.aff t htT
  refine WP.spec_bind (WP.spec_and (sched.release_remove.sch (Sg := H.frame) s2 t Q2 R2 h2 hB2 hSg2 htT)
    (sched.release_remove.foot s2 t _ h2.tcbs htT (h2.nodes _ hc2) (h2.nodes _ h2.cur) (h2.release _ hc2)
      (h2.released t htT).1)) ?_
  rintro s3 ⟨⟨⟨⟨Q3, R3, h3⟩, -, f3⟩, -, -, -⟩, hw3, -⟩
  have hW2 : ∀ w ∈ R2 (L.mem s2 (affA t)), w ∈ H.tcbs := fun w hw => h2.memTR hc2 hw
  have rv3 : RvSt st H.tcbs s2 s3 := fun y hy => ⟨by
      rw [stA_eq]; exact field_qfoot h2.tcbs hW2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) htT hw3 hy (by simp) (by simp)
        (by simp) (fun _ => by simp),
    field_qfoot h2.tcbs hW2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) htT hw3 hy (K := 3672#u64) (by simp) (by simp)
      (by simp) (fun _ => by simp)⟩
  have hX3 := ((hX.fr f1).fr f2).fr f3
  have hSg3 := hSg2.fr f3
  refine WP.spec_bind (obj.Tcb.set_sc.wr s3 t 0#u64) fun s4 e4 => ?_
  subst e4
  refine WP.spec_mono (obj.Sc.set_tcb.wr _ sc 0#u64) fun s5 e5 => ?_
  subst e5
  have rv4 : RvSt st H.tcbs s3 (L.wr s3 (scA t) 0#u64) := by
    rw [scA_eq]; exact RvSt.wr_field h3.tcbs htT (by simp) (by simp) (by simp) (by simp)
  exact (((rv1.trans rv2).trans rv3).trans rv4).trans (RvSt.wr_out (Cs := Cs) h3.tcbs
    ((h3.omega _ (hSg3.sub _ (hX3.1.fixW sc hsc).1)).ksb (L.ksb_wr _ _ _)))

/-- (W23) **SetSchedParams' scheduler-tail program** (the program of `tcs_tailQ`, named once so that its siblings share the statement). -/
def tcsTailProg (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (s3 : S) (a1 : A)
    (target mcp prio sc flags : U64) : Result (core.result.Result Unit error.Exc × S × A) :=
  do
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
    else ok (core.result.Result.Ok (), s4, a1)

set_option maxHeartbeats 4000000 in
/-- (W23) **`tcs_tailQ` over any footprint family `Wf`** (the `K8` footprints inject into it, the bind step supplies it), with
the tail's result `Ok ()` and any state predicate `E` carried step by step: `emcp`, `eprio`, `eunb` get the step's own run and
what the walk knows there; the bind step (`hbnd`) supplies its own preservation. -/
theorem tcs_tailQGR (E : S → Prop) (Wf : S → U64 → Prop)
    (hofD : ∀ x y : S, K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) x y → WritesIn st x y (Wf x)) {s3 : S} (a1 : A) (target mcp prio sc flags : U64)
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
      schedcontext.bind_tcb st ar s4 a1 sc target ⦃ r => SspTG st H Cs OS ia ie Ac Wf s3 r.1 ∧ (E s4 → E r.1) ⦄)
    (emcp : ∀ x y : S, E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → obj.Tcb.set_mcp st target x mcp = ok y → E y)
    (eprio : ∀ x y : S, E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → prio.val < 256 →
      (target = L.curW x → (L.mem x (inqA target) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA target) ≠ 0#u64 ∧
        L.mem x (scA target) ∈ Ac) → (∀ z ∈ H.tcbs, L.actionW x ≠ z) → sched.set_priority st x target prio = ok y → E y)
    (eunb : ∀ (x y : S) (c : U64), E x → BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x → c ∈ H.scs → c ≠ 0#u64 → L.mem x (scTcbA c) = target →
      (∀ z ∈ H.tcbs, L.actionW x ≠ z) → L.idleW x ≠ target → schedcontext.unbind_tcb st x c = ok y → E y) :
    tcsTailProg st ar s3 a1 target mcp prio sc flags ⦃ r =>
      SspTG st H Cs OS ia ie Ac Wf s3 r.2.1 ∧ r.1 = core.result.Result.Ok () ∧ (E s3 → E r.2.1) ⦄ := by
  unfold tcsTailProg
  have hT := h3.1.choose_spec.choose_spec.tcbs
  have hta := hT target ht
  have h0 : H 0#u64 = none := B3.ly.h0
  have fin : ∀ x, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x →
      DMD st H Cs target s3 x → SspTG st H Cs OS ia ie Ac Wf s3 x := fun x hx d =>
    ⟨hx, SysL.dfMDO hH hO h3 hSA hnt B3 d, hofD _ _ d.w⟩
  simp only [lift, Aeneas.Std.bind_ok]
  -- `MCP`
  refine WP.spec_bind (Pₘ := fun x => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x ∧
      DMD st H Cs target s3 x ∧ PFr st H.tcbs H.frame s3 x ∧ L.curW x = L.curW s3 ∧
      L.mem x (inqA target) = L.mem s3 (inqA target) ∧ (∀ y ∈ H.tcbs, L.actionW x ≠ y) ∧ (E s3 → E x)) ?_ ?_
  · split
    · refine WP.spec_mono (spec_eqv (obj.Tcb.set_mcp.wr s3 target mcp)) fun s' ⟨run, e⟩ => ?_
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
        cur_wr_field hN ht hta (by simp) (by simp), ?_, fun y hy => by rw [ea]; exact hna y hy,
        fun h => emcp _ _ h h3 run⟩
      rw [inqA_eq, L.mem_wr_ne ha (field_aligned (K := 3592#u64) hta (by simp) (by simp))
        (fun e => field_ne (K1 := 3440#u64) (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
          (UScalar.eq_of_val_eq e))]
    · exact (WP.spec_ok _).2 ⟨h3, DMD.ofNone h3 h0 Y3 B3.vr (WritesIn.refl _ _) (LvF.refl _ _), PFr.refl _ _, rfl,
        rfl, hna, id⟩
  rintro s3' ⟨h3', d3', pf3', ec3', eq3', na3', e3'⟩
  -- priority
  refine WP.spec_bind (Pₘ := fun x => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x ∧
      DMD st H Cs target s3 x ∧ PFr st H.tcbs H.frame s3 x ∧ (∀ y ∈ H.tcbs, L.actionW x ≠ y) ∧
      (E s3 → E x)) ?_ ?_
  · split
    · rename_i hf
      obtain ⟨hv, hc⟩ := hprio (by simpa using hf)
      have hcur : target = L.mem s3' (L.nodeAt s3' (L.cpu s3') layout.node.CUR_THREAD) → target = L.curW s3 :=
        fun e => e.trans ec3'
      refine WP.spec_mono (spec_eqv (WP.spec_and (sched.set_priority.dmK target prio h3' ht h0 d3'.vr d3'.sym hv
        (fun e => by rw [eq3']; exact (hc (hcur e)).1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.2) na3')
        (sched.set_priority.blk s3' target prio h3' ht hv
        (fun e => by rw [eq3']; exact (hc (hcur e)).1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.1)
        (fun e => by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.2))))
        fun s4 ⟨run, hh⟩ => ?_
      obtain ⟨⟨h4, d4⟩, -, -, pf4⟩ := hh
      refine ⟨h4, d3'.trans d4.toDMD, pf3'.trans pf4, fun y hy => ?_,
        fun h => eprio _ _ (e3' h) h3' hv (fun e => ⟨by rw [eq3']; exact (hc (hcur e)).1,
          by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.1, by rw [pf3'.sc target ht]; exact (hc (hcur e)).2.2⟩)
          na3' run⟩
      rcases pf4.act with e | e
      · rw [e]; exact na3' y hy
      · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hy)
    · exact (WP.spec_ok _).2 ⟨h3', d3', pf3', na3', e3'⟩
  rintro s4 ⟨h4, d4, pf4, na4, e4⟩
  -- the SC
  split
  · rename_i hfs
    have hfs' : (flags &&& tcb.SCHED_UPDATE_SC) ≠ 0#u64 := by simpa using hfs
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · step with obj.Tcb.sc.spec as ⟨i4, ei4⟩
      step with obj.Sc.is_null.spec as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 ⟨fin s4 h4 d4, rfl, e4⟩
      · rename_i hb1
        have hi0 : i4 ≠ 0#u64 := fun e => hb1 (by rw [eb1, e]; rfl)
        obtain ⟨hiS, hit, -⟩ := h4.2.2.1.2.2.bound target ht (by rw [← ei4]; exact hi0)
        rw [← ei4] at hiS hit
        have hT4 := h4.1.choose_spec.choose_spec.tcbs
        refine WP.spec_bind (spec_eqv (schedcontext.unbind_tcb.dm i4 h4 h0 hiS hi0
          (fun _ => by rw [hit]; exact na4 target ht)
          (fun _ => by rw [hit, pf4.idle]; exact fun e => hidle e.symm) d4.vr d4.sym)) fun s5 ⟨run, hh⟩ => ?_
        have hl : LiveQ st H Cs s4 i4 :=
          LiveQ.sc hiS (Or.inl (by rw [hit]; exact ne0_of_heap h0 ht))
        exact (WP.spec_ok _).2 ⟨fin s5 hh.1 (d4.trans (hh.2.relabel hl).toDMD), rfl,
          fun h => eunb _ _ _ (e4 h) h4 hiS hi0 hit (na4) (by rw [pf4.idle]; exact fun e => hidle e.symm) run⟩
    · rename_i hb
      have hsc0 : sc ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
      refine WP.spec_bind (hbnd hfs' hsc0 s4 h4 d4 pf4 na4) fun r hr => ?_
      obtain ⟨s5, a2⟩ := r
      exact (WP.spec_ok _).2 ⟨hr.1, rfl, fun e => hr.2 (e4 e)⟩
  · exact (WP.spec_ok _).2 ⟨fin s4 h4 d4, rfl, e4⟩

set_option maxHeartbeats 4000000 in
/-- (W23) **`tcs_tailQ` over any footprint family `Wf`** (the `K8` footprints inject into it, the bind step supplies it). -/
theorem tcs_tailQG (Wf : S → U64 → Prop)
    (hofD : ∀ x y : S, K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) x y → WritesIn st x y (Wf x)) {s3 : S} (a1 : A) (target mcp prio sc flags : U64)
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
      schedcontext.bind_tcb st ar s4 a1 sc target ⦃ r => SspTG st H Cs OS ia ie Ac Wf s3 r.1 ⦄) :
    tcsTailProg st ar s3 a1 target mcp prio sc flags ⦃ r =>
      SspTG st H Cs OS ia ie Ac Wf s3 r.2.1 ⦄ :=
  WP.spec_mono (tcs_tailQGR (fun _ => True) Wf hofD a1 target mcp prio sc flags hH hO hSA h3 B3 Y3 ht hnt hna hidle hprio
    (fun f g s4 h d p n => WP.spec_mono (hbnd f g s4 h d p n) fun _ r => ⟨r, fun _ => True.intro⟩)
    (fun _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ => True.intro) (fun _ _ _ _ _ _ _ _ _ _ _ => True.intro))
    fun _ r => r.1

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
      else ok (core.result.Result.Ok (), s4, a1)) ⦃ r => SspT st H Cs OS Vc ia ie Ac s3 r.2.1 ⦄ :=
  tcs_tailQG (SspW st H Cs Vc) (fun _ _ f => SspW.ofD f) a1 target mcp prio sc flags hH hO hSA h3 B3 Y3 ht hnt hna hidle hprio hbnd

/-- (W23) **SetSchedParams' scheduler tail on `SspTO`**: `tcs_tailQ` over the narrow footprint `SspWO`. -/
theorem tcs_tailQO {s3 : S} (a1 : A) (target mcp prio sc flags : U64)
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
      schedcontext.bind_tcb st ar s4 a1 sc target ⦃ r => SspTO st H Cs OS Vc ia ie Ac s3 r.1 ⦄) :
    tcsTailProg st ar s3 a1 target mcp prio sc flags ⦃ r => SspTO st H Cs OS Vc ia ie Ac s3 r.2.1 ⦄ :=
  tcs_tailQG (SspWO st H Cs Vc) (fun _ _ f => SspWO.ofD f) a1 target mcp prio sc flags hH hO hSA h3 B3 Y3 ht hnt hna hidle hprio hbnd

end ST
end R
end W7

end

end Fl4ProofsA64.P1
