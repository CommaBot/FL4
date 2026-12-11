/-
P1 (aarch64, gen 149): **SetSchedParams' SC bind on `SysL ∧ SymL`** (gen-149 ruling, item 1: the run VCPU's
`OWNER_CPU` word in the write frame — no `runVcpuA target = 0` — and the two-object liveness lemma, no new field).

* **`DMV H Cs Vc p q`** (record): MdbDfM's `DMD` over MdbSspTail's `SspW` footprint (the `K8` words with the heap's
  endpoints, the debug-list words and the VCPU words `VcW Vc`), liveness monotone off **two** objects `p`, `q`.
  `DMD.toV`, `DMV.trans`, `DMV.thenD`.
* **`SysL.dfMDOV`**: MdbDfM's `SysL.dfMDO` for a `DMV p q` step, `p` and `q` named by `OS` slots: the `OS` words by
  `VcOK.os` for the VCPU words, `UtZeroA` by `HW.off` at the decode's `Vc` (a VCPU word is an `Ω` word), the
  `IPC_BUFFER` words (a VCPU word is no TCB field).
* (gen 152) **`DMR`** (`DMV` over MdbSspTail's `SusW`: the threads' `RUN_VCPU` words added), `DMV.toR`,
  `DMR.trans`, **`SysL.dfMDR`** (the body of `SysL.dfMDOV`, moved and extended; `dfMDOV` its projection, statement
  unchanged) — for TCB Suspend / ReadRegisters' `vcpu::cancel_run` (MdbSusQ).
* **`LvK.of_migV`**, **`DonK.of_migV`**: MdbLiveR's `LvK.of_mig` / `DonK.of_mig` over `migrate_tcb`'s frame with the
  `OWNER_CPU` word (an `Ω` word off `Sg`: no TCB field, node word or liveness word).
* **`schedcontext.bind_tcb.dmv`**: `bind_tcb sc t` is a `DMV t sc` step with `BlkOK` at its end — QueueScBindV's
  `bind_tcb.blkF_fV` walk for `BlkOK`; the two writes (`t`'s `SC` field, `sc`'s `TCB` word: MdbLiveF's `LvF.wrT` /
  `wrC`), `migrate_tcb` by MdbSspMig's `symV` (the debug lists, the frame with the `OWNER_CPU` word), the endpoint
  states by `ep_keptX` (no endpoint word is an `Ω` word), liveness by `LvM.ofNzX` off `{t, sc}`, null and the
  objects live before; then the sporadic check (`DMD.ofNone`, MdbLiveN's `LvF.of_wi`), `resume` (MdbSigL's
  `resume.dmd`), `enqueue` / `reschedule_required` (`DMD.ofNone` over QueueFoot8's `K8` footprints).

Named premises: none. Case facts: none new (the target's run VCPU is a `Vc` VCPU: `VcTy.run`, `VcTy.obj`).
-/
import Fl4ProofsA64.P1.MdbSspMig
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
variable {A : Type _} {ar : machine.Arch A}

/-- **A liveness-dropping step over the tail's words, monotone off two objects** (module docstring). -/
structure DMV (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc : Set U64) (p q : U64) (s s' : S) :
    Prop where
  w : WritesIn st s s' (SspW st H Cs Vc s)
  lv : ∀ x, x ≠ p → x ≠ q → LiveQ st H Cs s' x → LiveQ st H Cs s x
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'
  wo : WritesIn st s s' (SspWO st H Cs Vc s)

theorem DMD.toV {p q : U64} {s s' : S} (d : DMD st H Cs p s s') : DMV st H Cs Vc p q s s' :=
  { w := SspW.ofD d.w, lv := fun x hp _ hl => d.lv x hp hl, idle := d.idle, isc := d.isc, vr := d.vr, sym := d.sym,
    wo := SspWO.ofD d.w }

theorem DMV.trans {p q : U64} {s1 s2 s3 : S} (d1 : DMV st H Cs Vc p q s1 s2) (d2 : DMV st H Cs Vc p q s2 s3) :
    DMV st H Cs Vc p q s1 s3 :=
  { w := SspW.trans d1.w d2.w, lv := fun x hp hq hl => d1.lv x hp hq (d2.lv x hp hq hl),
    idle := d2.idle.trans d1.idle, isc := d2.isc.trans d1.isc, vr := d2.vr, sym := d2.sym,
    wo := SspWO.trans d1.wo d2.wo }

theorem DMV.thenD {p q : U64} {s1 s2 s3 : S} (d1 : DMV st H Cs Vc p q s1 s2) (d2 : DMD st H Cs p s2 s3) :
    DMV st H Cs Vc p q s1 s3 :=
  d1.trans d2.toV

/-- (gen 152) **`DMV` over MdbSspTail's `SusW`** (the threads' `RUN_VCPU` words added: `vcpu::cancel_run`). -/
structure DMR (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc : Set U64) (p q : U64) (s s' : S) :
    Prop where
  w : WritesIn st s s' (SusW st H Cs Vc s)
  lv : ∀ x, x ≠ p → x ≠ q → LiveQ st H Cs s' x → LiveQ st H Cs s x
  idle : L.idleW s' = L.idleW s
  isc : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s))
  vr : ValidReplies st H s'
  sym : SymL st H Cs s'

theorem DMV.toR {p q : U64} {s s' : S} (d : DMV st H Cs Vc p q s s') : DMR st H Cs Vc p q s s' :=
  ⟨d.w.mono fun _ h => Or.inl h, d.lv, d.idle, d.isc, d.vr, d.sym⟩

theorem DMR.trans {p q : U64} {s1 s2 s3 : S} (d1 : DMR st H Cs Vc p q s1 s2) (d2 : DMR st H Cs Vc p q s2 s3) :
    DMR st H Cs Vc p q s1 s3 :=
  ⟨SusW.trans d1.w d2.w, fun x hp hq hl => d1.lv x hp hq (d2.lv x hp hq hl), d2.idle.trans d1.idle,
    d2.isc.trans d1.isc, d2.vr, d2.sym⟩

set_option maxHeartbeats 1000000 in
/-- (gen 152) **A `DMR p q` step keeps `SysL ∧ SymL`** (`dfMDOV`'s body, moved; the `RUN_VCPU` words: TCB fields
from offset 224, off the `OS` slots, `HW` words, no `IPC_BUFFER` word). -/
theorem SysL.dfMDR {p q : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hVc : ∀ b, VcW Vc b → b ∈ H.omega)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS)
    (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (hq : ∀ k, H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (B : SysL st H Cs OS ia ie s) (d : DMR st H Cs Vc p q s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q0⟩ := h.1
  have hSg := h.2.2.2.2
  have k : OSKeep st OS s s' := OSKeep.of_in hO d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | hd | hv) | ⟨y, hy, e⟩
    · exact kw7_not_os (Es := EH H) q0 hSg.sub hSA (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q0 hb hd
    · exact hV.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q0 hSg.sub hSA (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)
  obtain ⟨⟨⟨hS, hR, hVu, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := Vc) (Ub := ∅) hH hVu hK q0 hVc (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hVu k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (by
        rcases hw with (hk | hd | hv) | ⟨y, hy, e⟩
        · exact kw8_hw hk
        · exact dbgw_hw hd
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hVc _ hv))))
        · exact Or.inl ⟨y, hy, 3672#u64, by simp, e⟩) y0 hy0 p b i hc) u,
      CoverA.keepO hC k d.w.1⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  have ib : IbK st H.tcbs s s' := IbK.of_w q0.tcbs d.w fun y hy hb => by
    rcases hb with (hk | hd | hv) | ⟨y', hy', e⟩
    · exact ib_not_blkX h hy (Or.inl hk)
    · exact ib_not_blkX h hy (Or.inr hd)
    · exact out_ne_field (K := 3512#u64) (q0.omega _ (hVc _ hv)) hy (q0.tcbs y hy) (by simp) rfl
    · exact field_ne (K1 := 3512#u64) (K2 := 3672#u64) (q0.tcbs y hy) (q0.tcbs y' hy') (by simp) (by simp)
        (fun _ => by simp) e
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun x k' hx hl _ => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k), FrOff.ks d.w.1 (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, B.ipc.keep ib⟩, d.sym⟩
  by_cases e : x = p
  · subst e
    obtain ⟨y, hy, hn⟩ := hp k' hx
    exact Or.inr ⟨y, hy, by rw [k.capA hy]; exact hn⟩
  by_cases e' : x = q
  · subst e'
    obtain ⟨y, hy, hn⟩ := hq k' hx
    exact Or.inr ⟨y, hy, by rw [k.capA hy]; exact hn⟩
  · exact Or.inl ⟨hx, d.lv x e e' hl⟩

set_option maxHeartbeats 1000000 in
/-- **A `DMV p q` step keeps `SysL ∧ SymL`** (module docstring). -/
theorem SysL.dfMDOV {p q : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hVc : ∀ b, VcW Vc b → b ∈ H.omega)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hSA : ScApart H.scs H.scBits OS)
    (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (hq : ∀ k, H q = some k → ∃ x ∈ OS, NamesA (capA st s x) q k)
    (B : SysL st H Cs OS ia ie s) (d : DMV st H Cs Vc p q s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfMDR hH hO hV hVc hB hSA hp hq B d.toR

section mig
variable {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}

/-- **`LvK` across `migrate_tcb`'s frame with the `OWNER_CPU` word** (MdbLiveR's `LvK.of_mig`). -/
theorem LvK.of_migV {s s' : S} {t rv : U64} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (ht : t ∈ T)
    (ho : rv ≠ 0#u64 → ownA rv ∈ Ω ∧ ownA rv ∉ Sg)
    (w : WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b ∨ (rv ≠ 0#u64 ∧ b = ownA rv)))
    (K : DbgK st T Cs t s s') : LvK st T Cs Rp Scs Nt (fun q => q = t ∨ DbgIT st T Cs s q) s s' := by
  have hta := C.tcb t ht
  have kS : ∀ b ∈ Sg, L.mem s' b = L.mem s b := fun b hb => w.mem_eq (C.om b (C.sub b hb)).1 (by
    rintro (e | hd | ⟨h0, e⟩)
    · exact out_ne_field (K := 3520#u64) (C.om b (C.sub b hb)) ht hta (by simp) (congrArg UScalar.val e).symm
    · exact notDbgW_out C.tcb C.nodes (C.om b (C.sub b hb)) hd
    · exact (ho h0).2 (e ▸ hb))
  refine ⟨fun y hy he K' hK => ?_, fun c hc _ o hO => kS _ (C.sgC c hc o hO),
    fun n hn _ o hO => kS _ (C.sgN n hn o hO),
    fun r hr _ => kS _ (C.obj.rword hr (o := layout.reply.TCB) (by simp [layout.reply.TCB])
      (by simp [layout.reply.TCB])),
    fun c hc q hq e => by have := K.hd c hc; rw [e] at this; exact absurd this hq⟩
  have hyt : y ≠ t := fun e => he (Or.inl e)
  have hyD : ¬ DbgIT st T Cs s y := fun e => he (Or.inr e)
  have hK' := hK.lt
  by_cases h6 : K'.val = 3576
  · have e : K' = 3576#u64 := UScalar.eq_of_val_eq (by simp [h6])
    subst e; exact K.dn y hy hyt hyD
  by_cases h8 : K'.val = 3584
  · have e : K' = 3584#u64 := UScalar.eq_of_val_eq (by simp [h8])
    subst e; exact K.dp y hy hyt hyD
  exact w.mem_eq (field_aligned (C.tcb y hy) hK'.1 hK'.2) (by
    rintro (e | hd | ⟨h0, e⟩)
    · exact field_ne (K2 := 3520#u64) (C.tcb y hy) hta hK'.1 (by simp) (fun e => absurd e hyt) e
    · exact notDbgW_field C.tcb C.nodes hy hK'.1 ⟨h6, h8⟩ hd
    · exact out_ne_field (C.om _ (ho h0).1) hy (C.tcb y hy) hK'.1 (congrArg UScalar.val e))

/-- **`DonK` across `migrate_tcb`'s frame with the `OWNER_CPU` word** (MdbLiveR's `DonK.of_mig`). -/
theorem DonK.of_migV {s s' : S} {t rv : U64} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (ht : t ∈ T)
    (ho : rv ≠ 0#u64 → ownA rv ∈ Ω ∧ ownA rv ∉ Sg)
    (w : WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b ∨ (rv ≠ 0#u64 ∧ b = ownA rv))) :
    DonK st T Rp Scs s s' := by
  have hta := C.tcb t ht
  have kS : ∀ b ∈ Sg, L.mem s' b = L.mem s b := fun b hb => w.mem_eq (C.om b (C.sub b hb)).1 (by
    rintro (e | hd | ⟨h0, e⟩)
    · exact out_ne_field (K := 3520#u64) (C.om b (C.sub b hb)) ht hta (by simp) (congrArg UScalar.val e).symm
    · exact notDbgW_out C.tcb C.nodes (C.om b (C.sub b hb)) hd
    · exact (ho h0).2 (e ▸ hb))
  have kT : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3520 → K.val ≠ 3576 → K.val ≠ 3584 →
      L.mem s' (wa y K) = L.mem s (wa y K) := fun y hy K hK hK8 h1 h2 h3 =>
    w.mem_eq (field_aligned (C.tcb y hy) hK hK8) (by
      rintro (e | hd | ⟨h0, e⟩)
      · exact field_ne (K2 := 3520#u64) (C.tcb y hy) hta hK (by simp) (fun _ => by simpa using h1) e
      · exact notDbgW_field C.tcb C.nodes hy hK ⟨h2, h3⟩ hd
      · exact out_ne_field (C.om _ (ho h0).1) hy (C.tcb y hy) hK (congrArg UScalar.val e))
  refine ⟨⟨w.1, w.2.1, ?_, fun y hy => kT y hy 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp),
      fun c hc => kS _ (C.sgC c hc layout.sc.YIELD_FROM (by unfold LvSO; simp [layout.sc.YIELD_FROM]))⟩,
    fun x hx o ho' => kS _ (C.obj.rword hx ho'.lt.1 ho'.lt.2),
    fun c hc => kS _ (C.sgC c hc layout.sc.REPLY (by unfold LvSO; simp [layout.sc.REPLY])),
    fun y hy => by rw [stA_eq]; exact kT y hy 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  unfold LawfulStore.idleW
  rw [w.2.1, nodeAt_of_ksb w.1]
  have hN := C.nodes _ C.cur
  refine w.mem_eq (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) ?_
  rintro (e | hd | ⟨h0, e⟩)
  · exact node_ne_field (K := 3520#u64) hN (by rw [idle8]; omega) ht hta (by simp) e
  · exact notDbgW_node C.tcb C.nodes C.cur (by rw [idle8]; omega) (by rw [idle8]; omega) hd
  · exact out_ne_node (C.om _ (ho h0).1) C.cur hN (by rw [idle8]; omega) (congrArg UScalar.val e)

end mig

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`bind_tcb sc t` up to the unblock check, in continuation form** (`bind_tcb.pre` without `RUN_VCPU t = 0`): the
continuation runs at the state `s4` after it, with `BlkOK`, the binding, the scheduler action, the current and idle threads,
the current thread's state and queue words, the `DMV t sc` step from `s` and every thread's `STATE` / `RUN_VCPU` words. -/
theorem schedcontext.bind_tcb.preG (hA : P0.ArchTotal ar) {s : S} (a : A) (sc t : U64)
    (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (ht : t ∈ H.tcbs) (hsc : sc ∈ H.scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hti : L.idleW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v)
    (K : S → A → Result (S × A)) (P : S × A → Prop)
    (hK : ∀ (s4 : S) (a1 : A), (BK s4) → L.mem s4 (scA t) = sc → L.actionW s4 = L.actionW s → L.curW s4 = L.curW s →
      L.idleW s4 = L.idleW s → L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) →
      L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) → DMV st H Cs Vc t sc s s4 → RvSt st H.tcbs s s4 →
      K s4 a1 ⦃ r => P r ⦄) :
    (do
      let s1 ← obj.Tcb.set_sc st t s sc
      let s2 ← obj.Sc.set_tcb st sc s1 t
      let i ← obj.Sc.cpu st sc s2
      let (s3, a1) ← smp.migrate_tcb st ar s2 a t i
      let b ← sporadic.sc_sporadic st s3 sc
      let s4 ←
        if b then
          do
          let b1 ← sporadic.sc_active st s3 sc
          if b1 then
            let s5 ← sched.cur_sc st s3
            let b2 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc s5
            if b2 then sporadic.unblock_check st s3 sc else ok s3
          else ok s3
        else ok s3
      K s4 a1) ⦃ r => P r ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hT := q.tcbs
  have hta := hT t ht
  have hO := hX.1
  have hsg : scTcbA sc ∈ H.frame := (hO.fixW sc hsc).1
  have hm : scTcbA sc ∈ H.omega := hSg.sub _ hsg
  have ho := q.omega _ hm
  have hal : Aligned (scTcbA sc) := by
    obtain ⟨hP, hz'⟩ := hO.sc sc hsc
    have := (sc_lo hP hz').1
    unfold Aligned; rw [scTcbA_val hP hz']; omega
  have htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by
    by_contra hq; exact hB.q t ht hq ht0
  have htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hq; exact hB.r t ht hq ht0
  have hna : L.actionW s ≠ t := fun e => hB.act (e ▸ ht) (by rw [e]; exact ht0)
  have hnb : ∀ y ∈ H.tcbs, L.mem s (scA y) ≠ sc := fun y hy e => by
    obtain ⟨-, h2, -⟩ := hX.2.2.bound y hy (by rw [e]; exact hsc0)
    rw [e, hc0] at h2; exact (hT y hy).ne0 (by rw [← h2]; rfl)
  have hdisj : sc ≠ L.cscW s → ∀ b, InSC sc (H.scBits sc) b → Outside b (L.cscW s) (H.scBits (L.cscW s)) := by
    intro hne b hb
    have := hO.scDisj sc hsc _ hX.2.2.cur hne
    unfold Outside; unfold InSC at hb; omega
  have hcore := hX.2.2.core sc hsc
  have hsA : Sch st s t → sc ∈ Ac := by
    rintro (e | e | e | e | ⟨e1, e2⟩ | e)
    · exact absurd htq e
    · exact absurd htr e
    · exact absurd e hna
    · exact absurd (by rw [e]; exact ht0) hB.idle
    · exact absurd (by rw [e2]; exact ht0) (hB.resume e1)
    · exact hbA e
  -- the two writes
  step with obj.Tcb.set_sc.wr as ⟨s1, e1⟩
  step with obj.Sc.set_tcb.wr as ⟨s2, e2⟩
  subst e1 e2
  obtain ⟨p8, pB, pX, pS, pSg, -, pfl, pcore, psc, ptc, pact⟩ :=
    donate_pair q hB hX.x0 hX.2.2.tsc.x hX.2.2.aff ht0 hS hSg ht hsc hsc0 hnb hcore hdisj hsA
      (fun e => hB.idle (by rw [e]; exact ht0))
  have hsw := bind_swap (L := L) (s := s) (scA_aligned hta) ho.1
    (fun e => out_ne_field (K := 3464#u64) ho ht hta (by simp) e)
  obtain ⟨h2, hB2, hX2, hS2, hSg2⟩ := agree_all p8 pB pX pS pSg (by simp) (by simp) hsw
  -- (gen 149) the liveness frame and the footprint of the two writes
  have G2 : LvF st H.tcbs Cs H.replies H.scs H.ntfns ((LvX.tc t 3464).u (LvX.sc sc 24)) s
      (L.wr (L.wr s (scA t) sc) (scTcbA sc) t) :=
    (LvF.wrT C (v := sc) ht (K0 := 3464#u64) (by simp) (by simp) (j := 3464) (by simp)).trans
      (LvF.wrC (C.wr (scA t) sc) (v := t) hsc (o0 := layout.sc.TCB) (by simp [layout.sc.TCB])
        (by simp [layout.sc.TCB]) (j := 24) (by simp [layout.sc.TCB]))
  have e2t : ∀ y k, ((LvX.tc t 3464).u (LvX.sc sc 24)).t y k → y = t ∧ k = 3464 := fun y k hk => by
    rcases hk with hk | hk
    · exact hk
    · exact (hk : False).elim
  have e2c : ∀ c k, ((LvX.tc t 3464).u (LvX.sc sc 24)).c c k → c = sc ∧ k = 24 := fun c k hk => by
    rcases hk with hk | hk
    · exact (hk : False).elim
    · exact hk
  have e2n : ∀ n k, ¬ ((LvX.tc t 3464).u (LvX.sc sc 24)).n n k := fun n k hk => by
    rcases hk with hk | hk <;> exact (hk : False).elim
  have e2r : ∀ r k, ¬ ((LvX.tc t 3464).u (LvX.sc sc 24)).r r k := fun r k hk => by
    rcases hk with hk | hk <;> exact (hk : False).elim
  have W2 : WritesIn st s (L.wr (L.wr s (scA t) sc) (scTcbA sc) t) (fun b => b = scA t ∨ b = scTcbA sc) :=
    ((writesIn_wr (scA_aligned hta)).trans (writesIn_wr hal)).mono fun b hb => hb.imp id id
  set s2 := L.wr (L.wr s (scA t) sc) (scTcbA sc) t with hs2
  have C2 : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s2 := C.of_lv G2
  have D2 : DbgS st H.tcbs Cs s2 := Y.dbg.lv hz G2 fun y k hk => by rw [(e2t y k hk).2]; decide
  have z2 : DbgTz st H.tcbs Cs s2 := DbgTz.lv hz G2 fun y k hk => by rw [(e2t y k hk).2]; decide
  have fl2 : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 3464) →
      L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
    fun y hy K hK hK8 hne => (hsw _ (field_aligned (hT y hy) hK hK8)).trans (pfl y hy K hK hK8 hne)
  have sc2 : L.mem s2 (scA t) = sc := (hsw _ (scA_aligned hta)).trans psc
  have core2 : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    (hsw _ (q.omega _ ((objs_omega hO hSg.sub).2 sc hsc).2.1).1).trans pcore
  have ea2 : L.actionW s2 = L.actionW s := by
    have e : L.actionW s2 = L.actionW (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) := by
      unfold LawfulStore.actionW
      rw [show L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION =
        L.nodeAt (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (L.cpu (L.wr (L.wr s (scTcbA sc) t) (scA t) sc))
          layout.node.SCHED_ACTION by simp [hs2, nodeAt_wr]]
      exact hsw _ (nodeAt_aligned (p8.nodes _ p8.cur) (by rw [act_val]; omega) (by rw [act_val]))
    rw [e, pact]
  have iq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact fl2 t ht _ (by simp) (by simp) (fun _ => by simp)
  -- migration
  have rv2 : L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t) := fl2 t ht 3672#u64 (by simp) (by simp) (fun _ => by simp)
  have k2s : L.ksb s2 = L.ksb s := (L.ksb_wr _ _ _).trans (L.ksb_wr _ _ _)
  have hpo2 : L.mem s2 (runVcpuA t) ≠ 0#u64 → VcWords H.omega H.frame (L.mem s2 (runVcpuA t)) := fun hnz => by
    rw [rv2]; exact hVc _ (hrv (by rw [← rv2]; exact hnz))
  have howV : L.mem s2 (runVcpuA t) ≠ 0#u64 → ownA (L.mem s2 (runVcpuA t)) ∈ H.omega ∧
      ownA (L.mem s2 (runVcpuA t)) ∉ H.frame := fun hnz => ⟨(ownA_vc (hpo2 hnz)).2.1, (ownA_vc (hpo2 hnz)).2.2⟩
  step with obj.Sc.cpu.spec as ⟨cpu, ecpu⟩
  have hc' : cpu ∈ Cs := by rw [ecpu, core2]; exact hcore
  refine WP.spec_bind (WP.spec_and (migrate_tail_fV hA s2 a sc t cpu Q R h2 hB2 hX2 hS2 hSg2 ht (by rw [iq2]; exact htq)
    (by rw [iq2]; exact htr) hc' hsc (fun _ => by rw [sc2, ecpu]) hpo2)
    (smp.migrate_tcb.symV hA s2 a t cpu h2.tcbs h2.nodes z2 D2 (h2.aff t ht) hc' ht h2.omega hpo2)) ?_
  rintro ⟨s3, a1⟩ ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, -, -, -, sc3, -, ea3⟩, D3, K3, z3, w3⟩
  try simp only [WP.uncurry'_pair]
  rw [sc2] at sc3
  have BK3 : BK s3 := ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩
  -- (gen 149) the head `s → s3` as a `DMV t sc` step
  have dk : DonK st H.tcbs H.replies H.scs s s3 :=
    (DonK.of_lv G2 (fun y k hk => by rw [(e2t y k hk).2]; decide) (fun c k hk => by rw [(e2c c k hk).2]; decide)
      e2r).trans (DonK.of_migV C2 ht howV w3)
  have Y3 : SymL st H Cs s3 := ⟨D3, YieldS.yk Y.yld hX.2.2.yt dk.toYKeep⟩
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun x => x = t ∨ x = sc ∨ DbgIT st H.tcbs Cs s x) s s3 :=
    (LvK.ofLv G2 (fun y k hk => Or.inl (e2t y k hk).1) (fun c k hk => Or.inr (Or.inl (e2c c k hk).1))
      (fun n k hk => (e2n n k hk).elim) (fun r hk => (e2r r 0 hk).elim)).trans
    ((LvK.of_migV C2 ht howV w3 K3).mono fun x hx => by
      rcases hx with e | hx
      · exact Or.inl e
      · exact Or.inr (Or.inr (DbgIT.lv G2 (fun y k hk => by rw [(e2t y k hk).2]; decide) hx)))
  have WA : WritesIn st s s3 (fun b => (b = scA t ∨ b = scTcbA sc) ∨ (b = affA t ∨ DbgW st H.tcbs Cs s2 b ∨
      (L.mem s2 (runVcpuA t) ≠ 0#u64 ∧ b = ownA (L.mem s2 (runVcpuA t))))) := W2.trans w3
  have off : ∀ y ∈ H.tcbs, ∀ K : U64, (K.val = 3328 ∨ K.val = 3592 ∨ K.val = 3672) →
      L.mem s3 (wa y K) = L.mem s (wa y K) := fun y hy K hK => by
    have hK1 : K.val < 4096 := by omega
    refine WA.mem_eq (field_aligned (hT y hy) hK1 (by omega)) ?_
    rintro ((e | e) | e | hd | ⟨h0', e⟩)
    · exact field_ne (K2 := 3464#u64) (hT y hy) hta hK1 (by simp) (fun _ => by simp; omega) e
    · exact out_ne_field (K := K) ho hy (hT y hy) hK1 (congrArg UScalar.val e)
    · exact field_ne (K2 := 3520#u64) (hT y hy) hta hK1 (by simp) (fun _ => by simp; omega) e
    · exact notDbgW_field (K := K) hT h2.nodes hy hK1 ⟨by omega, by omega⟩ hd
    · exact out_ne_field (K := K) (q.omega _ (howV h0').1) hy (hT y hy) hK1 (congrArg UScalar.val e)
  have rv3 : RvSt st H.tcbs s s3 := fun y hy =>
    ⟨by rw [stA_eq]; exact off y hy _ (Or.inl (by simp)), off y hy 3672#u64 (Or.inr (Or.inr (by simp)))⟩
  have stc3 : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
    rw [stA_eq]; exact off _ q.curT _ (Or.inl (by simp))
  have iqc3 : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
    rw [inqA_eq]; exact off _ q.curT _ (Or.inr (Or.inl (by simp)))
  have EM : EpM st H s s3 := EpM.ofK (ep_keptX h WA fun b _ hb => by
    rcases hb with (rfl | rfl) | (rfl | (⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩) | ⟨h0', rfl⟩)
    · exact Or.inr (Or.inl ⟨t, ht, 3464#u64, by simp, rfl⟩)
    · exact Or.inl hm
    · exact Or.inr (Or.inl ⟨t, ht, 3520#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s2, k2s, rfl⟩))
    · exact Or.inl (howV h0').1)
  have M := NzX.ofLvK (E := fun x => x = t ∨ x = sc ∨ x = 0#u64 ∨ LiveQ st H Cs s x)
    (K.mono fun x hx => by
      rcases hx with e | e | hq
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · by_cases q0 : x = 0#u64
        · exact Or.inr (Or.inr (Or.inl q0))
        · exact Or.inr (Or.inr (Or.inr (LiveW.q (Or.inl ⟨DbgIT.mem hz hq q0, Or.inr (Or.inr (Or.inr hq))⟩)))))
    (fun e he _ => EM.1 e he) (fun n hn _ => EM.2 n hn)
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  have isc3 : L.mem s3 (scA (L.idleW s3)) = L.mem s (scA (L.idleW s)) := by
    rw [dk.idle]
    have e1 : L.mem s2 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) :=
      G2.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => hti (e2t _ _ hk).1
    refine Eq.trans ?_ e1
    have hia := hT _ hI
    refine w3.mem_eq (scA_aligned hia) ?_
    rintro (e | hd | ⟨h0', e⟩)
    · exact field_ne (K1 := 3464#u64) (K2 := 3520#u64) hia hta (by simp) (by simp) (fun _ => by simp) e
    · exact notDbgW_field (K := 3464#u64) hT h2.nodes hI (by simp) ⟨by simp, by simp⟩ hd
    · exact out_ne_field (K := 3464#u64) (q.omega _ (howV h0').1) hI hia (by simp)
        (congrArg UScalar.val e)
  have wO : WritesIn st s s3 (SspWO st H Cs Vc s) :=
    SspWO.trans (((W2.mono fun b hb => by
        rcases hb with rfl | rfl
        · exact Or.inl (Or.inl ⟨t, ht, 3464#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inl hsg)))) : WritesIn st s s2 (SspWO st H Cs Vc s)))
      (w3.mono fun b hb => by
        rcases hb with rfl | hd | ⟨h0', rfl⟩
        · exact Or.inl (Or.inl ⟨t, ht, 3520#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr ⟨_, by rw [rv2]; exact hrv (by rw [← rv2]; exact h0'), rfl⟩))
  have d3 : DMV st H Cs Vc t sc s s3 := by
    refine ⟨SspW.trans (((W2.mono fun b hb => ?_) : WritesIn st s s2 (SspW st H Cs Vc s)))
      (w3.mono fun b hb => ?_), fun x hxt hxs hl => ?_, dk.idle, isc3, VR.donK hX.2.1 dk, Y3, wO⟩
    · rcases hb with rfl | rfl
      · exact Or.inl (Or.inl ⟨t, ht, 3464#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inl hsg)))
    · rcases hb with rfl | hd | ⟨h0', rfl⟩
      · exact Or.inl (Or.inl ⟨t, ht, 3520#u64, by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr ⟨_, by rw [rv2]; exact hrv (by rw [← rv2]; exact h0'), vcpu.OWNER_CPU,
          by simp [vcpu.OWNER_CPU], by simp [vcpu.OWNER_CPU], rfl⟩)
    · by_cases hq : LiveQ st H Cs s x
      · exact hq
      · exact LvM.ofNzX M Y Y3 hz h0 x (fun e => by
          rcases e with e | e | e | e
          · exact hxt e
          · exact hxs e
          · exact LiveQ.ne0 h0 hl e
          · exact hq e) hl
  have ec3 : L.curW s3 = L.curW s := by
    have hN := q.nodes _ q.cur
    have o0 : layout.node.CUR_THREAD.val < 4288 := by rw [curth0]; omega
    have o8 : layout.node.CUR_THREAD.val % 8 = 0 := by rw [curth0]
    unfold LawfulStore.curW
    rw [WA.2.1, nodeAt_of_ksb WA.1]
    refine WA.mem_eq (nodeAt_aligned hN o0 o8) ?_
    rintro ((e | e) | e | hd | ⟨h0', e⟩)
    · exact node_ne_field hN o0 ht hta (K := 3464#u64) (by simp) (e.trans (scA_eq t))
    · exact out_ne_node ho q.cur hN o0 (congrArg UScalar.val e)
    · exact node_ne_field (K := 3520#u64) hN o0 ht hta (by simp) e
    · have e2 : L.nodeAt s (L.cpu s) layout.node.CUR_THREAD = L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD := by
        rw [W2.2.1, nodeAt_of_ksb W2.1]
      rw [e2] at hd
      exact notDbgW_node C2.tcb C2.nodes C2.cur o0 (by rw [curth0]; omega) hd
    · exact out_ne_node (q.omega _ (howV h0').1) q.cur hN o0 (congrArg UScalar.val e)
  -- the sporadic unblock check
  step with sporadic.sc_sporadic.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun s4 => (BK s4) ∧ DMV st H Cs Vc t sc s s4 ∧ L.mem s4 (scA t) = sc ∧
      L.actionW s4 = L.actionW s ∧ RvSt st H.tcbs s s4 ∧ L.curW s4 = L.curW s ∧ L.idleW s4 = L.idleW s ∧
      L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) ∧ L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s))) ?_ ?_
  · have ok3 : (ok s3 : Result S) ⦃ s4 => (BK s4) ∧ DMV st H Cs Vc t sc s s4 ∧ L.mem s4 (scA t) = sc ∧
        L.actionW s4 = L.actionW s ∧ RvSt st H.tcbs s s4 ∧ L.curW s4 = L.curW s ∧ L.idleW s4 = L.idleW s ∧
        L.mem s4 (stA (L.curW s)) = L.mem s (stA (L.curW s)) ∧ L.mem s4 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) ⦄ :=
      (WP.spec_ok _).2 ⟨BK3, d3, sc3, by rw [ea3, ea2], rv3, ec3, dk.idle, stc3, iqc3⟩
    split
    · step with sporadic.sc_active.val as ⟨b1, eb1⟩
      split
      · rename_i hb1
        step with sched.cur_sc.spec as ⟨c4, _⟩
        step with sc_ne.spec as ⟨b2⟩
        split
        · have hAc : sc ∈ Ac := (hS3.act sc hsc).2 (eb1 hb1)
          have hW : RefillsWF st s3 sc (H.scBits sc) := hS3.wf hsc hAc
          have hSCin : SCin st s3 H.omega sc (H.scBits sc) := ⟨hW, hX3.1.scW sc hsc⟩
          have hN' := h3.nodes _ h3.cur
          have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
          have aR : Aligned (L.nodeA s3 layout.node.REPROGRAM) :=
            nodeAt_aligned hN' (by rw [rp]; omega) (by rw [rp])
          have oR : Outside (L.nodeA s3 layout.node.REPROGRAM) sc (H.scBits sc) :=
            hSCin.node_out h3.omega h3.cur hN' (by rw [rp]; omega) (by rw [rp])
          refine WP.spec_mono (WP.spec_and (sporadic.unblock_check.all s3 t sc h3 hB3 hX3 hS3 hSg3 ht sc3.symm hsc0
            hAc) (sporadic.unblock_check.fr hW ⟨aR, oR⟩)) fun s4 hh => ?_
          obtain ⟨⟨h4, hB4, hX4, hS4, hSg4, ea4, ec4, ei4, f4, -⟩, w4⟩ := hh
          have dd : DMD st H Cs t s3 s4 := DMD.ofNone BK3 h0 d3.sym d3.vr
            (WritesIn.mono w4 fun b hb => by
              rcases hb with hb | rfl
              · exact Or.inl (K8.kw_sc hsc hb.inSC)
              · exact Or.inl (K8.kw_node h3.cur (by rw [rp]; omega) (by rw [rp]; omega)))
            (LvF.of_wi (LvC.of_blk BK3) w4 fun b hb => by
              rcases hb with hb | rfl
              · exact Or.inr ⟨sc, hsc, hb⟩
              · exact Or.inl ⟨layout.node.REPROGRAM, by rw [rp]; omega, by rw [rp]; omega, by rw [rp]; omega,
                  rfl⟩)
          exact ⟨⟨⟨Q3, R3, h4⟩, hB4, hX4, hS4, hSg4⟩, d3.thenD dd,
            by rw [scA_eq, f4 t ht _ (by simp) (by simp), ← scA_eq]; exact sc3, by rw [ea4, ea3, ea2],
            rv3.trans fun y hy => ⟨by rw [stA_eq]; exact f4 y hy _ (by simp) (by simp),
              f4 y hy 3672#u64 (by simp) (by simp)⟩,
            ec4.trans ec3, ei4.trans dk.idle,
            (by rw [stA_eq]; exact f4 _ q.curT _ (by simp) (by simp) : L.mem s4 (stA (L.curW s)) =
              L.mem s3 (stA (L.curW s))).trans stc3,
            (by rw [inqA_eq]; exact f4 _ q.curT _ (by simp) (by simp) : L.mem s4 (inqA (L.curW s)) =
              L.mem s3 (inqA (L.curW s))).trans iqc3⟩
        · exact ok3
      · exact ok3
    · exact ok3
  rintro s4 ⟨BK4, d4, sc4, ea4, rv4, ec4, ei4, st4, iq4⟩
  exact hK s4 a1 BK4 sc4 ea4 ec4 ei4 st4 iq4 d4 rv4

set_option maxHeartbeats 4000000 in
/-- **`bind_tcb sc t` is a `DMV t sc` step with `BlkOK` at its end, keeping every thread's `STATE` and `RUN_VCPU` words.** -/
theorem schedcontext.bind_tcb.dmvG (hA : P0.ArchTotal ar) {s : S} (a : A) (sc t : U64)
    (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (ht : t ∈ H.tcbs) (hsc : sc ∈ H.scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hti : L.idleW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => (BK r.1) ∧ DMV st H Cs Vc t sc s r.1 ∧ RvSt st H.tcbs s r.1 ⦄ := by
  have hna : L.actionW s ≠ t := fun e => h.2.1.act (e ▸ ht) (by rw [e]; exact ht0)
  unfold schedcontext.bind_tcb
  refine schedcontext.bind_tcb.preG hA a sc t h h0 Y VR ht hsc hsc0 ht0 hc0 hbA hti hrv hVc _ _ ?_
  intro s4 a1 BK4 sc4 ea4 _ _ _ _ d4 rv4
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id BK4
  -- resume
  have tc4 : L.mem s4 (scTcbA sc) = t := by
    have := (hX4.2.2.bound t ht (by rw [sc4]; exact hsc0)).2.1; rwa [sc4] at this
  have hres : sc ≠ 0#u64 → L.mem s4 (scTcbA sc) ≠ 0#u64 →
      L.mem s4 (scTcbA sc) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s4 (scCoreA sc) ∧ L.mem s4 (scCoreA sc) ∈ Cs ∧
        L.actionW s4 ≠ L.mem s4 (scTcbA sc) := fun _ _ => by
    rw [tc4]
    exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 sc hsc).2.1, hX4.2.2.core sc hsc,
      by rw [ea4]; exact hna⟩
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.dmd hA t a1 sc BK4 h0 d4.sym d4.vr hres) (WP.spec_and
    (schedcontext.resume.fld hA s4 a1 sc Q4 R4 h4 hres (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
    (schedcontext.resume.fld hA s4 a1 sc Q4 R4 h4 hres (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
  rintro ⟨s5, a2⟩ ⟨hh, f5a, f5b⟩
  simp only [WP.uncurry'_pair] at hh f5a f5b
  try simp only [WP.uncurry'_pair]
  obtain ⟨d5, BK5⟩ := hh
  have rv5 : RvSt st H.tcbs s s5 := rv4.trans fun y hy => ⟨by rw [stA_eq]; exact f5a y hy, f5b y hy⟩
  obtain ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩ := id BK5
  -- enqueue if schedulable
  step with sched.is_schedulable.spec' as ⟨b3, eb3⟩
  split
  · rename_i hb3
    obtain ⟨hrun, hbd, hrl, hrm⟩ := eb3 hb3
    have hA5 : L.mem s5 (scA t) ∈ Ac := (hS5.act _ (hX5.2.2.bound t ht hbd).1).2 hrm
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.enqueue.sch s5 t Q5 R5 h5 hB5 hSg5 ht (fun _ => hrl)
      (fun _ => hrun) (fun _ => hbd) (fun _ => hA5)) (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs)
        (Z := H.scBits) (Es := ∅) s5 t h5 ht)) (WP.spec_and
      (sched.enqueue.fld s5 t h5 ht (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
      (sched.enqueue.fld s5 t h5 ht (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
    rintro s6 ⟨⟨⟨p6, -, -, -⟩, fw6⟩, f6a, f6b⟩
    have rv6 : RvSt st H.tcbs s s6 := rv5.trans fun y hy => ⟨by rw [stA_eq]; exact f6a y hy, f6b y hy⟩
    have BK6 : BK s6 := ⟨p6.inv, p6.bnd, hX5.fr p6.fr, hS5.fr p6.fr, hSg5.fr p6.fr⟩
    have d6 : DMD st H Cs t s5 s6 :=
      DMD.ofNone BK5 h0 d5.sym d5.vr (K8.Foot.d (K8.FootB.foot fw6)) (LvF.of_fr (LvC.of_blk BK5) p6.fr)
    obtain ⟨⟨Q6, R6, h6⟩, hB6, hX6, hS6, hSg6⟩ := id BK6
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.reschedule_required.sch s6 Q6 R6 h6 hB6 hSg6)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s6 h6)) (WP.spec_and
      (sched.reschedule_required.fldX s6 Q6 R6 h6 hB6 hSg6 (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
      (sched.reschedule_required.fldX s6 Q6 R6 h6 hB6 hSg6 (K := 3672#u64) (by simp) (by simp) (by simp) (by simp)))) ?_
    rintro s7 ⟨⟨⟨p7, -, -, -⟩, fw7⟩, f7a, f7b⟩
    have rv7 : RvSt st H.tcbs s s7 := rv6.trans fun y hy => ⟨by rw [stA_eq]; exact f7a y hy, f7b y hy⟩
    have BK7 : BK s7 := ⟨p7.inv, p7.bnd, hX6.fr p7.fr, hS6.fr p7.fr, hSg6.fr p7.fr⟩
    have d7 : DMD st H Cs t s6 s7 :=
      DMD.ofNone BK6 h0 d6.sym d6.vr (K8.Foot.d fw7) (LvF.of_fr (LvC.of_blk BK6) p7.fr)
    exact (WP.spec_ok _).2 ⟨BK7, ((d4.thenD d5).thenD d6).thenD d7, rv7⟩
  · exact (WP.spec_ok _).2 ⟨BK5, d4.thenD d5, rv5⟩

set_option maxHeartbeats 4000000 in
/-- **`bind_tcb sc t` is a `DMV t sc` step with `BlkOK` at its end** (module docstring). -/
theorem schedcontext.bind_tcb.dmv (hA : P0.ArchTotal ar) {s : S} (a : A) (sc t : U64)
    (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (ht : t ∈ H.tcbs) (hsc : sc ∈ H.scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hti : L.idleW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => (BK r.1) ∧ DMV st H Cs Vc t sc s r.1 ⦄ :=
  WP.spec_mono (schedcontext.bind_tcb.dmvG hA a sc t h h0 Y VR ht hsc hsc0 ht0 hc0 hbA hti hrv hVc)
    fun _ h => ⟨h.1, h.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
