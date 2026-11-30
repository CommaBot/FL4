/-
P3 (line mmuAD, gen 42b47, the ruling's item 1 = 42b45's item 4): **a final thread cap's finalisation at
`VmEptState`** — FL4's `finalise_cap (Thread p) true` (objects.rs, `tcb_finalise`: the remote stall, the VCPU detach
with its report, then the native tail) against the extended spec's `finaliseCapVF (threadCap p) true` (Ext/VirtKernelF:
`when true (vcpuDetachF p)`, then `finaliseCap`).

* Spec side (P3/EptFinThreadSpec): `finCapVF_thread`, `gk_vcpuDetachF` (idle thread kept), `ak_vcpuDetachF`
  (scheduler action kept or `choose_new_thread`). So the thread is still neither the switch target nor the idle
  thread after the detach, and FL4's words say so (`JAtZB.words_of_spec`).
* **`VmEptState.finThread`**: `remote_tcb_stall_id` (no write), P3/EptReport's **`VmEptState.detachF2`** (both
  branches, spec `vcpuDetachF p`), P3/XTopJointFinThreadU's **`JAtZB.finThreadTail`** at the post-detach `JAtZB`
  (its `hU` by **`JAtZB.dbgSuccCov_of_live`** from that state's own `LiveJ`: `JAtZB.live` carries it across the
  detach, no separate frame lemma), then **`VmEptState.ofNat`** across the tail's `NatFoot`. Post: the spec outcome
  `(zombie p none 6, nullCap)` of `finaliseCapVF`, `VmEptState V X XL` (so `VcpuCore` and `EptCore`) at
  `Z.mv Z.G V'` — the VCPU set `V` kept (the detached VCPU stays listed, now unbound).

Premises: `P0.ArchTotal`, `ZvVirtAgree` [P], `ARKeep` [P] (as `detachF2`), the tail's `ticks` [P]. No named premise
added. No route through `JAtZV3`. No existing statement changed.

(gen 42b48, the ruling's item 1) **`VmEptState.finThreadZ`**: the same post with FL4's remainder and cleanup,
`r.1 = (Zombie p ZOMBIE_TCB NUM_SLOTS, Null)` (P3/XTopJointFinThreadU's `JAtZB.finThreadTailZ`), for the deletion
loop's zombie write; `VmEptState.finThread` is its corollary (statement unchanged).

(gen 42b53, the ruling's item 1) **`VmEptState.finThreadZ_rz`**: `finThreadZ`'s post plus the zombie write's slot fact
for the thread (P3/VmDelRec's `VmEptDelSt.zombie` `Rz`): P3/XTopJointWJL's `RzJ` facts (`DeadP`, off core 0's debug
list, `DeadX`) and `L.mem s' (tVcpuA p) = 0`. The VCPU word: `DetMem.w0` of the detach, kept by the tail's `NatFoot`
(`NatW` misses every `tVcpuA`). The `RzJ` facts with no P1 edit: at the post-detach state `s1` the VCPU word is 0, so
`finalise_cap s1 (Thread p) true` is the tail itself (the stall `remote_tcb_stall_id` and the null detach
`vcpu_detach_none` both return `(s1, a1)`); P1's `fin_thread.dead`, `fin_thread.td0` and P3/XTopJointDbgKeep's
`fin_thread.dbgPre` at `s1` are then facts of the tail, and `JAtZB.dbgWF_thread` (new in place, `JAtZ.dbgWF_thread`
its projection) with `deadX_of_lists` / `dbgNth_mem_wf` give the debug-list facts, as XTopJointWJLFinT's
`jFinAtL_thread` does natively. `VmEptState.finThreadZ` is its projection (statement unchanged).

(gen 42b56, the ruling's step 2) **`VmEptState.finThreadZS`**: `finThreadZ_rz`'s post with the slots and the
kernel-state base kept (P3/EptReport's `VmEptState.detachF2S`, then the tail's `NatFoot`) and `PPR0` kept
(P3/VmDelFinSpec's `ppr0_vcpuDetachF`, then P3/XTopJointDelR's `JAtZB.finPP` at the post-detach state);
`finThreadZ_rz` is its projection (statement unchanged). Import P3/VmDelFinSpec added.
-/
import Fl4Proofs.P3.EptReport
import Fl4Proofs.P3.XTopJointFinThreadU
import Fl4Proofs.P3.EptFinThreadSpec
import Fl4Proofs.P3.VmDelFinSpec
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The finalisation at `VmEptState` -/

section
open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **A final thread cap's finalisation at `VmEptState`, with FL4's remainder and the zombie write's slot fact**
(module docstring, gen 42b53): `VmEptState.finThreadZ`'s post and, after, the thread dead (`DeadP`), off core 0's
debug list, `DeadX` (P3/XTopJointWJL's `RzJ` for the thread) and its VCPU word 0; (gen 42b56) the slots and the
kernel-state base kept (`VmEptState.detachF2S`, the tail's `NatFoot`) and `PPR0` kept (`ppr0_vcpuDetachF`, then
`JAtZB.finPP` at the post-detach state). -/
theorem VmEptState.finThreadZS (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hpt : Z.th p = some .tcb) (hna : L.actionW s ≠ p) (hidle : L.idleW s ≠ p) :
    objects.finalise_cap st arI s a (.Thread p) true false ⦃ r =>
      r.1 = (capability.Cap.Zombie p capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS, capability.Cap.Null) ∧ ∃ σ',
      ((Fl4Spec.Cap.zombie p.bv none 6, Fl4Spec.Cap.nullCap), σ') ∈
        (Fl4Spec.finaliseCapVF (Z := Unit) (.threadCap p.bv) true σ).1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.2.1 r.2.2 σ' ∧
        DeadP (L := L) H r.2.1 p ∧ (∀ n, dbgNth (L.mem r.2.1) n (dbgHead (L := L) r.2.1) ≠ p) ∧
        DeadX (L := L) H Cs r.2.1 p ∧ L.mem r.2.1 (tVcpuA p) = 0#u64 ∧
        SlotsSame Z.th (L.mem s) (L.mem r.2.1) ∧ L.ksb r.2.1 = L.ksb s ∧ (PPR0 σ → PPR0 σ') ⦄ := by
  have hfc : objects.finalise_cap st arI s a (.Thread p) true false =
      objects.finalise_cap_object st arI s a (.Thread p) true := by
    simp [objects.finalise_cap]
  rw [hfc]
  unfold objects.finalise_cap_object
  simp only [↓reduceIte]
  have hp : p ∈ Z.T := J.1.1.thT p hpt
  obtain ⟨hsa, hid⟩ := J.1.1.spec_of_words hna hidle
  -- the remote stall (no write on a single-core state)
  refine WP.spec_bind (remote_tcb_stall_id (ar := arI) a J.1.1.xtop.fin.1.1.1 hp) ?_
  rintro ⟨s1, a1⟩ he1
  simp only [Prod.mk.injEq] at he1
  obtain ⟨hs1, ha1⟩ := he1
  subst s1; subst a1
  -- the VCPU detach, both branches
  refine WP.spec_bind (J.detachF2S hAT hVA hK hpt) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, Ac1, Lst1, hd, J1, DM, hSS1, hks1⟩
  have hx : ((), σ1) ∈ (Fl4Spec.vcpuDetachF (Z := Unit) p.bv σ).1 := by rw [hd]; exact Set.mem_singleton _
  have hi1 : σ1.idleThread = σ.idleThread := (gk_vcpuDetachF p.bv).idle hx
  have hsa1 : ∀ u, σ1.schedulerAction = .switchThread u → u ≠ p.bv := fun u hu => by
    rcases ak_vcpuDetachF p.bv σ _ hx with e | e
    · exact hsa u (by rw [← e]; exact hu)
    · rw [e] at hu; cases hu
  obtain ⟨hna1, hidle1⟩ := J1.1.1.words_of_spec hp hsa1 (by rw [hi1]; exact hid)
  -- at the post-detach state `finalise_cap` is the tail (the stall and the null detach return the state), so P1's
  -- dead-thread facts at `s1` are facts of the tail
  have B1 := J1.1.1
  have hpH : H p = some .tcb := B1.zH.1 p hp
  have hv0 : L.mem s1 (core.num.U64.wrapping_add p 3664#u64) = 0#u64 := DM.w0
  obtain ⟨x1, hx1, rfl⟩ := spec_exists (remote_tcb_stall_id (ar := arI) a1 B1.xtop.fin.1.1.1 hp)
  obtain ⟨x2, hx2, rfl⟩ := spec_exists (vcpu_detach_none arI s1 a1 p hv0)
  have hP := WP.spec_and (WP.spec_and (P1.fin_thread.dead (ar := arI) hAT s1 a1 p B1.blk hpH hna1 hidle1 hv0)
    (P1.fin_thread.td0 (ar := arI) hAT s1 a1 p B1.blk hpH hna1 hidle1 hv0))
    (fin_thread.dbgPre hAT s1 a1 p true B1.blk hpH hna1 hidle1 hv0)
  unfold objects.finalise_cap_object at hP
  simp only [↓reduceIte] at hP
  have bind_inv : ∀ {α β : Type} {m : Result α} {k : α → Result β} {v : α} {Q : β → Prop}, m = ok v →
      (m >>= k) ⦃ r => Q r ⦄ → k v ⦃ r => Q r ⦄ := by
    intro _ _ _ _ _ _ h hs; rw [h, bind_tc_ok] at hs; exact hs
  have hP1 := bind_inv hx1 hP
  have hP2 := bind_inv hx2 hP1
  -- the native tail, then `VmEptState` across its footprint
  refine WP.spec_mono (WP.spec_and (B1.finThreadTailZ hAT hK hticks
    (fun _ f => B1.dbgSuccCov_of_live B1.live.1 f) hp hna1 hidle1) hP2) ?_
  rintro r ⟨⟨hr, σ', hm, V', Ac', Lst', B', F⟩, ⟨⟨d1, d2, d3, d4, d5, d6⟩, htd⟩, hpre⟩
  obtain ⟨lst, hDW⟩ := B1.live.2.1
  have c0 : 0#u64 ∈ Cs := B1.kern.cs0
  have hnd := hDW.nodup 0#u64 c0
  have hp00 : p ≠ 0#u64 := fun e => by rw [e, B1.kern.h0] at hpH; cases hpH
  obtain ⟨s5, hpre5⟩ := hpre trivial
  have hDW1 := B1.dbgWF_thread B' rfl rfl hDW hpH hpre5
  obtain ⟨⟨Q, R, hq⟩, -⟩ := B1.blk
  refine ⟨hr, σ', finCapVF_thread hd hm, V', Ac', Lst', J1.ofNat B' F,
    ⟨fun _ => ⟨d1, d2, d3, Ne.symm d4, Ne.symm d5, d6⟩, fun h => (by rw [hpH] at h; cases h),
      fun h => (by rw [hpH] at h; cases h), fun h => (by rw [hpH] at h; cases h),
      fun z h => (by rw [hpH] at h; cases h)⟩, fun n hn => ?_,
    deadX_of_lists hDW1 B1.kern.h0 (fun c hc h => ((List.Nodup.mem_erase_iff (hDW.nodup c hc)).1 h).1 rfl)
      fun _ => htd,
    (F.fw.mem_eq (tVcpuA_aligned hq.tcbs hpH) fun hb => hb.2.1 p hp rfl).trans DM.w0, hSS1.trans F.ss,
    F.fw.1.trans hks1, fun hP => B1.finPP arI hm (ppr0_vcpuDetachF hx hP)⟩
  rcases dbgNth_mem_wf hDW1 c0 n with h | h
  · exact hp00 (hn.symm.trans h)
  · rw [hn] at h
    exact ((List.Nodup.mem_erase_iff hnd).1 h).1 rfl

/-- `VmEptState.finThreadZS` without the slots, the base and `PPR0` (statement unchanged). -/
theorem VmEptState.finThreadZ_rz (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hpt : Z.th p = some .tcb) (hna : L.actionW s ≠ p) (hidle : L.idleW s ≠ p) :
    objects.finalise_cap st arI s a (.Thread p) true false ⦃ r =>
      r.1 = (capability.Cap.Zombie p capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS, capability.Cap.Null) ∧ ∃ σ',
      ((Fl4Spec.Cap.zombie p.bv none 6, Fl4Spec.Cap.nullCap), σ') ∈
        (Fl4Spec.finaliseCapVF (Z := Unit) (.threadCap p.bv) true σ).1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.2.1 r.2.2 σ' ∧
        DeadP (L := L) H r.2.1 p ∧ (∀ n, dbgNth (L.mem r.2.1) n (dbgHead (L := L) r.2.1) ≠ p) ∧
        DeadX (L := L) H Cs r.2.1 p ∧ L.mem r.2.1 (tVcpuA p) = 0#u64 ⦄ :=
  WP.spec_mono (J.finThreadZS hAT hVA hK hticks hpt hna hidle) fun _ ⟨h1, σ', hm, V', Ac', Lst', J', h2, h3, h4, h5, _⟩ =>
    ⟨h1, σ', hm, V', Ac', Lst', J', h2, h3, h4, h5⟩

/-- **A final thread cap's finalisation at `VmEptState`, with FL4's remainder** (module docstring):
`VmEptState.finThreadZ_rz` without the slot fact. -/
theorem VmEptState.finThreadZ (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hpt : Z.th p = some .tcb) (hna : L.actionW s ≠ p) (hidle : L.idleW s ≠ p) :
    objects.finalise_cap st arI s a (.Thread p) true false ⦃ r =>
      r.1 = (capability.Cap.Zombie p capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS, capability.Cap.Null) ∧ ∃ σ',
      ((Fl4Spec.Cap.zombie p.bv none 6, Fl4Spec.Cap.nullCap), σ') ∈
        (Fl4Spec.finaliseCapVF (Z := Unit) (.threadCap p.bv) true σ).1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.2.1 r.2.2 σ' ⦄ :=
  WP.spec_mono (J.finThreadZ_rz hAT hVA hK hticks hpt hna hidle)
    fun _ ⟨h1, σ', h2, V', Ac', Lst', J', _⟩ => ⟨h1, σ', h2, V', Ac', Lst', J'⟩

/-- **A final thread cap's finalisation at `VmEptState`** (module docstring): the spec outcome of `finaliseCapVF`,
`VmEptState V X XL` at `Z.mv Z.G V'` after (`VmEptState.finThreadZ` without FL4's remainder). -/
theorem VmEptState.finThread (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hpt : Z.th p = some .tcb) (hna : L.actionW s ≠ p) (hidle : L.idleW s ≠ p) :
    objects.finalise_cap st arI s a (.Thread p) true false ⦃ r => ∃ σ',
      ((Fl4Spec.Cap.zombie p.bv none 6, Fl4Spec.Cap.nullCap), σ') ∈
        (Fl4Spec.finaliseCapVF (Z := Unit) (.threadCap p.bv) true σ).1 ∧
      ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D r.2.1 r.2.2 σ' ⦄ :=
  WP.spec_mono (J.finThreadZ hAT hVA hK hticks hpt hna hidle) fun _ h => h.2

end

end

end Fl4Proofs.P3
