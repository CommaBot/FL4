/-
P1 (aarch64, Wave 36 slot 3): **`Configure` over `Null` old slots with a zero buffer address ends in `S1aKD`** (`cfgKD`).

* `S1aChainD.ofArmInRt`: `S1aChainD.ofArmInSame` (S1aSeamKDec) with `S1aVsSame` replaced by its two uses: R2's non-HV part at
  the entry's own witnesses, and no `HighVSpace` root lost. `ofArmInSame` does not apply here: `Configure` installs into the
  VTABLE slot a capability that R2 reads.
* `S1aChainD.cfgKD`: `cfg_postE` carries the chain's typing, `FrUb`, `IrqN`, `VcTy` and "every capability R2 reads is still
  in its slot".

Named premises: [P] `P0.ArchTotal`, `hPl : ArchPlat ar`. **The arm's per-run conditions (its domain, not general `Configure`), [V?]**: the target's old
CTABLE, VTABLE and IPC-buffer slots hold `Null`, and the buffer-address message word is `0`. A `Configure` with a non-zero
buffer is outside the run relation: there is no lemma for `VcTy` across the frame insert into the buffer slot.
New file only.
-/
import Fl4ProofsA64.P1.S1aSeamCfgPost
import Fl4ProofsA64.P1.S1aSeamKDec

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- The converse of `S1aR2.activePools`: R2 over the active pools is R2 over the whole pool set. -/
theorem S1aR2.ofActivePools {q : S} (h : S1aR2 st H OS Pt (PoolSet st Pp q) Tb Hr Te Kt Lv Re bits n q) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
  have same : PoolSet st (PoolSet st Pp q) q = PoolSet st Pp q := PoolSet.idem
  refine { h with core := ?_, place := ?_, poolCaps := ?_, paths := ?_ }
  · refine { h.core with lookup := ?_, walk := ?_, root := ?_, stage1 := ?_, stage2 := ?_ }
    · exact { h.core.lookup with
        bk1 := by have e := h.core.lookup.bk1; rwa [same] at e
        bk2 := by have e := h.core.lookup.bk2; rwa [same] at e
        vh := by have e := h.core.lookup.vh; rwa [same] at e }
    · have e := h.core.walk; unfold PtFndAll at e ⊢; rwa [same] at e
    · exact ⟨by have e := h.core.root.backed; rwa [ActiveAsidRoot.activePools] at e, h.core.root.agree⟩
    · have e := h.core.stage1; rwa [same] at e
    · have e := h.core.stage2; rwa [same] at e
  · have e := h.place; rwa [same] at e
  · refine { h.poolCaps with present := fun i hi p entry nonzero => ?_, noZero := ?_ }
    · obtain ⟨member, rest⟩ := h.poolCaps.present i hi p entry nonzero
      exact ⟨member.1, rest⟩
    · have e := h.poolCaps.noZero; rwa [ActiveAsidRoot.activePools] at e
  · exact ⟨fun _ _ _ _ _ p => h.paths.tables _ _ _ _ _ (S1aPath.activePools.mpr p),
      fun _ _ _ _ _ p => h.paths.children _ _ _ _ _ (S1aPath.activePools.mpr p),
      fun _ _ _ _ _ p => h.paths.leaves _ _ _ _ _ (S1aPath.activePools.mpr p)⟩

/-- An `ArmInPost` closes the chain at the entry's own R2 witnesses when R2 holds there over the entry's active pools
(`K2`) and no `HighVSpace` root was lost (module docstring). -/
theorem S1aChainD.ofArmInRt {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q)
    (K2 : S1aDelKeep st H OS Pt (PoolSet st Pp s) Tb Hr Te Kt Lv Re bits n q) (rt : HvRt st OS s ⊆ HvRt st OS q) :
    S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s q := by
  have hr : HvRt st OS q = Hr := Set.Subset.antisymm K2.2 (by rw [D.ch.r2.highRoots]; exact rt)
  have R0 : S1aR2 st H OS Pt (PoolSet st Pp s) Tb Hr Te Kt Lv Re bits n q := by
    have h := K2.1
    unfold S1aDelM at h
    rwa [hr] at h
  -- an ASID-table word is kept or zeroed, so a pool active at `q` was active at `s`
  have pools : PoolSet st (PoolSet st Pp s) q = PoolSet st Pp q := by
    refine Set.ext fun p => ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hp, o, h1, h2, h8, e, ne⟩ => ?_⟩
    refine ⟨⟨hp, o, h1, h2, h8, ?_, ne⟩, o, h1, h2, h8, e, ne⟩
    rw [P.ksb] at e
    rcases P.1.2.2 _ (Or.inr ⟨o, h1, h2, h8, rfl⟩) with same | zero
    · exact same.symm.trans e
    · exact absurd (e.symm.trans zero) ne
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q := by
    refine S1aR2.ofActivePools ?_
    have h := R0.activePools
    rwa [pools] at h
  have P' := P
  obtain ⟨⟨arm, tab, vz⟩, blk, fu, -, -, -, kt, -⟩ := P'
  obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of arm.1 (S1aArmCol.ofTZ tab D.ch.col)
  exact ⟨Ub', hsub, ⟨S1aChain.ofParts (by rw [tab.1]; exact D.ch.del) fu (arm.2.2.2.1 D.ch.vcc) arm.1 arm.2.1 blk
    D.ch.hc0 D.ch.ts (by rw [tab.1]; exact D.ch.hks) hC hK (arm.devFr D.ch.df) R' kt
    (D.ch.hik.keep ⟨EdgeKeepOn.ofVsZ D.ch.r2 vz, arm.hiRoots D.ch.r2.highHeaders⟩), DelIn.ofArmIn D.I P⟩, P.ksb⟩

set_option maxHeartbeats 8000000 in
/-- **`Configure` over `Null` old slots with a zero buffer address ends in `S1aKD`** (module docstring). -/
theorem S1aChainD.cfgKD (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null)
    (hv : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hb : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64) (blk call don fp : Bool) (buf : U64)
    (hbuf0 : tcb.arg st s { length := len, buf, call, slot, extra } 2#u64 = ok 0#u64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s1 _ =>
      S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s s1 ⦄ := by
  have R := D.ch.r2.relabel D.I.del.heap D.ch.hik
  have W := HiDelTyR.ofR2 R
  replace R := R.activePools
  have J0 := D.I.forHiDelR hPl W
  have z0 := W.finKZ (hPl := hPl) D.I
  have J := J0.withVsZ z0
  have z := z0.withVsZ
  have hPI := D.ch.r2.poolCaps.toIdx
  have ht := Dp.cap.2.1 t rfl
  have ptKs := D.ch.hks.ptAsWG D.ch.r2.footprint D.ch.sys.ly.ksw (D.ch.r2.footprint.fit D.I.del.heap)
  have hl5 : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
      lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
      lbl = fl4_abi.label.TCBSetTimeoutEndpoint := Or.inr (Or.inr (Or.inr (Or.inl hl)))
  have post := syscall.decode_invocation.cfg_postE hA hPl D Dp P hc hv hb a hl len blk call don fp buf hbuf0
    (E := fun q => Ty q ∧ FrUb st Uq OS q ∧ IrqN st (L.ksb q) q ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq q ∧
      (∀ y ∈ OS, S1aR2Reads (capA st s y) → capA st q y = capA st s y))
    ⟨D.I.ty, D.I.fu, D.I.irq, D.I.vty, fun _ _ _ => rfl⟩
    (fun s1 _ _ _ kb vk ds _ h => ⟨D.I.tyk s s1 h.1 vk, h.2.1.keepO ds.1, IrqN.ofK D.I rfl kb h.2.2.1 ds.1,
      h.2.2.2.1.keepZ ds.2, fun y hy rd => (ds.1.capA hy).trans (h.2.2.2.2 y hy rd)⟩)
    (fun _ _ s2 _ _ vk os R2 _ _ => ⟨D.I.tyk s s2 D.I.ty vk, R2.fu, by rw [R2.jv.ksb]; exact R2.irq, R2.jv.2,
      fun y hy _ => os.capA hy⟩)
    (fun index _ s2 s3 a2 a3 nc src r which h R2 _ null hsrc valid run _ _ _ _ stays _ => by
      have RI : DelR st H Cs OS Vc Uq Ac Ty ia ie s s2 := { R2 with ty := h.1 }
      have hi : index.val < 7 := by
        rcases which with rfl | rfl <;> simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]
      have hi2 : index.val ≠ 2 := by
        rcases which with rfl | rfl <;> simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]
      have hi5 : index.val ≠ 5 := by
        rcases which with rfl | rfl <;> simp [layout.tcb.SLOT_CTABLE, layout.tcb.SLOT_VTABLE]
      have d := tcb.install_tcb_cap.delR D.I RI (a := a2) (slot := slot) (nc := nc) (src := src) ht hi hi2 P.src
        (fun _ => hsrc) (fun _ => valid) hi5
      rw [run, WP.spec_ok] at d
      refine ⟨d.ty, d.fu, by rw [d.jv.ksb]; exact d.irq, d.jv.2, fun y hy rd => ?_⟩
      have e2 := h.2.2.2.2 y hy rd
      have rd2 : S1aR2Reads (capA st s2 y) := by rw [e2]; exact rd
      have ne : y ≠ slotIdx t index := fun e => by rw [e, null] at rd2; exact rd2
      rcases stays y hy ne with same | other
      · exact same.trans e2
      · exact absurd rd2 other.1)
    (fun _ x y a2 a3 r h R2 _ null run _ _ keep => by
      have RI : DelR st H Cs OS Vc Uq Ac Ty ia ie s x := { R2 with ty := h.1 }
      have hx := RI.slot D.I ht (i := layout.tcb.SLOT_BUFFER) (by simp [layout.tcb.SLOT_BUFFER])
      have d := cdt.delete.delR D.I (a := a2) RI hx
      rw [run, WP.spec_ok] at d
      refine ⟨d.ty, d.fu, by rw [d.jv.ksb]; exact d.irq, d.jv.2, fun z hz rd => ?_⟩
      have e2 := h.2.2.2.2 z hz rd
      have ne : z ≠ slotIdx t layout.tcb.SLOT_BUFFER := fun e => by rw [← e2, e, null] at rd; exact rd
      exact (keep z hz ne).trans e2)
    (fun x y h bk kx ky vk os run _ => by
      refine ⟨D.I.tyk x y h.1 vk, h.2.1.keepO os, IrqN.ofK D.I kx (ky.trans kx.symm) h.2.2.1 os, ?_,
        fun z hz rd => (os.capA hz).trans (h.2.2.2.2 z hz rd)⟩
      have e := obj.Tcb.set_ipc_buffer.wr (st := st) x t 0#u64
      rw [run, WP.spec_ok] at e
      subst e
      have q := bk.1.choose_spec.choose_spec
      have vt := h.2.2.2.1
      have w : WritesIn st x (L.wr x (core.num.U64.wrapping_add t 3512#u64) 0#u64)
          (· = core.num.U64.wrapping_add t 3512#u64) :=
        writesIn_wr (field_aligned (q.tcbs t ht) (by simp) (by simp))
      have fr : ∀ z ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3512 →
          L.mem (L.wr x (core.num.U64.wrapping_add t 3512#u64) 0#u64) (core.num.U64.wrapping_add z K) =
            L.mem x (core.num.U64.wrapping_add z K) := fun z hz K h1 h2 h3 =>
        w.mem_eq (field_aligned (q.tcbs z hz) h1 h2) fun e =>
          field_ne (K1 := K) (K2 := 3512#u64) (q.tcbs z hz) (q.tcbs t ht) h1 (by simp) (fun _ => by simpa using h3) e
      exact vt.keep ⟨L.ksb_wr _ _ _, fun b hb => w.mem_eq (vt.w hb).1 fun e =>
          out_ne_field (q.omega _ (vt.w hb).2.1) ht (q.tcbs t ht) (K := 3512#u64) (by simp) (by rw [e]),
        fun z hz => fr z hz 3664#u64 (by simp) (by simp) (by simp),
        fun z hz => fr z hz 3672#u64 (by simp) (by simp) (by simp),
        fun z hz => Or.inl (by
          rw [DPF.slot_cap_dec, DPF.slot_cap_dec, (os _ (D.I.del.vc.bcov z hz)).1, (os _ (D.I.del.vc.bcov z hz)).2.1])⟩)
    (fun x y h bk kx ky vk os run _ => by
      refine ⟨D.I.tyk x y h.1 vk, h.2.1.keepO os, IrqN.ofK D.I kx (ky.trans kx.symm) h.2.2.1 os, ?_,
        fun z hz rd => (os.capA hz).trans (h.2.2.2.2 z hz rd)⟩
      have f := K8.sched.reschedule_required.kw8 (st := st) (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) x
        bk.1.choose_spec.choose_spec
      rw [run, WP.spec_ok] at f
      exact h.2.2.2.1.keep (VKeep.of_kwd8 D.I.del.os D.I.del.vc D.I.del.sca bk.1.choose_spec.choose_spec bk.2.2.1.1
        bk.2.2.2.2.sub (fun _ he => absurd he (Set.notMem_empty _)) h.2.2.2.1 (K8.Foot.d f)))
  have r2 := syscall.decode_invocation.tcbInstall_phi hA J z hPI Dp P D.ch.sys D.ch.sym
    (Φ := S1aTcbKeep st H OS Pt (PoolSet st Pp s) Tb Hr Te Kt Lv Re bits hPl.ipa s)
    ⟨D.ch.r2.activePools.toDelKeep, .refl s⟩
    (fun s1 ds1 => S1aTcbSteps.r2 (Re := Re) (Kt := Kt) (Ac := Ac) (ia := ia) (ie := ie) (s1 := s1) (t := t)
      (slot := slot) J (fun _ h => h.vsCap) hPl D.ch.r2.place ptKs z hPI ht P.src P.core0 D.ch.r2.capRefs.refs ds1.1)
    a hl5 len blk call don fp buf
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (syscall.decode_invocation.configure_armQIAt hA J0 z0 hPI Dp P D.ch.sys D.ch.sym a hl len blk call don fp buf)
    (syscall.decode_invocation.tcbInstall_ktZ hA D.I hPl W hPI Dp P D.ch.sys D.ch.sym D.ch.hks R D.ch.sep a hl5
      len blk call don fp buf)) r2) post) ?_
  intro r h
  obtain ⟨_, s1, _⟩ := r
  obtain ⟨⟨⟨⟨arm, tab⟩, kt, vz⟩, keep⟩, -, -, -, blk, ty, fu, irq, vt, reads⟩ := h
  have In : ArmInPost st Ty H Cs OS Vc Uq Pt Kt hPl.ipa ia ie Ac s s1 :=
    ⟨⟨arm, tab, vz⟩, blk, fu, irq, ty, fun _ => vt, (S1aDelKt.ex kt).1, (S1aDelKt.ex kt).2⟩ -- audit:anon-ok (a post-state conjunction, not a record)
  exact D.ofArmInRt In keep.1 fun p ⟨y, hy, m, a, eq⟩ => ⟨y, hy, m, a, (reads y hy (by rw [eq]; trivial)).trans eq⟩

end Fl4ProofsA64.P1.W7.R.ST
