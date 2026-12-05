/-
P3 (aarch64, A64-P3 Lift 1b): **the decode-site facts of the IRQ arms from the record and the decode run**, discharging
the `IrqSetIRQHandler` / `IRQControl` issue premises.

* `JStage3A.cnSlot_of_covA`: a covered slot (`SlotCov`: a slot of a CNode cap held in `OS`) is a CNode slot of the typed
  heap, as the spec names it, and its CNode is no IRQ node. Discharges `hCsS` / `hss` / `hpn` (and the control slot's
  `hCs` / `hss`).
* `JStage3A.cnAbs_ofA`: any spec slot of the typed heap at a covered address is that one (the constructors' spec data are
  pinned by `AbsSlotA` and the address).
* `JStage3A.irqDest_ofA`: the issue's destination from the decode run (`extra0`, `lookup_target_slot`,
  `ensure_empty_slot`): its spec slot, null, off the IRQ nodes (`hCd` / `hsd` / `hdn` / `hpdn`).
* `irqInactive_ofRunA`: the decoder's `is_irq_active` false is `hact`.
* `irqMsi_acceptA`: the MSI decode accept lemma (`irqIssueMsiA`'s `hdec`); `irqMsi_mapA`: its `msi_map` equation from
  an `Ok` run of the decode.
* `irqOfLpi_ltA`, `irqOf_ltA`: the issued IRQ is below 5376.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftIrqIssueA
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P1.QueueDecIrq
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **A covered slot is a CNode slot off the IRQ nodes** (module docstring). -/
theorem JStage3A.cnSlot_of_covA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {y : U64} (h : SlotCov st OS s y) :
    ∃ (ss : Fl4SpecA64.CslotPtr) (ps : U64), ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length) ∧
      cslotAddrA ss = y ∧ ¬ IrqNodeA (L.ksb s) ps := by
  obtain ⟨z, hz, p, r, g, b, hc, i, hi, rfl⟩ := h
  have hzs : IsSlotA Z.th z := by
    by_contra hn
    have h0 := J.j5.2.2 z hz hn
    rw [hc] at h0; cases h0
  have wf := J.capWfA hzs
  have cv := J.capValidA hzs
  rw [hc] at wf cv
  have h64 : r.val < 64 := wf.1
  obtain ⟨hth, hr0⟩ := cv
  rw [Nat.mod_eq_of_lt h64] at hi
  refine ⟨(specPtr p, bitsOfA i.val r.val), p, rfl, by simpa using hth, ?_, fun hn => ?_⟩
  · unfold cslotAddrA
    rw [ofBl_bitsOfA _ _ (by omega), Nat.mod_eq_of_lt hi, ← slotIdx_addrA]
  · have e := J.j.1.place.irqK hth hn
    injection e with e
    exact hr0 e

/-- **The pinned spec slot at a covered address** (module docstring). -/
theorem JStage3A.cnAbs_ofA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {y : U64} (h : SlotCov st OS s y) {ss : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss) (hss : cslotAddrA ss = y) :
    ∃ ps : U64, (ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length)) ∧ ¬ IrqNodeA (L.ksb s) ps := by
  obtain ⟨ss', ps, h1, h2, h3, h4⟩ := J.cnSlot_of_covA h
  have e : ss = ss' :=
    cslotAddrA_inj J.j.1.place hAs ⟨ps, h1, Or.inl h2⟩ (hss.trans h3.symm)
  subst e
  exact ⟨ps, ⟨h1, h2⟩, h4⟩

/-- The extra cap the IRQ decoders read is the cap of the first extra slot, an `OS` slot. -/
theorem extra0_someA {extra : Aeneas.Std.Array obj.Slot 3#usize} {root : capability.Cap}
    (he : interrupt.extra0 st s extra = ok (some root)) :
    ∃ x ∈ extra.val, x ≠ 0#u64 ∧ root = capA st s x := by
  unfold interrupt.extra0 at he
  obtain ⟨x, hx, he⟩ := bind_eq_ok he
  obtain ⟨b, hb, he⟩ := bind_eq_ok he
  have hm : x ∈ extra.val := by
    have hlen : extra.val.length = 3 := by simp
    obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra 0#usize (by simp [hlen]))
    have ev : v = x := okinj (hv.symm.trans hx)
    rw [← ev, e]
    exact List.getElem_mem _
  unfold obj.Slot.is_null at hb
  have hb' : b = decide (x = 0#u64) := (okinj hb).symm
  by_cases h0 : x = 0#u64
  · rw [hb', decide_eq_true h0, if_pos rfl] at he
    cases okinj he
  · rw [hb', decide_eq_false h0] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    rw [capA_eq, bind_ok] at he
    exact ⟨x, hm, h0, (Option.some.inj (okinj he)).symm⟩

/-- **The issue's destination slot from the decode run** (module docstring). -/
theorem JStage3A.irqDest_ofA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {root : capability.Cap} {dest index depth : U64}
    (he : interrupt.extra0 st s extra = ok (some root))
    (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ())) :
    ∃ (sd : Fl4SpecA64.CslotPtr) (pd : U64), sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length) ∧
      cslotAddrA sd = dest ∧ capA st s dest = .Null ∧ ¬ IrqNodeA (L.ksb s) pd := by
  obtain ⟨x, hx, hx0, hroot⟩ := extra0_someA he
  have hxO := hext x hx hx0
  have hwv : CapWfA root ∧ CapValidA Z.th root := by
    by_cases hs : IsSlotA Z.th x
    · rw [hroot]; exact ⟨J.capWfA hs, J.capValidA hs⟩
    · rw [hroot, J.j5.2.2 x hxO hs]
      exact ⟨trivial, trivial⟩
  unfold cspace.lookup_target_slot at hslot
  have hl := lookup_slot_for_cnode_op_refinesA (L := L) Z.th s σ J.j.1.st J.j.1.cv false root (absCapA root)
    ⟨hwv.1, CapEqA.of_abs rfl⟩ hwv.2 index depth
  obtain ⟨e1, -, hrel⟩ := post_of_okA hl hslot
  cases e1 with
  | error _ => exact hrel.elim
  | ok dsl =>
    obtain ⟨hd, pd, hpd1, hpd, hcr⟩ := hrel
    refine ⟨dsl, pd, hpd1, hpd, hd.symm, ?_, noIrq_of_cnRefA J.j.1.place J.j.1.cv hwv.2 hcr⟩
    unfold cdt.ensure_empty_slot at hempty
    rw [capA_eq, bind_ok] at hempty
    obtain ⟨b, hb, h⟩ := bind_eq_ok hempty
    generalize hc : capA st s dest = c at hb ⊢
    cases c <;> first
      | rfl
      | (unfold capability.Cap.is_null at hb
         have e : b = false := (okinj hb).symm
         rw [e] at h
         simp only [Bool.false_eq_true, ↓reduceIte] at h
         cases okinj h)

/-- The decoder's `is_irq_active` false is the IRQ state word `0`. -/
theorem irqInactive_ofRunA {irq : U64} (h : interrupt.is_irq_active st s irq = ok false) :
    L.mem s (irqWordA (L.ksb s) irq) = 0#u64 := by
  have off : interrupt.state_off irq = ok (irqOffA irq) := by
    have const : layout.ks.IRQ_STATE = ok 224#u64 :=
      eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.ks.IRQ_STATE.spec
    unfold interrupt.state_off irqOffA
    simp only [lift, bind_ok, const]
  unfold interrupt.is_irq_active interrupt.irq_state at h
  rw [off, bind_ok, eq_of_spec_fd (obj.ks_get.spec (L := L) s _), bind_ok] at h
  have e := okinj h
  rw [interrupt.IRQ_INACTIVE] at e
  unfold irqWordA
  simpa [bne_eq_false_iff_eq] using e

/-- An SPI / banked id up to `max_spi` names an IRQ below 5376. -/
theorem irqOf_ltA (hM : MaxSpi ar) {id cpu max irq : U64} (hm : ar.max_spi a = ok max) (hi : ¬ id > max)
    (hnum : layout.irq.of id cpu = ok irq) : irq.val < 5376 :=
  post_of_okA (P := fun i : U64 => i.val < 5376) (Fl4ProofsA64.P1.layout.irq.of.lt cpu (le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm))) hnum

/-- An LPI `n < NUM_LPIS` is an IRQ below 5376. -/
theorem irqOfLpi_ltA {n base irq : U64} (hn : ¬ n >= layout.irq.NUM_LPIS) (hb : layout.irq.LPI_BASE = ok base)
    (h : base + n = ok irq) : irq.val < 5376 := by
  have e : base = 5120#u64 := post_of_okA (P := fun v : U64 => v = 5120#u64) Fl4ProofsA64.P0.Consts.layout.irq.LPI_BASE.spec hb
  have hn' : n.val < 256 := by
    simp only [layout.irq.NUM_LPIS, ge_iff_le, not_le] at hn; scalar_tac
  subst e
  have := post_of_okA (P := fun v : U64 => v.val = (5120#u64 : U64).val + n.val) (U64.add_spec (x := 5120#u64) (y := n) (by scalar_tac)) h
  scalar_tac

/-- **`ARMIRQIssueIRQHandlerMSI`'s accepted decode** (module docstring): the checks pass, `msi_map` answers `0`, and the
program is the Restart then `invoke_irq_control` at `msi_map`'s arch state. -/
theorem irqMsi_acceptA {extra : Aeneas.Std.Array obj.Slot 3#usize} {len buf slot : U64}
    {root : capability.Cap} {nid device event index d cpu nodes base irq dest : U64} {a1 : A}
    (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 6#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok nid)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok device)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok event)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok index)
    (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok d)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok cpu)
    (hn : ¬ nid >= layout.irq.NUM_LPIS)
    (hks : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) (hcpu : ¬ cpu >= nodes)
    (hbase : layout.irq.LPI_BASE = ok base) (hirq : base + nid = ok irq)
    (hactive : interrupt.is_irq_active st s irq = ok false)
    (hslot : cspace.lookup_target_slot st s root index (d &&& 255#u64) = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
    (hmsi : ar.msi_map a irq device event cpu = ok (0#u64, a1)) :
    interrupt.decode_irq_control st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerMSI len slot buf extra = (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let (s2, a2) ← interrupt.invoke_irq_control st ar s1 a1 irq dest slot
      ok (.Ok (), s2, a2)) := by
  unfold interrupt.decode_irq_control
  rw [if_pos rfl]
  unfold interrupt.decode_irq_control_msi
  simp only [cur_thread_ok, bind_ok, he, if_pos hlen, h0, h1, h2, h3, h4, h5, lift, if_neg hn, hks, if_neg hcpu,
    hbase, hirq, hactive, hslot, hempty, P1.irq_branch_ok, Bool.false_eq_true, ↓reduceIte, hmsi, uncurry_apply_pair]
  all_goals rfl

/-- **`msi_map` from the decode run** (module docstring): where the checks pass and the MSI decode returns `Ok`,
`msi_map` answered `0` (`irqIssueMsiA`'s `msi_map` equation). -/
theorem irqMsi_mapA {extra : Aeneas.Std.Array obj.Slot 3#usize} {len buf slot : U64}
    {root : capability.Cap} {nid device event index d cpu nodes base irq dest : U64} {s3 : S} {a3 : A}
    (he : interrupt.extra0 st s extra = ok (some root)) (hlen : len ≥ 6#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok nid)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok device)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok event)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok index)
    (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok d)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok cpu)
    (hn : ¬ nid >= layout.irq.NUM_LPIS)
    (hks : obj.ks_get st s layout.ks.NUM_NODES = ok nodes) (hcpu : ¬ cpu >= nodes)
    (hbase : layout.irq.LPI_BASE = ok base) (hirq : base + nid = ok irq)
    (hactive : interrupt.is_irq_active st s irq = ok false)
    (hslot : cspace.lookup_target_slot st s root index (d &&& 255#u64) = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
    (hrun : interrupt.decode_irq_control st ar s a fl4_abi.label.ARMIRQIssueIRQHandlerMSI len slot buf extra =
      ok (.Ok (), s3, a3)) :
    ∃ a1, ar.msi_map a irq device event cpu = ok (0#u64, a1) := by
  unfold interrupt.decode_irq_control at hrun
  rw [if_pos rfl] at hrun
  unfold interrupt.decode_irq_control_msi at hrun
  simp only [cur_thread_ok, bind_ok, he, if_pos hlen, h0, h1, h2, h3, h4, h5, lift, if_neg hn, hks, if_neg hcpu,
    hbase, hirq, hactive, hslot, hempty, P1.irq_branch_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨⟨code, a1⟩, hmsi, hrest⟩ := bind_eq_ok hrun
  by_cases hc : code = 0#u64
  · exact ⟨a1, by rw [hmsi, hc]⟩
  exfalso
  simp only [uncurry_apply_pair] at hrest
  split at hrest
  · exact hc rfl
  · cases okinj hrest
  · cases okinj hrest
  · simp only [error.illegal, bind_ok] at hrest
    cases okinj hrest

end

end

end Fl4ProofsA64.P3
