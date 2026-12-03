/-
P1 (aarch64): the kernel-table / Untyped separation (`S1aKtUt`) across the arms that delete nothing: the
slot-keeping invocations, IrqControl, the endpoint send, cache maintenance, the page-table and frame invocations
and ASIDPool Assign (A64-S1A gen 41).

None of them writes a new Untyped extent: each slot keeps its capability, takes a derived copy of one, or takes a
capability that is not Untyped. Named premises: [P] `MaxSpi` (IrqControl, as in its top).
-/
import Fl4ProofsA64.P1.S1aKtUt
import Fl4ProofsA64.P1.S1aR2KeepArms
import Fl4ProofsA64.P1.S1aR2Frame
import Fl4ProofsA64.P1.S1aR2MapDispatch
import Fl4ProofsA64.P1.S1aR2FrameMapPost
import Fl4ProofsA64.P1.S1aR2FrameUnmapPost
import Fl4ProofsA64.P1.S1aR2UnmapPost
import Fl4ProofsA64.P1.S1aR2AccessPost
import Fl4ProofsA64.P1.S1aHiAsg

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Rp Nt Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- Each slot keeps its capability or takes one that is not Untyped. -/
theorem S1aKtUt.slots {s q : S} (h : S1aKtUt st OS Kt s)
    (caps : ∀ y ∈ OS, capA st q y = capA st s y ∨ ∀ p b i d, capA st q y ≠ .Untyped p b i d) :
    S1aKtUt st OS Kt q := by
  intro k hk x hx p b i d cap
  rcases caps x hx with same | other
  · exact h k hk x hx p b i d (same.symm.trans cap)
  · exact absurd cap (other p b i d)

/-- One slot takes a capability that is not Untyped. -/
theorem S1aKtUt.at {s q : S} {slot : U64} {c : capability.Cap} (h : S1aKtUt st OS Kt s)
    (new : capA st q slot = c) (plain : ∀ p b i d, c ≠ .Untyped p b i d)
    (others : ∀ y ∈ OS, y ≠ slot → capA st q y = capA st s y) : S1aKtUt st OS Kt q :=
  h.slots fun y hy => by
    by_cases same : y = slot
    · exact Or.inr (by rw [same, new]; exact plain)
    · exact Or.inl (others y hy same)

theorem XferSlots.ktUt {s r : S} (h : XferSlots st OS s r) (sep : S1aKtUt st OS Kt s) : S1aKtUt st OS Kt r := by
  rcases h with same | ⟨src, hs, dest, hd, ne, -, ⟨q, c, derived, new⟩, turned, others⟩
  · exact sep.slots fun y hy => Or.inl (same y hy)
  have old := S1aKtUt.iff_capInv.mp sep
  have rel := objects.derive_cap.fe (st := st) q src (capA st s src)
  rw [derived, WP.spec_ok] at rel
  refine S1aKtUt.iff_capInv.mpr fun y hy => ?_
  by_cases at_dest : y = dest
  · rw [at_dest, new]
    exact S1aKtUtCap.fe (rel c rfl) (old src hs)
  by_cases at_src : y = src
  · rw [at_src]
    rcases turned with same | ⟨p, b, i, d, i', before, after, -⟩
    · rw [same]
      exact old src hs
    · intro p' b' j d' cap
      rw [after] at cap
      cases cap
      exact old src hs p b i d before
  rw [others y hy at_src at_dest]
  exact old y hy

theorem IrqSlots.ktUt {s r : S} (h : IrqSlots st OS s r) (sep : S1aKtUt st OS Kt s) : S1aKtUt st OS Kt r :=
  sep.slots fun y hy => (h y hy).imp id fun ⟨_, i, new⟩ p b j d cap => by rw [new] at cap; cases cap

/-- The slot-keeping invocations keep the separation. -/
theorem syscall.decode_invocation.keepSlots_ktUt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot lbl : U64} (sep : S1aKtUt st OS Kt s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap)
    (arm : DecArmR2Keep cap lbl) (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aKtUt st OS Kt s' ⦄ := by
  have close {m : Result ((core.result.Result Unit error.Exc) × S × A)}
      (top : m ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄) :
      m ⦃ _ s' _ => S1aKtUt st OS Kt s' ⦄ :=
    WP.spec_mono top fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact sep.keep d.2.2.2
  rcases arm with ⟨m, b, sd, rv, rfl⟩ | ⟨t, rfl, hl | hl⟩ |
    ⟨v, rfl, hl | hl | hl | hl | hl | hl | hl⟩ | ⟨p, sz, r, d, m, e, asid, va, rfl, hl⟩
  · exact close (syscall.decode_invocation.ntfn_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
  · exact close (syscall.decode_invocation.suspend_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.readRegs_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.run_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.ackVppi_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.setTcb_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.getAddr_armSAt I D P B Y hks a hl len blk call don fp buf)

/-- IrqControl keeps the separation. -/
theorem syscall.decode_invocation.irqCtl_ktUt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (sep : S1aKtUt st OS Kt s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .IrqControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok .IrqControl) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra ⦃ _ s' _ =>
      S1aKtUt st OS Kt s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.irqCtl_armSAt hA hM I D P B Y hcap a lbl len blk call don fp buf)
    fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact d.2.2.2.ktUt sep

/-- The endpoint send keeps the separation. -/
theorem syscall.decode_invocation.endpoint_ktUt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot e b : U64} {sd rv g gr : Bool} (sep : S1aKtUt st OS Kt s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ _ s' _ => S1aKtUt st OS Kt s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ep_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
    fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact d.2.2.2.ktUt sep

/-- Cache maintenance keeps the separation. -/
theorem syscall.decode_invocation.cache_ktUt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (sep : S1aKtUt st OS Kt s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hA : P0.ArchTotal ar) (a : A) {lbl : U64} (arm : DecArmR2Cache cap lbl)
    (len slot : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aKtUt st OS Kt s' ⦄ :=
  syscall.decode_invocation.cacheInvariant sep
    (WP.spec_mono (sched.set_thread_state.unmMid I D) fun _ mid => sep.keep mid.1.k)
    hA a arm len slot blk call don fp buf

/-- PageTable Map keeps the separation. -/
theorem syscall.decode_invocation.pageTableMap_ktUt (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr oldAsid oldVa : U64} {mapped : Bool}
    (sep : S1aKtUt st OS Kt s) (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mapped oldAsid oldVa) extra)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr mapped oldAsid oldVa))
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr mapped oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ => S1aKtUt st OS Kt q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  cases mapped
  · have old := okinj ((capA_eq s slot).symm.trans cap)
    have al := (h.footprint ptr (h.pageTables slot P.src ptr false oldAsid oldVa old)).1
    refine WP.spec_mono (vspace.decode_page_table.mapExactEffect hPl h vr P D (canon_pt cap) al a len buf) ?_
    rintro ⟨_, q, _⟩ (eq | ⟨tag, event⟩)
    · change q = s at eq
      subst q
      exact sep
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, write⟩ := event.edit
      exact sep.at write.cap (fun _ _ _ _ bad => by cases bad) write.other
  · refine WP.spec_mono (vspace.decode_page_table.mapMappedKeeps (st := st) (ar := ar)
      (s := s) (slot := slot) (ptr := ptr) (oldAsid := oldAsid) (oldVa := oldVa) (extra := extra) a len buf) ?_
    rintro ⟨_, q, _⟩ eq
    change q = s at eq
    subst q
    exact sep

/-- PageTable Unmap keeps the separation. -/
theorem syscall.decode_invocation.pageTableUnmap_ktUt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr asid va : U64} {mapped : Bool}
    (sep : S1aKtUt st OS Kt s) (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mapped asid va) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr mapped asid va))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr mapped asid va)
      blk call don fp buf extra ⦃ _ q _ => S1aKtUt st OS Kt q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  cases mapped
  · refine vspace.decode_page_table.unmapUnmappedInvariant I D P cap sep ?_ a len buf
    intro q _ _ written others
    exact sep.at written (fun _ _ _ _ bad => by cases bad) others
  · have hiObj r (hr : r ∈ Hr) : H r = some (.other 13) := by
      rw [h.highRoots] at hr
      obtain ⟨x, hx, m, q, hc⟩ := hr
      exact h.highObjects x hx r m q hc
    refine WP.spec_mono (vspace.decode_page_table.unmapMappedEffect hA hPl h.core place I D P B cap h.pageTables
      h.eptRoots h.pageObjects h.highObjects hiObj ptKs a len buf) ?_
    rintro ⟨_, q, _⟩ (eq | cleared)
    · subst q
      exact sep
    · exact sep.at cleared.cap (fun _ _ _ _ bad => by cases bad) cleared.other

/-- Page Map keeps the separation. -/
theorem syscall.decode_invocation.frameMap_ktUt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (sep : S1aKtUt st OS Kt s)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (B : SysL st H Cs OS ia ie s) (dev : DevFrAl st OS s)
    {ptr rights oldAsid oldVa : U64} {sz : capability.FrameSize} {device mapped oldStage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped oldStage oldAsid oldVa))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) extra)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len slot
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      S1aKtUt st OS Kt q ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.frameMapExactEffect hA hPl h vr P B.sys.fr dev cap d
    a len blk call don fp buf) ?_
  rintro ⟨_, q, _⟩ (eq | ⟨tag, edit⟩)
  · change q = s at eq
    subst q
    exact sep
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, write⟩ := edit.edit
    refine sep.at write.cap (fun _ _ _ _ bad => ?_) write.other
    split at bad <;> cases bad

/-- Page Unmap keeps the separation. -/
theorem syscall.decode_invocation.frameUnmap_ktUt (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (sep : S1aKtUt st OS Kt s)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    {ptr rights asid va : U64} {sz : capability.FrameSize} {device mapped stage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped stage asid va))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped stage asid va) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame ptr sz rights device mapped stage asid va) blk call don fp buf extra ⦃ _ q _ =>
      S1aKtUt st OS Kt q ⦄ := by
  have old := okinj ((capA_eq s slot).symm.trans cap)
  let frame : vspace.FrameCap := ⟨ptr, sz, rights, device, mapped, stage, asid, va⟩
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono (vspace.decode_frame.unmapExactEffect hA hPl frame h place I d P.src old ptKs a len buf call) ?_
  rintro ⟨_, q, _⟩ ⟨start, -, effect, -, caps, -⟩
  have before : S1aKtUt st OS Kt start := sep.slots fun y hy => Or.inl (caps y hy)
  exact before.at effect.cap (fun _ _ _ _ bad => by cases bad) effect.other

/-- Page TestAndClearAccessed keeps the separation. -/
theorem syscall.decode_invocation.access_ktUt (hA : P0.ArchTotal ar) (f : vspace.FrameCap) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (sep : S1aKtUt st OS Kt s)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) extra)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTestAndClearAccessed len slot
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) blk call don fp buf extra ⦃ _ q _ =>
      S1aKtUt st OS Kt q ⦄ := by
  refine syscall.decode_invocation.accessRoute (Q := S1aKtUt st OS Kt) f ?_
  exact WP.spec_mono (vspace.decode_test_and_clear_accessed.exactWrite hA h I d P B Y ptKs a f call)
    fun _ effect => sep.slots fun y hy => Or.inl (effect.caps y hy)

/-- ASIDPool Assign keeps the separation: it rewrites a VSpace root cap. -/
theorem AsgPost.ktUt {s s' : S} (post : AsgPost st H OS s s') (sep : S1aKtUt st OS Kt s) : S1aKtUt st OS Kt s' :=
  sep.slots fun y hy => (post.cap y hy).imp id fun ⟨_, root⟩ p b i d cap => by
    rcases root with ⟨_, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [cap] at e <;> cases e

end Fl4ProofsA64.P1.W7.R.ST
