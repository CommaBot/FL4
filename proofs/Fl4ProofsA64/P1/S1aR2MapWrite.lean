/-
P1 (aarch64): exact descriptor and capability effects of Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.MdbEptMapQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Vc Ub : Set U64}
  {s : S} {x : U64}

/-- A decoded cap rewrite preserves every VSpace word and all other cap slots. -/
theorem obj.Slot.set_cap.exactMap
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (hx : x ∈ OS) {written decoded : capability.Cap}
    (cap : CapRt.decodeF (CapRt.encodeF written).1 (CapRt.encodeF written).2 = decoded) :
    obj.Slot.set_cap st x s written ⦃ q =>
      L.ksb q = L.ksb s ∧ VsKeep st (L.ksb s) Pt s q ∧ capA st q x = decoded ∧
      (∀ y ∈ OS, y ≠ x → capA st q y = capA st s y) ⦄ := by
  rw [set_cap_eq (CapRt.encode_eq written), WP.spec_ok]
  obtain ⟨mem, _, _⟩ := wr2_cap (st := st) (s := s) vr os hx
    (w0 := ⟨(CapRt.encodeF written).1⟩) (w1 := ⟨(CapRt.encodeF written).2⟩)
  refine ⟨by rw [L.ksb_wr, L.ksb_wr], mem, ?_, fun y hy ne => capA_wr2_other os hx hy ne⟩
  apply capA_wr2_self os hx
  rw [CapRt.decode_eq]
  exact congrArg ok cap

/-- Restarting the caller before the Map cap update keeps the old VSpace
words and all other cap slots through both steps. -/
theorem sched.set_thread_state.mapCap {Cs U Ac : Set U64} {c : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (hx : x ∈ OS)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ q =>
      ∀ written decoded : capability.Cap,
        CapRt.decodeF (CapRt.encodeF written).1 (CapRt.encodeF written).2 = decoded →
        obj.Slot.set_cap st x q written ⦃ out =>
          L.ksb out = L.ksb s ∧ VsKeep st (L.ksb s) Pt s out ∧ capA st out x = decoded ∧
            (∀ y ∈ OS, y ≠ x → capA st out y = capA st s y) ⦄ ⦄ := by
  have queues := d.bxi.1.choose_spec.choose_spec
  refine WP.spec_mono (stt_vk vr queues queues.curT) fun q ⟨restart, same⟩ written decoded hc => ?_
  have vrq : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb q) Pt := by
    rw [restart.1]; exact vr
  refine WP.spec_mono (obj.Slot.set_cap.exactMap vrq os hx hc) fun out ⟨base, memory, cap, other⟩ => ?_
  rw [restart.1] at memory
  refine ⟨base.trans restart.1, same.trans memory, cap, ?_⟩
  intro y hy ne
  have eq := stt_capk os queues queues.curT restart y hy
  rw [capA_eq, capA_eq] at eq
  exact (other y hy ne).trans (okinj eq)

/-- The Map tail writes just the chosen descriptor and the invoked capability.
The old and new VSpace words agree outside the chosen descriptor slot. -/
structure S1aMapWrite (st : machine.Store S) [L : LawfulStore st]
    (OS Pt : Set U64) (s q : S) (x addr word : U64) (decoded : capability.Cap) : Prop where
  base : L.ksb q = L.ksb s
  memory : ∀ b, VsR (L.ksb s) Pt b → b ≠ addr → L.mem q b = L.mem s b
  descriptor : L.mem q addr = word
  cap : capA st q x = decoded
  other : ∀ y ∈ OS, y ≠ x → capA st q y = capA st s y

/-- Both the leaf installer and the table store preserve the exact cap result
when their descriptor address is in the VSpace footprint. -/
theorem S1aMapWrite.ofTail {m q : S} {addr word : U64} {decoded : capability.Cap}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (hx : x ∈ OS)
    (base : L.ksb m = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s m)
    (cap : capA st m x = decoded) (other : ∀ y ∈ OS, y ≠ x → capA st m y = capA st s y)
    (target : PtW Pt addr) (writes : WritesIn st m q (· = addr)) (stored : L.mem q addr = word) :
    S1aMapWrite st OS Pt s q x addr word decoded := by
  have kept y (hy : y ∈ OS) : capA st q y = capA st m y := by
    have eq := capk_vsr vr os (writes.mono fun b e => Or.inl (e.symm ▸ target)) y hy
    rw [capA_eq, capA_eq] at eq
    exact okinj eq
  exact ⟨writes.1.trans base,
    fun b hb ne => (writes.mem_eq (vr.al b hb) ne).trans (mem b hb),
    stored, (kept x hx).trans cap, fun y hy ne => (kept y hy).trans (other y hy ne)⟩

section stage2

variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1600000 in
/-- The Stage-2 installer always ends with the supplied leaf word. A
break-before-make clear may precede this final store. -/
theorem ept.install_s2_leaf.exactWord (hA : P0.ArchTotal ar) {lu : ept.S2Slot} (al : Aligned lu.slot)
    (s : S) (a : A) (e root asid ipa ptr : U64) (dev : Bool) (attr : U64) :
    ept.install_s2_leaf st ar s a lu e root asid ipa ptr dev attr ⦃ r =>
      WritesIn st s r.1 (· = lu.slot) ∧ L.mem r.1 lu.slot = e ⦄ := by
  have write (q : S) (frame : WritesIn st s q (· = lu.slot)) :
      st.write q lu.slot e ⦃ out => WritesIn st s out (· = lu.slot) ∧ L.mem out lu.slot = e ⦄ :=
    WP.spec_mono (LawfulStore.write_spec q lu.slot e) fun out eq => by
      subst out
      exact ⟨frame.trans1 (writesIn_wr al), L.mem_wr_same al⟩
  have install (op : Result A) (total : op ⦃ _ => True ⦄) (q : S)
      (frame : WritesIn st s q (· = lu.slot)) :
      (do let aq ← op; let out ← st.write q lu.slot e; ok (out, aq)) ⦃ r =>
        WritesIn st s r.1 (· = lu.slot) ∧ L.mem r.1 lu.slot = e ⦄ :=
    WP.spec_bind total fun aq _ => WP.spec_bind (write q frame) fun out result => (WP.spec_ok _).2 result
  have clear : st.write s lu.slot 0#u64 ⦃ q => WritesIn st s q (· = lu.slot) ⦄ :=
    WP.spec_mono (LawfulStore.write_spec s lu.slot 0#u64) fun q eq => by subst q; exact writesIn_wr al
  unfold ept.install_s2_leaf
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun old _ => ?_
  refine WP.spec_bind (P0.ept.is_leaf.p0 old lu.shift) fun b _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => install _ (by copT) s (WritesIn.refl s _))
  refine spec_ite (fun _ => ?_) (fun _ =>
    WP.spec_bind clear fun q frame => WP.spec_bind (hA.invalidate_stage2_page a asid ipa) fun _ _ =>
      install _ (by copT) q frame)
  refine WP.spec_bind P0.ept.S2_BBM_MASK.p0 fun mask _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (write s (WritesIn.refl s _)) fun q hw => ?_
    refine WP.spec_bind (hA.invalidate_stage2_page a asid ipa) fun _ _ => (WP.spec_ok _).2 hw
  · refine WP.spec_bind clear fun q frame => ?_
    refine WP.spec_bind (hA.invalidate_stage2_page a asid ipa) fun _ _ => install _ (by copT) q frame

end stage2

end Fl4ProofsA64.P1.W7.R.ST
