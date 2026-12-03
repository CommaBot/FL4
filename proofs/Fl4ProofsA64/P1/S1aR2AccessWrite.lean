/-
P1 (aarch64): the exact memory and slot effects of TestAndClearAccessed.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aHiTca
import Fl4ProofsA64.P1.S1aR2Contract

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add
local notation "clearAF" => (fun w : U64 => w &&& ~~~1024#u64)

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Cs Vc Ub U Ac Rp Nt : Set U64}
  {Lv Re bits : U64 → Nat} {s q : S} {n slot : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap}

/-- The access-flag operation keeps cap slots, ASID table and HighVSpace
headers. Each other VSpace word is kept or has only the access bit cleared. -/
structure S1aAccessWrite (st : machine.Store S) [L : LawfulStore st]
    (OS Pt Hr : Set U64) (s q : S) : Prop where
  table : TabKeep st s q
  headers : HrW st Hr s q
  caps : ∀ x ∈ OS, capA st q x = capA st s x
  memory : ∀ b, PtW Pt b → L.mem q b = L.mem s b ∨ L.mem q b = clearAF (L.mem s b)

private theorem S1aAccessWrite.refl : S1aAccessWrite st OS Pt Hr s s :=
  ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

private theorem vspace.reply1.afterAccessWrite
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    {addr : U64} (loc : PtW (TbO Tb Hr) addr) (call : Bool) (rv : U64) :
    vspace.reply1 st (L.wr s addr (clearAF (L.mem s addr))) (L.curW s) call rv
      ⦃ out => S1aAccessWrite st OS Pt Hr s out ⦄ := by
  have foot := ptw_mono (tbo_sub.trans h.place.tables) loc
  have al := I.del.vr.al addr (Or.inl foot)
  let mid := L.wr s addr (clearAF (L.mem s addr))
  have one : WritesIn st s mid (· = addr) := writesIn_wr al
  have writes : WritesIn st s mid (PtW Pt) := one.mono (fun _ eq => eq.symm ▸ foot)
  have tbl := TabKeep.ofW I.del.vr writes ptKs
  obtain ⟨⟨sys, _⟩, kept⟩ := PtW.sysK P.heap P.os I.del.vr B Y D.bxi.blk writes
  have capWords b (hb : PtW Pt b) : W7.CapW H.tcbs H.omega H.frame b :=
    Or.inr ⟨I.del.vr.om b (Or.inl hb), I.del.vr.sg b (Or.inl hb)⟩
  have queues := (blk_of_capw D.bxi.blk writes capWords).1
  have cur : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have runnable : ¬ BlockedR (L.mem mid (stA (L.curW s))) := by
    rw [(capw_cur D.bxi.blk writes capWords (L.curW s) cur).2.2]
    exact nbr_runnable D.run
  have vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb mid) Pt := by
    rw [tbl.1]; exact I.del.vr
  rw [vspace.reply1_eq]
  refine WP.spec_mono (vcpu.reply1.dfKn (Ko := ∅) queues cur runnable call rv) fun out ⟨reply, _⟩ => ?_
  obtain ⟨caps, tab⟩ := reply.osTab P.heap P.os queues.bxi sys vr P.core0
  have final b (hb : PtW Pt b) : L.mem out b = L.mem mid b :=
    reply.w.mem_eq (vr.al b (Or.inl hb)) (fun hw => DfW.notPtW queues.1.choose_spec.choose_spec vr hw hb)
  refine ⟨tbl.trans tab, ?_, fun x hx => (caps.capA hx).trans (kept.capA hx), ?_⟩
  · intro root hr
    have header : PtW Pt (wa root 4088#u64) :=
      ⟨root, h.place.tables (h.place.high.sub hr), 4088#u64, by decide, by decide, rfl⟩
    exact (final _ header).trans (one.mem_eq (I.del.vr.al _ (Or.inl header))
      (fun eq => h.place.high.tbo loc root hr eq.symm))
  · intro word hb
    by_cases eq : word = addr
    · subst word
      exact Or.inr ((final _ hb).trans (L.mem_wr_same al))
    · exact Or.inl ((final _ hb).trans (one.mem_eq (I.del.vr.al _ (Or.inl hb)) eq))

set_option hygiene false in
local macro "accessError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 S1aAccessWrite.refl
  | (simp only [bind_ok, fl4_core_a64.error.illegal, fl4_core_a64.error.invalid_cap, fl4_core_a64.error.invalid_arg]
     exact (WP.spec_ok _).2 S1aAccessWrite.refl))

set_option maxHeartbeats 3800000 in
/-- The concrete accessed-bit decoder frames the cap and root slots and
changes only the access flag of the leaf it reaches. -/
theorem vspace.decode_test_and_clear_accessed.exactWrite (hA : P0.ArchTotal ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (a : A) (f : vspace.FrameCap) (call : Bool) :
    vspace.decode_test_and_clear_accessed st ar s a f call ⦃ r => S1aAccessWrite st OS Pt Hr s r.2.1 ⦄ := by
  unfold vspace.decode_test_and_clear_accessed
  refine spec_ite (fun _ => by accessError) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun _ => True) (by cases f.size <;> exact (WP.spec_ok _).2 trivial) ?_
  rintro ⟨size, blocks⟩ _
  simp only [uncurry_apply_pair]
  refine spec_ite (fun _ => by accessError) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => by accessError)
  refine spec_ite (fun _ => by accessError) (fun _ => ?_)
  refine WP.spec_bind (hA.hw_access_flag a) fun supported _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by accessError)
  refine WP.spec_bind (vspace.frame_root.ty h.core.stage1.sub rfl f.asid) fun root result => ?_
  rcases root with ⟨root, _⟩ | fault
  swap
  · accessError
  obtain ⟨reachable, level⟩ := result _ rfl
  try dsimp only
  refine WP.spec_bind (vspace.mapped_entry.leafSlot h.core.stage1.sub reachable level { f with size := size }) fun selected loc => ?_
  rcases selected with _ | lu
  · accessError
  obtain ⟨p, hp, off, bound, aligned, address, belowRoot⟩ := loc lu rfl
  have leaf : PtW (TbO Tb Hr) lu.slot :=
    ⟨p, ⟨hp.1, fun r => (Nat.ne_of_gt belowRoot) (h.place.high.lv p r)⟩, off, bound, aligned, address⟩
  rw [cur_thread_ok]
  dsimp only
  simp only [eq_of_spec_fd P0.Consts.vspace.D_AF.spec, lift, bind_ok]
  refine WP.spec_bind (LawfulStore.fetch_and_spec s lu.slot _) ?_
  rintro ⟨old, out⟩ wrote
  obtain ⟨read, state⟩ := Prod.mk.inj wrote
  subst old
  subst out
  try simp only [uncurry_apply_pair, bind_ok]
  have tail (r : U64) := vspace.reply1.afterAccessWrite h I D P B Y ptKs leaf call r
  split
  · exact WP.spec_bind (tail 1#u64) fun _ kept => (WP.spec_ok _).2 kept
  · exact WP.spec_bind (tail 0#u64) fun _ kept => (WP.spec_ok _).2 kept

end Fl4ProofsA64.P1.W7.R.ST
