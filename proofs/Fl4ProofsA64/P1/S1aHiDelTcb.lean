/-
P1 (aarch64, A64-S1A gen 41): the TCB deletion arms preserve the concrete deletion typing
used in `S1aHiDel`. The inputs and footprints are the existing deletion, stall, and restart
facts. No new named premises or case facts.
-/
import Fl4ProofsA64.P1.MdbDelArmQ
import Fl4ProofsA64.P1.S1aHiDel
import Fl4ProofsA64.P1.MdbSspArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Vc Ub Pt U Ac : Set U64}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option hygiene false in
/-- Preservation at a decode exit with no writes after its stall. -/
local macro "stalledTy" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 ty1
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 ty1))

set_option maxHeartbeats 4000000 in
/-- The buffer-slot deletion changes typing through `DelR`. The later field, slot and scheduler writes preserve it. -/
theorem tcb.install_buffer.s1aTy {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {t slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (hal : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) :
    tcb.install_buffer st ar s a t slot baddr buffer ⦃ r => Ty r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hx := R.slot I ht hi
  unfold tcb.install_buffer
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨R1, n1⟩
  try simp only [uncurry_apply_pair] at R1 n1 ⊢
  cases r with
  | Err ex =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 R1.ty
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (obj.Tcb.set_ipc_buffer.delR I R1 ht hal) fun s2 ⟨R2, k2⟩ => ?_
    obtain ⟨c, src⟩ := buffer
    try simp only [uncurry_apply_pair]
    refine WP.spec_bind (tcb.still_valid.soa s2 t slot c src) fun b hb => ?_
    refine WP.spec_bind (Pₘ := fun s3 => Ty s3 ∧ L.ksb s3 = L.ksb s0 ∧ SysL st H Cs OS ia ie s3 ∧
      ∃ Ac' : Set U64, BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3) ?_ ?_
    · split
      swap
      · exact (WP.spec_ok _).2 ⟨R2.ty, R2.jv.ksb, R2.sys, R2.jv.1.parts⟩
      rename_i valid
      obtain ⟨hnz, hsame, hthread⟩ := hb valid
      obtain ⟨hs, ⟨p, sz, rights, m, e, aid, va, rfl⟩, hw⟩ := hbuf hnz
      obtain ⟨_, _, _, _, _, source⟩ := soa_frame hsame
      have C : InsC (.Frame p sz rights false m e aid va) (capA st s2 src) := by rw [source]; exact InsC.frame
      have empty : capA st s2 (slotIdx t layout.tcb.SLOT_BUFFER) = .Null :=
        (k2.capA hx.1).trans (okinj ((capA_eq s1 _).symm.trans (n1 v rfl)))
      have apart : src ≠ slotIdx t layout.tcb.SLOT_BUFFER := fun eq => C.nn (eq ▸ empty)
      obtain ⟨_, blk2⟩ := R2.jv.1.parts
      have canon := I.del.dcan _ hx
      have hm := R2.sys.sys.stz.1.1.mdbS
      unfold cdt.insert
      rw [capA_eq, bind_ok]
      refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLVB I.del.heap I.del.os blk2 R2.sys R2.sym
        R2.vc hs hx.1 apart canon rfl empty
        (Or.inr ⟨Or.inr ⟨p, sz, rights, m, e, aid, va, rfl⟩,
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩)
        ⟨slot, hslot, by rw [soa_thread hthread]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw (fun h => by cases h) C
        (tcb_slot_notEptS I.del.heap ht hi (by simp [layout.tcb.SLOT_BUFFER])))
        (cdt.insert_with_cap.lrF I.del.os (LR.self s2) hs hx.1 apart canon rfl C.nn hw (hm.lnk I.del.os hs).2))
        (cdt.insert_with_cap.s1aTy I R2.ty hm hs hx.1 apart canon rfl C.nn hw)) ?_
      rintro s3 ⟨⟨⟨B3, _, _⟩, w, _⟩, ty3⟩
      exact ⟨ty3, w.1.trans R2.jv.ksb, B3, (Cur0R.capw7 R2.jv.1.1 w fun _ h => h).bxi⟩
    · rintro s3 ⟨ty3, kb3, B3, A3, hb3⟩
      refine WP.spec_bind (sched.cur_thread.spec s3) fun _ _ => ?_
      simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
      split
      swap
      · exact (WP.spec_ok _).2 ty3
      refine WP.spec_bind (sched.reschedule_required.dfK s3 hb3.blk) fun s4 ⟨_, w, lv⟩ => ?_
      have vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := kb3.symm ▸ I.del.vr
      have q := hb3.1.choose_spec.choose_spec
      have table := TabF.of vr q B3.ly.ksw h0
      have d : DF st H Cs (L.curW s3) ∅ s3 s4 := DF.ofKL w lv (LvF.none_le _)
      have keep := VsKeep.of_w vr.al d.w (fun b hV hD => hV.elim (DfW.notPtW q vr hD)
        (DfW.notAsW I.del.heap table vr q.nodes hD))
      exact (WP.spec_ok _).2 (I.tyk s3 s4 ty3 (kb3 ▸ keep))

/-- **The steps of the TCB install walks**, for any state predicate `Φ` carried through them: `G` and `B` are the
facts about the installed capability and buffer. -/
structure S1aTcbSteps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Ub Pt Ac : Set U64) (Ty : S → Prop) (ia ie : Nat) (s s1 : S) (t slot : U64) (Φ : S → Prop)
    (G : capability.Cap → Prop) (B : capability.Cap × obj.Slot → Prop) : Prop where
  keep : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
    OSKeep st OS q r → Φ r
  install : ∀ (q : S) (a : A) (index : U64) (nc : capability.Cap) (src : U64), Φ q →
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q → PoolR st OS s q → (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) →
    index.val < 7 → index.val ≠ 2 → index.val ≠ 5 → (src ≠ 0#u64 → src ∈ OS) →
    (nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) → G nc →
    tcb.install_tcb_cap st ar q a t slot index nc src ⦃ r => Φ r.2.1 ⦄
  buffer : ∀ (q : S) (a : A) (baddr : U64) (buffer : capability.Cap × obj.Slot), Φ q →
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q → baddr.val % 1024 = 0 →
    (buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) → B buffer →
    tcb.install_buffer st ar q a t slot baddr buffer ⦃ r => Φ r.2.1 ⦄
  unread : ∀ nc, (nc = .Null ∨ faults.valid_fault_handler nc = ok true) → G nc
  roots : ∀ cd vd cs vs : U64, cs ∈ OS → vs ∈ OS →
    tcb.derive_roots st s1 t cd vd cs vs ⦃ r => ∀ cc vc, r = .Ok (cc, vc) → G cc ∧ G vc ⦄
  high : ∀ x ∈ OS, ∀ p a, capA st s1 x = .HighVSpace p true a → G (.HighVSpace p true a)
  derived : ∀ baddr bslot : U64, bslot ∈ OS →
    tcb.derive_for_buffer st s1 baddr bslot ⦃ r => ∀ c src, r = .Ok (c, src) → B (c, src) ⦄

/-- With the trivial predicate the steps are the deletion typing's. -/
theorem S1aTcbSteps.trivial {s s1 : S} {t slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s) (ht : t ∈ H.tcbs) (hslot : slot ∈ OS)
    (h0 : 0#u64 ∈ Cs) :
    S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot (fun _ => True) (fun _ => True) (fun _ => True) where
  keep _ _ _ _ _ _ _ := True.intro
  install _ _ _ _ _ _ R Q Z hi hi2 hi5 hsrc hnc _ :=
    WP.spec_mono (tcb.install_tcb_cap.delRP I hKZ hPI R Q Z ht hi hi2 hslot hsrc hnc hi5) fun _ _ => True.intro
  buffer _ _ _ _ _ R hal hbuf _ :=
    WP.spec_mono (tcb.install_buffer.s1aTy I h0 R ht hslot hal hbuf) fun _ _ => True.intro
  unread _ _ := True.intro
  roots cd vd cs vs _ _ :=
    WP.spec_mono (tcb.derive_roots.tk s1 t cd vd cs vs) fun _ _ _ _ _ => ⟨True.intro, True.intro⟩
  high _ _ _ _ _ := True.intro
  derived baddr bslot _ := WP.spec_mono (tcb.derive_for_buffer.buf s1 baddr bslot) fun _ _ _ _ _ => True.intro

set_option maxHeartbeats 2000000 in
/-- With a carried state predicate: an install into the high VSpace slot retains the typing through its
existing `DelR` continuation. -/
theorem tcb.decode_set_high_vspace.s1aPhi {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (W : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G Gb) (hΦ : Φ s) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, W.keep s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  have restart := WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)
  have install (nc : capability.Cap) (x : U64) (hx : x ∈ OS) (hw : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
      (hg : G nc) :
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.install_tcb_cap st ar s2 a1 t slot layout.tcb.SLOT_HIGH_VSPACE nc x) ⦃ r =>
          Ty r.2.1 ∧ Φ r.2.1 ⦄ :=
    WP.spec_bind restart fun s2 ⟨d, keep, os⟩ => by
      have p2 := W.keep s s2 hΦ rfl d.1.2.jv.ksb (keep.2 Ub Pt I.del.vr I.fu) os
      exact WP.spec_mono (WP.spec_and (tcb.install_tcb_cap.delRP I hKZ hPI d.1.2 d.2.1 d.2.2 (D.cap.2.1 t rfl)
        (by simp [layout.tcb.SLOT_HIGH_VSPACE]) (by simp [layout.tcb.SLOT_HIGH_VSPACE]) P.src
        (fun _ => hx) hw (by simp [layout.tcb.SLOT_HIGH_VSPACE]))
        (W.install s2 a1 _ nc x p2 d.1.2 d.2.1 d.2.2 (by simp [layout.tcb.SLOT_HIGH_VSPACE])
          (by simp [layout.tcb.SLOT_HIGH_VSPACE]) (by simp [layout.tcb.SLOT_HIGH_VSPACE]) (fun _ => hx) hw hg))
        fun _ h => ⟨h.1.1.ty, h.2⟩
  unfold tcb.decode_set_high_vspace
  refine WP.spec_bind (tcb.extra.mem0 _) fun o ho => ?_
  cases o with
  | none => stalledTy
  | some x =>
    have ⟨hx, hn⟩ := ho x rfl
    have hxO := P.ext x hx hn
    simp only
    rw [capA_eq, bind_ok]
    have hw : CapRt.EncWf (capA st s1 x) := CapRt.decodeF_encWf _ _
    generalize hc : capA st s1 x = c at hw
    cases c <;> try stalledTy
    · exact install .Null x hxO (fun h => absurd rfl h) (W.unread _ (Or.inl rfl))
    · rename_i ptr m asid
      dsimp only
      split
      · rename_i hm
        subst hm
        refine WP.spec_bind (P0.vspace.find_high_asid.p0 st s1 _ L.total) fun r _ => ?_
        cases r with
        | Err _ => stalledTy
        | Ok _ =>
          simp only
          split
          · rw [show objects.derive_cap st s1 x (.HighVSpace ptr true asid) =
                ok (.Ok (.HighVSpace ptr true asid)) by simp [objects.derive_cap]]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            exact install _ x hxO (fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ptr, true, asid, rfl⟩))), hw⟩)
              (W.high x hxO ptr asid hc)
          · stalledTy
      · stalledTy

set_option maxHeartbeats 2000000 in
/-- An install into the high VSpace slot retains the typing through its existing `DelR` continuation. -/
theorem tcb.decode_set_high_vspace.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_high_vspace.s1aPhi I hKZ hPI D P B Y h1 d1 ds1 vk1 (S1aTcbSteps.trivial I hKZ hPI (D.cap.2.1 t rfl) P.src P.core0) True.intro) fun _ h => h.1

set_option maxHeartbeats 2000000 in
/-- With a carried state predicate: a timeout-handler install retains the typing after its deletion and
optional reinsert. -/
theorem tcb.decode_set_timeout_endpoint.s1aPhi {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (W : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G Gb) (hΦ : Φ s) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, W.keep s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  unfold tcb.decode_set_timeout_endpoint
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) fun r hr => ?_
  cases r with
  | Err _ => stalledTy
  | Ok x =>
    obtain ⟨hx, hx0⟩ := hr x rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 x))) fun _ h => ?_
    split
    swap
    · stalledTy
    rename_i valid
    have hw : capA st s1 x ≠ .Null → TcbK (capA st s1 x) ∧ CapRt.EncWf (capA st s1 x) := fun hn =>
      ⟨vfh_tk (valid ▸ h.1) hn, CapRt.decodeF_encWf _ _⟩
    refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)) fun s2 ⟨d, keep, os⟩ => ?_
    have p2 := W.keep s s2 hΦ rfl d.1.2.jv.ksb (keep.2 Ub Pt I.del.vr I.fu) os
    unfold tcb.thread_control_caps
    simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
    simp
    refine qq_bind (Q1 := fun q => Ty q ∧ Φ q) (Q2 := fun q => Ty q ∧ Φ q)
      (WP.spec_mono (WP.spec_and (tcb.install_tcb_cap.delRP I hKZ hPI d.1.2 d.2.1 d.2.2 (D.cap.2.1 t rfl)
        (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) P.src
        (fun _ => P.ext x hx hx0) hw (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]))
        (W.install s2 _ _ _ _ p2 d.1.2 d.2.1 d.2.2 (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
          (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
          (fun _ => P.ext x hx hx0) hw (W.unread _ (Or.inr (valid ▸ h.1))))) fun _ h => ⟨h.1.1.ty, h.2⟩)
      (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 2000000 in
/-- A timeout-handler install retains the typing after its deletion and optional reinsert. -/
theorem tcb.decode_set_timeout_endpoint.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_timeout_endpoint.s1aPhi I hKZ hPI D P B Y h1 d1 ds1 vk1 (S1aTcbSteps.trivial I hKZ hPI (D.cap.2.1 t rfl) P.src P.core0) True.intro) fun _ h => h.1

set_option hygiene false in
/-- Successful extra slots are in the original OS set. -/
local macro "extraTy" i:term "as" x:ident "," hit:ident : tactic => `(tactic| (
  refine WP.spec_bind (tcb.extra_with_length.memi _ $i _ (by simp)) fun r result => ?_
  rcases r with $x:ident | _
  swap
  · stalledTy
  have $hit:ident : $x ∈ OS := P.ext $x (result $x rfl).1 (result $x rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]))

set_option hygiene false in
/-- The checking phase of an IPC buffer argument produces an aligned address and typed source. -/
local macro "bufferTy" addr:term "," x:term : tactic => `(tactic| (
  refine WP.spec_bind (tcb.derive_for_buffer.buf s1 $addr $x) fun r result => ?_
  rcases r with ⟨bc, bs⟩ | _
  swap
  · stalledTy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hba, hbs⟩ := result bc bs rfl))

set_option maxHeartbeats 3000000 in
/-- With a carried state predicate: SetIPCBuffer preserves the deletion typing through its single install. -/
theorem tcb.decode_set_ipc_buffer.s1aPhi {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {Gb : capability.Cap × obj.Slot → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (bufferΦ : ∀ (q : S) (a : A) (baddr : U64) (buffer : capability.Cap × obj.Slot), Φ q →
      DelR st H Cs OS Vc Ub Ac Ty ia ie s q → baddr.val % 1024 = 0 →
      (buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
        buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) → Gb buffer →
      tcb.install_buffer st ar q a t slot baddr buffer ⦃ r => Φ r.2.1 ⦄)
    (derivedΦ : ∀ baddr bslot : U64, bslot ∈ OS →
      tcb.derive_for_buffer st s1 baddr bslot ⦃ r => ∀ c src, r = .Ok (c, src) → Gb (c, src) ⦄) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, keepΦ s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  unfold tcb.decode_set_ipc_buffer
  extraTy 0#usize as src, hsrc
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun addr _ => ?_
  refine WP.spec_bind (WP.spec_and (tcb.derive_for_buffer.buf s1 addr src) (derivedΦ addr src hsrc))
    fun r ⟨result, facts⟩ => ?_
  rcases r with ⟨bc, bs⟩ | _
  swap
  · stalledTy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hba, hbs⟩ := result bc bs rfl
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)) fun s2 ⟨r, keep, os⟩ => ?_
  have p2 := keepΦ s s2 hΦ rfl r.2.jv.ksb (keep.2 Ub Pt I.del.vr I.fu) os
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  have facts' : bs ≠ 0#u64 → bs ∈ OS ∧ (∃ p sz rights m e aid va, bc = .Frame p sz rights false m e aid va) ∧
      CapRt.EncWf bc := fun h => by
    obtain ⟨eq, rest⟩ := hbs h
    exact ⟨eq ▸ hsrc, rest⟩
  exact qq_bind (Q1 := fun q => Ty q ∧ Φ q) (Q2 := fun q => Ty q ∧ Φ q)
    (WP.spec_and (tcb.install_buffer.s1aTy (buffer := (bc, bs)) I P.core0 r.2 (D.cap.2.1 t rfl) P.src hba facts')
      (bufferΦ s2 _ _ (bc, bs) p2 r.2 hba facts' (facts bc bs rfl)))
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 3000000 in
/-- SetIPCBuffer preserves the deletion typing through its single install. -/
theorem tcb.decode_set_ipc_buffer.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_ipc_buffer.s1aPhi I D P B Y h1 d1 ds1 vk1 (Φ := fun _ => True)
    (Gb := fun _ => True) True.intro (fun _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ _ R hal hbuf _ => WP.spec_mono
      (tcb.install_buffer.s1aTy I P.core0 R (D.cap.2.1 t rfl) P.src hal hbuf) fun _ _ => True.intro)
    (fun baddr bslot _ => WP.spec_mono (tcb.derive_for_buffer.buf s1 baddr bslot) fun _ _ _ _ _ => True.intro))
    fun _ h => h.1

set_option maxHeartbeats 4000000 in
/-- With a carried state predicate: SetSpace retains the typing through the three sequential installs. -/
theorem tcb.decode_set_space.s1aPhi {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (W : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G Gb) (hΦ : Φ s) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, W.keep s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  have ht := D.cap.2.1 t rfl
  unfold tcb.decode_set_space
  extraTy 0#usize as fault, hfault
  extraTy 1#usize as cslot, hcslot
  extraTy 2#usize as vslot, hvslot
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun vdata _ => ?_
  refine WP.spec_bind (WP.spec_and (tcb.derive_roots.tk s1 t cdata vdata cslot vslot)
    (W.roots cdata vdata cslot vslot hcslot hvslot)) fun r ⟨result, roots⟩ => ?_
  rcases r with ⟨cc, vc⟩ | _
  swap
  · stalledTy
  obtain ⟨cvalid, vvalid⟩ := result cc vc rfl
  obtain ⟨gc, gv⟩ := roots cc vc rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (spec_eqv (P0.faults.valid_fault_handler.p0 (capA st s1 fault))) fun _ okFault => ?_
  split
  swap
  · stalledTy
  rename_i valid
  have fvalid : capA st s1 fault ≠ .Null → TcbK (capA st s1 fault) ∧ CapRt.EncWf (capA st s1 fault) :=
    fun h => ⟨vfh_tk (valid ▸ okFault.1) h, CapRt.decodeF_encWf _ _⟩
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)) fun s2 ⟨init, keep, os⟩ => ?_
  have p2 := W.keep s s2 hΦ rfl init.1.2.jv.ksb (keep.2 Ub Pt I.del.vr I.fu) os
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  let afterInstall : S → Prop := fun q =>
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q ∧ PoolR st OS s q ∧ (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) ∧ Φ q
  have start : afterInstall s2 := ⟨init.1.2, init.2.1, init.2.2, p2⟩
  have gf : G (capA st s1 fault) := W.unread _ (Or.inr (valid ▸ okFault.1))
  refine qq_bind (Q1 := afterInstall) (Q2 := fun q => Ty q ∧ Φ q) (WP.spec_mono (WP.spec_and (tcb.install_tcb_cap.delRP I hKZ hPI start.1 start.2.1 start.2.2.1 ht
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by simp [layout.tcb.SLOT_FAULT_HANDLER]) P.src (fun _ => hfault)
    fvalid (by simp [layout.tcb.SLOT_FAULT_HANDLER]))
    (W.install _ _ _ _ _ start.2.2.2 start.1 start.2.1 start.2.2.1 (by simp [layout.tcb.SLOT_FAULT_HANDLER])
      (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (fun _ => hfault) fvalid gf))
    fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ d => ?_) fun _ h => ⟨h.1.ty, h.2.2.2⟩
  refine qq_bind (Q1 := afterInstall) (Q2 := fun q => Ty q ∧ Φ q) (WP.spec_mono (WP.spec_and (tcb.install_tcb_cap.delRP I hKZ hPI d.1 d.2.1 d.2.2.1 ht
    (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hcslot)
    (fun _ => cvalid) (by simp [layout.tcb.SLOT_CTABLE]))
    (W.install _ _ _ _ _ d.2.2.2 d.1 d.2.1 d.2.2.1 (by simp [layout.tcb.SLOT_CTABLE])
      (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]) (fun _ => hcslot) (fun _ => cvalid) gc))
    fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ d => ?_) fun _ h => ⟨h.1.ty, h.2.2.2⟩
  exact qq_bind (Q1 := afterInstall) (Q2 := fun q => Ty q ∧ Φ q) (WP.spec_mono (WP.spec_and (tcb.install_tcb_cap.delRP I hKZ hPI d.1 d.2.1 d.2.2.1 ht
    (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hvslot)
    (fun _ => vvalid) (by simp [layout.tcb.SLOT_VTABLE]))
    (W.install _ _ _ _ _ d.2.2.2 d.1 d.2.1 d.2.2.1 (by simp [layout.tcb.SLOT_VTABLE])
      (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]) (fun _ => hvslot) (fun _ => vvalid) gv))
    fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    (fun _ _ d => (WP.spec_ok _).2 ⟨d.1.ty, d.2.2.2⟩) fun _ h => ⟨h.1.ty, h.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- SetSpace retains the typing through the three sequential installs. -/
theorem tcb.decode_set_space.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_set_space.s1aPhi I hKZ hPI D P B Y h1 d1 ds1 vk1 (S1aTcbSteps.trivial I hKZ hPI (D.cap.2.1 t rfl) P.src P.core0) True.intro) fun _ h => h.1

/-- A `?`-chained step whose post sees the result: on `Ok` continue from `Q1`, on `Err` the step's post already holds. -/
theorem rq_bind {Ψ : core.result.Result Unit error.Exc → S → Prop} {Q1 : S → Prop}
    {m : Result ((core.result.Result Unit error.Exc) × S × A)}
    {k : S → A → Result ((core.result.Result Unit error.Exc) × S × A)}
    (hm : m ⦃ r => (r.1 = .Ok () → Q1 r.2.1) ∧ (∀ e, r.1 = .Err e → Ψ r.1 r.2.1) ⦄)
    (hk : ∀ s' a', Q1 s' → k s' a' ⦃ r => Ψ r.1 r.2.1 ⦄) :
    (do
      let (r, s1, a1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => k s1 a1
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame error.Exc) residual
        ok (r1, s1, a1)) ⦃ r => Ψ r.1 r.2.1 ⦄ := by
  refine WP.spec_bind hm ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, h2⟩
  try simp only [uncurry_apply_pair]
  rcases r with u | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; exact hk s1 a1 (h1 rfl)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 (h2 e rfl)

set_option hygiene false in
/-- An error exit of `Configure` before the restart: `?` returns the error `e` from the stalled state. -/
local macro "cfgErr" h:term : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]
  exact (WP.spec_ok _).2 $h))

set_option maxHeartbeats 4000000 in
/-- **`Configure` after the stall for any result-and-state post `Ψ`**, with its three installs as separate steps (so that each
can use what the earlier ones kept): `P0` after the restart (`start`), `P1` after the CSpace root (`ctable`), `P2` after the
VSpace root (`vtable`), then the buffer (`buffer`). `leaf`, `derived`, `roots`: `Ψ` at the error exits before the restart.
`roots` is told that its two data words are message words 0 and 1 and its two slots extra caps 0 and 1, `derived` that its
slot is extra cap 2, `derived` and `buffer` that the buffer address is word 2. -/
theorem tcb.decode_configure.s1aPhiG {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {G : capability.Cap → U64 → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    {Ψ : core.result.Result Unit error.Exc → S → Prop} {P0' P1 P2 : S → Prop}
    (leaf : ∀ e : error.Exc, e ≠ .Preempted → Ψ (.Err e) s1)
    (roots : ∀ cd vd cs vs : U64, cs ∈ OS → vs ∈ OS →
      tcb.extra_with_length { length := len, buf, call, slot, extra } 0#usize 3#u64 = ok (.Ok cs) →
      tcb.extra_with_length { length := len, buf, call, slot, extra } 1#usize 3#u64 = ok (.Ok vs) →
      tcb.arg st s1 { length := len, buf, call, slot, extra } 0#u64 = ok cd →
      tcb.arg st s1 { length := len, buf, call, slot, extra } 1#u64 = ok vd → tcb.derive_roots st s1 t cd vd cs vs ⦃ r =>
      (∀ cc vc, r = .Ok (cc, vc) → G cc cs ∧ G vc vs) ∧ (∀ e, r = .Err e → Ψ (.Err e) s1) ⦄)
    (derived : ∀ baddr bslot : U64, bslot ∈ OS →
      tcb.extra_with_length { length := len, buf, call, slot, extra } 2#usize 3#u64 = ok (.Ok bslot) →
      tcb.arg st s1 { length := len, buf, call, slot, extra } 2#u64 = ok baddr → tcb.derive_for_buffer st s1 baddr bslot ⦃ r =>
      (∀ c src, r = .Ok (c, src) → Gb (c, src)) ∧ (∀ e, r = .Err e → Ψ (.Err e) s1) ⦄)
    (start : ∀ s2 : S, DelR st H Cs OS Vc Ub Ac Ty ia ie s s2 → PoolR st OS s s2 →
      (ArmVsZ st H OS Vc s s2 ∧ FrC st OS s s2) → VsKeep st (L.ksb s) Pt s s2 → OSKeep st OS s s2 →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
      tcb.restart_caller st s1 = ok s2 → P0' s2)
    (ctable : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), P0' q → src ∈ OS → TcbK nc ∧ CapRt.EncWf nc →
      G nc src →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_CTABLE nc src ⦃ r =>
        (r.1 = .Ok () → P1 r.2.1) ∧ (∀ e, r.1 = .Err e → Ψ r.1 r.2.1) ⦄)
    (vtable : ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), P1 q → src ∈ OS → TcbK nc ∧ CapRt.EncWf nc →
      G nc src →
      tcb.install_tcb_cap st ar q a t slot layout.tcb.SLOT_VTABLE nc src ⦃ r =>
        (r.1 = .Ok () → P2 r.2.1) ∧ (∀ e, r.1 = .Err e → Ψ r.1 r.2.1) ⦄)
    (buffer : ∀ (q : S) (a : A) (baddr : U64) (bf : capability.Cap × obj.Slot), P2 q → baddr.val % 1024 = 0 →
      (bf.2 ≠ 0#u64 → bf.2 ∈ OS ∧ (∃ p sz rights m e aid va, bf.1 = .Frame p sz rights false m e aid va) ∧
        CapRt.EncWf bf.1) → Gb bf → tcb.arg st s1 { length := len, buf, call, slot, extra } 2#u64 = ok baddr →
      tcb.install_buffer st ar q a t slot baddr bf ⦃ r => Ψ r.1 r.2.1 ⦄) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ψ r.1 r.2.1 ⦄ := by
  unfold tcb.decode_configure
  refine WP.spec_bind (spec_eqv (spec_np (tcb.extra_with_length.memi _ 0#usize _ (by simp))
    (tcb.extra_with_length.np _ _ _))) fun r ⟨ex0, result, np⟩ => ?_
  rcases r with cslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  have hcslot : cslot ∈ OS := P.ext cslot (result cslot rfl).1 (result cslot rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (spec_np (tcb.extra_with_length.memi _ 1#usize _ (by simp))
    (tcb.extra_with_length.np _ _ _))) fun r ⟨ex1, result, np⟩ => ?_
  rcases r with vslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  have hvslot : vslot ∈ OS := P.ext vslot (result vslot rfl).1 (result vslot rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (spec_eqv (spec_np (tcb.extra_with_length.memi _ 2#usize _ (by simp))
    (tcb.extra_with_length.np _ _ _))) fun r ⟨ex2, result, np⟩ => ?_
  rcases r with bslot | e
  swap
  · cfgErr (leaf e (np e rfl))
  have hbslot : bslot ∈ OS := P.ext bslot (result bslot rfl).1 (result bslot rfl).2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have ht := D.cap.2.1 t rfl
  refine WP.spec_bind (spec_eqv (P0.tcb.arg.p0 st s1 _ _ L.total)) fun cdata ⟨ecd, _⟩ => ?_
  refine WP.spec_bind (spec_eqv (P0.tcb.arg.p0 st s1 _ _ L.total)) fun vdata ⟨evd, _⟩ => ?_
  refine WP.spec_bind (spec_eqv (P0.tcb.arg.p0 st s1 _ _ L.total)) fun addr ⟨eaddr, _⟩ => ?_
  refine WP.spec_bind (WP.spec_and (tcb.derive_for_buffer.buf s1 addr bslot) (derived addr bslot hbslot ex2 eaddr))
    fun r ⟨result, facts, dErr⟩ => ?_
  rcases r with ⟨bc, bs⟩ | e
  swap
  · cfgErr (dErr e rfl)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨hba, hbs⟩ := result bc bs rfl
  refine WP.spec_bind (WP.spec_and (tcb.derive_roots.tk s1 t cdata vdata cslot vslot)
    (roots cdata vdata cslot vslot hcslot hvslot ex0 ex1 ecd evd)) fun r ⟨rs, gs, rErr⟩ => ?_
  rcases r with ⟨cc, vc⟩ | e
  swap
  · cfgErr (rErr e rfl)
  obtain ⟨cvalid, vvalid⟩ := rs cc vc rfl
  obtain ⟨gc, gv⟩ := gs cc vc rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (spec_eqv (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1))) fun s2 ⟨rrun, init, keep, os⟩ => ?_
  have p2 := start s2 init.1.2 init.2.1 init.2.2 (keep.2 Ub Pt I.del.vr I.fu) os init.1.1.blk rrun
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  have facts' : bs ≠ 0#u64 → bs ∈ OS ∧ (∃ p sz rights m e aid va, bc = .Frame p sz rights false m e aid va) ∧
      CapRt.EncWf bc := fun h => by
    obtain ⟨eq, rest⟩ := hbs h
    exact ⟨eq ▸ hbslot, rest⟩
  refine rq_bind (Q1 := P1) (ctable s2 _ _ _ p2 hcslot cvalid gc) fun s3 a3 p3 => ?_
  refine rq_bind (Q1 := P2) (vtable s3 a3 _ _ p3 hvslot vvalid gv) fun s4 a4 p4 => ?_
  exact rq_bind (Q1 := fun q => Ψ (.Ok ()) q)
    (WP.spec_mono (buffer s4 a4 _ (bc, bs) p4 hba facts' (facts bc bs rfl) eaddr) fun _ h => ⟨fun e => e ▸ h, fun _ _ => h⟩)
    fun _ _ h => (WP.spec_ok _).2 h

set_option maxHeartbeats 4000000 in
/-- With a carried state predicate: Configure retains the typing through the two roots and the buffer install. -/
theorem tcb.decode_configure.s1aPhi {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1)
    {Φ : S → Prop} {G : capability.Cap → Prop} {Gb : capability.Cap × obj.Slot → Prop}
    (W : S1aTcbSteps st ar H Cs OS Vc Ub Pt Ac Ty ia ie s s1 t slot Φ G Gb) (hΦ : Φ s) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, W.keep s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  have ht := D.cap.2.1 t rfl
  let afterInstall : S → Prop := fun q =>
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q ∧ PoolR st OS s q ∧ (ArmVsZ st H OS Vc s q ∧ FrC st OS s q) ∧ Φ q
  have step : ∀ (index : U64), index.val < 7 → index.val ≠ 2 → index.val ≠ 5 →
      ∀ (q : S) (a : A) (nc : capability.Cap) (src : U64), afterInstall q → src ∈ OS → TcbK nc ∧ CapRt.EncWf nc → G nc →
      tcb.install_tcb_cap st ar q a t slot index nc src ⦃ r =>
        (r.1 = .Ok () → afterInstall r.2.1) ∧ (∀ e, r.1 = .Err e → Ty r.2.1 ∧ Φ r.2.1) ⦄ :=
    fun index hi hi2 hi5 q a nc src p hsrc hnc g => WP.spec_mono (WP.spec_and
      (tcb.install_tcb_cap.delRP I hKZ hPI p.1 p.2.1 p.2.2.1 ht hi hi2 P.src (fun _ => hsrc) (fun _ => hnc) hi5)
      (W.install q a index nc src p.2.2.2 p.1 p.2.1 p.2.2.1 hi hi2 hi5 (fun _ => hsrc) (fun _ => hnc) g))
      fun _ h => ⟨fun _ => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun _ _ => ⟨h.1.1.ty, h.2⟩⟩
  exact tcb.decode_configure.s1aPhiG I hKZ hPI D P B Y h1 d1 ds1 vk1 (G := fun c _ => G c) (Gb := Gb)
    (Ψ := fun _ q => Ty q ∧ Φ q) (P0' := afterInstall) (P1 := afterInstall) (P2 := afterInstall)
    (fun _ _ => ty1)
    (fun cd vd cs vs hc hv _ _ _ _ => WP.spec_mono (W.roots cd vd cs vs hc hv) fun _ h => ⟨h, fun _ _ => ty1⟩)
    (fun baddr bslot hb _ _ => WP.spec_mono (W.derived baddr bslot hb) fun _ h => ⟨h, fun _ _ => ty1⟩)
    (fun s2 d q z vk os _ _ => ⟨d, q, z, W.keep s s2 hΦ rfl d.jv.ksb vk os⟩)
    (step _ (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]))
    (step _ (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]))
    (fun q a baddr bf p hal hb gb _ => WP.spec_and
      (tcb.install_buffer.s1aTy I P.core0 p.1 ht P.src hal hb) (W.buffer q a baddr bf p.2.2.2 p.1 hal hb gb))

set_option maxHeartbeats 4000000 in
/-- Configure retains the typing through the two roots and the buffer install. -/
theorem tcb.decode_configure.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_configure.s1aPhi I hKZ hPI D P B Y h1 d1 ds1 vk1 (S1aTcbSteps.trivial I hKZ hPI (D.cap.2.1 t rfl) P.src P.core0) True.intro) fun _ h => h.1

set_option maxHeartbeats 3000000 in
/-- With a carried state predicate: SetEPTRoot retains the typing through its explicit deletion and CTE insertion. -/
theorem tcb.decode.setEpt_s1aPhi (hA : P0.ArchTotal ar) {s : S} {a : A} {t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs)
    {Φ : S → Prop} (hΦ : Φ s)
    (keepΦ : ∀ q r : S, Φ q → L.ksb q = L.ksb s → L.ksb r = L.ksb s → VsKeep st (L.ksb s) Pt q r →
      OSKeep st OS q r → Φ r)
    (deleteΦ : ∀ (q : S) (a : A) (x : U64), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      x ∈ OSN OS (L.ksb s) → cdt.delete st ar q a x true ⦃ r => Φ r.2.1 ⦄)
    (insertΦ : ∀ (q : S) (src dest : U64) (nc : capability.Cap), Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s q →
      src ∈ OS → dest ∈ OS → src ≠ dest → obj.sext48 dest = ok dest → capA st q src = nc → CapRt.EncWf nc →
      capA st q dest = .Null → (∃ p l m v, nc = .Ept p l true m v) →
      cdt.insert_with_cap st q nc nc src dest ⦃ s' => Φ s' ⦄) :
    tcb.decode st ar s a fl4_abi.label.TCBSetEPTRoot t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ∧ Φ r.2.1 ⦄ := by
  have ht := D.cap.2.1 t rfl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  have ty1 : Ty s1 ∧ Φ s1 := ⟨I.tyk s s1 I.ty vk1, keepΦ s s1 hΦ rfl d1.w.1 vk1 ds1.1⟩
  have notPac : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetPACKeys :=
    lbl_ne_of_val (by simp [fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetPACKeys, core.num.U64.MAX, U64.rMax])
  have notHigh : fl4_abi.label.TCBSetEPTRoot ≠ fl4_abi.label.TCBSetHighVSpace :=
    lbl_ne_of_val (by simp [fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetHighVSpace, core.num.U64.MAX, U64.rMax])
  refine spec_ite (fun h => absurd h notPac) fun _ => ?_
  refine spec_ite (fun h => absurd h notHigh) fun _ => ?_
  refine spec_ite (fun _ => ?_) (fun h => absurd (by first | rfl | trivial) h)
  have valid : (0#usize).val < extra.val.length := by simp [extra.property]
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize valid) fun src eq => ?_
  have hs := eq ▸ List.getElem_mem valid
  simp only [obj.Slot.is_null, bind_ok]
  split
  · stalledTy
  rename_i hne
  have hn : src ≠ 0#u64 := by simpa using hne
  have hsrc := P.ext src hs hn
  rw [capA_eq, bind_ok]
  have hw : CapRt.EncWf (capA st s1 src) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s1 src = c at hw
  cases c <;> try stalledTy
  rename_i p l m asid va
  dsimp only
  split
  swap
  · stalledTy
  split
  swap
  · stalledTy
  rename_i hm
  subst hm
  rw [show ∀ l', objects.derive_cap st s1 src (.Ept p l' true asid va) =
      ok (.Ok (.Ept p l' true asid va)) by intro l'; simp [objects.derive_cap]]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have q := h1.bxi.1.choose_spec.choose_spec
  refine WP.spec_bind (WP.spec_and (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.sts (q.nodes _ q.cur) (q.tcbs _ q.curT))) (tcb.restart_caller.armVsK I D P B h1 d1 ds1))
    fun s2 ⟨⟨d, w⟩, kept, os⟩ => ?_
  have keep := stt_osk P.os q q.curT w
  have p2 := keepΦ s s2 hΦ rfl d.2.jv.ksb (kept.2 Ub Pt I.del.vr I.fu) os
  rw [tcb_slot_val, bind_ok]
  have hi : layout.tcb.SLOT_EPT.val < 7 := by simp [layout.tcb.SLOT_EPT]
  have hy := d.2.slot I ht hi
  have hE : slotIdx t layout.tcb.SLOT_EPT ∈ EptS H.tcbs := ⟨t, ht, by simp [layout.tcb.SLOT_EPT]⟩
  have apart : src ≠ slotIdx t layout.tcb.SLOT_EPT := fun eq => hXE src hs hn (eq ▸ hE)
  have old : capA st _ (slotIdx t layout.tcb.SLOT_EPT) = .Null ∨ K (capA st _ (slotIdx t layout.tcb.SLOT_EPT)) :=
    (d.2.sys.ep _ hy.1 hE).imp id fun ⟨p', l', m', a', v', e⟩ =>
      e ▸ I.s2 _ (Or.inr (Or.inl ⟨p', l', m', a', v', rfl⟩))
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delR I d.2 hy)
    (cdt.delete.capK I d.2 hy.1 old)) (cdt.delete.nullR I d.2 hy)) (deleteΦ _ _ _ p2 d.2 hy)) ?_
  rintro ⟨r, s3, _⟩ ⟨⟨⟨R2, k2⟩, n2⟩, p3⟩
  try simp only [uncurry_apply_pair] at R2 k2 n2 p3 ⊢
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨R2.ty, p3⟩
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have source := (k2 src hsrc apart).trans ((keep.capA hsrc).trans hc)
    unfold cdt.insert
    rw [capA_eq, bind_ok, source]
    have empty : capA st s3 (slotIdx t layout.tcb.SLOT_EPT) = .Null :=
      okinj ((capA_eq s3 _).symm.trans (n2 v rfl))
    refine WP.spec_bind (WP.spec_and (cdt.insert_with_cap.s1aTy I R2.ty R2.sys.sys.stz.1.1.mdbS hsrc hy.1 apart
      (I.del.dcan _ hy) source (fun e => by cases e) hw)
      (insertΦ s3 _ _ _ p3 R2 hsrc hy.1 apart (I.del.dcan _ hy) source hw empty ⟨_, _, _, _, rfl⟩))
      fun _ h => ?_
    exact (WP.spec_ok _).2 h

set_option maxHeartbeats 3000000 in
/-- SetEPTRoot retains the typing through its explicit deletion and CTE insertion. -/
theorem tcb.decode.setEpt_s1aTy (hA : P0.ArchTotal ar) {s : S} {a : A} {t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) :
    tcb.decode st ar s a fl4_abi.label.TCBSetEPTRoot t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.setEpt_s1aPhi hA I D P B Y hXE (Φ := fun _ => True) True.intro
    (fun _ _ _ _ _ _ _ => True.intro)
    (fun q a x _ R hx => WP.spec_mono (cdt.delete.delR I R hx) fun _ _ => True.intro)
    (fun q src dest nc _ R hs hd ne can eq wf _ ept => by
      obtain ⟨p, l, m, v, rfl⟩ := ept
      exact WP.spec_mono (cdt.insert_with_cap.s1aTy I R.ty R.sys.sys.stz.1.1.mdbS hs hd ne can eq
        (fun e => by cases e) wf) fun _ _ => True.intro)) fun _ h => h.1

end Fl4ProofsA64.P1.W7.R.ST
