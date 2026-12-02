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

set_option maxHeartbeats 2000000 in
/-- An install into the high VSpace slot retains the typing through its existing `DelR` continuation. -/
theorem tcb.decode_set_high_vspace.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_high_vspace st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ty1 := I.tyk s s1 I.ty vk1
  have restart := tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1
  have install (nc : capability.Cap) (x : U64) (hx : x ∈ OS) (hw : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) :
      (do
        let s2 ← tcb.restart_caller st s1
        tcb.install_tcb_cap st ar s2 a1 t slot layout.tcb.SLOT_HIGH_VSPACE nc x) ⦃ r => Ty r.2.1 ⦄ :=
    WP.spec_bind restart fun _ d =>
      WP.spec_mono (tcb.install_tcb_cap.delRP I hKZ hPI d.1.2 d.2.1 d.2.2 (D.cap.2.1 t rfl)
        (by simp [layout.tcb.SLOT_HIGH_VSPACE]) (by simp [layout.tcb.SLOT_HIGH_VSPACE]) P.src
        (fun _ => hx) hw (by simp [layout.tcb.SLOT_HIGH_VSPACE])) fun _ h => h.1.ty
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
    generalize capA st s1 x = c at hw
    cases c <;> try stalledTy
    · exact install .Null x hxO (fun h => absurd rfl h)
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
            exact install _ x hxO fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ptr, true, asid, rfl⟩))), hw⟩
          · stalledTy
      · stalledTy

set_option maxHeartbeats 2000000 in
/-- A timeout-handler install retains the typing after its deletion and optional reinsert. -/
theorem tcb.decode_set_timeout_endpoint.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_timeout_endpoint st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ty1 := I.tyk s s1 I.ty vk1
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
    refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun _ d => ?_
    unfold tcb.thread_control_caps
    simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
    simp
    refine qq_bind (Q1 := Ty) (Q2 := Ty)
      (WP.spec_mono (tcb.install_tcb_cap.delRP I hKZ hPI d.1.2 d.2.1 d.2.2 (D.cap.2.1 t rfl)
        (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) P.src
        (fun _ => P.ext x hx hx0) hw (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])) fun _ h => h.1.ty)
      (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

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
/-- SetIPCBuffer preserves the deletion typing through its single install. -/
theorem tcb.decode_set_ipc_buffer.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_ipc_buffer st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ty1 := I.tyk s s1 I.ty vk1
  unfold tcb.decode_set_ipc_buffer
  extraTy 0#usize as src, hsrc
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun addr _ => ?_
  bufferTy addr, src
  refine WP.spec_bind (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1) fun _ r => ?_
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  exact qq_bind (Q1 := Ty) (Q2 := Ty)
    (tcb.install_buffer.s1aTy (buffer := (bc, bs)) I P.core0 r.2 (D.cap.2.1 t rfl) P.src hba fun h => by
      obtain ⟨eq, facts⟩ := hbs h
      exact ⟨eq ▸ hsrc, facts⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- SetSpace retains the typing through the three sequential installs. -/
theorem tcb.decode_set_space.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_set_space st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ty1 := I.tyk s s1 I.ty vk1
  have ht := D.cap.2.1 t rfl
  unfold tcb.decode_set_space
  extraTy 0#usize as fault, hfault
  extraTy 1#usize as cslot, hcslot
  extraTy 2#usize as vslot, hvslot
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun vdata _ => ?_
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata cslot vslot) fun r result => ?_
  rcases r with ⟨cc, vc⟩ | _
  swap
  · stalledTy
  obtain ⟨cvalid, vvalid⟩ := result cc vc rfl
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
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun _ init => ?_
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  let afterInstall : S → Prop := fun q =>
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q ∧ PoolR st OS s q ∧ ArmVsZ st H OS Vc s q ∧ FrC st OS s q
  refine qq_bind (Q1 := afterInstall) (Q2 := Ty) (tcb.install_tcb_cap.delRP I hKZ hPI init.1.2 init.2.1 init.2.2 ht
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by simp [layout.tcb.SLOT_FAULT_HANDLER]) P.src (fun _ => hfault)
    fvalid (by simp [layout.tcb.SLOT_FAULT_HANDLER])) (fun _ _ d => ?_) fun _ h => h.1.ty
  refine qq_bind (Q1 := afterInstall) (Q2 := Ty) (tcb.install_tcb_cap.delRP I hKZ hPI d.1 d.2.1 d.2.2 ht
    (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hcslot)
    (fun _ => cvalid) (by simp [layout.tcb.SLOT_CTABLE])) (fun _ _ d => ?_) fun _ h => h.1.ty
  exact qq_bind (Q1 := afterInstall) (Q2 := Ty) (tcb.install_tcb_cap.delRP I hKZ hPI d.1 d.2.1 d.2.2 ht
    (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hvslot)
    (fun _ => vvalid) (by simp [layout.tcb.SLOT_VTABLE]))
    (fun _ _ d => (WP.spec_ok _).2 d.1.ty) fun _ h => h.1.ty

set_option maxHeartbeats 4000000 in
/-- Configure retains the typing through the two roots and the buffer install. -/
theorem tcb.decode_configure.s1aTy {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_configure st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ty1 := I.tyk s s1 I.ty vk1
  have ht := D.cap.2.1 t rfl
  unfold tcb.decode_configure
  extraTy 0#usize as cslot, hcslot
  extraTy 1#usize as vslot, hvslot
  extraTy 2#usize as bslot, hbslot
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun cdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun vdata _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ L.total) fun addr _ => ?_
  bufferTy addr, bslot
  refine WP.spec_bind (tcb.derive_roots.tk s1 t cdata vdata cslot vslot) fun r rs => ?_
  rcases r with ⟨cc, vc⟩ | _
  swap
  · stalledTy
  obtain ⟨cvalid, vvalid⟩ := rs cc vc rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1) fun _ init => ?_
  simp only [lift, bind_ok]
  unfold tcb.thread_control_caps
  simp only [lift, bind_ok, tcb.UPDATE_FAULT, tcb.UPDATE_TIMEOUT, tcb.UPDATE_SPACE, tcb.UPDATE_IPC_BUFFER]
  simp
  let afterInstall : S → Prop := fun q =>
    DelR st H Cs OS Vc Ub Ac Ty ia ie s q ∧ PoolR st OS s q ∧ ArmVsZ st H OS Vc s q ∧ FrC st OS s q
  refine qq_bind (Q1 := afterInstall) (Q2 := Ty) (tcb.install_tcb_cap.delRP I hKZ hPI init.1.2 init.2.1 init.2.2 ht
    (by simp [layout.tcb.SLOT_CTABLE]) (by simp [layout.tcb.SLOT_CTABLE]) P.src (fun _ => hcslot)
    (fun _ => cvalid) (by simp [layout.tcb.SLOT_CTABLE])) (fun _ _ d => ?_) fun _ h => h.1.ty
  refine qq_bind (Q1 := afterInstall) (Q2 := Ty) (tcb.install_tcb_cap.delRP I hKZ hPI d.1 d.2.1 d.2.2 ht
    (by simp [layout.tcb.SLOT_VTABLE]) (by simp [layout.tcb.SLOT_VTABLE]) P.src (fun _ => hvslot)
    (fun _ => vvalid) (by simp [layout.tcb.SLOT_VTABLE])) (fun _ _ d => ?_) fun _ h => h.1.ty
  exact qq_bind (Q1 := Ty) (Q2 := Ty)
    (tcb.install_buffer.s1aTy (buffer := (bc, bs)) I P.core0 d.1 ht P.src hba fun h => by
      obtain ⟨eq, facts⟩ := hbs h
      exact ⟨eq ▸ hbslot, facts⟩)
    (fun _ _ h => (WP.spec_ok _).2 h) fun _ h => h

set_option maxHeartbeats 3000000 in
/-- SetEPTRoot retains the typing through its explicit deletion and CTE insertion. -/
theorem tcb.decode.setEpt_s1aTy (hA : P0.ArchTotal ar) {s : S} {a : A} {t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) :
    tcb.decode st ar s a fl4_abi.label.TCBSetEPTRoot t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  have ht := D.cap.2.1 t rfl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  have ty1 := I.tyk s s1 I.ty vk1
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
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.sts (q.nodes _ q.cur) (q.tcbs _ q.curT))) fun _ ⟨d, w⟩ => ?_
  have keep := stt_osk P.os q q.curT w
  rw [tcb_slot_val, bind_ok]
  have hi : layout.tcb.SLOT_EPT.val < 7 := by simp [layout.tcb.SLOT_EPT]
  have hy := d.2.slot I ht hi
  have hE : slotIdx t layout.tcb.SLOT_EPT ∈ EptS H.tcbs := ⟨t, ht, by simp [layout.tcb.SLOT_EPT]⟩
  have apart : src ≠ slotIdx t layout.tcb.SLOT_EPT := fun eq => hXE src hs hn (eq ▸ hE)
  have old : capA st _ (slotIdx t layout.tcb.SLOT_EPT) = .Null ∨ K (capA st _ (slotIdx t layout.tcb.SLOT_EPT)) :=
    (d.2.sys.ep _ hy.1 hE).imp id fun ⟨p', l', m', a', v', e⟩ =>
      e ▸ I.s2 _ (Or.inr (Or.inl ⟨p', l', m', a', v', rfl⟩))
  refine WP.spec_bind (WP.spec_and (cdt.delete.delR I d.2 hy) (cdt.delete.capK I d.2 hy.1 old)) ?_
  rintro ⟨r, s2, _⟩ ⟨R2, k2⟩
  try simp only [uncurry_apply_pair] at R2 k2 ⊢
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 R2.ty
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have source := (k2 src hsrc apart).trans ((keep.capA hsrc).trans hc)
    unfold cdt.insert
    rw [capA_eq, bind_ok, source]
    refine WP.spec_bind (cdt.insert_with_cap.s1aTy I R2.ty R2.sys.sys.stz.1.1.mdbS hsrc hy.1 apart
      (I.del.dcan _ hy) source (fun e => by cases e) hw) fun _ h => ?_
    exact (WP.spec_ok _).2 h

end Fl4ProofsA64.P1.W7.R.ST
