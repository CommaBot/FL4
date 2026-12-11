/-
P1 (aarch64): R2 through a TCB slot install (A64-S1A gen 41).

`install_tcb_cap` deletes the old cap and inserts the new one if the source still names the same object. The
deletion preserves every cap predicate that holds of `Null` and zombies, so a root cap read before it still
equals the source's cap afterwards. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2DelArm
import Fl4ProofsA64.P1.S1aR2CnodeImage

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt U Ac Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop} {n : U64}

theorem S1aDelKeep.ofImage {s r : S} (h : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (base : L.ksb r = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s r) (image : S1aSlotImage st OS s r) :
    S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n r := by
  have R := S1aR2.ofImage h.1 base mem image
  refine ⟨?_, R.highRoots.symm.subset.trans h.2⟩
  unfold S1aDelM
  rwa [← R.highRoots]

/-- The insert of an unread capability, or of the source's own mapped one, into an empty slot keeps R2. -/
theorem cdt.insert_with_cap.r2C {s : S} {kb : U64} (hO : OSOK H.tcbs H.omega H.frame OS)
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) (base : L.ksb s = kb) (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (same : S1aR2Reads nc → nc = sc) (mapped : ∀ k, s1aTableKey nc = some k → s1aTableRef nc ≠ none)
    (empty : capA st s dest = .Null)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  have next := (hm.lnk hO hsrc).2
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw next)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd hsc hw next)) fun s' ⟨⟨writes, _, new, _, _, other, _⟩, turned⟩ => ?_
  refine K2.ofImage writes.1 (base.symm ▸ vsk_cw0 hR writes) (.copy K2.1.capRefs.refs hsrc hd hsd empty new
    (fun reads => (same reads).trans hsc.symm) mapped (S1aCapSame.insertSource (hsc.symm ▸ turned)) other)

/-- A deletion keeps every cap predicate holding of `Null` and the zombies. -/
theorem cdt.delete.capInvR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) {P : capability.Cap → Prop}
    (null : P .Null) (zombie : ∀ p t n, P (.Zombie p t n)) (h : CapInv st P OS s) :
    cdt.delete st ar s a x true ⦃ r => CapInv st P OS r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have E := I.del
  have field := LoopME.ciM (P := P) null zombie E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
    E.irqSt (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) I.fin I.tyk I.kl s (L.idleW s)
      (L.mem s (scA (L.idleW s))))
    (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
  have B := R.sys
  refine WP.spec_mono (cdt.delete.zqIGTMPQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
    E.irqSt R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl R.irq R.ty field.toP ?_) fun _ post => post.2.2.1.2
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
    CtOff.ks R.jv.ksb.symm B.ct⟩, FrOff.ks R.jv.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, h⟩

/-- The capabilities a TCB slot install copies that R2 reads: mapped roots. -/
def S1aInstallRoot (c : capability.Cap) : Prop :=
  (∃ p a, c = .Pml4 p true a) ∨ (∃ p a, c = .HighVSpace p true a) ∨ ∃ p l a v, c = .Ept p l true a v

/-- `d` carries the reference of `c` if they name the same table. -/
def S1aRefAt (c d : capability.Cap) : Prop :=
  ∀ k, s1aTableKey c = some k → s1aTableKey d = some k → s1aTableRef d = s1aTableRef c

/-- No step from `s` to `r` introduces a new reference to a table. -/
def S1aRefsMono (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s r : S) : Prop :=
  ∀ c, CapInv st (S1aRefAt c) OS s → CapInv st (S1aRefAt c) OS r

theorem S1aRefsMono.refl (s : S) : S1aRefsMono st OS s s := fun _ h => h

theorem S1aRefsMono.trans {s q r : S} (first : S1aRefsMono st OS s q) (second : S1aRefsMono st OS q r) :
    S1aRefsMono st OS s r := fun c h => second c (first c h)

theorem S1aRefsMono.keep {s r : S} (keep : OSKeep st OS s r) : S1aRefsMono st OS s r :=
  fun _ h y hy => (keep.capA hy).symm ▸ h y hy

theorem S1aRefAt.unkeyed {c d : capability.Cap} (h : s1aTableKey d = none) : S1aRefAt c d :=
  fun k _ key => by rw [h] at key; cases key

/-- At R2, a slot's capability gives the reference of every capability of its table. -/
theorem S1aRefAt.ofSlot {s : S} (refs : S1aRefs st OS s) {src : U64} (hs : src ∈ OS) :
    CapInv st (S1aRefAt (capA st s src)) OS s :=
  fun y hy k key other => refs.references y hy src hs k other key

/-- An insert of an unkeyed capability, or of the source's own, introduces no reference. -/
theorem S1aRefsMono.insert {s r : S} {src dest : U64} (hs : src ∈ OS)
    (new : capA st r dest = capA st s src ∨ s1aTableKey (capA st r dest) = none)
    (source : S1aCapSame st s r src) (keep : ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st r z = capA st s z) :
    S1aRefsMono st OS s r := by
  intro c h y hy
  by_cases hd : y = dest
  · rw [hd]
    rcases new with same | none
    · exact same.symm ▸ h src hs
    · exact .unkeyed none
  by_cases hsrc : y = src
  · rcases source with same | ⟨_, unread⟩
    · rw [hsrc, same]
      exact h src hs
    · refine .unkeyed ?_
      rw [hsrc]
      cases other : s1aTableKey (capA st r src) with
      | none => rfl
      | some k => exact absurd (s1aTableKey.reads other) unread
  rw [keep y hy hsrc hd]
  exact h y hy

/-- A deletion introduces no reference. -/
theorem cdt.delete.refsR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => S1aRefsMono st OS s r.2.1 ⦄ := by
  refine WP.spec_mono (cdt.delete.capInvR I R hx
    (P := fun d => ∀ c, CapInv st (S1aRefAt c) OS s → S1aRefAt c d)
    (fun c _ => .unkeyed rfl) (fun _ _ _ c _ => .unkeyed rfl) (fun y hy c h => h y hy))
    fun r h c start y hy => h y hy c start

theorem objects.same_object_as.root {nc sc : capability.Cap} (root : S1aInstallRoot nc)
    (h : objects.same_object_as nc sc = ok true) (refs : S1aRefAt nc sc) : sc = nc := by
  rcases root with ⟨p, a, rfl⟩ | ⟨p, a, rfl⟩ | ⟨p, l, a, v, rfl⟩
  · cases sc with
    | Pml4 q m b =>
      have same : q = p := by
        simp only [objects.same_object_as, objects.same_region_as] at h
        (repeat' split at h) <;> simp_all
      subst q
      have agree := refs (1, p) rfl rfl
      cases m <;> simp [s1aTableRef] at agree ⊢
      exact agree
    | _ => simp [objects.same_object_as, objects.same_region_as] at h
  · cases sc with
    | HighVSpace q m b =>
      have same : q = p := by
        simp only [objects.same_object_as, objects.same_region_as] at h
        (repeat' split at h) <;> simp_all
      subst q
      have agree := refs (3, p) rfl rfl
      cases m <;> simp [s1aTableRef] at agree ⊢
      exact agree
    | _ => simp [objects.same_object_as, objects.same_region_as] at h
  · cases sc with
    | Ept q level m b w =>
      have same : q = p ∧ level = l := by
        simp only [objects.same_object_as, objects.same_region_as] at h
        (repeat' split at h) <;> simp_all
      obtain ⟨rfl, rfl⟩ := same
      have agree := refs (2, q) rfl rfl
      cases m <;> simp [s1aTableRef] at agree ⊢
      exact agree
    | _ => simp [objects.same_object_as, objects.same_region_as] at h

theorem S1aInstallRoot.mapped {c : capability.Cap} (h : S1aInstallRoot c) : s1aTableRef c ≠ none := by
  rcases h with ⟨p, a, rfl⟩ | ⟨p, a, rfl⟩ | ⟨p, l, a, v, rfl⟩ <;> exact fun h => by cases h

/-- `insert_with_cap` of an unkeyed capability, or of the source's own, introduces no reference. -/
theorem cdt.insert_with_cap.refs {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (new : nc = capA st s src ∨ s1aTableKey nc = none) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => S1aRefsMono st OS s s' ⦄ := by
  have next := (hm.lnk hO hsrc).2
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw next)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd hsc hw next)) fun s' ⟨⟨_, _, written, _, _, other, _⟩, turned⟩ => ?_
  exact .insert hsrc (by rw [written]; exact new) (S1aCapSame.insertSource (hsc.symm ▸ turned)) other

set_option maxHeartbeats 3000000 in
/-- **A TCB slot install keeps any state assertion** carried across the slot's deletion and the one insert. -/
theorem tcb.install_tcb_cap.phi {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) {a : A} {target slot index src : U64}
    {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) {Φ : S → Prop}
    (del : cdt.delete st ar s a (slotIdx target index) true ⦃ r => Φ r.2.1 ⦄)
    (ins : ∀ q, Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s0 q → src ∈ OS → src ≠ slotIdx target index →
      capA st q (slotIdx target index) = .Null → objects.same_object_as nc (capA st q src) = ok true →
      TcbK nc → CapRt.EncWf nc → capA st q src ≠ .Null →
      cdt.insert_with_cap st q nc (capA st q src) src (slotIdx target index) ⦃ q' => Φ q' ⦄) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r => Φ r.2.1 ⦄ := by
  have hx := R.slot I ht hi
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx) del)
    (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨R1, -⟩, K3⟩, n1⟩
  try simp only [uncurry_apply_pair] at R1 K3 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 K3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have empty : capA st s1 (slotIdx target index) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 K3
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb' => ?_
  split
  swap
  · exact (WP.spec_ok _).2 K3
  rename_i hbt
  obtain ⟨hs0, hso, -⟩ := hb' hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target index := fun e => C.nn (by rw [e]; exact empty)
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (ins s1 K3 R1 (hsrc hs0) hxy empty hso hK hw C.nn) fun _ K4 => ?_
  exact (WP.spec_ok _).2 K4

set_option maxHeartbeats 3000000 in
/-- **A TCB slot install keeps R2** when the new capability is unread, or a mapped root whose reference the
entry's slots agree on. -/
theorem tcb.install_tcb_cap.r2G {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (vsK : ∀ c, K c → S1aVsCap c)
    (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) {a : A} {target slot index src : U64}
    {nc : capability.Cap} (ht : target ∈ H.tcbs) (hi : index.val < 7) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (root : S1aR2Reads nc → CapInv st (S1aRefAt nc) OS s ∧ S1aInstallRoot nc)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ∧ S1aRefsMono st OS s r.2.1 ⦄ := by
  have hx := R.slot I ht hi
  have hO := I.del.os
  refine tcb.install_tcb_cap.phi I hKZ hPI R Q ht hi hsrc hnc
    (Φ := fun q => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ S1aRefsMono st OS s q)
    (WP.spec_and (cdt.delete.r2R I vsK hPl place ptKs R hx K2) (cdt.delete.refsR I R hx))
    fun q ⟨K3, M1⟩ R1 hsO hxy empty hso _ hw nn => ?_
  have copied : S1aR2Reads nc → nc = capA st q src := fun reads =>
    (objects.same_object_as.root (root reads).2 hso (M1 nc (root reads).1 src hsO)).symm
  have mapped : ∀ k, s1aTableKey nc = some k → s1aTableRef nc ≠ none := fun k key =>
    (root (s1aTableKey.reads key)).2.mapped
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.r2C hO I.del.vr R1.jv.ksb R1.sys.sys.stz.1.1.mdbS hsO hx.1
    hxy (I.del.dcan _ hx) rfl nn hw copied mapped empty K3)
    (cdt.insert_with_cap.refs hO R1.sys.sys.stz.1.1.mdbS hsO hx.1 hxy (I.del.dcan _ hx) rfl nn hw (by
      by_cases reads : S1aR2Reads nc
      · exact Or.inl (copied reads)
      · refine Or.inr ?_
        cases key : s1aTableKey nc with
        | none => rfl
        | some k => exact absurd (s1aTableKey.reads key) reads))) fun _ ⟨K4, M2⟩ => ⟨K4, M1.trans M2⟩

/-- `obj.Tcb.set_ipc_buffer` writes a TCB word: no VSpace word and no slot. -/
theorem obj.Tcb.set_ipc_buffer.vk {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {t v : U64} (ht : t ∈ H.tcbs) :
    obj.Tcb.set_ipc_buffer st t s v ⦃ s' => L.ksb s' = L.ksb s ∧ VsKeep st (L.ksb s0) Pt s s' ⦄ := by
  refine WP.spec_mono (obj.Tcb.set_ipc_buffer.wr s t v) fun s' e => ?_
  subst e
  obtain ⟨_, hb⟩ := R.jv.1.parts
  have q := hb.1.choose_spec.choose_spec
  have w : WritesIn st s (L.wr s (wa t 3512#u64) v) (· = wa t 3512#u64) :=
    writesIn_wr (field_aligned (q.tcbs t ht) (by simp) (by simp))
  exact ⟨w.1, VsKeep.of_w I.del.vr.al w fun b hb same =>
    out_ne_field (q.omega _ (I.del.vr.om b hb)) ht (q.tcbs t ht) (K := 3512#u64) (by simp) (by rw [same])⟩

set_option maxHeartbeats 3000000 in
/-- **`install_buffer` keeps any state assertion** carried across the slot's deletion, the one insert and the writes in between;
`keep` is also told that those writes keep [J] `RunVcpuInv` and `BlkOK`, and which call made them, and `ins` that
`still_valid` returned `true`. -/
theorem tcb.install_buffer.phiG {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {t slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (hal : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) {Φ : S → Prop}
    (del : cdt.delete st ar s a (slotIdx t layout.tcb.SLOT_BUFFER) true ⦃ r => Φ r.2.1 ⦄)
    (keep : ∀ q r : S, Φ q → L.ksb q = L.ksb s0 → L.ksb r = L.ksb s0 → VsKeep st (L.ksb s0) Pt q r →
      OSKeep st OS q r → (RunVcpuInv st H.tcbs q → RunVcpuInv st H.tcbs r) →
      (BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q →
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r) →
      (obj.Tcb.set_ipc_buffer st t q baddr = ok r ∨ sched.reschedule_required st q = ok r) → Φ r)
    (ins : ∀ q, Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s0 q → buffer.2 ≠ 0#u64 → buffer.2 ∈ OS →
      buffer.2 ≠ slotIdx t layout.tcb.SLOT_BUFFER → capA st q (slotIdx t layout.tcb.SLOT_BUFFER) = .Null →
      (∃ p sz rights m e aid va, buffer.1 = .Frame p sz rights false m e aid va) → capA st q buffer.2 ≠ .Null →
      CapRt.EncWf buffer.1 → tcb.still_valid st q t slot buffer.1 buffer.2 = ok true →
      cdt.insert_with_cap st q buffer.1 (capA st q buffer.2) buffer.2 (slotIdx t layout.tcb.SLOT_BUFFER)
        ⦃ q' => Φ q' ⦄) :
    tcb.install_buffer st ar s a t slot baddr buffer ⦃ r => Φ r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hx := R.slot I ht hi
  unfold tcb.install_buffer
  rw [tcb_slot_val, bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.nullR I R hx)) del) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨R1, n1⟩, K3⟩
  try simp only [uncurry_apply_pair] at R1 n1 K3 ⊢
  cases r with
  | Err ex =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 K3
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (spec_eqv (WP.spec_and (WP.spec_and (obj.Tcb.set_ipc_buffer.delR I R1 ht hal)
      (obj.Tcb.set_ipc_buffer.vk I R1 ht)) (obj.Tcb.set_ipc_buffer.wr s1 t baddr)))
      fun s2 ⟨srun, ⟨⟨R2, k2⟩, base2, mem2⟩, wr2⟩ => ?_
    have K4 : Φ s2 := keep s1 s2 K3 R1.jv.ksb (base2.trans R1.jv.ksb) mem2 k2 (fun _ => R2.jv.1.1.2) (fun h => by
      rw [wr2]
      exact (plainW_all (K := 3512#u64) (v := baddr) h ht (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).1) (Or.inl srun)
    obtain ⟨c, src⟩ := buffer
    try simp only [uncurry_apply_pair]
    refine WP.spec_bind (spec_eqv (tcb.still_valid.soa s2 t slot c src)) fun b ⟨ev, hb⟩ => ?_
    refine WP.spec_bind (Pₘ := fun s3 => Φ s3 ∧ L.ksb s3 = L.ksb s0 ∧ SysL st H Cs OS ia ie s3 ∧
        ∃ Ac' : Set U64, BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3) ?_ ?_
    · split
      swap
      · exact (WP.spec_ok _).2 ⟨K4, R2.jv.ksb, R2.sys, R2.jv.1.parts⟩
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
      refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.insert_with_cap.sysLVB I.del.heap I.del.os
        blk2 R2.sys R2.sym R2.vc hs hx.1 apart canon rfl empty
        (Or.inr ⟨Or.inr ⟨p, sz, rights, m, e, aid, va, rfl⟩,
          ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩⟩)
        ⟨slot, hslot, by rw [soa_thread hthread]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw (fun h => by cases h) C
        (tcb_slot_notEptS I.del.heap ht hi (by simp [layout.tcb.SLOT_BUFFER])))
        (cdt.insert_with_cap.lrF I.del.os (LR.self s2) hs hx.1 apart canon rfl C.nn hw (hm.lnk I.del.os hs).2))
        (ins s2 K4 R2 hnz hs apart empty ⟨p, sz, rights, m, e, aid, va, rfl⟩ C.nn hw (valid ▸ ev))) ?_
      rintro s3 ⟨⟨⟨B3, _, _⟩, w, _⟩, K5⟩
      exact ⟨K5, w.1.trans R2.jv.ksb, B3, (Cur0R.capw7 R2.jv.1.1 w fun _ h => h).bxi⟩
    · rintro s3 ⟨K5, kb3, B3, A3, hb3⟩
      refine WP.spec_bind (sched.cur_thread.spec s3) fun _ _ => ?_
      simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
      split
      swap
      · exact (WP.spec_ok _).2 K5
      obtain ⟨⟨Qr, Rr, qr⟩, hBr, -, -, hSgr⟩ := hb3.blk
      have blk4 : sched.reschedule_required st s3 ⦃ s4 =>
          BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 →
          BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s4 ⦄ := by
        by_cases h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3
        · exact WP.spec_mono (sched.reschedule_required.blk s3 h) fun _ r _ => r.1
        · exact WP.spec_mono (sched.reschedule_required.dfK s3 hb3.blk) fun _ _ h' => absurd h' h
      refine WP.spec_bind (spec_eqv (WP.spec_and (WP.spec_and (sched.reschedule_required.dfK s3 hb3.blk) (WP.spec_and
        (sched.reschedule_required.fldX s3 Qr Rr qr hBr hSgr (K := 3328#u64) (by simp) (by simp) (by simp) (by simp))
        (sched.reschedule_required.fldX s3 Qr Rr qr hBr hSgr (K := 3672#u64) (by simp) (by simp) (by simp) (by simp))))
        blk4)) fun s4 ⟨rrun, ⟨⟨_, w, lv⟩, fa, fb⟩, bk4⟩ => ?_
      have vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := kb3.symm ▸ I.del.vr
      have q := hb3.1.choose_spec.choose_spec
      have table := TabF.of vr q B3.ly.ksw h0
      have d : DF st H Cs (L.curW s3) ∅ s3 s4 := DF.ofKL w lv (LvF.none_le _)
      have words := VsKeep.of_w vr.al d.w (fun b hV hD => hV.elim (DfW.notPtW q vr hD)
        (DfW.notAsW I.del.heap table vr q.nodes hD))
      have slots : OSKeep st OS s3 s4 := OSKeep.of_in I.del.os d.w fun x hx b hb h1 h2 hF => by
        rcases hF with hk | ⟨o, ho, _, _, _⟩
        · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hb3.blk.2.2.2.2.sub
            (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1
            h2 (K8.KW.to7 hk)
        · exact absurd ho (Set.notMem_empty _)
      exact (WP.spec_ok _).2 (keep s3 s4 K5 kb3 (d.w.1.trans kb3) (kb3 ▸ words) slots
        (fun e => e.rvSt fun y hy => ⟨by rw [stA_eq]; exact fa y hy, fb y hy⟩) bk4 (Or.inr rrun))

set_option maxHeartbeats 3000000 in
/-- **The IPC buffer install keeps any state assertion** carried across the slot's deletion, steps that keep every
slot and VSpace word, and the one frame insert. -/
theorem tcb.install_buffer.phi {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {t slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (hal : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1) {Φ : S → Prop}
    (del : cdt.delete st ar s a (slotIdx t layout.tcb.SLOT_BUFFER) true ⦃ r => Φ r.2.1 ⦄)
    (keep : ∀ q r : S, Φ q → L.ksb q = L.ksb s0 → L.ksb r = L.ksb s0 → VsKeep st (L.ksb s0) Pt q r →
      OSKeep st OS q r → Φ r)
    (ins : ∀ q, Φ q → DelR st H Cs OS Vc Ub Ac Ty ia ie s0 q → buffer.2 ≠ 0#u64 → buffer.2 ∈ OS →
      buffer.2 ≠ slotIdx t layout.tcb.SLOT_BUFFER → capA st q (slotIdx t layout.tcb.SLOT_BUFFER) = .Null →
      (∃ p sz rights m e aid va, buffer.1 = .Frame p sz rights false m e aid va) → capA st q buffer.2 ≠ .Null →
      CapRt.EncWf buffer.1 →
      cdt.insert_with_cap st q buffer.1 (capA st q buffer.2) buffer.2 (slotIdx t layout.tcb.SLOT_BUFFER)
        ⦃ q' => Φ q' ⦄) :
    tcb.install_buffer st ar s a t slot baddr buffer ⦃ r => Φ r.2.1 ⦄ :=
  tcb.install_buffer.phiG I h0 R ht hslot hal hbuf del (fun q r h a b c d _ _ _ => keep q r h a b c d)
    (fun q h R n m ne e f nn w _ => ins q h R n m ne e f nn w)

set_option maxHeartbeats 3000000 in
/-- **The IPC buffer install keeps R2**: the new capability, if any, is unread. -/
theorem tcb.install_buffer.r2 {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (vsK : ∀ c, K c → S1aVsCap c)
    (hPl : ArchPlat ar) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) (h0 : 0#u64 ∈ Cs)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {t slot baddr : U64}
    {buffer : capability.Cap × obj.Slot} (ht : t ∈ H.tcbs) (hslot : slot ∈ OS) (hal : baddr.val % 1024 = 0)
    (hbuf : buffer.2 ≠ 0#u64 → buffer.2 ∈ OS ∧ (∃ p sz rights m e aid va,
      buffer.1 = .Frame p sz rights false m e aid va) ∧ CapRt.EncWf buffer.1)
    (unread : buffer.2 ≠ 0#u64 → ¬ S1aR2Reads buffer.1)
    (K2 : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    tcb.install_buffer st ar s a t slot baddr buffer ⦃ r =>
      S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ∧ S1aRefsMono st OS s r.2.1 ⦄ := by
  have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
  have hx := R.slot I ht hi
  refine tcb.install_buffer.phi I h0 R ht hslot hal hbuf
    (Φ := fun q => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q ∧ S1aRefsMono st OS s q)
    (WP.spec_and (cdt.delete.r2R I vsK hPl place ptKs R hx K2) (cdt.delete.refsR I R hx))
    (fun q r h hq hr mem same => ⟨h.1.osKeep hq hr mem same, h.2.trans (.keep same)⟩)
    fun q ⟨K4, M2⟩ R2 hnz hs apart empty ⟨p, sz, rights, m, e, aid, va, shape⟩ nn hw => ?_
  have plain := unread hnz
  rw [shape] at plain hw ⊢
  have nokey : s1aTableKey (.Frame p sz rights false m e aid va) = none := rfl
  have hm := R2.sys.sys.stz.1.1.mdbS
  have canon := I.del.dcan _ hx
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.r2C I.del.os I.del.vr R2.jv.ksb hm hs hx.1 apart canon rfl nn hw
    (fun reads => absurd reads plain) (fun k key => by rw [nokey] at key; cases key) empty K4)
    (cdt.insert_with_cap.refs I.del.os hm hs hx.1 apart canon rfl nn hw (Or.inr nokey)))
    fun _ ⟨K5, M3⟩ => ⟨K5, M2.trans M3⟩

end Fl4ProofsA64.P1.W7.R.ST
