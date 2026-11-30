/-
P1 (aarch64, gen 111): **`DelR` across `cdt.insert_with_cap`** and the install's `DelR` post (Architect ruling of
2026-11-29 09:26Z, item 1): the next deletion of a chained install (SetSpace's three installs) starts from `DelR`.

* **`cdt.insert_with_cap.jv`**: `insert_with_cap` of a typed cap `nc` (`CapTy`, encodable, no frame or the slot no
  IPC-buffer slot) from a non-untyped source into a slot of `OS` keeps `JV` (`J`'s `Cur0R` and `SlotTy`, `VcTy`),
  writes only `OS` slot words (`W7.CapW T {InOS OS} ∅`) and keeps every other slot's cap words (`CapKeep`). The
  steps are QueueZombieN's `JV.setcB` (the new cap), `JV.prev` / `JV.nextw` (the four link words: the source's old
  `NEXT` is an MDB link by `SlotTy`), QueueVsWs's `osw` for the write set (`cdt.swap.jvoB`'s shape). This is the
  JV-level [P] `TcbPlace7.ins7` / `TcbPlace9.ins7` shape (QueueDecTcb2 / QueueDecTcbV), here a theorem.
* **`CapTy.of_soa`**: `same_object_as nc sc` for a `TcbK` cap (MdbInsL) carries `sc`'s `CapTy` to `nc` (the same
  constructor and object; a CNode keeps its radix).
* **`cdt.insert_with_cap.delR`**: MdbDelIn's `DelR` kept: `JV` as above, `Ty` by `TyK` over QueueVsKeep's `vsk_cw`,
  `IrqN` by QueueZombieS's `IrqN.ck` (the destination is off the IRQ node), `SysL ∧ SymL ∧ VcCap` by MdbInsL's
  `cdt.insert_with_cap.sysLV`, (gen 113) `FrUb` by MdbCapI's `cdt.insert_with_cap.ciA` (MdbFrUb's `FrUbP.al`).
* **`tcb.install_tcb_cap.delR`** (beside MdbInsL's `tcb.install_tcb_cap.sysL`, unchanged): `install_tcb_cap` of a
  `TcbK` cap (or `Null`) into TCB slot `index ≠ 2` keeps `DelR` (MdbDelIn's `cdt.delete.delR`, then
  `cdt.insert_with_cap.delR` with the source's `CapTy` from `SlotTy`).

Named premises: none. No case fact beyond MdbDelIn's `DelIn`.
-/
import Fl4ProofsA64.P1.MdbInsL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The new cap's typing -/

set_option maxHeartbeats 4000000 in
/-- **`still_valid`'s object check carries the source's `CapTy` to a `TcbK` cap** (module docstring). -/
theorem CapTy.of_soa {nc sc : capability.Cap} (hk : TcbK nc) (h : objects.same_object_as nc sc = ok true)
    (ht : CapTy T Ω Sg H Rp Nt OS sc) : CapTy T Ω Sg H Rp Nt OS nc := by
  rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
    ⟨p, m, a, rfl⟩ <;>
  cases sc <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩, c1, c2⟩ := ht <;>
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> (try injections) <;> (try subst_vars) <;>
  first | exact h1 _ _ _ _ _ _ rfl | simp_all

/-! ## `insert_with_cap` on `JV` -/

/-- `set_untyped_cap_as_full` of a non-untyped source writes nothing. -/
theorem ucf_nu {s : S} {sc nc : capability.Cap} {src : U64} (h : isUtA sc = false) :
    cdt.set_untyped_cap_as_full st s sc nc src = ok s := by
  cases sc <;> simp_all [isUtA, cdt.set_untyped_cap_as_full]

/-- The insert's running facts: `JV`, the `OS`-word write set, the other slots' cap words. -/
def InsJ (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64)
    (Z : U64 → Nat) (Ac OS Vc Ub : Set U64) (s0 s : S) (x : U64) (s' : S) : Prop :=
  JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s' ∧ WritesIn st s s' (W7.CapW T {b | InOS OS b} ∅) ∧
    CapKeep st OS x s s'

theorem InsJ.lnk (hO : OSOK T Ω Sg OS) {s0 s s' : S} {x : U64}
    (h : InsJ st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s x s') {p k v : U64} (hp : p ∈ OS)
    (hk : k.val = 16 ∨ k.val = 24) (hj : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 (L.wr s' (wa p k) v)) :
    InsJ st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s x (L.wr s' (wa p k) v) := by
  have k32 : k.val < 32 := by rcases hk with e | e <;> omega
  have k8 : k.val % 8 = 0 := by rcases hk with e | e <;> omega
  exact ⟨hj, h.2.1.trans1 ((writesIn_wr (v := v) (hO.al hp k32 k8)).mono fun b e => by
    subst e; exact (osw hO hp).2 k k32 k8), h.2.2.trans (CapKeep.lnk hO hp hk)⟩

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` keeps `JV`** (module docstring). -/
theorem cdt.insert_with_cap.jv (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {src dest : U64} {nc sc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hdc : obj.sext48 dest = ok dest) (hut : isUtA sc = false)
    (hw : CapRt.EncWf nc) (hty : CapTy T Ω Sg H Rp Nt OS nc) (hnf : NoFrame nc ∨ dest ∉ BufS T) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => InsJ st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s dest s' ⦄ := by
  have lnx : LinkOK OS (NxA st s src) := (h.1.2 src hsrc).2.2 _ (sext48_eq _)
  unfold cdt.insert_with_cap
  refine WP.spec_bind (P0.objects.is_cap_revocable.p0 nc sc) fun rv _ => ?_
  rw [next_eq, bind_ok, ucf_nu hut, bind_ok]
  obtain ⟨w0, w1, he, hr⟩ := CapRt.decode_encode nc hw
  refine WP.spec_bind (WP.spec_and (JV.setcB hO hV h hd he hr hty hnf) (W7.obj.Slot.set_cap.capw (osw hO hd))) ?_
  rintro s2 ⟨⟨h2, k2, -⟩, o2⟩
  have P2 : InsJ st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s dest s2 :=
    ⟨h2, o2, fun y hy hne => ⟨(k2 y hy hne).1, (k2 y hy hne).2.1⟩⟩
  rw [set_prev_eq, bind_ok]
  have P3 := P2.lnk hO hd (k := 16#u64) (by simp) (JV.prev hO hV h2 hd (Or.inr hsrc))
  refine WP.spec_bind (set_nf_spec _ dest _ rv rv) ?_
  rintro s4 ⟨w4, rfl, hw4⟩
  have P4 := P3.lnk hO hd (k := 24#u64) (by simp) (JV.nextw hO hV P3.1 hd lnx (nxA_can s src) hw4)
  rw [set_next_eq, bind_ok]
  have P5 := P4.lnk hO hsrc (k := 24#u64) (by simp) (JV.nextw hO hV P4.1 hsrc (Or.inr hd) hdc
    (link_bits (L.mem (L.wr (L.wr s2 (wa dest 16#u64) src) (wa dest 24#u64) w4) (wa src 24#u64)) dest))
  simp only [obj.Slot.is_null, bind_ok]
  split
  · exact (WP.spec_ok _).2 P5
  · rename_i hn0
    have hnO : NxA st s src ∈ OS := lnx.resolve_left (by simpa using hn0)
    rw [set_prev_eq, WP.spec_ok]
    exact P5.lnk hO hnO (k := 16#u64) (by simp) (JV.prev hO hV P5.1 hnO (Or.inr hd))

end ST
end R
end W7

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## `DelR` across the insert and the install -/

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` keeps `DelR`** (module docstring). -/
theorem cdt.insert_with_cap.delR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {x y : U64} {nc sc : capability.Cap} (hx : x ∈ OS)
    (hy : y ∈ OSN OS (L.ksb s0)) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y) (hsc : capA st s x = sc)
    (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y)
    (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null) (C : InsC nc sc)
    (hty : CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS nc) (hyE : y ∉ EptS H.tcbs) :
    cdt.insert_with_cap st s nc sc x y ⦃ s' => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s' ⦄ := by
  obtain ⟨Ac1, hb⟩ := R.jv.1.parts
  have q := hb.1.choose_spec.choose_spec
  have hfib : ∀ p b i e, sc = .Untyped p b i e → i.val ≤ 2 ^ b.val := fun p b i e h => by
    have := C.ut; rw [h] at this; simp [isUtA] at this
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.insert_with_cap.jv I.del.os I.del.vc R.jv hx hy.1 hyc C.ut hw hty
    (Or.inr hyB)) (cdt.insert_with_cap.sysLV I.del.heap I.del.os hb R.sys R.sym R.vc hx hy.1 hxy hyc hsc hy0 hyB
    hcd hw hnc C hyE))
    (cdt.insert_with_cap.ciA (P := FrUbP Ub) I.del.os (fun ha hf h => FrUbP.al ha hf h) s nc sc x y
      R.sys.sys.stz.1.1.mdbS R.fu hx hy.1 hxy hyc hsc C.nn hw C.ub C.al C.nz hfib C.fe hy0)) ?_
  rintro s' ⟨⟨⟨j, w, k⟩, b, y', v⟩, f⟩
  exact ⟨j, I.tyk s s' R.ty (vsk_cw q I.del.vr w), b, y', v,
    IrqN.ck I.del.irq R.irq hy.2 fun z hz hne => k.cap hz hne, f⟩

set_option maxHeartbeats 4000000 in
/-- **`install_tcb_cap` keeps `DelR`** (module docstring). -/
theorem tcb.install_tcb_cap.delR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) {a : A} {target slot index src : U64} {nc : capability.Cap}
    (ht : target ∈ H.tcbs) (hi : index.val < 7) (hi2 : index.val ≠ 2) (hslot : slot ∈ OS)
    (hsrc : src ≠ 0#u64 → src ∈ OS) (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc) (hi5 : index.val ≠ 5) :
    tcb.install_tcb_cap st ar s a target slot index nc src ⦃ r =>
      DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ⦄ := by
  have hx := R.slot I ht hi
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.nullR I R hx)) ?_
  rintro ⟨r, s1, a1⟩ ⟨R1, n1⟩
  try simp only [uncurry_apply_pair] at R1 n1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 R1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target index) = .Null := okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 R1
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb => ?_
  split
  swap
  · exact (WP.spec_ok _).2 R1
  rename_i hbt
  obtain ⟨hs0, hso, hst⟩ := hb hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target index := fun e => C.nn (by rw [e]; exact hy0)
  have hsO := hsrc hs0
  have hty := CapTy.of_soa hK hso ((R1.jv.1.2 src hsO).1 _ (by rw [← DPF.slot_cap_dec]; exact capA_eq s1 src))
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (cdt.insert_with_cap.delR I R1 hsO hx hxy (I.del.dcan _ hx) rfl hy0
    (tcb_slot_notBufS I.del.heap ht hi hi2)
    ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw hnc0 C hty
    (tcb_slot_notEptS I.del.heap ht hi hi5)) fun s2 h2 => ?_
  exact (WP.spec_ok _).2 h2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
