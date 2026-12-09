/-
P1 (aarch64, A64-P1 Wave-22 slot 5, part 4): **`[S] hNI` discharged from the chain's `SysL.ct : CtOff`** (no record extension).

`SnDecC`'s last conjunct `hNI` (S1aCnVC: the CNode target lookup of the invoked CNode cap returns no IRQ-node slot) was a named `[S]` premise.
The chain already carries `SysL.ct : CtOff (L.ksb s) OS s` (MdbCtOff, gen 104: every `OS` slot's CNode cap has its slots off the IRQ node).
QueueSlotTyDec's `body_in` / `resolve_in` / `lookup_op_in` walk with the invariant `RootOK OS c`; strengthened to `RootOK OS c ∧ CtOffP kb c`:
* **`body_ni`**, **`resolve_ni`**, **`lookup_op_ni`**, **`lookup_tgt_ni`**: every resolved slot is an `OS` slot off the IRQ node (the resolved slot is
  `slotIdx ptr offset`, `offset < 2 ^ radix`, of the current CNode cap, `CtOffP`'s first clause; the next level's cap is read from an `OS` slot, so
  `CtOff` gives its `CtOffP`). `lookup_op_ni` holds for both `b0` (target and source/pivot lookups).
* **`cnNI_ofCt`**: `hNI` for the cap of any `OS` slot, from `SlotTy` and `CtOff`.
* **`SnDecC'`**: `SnDecC` without its `hNI` conjunct; **`KDec.ofSnC'`**: S1aKsbGen's `KDec.ofSnC` with `hNI` from the inner state's chain
  (`D.ch.sys.ct`) and the decode's `SysPlace` (`ty`, `src`); **`syscall.syscall.sendC.entK'`**: `sendC.entK` over `SnPreG (SnDecC')`, i.e. without `[S] hNI`.

`hNIp` (Rotate's pivot, S1aCnRtVC / S1aKsbWire's `SnDecC3`) is covered by `lookup_op_ni` and wired in `S1aCnNiOfCt3` (`SnDecC3'`). Named premises of `sendC.entK'`: [P]
`P0.ArchTotal`; [S] `SnDecC'` (the lookups' facts without `hNI`); the per-run `SnPreG` (`SnFlt` on the blocking shape, `SnRun`). No new premise.
New file only.
-/
import Fl4ProofsA64.P1.S1aKsbWire
import Fl4ProofsA64.P1.MdbCtOff

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg Rp Nt : Set U64} {H : Heap}

local notation "wa" => core.num.U64.wrapping_add

set_option hygiene false in
local macro "lf_errN" : tactic => `(tactic| first
  | (simp only [WP.spec_ok]; done)
  | (simp only [WP.spec_ok]; intro x hx; cases hx; done)
  | (rw [WP.spec_ok]; intro x hx; cases hx; done)
  | (simp [WP.spec_ok]; done))

set_option maxHeartbeats 4000000 in
/-- One step of `resolve_address_bits` under `RootOK ∧ CtOffP`: a resolved slot is an `OS` slot off the IRQ node; a next CNode cap keeps
the invariant (`body_in` with `CtOff`). -/
theorem body_ni {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s) (cptr : U64)
    (c : capability.Cap) (n fuel : U64) (hc : RootOK OS c ∧ CtOffP (L.ksb s) c) :
    cspace.resolve_address_bits_loop.body st s cptr c n fuel ⦃ r =>
      match r with
      | .done y => ∀ x, y = .Ok x → x.slot ∈ OS ∧ ¬ IslN (L.ksb s) x.slot
      | .cont x' => (RootOK OS x'.1 ∧ CtOffP (L.ksb s) x'.1) ∧ x'.2.2.val < fuel.val ⦄ := by
  have hS : P0.StoreTotal st := L.total
  cases c
  case CNode ptr radix gs guard =>
    obtain ⟨⟨hin, hr⟩, hct⟩ := hc
    have hr64 : radix.val < 64 := hr _ _ _ _ rfl
    unfold cspace.resolve_address_bits_loop.body
    step as ⟨level, hlev⟩
    split
    · lf_errN
    split
    · lf_errN
    rename_i hf
    have hf' : 0 < fuel.val := by
      rcases Nat.eq_zero_or_pos fuel.val with h0 | h0
      · exact absurd (UScalar.eq_of_val_eq (by simp [h0])) hf
      · exact h0
    step as ⟨fuel1, hf1⟩
    step as ⟨i, hi⟩
    step as ⟨shift, hsh⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨g, hg⟩
    split
    · lf_errN
    split
    · lf_errN
    split
    · lf_errN
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step with mask_val as ⟨i6, hi6⟩
    step as ⟨offset, hoff⟩
    step with slot_index_in as ⟨slot, hslot⟩
    have hlt : offset.val < 2 ^ (radix.val % 64) := by
      rw [Nat.mod_eq_of_lt hr64, hoff]
      exact and_lt_pow hi6
    have hslotO : slot ∈ OS := by
      rw [hslot]
      exact hin.1 ptr radix gs guard rfl offset hlt
    have hslotN : ¬ IslN (L.ksb s) slot := by
      rw [hslot]
      exact hct.1 ptr radix gs guard rfl offset hlt
    split
    · simp only [WP.spec_ok]; rintro x ⟨⟩; exact ⟨hslotO, hslotN⟩
    refine WP.spec_bind (spec_eqv (P0.obj.Slot.cap.p0 st slot s hS)) fun nc hnc' => ?_
    have hnc := hnc'.1
    cases nc
    case CNode p' r' g' b' =>
      rw [WP.spec_ok]
      have hd : capability.Cap.decode (L.mem s slot) (L.mem s (wa slot 8#u64)) = ok (.CNode p' r' g' b') := by
        rw [← DPF.slot_cap_dec]; exact hnc
      have hca : capA st s slot = .CNode p' r' g' b' := by
        exact okinj ((capA_eq s slot).symm.trans hnc)
      have hP := hCt slot hslotO
      rw [hca] at hP
      have hR : RootOK OS (.CNode p' r' g' b') :=
        ⟨((hT slot hslotO).1 _ hd).2, fun p r g b e => by cases e; exact decode_rad hd⟩
      have hfu : fuel1.val < fuel.val := by omega
      first
        | exact ⟨⟨hR, hP⟩, hfu⟩
        | exact ⟨hR, hP, hfu⟩
    all_goals (simp only [WP.spec_ok]; rintro x ⟨⟩; exact ⟨hslotO, hslotN⟩)
  all_goals (unfold cspace.resolve_address_bits_loop.body; lf_errN)

/-- **`resolve_address_bits` from a `RootOK ∧ CtOffP` root returns an `OS` slot off the IRQ node.** -/
theorem resolve_ni {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s)
    (c : capability.Cap) (hc : RootOK OS c ∧ CtOffP (L.ksb s) c) (cptr n : U64) :
    cspace.resolve_address_bits st s c cptr n ⦃ r => ∀ x, r = .Ok x → x.slot ∈ OS ∧ ¬ IslN (L.ksb s) x.slot ⦄ := by
  unfold cspace.resolve_address_bits cspace.resolve_address_bits_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val) (inv := fun x => RootOK OS x.1 ∧ CtOffP (L.ksb s) x.1)
  · rintro ⟨c1, n1, f1⟩ hx
    first
    | exact body_ni hT hCt cptr c1 n1 f1 hx
    | (have h := body_ni hT hCt cptr c1 n1 f1 hx
       convert h using 2
       rename_i r; cases r <;> rfl)
  · exact hc

set_option maxHeartbeats 2000000 in
/-- **The CNode operations' lookup (target / source / pivot) returns an `OS` slot off the IRQ node** (`lookup_op_in` with `CtOff`). -/
theorem lookup_op_ni {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s) (b0 : Bool)
    (c : capability.Cap) (hc : RootOK OS c ∧ CtOffP (L.ksb s) c) (i d : U64) :
    cspace.lookup_slot_for_cnode_op st s b0 c i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄ := by
  unfold cspace.lookup_slot_for_cnode_op
  refine WP.spec_bind (Pₘ := fun _ => True) (by cases c <;> simp [WP.spec_ok]) fun b _ => ?_
  split
  · split
    · lf_errN
    split
    · lf_errN
    refine WP.spec_bind (resolve_ni hT hCt c hc i d) fun r hr => ?_
    rcases r with r1 | lf
    · dsimp only
      split
      · lf_errN
      · rw [WP.spec_ok]; intro x hx; cases hx; exact (hr r1 rfl).2
    · dsimp only
      lf_errN
  · lf_errN

/-- **The CNode target lookup returns no IRQ-node slot** from a `RootOK ∧ CtOffP` root. -/
theorem lookup_tgt_ni {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s)
    (c : capability.Cap) (hc : RootOK OS c ∧ CtOffP (L.ksb s) c) (i d : U64) :
    cspace.lookup_target_slot st s c i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄ :=
  lookup_op_ni hT hCt false c hc i d

/-- **`hNI` for the cap of an `OS` slot**, from `SlotTy` and `CtOff` (module docstring). -/
theorem cnNI_ofCt {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s) {x : U64}
    (hx : x ∈ OS) {cap : capability.Cap} (hc : obj.Slot.cap st x s = ok cap) :
    ∀ p r g b, cap = .CNode p r g b →
      ∀ i d, cspace.lookup_target_slot st s cap i d ⦃ y => ∀ z, y = .Ok z → ¬ IslN (L.ksb s) z ⦄ := by
  intro p r g b e i d
  subst e
  have hd : capability.Cap.decode (L.mem s x) (L.mem s (wa x 8#u64)) = ok (.CNode p r g b) := by
    rw [← DPF.slot_cap_dec]; exact hc
  have hca : capA st s x = .CNode p r g b := by
    exact okinj ((capA_eq s x).symm.trans hc)
  have hP := hCt x hx
  rw [hca] at hP
  exact lookup_tgt_ni hT hCt _ ⟨⟨((hT x hx).1 _ hd).2, fun p r g b e => by cases e; exact decode_rad hd⟩, hP⟩ i d

variable {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **`SnDecC` without `hNI`** (module docstring). -/
def SnDecC' (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmC cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **`SnDecC'` gives `SnDecC` at a chain state** (`hNI` by `cnNI_ofCt` from the chain's `SysL.ct` and the decode's `SysPlace`). -/
theorem SnDecC'.toSnDecC {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (h : SnDecC' st H Cs OS U Ac s cptr) : SnDecC st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨hsn, Dp, Pp'⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨hsn, Dp, Pp', cnNI_ofCt Pp'.ty D.ch.sys.ct Pp'.src ec⟩

/-- **`KDec.ofSnC` over `SnDecC'`** (module docstring). -/
theorem KDec.ofSnC' (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDecC' st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr call blk don fp :=
  KDec.ofSnC hA D (hDec.toSnDecC D) call blk don fp

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over a CNode cap without `[S] hNI`**: S1aKsbGen's `sendC.entK` over `SnPreG (SnDecC')` (module docstring). -/
theorem syscall.syscall.sendC.entK' (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecC' st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecC' st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnC' hA D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
