/-
P3 (aarch64, A64-P3 S3 gen 10, ruling 13:44Z item 1): **the CNode Copy, Mint, Move and Mutate invocations** (FL4
`cnode::decode` with `decode_copy`, `copied_cap`) against l4v `decode_cnode_invocation` followed by
`set_thread_state Restart` and `invoke_cnode` (as `handle_invocation` runs them) — the A64 port of x86's
`P3/CnodeCopy` (`copied_rel`, `decode_copy_rel`, `cnode_copy_refines`) and `P3/CnodeDecode` (`decode_illegal`, the
dispatch), on the A64 leaves: `cap_insert_dA` (Copy, Mint) and `cap_move_jA` (Move, Mutate), both after
`JEntA.restartA` (`P3/RestartA`).

* `cnodeLabelOfA`: FL4's AArch64 CNode labels (21..28) as the spec's.
* **`copyOkA_of`** (spec side): when l4v's `derive_cap` of the masked (Mint: and badged) source gives a non-null cap,
  the source is no zombie, a badged source keeps its badge (an unbadged one may get a new one: Mint), and an untyped
  source is unchanged and has no `cdt` child (`CopyOkA`; x86 `CnodeShape.copied_shape`'s `isZb` / badge / `isUt`
  parts, on the spec caps).
* `UA.of_shapeA` / `sbk_of_shapeA`: a cap of the source's shape is `UA`-alike to it (an untyped cap unchanged) and of
  its badge kind — what `cap_insert_dA` / `cap_move_jA` ask (`hal`, `hk`).
* **`copied_relA`** (x86 `copied_rel`): FL4's `copied_cap` against the spec's `copyRestA`, the result `CapWfA`,
  `EncWf`, `CapValidA`, of the source's shape, an untyped source's abstract cap unchanged, and (copy / mint)
  `CopyOkA`; `derive_cap`'s `ensure_no_children` by `NoChildrenRelA` (from `noChildren_of_adjA` at the call site).
* **`decode_copy_relA`** (x86 `decode_copy_rel`): `decode_copy` against `copyTailA`, ending in `InvPostA`: the spec's
  error with the state unchanged, or the spec's invocation after which `set_thread_state Restart` (`JEntA.restartA`)
  and `invoke_cnode` (`cap_insert_dA` / `cap_move_jA`) end in a `JAtZAX`-related state, with the MDB tree and
  `SInvXA` carried.
* **`cnode_copy_refinesA`** (x86 `cnode_copy_refines`): `cnode::decode` for labels 24..27 (the target lookup,
  `lookup_slot_for_cnode_op_refinesA`, then `decode_copy_relA`); `cnode_illegal_refinesA`: every label outside 21..28
  (`IllegalOperation`). (Gen 11: the dispatch `cnode_decode_refinesA` moved to `P3/CnodeRotA`, extended with Rotate.)

Case hypotheses (decode-site facts, not premises): those of `JEntA.restartA` (`P`, `Y`, `hrun`, `hcur`, `hvs`,
`hvc`), A64 P1's tree at `OS` with `th`'s slots in it and its other slots null (`hT`, `hsub`, `hnul`, as
`cap_insert_dA`), the message (`hargs`: `syscall_arg i` is the `i`-th argument, as x86), the extra cap
(`ExtraRelA`), the label (`hlbl`). No named premise. New module.
-/
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.NoChildA
import Fl4ProofsA64.P1.MdbWin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Labels -/

/-- FL4's AArch64 CNode labels (`fl4_abi::label`, 21..28) as the spec's (x86 `cnodeLabelOf`). -/
def cnodeLabelOfA (lbl : U64) : Fl4SpecA64.GenInvocationLabels :=
  if lbl.val = 21 then .cnodeRevoke else if lbl.val = 22 then .cnodeDelete
  else if lbl.val = 23 then .cnodeCancelBadgedSends else if lbl.val = 24 then .cnodeCopy
  else if lbl.val = 25 then .cnodeMint else if lbl.val = 26 then .cnodeMove
  else if lbl.val = 27 then .cnodeMutate else if lbl.val = 28 then .cnodeRotate
  else .invalidInvocation

theorem u64_eq_iffA (x y : U64) : x = y ↔ x.val = y.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩

@[simp] theorem lblA_revoke : fl4_abi.label.CNodeRevoke.val = 21 := by simp [fl4_abi.label.CNodeRevoke]
@[simp] theorem lblA_copy : fl4_abi.label.CNodeCopy.val = 24 := by simp [fl4_abi.label.CNodeCopy]
@[simp] theorem lblA_mint : fl4_abi.label.CNodeMint.val = 25 := by simp [fl4_abi.label.CNodeMint]
@[simp] theorem lblA_move : fl4_abi.label.CNodeMove.val = 26 := by simp [fl4_abi.label.CNodeMove]
@[simp] theorem lblA_mutate : fl4_abi.label.CNodeMutate.val = 27 := by simp [fl4_abi.label.CNodeMutate]
@[simp] theorem lblA_rotate : fl4_abi.label.CNodeRotate.val = 28 := by simp [fl4_abi.label.CNodeRotate]

/-- **Copy / Mint's new cap is a root-kind cap only as the source, and never an unmapped one** (`copied_cap.rt`). -/
theorem cnode.copied_cap.rootDerivA3 {S : Type} {st : machine.Store S} [LawfulStore st] {s : S}
    {lbl len buf src : U64} {c nc : capability.Cap}
    (h : cnode.copied_cap st s lbl len buf src c = ok (.Ok (nc, false))) : RootDerivA nc c := by
  have w := cnode.copied_cap.rt (st := st) s lbl len buf src c
  rw [h, WP.spec_ok] at w
  have w := w nc false rfl
  exact RootDerivA.of_p1 ⟨w.1, w.2 rfl⟩

/-- `update_cap_data` changes no table-kind cap and makes none (both classes). -/
theorem objects.update_cap_data.kindEqA3 {pr : Bool} {data : U64} {c nc : capability.Cap}
    (h : objects.update_cap_data pr data c = ok nc) : KindEqA nc c :=
  ⟨fun r hk => by
    have w := objects.update_cap_data.rt pr data c
    rw [h, WP.spec_ok] at w
    exact w hk.to_p1, fun r hk => by
    have w := objects.update_cap_data.rt pr data c
    rw [h, WP.spec_ok] at w
    exact w hk.to_p1⟩

/-- `update_cap_data` changes no root-kind cap and makes none. -/
theorem objects.update_cap_data.rootMvA3 {pr : Bool} {data : U64} {c nc : capability.Cap}
    (h : objects.update_cap_data pr data c = ok nc) : RootMvA nc c :=
  RootMvA.of_kindEq (objects.update_cap_data.kindEqA3 h)

/-- **Move / Mutate's new cap is a root-kind cap only as the source** (`copied_cap.rt`). -/
theorem cnode.copied_cap.rootMvA3 {S : Type} {st : machine.Store S} [LawfulStore st] {s : S}
    {lbl len buf src : U64} {c nc : capability.Cap} {b : Bool}
    (h : cnode.copied_cap st s lbl len buf src c = ok (.Ok (nc, b))) : RootMvA nc c :=
  RootMvA.of_kindEq ⟨fun r hk => by
    have w := cnode.copied_cap.rt (st := st) s lbl len buf src c
    rw [h, WP.spec_ok] at w
    exact (w nc b rfl).1 hk.to_p1, fun r hk => by
    have w := cnode.copied_cap.rt (st := st) s lbl len buf src c
    rw [h, WP.spec_ok] at w
    exact (w nc b rfl).1 hk.to_p1⟩

/-! ## The caps a copy makes, spec side -/

/-- **What `cap_insert_dA` asks of a copied cap, on the spec caps** (module docstring): the source `a0` is no zombie,
a badged source's badge is kept, an untyped source is unchanged and childless at `sl`. -/
def CopyOkA (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.CslotPtr) (a0 an : Fl4SpecA64.Cap) : Prop :=
  (∀ p n z, a0 ≠ .zombie p n z) ∧
  (∀ r b rs, (a0 = .endpointCap r b rs ∨ a0 = .notificationCap r b rs) → b ≠ 0 → Fl4SpecA64.capEpBadge an = b) ∧
  (∀ dv p b i, a0 = .untypedCap dv p b i → an = a0 ∧ ¬ ∃ x, σ.cdt x = some sl)

theorem run_single_okA {σ : Fl4SpecA64.State Unit} {a b : Fl4SpecA64.Cap}
    (h : ({(.ok a, σ)}, False) = (({(.ok b, σ)}, False) : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Cap ×
      Fl4SpecA64.State Unit) × Prop)) : a = b := by
  have := congrArg Prod.fst h
  simpa using this

theorem run_single_errA {σ : Fl4SpecA64.State Unit} {e : Fl4SpecA64.SyscallError} {b : Fl4SpecA64.Cap}
    (h : ({(.error e, σ)}, False) = (({(.ok b, σ)}, False) : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Cap ×
      Fl4SpecA64.State Unit) × Prop)) : False := by
  have := congrArg Prod.fst h
  simp at this

/-- **`derive_cap` of the masked (Mint: and badged) source** (module docstring). -/
theorem copyOk_ofA (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.CslotPtr) (mint : Bool) (R : Fl4SpecA64.CapRights)
    (d : Fl4SpecA64.Data) (a0 an : Fl4SpecA64.Cap)
    (hd : (Fl4SpecA64.deriveCap (Z := Unit) sl (if mint then Fl4SpecA64.updateCapData false d
      (Fl4SpecA64.maskCap R a0) else Fl4SpecA64.maskCap R a0)).run σ = ({(.ok an, σ)}, False))
    (hn : an ≠ .nullCap) : CopyOkA σ sl a0 an := by
  refine ⟨fun p n z e => ?_, fun r b rs e hb => ?_, fun dv p b i e => ?_⟩
  · subst e
    cases mint <;>
      simp [Fl4SpecA64.maskCap, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap,
        Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap, Fl4SpecA64.isArchCap, Fl4SpecA64.deriveCap] at hd <;>
      first | exact hn hd.symm | exact hn (run_single_okA hd).symm
  · have hb' : b ≠ 0#64 := hb
    rcases e with rfl | rfl <;> cases mint <;>
      simp [Fl4SpecA64.maskCap, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap,
        Fl4SpecA64.isNtfnCap, Fl4SpecA64.capEpBadge, hb', Fl4SpecA64.deriveCap] at hd
    all_goals first
      | exact absurd hd.symm hn
      | (rw [← hd]; rfl)
      | exact absurd (run_single_okA hd).symm hn
  · subst e
    have hx : (if mint then Fl4SpecA64.updateCapData false d (Fl4SpecA64.maskCap R (.untypedCap dv p b i))
        else Fl4SpecA64.maskCap R (.untypedCap dv p b i)) = .untypedCap dv p b i := by
      cases mint <;> simp [Fl4SpecA64.maskCap, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.updateCapData,
        Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap, Fl4SpecA64.isArchCap]
    rw [hx] at hd
    unfold Fl4SpecA64.deriveCap at hd
    rw [ExceptT.run_bind, nd_bind_singleA (ensureNoChildren_runA σ sl)] at hd
    by_cases hc : ∃ x, σ.cdt x = some sl
    · simp only [hc, ↓reduceIte] at hd
      exact (run_single_errA hd).elim
    · simp only [hc, ↓reduceIte] at hd
      exact ⟨(run_single_okA hd).symm, hc⟩

/-! ## Caps of the source's shape -/

theorem physA_shapeA (c : capability.Cap) : physA (shapeA c) = physA c :=
  okinj ((physA_eq _).symm.trans ((show objects.cap_is_physical (shapeA c) = objects.cap_is_physical c by
    cases c <;> rfl).trans (physA_eq c)))

theorem ptrA_shapeA (c : capability.Cap) : ptrA (shapeA c) = ptrA c :=
  okinj ((ptrA_eq _).symm.trans ((show capability.Cap.ptr (shapeA c) = capability.Cap.ptr c by
    cases c <;> rfl).trans (ptrA_eq c)))

theorem sizeA_shapeA (c : capability.Cap) : sizeA (shapeA c) = sizeA c :=
  okinj ((sizeA_eq _).symm.trans ((show objects.cap_size_bits (shapeA c) = objects.cap_size_bits c by
    cases c <;> rfl).trans (sizeA_eq c)))

theorem isUtA_shapeA (c : capability.Cap) : isUtA (shapeA c) = isUtA c := by cases c <;> rfl

theorem isUtA_ut {c : capability.Cap} (h : isUtA c = true) : ∃ p b i e, c = .Untyped p b i e := by
  cases c <;> simp_all [isUtA]

/-- **A cap of the source's shape is alike to it** (module docstring), an untyped one being the source. -/
theorem UA.of_shapeA {d c : capability.Cap} (hsh : shapeA d = shapeA c) (hu : isUtA c = true → d = c) : UA d c :=
  ⟨by rw [← physA_shapeA d, hsh, physA_shapeA], by rw [← ptrA_shapeA d, hsh, ptrA_shapeA],
    by rw [← sizeA_shapeA d, hsh, sizeA_shapeA], by rw [← isUtA_shapeA d, hsh, isUtA_shapeA],
    fun p b i e h => by
      have hc : isUtA c = true := by rw [← isUtA_shapeA c, ← hsh, isUtA_shapeA, h]; rfl
      have e2 := hu hc
      exact ⟨i, e, e2 ▸ h, le_refl _, Or.inl rfl⟩⟩

/-- A cap of the source's shape has its badge kind. -/
theorem sbk_of_shapeA {d c : capability.Cap} (h : shapeA d = shapeA c) : SameBadgeKindA d c := by
  cases d
  case Endpoint => cases c <;> simp_all [shapeA, SameBadgeKindA]
  case Notification => cases c <;> simp_all [shapeA, SameBadgeKindA]
  all_goals trivial

theorem absA_null_iff {c : capability.Cap} (hc : CapWfA c) : absCapA c = .nullCap ↔ c = .Null := by
  constructor
  · intro h; cases c <;> simp_all [absCapA, CapWfA]
  · rintro rfl; rfl

/-- An untyped cap of an untyped source's shape with its abstract cap is the source. -/
theorem ut_of_absA {d c : capability.Cap} (hsh : shapeA d = shapeA c) (hc : isUtA c = true)
    (ha : absCapA d = absCapA c) : d = c := by
  obtain ⟨p, b, i, e, rfl⟩ := isUtA_ut hc
  have hd : isUtA d = true := by rw [← isUtA_shapeA d, hsh]; rfl
  obtain ⟨p', b', i', e', rfl⟩ := isUtA_ut hd
  simp only [absCapA, Fl4SpecA64.Cap.untypedCap.injEq] at ha
  obtain ⟨h1, h2, h3, h4⟩ := ha
  rw [specPtr_inj h2, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h4, h1]

/-! ## `copied_cap` -/

/-- FL4's `copied_cap` outcome against the spec's `copyRestA` (x86 `CopiedRel`; module docstring). -/
def CopiedRelA (σ : Fl4SpecA64.State Unit) (srcC : capability.Cap) (sl dsl : Fl4SpecA64.CslotPtr) :
    core.result.Result (capability.Cap × Bool) error.Exc →
      Except Fl4SpecA64.SyscallError Fl4SpecA64.CnodeInvocation → Prop
  | .Err e, .error e' => SysErrRelA e e'
  | .Ok (nc, mv), R => R = finishResA mv sl dsl (.ok (absCapA nc)) ∧ CapWfA nc ∧ CapRt.EncWf nc ∧
      (∀ th, CapValidA th srcC → CapValidA th nc) ∧ (nc ≠ .Null → shapeA nc = shapeA srcC) ∧
      (isUtA srcC = true → nc ≠ .Null → absCapA nc = absCapA srcC) ∧
      (mv = false → nc ≠ .Null → CopyOkA σ sl (absCapA srcC) (absCapA nc))
  | _, _ => False

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`copied_cap` refines the per-label part of `decode_cnode_invocation`** (`copyRestA`; x86 `copied_rel`). -/
theorem copied_relA (s : S) (σ : Fl4SpecA64.State Unit) (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl) (hl : 24 ≤ lbl.val ∧ lbl.val ≤ 27)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (rest : List U64)
    (hlen : length.val = rest.length + 4)
    (hargs : ∀ (i : U64) x, rest[i.val - 4]? = some x → 4 ≤ i.val → msg.syscall_arg st s ct buf i = ok x)
    (sl dsl : Fl4SpecA64.CslotPtr) (srcC : capability.Cap) (hw : CapWfA srcC) (he : CapRt.EncWf srcC)
    (hnc : isUtA srcC = true → NoChildrenRelA (st := st) s σ (cslotAddrA sl) sl) :
    ∃ r, cnode.copied_cap st s lbl length buf (cslotAddrA sl) srcC = ok r ∧ ∃ R,
      (copyRestA slbl (rest.map UScalar.bv) sl dsl (absCapA srcC)).run σ = ({(R, σ)}, False) ∧
      CopiedRelA σ srcC sl dsl r R := by
  have hcases : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
  -- the derive step shared by Copy and Mint
  have hder : ∀ c1, CapWfA c1 → CapRt.EncWf c1 → (∀ th, CapValidA th srcC → CapValidA th c1) →
      shapeA c1 = shapeA srcC →
      (∀ r', (Fl4SpecA64.deriveCap (Z := Unit) sl (absCapA c1)).run σ = ({(r', σ)}, False) →
        (copyRestA slbl (rest.map UScalar.bv) sl dsl (absCapA srcC)).run σ =
          ({(finishResA false sl dsl r', σ)}, False) ∧
        ∀ an, r' = .ok an → an ≠ .nullCap → CopyOkA σ sl (absCapA srcC) an) →
      ∃ r, (do
          let r1 ← objects.derive_cap st s (cslotAddrA sl) c1
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
            | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, false))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (capability.Cap × Bool)
                (core.convert.FromSame error.Exc) residual) = ok r ∧ ∃ R,
        (copyRestA slbl (rest.map UScalar.bv) sl dsl (absCapA srcC)).run σ = ({(R, σ)}, False) ∧
        CopiedRelA σ srcC sl dsl r R := by
    intro c1 hw1 he1 hv1 hs1 hrest
    obtain ⟨r, hr, r', hr', hd⟩ := derive_relA (st := st) s σ (cslotAddrA sl) sl c1 hw1 he1 (fun h => hnc (by
      have hu : isUtA c1 = true := by revert h; cases c1 <;> simp [isUtA]
      rw [← isUtA_shapeA, hs1, isUtA_shapeA] at hu
      exact hu))
    rw [hr]; simp only [bind_ok]
    obtain ⟨hR, hok⟩ := hrest r' hr'
    cases r with
    | Ok c' =>
      cases r' with
      | error _ => exact hd.elim
      | ok a' =>
        obtain ⟨hw', ha', he', hv', -, hs'⟩ := hd
        refine ⟨.Ok (c', false), by simp [core.result.Result.Insts.CoreOpsTry.branch], _, hR, by rw [ha'], hw', he',
          fun th h => hv' th (hv1 th h), fun h => (hs' h).trans hs1, fun hu hn' => ?_, fun _ hn' => ?_⟩
        · have hc := hok a' rfl (by rw [← ha']; exact fun e => hn' ((absA_null_iff hw').1 e))
          obtain ⟨p, b, i, e, hsr⟩ := isUtA_ut hu
          rw [ha']
          exact (hc.2.2 e (specPtr p) b.val i.val (by rw [hsr]; rfl)).1
        · rw [ha']; exact hok a' rfl (by rw [← ha']; exact fun e => hn' ((absA_null_iff hw').1 e))
    | Err e =>
      cases r' with
      | ok _ => exact hd.elim
      | error e' =>
        refine ⟨.Err e, ?_, _, hR, hd⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
          core.convert.FromSame.from]
  unfold cnode.copied_cap
  rw [hct]; simp only [bind_ok]
  rcases hcases with hv | hv | hv | hv
  · -- Copy
    have hg : Fl4SpecA64.genInvocationType slbl = .cnodeCopy := by rw [hlbl]; simp [cnodeLabelOfA, hv]
    have e : lbl = fl4_abi.label.CNodeCopy := by rw [u64_eq_iffA]; simp [hv]
    rw [if_pos e]
    cases rest with
    | nil =>
      have : length < 5#u64 := by scalar_tac
      rw [if_pos this]
      exact ⟨_, rfl, _, copyRest_truncA _ _ _ _ σ _ (Or.inl ⟨hg, rfl⟩), trivial⟩
    | cons w rest =>
      have : ¬ length < 5#u64 := by scalar_tac
      rw [if_neg this]
      rw [hargs 4#u64 w (by simp) (by simp)]; simp only [bind_ok]; rw [from_word_eqA]; simp only [bind_ok]
      obtain ⟨c1, hm, hw1, ha1, he1, hv1, -, hs1, -⟩ := mask_relA (rightsWA w) srcC hw
      rw [hm]; simp only [bind_ok]
      refine hder c1 hw1 (he1 he) hv1 hs1 (fun r' hr' => ?_)
      rw [ha1, rightsW_specA] at hr'
      refine ⟨copyRest_copyA _ _ _ _ σ hg w.bv _ hr', fun an e hn => ?_⟩
      subst e
      exact copyOk_ofA σ sl false _ 0 _ an hr' hn
  · -- Mint
    have hg : Fl4SpecA64.genInvocationType slbl = .cnodeMint := by rw [hlbl]; simp [cnodeLabelOfA, hv]
    have e : lbl = fl4_abi.label.CNodeMint := by rw [u64_eq_iffA]; simp [hv]
    have e' : ¬ lbl = fl4_abi.label.CNodeCopy := by rw [u64_eq_iffA]; simp [hv]
    rw [if_neg e', if_pos e]
    match rest, hlen, hargs with
    | [], hlen, _ =>
      have : length < 6#u64 := by scalar_tac
      rw [if_pos this]
      exact ⟨_, rfl, _, copyRest_truncA _ _ _ _ σ _ (Or.inr (Or.inl ⟨hg, by simp⟩)), trivial⟩
    | [_], hlen, _ =>
      have : length < 6#u64 := by simp at hlen; scalar_tac
      rw [if_pos this]
      exact ⟨_, rfl, _, copyRest_truncA _ _ _ _ σ _ (Or.inr (Or.inl ⟨hg, by simp⟩)), trivial⟩
    | w :: d :: rest, hlen, hargs =>
      have : ¬ length < 6#u64 := by simp at hlen; scalar_tac
      rw [if_neg this]
      rw [hargs 4#u64 w (by simp) (by simp)]; simp only [bind_ok]; rw [from_word_eqA]; simp only [bind_ok]
      rw [hargs 5#u64 d (by simp) (by simp)]; simp only [bind_ok]
      obtain ⟨c1, hm, hw1, ha1, he1, hv1, -, hs1, -⟩ := mask_relA (rightsWA w) srcC hw
      rw [hm]; simp only [bind_ok]
      obtain ⟨c2, hu, hw2, ha2, he2, hv2, -, hs2⟩ := update_relA false d c1 hw1 (he1 he)
      rw [hu]; simp only [bind_ok]
      by_cases hc2 : c2 = .Null
      · -- a null update: `derive_cap` of `Null` is `Null`
        subst hc2
        have hR : (copyRestA slbl ((w :: d :: rest).map UScalar.bv) sl dsl (absCapA srcC)).run σ =
            ({(finishResA false sl dsl (.ok .nullCap), σ)}, False) := by
          refine copyRest_mintA _ _ _ _ σ hg w.bv d.bv _ ?_
          rw [← rightsW_specA, ← ha1, ← ha2]; rfl
        refine ⟨.Ok (.Null, false), by simp [objects.derive_cap, core.result.Result.Insts.CoreOpsTry.branch], _, hR, rfl, trivial, by simp [CapRt.EncWf], fun _ _ => trivial,
          fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
      have hs12 : shapeA c2 = shapeA srcC := (hs2 hc2).trans hs1
      refine hder c2 hw2 he2 (fun th h => hv2 th (hv1 th h)) hs12 (fun r' hr' => ?_)
      rw [ha2, ha1, rightsW_specA] at hr'
      refine ⟨copyRest_mintA _ _ _ _ σ hg w.bv d.bv _ hr', fun an e hn => ?_⟩
      subst e
      exact copyOk_ofA σ sl true _ d.bv _ an hr' hn
  · -- Move
    have hg : Fl4SpecA64.genInvocationType slbl = .cnodeMove := by rw [hlbl]; simp [cnodeLabelOfA, hv]
    have e : lbl = fl4_abi.label.CNodeMove := by rw [u64_eq_iffA]; simp [hv]
    have e1 : ¬ lbl = fl4_abi.label.CNodeCopy := by rw [u64_eq_iffA]; simp [hv]
    have e2 : ¬ lbl = fl4_abi.label.CNodeMint := by rw [u64_eq_iffA]; simp [hv]
    rw [if_neg e1, if_neg e2, if_pos e]
    refine ⟨.Ok (srcC, true), rfl, _, copyRest_moveA _ _ _ _ σ hg _, ?_, hw, he, fun _ h => h, fun _ => rfl,
      fun _ _ => rfl, fun h => absurd h (by simp)⟩
    rw [maskCap_allA _ hw]
  · -- Mutate
    have hg : Fl4SpecA64.genInvocationType slbl = .cnodeMutate := by rw [hlbl]; simp [cnodeLabelOfA, hv]
    have e1 : ¬ lbl = fl4_abi.label.CNodeCopy := by rw [u64_eq_iffA]; simp [hv]
    have e2 : ¬ lbl = fl4_abi.label.CNodeMint := by rw [u64_eq_iffA]; simp [hv]
    have e3 : ¬ lbl = fl4_abi.label.CNodeMove := by rw [u64_eq_iffA]; simp [hv]
    rw [if_neg e1, if_neg e2, if_neg e3]
    cases rest with
    | nil =>
      have : length < 5#u64 := by scalar_tac
      rw [if_pos this]
      exact ⟨_, rfl, _, copyRest_truncA _ _ _ _ σ _ (Or.inr (Or.inr ⟨hg, rfl⟩)), trivial⟩
    | cons d rest =>
      have : ¬ length < 5#u64 := by scalar_tac
      rw [if_neg this]
      rw [hargs 4#u64 d (by simp) (by simp)]; simp only [bind_ok]
      obtain ⟨c', hu, hw', ha', he', hv', -, hs'⟩ := update_relA true d srcC hw he
      rw [hu]; simp only [bind_ok]
      refine ⟨.Ok (c', true), rfl, _, copyRest_mutateA _ _ _ _ σ hg d.bv _, ?_, hw', he', hv', hs',
        fun hu' _ => ?_, fun h => absurd h (by simp)⟩
      · rw [maskCap_allA _ hw, ha']
      · obtain ⟨p, b, i, e, rfl⟩ := isUtA_ut hu'
        rw [ha']
        simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap,
          Fl4SpecA64.isCnodeCap, Fl4SpecA64.isArchCap]

end


/-! ## `decode_copy` -/

/-- Extra caps (x86 `ExtraRel`): `extra[0]` (`x0`) is null and there are none, or it is a slot of `th` whose cap is
related to the spec's first extra cap. -/
def ExtraRelA (th : TypedHeapA) (mem : U64 → U64) (x0 : U64) (excaps : List Fl4SpecA64.Cap) : Prop :=
  (x0 = 0#u64 ∧ excaps = []) ∨
  (x0 ≠ 0#u64 ∧ IsSlotA th x0 ∧ ∃ a rest, CapRelA (capAtA mem x0) a ∧ excaps = a :: rest)

/-- A spec computation with the single, state-preserving outcome `R` (x86 `ofExcept`). -/
def ofExceptA {α : Type} (R : Except Fl4SpecA64.SyscallError α) : Fl4SpecA64.SEMonad Unit α :=
  match R with
  | .ok a => Fl4Spec.NonDetE.returnOk a
  | .error e => Fl4Spec.NonDetE.throwError e

theorem run_ofExceptA {α : Type} (R : Except Fl4SpecA64.SyscallError α) (σ : Fl4SpecA64.State Unit) :
    (ofExceptA R).run σ = ({(R, σ)}, False) := by
  cases R <;> rfl

/-- An outcome of `m` is one of `liftE m`. -/
theorem liftE_memA {α : Type} {m : Fl4Spec.NonDet (Fl4SpecA64.State Unit) α} {σ σ' : Fl4SpecA64.State Unit} {a : α}
    (h : (a, σ') ∈ (m σ).1) : (.ok a, σ') ∈ ((Fl4Spec.NonDetE.liftE (ε := Unit) m).run σ).1 := by
  unfold Fl4Spec.NonDetE.liftE
  rw [ExceptT.run_lift]
  show (Except.ok a, σ') ∈ ((m >>= _) σ).1
  simp only [nd_bind_applyA]
  exact ⟨(a, σ'), h, rfl⟩

/-- A CNode slot's cap and its single `get_cap` outcome (x86 `StateRel.slot_cap`). -/
theorem StateRelA.slot_capA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th mem σ) {sl : Fl4SpecA64.CslotPtr} {p : U64} (h1 : sl.1 = (specPtr p))
    (hp : th p = some (.cnode sl.2.length)) :
    ∃ a, CapRelA (capAtA mem (cslotAddrA sl)) a ∧ Fl4SpecA64.getCap (Z := Unit) sl σ = ({(a, σ)}, False) := by
  obtain ⟨cs, hk, hwf, hs⟩ := hR.cnode p _ hp
  obtain ⟨a, ha, hca⟩ := hs sl.2 rfl
  obtain ⟨o, idx⟩ := sl
  simp only at h1; subst h1
  exact ⟨a, hca, getCap_cnodeA hk hwf ha⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The outcome of a Copy / Mint / Move / Mutate against a spec decode `msp` (x86 `InvPost`; module docstring). -/
def InvPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) (s : S) (a : A) :
    core.result.Result Unit error.Exc × S → Prop
  | (.Err e, s') => s' = s ∧ ∃ e', msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e'
  | (.Ok (), s') => ∃ inv, msp.run σ = ({(.ok inv, σ)}, False) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ σ' G', (.ok (), σ') ∈ ((Fl4SpecA64.invokeCnode (Z := Unit) inv).run σ1).1 ∧
        JAtZAX (L := L) AR { Z with G := G' } s' a σ' m ∧ TreeA st OS G'.chains G'.par s' ∧
        ∀ n, SInvXA σ m n → SInvXA σ' m n

theorem InvPostA.congr {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {msp msp' : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation}
    (h : msp.run σ = msp'.run σ) {s : S} {a : A} {prog : Result (core.result.Result Unit error.Exc × S)}
    (hp : prog ⦃ res => InvPostA (L := L) AR Z OS σ m msp' s a res ⦄) :
    prog ⦃ res => InvPostA (L := L) AR Z OS σ m msp s a res ⦄ := by
  refine WP.spec_mono hp ?_
  rintro ⟨r, s'⟩ hq
  cases r with
  | Err e => obtain ⟨h1, e', h2, h3⟩ := hq; exact ⟨h1, e', h.trans h2, h3⟩
  | Ok u => obtain ⟨inv, h2, h3⟩ := hq; exact ⟨inv, h.trans h2, h3⟩

theorem InvPostA.of_run {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {msp msp' : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation}
    (h : msp.run σ = msp'.run σ) {s : S} {a : A} {res : core.result.Result Unit error.Exc × S}
    (hq : InvPostA (L := L) AR Z OS σ m msp' s a res) : InvPostA (L := L) AR Z OS σ m msp s a res := by
  obtain ⟨r, s'⟩ := res
  cases r with
  | Err e => obtain ⟨h1, e', h2, h3⟩ := hq; exact ⟨h1, e', h.trans h2, h3⟩
  | Ok u => obtain ⟨inv, h2, h3⟩ := hq; exact ⟨inv, h.trans h2, h3⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem copyRestA_pt_run (slbl : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (sl dsl : Fl4SpecA64.CslotPtr) (σ : Fl4SpecA64.State Unit)
    (p : Fl4SpecA64.ObjRef) (asid : Fl4SpecA64.Asid) (vx : Fl4SpecA64.VSpaceRef)
    (hgt4 : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl)) :
    let cx := Fl4SpecA64.Cap.archObjectCap (.pageTableCap p .normalPtT (some (asid, vx)))
    (copyRestA slbl args sl dsl cx).run σ =
      match Fl4SpecA64.genInvocationType slbl, args with
      | .cnodeCopy, _ :: _ => ({(finishResA false sl dsl (.ok cx), σ)}, False)
      | .cnodeMint, _ :: _ :: _ => ({(finishResA false sl dsl (.ok cx), σ)}, False)
      | .cnodeMove, _ => ({(finishResA true sl dsl (.ok cx), σ)}, False)
      | .cnodeMutate, _ :: _ => ({(finishResA true sl dsl (.ok cx), σ)}, False)
      | _, _ => ({(.error .truncatedMessage, σ)}, False) := by
  intro cx
  have hm : ∀ r, Fl4SpecA64.maskCap r cx = cx := fun _ => rfl
  have hu : ∀ b d, Fl4SpecA64.updateCapData b d cx = cx := fun _ _ => rfl
  have hd : (Fl4SpecA64.deriveCap (Z := Unit) sl cx).run σ = ({(.ok cx, σ)}, False) := rfl
  rcases hgt4 with hgt | hgt | hgt | hgt
  · cases args with
    | nil => rw [hgt]; exact copyRest_truncA _ _ _ _ σ [] (Or.inl ⟨hgt, rfl⟩)
    | cons w rs => rw [copyRest_copyA _ _ _ _ σ hgt w rs (by rw [hm]; exact hd), hgt]
  · cases args with
    | nil => rw [hgt]; exact copyRest_truncA _ _ _ _ σ [] (Or.inr (Or.inl ⟨hgt, by simp⟩))
    | cons w rs =>
      cases rs with
      | nil => rw [hgt]; exact copyRest_truncA _ _ _ _ σ [w] (Or.inr (Or.inl ⟨hgt, by simp⟩))
      | cons d rs' => rw [copyRest_mintA _ _ _ _ σ hgt w d rs' (by rw [hm, hu]; exact hd), hgt]
  · rw [copyRest_moveA _ _ _ _ σ hgt args, hm, hgt]
  · cases args with
    | nil => rw [hgt]; exact copyRest_truncA _ _ _ _ σ [] (Or.inr (Or.inr ⟨hgt, rfl⟩))
    | cons d rs => rw [copyRest_mutateA _ _ _ _ σ hgt d rs, hm, hu, hgt]

private theorem pair_singleton_eqA {α β : Type} {x y : α} {b : β}
    (h : ({(x, b)}, False) = (({(y, b)}, False) : Set (α × β) × Prop)) : x = y := by
  have := congrArg Prod.fst h
  simpa using this

private theorem copyRestA_pt_err (slbl : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (sl dsl : Fl4SpecA64.CslotPtr) (σ : Fl4SpecA64.State Unit)
    (p : Fl4SpecA64.ObjRef) (asid : Fl4SpecA64.Asid) (v1 v2 : Fl4SpecA64.VSpaceRef)
    (hgt4 : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl)) (e : Fl4SpecA64.SyscallError)
    (h : (copyRestA slbl args sl dsl (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v1))))).run σ =
      ({(.error e, σ)}, False)) :
    (copyRestA slbl args sl dsl (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v2))))).run σ =
      ({(.error e, σ)}, False) := by
  rw [copyRestA_pt_run _ _ _ _ _ _ _ _ hgt4] at h ⊢
  rcases hgt4 with hgt | hgt | hgt | hgt <;> rw [hgt] at h ⊢ <;>
    cases args with
    | nil =>
      first | exact h | (have h0 := pair_singleton_eqA h; simp [finishResA] at h0)
    | cons w1 rs1 =>
      cases rs1 with
      | nil => first | exact h | (have h0 := pair_singleton_eqA h; simp [finishResA] at h0)
      | cons w2 rs2 => have h0 := pair_singleton_eqA h; simp [finishResA] at h0

private theorem copyRestA_pt_ok (slbl : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (sl dsl : Fl4SpecA64.CslotPtr) (σ : Fl4SpecA64.State Unit)
    (p : Fl4SpecA64.ObjRef) (asid : Fl4SpecA64.Asid) (v1 v2 : Fl4SpecA64.VSpaceRef)
    (hgt4 : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl)) (mv : Bool) (c : Fl4SpecA64.Cap)
    (h : (copyRestA slbl args sl dsl (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v1))))).run σ =
      ({(finishResA mv sl dsl (.ok c), σ)}, False)) :
    c = .archObjectCap (.pageTableCap p .normalPtT (some (asid, v1))) ∧
    (copyRestA slbl args sl dsl (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v2))))).run σ =
      ({(finishResA mv sl dsl (.ok (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v2))))), σ)}, False) := by
  have hne1 : Fl4SpecA64.Cap.archObjectCap (.pageTableCap p .normalPtT (some (asid, v1))) ≠ .nullCap := by simp
  rw [copyRestA_pt_run _ _ _ _ _ _ _ _ hgt4] at h ⊢
  rcases hgt4 with hgt | hgt | hgt | hgt <;> rw [hgt] at h ⊢ <;>
    cases args with
    | nil =>
      have h0 := pair_singleton_eqA h
      by_cases hc : c = .nullCap <;>
        cases mv <;> simp only [finishResA, Bool.false_eq_true, ↓reduceIte, hne1, hc] at h0 <;>
        first | (injection h0 with h1; injection h1 with h2; exact ⟨h2.symm, rfl⟩) | cases h0
    | cons w1 rs1 =>
      cases rs1 with
      | nil =>
        have h0 := pair_singleton_eqA h
        by_cases hc : c = .nullCap <;>
          cases mv <;> simp only [finishResA, Bool.false_eq_true, ↓reduceIte, hne1, hc] at h0 <;>
          first | (injection h0 with h1; injection h1 with h2; exact ⟨h2.symm, rfl⟩) | cases h0
      | cons w2 rs2 =>
        have h0 := pair_singleton_eqA h
        by_cases hc : c = .nullCap <;>
          cases mv <;> simp only [finishResA, Bool.false_eq_true, ↓reduceIte, hne1, hc] at h0 <;>
          first | (injection h0 with h1; injection h1 with h2; exact ⟨h2.symm, rfl⟩) | cases h0

/-- **`decode_copy` refines the spec's Copy / Mint / Move / Mutate branch** (`copyTailA`, after the target slot
lookup), then `set_thread_state Restart` and `invoke_cnode` (x86 `decode_copy_rel`; module docstring). -/
theorem decode_copy_relA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : 24 ≤ lbl.val ∧ lbl.val ≤ 27) (length buf : U64) (args : List U64)
    (hlen : length.val = args.length) (h2 : 2 ≤ args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRelA Z.th (L.mem s) x0 excaps)
    (dsl : Fl4SpecA64.CslotPtr) (pd : U64) (hpd1 : dsl.1 = (specPtr pd)) (hpd : Z.th pd = some (.cnode dsl.2.length))
    (hpdn : ¬ IrqNodeA (L.ksb s) pd) :
    cnode.decode_copy st s lbl length buf extra (cslotAddrA dsl) ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (copyTailA slbl ((args.map UScalar.bv).drop 2) excaps dsl) s a res ⦄ := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hR := E.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := E.j.1.cv
  have hP := E.j.1.place
  have hgl : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl) := by
    rw [hlbl]; unfold cnodeLabelOfA IsCopyLabelA
    have : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
    rcases this with h | h | h | h <;> simp [h]
  unfold cnode.decode_copy
  by_cases h4 : length < 4#u64
  · rw [if_pos h4]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, .truncatedMessage, ?_, trivial⟩
    rw [copyTail_shortA _ _ hgl _ _ (fun ⟨h, _⟩ => by simp at h; scalar_tac)]; rfl
  rw [if_neg h4]
  obtain ⟨y0, y1, i1, d1, rest, rfl⟩ : ∃ y0 y1 i1 d1 rest, args = y0 :: y1 :: i1 :: d1 :: rest := by
    match args, h2 with
    | [_, _], _ => exfalso; simp at hlen; scalar_tac
    | [_, _, _], _ => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: i1 :: d1 :: rest, _ => exact ⟨y0, y1, i1, d1, rest, rfl⟩
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero]
  rw [hx0]; simp only [bind_ok, obj.Slot.is_null]
  rcases hex with ⟨rfl, rfl⟩ | ⟨hx0n, hx0s, ac0, erest, hca0, rfl⟩
  · simp only [decide_true, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, .truncatedMessage, ?_, trivial⟩
    rw [copyTail_shortA _ _ hgl _ _ (fun ⟨_, h⟩ => by simp at h)]; rfl
  simp only [hx0n, decide_false, Bool.false_eq_true, ↓reduceIte]
  simp only [hct, hargs 2#u64 i1 (by simp), hargs 3#u64 d1 (by simp), capA_eq, bind_ok]
  rw [copyTail_bodyA _ hgl]
  -- the destination must be empty
  obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
  replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
  unfold cdt.ensure_empty_slot
  simp only [capA_eq, bind_ok]
  have hee := ensureEmpty_runA dsl σ hgd
  by_cases hdn : capA st s (cslotAddrA dsl) = .Null
  swap
  · rw [cap_is_null_neA hdn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
      core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok]
    have : ad ≠ .nullCap := hcad.ne_null hdn
    simp only [this, ↓reduceIte] at hee
    exact ⟨rfl, .deleteFirst, run_bind_errorA hee _, trivial⟩
  have hadn : ad = .nullCap := by
    have h := hcad.2; rw [hdn] at h; exact h.symm
  simp only [hadn, ↓reduceIte] at hee
  rw [hdn, cap_is_null_nullA]
  simp only [bind_ok, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch]
  refine InvPostA.congr (run_bind_okA hee _) ?_
  -- the source slot
  rw [show cspace.lookup_source_slot st s (capA st s x0) i1 d1 =
    cspace.lookup_slot_for_cnode_op st s true (capA st s x0) i1 d1 from rfl]
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV true (capA st s x0) ac0 hca0 (hV x0 hx0s) i1 d1)
  rw [hr1]; simp only [bind_ok]
  have hls : (Fl4SpecA64.lookupSourceSlot (Z := Unit) ac0 (Fl4SpecA64.dataToCptr i1.bv)
      (Fl4SpecA64.dataToNat d1.bv)).run σ = ({(e1, σ)}, False) := he1
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact ⟨rfl, e', run_bind_errorA hls _, hrel1⟩
  | Ok src =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok sl =>
      obtain ⟨rfl, ps, hps1, hps, -⟩ := hrel1
      refine InvPostA.congr (run_bind_okA hls _) ?_
      have hAs : AbsSlotA Z.th sl := ⟨ps, hps1, Or.inl hps⟩
      have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot hP)
      obtain ⟨srcA, hsca, hgs⟩ := hR.slot_capA hps1 hps
      replace hsca : CapRelA (capA st s (cslotAddrA sl)) srcA := hsca
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, capA_eq]
      refine InvPostA.congr (run_bind_okA (run_liftEA hgs) _) ?_
      by_cases hsn : capA st s (cslotAddrA sl) = .Null
      · rw [hsn, cap_is_null_nullA]
        have : srcA = .nullCap := by
          have h := hsca.2; rw [hsn] at h; exact h.symm
        simp only [bind_ok, ↓reduceIte, cnode.missing_source]
        rw [WP.spec_ok]
        refine ⟨rfl, .failedLookup true (.missingCapability d1.val), ?_, ⟨rfl, rfl⟩⟩
        simp only [this, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
      have hsan : srcA ≠ .nullCap := hsca.ne_null hsn
      rw [cap_is_null_neA hsn]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine InvPostA.congr (show _ = (copyRestA slbl (rest.map UScalar.bv) sl dsl srcA).run σ by
        simp only [hsan, Fl4Spec.NonDetE.whenE, ↓reduceIte, ndE_pure_bindA]) ?_
      -- the new cap
      have hlen' : length.val = rest.length + 4 := by simp at hlen; omega
      have hargs' : ∀ (i : U64) x, rest[i.val - 4]? = some x → 4 ≤ i.val →
          msg.syscall_arg st s (L.curW s) buf i = ok x := by
        intro i x hx hi
        apply hargs i x
        have : i.val = (i.val - 4) + 4 := by omega
        rw [this]; simpa using hx
      have hnc0 : isUtA (capA st s (cslotAddrA sl)) = true →
          NoChildrenRelA (st := st) s σ (cslotAddrA sl) sl := by
        intro hu
        obtain ⟨p, b, i, e, hcu⟩ := isUtA_ut hu
        exact noChildren_of_adjA hP E.sys.ent.os hT E.j.1.cdt hAs hsO hcu (E.sys.sysl.sys.stz.1.2.1 _ hsO hu)
      obtain ⟨r2, hr2, R, hR2, hrel2⟩ := copied_relA s σ lbl slbl hlbl hl length buf (L.curW s) hct rest hlen'
        hargs' sl dsl _ hsca.1 (CapRt.decodeF_encWf _ _) hnc0
      have hR2' : ∃ R', (copyRestA slbl (rest.map UScalar.bv) sl dsl srcA).run σ = ({(R', σ)}, False) ∧
          (∀ e, R = .error e → R' = .error e) ∧
          (∀ nc mv, r2 = .Ok (nc, mv) → R = finishResA mv sl dsl (.ok (absCapA nc)) →
            ∃ anc, CapEqA nc anc ∧ R' = finishResA mv sl dsl (.ok anc) ∧
              (nc ≠ .Null → anc ≠ .nullCap) ∧ (nc = .Null → anc = .nullCap)) := by
        have h := hsca.2
        cases hc' : capA st s (cslotAddrA sl) with
        | PageTable p m asid va =>
          rw [hc'] at h
          cases m
          · rw [hc', h] at hR2
            refine ⟨R, hR2, fun _ he => he, fun nc mv hr2eq hR => ⟨absCapA nc, CapEqA.of_abs rfl, hR,
              fun hnn => by
                rw [hr2eq] at hrel2
                exact fun e => hnn ((absA_null_iff hrel2.2.1).1 e),
              fun hnn => by subst hnn; rfl⟩⟩
          · obtain ⟨asid', va', rfl, has, hva⟩ := CapEqA.pt_mapped_iff.mp h
            have hgt4 : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl) := by
              have h4 : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
              rcases h4 with hv | hv | hv | hv
              · exact Or.inl (by simp [hlbl, cnodeLabelOfA, hv])
              · exact Or.inr (Or.inl (by simp [hlbl, cnodeLabelOfA, hv]))
              · exact Or.inr (Or.inr (Or.inl (by simp [hlbl, cnodeLabelOfA, hv])))
              · exact Or.inr (Or.inr (Or.inr (by simp [hlbl, cnodeLabelOfA, hv])))
            rw [hc', show absCapA (.PageTable p true asid va) =
              Fl4SpecA64.Cap.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va.bv))) from by
                simp [absCapA, mapDataA, has]] at hR2
            cases r2 with
            | Err e =>
              cases R with
              | ok _ => exact hrel2.elim
              | error e' =>
                exact ⟨.error e', copyRestA_pt_err slbl (rest.map UScalar.bv) sl dsl σ (specPtr p) asid' va.bv va' hgt4 e' hR2,
                  fun _ he => by cases he; rfl, fun _ _ h0 => by cases h0⟩
            | Ok v =>
              obtain ⟨nc, mv⟩ := v
              obtain ⟨hReq, hw', _, _, hsh', _, _⟩ := hrel2
              rw [hReq] at hR2
              obtain ⟨habsNc, hok'⟩ := copyRestA_pt_ok slbl (rest.map UScalar.bv) sl dsl σ (specPtr p) asid' va.bv va' hgt4 mv (absCapA nc) hR2
              have hncEq : CapEqA nc (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va')))) := by
                cases nc with
                | PageTable p' m' asid'' va'' =>
                  cases m'
                  · simp [absCapA, mapDataA] at habsNc
                  · simp only [absCapA, mapDataA, ↓reduceIte, Fl4SpecA64.Cap.archObjectCap.injEq,
                      Fl4SpecA64.ArchCap.pageTableCap.injEq, Option.some.injEq, Prod.mk.injEq, true_and] at habsNc
                    exact ⟨habsNc.1, habsNc.2.1, by rw [habsNc.2.2]; exact hva⟩
                | Frame _ _ _ _ _ ept _ _ => cases ept <;> simp [absCapA, absFrameE] at habsNc
                | _ => simp [absCapA] at habsNc
              refine ⟨finishResA mv sl dsl (.ok (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va'))))),
                hok', fun _ he => by rw [hReq, habsNc] at he; cases mv <;> simp [finishResA] at he,
                fun nc' mv' hv _ => ?_⟩
              cases hv
              exact ⟨.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va'))),
                hncEq, rfl, fun _ => by simp, fun h0 => by subst h0; simp [absCapA] at habsNc⟩
        | _ =>
          rw [hc'] at h; rw [hc', h] at hR2
          refine ⟨R, hR2, fun _ he => he, fun nc mv hr2eq hR => ⟨absCapA nc, CapEqA.of_abs rfl, hR,
            fun hnn => by
              rw [hr2eq] at hrel2
              exact fun e => hnn ((absA_null_iff hrel2.2.1).1 e),
            fun hnn => by subst hnn; rfl⟩⟩
      obtain ⟨R', hR2', hRerr, hRok⟩ := hR2'
      refine InvPostA.congr (hR2'.trans (run_ofExceptA R' σ).symm) ?_
      rw [hr2]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases r2 with
      | Err e =>
        cases R with
        | ok _ => exact hrel2.elim
        | error e' =>
          have hRe' := hRerr e' rfl
          subst hRe'
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, bind_ok, bind_tc_ok]
          rw [WP.spec_ok]
          exact ⟨rfl, e', run_ofExceptA _ σ, hrel2⟩
      | Ok v =>
        obtain ⟨nc, mv⟩ := v
        obtain ⟨hReq, hw', he', hcv', hsh', hut', hok'⟩ := hrel2
        obtain ⟨anc, hanc, hR'eq, hannOf, hnullOf⟩ := hRok nc mv rfl hReq
        subst hR'eq
        simp only [bind_ok, uncurry_apply_pair]
        by_cases hnn : nc = .Null
        · subst hnn
          rw [cap_is_null_nullA]
          simp only [bind_ok, ↓reduceIte, error.illegal]
          rw [WP.spec_ok]
          exact ⟨rfl, .illegalOperation, by rw [run_ofExceptA, hnullOf rfl]; simp [finishResA], trivial⟩
        have hann : anc ≠ .nullCap := hannOf hnn
        rw [cap_is_null_neA hnn]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        -- the caller's restart
        obtain ⟨x, -, heq, hset, E2, -, hOK, -, hSI⟩ := E.restartA P Y hrun hcur hvs hvc
        rw [heq]; simp only [bind_ok]
        have hAd : AbsSlotA Z.th dsl := ⟨pd, hpd1, Or.inl hpd⟩
        have hdO : cslotAddrA dsl ∈ OS := hsub _ (hAd.isSlot hP)
        have hsS : IsSlotA Z.th (cslotAddrA sl) := hAs.isSlot hP
        have hT2 := hT.keepO hOK
        have hnul2 : ∀ y ∈ OS, ¬ IsSlotA Z.th y →
            capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
          fun y hy hn => by rw [hOK.capA hy]; exact hnul y hy hn
        have hsc2 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl) =
            capA st s (cslotAddrA sl) := hOK.capA hsO
        have hdc2 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA dsl) =
            capA st s (cslotAddrA dsl) := hOK.capA hdO
        have hsn2 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA sl) ≠ .Null := by
          rw [capAtA_eq, hsc2]; exact hsn
        have hdn2 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA dsl) = .Null := by
          rw [capAtA_eq, hdc2]; exact hdn
        have hcan : obj.sext48 (cslotAddrA dsl) = ok (cslotAddrA dsl) := OSOK.canon E.sys.ent.os P.win hdO
        have hsh2 : shapeA nc = shapeA (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl)) := by
          rw [hsc2]; exact hsh' hnn
        have hal : UA nc (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl)) := by
          rw [hsc2]; exact UA.of_shapeA (hsh' hnn) (fun hu => ut_of_absA (hsh' hnn) hu (hut' hu hnn))
        have hdo : ¬ IrqNodeA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (fl4Ptr dsl.1) ∨
            IrqCapA (absCapA nc) := by
          left; rw [L.ksb_wr, hpd1, fl4Ptr_specPtr]; exact hpdn
        cases mv
        · -- insert
          have hok := hok' rfl hnn
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hins : cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA sl) (cslotAddrA dsl) =
              cdt.insert_with_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (capA st s (cslotAddrA sl))
                (cslotAddrA sl) (cslotAddrA dsl) := by
            unfold cdt.insert; rw [capA_eq, hsc2]; simp only [bind_ok]
          rw [← hins]
          obtain ⟨s3, hs3, σ', hm, hJ, hT', hI⟩ := spec_existsA (cap_insert_dA E2 hT2 hsub hnul2 hAs hAd hsn2 hdn2
            hcan hw' hanc he' hnn hal (by rw [hsc2]; exact sbk_of_shapeA (hsh' hnn))
            (fun hu y hy => by
              rw [hsc2] at hu
              obtain ⟨p, b, i, e, hcu⟩ := isUtA_ut hu
              exact (hok.2.2 e (specPtr p) b.val i.val (by rw [hcu]; rfl)).2
                ((E.j.1.cdt.hasChildA hP hAs).2 (has_child_desc.2 ⟨y, hy⟩)))
            hsh2 (by rw [hsc2]; intro p t n e; exact hok.1 (specPtr p) (zombieBitsA t) n.val (by rw [e]; rfl))
            (by rw [hsc2]; exact hok.2.1) hdo (fun h => hcv' Z.th (by rw [← hsc2]; exact h))
            (by rw [hsc2]; exact cnode.copied_cap.rootDerivA3 hr2))
          rw [hs3]; simp only [bind_ok]
          rw [WP.spec_ok]
          refine ⟨.insertCall anc sl dsl, ?_, _, hset, σ', _, liftE_memA hm, hJ, hT',
            fun n h => hI n (hSI n h)⟩
          rw [run_ofExceptA]; simp [finishResA, hann]
        · -- move
          simp only [↓reduceIte]
          have hoff : NodeOffA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) nc :=
            (NodeOffA.of_ctOff (E2.sys.sysl.ct _ (hsub _ hsS))).of_shapeA hsh2
          obtain ⟨s3, hs3, σ', hm, hJ, hT'⟩ := spec_existsA (cap_move_jA E2 hT2 hsub hnul2 hAs hAd hsn2 hdn2
            hcan ⟨hw', hanc⟩ he' hnn hal ((E2.j.capObj hsS).of_shapeA hsh2
              fun h => hcv' Z.th (by rw [← hsc2]; exact h)) (PtSrcA.of_shape hsS hsh2)
            (by rw [hsc2]; exact cnode.copied_cap.rootMvA3 hr2))
          rw [hs3]; simp only [bind_ok]
          rw [WP.spec_ok]
          have hokAnc : CapOkA σ.interruptIrqNode dsl anc := by
            have h0 := capOk_insA E2.j.1.irq hdo hoff
            cases nc with
            | PageTable p m asid va =>
              cases m
              · rw [← hanc]; exact h0
              · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hanc
                refine ⟨fun irq hirq hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
                have hi := h0.1 irq hirq hsl
                simp [IrqCapA, absCapA] at hi
            | _ => rw [← hanc]; exact h0
          refine ⟨.moveCall anc sl dsl, ?_, _, hset, σ', _, liftE_memA hm, hJ, hT',
            fun n h => (hSI n h).capMove hokAnc hm⟩
          rw [run_ofExceptA]; simp [finishResA, hann]


/-- **A CNode reached from a valid root is off FL4's IRQ-node slots** (gen 11, `CnodeRotA`; gen 12: here, also for `cnode_copy_refinesA`'s destination). -/
theorem noIrq_of_cnRefA {th : TypedHeapA} {kb : U64} {mem : U64 → U64} (hP : PlaceA th kb)
    (hV : SlotsValidA th mem) {c0 : capability.Cap} (hcv : CapValidA th c0) {p : U64} (h : CnRefA th mem c0 p) :
    ¬ IrqNodeA kb p := by
  intro hn
  obtain ⟨r, gs, g, hrc⟩ := h
  have hv : CapValidA th (.CNode p r gs g) := by
    rcases hrc with ⟨q, r', idx, hq, hl', he⟩ | he
    · rw [← he]
      exact hV _ (AbsSlotA.isSlot hP ⟨q, rfl, Or.inl (by rw [hl']; exact hq)⟩)
    · rw [he]; exact hcv
  obtain ⟨h1, h2⟩ := hv
  have := hP.irqK h1 hn
  injection this with e
  exact h2 e

/-- **FL4's CNode Copy, Mint, Move and Mutate refine l4v's** (x86 `cnode_copy_refines`): for labels 24..27,
`cnode::decode` ends with the error `decode_cnode_invocation` throws (state unchanged), or, when the spec decodes an
invocation, in a state related to the spec's after `set_thread_state Restart` and `invoke_cnode`. -/
theorem cnode_copy_refinesA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : 24 ≤ lbl.val ∧ lbl.val ≤ 27) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRelA Z.th (L.mem s) x0 excaps) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  have hgl : IsCopyLabelA (Fl4SpecA64.genInvocationType slbl) := by
    rw [hlbl]; unfold cnodeLabelOfA IsCopyLabelA
    have : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
    rcases this with h | h | h | h <;> simp [h]
  unfold cnode.decode
  have n1 : ¬ lbl < fl4_abi.label.CNodeRevoke := by have := lblA_revoke; scalar_tac
  have n2 : ¬ lbl > fl4_abi.label.CNodeRotate := by have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    exact ⟨⟨rfl, .truncatedMessage, decode_shortA _ _ _ σ hgl.facts.1 _ (by simp; scalar_tac), trivial⟩, rfl⟩
  rw [if_neg h2]
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
    match args with
    | [] => exfalso; simp at hlen; scalar_tac
    | [_] => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: rest => exact ⟨y0, y1, rest, rfl⟩
  simp only [cur_thread_ok, hargs 0#u64 y0 (by simp), hargs 1#u64 y1 (by simp), bind_ok]
  unfold cspace.lookup_target_slot
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ E.j.1.st E.j.1.cv false cap ac hca hcv y0 y1)
  rw [hr1]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0.bv)
      (Fl4SpecA64.dataToNat y1.bv)).run σ = ({(e1, σ)}, False) := he1
  have hdec := decode_lookupA slbl ac excaps hgl.facts.1 y0.bv y1.bv (rest.map UScalar.bv)
  simp only [List.map_cons]
  rw [hdec]
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact ⟨⟨rfl, e', run_bind_errorA hlt _, hrel1⟩, rfl⟩
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : lbl ≥ fl4_abi.label.CNodeCopy := by have := lblA_copy; scalar_tac
      have g2 : lbl ≤ fl4_abi.label.CNodeMutate := by have := lblA_mutate; scalar_tac
      simp only [g1, g2, ↓reduceIte, bind_ok]
      have hpdn : ¬ IrqNodeA (L.ksb s) pd := noIrq_of_cnRefA E.j.1.place E.j.1.cv hcv hcrd
      obtain ⟨⟨r2, s2⟩, hdc, hpost⟩ := spec_existsA
        (decode_copy_relA E P Y hrun hcur hvs hvc hT hsub hnul lbl slbl hlbl hl length buf (y0 :: y1 :: rest) hlen
          (by simp) hargs x0 hx0 excaps hex dsl pd hpd1 hpd hpdn)
      rw [hdc]; simp only [bind_ok, uncurry_apply_pair]
      rw [WP.spec_ok]
      simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at hpost
      exact ⟨InvPostA.of_run (run_bind_okA hlt _) hpost, rfl⟩

/-- The labels outside `CNodeRevoke ..= CNodeRotate` are the spec's `IllegalOperation` (x86 `decode_illegal`'s
use in `cnode_decode_refines`). -/
theorem cnode_illegal_refinesA (arI : machine.Arch A) (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl) (hli : lbl.val < 21 ∨ 28 < lbl.val)
    (length buf : U64) (args : List Fl4SpecA64.Data) (cap : capability.Cap) (ac : Fl4SpecA64.Cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List Fl4SpecA64.Cap) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation slbl args ac excaps) s a
        (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  have hinv : cnodeLabelOfA lbl = .invalidInvocation := by
    unfold cnodeLabelOfA; split_ifs <;> first | rfl | omega
  have h1 : Fl4SpecA64.genInvocationType slbl ∉
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by
    rw [hlbl, hinv]; decide
  have hd := decode_illegalA slbl args ac excaps σ h1
  unfold cnode.decode
  rcases hli with h | h
  · have n1 : lbl < fl4_abi.label.CNodeRevoke := by have := lblA_revoke; scalar_tac
    rw [if_pos n1]
    simp only [error.illegal, bind_ok]
    rw [WP.spec_ok]
    exact ⟨⟨rfl, .illegalOperation, hd, trivial⟩, rfl⟩
  · have n1 : ¬ lbl < fl4_abi.label.CNodeRevoke := by have := lblA_revoke; scalar_tac
    have n2 : lbl > fl4_abi.label.CNodeRotate := by have := lblA_rotate; scalar_tac
    rw [if_neg n1, if_pos n2]
    simp only [error.illegal, bind_ok]
    rw [WP.spec_ok]
    exact ⟨⟨rfl, .illegalOperation, hd, trivial⟩, rfl⟩

end

end

end Fl4ProofsA64.P3
