/-
P3 (aarch64, A64-P4 `tcbcfg`, CP0b): **one `install_tcb_cap` at the record**, for a TCB slot `i ≠ 2` (CSpace root 0,
VSpace root 1, fault handler 3, timeout handler 4, HighVSpace 6), generic in the new cap `nc` and its source.

The deletion of the slot is the caller's (`restartDelA`, or `delChainA` mid-chain): these lemmas start from its result.

* **`TcbInsKA`**: what a non-null `nc` owes against `c0`, the cap its source slot held before the deletion: P1's object
  check, the derivation facts `cap_insert` needs and the spec cap `anc`.
* **`TcbInsP1A`**: the P1 facts at the state the insert reaches (`SymL`, `SysL`, `J7A`): from `decodeFinA` for a last
  install, from `JStage3A.tcbInsP1A` (`insertP1A` / `insertP1CnodeA`) for an intermediate one.
* **`tcbInstallCap_preemptedA`**: a preempted deletion is a preempted install, on both sides.
* **`JStage3A.installTcbCapA`**: the `Ok` deletion: the install skips (`nc` null, or `still_valid` false) or inserts
  (`capInsertTcbSlotGA`).
* **`TcbMidA.installTcbCapA`**: the same from a chain's mid state, re-establishing `TcbMidA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbChainIfaceA
import Fl4ProofsA64.P3.Stage3LiftTcbSspEpA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- **A non-null cap to install in a TCB slot**, against the cap `c0` of its source slot (module docstring). -/
structure TcbInsKA (H : Heap) (th : TypedHeapA) (m : McState) (n i : Nat) (nc c0 : capability.Cap)
    (anc : Fl4SpecA64.Cap) : Prop where
  kind : TcbK nc
  same : objects.same_object_as nc c0 = ok true
  hD : Fl4ProofsA64.P3.DerivA nc c0
  hrd : RootDerivA nc c0
  hal : UA nc c0
  hk : SameBadgeKindA nc c0
  hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA c0
  hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA c0
  hbd1 : badgeA nc = badgeA c0 ∨ badgeA c0 = 0#u64
  hbd : ∀ r b rs, (absCapA c0 = .endpointCap r b rs ∨ absCapA c0 = .notificationCap r b rs) → b ≠ 0 →
    Fl4SpecA64.capEpBadge (absCapA nc) = b
  hcv : CapValidA th c0 → CapValidA th nc
  wf : CapWfA c0 → CapWfA nc
  enc : CapRt.EncWf c0 → CapRt.EncWf nc
  anc_eq : anc = absCapA nc
  sameS : ∀ x, CapEqA c0 x → fl4TcbSameObject anc x
  idle : NoIdleCapV m n anc
  fh : i = 3 → NullOrEp H nc
  /-- (VfhA) a handler cap (slot 3 or 4) passes `valid_fault_handler`. -/
  vf : i = 3 ∨ i = 4 → VfhC nc

/-- **The P1 facts at the state the insert reaches** (module docstring). -/
def TcbInsP1A {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (ipa : U64)
    (Z : XSetsA) (H : Heap) (OS : Set U64) (ia ie : Nat) (m : McState) (sd : S) (σd : State Unit)
    (nc : capability.Cap) (anc : Fl4SpecA64.Cap) (ss dd : CslotPtr) : Prop :=
  ∀ s2, cdt.insert st sd nc (cslotAddrA ss) (cslotAddrA dd) = ok s2 →
    SymL st H Z.Cs s2 ∧ SysL st H Z.Cs OS ia ie s2 ∧
    ∀ σ2, ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss dd σd).1 →
      J7A st (J7R2A st ar ipa) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA dd)
        (insBA σd ss (absCapA nc) (absCapA (capA st sd (cslotAddrA ss))))) } H OS s2 σ2 m

/-- A `TcbK` cap names neither an emptied slot nor a zombie, on both sides. -/
theorem tcbSame_deadA {nc c : capability.Cap} (hk : TcbK nc) (hc : c = .Null ∨ ∃ p t k, c = .Zombie p t k) :
    objects.same_object_as nc c = ok false ∧ ∀ x, CapEqA c x → ¬ fl4TcbSameObject (absCapA nc) x := by
  have ex : ∀ x, CapEqA c x → x = absCapA c := fun x h => by
    rcases hc with rfl | ⟨p, t, k, rfl⟩ <;> exact (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm
  refine ⟨?_, fun x h => ?_⟩
  · rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
      ⟨p, m, a, rfl⟩ <;> rcases hc with rfl | ⟨q, t, k, rfl⟩ <;>
      simp [objects.same_object_as, objects.same_region_as]
  · rw [ex x h]
    rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
      ⟨p, m, a, rfl⟩ <;> rcases hc with rfl | ⟨q, t, k, rfl⟩ <;>
      simp [absCapA, fl4TcbSameObject, fl4TcbFrame, ArchCap.isFrameCap, sameObjectAs, sameRegionAs, sameAobjectAs,
        archSameRegionAs, ExtArchCap.sameAobjectWith, ExtArchCap.sameRegionWith, isEpCap, isCnodeCap, isThreadCap]

/-- A cap of a TCB-slot kind is the same object as itself, on the spec side. -/
theorem tcbSame_selfA {c : capability.Cap} (hk : TcbK c) : fl4TcbSameObject (absCapA c) (absCapA c) := by
  rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
    ⟨p, m, a, rfl⟩ <;>
    simp [absCapA, fl4TcbSameObject, fl4TcbFrame, ArchCap.isFrameCap, sameObjectAs, sameRegionAs, sameAobjectAs,
      archSameRegionAs, ExtArchCap.sameAobjectWith, ExtArchCap.sameRegionWith, ExtArchCap.sameObject, isEpCap,
      isCnodeCap, bitsOf, objRefOf]

theorem tcbNoIdle_absA {c : capability.Cap} (hk : TcbK c) (m : McState) (n : Nat) : NoIdleCapV m n (absCapA c) := by
  refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ _ _ => ?_⟩ <;>
    rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
      ⟨p, m, a, rfl⟩ <;> simp [absCapA]

/-- A successful `derive_cap` result is root-derived (P1 `objects.derive_cap.rt`). -/
theorem rootDerivA_of_derive {S : Type} {st : machine.Store S} [L : LawfulStore st] {s : S} {slot : U64}
    {c nc : capability.Cap} (h : objects.derive_cap st s slot c = ok (.Ok nc)) : RootDerivA nc c := by
  have := objects.derive_cap.rt (st := st) s slot c
  rw [h, WP.spec_ok] at this
  exact RootDerivA.of_p1 (this nc rfl)

/-- **The discharge for an unchanged cap** (`nc` the source's own cap: a CNode root without data, a `Pml4` or Stage-2
`Ept` VSpace root, a HighVSpace window, an endpoint handler). -/
theorem tcbInsKA_selfA {H : Heap} {th : TypedHeapA} {m : McState} {n i : Nat} {c : capability.Cap} (hk : TcbK c)
    (hrd : RootDerivA c c) (hfh : i = 3 → NullOrEp H c) (hvf : i = 3 ∨ i = 4 → VfhC c) : TcbInsKA H th m n i c c (absCapA c) where
  kind := hk
  same := by
    rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
      ⟨p, m, a, rfl⟩ <;> simp [objects.same_object_as, objects.same_region_as]
  hD := .refl _
  hrd := hrd
  hal := UA.refl _
  hk := by cases c <;> trivial
  hsh := rfl
  hsh1 := rfl
  hbd1 := Or.inl rfl
  hbd := fun r b rs h _ => by rcases h with h | h <;> rw [h] <;> rfl
  hcv := id
  wf := id
  enc := id
  anc_eq := rfl
  sameS := fun x h => by
    have e : x = absCapA c := by
      rcases hk with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
        ⟨p, m, a, rfl⟩ <;> exact (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm
    rw [e]
    exact tcbSame_selfA hk
  idle := tcbNoIdle_absA hk m n
  fh := hfh
  vf := hvf

/-- **The discharge for a CNode cap with a new guard** (the CSpace root derived with data): `hwf`, `henc` come from the
decode (`deriveData_relA`, `objects.update_cap_data.wf`). -/
theorem tcbInsKA_cnodeA {H : Heap} {th : TypedHeapA} {m : McState} {n i : Nat} {p r g gs g' gs' : U64}
    (hi : i ≠ 3 ∧ i ≠ 4) (hwf : CapWfA (.CNode p r g' gs')) (henc : CapRt.EncWf (.CNode p r g' gs')) :
    TcbInsKA H th m n i (.CNode p r g' gs') (.CNode p r g gs) (absCapA (.CNode p r g' gs')) := by
  have hk : TcbK (.CNode p r g' gs') := Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)
  refine
    { kind := hk, same := by simp [objects.same_object_as, objects.same_region_as], hD := .cnode .., hrd := RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h)), hal := ?_,
      hk := trivial, hsh := rfl, hsh1 := rfl, hbd1 := Or.inl rfl, hbd := ?_, hcv := id, wf := fun _ => hwf,
      enc := fun _ => henc, anc_eq := rfl, sameS := ?_, idle := tcbNoIdle_absA hk m n, fh := fun h => absurd h hi.1,
      vf := fun h => (h.elim hi.1 hi.2).elim }
  · exact UA.of_shapeA rfl (fun h => by cases h)
  · intro r b rs h
    rcases h with h | h <;> simp [absCapA] at h
  · intro x h
    have e : x = absCapA (.CNode p r g gs) := (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm
    rw [e]
    simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isCnodeCap, bitsOf, objRefOf]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **A preempted deletion is a preempted install** (module docstring). -/
theorem tcbInstallCap_preemptedA {s sd : S} {a ad : A} {σ σd : State Unit} {target idx slot src : U64}
    {nc : capability.Cap} {t : ObjRef} {i : Nat} {κs κsrc : CslotPtr} {anc : Fl4SpecA64.Cap}
    (hroot : obj.Tcb.slot target idx = ok (cslotAddrA (t, tcbCnodeIndex i)))
    (hdel : cdt.delete st ar s a (cslotAddrA (t, tcbCnodeIndex i)) true = ok (.Err .Preempted, sd, ad))
    (hspec : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (t, tcbCnodeIndex i)).run σ).1) :
    tcb.install_tcb_cap st ar s a target slot idx nc src = ok (.Err .Preempted, sd, ad) ∧
      (.error (), σd) ∈ ((fl4InstallTcbCap (Z := Unit) t κs i (some (anc, κsrc))).run σ).1 := by
  refine ⟨?_, ?_⟩
  · simp only [tcb.install_tcb_cap, hroot, hdel, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
  · simp only [fl4InstallTcbCap]
    exact mem_bindE_errD hspec

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ipa : U64} {m : McState} {Clock : A → MachineState → Prop} {Ag : Set U64}

set_option maxHeartbeats 4000000 in
/-- **`TcbInsP1A` from the record, for an intermediate install**: the P1 facts of the insert into TCB slot `i ∉ {2, 5}`,
of the source's derived cap (`insertP1A`) or of a CNode cap with a new guard (`insertP1CnodeA`). The invoked slot still
holds the thread's cap and the source slot `c0` (`still_valid`). -/
theorem JStage3A.tcbInsP1A {s : S} {a : A} {σ : State Unit} {m : McState} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {t idx slot src : U64} {i : Nat} (ht : Z.th t = some .tcb) (hidx : idx.val = i) (hi : i < 7) (hi2 : i ≠ 2)
    (hi5 : i ≠ 5) (hroot : obj.Tcb.slot t idx = ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    (hslot : slot ∈ OS) (hI : capA st s slot = .Thread t) {κsrc : CslotPtr} (hAs : AbsSlotA Z.th κsrc)
    (hκsrc : cslotAddrA κsrc = src) (hsrc : src ∈ OS) (hne : src ≠ cslotAddrA (specPtr t, tcbCnodeIndex i))
    (hnull : capA st s (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null)
    (hcan : obj.sext48 (cslotAddrA (specPtr t, tcbCnodeIndex i)) =
      ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    {nc c0 : capability.Cap} {anc : Fl4SpecA64.Cap} (K : TcbInsKA H Z.th m n i nc c0 anc)
    (hS : capA st s src = c0)
    (hder : objects.derive_cap st s src c0 = ok (.Ok nc) ∨
      ∃ p r gs g gs' g', c0 = .CNode p r gs g ∧ nc = .CNode p r gs' g') :
    TcbInsP1A st ar hPl.ipa Z H OS ia ie m s σ nc anc κsrc (specPtr t, tcbCnodeIndex i) := by
  have hAd : AbsSlotA Z.th (specPtr t, tcbCnodeIndex i) :=
    ⟨t, rfl, Or.inr ⟨ht, i, by unfold tcbSlotsA; omega, rfl⟩⟩
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact (J.j.1.thT t).1 ht
  have hslotIdx : slotIdx t idx = cslotAddrA (specPtr t, tcbCnodeIndex i) :=
    okinj ((tcb_slot_val _ _).symm.trans hroot)
  have hhp := J.sys.ent.heap
  have hi3 : idx.val < 7 := by rw [hidx]; exact hi
  have hyB : cslotAddrA (specPtr t, tcbCnodeIndex i) ∉ BufS H.tcbs := by
    rw [← hslotIdx]; exact tcb_slot_notBufS hhp htT hi3 (by rw [hidx]; exact hi2)
  have hyE : cslotAddrA (specPtr t, tcbCnodeIndex i) ∉ EptS H.tcbs := by
    rw [← hslotIdx]; exact tcb_slot_notEptS hhp htT hi3 (by rw [hidx]; exact hi5)
  have hcd : ∃ z ∈ OS, CovZ (capA st s z) (cslotAddrA (specPtr t, tcbCnodeIndex i)) :=
    ⟨slot, hslot, by rw [hI, ← hslotIdx]; exact CovZ.tcbSlot hhp htT hi3⟩
  have hdOS : cslotAddrA (specPtr t, tcbCnodeIndex i) ∈ OS := J.j5.2.1 _ (hAd.isSlot J.j.1.place)
  have hxOS : cslotAddrA κsrc ∈ OS := by rw [hκsrc]; exact hsrc
  have hxy : cslotAddrA κsrc ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := by rw [hκsrc]; exact hne
  have hS' : capA st s (cslotAddrA κsrc) = c0 := by rw [hκsrc]; exact hS
  have henc : CapRt.EncWf nc := by
    refine K.enc ?_
    have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA κsrc)) := CapRt.decodeF_encWf _ _
    rwa [capAtA_eq (st := st), hS'] at h
  have hnn : nc ≠ .Null := fun h => by
    rcases K.kind with ⟨p, b, x, r, g, gr, e⟩ | ⟨p, r, g, b, e⟩ | ⟨p, m', a', e⟩ | ⟨p, l, m', ad, v, e⟩ |
      ⟨p, m', a', e⟩ <;> rw [e] at h <;> cases h
  have wp : cdt.insert st s nc (cslotAddrA κsrc) (cslotAddrA (specPtr t, tcbCnodeIndex i)) ⦃ s2 =>
      SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) { Z with G := (insGA Z.G (cslotAddrA κsrc)
        (cslotAddrA (specPtr t, tcbCnodeIndex i)) (insBA σ κsrc (absCapA nc)
          (absCapA (capA st s (cslotAddrA κsrc))))) } H OS s2 σ' m' ⦄ := by
    rcases hder with hdv | ⟨p, r, gs, g, gs', g', e0, e1⟩
    · have C : InsC nc (capA st s (cslotAddrA κsrc)) := by rw [hS']; exact InsC.of_soa K.kind K.same
      have hE : ApE nc (capA st s (cslotAddrA κsrc)) := fun p' b' h => by
        rw [hS'] at h
        have hsh := K.hsh
        rw [h] at hsh
        rcases K.kind with ⟨p, b, x, r, g, gr, e⟩ | ⟨p, r, g, b, e⟩ | ⟨p, m', a', e⟩ | ⟨p, l, m', ad, v, e⟩ |
          ⟨p, m', a', e⟩ <;> rw [e] at hsh <;> simp [Fl4ProofsA64.P3.shapeA] at hsh
      refine J.insertP1A hA hPl hxOS hdOS hxy hcan hnull (Or.inl hyB) hyE hcd henc hnn C hE ?_ _
      rw [hS', hκsrc]; exact hdv
    · subst e1
      exact J.insertP1CnodeA hA hPl hxOS hdOS hxy hcan hnull hyB hyE hcd henc (hS'.trans e0) _
  intro s2 h2
  obtain ⟨s2', h2', sys, sym, -, -, j7⟩ := spec_existsA wp
  obtain rfl : s2' = s2 := okinj (h2'.symm.trans h2)
  exact ⟨sym, sys, fun σ2 _ => j7 σ2 m⟩

set_option maxHeartbeats 8000000 in
/-- **One `install_tcb_cap` at the record, after its deletion** (module docstring). `s`, `σ` are the state before the
deletion; `Jd` is the record after it. The install skips or inserts. -/
theorem JStage3A.installTcbCapA {s sd : S} {a ad : A} {σ σd : State Unit}
    (Jd : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar ipa)) sd ad σd m)
    {t idx slot src : U64} {i : Nat} (ht : Z.th t = some .tcb) (hi : i < tcbSlotsA) (hi2 : i ≠ 2)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hroot : obj.Tcb.slot t idx = ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    (hdel : cdt.delete st ar s a (cslotAddrA (specPtr t, tcbCnodeIndex i)) true = ok (.Ok (), sd, ad))
    (hspec : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex i)).run σ).1)
    (hnull : capA st sd (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null)
    (hcan : obj.sext48 (cslotAddrA (specPtr t, tcbCnodeIndex i)) =
      ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot) {ps : U64}
    (hCs : κsrc.1 = specPtr ps ∧ Z.th ps = some (.cnode κsrc.2.length)) (hκsrc : cslotAddrA κsrc = src)
    (hsrc0 : src ≠ 0#u64) {nc c0 : capability.Cap} {anc : Fl4SpecA64.Cap}
    (hnn : nc = .Null → anc = .nullCap) (K : nc ≠ .Null → TcbInsKA H Z.th m n i nc c0 anc)
    (hkeepS : capA st sd src = c0 ∨ capA st sd src = .Null ∨ HomeZA st sd src)
    (hkeepI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot)
    (P1 : nc ≠ .Null → capA st sd src = c0 → capA st sd slot = .Thread t →
      TcbInsP1A st ar ipa Z H OS ia ie m sd σd nc anc κsrc (specPtr t, tcbCnodeIndex i)) :
    ∃ s2 σ2 Gi, tcb.install_tcb_cap st ar s a t slot idx nc src = ok (.Ok (), s2, ad) ∧
      (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 ∧
      JStage3A st AR { Z with G := Gi } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar ipa)) s2 ad σ2 m ∧
      Sched.BodyKeepA σd σ2 ∧ DSkA σd σ2 ∧ SpecSlotA σd σ2 ∧ σ2.machineState = σd.machineState ∧
      WritesIn st sd s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      (∀ y ∈ OS, y ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) → capA st s2 y = capA st sd y) ∧
      (capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null ∨
        capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = nc) := by
  set dd : CslotPtr := (specPtr t, tcbCnodeIndex i) with hdd
  have skip : (.ok (), σd) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 →
      tcb.install_tcb_cap st ar s a t slot idx nc src = ok (.Ok (), sd, ad) → _ := fun hS hR =>
    (⟨sd, σd, Z.G, hR, hS, Jd, Sched.BodyKeepA.refl σd, PreO.refl (R := DSkA) σd, SpecSlotA.refl σd, rfl,
      WritesIn.refl _ _, fun _ _ _ => rfl, Or.inl hnull⟩ :
      ∃ s2 σ2 Gi, tcb.install_tcb_cap st ar s a t slot idx nc src = ok (.Ok (), s2, ad) ∧
        (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 ∧
        JStage3A st AR { Z with G := Gi } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar ipa)) s2 ad σ2 m ∧
        Sched.BodyKeepA σd σ2 ∧ DSkA σd σ2 ∧ SpecSlotA σd σ2 ∧ σ2.machineState = σd.machineState ∧
        WritesIn st sd s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
        (∀ y ∈ OS, y ≠ cslotAddrA dd → capA st s2 y = capA st sd y) ∧
        (capA st s2 (cslotAddrA dd) = .Null ∨ capA st s2 (cslotAddrA dd) = nc))
  by_cases hN : nc = .Null
  · refine skip ?_ ?_
    · unfold fl4InstallTcbCap
      refine mem_bindE_okD hspec ?_
      rw [Fl4Spec.NonDetE.unlessE, if_pos (hnn hN)]
      exact Set.mem_singleton _
    · simp only [tcb.install_tcb_cap, hroot, hdel, hN, capability.Cap.is_null, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, ite_true]
  have k := K hN
  have hnotnull : capability.Cap.is_null nc = ok false := by
    cases nc <;> first | rfl | exact absurd rfl hN
  have hnSpec : anc ≠ .nullCap := by
    rw [k.anc_eq]
    rcases k.kind with ⟨p, b, s, r, g, gr, rfl⟩ | ⟨p, r, g, b, rfl⟩ | ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ |
      ⟨p, m, a, rfl⟩ <;> simp [absCapA]
  have hsameT : objects.same_object_as (.Thread t) (.Thread t) = ok true := by
    simp [objects.same_object_as, objects.same_region_as]
  have hsameTS : fl4TcbSameObject (.threadCap (specPtr t)) (.threadCap (specPtr t)) := by
    simp [fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  -- the two reads, on both sides
  have deadS : capA st sd src = .Null ∨ HomeZA st sd src → capA st sd src = .Null ∨
      ∃ p z k, capA st sd src = .Zombie p z k := fun h => h.imp id fun ⟨z, k, e⟩ => ⟨_, z, k, e⟩
  have hSV : tcb.still_valid st sd t slot nc src =
      ok (decide (capA st sd src = c0 ∧ capA st sd slot = .Thread t)) := by
    have hn : obj.Slot.is_null src = ok false := by unfold obj.Slot.is_null; rw [decide_eq_false hsrc0]
    rw [tcbStillValid_liveA sd t slot src _ (capA st sd src) hn (capA_eq sd src), capA_eq sd slot]
    have key : objects.same_object_as (.Thread t) (capA st sd slot) =
        ok (decide (capA st sd slot = .Thread t)) := by
      rcases hkeepI with e | e | ⟨z, k, e⟩ <;> rw [e] <;>
        simp [objects.same_object_as, objects.same_region_as]
    by_cases hS : capA st sd src = c0
    · rw [hS, k.same, bind_ok, if_pos rfl, bind_ok, key]
      simp
    · have hd := (tcbSame_deadA k.kind (deadS (hkeepS.resolve_left hS))).1
      rw [hd, bind_ok, if_neg Bool.false_ne_true]
      simp [hS]
  obtain ⟨cS, hgS, hcS⟩ := getCap_eqA Jd.j.1.st (show AbsSlotA Z.th κsrc from ⟨ps, hCs.1, Or.inl hCs.2⟩)
  obtain ⟨cI, hgI, hcI⟩ := getCap_eqA Jd.j.1.st hAκ
  rw [capAtA_eq (st := st), hκsrc] at hcS
  rw [capAtA_eq (st := st), hκ] at hcI
  have mS : (cS, σd) ∈ (getCap (Z := Unit) κsrc σd).1 := by rw [hgS]; exact Set.mem_singleton _
  have mI : (cI, σd) ∈ (getCap (Z := Unit) κs σd).1 := by rw [hgI]; exact Set.mem_singleton _
  have eI : capA st sd slot = .Thread t → cI = .threadCap (specPtr t) := fun h => by
    rw [h] at hcI
    exact (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
  by_cases hv : capA st sd src = c0 ∧ capA st sd slot = .Thread t
  swap
  · rw [decide_eq_false hv] at hSV
    refine skip ?_ ?_
    swap
    · simp only [tcb.install_tcb_cap, hroot, hdel, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, Bool.false_eq_true, ite_false]
    by_cases hS : capA st sd src = c0
    · have hI : capA st sd slot ≠ .Thread t := fun h => hv ⟨hS, h⟩
      have hnT : ¬ fl4TcbSameObject (.threadCap (specPtr t)) cI := by
        rcases hkeepI with h | h | ⟨z, q, h⟩
        · exact absurd h hI
        all_goals
          rw [h] at hcI
          rw [← CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)]
          simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
      rw [hS] at hcS
      exact tcbSlotSkip_invA hspec hnSpec mS (k.sameS _ hcS) mI hnT
    · rw [k.anc_eq] at hnSpec ⊢
      exact tcbSlotSkip_srcA hspec hnSpec mS
        ((tcbSame_deadA k.kind (deadS (hkeepS.resolve_left hS))).2 _ hcS)
  rw [decide_eq_true hv] at hSV
  obtain ⟨hS, hI⟩ := hv
  have hS' : capA st sd (cslotAddrA κsrc) = c0 := by rw [hκsrc]; exact hS
  have hAs : AbsSlotA Z.th κsrc := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hsrcSlot : IsSlotA Z.th (cslotAddrA κsrc) := hAs.isSlot Jd.j.1.place
  have hwf0 : CapWfA c0 := by
    have h := Jd.capWfA (y := cslotAddrA κsrc) hsrcSlot
    rwa [hS'] at h
  have henc0 : CapRt.EncWf c0 := by
    have h : CapRt.EncWf (capAtA (L.mem sd) (cslotAddrA κsrc)) := CapRt.decodeF_encWf _ _
    rwa [capAtA_eq (st := st), hS'] at h
  have hno : ¬ IrqNodeA (L.ksb sd) (fl4Ptr dd.1) := by
    change ¬ IrqNodeA (L.ksb sd) (fl4Ptr (specPtr t))
    rw [fl4Ptr_specPtr]
    intro h
    have := Jd.j.1.place.irqK ht h
    cases this
  have hc0 : c0 ≠ .Null ∧ (∀ p z q, c0 ≠ .Zombie p z q) ∧ (∀ v, c0 ≠ .IrqHandler v) ∧ isUtA c0 = false := by
    have hsh := k.hsh
    rcases k.kind with ⟨p, b, s, r, g, gr, e⟩ | ⟨p, r, g, b, e⟩ | ⟨p, m, a, e⟩ | ⟨p, l, m, ad, v, e⟩ |
      ⟨p, m, a, e⟩ <;> rw [e] at hsh <;> cases c0 <;> simp [Fl4ProofsA64.P3.shapeA] at hsh <;>
      exact ⟨fun h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h), rfl⟩
  have hirqnc : ∀ v, nc ≠ .IrqHandler v := fun v h => by
    rcases k.kind with ⟨p, b, s, r, g, gr, e⟩ | ⟨p, r, g, b, e⟩ | ⟨p, m, a, e⟩ | ⟨p, l, m, ad, x, e⟩ |
      ⟨p, m, a, e⟩ <;> rw [e] at h <;> cases h
  have p1 := P1 hN hS hI
  have hsd1 : ∀ c < n, dd ≠ (m.idleThreadOf c, tcbCnodeIndex 1) := fun c hc e =>
    hidles c hc (congrArg Prod.fst e).symm
  obtain ⟨s2, σ2, hs2, hm, hbk, -, J2, HS, w, ek0, ed, hfull⟩ := JStage3A.capInsertTcbSlotGA (hrd := by rw [hS']; exact k.hrd) (J := Jd) κsrc dd (ps := ps)
    hCs (t0 := t) ht hi hi2 hdd hsd1 (by rw [hS']; exact hc0.1) hnull hcan
    (nc := nc) (anc := anc) k.fh k.vf (k.wf hwf0) (by rw [k.anc_eq]; exact CapEqA.of_abs rfl) (k.enc henc0) hN
    (by rw [hS']; exact k.hD) (by rw [hS']; exact k.hal) (by rw [hS']; exact k.hk) (by rw [hS']; exact k.hsh)
    (by rw [hS']; exact k.hsh1) (by rw [hS']; exact k.hbd1) (by rw [hS']; exact k.hbd)
    (fun v h => absurd (hS'.symm.trans h) (hc0.2.2.1 v)) (fun v h => absurd h (hirqnc v))
    (fun v h => absurd h (hirqnc v)) (by rw [hS']; exact hc0.2.1)
    (fun h => by rw [hS', hc0.2.2.2] at h; cases h) (Or.inl hno) (by rw [hS']; exact k.hcv) k.idle
    (fun s2 h2 => (p1 s2 h2).1) (fun s2 h2 => (p1 s2 h2).2.1) (fun s2 σ2 h2 h3 => (p1 s2 h2).2.2 σ2 h3)
  have ek : ∀ y ∈ OS, y ≠ cslotAddrA dd → capA st s2 y = capA st sd y := by
    intro y hy hne
    by_cases e : y = cslotAddrA κsrc
    · rw [e]
      rcases hfull with h | ⟨p, b, j, d, -, h, -, -⟩
      · exact h
      · rw [hS'] at h
        have := hc0.2.2.2
        rw [h] at this
        cases this
    · exact ek0 y hy e hne
  have hR : tcb.install_tcb_cap st ar s a t slot idx nc src = ok (.Ok (), s2, ad) := by
    rw [hκsrc] at hs2
    simp only [tcb.install_tcb_cap, hroot, hdel, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, hs2, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨s2, σ2, _, hR, ?_, J2, hbk, capInsert_skA _ _ _ σd ((), σ2) hm, HS, capInsert_msA _ _ _ _ _ hm, w, ek,
    Or.inr ed⟩
  rw [hS] at hcS
  exact tcbSlotInsert_specA hspec hnSpec mS (k.sameS _ hcS) mI (by rw [eI hI]; exact hsameTS) hm

set_option maxHeartbeats 4000000 in
/-- **One `install_tcb_cap` at a chain's mid state, after its deletion** (module docstring): `TcbMidA` at the
post-deletion state `(sd, ad, σd)` is re-established at the state the install reaches. `s`, `σ` are the state before
the deletion. -/
theorem TcbMidA.installTcbCapA {ct : ObjRef} {s sd : S} {a ad : A} {σ σd : State Unit}
    (Md : TcbMidA st AR Clock ct Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar ipa Ag sd ad σd m)
    {t idx slot src : U64} {i : Nat} (ht : Z.th t = some .tcb) (hi : i < tcbSlotsA) (hi2 : i ≠ 2)
    (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hroot : obj.Tcb.slot t idx = ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    (hdel : cdt.delete st ar s a (cslotAddrA (specPtr t, tcbCnodeIndex i)) true = ok (.Ok (), sd, ad))
    (hspec : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex i)).run σ).1)
    (hnull : capA st sd (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null)
    (hcan : obj.sext48 (cslotAddrA (specPtr t, tcbCnodeIndex i)) =
      ok (cslotAddrA (specPtr t, tcbCnodeIndex i)))
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot) {ps : U64}
    (hCs : κsrc.1 = specPtr ps ∧ Z.th ps = some (.cnode κsrc.2.length)) (hκsrc : cslotAddrA κsrc = src)
    (hsrc0 : src ≠ 0#u64) {nc c0 : capability.Cap} {anc : Fl4SpecA64.Cap}
    (hnn : nc = .Null → anc = .nullCap) (K : nc ≠ .Null → TcbInsKA H Z.th m n i nc c0 anc)
    (hkeepS : capA st sd src = c0 ∨ capA st sd src = .Null ∨ HomeZA st sd src)
    (hkeepI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot)
    (P1 : nc ≠ .Null → capA st sd src = c0 → capA st sd slot = .Thread t →
      TcbInsP1A st ar ipa Z H OS ia ie m sd σd nc anc κsrc (specPtr t, tcbCnodeIndex i)) :
    ∃ s2 σ2 Gi, tcb.install_tcb_cap st ar s a t slot idx nc src = ok (.Ok (), s2, ad) ∧
      (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs i (some (anc, κsrc))).run σ).1 ∧
      TcbMidA st AR Clock ct { Z with G := Gi } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar ipa Ag s2 ad σ2 m ∧
      Sched.BodyKeepA σd σ2 ∧
      (∀ y ∈ OS, y ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) → capA st s2 y = capA st sd y) ∧
      (capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = .Null ∨
        capA st s2 (cslotAddrA (specPtr t, tcbCnodeIndex i)) = nc) := by
  obtain ⟨s2, σ2, Gi, hR, hS, J2, hbk, dsk, HS, hms, w, ek, hdd⟩ := Md.J.installTcbCapA ht hi hi2 hidles hroot hdel hspec
    hnull hcan hAκ hκ hCs hκsrc hsrc0 hnn K hkeepS hkeepI P1
  have wk := dsk.toDWkA
  have dk : DelStepCA σd σ2 := ⟨delStep_ofKeepA hbk wk.off wk.ctSc, dsk.ch⟩
  have sact2 : SActA σ2 := by
    refine sactKeepA Md.sact Md.nsw hbk ?_
    obtain ⟨x, hx, -⟩ := J2.ep.tcb _ J2.sr.curT
    exact ⟨x, by rw [J2.sr.sch.curThread]; exact hx⟩
  -- the frame words are no cap words
  have JT := Md.J.toTA Md.sact Md.nsw
  have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa))
      sd ad σd m := { JT with j7 := J7A.toLA JT.j7 }
  have hdest : ∀ b, FrameWordLive st OS s2 b → FrameWordLive st OS sd b := by
    rintro b ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, r⟩
    by_cases e : u = cslotAddrA (specPtr t, tcbCnodeIndex i)
    · exfalso
      rw [e] at hc
      rcases hdd with h | h
      · rw [h] at hc; cases hc
      · rw [h] at hc
        by_cases hN : nc = .Null
        · rw [hN] at hc; cases hc
        · rcases (K hN).kind with ⟨p, b', s', r', g, gr, h'⟩ | ⟨p, r', g, b', h'⟩ | ⟨p, m', a', h'⟩ |
            ⟨p, l, m', ad', v, h'⟩ | ⟨p, m', a', h'⟩ <;> rw [h'] at hc <;> cases hc
    · exact ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, (ek u hu e).symm.trans hc, r⟩
  have fr2 : FrAgA st OS Ag s2 σ2 :=
    FrAgA.stepA Md.fr hdest (fun b al lv => w.mem_eq al (JL.frw_offCapWA Md.J.sys.sysl.fo lv)) (by rw [hms])
  exact ⟨s2, σ2, Gi, hR, hS,
    { J := J2, sact := sact2, nsw := fun u h => Md.nsw u (hbk.act ▸ h), body := BodyOKA.stepA Md.body dk.toDelStepA,
      own := Md.own.stepA dk, time := Md.time.keepA hbk.time hms HS.curKeepA, fr := fr2 }, hbk, ek, hdd⟩

end

end

end Fl4ProofsA64.P3
