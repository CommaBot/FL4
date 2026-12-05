/-
P3 (aarch64, Stage-3 `hcaps`, option (D) / lead ruling pending on the join premise): **`do_ipc_transfer` of a
fault-free sender with any grant and any extra caps**.

`do_ipc_transfer_relA` (gen 9) requires no extra cap to be looked up. This is the general statement, as a new
theorem; no ratified statement changed.

* **`to_word_genA`** / **`set_msg_info_genA`**: `to_word` of a message info with extra and unwrapped caps.
* **`extraCaps_getCapA`**: every cap the spec's `lookup_extra_caps` returns is `get_cap` of its slot.
* **`do_ipc_transfer_capsA`**: the extra-cap lookup (`lookup_extra_relA`), `copy_mrs` (`copy_mrs_anyA`), the cap
  transfer (`transfer_caps_relA`, with the IPC relations carried by `xcOrth_ipcA`) and the two register writes.
  The post gives one spec outcome (membership: `cap_insert` is nondeterministic in the extended state), the
  endpoint and scheduler relations, and the state `(s2, σ2)` right after `transfer_caps` with `JAtZAX` at the new
  CDT ghost, from which only the receiver's registers are written (`EWrite` words, an `EpStep`); the non-receiver
  heap frame `XcKhFrA` and the scheduler queues / idle thread / action `SchedKeepA`.

Case hypothesis (the join's invariants at the transfer state, no named premise): **`hJ`**, at every state reached
from the pre-state by endpoint writes and an `EpStep` (that is, after `copy_mrs`), `InsBaseA`, the MDB tree and the
null `OS` slots outside `th` hold, and the receive-buffer words are off the footprint and are no cap word. The
reply and endpoint joint theorems carry no `JAtZAX`; Stage-3's `of_invFrame` pass is what discharges it. `hE` /
`hRd`: the slots' cap and MDB words are outside the endpoint footprint and the scheduler reads.
-/
import Fl4ProofsA64.P3.IpcXferOrthA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `to_word` of a message info with extra and unwrapped caps. -/
theorem to_word_genA (lab n e u : U64) (hn : n.val < 128) (he : e.val ≤ 3) (hu : u.val < 8) :
    msginfo.MessageInfo.to_word { label := lab, caps_unwrapped := u, extra_caps := e, length := n } ⦃ v =>
      v.bv = Fl4SpecA64.messageInfoToData ⟨n.bv, e.bv, u.bv, lab.bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits⟩ ⦄ := by
  unfold msginfo.MessageInfo.to_word
  have hu7 : UScalar.bv u &&& UScalar.bv (7#u64 : U64) = UScalar.bv u := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (UScalar.bv (7#u64 : U64)).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hu
  have he3 : UScalar.bv e &&& UScalar.bv (3#u64 : U64) = UScalar.bv e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (UScalar.bv (3#u64 : U64)).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by have : (UScalar.bv e).toNat = e.val := rfl; omega)
  step*
  simp only [Fl4SpecA64.messageInfoToData, mask52A]
  have h8 : i8.bv = n.bv := i8_post1.trans ((UScalar.bv_and n 127#u64).symm.trans (and127A hn))
  simp only [UScalar.bv_or, UScalar.bv_and, i7_post1, i4_post1, i6_post1, i5_post1, i3_post1, i2_post1, i1_post1,
    i_post1, h8]
  have hm : UScalar.bv (4503599627370495#u64 : U64) = (4503599627370495#64) := rfl
  erw [hu7, he3, hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem set_msg_info_genA (s : S) (t : obj.Tcb) (lab n e u : U64) (hn : n.val < 128) (he : e.val ≤ 3)
    (hu : u.val < 8) :
    msg.set_msg_info st s t { label := lab, caps_unwrapped := u, extra_caps := e, length := n } ⦃ s' =>
      ∃ v : U64, s' = L.wr s (regA t layout.reg.MSG_INFO) v ∧
        v.bv = Fl4SpecA64.messageInfoToData ⟨n.bv, e.bv, u.bv,
          lab.bv &&& Fl4SpecA64.mask Fl4SpecA64.msgLabelBits⟩ ⦄ := by
  unfold msg.set_msg_info
  refine WP.spec_bind (to_word_genA lab n e u hn he hu) ?_
  rintro v hv
  rw [set_reg_eqA, WP.spec_ok]
  exact ⟨v, rfl, hv⟩

/-- Every cap the spec's extra-cap lookups return is `get_cap` of its slot. -/
theorem extraCaps_getCapA {th : TypedHeapA} {s : S} {σ : State Unit} (hR : StateRelA th (L.mem s) σ)
    (hV : SlotsValidA th (L.mem s)) {t : U64} (ht : th t = some .tcb) :
    ∀ ws : List U64, ∃ e, (Fl4Spec.NonDetE.mapME (xLookA (specPtr t))
        (ws.map fun w => dataToCptr w.bv)).run σ = ({(e, σ)}, False) ∧
      ∀ caps, e = .ok caps → ∀ y ∈ caps, getCap (Z := Unit) y.2 σ = ({(y.1, σ)}, False)
  | [] => ⟨.ok [], rfl, fun caps h y hy => by cases h; cases hy⟩
  | w :: ws => by
    obtain ⟨r, -, e0, he0, hrel⟩ := spec_existsA (lookup_slot_refinesA th s σ hR hV t ht w)
    have he0' : (lookupSlotForThread (Z := Unit) (specPtr t) (dataToCptr w.bv)).run σ = ({(e0, σ)}, False) := he0
    obtain ⟨et, het, hgt⟩ := extraCaps_getCapA hR hV ht ws
    cases e0 with
    | error lf =>
      exact ⟨_, mapME_cons_errA (lcs_errA _ he0'), fun caps h => by cases h⟩
    | ok v =>
      obtain ⟨sl, rest⟩ := v
      obtain ⟨hr, hsok⟩ := hrel
      obtain ⟨p, hp1, hp, -⟩ := hsok
      obtain ⟨a, -, hg⟩ := hR.slot_capA hp1 hp
      have hel := lcs_okA (ofBl (dataToCptr w.bv)) he0' hg
      cases et with
      | error e' => exact ⟨_, mapME_cons_tail_errA hel het, fun caps h => by cases h⟩
      | ok bs =>
        refine ⟨_, mapME_cons_okA hel het, fun caps h y hy => ?_⟩
        cases h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hg
        · exact hgt bs rfl y hy

variable {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}
variable {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **Every object but `r`'s is kept**, up to cap slots: unchanged, a CNode of the same radix, or a TCB that differs
only in its cap fields. -/
def XcKhFrA (r : ObjRef) (σ σ' : State Unit) : Prop :=
  ∀ p, p ≠ r → σ'.kheap p = σ.kheap p ∨
    (∃ n cs cs', σ.kheap p = some (.cnode n cs) ∧ σ'.kheap p = some (.cnode n cs')) ∨
    ∃ x x', σ.kheap p = some (.tcb x) ∧ σ'.kheap p = some (.tcb x') ∧ tcbNcA x' = tcbNcA x

/-- **`do_ipc_transfer` of a fault-free sender with extra caps** (module docstring). -/
theorem do_ipc_transfer_capsA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {s : S} {a : A} {σ : State Unit} (hPl : PlaceA Z.th (L.ksb s))
    (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hC : BufCover st Z.T Bf s σ)
    (hNative : BufNativeA Z.T (L.mem s))
    {snd rcv : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) (hts : Z.th snd = some .tcb)
    (htr : Z.th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hu : ∀ rp, ipcBufOfA true xr = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    (ep badge : U64) (grant : Bool) {epo : Option ObjRef}
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (EWrite Z.T E R Bf) → EpStep σ σ1 →
      InsBaseA (L := L) AR Z H OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA ep (capA st s1 x) ↔ SUnwA epo c))
    (hE : ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      ((), σ') ∈ (doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ).1 ∧
      EpStateRel Z.T E R Bf (L.mem s') σ' ∧ IpcSchedRelA st Z m κ s' σ' ∧
      (∃ s1 σ1 s2 σ2 G', WritesIn st s s1 (EWrite Z.T E R Bf) ∧ EpStep σ σ1 ∧
        JAtZAX (L := L) AR { Z with G := G' } s2 a σ2 m ∧ TreeA st OS G'.chains G'.par s2 ∧
        (∀ n, SInvXA σ1 m n → SInvXA σ2 m n) ∧ WritesIn st s2 s' (EWrite Z.T E R Bf) ∧ EpStep σ2 σ') ∧
      XcKhFrA (specPtr rcv) σ σ' ∧ SchedKeepA σ σ' ∧
      ∃ x', σ'.kheap (specPtr rcv) = some (.tcb x') ∧
        tcbNcA x' = tcbNcA { xr with tcbArch := x'.tcbArch } ⦄ := by
  have hO := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hra := PE.tcb rcv hr
  have hxs := hR.at_tcb hs hks
  have hwmi : (L.mem s (regWA snd layout.reg.MSG_INFO)).bv = xs.tcbArch.tcbContext.userRegs msg_info_register := by
    rw [← regIdxA_msgInfo]; exact hxs.regs _
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ hSt htr hr hkr hC hNative true) ?_
  rintro rbw ⟨hrw0, hrwB⟩
  refine WP.spec_bind (obj.Tcb.fault_type.spec (L := L) s snd) ?_
  intro ft hft
  have hft0 : ft = fl4_abi.consts.fault.NullFault := by
    rw [hft, hxs.fault0.2 hf]; unfold fl4_abi.consts.fault.NullFault; rfl
  rw [if_pos hft0]
  refine WP.spec_bind (lookup_buf_full s σ hSt hts hs hks hC hNative false) ?_
  rintro sw ⟨hsw0, hswB⟩
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (msg_info_specA (L := L) s snd) ?_
  rintro tag ⟨hlab, hlen, hext, hle⟩
  rw [hwmi] at hlen hext
  set mi := dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register) with hmi
  have hxv : tag.extra_caps.val = unat mi.miExtraCaps := by
    show tag.extra_caps.bv.toNat = _
    rw [hext]
  have hx3 : tag.extra_caps.val ≤ 3 := by
    have h : mi.miExtraCaps.toNat < 4 := by
      rw [hmi]
      unfold dataToMessageInfo
      rw [BitVec.toNat_and, show (mask 2 : Word).toNat = 2 ^ 2 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have : tag.extra_caps.val = mi.miExtraCaps.toNat := hxv
    omega
  have hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory sw (ipcBufOfA false xs) := by
    refine ⟨hsw0, fun sb hsb k hk => ?_⟩
    exact hR.buf (sw, sb) (hswB sb hsb) k hk
  -- the extra caps
  have hex : (if grant = true then (do
        let r ← ipc.lookup_extra_caps st s snd sw tag
        match r with
        | core.result.Result.Ok e => ok e
        | core.result.Result.Err _ => ok ipc.NO_EXTRA_CAPS)
      else ok ipc.NO_EXTRA_CAPS) ⦃ e => ∃ caps,
        (if grant then Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) (specPtr snd) (ipcBufOfA false xs) mi)
            (fun _ => pure [])
          else pure []) σ = ({(caps, σ)}, False) ∧ ExtraOKA Z.th (L.mem s) e caps ∧
        ∀ y ∈ caps, getCap (Z := Unit) y.2 σ = ({(y.1, σ)}, False) ⦄ := by
    cases grant with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨[], rfl, extraOK_noneA _ _, fun _ h => by cases h⟩
    | true =>
      simp only [↓reduceIte]
      refine WP.spec_bind (lookup_extra_relA hSt hV hts sw (ipcBufOfA false xs) hBV tag mi hxv hx3) ?_
      intro r hr'
      have catchE : ∀ res, (lookupExtraCaps (Z := Unit) (specPtr snd) (ipcBufOfA false xs) mi).run σ =
          ({(res, σ)}, False) →
          Fl4Spec.NonDetE.catch (lookupExtraCaps (Z := Unit) (specPtr snd) (ipcBufOfA false xs) mi)
            (fun _ => pure []) σ = ({(res.toOption.getD [], σ)}, False) := by
        intro res h
        unfold Fl4Spec.NonDetE.catch
        rw [nd_bind_one' h]
        cases res <;> rfl
      cases r with
      | Err f =>
        obtain ⟨f', h, -⟩ := hr'
        simp only [WP.spec_ok]
        exact ⟨[], catchE _ h, extraOK_noneA _ _, fun _ h => by cases h⟩
      | Ok e =>
        obtain ⟨caps, h, hok⟩ := hr'
        simp only [WP.spec_ok]
        refine ⟨caps, catchE _ h, hok, ?_⟩
        cases hsbo : ipcBufOfA false xs with
        | none =>
          intro y hy
          have h' : (lookupExtraCaps (Z := Unit) (specPtr snd) none mi).run σ = ({(.ok [], σ)}, False) := by
            unfold lookupExtraCaps
            rw [run_bind_okA (run_liftEA (show getExtraCptrs (Z := Unit) none mi σ = ({([], σ)}, False) from rfl))]
            rfl
          rw [hsbo, h'] at h
          have := congrArg Prod.fst h
          simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, Except.ok.injEq, and_true] at this
          subst this
          cases hy
        | some sb =>
          rw [hsbo] at h hBV
          have h3 : unat mi.miExtraCaps ≤ 3 := by omega
          let ws : List U64 := (List.range' 122 (unat mi.miExtraCaps)).map fun k =>
            ⟨loadWordAtA σ.machineState.underlyingMemory (bufAddrA sb k)⟩
          have hws : (ws.map fun w => dataToCptr w.bv) =
              xCptrsA σ.machineState.underlyingMemory sb (unat mi.miExtraCaps) := by
            simp only [ws, xCptrsA, List.map_map]; rfl
          obtain ⟨et, het, hgt⟩ := extraCaps_getCapA hSt hV hts ws
          rw [hws] at het
          have h' : (lookupExtraCaps (Z := Unit) (specPtr snd) (some sb) mi).run σ = ({(et, σ)}, False) := by
            unfold lookupExtraCaps
            rw [run_bind_okA (run_liftEA (getExtraCptrs_someA (σ := σ) (sb := sb) (mi := mi) h3 (hBV.al sb rfl)))]
            exact het
          rw [h'] at h
          have := congrArg Prod.fst h
          simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at this
          exact hgt caps this
  refine WP.spec_bind hex ?_
  rintro extra ⟨caps, hcaps, hXO, hgc⟩
  refine WP.spec_bind (copy_mrs_anyA hO PE s σ hR hSR hs hr hne hks hkr (buf_caseA hrw0 hrwB) hu
    (buf_caseA hsw0 hswB) tag.length hle) ?_
  rintro ⟨n, s1⟩ ⟨σc, hcopy, hkcf, hRc, hSc, hAc, hn, hWc, hEc⟩
  simp only at hcopy hkcf hRc hSc hAc hn hWc
  set x1 := copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take tag.length.val) with hx1
  have hkc : σc.kheap (specPtr rcv) = some (.tcb x1) := by rw [hkcf]; simp
  have hmem : ∀ y, IsSlotA Z.th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hAc y hal (not_rcv_bufA hr hra (hoff y hy).1),
      hAc _ (wa_al hal (by simp)) (not_rcv_bufA hr hra (hoff y hy).2)⟩
  have hStc : StateRelA Z.th (L.mem s1) σc := hSt.xferA hPl hmem hkr (copyRegsTcbA_other _ _ _) hkcf
  have hVc : SlotsValidA Z.th (L.mem s1) := slotsValid_xferA hV hmem
  obtain ⟨B1, T1, hnul1, hbuf1⟩ := hJ s1 σc hRc hSc hWc hEc
  -- the extra caps at the transfer state
  have hX : ExtraCapsRelA Z.th (L.mem s1) σc extra caps := by
    obtain ⟨h3, hsrc, hz⟩ := hXO
    have hl : extra.val.length = 3 := by simpa using extra.property
    have get : ∀ j, j < 3 → extra.val[j]? = some (exAtA extra j) := fun j hj => by
      unfold exAtA
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    refine ⟨h3, fun hlt => by rw [get _ hlt, hz _ le_rfl hlt], fun j hj => ?_⟩
    obtain ⟨ps, hps, hp1, hx, hcr⟩ := hsrc j hj
    have hA : AbsSlotA Z.th (caps[j]).2 := ⟨ps, hp1, Or.inl hps⟩
    have hS : IsSlotA Z.th (cslotAddrA (caps[j]).2) := AbsSlotA.isSlot hPl hA
    have hcm : capAtA (L.mem s1) (cslotAddrA (caps[j]).2) = capAtA (L.mem s) (cslotAddrA (caps[j]).2) := by
      have h := hmem _ hS
      unfold capAtA
      rw [h.1, h.2]
    have hkh : σc.kheap (specPtr ps) = σ.kheap (specPtr ps) := by
      have hne' : specPtr ps ≠ specPtr rcv := fun e => by
        have := specPtr_inj e
        rw [this, htr] at hps
        cases hps
      rw [hkcf, Function.update_of_ne hne']
    have hg0 := hgc _ (List.getElem_mem hj)
    have hg1 : getCap (Z := Unit) (caps[j]).2 σc = ({((caps[j]).1, σc)}, False) := by
      obtain ⟨cs, hk, hwf, hsl⟩ := hSt.cnode ps _ hps
      obtain ⟨a0, ha0, -⟩ := hsl (caps[j]).2.2 rfl
      have e2 : (caps[j]).2 = (specPtr ps, (caps[j]).2.2) := by rw [← hp1]
      have h0 : getCap (Z := Unit) (caps[j]).2 σ = ({(a0, σ)}, False) := by
        rw [e2]; exact getCap_cnodeA hk hwf ha0
      have e : a0 = (caps[j]).1 := getCap_detA h0 hg0
      rw [e2, ← e]
      exact getCap_cnodeA (hkh.trans hk) hwf ha0
    refine ⟨?_, hA, by rw [hcm, ← hx]; exact hcr, hg1⟩
    rw [get j (by omega), hx]
  -- the transfer
  have hlenw : tag.length.bv = mi.miLength := hlen
  rw [hlenw] at hcopy
  have hspec : ∀ (mi' : MessageInfo) (σ2 : State Unit) (x2 : Tcb),
      (mi', σ2) ∈ (transferCaps (Z := Unit) mi caps epo (specPtr rcv) (ipcBufOfA true xr) σc).1 →
      σ2.kheap (specPtr rcv) = some (.tcb x2) →
      ((), updK (updK σ2 (specPtr rcv) (.tcb (setReg x2 msg_info_register (messageInfoToData
        ⟨n.bv, mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩)))) (specPtr rcv)
        (.tcb (setReg (setReg x2 msg_info_register (messageInfoToData
          ⟨n.bv, mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩)) badge_register badge.bv))) ∈
      (doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ).1 := by
    intro mi' σ2 x2 hm hk2
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eqA hkr true), nd_bind_one (threadGet_eq _ hks), hf]
    dsimp only
    rw [nd_bind_one (lookupIpcBuffer_eqA hks false)]
    unfold doNormalTransfer
    rw [nd_bind_one (getMessageInfo_eqA hks), ← hmi]
    cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcaps ⊢
    all_goals
      rw [nd_bind_one hcaps, nd_bind_one hcopy]
      refine mem_bindA.2 ⟨(mi', σ2), hm, ?_⟩
      unfold setMessageInfo
      rw [nd_bind_one (asUser_setRegister_eq _ _ hk2)]
      rw [asUser_setRegister_eq (x := setReg x2 msg_info_register (messageInfoToData
          ⟨n.bv, mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩)) _ _
          (by simp only [updK_kheap, Function.update_self])]
      exact Set.mem_singleton _
  -- after the transfer
  have fin : ∀ (out : msginfo.MessageInfo) (s2 : S) (mi' : MessageInfo) (σ2 : State Unit) (G' : MdbGhostA),
      out.label = tag.label → out.extra_caps.bv = mi'.miExtraCaps → out.caps_unwrapped.bv = mi'.miCapsUnwrapped →
      out.extra_caps.val ≤ 3 → out.caps_unwrapped.val < 8 →
      (mi', σ2) ∈ (transferCaps (Z := Unit) mi caps epo (specPtr rcv) (ipcBufOfA true xr) σc).1 →
      XcPostIpcA st Z m κ E R Bf s1 σc s2 σ2 → JAtZAX (L := L) AR { Z with G := G' } s2 a σ2 m →
      TreeA st OS G'.chains G'.par s2 → (∀ nn, SInvXA σc m nn → SInvXA σ2 m nn) →
      (do
        let s3 ← msg.set_msg_info st s2 rcv { out with length := n }
        obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ s' => ∃ σ',
          ((), σ') ∈ (doIpcTransfer (Z := Unit) (specPtr snd) epo badge.bv grant (specPtr rcv) σ).1 ∧
          EpStateRel Z.T E R Bf (L.mem s') σ' ∧ IpcSchedRelA st Z m κ s' σ' ∧
          (∃ s1 σ1 s2 σ2 G', WritesIn st s s1 (EWrite Z.T E R Bf) ∧ EpStep σ σ1 ∧
            JAtZAX (L := L) AR { Z with G := G' } s2 a σ2 m ∧ TreeA st OS G'.chains G'.par s2 ∧
            (∀ nn, SInvXA σ1 m nn → SInvXA σ2 m nn) ∧ WritesIn st s2 s' (EWrite Z.T E R Bf) ∧ EpStep σ2 σ') ∧
          XcKhFrA (specPtr rcv) σ σ' ∧ SchedKeepA σ σ' ∧
          ∃ x', σ'.kheap (specPtr rcv) = some (.tcb x') ∧
            tcbNcA x' = tcbNcA { xr with tcbArch := x'.tcbArch } ⦄ := by
    intro out s2 mi' σ2 G' hol hoe hou h3 h8 hm q J T SI
    obtain ⟨x2, hk2, e2⟩ := q.tcb _ _ hkc
    have e : ({ out with length := n } : msginfo.MessageInfo) =
        { label := tag.label, caps_unwrapped := out.caps_unwrapped, extra_caps := out.extra_caps, length := n } := by
      rw [← hol]
    rw [e]
    refine WP.spec_bind (set_msg_info_genA s2 rcv tag.label n _ _ (by omega) h3 h8) ?_
    rintro s3 ⟨v, hs3, hv⟩
    rw [set_reg_eqA, WP.spec_ok]
    subst hs3
    have hvx : v.bv = messageInfoToData ⟨n.bv, mi'.miExtraCaps, mi'.miCapsUnwrapped, mi.miLabel⟩ := by
      rw [hv, hoe, hou]; congr 2; rw [hlab, hwmi]; rfl
    obtain ⟨hR2, hW2, hS2⟩ := write_reg_rel PE s2 _ q.ep hr hk2 msg_info_register v
    rw [regIdxA_msgInfo] at hR2 hW2
    have hk3 : (updK σ2 (specPtr rcv) (.tcb (setReg x2 msg_info_register v.bv))).kheap (specPtr rcv) =
        some (.tcb (setReg x2 msg_info_register v.bv)) := by simp
    obtain ⟨hR3, hW3, hS3⟩ := write_reg_rel PE _ _ hR2 hr hk3 badge_register badge
    rw [regIdxA_badge] at hR3 hW3
    have hSR2 := hO.stable _ _ _ _ q.sr hW2 hS2 (NoBlockE.tcbK hk2 _ rfl rfl)
    have hSR3 := hO.stable _ _ _ _ hSR2 hW3 hS3 (NoBlockE.tcbK hk3 _ rfl rfl)
    have hsp := hspec mi' σ2 x2 hm hk2
    rw [← hvx] at hsp
    refine ⟨_, hsp, hR3, hSR3, ⟨s1, σc, s2, σ2, G', hWc, hEc, J, T, SI,
      (hW2.trans hW3).mono fun b h => h.elim id id, hS2.trans hS3⟩, ?_,
      SchedKeepA.trans (SchedKeepA.trans (SchedKeepA.step hEc)
        (⟨q.frame.rq, q.frame.rls, q.frame.idle, Or.inl q.frame.act⟩ : SchedKeepA σc σ2))
        (SchedKeepA.step (hS2.trans hS3)), ?_⟩
    · intro p hp
      have e1 : σc.kheap p = σ.kheap p := by rw [hkcf, Function.update_of_ne hp]
      have e2' : (updK (updK σ2 (specPtr rcv) (.tcb (setReg x2 msg_info_register v.bv))) (specPtr rcv)
          (.tcb (setReg (setReg x2 msg_info_register v.bv) badge_register badge.bv))).kheap p = σ2.kheap p := by
        rw [updK_kheap, Function.update_of_ne hp, updK_kheap, Function.update_of_ne hp]
      rw [e2', ← e1]
      exact q.frame.kh p
    refine ⟨_, by rw [updK_kheap, Function.update_self], ?_⟩
    have h1 : ∀ v1 v2, tcbNcA (setReg (setReg x2 msg_info_register v1) badge_register v2) =
        { tcbNcA x2 with tcbArch := (setReg (setReg x2 msg_info_register v1) badge_register v2).tcbArch } :=
      fun _ _ => rfl
    rw [h1, e2, show x1 = { xr with tcbArch := x1.tcbArch } from copyRegsTcbA_other _ _ _]
    rfl
  have hmil : mi.miLabel = tag.label.bv := by
    have h : mi.miLabel = (xs.tcbArch.tcbContext.userRegs msg_info_register >>> 12) &&& mask msgLabelBits := by
      rw [hmi]; rfl
    rw [h, hlab, hwmi]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (mask msgLabelBits : Word).toNat = 2 ^ 52 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (xs.tcbArch.tcbContext.userRegs msg_info_register).isLt
    exact Nat.mod_eq_of_lt (by omega)
  cases hrbo : ipcBufOfA true xr with
  | none =>
    have hr0 : rbw = 0#u64 := hrw0.2 hrbo
    have hl0 : (0#usize : Usize).val < extra.val.length := by rw [extra.property]; simp
    obtain ⟨x0, hx0', -⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0)
    have htc : ipc.transfer_caps st s1 tag extra ep rcv rbw ⦃ r =>
        r = ({ label := tag.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := tag.length }, s1) ⦄ := by
      unfold ipc.transfer_caps
      simp [msginfo.MessageInfo.new, bind_ok, hx0', obj.Slot.is_null, hr0]
    refine WP.spec_bind htc ?_
    rintro ⟨out, s2⟩ hout
    simp only [Prod.mk.injEq] at hout
    obtain ⟨ho, hs2⟩ := hout
    subst ho
    rw [hs2]
    show (do
      let s3 ← msg.set_msg_info st s1 rcv
        { ({ label := tag.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := tag.length } :
            msginfo.MessageInfo) with length := n }
      obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ _ ⦄
    refine fin { label := tag.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := tag.length } s1
      ⟨mi.miLength, 0, 0, mi.miLabel⟩ σc Z.G rfl rfl rfl (by scalar_tac) (by scalar_tac) ?_
      ⟨hRc, hSc, fun _ x h => ⟨x, h, rfl⟩, rfl, SpecSlotA.refl _⟩ B1.j T1 (fun _ h => h)
    rw [hrbo]
    unfold transferCaps
    rw [nd_bind_one (show getReceiveSlots (Z := Unit) (specPtr rcv) none σc = ({([], σc)}, False) from rfl),
      nd_pure_bind']
    exact Set.mem_singleton _
  | some rb =>
    have hm := hrwB rb hrbo
    have hb0 : rbw ≠ 0#u64 := fun h => by
      have := hrw0.1 h
      rw [hrbo] at this
      cases this
    have hbu : ∀ k, k < 128 → inUserFrame (bufAddr rb k) σc := by
      intro k hk
      obtain ⟨sz, hsz⟩ := hu rb hrbo k hk
      refine ⟨sz, ?_⟩
      rw [hkcf, Function.update_of_ne]
      · exact hsz
      · intro e
        rw [e, hkr] at hsz
        cases hsz
    have hks1 : L.ksb s1 = L.ksb s := hWc.1
    have hQ := xcOrth_ipcA (st := st) (m := m) (κ := κ) (H := H) (OS := OS) (s0 := s1) (σ0 := σc) P PE hm hE
      (fun s' σ' h hsr => hRd s' σ' (h.trans hks1) hsr)
    have hX' := hX
    refine WP.spec_bind (transfer_caps_relA (st := st) B1 T1 hsub hnul1 hX'
      (fun j hj => by
        refine hep s1 _ _ ?_
        exact (hX.2.2 j hj).2.2.1)
      (info := tag) (mi := mi) hlenw hmil.symm htr hb0
      (bufAddr_align (hRc.buf (rbw, rb) hm 0#u64 (by decide)).2 0 (by omega))
      (fun k hk => (hRc.buf (rbw, rb) hm k hk).1) hbu
      (fun k hk => (hbuf1 (rbw, rb) hm k hk).1) (fun k hk => (hbuf1 (rbw, rb) hm k hk).2)
      (fun k hk => PE.balign _ ⟨(rbw, rb), hm, k, hk, rfl⟩) hQ ⟨hRc, hSc, fun _ x h => ⟨x, h, rfl⟩, rfl, SpecSlotA.refl _⟩) ?_
    rintro ⟨out, s2⟩ ⟨mi', σ2, G', hmt, -, hoe, hou, hol, J, T, SI, q, h3, h8, hlbl⟩
    show (do
      let s3 ← msg.set_msg_info st s2 rcv { out with length := n }
      obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ _ ⦄
    have hol' : out.label = tag.label := by
      apply UScalar.eq_of_val_eq
      show out.label.bv.toNat = tag.label.bv.toNat
      rw [hol, hlbl, hmil]
    refine fin out s2 mi' σ2 G' hol' hoe hou h3 (by
      show out.caps_unwrapped.bv.toNat < 8
      rw [hou]; exact h8) (by rw [hrbo]; exact hmt) q J T SI

end Store

end
end Fl4ProofsA64.P3.Endp
