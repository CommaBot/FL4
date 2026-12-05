/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the IPC bundle `UtAsmIpcInA` of a RAM creation
without a reset**, from the record before the creation (`JStage3A`), the creation's end facts (`CrtE`, the sharp
write frame), the core post `JAtZAX` at the grown sets, any outcome of the spec body and the new objects' words
(zero but for a new TCB's registers).

Hypotheses: the window arithmetic (`W`, `h1`, `h2`), the creation's facts (`Ec`, `w`, `K`, `hex`: the grown heap's
new entries are the new objects), the new TCB words (`WT`, `Rg`, both from `utRetype_tcbCarryA` /
`liveRWH`), the slot sites of the body (`hsrcS`, `hdst`: CNode slots of `th`, a destination CNode of nonzero
radix), the global frame (`curDom`) and
* `nodeHi` (record edit #5, Architect-approved 2026-12-04, to be projected from `IrqRelA.nodeHi` once it lands):
  the spec's IRQ node of an IRQ `≥ 5376` is FL4's IRQ-node slot.

New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmIpcA
import Fl4ProofsA64.P3.UtApSpecObjA
import Fl4ProofsA64.P3.UtRtRdA
import Fl4ProofsA64.P3.UtRtPostA
import Fl4ProofsA64.P3.UtRtZeroPostA
import Fl4ProofsA64.P3.UtRtTcbWordsA
import Fl4ProofsA64.P3.UtTcbScA
import Fl4ProofsA64.P3.UtObjA
import Fl4ProofsA64.P3.JBootA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned dest off win : U64}

/-- A slot of a CNode of the typed heap is no TCB's buffer slot. -/
theorem utRt_sbNeCnA {th : TypedHeapA} {kb u q : U64} (hP : PlaceA th kb) (hu : th u = some .tcb)
    {sl : CslotPtr} (hs : sl.1 = specPtr q) (hq : th q = some (.cnode sl.2.length)) : sbWordA u ≠ cslotAddrA sl := by
  obtain ⟨e, hb, -⟩ := cn_slotV hP hq rfl
  have fq := hP.fit q _ hq
  have fu := hP.fit u _ hu
  simp only [ObjKindA.size] at fq fu
  have e5 : 2 ^ (sl.2.length + 5) = 2 ^ sl.2.length * 32 := by rw [pow_add]; norm_num
  have v : (cslotAddrA sl).val = q.val + 32 * blvA sl.2 := by
    unfold cslotAddrA
    rw [hs, e]
    exact slotAddrA_valN (by omega)
  have sbv : (sbWordA u).val = u.val + 64 := by
    rw [← bufSlot_eqA]
    exact slotAddrA_valN (by omega)
  have ne : u ≠ q := fun h => by
    rw [h, hq] at hu
    cases hu
  have d := hP.apart u q .tcb _ hu hq ne
  simp only [ObjKindA.size] at d
  intro h
  have g := congrArg UScalar.val h
  rw [sbv, v] at g
  rcases d with d | d <;> omega

/-- The default object of a creation, an endpoint where nothing is created. -/
def utNewDA (t : ApiObjectType) (n : Nat) (d : Domain) : KernelObject :=
  if t = .untyped then .endpoint defaultEp else defaultObject t false n d

theorem utNewDA_ne {t : ApiObjectType} (h : t ≠ .untyped) (n : Nat) (d : Domain) :
    utNewDA t n d = defaultObject t false n d := ite_eq_right h

/-- A new default TCB is no idle TCB. -/
theorem utNewDA_tcbA {t : ApiObjectType} {n : Nat} {d : Domain} {x : Tcb} (h : utNewDA t n d = .tcb x) :
    x = defaultTcb d := by
  unfold utNewDA at h
  split_ifs at h with g
  cases t with
  | untyped => exact absurd rfl g
  | tcbObject => exact (KernelObject.tcb.inj h).symm
  | capTableObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | notificationObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | schedContextObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | replyObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | archObject o => exact Fl4SpecA64.KernelObject.noConfusion h

/-- A new default SC is the default SC, and its type the SC type. -/
theorem utNewDA_scA {t : ApiObjectType} {n : Nat} {d : Domain} {y : SchedContext} {k : Nat}
    (h : utNewDA t n d = .schedContext y k) : t = .schedContextObject ∧ y = defaultSchedContext := by
  unfold utNewDA at h
  split_ifs at h with g
  cases t with
  | untyped => exact absurd rfl g
  | schedContextObject => exact ⟨rfl, (KernelObject.schedContext.inj h).1.symm⟩
  | capTableObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | notificationObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | tcbObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | replyObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | archObject o => exact Fl4SpecA64.KernelObject.noConfusion h

/-- A new default notification is bound to no SC. -/
theorem utNewDA_ntfnA {t : ApiObjectType} {n : Nat} {d : Domain} {y : Fl4SpecA64.Notification}
    (h : utNewDA t n d = .notification y) : y = defaultNotification := by
  unfold utNewDA at h
  split_ifs at h with g
  cases t with
  | untyped => exact absurd rfl g
  | notificationObject => exact (KernelObject.notification.inj h).symm
  | capTableObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | endpointObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | schedContextObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | tcbObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | replyObject => exact Fl4SpecA64.KernelObject.noConfusion h
  | archObject o => exact Fl4SpecA64.KernelObject.noConfusion h

/-- A null spec cap relates to a null FL4 cap only. -/
theorem utCapRel_nullA {c : capability.Cap} (h : CapRelA c .nullCap) : c = .Null := by
  have w := h.1
  rcases h.2.eq_or_pt with e | ⟨_, _, _, e⟩
  · cases c <;> first | rfl | (simp [CapWfA] at w; done) | (simp [absCapA] at e; done)
  · exact Fl4SpecA64.Cap.noConfusion e

/-- The bases of the new objects of type number `k`. -/
def UtOfTyA (k : Nat) (nt us aligned : U64) (win : Nat) : Set U64 :=
  {q | nt.val = k ∧ q ∈ utBasesA aligned (zA nt.val us) win}

variable (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
include J

/-- **No word the endpoint or notification relation reads is a TCB's buffer slot.** -/
theorem utRt_sbOffA {b : U64} (h : EFoot Z.T E Rp Bf b ∨ NFoot N Z.T b) :
    ∀ t ∈ Z.T, b ≠ sbWordA t ∧ b ≠ wa (sbWordA t) 8#u64 := by
  intro t ht
  have tf : ∀ u ∈ Z.T, u.val + 4096 ≤ 2 ^ 64 := fun u hu => (ut_tcbThA J hu).2
  have sbv : (sbWordA t).val = t.val + 64 := by
    rw [← bufSlot_eqA]
    exact slotAddrA_valN (by have := tf t ht; omega)
  have sbv8 : (wa (sbWordA t) 8#u64).val = t.val + 72 := by
    rw [wa_valP, sbv, show (8#u64 : U64).val = 8 from rfl]
    exact Nat.mod_eq_of_lt (by have := tf t ht; omega)
  suffices g : b.val < t.val + 64 ∨ t.val + 80 ≤ b.val by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> (rw [e] at g; omega)
  -- two TCBs are apart
  have apart : ∀ u ∈ Z.T, u ≠ t → u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := fun u hu ne => by
    have := J.j.1.place.apart u t .tcb .tcb (ut_tcbThA J hu).1 (ut_tcbThA J ht).1 ne
    simpa [ObjKindA.size] using this
  have field : ∀ u ∈ Z.T, ∀ k : Nat, b.val = u.val + k → 256 ≤ k → k + 8 ≤ 4096 →
      b.val < t.val + 64 ∨ t.val + 80 ≤ b.val := by
    intro u hu k e h1 h2
    by_cases eu : u = t
    · subst eu; right; omega
    · rcases apart u hu eu with g | g <;> omega
  have fieldK : ∀ u ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val + 8 ≤ 4096 → b = wa u K →
      b.val < t.val + 64 ∨ t.val + 80 ≤ b.val := by
    intro u hu K h1 h2 e
    refine field u hu K.val ?_ h1 h2
    rw [e, wa_valP]
    exact Nat.mod_eq_of_lt (by have := tf u hu; omega)
  rcases h with h | h
  · rcases h with ⟨e, he, hv⟩ | ⟨r, hr, hv⟩ | ⟨u, hu, hv⟩ | hv
    · rcases J.iplaced.e.et e he t ht with g | g <;> omega
    · rcases J.iplaced.e.rt r hr t ht with g | g <;> omega
    · rcases hv with ⟨h1, h2⟩ | h2
      · have : b.val - u.val + u.val = b.val := Nat.sub_add_cancel h1
        refine field u hu (b.val - u.val) (by omega) ?_ ?_ <;> (unfold TOffN at h2; omega)
      · rcases h2 with h2 | h2
        · exact field u hu 3496 h2 (by omega) (by omega)
        · exact field u hu 3504 h2 (by omega) (by omega)
    · rcases J.iplaced.e.bt b hv t ht with g | g <;> omega
  · rcases h with ⟨c, hc, h1, h2⟩ | ⟨u, hu, e⟩
    · rcases J.iplaced.n.disj c hc t ht with g | g <;> omega
    · rcases e with e | e | e | e | e | e
      · rw [stA_eq] at e; exact fieldK u hu _ (by simp) (by simp) e
      · rw [tBlockA_eq] at e; exact fieldK u hu _ (by simp) (by simp) e
      · rw [badgeRegA_eq] at e; exact fieldK u hu _ (by simp) (by simp) e
      · rw [prioA_eq'] at e; exact fieldK u hu _ (by simp) (by simp) e
      · have ta : TcbAddr u := J.sq.tcbs u (by rw [J.tcbs]; exact hu)
        refine field u hu 3496 ?_ (by omega) (by omega)
        rw [e, nextA_val ta]; rfl
      · have ta : TcbAddr u := J.sq.tcbs u (by rw [J.tcbs]; exact hu)
        refine field u hu 3504 ?_ (by omega) (by omega)
        rw [e, prevA_val ta]; rfl

variable (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
  (W : UtWinZA nt aligned (zA nt.val us) win.val)
  (h1 : p.val + fi.val ≤ aligned.val)
  (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
  (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
  (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))

include hx hc W h1 h2

/-- The new objects are no objects of the old typed heap. -/
theorem utRt_ipcFreeA : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := by
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  rintro q ⟨-, -, -, j, hj, rfl⟩
  by_contra h
  exact utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨_, h, rfl⟩) ⟨j, hj, rfl⟩

/-- A new object's address is free in the spec. -/
theorem utRt_ipcSpecFreeA {q : U64} (hq : q ∈ utBasesA aligned (zA nt.val us) win.val) :
    σ.kheap (specPtr q) = none := by
  obtain ⟨j, hj, rfl⟩ := hq
  have v := utRt_newValA W hj
  exact J.specFree.heap _ ⟨x, hx, p, sb, fi, false, hc, trivial, by omega, by omega⟩

include Ec

/-- A word of a new object of a kind writing nothing is zero. -/
theorem utRt_newZeroA (wk : ¬ WKA nt) {j : Nat} (hj : j < win.val) (h3 : 3 ≤ (zA nt.val us).val) {b : U64}
    {o : Nat} (o8 : o % 8 = 0) (ob : o + 8 ≤ 2 ^ (zA nt.val us).val)
    (e : b.val = (bjA aligned (zA nt.val us) j).val + o) : L.mem s' b = 0#u64 := by
  have _ := hx
  have _ := hc
  have _ := h1
  have _ := h2
  have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1'
  have fit := W.fit
  have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
    have := Nat.two_pow_pos (zA nt.val us).val
    omega)
  have al : (bjA aligned (zA nt.val us) j).val % 8 = 0 := by
    have d8 : 8 ∣ 2 ^ (zA nt.val us).val := Nat.pow_dvd_pow 2 h3
    have da : 8 ∣ aligned.val := d8.trans (Nat.dvd_of_mod_eq_zero W.al)
    rw [ev]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add da (Dvd.dvd.mul_left d8 j))
  refine Ec.zero rfl wk b ?_ (by omega) (by omega)
  show _ % 8 = 0
  omega

omit Ec in
/-- The value of a word at a fixed offset of a new object. -/
theorem utRt_newWordA {j : Nat} (hj : j < win.val) (K : U64) {k : Nat} (ek : K.val = k)
    (hk : k < 2 ^ (zA nt.val us).val) :
    (wa (bjA aligned (zA nt.val us) j) K).val = (bjA aligned (zA nt.val us) j).val + k := by
  have _ := hx
  have _ := hc
  have _ := h1
  have _ := h2
  have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1'
  have fit := W.fit
  have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
    have := Nat.two_pow_pos (zA nt.val us).val
    omega)
  rw [wa_valP, ek]
  exact Nat.mod_eq_of_lt (by omega)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned dest off win : U64} {G' : MdbGhostA} {Tn0 Cn0 Vn0 : Set U64}

set_option maxHeartbeats 4000000 in
/-- **The IPC bundle of a RAM creation without a reset** (module docstring). -/
theorem utRt_ipcInA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    -- the new TCBs' words
    (WT : nt.val = 1 → WinT st s' aligned (zA nt.val us) win.val)
    (Rg : nt.val = 1 → UtTcbRegW st aligned (zA nt.val us) win.val s')
    -- the spec body
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {srcSlot : CslotPtr} (hxc : cslotAddrA srcSlot = x)
    (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) ∧ d.2.length ≠ 0)
    (hdstA : ∀ j < win.val, ∃ d ∈ slots, djA dest off j = cslotAddrA d)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ).1)
    -- the core post
    (K : JAtZAX (L := L) AR (utRtZA Z G' nt us aligned win.val Tn0 Cn0 Vn0) s' a' r.2
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)))
    -- record edit #5
    (nodeHi : ∀ i : Fl4SpecA64.Irq, 5376 ≤ i.toNat → σ.interruptIrqNode i = irqNodeOfA (L.ksb s) i) :
    UtAsmIpcInA st Z (utRtThA Z.th false nt us aligned win.val) H H' N E Rp Bf
      (UtOfTyA 3 nt us aligned win.val) (UtOfTyA 2 nt us aligned win.val) (UtOfTyA 6 nt us aligned win.val)
      (UtOfTyA 1 nt us aligned win.val) (UtOfTyA 5 nt us aligned win.val) (UtNewA false nt us aligned win.val)
      s s' σ r.2 m (utRtMA m (UtOfTyA 1 nt us aligned win.val))
      (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain) := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t ↔
      UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA htt hus]
    rfl
  have thOff : ∀ q k, Z.th q = some k → ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := fun q k hq =>
    utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨q, by rw [hq]; simp, rfl⟩)
  have specFree : ∀ q, UtNewSpA aligned (zA nt.val us) win.val q → σ.kheap q = none := by
    rintro q ⟨j, hj, rfl⟩
    exact utRt_ipcSpecFreeA J hx hc W h1 h2 ⟨j, hj, rfl⟩
  have newTh : ∀ k j, j < win.val → nt.val = k → k ≠ 0 → k ≠ 5 ∧ k ≠ 8 ∧ k ≠ 11 ∧ k ≠ 13 ∧ k ≠ 14 →
      UtNewA false nt us aligned win.val (bjA aligned (zA nt.val us) j) := fun k j hj e k0 k5 =>
    ⟨rfl, by omega, by omega, j, hj, rfl⟩
  -- the spec outcome
  obtain ⟨qS, eqS, hqS⟩ := hsrcS
  obtain ⟨csS, hkS, hSwf, hsS⟩ := J.j.1.st.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, hrelS⟩ := hsS srcSlot.2 rfl
  have eS : ∃ bb ii : Nat, capS = .untypedCap false (specPtr p) bb ii := by
    have ea : slotAddrA (specPtr qS) (Fl4SpecA64.ofBl srcSlot.2) = x := by rw [← hxc]; unfold cslotAddrA; rw [eqS]
    rw [ea, capAtA_eq, hc] at hrelS
    exact ⟨_, _, (show absCapA (.Untyped p sb fi false) = capS from hrelS.2).symm⟩
  obtain ⟨bS, iS, eS⟩ := eS
  have hdc : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro d hd
    obtain ⟨q, eq, hq, -⟩ := hdst d hd
    obtain ⟨cs, hk, -⟩ := J.j.1.st.cnode q _ hq
    rw [eq, memA]
    exact ⟨⟨_, cs, hk⟩, thOff q _ hq⟩
  have hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    rw [eqS, memA]
    exact thOff qS _ hqS
  have O0 := utRtBody_newObjA hr hkS hcapS hSa hdc (fun q hq _ => specFree q ((memA q).1 hq))
  have O : UtNewObjA σ r.2 (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain) :=
    { fresh := fun q g => O0.fresh q ⟨g.1, (memA q).2 g.2⟩
      new := fun q g => by
        rw [utNewDA_ne g.1]
        exact O0.new q ⟨g.1, (memA q).2 g.2⟩
      keep := O0.keep
      back := fun q ko h ne => (O0.back q ko h ne).imp id fun g => by
        rw [utNewDA_ne g.1.1]
        exact ⟨⟨g.1.1, (memA q).1 g.1.2⟩, g.2⟩
      glob := O0.glob
      um := O0.um }
  -- a new object of the spec heap
  have newObj : t ≠ .untyped → ∀ j, j < win.val →
      r.2.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ.curDomain) := by
    intro g j hj
    exact O0.new _ ⟨g, (memA _).2 ⟨j, hj, rfl⟩⟩
  have tyOf : ∀ k, nt.val = k → objTypeOfA k = some t := fun k e => e ▸ htt
  -- the words the relation reads are kept
  have rdK : ∀ b : U64, Aligned b → UtRdBA st Z N E Rp Bf b →
      (∀ u ∈ Z.T, b ≠ sbWordA u ∧ b ≠ wa (sbWordA u) 8#u64) → L.mem s' b = L.mem s b :=
    fun b al h g => utRt_rdKeptA J hx hc h1 h2 w al (Or.inl ⟨h, g⟩)
  have footE : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := fun b al h =>
    rdK b al (Or.inl h) (utRt_sbOffA J (Or.inl h))
  have footN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := fun b al h =>
    rdK b al (Or.inr (Or.inl h)) (utRt_sbOffA J (Or.inr h))
  have tf : ∀ u ∈ Z.T, u.val + 4096 ≤ 2 ^ 64 := fun u hu => (ut_tcbThA J hu).2
  have sbv : ∀ u ∈ Z.T, (sbWordA u).val = u.val + 64 := by
    intro u hu
    rw [← bufSlot_eqA]
    exact slotAddrA_valN (by have := tf u hu; omega)
  -- a word of an old object away from every buffer slot is kept
  have keptW : ∀ b : U64, Aligned b → UtRdBA st Z N E Rp Bf b →
      (∀ u ∈ Z.T, b.val < u.val + 64 ∨ u.val + 80 ≤ b.val) → L.mem s' b = L.mem s b := by
    intro b al h g
    refine rdK b al h (fun u hu => ?_)
    have v := sbv u hu
    have v8 : (wa (sbWordA u) 8#u64).val = u.val + 72 := by
      rw [wa_valP, v, show (8#u64 : U64).val = 8 from rfl]
      exact Nat.mod_eq_of_lt (by have := tf u hu; omega)
    have g' := g u hu
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> (rw [e] at g'; omega)
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
      UtRdBA st Z N E Rp Bf (wa u K) → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K k1 k2 k8 g
    have fu := tf u hu
    have v : (wa u K).val = u.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa u K) := by
      have := J.j.1.place.align u _ (ut_tcbThA J hu).1
      simp only [ObjKindA.size] at this
      show _ % 8 = 0
      omega
    refine keptW _ al g (fun t' ht' => ?_)
    by_cases e : u = t'
    · subst e; right; omega
    · have := J.j.1.place.apart u t' .tcb .tcb (ut_tcbThA J hu).1 (ut_tcbThA J ht').1 e
      simp only [ObjKindA.size] at this
      rcases this with q | q <;> omega
  have linkW : ∀ rp ∈ Rp, ∀ K : U64, K = 8#u64 ∨ K = 16#u64 →
      (wa rp K = rNextA rp ∨ wa rp K = rPrevA rp) → L.mem s' (wa rp K) = L.mem s (wa rp K) := by
    intro rp hrp K hK hw
    have R := J.iplaced.e.rep rp hrp
    have K8 : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have v : (wa rp K).val = rp.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa rp K) := by show _ % 8 = 0; omega
    refine keptW _ al (Or.inr (Or.inr (Or.inl ⟨rp, hrp, hw⟩))) (fun u hu => ?_)
    rcases J.iplaced.e.rt rp hrp u hu with g | g <;> omega
  -- the buffer slot's cap is kept
  have sbSlot : ∀ u ∈ Z.T, IsSlotA Z.th (sbWordA u) := fun u hu =>
    ⟨u, Or.inr ⟨(ut_tcbThA J hu).1, 2, by simp [tcbSlotsA], (bufSlot_eqA u).symm⟩⟩
  have sbCap : ∀ u ∈ Z.T, capA st s' (sbWordA u) = capA st s (sbWordA u) := by
    intro u hu
    refine Ec.keep _ (hsub _ (sbSlot u hu)) ?_ ?_
    · rw [← hxc]
      exact utRt_sbNeCnA J.j.1.place (ut_tcbThA J hu).1 eqS hqS
    · intro j hj
      obtain ⟨d, hd, ed⟩ := hdstA j hj
      obtain ⟨q, eq, hq, -⟩ := hdst d hd
      rw [ed]
      exact utRt_sbNeCnA J.j.1.place (ut_tcbThA J hu).1 eq hq
  -- the new words are zero
  have zA2 : nt.val = 2 → (zA nt.val us).val = 4 := fun h => by rw [zA_valA nt us hn hus, h]; rfl
  have zA3 : nt.val = 3 → (zA nt.val us).val = 6 := fun h => by rw [zA_valA nt us hn hus, h]; rfl
  have zA6 : nt.val = 6 → (zA nt.val us).val = 5 := fun h => by rw [zA_valA nt us hn hus, h]; rfl
  have zw : ¬ WKA nt → ∀ j, j < win.val → 3 ≤ (zA nt.val us).val → ∀ (K : U64) (k : Nat), K.val = k →
      k % 8 = 0 → k + 8 ≤ 2 ^ (zA nt.val us).val → L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := by
    intro wk j hj h3 K k ek k8 kb
    exact utRt_newZeroA J hx hc W h1 h2 Ec wk hj h3 k8 kb (utRt_newWordA J hx hc W h1 h2 hj K ek (by omega))
  have nk : ∀ k, nt.val = k → k ≠ 1 → k ≠ 12 → k ≠ 14 → ¬ WKA nt := fun k e a b c => by
    unfold WKA
    omega
  have newN : ∀ rr ∈ UtOfTyA 3 nt us aligned win.val, r.2.kheap (specPtr rr) = some (.notification defaultNotification) ∧
      L.mem s' (epHeadA rr) = 0#u64 ∧ L.mem s' (epTSA rr) = 0#u64 ∧ L.mem s' (nBoundA rr) = 0#u64 ∧
      L.mem s' (nScA rr) = 0#u64 := by
    rintro rr ⟨e3, j, hj, rfl⟩
    have z := zA3 e3
    have et : t = .notificationObject := by
      have h := tyOf 3 e3
      simp [objTypeOfA, eq_comm] at h
      exact h
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    have wk := nk 3 e3 (by omega) (by omega) (by omega)
    have zz : ∀ (K : U64) (k : Nat), K.val = k → k % 8 = 0 → k + 8 ≤ 64 →
        L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := fun K k ek k8 kb =>
      zw wk j hj (by omega) K k ek k8 (by rw [z]; omega)
    refine ⟨o, ?_, ?_, ?_, ?_⟩
    · rw [Notif.epHeadA_eq]; exact zz _ 0 rfl (by omega) (by omega)
    · rw [Notif.epTSA_eq]; exact zz _ 8 rfl (by omega) (by omega)
    · rw [nBoundA_eq]; exact zz _ 24 rfl (by omega) (by omega)
    · rw [nScA_eq]; exact zz _ 32 rfl (by omega) (by omega)
  have newE : ∀ e ∈ UtOfTyA 2 nt us aligned win.val, r.2.kheap (specPtr e) = some (.endpoint defaultEp) ∧
      L.mem s' (epHeadA e) = 0#u64 ∧ L.mem s' (epTSA e) = 0#u64 := by
    rintro rr ⟨e2, j, hj, rfl⟩
    have z := zA2 e2
    have et : t = .endpointObject := by
      have h := tyOf 2 e2
      simp [objTypeOfA, eq_comm] at h
      exact h
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    have wk := nk 2 e2 (by omega) (by omega) (by omega)
    have zz : ∀ (K : U64) (k : Nat), K.val = k → k % 8 = 0 → k + 8 ≤ 16 →
        L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := fun K k ek k8 kb =>
      zw wk j hj (by omega) K k ek k8 (by rw [z]; omega)
    refine ⟨o, ?_, ?_⟩
    · rw [Notif.epHeadA_eq]; exact zz _ 0 rfl (by omega) (by omega)
    · rw [Notif.epTSA_eq]; exact zz _ 8 rfl (by omega) (by omega)
  have newR : ∀ rr ∈ UtOfTyA 6 nt us aligned win.val, r.2.kheap (specPtr rr) = some (.reply defaultReply) ∧
      L.mem s' (Endp.rTcbA rr) = 0#u64 ∧ L.mem s' (rNextA rr) = 0#u64 ∧ L.mem s' (rPrevA rr) = 0#u64 := by
    rintro rr ⟨e6, j, hj, rfl⟩
    have z := zA6 e6
    have et : t = .replyObject := by
      have h := tyOf 6 e6
      simp [objTypeOfA, eq_comm] at h
      exact h
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    have wk := nk 6 e6 (by omega) (by omega) (by omega)
    have zz : ∀ (K : U64) (k : Nat), K.val = k → k % 8 = 0 → k + 8 ≤ 32 →
        L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := fun K k ek k8 kb =>
      zw wk j hj (by omega) K k ek k8 (by rw [z]; omega)
    refine ⟨o, ?_, ?_, ?_⟩
    · have e0 : Endp.rTcbA (bjA aligned (zA nt.val us) j) = wa (bjA aligned (zA nt.val us) j) 0#u64 := by
        unfold Endp.rTcbA layout.reply.TCB; rfl
      rw [e0]; exact zz _ 0 rfl (by omega) (by omega)
    · have e0 : rNextA (bjA aligned (zA nt.val us) j) = wa (bjA aligned (zA nt.val us) j) 16#u64 := by
        unfold rNextA layout.reply.NEXT; rfl
      rw [e0]; exact zz _ 16 rfl (by omega) (by omega)
    · have e0 : rPrevA (bjA aligned (zA nt.val us) j) = wa (bjA aligned (zA nt.val us) j) 8#u64 := by
        unfold rPrevA layout.reply.PREV; rfl
      rw [e0]; exact zz _ 8 rfl (by omega) (by omega)
  -- the new TCBs
  have newT : ∀ tt ∈ UtOfTyA 1 nt us aligned win.val, ∃ y, r.2.kheap (specPtr tt) = some (.tcb y) ∧
      TcbRelE (Rp ∪ UtOfTyA 6 nt us aligned win.val) (L.mem s') tt y ∧ TcbRel1 (L.mem s') tt y ∧
      y.tcbMcpriority = 0 ∧ L.mem s' (mcpA tt) = 0#u64 ∧ y.tcbYieldTo = none ∧ L.mem s' (yieldA tt) = 0#u64 ∧
      y.tcbIpcframe = .nullCap ∧ y.tcbIpcBuffer = 0 ∧ L.mem s' (flagsA tt) = 0#u64 ∧ y.tcbFlags = ∅ := by
    rintro tt ⟨e1, j, hj, rfl⟩
    have et : t = .tcbObject := by
      have h := tyOf 1 e1
      simp [objTypeOfA, eq_comm] at h
      exact h
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    have ez : (zA nt.val us).val = 12 := by rw [e1]; exact zA_1 us
    have wz : ∀ (K : U64) (k : Nat), K.val = k → k < 4096 → k % 8 = 0 → ¬ TcbInitK k →
        L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := by
      intro K k ek hk k8 ni
      have wv := utRt_newWordA J hx hc W h1 h2 hj K ek (by rw [ez]; omega)
      have bv := utRt_newValA W hj
      have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1'
      have fit := W.fit
      have ev : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
        have := Nat.two_pow_pos (zA nt.val us).val
        omega)
      have al : aligned.val % 4096 = 0 := by
        have g := W.al
        rwa [ez] at g
      rw [ez] at h1' ev
      have X : (2 : Nat) ^ 12 = 4096 := by norm_num
      rw [X] at h1' ev
      have hal : Aligned (wa (bjA aligned (zA nt.val us) j) K) := by
        show _ % 8 = 0
        rw [wv, ev]
        omega
      have h2' : aligned.val + win.val * 2 ^ (zA nt.val us).val = aligned.val + win.val * 4096 := by rw [ez]; norm_num
      rcases WT e1 _ hal (by rw [wv, ev]; omega) (by rw [wv, ev, h2']; omega) with g | ⟨i, -, K', hK, e⟩
      · exact g
      · rw [wv, ev, ez, X] at e
        have hK4 : K' < 4096 := hK.2
        have : K' = k := by omega
        exact absurd (this ▸ hK) ni
    have hst : L.mem s' (stA (bjA aligned (zA nt.val us) j)) = 0#u64 := by
      rw [stA_eq]; exact wz _ 3328 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
    have hprio : L.mem s' (prioA (bjA aligned (zA nt.val us) j)) = 0#u64 := by
      rw [prioA_eq']; exact wz _ 3448 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
    have hfault : L.mem s' (tFaultA (bjA aligned (zA nt.val us) j)) = 0#u64 :=
      wz 3376#u64 3376 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
    have hbound : L.mem s' (tBoundA (bjA aligned (zA nt.val us) j)) = 0#u64 :=
      wz 3368#u64 3368 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
    have regs : UtRegsA (L.mem s') (bjA aligned (zA nt.val us) j) := Rg e1 j hj
    have hbadge : L.mem s' (badgeRegA (bjA aligned (zA nt.val us) j)) = 0#u64 := by
      have e0 : badgeRegA (bjA aligned (zA nt.val us) j) = Endp.regA (bjA aligned (zA nt.val us) j) (regIdxA .x0) := by
        unfold badgeRegA Endp.regA regIdxA layout.reg.BADGE layout.reg.X0; rfl
      rw [e0, regs .x0]
      exact ite_eq_right (by decide)
    exact ⟨_, o, ut_tcbRelA _ _ _ _ hst regs hprio hfault hbound, ut_tcbNtfnRelA _ _ _ hst hbadge hprio,
      rfl, wz 3440#u64 3440 rfl (by omega) (by omega) (by unfold TcbInitK; omega), rfl,
      wz 3472#u64 3472 rfl (by omega) (by omega) (by unfold TcbInitK; omega), rfl, rfl,
      wz 3456#u64 3456 rfl (by omega) (by omega) (by unfold TcbInitK; omega), rfl⟩
  have newTslot : ∀ tt ∈ UtOfTyA 1 nt us aligned win.val,
      capAtA (L.mem s') (slotAddrA (specPtr tt) (BitVec.ofNat 64 2)) = .Null := by
    rintro tt htt1
    obtain ⟨y, o, -, -, -, -, -, -, e8, -⟩ := newT tt htt1
    obtain ⟨e1, j, hj, rfl⟩ := htt1
    have th : utRtThA Z.th false nt us aligned win.val (bjA aligned (zA nt.val us) j) = some .tcb := by
      rw [utRtTh_newA (newTh 1 j hj e1 (by omega) (by omega))]
      unfold utKindA
      rw [ite_eq_left e1]
    obtain ⟨y', o', sl⟩ := K.1.st.tcb _ th
    rw [o] at o'
    obtain rfl : y = y' := KernelObject.tcb.inj (Option.some.inj o')
    obtain ⟨ac, e, rel⟩ := sl 2 (by simp [tcbSlotsA])
    have ec : tcbCnodeMap y (tcbCnodeIndex 2) = some y.tcbIpcframe := by
      unfold tcbCnodeMap
      simp [Function.update_apply, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
    rw [ec, e8] at e
    rw [← Option.some.inj e] at rel
    exact utCapRel_nullA rel
  -- the new SCs
  have idleC : specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC)) = m.idleScOf m.curCore := by
    rw [J.j.1.sch.core]
    exact (J.j.1.sch.idleScOf _ J.j.1.sch.cpuCs).symm
  have scOffOld : ∀ c ∈ Z.C, ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr c) := by
    intro c hcc
    have hcs : c ∈ H.scs := by rw [J.scs]; exact hcc
    exact utRt_objOffA Cl W rfl rfl (JointObjectA.of_sc hcs) (Nat.two_pow_pos _)
  have newC : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, ∃ k, r.2.kheap (scNameA m c) = some (.schedContext defaultSchedContext k) := by
    rintro c ⟨e5, j, hj, rfl⟩
    have ne : specPtr (bjA aligned (zA nt.val us) j) ≠ m.idleScOf m.curCore := fun e => by
      have ic := J.j.1.idleC _ J.j.1.sch.cpuCs
      refine scOffOld _ ic ⟨j, hj, ?_⟩
      rw [idleC, e]
    have en : scNameA m (bjA aligned (zA nt.val us) j) = specPtr (bjA aligned (zA nt.val us) j) := ite_eq_right ne
    have et : t = .schedContextObject := (objTypeOfA_some htt us.val).2.2.2.2.2.2 e5
    have o := newObj (by rw [et]; simp) j hj
    rw [et] at o
    exact ⟨_, by rw [en]; exact o⟩
  have newRfresh : ∀ rr ∈ UtOfTyA 6 nt us aligned win.val, rr ∉ Rp := by
    rintro rr ⟨e6, j, hj, rfl⟩ g
    have := J.ipcPlace.reply _ g
    rw [thFree _ (newTh 6 j hj e6 (by omega) (by omega))] at this
    cases this
  have newCfresh : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, c ∉ Z.C := by
    rintro c ⟨-, j, hj, rfl⟩ g
    exact scOffOld _ g ⟨j, hj, rfl⟩
  have irq : SpecIrqA r.2 := by
    refine utRtBody_irqA hr hkS J.sinv.irqN (d0 := false) (sbS := bS) (i0 := iS) (by rw [← eS]; exact hcapS) hSwf
      hSa hdc rfl (fun _ i mem => ?_) (fun i hi d hd e => ?_)
    · rw [memA] at mem
      by_cases hi : i.toNat < 5376
      · obtain ⟨i64, ei⟩ : ∃ i64 : U64, i64.val = i.toNat :=
          ⟨⟨BitVec.ofNat 64 i.toNat⟩, by rw [irqU_val]⟩
        have hnode := J.j.1.irq.node i64 (by omega)
        have e13 : BitVec.ofNat 13 i64.val = i := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, ei]
          exact Nat.mod_eq_of_lt i.isLt
        rw [e13] at hnode
        rw [hnode] at mem
        exact thOff _ _ (J.j.1.place.irq i64 (by omega)) mem
      · rw [nodeHi i (by omega)] at mem
        unfold irqNodeOfA at mem
        obtain ⟨j, hj, e⟩ := mem
        have fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64 := J.sys.ent.ksw
        have lt : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 8192 := by rw [irqU_val]; exact irqU_lt i
        have v := irqSlotA_val13 (kb := L.ksb s) (i := ⟨BitVec.ofNat 64 i.toNat⟩) fit lt
        rw [irqU_val] at v
        have eq : irqSlotA (L.ksb s) ⟨BitVec.ofNat 64 i.toNat⟩ = bjA aligned (zA nt.val us) j := ut_specPtr_injA e
        rw [eq] at v
        have bv := utRt_newValA W hj
        have ltk := irqU_lt i
        have := Cl.ks
        omega
    · obtain ⟨q, eq, hq, ne⟩ := hdst d hd
      obtain ⟨i64, ei⟩ : ∃ i64 : U64, i64.val = i.toNat :=
        ⟨⟨BitVec.ofNat 64 i.toNat⟩, by rw [irqU_val]⟩
      have lt : i64.val < 5376 := by rw [ei]; exact hi
      have hnode := J.j.1.irq.node i64 lt
      have e13 : BitVec.ofNat 13 i64.val = i := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ei]
        exact Nat.mod_eq_of_lt i.isLt
      rw [e13] at hnode
      rw [eq, hnode] at e
      have := J.j.1.place.irq i64 lt
      rw [← ut_specPtr_injA e, hq] at this
      exact ne (ObjKindA.cnode.inj (Option.some.inj this))
  exact
    { spec := O
      grow :=
        { old := fun q k h => utRtTh_growA thFree h
          fresh := thFree
          newN := fun q ⟨e, j, hj, eq⟩ => by
            subst eq
            have g := newTh 3 j hj e (by omega) (by omega)
            exact ⟨g, (utRtTh_ipcA g).1 e⟩
          newE := fun q ⟨e, j, hj, eq⟩ => by
            subst eq
            have g := newTh 2 j hj e (by omega) (by omega)
            exact ⟨g, (utRtTh_ipcA g).2.1 e⟩
          newR := fun q ⟨e, j, hj, eq⟩ => by
            subst eq
            have g := newTh 6 j hj e (by omega) (by omega)
            exact ⟨g, (utRtTh_ipcA g).2.2 e⟩
          newT := fun q ⟨e, j, hj, eq⟩ => by
            subst eq
            have g := newTh 1 j hj e (by omega) (by omega)
            refine ⟨g, ?_⟩
            rw [utRtTh_newA g]
            unfold utKindA
            rw [ite_eq_left e]
          oldT := fun q h => (ut_tcbThA J h).1 }
      place := w.1 ▸ K.1.place
      footE := footE
      footN := footN
      newN := newN
      newE := newE
      newR := newR
      newT := newT
      newTslot := newTslot
      newC := newC
      newRfresh := newRfresh
      newCfresh := newCfresh
      oldReply := fun rr h => by
        obtain ⟨y, e, -⟩ := J.ep.reply rr h
        exact ⟨y, e⟩
      link := fun rr h => by
        have e16 : rNextA rr = wa rr 16#u64 := by unfold rNextA layout.reply.NEXT; rfl
        have e8 : rPrevA rr = wa rr 8#u64 := by unfold rPrevA layout.reply.PREV; rfl
        rw [e16, e8]
        exact ⟨linkW rr h _ (Or.inr rfl) (Or.inl e16.symm), linkW rr h _ (Or.inl rfl) (Or.inr e8.symm)⟩
      mcpW := fun u h => ⟨tcbW u h 3440#u64 (by simp) (by simp) (by simp)
        (Or.inr (Or.inr (Or.inr ⟨u, h, Or.inl rfl⟩))), tcbW u h 3456#u64 (by simp) (by simp) (by simp)
        (Or.inr (Or.inr (Or.inr ⟨u, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)))⟩
      yieldW := fun u h => tcbW u h 3472#u64 (by simp) (by simp) (by simp)
        (Or.inr (Or.inr (Or.inr ⟨u, h, Or.inr (Or.inl rfl)⟩)))
      bufW := fun u h => ⟨tcbW u h 3512#u64 (by simp) (by simp) (by simp)
        (Or.inr (Or.inr (Or.inr ⟨u, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))), sbCap u h⟩
      bufSlot := fun u h => by
        rw [bufSlot_eqA, capAtA_eq, capAtA_eq]
        exact sbCap u h
      scOld := fun c h => by
        obtain ⟨y, k, e, -⟩ := J.j.1.sch.sc c h
        exact ⟨y, k, e⟩
      optSc := fun q => utRtMA_optSc m _ q
      scName := fun _ => rfl
      curCore := rfl
      idleThreadOf := rfl
      idleScOf := rfl
      affinity := fun q c h => by
        unfold utRtMA at h
        simp only at h
        split_ifs at h
        · exact Or.inr (Option.some.inj h).symm
        · exact Or.inl h
      newTcbState := fun y e => by
        rw [utNewDA_tcbA e]
        exact fun h => by cases h
      newTcbFault := fun y e => by
        rw [utNewDA_tcbA e]
        rfl
      newScInactive := fun y k e => by
        rw [(utNewDA_scA e).2]
        rfl
      newScNoRep := fun y k e => by
        rw [(utNewDA_scA e).2]
        rfl
      newScName := fun q g y k e => by
        obtain ⟨-, j, hj, rfl⟩ := g
        have et := (utNewDA_scA e).1
        have e5 : nt.val = 5 := by
          rw [et] at htt
          revert htt
          unfold objTypeOfA archDataToObjType
          intro htt
          interval_cases hv : nt.val <;> simp at htt <;> rfl
        have ne : specPtr (bjA aligned (zA nt.val us) j) ≠ m.idleScOf m.curCore := fun e => by
          have ic := J.j.1.idleC _ J.j.1.sch.cpuCs
          refine scOffOld _ ic ⟨j, hj, ?_⟩
          rw [idleC, e]
        exact ⟨_, ⟨e5, j, hj, rfl⟩, (ite_eq_right ne).symm⟩
      irq := irq
      heapN := fun q h => (hex q _ h).imp id fun ⟨j, hj, e, k⟩ => ⟨by
        revert k
        unfold newKind
        split_ifs <;> simp <;> omega, j, hj, e⟩
      heapE := fun q h => (hex q _ h).imp id fun ⟨j, hj, e, k⟩ => ⟨by
        revert k
        unfold newKind
        split_ifs <;> simp <;> omega, j, hj, e⟩
      heapR := fun q h => (hex q _ h).imp id fun ⟨j, hj, e, k⟩ => ⟨by
        revert k
        unfold newKind
        split_ifs <;> simp <;> omega, j, hj, e⟩ }

end

end

end Fl4ProofsA64.P3
