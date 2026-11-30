/-
P1 (aarch64, gen 111): **`EptSlot` — every TCB's `SLOT_EPT` (slot 5) holds `Null` or an `Ept` cap** (Architect ruling of
2026-11-29 09:26Z, item 2), as MdbLiveC's `SysL` field `ep`. It mirrors MdbBufH's `BufHold` (slot 2) and x86's
`EptCore.eslot`; l4v `tcb_cap_valid` for that slot (`tcb_cap_cases`).

* **`EptS T`** (the TCBs' slot 5, `slotIdx t 5`), **`EptCap`** (`Null` or `Ept`), **`EptSlot st H OS s`**.
* **Placement**: **`omega_notEptS`** (`HeapOK.disj`: an `Ω` word lies in a non-TCB object, `t + 160` in TCB `t`),
  **`tcb_notEptS`** (a TCB base is `2^12`-aligned), **`tcb_slot_notEptS`** (TCB slot `i ≠ 5`), **`CnOP.slot_notEptS`**,
  **`CnOP.zbase_notEptS`** (MdbBufH's `CnOP`: a CNode cap's slots are `Ω` words, a `Zombie`'s base an `Ω` word or a TCB).
* **Steps** (MdbBufH's shapes at `W = (· ∉ EptS)`): **`EptSlot.map`**, **`cdt.move_cap.eptS`**,
  **`cdt.insert_with_cap.eptS`** (a full-`Untyped` source is off `EptS` by `EptSlot` itself), **`cdt.swap.eptS`**,
  **`lookup_op_inE`** / **`lookup_tgt_inE`**, **`cnode.decode.cnode_ept`** (MdbUZS's `cnodeQW`; CNode ops address only
  CNode slots), **`obj.Slot.set_cap.eptZ`**.
* **The deletion loop**: **`LoopME.eptM`** adds `EptSlot` to a `LoopME` field whose invariant gives `MdbS` and
  `BufInv`, with the conjunct **`ZrE`** (the `Zombie`'s slot off `EptS`): `fin` (QueueZombieQ's `finXQG` `OKA`, the
  remainder's object by MdbBufH's `finXQ_obj`), `setz` / `setd`, `swap` (the `Zombie`'s holder off `EptS` by `EptSlot`,
  its base by `CnOP.zbase_notEptS`), `pre`, `emp`.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbFrOff
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Ω Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The fact -/

/-- **The TCBs' `SLOT_EPT` slots** (slot index 5, arch/aarch64/layout.rs). -/
def EptS (T : Set U64) : Set U64 := {x | ∃ t ∈ T, slotIdx t 5#u64 = x}

/-- **A `SLOT_EPT` cap**: `Null` or an `Ept` cap. -/
def EptCap (c : capability.Cap) : Prop := c = .Null ∨ ∃ p l m ad v, c = .Ept p l m ad v

/-- **Every `SLOT_EPT` slot of `OS` holds an `EptCap`** (module docstring). -/
def EptSlot (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ x ∈ OS, x ∈ EptS H.tcbs → EptCap (capA st s x)

theorem EptCap.null : EptCap .Null := Or.inl rfl

theorem EptSlot.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : EptSlot st H OS s :=
  fun y hy _ => by rw [h y hy]; exact EptCap.null

/-- **`EptSlot` along a cap map**: every `OS` slot keeps its cap, is nulled, or is off `EptS`. -/
theorem EptSlot.map {s s' : S} (h : EptSlot st H OS s)
    (hc : ∀ y ∈ OS, capA st s' y = .Null ∨ capA st s' y = capA st s y ∨ y ∉ EptS H.tcbs) : EptSlot st H OS s' := by
  intro y hy hE
  rcases hc y hy with e | e | hb
  · rw [e]; exact EptCap.null
  · rw [e]; exact h y hy hE
  · exact absurd hE hb

/-- A slot holding a cap that is no `EptCap` is off `EptS`. -/
theorem EptSlot.notE {s : S} (h : EptSlot st H OS s) {x : U64} (hx : x ∈ OS) (hn : ¬ EptCap (capA st s x)) :
    x ∉ EptS H.tcbs := fun hE => hn (h x hx hE)

theorem eptCap_cnode {p r g b : U64} : ¬ EptCap (.CNode p r g b) := by
  rintro (h | ⟨_, _, _, _, _, h⟩) <;> cases h

theorem eptCap_thread {p : U64} : ¬ EptCap (.Thread p) := by
  rintro (h | ⟨_, _, _, _, _, h⟩) <;> cases h

theorem eptCap_zombie {p t n : U64} : ¬ EptCap (.Zombie p t n) := by
  rintro (h | ⟨_, _, _, _, _, h⟩) <;> cases h

theorem eptCap_ut {p b i : U64} {d : Bool} : ¬ EptCap (.Untyped p b i d) := by
  rintro (h | ⟨_, _, _, _, _, h⟩) <;> cases h

/-! ## Placement -/

theorem slotIdx_valm (t i : U64) (hi : i.val < 7) : (slotIdx t i).val = (t.val + i.val * 32) % 2 ^ 64 := by
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]

/-- **An `Ω` word is no `SLOT_EPT` slot** (MdbBufH's `omega_notBufS` at offset 160). -/
theorem omega_notEptS (hH : HeapOK H) {w : U64} (hw : w ∈ H.omega) : w ∉ EptS H.tcbs := by
  rintro ⟨t, ht, e⟩
  obtain ⟨-, q, k, hq, hk, hin⟩ := hw
  have ht' : H t = some .tcb := ht
  by_cases hqt : q = t
  · subst hqt
    rw [ht'] at hq
    cases hq
    rcases hk with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  have hf := hH.fits t .tcb ht'
  have hd := hH.disj t .tcb q k ht' hq (Ne.symm hqt)
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf hd
  have ev : w.val = (t.val + 160) % 2 ^ 64 := by
    rw [← e, slotIdx_valm t 5#u64 (by simp)]; rfl
  rw [Nat.mod_eq_of_lt (by omega)] at ev
  obtain ⟨h1, h2⟩ := hin
  omega

/-- **A TCB base is no `SLOT_EPT` slot** (both `2^12`-aligned). -/
theorem tcb_notEptS (hH : HeapOK H) {p : U64} (hp : p ∈ H.tcbs) : p ∉ EptS H.tcbs := by
  rintro ⟨t, ht, e⟩
  have a1 := hH.align p .tcb hp
  have a2 := hH.align t .tcb ht
  have ev : (t.val + 160) % 2 ^ 64 = p.val := by
    rw [← e, slotIdx_valm t 5#u64 (by simp)]; rfl
  simp only [HKind.bits] at a1 a2
  omega

/-- **A TCB slot other than slot 5 is no `SLOT_EPT` slot** (TCBs `2^12`-aligned and disjoint). -/
theorem tcb_slot_notEptS (hH : HeapOK H) {p i : U64} (hp : p ∈ H.tcbs) (hi : i.val < 7) (hi5 : i.val ≠ 5) :
    slotIdx p i ∉ EptS H.tcbs := by
  rintro ⟨t, ht, e⟩
  have a1 := hH.align p .tcb hp
  have a2 := hH.align t .tcb ht
  have hp' : H p = some .tcb := hp
  have ht' : H t = some .tcb := ht
  have hf := hH.fits p .tcb hp'
  have hf' := hH.fits t .tcb ht'
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf hf'
  have ev := congrArg UScalar.val e
  rw [slotIdx_valm t 5#u64 (by simp), slotIdx_valm p i hi] at ev
  simp only [HKind.bits] at a1 a2
  have e5 : (5#u64 : U64).val = 5 := rfl
  rw [e5, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ev
  omega

theorem CnOP.slot_notEptS (hH : HeapOK H) {p r g b : U64} (h : CnOP H (.CNode p r g b)) {i : U64}
    (hi : i.val < 2 ^ (r.val % 64)) : slotIdx p i ∉ EptS H.tcbs :=
  omega_notEptS hH (CnOP.slot_omega hH h hi)

theorem CnOP.zbase_notEptS (hH : HeapOK H) {p t n : U64} (h : CnOP H (.Zombie p t n)) : p ∉ EptS H.tcbs := by
  rcases h.2 p t n rfl with h' | h'
  · exact omega_notEptS hH h'
  · exact tcb_notEptS hH h'

/-! ## The CNode-operation steps -/

theorem cdt.move_cap.eptS (hO : OSOK T Ω Sg OS) : MvStepW st OS (fun y => y ∉ EptS H.tcbs) (EptSlot st H OS) := by
  intro a nc x y hyW hma hq hx hy hxy hyc hw _ _ _ _
  obtain ⟨pp, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self a) hx hy hxy hyc hw pp nn) ?_
  rintro s' ⟨-, -, ed, es, ek⟩
  refine hq.map fun z hz => ?_
  by_cases a1 : z = y
  · subst a1; exact Or.inr (Or.inr hyW)
  · by_cases a2 : z = x
    · subst a2; rw [es]; exact Or.inl rfl
    · exact Or.inr (Or.inl (ek z hz a2 a1))

theorem cdt.insert_with_cap.eptS (hO : OSOK T Ω Sg OS) :
    InsStepW st OS (fun y => y ∉ EptS H.tcbs) (EptSlot st H OS) := by
  intro a nc sc x y hyW hma hq hx hy hxy hyc hsc hsc0 hw _ _ _ _ _ _
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.lrF hO (LR.self a) hx hy hxy hyc hsc hsc0 hw nn)
    (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn)) ?_
  rintro s' ⟨⟨-, -, ed, -, -, ek, -⟩, hU⟩
  refine hq.map fun z hz => ?_
  by_cases a1 : z = y
  · subst a1; exact Or.inr (Or.inr hyW)
  · by_cases a2 : z = x
    · subst a2
      rcases hU.1 with e | ⟨p, b, i, e0, i1, es, e1, -⟩
      · exact Or.inr (Or.inl (e.trans hsc.symm))
      · exact Or.inr (Or.inr (hq.notE hz (by rw [hsc, es]; exact eptCap_ut)))
    · exact Or.inr (Or.inl (ek z hz a2 a1))

theorem cdt.swap.eptS (hO : OSOK T Ω Sg OS) : SwStepW st OS (fun y => y ∉ EptS H.tcbs) (EptSlot st H OS) := by
  intro a c1 c2 x1 x2 h1W h2W hma hq hx1 hx2 hne hs1 hs2 hw1 hw2 _ _ _ _ _ _
  obtain ⟨p1, n1⟩ := hma.lnk hO hx1
  obtain ⟨p2, n2⟩ := hma.lnk hO hx2
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self a) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨-, -, e1, e2, ek⟩
  refine hq.map fun y hy => ?_
  by_cases a1 : y = x1
  · subst a1; exact Or.inr (Or.inr h1W)
  · by_cases a2 : y = x2
    · subst a2; exact Or.inr (Or.inr h2W)
    · exact Or.inr (Or.inl (ek y hy a1 a2))

set_option maxHeartbeats 1000000 in
/-- **The CNode operations' lookup returns a slot of `OS` off `EptS`** (MdbBufH's `lookup_op_inB`). -/
theorem lookup_op_inE (hH : HeapOK H) {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hC : CnOmega st H OS s)
    (b0 : Bool) (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (i d : U64) :
    cspace.lookup_slot_for_cnode_op st s b0 c i d ⦃ r => ∀ x, r = .Ok x → x ∈ OS ∧ x ∉ EptS H.tcbs ⦄ :=
  WP.spec_mono (lookup_op_cov hT b0 c hc hh i d) fun r hr x e => by
    obtain ⟨hx, z, hz, p, r', g, b, hcz, j, hj, rfl⟩ := hr x e
    exact ⟨hx, CnOP.slot_notEptS hH (by rw [← hcz]; exact hC z hz) hj⟩

set_option maxHeartbeats 1000000 in
/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `EptSlot`** (MdbUZS's `cnodeQW` at
`W = (· ∉ EptS)`), from a held `RootOK` root (MdbBufH's `cnode_buf`). -/
theorem cnode.decode.cnode_ept {A : Type _} {ar : machine.Arch A} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hC : CnOmega st H OS s) (hE : EptSlot st H OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hh : Held st OS s c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => EptSlot st H OS s' ⦄ :=
  cnode.decode.cnodeQW hO hW q hT hm hE (fun _ k _ => hE.map fun y hy => Or.inr (Or.inl (k.capA hy)))
    (cdt.move_cap.eptS hO) (cdt.insert_with_cap.eptS hO) (cdt.swap.eptS hO) a hl c hx
    (lookup_op_inE hH hT hC false c hc hh)
    fun e0 he hn i d => lookup_op_inE hH hT hC true _ (RootOK.of_slot hT (hx e0 he hn) (capA_eq s e0))
      ⟨e0, hx e0 he hn, rfl⟩ i d

/-! ## The deletion loop -/

/-- **A `Zombie` write at a slot off `EptS` keeps `EptSlot`.** -/
theorem obj.Slot.set_cap.eptZ (hO : OSOK T Ω Sg OS) {s : S} {x p t n : U64} (hx : x ∈ OS) (h : EptSlot st H OS s)
    (hz : x ∉ EptS H.tcbs) : obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => EptSlot st H OS s' ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  refine h.map fun y hy => ?_
  by_cases e : y = x
  · subst e; exact Or.inr (Or.inr hz)
  · exact Or.inr (Or.inl (capA_wr2_other hO hx hy e))

section fld
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The deletion's `Zombie` slot is off `EptS`.** -/
def ZrE (H : Heap) (x : U64) : Prop := x ∉ EptS H.tcbs

/-- `ZrE` from the finalised cap's object (`ObjPtr`: a CNode, Thread or Zombie cap). -/
theorem ZrE.of_obj {s : S} (hE : EptSlot st H OS s) {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (hc : obj.Slot.cap st x s = ok c) {p : U64} (ho : ObjPtr c p) : ZrE H x := by
  have e : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  refine hE.notE hx ?_
  rw [e]
  rcases ho with ⟨r, g, b, rfl⟩ | rfl | ⟨t, n, rfl⟩
  · exact eptCap_cnode
  · exact eptCap_thread
  · exact eptCap_zombie

set_option maxHeartbeats 1000000 in
/-- **`EptSlot` added to a `LoopME` field whose invariant gives `MdbS` and `BufInv`** (module docstring). -/
theorem LoopME.eptM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0))
    (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbS st OS s) (hMB : ∀ s, M s → BufInv st H OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) (fun s x p t n => Zr s x p t n ∧ ZrE H x) Em
      (fun s => M s ∧ EptSlot st H OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (WP.spec_and (finXQG hP hO hA hV hR hK hTy hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f)
      (finXQ_obj hP hO hA hV hK hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f)))
    fun _ ⟨⟨m1, z1, e1⟩, ⟨_, _, k, _⟩, ho⟩ =>
      ⟨⟨m1, m.2.map fun y hy => by
          rcases k y hy with e | ⟨-, e⟩
          · exact Or.inr (Or.inl (okinj ((capA_eq _ y).symm.trans (e.trans (capA_eq s y)))))
          · exact Or.inl (okinj ((capA_eq _ y).symm.trans e))⟩,
        fun p t n h' => ⟨z1 p t n h', ZrE.of_obj m.2 hx hc (ho p t n h')⟩, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz := WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1)
    (obj.Slot.set_cap.eptZ hO hx m.2 hz.2)
  setd s x p t n hC m hx hp hz he hn := WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn)
    (obj.Slot.set_cap.eptZ hO hx m.2 (m.2.notE hx (by
      rw [okinj ((capA_eq s x).symm.trans hz)]; exact eptCap_zombie)))
  swap s p y hC m hp hy hne hz := by
    obtain ⟨t, n, hz', hn⟩ := hz
    have hzy : capA st s y = .Zombie p t n := okinj ((capA_eq s y).symm.trans hz')
    have hyE : y ∉ EptS H.tcbs := m.2.notE (hDO hy) (by rw [hzy]; exact eptCap_zombie)
    have hpE : p ∉ EptS H.tcbs := CnOP.zbase_notEptS hH (by rw [← hzy]; exact (hMB s m.1 y (hDO hy)).1)
    refine WP.spec_and (hM.swap s p y hC m.1 hp hy hne ⟨t, n, hz', hn⟩)
      (WP.spec_mono (cdt.cap_swap_for_delete.capx hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy))
        fun s' ⟨_, _, ek⟩ => m.2.map fun z hz => ?_)
    by_cases a1 : z = p
    · subst a1; exact Or.inr (Or.inr hpE)
    · by_cases a2 : z = y
      · subst a2; exact Or.inr (Or.inr hyE)
      · exact Or.inr (Or.inl (ek z hz a1 a2))
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW)))
    fun r ⟨h1, ⟨_, k, _⟩⟩ => ⟨h1, m.2.map fun y hy => Or.inr (Or.inl (k.capA hy))⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1) hx hcl)) fun r ⟨h1, h2⟩ => ⟨h1, m.2.map fun y hy => by
      by_cases ex : y = x
      · rw [ex]; exact Or.inl h2.2
      · exact Or.inr (Or.inl (h2.1 y hy ex))⟩

end fld

end ST
end R
end W7

end

end Fl4ProofsA64.P1
