/-
P3 (AArch64, Stage 6 `dev`, D2): **`utCreate_recDevA`** -- the creation of a device Untyped / frame retype without a
reset, with the whole record after it, relation level, from the creation start (after the caller's restart write).
It is `utCreate_recA` at `dev = true`, minus what a device retype does not do (no TCB, VCPU or `HighVSpace`: `hVP`,
`hKt`, `hK0`, `hkw` are not needed; no new typed-heap object, no new slot, no new IPC / scheduler object: `Z` changes
only in its CDT ghost `G` (`utDevZA`), `H`, `OS`, `U`, `Ac` and the multi-core view `m` are kept).

The two stages of `P3/UtDevSpecA`: `JStage3A.of_devNewA` (the slot writes, at the spec state `σ1` before the data
pages) and `JStage3A.of_dpGrowA` (the new device data pages).

No named premise beyond those of `utCreate_recA`. New module.
-/
import Fl4ProofsA64.P3.UtDevRecA
import Fl4ProofsA64.P3.UtDevKeepA
import Fl4ProofsA64.P3.CnSlotSbA
import Fl4ProofsA64.P3.Stage3CapBufA
import Fl4ProofsA64.P3.Stage3Rec5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The sets after a device creation**: the ghost chains grow, nothing else. -/
abbrev utDevZA (Z : XSetsA) (slot dest off win : U64) : XSetsA :=
  { Z with G := ⟨utGA slot (djA dest off) Z.G.chains win.val, utPA slot (djA dest off) Z.G.par win.val⟩ }

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 : S} {a : A} {σ2 : State Unit} {m : McState}

/-- **The heap after a device creation is the heap before.** -/
theorem utEnd_heapDevA {H0 H1 H' : Heap} {Cs OS0 OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H0 Cs OS0 s0 slot p sb true H1 H' OS1 s1 s' lo hi aligned nt us dest off win) : H' = H1 := by
  funext q
  cases hq : H' q with
  | none =>
    cases hh : H1 q with
    | none => rfl
    | some k => rw [U.grow q k hh] at hq; cases hq
  | some k =>
    rcases U.ex q k hq with h | ⟨h, -⟩
    · exact h.symm
    · cases h

/-- **A device Untyped's window is clear of the record's objects, nodes and state block.** -/
theorem utDev_winClrA {Z : XSetsA} {s : S} {ia ie : Nat} {x p sb fi : U64} {lo hi : Nat}
    (D : DevUtOffA st Z H OS ia ie s) (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi true)
    (h1 : p.val ≤ lo) (h2 : hi ≤ p.val + 2 ^ sb.val) : UtClrA st Z H s lo hi := by
  have r := D.ks x hx p sb fi hc
  refine ⟨fun q bytes hj => ?_, fun c hc' => ?_, ?_⟩
  · rcases D.obj x hx p sb fi hc q bytes hj with g | g <;> omega
  · rcases r.1 c hc' with g | g <;> omega
  · rcases r.2 with g | g <;> omega

/-- `StateRelA` before the new data pages: the typed heap's objects are off the new addresses. -/
theorem DpGrowA.stateRelA {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (G : DpGrowA σ σ' P d)
    {th : TypedHeapA} {mem : U64 → U64} (hth : ∀ p, th p ≠ none → ¬ P (specPtr p)) (h : StateRelA th mem σ') :
    StateRelA th mem σ where
  cnode := fun p r hp => by
    obtain ⟨cs, e, w, r'⟩ := h.cnode p r hp
    exact ⟨cs, by rw [← G.off _ (hth p (by rw [hp]; simp))]; exact e, w, r'⟩
  tcb := fun t ht => by
    obtain ⟨x, e, r'⟩ := h.tcb t ht
    exact ⟨x, by rw [← G.off _ (hth t (by rw [ht]; simp))]; exact e, r'⟩

theorem CdtRelA.ofEqA {S : Type} {st : machine.Store S} [L : LawfulStore st] {th : TypedHeapA} {s : S}
    {σ σ' : State Unit} {G : MdbGhostA} (h : CdtRelA st th s σ G) (hc : σ'.cdt = σ.cdt)
    (ho : σ'.isOriginalCap = σ.isOriginalCap) : CdtRelA st th s σ' G where
  tree := h.tree
  cdt := fun sl hs => by rw [hc]; exact h.cdt sl hs
  cdt_slot := fun sl q e => h.cdt_slot sl q (by rw [← hc]; exact e)
  orig := fun sl hs => by rw [ho]; exact h.orig sl hs
  par_slot := h.par_slot
  prev := h.prev

/-- `SpecIrqA` before the new data pages. -/
theorem DpGrowA.specIrqA {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (G : DpGrowA σ σ' P d)
    (hn : ∀ i : Irq, ¬ P (σ'.interruptIrqNode i)) (h : SpecIrqA σ') : SpecIrqA σ := by
  have eN : σ'.interruptIrqNode = σ.interruptIrqNode := G.glob.irqN
  have hct : ∀ i n, capTableAt n (σ.interruptIrqNode i) σ ↔ capTableAt n (σ'.interruptIrqNode i) σ' := fun i n => by
    have e1 := G.off (σ.interruptIrqNode i) (by rw [← eN]; exact hn i)
    unfold capTableAt
    rw [eN, e1]
  refine ⟨⟨⟨fun i j hi hj e => h.node.1.1 i j hi hj (by rw [eN]; exact e),
    fun irq hirq => (hct irq 0).2 (h.node.1.2 irq hirq)⟩,
    fun irq hirq n hc => h.node.2 irq hirq n ((hct irq n).1 hc)⟩,
    fun irq hi o b a ho hb => ?_, fun p o b a ho hb => ?_⟩
  · exact h.slot irq hi o b a (by rw [eN]; exact G.keep ho) hb
  · rw [← eN]; exact h.ref p o b a (G.keep ho) hb

theorem SchedSameA.ofSlotA {σ σ1 : State Unit} (HS : SpecSlotA σ σ1)
    (hk : ∀ q, (∀ r cs, σ.kheap q ≠ some (.cnode r cs)) → σ1.kheap q = σ.kheap q) : SchedSameA σ σ1 where
  kh := fun p ko hs => by
    have nc : ∀ r cs, ko ≠ .cnode r cs := by
      rcases hs with ⟨x, rfl⟩ | ⟨y, k, rfl⟩ <;> intro _ _ e <;> cases e
    constructor
    · intro h
      by_cases hc : ∃ r cs, σ.kheap p = some (.cnode r cs)
      · obtain ⟨r, cs, e⟩ := hc
        rcases HS.kh p with e' | ⟨r', cs0, cs', e1, e2⟩ | ⟨x, x', e1, e2, -⟩
        · rw [e', e] at h; exact absurd (Option.some.inj h).symm (nc r cs)
        · rw [e2] at h; exact absurd (Option.some.inj h).symm (nc r' cs')
        · rw [e] at e1; cases e1
      · rw [← hk p (fun r cs e => hc ⟨r, cs, e⟩)]; exact h
    · intro h
      rw [hk p (fun r cs e => nc r cs (by rw [h] at e; exact (Option.some.inj e)))]
      exact h
  cur := HS.cur
  idle := HS.idle
  csc := HS.csc
  rq := HS.rq
  rls := HS.rls
  time := HS.time
  cons := HS.cons

theorem utInvStA_devA {t : ApiObjectType} (ht : t ≠ .archObject .vcpuObj) (rb : Word) (us : Nat)
    (slots : List CslotPtr) (σ : State Unit) : utInvStA t rb us slots σ = σ := by
  unfold utInvStA utVcInitA
  have k : (fun q => if utVcRetQA t rb us slots q then (σ.kheap q).map utVcObjA else σ.kheap q) = σ.kheap := by
    funext q
    exact if_neg fun g => ht g.1
  rw [k]

theorem utInvVc_devA {t : ApiObjectType} (ht : t ≠ .archObject .vcpuObj) (rb : Word) (us : Nat)
    (slots : List CslotPtr) (σ' : State Unit) : UtInvVcA t rb us slots σ' := by
  intro srcSlot reset base dev σa h
  rw [utInvStA_devA ht]
  unfold fl4InvokeUntypedA64
  refine mem_bindE_okD (a := ()) (s' := σ') h (mem_liftED ?_)
  unfold Fl4Spec.NonDet.when
  rw [ite_eq_right ht]
  exact Set.mem_singleton _

section hoth
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64}

/-- **Every other untyped is off the window, or holds the source's region below its watermark**
(`utRt_hothA` for a device source). -/
theorem utDev_hothA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi true) {lo W : Nat} (h1 : p.val + fi.val ≤ lo)
    (h3 : lo + W ≤ p.val + 2 ^ sb.val) (hne : 0 < W) :
    ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (q.val + 2 ^ b.val ≤ lo ∨ lo + W ≤ q.val) ∨ (q.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ q.val + f.val) := by
  intro u hu ne q b f d e
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have hU := hT.ut
  have R : ∀ z ∈ OS, ∀ p b i d, capA st s z = .Untyped p b i d →
      baseA (capA st s z) = p.val ∧ topA (capA st s z) = p.val + 2 ^ b.val - 1 ∧ p.val + 2 ^ b.val ≤ 2 ^ 64 :=
    fun z hz p b i d h => by
      rw [h]
      exact ut_rangeA (capA_ut_b h) (by
        have := hU.reg z hz (by rw [h]; exact physA_ut _ _ _ _); rwa [h] at this)
  obtain ⟨xb, xt, -⟩ := R x hx p sb fi true hc
  obtain ⟨ub, ut, -⟩ := R u hu q b f d e
  have hb1 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  have hs1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  rcases hU.noov x hx p sb fi true hc u hu (by rw [e]; exact physA_ut _ _ _ _) with g | ⟨-, w⟩
  · unfold DisjRA at g
    rw [ub, ut] at g
    left; omega
  · unfold WithinA at w
    rw [xb, xt, ub, ut] at w
    rcases hU.noov u hu q b f d e x hx (by rw [hc]; exact physA_ut _ _ _ _) with g | ⟨-, w'⟩
    · unfold DisjRA at g
      rw [xb, xt] at g
      right; omega
    · unfold WithinA at w'
      rw [xb, xt, ub, ut] at w'
      have eq : q = p := UScalar.eq_of_val_eq (by omega)
      have eb : b = sb := UScalar.eq_of_val_eq (Nat.pow_right_injective (le_refl 2) (by
        show 2 ^ b.val = 2 ^ sb.val
        omega))
      subst eq eb
      rcases hU.excl x hx u hu (fun c => ne c.symm) _ _ fi f true d hc e with g | g
      · omega
      · right; omega

end hoth

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 : S} {a : A} {σ2 : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The creation of a device retype with the whole record after it** (module docstring). -/
theorem utCreate_recDevA (hA : P0.ArchTotal ar)
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m)
    {p sb fi : U64} {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {sd s0 : S} {σ0 : State Unit} {sl : CslotPtr} {H0 H' : Heap} {OS0 : Set U64}
    (C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi true aligned nt us dest off win)
    (X : UtCtxA st Z.th sd σ0 sl p sb fi true nt us dest off win t rd reset fiv)
    (hcap : capA st sd (cslotAddrA sl) = .Untyped p sb fi true)
    (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (hUe : untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win true ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H0 Z.Cs OS0 s0 (cslotAddrA sl) p sb true H H' OS s2 r.2.1 lo hi aligned nt us dest off
        win ⦄)
    (hb0 : 0 < aligned.val) (hal8 : aligned.val % 8 = 0)
    (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0)
    (hno : ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val)) :
    untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win true ⦃ res =>
      res.1 = .Ok () ∧
      (∃ r, r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val)
        true σ2).1) ∧
      ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val)
        true σ2).1,
        ∀ (H'' : Heap) (Vn U0 Ac0 : Set U64) (lo hi : Nat) (extra : Aeneas.Std.Array obj.Slot 3#usize) (s : S),
          S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie (cslotAddrA sl) p sb fi true extra H H'' OS s2 res.2.1 lo hi aligned nt us
            dest off win →
          ArmQIVAt st H Z.Cs OS ia ie s H'' (OS ∪ NewSl true nt us aligned win) Vn res.2.1 →
          HeapKsOff H'' (L.ksb s) →
          (∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
            UtJ7SplitA st Z Z'' (OS ∪ NewSl true nt us aligned win) s res.2.1 (cslotAddrA sl) p sb nt us aligned
              win.val →
              J7A st (J7R2A st ar nA) Z'' H'' (OS ∪ NewSl true nt us aligned win) res.2.1 σ'' m'') →
          UtInvVcA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2 ∧
          UtKeepA σ2 (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) ∧
          ∃ Ac', JStage3A st AR (utDevZA Z (cslotAddrA sl) dest off win) H OS U Ac' Pp Tb Lv ia ie N Ep Rp Bf stack κ n
            (J5A st) (J7A st (J7R2A st ar nA)) res.2.1 res.2.2
            (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) m ⦄ := by
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J2.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s2 y = .Null := J2.j5.2.2
  have hsO : cslotAddrA sl ∈ OS := C.src
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi true := C.cap
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := J2.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s2 = ok true :=
    J2.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hc2]; rfl)
  have hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s2 (cslotAddrA sl) = true :=
    okinj ((slot_rev_eqA s2 (cslotAddrA sl)).symm.trans hrv)
  have hrev' : revA (L.mem s2) (cslotAddrA sl) = true := revA_of_revocableA hrv
  obtain ⟨hdev, hal, hfi, h1, h2, hinj, hcan, -⟩ := id C.ar
  have hus : us.val < 64 := X.size.1
  have hn15 : nt.val < 15 := C.hn
  have hty : t = .untyped ∨ isFrameType t = true := (X.device rfl).symm
  have hnt := utDev_ntA hn15 X.ty (X.device rfl)
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by rcases hnt with h | h | h | h <;> omega
  have hsc5 : nt.val = 5 → 7 ≤ us.val := fun h5 => by rcases hnt with h | h | h | h <;> omega
  have a2 : AR a Z.hw := J2.j.1.ar
  obtain ⟨hdst, hdstA⟩ := utDevCtx_dstLenA X
  have hlen := utWindow_lengthA dest rd off.val win.val
  have W := utWinZ_decA hn15 hus C.hz hpf hal2
  have Cl : UtClrA st Z H s2 aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utDev_winClrA J2.devUtOff hsO hc2 (by omega) h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := fun j hj => by
    obtain ⟨g1, g2⟩ := utDev_regA hpf h1 h2 hj
    have := Nat.two_pow_pos (zA nt.val us).val
    exact utRet_anchorA (st := st) J2.idleAnchor hsO hc2 (by omega) (by omega)
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length
      us.val t ↔ UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA X.ty hus]; rfl
  have thOff : ∀ q k, Z.th q = some k → ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := fun q k hq =>
    utRt_relOffA (m := m) J2 Cl W rfl rfl anchor (Or.inl ⟨q, by rw [hq]; simp, rfl⟩)
  obtain ⟨qS, eqS, hqS⟩ := hsrc
  obtain ⟨csS, hkS, hwfS, hsS⟩ := J2.j.1.st.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, hrelS⟩ := hsS sl.2 rfl
  have eS : ∃ bb ii : Nat, capS = .untypedCap true (specPtr p) bb ii := by
    have ea : slotAddrA (specPtr qS) (Fl4SpecA64.ofBl sl.2) = cslotAddrA sl := by unfold cslotAddrA; rw [eqS]
    rw [ea, capAtA_eq, hc2] at hrelS
    exact ⟨_, _, (show absCapA (.Untyped p sb fi true) = capS from hrelS.2).symm⟩
  obtain ⟨bS, iS, eS⟩ := eS
  have hfreeA : ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length
      us.val t, t ≠ .untyped → σ2.kheap q = none := by
    intro q hq _
    rw [memA] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    obtain ⟨g1, g2⟩ := utDev_regA hpf h1 h2 hj
    have := Nat.two_pow_pos (zA nt.val us).val
    exact J2.specFree.heap _ ⟨cslotAddrA sl, hsO, p, sb, fi, true, hc2, trivial, g1, by omega⟩
  have hdc : ∀ d ∈ windowSlotsA dest rd off.val win.val, (∃ sz cn, σ2.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length us.val t := by
    intro d hd
    obtain ⟨q, eq, hq, -⟩ := hdst d hd
    obtain ⟨cs, hk, -⟩ := J2.j.1.st.cnode q _ hq
    rw [eq, memA]
    exact ⟨⟨_, cs, hk⟩, thOff q _ hq⟩
  have hSa : sl.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length
      us.val t := by
    rw [eqS, memA]
    exact thOff qS _ hqS
  have hex : ∃ r, r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val)
      true σ2).1 := by
    have ok : ∀ d : CslotPtr, (∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length)) → UtSlotOkA σ2 d := by
      rintro d ⟨q, e, hq⟩
      obtain ⟨cs, hk, hwf, -⟩ := J2.j.1.st.cnode q _ hq
      exact ⟨cs, by rw [e]; exact hk, hwf⟩
    exact utRtBody_exA (ok _ ⟨qS, eqS, hqS⟩) (fun d hd => ok _ (by
      obtain ⟨q, e, hq, -⟩ := hdst d hd
      exact ⟨q, e, hq⟩)) (fun _ q hq => hfreeA q hq ‹_›)
  have hrel : ∀ q, (t ≠ .untyped ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t) → ¬ RelPA Z m q := fun q hq hr =>
    utRt_relOffA (m := m) J2 Cl W rfl rfl anchor hr ((memA q).1 hq.2)
  have hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us true)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val true) := fun j hj =>
    utNewCap_relA X.ty _ us true hus hc47 hsc5 (hno j hj)
  have eth : utRtThA Z.th true nt us aligned win.val = Z.th := utRtThA_devA _ _ _ _ _
  have J2' : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m := J2
  -- the creation
  refine WP.spec_mono (WP.spec_and (WP.spec_and (utRetype_nfiA (ar := ar) hA C a)
    (utRetype_treeCrtA (ar := ar) hA C hTr2 a))
    (WP.spec_and hUe (WP.spec_and (utRetype_frameDevA (ar := ar) hA C hTr2 a)
      (WP.spec_and (utRetype_keepArA (R := fun b => AR b Z.hw) a2 (utRetype_nfiA (ar := ar) hA C a))
        (utRt_j5LoopA hA C hTr2 J2.j5.1.1 J2.j5.1.2.1 hrev a))))) ?_
  rintro res ⟨⟨⟨nfi, hnv, hnc⟩, hok, htree, hr1, hr2⟩, ⟨lo, hi, Ue⟩, w, har, L5, hrevL⟩
  refine ⟨hok, hex, fun r hr H'' Vn U0 Ac0 lo' hi' extra s ER arm ko j7at => ?_⟩
  sorry

end top

end

end

end Fl4ProofsA64.P3