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
import Fl4ProofsA64.P3.Stage3KEntrySchedA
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
    {p sb fi fi1 : U64} {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {sd s0 : S} {σ0 : State Unit} {sl : CslotPtr} {H0 H' : Heap} {OS0 : Set U64}
    (C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi1 true aligned nt us dest off win)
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
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi1 true := C.cap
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
    exact ⟨_, _, (show absCapA (.Untyped p sb fi1 true) = capS from hrelS.2).symm⟩
  obtain ⟨bS, iS, eS⟩ := eS
  have hfreeA : ∀ q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length
      us.val t, t ≠ .untyped → σ2.kheap q = none := by
    intro q hq _
    rw [memA] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    obtain ⟨g1, g2⟩ := utDev_regA hpf h1 h2 hj
    have := Nat.two_pow_pos (zA nt.val us).val
    exact J2.specFree.heap _ ⟨cslotAddrA sl, hsO, p, sb, fi1, true, hc2, trivial, g1, by omega⟩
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
  -- the heap and the slots of the creation's end are the record's
  have hHH : H'' = H := utEnd_heapDevA ER.creation
  have hH' : H' = H := utEnd_heapDevA Ue
  have arm' : ArmQIVAt st H Z.Cs OS ia ie s H OS Vn res.2.1 := by
    rw [hHH, utNewSl_devA, Set.union_empty] at arm; exact arm
  have j7' : ∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
      UtJ7SplitA st Z Z'' OS s res.2.1 (cslotAddrA sl) p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H OS res.2.1 σ'' m'' := by
    intro Z'' σ'' m'' hs
    have := j7at Z'' σ'' m''
    rw [hHH, utNewSl_devA, Set.union_empty] at this
    exact this hs
  -- the spec body
  obtain ⟨-, hCn, hNew, hK, hcdtB, horigB, hcdB⟩ := utRtBody_invA hr hkS hcapS hSa hdc
  obtain ⟨σ1, HS, G1, ms, e1c, e1o, e1d, hkeepNc, hcnBack⟩ :=
    utDevBody_splitA hty hr hkS hwfS hcapS hSa hdc hfreeA
  have hcapS' : csS sl.2 = some (.untypedCap true (specPtr p) bS iS) := by rw [← eS]; exact hcapS
  have hnt' : t ≠ .archObject .vcpuObj := by
    rcases hty with rfl | h
    · simp
    · rintro rfl; simp [isFrameType, archIsFrameType] at h
  -- the sites: `StateRelA` and `CdtRelA` after the writes
  have hnewTh : ∀ j, j < win.val → Z.th (bjA aligned (zA nt.val us) j) = none := fun j hj => by
    cases h : Z.th (bjA aligned (zA nt.val us) j) with
    | none => rfl
    | some k => exact absurd ⟨j, hj, rfl⟩ (thOff _ k h)
  have hr0 : r ∈ (utRtBodyA ⟨sl.1, sl.2⟩ (specPtr p) (specPtr aligned) t us.val
      (windowSlotsA dest rd off.val win.val) true σ2).1 := hr
  obtain ⟨hSr, hCr⟩ := utSite_relsA (σ := σ2) (σ0 := σ0) Ue X hcap ⟨qS, eqS, hqS⟩ hc2 hnv hnc
    (ksb := L.ksb s2) (by rw [eth]; exact J2.j.1.place) J2.j.1.place hsub hnul J2.j.1.st J2.j.1.cdt hr0 hnewTh hal8
    hc47 hnewRel hrev' htree hr1 hr2 (fun x hx hx' => by rw [eth] at hx'; exact absurd hx' hx)
  rw [eth] at hSr hCr
  have hthP : ∀ p0, Z.th p0 ≠ none → ¬ (t ≠ .untyped ∧ specPtr p0 ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t) := fun p0 hp0 hq => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hp0
    exact thOff p0 k hk ((memA _).1 hq.2)
  have hst1 : StateRelA Z.th (L.mem res.2.1) σ1 := G1.stateRelA hthP hSr
  have hcdt1r : CdtRelA st Z.th res.2.1 σ1 ⟨utGA (cslotAddrA sl) (djA dest off) Z.G.chains win.val,
      utPA (cslotAddrA sl) (djA dest off) Z.G.par win.val⟩ := hCr.ofEqA e1c e1o
  -- the footprint
  have hoff := footN_offA J2.toJEntA
  have hal := FootNA.aligned J2.j.1 (bxi_nodes J2.sys.ent.bxi) J2.scAl J2.ap.vcAl
  have wC : WritesIn st s2 res.2.1 (W7.CapW H.tcbs {b | InOS OS b} ∅) :=
    w.mono fun b hb => Or.inr ⟨hb, Set.notMem_empty b⟩
  have hInOff : ∀ b, InOS OS b → ¬ FootNA (L := L) Z s2 b := fun b hb hf => hoff b hf (Or.inr ⟨hb, Set.notMem_empty b⟩)
  -- the caps
  have F : CapsFromDevA st OS s2 res.2.1 :=
    utDevCaps_fromA Ue hc2 hnc (by omega) hsO h1 h2 hpf C.dn hnt hus hn15
  have frBase : FrBaseApartA st OS res.2.1 := utEnd_frBaseA Ue J2.frBase hTr2.ut hc2 h1 hrevL
  have hcapOk : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem res.2.1) y) := by
    intro y hy
    rcases utEnd_capsA Ue (y := y) with ⟨-, nfi', e⟩ | ⟨j, hj, -, e⟩ | ⟨-, -, k⟩
    · show CapObjOkA Z (capA st res.2.1 y)
      rw [e]
      simp [CapObjOkA, CapValidA]
    · show CapObjOkA Z (capA st res.2.1 y)
      rw [e]
      rcases hnt with h | h | h | h <;> rw [h] <;>
        simp [CapObjOkA, CapValidA, newCapA]
    · have := J2.j.capObj hy
      show CapObjOkA Z (capA st res.2.1 y)
      rw [k (hsub y hy)]
      exact this
  have hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s2) (L.mem res.2.1) := PtClosedA.of_cap fun y hy => by
    rcases utEnd_capsA Ue (y := y) with ⟨-, nfi', e⟩ | ⟨j, hj, -, e⟩ | ⟨-, -, k⟩
    · right
      show NoVsCapA (capA st res.2.1 y)
      rw [e]
      exact And.intro (fun _ _ _ _ h => by cases h) (NoRootKindA.untyped _ _ _ _)
    · right
      show NoVsCapA (capA st res.2.1 y)
      rw [e]
      rcases hnt with h | h | h | h <;> rw [h] <;>
        exact And.intro (fun _ _ _ _ h => by simp [newCapA] at h) (NoRootKindA.of_ne (fun _ _ _ h => by simp [newCapA] at h)
          (fun _ _ _ _ h => by simp [newCapA] at h) (fun _ _ _ h => by simp [newCapA] at h))
    · left
      show capA st res.2.1 y = capA st s2 y
      exact k (hsub y hy)
  have J2' : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
      s2 res.2.2 σ2 m := Sched.JStage3A.of_hwA J2 (hw := Z.hw) har
  -- IRQ node facts for `SpecIrqA`
  have haddr : t ≠ .untyped → ∀ i : Irq, σ2.interruptIrqNode i ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t := by
    intro _ i mem
    rw [memA] at mem
    by_cases hi : i.toNat < 5376
    · obtain ⟨i64, ei⟩ : ∃ i64 : U64, i64.val = i.toNat :=
        ⟨⟨BitVec.ofNat 64 i.toNat⟩, by rw [irqU_val]⟩
      have hnode := J2.j.1.irq.node i64 (by omega)
      have e13 : BitVec.ofNat 13 i64.val = i := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ei]
        exact Nat.mod_eq_of_lt i.isLt
      rw [e13] at hnode
      rw [hnode] at mem
      exact thOff _ _ (J2.j.1.place.irq i64 (by omega)) mem
    · rw [J2.j.1.irq.nodeHi i (by omega)] at mem
      try unfold irqNodeOfA at mem
      obtain ⟨j, hj, e⟩ := mem
      have fit : (L.ksb s2).val + ksSizeA ≤ 2 ^ 64 := J2.sys.ent.ksw
      have lt : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 8192 := by rw [irqU_val]; exact irqU_lt i
      have v := irqSlotA_val13 (kb := L.ksb s2) (i := ⟨BitVec.ofNat 64 i.toNat⟩) fit lt
      rw [irqU_val] at v
      have eq : irqSlotA (L.ksb s2) ⟨BitVec.ofNat 64 i.toNat⟩ = bjA aligned (zA nt.val us) j := ut_specPtr_injA e
      rw [eq] at v
      have bv := utRt_newValA W hj
      have ltk := irqU_lt i
      have := Cl.ks
      omega
  have hdstIrq : ∀ irq : Irq, irq.toNat < fl4IrqCount → ∀ d ∈ windowSlotsA dest rd off.val win.val,
      d.1 ≠ σ2.interruptIrqNode irq := by
    intro i hi d hd e
    obtain ⟨q', eq', hq', ne'⟩ := hdst d hd
    obtain ⟨i64, ei⟩ : ∃ i64 : U64, i64.val = i.toNat :=
      ⟨⟨BitVec.ofNat 64 i.toNat⟩, by rw [irqU_val]⟩
    have lt : i64.val < 5376 := by rw [ei]; exact hi
    have hnode := J2.j.1.irq.node i64 lt
    have e13 : BitVec.ofNat 13 i64.val = i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, ei]
      exact Nat.mod_eq_of_lt i.isLt
    rw [e13] at hnode
    rw [eq', hnode] at e
    have := J2.j.1.place.irq i64 lt
    rw [← ut_specPtr_injA e, hq'] at this
    exact ne' (ObjKindA.cnode.inj (Option.some.inj this))
  have hI0 : SpecIrqA r.2 := utRtBody_irqA hr hkS J2.sinv.irqN (d0 := true) (sbS := bS) (i0 := iS) hcapS' hwfS hSa hdc
    rfl haddr hdstIrq
  have hnodeP : ∀ i : Irq, ¬ (t ≠ .untyped ∧ r.2.interruptIrqNode i ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t) := fun i hq => by
    have := (utRtBody_globA hr).irqN
    rw [this] at hq
    exact haddr hq.1 i hq.2
  have hI1 : SpecIrqA σ1 := G1.specIrqA hnodeP hI0
  have sinv1 : SInvXA σ1 m n := J2.sinv.of_spec (SchedSameA.ofSlotA HS hkeepNc) HS.act hI1
  -- the spec side of the slot stage
  have hslotsMem : ∀ x ∈ windowSlotsA dest rd off.val win.val, (∃ sz cn, σ2.kheap x.1 = some (.cnode sz cn)) :=
    fun x hx => (hdc x hx).1
  have hcdt1 : ∀ x y, σ1.cdt x = some y → ∀ sl', sl' = x ∨ sl' = y →
      σ2.kheap sl'.1 ≠ none ∨ ∃ x0 y0, σ2.cdt x0 = some y0 ∧ (sl' = x0 ∨ sl' = y0) := by
    intro x y h sl' hsl
    rw [e1c, hcdtB x] at h
    by_cases hx : x ∈ windowSlotsA dest rd off.val win.val
    · rw [if_pos hx] at h
      have hy := Option.some.inj h
      subst hy
      rcases hsl with e | e
      · obtain ⟨sz, cn, k⟩ := hslotsMem x hx
        exact Or.inl (by rw [e, k]; simp)
      · exact Or.inl (by rw [e, hkS]; simp)
    · rw [if_neg hx] at h
      exact Or.inr ⟨x, y, h, hsl⟩
  have horig1 : ∀ x, σ1.isOriginalCap x = true → σ2.kheap x.1 ≠ none ∨ σ2.isOriginalCap x = true := by
    intro x h
    rw [e1o, horigB x] at h
    by_cases hx : x ∈ windowSlotsA dest rd off.val win.val
    · obtain ⟨sz, cn, k⟩ := hslotsMem x hx
      exact Or.inl (by rw [k]; simp)
    · rw [if_neg hx] at h
      exact Or.inr h
  have origLive1 : ∀ sl', σ1.isOriginalCap sl' = true → AbsSlotA Z.th sl' := by
    intro x h
    rw [e1o, horigB x] at h
    by_cases hx : x ∈ windowSlotsA dest rd off.val win.val
    · obtain ⟨q', eq', hq', -⟩ := hdst x hx
      exact ⟨q', eq', Or.inl hq'⟩
    · rw [if_neg hx] at h
      exact J2.origLive x h
  have hd' : ∀ d ∈ windowSlotsA dest rd off.val win.val, (∃ cn, σ2.kheap d.1 = some (.cnode d.2.length cn) ∧
      wellFormedCnodeN d.2.length cn) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) (windowSlotsA dest rd off.val win.val).length us.val t := by
    intro d hd
    obtain ⟨q', e', hq', -⟩ := hdst d hd
    obtain ⟨cs, hk, wf, -⟩ := J2.j.1.st.cnode q' _ hq'
    refine ⟨⟨cs, by rw [e']; exact hk, wf⟩, ?_⟩
    rw [e', memA]
    exact thOff q' _ hq'
  have hold : ∀ sl', σ2.isOriginalCap sl' = true → sl'.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t := fun sl' h => by
    obtain ⟨q', e', hq' | ⟨hq', -⟩⟩ := J2.origLive sl' h <;> (rw [e', memA]; exact thOff q' _ hq')
  have hlen' : (windowSlotsA dest rd off.val win.val).length ≤ (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
      (windowSlotsA dest rd off.val win.val).length us.val t).length := by
    unfold fl4RetypeAddrs; simp
  have OR := utRtBody_origA hr hkS hwfS hcapS' hSa hd' hold hlen'
  have nullOrig1 : ∀ sl', specCapAtA σ1 sl' = some .nullCap → σ1.isOriginalCap sl' = false := by
    intro sl' h
    cases ho : σ1.isOriginalCap sl' with
    | false => rfl
    | true =>
      exfalso
      have h' := G1.specCapK h
      have ho' : r.2.isOriginalCap sl' = true := by rw [← e1o]; exact ho
      rcases OR sl' ho' with ⟨o2, e⟩ | ⟨-, n⟩ | ⟨o2, -, n⟩
      · rw [e] at h'
        rw [J2.nullOrig sl' h'] at o2
        cases o2
      · exact n h'
      · exact n h'
  have caps := utRtBody_capsNewA (m := m) (n := n) hr hkS hcapS hSa hdc (fun hne o ho => by
    refine ⟨fun c hc' e => ?_, ?_⟩
    · obtain ⟨y, hy, -⟩ := J2.sidle.f3 c hc'
      rw [← e, hfreeA o ho hne] at hy
      cases hy
    · rw [memA] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      exact anchor j hj)
  have hsc1 : ∀ sl' a', specCapAtA σ1 sl' = some a' → (∃ sl0, specCapAtA σ2 sl0 = some a') ∨ NoIdleCapV m n a' := by
    intro sl' a' h
    have h' := G1.specCapK h
    rcases caps sl' with ⟨sl0, e⟩ | e
    · exact Or.inl ⟨sl0, e.symm.trans h'⟩
    · exact Or.inr (e a' h')
  have hvt1 : IdleSlotNewA σ2 σ1 m n := IdleSlotNewA.of_cnodeA J2.sidle fun sl' a' h => by
    by_cases hc : ∃ r' cs, σ2.kheap sl'.1 = some (.cnode r' cs)
    · exact Or.inr hc
    · refine Or.inl ?_
      unfold specCapAtA at h ⊢
      rw [hkeepNc sl'.1 (fun r' cs e => hc ⟨r', cs, e⟩)] at h
      exact h
  have finCov1 : FinCovA Z.th σ1 := utRt_finCovA J2.finCov (th' := Z.th) (fun _ _ h => h)
    (fun q' r' cs e wf => Or.inl (hcnBack q' r' cs e wf)) (fun q' y e => by
      by_cases hc : ∃ r' cs, σ2.kheap q' = some (.cnode r' cs)
      · obtain ⟨r', cs, e'⟩ := hc
        exfalso
        rcases HS.kh q' with e1 | ⟨r'', cs0, cs', e2, e3⟩ | ⟨x, x', e2, e3, -⟩
        · rw [e1, e'] at e; cases e
        · rw [e3] at e; cases e
        · rw [e'] at e2; cases e2
      · exact Or.inl ⟨y, (hkeepNc q' (fun r' cs h => hc ⟨r', cs, h⟩)).symm.trans e⟩)
  -- the concrete side
  have wA : WritesIn st s2 res.2.1 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) :=
    ⟨wC.1, wC.2.1, fun b hb hn => wC.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw J2.sys.ent.os hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J2.sys.ent.bxi) wA hB
  have sbS : ∀ t' ∈ Z.T, sbWordA t' ∈ OS := fun t' ht =>
    J2.j5.2.1 _ ⟨t', Or.inr ⟨(J2.j.1.thT t').2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t').symm⟩⟩
  have hsrcC : ∀ t' ∈ Z.T, sbWordA t' ≠ cslotAddrA sl := fun t' ht =>
    cnSlot_ne_sbA J2.j.1.place eqS hqS ((J2.j.1.thT t').2 ht)
  have sbK : ∀ t' ∈ Z.T, capA st res.2.1 (sbWordA t') = capA st s2 (sbWordA t') := fun t' ht =>
    Ue.E.keep _ (sbS t' ht) (hsrcC t' ht) (fun j hj e => by
      obtain ⟨d, hd, ed⟩ := hdstA j hj
      obtain ⟨q', e1', hq', -⟩ := hdst d hd
      exact cnSlot_ne_sbA J2.j.1.place e1' hq' ((J2.j.1.thT t').2 ht) (by rw [← ed]; exact e))
  have ib : ∀ t' ∈ Z.T, L.mem res.2.1 (ibWordA t') = L.mem s2 (ibWordA t') := fun t' ht =>
    fld t' (by rw [J2.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover1 : BufCover st Z.T Bf res.2.1 σ1 := BufCover.mapA J2.bufCover J2.bufNative J2.j.1.st hst1
    (fun t' ht => (J2.j.1.thT t').2 ht) HS ib (fun t' ht => by rw [sbK t' ht]; exact .refl _)
  have bufNative1 : BufNativeA Z.T (L.mem res.2.1) := BufNativeA.mapA J2.bufNative (fun t' ht q' sz' rr dv m' e' a' v' h => by
    rw [sbK t' ht] at h
    have hb := J2.bufNative t' ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have hfh : ∀ t' ∈ Z.T, capA st res.2.1 (slotIdx t' layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s2 (slotIdx t' layout.tcb.SLOT_FAULT_HANDLER) := fun t' ht =>
    Ue.E.keep _ (hsub _ (isSlot_fhA ((J2.j.1.thT t').2 ht)))
      (cnSlot_ne_fhA J2.j.1.place eqS hqS ((J2.j.1.thT t').2 ht)) (fun j hj e => by
        obtain ⟨d, hd, ed⟩ := hdstA j hj
        obtain ⟨q', e1', hq', -⟩ := hdst d hd
        exact cnSlot_ne_fhA J2.j.1.place e1' hq' ((J2.j.1.thT t').2 ht) (by rw [← ed]; exact e))
  have fhOK1 : ∀ t' ∈ Z.T, NullOrEp H (capA st res.2.1 (slotIdx t' layout.tcb.SLOT_FAULT_HANDLER)) := fun t' ht => by
    rw [hfh t' ht]; exact J2.fhOK t' ht
  have htmo : ∀ t' ∈ Z.T, capA st res.2.1 (slotIdx t' layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s2 (slotIdx t' layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t' ht =>
    Ue.E.keep _ (hsub _ (isSlot_tmoA ((J2.j.1.thT t').2 ht)))
      (cnSlot_ne_tmoA J2.j.1.place eqS hqS ((J2.j.1.thT t').2 ht)) (fun j hj e => by
        obtain ⟨d, hd, ed⟩ := hdstA j hj
        obtain ⟨q', e1', hq', -⟩ := hdst d hd
        exact cnSlot_ne_tmoA J2.j.1.place e1' hq' ((J2.j.1.thT t').2 ht) (by rw [← ed]; exact e))
  have vfh1 : VfhA st Z.T res.2.1 := fun t' ht => by
    rw [hfh t' ht, htmo t' ht]; exact J2.vfh t' ht
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s2) Pt →
      VsKeep st (L.ksb s2) Pt s2 res.2.1 := fun Pt Ub vr =>
    VsKeep.of_w vr.al wC (fun b hb => J2.vsr_offCapWA vr hb)
  have unmPt1 : UnmPtSpecA st (utDevZA Z (cslotAddrA sl) dest off win) m OS res.2.1 σ1 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J2.j7
    exact UnmPtSpecA.devNewA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p0 h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { utDevZA Z (cslotAddrA sl) dest off win with S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J2.unmPt
  have bufOff1 : BufOffA st (utDevZA Z (cslotAddrA sl) dest off win) OS res.2.1 Bf :=
    ⟨J2.bufOff.os, fun b hb => by rw [w.1]; exact J2.bufOff.vs b hb,
      fun b hb q' hq => J2.bufOff.page b hb q' (SchedPageA.devNewBackA F rfl rfl rfl rfl rfl hq), J2.bufOff.vcw,
      fun bp hbp => (J2.bufOff.pin bp hbp).keepC rfl rfl fun t' ht _ => sbK t' ht⟩
  have hdstS : ∀ j, j < win.val → IsSlotA Z.th (djA dest off j) := fun j hj => by
    obtain ⟨d, hd, e⟩ := hdstA j hj
    obtain ⟨q', e1', hq', -⟩ := hdst d hd
    rw [e]
    exact AbsSlotA.isSlot J2.j.1.place ⟨q', e1', Or.inl hq'⟩
  have hirq : ∀ i : U64, i.val < 5376 → L.mem res.2.1 (irqStAddrA (L.ksb s2) i) =
      L.mem s2 (irqStAddrA (L.ksb s2) i) := fun i hi =>
    w.mem_eq (hal _ (.irq i hi)) (fun hin => hInOff _ hin (.irq i hi))
  have j5 : J5A st (utDevZA Z (cslotAddrA sl) dest off win) H OS res.2.1 σ1 m := by
    have := utRt_j5A (σ := σ2) (σ' := σ1) (m := m) (m' := m) (Z' := utDevZA Z (cslotAddrA sl) dest off win)
      J2.j5 Ue eth.symm rfl rfl hus hc47 (by simp [hc2])
      (fun q' h => absurd h.1 (by simp)) hdstS L5 hirq
    simp only [s1aRtSlots, utNewSl_devA, Set.union_empty, hH'] at this
    exact this
  have split : UtJ7SplitA st Z (utDevZA Z (cslotAddrA sl) dest off win) OS s res.2.1 (cslotAddrA sl) p sb nt us
      aligned win.val := by
    have o4k : ∀ x, JointObjectA Z H x 4096 → UtOffRgA st s (cslotAddrA sl) p sb x := fun x hj _ => by
      rcases J2.devUtOff.obj _ hsO p sb fi1 hc2 x 4096 hj with g | g
      · exact Or.inl g
      · exact Or.inr g
    have o8k : ∀ x, x ∈ Z.X ∨ x ∈ Z.Y → UtOffRgA st s (cslotAddrA sl) p sb x ∧
        UtOffRgA st s (cslotAddrA sl) p sb (wa x 4096#u64) := fun x hx => by
      have hj : JointObjectA Z H x 8192 := Or.inr (Or.inl ⟨rfl, hx⟩)
      obtain ⟨q', z, hz, g1, g2⟩ := J2.setsInH.roots x (by rcases hx with h | h; exact Or.inl h; exact Or.inr h)
      have fit := J2.sys.ent.heap.fits q' _ hz
      simp only [HKind.bits] at fit g2
      have wv : (wa x 4096#u64).val = x.val + 4096 := by
        rw [core.num.U64.wrapping_add_val_eq]
        simp [U64.size_def, U64.numBits]
        omega
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rcases J2.devUtOff.obj _ hsO p sb fi1 hc2 x 8192 hj with g | g
        · exact Or.inl (by omega)
        · exact Or.inr g
      · rcases J2.devUtOff.obj _ hsO p sb fi1 hc2 x 8192 hj with g | g
        · exact Or.inl (by rw [wv]; omega)
        · exact Or.inr (by rw [wv]; omega)
    exact
      { cs := rfl
        pp := fun x h => ⟨h, o4k x (Or.inl ⟨rfl, Or.inl h⟩)⟩
        s1 := fun x h => Or.inl ⟨h, o4k x (Or.inl ⟨rfl, Or.inr (Or.inl h)⟩)⟩
        t2 := fun x h => Or.inl ⟨h, o4k x (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl h))⟩)⟩
        x := fun x h => Or.inl ⟨h, o8k x (Or.inl h)⟩
        y := fun x h => Or.inl ⟨h, o8k x (Or.inr h)⟩
        v := fun x h => Or.inl ⟨h, o4k x (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)⟩
        vcc := by
          obtain ⟨Pt, Ub, -, -, -, -, vc0, -⟩ := J2.j7
          intro u hu r' hc
          obtain ⟨v, hv, e⟩ := F.fixed hu (e := .Vcpu r') trivial (by simp) hc
          exact vc0 v hv r' e }
  have j7 : J7A st (J7R2A st ar nA) (utDevZA Z (cslotAddrA sl) dest off win) H OS res.2.1 σ1 m :=
    j7' _ σ1 m split
  -- the record at the spec state before the data pages
  have J1 := JStage3A.of_devNewA (G' := ⟨utGA (cslotAddrA sl) (djA dest off) Z.G.chains win.val,
      utPA (cslotAddrA sl) (djA dest off) Z.G.par win.val⟩) J2' wC F frBase HS finCov1 ms hoff hal hcdt1 horig1
    origLive1 nullOrig1 hsc1 hvt1 hsub hnul fhOK1 vfh1 arm'.2.1 arm'.1
    (J2'.j.of_slotWrites (W := InOS OS) w hInOff hal _ HS hst1 hcdt1r hcapOk hpt) sinv1
    J2'.ep J2'.iplaced J2'.ipcPlace J2'.bufVs J2'.bfSpec bufCover1 bufNative1 unmPt1 bufOff1 j5 j7
  -- the data pages
  have hnfree : ∀ p0 : U64, UtFreeA st OS res.2.1 (fun _ => True) p0.val →
      ¬ (t ≠ .untyped ∧ specPtr p0 ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
        (windowSlotsA dest rd off.val win.val).length us.val t) := by
    rintro p0 ⟨u, hu, q0, b0, f0, d0, hcu, -, g1, g2⟩ ⟨hne, hm⟩
    rw [memA] at hm
    obtain ⟨j, hj, e⟩ := hm
    have ej : p0 = bjA aligned (zA nt.val us) j := ut_specPtr_injA e
    have bv := utRt_newValA W hj
    rw [← ej] at bv
    have pos : 0 < win.val * 2 ^ (zA nt.val us).val := Nat.mul_pos X.window.1 (Nat.two_pow_pos _)
    rcases utEnd_capsA Ue (y := u) with ⟨hu', nfi', e'⟩ | ⟨j', hj', hj'', e'⟩ | ⟨hne', hn', k⟩
    · rw [hu', hnc] at hcu
      injection hcu with c1 c2 c3 c4
      subst c1 c2 c3
      omega
    · have := hcu.symm.trans e'
      have h0 : nt.val = 0 := by
        rcases hnt with h | h | h | h
        · exact h
        · rw [h] at this; simp [newCapA] at this
        · rw [h] at this; simp [newCapA] at this
        · rw [h] at this; simp [newCapA] at this
      have := X.ty
      rw [h0] at this
      simp [objTypeOfA] at this
      exact hne this.symm
    · rw [k hu] at hcu
      rcases utDev_hothA J2 hsO hc2 (lo := aligned.val) (W := win.val * 2 ^ (zA nt.val us).val) h1 h2 pos u hu hne'
        q0 b0 f0 d0 hcu with (g | g) | g <;> omega
  have specFree1 : SpecFreeA st OS res.2.1 r.2 :=
    { heap := fun p0 hp0 => by
        by_cases hP : (t ≠ .untyped ∧ specPtr p0 ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
          (windowSlotsA dest rd off.val win.val).length us.val t)
        · exact absurd hP (hnfree p0 hp0)
        · rw [G1.off _ hP]; exact J1.specFree.heap p0 hp0
      cdt := fun x y h p0 hp0 => J1.specFree.cdt x y (by rw [← G1.cdt]; exact h) p0 hp0
      orig := fun x h p0 hp0 => J1.specFree.orig x (by rw [← G1.orig]; exact h) p0 hp0 }
  have JF := JStage3A.of_dpGrowA J1 G1 (fun q' hq hr' => hrel q' hq hr') hI0 specFree1 j5 j7
  refine ⟨utInvVc_devA hnt' _ _ _ _, ?_, Ac, ?_⟩
  · rw [utInvStA_devA hnt']
    exact UtKeepA.ofNew (utRtBody_newObjA hr hkS hcapS hSa hdc hfreeA) (utRtBody_lastA hr)
  · rw [utInvStA_devA hnt']
    exact JF

end top

end

end

end Fl4ProofsA64.P3