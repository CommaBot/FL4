/-
P3 (aarch64, A64-P3 Untyped, full-record post, reset path): **the creation of a RAM retype after a reset, with the
whole record after it**, relation level, from the creation start `s3` (the reset's exit; at an unused untyped the
restart state), whose record is over its own sets `Z0` / heap `H1` / slots `OS1`.

* `utRt_offSetsA`: the record's pools, tables, roots and VCPUs are off a region that holds no object of its heap.
* **`utRt_recRstA`**: the six bundles at the creation start (`utRt_capsAllA`, `utRt_specAllA`, `utRt_ipcInA`,
  `utRt_schedInA`, `utRt_heapAllA`), `utRt_sysRstA`, `J5A` and the assembly `utRt_asmAll0A`.
* **`utCreate_recRstA`**: `retype` from the creation start succeeds, and for every outcome of the spec body and every
  A64 P1 creation end at the decode's parameters (`S1aRtIn` with `ArmQIVAt`, `HeapKsOff` and the `J7A` hook) the whole
  record `JStage3A` holds at the grown heap, slots and sets (`utCreate_recA` over the creation-start sets).

Premises: those of `utCreate_postA` ([P] `hVP`, `hKt` / `hK0`; [J] `hkw`). New theorems only.
-/
import Fl4ProofsA64.P3.UtApRstA
import Fl4ProofsA64.P3.UtRtRecTopA
import Fl4ProofsA64.P3.UtRtDomA
import Fl4ProofsA64.P3.UtKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- **The record's page sets are off a region holding none of its heap's objects.** -/
theorem utRt_offSetsA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {H : Heap} {s : S}
    {slot p sb : U64} (K : SetsInHA Z H) (hH : HeapOK H)
    (hole : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val) :
    (∀ r, (r ∈ Z.Pp ∨ r ∈ Z.S1 ∨ r ∈ Z.T2 ∨ r ∈ Z.V) → UtOffRgA st s slot p sb r) ∧
      (∀ r, (r ∈ Z.X ∨ r ∈ Z.Y) → UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64)) := by
  refine ⟨fun r hr _ => ?_, fun r hr => ?_⟩
  · have m : r ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V := by
      rcases hr with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    obtain ⟨o, z, ho, h1, h2⟩ := K.pages r m
    have g := hole o _ ho
    have e : HKind.bits (.other z) = z := rfl
    rw [e] at g
    omega
  · have m : r ∈ Z.X ∪ Z.Y := hr
    obtain ⟨o, z, ho, h1, h2⟩ := K.roots r m
    have g := hole o _ ho
    have f := hH.fits o _ ho
    have e : HKind.bits (.other z) = z := rfl
    rw [e] at g f
    have v : (wa r 4096#u64).val = r.val + 4096 := by
      rw [wa_val]
      exact Nat.mod_eq_of_lt (by simp; omega)
    exact ⟨fun _ => by omega, fun _ => by omega⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z Z0 : XSetsA} {H H1 H' : Heap} {OS OS1 U Ud Ac Ac1 U0 Ac0 Vn Pp Tb Pp0 Tb0 : Set U64}
  {Lv Lv0 : U64 → Nat} {N Ep Rp N1 E1 Rp1 : Set U64} {Bf Bf1 : Set (U64 × Fl4SpecA64.Word)}
  {stack stack1 : U64 → List U64} {κ κ1 : U64 → U64} {n : Nat} {nA : U64} {s s3 q : S} {a a3 a' : A}
  {σ σ3 : Fl4SpecA64.State Unit} {m m3 : Fl4SpecA64.McState} {ia ie lo hi : Nat}
  {slot p sb fi nfi aligned nt us dest off win : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}

set_option maxHeartbeats 4000000 in
/-- **The record after a RAM creation after a reset** (module docstring). -/
theorem utRt_recRstA
    -- the record at the decode's state and A64 P1's creation end
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ER : S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie slot p sb fi false extra H1 H' OS1 s3 q lo hi aligned nt us dest off
      win)
    -- A64 P1's creation top
    (arm : ArmQIVAt st H Z.Cs OS ia ie s H' (s1aRtSlots OS1 false nt us aligned win) Vn q)
    (ko : HeapKsOff H' (L.ksb s))
    (j7at : ∀ (Z'' : XSetsA) (σ'' : Fl4SpecA64.State Unit) (m'' : Fl4SpecA64.McState),
      UtJ7SplitA st Z Z'' (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H' (s1aRtSlots OS1 false nt us aligned win) q σ'' m'')
    -- the creation-start sets, inside the record's
    (cs : Z0.Cs = Z.Cs) (pp : Z0.Pp ⊆ Z.Pp) (s1' : Z0.S1 ⊆ Z.S1) (t2 : Z0.T2 ⊆ Z.T2) (x : Z0.X ⊆ Z.X)
    (y : Z0.Y ⊆ Z.Y) (v : Z0.V ⊆ Z.V)
    (offr : ∀ r, (r ∈ Z0.Pp ∨ r ∈ Z0.S1 ∨ r ∈ Z0.T2 ∨ r ∈ Z0.V) → UtOffRgA st s slot p sb r)
    (offr2 : ∀ r, (r ∈ Z0.X ∨ r ∈ Z0.Y) → UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64))
    (vc0 : VcCap st Z0.V OS s)
    -- the record at the creation start
    (J2 : JStage3A st AR Z0 H1 OS1 Ud Ac1 Pp0 Tb0 Lv0 ia ie N1 E1 Rp1 Bf1 stack1 κ1 n (J5A st)
      (J7A st (J7R2A st ar nA)) s3 a3 σ3 m3)
    (hc : capA st s3 slot = .Untyped p sb 0#u64 false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (pos : 0 < win.val) (us39 : nt.val = 0 → us.val ≤ 39) (hb0 : 0 < aligned.val)
    (hc47 : nt.val = 4 → us.val ≤ 47)
    (dstNull : ∀ j < win.val, capA st s3 (djA dest off j) = .Null)
    -- the creation's end facts
    (Ec : CrtE st H1 H1.frame OS1 s3 q slot p sb false aligned nt us dest off win)
    (X : DbgX st H1 s3 nt aligned (zA nt.val us) q win.val)
    (w : WritesIn st s3 q (UtCrtWA st H1 OS1 s3 nt aligned (zA nt.val us) win.val))
    (WT : nt.val = 1 → WinT st q aligned (zA nt.val us) win.val)
    (TW : nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val q)
    (Rg : nt.val = 1 → UtTcbRegW st aligned (zA nt.val us) win.val q)
    (VW : nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val q)
    (HW : nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val q)
    (hnv : nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val)
    (cap' : capA st q slot = .Untyped p sb nfi false)
    (L5 : MdbInvA st (utGA slot (djA dest off) Z0.G.chains win.val) (utPA slot (djA dest off) Z0.G.par win.val) q ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA slot (djA dest off) Z0.G.chains win.val) q ∧
      (∀ y ∈ (utGA slot (djA dest off) Z0.G.chains win.val).flatten, ∀ k, capA st q y = .IrqHandler k →
        y ∈ Z0.G.chains.flatten ∧ capA st s3 y = .IrqHandler k))
    (hrevL : ∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) → Fl4ProofsA64.P1.W7.R.ST.revA st q y = Fl4ProofsA64.P1.W7.R.ST.revA st s3 y)
    -- the spec body
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64) (hsc : nt.val = 5 → 7 ≤ us.val)
    {srcSlot : CslotPtr} (hxc : cslotAddrA srcSlot = slot)
    (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z0.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z0.th q = some (.cnode d.2.length) ∧ d.2.length ≠ 0)
    (hdstA : ∀ j < win.val, ∃ d ∈ slots, djA dest off j = cslotAddrA d)
    {r : Unit × Fl4SpecA64.State Unit}
    (hr' : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ3).1)
    -- the core post
    (K : JAtZAX (L := L) AR (utRecZA Z0 slot nt us aligned dest off win) q a' r.2
      (utRtMA m3 (UtOfTyA 1 nt us aligned win.val)))
    -- record edit #6
    (uw : UtWinCapA st OS1 s3)
    -- record edit #5
    (nodeHi : ∀ i : Fl4SpecA64.Irq, 5376 ≤ i.toNat → σ3.interruptIrqNode i = irqNodeOfA (L.ksb s3) i)
    (coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z0.Cs, c.val = k) :
    UtInvVcA t (specPtr aligned) us.val slots r.2 ∧ UtKeepA σ3 (utInvStA t (specPtr aligned) us.val slots r.2) ∧
    ∃ Ac', JStage3A st AR (utRecZA Z0 slot nt us aligned dest off win) H' (s1aRtSlots OS1 false nt us aligned win)
      (utUserA H' U) Ac' Pp0 (Tb0 ∪ UtSchedNewA nt us aligned win.val) Lv0 ia ie
      (N1 ∪ UtOfTyA 3 nt us aligned win.val) (E1 ∪ UtOfTyA 2 nt us aligned win.val)
      (Rp1 ∪ UtOfTyA 6 nt us aligned win.val) Bf1
      (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then [] else stack1 c)
      (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then 0#u64 else κ1 c) n (J5A st)
      (J7A st (J7R2A st ar nA)) q a' (utInvStA t (specPtr aligned) us.val slots r.2) (utRtMA m3 (UtOfTyA 1 nt us aligned win.val)) := by
  have U' := ER.creation
  have hx : slot ∈ OS1 := U'.src
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have h1' : p.val + (0#u64 : U64).val ≤ aligned.val := by simpa using h1
  -- the grown heap
  have hgrow : ∀ q k, H1 q = some k → H' q = some k := U'.grow
  have hex : ∀ q k, H' q = some k → H1 q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k := fun q k h =>
    (U'.ex q k h).imp id fun ⟨_, j, hj, e, hk⟩ => ⟨j, hj, e, hk⟩
  have hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k :=
    U'.hn rfl
  -- the destination slots
  have hdst0 : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z0.th q = some (.cnode d.2.length) := fun d hd => by
    obtain ⟨q, e, h, -⟩ := hdst d hd
    exact ⟨q, e, h⟩
  have hdstS : ∀ j, j < win.val → IsSlotA Z0.th (djA dest off j) := fun j hj => by
    obtain ⟨d, hd, e⟩ := hdstA j hj
    obtain ⟨q, e1, hq, -⟩ := hdst d hd
    rw [e]
    exact AbsSlotA.isSlot J2.j.1.place ⟨q, e1, Or.inl hq⟩
  have hsub : ∀ y, IsSlotA Z0.th y → y ∈ OS1 := J2.j5.2.1
  -- the bundles at the creation start
  have KI := utRt_ipcInA J2 hx hc W h1' h2 Ec w hex WT Rg htt hus hxc hsrcS hlen hdst hdstA hsub hr' K nodeHi
  have KSc := utRt_schedInA J2 hx hc W h1' h2 hb0 Ec w X WT TW VW htt hus hsc hsrcS hlen hdst0 hr' K KI coresAll
  have O : ∀ j < win.val, t ≠ .untyped →
      r.2.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ3.curDomain) := by
    intro j hj tn
    have o := KI.spec.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨tn, j, hj, rfl⟩
    rw [utNewDA_ne tn] at o
    exact o
  have newNull := utRt_newNullA J2 hx hc W h1' h2 hn hus htt K O
  have IC := utRt_capsAllA J2 hx hc W h1' h2 pos us39 hn hus Ec w hnv cap' hgrow hex hnew K
    (fun y hy _ => newNull y hy)
  have KSp := utRt_specAllA (G' := ⟨utGA slot (djA dest off) Z0.G.chains win.val,
      utPA slot (djA dest off) Z0.G.par win.val⟩) (Tn := UtOfTyA 1 nt us aligned win.val)
    (Cn := UtOfTyA 5 nt us aligned win.val) (Vn := UtOfTyA 12 nt us aligned win.val) (s' := q)
    J2 hx hc W h1' h2 w htt hus hxc hsrcS hlen hdst0 hr'
  have KH := utRt_heapAllA J2 hx hc W h1' h2 Ec w dstNull (utRt_revKA hrevL dstNull Ec.new) hgrow hex hnew HW htt hus hsc hr' IC KSc
  obtain ⟨KS, hVs⟩ := utRt_sysRstA J ER hb0 arm ko j7at cs pp s1' t2 x y v offr offr2 vc0 J2 hx hc h1 h2 w hgrow
    hex hnew KSc
  -- `J5A`
  have hfree : ∀ q, UtNewA false nt us aligned win.val q → Z0.th q = none := utRt_ipcFreeA J2 hx hc W h1' h2
  have hirq := utRt_irqKeptA J2 hx hc h1' h2 w
  have j5 : J5A st (utRecZA Z0 slot nt us aligned dest off win) H' (s1aRtSlots OS1 false nt us aligned win) q r.2
      (utRtMA m3 (UtOfTyA 1 nt us aligned win.val)) :=
    utRt_j5A J2.j5 U' rfl rfl rfl hus hc47 (by rw [hc]; exact fun h => by cases h) hfree hdstS L5 hirq
  have R5 := utRt_rec5A (G' := ⟨utGA slot (djA dest off) Z0.G.chains win.val,
      utPA slot (djA dest off) Z0.G.par win.val⟩) (Cn := UtOfTyA 5 nt us aligned win.val)
    (Vn := UtOfTyA 12 nt us aligned win.val) J2 hx hc W h1' h2 uw hn hus hc47 Ec
    (fun j hj => by
      obtain ⟨d, hd, e⟩ := hdstA j hj
      obtain ⟨q, e1, hq, -⟩ := hdst d hd
      exact ⟨d, ⟨q, e1, hq⟩, e⟩) hfree newNull hgrow hex (cs.symm ▸ arm.2.1) KI.spec (fun x e => (KSc.hdt x e).2.1)
  have R6 := utRt_rec6A (G' := ⟨utGA slot (djA dest off) Z0.G.chains win.val,
      utPA slot (djA dest off) Z0.G.par win.val⟩) (Cn := UtOfTyA 5 nt us aligned win.val)
    J2 hx hc W h1' h2 hn hus Ec w newNull TW VW htt KI.spec ER.creation.grow (fun j hj => ER.creation.hn rfl j hj)
  have vcS := utRt_vcSnapA J2 hx hc W h1' h2 hn hus w VW htt KI.spec
  obtain ⟨eτ, Hτ, vmem⟩ := utRt_vcStepA W hn hus htt hlen KI.spec
  rw [← eτ] at vcS
  exact ⟨vmem, UtKeepA.vcInit (UtKeepA.ofNew KI.spec (utRtBody_lastA hr')) _, utRt_asmAll0A J J2 IC KSp KI KH KSc KS rfl K j5 R5 Hτ R6 vcS
    (utRt_domA J2 hx hc h1' h2 w ((utRtBody_globA hr').domk.trans Hτ.domk))
    (utRt_ipiA J2 hx hc h1' h2 w)
    (bufVs_subA J2.bufVs KSc.hks hVs)⟩

set_option maxHeartbeats 4000000 in
/-- **The creation after a reset with the whole record after it** (module docstring). -/
theorem utCreate_recRstA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (J2 : JStage3A st AR Z0 H1 OS1 Ud Ac1 Pp0 Tb0 Lv0 ia ie N1 E1 Rp1 Bf1 stack1 κ1 n (J5A st)
      (J7A st (J7R2A st ar nA)) s3 a3 σ3 m3)
    {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {sd : S} {σ0 : State Unit} {sl : CslotPtr}
    (C : CrtP st H1 Z0.Cs H1.frame OS1 s3 (cslotAddrA sl) p sb 0#u64 false aligned nt us dest off win)
    (X : UtCtxA st Z0.th sd σ0 sl p sb fi false nt us dest off win t rd reset fiv)
    (hcap : capA st sd (cslotAddrA sl) = .Untyped p sb fi false)
    (hsrc : ∃ q, sl.1 = specPtr q ∧ Z0.th q = some (.cnode sl.2.length))
    {H0 Hx : Heap} {OS0 : Set U64}
    (hUe : untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H0 Z0.Cs OS0 s (cslotAddrA sl) p sb false H1 Hx OS1 s3 r.2.1 lo hi aligned nt us dest off
        win ⦄)
    (hb0 : 0 < aligned.val) (hal8 : aligned.val % 8 = 0)
    (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0)
    (hP' : PlaceA (utRtThA Z0.th false nt us aligned win.val) (L.ksb s3))
    (hno : ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    (hkw : nt.val = 14 → 18446603336221196288 ≤ aligned.val)
    -- the creation-start sets, inside the record's
    (cs : Z0.Cs = Z.Cs) (pp : Z0.Pp ⊆ Z.Pp) (s1' : Z0.S1 ⊆ Z.S1) (t2 : Z0.T2 ⊆ Z.T2) (x : Z0.X ⊆ Z.X)
    (y : Z0.Y ⊆ Z.Y) (v : Z0.V ⊆ Z.V)
    (offr : ∀ r, (r ∈ Z0.Pp ∨ r ∈ Z0.S1 ∨ r ∈ Z0.T2 ∨ r ∈ Z0.V) → UtOffRgA st s (cslotAddrA sl) p sb r)
    (offr2 : ∀ r, (r ∈ Z0.X ∨ r ∈ Z0.Y) → UtOffRgA st s (cslotAddrA sl) p sb r ∧
      UtOffRgA st s (cslotAddrA sl) p sb (wa r 4096#u64))
    (vc0 : VcCap st Z0.V OS s) :
    untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false ⦃ res =>
      res.1 = .Ok () ∧
      ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false σ3).1,
        ∀ (H'' : Heap) (Vn U0 Ac0 : Set U64) (lo hi : Nat) (extra : Aeneas.Std.Array obj.Slot 3#usize),
          S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie (cslotAddrA sl) p sb fi false extra H1 H'' OS1 s3 res.2.1 lo hi aligned
            nt us dest off win →
          ArmQIVAt st H Z.Cs OS ia ie s H'' (s1aRtSlots OS1 false nt us aligned win) Vn res.2.1 →
          HeapKsOff H'' (L.ksb s) →
          (∀ (Z'' : XSetsA) (σ'' : State Unit) (m'' : McState),
            UtJ7SplitA st Z Z'' (s1aRtSlots OS1 false nt us aligned win) s res.2.1 (cslotAddrA sl) p sb nt us aligned
              win.val →
              J7A st (J7R2A st ar nA) Z'' H'' (s1aRtSlots OS1 false nt us aligned win) res.2.1 σ'' m'') →
          UtInvVcA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2 ∧
          UtKeepA σ3 (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) ∧
          ∃ Ac', JStage3A st AR (utRecZA Z0 (cslotAddrA sl) nt us aligned dest off win) H''
            (s1aRtSlots OS1 false nt us aligned win) (utUserA H'' U) Ac' Pp0
            (Tb0 ∪ UtSchedNewA nt us aligned win.val) Lv0
            ia ie (N1 ∪ UtOfTyA 3 nt us aligned win.val) (E1 ∪ UtOfTyA 2 nt us aligned win.val)
            (Rp1 ∪ UtOfTyA 6 nt us aligned win.val) Bf1
            (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then [] else stack1 c)
            (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then 0#u64 else κ1 c) n (J5A st)
            (J7A st (J7R2A st ar nA)) res.2.1 res.2.2
            (utInvStA t (specPtr aligned) us.val (windowSlotsA dest rd off.val win.val) r.2) (utRtMA m3 (UtOfTyA 1 nt us aligned win.val)) ⦄ := by
  have hsub : ∀ y, IsSlotA Z0.th y → y ∈ OS1 := J2.j5.2.1
  have hnul : ∀ y ∈ OS1, ¬ IsSlotA Z0.th y → capA st s3 y = .Null := J2.j5.2.2
  have hsO : cslotAddrA sl ∈ OS1 := C.src
  have hc2 : capA st s3 (cslotAddrA sl) = .Untyped p sb 0#u64 false := C.cap
  have hTr2 : TreeA st OS1 Z0.G.chains Z0.G.par s3 := J2.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hrv : obj.Slot.revocable st (cslotAddrA sl) s3 = ok true :=
    J2.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hc2]; rfl)
  have hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s3 (cslotAddrA sl) = true :=
    okinj ((slot_rev_eqA s3 (cslotAddrA sl)).symm.trans hrv)
  obtain ⟨-, -, -, h1, h2, -⟩ := id C.ar
  have hus : us.val < 64 := X.size.1
  have hn : nt.val < 15 := C.hn
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by
    have h := X.size.2.1
    rw [h4] at h
    simp [zOfA] at h
    omega
  have hsc : nt.val = 5 → 7 ≤ us.val := fun h5 => by have := X.size.2.2.2.2; omega
  have us39 : nt.val = 0 → us.val ≤ 39 := fun h0 => by
    have g := X.zle
    have g2 := X.sizeBits
    rw [h0] at g
    simp [zOfA] at g
    omega
  have pos : 0 < win.val := X.window.1
  have W : UtWinZA nt aligned (zA nt.val us) win.val := by
    refine ⟨C.hz, hpf, hal2, fun h => ?_, fun h => ?_⟩
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨hdst, hdstA⟩ := utCtx_dstLenA X
  have hlen := utWindow_lengthA dest rd off.val win.val
  -- the new TCBs' zero and register words
  have tcbW : WP.spec (untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val res.2.1 ∧
        UtTcbRegW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 1
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rwa [h, zA_1 us] at g
      have kv : (L.ksb s3).val + 788736 ≤ 2 ^ 64 := J2.sys.ent.ksw
      refine WP.spec_mono (utRetype_tcbCarryA (ar := ar) hA C hTr2 h al4 hb0 J2.j.1.rest.curDom.2
        (by
          have h := (J2.sq.nodes _ J2.sq.cur).align
          simp only [LawfulStore.nodeBase] at h
          omega) (by omega) ?_ ?_ ?_ a3) (fun _ g _ => g)
      · have g := (J2.sys.sysl.sys.stz.2.2 _ hsO p sb 0#u64 hc2).2
        rcases g with g | g <;> omega
      · rintro ⟨y, hy, g1, g2⟩
        exact J2.sys.sysl.ly.kslo 8#u64 (by simp) y hy ⟨g1, g2⟩
      · intro y hy
        have g := J2.ko.1 y .tcb hy (fun _ e => by cases e)
        rw [show HKind.tcb.bits = 12 from rfl] at g
        rcases g with g | g <;> omega
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a3) (fun _ _ g => absurd g h)
  have vcW : WP.spec (untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 12
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        have ez : (zA nt.val us).val = 12 := by
          rw [zA_valA nt us hn hus, h]; rfl
        rwa [ez] at g
      exact WP.spec_mono (utRetype_vcpuWordsA (ar := ar) hA C hTr2 h al4 hVP a3) (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a3) (fun _ _ g => absurd g h)
  have hiW : WP.spec (untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 14
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rw [h, zA_14 us] at g
        change aligned.val % 8192 = 0 at g
        omega
      exact WP.spec_mono (utRetype_highWordsA (ar := ar) hA C hTr2 h al4 (hkw h) hKt hK0 a3)
        (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a3) (fun _ _ g => absurd g h)
  -- the creation
  refine WP.spec_mono (WP.spec_and
    (utCreate_postA hA J2 C X hcap hsrc hUe hb0 hal8 hpf hal2 hP' hno hVP hKt hK0 hkw)
    (WP.spec_and (utRetype_frameA (ar := ar) hA C hTr2 a3)
      (WP.spec_and (untyped.retype.liveRWH (ar := ar) hA C hb0 a3)
        (WP.spec_and tcbW (WP.spec_and vcW (WP.spec_and hiW (WP.spec_and (utRetype_nfiA (ar := ar) hA C a3)
          (utRt_j5LoopA hA C hTr2 J2.j5.1.1 J2.j5.1.2.1 hrev a3)))))))) ?_
  rintro res ⟨⟨hok, Kall⟩, w, ⟨Ec, Xd, WT, -⟩, TR, VW, HW, ⟨nfi, hnv, cap'⟩, ⟨L5, hrevL⟩⟩
  refine ⟨hok, fun r hr H'' Vn U0 Ac0 lo hi extra ER arm ko j7at => ?_⟩
  exact utRt_recRstA J ER arm ko j7at cs pp s1' t2 x y v offr offr2 vc0 J2 hc2 W (by simpa using h1) h2 pos us39 hb0
    hc47 C.dn Ec Xd w WT (fun h => (TR h).1) (fun h => (TR h).2) VW HW hnv cap' L5 hrevL X.ty hus hsc rfl hsrc hlen hdst
    hdstA hr (Kall r hr) J2.utWin J2.j.1.irq.nodeHi J2.coresAll

end

end

end Fl4ProofsA64.P3
