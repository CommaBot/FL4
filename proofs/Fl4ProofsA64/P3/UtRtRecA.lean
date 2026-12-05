/-
P3 (aarch64, A64-P3 Untyped, full-record post): **the whole record `JStage3A` after a RAM creation without a reset**,
from the record at the decode's state and at the creation start (after the caller's restart write), A64 P1's creation
end there (`S1aRtIn`, at the kept heap `H` and slots `OS`), A64 P1's creation top (`utRt_j7TopA`'s `ArmQIVAt`,
`HeapKsOff`, `J7A` hook), the creation's end facts (the write frame, the new words, the new free index, the core post
`JAtZAX`, the MDB loop) and one outcome of the spec's body.

* **`utRt_recNoResetA`**: the six bundles (`utRt_capsAllA`, `utRt_specAllA`, `utRt_ipcInA`, `utRt_schedInA`,
  `utRt_heapAllA`, `utRt_sysAllA`), `J5A` (`utRt_j5A`, `utRt_irqKeptA`) and the assembly `utRt_asmAllA`.

The grown record: typed heap / ghost / sets `utRtZA` (new TCBs, SCs, VCPUs of types 1 / 5 / 12), heap `H'`, slots
`OS ∪ NewSl`, user words `utUserA H' U`, tables `Tb ∪ UtSchedNewA`, notifications / endpoints / replies grown by the
new objects of types 3 / 2 / 6, reply stacks and SC cores empty / `0` at the new SCs.

Hypotheses beyond the creation's facts: record edit #5's `nodeHi` / `coresAll` (supplied by projection from the
creation-start record at `utCreate_recA`), and `uw` (record edit #6's `utWin`, the same way).

The record holds at the spec state after `fl4InvokeUntypedA64`'s `vcpu::init` step (`utInvStA`, membership
`UtInvVcA`): a new VCPU's spec registers match FL4's words (`VcpuStateSnapA`) only there.

No other named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApSys2A
import Fl4ProofsA64.P3.UtAsmAllA
import Fl4ProofsA64.P3.UtFullJ5A
import Fl4ProofsA64.P3.UtRtDomA
import Fl4ProofsA64.P3.UtKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U0 Ac0 Vn U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {nA : U64} {s s2 q : S} {a a' : A} {σ σ2 : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {ia ie lo hi : Nat} {slot p sb fi nfi aligned nt us dest off win : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- The grown typed heap, ghost and sets of a RAM creation without a reset. -/
abbrev utRecZA (Z : XSetsA) (slot nt us aligned dest off win : U64) : XSetsA :=
  utRtZA Z ⟨utGA slot (djA dest off) Z.G.chains win.val, utPA slot (djA dest off) Z.G.par win.val⟩ nt us aligned
    win.val (UtOfTyA 1 nt us aligned win.val) (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)

set_option maxHeartbeats 4000000 in
/-- **The record after a RAM creation without a reset** (module docstring). -/
theorem utRt_recNoResetA
    -- the record at the decode's state and A64 P1's creation end
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ER : S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie slot p sb fi false extra H H' OS s2 q lo hi aligned nt us dest off
      win)
    (noch : ¬ ∃ v, cdt.ensure_no_children st s slot = ok (.Ok v))
    -- A64 P1's creation top
    (arm : ArmQIVAt st H Z.Cs OS ia ie s H' (OS ∪ NewSl false nt us aligned win) Vn q)
    (ko : HeapKsOff H' (L.ksb s))
    (j7at : ∀ (Z'' : XSetsA) (σ'' : Fl4SpecA64.State Unit) (m'' : Fl4SpecA64.McState),
      UtJ7SplitA st Z Z'' (OS ∪ NewSl false nt us aligned win) s q slot p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H' (OS ∪ NewSl false nt us aligned win) q σ'' m'')
    -- the caller's restart write
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hr : ∀ b, Aligned b → b ≠ stA (L.curW s) → L.mem s2 b = L.mem s b)
    -- the record at the creation start
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a
      σ2 m)
    (hc : capA st s2 slot = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (pos : 0 < win.val) (us39 : nt.val = 0 → us.val ≤ 39) (hb0 : 0 < aligned.val)
    (hc47 : nt.val = 4 → us.val ≤ 47)
    (dstNull : ∀ j < win.val, capA st s2 (djA dest off j) = .Null)
    -- the creation's end facts
    (w : WritesIn st s2 q (UtCrtWA st H OS s2 nt aligned (zA nt.val us) win.val))
    (WT : nt.val = 1 → WinT st q aligned (zA nt.val us) win.val)
    (TW : nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val q)
    (Rg : nt.val = 1 → UtTcbRegW st aligned (zA nt.val us) win.val q)
    (VW : nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val q)
    (HW : nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val q)
    (hnv : nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val)
    (cap' : capA st q slot = .Untyped p sb nfi false)
    (L5 : MdbInvA st (utGA slot (djA dest off) Z.G.chains win.val) (utPA slot (djA dest off) Z.G.par win.val) q ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA slot (djA dest off) Z.G.chains win.val) q ∧
      (∀ y ∈ (utGA slot (djA dest off) Z.G.chains win.val).flatten, ∀ k, capA st q y = .IrqHandler k →
        y ∈ Z.G.chains.flatten ∧ capA st s2 y = .IrqHandler k))
    (hrevL : ∀ y ∈ OS, (∀ j, j < win.val → y ≠ djA dest off j) → Fl4ProofsA64.P1.W7.R.ST.revA st q y = Fl4ProofsA64.P1.W7.R.ST.revA st s2 y)
    -- the spec body
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64) (hsc : nt.val = 5 → 7 ≤ us.val)
    {srcSlot : CslotPtr} (hxc : cslotAddrA srcSlot = slot)
    (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) ∧ d.2.length ≠ 0)
    (hdstA : ∀ j < win.val, ∃ d ∈ slots, djA dest off j = cslotAddrA d)
    {r : Unit × Fl4SpecA64.State Unit}
    (hr' : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ2).1)
    -- the core post
    (K : JAtZAX (L := L) AR (utRecZA Z slot nt us aligned dest off win) q a' r.2
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)))
    -- record edit #6
    (uw : UtWinCapA st OS s2)
    -- record edit #5
    (nodeHi : ∀ i : Fl4SpecA64.Irq, 5376 ≤ i.toNat → σ2.interruptIrqNode i = irqNodeOfA (L.ksb s2) i)
    (coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k) :
    UtInvVcA t (specPtr aligned) us.val slots r.2 ∧ UtKeepA σ2 (utInvStA t (specPtr aligned) us.val slots r.2) ∧
    ∃ Ac', JStage3A st AR (utRecZA Z slot nt us aligned dest off win) H' (OS ∪ NewSl false nt us aligned win)
      (utUserA H' U) Ac' Pp (Tb ∪ UtSchedNewA nt us aligned win.val) Lv ia ie
      (N ∪ UtOfTyA 3 nt us aligned win.val) (Ep ∪ UtOfTyA 2 nt us aligned win.val)
      (Rp ∪ UtOfTyA 6 nt us aligned win.val) Bf
      (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then [] else stack c)
      (fun c => if c ∈ UtOfTyA 5 nt us aligned win.val then 0#u64 else κ c) n (J5A st)
      (J7A st (J7R2A st ar nA)) q a' (utInvStA t (specPtr aligned) us.val slots r.2) (utRtMA m (UtOfTyA 1 nt us aligned win.val)) := by
  have U := ER.creation
  have hx : slot ∈ OS := U.src
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Ec : CrtE st H H.frame OS s2 q slot p sb false aligned nt us dest off win := U.E
  have X : DbgX st H s2 nt aligned (zA nt.val us) q win.val := U.X
  -- the grown heap
  have hgrow : ∀ q k, H q = some k → H' q = some k := U.grow
  have hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k := fun q k h =>
    (U.ex q k h).imp id fun ⟨_, j, hj, e, hk⟩ => ⟨j, hj, e, hk⟩
  have hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k :=
    U.hn rfl
  -- the destination slots
  have hdst0 : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) := fun d hd => by
    obtain ⟨q, e, h, -⟩ := hdst d hd
    exact ⟨q, e, h⟩
  have hdstS : ∀ j, j < win.val → IsSlotA Z.th (djA dest off j) := fun j hj => by
    obtain ⟨d, hd, e⟩ := hdstA j hj
    obtain ⟨q, e1, hq, -⟩ := hdst d hd
    rw [e]
    exact AbsSlotA.isSlot J2.j.1.place ⟨q, e1, Or.inl hq⟩
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J2.j5.2.1
  -- the bundles at the creation start
  have KI := utRt_ipcInA J2 hx hc W h1 h2 Ec w hex WT Rg htt hus hxc hsrcS hlen hdst hdstA hsub hr' K nodeHi
  have KSc := utRt_schedInA J2 hx hc W h1 h2 hb0 Ec w X WT TW VW htt hus hsc hsrcS hlen hdst0 hr' K KI coresAll
  have O : ∀ j < win.val, t ≠ .untyped →
      r.2.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ2.curDomain) := by
    intro j hj tn
    have o := KI.spec.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨tn, j, hj, rfl⟩
    rw [utNewDA_ne tn] at o
    exact o
  have newNull := utRt_newNullA J2 hx hc W h1 h2 hn hus htt K O
  have IC := utRt_capsAllA J2 hx hc W h1 h2 pos us39 hn hus Ec w hnv cap' hgrow hex hnew K
    (fun y hy _ => newNull y hy)
  have KSp := utRt_specAllA (G' := ⟨utGA slot (djA dest off) Z.G.chains win.val,
      utPA slot (djA dest off) Z.G.par win.val⟩) (Tn := UtOfTyA 1 nt us aligned win.val)
    (Cn := UtOfTyA 5 nt us aligned win.val) (Vn := UtOfTyA 12 nt us aligned win.val) (s' := q)
    J2 hx hc W h1 h2 w htt hus hxc hsrcS hlen hdst0 hr'
  have KH := utRt_heapAllA J2 hx hc W h1 h2 Ec w dstNull (utRt_revKA hrevL dstNull Ec.new) hgrow hex hnew HW htt hus hsc hr' IC KSc
  obtain ⟨KS, hVs⟩ := utRt_sysAllA J ER noch hb0 arm ko j7at hvs hr J2 hx hc h1 h2 w hgrow hex hnew KSc
  -- `J5A`
  have hfree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J2 hx hc W h1 h2
  have hirq := utRt_irqKeptA J2 hx hc h1 h2 w
  have j5 : J5A st (utRecZA Z slot nt us aligned dest off win) H' (OS ∪ NewSl false nt us aligned win) q r.2
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)) :=
    utRt_j5A J2.j5 U rfl rfl rfl hus hc47 (by rw [hc]; exact fun h => by cases h) hfree hdstS L5 hirq
  have R5 := utRt_rec5A (G' := ⟨utGA slot (djA dest off) Z.G.chains win.val,
      utPA slot (djA dest off) Z.G.par win.val⟩) (Cn := UtOfTyA 5 nt us aligned win.val)
    (Vn := UtOfTyA 12 nt us aligned win.val) J2 hx hc W h1 h2 uw hn hus hc47 Ec
    (fun j hj => by
      obtain ⟨d, hd, e⟩ := hdstA j hj
      obtain ⟨q, e1, hq, -⟩ := hdst d hd
      exact ⟨d, ⟨q, e1, hq⟩, e⟩) hfree newNull hgrow hex arm.2.1 KI.spec (fun x e => (KSc.hdt x e).2.1)
  have R6 := utRt_rec6A (G' := ⟨utGA slot (djA dest off) Z.G.chains win.val,
      utPA slot (djA dest off) Z.G.par win.val⟩) (Cn := UtOfTyA 5 nt us aligned win.val)
    J2 hx hc W h1 h2 hn hus Ec w newNull TW VW htt KI.spec ER.creation.grow (fun j hj => ER.creation.hn rfl j hj)
  have vcS := utRt_vcSnapA J2 hx hc W h1 h2 hn hus w VW htt KI.spec
  obtain ⟨eτ, Hτ, vmem⟩ := utRt_vcStepA W hn hus htt hlen KI.spec
  rw [← eτ] at vcS
  exact ⟨vmem, UtKeepA.vcInit (UtKeepA.ofNew KI.spec (utRtBody_lastA hr')) _, utRt_asmAllA J J2 IC KSp KI KH KSc KS rfl K j5 R5 Hτ R6 vcS
    (utRt_domA J2 hx hc (by omega) h2 w ((utRtBody_globA hr').domk.trans Hτ.domk))
    (utRt_ipiA J2 hx hc (by omega) h2 w)
    (bufVs_subA J.bufVs KS.ksb hVs)⟩

end

end

end Fl4ProofsA64.P3
