/-
# P2 (line P2-A64I, generation 9): the PTE-arm Delete block under AArch64 rules 8 / 9 (`IoRSPA`, `IoWSPA`, `delAccPA`)

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvDelPteP.lean` (invj gen 6). x86_64's read set
`IoRSP` is `IoRS` minus the unlocked leaves and its write set `IoWSP` is `IoWS` plus the locked leaves; under AArch64's
`ownV` (rule 8: a bound guest's registers and `STATE` are its VCPU lock's) every `IoRS` / `IoWS` word of another
bound thread is a `Special` word, so the AArch64 sets carry the tags of the PageMap path (gens 6-7):

* **`IoRSPA K Locks s`**: `IoRS` minus every unlocked leaf, and `NoGuestO` (a rule-8 offset of a TCB only for the
  caller); **`IoWSPA`**: the `IoWS` words that are no `Special` word, and the locked leaves;
* **`ioRSR_PA`**: an `IoRSR` word (`P2/InvDelPteIoR.lean`) is an `IoRSPA` word, under the convention
  `K.ptes = ptesR K m1` (a leaf is region `.none` and no kernel-global word);
* the ownership obligations under `ownP`: **`ioRSPV_rperm`** (a leaf by `rpermP_pte`; off the leaves `ownP` is
  `ownV`, which is `own` at a tagged word in no VCPU for an unbound caller: `notSpecial_of_noGuestO`),
  **`ioWSPA_wperm`**, `ioWSPA_aligned`; `IoPre.ioWrDN` (`IoWr` at `IoWSPA`: node, the caller's registers, the SC ring
  and `CONSUMED` are no `Special` words, at `NsK`);
* **`delAccPA`**: the PTE-arm decode block and reply on any store reading `IoRSPV s` and writing `IoWSPA s` run as on
  `st`, at an entry with the VSpace layout (`VsLayA`, no table at 0: the [J] `PmVs` facts), the walk-word agreement
  (`GateAgT`) and the [J] `VcKsA` / `VcTabA`, by `delAcc2XR` (generated, the per-word-write block over the tagged
  reads) with `X = VsX K`: the leaf `e` is in `K.ptes` (`ptesR_of_speT`), the walk reads no leaf and no VCPU word
  (`vsJXV`), the slot words and the caller's `STATE` it writes are no `Special` words (`IoPre.slotW_nsN`,
  `IoPre.st_nsN` at `nsK_of hK.base`).

Inputs: `CurUnbound` of the caller (`GateEp`'s), `RegionOKP`, `UserOKP`, [J] `VcKsA`, [J] `VcTabA`. New module.

Gen 11 (Architect 05:06Z note 1): **`IoRSPV`** (`IoRSPA` off the VCPUs' words), **`ioRSPV_rperm`**, `ioRSR_PV`,
`IoPre.slotW_nsN`, `IoPre.ioWrDN`, `delAccPW` (the block's write facts at `NsK`).
Gen 12 (Architect 05:53Z, in place, no `K.vcpus = ∅` versions kept): `delAccPA` is gen 11's `delAccPV` (statement:
`[GRd gS st IoRSPV]`, `GateAgT`, `VcKsA`, `VcTabA` in place of `[GRd gS st IoRSPA]`, `GateAg`, `K.vcpus = ∅`);
removed: gen 9's `delAccPA`, `ioRSPA_rperm`, `IoPre.slotW_ns`, `IoPre.ioWrD`, gen 11's `vcKsA_of_nv`,
`vcTabA_of_nv`, `notSpecial_of_noGuestOV` (folded into `notSpecial_of_noGuestO`, `P2/IoRSRA.lean`); `VcKsA`,
`VcTabA`, `VcKsA.ks_not` moved to `P2/InvPmUb.lean`, `VcTabA.atW` to `P2/InvPmWalkA.lean` (statements unchanged).
-/
import Fl4ProofsA64.P2.InvDelPteAcc2XR
import Fl4ProofsA64.P2.InvDelPteGA
import Fl4ProofsA64.P2.InvPmS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.OwnMap (KLayout own region TcbSlot NullOrFrame)

section sets
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {K : KLayoutP}

variable (st) in
/-- **The AArch64 PTE arm's read set**: `IoRS` minus every unlocked leaf, tagged `NoGuestO` (rule 8). -/
def IoRSPA (K : KLayoutP) (Locks : S → U64 → Prop) (s : S) (b : U64) : Prop :=
  IoRS (st := st) K.toKLayout Locks s b ∧ (b ∈ K.ptes → Locks s b) ∧ NoGuestO (L := L) K.toKLayout s b

variable (st) in
/-- **The AArch64 PTE arm's write set**: the `IoWS` words that are no `Special` word, and the locked leaves. -/
def IoWSPA (K : KLayoutP) (Locks : S → U64 → Prop) (s : S) (b : U64) : Prop :=
  (IoWS (st := st) K.toKLayout Locks s b ∧ ¬ Special K.toKLayoutV b) ∨ (b ∈ K.ptes ∧ Locks s b)

/-- A word of region `.none` is tagged. -/
theorem noGuestO_none {s : S} {b : U64} (h : region K.toKLayout b = .none) : NoGuestO (L := L) K.toKLayout s b :=
  fun t ht _ => by rw [h] at ht; cases ht

/-- **An `IoRSR` word is an `IoRSPA` word** under the convention. -/
theorem ioRSR_PA {m1 : U64 → U64} (hconv : K.ptes = ptesR K m1) {Locks : S → U64 → Prop} {s : S} {x : U64}
    (h : IoRSR st K.toKLayout Locks s x) : IoRSPA st K Locks s x := by
  refine ⟨h.1, fun hx => ?_, h.2.2⟩
  rw [hconv] at hx
  rcases h.2.1 with hr | ⟨o, ho, ex⟩
  · exact absurd hx.2.2.1 hr
  · exact absurd ex (hx.2.2.2.2.2.2 o ho)

variable (st) in
/-- (gen 11) **The narrowed AArch64 PTE-arm read set**: `IoRSPA` off the VCPUs' words (a leaf is in no VCPU,
`RegionOKP.novcpu`). -/
def IoRSPV (K : KLayoutP) (Locks : S → U64 → Prop) (s : S) (b : U64) : Prop :=
  IoRSPA st K Locks s b ∧ (b ∉ K.ptes → ¬ ∃ v, InVcpu K.toKLayoutV v b)

/-- (gen 11) **`read_own` for `IoRSPV`** for an unbound caller: no `K.vcpus = ∅`. -/
theorem ioRSPV_rperm {Locks : S → U64 → Prop} {s : S} (hub : CurUnbound K.vcpuOf (L.curW s))
    {b : U64} (h : IoRSPV st K Locks s b) : PathObl.RPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) b := by
  by_cases hb : b ∈ K.ptes
  · exact rpermP_pte hb (h.1.2.1 hb)
  · refine rpermP_of_V hb ?_
    have h3 := h.1.1.2.2
    unfold PathObl.RPerm PathObl.GateOnly at h3 ⊢
    rw [ownV_off (notSpecial_of_noGuestO (K := K.toKLayoutV) (h.2 hb) hub h.1.2.2)]
    exact h3

/-- (gen 11) **An `IoRSR` word is an `IoRSPV` word** under the convention, the rule-7 layout and `VcKsA` (a word
of a region other than `.none` is in no VCPU, `RegionOKV.none`; a kernel-global word by `VcKsA`). -/
theorem ioRSR_PV {m1 : U64 → U64} (hconv : K.ptes = ptesR K m1) (hK : RegionOKV K.toKLayoutV)
    (hks : VcKsA K.toKLayoutV) {Locks : S → U64 → Prop} {s : S} {x : U64}
    (h : IoRSR st K.toKLayout Locks s x) : IoRSPV st K Locks s x := by
  refine ⟨ioRSR_PA hconv h, fun _ => ?_⟩
  rcases h.2.1 with hr | ⟨o, ho, ex⟩
  · exact fun ⟨v, hv⟩ => hr (hK.none v x hv)
  · exact hks.ks_not h.1.1 ho ex

/-- **`write_own` for `IoWSPA`.** -/
theorem ioWSPA_wperm (hK : RegionOKP K) {Locks : S → U64 → Prop} {s : S} {b : U64}
    (h : IoWSPA st K Locks s b) : PathObl.WPerm (ownP K) (L.cpu s) (Locks s) (L.mem s) b := by
  rcases h with ⟨h, hns⟩ | ⟨hb, hl⟩
  · refine wpermP_of_V hK ?_
    have h2 := h.2
    unfold PathObl.WPerm at h2 ⊢
    rw [ownV_off hns]
    exact h2
  · exact wpermP_pte hb hl

theorem ioWSPA_aligned (hU : UserOKP K) {Locks : S → U64 → Prop} {s : S} {b : U64}
    (h : IoWSPA st K Locks s b) : Aligned b := by
  rcases h with ⟨h, -⟩ | ⟨hb, -⟩
  · exact h.1
  · exact (hU.kern b hb).1

variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

/-- (gen 11) A capability-slot word is no `Special` word at `NsK`. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.slotW_nsN (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hN : NsK K.toKLayoutV) {b : U64} (h : SlotW K.toKLayout b) : ¬ Special K.toKLayoutV b := by
  obtain ⟨q, hq, hin⟩ := h
  exact P.slot_nsN hN hq hin

/-- (gen 11) **`IoWr` at `IoWSPA` at `NsK`** (`IoPre.ioWrD` without `K.vcpus = ∅`). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.ioWrDN (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hN : NsK K.toKLayoutV) (hub : CurUnbound K.vcpuOf (L.curW s)) {Locks : S → U64 → Prop} :
    IoWr st (IoWSPA st K Locks s) Z s := by
  have nsc : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → ¬ Special K.toKLayoutV b := fun b hb => by
    have hr := P.lay.scw _ _ (P.hSc _ P.cscS) b hb
    exact hN _ (by rw [hr]; simp) fun t ht => by rw [hr] at ht; cases ht
  obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc _ P.cscS
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hwv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  exact ⟨fun o h1 h2 => Or.inl ⟨(P.nd (Locks := Locks) o h1 h2).2, P.node_nsN hN h1⟩,
    fun r hr => Or.inl ⟨(P.reg (Locks := Locks) hr).2, P.reg_nsN hN hub hr⟩,
    fun b ha hb => Or.inl ⟨(P.cscacc (Locks := Locks)).wr b ha hb, nsc b hb.inSC⟩,
    Or.inl ⟨(P.cscacc (Locks := Locks)).cons, nsc _ ⟨by rw [hwv]; omega, by rw [hwv, hcv]; omega⟩⟩⟩

end sets

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (gen 11) **The write facts of the PTE-arm block** on a store writing `IoWSPA s` as `st`, at `NsK`: the locked
slot words, `dest`'s `CAP0 := 0`, the caller's `STATE` and `IoWr` (no `K.vcpus = ∅` at `NsK = nsK_of hK.base`). -/
theorem delAccPW {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {s : S} {K : KLayoutP}
    {gS : machine.Store S} [GWr gS st (IoWSPA st K Locks s)] (hN : NsK K.toKLayoutV)
    (hub : CurUnbound K.vcpuOf (L.curW s))
    (P : IoPre st K.toKLayout K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s) :
    (∀ q o, q ∈ K.slots → Locks s q → o.val < 32 → o.val % 8 = 0 → 8 ≤ o.val →
      (16 ≤ o.val ∨ (¬ TcbSlot K.toKLayout q ∧ NullOrFrame (L.mem s q))) →
      IoWSPA st K Locks s (core.num.U64.wrapping_add q o)) ∧
    (∀ q, q ∈ K.slots → Locks s q → ¬ TcbSlot K.toKLayout q → NullOrFrame (L.mem s q) →
      ∀ x, gS.write x q 0#u64 = st.write x q 0#u64) ∧
    (∀ v, v = sched.TS_RESTART ∨ v = sched.TS_RUNNING → SWr gS st (L.curW s) v) ∧
    IoWr st (IoWSPA st K Locks s) K.heap.scBits s := by
  have hL : Slot8 K.toKLayout := fun q hq => ⟨P.lay.slot8 q hq, P.lay.slotf q hq⟩
  refine ⟨fun q o hq hl ho h8 _ hd => Or.inl ⟨(P.lockSlot hq hl ho h8).2 hd, P.slotW_nsN hN (slotW_of hL hq ho)⟩,
    fun q hq hl hT hn x => ?_, fun _ _ => SWr.of_W (Or.inl ⟨(P.stw (Locks := Locks)).2, P.st_nsN (K := K.toKLayoutV) hN hub⟩),
    P.ioWrDN hN hub⟩
  have hw' : IoWSPA st K Locks s (core.num.U64.wrapping_add q 0#u64) :=
    Or.inl ⟨(P.lockSlot hq hl (o := 0#u64) (by simp) (by simp)).2 (Or.inr ⟨hT, hn⟩),
      P.slotW_nsN hN (slotW_of hL hq (by simp))⟩
  rw [wadd_zero (hL q hq).2] at hw'
  exact gst_write hw'

/-- (P2-A64I gen 9; gen 12: gen 11's `delAccPV`, in place, no `K.vcpus = ∅`) **The PTE-arm Delete decode block and
its reply on any store reading the narrowed `IoRSPV s` (no VCPU word) and writing `IoWSPA s`** run as on `st`
(run-relative), at an entry with the VSpace layout, the walk-word agreement `GateAgT` and the two [J] VCPU placements
`VcKsA` / `VcTabA` (the walk reads no VCPU word: `vsJXV`; the slot / node / register / SC / `STATE` writes are no
`Special` words by `nsK_of hK.base`). -/
theorem delAccPA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {s : S} {a : A}
    {nx : U64} {s1 s2 : S} {a1 : A} {length buf : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat}
    {m1 : U64 → U64} {gS : machine.Store S} [GRd gS st (IoRSPV st K Locks s)] [GWr gS st (IoWSPA st K Locks s)]
    (hV : VsLayA st K Pp Tb Lv s) (h0T : 0#u64 ∉ Tb) (hag : GateAgT st K Pp Tb m1 s) (hconv : K.ptes = ptesR K m1)
    (hks : VcKsA K.toKLayoutV) (hvt : VcTabA K.toKLayoutV)
    (hub : CurUnbound K.vcpuOf (L.curW s)) (hK : RegionOKP K) (hU : UserOKP K)
    (P : IoPre st K.toKLayout K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (E : DelEntP st K.toKLayout Cs Locks p s) (hsl : p.slot ∈ K.slots) (hlen : ¬ length < 2#u64)
    (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 fl4_abi.label.CNodeDelete length p.slot cap true true true false
      buf p.extra = ok y) :
    syscall.decode_invocation gS ar s2 a1 fl4_abi.label.CNodeDelete length p.slot cap true true true false
      buf p.extra = ok y ∧
    ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z → invRep gS (L.curW s) y.2.1 y.2.2 y.1 = ok z := by
  obtain ⟨hwS, hw0, hst, hW⟩ := delAccPW (gS := gS) (nsK_of hK.base) hub P
  have hle : ∀ e, e ∈ K.ptes → VsW K.toKLayout e := fun b hb => ⟨(hU.kern b hb).1, hK.none b hb, (hU.kern b hb).2⟩
  exact delAcc2XR (X := VsX K) hA P hW hwS hw0 hst E hsl hlen (vsJXV hV hag hconv h0T hvt.atW)
    (fun b h => h.elim (hle b) And.left) (fun b h => ioRSR_PV hconv hK.base hks h)
    (fun b hv hn => ⟨⟨VsW.ioRS hv, fun h => absurd (Or.inl h) hn, noGuestO_none hv.2.1⟩,
      fun _ hvc => hn (Or.inr ⟨hv, hvc⟩)⟩)
    (fun _ _ e he hl => ⟨⟨VsW.ioRS (leafVsWT hV hag he), fun _ => hl, noGuestO_none (leafVsWT hV hag he).2.1⟩,
      fun hn => absurd (by rw [hconv]; exact ptesR_of_speT hV hag he) hn⟩)
    (fun _ _ _ he => leafVsWT hV hag he)
    (fun _ _ _ he hl => Or.inr ⟨by rw [hconv]; exact ptesR_of_speT hV hag he, hl⟩) C hcap hy

end acc

end Fl4ProofsA64.P2.E2EP
