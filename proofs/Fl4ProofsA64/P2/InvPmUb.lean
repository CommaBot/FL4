/-
# P2 (line P2-A64I, generation 5): the declined prefix words are no rule-7 / rule-8 words for an unbound caller

AArch64 only (hand-written). x86_64's PageMap path (`P2/InvPmLP.lean`, `pm_pathObl`) writes the declined prefix
words (`IoDS`: the current thread's `FAULT_IP`, the node's `CUR_TIME` / `CONSUMED`) under `ownP` through
`wpermV_of_own'` (x86_64 has rule 7 only, void at `K.vcpus = ∅`). AArch64's `ownV` also has rule 8: the registers of a
TCB with a bound VCPU are `lock (vcpuOf t)`'s, `FAULT_IP` among them. So the AArch64 path needs the invoking thread
unbound, the shared [P] `CurUnbound K.vcpuOf (L.curW s)` (`P2/CurUnbound.lean`; enforced by `entry.rs`, bound threads
go to the gate):

* **`IoPre.ds_notSpecial`**: under `IoPre` and `CurUnbound`, no `IoDS` word is `Special` (no VCPU word: VCPU words
  lie in region `.none`, these in a TCB's or a node's region; no bound-guest word: the only TCB is the current
  thread, unbound);
* `notSpecial_of`, `IoPre.node_ns`, `IoPre.slot_ns`, `IoPre.reg_ns`: at a layout without VCPUs (`K.vcpus = ∅`), node
  and slot words, and an unbound current thread's registers, are no `Special` words (the reads of `pm_prune`).

No named premise beyond `CurUnbound` (an argument). No existing statement changes.

Gen 11: **`NsK`** (region not `.none`, no bound TCB → no `Special` word), `nsK_of_nv`, **`nsK_of`** (from
`RegionOKV`, no `K.vcpus = ∅`), `IoPre.node_nsN`, `IoPre.slot_nsN`, `IoPre.reg_nsN`.
-/
import Fl4ProofsA64.P2.AccessIoOwn
import Fl4ProofsA64.P2.OwnMapVcpu
import Fl4ProofsA64.P2.CurUnbound
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout region)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV Special)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV} {s : S}

/-- **The declined prefix words of an unbound caller are no `Special` words** (module docstring). -/
theorem IoPre.ds_notSpecial (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (hK : RegionOKV K)
    (hub : CurUnbound K.vcpuOf (L.curW s)) {x : U64} (hx : IoDS (st := st) s x) : ¬ Special K x := by
  have node_ns : ∀ {b c : U64}, region K.toKLayout b = .node c → ¬ Special K b := by
    intro b c hr
    rintro (⟨v, hv⟩ | ⟨t, ht, -⟩)
    · have h0 := hK.none v _ hv
      rw [hr] at h0
      cases h0
    · rw [hr] at ht
      cases ht
  rcases hx with rfl | rfl | rfl
  · obtain ⟨k, hk, e⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hkv : k.val = 528 := by rw [hk]; simp [layout.reg.FAULT_IP]
    have hr : region K.toKLayout (regA (L.curW s) layout.reg.FAULT_IP) = .tcb (L.curW s) := by
      rw [e]; exact P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)
    rintro (⟨v, hv⟩ | ⟨t, ht, hv, -⟩)
    · have h0 := hK.none v _ hv
      rw [hr] at h0
      cases h0
    · rw [hr] at ht
      injection ht with ht
      subst ht
      exact hv hub
  · exact node_ns (P.lay.node _ _ (P.inNode layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])))
  · exact node_ns (P.lay.node _ _ (P.inNode layout.node.CONSUMED (by simp [layout.node.CONSUMED])))

/-- With no VCPU, a word is `Special` only as a register / `STATE` of a bound TCB. -/
theorem notSpecial_of (nv : K.vcpus = ∅) {b : U64}
    (hg : ∀ t, region K.toKLayout b = .tcb t → K.vcpuOf t = 0#u64) : ¬ Special K b := by
  rintro (⟨v, hv⟩ | ⟨t, ht, hv, -⟩)
  · have h1 : v ∈ K.vcpus := hv.1
    rw [nv] at h1
    exact h1
  · exact hv (hg t ht)

/-- A node word is no `Special` word at a layout without VCPUs. -/
theorem IoPre.node_ns (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (nv : K.vcpus = ∅) {o : U64}
    (ho : o.val < 4288) : ¬ Special K (L.nodeAt s (L.cpu s) o) :=
  notSpecial_of nv fun t ht => by rw [P.lay.node _ _ (P.inNode o ho)] at ht; cases ht

/-- A capability slot's word is no `Special` word at a layout without VCPUs. -/
theorem IoPre.slot_ns (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (nv : K.vcpus = ∅) {p b : U64}
    (hp : p ∈ K.slots) (hb : OwnMap.InW p 32 b) : ¬ Special K b :=
  notSpecial_of nv fun t ht => by rw [P.lay.slotw p hp b hb] at ht; cases ht

/-- A register of an unbound current thread is no `Special` word at a layout without VCPUs. -/
theorem IoPre.reg_ns (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (nv : K.vcpus = ∅)
    (hub : CurUnbound K.vcpuOf (L.curW s)) {r : U64} (hr : r.val < 384) : ¬ Special K (regA (L.curW s) r) := by
  obtain ⟨k, hk, e⟩ := regA_eq P.tA hr
  refine notSpecial_of nv fun t ht => ?_
  rw [e, show core.num.U64.wrapping_add (L.curW s) k = OwnMap.fld (L.curW s) k from rfl,
    P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)] at ht
  injection ht with ht
  subst ht
  exact hub

/-! ## (gen 11) The same without `K.vcpus = ∅` -/

/-- (gen 11) **A word of a region other than `.none`, of no bound TCB, is no `Special` word**: the shape
`notSpecial_of` gives at `K.vcpus = ∅` and `RegionOKV.none` gives with VCPUs (`nsK_of_nv`, `nsK_of`). -/
def NsK (K : KLayoutV) : Prop :=
  ∀ b, region K.toKLayout b ≠ .none → (∀ t, region K.toKLayout b = .tcb t → K.vcpuOf t = 0#u64) → ¬ Special K b

theorem nsK_of_nv (nv : K.vcpus = ∅) : NsK K := fun _ _ hg => notSpecial_of nv hg

/-- (gen 11) **`NsK` from the rule-7 layout facts** (a VCPU's words are region `.none`; `ds_notSpecial`'s pattern). -/
theorem nsK_of (hK : RegionOKV K) : NsK K := by
  rintro b hr hg (⟨v, hv⟩ | ⟨t, ht, hv, -⟩)
  · exact hr (hK.none v b hv)
  · exact hv (hg t ht)

/-- (gen 11) `IoPre.node_ns` at `NsK`. -/
theorem IoPre.node_nsN (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (hN : NsK K) {o : U64}
    (ho : o.val < 4288) : ¬ Special K (L.nodeAt s (L.cpu s) o) := by
  have hr := P.lay.node _ _ (P.inNode o ho)
  exact hN _ (by rw [hr]; simp) fun t ht => by rw [hr] at ht; cases ht

/-- (gen 11) `IoPre.slot_ns` at `NsK`. -/
theorem IoPre.slot_nsN (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (hN : NsK K) {p b : U64}
    (hp : p ∈ K.slots) (hb : OwnMap.InW p 32 b) : ¬ Special K b := by
  have hr := P.lay.slotw p hp b hb
  exact hN _ (by rw [hr]; simp) fun t ht => by rw [hr] at ht; cases ht

/-- (gen 11) `IoPre.reg_ns` at `NsK`. -/
theorem IoPre.reg_nsN (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (hN : NsK K)
    (hub : CurUnbound K.vcpuOf (L.curW s)) {r : U64} (hr : r.val < 384) : ¬ Special K (regA (L.curW s) r) := by
  obtain ⟨k, hk, e⟩ := regA_eq P.tA hr
  have hR : region K.toKLayout (regA (L.curW s) r) = .tcb (L.curW s) := by
    rw [e, show core.num.U64.wrapping_add (L.curW s) k = OwnMap.fld (L.curW s) k from rfl,
      P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)]
  refine hN _ (by rw [hR]; simp) fun t ht => ?_
  rw [hR] at ht
  injection ht with ht
  subst ht
  exact hub

end

end Fl4ProofsA64.P2.PathObl
