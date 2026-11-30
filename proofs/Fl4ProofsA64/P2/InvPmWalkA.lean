/-
# P2 (AArch64, line P2-A64I gen 7): the PageMap decode's walk on another store and the planned leaf

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvPmWalk.lean` (`vsRdG_tr`, `check_vspace_tr`,
`pm_vsRd`) and of the walk half of `P2/InvPmDecRd.lean` (`pm_decWalkC`) without P3: x86_64 reads the walk's words off
its P3 bundle (`SlJAtZ.vsRdX`); here they come from the start fact's [J] `PmVs` (`VsLayA` at the start state,
`P2/PteReachV.lean`) and `GateEp` (the convention `K.ptes = ptesR K m1`, the start memory equal to `m1` on the gate
words). AArch64's PageMap decode checks the root by `check_vspace` (`find_vspace_for_asid` = `find_asid`: the pool
entry tagged `ROOT_S1`) and finds the leaf by `lookup_pt_slot` (the 4-level loop), as the plan does.

* store-generic congruences: `asid_table_gen` (`asid_table` reads `atW` of the store's kernel base),
  `find_asid_raw_congrS`, `body_congrS`, `lookup_congrS` (a loop invariant carries the read agreement),
  `check_vspace_trA`, `unmap_root_of_find` (a root `find_vspace_for_asid` finds is one `unmap_root` names);
* **`pm_walkTr`**: on any store `m'` at `x'` reading every `VsW` word off `K.ptes` as `st` at `s` (with `s`'s kernel
  base), `find_vspace_for_asid` answers as `st` at `s`, and `lookup_pt_slot` from a root it finds too (the ASID-table
  words, the pool entry and every table entry the loop reads are pool / table words of `VsLayA`, no convention word:
  `WalkW`);
* **`pm_leafA`**: at a `PmPreG` state the plan's leaf `e` is the walk's level-3 entry from the root `PmRoot` names,
  `e ∈ K.ptes` (`ptesR_of_run`), `e ≠ 0` (`PmVs`: no table at 0), held, and a `PmRS` / `PmWS` word;
* **`pm_decWalkA`**: at the decode state `s2` (`InvChk`), on a store `gS` reading the walk words as `st`, the walk at
  `s2` on `gS` and on `st` is the walk at `s` (the prefix writes no `VsW` word).

No named premise (the [J] facts are `PmPreG`'s). No existing statement changes.

Gen 11: **`pm_walkTrQ`** (`pm_walkTr` over `GateAgT` for the walk words of a set `Q`; `pm_walkTr` is its
`Q = True` instance), **`gateW_of_regionV`**, **`gateAgT_of`** (`GateAgT` from the gate-word agreement with the
ASID table in no VCPU, no `K.vcpus = ∅`), **`pm_decWalkV`** (`pm_decWalkA` reading only `VsW` words in no VCPU;
`pm_decWalkA` its instance).
-/
import Fl4ProofsA64.P2.InvPmDecRd
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-! ## Store-generic congruences -/

section congr
variable {S' : Type}

/-- `asid_table` reads the ASID-table word `atW` of its store's kernel base. -/
theorem asid_table_gen (m : machine.Store S') (x : S') (i : U64) :
    vspace.asid_table m x i = (do let k ← m.ks_base x; m.read x (atW k i)) := by
  obtain ⟨i1, hi1, hv⟩ := spec_ex_fd (U64.sub_spec (x := 128#u64) (y := 1#u64) (by scalar_tac))
  have e1 : i1 = 127#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  subst e1
  unfold vspace.asid_table obj.ks_get
  rw [eq_of_spec_fd P0.Consts.vspace.N_ASID_POOLS.spec, eq_of_spec_fd P0.Consts.layout.ks.ASID_TABLE.spec]
  simp only [bind_ok, hi1, lift]
  rfl

/-- `find_asid_raw` on two stores agreeing on the ASID-table words and on the pool entry it reads. -/
theorem find_asid_raw_congrS {m1 m2 : machine.Store S'} {x1 x2 : S'} {k asid : U64}
    (hk1 : m1.ks_base x1 = ok k) (hk2 : m2.ks_base x2 = ok k)
    (ht : ∀ i, m1.read x1 (atW k i) = m2.read x2 (atW k i))
    (hp : ∀ i1 pool, asid >>> vspace.ASID_LOW_BITS = ok i1 → m2.read x2 (atW k i1) = ok pool → pool ≠ 0#u64 →
      m1.read x1 (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
        m2.read x2 (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64))) :
    vspace.find_asid_raw m1 x1 asid = vspace.find_asid_raw m2 x2 asid := by
  unfold vspace.find_asid_raw
  refine bind_guard_congr rfl fun _ _ => ?_
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  refine bind_guard_congr rfl fun i1 hi1 => ?_
  rw [asid_table_gen, asid_table_gen, hk1, hk2]
  simp only [bind_ok]
  rw [ht i1]
  refine bind_guard_congr rfl fun pool hpool => ?_
  refine ite_congr rfl (fun _ => rfl) (fun hne => ?_)
  simp only [lift, bind_ok]
  rw [hp i1 pool hi1 hpool hne]

/-- One loop step on two stores agreeing on the slot it reads (at a level `> 0`). -/
theorem body_congrS {m1 m2 : machine.Store S'} {x1 x2 : S'} {va sh sl lv : U64}
    (h : lv > 0#u64 → m1.read x1 sl = m2.read x2 sl) :
    vspace.lookup_pt_slot_loop.body m1 x1 va sh sl lv = vspace.lookup_pt_slot_loop.body m2 x2 va sh sl lv := by
  unfold vspace.lookup_pt_slot_loop.body
  by_cases hl : lv > 0#u64
  · rw [if_pos hl, if_pos hl, h hl]
  · rw [if_neg hl, if_neg hl]

/-- **`lookup_pt_slot` on two stores**, along an invariant of the second store's loop at whose states they read the
slot alike. -/
theorem lookup_congrS {m1 m2 : machine.Store S'} {x1 x2 : S'} {r va : U64} (I : U64 × U64 × U64 → Prop)
    (h0 : ∀ sl, vspace.entry_addr r va vspace.TOP_LEVEL_SHIFT = ok sl → I (vspace.TOP_LEVEL_SHIFT, sl, 3#u64))
    (hrd : ∀ x, I x → x.2.2 > 0#u64 → m1.read x1 x.2.1 = m2.read x2 x.2.1)
    (hI : ∀ x y, I x → vspace.lookup_pt_slot_loop.body m2 x2 va x.1 x.2.1 x.2.2 = ok (ControlFlow.cont y) →
      I y ∧ y.2.2.val < x.2.2.val) :
    vspace.lookup_pt_slot m1 x1 r va = vspace.lookup_pt_slot m2 x2 r va := by
  unfold vspace.lookup_pt_slot
  refine bind_guard_congr rfl fun sl hsl => ?_
  refine bind_guard_congr ?_ (fun _ _ => rfl)
  unfold vspace.lookup_pt_slot_loop
  exact loop_congr_inv (fun x => x.2.2.val) I (fun x hx => body_congrS (hrd x hx)) hI _ (h0 sl hsl)

/-- `check_vspace` of a mapped VSpace cap reads only `find_vspace_for_asid`. -/
theorem check_vspace_trA {m1 m2 : machine.Store S'} {x1 x2 : S'} {root rasid c : U64}
    (hf : vspace.find_vspace_for_asid m1 x1 rasid = vspace.find_vspace_for_asid m2 x2 rasid) :
    vspace.check_vspace m1 x1 (.Pml4 root true rasid) c = vspace.check_vspace m2 x2 (.Pml4 root true rasid) c := by
  unfold vspace.check_vspace
  simp only [↓reduceIte, hf]

/-- A root `find_vspace_for_asid` finds (tag `ROOT_S1`) is one `unmap_root` names. -/
theorem unmap_root_of_find {m : machine.Store S'} {x : S'} {asid root : U64}
    (h : vspace.find_vspace_for_asid m x asid = ok (.Ok root)) :
    vspace.unmap_root m x asid = ok (some (root, false)) := by
  unfold vspace.find_vspace_for_asid vspace.find_asid at h
  unfold vspace.unmap_root
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  rw [hr, bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at h ⊢
    by_cases hv : (v &&& vspace.ROOT_TAG) = vspace.ROOT_S1
    · rw [if_neg (by simp [hv])] at h
      rw [if_pos hv]
      cases ok_inj_ff h
      rfl
    · rw [if_pos (by simp [hv])] at h
      simp at h

end congr

/-! ## The walk at a start state with the VSpace layout -/

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {m1 : U64 → U64}

/-- A pool or table word is a `VsW` word. -/
theorem vsW_ptw (hV : VsLayA st K Pp Tb Lv s) {b : U64} (hb : PtW (Pp ∪ Tb) b) : VsW K.toKLayout b := by
  obtain ⟨hr, hu, -⟩ := hV.gate b hb
  obtain ⟨p, hp, o, ho, h8, rfl⟩ := hb
  have a := (hV.al p hp).1
  refine ⟨?_, hr, hu⟩
  unfold Aligned
  rw [ptw_val hV hp ho]
  omega

/-- An ASID-table word is a `VsW` word, and no convention word. -/
theorem vsW_atW (hV : VsLayA st K Pp Tb Lv s) (i : U64) :
    VsW K.toKLayout (atW K.ksb i) ∧ atW K.ksb i ∉ ptesR K m1 := by
  have hv := atW_val hV.ksf.2 i
  have h1 := and127 i
  have hw : ∃ j : U64, j.val < 128 ∧ (atW K.ksb i).val = K.ksb.val + 772352 + 8 * j.val :=
    ⟨i &&& 127#u64, by omega, hv⟩
  obtain ⟨hr, hu⟩ := hV.tab _ hw
  refine ⟨⟨?_, hr, hu⟩, fun h => h.2.1 (Or.inl hw)⟩
  unfold Aligned
  rw [hv]
  have := hV.ksf.1
  omega

/-- (gen 11) **The walk on any store reading the walk words of a set `Q` as `st` at `s`**, `Q` holding every pool /
table word and every ASID-table word (`pm_walkTr` at `Q = True`; at `Q = ¬ InVcpu` the walk reads no VCPU word), over
the walk-word agreement `GateAgT`. -/
theorem pm_walkTrQ (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    {Q : U64 → Prop} (hQp : ∀ b, PtW (Pp ∪ Tb) b → Q b) (hQa : ∀ i, Q (atW K.ksb i))
    {m' : machine.Store S} {x' : S}
    (hr : ∀ a, VsW K.toKLayout a → a ∉ K.ptes → Q a → m'.read x' a = st.read s a)
    (hk : m'.ks_base x' = st.ks_base s) :
    (∀ asid, vspace.find_vspace_for_asid m' x' asid = vspace.find_vspace_for_asid st s asid) ∧
    ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      vspace.lookup_pt_slot m' x' root va = vspace.lookup_pt_slot st s root va := by
  have hk2 : st.ks_base s = ok K.ksb := by rw [L.ks_base_eq, hV.ksb]
  refine ⟨fun asid => ?_, fun asid root va hf => ?_⟩
  · have hp : ∀ i1 pool, asid >>> vspace.ASID_LOW_BITS = ok i1 → st.read s (atW K.ksb i1) = ok pool →
        pool ≠ 0#u64 → m'.read x' (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
          st.read s (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
      intro i1 pool hi1 hpool hne
      rw [L.read_eq, hag.atw] at hpool
      have ep := ok_inj_ff hpool
      subst ep
      have hP := (gate_poolT hV hag hi1 hne).1
      have hm := and511 asid
      have hb : PtW (Pp ∪ Tb) (wa (m1 (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) :=
        ⟨_, Or.inl hP, _, by rw [mul8_val hm]; omega, by rw [mul8_val hm]; omega, rfl⟩
      refine hr _ (vsW_ptw hV hb) ?_ (hQp _ hb)
      rw [he]
      exact fun h => h.2.1 (Or.inr (Or.inl ⟨asid, i1, _, hi1, asid_table_mem m1 K.ksb i1, hne, rfl⟩))
    have ht : ∀ i, m'.read x' (atW K.ksb i) = st.read s (atW K.ksb i) := fun i =>
      hr _ (vsW_atW (m1 := m1) hV i).1 (by rw [he]; exact (vsW_atW hV i).2) (hQa i)
    have e := find_asid_raw_congrS (m1 := m') (x1 := x') (m2 := st) (x2 := s) (k := K.ksb) (asid := asid)
      (hk.trans hk2) hk2 ht hp
    unfold vspace.find_vspace_for_asid vspace.find_asid
    rw [e]
  · have hn : vspace.unmap_root memSt (m1, K.ksb) asid = ok (some (root, false)) := by
      rw [← (named_tbT hV hag (r := root) (hi := false)).1]; exact unmap_root_of_find hf
    have hrN : NamedM m1 K.ksb root := ⟨asid, false, hn⟩
    refine lookup_congrS (LoopReach m1 K.ksb root va) (fun sl hsl => ⟨_, hsl, rfl, rfl, Relation.ReflTransGen.refl⟩)
      (fun x hx hl => ?_) (fun x y hx hc => ?_)
    · obtain ⟨-, -, p, hp, -, o, ho, h8, ex⟩ := reach_lkIT hV hag hrN hx
      refine hr _ (vsW_ptw hV ⟨p, Or.inr hp, o, ho, h8, ex⟩) ?_ (hQp _ ⟨p, Or.inr hp, o, ho, h8, ex⟩)
      rw [he]
      exact fun h => h.2.1 (Or.inr (Or.inr ⟨root, va, x.1, x.2.2, hrN, hx, fun h0 => by rw [h0] at hl; simp at hl⟩))
    · have eb : vspace.lookup_pt_slot_loop.body st s va x.1 x.2.1 x.2.2 =
          vspace.lookup_pt_slot_loop.body memSt (L.mem s, K.ksb) va x.1 x.2.1 x.2.2 := by
        simp only [vspace.lookup_pt_slot_loop.body, L.read_eq, memSt_read]
      rw [eb, (reach_stepT hV hag hrN hx).1] at hc
      have hy := ((post_of_ok (reach_stepT hV hag hrN hx).2 hc).1 y rfl).2
      obtain ⟨x0, he0, h1, h2, hR⟩ := hx
      exact ⟨⟨x0, he0, h1, h2, hR.tail hc⟩, hy⟩

/-- **The walk on any store reading the walk words as `st` at `s`** (module docstring). -/
theorem pm_walkTr (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) (he : K.ptes = ptesR K m1)
    {m' : machine.Store S} {x' : S}
    (hr : ∀ a, VsW K.toKLayout a → a ∉ K.ptes → m'.read x' a = st.read s a)
    (hk : m'.ks_base x' = st.ks_base s) :
    (∀ asid, vspace.find_vspace_for_asid m' x' asid = vspace.find_vspace_for_asid st s asid) ∧
    ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      vspace.lookup_pt_slot m' x' root va = vspace.lookup_pt_slot st s root va :=
  pm_walkTrQ hV (GateAgT.of hV hag) he (Q := fun _ => True) (fun _ _ => trivial) (fun _ => trivial)
    (fun a h1 h2 _ => hr a h1 h2) hk

/-- `GateAg` from the epoch data (x86_64 `gateAg_of_ep`). -/
theorem gateAgA {s : S} (h : GateEp st K s) :
    ∃ m1, (K.vcpus = ∅ ∧ K.ptes = ptesR K m1) ∧ GateAg st K m1 s := by
  obtain ⟨-, m1, ⟨nv, he⟩, hg⟩ := h
  exact ⟨m1, ⟨nv, he⟩, fun w hr hp hu ha => hg w (gateW_of_region hr (by rw [he]; exact hp) nv) ha hu⟩

/-- (gen 11) **A region-`.none` word off the PTE set and in no VCPU is `GateW`** (`gateW_of_region` without
`K.vcpus = ∅`: a guest word lies in a TCB's region). -/
theorem gateW_of_regionV {x : U64} (hr : OwnMap.region K.toKLayout x = .none) (hp : x ∉ K.ptes)
    (hv : ¬ ∃ v, InVcpu K.toKLayoutV v x) : GateW K x := by
  intro m
  have hs : ¬ Special K.toKLayoutV x := by
    rintro (h | ⟨t, ht, -⟩)
    · exact hv h
    · rw [hr] at ht; cases ht
  rw [ownP_off hp, OwnMapV.ownV_off hs]
  unfold OwnMap.own
  rw [hr]

/-- (gen 11) **The walk-word agreement from an epoch agreement on the gate words** (no `K.vcpus = ∅`): the pools' and
tables' words are in no VCPU (`VsLayA.gate`), the ASID-table words by `hvt`. -/
theorem gateAgT_of (hV : VsLayA st K Pp Tb Lv s) (hvt : ∀ i, ¬ ∃ v, InVcpu K.toKLayoutV v (atW K.ksb i))
    (he : K.ptes = ptesR K m1) (hg : ∀ x, GateW K x → Aligned x → x ∉ K.user → L.mem s x = m1 x) :
    GateAgT st K Pp Tb m1 s := by
  refine ⟨fun b hb hn => ?_, fun i => ?_⟩
  · obtain ⟨hr, hu, hv⟩ := hV.gate b hb
    exact hg b (gateW_of_regionV hr (by rw [he]; exact hn) hv) (vsW_ptw hV hb).1 hu
  · obtain ⟨hw, hn⟩ := vsW_atW (m1 := m1) hV i
    exact hg _ (gateW_of_regionV hw.2.1 (by rw [he]; exact hn) (hvt i)) hw.1 hw.2.2

end walk

/-! ## The planned leaf and the decode's walk -/

section leaf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **The planned leaf at a `PmPreG` state** (module docstring). -/
theorem pm_leafA {s : S} (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) :
    ∃ (x0 root rasid e : U64), Array.index_usize p.extra 0#usize = ok x0 ∧ x0 ≠ 0#u64 ∧ x0 ∈ K.slots ∧
      obj.Slot.cap st x0 s = ok (.Pml4 root true rasid) ∧
      vspace.find_vspace_for_asid st s rasid = ok (.Ok root) ∧
      ¬ L.mem s (regA (L.curW s) layout.reg.X2) > fl4_abi.consts.USER_TOP ∧
      vspace.lookup_pt_slot st s root (L.mem s (regA (L.curW s) layout.reg.X2)) =
        ok { slot := e, shift := vspace.PAGE_BITS } ∧
      e ∈ K.ptes ∧ e ≠ 0#u64 ∧ Locks s e ∧ PmRS st K Locks s e ∧ PmWS st K Locks s e := by
  obtain ⟨⟨-, hq, hG⟩, hEx, hRt, Pp, Tb, Lv, hV, h0T⟩ := hE
  have Pb := hq.1.1.1
  obtain ⟨⟨-, ⟨t, info, ex, ht, hi, hpw⟩, harm, hlk⟩, -⟩ := hq
  have et : t = L.curW s := by rw [cur_thread_ok] at ht; exact (ok_inj_ff ht).symm
  subst et
  rw [(harm _ info (cur_thread_ok s) hi).1] at hpw
  obtain ⟨-, -, -, -, root, rasid, -, x0, e, -, hx0, hx00, hcx, hpe, -, hpte, -⟩ := plan_with_mapF hpw
  rw [← (plan_with_kp hpw).2] at hx0
  obtain ⟨x0', hx0', hxK⟩ := pmEx_slots Pb hEx
  rw [hx0] at hx0'
  obtain rfl := ok_inj_ff hx0'
  have hf := hRt x0 root rasid hx0 hcx
  unfold localinv.page_entry at hpe
  by_cases hu : L.mem s (regA (L.curW s) layout.reg.X2) > fl4_abi.consts.USER_TOP
  · rw [if_pos hu] at hpe; simp at hpe
  rw [if_neg hu] at hpe
  unfold vspace.small_page_entry at hpe
  obtain ⟨lu, hlu, hpe⟩ := bind_eq_ok hpe
  have hl : vspace.lookup_pt_slot st s root (L.mem s (regA (L.curW s) layout.reg.X2)) =
      ok { slot := e, shift := vspace.PAGE_BITS } := by
    by_cases hs : lu.shift = vspace.PAGE_BITS
    · rw [if_pos hs] at hpe
      have e1 : lu.slot = e := by simpa using ok_inj_ff hpe
      rw [hlu]
      obtain ⟨sl, sh⟩ := lu
      simp only at hs e1
      subst hs e1
      rfl
    · rw [if_neg hs] at hpe; simp at hpe
  obtain ⟨m1, ⟨-, he⟩, hag⟩ := gateAgA hG
  have hR : e ∈ ptesR K m1 := ptesR_of_run hV hag (unmap_root_of_find hf) hl
  have hpt : e ∈ K.ptes := by rw [he]; exact hR
  have hne : e ≠ 0#u64 := by
    obtain ⟨q, hqT, -, o, ho, -, eq⟩ := ptesR_sub hV hag e hR
    intro h0
    have hv := ptw_val hV (Or.inr hqT) ho
    rw [← eq, h0] at hv
    have hq0 : q = 0#u64 := UScalar.eq_of_val_eq (by simp at hv ⊢; omega)
    exact h0T (hq0 ▸ hqT)
  obtain ⟨hn, hle⟩ := hpte hne
  have hlk' := hlk _ e hn hle
  exact ⟨x0, root, rasid, e, hx0, hx00, hxK, hcx, hf, hu, hl, hpt, hne, hlk',
    ⟨hR.2.2.2.1, hR.2.2.2.2.1, rpermP_pte hpt hlk'⟩, ⟨hR.2.2.2.1, wpermP_pte hpt hlk'⟩⟩

/-- The walk at the decode state on `st` is the walk at the entry (the prefix writes no `VsW` word). -/
theorem pm_walkS2 (hA : P0.ArchTotal ar) {s : S} {a : A} {nx : U64} {s1 s2 : S} {a1 : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1) :
    (∀ asid, vspace.find_vspace_for_asid st s2 asid = vspace.find_vspace_for_asid st s asid) ∧
    ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      vspace.lookup_pt_slot st s2 root va = vspace.lookup_pt_slot st s root va := by
  obtain ⟨⟨-, hq, hG⟩, -, -, Pp, Tb, Lv, hV, -⟩ := hE
  have Pb := hq.1.1.1
  obtain ⟨-, es1, eu, -, -, -, -⟩ := C
  have w0 := prefix_writes ar hA Pb.tp Pb.np Pb.cT es1 eu
  have hrs : ∀ b, VsW K.toKLayout b → b ∉ K.ptes → st.read s2 b = st.read s b := fun b hb _ => by
    rw [L.read_eq, L.read_eq, w0.2.2 b hb.1 (Pb.vs_notPreW hb)]
  have hks : st.ks_base s2 = st.ks_base s := by rw [L.ks_base_eq, L.ks_base_eq, w0.1]
  obtain ⟨m1, ⟨-, he⟩, hag⟩ := gateAgA hG
  exact pm_walkTr hV hag he hrs hks

/-- (gen 11) **`pm_decWalkA` with the walk read set narrowed to the words in no VCPU** (no `K.vcpus = ∅`; the
ASID-table words are in no VCPU by `hvt`): `gS` need read as `st` only the `VsW` words off `K.ptes` in no VCPU. -/
theorem pm_decWalkV (hA : P0.ArchTotal ar) {s : S} {R : U64 → Prop} {gS : machine.Store S} [GRd gS st R]
    {a : A} {nx : U64} {s1 s2 : S} {a1 : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hvt : ∀ i, ¬ ∃ v, InVcpu K.toKLayoutV v (atW K.ksb i))
    (hR : ∀ b, VsW K.toKLayout b → b ∉ K.ptes → (¬ ∃ v, InVcpu K.toKLayoutV v b) → R b) :
    (∀ asid, vspace.find_vspace_for_asid gS s2 asid = vspace.find_vspace_for_asid st s asid ∧
      vspace.find_vspace_for_asid st s2 asid = vspace.find_vspace_for_asid st s asid) ∧
    ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      vspace.lookup_pt_slot gS s2 root va = vspace.lookup_pt_slot st s root va ∧
      vspace.lookup_pt_slot st s2 root va = vspace.lookup_pt_slot st s root va := by
  obtain ⟨⟨-, hq, hG⟩, -, -, Pp, Tb, Lv, hV, -⟩ := hE
  have Pb := hq.1.1.1
  obtain ⟨-, es1, eu, -, -, -, -⟩ := C
  have w0 := prefix_writes ar hA Pb.tp Pb.np Pb.cT es1 eu
  have hrs : ∀ b, VsW K.toKLayout b → b ∉ K.ptes → st.read s2 b = st.read s b := fun b hb _ => by
    rw [L.read_eq, L.read_eq, w0.2.2 b hb.1 (Pb.vs_notPreW hb)]
  have hrg : ∀ b, VsW K.toKLayout b → b ∉ K.ptes → (¬ ∃ v, InVcpu K.toKLayoutV v b) →
      gS.read s2 b = st.read s b := fun b hb hp hv => (gst_read (hR b hb hp hv)).trans (hrs b hb hp)
  have hks : st.ks_base s2 = st.ks_base s := by rw [L.ks_base_eq, L.ks_base_eq, w0.1]
  have hkg : gS.ks_base s2 = st.ks_base s := by rw [gst_ks_base]; exact hks
  obtain ⟨-, m1, ⟨-, he⟩, hg⟩ := hG
  have hag := gateAgT_of hV hvt he hg
  have hQp : ∀ b, PtW (Pp ∪ Tb) b → ¬ ∃ v, InVcpu K.toKLayoutV v b := fun b hb => (hV.gate b hb).2.2
  have T1 := pm_walkTrQ hV hag he hQp hvt hrg hkg
  have T2 := pm_walkTrQ hV hag he hQp hvt (fun b hb hp _ => hrs b hb hp) hks
  exact ⟨fun asid => ⟨T1.1 asid, T2.1 asid⟩, fun asid root va hf => ⟨T1.2 asid root va hf, T2.2 asid root va hf⟩⟩

/-- **The decode's walk at the decode state** (module docstring): on `gS` reading the walk words as `st`, and on `st`
itself, `find_vspace_for_asid` and `lookup_pt_slot` (from a root `find_vspace_for_asid` finds at `s`) at `s2` answer
as `st` at `s`. -/
theorem pm_decWalkA (hA : P0.ArchTotal ar) {s : S} {R : U64 → Prop} {gS : machine.Store S} [GRd gS st R]
    {a : A} {nx : U64} {s1 s2 : S} {a1 : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hR : ∀ b, VsW K.toKLayout b → b ∉ K.ptes → R b) :
    (∀ asid, vspace.find_vspace_for_asid gS s2 asid = vspace.find_vspace_for_asid st s asid ∧
      vspace.find_vspace_for_asid st s2 asid = vspace.find_vspace_for_asid st s asid) ∧
    ∀ asid root va, vspace.find_vspace_for_asid st s asid = ok (.Ok root) →
      vspace.lookup_pt_slot gS s2 root va = vspace.lookup_pt_slot st s root va ∧
      vspace.lookup_pt_slot st s2 root va = vspace.lookup_pt_slot st s root va :=
  pm_decWalkV hA hE C (fun _ ⟨_, hv⟩ => not_inVcpu_empty hE.1.2.2.nv hv) (fun b hb hp _ => hR b hb hp)

end leaf

end
end Fl4ProofsA64.P2.E2EP
