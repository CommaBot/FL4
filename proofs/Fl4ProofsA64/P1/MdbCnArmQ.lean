/-
P1 (aarch64, gen 137): **the CNode arms to `ArmQI`** (Architect ruling of gen 137, item 3 of gen 136 / item 1 of
gen 137: CNode Copy / Mint / Move / Mutate / Rotate; crates/fl4-core/src/cnode.rs).

* **The write footprint is exact** (no `SlotTy` widening needed): MdbLiveC's `CnP` steps (`cdt.move_cap.cnS`,
  `insert_with_cap.cnS`, `swap.cnS`) are generic in their `OSOK`, so at MdbAsidA's `OSOK.inOS` (`T = ∅`, `Ω` = the
  `OS` slot words, `Sg = ∅`) the decode writes only `OS` slot words and the restart's two words (the current
  thread's `STATE`, the core's `SCHED_ACTION`). With `VrOK` (`TabF`) no ASID-table word is written: the table words
  lie in no `OS` slot, no TCB and no node. This is the 03:05Z exact-footprint route (`InOS OS` and the two restart
  words are `KsFoot` words); no arm statement changes.
* **`AsidPool` caps exactly kept** (for `PoolNamed` / `PoolIdx`): **`ApE d c`** (an `AsidPool` source comes out
  unchanged) through `mask_cap_rights` / `update_cap_data` / `derive_cap` / `copied_cap` (MdbTreeD's `uaG`, MdbTreeC's
  `uaMG`), with MdbFrE's `FE` (kind kept) **`ApI d c`** (`d` is `AsidPool p b` iff `c` is); **`ApMap`** (the same
  `AsidPool` caps, both directions) through `move_cap` / `insert_with_cap` / `swap` (`ApMap.mv` / `ins` / `sw`).
* **`BlkOK` through the decode**: the restart by QueueInvoke's `restart_blk` at `set_thread_state`'s equation
  (MdbCopyD's `genR`, MdbRot's `genPR`, gen 137), the cap writes by QueueSlots7's `blk_of_capw`. The invariant
  **`CnQ`** (`ApMap` from the start ∧ `BlkOK`) and its four steps **`cpMvQ`**, **`cpInsQ`**, **`rtSwQ`**, **`rtMvQ`**;
  the decode top **`cnode.decode.cnode_q`** (with `CnP` at the exact footprint).
* Tops **`syscall.decode_invocation.cnode_armQ`** / **`cnode_armQI`**: the CNode arms to `ArmQ` / `ArmQI` at the
  decode's own heap and slots (`SysL ∧ SymL` by MdbLiveD's `cnode_symL`, `VcCap` by MdbVcCap's `cnode_vcc`, `PoolOff`
  / `PoolNamed` / `PoolIdx` by the kept table words and `ApMap`, `PoolIdx.of_frame`); `hvr` is `DelIn.del.vr`.
* (gen 143) **`cnode_armQIK`**: `cnode_armQI` posting `ArmQI ∧ TabKeep` (MdbTabKeep; the base and the table words
  the proof already kept); the body moved, `cnode_armQI` its `.1` projection, statement unchanged.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`syscall.decode_invocation.cnode_armQIKAt`** post
MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved,
and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

(gen 160) `cnode_armQIKAt` gives `ArmQIAt`'s `PtCap` clause by MdbCapI's `cnode_ciA` at MdbPtCapA's `PtSrc s`
(`PtSrc.al`), as S1A's `cnode_ptc` at `PtCapP`.

(A64-S1A gen 37) the carry is MdbPtCapA's `CapSrc s` (`CapSrc.al`), giving `ArmQIAt`'s cap-source clause by
`CapSrc.inv`.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `cnode_armQIKAt` also posts the `ArmVsK` it builds (last conjunct).

Named premises: none. Case facts: none new (`PoolOff`, `PoolNamed`, `PoolIdx` as ruled).
-/
import Fl4ProofsA64.P1.S1aPoolRt
import Fl4ProofsA64.P1.MdbPoolIdx
import Fl4ProofsA64.P1.MdbTabKeep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## `AsidPool` caps through the cap transformers -/

/-- **An `AsidPool` source comes out unchanged.** -/
def ApE (d c : capability.Cap) : Prop := ∀ p b, c = .AsidPool p b → d = c

theorem ApE.refl (c : capability.Cap) : ApE c c := fun _ _ _ => rfl

theorem ApE.trans {a b c : capability.Cap} (h1 : ApE a b) (h2 : ApE b c) : ApE a c := fun p q e =>
  (h1 p q ((h2 p q e).trans e)).trans (h2 p q e)

theorem capability.mask_cap_rights.apE (r : capability.Rights) (c : capability.Cap) :
    capability.mask_cap_rights r c ⦃ m => ApE m c ⦄ := by
  cases c
  case AsidPool p b => simp only [capability.mask_cap_rights]; exact (WP.spec_ok _).2 (ApE.refl _)
  all_goals exact WP.spec_mono (P0.capability.mask_cap_rights.p0 r _) fun _ _ _ _ e => by cases e

theorem objects.update_cap_data.apE (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => ApE m c ⦄ := by
  cases c
  case AsidPool p b => simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 (ApE.refl _)
  all_goals exact WP.spec_mono (P0.objects.update_cap_data.p0 pr data _) fun _ _ _ _ e => by cases e

theorem objects.derive_cap.apE (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc → ApE nc c ⦄ := by
  cases c
  case AsidPool p b =>
    simp only [objects.derive_cap]; exact (WP.spec_ok _).2 fun nc h => by cases h; exact ApE.refl _
  all_goals exact WP.spec_mono (P0.objects.derive_cap.p0 st s slot _ L.total) fun _ _ _ _ _ _ e => by cases e

set_option maxHeartbeats 1000000 in
/-- CNode Copy / Mint: `ApE` the source cap. -/
theorem cnode.copied_cap.apE (s : S) (lbl length buf src : U64) (src_cap : capability.Cap) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc, r = .Ok (nc, false) → ApE nc src_cap ⦄ :=
  cnode.copied_cap.uaG (R := ApE) (fun h1 h2 => ApE.trans h1 h2) (fun r c => capability.mask_cap_rights.apE r c)
    (fun pr d c => objects.update_cap_data.apE pr d c) (fun s sl c => objects.derive_cap.apE s sl c) s lbl length buf
    src src_cap

set_option maxHeartbeats 1000000 in
/-- CNode Move / Mutate: `ApE` the source cap. -/
theorem cnode.copied_cap.apEM (s : S) (lbl length buf src : U64) (src_cap : capability.Cap)
    (hl : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate) :
    cnode.copied_cap st s lbl length buf src src_cap ⦃ r => ∀ nc b, r = .Ok (nc, b) → ApE nc src_cap ⦄ :=
  cnode.copied_cap.uaMG (R := ApE) ApE.refl (fun pr d c => objects.update_cap_data.apE pr d c) s lbl length buf src
    src_cap hl

/-- **`d` is an `AsidPool p b` cap iff `c` is.** -/
def ApI (d c : capability.Cap) : Prop := ∀ p b, d = .AsidPool p b ↔ c = .AsidPool p b

theorem ApI.of {d c : capability.Cap} (hf : FE d c) (he : ApE d c) : ApI d c := fun p b => by
  constructor
  · intro e
    have k : kindA d = kindA c := hf.kind (by rw [e]; simp [kindA])
    rw [e] at k
    cases c <;> simp [kindA] at k
    rename_i p' b'
    rw [← he p' b' rfl]; exact e
  · intro e; rw [he p b e]; exact e

/-! ## The same `AsidPool` caps -/

/-- **`s` and `s'` hold the same `AsidPool` caps over `OS`** (both directions, any slots). -/
def ApMap (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) : Prop :=
  (∀ y ∈ OS, ∀ p b, capA st s' y = .AsidPool p b → ∃ z ∈ OS, capA st s z = .AsidPool p b) ∧
    (∀ y ∈ OS, ∀ p b, capA st s y = .AsidPool p b → ∃ z ∈ OS, capA st s' z = .AsidPool p b)

theorem ApMap.refl (s : S) : ApMap st OS s s := ⟨fun y hy _ _ h => ⟨y, hy, h⟩, fun y hy _ _ h => ⟨y, hy, h⟩⟩

theorem ApMap.trans {s1 s2 s3 : S} (h1 : ApMap st OS s1 s2) (h2 : ApMap st OS s2 s3) : ApMap st OS s1 s3 :=
  ⟨fun y hy p b h => let ⟨z, hz, h'⟩ := h2.1 y hy p b h; h1.1 z hz p b h',
    fun y hy p b h => let ⟨z, hz, h'⟩ := h1.2 y hy p b h; h2.2 z hz p b h'⟩

theorem ApMap.keep {s s' : S} (k : OSKeep st OS s s') : ApMap st OS s s' :=
  ⟨fun y hy _ _ h => ⟨y, hy, by rw [← k.capA hy]; exact h⟩, fun y hy _ _ h => ⟨y, hy, by rw [k.capA hy]; exact h⟩⟩

/-- `move_cap`'s cap map. -/
theorem ApMap.mv {s s' : S} {nc : capability.Cap} {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS)
    (ed : capA st s' y = nc) (es : capA st s' x = .Null) (ek : ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z)
    (hp : ApI nc (capA st s x)) (hy0 : capA st s y = .Null) : ApMap st OS s s' := by
  refine ⟨fun z hz p b h => ?_, fun z hz p b h => ?_⟩
  · by_cases a1 : z = y
    · rw [a1, ed] at h; exact ⟨x, hx, (hp p b).1 h⟩
    · by_cases a2 : z = x
      · rw [a2, es] at h; cases h
      · exact ⟨z, hz, by rw [← ek z hz a2 a1]; exact h⟩
  · by_cases a1 : z = x
    · rw [a1] at h; exact ⟨y, hy, by rw [ed]; exact (hp p b).2 h⟩
    · by_cases a2 : z = y
      · rw [a2, hy0] at h; cases h
      · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact h⟩

/-- `insert_with_cap`'s cap map (the source kept or an untyped). -/
theorem ApMap.ins {s s' : S} {nc : capability.Cap} {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS)
    (ed : capA st s' y = nc) (es : capA st s' x = capA st s x ∨ ∃ p b i d, capA st s' x = .Untyped p b i d)
    (ek : ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st s z)
    (hp : ApI nc (capA st s x)) (hy0 : capA st s y = .Null) : ApMap st OS s s' := by
  refine ⟨fun z hz p b h => ?_, fun z hz p b h => ?_⟩
  · by_cases a1 : z = y
    · rw [a1, ed] at h; exact ⟨x, hx, (hp p b).1 h⟩
    · by_cases a2 : z = x
      · rw [a2] at h
        rcases es with e | ⟨_, _, _, _, e⟩
        · exact ⟨x, hx, by rw [← e]; exact h⟩
        · rw [e] at h; cases h
      · exact ⟨z, hz, by rw [← ek z hz a2 a1]; exact h⟩
  · by_cases a1 : z = x
    · rw [a1] at h; exact ⟨y, hy, by rw [ed]; exact (hp p b).2 h⟩
    · by_cases a2 : z = y
      · rw [a2, hy0] at h; cases h
      · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact h⟩

/-- `swap`'s cap map. -/
theorem ApMap.sw {s s' : S} {c1 c2 : capability.Cap} {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS)
    (e1 : capA st s' x1 = c2) (e2 : capA st s' x2 = c1)
    (ek : ∀ z ∈ OS, z ≠ x1 → z ≠ x2 → capA st s' z = capA st s z)
    (hp1 : ApI c1 (capA st s x1)) (hp2 : ApI c2 (capA st s x2)) : ApMap st OS s s' := by
  refine ⟨fun z hz p b h => ?_, fun z hz p b h => ?_⟩
  · by_cases a1 : z = x1
    · rw [a1, e1] at h; exact ⟨x2, hx2, (hp2 p b).1 h⟩
    · by_cases a2 : z = x2
      · rw [a2, e2] at h; exact ⟨x1, hx1, (hp1 p b).1 h⟩
      · exact ⟨z, hz, by rw [← ek z hz a1 a2]; exact h⟩
  · by_cases a1 : z = x1
    · rw [a1] at h; exact ⟨x2, hx2, by rw [e2]; exact (hp1 p b).2 h⟩
    · by_cases a2 : z = x2
      · rw [a2] at h; exact ⟨x1, hx1, by rw [e1]; exact (hp2 p b).2 h⟩
      · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact h⟩

/-! ## The invariant `CnQ` and its steps -/

/-- **The CNode decode's `AsidPool` and `BlkOK` invariant from its start `s0`** (module docstring). -/
def CnQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac OS : Set U64) (s0 s : S) : Prop :=
  ApMap st OS s0 s ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable {Ac : Set U64}

/-- **The restart keeps `CnQ`** (`restart_blk` at `set_thread_state`'s result). -/
theorem CnQ.rs {s0 s2 : S} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (ht : L.curW s0 ∈ H.tcbs) (hr : Runnable (L.mem s0 (stA (L.curW s0))))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (k : OSKeep st OS s0 s2) :
    CnQ st H Cs Ac OS s0 s2 := by
  have h1 := sched.set_thread_state.restart_blk (Es := ∅) s0 _ hB ht (runnable_ok hr).1 (runnable_ok hr).2
  rw [e] at h1
  exact ⟨ApMap.keep k, ((WP.spec_ok _).1 h1).1⟩

/-- **One `move_cap` step keeps `CnQ`**, the other slots' caps kept. -/
theorem cdt.move_cap.cnQ (hO : OSOK H.tcbs H.omega H.frame OS) {s0 a : S} (hma : MdbS st OS a)
    (hq : CnQ st H Cs Ac OS s0 a) {nc : capability.Cap} {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y)
    (hyc : obj.sext48 y = ok y) (hw : CapRt.EncWf nc) (hp : ApI nc (capA st a x)) (hy0 : capA st a y = .Null) :
    cdt.move_cap st a nc x y ⦃ s' => CnQ st H Cs Ac OS s0 s' ∧ capA st s' x = .Null ∧
      ∀ z ∈ OS, z ≠ x → z ≠ y → capA st s' z = capA st a z ⦄ := by
  obtain ⟨pp, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self a) hx hy hxy hyc hw pp nn) ?_
  rintro s' ⟨hW, -, ed, es, ek⟩
  exact ⟨⟨hq.1.trans (ApMap.mv hx hy ed es ek hp hy0), (blk_of_capw hq.2 hW fun _ h => h).1⟩, es, ek⟩

variable {A : Type _} {ar : machine.Arch A}

section steps
variable (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {s : S}
  (hm : MdbST st OS s) (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
  (ht : L.curW s ∈ H.tcbs) (hr : Runnable (L.mem s (stA (L.curW s))))
include hO hW hm hB ht hr

/-- **CNode Move / Mutate's `move_cap` step keeps `CnQ`.** -/
theorem cpMvQ {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpMvR st OS s lbl len buf dest (fun s2 => sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
      (CnQ st H Cs Ac OS s) := by
  intro s2 v nc er k2 _ hv hs0 hd0 he hn0
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hlm := cnode.copied_cap.lblT hl4 hwf he
  have h2 := cnode.copied_cap.mv (st := st) s lbl len buf v (capA st s v) hlm hwf
  have hq2 := cnode.copied_cap.apEM (st := st) s lbl len buf v (capA st s v) hlm
  have hf2 := cnode.copied_cap.feM (st := st) s lbl len buf v (capA st s v) hlm
  rw [he, WP.spec_ok] at h2 hq2 hf2
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  refine WP.spec_mono (cdt.move_cap.cnQ hO (hm.mdbS.keep k2) (CnQ.rs hB ht hr er k2) hv hd hsd (hO.canon hW hd)
    (h2 nc true rfl).2.2 (by rw [k2.capA hv]; exact ApI.of (hf2 nc true rfl) (hq2 nc true rfl))
    (by rw [k2.capA hd]; exact hd0)) fun _ h => h.1

/-- **CNode Copy / Mint's `insert_with_cap` step keeps `CnQ`.** -/
theorem cpInsQ {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    CpInsR st OS s lbl len buf dest (fun s2 => sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
      (CnQ st H Cs Ac OS s) := by
  intro s2 v nc er k2 _ hv hs0 hd0 he hn0
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hw2 := cnode.copied_cap.wf (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblF hl4 hwf he) hwf
  have hq2 := cnode.copied_cap.apE (st := st) s lbl len buf v (capA st s v)
  have hf2 := cnode.copied_cap.fe (st := st) s lbl len buf v (capA st s v)
  rw [he, WP.spec_ok] at hw2 hq2 hf2
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  have hq := CnQ.rs hB ht hr er k2
  obtain ⟨-, nn⟩ := (hm.mdbS.keep k2).lnk hO hv
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self s2) hv hd hsd (hO.canon hW hd) (k2.capA hv) hs0
    (hw2 nc false rfl).2 nn) ?_
  rintro s' ⟨hWr, -, ed, -, -, ek, es⟩
  refine ⟨hq.1.trans (ApMap.ins hv hd ed es ek ?_ (by rw [k2.capA hd]; exact hd0)), (blk_of_capw hq.2 hWr fun _ h => h).1⟩
  rw [k2.capA hv]; exact ApI.of (hf2 nc rfl) (hq2 nc rfl)

/-- **CNode Rotate's `swap` step keeps `CnQ`.** -/
theorem rtSwQ {dest : U64} :
    RtSwPR st OS s dest (fun _ => True) (fun s3 => sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s3)
      (CnQ st H Cs Ac OS s) := by
  intro s3 src pv sd pd ns np er k3 _ hsrc hpv _ hps _ _ _ _ e1 e2 _ _
  have hq := CnQ.rs hB ht hr er k3
  have hq1 := objects.update_cap_data.apE true sd (capA st s src)
  have hf1 := objects.update_cap_data.fe true sd (capA st s src)
  have hw1 := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
  have hq2 := objects.update_cap_data.apE true pd (capA st s pv)
  have hf2 := objects.update_cap_data.fe true pd (capA st s pv)
  have hw2 := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
  rw [e1, WP.spec_ok] at hq1 hf1 hw1
  rw [e2, WP.spec_ok] at hq2 hf2 hw2
  have m3 := hm.mdbS.keep k3
  obtain ⟨p1, n1⟩ := m3.lnk hO hsrc
  obtain ⟨p2, n2⟩ := m3.lnk hO hpv
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self s3) hsrc hpv (Ne.symm hps) (hO.canon hW hsrc) (hO.canon hW hpv)
    hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨hWr, -, f1, f2, ek⟩
  exact ⟨hq.1.trans (ApMap.sw hsrc hpv f1 f2 ek (by rw [k3.capA hsrc]; exact ApI.of hf1 hq1)
    (by rw [k3.capA hpv]; exact ApI.of hf2 hq2)), (blk_of_capw hq.2 hWr fun _ h => h).1⟩

/-- **CNode Rotate's two `move_cap` steps keep `CnQ`.** -/
theorem rtMvQ {dest : U64} (hd : dest ∈ OS) :
    RtMvPR st OS s dest (fun _ => True) (fun s3 => sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s3)
      (CnQ st H Cs Ac OS s) := by
  intro s3 src pv sd pd ns np er k3 _ hsrc hpv _ hps hpd hs0 hp0 hsd hd0 e1 e2 hns hnp
  have hc3 : ∀ y ∈ OS, capA st s3 y = capA st s y := fun y hy => k3.capA hy
  have hq := CnQ.rs hB ht hr er k3
  have hq1 := objects.update_cap_data.apE true sd (capA st s src)
  have hf1 := objects.update_cap_data.fe true sd (capA st s src)
  have hw1 := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
  have hq2 := objects.update_cap_data.apE true pd (capA st s pv)
  have hf2 := objects.update_cap_data.fe true pd (capA st s pv)
  have hw2 := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
  have ha2 := objects.update_cap_data.al true pd (capA st s pv)
  rw [e1, WP.spec_ok] at hq1 hf1 hw1
  rw [e2, WP.spec_ok] at hq2 hf2 hw2 ha2
  have m3 := hm.mdbS.keep k3
  refine WP.spec_mono (WP.spec_and
    (cdt.move_cap.mdbS hO m3 hpv (by rw [hc3 pv hpv]; exact hp0) hd (by rw [hc3 dest hd]; exact hd0)
      (hO.canon hW hd) hw2 hnp (by rw [hc3 pv hpv]; exact ha2.ne hnp))
    (cdt.move_cap.cnQ hO m3 hq hpv hd hpd (hO.canon hW hd) hw2 (by rw [hc3 pv hpv]; exact ApI.of hf2 hq2)
      (by rw [hc3 dest hd]; exact hd0))) fun s4 ⟨m4, q4, c4p, ek4⟩ => ?_
  have c4s : capA st s4 src = capA st s src := by rw [ek4 src hsrc hps.symm hsd, hc3 src hsrc]
  exact WP.spec_mono (cdt.move_cap.cnQ hO m4 q4 hsrc hpv (Ne.symm hps) (hO.canon hW hpv) hw1
    (by rw [c4s]; exact ApI.of hf1 hq1) c4p) fun _ h => h.1

end steps

theorem RtSwPR.and {s : S} {dest : U64} {Pv : U64 → Prop} {R P P' : S → Prop} (h : RtSwPR st OS s dest Pv R P)
    (h' : RtSwPR st OS s dest Pv R P') : RtSwPR st OS s dest Pv R fun x => P x ∧ P' x :=
  fun s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 e1 e2 n1 n2 =>
    WP.spec_and (h s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 e1 e2 n1 n2)
      (h' s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 e1 e2 n1 n2)

theorem RtMvPR.and {s : S} {dest : U64} {Pv : U64 → Prop} {R P P' : S → Prop} (h : RtMvPR st OS s dest Pv R P)
    (h' : RtMvPR st OS s dest Pv R P') : RtMvPR st OS s dest Pv R fun x => P x ∧ P' x :=
  fun s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 a9 e1 e2 n1 n2 =>
    WP.spec_mono (WP.spec_and (h s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 a9 e1 e2 n1 n2)
      (h' s3 src pv sd pd ns np r k w a1 a2 a3 a4 a5 a6 a7 a8 a9 e1 e2 n1 n2)) fun _ h2 => WP.spec_and h2.1 h2.2

/-- The decode's joint invariant: `CnP` at the exact footprint and `CnQ`. -/
abbrev CnPQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac OS : Set U64) (s0 s : S) : Prop :=
  CnP st ∅ {b | InOS OS b} ∅ OS s0 s ∧ CnQ st H Cs Ac OS s0 s

section top
variable (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
  {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
  (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s)
  (hm : MdbST st OS s) (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
  (hr : Runnable (L.mem s (stA (L.curW s)))) {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
include hO hW q hT hm hB hr hx

set_option maxHeartbeats 2000000 in
/-- The Copy / Mint / Move / Mutate branch of `cnode_q`. -/
theorem cnode.decode_copy.cnPQ {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => CnPQ st H Cs Ac OS s r.2 ⦄ := by
  have hO' := hO.inOS
  have ht := q.curT
  have h0 : CnPQ st H Cs Ac OS s s := ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, hB⟩
  have m1 : CpMv st OS s lbl len buf dest (CnP st ∅ {b | InOS OS b} ∅ OS s) :=
    cnode.decode_copy.mvQ hm (cnR s) (cdt.move_cap.cnS hO' s) hl4 hd (hO.canon hW hd)
  have i1 : CpIns st OS s lbl len buf dest (CnP st ∅ {b | InOS OS b} ∅ OS s) :=
    cnode.decode_copy.insQ hm (cnR s) (cdt.insert_with_cap.cnS hO' s) hl4 hd (hO.canon hW hd)
  exact cnode.decode_copy.genR (P := CnPQ st H Cs Ac OS s) hO q h0
    (fun sl hsl hs0 i d => lookup_src_in hT _ (RootOK.of_slot hT (hx sl hsl hs0) (capA_eq s sl)) i d)
    (CpMvR.and (m1.toR _) (cpMvQ hO hW hm hB ht hr hl4 hd))
    (CpInsR.and (i1.toR _) (cpInsQ hO hW hm hB ht hr hl4 hd))

set_option maxHeartbeats 2000000 in
/-- The Rotate branch of `cnode_q`. -/
theorem cnode.decode_rotate.cnPQ {len buf dest : U64} (hd : dest ∈ OS) :
    cnode.decode_rotate st s len buf extra dest ⦃ r => CnPQ st H Cs Ac OS s r.2 ⦄ := by
  have hO' := hO.inOS
  have ht := q.curT
  have h0 : CnPQ st H Cs Ac OS s s := ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, hB⟩
  have sw1 : RtSw st OS s dest (CnP st ∅ {b | InOS OS b} ∅ OS s) :=
    cnode.decode_rotate.swQ hO hW hm (cnR s) (cdt.swap.cnS hO' s)
  have mv1 : RtMv st OS s dest (CnP st ∅ {b | InOS OS b} ∅ OS s) :=
    cnode.decode_rotate.mvQ hO hW hm (cnR s) (cdt.move_cap.cnS hO' s) hd
  exact cnode.decode_rotate.genPR (P := CnPQ st H Cs Ac OS s) (Pv := fun _ => True) hO q hT h0 hx
    (fun e0 he hn i d => WP.spec_mono (lookup_piv_in hT _ (RootOK.of_slot hT (hx e0 he hn) (capA_eq s e0)) i d)
      fun _ h x e => ⟨h x e, trivial⟩)
    (RtSwPR.and ((sw1.toP _).toR _) (rtSwQ hO hW hm hB ht hr))
    (RtMvPR.and ((mv1.toP _).toR _) (rtMvQ hO hW hm hB ht hr hd))

set_option maxHeartbeats 1000000 in
/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate: `CnP` at the exact footprint and `CnQ`**
(module docstring). -/
theorem cnode.decode.cnode_q (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => CnPQ st H Cs Ac OS s s' ⦄ :=
  cnode.decode.cnodeG (P := CnPQ st H Cs Ac OS s) ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, hB⟩ a hl c
    (lookup_tgt_in hT c hc) (fun hl4 _ hd => cnode.decode_copy.cnPQ hO hW q hT hm hB hr hx hl4 hd)
    fun _ hd => cnode.decode_rotate.cnPQ hO hW q hT hm hB hr hx hd

end top

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`syscall.decode_invocation.cnode_armQIK` at the decode's own `(H, OS)`** (`ArmQIAt`; the
body moved here, `syscall.decode_invocation.cnode_armQIK` its projection). -/
theorem syscall.decode_invocation.cnode_armQIKAt {U Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {ia ie : Nat} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  have hvc : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      VcCap st Vc OS s → VcCap st Vc OS s' ⦄ := by
    by_cases hV : VcCap st Vc OS s
    · exact WP.spec_mono (syscall.decode_invocation.cnode_vcc D P B hV a len blk call don fp buf hl hf hcap)
        fun _ h _ => h
    · exact WP.spec_mono (syscall.decode_invocation.cnode_symL D P B Y a len blk call don fp buf hl hf hcap)
        fun _ _ h => absurd h hV
  have hpt : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      CapInv st (CapSrc st OS s) OS s' ⦄ :=
    syscall.decode_invocation.cnodeG (CapSrc.refl s) a len slot cap blk call don fp buf extra hf
      (cnode.decode.cnode_ciA (fun ha hf h => CapSrc.al ha hf h) P.os P.win q P.ty B.sys.stz.1.1 (CapSrc.refl s) a hl
        cap hc P.ext)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (syscall.decode_invocation.cnode_symL D P B Y a len blk call don fp buf hl hf hcap) hvc)
    (syscall.decode_invocation.cnodeG
      (P := CnPQ st H Cs Ac OS s)
      ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, D.bxi.blk⟩ a len slot cap blk call don fp buf extra hf
      (cnode.decode.cnode_q P.os P.win q P.ty B.sys.stz.1.1 D.bxi.blk D.run P.ext a hl cap hc))) hpt) ?_
  rintro ⟨_, s', _⟩ ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨-, hW⟩, hA, hBk⟩, hP⟩
  have htab : ∀ i, L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := fun i => by
    rw [hW.1]
    have hT := asW_at (L.ksb s) i
    refine hW.2.2 _ (hvr.al _ (Or.inr hT)) ?_
    rintro ((⟨t, ht, -⟩ | ⟨hb, -⟩) | e | e)
    · exact absurd ht (Set.notMem_empty _)
    · exact F.os _ hT hb
    · exact F.tcb P.heap q.curT (K := layout.tcb.STATE) (by simp) hT e.symm
    · exact F.node rfl F.cur F.ncur (by simp) hT e.symm
  have hV : ArmVsK st H OS Vc s s' := ArmVsK.ofW hW fun _ _ hvr' _ b hb hv => by
    rcases hv with hp | hT
    · have hO := q.omega b (hvr'.om b (Or.inl hp))
      rcases hb with ((⟨t, ht, -⟩ | ⟨hb, -⟩) | e | e)
      · exact absurd ht (Set.notMem_empty _)
      · exact hvr'.os b (Or.inl hp) hb
      · exact out_ne_field (y := L.curW s) (K := 3328#u64) hO q.curT (q.tcbs _ q.curT) (by simp)
          (by rw [e, stA_eq])
      · refine out_ne_node hO F.cur F.ncur ?_ (by rw [e]); simp
    · rcases hb with ((⟨t, ht, -⟩ | ⟨hb, -⟩) | e | e)
      · exact absurd ht (Set.notMem_empty _)
      · exact F.os _ hT hb
      · exact F.tcb P.heap q.curT (K := layout.tcb.STATE) (by simp) hT e.symm
      · exact F.node rfl F.cur F.ncur (by simp) hT e.symm
  refine ⟨⟨h1, h2, ⟨Ac, hBk⟩, h3, fun hPO j => ?_, fun hPN j => ?_, fun _ hPI => ?_, CapSrc.inv hP, hV.toVs⟩,
    ⟨hW.1, htab⟩, hV⟩
  · have h0 := hPO j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [htab j]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have w := (WP.spec_ok _).1 h0 hne asid
    exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb hW.1 w.ks⟩
  · have h0 := hPN j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [htab j]
    refine (WP.spec_ok _).2 fun hne => ?_
    obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
    obtain ⟨z, hz, hz'⟩ := hA.2 y hy _ b hcy
    exact ⟨z, hz, b, hz'⟩
  · refine PoolIdx.of_frame hW.1 (fun j => Or.inl ?_) (fun y hy p b h => hA.1 y hy p b h) hPI
    have e := htab j
    rw [hW.1] at e
    exact e

set_option maxHeartbeats 2000000 in
/-- (gen 143) **`cnode_armQI` with the table frame `TabKeep`** (the body of `cnode_armQI`, moved). -/
theorem syscall.decode_invocation.cnode_armQIK {U Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {ia ie : Nat} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.cnode_armQIKAt D P B Y hvr a len blk call don fp buf hl hf hcap) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- **The CNode arms of `decode_invocation` to `ArmQI`** (module docstring): at the decode's own heap and slots;
`hvr` is the entry record's `DelIn.del.vr`. -/
theorem syscall.decode_invocation.cnode_armQI {U Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {ia ie : Nat} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.cnode_armQIK D P B Y hvr a len blk call don fp buf hl hf hcap)
    fun _ h => h.1

/-- **The CNode arms of `decode_invocation` to `ArmQ`** (`cnode_armQI`'s projection). -/
theorem syscall.decode_invocation.cnode_armQ {U Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {ia ie : Nat} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s) Pt)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.cnode_armQI D P B Y hvr a len blk call don fp buf hl hf hcap)
    fun _ h => h.q

/-! ## (ruling of 03:05Z) The `AsW` exclusion for the `K8.KW` arm frames -/

/-- **No ASID-table word is a `K8.KW` word** (the exact footprint of the IPC / IRQ / register / scheduling arms,
QueueFoot8: TCB words from offset 224, node words, `Sg`, SC words, endpoint head / tail-state words): TCB and node
words by `TabF`, `Sg` and SC words by `VrOK.sg` / `.sc`, endpoint words by the two-region `HeapKsOff` (an endpoint
is a non-`other` object). -/
theorem K8.KW.notAsW {Sg Scs Vc Ub Pt Es : Set U64} {Z : U64 → Nat} {s0 : S} (hH : HeapOK H)
    (F : TabF st H Cs OS s0) (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hks : HeapKsOff H (L.ksb s0)) (hE : ∀ e ∈ Es, H e = some .ep)
    (hN : ∀ c ∈ Cs, NodePlaced st H.tcbs s0 c) {b : U64}
    (hk : K8.KW st H.tcbs Cs Sg Scs Z Es s0 b) (hb : AsW (L.ksb s0) b) : False := by
  rcases hk with ⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c, hc, o, ho, -, e⟩ | h | ⟨c, hc, h⟩ | ⟨e0, he, e | e⟩
  · exact F.tcb hH hy hK hb e.symm
  · exact F.node rfl hc (hN c hc) ho hb e.symm
  · exact hvr.sg b (Or.inr hb) h
  · exact hvr.sc b (Or.inr hb) c hc h
  all_goals
    have hf := hH.fits e0 _ (hE e0 he)
    have g := hks.1 e0 _ (hE e0 he) (fun z h => by cases h)
    obtain ⟨o, h1, h2, -, rfl⟩ := hb
    have hv : (wa (L.ksb s0) o).val = (L.ksb s0).val + o.val := wadd_val (by have := F.ksw; omega)
    have hv' := congrArg UScalar.val e
    simp only [HKind.bits, epHeadA, epTSA, layout.ep.HEAD, layout.ep.TAIL_STATE] at hf g hv'
    rw [hv'] at hv
    rw [wadd_val (by simp; omega)] at hv
    simp at hv
    omega

end ST
end R
end W7

end

end Fl4ProofsA64.P1
