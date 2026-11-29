/-
# P2 (AArch64 vcpu run, line P2-A64V gen 3): the `ARMVCPURun` paths' [J] layout facts from P1's typed heap

Gen 2 left the layout facts of the two `ARMVCPURun` local paths as [J] premises: `OwnMapV.RegionOKV`, `VxLay`
(`P2/VexitAPre.lean`), the exit's `VxPre.vcK` / `vof`, the entry's `VrPre.nb` / `gbind` / `vfit` / `ntw` / `vcK`
(`P2/VrunADec.lean`) and the exit's user-write premise `huf` (`P2/VexitAObl.lean`). This module derives them,
where the AArch64 P1 base allows, from P1's state invariants at the path's entry state — `BXI`, P1's VCPU typing
`W7.R.ST.VcTy` / `VcOK` over the ghost sets `Vc` (VCPU objects), `OS` (capability slots), `Ub` (user-frame
words) (`P1/QueueVcTy.lean`), and P1's typed heap `HeapOK` — through one **layout convention** `VcLink`:

* **`VcLink K Cs Nt OS Vc Ub`** [J] (convention, x86_64 `K.heap = H` / `SlSets`): the layout is read off P1's ghost
  sets: `K.vcpus = Vc`, P1's notifications are notifications of `K.heap`, `K.slots ⊆ OS`, every core index below
  `K.ncores` is one of P1's cores `Cs`, `K.user = Ub` (gen 8: was `K.user ⊆ Ub`; equality is what `buf_of` needs:
  P1's `VcTy.buf` places the run frame in `Ub`, the path asks for `K.user`);
* **`VcpuHeapA K`** [J] (convention, x86_64 `P2/E2EVHeap.lean`'s `VcpuHeap`, 4 KiB VCPUs on AArch64): every VCPU
  of the layout is a heap object of kind `.other 12`.

## Derived (theorems)
* **`regionOKVA_of`**: `RegionOKV K` from `RegionOK K.toKLayout` (P2-A64's [J], unchanged), `VmLayA`, `HeapOK
  K.heap`, `VcpuHeapA`, `VcLink`, P1's `VcOK` / `VcTy` and `BXI`'s `SchedQueuesInv` at a state with `K.ksb = ksb`:
  `none` (`vlj_none`: a VCPU byte is in no node — its aligned word is a VCPU word, so in `Ω`, and `Ω` lies off
  every node of `Cs` (`SchedQueuesInvX.omega`); in no slot — `VcOK.os`; in no TCB, notification, endpoint, reply
  or SC — `HeapOK.disj` against the VCPU's `.other 12`), `disj` (`VcOK.disj`), `greg` (`VmLayA.tcbw` /
  `tcbA`).
* **`vxLayA_of`**: `VxLay K` from `VmLayA` (P2-A64's [J]), `HeapOK K.heap`, `VcLink`, `VcOK`, `VcTy`: `vks`
  (`VcTy.ks`), `scmax` (`HeapOK.align` / `scmin` / `fits` and `VmLayA.scw`), `vA` (`VcTy.obj`), `vuser`
  (`VcOK.ubv`, user words aligned by `VcTy.usr`).
* **`vcK_of_run`**: the exit's `vcK` from `VcTy.run` (the current thread's `RUN_VCPU` is 0 or in `Vc`).
* **`vcpuOfOK_mem`**: `vof` holds for the layout whose `vcpuOf` record is read off the entry state's memory (the
  record is a ghost of the layout, chosen at the entry; the E2E lift moves it at gate steps, `VCPU` being a
  `GateField`).
* **`vrNb_of`**: the entry's `nb` from `BXI`'s `ScExtra0.bnd` and `BndS.tb` (and `VcLink.ntfns`).
* **`vfit_of`**: the entry's `vfit` from `VcOK.fit` (given `vcK`).
* **`buf_of`** (gen 8): the exit's `VxPreR.buf` (the current thread's run frame lies in aligned user words, for a
  nonzero `RUN_VCPU`) from P1's `VcTy.buf` / `VcTy.usr` and `VcLink.user`.
* **`gbind_tcb_of`**: the first half of the entry's `gbind` (the bound guest is a TCB of the layout) from
  `VcTy.obj` (`VcObj`: the `TCB` word is 0 or a thread); **`gbind_of`**: all of `gbind` from it, `vof`, and the
  missing back-link `VcBack` below.
* **`vx_sets_wr`**, **`vxa_huf_of`**: the exit's `huf` reduced to `hQ` [J] (a user-word write keeps `VxPre`) and
  `hlk` [P] (a user-word write keeps the glue's locks): `VxRS` / `VxWS` / `VmDS` are kept by `ownDepV`.

## Missing P1 facts (precisely; see the gen-3 handoff)
* `VcBack` [J] (for `gbind`'s second half): a bound VCPU's guest names it back, `L.mem s (v.TCB) ≠ 0 →
  L.mem s (L.mem s v.TCB + 3664) = v` (l4v `sym_refs` for `vcpu_tcb` / `tcb_vcpu`). P1's `VcObj` types the `TCB`
  word only.
* The entry's `vcK`: P1 types no `.Vcpu` cap (no `SlotTy` clause `c = .Vcpu p → p ∈ Vc`); with fl4-sync's [P]
  `vm_locks(vc)` = the invoked cap's object it would follow.
* The entry's `ntw` (`TAIL_STATE`, offset 8, of a notification in its region): `RegionOK.ntfn` places offset 24
  only, and P1 has no notification-word apartness from the nodes and slots (`Ω` holds only `NtfnW`).
* `huf`'s `hQ`: P1 has no AArch64 frame lemma "`BXI` is kept by a write of a word outside every object, node and
  the kernel-global area" (x86_64 gets `huf` through P3's `JAtZ.userWrB`, `SlJAt.userWr`).
* `RegionOKV.base` / `UserOKV` / `VxLay.base` are P2-A64's own [J] `RegionOK` / `UserOK` / `VmLayA` (read-only
  here).

Premises (module): `VcLink` [J], `VcpuHeapA` [J] (conventions); `VcBack` [J] (`gbind_of` only); `hQ` [J], `hlk`
[P] (`vxa_huf_of` only); P2-A64's `RegionOK` / `UserOK` / `VmLayA` [J] as hypotheses. No existing statement
changed.
-/
import Fl4ProofsA64.P2.VrunADec
import Fl4ProofsA64.P1.QueueVcTy
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcW VcOK VcTy InOS)
open Fl4ProofsA64.P2.OwnMap (KLayout region InNode InW fld RegionOK)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV UserOKV InVcpu VcpuOfOK)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## The conventions -/

/-- **The layout convention** [J] (module docstring): the layout is read off P1's ghost sets. -/
structure VcLink (K : KLayoutV) (Cs Nt OS Vc Ub : Set U64) : Prop where
  vcpus : K.vcpus = Vc
  ntfns : ∀ n ∈ Nt, K.heap n = some .ntfn
  slots : K.slots ⊆ OS
  cores : ∀ c : U64, c.val < K.ncores → c ∈ Cs
  /-- (gen 8: tightened from `K.user ⊆ Ub`) the layout's user words are P1's user-frame words. -/
  user : K.user = Ub

/-- **The VCPUs are heap objects** [J] (convention, x86_64 `VcpuHeap`; 4 KiB on AArch64). -/
def VcpuHeapA (K : KLayoutV) : Prop := ∀ v ∈ K.vcpus, K.heap v = some (.other 12)

/-- **The missing back-link** [J] (module docstring): a VCPU's bound guest names it back in its `VCPU` word. -/
def VcBack (st : machine.Store S) [L : LawfulStore st] (Vc : Set U64) (s : S) : Prop :=
  ∀ v ∈ Vc, L.mem s v ≠ 0#u64 → L.mem s (fld (L.mem s v) OwnMap.oVCPU) = v

/-! ## Arithmetic helpers -/

theorem vlj_u64 (n : Nat) (h : n < 2 ^ 64) : ∃ o : U64, o.val = n :=
  ⟨⟨BitVec.ofNat 64 n⟩, by
    show (BitVec.ofNat 64 n).toNat = n; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h⟩

theorem vlj_wa_val {p o : U64} (h : p.val + o.val < 2 ^ 64) :
    (core.num.U64.wrapping_add p o).val = p.val + o.val := by
  rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega

section vc
variable {T Cs Ω Sg Scs OS Vc Ub : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}

/-- A VCPU of P1's `Vc` is word aligned (`VcObj`'s word at offset 0). -/
theorem vlj_valign (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (hF : VcOK T Scs Z OS Vc Ub) {v : U64}
    (hv : v ∈ Vc) : v.val % 8 = 0 := by
  have h := ((hT.obj v hv).1 0#u64 (by simp) (by simp)).1
  have hf := hF.fit v hv
  have z : (0#u64).val = 0 := by simp
  have e : (core.num.U64.wrapping_add v 0#u64).val = v.val := by
    rw [vlj_wa_val (by rw [z]; omega), z]; rfl
  unfold Aligned at h; rw [e] at h; exact h

/-- The aligned word holding a byte of a VCPU is a VCPU word. -/
theorem vlj_down {v b : U64} (hv : v ∈ Vc) (hf : v.val + 4096 ≤ 2 ^ 64) (hA : v.val % 8 = 0)
    (h1 : v.val ≤ b.val) (h2 : b.val < v.val + 4096) :
    ∃ a : U64, a.val = b.val - b.val % 8 ∧ VcW Vc a := by
  obtain ⟨o, ho⟩ := vlj_u64 (b.val - b.val % 8 - v.val) (by omega)
  refine ⟨core.num.U64.wrapping_add v o, ?_, v, hv, o, by omega, by omega, rfl⟩
  rw [vlj_wa_val (by omega)]; omega

end vc

/-! ## `RegionOKV` -/

section reg
variable {T Cs Ω Sg Scs Nt OS Vc Ub : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayoutV}

theorem vlj_p12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
theorem vlj_p6 : (2 : ℕ) ^ 6 = 64 := by norm_num
theorem vlj_p5 : (2 : ℕ) ^ 5 = 32 := by norm_num
theorem vlj_p4 : (2 : ℕ) ^ 4 = 16 := by norm_num

/-- **`RegionOKV.none`**: a VCPU byte lies in no region (module docstring). -/
theorem vlj_none (hLA : VmLayA K.toKLayout) (hH : HeapOK K.heap) (hVH : VcpuHeapA K)
    (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hQ : ∃ Q R, SchedQueuesInv st T Cs Ω H s Q R) (kb : K.ksb = L.ksb s) :
    ∀ v b, InVcpu K v b → region K.toKLayout b = .none := by
  rintro v b ⟨hv, h1, h2⟩
  have hvV : v ∈ Vc := by rw [← hl.vcpus]; exact hv
  have hf := hF.fit v hvV
  have hA := vlj_valign hT hF hvV
  obtain ⟨a, ha, hW⟩ := vlj_down hvV hf hA h1 h2
  have hΩ := (hT.w hW).2.1
  obtain ⟨Q, R, hSQ⟩ := hQ
  have hO := hSQ.omega a hΩ
  have hvh := hVH v hv
  have hap : ∀ p k, K.heap p = some k → k ≠ .other 12 → b.val < p.val ∨ p.val + 2 ^ k.bits ≤ b.val := by
    intro p k hp hk
    have hne : v ≠ p := fun e => hk (by rw [e, hp] at hvh; exact (Option.some.inj hvh))
    rcases hH.disj v (.other 12) p k hvh hp hne with e | e
    · left; simp only [HKind.bits, vlj_p12] at e; omega
    · right; omega
  have n1 : ¬ ∃ c, InNode K.toKLayout c b := by
    rintro ⟨c, hc, hb1, hb2⟩
    have k8 := hLA.ksf.1
    have := hO.2.2 c (hl.cores c hc)
    unfold LawfulStore.nodeBase at this
    rw [kb] at hb1 hb2 k8
    omega
  have n2 : ¬ ∃ p ∈ K.slots, InW p 32 b := by
    rintro ⟨p, hp, hp1, hp2⟩
    have := hLA.slot8 p hp
    exact hF.os a hW ⟨p, hl.slots hp, by omega, by omega⟩
  have n3 : ¬ ∃ t, K.heap t = some .tcb ∧ InW t (2 ^ 12) b := by
    rintro ⟨t, ht, ht1, ht2⟩
    rw [vlj_p12] at ht2
    rcases hap t _ ht (by simp) with e | e <;> (try simp only [HKind.bits, vlj_p12] at e) <;> omega
  have n4 : ¬ ∃ p, K.heap p = some .ntfn ∧ InW p (2 ^ 6) b := by
    rintro ⟨p, hp, hp1, hp2⟩
    rw [vlj_p6] at hp2
    rcases hap p _ hp (by simp) with e | e <;> (try simp only [HKind.bits, vlj_p6] at e) <;> omega
  have n5 : ¬ ∃ p, (K.heap p = some .ep ∧ InW p (2 ^ 4) b) ∨ (K.heap p = some .reply ∧ InW p (2 ^ 5) b) := by
    rintro ⟨p, ⟨hp, hp1, hp2⟩ | ⟨hp, hp1, hp2⟩⟩
    · rw [vlj_p4] at hp2
      rcases hap p _ hp (by simp) with e | e <;> (try simp only [HKind.bits, vlj_p4] at e) <;> omega
    · rw [vlj_p5] at hp2
      rcases hap p _ hp (by simp) with e | e <;> (try simp only [HKind.bits, vlj_p5] at e) <;> omega
  have n6 : ¬ ∃ p z, K.heap p = some (.sc z) ∧ InW p (2 ^ z) b := by
    rintro ⟨p, z, hp, hp1, hp2⟩
    rcases hap p _ hp (by simp) with e | e <;> (try simp only [HKind.bits] at e) <;> omega
  unfold region
  rw [dif_neg n1, dif_neg n2, dif_neg n3, dif_neg n4, dif_neg n5, dif_neg n6]

/-- **`RegionOKV.disj`** from `VcOK.disj`. -/
theorem vlj_disj (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub) :
    ∀ v w b, InVcpu K v b → InVcpu K w b → v = w := by
  rintro v w b ⟨hv, h1, h2⟩ ⟨hw, h3, h4⟩
  by_contra hne
  rw [hl.vcpus] at hv hw
  rcases hF.disj v hv w hw hne with e | e <;> omega

/-- **`RegionOKV.greg`** from `VmLayA`. -/
theorem vlj_greg (hLA : VmLayA K.toKLayout) : ∀ t, K.heap t = some .tcb → ∀ off : U64,
    256 ≤ off.val ∧ off.val < 552 → region K.toKLayout (fld t off) = .tcb t ∧ (fld t off).val - t.val = off.val := by
  rintro t ht off ⟨h1, h2⟩
  refine ⟨hLA.tcbw t ht off (by omega) (by omega), ?_⟩
  unfold fld; rw [tcb_wadd_val (hLA.tcbA t ht) (by omega)]; omega

/-- **`RegionOKV` derived** (module docstring). -/
theorem regionOKVA_of (hR : RegionOK K.toKLayout) (hLA : VmLayA K.toKLayout) (hH : HeapOK K.heap)
    (hVH : VcpuHeapA K) (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub)
    (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (hQ : ∃ Q R, SchedQueuesInv st T Cs Ω H s Q R)
    (kb : K.ksb = L.ksb s) : RegionOKV K :=
  ⟨hR, vlj_none hLA hH hVH hl hF hT hQ kb, vlj_disj hl hF, vlj_greg hLA⟩

/-! ## `VxLay` -/

/-- **`VxLay` derived** (module docstring). -/
theorem vxLayA_of (hLA : VmLayA K.toKLayout) (hH : HeapOK K.heap) (hl : VcLink K Cs Nt OS Vc Ub)
    (hF : VcOK T Scs Z OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (kb : K.ksb = L.ksb s) : VxLay K where
  base := hLA
  vks := by
    rintro v b ⟨hv, h1, h2⟩ ⟨k1, k2⟩
    have hvV : v ∈ Vc := by rw [← hl.vcpus]; exact hv
    have hf := hF.fit v hvV
    obtain ⟨a, ha, hW⟩ := vlj_down hvV hf (vlj_valign hT hF hvV) h1 h2
    have k8 := hLA.ksf.1
    have kf := hLA.ksf.2
    rw [kb] at k1 k2 k8 kf
    obtain ⟨o, ho⟩ := vlj_u64 (a.val - (L.ksb s).val) (by omega)
    apply hT.ks a hW o (by omega)
    apply UScalar.eq_of_val_eq
    rw [vlj_wa_val (by omega)]; omega
  scmax := by
    intro c z hc
    have hal := hH.align c _ hc
    have hfi := hH.fits c _ hc
    have hmin := hH.scmin c z hc
    simp only [HKind.bits] at hal hfi
    have h128 : 128 ≤ 2 ^ z :=
      calc (128 : ℕ) = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hmin
    have h8 : c.val % 8 = 0 := by
      have hd : (8 : ℕ) ∣ 2 ^ z :=
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
          _ ∣ 2 ^ z := Nat.pow_dvd_pow 2 (by omega)
      have := Nat.mod_mod_of_dvd c.val hd
      rw [hal] at this; omega
    have hmv : (maxA c).val = c.val + 72 := by
      unfold maxA; rw [vlj_wa_val (by rw [layout.sc.REFILL_MAX.val_eq]; omega), layout.sc.REFILL_MAX.val_eq]
    have k16 : (16#u64).val = 16 := by simp
    have h16 : (fld c 16#u64).val = c.val + 16 := by
      unfold fld; rw [vlj_wa_val (by rw [k16]; omega), k16]
    refine ⟨by show (maxA c).val % 8 = 0; omega, hLA.scw c z hc _ ⟨by omega, by omega⟩, by omega,
      by show (fld c 16#u64).val % 8 = 0; omega⟩
  vA := fun v hv => vlj_valign hT hF (by rw [← hl.vcpus]; exact hv)
  vuser := by
    rintro v b ⟨hv, h1, h2⟩ hu
    have hvV : v ∈ Vc := by rw [← hl.vcpus]; exact hv
    have hU : b ∈ Ub := hl.user ▸ hu
    have hb8 : b.val % 8 = 0 := (hT.usr b hU).out.1
    have hA := vlj_valign hT hF hvV
    have hf := hF.fit v hvV
    obtain ⟨o, ho⟩ := vlj_u64 (b.val - v.val) (by omega)
    refine hF.ubv b hU ⟨v, hvV, o, by omega, by omega, ?_⟩
    apply UScalar.eq_of_val_eq
    rw [vlj_wa_val (by omega)]; omega

end reg

/-! ## The VCPU entry facts -/

section ent
variable {T Cs Ω Sg Rp Scs Nt OS Vc Ub : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayoutV}

/-- **The exit's `vcK`** from `VcTy.run`. -/
theorem vcK_of_run (hl : VcLink K Cs Nt OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hcur : L.curW s ∈ T) {vc : U64} (hg : vc = L.mem s (runVcpuA (L.curW s))) : vc ≠ 0#u64 → vc ∈ K.vcpus := by
  intro h0
  rw [hl.vcpus]
  rcases hT.run _ hcur with e | e
  · exact absurd (hg.trans e) h0
  · rw [hg]; exact e

/-- **`vof` by the layout's choice**: the record read off the entry state's memory. -/
theorem vcpuOfOK_mem (K : KLayoutV) (m : U64 → U64) :
    VcpuOfOK { K with vcpuOf := fun t => m (fld t OwnMap.oVCPU) } m :=
  fun _ _ => rfl

/-- **The entry's `nb`** from `BXI`'s `ScExtra0.bnd` and `BndS.tb`. -/
theorem vrNb_of (hl : VcLink K Cs Nt OS Vc Ub) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hcur : L.curW s ∈ T)
    {n : U64} (hng : n = L.mem s (core.num.U64.wrapping_add (L.curW s) 3368#u64)) :
    n ≠ 0#u64 → K.heap n = some .ntfn ∧ L.mem s (fld n 24#u64) = L.curW s := by
  intro h0
  have hng' : n = L.mem s (boundA (L.curW s)) := hng
  have hb : L.mem s (boundA (L.curW s)) ≠ 0#u64 := by rw [← hng']; exact h0
  have hn : n ∈ Nt := by rw [hng']; exact hX.2.2.bnd _ hcur hb
  refine ⟨hl.ntfns n hn, ?_⟩
  have e := hX.2.2.bs.tb _ hcur hb
  have e2 : fld n 24#u64 = ntfnBtA n := by unfold fld ntfnBtA layout.ntfn.BOUND_TCB; rfl
  rw [e2, hng']; exact e

/-- **The entry's `vfit`** from `VcOK.fit`. -/
theorem vfit_of (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub) {vc : U64}
    (hvK : vc ≠ 0#u64 → vc ∈ K.vcpus) : vc ≠ 0#u64 → vc.val + 4096 ≤ 2 ^ 64 := fun h0 =>
  hF.fit vc (by rw [← hl.vcpus]; exact hvK h0)

/-- **The exit's `buf`** (gen 8) from P1's `VcTy.buf` (the run frame is in `Ub`), `VcTy.usr` (the words of `Ub` are
aligned) and `VcLink.user` (`Ub` is the layout's user words). -/
theorem buf_of (hl : VcLink K Cs Nt OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (hcur : L.curW s ∈ T)
    {vc : U64} (hg : vc = L.mem s (runVcpuA (L.curW s))) :
    vc ≠ 0#u64 → ∃ U : Set U64, (∀ b ∈ U, b ∈ K.user) ∧ (∀ b ∈ U, Aligned b) ∧ RunBuf st U s (L.curW s) :=
  fun h0 => ⟨Ub, fun b hb => hl.user ▸ hb, fun b hb => (hT.usr b hb).out.1, hT.buf _ hcur (hg ▸ h0)⟩

/-- **The first half of the entry's `gbind`**: a VCPU's bound guest is a TCB of the layout (`VcObj`). -/
theorem gbind_tcb_of (hl : VcLink K Cs Nt OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hTK : ∀ t ∈ T, K.heap t = some .tcb) {vc : U64} (hvK : vc ≠ 0#u64 → vc ∈ K.vcpus) :
    vc ≠ 0#u64 → L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb := by
  intro h0 hg0
  have hv : vc ∈ Vc := by rw [← hl.vcpus]; exact hvK h0
  have h := (hT.obj vc hv).2.1
  rw [vtcb_self] at h
  rcases h with e | e
  · exact absurd e hg0
  · exact hTK _ e

/-- **The entry's `gbind`** from `gbind_tcb_of`, `vof` and the missing back-link `VcBack` [J]. -/
theorem gbind_of (hl : VcLink K Cs Nt OS Vc Ub) (hT : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hTK : ∀ t ∈ T, K.heap t = some .tcb) (hof : VcpuOfOK K (L.mem s)) (hB : VcBack st Vc s) {vc : U64}
    (hvK : vc ≠ 0#u64 → vc ∈ K.vcpus) :
    vc ≠ 0#u64 → L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc := by
  intro h0 hg0
  have ht := gbind_tcb_of hl hT hTK hvK h0 hg0
  refine ⟨ht, ?_⟩
  rw [← hof _ ht]
  exact hB vc (by rw [← hl.vcpus]; exact hvK h0) hg0

end ent

/-! ## `huf` of the exit -/

section huf
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64}

/-- **The exit's sets are kept by a user-word write**, the locks kept (`ownV` reads no user word). -/
theorem vx_sets_wr (hK : RegionOKV K) (hU : UserOKV K) {s : S} {b : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (v : U64) (hl : Locks (L.wr s b v) = Locks s) :
    VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s := by
  have eo : OwnMapV.ownV K (L.mem (L.wr s b v)) = OwnMapV.ownV K (L.mem s) :=
    OwnMapV.ownDepV hK hU _ _ (fun x hx hxu =>
      L.mem_wr_ne hba hx (fun e => hxu (by rw [← UScalar.eq_of_val_eq e]; exact hb)))
  refine ⟨?_, ?_, ?_⟩ <;> funext w
  · simp only [VxRS, RPerm, GateOnly, eo, hl, LawfulStore.cpu_wr]
  · simp only [VxWS, WPerm, eo, hl, LawfulStore.cpu_wr]
  · simp only [VmDS, LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr s b v)]

/-- **The exit's `huf`** from `hQ` [J] (a user-word write keeps `VxPre`) and `hlk` [P] (it keeps the glue's
locks). -/
theorem vxa_huf_of (hK : RegionOKV K) (hU : UserOKV K)
    (hQ : ∀ s b v, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v))
    (hlk : ∀ (s : S) b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    ∀ s b v, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s := by
  intro s b v P hb hba
  have hl := hlk s b v hb hba
  exact ⟨hQ s b v P hb hba, hl, vx_sets_wr hK hU hb hba v hl⟩

end huf

end

end Fl4ProofsA64.P2.PathObl
