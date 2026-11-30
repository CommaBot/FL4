/-
# P2 (P2-A64S gen 6, AArch64): the syscall entry's words that are no user words

`ReadOnce` of the syscall entry (`sl_hro`, P2/SlOnceT.lean) guards every run but the ReplyRecv fault reply's buffer
loops on `SlRS s ∧ NU K` (`NU K`: aligned, not a user word). x86_64 gets the non-user facts of the region-`.none`
words from P3 (`SlJAt.nuKs` / `nuAsid` / `tabNU`); the AArch64 P2 cut takes them as one premise:

* **`SlNUK K s`** [J]: the kernel-state globals in `[ksb, ksb + 256)`, the 128 ASID table words and the pool
  words of each nonzero table entry (at `s`) are not user words (x86_64: P3 `SlJAt.nuKs` / `nuAsid` / `tabNU`, vlift's
  `SlJAtZ.vsU`; AArch64 VM lines: inside `VmPre.tab`). The real kernel never maps a kernel-state or ASID-pool frame
  to user space; without it a racy user word could be read twice (P2-A64S gen 5).
* `NU`, `nu_of_region`, `nu_tcb`, `nu_sc`, `nu_ep`, `nu_tslot`, `nu_rp`, `nu_scw`, `scs_heap`: words of a layout
  region are `NU` (`RegionOKX.kern`).
* `SlNB` (the bundle-free frame: `RegionOK`, `RegionOKX`, the kernel base and core, `SlNUK`; x86_64's `SlJAt` in
  the `SlOnce*` chain), `SlNB.nuNode`, `SlNB.nuKs`, `slSets_conv`.
* `scAccNU`, `nuReg`, `nuRegs`, `rdHead_hereN`; **`slAccC_nu`** (the common words of both arms at the prefix state,
  read and written, `NU`: node, `DOMAIN_TIME`, `CUR_DOMAIN`, `KERNEL_ROOT`, the ASID table and pools, the timer and
  release heads), `slCom_nu`, **`fltDec_nu`** (a declining trap arm's words), **`rrDR_nu`** (the ReplyRecv
  checks' words).
* **`SlOF`**, **`slOF_of`**: every entry fact of the syscall path at an entry state (x86_64's `SlOF`, from the A64
  chain's `SlPreB` / `SlEntJ` / `SlHereJ` / `SlAccK` and `SlNUK`; P1's user words `U` a parameter).

Premise: `SlNUK` [J] (a hypothesis of `slOF_of`). Everything else from the entry facts.
-/
import Fl4ProofsA64.P2.SlOnceL
import Fl4ProofsA64.P2.ProgGenSyLP
import Fl4ProofsA64.P2.AccessVmRRD
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The aligned words that are not user words of the layout `K`. -/
def NU (K : KLayout) (x : U64) : Prop := Aligned x ∧ x ∉ K.user

theorem nu_al {K : KLayout} : ∀ b, NU K b → Aligned b := fun _ h => h.1

theorem nu_of_region {K : KLayout} (hX : RegionOKX K) {b : U64} (ha : Aligned b)
    (hr : region K b ≠ .none) : NU K b := ⟨ha, hX.kern b hr⟩

theorem nu_tcb {K : KLayout} (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb) {o : U64}
    (h1 : 192 ≤ o.val) (h2 : o.val < 4096) (h3 : o.val % 8 = 0) : NU K (core.num.U64.wrapping_add t o) :=
  nu_of_region hX (hX.tcbW t ht o h1 h2 h3).2.2 (by rw [(hX.tcbW t ht o h1 h2 h3).1]; intro h; cases h)

theorem nu_sc {K : KLayout} (hX : RegionOKX K) {sc : U64} {z : Nat} (hz : K.heap sc = some (.sc z))
    {b : U64} (ha : Aligned b) (hb : InSC sc z b) : NU K b :=
  nu_of_region hX ha (by rw [hX.scW sc z hz b hb]; intro h; cases h)

theorem nu_ep {K : KLayout} (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .ep) {o : U64}
    (h1 : o.val < 16) (h2 : o.val % 8 = 0) : NU K (core.num.U64.wrapping_add p o) :=
  nu_of_region hX (hX.epW p hp o h1 h2).2 (by rw [(hX.epW p hp o h1 h2).1]; intro h; cases h)

theorem nu_rp {K : KLayout} (hX : RegionOKX K) {p : U64} (hp : K.heap p = some .reply) {o : U64}
    (h1 : o.val < 32) (h2 : o.val % 8 = 0) : NU K (core.num.U64.wrapping_add p o) :=
  nu_of_region hX (hX.rpW p hp o h1 h2).2 (by rw [(hX.rpW p hp o h1 h2).1]; intro h; cases h)

theorem nu_tslot {K : KLayout} (hK : RegionOK K) (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb)
    {i : U64} (hi : i.val < 6) :
    NU K (slotIdx t i) ∧ NU K (core.num.U64.wrapping_add (slotIdx t i) 8#u64) := by
  obtain ⟨hs, -, r8, -, a0, a8⟩ := hX.tslot t ht i hi
  exact ⟨nu_of_region hX a0 (by rw [hK.slot _ hs]; intro h; cases h),
    nu_of_region hX a8 (by rw [r8]; intro h; cases h)⟩

theorem nu_scw {K : KLayout} (hX : RegionOKX K) {sc : U64} {z : Nat} (hz : K.heap sc = some (.sc z)) {o : U64}
    (ho : o.val < 128) (h8 : o.val % 8 = 0) : NU K (core.num.U64.wrapping_add sc o) := by
  obtain ⟨-, am, -, rm⟩ := sc_off hX hz ho h8
  exact nu_of_region hX am (by rw [rm]; intro h; cases h)

theorem scs_heap {K : KLayout} {sc : U64} (h : sc ∈ K.heap.scs) : K.heap sc = some (.sc (K.heap.scBits sc)) := by
  obtain ⟨z, hz⟩ := h
  rw [hz]; simp [Heap.scBits, hz]

/-- **[J] The region-`.none` words the syscall path reads are not user words** (module docstring; x86_64: P3
`SlJAt.nuKs` / `nuAsid` / `tabNU`; AArch64 VM lines: inside `VmPre.tab : TabRd (VmRS …)`). -/
structure SlNUK (K : KLayout) (s : S) : Prop where
  ks : ∀ b, Aligned b → K.ksb.val ≤ b.val → b.val < K.ksb.val + 256 → b ∉ K.user
  tab : ∀ hi : U64, hi.val < 128 → atAF K.ksb hi ∉ K.user
  pool : ∀ hi : U64, hi.val < 128 → L.mem s (atAF K.ksb hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
    peAF (L.mem s (atAF K.ksb hi)) lo ∉ K.user

/-- The layout facts of an entry state (x86_64's `SlJAt` in the `SlOnce*` chain). -/
structure SlNB (K : KLayout) (s : S) : Prop where
  rok : RegionOK K
  rx : RegionOKX K
  ksb : L.ksb s = K.ksb
  cpu : (L.cpu s).val < K.ncores
  nk : SlNUK (L := L) K s

theorem SlNB.regionOK {K : KLayout} {s : S} (B : SlNB (L := L) K s) : RegionOK K := B.rok
theorem SlNB.regionOKX {K : KLayout} {s : S} (B : SlNB (L := L) K s) : RegionOKX K := B.rx

theorem SlNB.nuNode {K : KLayout} {s : S} (B : SlNB (L := L) K s) {T : Set U64}
    (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    NU K (L.nodeAt s (L.cpu s) o) := by
  have v := nodeAt_val hN ho
  refine nu_of_region B.rx (nodeAt_aligned hN ho h8) ?_
  rw [B.rx.node _ _ ⟨B.cpu, by rw [v]; simp only [LawfulStore.nodeBase, B.ksb]; omega,
    by rw [v]; simp only [LawfulStore.nodeBase, B.ksb]; omega⟩]
  intro h; cases h

theorem SlNB.nuKs {K : KLayout} {s : S} (B : SlNB (L := L) K s) {T : Set U64}
    (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    NU K (core.num.U64.wrapping_add (L.ksb s) o) := by
  have hf := hN.fits
  have ha := hN.align
  simp only [LawfulStore.nodeBase] at hf ha
  have e : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hal : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; rw [e]; omega
  exact ⟨hal, B.nk.ks _ hal (by rw [e, ← B.ksb]; omega) (by rw [e, ← B.ksb]; omega)⟩

/-- `SlSets` by the P1 sets convention. -/
theorem slSets_conv (K : KLayout) :
    SlSets K K.heap.tcbs K.heap.replies K.heap.scs K.heap.ntfns K.heap K.heap.scBits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scAccNU {K : KLayout} (hX : RegionOKX K) {sc : U64} {z : Nat} (hz : K.heap sc = some (.sc z)) :
    ScAcc (NU K) (fun _ => True) sc z :=
  ⟨fun b ha hb => nu_sc hX hz ha hb, fun _ _ _ => trivial, trivial⟩

theorem nuReg {K : KLayout} (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb) {r : U64}
    (hr : r.val < 384) : NU K (regA t r) := by
  obtain ⟨o, ho, e⟩ := regA_eq' (t := t) hr
  rw [e]
  exact nu_tcb hX ht (by omega) (by omega) (by omega)

theorem nuRegs {K : KLayout} (hX : RegionOKX K) {t : U64} (ht : K.heap t = some .tcb) : Regs (NU K) t :=
  fun _ hr => nuReg hX ht hr

variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- An SC homed here: its head refill at the prefix state is `NU`. -/
theorem rdHead_hereN (hA : P0.ArchTotal ar) (hX : RegionOKX K) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hh : SlHere (st := st) K Z Scs found s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1))
    {sc : U64} (hs : ScHere (st := st) K Z Scs s sc) : RdHead (L := L) (NU K) X sc := by
  obtain ⟨hz, hin, hmx, -⟩ := hs
  have hW : RefillsWF st X sc (Z sc) := by
    refine ((E.hI a X a1 LP).2.2.2.2.all sc hin).1 ?_
    obtain ⟨-, am, -, rm⟩ := sc_off hX hz (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
      (by simp [layout.sc.REFILL_MAX])
    show L.mem X (core.num.U64.wrapping_add sc layout.sc.REFILL_MAX) ≠ 0#u64
    rw [lp_mem ar hA E.hT E.hN E.hcT LP am (not_slDS_reg hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu
      (by rw [rm]; intro c h; cases h) (by rw [rm]; intro h; cases h))]
    exact hmx
  exact ScAcc.head (scAccNU hX hz) hW

/-- **The common words at the prefix state are `NU`**, read and written (`slAccC_of` at `NU K`; the ASID table and
pool words by `SlNUK`). -/
theorem slAccC_nu (hA : P0.ArchTotal ar) {s : S} (B : SlNB (L := L) K s)
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hh : SlHere (st := st) K Z Scs found s) (Ai : SlAccIn (st := st) ar K Locks Z Scs found s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) : SlAccC (L := L) Z (NU K) (NU K) X := by
  have hX := B.rx
  obtain ⟨kX, cX, -, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have nX : ∀ o, L.nodeAt X (L.cpu X) o = L.nodeAt s (L.cpu s) o := fun o => by rw [cX, nodeAt_of_ksb kX]
  have eN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 48 → o.val ≠ 40 →
      L.mem X (L.nodeAt X (L.cpu X) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o h1 h2 h3 h4 => by
    rw [nX]
    exact lp_mem ar hA E.hT E.hN E.hcT LP (nodeAt_aligned E.hN h1 h2) (not_slDS_node E.hN E.hT E.hcT h1 h3 h4)
  have ks : ∀ {o : U64}, o.val < 256 → o.val % 8 = 0 → NU K (core.num.U64.wrapping_add (L.ksb X) o) :=
    fun h1 h2 => by rw [kX]; exact B.nuKs E.hN h1 h2
  refine ⟨fun o h1 h2 => by rw [nX]; exact ⟨B.nuNode E.hN h1 h2, B.nuNode E.hN h1 h2⟩,
    ks (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]),
    ks (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]),
    ks (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT]), fun hi hhi => ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [kX, B.ksb]
    obtain ⟨r0, a0⟩ := hX.asidT hi hhi
    have e0 : L.mem X (atAF K.ksb hi) = L.mem s (atAF K.ksb hi) :=
      lp_mem ar hA E.hT E.hN E.hcT LP a0 (not_slDS_reg hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu
        (by rw [r0]; intro c h; cases h) (by rw [r0]; intro h; cases h))
    refine ⟨⟨a0, B.nk.tab hi hhi⟩, fun lo hlo hne => ?_⟩
    rw [e0] at hne ⊢
    exact ⟨(Ai.pool hi hhi hne lo hlo).1, B.nk.pool hi hhi hne lo hlo⟩
  · have eTm : L.mem X (tmA (L := L) X) = L.mem s (tmA (L := L) s) :=
      eN _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (by simp [layout.node.TIMER_MIN])
    rw [eTm] at h ⊢
    exact nu_tcb hX (Hh.tm h).1 (o := 3528#u64) (by simp) (by simp) (by simp)
  · have eRh : L.mem X (rhA (L := L) X) = L.mem s (rhA (L := L) s) :=
      eN _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
    rw [eRh] at h ⊢
    obtain ⟨ht, hs⟩ := Hh.rh h
    have eS : L.mem X (scA (L.mem s (rhA (L := L) s))) = L.mem s (scA (L.mem s (rhA (L := L) s))) :=
      lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ ht 3464#u64 (by simp) (by simp) (by simp)).2.2
        (not_slDS_tcb hX E.hN E.hT E.hcT E.hSt.1 Hh.ksb Hh.cpu ht (by simp) (by simp) (by simp) (by simp))
    rw [eS]
    exact ⟨nu_tcb hX ht (o := 3464#u64) (by simp) (by simp) (by simp), fun b ha hb => nu_sc hX hs.1 ha hb,
      rdHead_hereN ar hA hX E Hh LP hs⟩

/-- **The common words of both arms at the prefix state are `NU`** (`SlCom (NU K)`). -/
theorem slCom_nu (hA : P0.ArchTotal ar) {s : S} (B : SlNB (L := L) K s)
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hh : SlHere (st := st) K Z Scs found s) (Ai : SlAccIn (st := st) ar K Locks Z Scs found s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) : SlCom (L := L) (NU K) X := by
  have C := slAccC_nu ar hA B E Hh Ai LP
  exact ⟨fun o h1 h2 => (C.nd o h1 h2).1, C.dt, C.cd,
    ⟨(C.nd _ (by simp [l1Off]) (by simp [l1Off])).1, fun inv hinv => (C.nd _ (by simp; omega) (by simp <;> omega)).1⟩,
    C.tm, fun h => ⟨(C.rh h).1, (C.rh h).2.2⟩⟩

/-- **A declining trap arm's words at the prefix state are `NU`** (`FltDec (NU K)`; the receiver is the decided
thread, a heap TCB by `SlEnt.hthr`). -/
theorem fltDec_nu (hA : P0.ArchTotal ar) {s : S} (B : SlNB (L := L) K s)
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (N : SlEnt (st := st) K Locks found s) (Hh : SlHere (st := st) K Z Scs found s)
    (Ai : SlAccIn (st := st) ar K Locks Z Scs found s) (I : SlThrIn (st := st) K Locks found.1 s)
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    FltDec (L := L) (NU K) X (L.curW s) := by
  have hX := B.rx
  have C := slCom_nu ar hA B E Hh Ai LP
  obtain ⟨f0, f8, d0, d8⟩ := I.fh hS
  have ecap : obj.Slot.cap st (fhA (L := L) s) X = obj.Slot.cap st (fhA (L := L) s) s :=
    cap_congr (lp_mem ar hA E.hT E.hN E.hcT LP f0.1 d0) (lp_mem ar hA E.hT E.hN E.hcT LP f8.1 d8)
  refine ⟨C.nd, C.dt, C.cd, C.bm, C.tm, C.rh,
    nu_tslot B.rok hX E.hSt.1 (i := layout.tcb.SLOT_FAULT_HANDLER) (by simp [layout.tcb.SLOT_FAULT_HANDLER]),
    fun ptr bb x y g gr hcap => ?_⟩
  have hcap' : obj.Slot.cap st (fhA (L := L) s) s = ok (capability.Cap.Endpoint ptr bb x y g gr) := by
    rw [← ecap]; exact hcap
  have hpH : K.heap ptr = some .ep := by
    have h := N.hep hS ⟨ptr, bb, x, y, g, gr, hcap'⟩
    rwa [resPtr_ok hcap'] at h
  refine ⟨nu_ep hX hpH (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE]) (by simp [layout.ep.TAIL_STATE]),
    nu_ep hX hpH (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD]), fun hst d hd => ?_⟩
  have hdd : d = slThr st found.1 s := by
    rw [eq_of_spec_fd (obj.Ep.head.spec' (L := L) X ptr)] at hd
    rw [← ok_inj_ff hd]
    exact slThr_hd_trap ar hA E.hT E.hN E.hcT I hS LP hcap
  have hdT := N.hthr (slLive_trap ar hA E.hT E.hN E.hcT I hS LP hcap hst)
  rw [hdd]
  have tw : ∀ o : U64, 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      NU K (core.num.U64.wrapping_add (slThr st found.1 s) o) := fun o h1 h2 h3 => nu_tcb hX hdT h1 h2 h3
  exact ⟨tw 3360#u64 (by simp) (by simp) (by simp), tw 3520#u64 (by simp) (by simp) (by simp),
    fun _ => ⟨tw 3432#u64 (by simp) (by simp) (by simp), tw 3464#u64 (by simp) (by simp) (by simp),
      tw 3592#u64 (by simp) (by simp) (by simp), tw 3448#u64 (by simp) (by simp) (by simp),
      tw 3664#u64 (by simp) (by simp) (by simp)⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The ReplyRecv checks' words at the prefix state are `NU`** (`RrDR (NU K)`; the reply object and endpoint from
`SlEnt.hrp` / `SlHere.ep`, the replied thread a heap TCB by P1's reply invariant in `BXI`). -/
theorem rrDR_nu (hA : P0.ArchTotal ar) {s : S} (B : SlNB (L := L) K s)
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (hSe : SlSets K T Rp Scs Nt H Z)
    (N : SlEnt (st := st) K Locks found s) (Hh : SlHere (st := st) K Z Scs found s)
    (Ai : SlAccIn (st := st) ar K Locks Z Scs found s) (hS : ¬ SlTrap st s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) :
    RrDR (L := L) (NU K) X (L.curW s) found.1 found.2 := by
  have hX := B.rx
  have C := slCom_nu ar hA B E Hh Ai LP
  have hcH := E.hSt.1
  have hrp := N.hrp hS
  have hep := Hh.ep hS
  obtain ⟨⟨Q, Rq, hq⟩, hB, hXI, -, hSC⟩ := E.hI a X a1 LP
  have hX0 := hXI.2.2.toScExtra0
  obtain ⟨-, -, aT, -, -, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have tw : ∀ y, K.heap y = some .tcb → ∀ o : U64, 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      NU K (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => nu_tcb hX hy h1 h2 h3
  have hRp : found.1 ∈ Rp := by rw [hSe.replies, ← hSe.heap]; exact hrp
  have uT : ∀ u, L.mem X (rTcbA found.1) = u → u ≠ 0#u64 → u ∈ T := fun u hu hu0 => by
    obtain ⟨-, hT', -, -⟩ := hXI.2.1.back _ hRp (by rw [hu]; exact hu0)
    rw [hu] at hT'; exact hT'
  obtain ⟨KM, hKM, eKM⟩ := regA_eq (E.hT _ E.hcT) (r := layout.reg.MSG_INFO)
    (by simp [layout.reg.MSG_INFO, layout.reg.X1])
  have hKM' : KM.val = 264 := by rw [hKM]; simp [layout.reg.MSG_INFO, layout.reg.X1]
  have eS : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) := aT _ E.hcT 3464#u64 (by simp) (by simp) (by simp)
  have eB : L.mem X (boundA (L.curW s)) = L.mem s (boundA (L.curW s)) :=
    aT _ E.hcT 3368#u64 (by simp) (by simp) (by simp)
  refine ⟨C.nd, C.dt, C.cd, C.tm, C.rh, by rw [stA_eq]; exact tw _ hcH 3328#u64 (by simp) (by simp) (by simp),
    tw _ hcH 3464#u64 (by simp) (by simp) (by simp), fun _ => ?_, tw _ hcH 3592#u64 (by simp) (by simp) (by simp),
    by rw [eKM]; exact tw _ hcH KM (by omega) (by omega) (by omega), tw _ hcH 3368#u64 (by simp) (by simp) (by simp),
    tw _ hcH 3448#u64 (by simp) (by simp) (by simp), fun h0 => ?_,
    nu_rp hX hrp (o := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB]),
    nu_rp hX hrp (o := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
    nu_ep hX hep (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE]) (by simp [layout.ep.TAIL_STATE]),
    fun u hu hu0 => ?_, fun u hu hu0 _ => ?_, fun u hu hu0 _ hst hsc => ?_, fun u hu hu0 => ?_⟩
  · rw [eS]
    exact nu_scw hX (Hh.csc hS).1 (o := layout.sc.REFILL_MAX) (by simp [layout.sc.REFILL_MAX])
      (by simp [layout.sc.REFILL_MAX])
  · rw [eB] at h0 ⊢
    obtain ⟨hn, -⟩ := Hh.ntf hS h0
    obtain ⟨r1, -, a1'⟩ := hX.ntW _ hn layout.ntfn.TAIL_STATE (by simp [layout.ntfn.TAIL_STATE])
      (by simp [layout.ntfn.TAIL_STATE])
    obtain ⟨r2, -, a2⟩ := hX.ntW _ hn layout.ntfn.SC (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC])
    exact ⟨nu_of_region hX a1' (by rw [r1]; intro h; cases h), nu_of_region hX a2 (by rw [r2]; intro h; cases h)⟩
  · have hu' := hSe.tcb (uT u hu hu0)
    exact ⟨tw _ hu' 3464#u64 (by simp) (by simp) (by simp), tw _ hu' 3520#u64 (by simp) (by simp) (by simp),
      tw _ hu' 3432#u64 (by simp) (by simp) (by simp), tw _ hu' 3448#u64 (by simp) (by simp) (by simp)⟩
  · have hu' := hSe.tcb (uT u hu hu0)
    exact ⟨by rw [stA_eq]; exact tw _ hu' 3328#u64 (by simp) (by simp) (by simp),
      tw _ hu' 3376#u64 (by simp) (by simp) (by simp), tw _ hu' 3592#u64 (by simp) (by simp) (by simp)⟩
  · have huT := uT u hu hu0
    have hcS := (hX0.bound u huT hsc).1
    have hact := hB.sact u huT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hst)))))) hsc
    have hWF := (hSC.all _ hcS).1 ((hSC.act _ hcS).1 hact)
    exact ScAcc.head (R := NU K) (W := fun _ => True) (scAccNU hX (hSe.sc hcS)) hWF
  · exact tw _ (hSe.tcb (uT u hu hu0)) 3664#u64 (by simp) (by simp) (by simp)

/-! ## The entry facts -/

/-- **Every entry fact of the syscall path at an entry state** (x86_64's `SlOF`; `B : SlNB` for P3's `SlJAt`, the
sets by the P1 convention, P1's user words `U` a parameter). -/
structure SlOF (K : KLayout) (Locks : S → U64 → Prop) (m0 : U64 → U64) (n : I64) (found : U64 × U64)
    (Cs Ω U Sg Ac : Set U64) (s : S) : Prop where
  B : SlNB (L := L) K s
  E : SlPreB (st := st) ar K Locks m0 n found K.heap.tcbs Cs Ω U Sg K.heap.replies
    K.heap.scs K.heap.ntfns Ac K.heap K.heap.scBits s
  N : SlEnt (st := st) K Locks found s
  Hh : SlHere (st := st) K K.heap.scBits K.heap.scs found s
  Ai : SlAccIn (st := st) ar K Locks K.heap.scBits K.heap.scs found s
  P : SlPre (st := st) ar K Locks m0 n found K.heap.tcbs Cs Ω U Sg K.heap.replies
    K.heap.scs K.heap.ntfns Ac K.heap K.heap.scBits s
  I : SlThrIn (st := st) K Locks found.1 s
  D : SlDecIn (st := st) ar K Locks found s

/-- **`SlOF` from the A64 chain's entry facts and `SlNUK`** [J]. -/
theorem slOF_of (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K)
    (hUu : ∀ b ∈ U, b ∈ K.user) (a0 : A) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found K.heap.tcbs Cs Ω U Sg K.heap.replies
      K.heap.scs K.heap.ntfns Ac K.heap K.heap.scBits s)
    (Ej : SlEntJ (st := st) K Locks found s) (Hj : SlHereJ (st := st) K K.heap.scBits K.heap.scs found s)
    (Ak : SlAccK (st := st) ar K Locks found s) (Nk : SlNUK (L := L) K s) :
    SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s := by
  have N := slEnt_of ar hSt hA hX (slSets_conv K) a0 E Ej
  have Hh := slHere_of ar hSt hA hX (slSets_conv K) a0 E N Hj
  have Ai := slAccIn_of ar hA hK hX (slSets_conv K) E N Hh (slAccJ_of ar hA hK hX hUu E Hj Ak)
  have P := slPre_of ar hA hK hX E N Hh Ai
  exact ⟨⟨hK, hX, Hh.ksb, Hh.cpu, Nk⟩, E, N, Hh, Ai, P, slThrIn_of hK hX P.preG E.hSt.1 N,
    slDecIn_of ar hA hK hX E N Hh⟩

end

end Fl4ProofsA64.P2.PathObl
