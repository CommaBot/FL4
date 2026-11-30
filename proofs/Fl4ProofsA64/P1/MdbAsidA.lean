/-
P1 (aarch64, gen 118): **ASIDPool Assign on `SysL ∧ SymL`** (Architect ruling of 2026-11-29 17:09Z, gen 118 item 1).

* **`obj.Slot.set_cap.sysLA`** (the in-place step: every earlier `SysL` producer moves or inserts): `set_cap` of a
  cap `nc` into an `OS` slot `x` holding `c`, where the cap read back (`dc`, the decode of `nc`'s encoding) is a
  VSpace root cap (**`VsRootK`**: `Pml4` / `Ept` / `HighVSpace`) with `InsC dc c` (MdbInsL: `UB`, `AlikeA`, `NZA`,
  `FE`, `UA`, `c` no untyped, `c` not `Null`), `x` off `BufS` and (unless `dc` is an `EptCap`) off `EptS`, keeps
  `SysL ∧ SymL ∧ VcCap` and `BlkOK`. The fields: `MdbST` by the in-place MDB steps (MdbA64's `MdbLk.set_cap` /
  `RngOneA64.set_cap`, MdbKind's `KindA.set_cap`, MdbNull's `NullLk.set_cap` / `ClsA.set_cap`, MdbTreeF's
  `TreeA.set_cap`), `UtRev` by the kept link words (`set_cap_links`, `revocable_congr`), `ValidUntypedA ∧ UtZeroA` by
  MdbUZS's `vzW`, `CoverA` / `CoverZ` by MdbCov's `CoverR.stepG` (MdbCovC's `CovBy.ua`, MdbCovZ's `CovZ.uaF`),
  `ZombiesFinal` directly (`dc` no `Zombie`, a key `dc` of `c`'s pointer), `KsOffA` by `KsOffA.of_ub`, the `CapInv`
  fields by MdbIrqC's `CapInv.ins`, `LiveNamed` by `NamesKept.of_alike`, `CnOmega ∧ BufHold` by `BufInv.map`,
  `SymL ∧ ValidReplies ∧ A64Layout` by MdbLiveK's `SVL.cw`, `IpcAl` by `IbK.of_w`, `BlkOK` by QueueSlots7's
  `blk_of_capw`.
* **`CapRt.rt_EptA`**: the round trip of an `Ept` cap whose ASID may exceed 20 bits (the decode keeps the pointer,
  level, `mapped` flag and address; the ASID is masked): the Assign arm writes `Ept p 0 true asid 0` with `asid` the
  pool's base plus the free index, which no invariant bounds.
* **`PoolW`** / **`PoolOff`** (the ruled case fact, owed at entry beside `VsTy`, not a `SysL` field): an ASID-table
  entry's pool words are aligned words of `Ω \ Sg`, off the `OS` slots, the state block and the nodes (the AArch64
  form of QueueDecVs's [J] `VsPlaceA.pool`). The pool word write is then MdbLiveX's `SysL.dfT` with that word as the
  `Bw` word (as MdbIrqC's `interrupt.set_irq_state.sysL`).
* Arm **`vspace.decode.assignL`** (`vspace.decode`'s `AsidPool` arm at `ARMASIDPoolAssign`, crates/fl4-core/src/arch/
  aarch64/vspace.rs: the caller's restart by MdbIrqC's `sched.set_thread_state.restartS`, the extra slot's `Pml4` /
  `HighVSpace` / level-0 `Ept` cap set mapped in place, the pool word), `syscall.decode_invocation.assign_sysL`; top
  **`DecArmLD8`** (`DecArmLD7` ∨ ASIDPool Assign) / **`syscall.decode_invocation.armLD8`** (MdbIrqH's `armLD7`
  byte-identical).

* (gen 132, ruling item 1) **`AsgPost`** (what Assign keeps from the decode's state: the base, the ASID-table words
  at a `VrOK` placement, every `OS` cap kept or a VSpace root cap before and after; `refl`, `sts`, `wr`),
  `capA_wr_offA`, `OSOK.inOS`, `asW_at`, `pool_write.asg`, **`obj.Slot.set_cap.assignKW`**, and the widened arm
  **`vspace.decode.assignLW`** / **`syscall.decode_invocation.assignLW`** (post `(SysL ∧ SymL) ∧ BlkOK ∧ AsgPost`);
  `assignL` / `assign_sysL` are now their projections (statements byte-identical). MdbArmQ reads `AsgPost`.

Named premises: none new (QueueDecIrq's [P] `MaxSpi`, QueueSignal's [J] `RunVcpuInv` as in `armLD7`). Case facts:
**`PoolOff`** (ruled; at `assignL` / `armLD8`, for the Assign arm only).
-/
import Fl4ProofsA64.P1.MdbIrqH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1

namespace CapRt

set_option maxHeartbeats 1000000 in
/-- **The round trip of an `Ept` cap with any ASID**: the decode returns an `Ept` cap of the same pointer, level,
`mapped` flag and address (module docstring). -/
theorem rt_EptA (p level : U64) (m : Bool) (asid va : U64) (hp : Canonical p) (h1 : level.val < 64)
    (h3 : va.val < 2 ^ 48) :
    ∃ a', decodeF (encodeF (.Ept p level m asid va)).1 (encodeF (.Ept p level m asid va)).2 = .Ept p level m a' va := by
  have h1 := hb (k := 6) h1; have h3 := hb (k := 48) h3
  have htag := tag_gen (w := (encodeF (.Ept p level m asid va)).1) (k := 23) (by bvext) (by decide)
  have hun := unpack_gen (encodeF (.Ept p level m asid va)).1 p hp (by
    intro j hj hj'; simp only [encodeF, BitVec.getElem_or, tagF, packF, getElem_bF, BitVec.getElem_and, BitVec.getElem_shiftLeft, asidHiF, M48]
    interval_cases j <;> simp)
  simp only [decodeF, htag, hun]
  clear htag hun
  refine ⟨⟨asidF (encodeF (.Ept p level m asid va)).1 49 (encodeF (.Ept p level m asid va)).2⟩, ?_⟩
  simp only [encodeF]
  congr 1 <;> fields

end CapRt

open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The in-place step -/

/-- **A VSpace root cap** (the caps ASIDPool Assign rewrites in place). -/
def VsRootK (c : capability.Cap) : Prop :=
  (∃ p m a, c = .Pml4 p m a) ∨ (∃ p l m ad v, c = .Ept p l m ad v) ∨ ∃ p m a, c = .HighVSpace p m a

set_option maxHeartbeats 4000000 in
/-- **`set_cap` of a VSpace root cap in place keeps `SysL ∧ SymL ∧ VcCap` and `BlkOK`** (module docstring). -/
theorem obj.Slot.set_cap.sysLA (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    {x : U64} {c nc dc : capability.Cap} (hx : x ∈ OS) (hc : capA st s x = c)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c) (hK : VsRootK dc)
    (hxB : x ∉ BufS H.tcbs) (hxE : x ∉ EptS H.tcbs ∨ EptCap dc) :
    obj.Slot.set_cap st x s nc ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ VcCap st Vc OS s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ capA st s' x = dc ∧
      ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have w0 := obj.Slot.set_cap.capw (st := st) (s := s) (c := nc) (hO.slot x hx)
  rw [set_cap_eq (CapRt.encode_eq nc), WP.spec_ok] at w0 ⊢
  generalize hs' : L.wr (L.wr s x ⟨(CapRt.encodeF nc).1⟩) (wa x 8#u64) ⟨(CapRt.encodeF nc).2⟩ = s' at w0
  have hd : capability.Cap.decode ⟨(CapRt.encodeF nc).1⟩ ⟨(CapRt.encodeF nc).2⟩ = ok dc := by
    rw [CapRt.decode_eq]; exact congrArg ok hdc
  have ed : capA st s' x = dc := by rw [← hs']; exact capA_wr2_self hO hx hd
  have hk : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := fun y hy e => by
    rw [← hs']; exact capA_wr2_other hO hx hy e
  have hc0 : capA st s x ≠ .Null := by rw [hc]; exact C.nn
  have hnc : dc ≠ .Null := by
    rcases hK with ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ | ⟨p, m, a, rfl⟩ <;> exact fun h => by cases h
  have hkey : RngKeyA dc ↔ RngKeyA (capA st s x) := by rw [hc]; exact C.al.1
  have hcl : RngKeyA (capA st s x) → clsA dc = clsA (capA st s x) := fun h => by rw [hc] at h ⊢; exact (C.al.2 h).1
  have hpk : RngKeyA (capA st s x) → ptrA dc = ptrA (capA st s x) ∧ kindA dc = kindA (capA st s x) := fun h =>
    ⟨ptrA_of_cls (hcl h), by rw [hc] at h ⊢; exact (C.al.2 h).2⟩
  have hua : UA dc (capA st s x) := by rw [hc]; exact C.ua
  -- the cap map and the frame
  have u : UBm st OS s s' := fun y hy => by
    by_cases e : y = x
    · subst e; exact ⟨y, hy, by rw [ed, hc]; exact C.ub⟩
    · exact ⟨y, hy, by rw [hk y hy e]; exact UB.refl _⟩
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w0 fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w0 (fun _ _ hb' => Or.inl hb') u
  have ksk : L.ksb s' = L.ksb s := w0.1
  -- the MDB
  obtain ⟨⟨hm, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨G, par, hM, hRO, hKd, hN, hC, hT, hU⟩ := hm
  have hG : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have hT' := TreeA.set_cap hO (⟨hM, hT, hU⟩ : TreeA st OS G par s) hx hd hnc hc0 hua
  rw [hs'] at hT'
  have hm' : MdbST st OS s' := by
    rw [← hs']
    exact ⟨G, par, hM.set_cap hO hx hd hnc hc0, hRO.set_cap hO hG hx hd hkey hcl, hKd.set_cap hO hx hd hkey hpk,
      hN.set_cap hO hx hd hnc, hC.set_cap hO hx hd hkey hcl, hT, by rw [hs']; exact hT'.ut⟩
  have hR' : UtRev st OS s' := fun v hv hcv => by
    have e24 := (set_cap_links (st := st) (s := s) (w0 := ⟨(CapRt.encodeF nc).1⟩)
      (w1 := ⟨(CapRt.encodeF nc).2⟩) hO hx v hv).2
    rw [hs'] at e24
    rw [revocable_congr e24]
    by_cases e : v = x
    · rw [e, ed, C.ua.isut, C.ut] at hcv; cases hcv
    · rw [hk v hv e] at hcv; exact hR v hv hcv
  -- the covers
  have stepR : ∀ {R : capability.Cap → U64 → Prop}, (∀ y, R c y → R dc y) → CoverR R st OS s → CoverR R st OS s' :=
    fun hRc h => CoverR.stepG h ksk (fun z hz _ => ⟨z, hz, fun y hy => by
        by_cases e : z = x
        · subst e; rw [ed]; rw [hc] at hy; exact hRc y hy
        · rw [hk z hz e]; exact hy⟩)
      (fun y hy _ _ => Or.inl (by
        by_cases e : y = x
        · subst e; exact hc0
        · rw [← hk y hy e]; assumption))
  have hCA' : CoverA st OS s' := stepR (fun y h => CovBy.ua C.ua h) hCA
  have hcz' : CoverZ st OS s' := stepR (fun y h => CovZ.uaF C.ua C.fe C.al h) B.sys.cz
  -- `ZombiesFinal`
  have hz' : ZombiesFinal st OS s' := by
    intro z hzO p t n hcz v hv hvz hkv
    have hzx : z ≠ x := fun e => by rw [e, ed] at hcz; exact C.nz p t n hcz
    rw [hk z hzO hzx] at hcz
    by_cases e : v = x
    · subst e
      rw [ed] at hkv ⊢
      have hk0 := hkey.1 hkv
      rw [(hpk hk0).1]
      exact hz z hzO p t n hcz v hv hvz hk0
    · rw [hk v hv e] at hkv ⊢; exact hz z hzO p t n hcz v hv hvz hkv
  -- the cap-predicate fields
  have hP : ∀ {P : capability.Cap → Prop}, (∀ c', VsRootK c' → P c') → ∀ {s1 : S}, CapInv st P OS s1 →
      (capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s1 y) → CapInv st P OS s' :=
    fun hp _ h e => CapInv.ins h (hp dc hK) e.1 e.2
  have e0 : capA st s' x = dc ∧ ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := ⟨ed, hk⟩
  have vsK : ∀ {P : capability.Cap → Prop}, (∀ p m a, P (.Pml4 p m a)) → (∀ p l m ad v, P (.Ept p l m ad v)) →
      (∀ p m a, P (.HighVSpace p m a)) → ∀ c', VsRootK c' → P c' := fun h1 h2 h3 c' hc' => by
    rcases hc' with ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ | ⟨p, m, a, rfl⟩
    · exact h1 p m a
    · exact h2 p l m ad v
    · exact h3 p m a
  have hcn : CnOP H dc := vsK (P := CnOP H) (fun _ _ _ => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
    (fun _ _ _ _ _ => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
    (fun _ _ _ => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩) dc hK
  have bi : BufInv st H OS s' := (BufInv.of B.cn B.bh).map fun y hy => by
    by_cases e : y = x
    · subst e; exact Or.inr (Or.inr ⟨hxB, by rw [ed]; exact hcn⟩)
    · exact Or.inr (Or.inl (hk y hy e))
  have ep' : EptSlot st H OS s' := fun y hy hE => by
    by_cases e : y = x
    · subst e; rw [ed]; exact hxE.resolve_left (fun h => h hE)
    · rw [hk y hy e]; exact B.ep y hy hE
  refine ⟨⟨⟨⟨⟨⟨hm', hR', (vzW hH ⟨hV, hZ⟩ w0 u).1, (vzW hH ⟨hV, hZ⟩ w0 u).2, hCA'⟩, hz', hks.of_ub ksk u⟩,
      hP (P := FrP H) (vsK (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)) B.sys.fr e0, hcz',
      hP (P := UtCP H) (vsK (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ h => by cases h)) B.sys.ur e0⟩,
    B.ln.ag g (NamesKept.of_alike fun z hzO _ => ⟨z, hzO, by
      by_cases e : z = x
      · subst e; rw [ed, hc]; exact C.al
      · rw [hk z hzO e]; exact AlikeA.refl _⟩), vr', ly', bi.cn, bi.bh,
    (hP (vsK (P := IdP (L.idleW s) (L.mem s (scA (L.idleW s))))
      (fun _ _ _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      (fun _ _ _ _ _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
      (fun _ _ _ => ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩)) B.ci e0).idleMv
      g.idle (g.idleSc q.idleT),
    hP (vsK (P := ScCapP H.scs) (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)) B.sc e0,
    CtOff.ks ksk (hP (vsK (fun _ _ _ => CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
      (fun _ _ _ _ _ => CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
      (fun _ _ _ => CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))) B.ct e0),
    FrOff.ks ksk (hP (vsK (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)) B.fo e0),
    ep', B.ipc.keep (IbK.of_w q.tcbs w0 fun y hy => ib_not_cw q hy)⟩, y',
    hP (vsK (P := VcCapP Vc) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h)) V e0⟩,
    (blk_of_capw hb.blk w0 fun _ h => h).1, ed, hk⟩

/-! ## The pool word -/

/-- **A pool word** (the ruled placement, module docstring): an aligned word of `Ω \ Sg`, off the `OS` slots, the
state block and the nodes. -/
structure PoolW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s : S) (b : U64) :
    Prop where
  al : Aligned b
  om : b ∈ H.omega
  sg : b ∉ H.frame
  os : ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)
  ks : RegionOffNodes st Cs s b.val (b.val + 8)

/-- **[case fact, ruled 2026-11-29 17:09Z] `PoolOff`**: every nonzero ASID-table entry's pool entries are `PoolW`
words (the AArch64 `SysL` form of QueueDecVs's [J] `VsPlaceA.pool`; owed at entry beside `VsTy`, for the Assign arm). -/
def PoolOff (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s : S) : Prop :=
  ∀ i, vspace.asid_table st s i ⦃ pool => pool ≠ 0#u64 → ∀ asid,
    PoolW st H Cs OS s (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) ⦄

set_option maxHeartbeats 2000000 in
/-- **The pool word's write keeps `SysL ∧ SymL`** (MdbLiveX's `SysL.dfT`, the word as its `Bw` word). -/
theorem pool_write.sysL (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S} {b v : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hw : PoolW st H Cs OS s0 b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    SysL st H Cs OS ia ie (L.wr s b v) ∧ SymL st H Cs (L.wr s b v) := by
  have q := h.1.choose_spec.choose_spec
  have w : WritesIn st s (L.wr s b v) (· = b) := writesIn_wr hw.al
  have hBw : ∀ b', b' = b → b' ∈ H.omega ∧ b' ∉ H.frame := fun b' e => e ▸ ⟨hw.om, hw.sg⟩
  have lvN : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s b v) :=
    LvF.ofCwN (LvC.of_blk h) w fun b' _ hb' => Or.inl (Or.inr (hBw b' hb'))
  exact SysL.dfT (Ko := ∅) (Bw := (· = b)) hH hO h.bxi (Or.inr lvN)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b' hb' => Or.inl (hBw b' hb'))
    (fun y hy b' h1 h2 e => hw.os y hy (by rw [← e]; exact ⟨h1, h2⟩)) B Y (DFB.ofBw (LvC.of_blk h) w hBw)
    (B.ipc.keep (IbK.of_w q.tcbs w fun y hy e => ib_out q hy (q.omega _ hw.om) e))

/-! ## ASIDPool Assign -/

theorem insC_vs {c c' : capability.Cap} (hp : capability.Cap.ptr c' = capability.Cap.ptr c)
    (hph : objects.cap_is_physical c' = objects.cap_is_physical c)
    (hs : objects.cap_size_bits c' = objects.cap_size_bits c) (hk : kindA c' = kindA c) (hK : VsRootK c')
    (hKc : VsRootK c) : InsC c' c := by
  have nf : ∀ d, VsRootK d → isUtA d = false ∧ isFrA d = false ∧ NZA d ∧ kindA d ≠ 0 := fun d hd => by
    rcases hd with ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ | ⟨p, m, a, rfl⟩ <;>
      exact ⟨rfl, rfl, (fun _ _ _ h => by cases h), by simp [kindA]⟩
  obtain ⟨u1, f1, z1, -⟩ := nf c' hK
  obtain ⟨u2, f2, -, k2⟩ := nf c hKc
  exact insC_of hp hph hs u1 u2 (f1.trans f2.symm) f1 hk z1 k2

/-- **The in-place `set_cap` at the Assign arm**, from the decode's state `s` to any later state `s1` keeping the
`OS` words: `sysLA` with `Vc` the universe, `x` off `BufS` by `BufHold` (`c` a VSpace root cap). -/
theorem obj.Slot.set_cap.assignK {Rp Nt : Set U64} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hxO : x ∈ OS)
    {c nc dc : capability.Cap} (hc : capA st s x = c) (hKc : VsRootK c)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c) (hK : VsRootK dc)
    (hE : x ∉ EptS H.tcbs ∨ EptCap dc) (s1 : S)
    (h1 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1) (k1 : OSKeep st OS s s1)
    (B1 : SysL st H Cs OS ia ie s1) (Y1 : SymL st H Cs s1) :
    obj.Slot.set_cap st x s1 nc ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have hxB : x ∉ BufS H.tcbs := fun hB => by
    rcases B.bh x hxO hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hc] at h <;>
      rcases hKc with ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ | ⟨p, m, a, rfl⟩ <;> cases h
  exact WP.spec_mono (obj.Slot.set_cap.sysLA (Vc := Set.univ) P.heap P.os h1.bxi B1 Y1
    (fun _ _ _ _ => Set.mem_univ _) hxO (by rw [k1.capA hxO, hc]) hdc C hK hxB hE) fun _ h =>
    ⟨⟨h.1.1, h.1.2.1⟩, h.2.1⟩

/-! ## (gen 132) What Assign keeps -/

/-- (gen 132) A word written off a slot's 32 bytes keeps its cap (MdbPoolN's `capA_wr_off`). -/
theorem capA_wr_offA {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S} {y b v : U64} (hy : y ∈ OS) (hb : Aligned b)
    (h : ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)) : capA st (L.wr s b v) y = capA st s y := by
  obtain ⟨v8, -, -⟩ := vals hO hy
  unfold capA
  rw [L.mem_wr_ne hb (hO.al0 hy) (fun e => h ⟨by omega, by omega⟩),
    L.mem_wr_ne hb (hO.al hy (k := 8#u64) (by simp) (by simp)) (fun e => h ⟨by omega, by omega⟩)]

/-- (gen 132) The slot words of `OS` as cap-slot words of the word set `InOS OS` (MdbPoolN's `cdt.insert.osK`). -/
theorem OSOK.inOS {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) : OSOK (∅ : Set U64) {b | InOS OS b} ∅ OS :=
  ⟨fun z hz => ⟨hO.al0 hz, fun o ho _ => Or.inr ⟨⟨z, hz, by rw [wv (hO.fit z hz) ho]; omega,
    by rw [wv (hO.fit z hz) ho]; omega⟩, Set.notMem_empty _⟩⟩, hO.fit, hO.disj, hO.nz⟩

/-- The ASID-table word of entry `j` is an `AsW` word. -/
theorem asW_at (kb j : U64) : AsW kb (wa kb (AtOff j)) :=
  let ⟨h1, h2, h8⟩ := AtOff.v j; ⟨AtOff j, h1, h2, h8, rfl⟩

/-- (gen 132) **What ASIDPool Assign keeps from the decode's state `s`** (the facts `PoolOff`, `PoolNamed` and `VcCap`
after Assign read, MdbArmQ): the state block's base, the ASID-table words (at any `VrOK` placement of the decode's
state, the entry record's `DelIn.del.vr`), and every `OS` cap kept or a VSpace root cap before and after. -/
structure AsgPost (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  tab : ∀ {Vc Ub Pt : Set U64}, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt →
    ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))
  cap : ∀ y ∈ OS, capA st s' y = capA st s y ∨ (VsRootK (capA st s y) ∧ VsRootK (capA st s' y))

theorem AsgPost.refl (s : S) : AsgPost st H OS s s := ⟨rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

/-- `AsgPost` across the caller's restart (`sts_fine`'s frame: QueueVsKeep's `vsk_sts`). -/
theorem AsgPost.sts {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s s1 : S}
    (q : SchedQueuesInv st H.tcbs Cs H.omega H s Q Rq) {t : U64} (ht : t ∈ H.tcbs)
    (hw : WritesIn st s s1 (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (k1 : OSKeep st OS s s1) : AsgPost st H OS s s1 :=
  ⟨hw.1, fun hvr j => vsk_sts hvr q ht hw _ (Or.inr (asW_at _ j)), fun y hy => Or.inl (k1.capA hy)⟩

/-- `AsgPost` across the pool word's write (the word off the state block and the `OS` slots: `PoolW`). -/
theorem AsgPost.wr (hO : OSOK H.tcbs H.omega H.frame OS) {s s2 : S} (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    {b v : U64} (A : AsgPost st H OS s s2) (hw : PoolW st H Cs OS s b) : AsgPost st H OS s (L.wr s2 b v) where
  ksb := by rw [LawfulStore.ksb_wr]; exact A.ksb
  tab hvr j := by
    have := (AtOff.v j).1; have := (AtOff.v j).2.1
    have hv : (wa (L.ksb s) (AtOff j)).val = (L.ksb s).val + (AtOff j).val := wadd_val (by omega)
    rw [L.mem_wr_ne hw.al (hvr.al _ (Or.inr (asW_at _ j))) (fun e => by rcases hw.ks.2 with g | g <;> omega)]
    exact A.tab hvr j
  cap y hy := by rw [capA_wr_offA hO hy hw.al (hw.os y hy)]; exact A.cap y hy

/-- (gen 132) **The pool word's write with `BlkOK` and `AsgPost`**, flat (the decode's goal shape; `pool_write.sysL`, QueueSlots7's `blk_capw_wr`,
`AsgPost.wr`). -/
theorem pool_write.asg (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S} {b v : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hw : PoolW st H Cs OS s0 b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (A : AsgPost st H OS s0 s)
    (hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64) :
    SysL st H Cs OS ia ie (L.wr s b v) ∧ SymL st H Cs (L.wr s b v) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s b v) ∧
      AsgPost st H OS s0 (L.wr s b v) :=
  ⟨(pool_write.sysL hH hO h hw B Y).1, (pool_write.sysL hH hO h hw B Y).2,
    blk_capw_wr h hw.al (Or.inr ⟨hw.om, hw.sg⟩), A.wr hO hkw hw⟩

/-- (gen 132) **The in-place `set_cap` at the Assign arm with `AsgPost`** (`assignK` with the cap facts of `sysLA`
and the write frame of `set_cap.capw` at the word set `InOS OS`). -/
theorem obj.Slot.set_cap.assignKW {Rp Nt : Set U64} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot x : U64} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hxO : x ∈ OS)
    {c nc dc : capability.Cap} (hc : capA st s x = c) (hKc : VsRootK c)
    (hdc : CapRt.decodeF (CapRt.encodeF nc).1 (CapRt.encodeF nc).2 = dc) (C : InsC dc c) (hK : VsRootK dc)
    (hE : x ∉ EptS H.tcbs ∨ EptCap dc) (s1 : S)
    (h1 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1) (k1 : OSKeep st OS s s1)
    (B1 : SysL st H Cs OS ia ie s1) (Y1 : SymL st H Cs s1) (A1 : AsgPost st H OS s s1) :
    obj.Slot.set_cap st x s1 nc ⦃ s' => (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ AsgPost st H OS s s' ⦄ := by
  have hxB : x ∉ BufS H.tcbs := fun hB => by
    rcases B.bh x hxO hB with h | ⟨_, _, _, _, _, _, _, h⟩ <;> rw [hc] at h <;>
      rcases hKc with ⟨p, m, a, rfl⟩ | ⟨p, l, m, ad, v, rfl⟩ | ⟨p, m, a, rfl⟩ <;> cases h
  have hO' := OSOK.inOS P.os
  refine WP.spec_mono (WP.spec_and (obj.Slot.set_cap.sysLA (Vc := Set.univ) P.heap P.os h1.bxi B1 Y1
    (fun _ _ _ _ => Set.mem_univ _) hxO (by rw [k1.capA hxO, hc]) hdc C hK hxB hE)
    (obj.Slot.set_cap.capw (st := st) (s := s1) (c := nc) (hO'.slot x hxO))) fun s' ⟨h, w⟩ =>
    ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, w.1.trans A1.ksb, fun hvr j => ?_, fun y hy => ?_⟩
  · rw [w.2.2 _ (hvr.al _ (Or.inr (asW_at _ j))) ?_]
    · exact A1.tab hvr j
    · rintro (⟨t, ht, -⟩ | ⟨hb, -⟩)
      · exact absurd ht (Set.notMem_empty _)
      · exact hvr.os _ (Or.inr (asW_at _ j)) hb
  · by_cases e : y = x
    · subst e; exact Or.inr ⟨hc ▸ hKc, h.2.2.1 ▸ hK⟩
    · rw [h.2.2.2 y hy e]; exact A1.cap y hy

set_option hygiene false in
/-- An error leaf at the decode's state. -/
local macro "aleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 ⟨⟨B, Y⟩, D.bxi.blk, AsgPost.refl s⟩
  | (simp only [error.invalid_cap, error.truncated, error.illegal, bind_ok]
     exact (WP.spec_ok _).2 ⟨⟨B, Y⟩, D.bxi.blk, AsgPost.refl s⟩))

set_option hygiene false in
/-- Assign's tail from the pool lookup on: the checks, the caller's restart, the in-place `set_cap` (`hset`: the new
cap's facts and the `ROOT_*` branch), the pool word's write. -/
local macro "assignTail" : tactic => `(tactic| (
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_auto) fun i _ => ?_
  obtain ⟨pool, epool, -⟩ := spec_exists_dut (P0.vspace.asid_table.p0 st s i hS)
  have hpool : pool ≠ 0#u64 → ∀ asid,
      PoolW st H Cs OS s (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
    have := hPO i
    rw [epool] at this
    exact (WP.spec_ok _).1 this
  rw [epool]
  simp only [bind_ok]
  refine spec_ite (fun _ => by aleaf) (fun hp0 => ?_)
  refine spec_ite (fun _ => by aleaf) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun _ => True) (by first
    | exact P0.vspace.decode_loop1.p0 st s _ _ _ hS
    | exact P0.vspace.decode_loop2.p0 st s _ _ _ hS
    | exact P0.vspace.decode_loop3.p0 st s _ _ _ hS) fun i1 _ => ?_
  refine spec_ite (fun _ => by aleaf) (fun _ => ?_)
  try simp only [lift, bind_ok]
  have q0 := D.bxi.blk.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
    (sts_fine s _ sched.TS_RESTART (q0.nodes _ q0.cur) (q0.tcbs _ hct))) fun s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, w1⟩ => ?_
  refine WP.spec_bind (Pₘ := fun s2 => (SysL st H Cs OS ia ie s2 ∧ SymL st H Cs s2) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧ AsgPost st H OS s s2) (by
    repeat' (first
      | exact hset _ s1 h1 k1 B1 Y1 (AsgPost.sts q0 hct w1 k1)
      | (rename_i hr; simp [vspace.ROOT_S1, vspace.ROOT_S2, vspace.ROOT_HIGH] at hr; done)
      | split)) fun s2 ⟨⟨B2, Y2⟩, h2, A2⟩ => ?_
  try simp only [lift, bind_ok]
  step as ⟨i3, hi3⟩
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.write_spec s2 _ _) fun s3 e3 => ?_
  subst e3
  rw [vs_mask511_mul8 _ i3 hi3]
  exact (WP.spec_ok _).2 (pool_write.asg P.heap P.os h2 (hpool hp0 _) B2 Y2 A2 B.ly.ksw)))

set_option maxHeartbeats 4000000 in
/-- (gen 132) **ASIDPool Assign keeps `SysL ∧ SymL`, `BlkOK` and `AsgPost`** (module docstring; `PoolOff`). -/
theorem vspace.decode.assignLW {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot (.AsidPool pptr abase) call buf extra ⦃ r s' _ =>
      (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ AsgPost st H OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  subst hl
  try dsimp only
  refine spec_ite (fun h => by simp at h) (fun _ => ?_)
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o ho => ?_
  rcases o with _ | x
  · aleaf
  obtain ⟨hxm, hx0⟩ := ho x rfl
  have hxO : x ∈ OS := P.ext x hxm hx0
  try dsimp only
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s x = cx at hwf
  cases cx
  case Pml4 ptr1 b1 a1 =>
    try dsimp only
    refine spec_ite (fun _ => by aleaf) (fun _ => ?_)
    have hset := fun asid => obj.Slot.set_cap.assignKW (Ac := Ac) P B hxO hc (Or.inl ⟨_, _, _, rfl⟩)
      (CapRt.rt_Pml4 ptr1 true asid hwf) (insC_vs (by first | rfl | simp [capability.Cap.ptr])
        (by first | rfl | simp [objects.cap_is_physical]) (by first | rfl | simp [objects.cap_size_bits]) rfl
        (Or.inl ⟨_, _, _, rfl⟩) (Or.inl ⟨_, _, _, rfl⟩)) (Or.inl ⟨_, _, _, rfl⟩)
      (Or.inl fun hE => by rcases B.ep x hxO hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hc] at h <;> cases h)
    assignTail
  case HighVSpace ptr1 b1 a1 =>
    try dsimp only
    refine spec_ite (fun _ => by aleaf) (fun _ => ?_)
    have hset := fun asid => obj.Slot.set_cap.assignKW (Ac := Ac) P B hxO hc (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
      (CapRt.rt_HighVSpace ptr1 true asid hwf) (insC_vs (by first | rfl | simp [capability.Cap.ptr])
        (by first | rfl | simp [objects.cap_is_physical]) (by first | rfl | simp [objects.cap_size_bits]) rfl
        (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) (Or.inr (Or.inr ⟨_, _, _, rfl⟩))) (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
      (Or.inl fun hE => by rcases B.ep x hxO hE with h | ⟨_, _, _, _, _, h⟩ <;> rw [hc] at h <;> cases h)
    assignTail
  case Ept ptr1 lv b1 ad va =>
    try dsimp only
    split
    · rename_i hlv
      try subst hlv
      try dsimp only
      refine spec_ite (fun _ => by aleaf) (fun _ => ?_)
      have hset := fun asid => obj.Slot.set_cap.assignKW (Ac := Ac) P B hxO hc (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)) (CapRt.rt_EptA ptr1 0#u64 true asid 0#u64 hwf.1 (by simp) (by simp)).choose_spec
          (insC_vs (by first | rfl | simp [capability.Cap.ptr])
            (by first | rfl | simp [objects.cap_is_physical]) (by first | rfl | simp [objects.cap_size_bits]) rfl
            (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)) (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
          (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)) (Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩))
      assignTail
    · aleaf
  all_goals aleaf

/-- **ASIDPool Assign keeps `SysL ∧ SymL`** (module docstring; `PoolOff`; gen 132: from `assignLW`). -/
theorem vspace.decode.assignL {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (call : Bool) (buf : U64) :
    vspace.decode st ar s a lbl len slot (.AsidPool pptr abase) call buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
  WP.spec_mono (vspace.decode.assignLW D P B Y hPO a hl len call buf) fun _ h => h.1

/-- (gen 132) **The `AsidPool` arm of `decode_invocation` at ASIDPool Assign to `assignLW`'s post.** -/
theorem syscall.decode_invocation.assignLW {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool pptr abase) blk call don fp buf extra ⦃ r s' _ =>
      (SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ AsgPost st H OS s s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.assignLW D P B Y hPO a hl len call buf

/-- **The `AsidPool` arm of `decode_invocation` at ASIDPool Assign keeps `SysL ∧ SymL`** (`PoolOff`). -/
theorem syscall.decode_invocation.assign_sysL {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool pptr abase) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode.assignL D P B Y hPO a hl len call buf

/-! ## The decode top -/

/-- (gen 118) The arms of `armLD7` and ASIDPool Assign. -/
def DecArmLD8 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD7 cap lbl ∨ ∃ p b, cap = .AsidPool p b ∧ lbl = fl4_abi.label.ARMASIDPoolAssign

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD8` arm** (module docstring): MdbIrqH's `armLD7` on
the `DecArmLD7` arms (byte-identical), ASIDPool Assign by `assign_sysL` under the case fact `PoolOff`. -/
theorem syscall.decode_invocation.armLD8 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD8 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hRV : RunVcpuInv st H.tcbs s)
    (hPO : ∀ p b, cap = .AsidPool p b → lbl = fl4_abi.label.ARMASIDPoolAssign → PoolOff st H Cs OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨p, b, rfl, hl⟩
  · exact syscall.decode_invocation.armLD7 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq hSC hRV len blk call don
      fp buf
  · exact WP.spec_mono (syscall.decode_invocation.assign_sysL D P B Y (hPO p b rfl hl) a hl len blk call don fp
      buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
