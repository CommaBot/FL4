/-
P3 (aarch64, Stage 4, line vsx-D, CP D1): **the table and heap fields of the record after the pool is made**, the
pool twin of `P3/UtAsmHeapA` (`unmPt`, `tabS1`, `tabExt`, `vsVc`, `ptH`, `setsInH`, `bufOff`, `deadExt`, `utIpc`,
`scSize`, `frBase`, `devFr`, `thPos`).

The step is the pool's materialisation: the parent untyped is rewritten and the block `[frame, frame + 4096)` is
cleared; the typed heap gains the `other 12` object at `frame` and the relation's pools gain `frame`. The record before
it is the one after the childless parent's block was dropped (nothing of `H` or the spec heap is in the block).

* `poolHeapA_*`: the cap/heap/footprint facts.
* `PoolAsmHeapInA`: what the step supplies.
* **`poolRt_asmHeapA`**: the fields.
* `poolFrOffA`: the frame-cap premise `frOff` from `ensure_no_children` on the parent.

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtAsmHeapA
import Fl4ProofsA64.P3.Stage3PoolCapsA
import Fl4ProofsA64.P3.UtApHeap2A
import Fl4ProofsA64.P3.Stage3PoolJ5A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`frOff` from the childless parent**: no frame cap of `OS` meets the block of an untyped without children
(the frame-cap twin of `keyDisjoint_of_childlessA`). -/
theorem poolFrOffA {T Ω Sg OS : Set U64} {G : MdbGhostA} {s : S}
    (hO : OSOK T Ω Sg OS) (hTr : TreeA st OS G.chains G.par s) (hRev : UtRev st OS s)
    {u q b i : U64} {d : Bool} (hu : u ∈ OS) (hc : capA st s u = .Untyped q b i d)
    (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ())) :
    ∀ y ∈ OS, ∀ p sz r dv a1 a2 a3 a4 bits, capA st s y = .Frame p sz r dv a1 a2 a3 a4 → sz.bits = ok bits →
      p.val + 2 ^ bits.val ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val := by
  intro y hy p sz r dv a1 a2 a3 a4 bits hcy hbits
  have huy : y ≠ u := fun e => by
    rw [e, hc] at hcy
    cases hcy
  have hphys : physA (capA st s y) = true := by rw [hcy]; exact physA_of rfl
  have hut : isUtA (capA st s u) = true := by rw [hc]; rfl
  have hnd := cdt.ensure_no_children.noDesc hO hTr hu hc (hRev u hu hut) he
  have hdisj : DisjA (capA st s y) (capA st s u) := by
    by_contra hn
    rcases hTr.ut.drange u hu q b i d hc y hy huy hphys hn with hd | hd
    · exact hnd y hd
    · have bad := hTr.ut.anc y u hd hut
      rw [hcy] at bad
      cases bad
  have hreg := hTr.ut.reg u hu (by rw [hc]; exact physA_ut _ _ _ _)
  rw [hc] at hreg
  obtain ⟨hbase, htop, hfit⟩ := ut_rangeA (capA_ut_b hc) hreg
  have hregy := hTr.ut.reg y hy hphys
  have eb : baseA (capA st s y) = p.val := by
    unfold baseA
    rw [hcy, ptrA_of (c := .Frame p sz r dv a1 a2 a3 a4) (v := p) rfl]
  have es : sizeA (capA st s y) = bits := by
    rw [hcy]
    exact sizeA_of (by simpa [objects.cap_size_bits] using hbits)
  have b64 : bits.val < 64 := by
    rw [frameBitsE] at hbits
    obtain rfl := okinj hbits
    cases sz <;> decide
  have et : topA (capA st s y) = (p.val + (2 ^ bits.val - 1)) % 2 ^ 64 := by
    unfold topA
    rw [es, hcy, ptrA_of (c := .Frame p sz r dv a1 a2 a3 a4) (v := p) rfl, wa_val, mskA_val b64]
  have h1 : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
  have hp : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) b64
  have fit : p.val + 2 ^ bits.val ≤ 2 ^ 64 := by
    rw [eb, et] at hregy
    have := p.hBounds
    by_contra hn
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by simp at *; omega)] at hregy
    omega
  have etop : topA (capA st s y) = p.val + 2 ^ bits.val - 1 := by
    rw [et, Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  unfold DisjA at hdisj
  rw [eb, etop, hc, hbase, htop] at hdisj
  omega

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {ar : machine.Arch A} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState} {G' : MdbGhostA} {x v frame base fi i : U64}

/-- A word of the pool's new table words lies in the block. -/
theorem poolHeapA_peIn {frame lo : U64} (fit : frame.val + 4096 ≤ 2 ^ 64) (h : lo.val < 512) :
    frame.val ≤ (peAF frame lo).val ∧ (peAF frame lo).val < frame.val + 4096 := by
  rw [peAF_valA fit h]; omega

/-- A word of an `omega` heap object is no TCB's low word. -/
theorem poolHeapA_tlow {H : Heap} (hH : HeapOK H) {b : U64} (h : b ∈ H.omega) {t k : U64} (ht : t ∈ H.tcbs)
    (hk : k.val < 4096) (e : b = wa t k) : False := by
  obtain ⟨-, q, kd, hq, kind, g1, g2⟩ := h
  have f := hH.fits t _ ht
  simp only [HKind.bits] at f
  have ev : b.val = t.val + k.val := by
    rw [e, wa_valP]
    exact Nat.mod_eq_of_lt (by omega)
  have ne : q ≠ t := fun e' => by
    rw [e', show H t = some .tcb from ht] at hq
    have ek := (Option.some.inj hq).symm
    rw [ek] at kind
    rcases kind with g | ⟨_, g⟩ | ⟨_, g⟩ | ⟨g, -⟩ <;> cases g
  have d := hH.disj q kd t .tcb hq ht ne
  rw [show HKind.tcb.bits = 12 from rfl] at d
  omega

/-- The footprint after the step: the old one and the pool's words. -/
theorem poolRt_footSplitA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {G' : MdbGhostA} {s s' : S} {frame w : U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (h : FootA (L := L) { Z with Pp := insert frame Z.Pp, G := G' } s' w) :
    FootA (L := L) Z s w ∨ ∃ lo : U64, lo.val < 512 ∧ w = peAF frame lo := by
  have na : ∀ c o, L.nodeAt s' c o = L.nodeAt s c o := fun c o => nodeAt_ksb hks c o
  cases h with
  | slot y w hy hw => exact Or.inl (.slot y w hy hw)
  | nslot w h =>
    have O : FootNA (L := L) Z s w →
        FootA (L := L) Z s w ∨ ∃ lo : U64, lo.val < 512 ∧ w = peAF frame lo :=
      fun k => Or.inl (.nslot w k)
    cases h with
    | node c w hc hw =>
      simp only [na] at hw
      exact O (.node c w hc hw)
    | cur w hw =>
      simp only [na, hcpu] at hw
      exact O (.cur w hw)
    | tcb t w ht hw => exact O (.tcb t w ht hw)
    | sc c hc => exact O (.sc c hc)
    | vcpu y w hy hw => exact O (.vcpu y w hy hw)
    | irq i hi =>
      rw [hks]
      exact Or.inl (.nslot _ (.irq i hi))
    | cur2 w hw =>
      simp only [na, hcpu] at hw
      exact O (.cur2 w hw)
    | glob w hw =>
      rw [hks] at hw
      exact O (.glob w hw)
    | tcb2 t w ht hw => exact O (.tcb2 t w ht hw)
    | sc2 c hc => exact O (.sc2 c hc)
    | vs w hw =>
      rw [hks] at hw
      cases hw with
      | asid hi h => exact O (.vs _ (.asid hi h))
      | pool p lo hp h =>
        rcases hp with rfl | hp
        · exact Or.inr ⟨lo, h, rfl⟩
        · exact O (.vs _ (.pool p lo hp h))
      | pt p i hp h => exact O (.vs _ (.pt p i hp h))
      | high y i hy h => exact O (.vs _ (.high y i hy h))
    | ext w hw => exact O (.ext w hw)

/-- A related spec object after the step: an old one, or the pool's. -/
theorem poolRt_relSplitA {Z : XSetsA} {G' : MdbGhostA} {m : McState} {frame : U64} {r : ObjRef}
    (h : RelPA { Z with Pp := insert frame Z.Pp, G := G' } m r) :
    RelPA Z m r ∨ r = specPtr frame := by
  unfold RelPA at h ⊢
  rcases h with h | h | h | h | h | h | ⟨q, (rfl | hq), e⟩ | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr e.symm
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, e⟩)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

/-- **What MakePool's perform supplies** to the table and heap fields (one step from the dropped record to the post
state: the footprint is `MakePoolExpoA.w`). -/
structure PoolAsmHeapInA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (H : Heap) (OS OS' : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (s s' : S) (σ σ' : State Unit) (x v frame base fi i : U64) : Prop where
  /-- the dropped record: no heap object meets the pool block. -/
  off : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val
  /-- the footprint: slot words, TCB low words, the cleared block, the caller's state and the table word. -/
  w : WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
    (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = stA (L.curW s) ∨ b = atAF (L.ksb s) i)
  curT : L.curW s ∈ H.tcbs
  hi : i.val < 128
  vIn : v ∈ OS'
  capV : capA st s' v = .AsidPool frame base
  vcpuW : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  vcw : ∀ y ∈ Z.V, L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)
  /- the cap split -/
  src : x ∈ OS
  cap : capA st s x = .Untyped frame 12#u64 fi false
  cap' : capA st s' x = .Untyped frame 12#u64 4096#u64 false
  dst : capA st s v = .Null
  src' : x ∈ OS'
  slots : PoolSlotsA st OS OS' s s' x v frame base
  sub : OS' ⊆ OS
  kept : ∀ u ∈ OS, u ≠ x → capA st s u ≠ .Null → u ∈ OS' ∧ capA st s' u = capA st s u
  /-- (E0.5c) the revocable bits of the non-empty slots other than the destination are kept. -/
  revK : ∀ y ∈ OS, y ≠ v → capA st s y ≠ .Null → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y
  /-- the childless parent: no frame cap meets its block (`poolFrOffA`). -/
  frOff : ∀ y ∈ OS, ∀ q sz r d a1 a2 a3 a4 bits, capA st s y = .Frame q sz r d a1 a2 a3 a4 → sz.bits = ok bits →
    q.val + 2 ^ bits.val ≤ frame.val ∨ frame.val + 4096 ≤ q.val
  /- the spec side: only slot holders and the pool object change -/
  free : σ.kheap (specPtr frame) = none
  kh : ∀ p, p ≠ specPtr frame → σ'.kheap p = σ.kheap p ∨
    (∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∨
    ∃ y y', σ.kheap p = some (.tcb y) ∧ σ'.kheap p = some (.tcb y')
  /-- the only new ASID-table entry names the pool. -/
  asid : ∀ j q, σ'.archState.armAsidTable j = some (specPtr q) →
    q = frame ∨ σ.archState.armAsidTable j = some (specPtr q)

variable (K : PoolAsmHeapInA st Z H OS OS' Bf s s' σ σ' x v frame base fi i)
include K

/-- A word of a heap object is off the pool block. -/
theorem poolHeapA_omega {b : U64} (h : b ∈ H.omega) : ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) := by
  obtain ⟨-, q, k, hq, -, g1, g2⟩ := h
  rcases K.off q k hq with g | g <;> omega

/-- A range inside an `other` object is off the pool block. -/
theorem poolHeapA_page {r : U64} {len : Nat} (h : ∃ q z, H q = some (.other z) ∧ q.val ≤ r.val ∧
    r.val + len ≤ q.val + 2 ^ z) : r.val + len ≤ frame.val ∨ frame.val + 4096 ≤ r.val := by
  obtain ⟨q, z, hq, g1, g2⟩ := h
  rcases K.off q _ hq with g | g
  · simp only [HKind.bits] at g
    left; omega
  · right; omega

/-- A heap object is not at the pool page. -/
theorem poolHeapA_ne {q : U64} {k : HKind} (h : H q = some k) : q ≠ frame := by
  intro e
  have := Nat.two_pow_pos k.bits
  rcases K.off q k h with g | g <;> rw [e] at g <;> omega

theorem poolHeapA_mono : ∀ q k, H q = some k → (PoolH H frame 12) q = some k := fun q _ h =>
  (Heap.add_of_not (N := (· = frame)) (poolHeapA_ne K h)).trans h

theorem poolHeapA_new : (PoolH H frame 12) frame = some (.other 12) := Heap.add_of_mem rfl

/-- A member of a set of heap pages is not the pool page. -/
theorem poolHeapA_ptNe {P : Set U64} (h : PtHA H P) {r : U64} (hr : r ∈ P) : r ≠ frame := by
  intro e
  rcases poolHeapA_page K (len := 4096) (h r hr) with g | g <;> rw [e] at g <;> omega

/-- A spec object that exists, is not a slot holder, and is not at the pool page, is kept. -/
theorem poolHeapA_specKeep {p : ObjRef} {ko : KernelObject} (h : σ.kheap p = some ko)
    (hc : ∀ r cs, ko ≠ .cnode r cs) (ht : ∀ y, ko ≠ .tcb y) : σ'.kheap p = some ko := by
  have ne : p ≠ specPtr frame := fun e => by
    rw [e, K.free] at h
    cases h
  rcases K.kh p ne with g | ⟨r, cs, cs', g, -⟩ | ⟨y, y', g, -⟩
  · exact g.trans h
  · rw [h] at g
    exact absurd (Option.some.inj g) (hc _ _)
  · rw [h] at g
    exact absurd (Option.some.inj g) (ht _)

/-- The words of a tracked page are kept and off the block. -/
theorem poolHeapA_pg
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    {q : U64} (hq : SchedPageA st Z OS s q) (lo : U64) (hl : lo.val < 512) :
    L.mem s' (peAF q lo) = L.mem s (peAF q lo) ∧
      ¬ (frame.val ≤ (peAF q lo).val ∧ (peAF q lo).val < frame.val + 4096) := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -, -, -, hR⟩ := J.j7
  obtain ⟨_, _, _, _, _, _, _, _, R2, -⟩ := hR
  have hw : PtW Pt (peAF q lo) := by
    refine ⟨q, link q hq, core.num.U64.wrapping_mul lo 8#u64, ?_, ?_, rfl⟩
    · rw [wm8_valA hl]; omega
    · rw [wm8_valA hl]; omega
  have hv : VsR (L.ksb s) Pt (peAF q lo) := Or.inl hw
  have off := poolHeapA_omega K (vr.om _ hv)
  refine ⟨K.w.2.2 _ (vr.al _ hv) fun h => ?_, off⟩
  rcases h with (h | h) | h | h | h
  · obtain ⟨t, ht, k, hk, e⟩ := h
    exact poolHeapA_tlow J.sys.ent.heap (vr.om _ hv) ht (by omega) e
  · exact vr.os _ hv h.1
  · exact off h
  · exact poolHeapA_tlow J.sys.ent.heap (vr.om _ hv) K.curT (k := layout.tcb.STATE) (by simp) h
  · refine HeapKsOff.ptAsWG J.ko R2.footprint J.sys.ent.ksw (R2.footprint.fit J.sys.ent.heap) _ hw (h ▸ ?_)
    refine ⟨core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul i 8#u64), ?_, ?_, ?_, rfl⟩ <;>
    · have := K.hi
      have e : (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul i 8#u64)).val = 772352 + 8 * i.val := by
        rw [wa_valP, wm8_valA (by omega)]
        simp
        omega
      omega

/-- The parent's block fits the address space (`UtInvA.reg`). -/
theorem poolHeapA_fit
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m) :
    frame.val + 4096 ≤ 2 ^ 64 := by
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have hr := hT.ut.reg x K.src (by rw [K.cap]; exact physA_ut _ _ _ _)
  rw [K.cap] at hr
  obtain ⟨-, -, h⟩ := ut_rangeA (capA_ut_b K.cap) hr
  exact h

/-- A cap of the new set that is neither the untyped nor the pool cap is an old one. -/
theorem poolHeapA_oldCap {u : U64} (hu : u ∈ OS') (h1 : ∀ q b f d, capA st s' u ≠ .Untyped q b f d)
    (h2 : ∀ q b, capA st s' u ≠ .AsidPool q b) : u ∈ OS ∧ capA st s u = capA st s' u := by
  rcases K.slots u hu with ⟨a, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨a, e.symm⟩
  · exact absurd e (h1 _ _ _ _)
  · exact absurd e (h2 _ _)

/-- The tracked buffer words are off the block (their pinning frame is off it). -/
theorem poolHeapA_bufPg
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    {b : U64} (hb : BufW Bf b) : ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) := by
  obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
  obtain ⟨-, t, -, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := J.bufOff.pin bp hbp
  obtain ⟨-, g1, g2⟩ := hw k hk
  rcases K.frOff _ hO _ _ _ _ _ _ _ _ _ hc hs with g | g <;> omega

/-- A table page off the block stays off the grown footprint. -/
theorem poolHeapA_tabOff
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    {q : U64} (hq : SchedPageA st Z OS s q) (O : TabOffA (L := L) Z m s q) :
    TabOffA (L := L) { Z with Pp := insert frame Z.Pp, G := G' } m s' q := by
  have fit := poolHeapA_fit K J
  refine ⟨fun i hi k => ?_, fun r hr e => ?_⟩
  · rcases poolRt_footSplitA (Z := { Z with S1 := ∅ }) (G' := G') K.w.1 K.w.2.1 k with g | ⟨lo, hlo, g⟩
    · exact O.mem i hi g
    · exact (poolHeapA_pg K J hq i hi).2 (g ▸ poolHeapA_peIn fit hlo)
  · rcases poolRt_relSplitA (Z := { Z with S1 := ∅ }) (G' := G') hr with g | g
    · exact O.obj r g e
    · have eq : q = frame := specPtr_inj (e.symm.trans g)
      have h0 : (0#u64 : U64).val < 512 := by decide
      exact (poolHeapA_pg K J hq 0#u64 h0).2 (by rw [eq]; exact poolHeapA_peIn fit h0)

/-- **The table and heap fields of the record after the pool is made.** -/
theorem poolRt_asmHeapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m) :
    UtAsmHeapOutA st { Z with Pp := insert frame Z.Pp, G := G' } (PoolH H frame 12) OS' N E Rp Bf stack s' σ' m := by
  have fit := poolHeapA_fit K J
  have mono := poolHeapA_mono K
  have hks := K.w.1
  -- the pool word is in the block
  have keepT : ∀ (ty : PtType) (q : U64), SchedPageA st Z OS s q → UnmTabA st Z m s σ ty q →
      UnmTabA st { Z with Pp := insert frame Z.Pp, G := G' } m s' σ' ty q := by
    intro ty q pg O
    obtain ⟨tb, hk, hty, he⟩ := O.spec
    refine ⟨fun i hi => ?_, ⟨tb, poolHeapA_specKeep K hk (fun _ _ e => by cases e) (fun _ e => by cases e), hty, he⟩,
      poolHeapA_tabOff K J pg O.off⟩
    rw [(poolHeapA_pg K J pg i hi).1]
    exact O.inv i hi
  have capPage : ∀ u ∈ OS, ∀ q : U64, ((∃ m a v, capA st s u = .PageTable q m a v) ∨ (∃ m a, capA st s u = .Pml4 q m a) ∨
      (∃ a v, capA st s u = .Ept q 0#u64 false a v) ∨ (∃ p a v, capA st s u = .Ept p 0#u64 false a v ∧ q = wa p 4096#u64) ∨
      ∃ y a, capA st s u = .HighVSpace y false a ∧ q = wa y 4096#u64) → SchedPageA st Z OS s q :=
    fun u hu q h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))))))
  have hdead : ∀ k q, DeadA st OS' k s' q → DeadA st OS k s q := fun _ _ h =>
    utRt_deadMonoA K.cap K.cap' K.src' K.kept h
  have tabPg : ∀ q, (q ∈ S2PgE Z.X Z.T2 ∨ ∃ y ∈ Z.Y, q = wa y 4096#u64) → SchedPageA st Z OS s q := by
    rintro q ((h | ⟨r, hr, rfl | rfl⟩) | ⟨y, hy, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))))))
  have vNe : ∀ y ∈ Z.V, specPtr y ≠ specPtr frame := fun y hy e =>
    poolHeapA_ptNe K J.setsInH.pages (Or.inr hy) (specPtr_inj e)
  refine
    { unmPt := ?_
      tabS1 := fun q hq => poolHeapA_tabOff K J (Or.inr (Or.inl hq)) (J.tabS1 q hq)
      tabExt := ?_
      vsVc := utRt_vsVcA J.vsVc hks fun b hb hv => ?_
      ptH := utRt_ptHA J.ptH mono fun r hr => ?_
      setsInH := utRt_setsInHA J.setsInH mono (fun r hr => ?_) (fun r hr => Or.inl hr)
      bufOff := utRt_bufOffA J.bufOff (fun _ _ ⟨y, hy, h⟩ => ⟨y, K.sub hy, h⟩) (fun b hb h => ?_)
        (fun b hb p hp o ho _ e => ?_) (fun _ _ y hy _ _ _ _ => hy) fun bp hbp =>
        (J.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => by
          obtain ⟨h1, h2⟩ := K.kept _ hO (fun e' => by
            rw [e', K.cap] at e
            cases e) (by rw [e]; exact fun h => by cases h)
          exact ⟨ht, h1, r, x1, x2, x3, x4, h2.trans e⟩
      deadExt := ?_
      utIpc := utRt_ipcHeapA J.utIpc mono (fun _ h => Or.inl h) (fun _ h => Or.inl h) (fun _ h => Or.inl h)
      scSize := utRt_scSizeA (C := Z.C) (m := m) (σ := σ) (H := H) J.scSize (fun c hc => J.toJEntA.scs.symm ▸ hc) mono
        (fun c hc => Or.inl ⟨hc, by
          obtain ⟨y, k, hk, -⟩ := J.j.1.sch.sc c hc
          exact (poolHeapA_specKeep K hk (fun _ _ e => by cases e) (fun _ e => by cases e)).trans hk.symm⟩)
      frBase := ?_
      devFr := ?_
      thPos := J.thPos }
  · -- unmPt
    have old : ∀ u ∈ OS', ∀ c, capA st s' u = c → (∀ q b f d, c ≠ .Untyped q b f d) → (∀ q b, c ≠ .AsidPool q b) →
        u ∈ OS ∧ capA st s u = c := fun u hu c e h1 h2 => by
      obtain ⟨a, b⟩ := poolHeapA_oldCap K hu (fun q b f d => e ▸ h1 q b f d) (fun q b => e ▸ h2 q b)
      exact ⟨a, b.trans e⟩
    refine { pt := fun u hu p asid va e => ?_, vs := fun u hu p asid e => ?_,
             s2 := fun u hu p asid va e => ?_, hv := fun u hu p asid e => ?_ }
    · obtain ⟨a, c⟩ := old u hu _ e (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      exact keepT _ p (capPage u a p (Or.inl ⟨_, _, _, c⟩)) (J.unmPt.pt u a p asid va c)
    · obtain ⟨a, c⟩ := old u hu _ e (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      exact keepT _ p (capPage u a p (Or.inr (Or.inl ⟨_, _, c⟩))) (J.unmPt.vs u a p asid c)
    · obtain ⟨a, c⟩ := old u hu _ e (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      have O := J.unmPt.s2 u a p asid va c
      obtain ⟨es, hk, he⟩ := O.spec
      refine ⟨fun i hi => ?_, es, poolHeapA_specKeep K hk (fun _ _ e => by cases e) (fun _ e => by cases e), he⟩
      by_cases lo : i.val < 512
      · rw [(poolHeapA_pg K J (capPage u a p (Or.inr (Or.inr (Or.inl ⟨_, _, c⟩)))) i lo).1]
        exact O.inv i hi
      · obtain ⟨j, hj, ej⟩ := peAF_hiA p i (by omega) hi
        rw [ej, (poolHeapA_pg K J (capPage u a _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, _, _, c, rfl⟩))))) j hj).1, ← ej]
        exact O.inv i hi
    · obtain ⟨a, c⟩ := old u hu _ e (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      have O := J.unmPt.hv u a p asid c
      obtain ⟨l1, hk, he⟩ := O.spec
      refine ⟨fun i hi => ?_, l1, poolHeapA_specKeep K hk (fun _ _ e => by cases e) (fun _ e => by cases e), he⟩
      rw [(poolHeapA_pg K J (capPage u a _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, _, c, rfl⟩))))) i hi).1]
      exact O.inv i hi
  · -- tabExt
    refine ⟨fun q hq i hi k => ?_, fun p hp r => ?_⟩
    · rcases poolRt_footSplitA (Z := extZA Z) (G' := G') hks K.w.2.1 k with g | ⟨lo, hlo, g⟩
      · exact J.tabExt.mem q hq i hi g
      · exact (poolHeapA_pg K J (tabPg q hq) i hi).2 (g ▸ poolHeapA_peIn fit hlo)
    · rcases poolRt_relSplitA (Z := extZA Z) (G' := G') r with g | g
      · exact J.tabExt.obj p hp g
      · have eq : p = frame := specPtr_inj g
        have pg : SchedPageA st Z OS s p := by
          rcases hp with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inl h))
        have h0 : (0#u64 : U64).val < 512 := by decide
        exact (poolHeapA_pg K J pg 0#u64 h0).2 (by rw [eq]; exact poolHeapA_peIn fit h0)
  · -- vsVc
    cases hb with
    | asid hi h => exact ⟨.asid hi h, hv⟩
    | pool p lo hp h =>
      rcases hp with rfl | hp
      · obtain ⟨y, hy, o, ho, -, e⟩ := hv
        have g := poolHeapA_page K (len := 4096) (J.setsInH.pages y (Or.inr hy))
        have b0 := poolHeapA_peIn fit h
        obtain ⟨q, z, hq, g1, g2⟩ := J.setsInH.pages y (Or.inr hy)
        have fq := J.sys.ent.heap.fits q _ hq
        simp only [HKind.bits] at fq
        have ev : (wa y o).val = y.val + o.val := by
          rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        rw [e, ev] at b0
        omega
      · exact ⟨.pool p lo hp h, hv⟩
    | pt p i hp h => exact ⟨.pt p i hp h, hv⟩
    | high y i hy h => exact ⟨.high y i hy h, hv⟩
  · -- ptH
    have new : ∃ q z, (PoolH H frame 12) q = some (.other z) ∧ q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + 2 ^ z :=
      ⟨frame, 12, poolHeapA_new K, le_refl _, le_refl _⟩
    rcases hr with (rfl | hr) | hr
    · exact Or.inr new
    · exact Or.inl (Or.inl hr)
    · exact Or.inl (Or.inr hr)
  · -- setsInH
    have new : ∃ q z, (PoolH H frame 12) q = some (.other z) ∧ q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + 2 ^ z :=
      ⟨frame, 12, poolHeapA_new K, le_refl _, le_refl _⟩
    rcases hr with (((rfl | hr) | hr) | hr) | hr
    · exact Or.inr new
    · exact Or.inl (Or.inl (Or.inl (Or.inl hr)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hr)))
    · exact Or.inl (Or.inl (Or.inr hr))
    · exact Or.inl (Or.inr hr)
  · -- bufOff: VSpace words
    rw [hks] at h
    cases h with
    | asid hi h => exact .asid hi h
    | pool p lo hp h =>
      rcases hp with rfl | hp
      · exact absurd (poolHeapA_peIn fit h) (poolHeapA_bufPg K J hb)
      · exact .pool p lo hp h
    | pt p i hp h => exact .pt p i hp h
    | high y i hy h => exact .high y i hy h
  · -- bufOff: pages
    rcases hp with (rfl | h) | h | h | h | h | h | h | ⟨u, hu, h⟩
    · have ev : (wa p o).val = p.val + o.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      exact absurd (poolHeapA_bufPg K J hb) (not_not.2 (by rw [e, ev]; omega))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · have o : u ∈ OS ∧ capA st s u = capA st s' u := by
        refine poolHeapA_oldCap K hu (fun q b f d e' => ?_) (fun q b e' => ?_) <;>
          rcases h with ⟨_, _, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩ | ⟨_, _, _, k, -⟩ | ⟨_, _, k, -⟩ <;>
            rw [k] at e' <;> cases e'
      exact capPage u o.1 p (by rw [o.2]; exact h)
  · -- deadExt
    have hV : ∀ y ∈ Z.V, (y ∈ Z.V ∧ σ'.kheap (specPtr y) = σ.kheap (specPtr y)) ∨
        ∀ w, σ'.kheap (specPtr y) = some (.archObj (.vcpu w)) → w.vcpuTcb = none := fun y hy => by
      rcases K.kh _ (vNe y hy) with g | ⟨_, _, _, -, g⟩ | ⟨_, _, -, g⟩
      · exact Or.inl ⟨hy, g⟩
      · exact Or.inr fun _ e => by rw [g] at e; cases e
      · exact Or.inr fun _ e => by rw [g] at e; cases e
    have hY : ∀ r ∈ Rp, ∀ y, σ'.kheap (specPtr r) = some (.reply y) →
        (r ∈ Rp ∧ σ.kheap (specPtr r) = some (.reply y)) ∨ y.replyTcb = none := fun r hr y e => by
      have ne : specPtr r ≠ specPtr frame := fun h => poolHeapA_ne K (J.utIpc.reply r hr) (specPtr_inj h)
      rcases K.kh _ ne with g | ⟨_, _, _, -, g⟩ | ⟨_, _, -, g⟩
      · exact Or.inl ⟨hr, g.symm.trans e⟩
      · rw [g] at e; cases e
      · rw [g] at e; cases e
    have D := utRt_deadExtA (Z' := { Z with Pp := insert frame Z.Pp, G := G' }) (σ' := { σ' with archState := σ.archState })
      (Rp' := Rp) (stack' := stack) (OS' := OS') (s' := s') J.deadExt hdead hV (fun r hr c hc h => ⟨hr, hc, h⟩) rfl
      (fun t ht => Or.inl ⟨ht, K.vcpuW t ht⟩) (fun y hy => Or.inl ⟨hy, K.vcw y hy⟩) hY
    refine { vcpu := D.vcpu, reply := D.reply, asid := fun j p h => ?_, tvcpu := D.tvcpu, vcDeadRun := D.vcDeadRun,
             replyTcb := D.replyTcb }
    rcases K.asid j p h with rfl | old
    · exact fun dead => dead v K.vIn ⟨base, K.capV⟩
    · exact fun dead => J.deadExt.asid j p old (hdead _ _ dead)
  · -- frBase
    have lam : FrLamA st OS' s' := by
      intro y hy p rt mp e asid va hc z hz pz
      have oy : y ∈ OS ∧ capA st s y = capA st s' y :=
        poolHeapA_oldCap K hy (fun q b f d h => by rw [hc] at h; cases h) (fun q b h => by rw [hc] at h; cases h)
      have e12 : (12#u64 : U64).val = 12 := rfl
      have blk : ∀ c : capability.Cap, baseA c = frame.val → topA c = frame.val + 4095 →
          DisjA c (capA st s' y) := by
        intro c bc tc
        obtain ⟨bits, hb⟩ : ∃ bits, capability.FrameSize.bits .Large = ok bits := ⟨_, rfl⟩
        unfold DisjA
        rcases K.frOff y oy.1 _ _ _ _ _ _ _ _ _ (oy.2.trans hc) hb with g | g
        · have hq : p.val + 2 ^ bits.val ≤ 2 ^ 64 := by have := frame.hBounds; simp [U64.size] at this; omega
          obtain ⟨b1, t1⟩ := frame_rangeA (r := rt) (a := asid) (v := va) (d := false) (m := mp) (e := e) hb hq
          right
          rw [hc, t1, bc]
          have := Nat.two_pow_pos bits.val
          omega
        · have f := frA_size (ptr := p) (rights := rt) (x3 := asid) (x4 := va) (dv := false) (x1 := mp) (x2 := e)
            (size := .Large) hb
          left
          rw [hc, tc]
          unfold baseA
          rw [f.1]
          omega
      have U1b : baseA (.Untyped frame 12#u64 4096#u64 false) = frame.val := by unfold baseA; rw [ptrA_ut]
      have U1t : topA (.Untyped frame 12#u64 4096#u64 false) = frame.val + 4095 := by
        obtain ⟨G0, par0, hT0⟩ := J.sys.sysl.sys.stz.1.1.tu
        have hr := hT0.ut.reg _ K.src (by rw [K.cap]; exact physA_ut _ _ _ _)
        rw [K.cap] at hr
        obtain ⟨-, r2, -⟩ := ut_rangeA (capA_ut_b K.cap) hr
        have eq : topA (.Untyped frame 12#u64 4096#u64 false) = topA (.Untyped frame 12#u64 fi false) := by
          unfold topA; rw [ptrA_ut, sizeA_ut, ptrA_ut, sizeA_ut]
        rw [eq, r2, e12]
        norm_num
      rcases K.slots z hz with ⟨zo, -, hzv, kz'⟩ | ⟨-, kz'⟩ | ⟨-, kz'⟩
      · have pz0 : physA (capA st s z) = true := by rw [← kz']; exact pz
        have hnn : capA st s z ≠ .Null := fun h => by rw [h, physA_null] at pz0; cases pz0
        rcases J.frBase.2.2 y oy.1 p rt mp e asid va (by rw [oy.2]; exact hc) z zo pz0 with d | ⟨f, r⟩ | w
        · left; rwa [oy.2, ← kz'] at d
        · right; left
          exact ⟨by rw [kz']; exact f, by rw [K.revK z zo hzv hnn]; exact r⟩
        · right; right; rwa [oy.2, ← kz'] at w
      · left; exact blk _ (by rw [kz']; exact U1b) (by rw [kz']; exact U1t)
      · left
        obtain ⟨rb, rt'⟩ := poolRegA frame base
        exact blk _ (by rw [kz', rb]; exact U1b) (by rw [kz', rt']; exact U1t)
    refine ⟨fun y hy z hz fy kz => ?_, fun y hy z hz fy kz => ?_, lam⟩
    swap
    · have oy : y ∈ OS ∧ capA st s y = capA st s' y := by
        refine poolHeapA_oldCap K hy (fun q b f d e => ?_) (fun q b e => ?_) <;> rw [e] at fy <;> cases fy
      rcases K.slots z hz with ⟨zo, -, -, kz'⟩ | ⟨-, kz'⟩ | ⟨-, kz'⟩
      · rw [← oy.2, kz']
        exact J.frBase.2.1 y oy.1 z zo (by rw [oy.2]; exact fy) (by rw [← kz']; exact kz)
      · rw [kz'] at kz
        have := kz.2.1
        cases this
      · rw [kz']
        rintro ⟨c1, c2⟩
        have hbz : baseA (.AsidPool frame base) = frame.val := by unfold baseA; rw [ptrA_of (c := .AsidPool frame base) (v := frame) rfl]
        rw [hbz] at c1 c2
        cases hc : capA st s' y <;> rw [hc] at fy <;> try (cases fy; done)
        rename_i q sz r d a1 a2 a3 a4
        obtain ⟨bits, hb⟩ : ∃ bits, capability.FrameSize.bits sz = ok bits := by cases sz <;> exact ⟨_, rfl⟩
        rcases K.frOff y oy.1 _ _ _ _ _ _ _ _ _ (oy.2.trans hc) hb with g | g
        · have hq : q.val + 2 ^ bits.val ≤ 2 ^ 64 := by have := frame.hBounds; simp [U64.size] at this; omega
          obtain ⟨b1, t1⟩ := frame_rangeA (r := r) (a := a3) (v := a4) (d := d) (m := a1) (e := a2) hb hq
          rw [hc, t1] at c2
          have := Nat.two_pow_pos bits.val
          omega
        · have f := frA_size (ptr := q) (rights := r) (x3 := a3) (x4 := a4) (dv := d) (x1 := a1) (x2 := a2)
            (size := sz) hb
          rw [hc] at c1
          unfold baseA at c1
          rw [f.1] at c1
          omega
    have oy : y ∈ OS ∧ capA st s y = capA st s' y := by
      refine poolHeapA_oldCap K hy (fun q b f d e => ?_) (fun q b e => ?_) <;> rw [e] at fy <;> cases fy
    rcases K.slots z hz with ⟨zo, -, -, kz'⟩ | ⟨-, kz'⟩ | ⟨-, kz'⟩
    · rw [← oy.2, kz']
      exact J.frBase.1 y oy.1 z zo (by rw [oy.2]; exact fy) (by rw [← kz']; exact kz)
    · rw [kz'] at kz
      have := kz.2.1
      cases this
    · rw [kz', ptrA_of (c := .AsidPool frame base) (v := frame) rfl]
      intro e
      cases hc : capA st s' y <;> rw [hc] at fy <;> try (cases fy; done)
      rename_i q sz r d a1 a2 a3 a4
      rw [hc, ptrA_of (c := .Frame q sz r d a1 a2 a3 a4) (v := q) rfl] at e
      rcases K.frOff y oy.1 _ _ _ _ _ _ _ _ _ (oy.2.trans hc) (frameBitsE sz) with g | g
      all_goals
        have := Nat.two_pow_pos (psA sz).val
        rw [← e] at g
        omega
  · -- devFr
    intro y hy p size rights mapped ept asid va hc k hk
    have oy : y ∈ OS ∧ capA st s y = capA st s' y := by
      refine poolHeapA_oldCap K hy (fun q b f d e => ?_) (fun q b e => ?_) <;> rw [e] at hc <;> cases hc
    have c0 := oy.2.trans hc
    have ne : p ≠ frame := fun e => by
      rcases K.frOff y oy.1 _ _ _ _ _ _ _ _ _ c0 (frameBitsE size) with g | g
      all_goals
        have := Nat.two_pow_pos (psA size).val
        rw [e] at g
        omega
    replace hk : H p = some k := by
      rcases Heap.add_eq_some.1 hk with ⟨g, -⟩ | ⟨-, g⟩
      · exact absurd g ne
      · exact g
    obtain ⟨hb, dev, pg, h⟩ := J.devFr y oy.1 p size rights mapped ept asid va c0 k hk
    exact ⟨hb, dev, pg, poolHeapA_specKeep K h (fun _ _ e => by cases e) (fun _ e => by cases e)⟩

end

end Fl4ProofsA64.P3
