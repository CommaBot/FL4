/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the table and heap fields**: `unmPt`, `tabS1`, `tabExt`,
`vsVc`, `ptH`, `setsInH`, `bufOff`, `deadExt`, `utIpc`, `scSize`, `frBase`, `devFr`, `thPos`, from the record before
the creation. What is left in `UtAsmHeapInA` is about the creation itself; the assembly supplies it. `vsOk` is not
here: it needs `J7A` and the VSpace typing after the creation (`utVsOk_of_J7A`).

`frBase` and `devFr` use the record's `UtInvA` (`sys.sysl`), so nothing about it is left in the bundle.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmCapsA
import Fl4ProofsA64.P3.UtFullAllocA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp Nn En Rn : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack stack' : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m m' : McState}
  {x p sb fi nfi nt us aligned : U64} {win : Nat}

/-- The creation's side of these fields, beyond the cap split (`UtAsmCapsInA`). -/
structure UtAsmHeapInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (H H' : Heap) (OS OS' : Set U64)
    (Rp Nn En Rn : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack stack' : U64 → List U64) (s s' : S)
    (σ σ' : State Unit) (m m' : McState) (x p sb fi nt us aligned : U64) (win : Nat) : Prop where
  nt15 : nt.val < 15
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  /-- the source stays, and every other non-null slot keeps its cap. -/
  src' : x ∈ OS'
  kept : ∀ u ∈ OS, u ≠ x → capA st s u ≠ .Null → u ∈ OS' ∧ capA st s' u = capA st s u
  /-- (E0.5c) an old slot whose cap is unchanged keeps its revocable bit (J5 context's `hrev`). -/
  revK : ∀ y ∈ OS, capA st s y = capA st s' y → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y
  /-- (12′) the old TCBs stay. -/
  tcbSub : ∀ t ∈ Z.T, t ∈ Z'.T
  /- new IPC objects and SCs in the grown heap -/
  heapN : ∀ q ∈ Nn, H' q = some .ntfn
  heapE : ∀ q ∈ En, H' q = some .ep
  heapR : ∀ q ∈ Rn, H' q = some .reply
  scName : ∀ c, scNameA m' c = scNameA m c
  /-- (record edit #8b-D) the idle SCs are kept (for `scSize`'s non-idle equality). -/
  idleSc : ∀ c, m'.idleScOf c = m.idleScOf c
  scSplit : ∀ c ∈ Z'.C, (c ∈ Z.C ∧ σ'.kheap (scNameA m' c) = σ.kheap (scNameA m c)) ∨
    ∃ u, H' c = some (.sc u) ∧ Fl4SpecA64.minSchedContextBits ≤ u ∧
      σ'.kheap (scNameA m' c) =
        some (.schedContext Fl4SpecA64.defaultSchedContext (u - Fl4SpecA64.minSchedContextBits))
  thSplit : ∀ q z, Z'.th q = some (.other z) → Z.th q = some (.other z) ∨ 0 < z
  /- the VSpace sets: new pages lie in new `other` objects -/
  ptNew : ∀ r ∈ Z'.Pp ∪ Z'.S1, r ∈ Z.Pp ∪ Z.S1 ∨
    ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z
  pagesNew : ∀ r ∈ Z'.Pp ∪ Z'.S1 ∪ Z'.T2 ∪ Z'.V, r ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V ∨
    ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z
  rootsNew : ∀ r ∈ Z'.X ∪ Z'.Y, r ∈ Z.X ∪ Z.Y ∨
    ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 8192 ≤ q.val + 2 ^ z
  vsVcSplit : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s) b → VcW Z'.V b →
    VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b ∧ VcW Z.V b
  /- unmapped tables: old ones stay, new ones are unmapped -/
  unmT : ∀ u ∈ OS, ∀ q asid va, capA st s u = .PageTable q false asid va → capA st s' u = capA st s u →
    UnmTabA st Z m s σ .normalPtT q → UnmTabA st Z' m' s' σ' .normalPtT q
  unmP : ∀ u ∈ OS, ∀ q asid, capA st s u = .Pml4 q false asid → capA st s' u = capA st s u →
    UnmTabA st Z m s σ .vsRootPtT q → UnmTabA st Z' m' s' σ' .vsRootPtT q
  unmS : ∀ u ∈ OS, ∀ q asid va, capA st s u = .Ept q 0#u64 false asid va → capA st s' u = capA st s u →
    UnmS2RootA st s σ q → UnmS2RootA st s' σ' q
  unmH : ∀ u ∈ OS, ∀ q asid, capA st s u = .HighVSpace q false asid → capA st s' u = capA st s u →
    UnmHiRootA st s σ q → UnmHiRootA st s' σ' q
  newT : nt.val = 11 → ∀ j < win, UnmTabA st Z' m' s' σ' .normalPtT (bjA aligned (zA nt.val us) j)
  newP : nt.val = 8 → ∀ j < win, UnmTabA st Z' m' s' σ' .vsRootPtT (bjA aligned (zA nt.val us) j)
  newS : nt.val = 13 → ∀ j < win, UnmS2RootA st s' σ' (bjA aligned (zA nt.val us) j)
  newH : nt.val = 14 → ∀ j < win, UnmHiRootA st s' σ' (bjA aligned (zA nt.val us) j)
  /- the footprint split, for the Stage-1 tables and for the Stage-2 / window tables -/
  tabFoot : ∃ Nw, UtFootNewA { Z with S1 := ∅ } { Z' with S1 := ∅ } Nw ∧
    (∀ q ∈ Z'.S1, ∀ i : U64, i.val < 512 → ¬ Nw (peAF q i)) ∧
    ∀ q ∈ Z'.S1, q ∈ Z.S1 ∨ ∀ i : U64, i.val < 512 → ¬ FootA (L := L) { Z with S1 := ∅ } s (peAF q i)
  tabObj : ∀ q ∈ Z'.S1, ∀ r, RelPA { Z' with S1 := ∅ } m' r → r ≠ specPtr q
  extFoot : ∃ Nw, UtFootNewA (extZA Z) (extZA Z') Nw ∧
    (∀ q, (q ∈ S2PgE Z'.X Z'.T2 ∨ ∃ y ∈ Z'.Y, q = wa y 4096#u64) → ∀ i : U64, i.val < 512 → ¬ Nw (peAF q i)) ∧
    ∀ q, (q ∈ S2PgE Z'.X Z'.T2 ∨ ∃ y ∈ Z'.Y, q = wa y 4096#u64) →
      (q ∈ S2PgE Z.X Z.T2 ∨ ∃ y ∈ Z.Y, q = wa y 4096#u64) ∨
        ∀ i : U64, i.val < 512 → ¬ FootA (L := L) (extZA Z) s (peAF q i)
  extObj : ∀ q, (q ∈ Z'.X ∨ q ∈ Z'.Y ∨ q ∈ Z'.T2) → ¬ RelPA (extZA Z') m' (specPtr q)
  /- IPC buffers lie off the creation -/
  bufOs : ∀ b, BufW Bf b → InOS OS' b → InOS OS b
  bufVs : ∀ b, BufW Bf b → VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b
  bufPg : ∀ b, BufW Bf b → ∀ q, SchedPageA st Z' OS' s' q → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b = wa q o →
    SchedPageA st Z OS s q
  bufVc : ∀ b, BufW Bf b → ∀ v ∈ Z'.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b = wa v o → v ∈ Z.V
  /- dead objects -/
  deadV : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ σ'.kheap (specPtr v) = σ.kheap (specPtr v)) ∨
    ∀ y, σ'.kheap (specPtr v) = some (.archObj (.vcpu y)) → y.vcpuTcb = none
  deadR : ∀ r ∈ Rp ∪ Rn, ∀ c ∈ Z'.C, r ∈ stack' c → r ∈ Rp ∧ c ∈ Z.C ∧ r ∈ stack c
  asid : σ'.archState.armAsidTable = σ.archState.armAsidTable
  deadY : ∀ r ∈ Rp ∪ Rn, ∀ y, σ'.kheap (specPtr r) = some (.reply y) →
    (r ∈ Rp ∧ σ.kheap (specPtr r) = some (.reply y)) ∨ y.replyTcb = none
  deadT : ∀ t ∈ Z'.T, (t ∈ Z.T ∧ L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∨
    L.mem s' (wa t 3664#u64) = 0#u64
  deadW : ∀ v ∈ Z'.V, (v ∈ Z.V ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64)) ∨ L.mem s' (wa v 24#u64) = 0#u64
  /- frame caps: the new ones lie in the source's free part -/
  frSplit : ∃ New : U64 → Prop,
    (∀ y ∈ OS', isFrA (capA st s' y) = true ∨ RngKeyA (capA st s' y) →
      (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
        (New y ∧ p.val + fi.val ≤ (ptrA (capA st s' y)).val ∧ (ptrA (capA st s' y)).val < p.val + 2 ^ sb.val ∧
          (isFrA (capA st s' y) = true → topA (capA st s' y) < p.val + 2 ^ sb.val))) ∧
    ∀ y z, New y → New z → isFrA (capA st s' y) = true → ¬ RngKeyA (capA st s' z)
  devSplit : ∀ y ∈ OS', ∀ q size rights mapped ept asid va,
    capA st s' y = .Frame q size rights true mapped ept asid va →
    (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
      ∀ k, H' q = some k → (∃ bits, k = .other bits) ∧ ∃ dev pg, σ'.kheap (specPtr q) = some (.archObj (.dataPage dev pg))
  devKeep : ∀ q : U64, ¬ (p.val + fi.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) →
    H' q = H q ∧ ∀ dev pg, σ.kheap (specPtr q) = some (.archObj (.dataPage dev pg)) →
      σ'.kheap (specPtr q) = some (.archObj (.dataPage dev pg))

/-- The table and heap fields of the grown record. -/
structure UtAsmHeapOutA (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (H' : Heap) (OS' : Set U64)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64) (s' : S) (σ' : State Unit)
    (m' : McState) : Prop where
  unmPt : UnmPtSpecA st Z' m' OS' s' σ'
  tabS1 : ∀ q ∈ Z'.S1, TabOffA (L := L) Z' m' s' q
  tabExt : ExtTabOffA (L := L) Z' m' s'
  vsVc : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → ¬ VcW Z'.V b
  ptH : PtHA H' (Z'.Pp ∪ Z'.S1)
  setsInH : SetsInHA Z' H'
  bufOff : BufOffA st Z' OS' s' Bf
  deadExt : DeadExtA st Z' OS' Rp stack' s' σ'
  utIpc : UtIpcHeapA H' N E Rp
  scSize : ∀ c ∈ Z'.C, ∀ y k, σ'.kheap (scNameA m' c) = some (.schedContext y k) →
    k + Fl4SpecA64.minSchedContextBits ≤ H'.scBits c ∧
      (NotIdleScA m' (scNameA m' c) → k + Fl4SpecA64.minSchedContextBits = H'.scBits c)
  frBase : FrBaseApartA st OS' s'
  devFr : DevFrDisjA st H' OS' s' σ'
  thPos : ∀ q z, Z'.th q = some (.other z) → 0 < z

/-- **A new cap's range** (E0.5c): `[bj, bj + 2^z)`, inside the untyped's free part (from the cap bundle). -/
theorem utRt_newRngCapA (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (hn : nt.val < 15) {j : Nat} (hj : j < win) :
    baseA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      topA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) =
        aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val - 1 ∧
      p.val + fi.val ≤ baseA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ∧
      topA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) < p.val + 2 ^ sb.val := by
  have hpos := Nat.two_pow_pos (zA nt.val us).val
  have hs1 : j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := by
    have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hfit := I.W.fit
  have hbv : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
  obtain ⟨b1, t1⟩ := newCapA_range hn (bjA aligned (zA nt.val us) j) us false I.W.z64 (by omega)
  have lo := I.lo
  have top := I.top
  exact ⟨by rw [b1, hbv], by rw [t1, hbv], by rw [b1, hbv]; omega, by rw [t1, hbv]; omega⟩

/-- **`FrLamA` after Retype**, from the cap split (E0.5c). `New` = a fresh slot (not the source, not kept) holding a new
object's cap; two of those either are disjoint or hold the same range. -/
theorem utRt_lamHeapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (hn : nt.val < 15)
    (revK : ∀ y ∈ OS, capA st s y = capA st s' y → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y) :
    FrLamA st OS' s' := by
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have hU := hT.ut
  refine utRt_lamA J.frBase.2.2 hU I.src I.cap
    (fun y => y ∈ OS' ∧ y ≠ x ∧ ¬ (y ∈ OS ∧ capA st s' y = capA st s y) ∧
      ∃ j < win, capA st s' y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ?_ ?_ ?_ ?_
  · intro y hy ny p0 rt mp e asid va hc
    have old : y ∈ OS ∧ capA st s' y = capA st s y → ∃ y0 ∈ OS, ∃ (q0 rt0 : U64) (mp0 e0 : Bool) (a0 v0 : U64),
        capA st s y0 = .Frame q0 .Large rt0 false mp0 e0 a0 v0 ∧
        baseA (capA st s' y) = baseA (capA st s y0) ∧ topA (capA st s' y) = topA (capA st s y0) :=
      fun ⟨hyo, k⟩ => ⟨y, hyo, p0, rt, mp, e, asid, va, by rw [← k]; exact hc, by rw [k], by rw [k]⟩
    rcases I.slots y hy with o | ⟨-, fi', k⟩ | ⟨j, hj, k⟩ | k
    · exact old o
    · rw [k] at hc; cases hc
    · by_cases ko : y ∈ OS ∧ capA st s' y = capA st s y
      · exact old ko
      · exact (ny ⟨hy, (fun hyx => by rw [hyx, I.cap'] at hc; cases hc), ko, j, hj, k⟩).elim
    · rw [k] at hc; cases hc
  · intro z hz nz pz
    have old : z ∈ OS ∧ capA st s' z = capA st s z → ∃ z0 ∈ OS, physA (capA st s z0) = true ∧
        baseA (capA st s' z) = baseA (capA st s z0) ∧ topA (capA st s' z) = topA (capA st s z0) ∧
        (isFrA (capA st s z0) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s z0 = false → isFrA (capA st s' z) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s' z = false) :=
      fun ⟨hzo, k⟩ => ⟨z, hzo, by rw [← k]; exact pz, by rw [k], by rw [k],
        fun f r => ⟨by rw [k]; exact f, by rw [revK z hzo k.symm]; exact r⟩⟩
    have src : ∀ fi', capA st s' z = .Untyped p sb fi' false → ∃ z0 ∈ OS, physA (capA st s z0) = true ∧
        baseA (capA st s' z) = baseA (capA st s z0) ∧ topA (capA st s' z) = topA (capA st s z0) ∧
        (isFrA (capA st s z0) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s z0 = false → isFrA (capA st s' z) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s' z = false) :=
      fun fi' k => ⟨x, I.src, by rw [I.cap]; exact physA_ut _ _ _ _,
        by rw [k, I.cap]; unfold baseA; rw [ptrA_ut, ptrA_ut],
        by rw [k, I.cap]; unfold topA; rw [ptrA_ut, sizeA_ut, ptrA_ut, sizeA_ut],
        fun f _ => by rw [I.cap] at f; simp [isFrA] at f⟩
    rcases I.slots z hz with o | ⟨-, fi', k⟩ | ⟨j, hj, k⟩ | k
    · exact old o
    · exact src fi' k
    · by_cases hzx : z = x
      · exact src nfi (by rw [hzx]; exact I.cap')
      · by_cases ko : z ∈ OS ∧ capA st s' z = capA st s z
        · exact old ko
        · exact (nz ⟨hz, hzx, ko, j, hj, k⟩).elim
    · rw [k, physA_null] at pz; cases pz
  · rintro y hy ⟨-, -, -, j, hj, k⟩ _
    obtain ⟨-, -, b, t⟩ := utRt_newRngCapA I hn hj
    rw [k]
    exact ⟨b, t⟩
  · rintro y hy z hz ⟨-, -, -, j, hj, ky⟩ ⟨-, -, -, l, hl, kz⟩ _ _ _
    by_cases hjl : j = l
    · subst hjl
      rw [ky, kz]
      exact Or.inr ⟨le_refl _, le_refl _⟩
    · obtain ⟨b1, t1, -, -⟩ := utRt_newRngCapA I hn hj
      obtain ⟨b2, t2, -, -⟩ := utRt_newRngCapA I hn hl
      rw [ky, kz]
      refine Or.inl ?_
      have hpos := Nat.two_pow_pos (zA nt.val us).val
      unfold DisjA
      rw [b1, t1, b2, t2]
      rcases Nat.lt_or_gt_of_ne hjl with hlt | hgt
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        left; omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        right; omega

/-- **The kept slots' revocable bits** (E0.5c): from the loop's `hrevL` (every slot off the destination slots), the
destination slots being empty before and holding a physical new cap after. -/
theorem utRt_revKA {OS : Set U64} {s s' : S} {dest off win : U64} {nt us aligned : U64}
    (hrevL : ∀ y ∈ OS, (∀ j, j < win.val → y ≠ djA dest off j) → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    (dstNull : ∀ j < win.val, capA st s (djA dest off j) = .Null)
    (hnew : ∀ j < win.val, capA st s' (djA dest off j) = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) :
    ∀ y ∈ OS, capA st s y = capA st s' y → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := by
  intro y hy e
  refine hrevL y hy fun j hj ey => ?_
  have h1 := dstNull j hj
  have h2 := hnew j hj
  rw [← ey] at h1 h2
  rw [h1, h2] at e
  have := newCapA_phys nt.val (bjA aligned (zA nt.val us) j) us false
  rw [← e, physA_null] at this
  cases this

theorem utRt_asmHeapA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (K : UtAsmHeapInA st Z Z' H H' OS OS' Rp Nn En Rn Bf stack stack' s s' σ σ' m m' x p sb fi nt us aligned win) :
    UtAsmHeapOutA st Z' H' OS' (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) Bf stack' s' σ' m' := by
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have hU := hT.ut
  have mono : ∀ k q, DeadA st OS' k s' q → DeadA st OS k s q := fun _ _ h =>
    utRt_deadMonoA I.cap I.cap' K.src' K.kept h
  obtain ⟨Nw, F, hN, hold⟩ := K.tabFoot
  obtain ⟨Ne, Fe, hNe, holde⟩ := K.extFoot
  obtain ⟨New, hsplit, huni⟩ := K.frSplit
  exact
    { unmPt := utRt_unmPtA J.unmPt I.slots K.nt15 K.unmT K.unmP K.unmS K.unmH K.newT K.newP K.newS K.newH
      tabS1 := fun q hq => utRt_tabOffA F K.ksb K.cpu
        (fun i hi => (hold q hq).elim (fun o => (J.tabS1 q o).mem i hi) fun g => g i hi) (hN q hq) (K.tabObj q hq)
      tabExt := utRt_extTabOffA Fe K.ksb K.cpu
        (fun q hq i hi => (holde q hq).elim (fun o => J.tabExt.mem q o i hi) fun g => g i hi) hNe K.extObj
      vsVc := utRt_vsVcA J.vsVc K.ksb K.vsVcSplit
      ptH := utRt_ptHA J.ptH I.heap K.ptNew
      setsInH := utRt_setsInHA J.setsInH I.heap K.pagesNew K.rootsNew
      bufOff := utRt_bufOffA J.bufOff K.bufOs K.bufVs K.bufPg K.bufVc fun bp hbp =>
        (J.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => by
          obtain ⟨h1, h2⟩ := K.kept _ hO (fun e' => by rw [e', I.cap] at e; cases e) (by rw [e]; exact fun h => by cases h)
          exact ⟨K.tcbSub t ht, h1, r, x1, x2, x3, x4, h2.trans e⟩
      deadExt := utRt_deadExtA J.deadExt mono K.deadV K.deadR K.asid K.deadT K.deadW K.deadY
      utIpc := utRt_ipcHeapA J.utIpc I.heap (fun q h => h.imp id (K.heapN q)) (fun q h => h.imp id (K.heapE q))
        (fun q h => h.imp id (K.heapR q))
      scSize := utRt_scSizeA (C := Z.C) (m := m') (σ := σ) (H := H)
        (fun c hc x n hk => by
          rw [K.scName c] at hk ⊢
          obtain ⟨h1, h2⟩ := J.scSize c hc x n hk
          exact ⟨h1, fun hn => h2 ⟨hn.1, fun i hi => by rw [← K.idleSc i]; exact hn.2 i hi⟩⟩)
        (fun c hc => J.toJEntA.scs.symm ▸ hc) I.heap
        (fun c hc => (K.scSplit c hc).imp (fun g => ⟨g.1, by rw [g.2, K.scName c]⟩) id)
      frBase := utRt_frBaseA J.frBase hU I.src I.cap New hsplit huni (utRt_lamHeapA J I K.nt15 K.revK)
      devFr := utRt_devFrDisjA J.devFr hU I.src I.cap K.devSplit K.devKeep
      thPos := fun q z h => (K.thSplit q z h).elim (J.thPos q z) id }

end

end Fl4ProofsA64.P3
