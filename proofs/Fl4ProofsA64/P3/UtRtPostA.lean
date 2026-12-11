/-
P3 (aarch64, A64-P3 Untyped W5): **`JAtZAX` after a RAM creation** — the contract's relation-level post, over the
typed heap, sets and view the creation grows.

* `utRtZA`: the sets after the creation: `th` and the CDT ghost of the creation, the new TCBs `Tn`, SCs `Cn` and
  VCPUs `Vn`, and the new bases in `S1` / `X` / `Y` by type.
* `utRt_relOffA`: no spec object the relation reads is at a new address.
* **`utRt_postA`**: `JAtZAX` at `utRtZA` and `utRtMA m Tn`, from the record at the creation's start, FL4's sharp
  write frame, `StateRelA` / `CdtRelA` after the creation, and facts about the new objects (their words and spec
  objects). It is general in the object type.

Hypotheses of `utRt_postA` about the creation's outcome (supplied per type; `UtRtZeroPostA` for the zeroed types):
`hsub` (closure item A), `w`, `hrel`, `P'`, `har`, `hglob`, `hkeep`, the three `back`s, `hcap`, and the new objects'
facts. No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtKeptA
import Fl4ProofsA64.P3.UtRtVsA
import Fl4ProofsA64.P3.UtRtVsUniqA
import Fl4ProofsA64.P3.UtRtSchedA
import Fl4ProofsA64.P3.UtRtThA
import Fl4ProofsA64.P3.UtRtWitA
import Fl4ProofsA64.P3.UtRtSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- A new object's spec address. -/
def UtNewSpA (aligned z : U64) (win : Nat) (q : Fl4SpecA64.ObjRef) : Prop := ∃ j < win, q = specPtr (bjA aligned z j)

/-- **The sets after the creation** (module docstring). -/
def utRtZA (Z : XSetsA) (G' : MdbGhostA) (nt us aligned : U64) (win : Nat) (Tn Cn Vn : Set U64) : XSetsA :=
  { Z with
    th := utRtThA Z.th false nt us aligned win
    G := G'
    T := Z.T ∪ Tn
    C := Z.C ∪ Cn
    V := Z.V ∪ Vn
    X := Z.X ∪ utXNewA nt aligned (zA nt.val us) win
    Y := Z.Y ∪ utYNewA nt aligned (zA nt.val us) win
    S1 := Z.S1 ∪ utS1NewA nt aligned (zA nt.val us) win
    Lv := utLvNewA Z.Lv nt aligned (zA nt.val us) win }

/-- What a slot of the new typed heap holds. -/
def UtCapAfterA (th : TypedHeapA) (mem mem' : U64 → U64) (nt us aligned : U64) (win : Nat) (dd : Nat → U64) (y : U64) : Prop :=
  (IsSlotA th y ∧ capAtA mem' y = capAtA mem y) ∨
    (∃ j < win, y = dd j ∧ capAtA mem' y = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ∨
    (∃ a b c d, capAtA mem' y = .Untyped a b c d) ∨ capAtA mem' y = .Null

private theorem ut_ite_eqA {α : Type} {c : Prop} [Decidable c] {x y z : α} (h : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases g : c
  · exact Or.inl ⟨g, (ite_eq_left g).symm.trans h⟩
  · exact Or.inr ⟨g, (ite_eq_right g).symm.trans h⟩

theorem utNewCap_pmlA {n : Nat} {b u p mp asid} {d : Bool}
    (h : newCapA n b u d = .Pml4 p mp asid) : n = 8 ∧ p = b := by
  unfold newCapA at h
  repeat
    rcases ut_ite_eqA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl⟩)
        | cases h
  cases h

theorem utNewCap_vcpuA {n : Nat} {b u p} {d : Bool}
    (h : newCapA n b u d = .Vcpu p) : n = 12 ∧ p = b := by
  unfold newCapA at h
  repeat
    rcases ut_ite_eqA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl⟩)
        | cases h
  cases h

theorem utNewCap_ptA {n : Nat} {b u p asid va : U64} {mp d : Bool}
    (h : newCapA n b u d = .PageTable p mp asid va) : mp = false ∧ p = b := by
  unfold newCapA at h
  repeat
    rcases ut_ite_eqA h with ⟨-, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h
  cases h

theorem utNewCap_ptNe8A {n : Nat} {b u p asid va : U64} {mp d : Bool}
    (h : newCapA n b u d = .PageTable p mp asid va) : n ≠ 8 := by
  rintro rfl
  unfold newCapA at h
  simp at h

theorem utNewCap_eptA {n : Nat} {b u p l mp asid va} {d : Bool}
    (h : newCapA n b u d = .Ept p l mp asid va) : n = 13 ∧ p = b := by
  unfold newCapA at h
  repeat
    rcases ut_ite_eqA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl⟩)
        | cases h
  cases h

theorem utNewCap_highA {n : Nat} {b u p mp asid} {d : Bool}
    (h : newCapA n b u d = .HighVSpace p mp asid) : n = 14 ∧ p = b := by
  unfold newCapA at h
  repeat
    rcases ut_ite_eqA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl⟩)
        | cases h
  cases h

theorem utNewCap_rootA {n : Nat} {b u r : U64} {d : Bool} (h : RootKindA r (newCapA n b u d)) : r = b := by
  rcases h with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩
  · exact (utNewCap_pmlA e).2
  · exact (utNewCap_eptA e).2
  · exact (utNewCap_highA e).2

theorem utNewCap_ptKindA {n : Nat} {b u r : U64} {d : Bool} (h : PtKindA r (newCapA n b u d)) : r = b := by
  obtain ⟨_, _, _, e⟩ := h
  exact (utNewCap_ptA e).2

/-- A new base lies in the window. -/
theorem utRt_newValA {nt aligned z : U64} {win : Nat} (W : UtWinZA nt aligned z win) {j : Nat} (hj : j < win) :
    aligned.val ≤ (bjA aligned z j).val ∧ (bjA aligned z j).val < aligned.val + win * 2 ^ z.val := by
  have h1 : (j + 1) * 2 ^ z.val ≤ win * 2 ^ z.val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hz : 0 < 2 ^ z.val := Nat.two_pow_pos _
  have := W.fit
  have e : (bjA aligned z j).val = aligned.val + j * 2 ^ z.val := bjA_val (by omega)
  omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ σ' : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned : U64} {win : Nat}

/-- No joint object of positive size is at a new address. -/
theorem utRt_objOffA {lo hi : Nat} (C : UtClrA st Z H s lo hi) (W : UtWinZA nt aligned (zA nt.val us) win)
    (e1 : lo = aligned.val) (e2 : hi = aligned.val + win * 2 ^ (zA nt.val us).val) {q : U64} {bytes : Nat}
    (h : JointObjectA Z H q bytes) (hb : 0 < bytes) : ¬ UtNewSpA aligned (zA nt.val us) win (specPtr q) := by
  rintro ⟨j, hj, e⟩
  have eq := ut_specPtr_injA e
  have v := utRt_newValA W hj
  rw [← eq] at v
  rcases C.obj q bytes h with g | g <;> omega

/-- **No spec object the relation reads is at a new address.** -/
theorem utRt_relOffA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {lo hi : Nat} (C : UtClrA st Z H s lo hi) (W : UtWinZA nt aligned (zA nt.val us) win)
    (e1 : lo = aligned.val) (e2 : hi = aligned.val + win * 2 ^ (zA nt.val us).val)
    (anchor : ∀ j, j < win → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr)
    {q : Fl4SpecA64.ObjRef} (h : RelPA Z m q) : ¬ UtNewSpA aligned (zA nt.val us) win q := by
  have off : ∀ (b : U64) (bytes : Nat), JointObjectA Z H b bytes → 0 < bytes →
      ¬ UtNewSpA aligned (zA nt.val us) win (specPtr b) := fun b bytes h hb => utRt_objOffA C W e1 e2 h hb
  have thO : ∀ (b : U64) (k : ObjKindA), Z.th b = some k → ¬ UtNewSpA aligned (zA nt.val us) win (specPtr b) := by
    intro b k hk
    refine off b k.size (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))) ?_
    cases k with
    | cnode r => exact Nat.two_pow_pos _
    | tcb => exact Nat.succ_pos _
    | other z => exact J.thPos b z hk
  rcases h with ⟨b, hb, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ |
    ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hb
    exact thO b k hk
  · exact thO t _ ((J.j.1.thT t).2 ht)
  · unfold scRenA
    split_ifs
    · rintro ⟨j, hj, e⟩
      exact anchor j hj e.symm
    · have hcs : c ∈ H.scs := by rw [J.scs]; exact hc
      exact off c _ (JointObjectA.of_sc hcs) (Nat.two_pow_pos _)
  · exact off v 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩) (by omega)
  · exact off r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩)) (by omega)
  · exact off r 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hr⟩)) (by omega)
  · exact off b 4096 (Or.inl ⟨rfl, Or.inl hb⟩) (by omega)
  · exact off b 4096 (Or.inl ⟨rfl, Or.inr (Or.inl hb)⟩) (by omega)
  · exact off b 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hb))⟩) (by omega)

/-- **`JAtZAX` after a RAM creation** (module docstring). -/
theorem utRt_postA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) (W : UtWinZA nt aligned (zA nt.val us) win)
    (h1 : p.val + fi.val ≤ aligned.val) (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hr4 : nt.val = 4 → us.val ≠ 0)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win))
    {G' : MdbGhostA} (hS : StateRelA (utRtThA Z.th false nt us aligned win) (L.mem s') σ')
    (hC : CdtRelA st (utRtThA Z.th false nt us aligned win) s' σ' G')
    (P' : PlaceA (utRtThA Z.th false nt us aligned win) (L.ksb s)) (har : AR a' Z.hw)
    (hglob : SpecGlobA σ σ')
    (hkeep : ∀ q, ¬ UtNewSpA aligned (zA nt.val us) win q → (∀ sz cn, σ.kheap q ≠ some (.cnode sz cn)) →
      σ'.kheap q = σ.kheap q)
    {Tn Cn Vn : Set U64} (hTn : ∀ t, t ∈ Tn ↔ UtNewA false nt us aligned win t ∧ nt.val = 1)
    (hCn : ∀ c ∈ Cn, c ∈ utBasesA aligned (zA nt.val us) win)
    (hVn : ∀ v ∈ Vn, v ∈ utBasesA aligned (zA nt.val us) win)
    (hVn12 : nt.val = 12 → ∀ v ∈ utBasesA aligned (zA nt.val us) win, v ∈ Vn)
    {dd : Nat → U64}
    (hcap : ∀ y, IsSlotA (utRtThA Z.th false nt us aligned win) y →
      UtCapAfterA Z.th (L.mem s) (L.mem s') nt us aligned win dd y)
    -- the new threads
    (hnt : ∀ t ∈ Tn, (L.mem s' (affA t)).val = 0 ∧ L.mem s' (stA t) = 0#u64 ∧ L.mem s' (scA t) = 0#u64 ∧
      L.mem s' (domA t) = 0#u64 ∧ (L.mem s' (prioA t)).val = 0 ∧ L.mem s' (wa t 3664#u64) = 0#u64 ∧
      L.mem s' (runVcpuA t) = 0#u64 ∧
      ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive ∧ y.tcbSchedContext = none ∧
        y.tcbDomain = 0 ∧ y.tcbPriority = 0 ∧ y.tcbArch.tcbVcpu = none ∧ y.tcbExt.tcbRunVcpu = none)
    -- the new SCs
    (hnc : ∀ c ∈ Cn, L.mem s' (wa c 24#u64) = 0#u64 ∧ L.mem s' (wa c 72#u64) = 0#u64 ∧
      ∃ y k, σ'.kheap (specPtr c) = some (.schedContext y k) ∧ y.scTcb = none ∧ y.scRefillMax = 0)
    -- the new VCPUs
    (hnv : ∀ v ∈ Vn, L.mem s' v = 0#u64 ∧ L.mem s' (wa v 24#u64) = 0#u64 ∧
      ∃ y, σ'.kheap (specPtr v) = some (.archObj (.vcpu y)) ∧ y.vcpuTcb = none ∧ y.vcpuExt.runCaller = none)
    -- the new VSpace pages
    (hpt : ∀ q ∈ utS1NewA nt aligned (zA nt.val us) win, ∃ t, σ'.kheap (specPtr q) =
      some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = ptTyA (if nt.val = 8 then 0 else 1))
    (hs2 : ∀ r ∈ utXNewA nt aligned (zA nt.val us) win,
      ∃ es, σ'.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hhv : ∀ y ∈ utYNewA nt aligned (zA nt.val us) win,
      (∃ l1, σ'.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1)))) ∧
      (dBitA (L.mem s' (peAF y 511#u64)) 0 = true ∧ dBitA (L.mem s' (peAF y 511#u64)) 1 = true ∧
        dTabA (L.mem s' (peAF y 511#u64)) = wa y 4096#u64) ∧
      ∀ i : U64, i.val < 256 → L.mem s' (peAF y i) = 0#u64)
    -- no other new extension object
    (bvc : ∀ q y, σ'.kheap q = some (.archObj (.vcpu y)) →
      σ.kheap q = some (.archObj (.vcpu y)) ∨ ∃ v ∈ Vn, specPtr v = q)
    (bs2 : ∀ q es, σ'.kheap q = some (.archObj (.ext (.stage2Root es))) →
      σ.kheap q = some (.archObj (.ext (.stage2Root es))) ∨
        ∃ r ∈ utXNewA nt aligned (zA nt.val us) win, specPtr r = q)
    (bhv : ∀ q l1, σ'.kheap q = some (.archObj (.ext (.highVSpace l1))) →
      σ.kheap q = some (.archObj (.ext (.highVSpace l1))) ∨
        ∃ r ∈ utYNewA nt aligned (zA nt.val us) win, specPtr r = q) :
    JAtZAX (L := L) AR (utRtZA Z G' nt us aligned win Tn Cn Vn) s' a' σ' (utRtMA m Tn) := by
  have H' : SameNA (L := L) Z s s' :=
    ⟨w.1, w.2.1, fun b hb => utRt_footKeptA J hx hc h1 h2 w hb⟩
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win * 2 ^ (zA nt.val us).val) := utRt_winClrA J hx hc h1 h2
  have newV : ∀ q ∈ utBasesA aligned (zA nt.val us) win,
      aligned.val ≤ q.val ∧ q.val < aligned.val + win * 2 ^ (zA nt.val us).val := by
    rintro q ⟨j, hj, rfl⟩
    exact utRt_newValA W hj
  have anchorB : ∀ q ∈ utBasesA aligned (zA nt.val us) win, specPtr q ≠ Fl4SpecA64.idleScPtr := by
    intro q hq
    have v := newV q hq
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  have anchor : ∀ j, j < win → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr :=
    fun j hj => anchorB _ ⟨j, hj, rfl⟩
  have keepRel : ∀ q ko, RelPA Z m q → σ.kheap q = some ko → (∀ sz cn, ko ≠ .cnode sz cn) →
      σ'.kheap q = σ.kheap q := by
    intro q ko hq e ne
    refine hkeep q (utRt_relOffA J Cl W rfl rfl anchor hq) fun sz cn h => ?_
    rw [e] at h
    exact ne sz cn (Option.some.inj h)
  have thFree : ∀ q, UtNewA false nt us aligned win q → Z.th q = none := by
    rintro q ⟨-, -, -, j, hj, rfl⟩
    by_contra h
    exact utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨_, h, rfl⟩) ⟨j, hj, rfl⟩
  -- the old threads, SCs and VCPUs
  have kth : ∀ t ∈ Z.T, σ'.kheap (specPtr t) = σ.kheap (specPtr t) := fun t ht => by
    obtain ⟨y, e, -⟩ := J.j.1.sch.tcb t ht
    exact keepRel _ _ (Or.inr (Or.inl ⟨t, ht, rfl⟩)) e (fun _ _ h => by cases h)
  have kch : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc' => by
    obtain ⟨y, k, e, -⟩ := J.j.1.sch.sc c hc'
    exact keepRel _ _ (Or.inr (Or.inr (Or.inl ⟨c, hc', rfl⟩))) e (fun _ _ h => by cases h)
  have kvh : ∀ v ∈ Z.V, σ'.kheap (specPtr v) = σ.kheap (specPtr v) := fun v hv => by
    obtain ⟨y, e, -⟩ := J.j.2.1.obj v hv
    exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩)))) e (fun _ _ h => by cases h)
  -- the new SCs are not the idle SC
  have idleC : specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC)) = m.idleScOf m.curCore := by
    rw [J.j.1.sch.core]
    exact (J.j.1.sch.idleScOf _ J.j.1.sch.cpuCs).symm
  have newC : ∀ c ∈ Cn, specPtr c ≠ m.idleScOf m.curCore ∧ specPtr c ≠ Fl4SpecA64.idleScPtr := by
    intro c hcm
    refine ⟨fun e => ?_, anchorB c (hCn c hcm)⟩
    have ic := J.j.1.idleC _ J.j.1.sch.cpuCs
    have hcs : L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC) ∈ H.scs := by rw [J.scs]; exact ic
    rw [← idleC] at e
    obtain ⟨j, hj, ej⟩ := hCn c hcm
    exact utRt_objOffA Cl W rfl rfl (JointObjectA.of_sc hcs) (Nat.two_pow_pos _)
      ⟨j, hj, by rw [← e, ej]⟩
  have renC : ∀ c ∈ Cn, scRenA m c = specPtr c := fun c hcm => by
    unfold scRenA
    rw [ite_eq_right (newC c hcm).1]
  -- the old VSpace pages
  have hoff : ∀ q, UtOldPgA Z.Pp Z.S1 Z.X Z.Y Z.T2 q →
      q.val < aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ q.val := by
    have page : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.T2 → q.val < aligned.val ∨
        aligned.val + win * 2 ^ (zA nt.val us).val ≤ q.val := by
      intro q hq
      have j : JointObjectA Z H q 4096 := Or.inl ⟨rfl, hq.imp id (fun h => h.imp id Or.inl)⟩
      rcases Cl.obj q _ j with g | g <;> omega
    have root : ∀ r, r ∈ Z.X ∨ r ∈ Z.Y →
        (r.val < aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ r.val) ∧
        ((wa r 4096#u64).val < aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ (wa r 4096#u64).val) := by
      intro r hr
      have j : JointObjectA Z H r 8192 := Or.inr (Or.inl ⟨rfl, hr⟩)
      obtain ⟨o, y, ho, k1, k2⟩ := J.setsInH.roots r hr
      have f := J.sys.ent.heap.fits o _ ho
      simp only [HKind.bits] at f
      have e : (wa r 4096#u64).val = r.val + 4096 := by
        rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      rcases Cl.obj r _ j with g | g <;> omega
    rintro q (h | h | h | h | ⟨y, hy, rfl⟩ | h | ⟨r, hr, rfl⟩)
    · exact page q (Or.inl h)
    · exact page q (Or.inr (Or.inl h))
    · exact page q (Or.inr (Or.inr h))
    · exact (root q (Or.inr h)).1
    · exact (root y (Or.inr hy)).2
    · exact (root q (Or.inl h)).1
    · exact (root r (Or.inl hr)).2
  have V0 := J.j.1.vs
  have E0 := J.j.1.ext
  have kpg : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.S1 ∨ q ∈ Z.Y ∨ q ∈ Z.X ∨ q ∈ Z.T2 →
      σ'.kheap (specPtr q) = σ.kheap (specPtr q) := by
    intro q hq
    rcases hq with h | h | h | h | h
    · obtain ⟨f, e, -⟩ := V0.pool q h
      exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h, rfl⟩))))))) e
        (fun _ _ g => by cases g)
    · obtain ⟨t, e, -⟩ := V0.pt q h
      exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h, rfl⟩)))))))) e
        (fun _ _ g => by cases g)
    · obtain ⟨t, e, -⟩ := V0.high q h
      exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h, rfl⟩)))))) e (fun _ _ g => by cases g)
    · obtain ⟨t, e, -⟩ := E0.s2root q h
      exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h, rfl⟩))))) e (fun _ _ g => by cases g)
    · obtain ⟨t, e, -⟩ := E0.s2pt q h
      exact keepRel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, h, rfl⟩)))))))) e
        (fun _ _ g => by cases g)
  have G : UtVsGrowA Z.Pp Z.S1 (Z.S1 ∪ utS1NewA nt aligned (zA nt.val us) win) Z.X
      (Z.X ∪ utXNewA nt aligned (zA nt.val us) win) Z.Y (Z.Y ∪ utYNewA nt aligned (zA nt.val us) win) Z.T2 Z.Lv
      (utLvNewA Z.Lv nt aligned (zA nt.val us) win) (L.mem s) (L.mem s') (L.ksb s) σ σ' :=
    utRt_vsGrowA W V0 E0 hoff (fun b hb => H'.mem b (.vs b hb)) (fun b hb => H'.mem b (.ext b hb)) hglob.asid kpg
      hpt hs2 hhv
  -- the caps of the new heap's slots, by constructor
  have capOld : ∀ y, IsSlotA (utRtThA Z.th false nt us aligned win) y → ∀ c : capability.Cap,
      capAtA (L.mem s') y = c → (∀ a b d e, c ≠ .Untyped a b d e) → c ≠ .Null →
      (∃ y0, IsSlotA Z.th y0 ∧ capAtA (L.mem s) y0 = c) ∨
        ∃ j < win, newCapA nt.val (bjA aligned (zA nt.val us) j) us false = c := by
    intro y hy c e nu nn
    rcases hcap y hy with ⟨h, k⟩ | ⟨j, hj, -, k⟩ | ⟨a, b, d, f, k⟩ | k
    · exact Or.inl ⟨y, h, k.symm.trans e⟩
    · exact Or.inr ⟨j, hj, k.symm.trans e⟩
    · exact absurd (e.symm.trans k) (nu _ _ _ _)
    · exact absurd (e.symm.trans k) nn
  have inV : ∀ c ∈ Z.C, c ∈ Z.C ∪ Cn := fun c h => Or.inl h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      { st := hS
        cdt := hC
        sch := ?_
        ar := har
        place := ?_
        irq := ?_
        rest := ?_
        thT := ?_
        csN := J.j.1.csN
        idleT := fun c hc' => ?_
        idleC := fun c hc' => ?_
        curT := fun c hc' => ?_
        cscC := fun c hc' => ?_
        ksFit := ?_
        scOffD := ?_
        cv := ?_
        pml := ?_
        vs := ?_
        ext := ?_
        vsu := ?_ }
    · refine utRt_schedRelA (Tn := Tn) (Cn := Cn) J.j.1.sch H'.cpu (fun c hc' o ho => ?_) ?_ H'.act H'.time
        (fun t ht => ⟨(H'.tcbW ht).2.2.1, (H'.tcbW ht).1, (H'.tcbW ht).2.1⟩) (fun c hc' => H'.scW hc') kth kch
        ⟨hglob.cur, hglob.csc, hglob.idle, hglob.act, hglob.time⟩ (fun t ht => ?_) (fun c hcm => ?_)
      · have h := H'.node hc'
        rcases ho with rfl | rfl | rfl | rfl
        · exact h.1
        · exact h.2.2.1
        · exact h.2.1
        · exact h.2.2.2
      · unfold LawfulStore.idleW
        rw [H'.cpu]
        exact (H'.node J.j.1.sch.cpuCs).2.1
      · obtain ⟨a1, a2, a3, -, -, -, -, y, e, b1, b2, -⟩ := hnt t ht
        exact ⟨a1, a2, a3, y, e, b1, b2⟩
      · obtain ⟨a1, -, y, k, e, b1, -⟩ := hnc c hcm
        exact ⟨a1, (newC c hcm).1, (newC c hcm).2, y, k, e, b1⟩
    · show PlaceA (utRtThA Z.th false nt us aligned win) (L.ksb s')
      rw [H'.ksb]
      exact P'
    · exact (IrqRelA.of_mem J.j.1.irq H').of_spec hglob
    · refine utRt_schedRestA (Z := Z) (Tn := Tn) (Cn := Cn) J.j.1.rest rfl rfl rfl rfl H'.cpu H'.ksb
        (fun o ho => ?_) ?_ ⟨hglob.rq, hglob.rls, hglob.cons, hglob.repr, hglob.dom, hglob.domT⟩
        (fun t ht => ⟨(H'.tcb2W ht).2, (H'.tcb2W ht).1, (H'.tcbW ht).2.1⟩)
        (fun c hc' => H'.mem _ (.sc2 _ hc')) kth kch (fun t ht => ?_) (fun c hcm => ?_)
      · have h := H'.restW
        rw [H'.cpu] at h
        rcases ho with rfl | rfl
        · exact h.1
        · exact h.2.1
      · have h := H'.restW
        rw [H'.ksb] at h
        exact ⟨h.2.2.1, h.2.2.2⟩
      · obtain ⟨-, -, a3, a4, a5, -, -, y, e, -, -, b3, b4, -⟩ := hnt t ht
        exact ⟨a4, a5, a3, y, e, b3, b4⟩
      · obtain ⟨-, a2, y, k, e, -, b2⟩ := hnc c hcm
        refine ⟨y, k, by rw [renC c hcm]; exact e, ?_⟩
        rw [a2, b2]
        rfl
    · intro t
      show utRtThA Z.th false nt us aligned win t = some .tcb ↔ t ∈ Z.T ∪ Tn
      rw [utRtTh_tcbA J.j.1.thT thFree t, Set.mem_union, hTn]
    · show L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T ∪ Tn
      rw [(H'.node hc').2.1]
      exact Or.inl (J.j.1.idleT c hc')
    · show L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C ∪ Cn
      rw [(H'.node hc').2.2.2]
      exact Or.inl (J.j.1.idleC c hc')
    · show L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T ∪ Tn
      rw [(H'.node hc').1]
      exact Or.inl (J.j.1.curT c hc')
    · show L.mem s' (L.nodeAt s' c layout.node.CUR_SC) ∈ Z.C ∪ Cn
      rw [(H'.node hc').2.2.1]
      exact Or.inl (J.j.1.cscC c hc')
    · rw [H'.ksb]
      exact J.j.1.ksFit
    · intro q hq ne
      show specPtr q ≠ Fl4SpecA64.idleScPtr
      change specPtr q ≠ m.idleScOf m.curCore at ne
      have old : InDomA Z q → specPtr q ≠ Fl4SpecA64.idleScPtr := fun h => J.j.1.scOffD q h ne
      rcases hq with h | h | h | h
      · change utRtThA Z.th false nt us aligned win q ≠ none at h
        unfold utRtThA at h
        split_ifs at h with g
        · obtain ⟨-, -, -, j, hj, rfl⟩ := g
          exact anchor j hj
        · exact old (Or.inl h)
      · rcases h with h | h
        · exact old (Or.inr (Or.inl h))
        · exact anchorB q (hVn q h)
      · rcases h with h | h
        · exact old (Or.inr (Or.inr (Or.inl h)))
        · exact anchorB q h.2
      · rcases h with h | h
        · exact old (Or.inr (Or.inr (Or.inr h)))
        · exact anchorB q h.2
    · intro y hy
      change IsSlotA (utRtThA Z.th false nt us aligned win) y at hy
      show CapValidA (utRtThA Z.th false nt us aligned win) (capAtA (L.mem s') y)
      rcases hcap y hy with ⟨h, k⟩ | ⟨j, hj, -, k⟩ | ⟨a, b, d, f, k⟩ | k
      · rw [k]
        exact utRt_capValid_growA thFree (J.j.1.cv y h)
      · rw [k]
        exact utRt_capValid_newA hn (fun _ => rfl) hr4 hj
      · rw [k]
        trivial
      · rw [k]
        trivial
    · refine utRt_pmlA (Z := Z) (Z' := utRtZA Z G' nt us aligned win Tn Cn Vn) (s := s) (s' := s')
        (nt := nt) (aligned := aligned) (z := zA nt.val us) (win := win) J.j.1.pml rfl rfl (fun q hq g => ?_)
        (fun y hy q mp asid e => ?_)
      · have v := newV q g.2
        rcases hoff q (Or.inr (Or.inl hq)) with k | k <;> omega
      · rcases capOld y hy _ e (fun _ _ _ _ h => by cases h) (fun h => by cases h) with h | ⟨j, hj, k⟩
        · exact Or.inl h
        · obtain ⟨e8, rfl⟩ := utNewCap_pmlA k
          exact Or.inr ⟨e8, j, hj, rfl⟩
    · show VsRelA Z.Pp _ _ _ _ (L.mem s') (L.ksb s') σ'
      rw [H'.ksb]
      exact utVsRel_growA V0 G
    · exact utExtVs_growA V0 E0 G
    · show VsUniqA (utRtThA Z.th false nt us aligned win) Z.Pp _ _ _ Z.T2 Z.Sh2 (L.mem s') (L.ksb s') σ'
      rw [H'.ksb]
      refine utGrow_vsUniqA V0 E0 G J.j.1.vsu (fun y hy ptr asid va mp h => ?_)
        (fun y0 hy0 ptr asid va hc0 => ?_) (fun y hy r hU => ?_)
        (fun y hy r hU => ?_)
      · rcases capOld y hy _ h (fun _ _ _ _ e => by cases e) (fun e => by cases e) with hh | ⟨j, hj, k⟩
        · exact Or.inl hh
        · have n8 := utNewCap_ptNe8A k
          obtain ⟨rfl, rfl⟩ := utNewCap_ptA k
          have v := newV _ ⟨j, hj, rfl⟩
          refine Or.inr ⟨rfl, fun hT => ?_, fun hT => ?_⟩
          · rcases hT with hS | ⟨h8, -⟩
            · rcases hoff _ (Or.inr (Or.inl hS)) with g | g <;> omega
            · exact n8 h8
          · rcases hoff _ (Or.inr (Or.inr (Or.inl hT))) with g | g <;> omega
      · -- an old unmapped table cap names no table of the creation window (the untyped's free part)
        have hyO : y0 ∈ OS := hsub y0 hy0
        obtain ⟨G0, par, hT0⟩ := J.sys.sysl.sys.stz.1.1.tu
        have hphys := RngKeyA.pt ptr false asid va
        have hcc : capA st s y0 = .PageTable ptr false asid va := by
          rw [← capAtA_eq]; exact hc0
        have hb := utRt_baseOffA hT0.ut hx hc hyO (by rw [hcc]; exact hphys.1) (by rw [hcc]; exact hphys.2.1)
        have hp : ptrA (capA st s y0) = ptr := by
          have := clsA_pt ptr false asid va
          rw [hcc]; exact congrArg Prod.fst this
        rw [hp] at hb
        intro hT
        have hS : ptr ∉ Z.S1 := (J.j.1.vsu.out y0 hy0 ptr asid va hc0).1
        rcases hT with hS' | ⟨-, j, hj, e⟩
        · exact hS hS'
        · have v := newV _ ⟨j, hj, rfl⟩
          rw [← e] at v
          omega
      · have oldRoot : ∀ y, IsSlotA Z.th y → ∀ r, RootKindA r (capAtA (L.mem s) y) →
            ∀ j < win, r ≠ bjA aligned (zA nt.val us) j := by
          intro y hy' r hk j hj e
          have v := newV _ ⟨j, hj, rfl⟩
          rw [← e] at v
          obtain ⟨c1, c2, c3, c4, -⟩ := J.j.capObj hy'
          rcases hk with ⟨mp, asid, hk⟩ | ⟨mp, asid, va, hk⟩ | ⟨mp, asid, hk⟩
          · rcases hoff r (Or.inr (Or.inl (c4 _ _ _ hk).1)) with g | g <;> omega
          · rcases hoff r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (c2 _ _ _ _ _ hk))))))) with g | g <;> omega
          · rcases hoff r (Or.inr (Or.inr (Or.inr (Or.inl (c3 _ _ _ hk))))) with g | g <;> omega
        have rkU : ∀ a b d e, ¬ RootKindA r (.Untyped a b d e) := fun a b d e h => by
          rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        have rkN : ¬ RootKindA r (.Null : capability.Cap) := fun h => by
          rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        rcases hcap y hy with ⟨h, k⟩ | ⟨j, hj, hyd, k⟩ | ⟨a, b, d, f, k⟩ | k
        · refine Or.inl ⟨y, h, k ▸ hU, fun z hz hk => ?_⟩
          by_cases ez : z = y
          · exact Or.inl ez
          rcases hcap z hz with ⟨h2, k2⟩ | ⟨j, hj, hzd, k2⟩ | ⟨a, b, d, f, k2⟩ | k2
          · exact Or.inr ⟨z, h2, k2 ▸ hk, ez⟩
          · exact absurd (utNewCap_rootA (k2 ▸ hk)) (oldRoot y h r (k ▸ hU.kind) j hj)
          · exact absurd (k2 ▸ hk) (rkU a b d f)
          · exact absurd (k2 ▸ hk) rkN
        · have hrb : r = bjA aligned (zA nt.val us) j := utNewCap_rootA (k ▸ hU.kind)
          have v := newV _ ⟨j, hj, rfl⟩
          rw [← hrb] at v
          have bjinj : ∀ j' , j' < win → bjA aligned (zA nt.val us) j = bjA aligned (zA nt.val us) j' → j = j' := by
            intro j' hj' e
            have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
            have fit := W.fit
            have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
            have h2 : (j' + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj'
            rw [Nat.add_mul, Nat.one_mul] at h1 h2
            have e1 : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
            have e2 : (bjA aligned (zA nt.val us) j').val = aligned.val + j' * 2 ^ (zA nt.val us).val := bjA_val (by omega)
            have := congrArg UScalar.val e
            rw [e1, e2] at this
            exact Nat.eq_of_mul_eq_mul_right hz (by omega)
          refine Or.inr ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_, fun z hz hk => ?_⟩
          rotate_left 3
          rcases hcap z hz with ⟨h2, k2⟩ | ⟨j', hj', hzd, k2⟩ | ⟨a, b, d, f, k2⟩ | k2
          · exact absurd hrb (oldRoot z h2 r (k2 ▸ hk) j hj)
          · have := bjinj j' hj' (hrb.symm.trans (utNewCap_rootA (k2 ▸ hk)))
            subst this; rw [hzd, hyd]
          · exact absurd (k2 ▸ hk) (rkU a b d f)
          · exact absurd (k2 ▸ hk) rkN
          · rcases hoff r (Or.inr (Or.inl hT)) with g | g <;> omega
          · rcases hoff r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT)))))) with g | g <;> omega
          · rcases hoff r (Or.inr (Or.inr (Or.inr (Or.inl hT)))) with g | g <;> omega
        · exact absurd (k ▸ hU.kind) (rkU a b d f)
        · exact absurd (k ▸ hU.kind) rkN
      · have oldPt : ∀ y, IsSlotA Z.th y → ∀ r, PtKindA r (capAtA (L.mem s) y) →
            ∀ j < win, r ≠ bjA aligned (zA nt.val us) j := by
          intro y hy' r hk j hj e
          have v := newV _ ⟨j, hj, rfl⟩
          subst e
          obtain ⟨mp, a, vv, hkc⟩ := hk
          cases mp
          · -- an unmapped table: its spec object exists (J9), the window is spec-free (J3)
            have hsp := (J.unmPt.pt y (hsub y hy') _ a vv (by rw [← capAtA_eq]; exact hkc)).spec
            obtain ⟨t, ht, -⟩ := hsp
            have hfree : UtFreeA st OS s (fun _ => True) (bjA aligned (zA nt.val us) j).val :=
              ⟨x, hx, p, sb, fi, false, hc, trivial, by omega, by omega⟩
            rw [J.specFree.heap _ hfree] at ht
            cases ht
          · rcases J.ptCapIn y hy' _ a vv hkc with ⟨hS, -⟩ | hT
            · rcases hoff _ (Or.inr (Or.inl hS)) with g | g <;> omega
            · rcases hoff _ (Or.inr (Or.inr (Or.inl hT))) with g | g <;> omega
        have rkP : ∀ a b d e, ¬ PtKindA r (.Untyped a b d e) := fun a b d e h => by
          obtain ⟨_, _, _, h⟩ := h; cases h
        have rkPN : ¬ PtKindA r (.Null : capability.Cap) := fun h => by
          obtain ⟨_, _, _, h⟩ := h; cases h
        have bjinj : ∀ j j' : Nat, j < win → j' < win →
            bjA aligned (zA nt.val us) j = bjA aligned (zA nt.val us) j' → j = j' := by
          intro j j' hj hj' e
          have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
          have fit := W.fit
          have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
          have h2 : (j' + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj'
          rw [Nat.add_mul, Nat.one_mul] at h1 h2
          have e1 : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
          have e2 : (bjA aligned (zA nt.val us) j').val = aligned.val + j' * 2 ^ (zA nt.val us).val := bjA_val (by omega)
          have := congrArg UScalar.val e
          rw [e1, e2] at this
          exact Nat.eq_of_mul_eq_mul_right hz (by omega)
        rcases hcap y hy with ⟨h, k⟩ | ⟨j, hj, hyd, k⟩ | ⟨a, b, d, f, k⟩ | k
        · refine Or.inl ⟨y, h, k ▸ hU, fun z hz hk => ?_⟩
          by_cases ez : z = y
          · exact Or.inl ez
          rcases hcap z hz with ⟨h2, k2⟩ | ⟨j, hj, hzd, k2⟩ | ⟨a, b, d, f, k2⟩ | k2
          · exact Or.inr ⟨z, h2, k2 ▸ hk, ez⟩
          · exact absurd (utNewCap_ptKindA (k2 ▸ hk)) (oldPt y h r (k ▸ hU.kind) j hj)
          · exact absurd (k2 ▸ hk) (rkP a b d f)
          · exact absurd (k2 ▸ hk) rkPN
        · have hrb : r = bjA aligned (zA nt.val us) j := utNewCap_ptKindA (k ▸ hU.kind)
          refine Or.inr fun z hz hk => ?_
          rcases hcap z hz with ⟨h2, k2⟩ | ⟨j', hj', hzd, k2⟩ | ⟨a, b, d, f, k2⟩ | k2
          · exact absurd hrb (oldPt z h2 r (k2 ▸ hk) j hj)
          · have := bjinj j j' hj hj' (hrb.symm.trans (utNewCap_ptKindA (k2 ▸ hk)))
            subst this; rw [hzd, hyd]
          · exact absurd (k2 ▸ hk) (rkP a b d f)
          · exact absurd (k2 ▸ hk) rkPN
        · exact absurd (k ▸ hU.kind) (rkP a b d f)
        · exact absurd (k ▸ hU.kind) rkPN
  · refine utRt_vcpuCoreA (Z := Z) (Z' := utRtZA Z G' nt us aligned win Tn Cn Vn) (Tn := Tn) (Vn := Vn) J.j.2.1 rfl
      rfl (fun v hv => H'.vcW hv) (fun t ht => ⟨(H'.tcbW ht).2.2.2.1, (H'.tcbW ht).2.2.2.2⟩) kvh kth bvc hnv
      (fun t ht => ?_) (fun y hy q e => ?_)
    · obtain ⟨-, -, -, -, -, a6, a7, y, e, -, -, -, -, b5, b6⟩ := hnt t ht
      exact ⟨a6, a7, y, e, b5, b6⟩
    · rcases capOld y hy _ e (fun _ _ _ _ h => by cases h) (fun h => by cases h) with h | ⟨j, hj, k⟩
      · exact Or.inl h
      · obtain ⟨e12, rfl⟩ := utNewCap_vcpuA k
        exact Or.inr (hVn12 e12 _ ⟨j, hj, rfl⟩)
  · refine utRt_stage2CoreA (Z := Z) (Z' := utRtZA Z G' nt us aligned win Tn Cn Vn) (nt := nt) (aligned := aligned)
      (z := zA nt.val us) (win := win) J.j.2.2.1 rfl (fun r hr => kpg r (Or.inr (Or.inr (Or.inr (Or.inl hr))))) hs2
      bs2 (fun y hy q l mp asid va e => ?_)
    rcases capOld y hy _ e (fun _ _ _ _ h => by cases h) (fun h => by cases h) with h | ⟨j, hj, k⟩
    · exact Or.inl h
    · obtain ⟨e13, rfl⟩ := utNewCap_eptA k
      exact Or.inr ⟨e13, j, hj, rfl⟩
  · refine utRt_highCoreA (Z := Z) (Z' := utRtZA Z G' nt us aligned win Tn Cn Vn) (nt := nt) (aligned := aligned)
      (z := zA nt.val us) (win := win) J.j.2.2.2 rfl (fun r hr => kpg r (Or.inr (Or.inr (Or.inl hr))))
      (fun r hr => (hhv r hr).1) bhv (fun y hy q mp asid e => ?_)
    rcases capOld y hy _ e (fun _ _ _ _ h => by cases h) (fun h => by cases h) with h | ⟨j, hj, k⟩
    · exact Or.inl h
    · obtain ⟨e14, rfl⟩ := utNewCap_highA k
      exact Or.inr ⟨e14, j, hj, rfl⟩

end

end

end Fl4ProofsA64.P3
