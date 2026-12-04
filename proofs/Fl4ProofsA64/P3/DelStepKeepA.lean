/-
P3 (AArch64, delete hooks E4): **the unmapped-object, dead-object and zombie-VCPU fields of the per-step record across
the loop's three slot steps**.

* **`UnmPtSpecA.stepA`**: when every cap after is null, a zombie or a cap from before, the unmapped VSpace objects stay
  unmapped (their words are `VsR` words, kept by the slot write; their spec objects are not CNodes or TCBs).
* **`tcbFld_keptA`**: the TCB fields from 224 are kept by the slot write.
* **`DeadBackA`**, `DeadBackA.of_capTo`, `DeadBackA.of_zombie`: no object dies across a swap or a zombie write
  (typed namers, contract §35).
* **`DeadExtA.stepA`** (`deadExt` when no object dies) and **`DeadExtA.emptyA`** (`deadExt` at the emptying, given the
  four facts at an object the removed cap names).
* **`zombieNoVcpu_keepA`** (swap, emptying) and **`zombieNoVcpu_zombieA`** (zombie write).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelSlotWA
import Fl4ProofsA64.P3.DelJ7StepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {H : Heap} {OS : Set U64} {s r : S} {σ σ' : State Unit} {m : McState} {G' : MdbGhostA}

/-! ## The unmapped objects -/

theorem ptW_peA {Pt : Set U64} {p i : U64} (hp : p ∈ Pt) (hi : i.val < 512) : PtW Pt (peAF p i) := by
  have e8 : (8#u64 : U64).val = 8 := rfl
  have hm : (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := by
    simp only [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, e8]
    have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
      first | rfl | decide | (simp [U64.size_def, U64.numBits]; done) |
        (simp [UScalar.size, UScalarTy.numBits, U64.numBits]; done) | (simp [U64.size, U64.numBits]; done)
    simp only [hs]; omega
  exact ⟨p, hp, core.num.U64.wrapping_mul i 8#u64, by omega, by omega, rfl⟩

/-- **J9 across a slot-only step** whose caps after are null, zombies or caps from before. -/
theorem UnmPtSpecA.stepA {Pt : Set U64} (h : UnmPtSpecA st Z m OS s σ)
    (fr : CapFromA st OS s r) (hk : L.ksb r = L.ksb s) (hc : L.cpu r = L.cpu s)
    (mem : VsKeep st (L.ksb s) Pt s r) (link : ∀ p, SchedPageA st Z OS s p → p ∈ Pt)
    (HS : SpecSlotA σ σ') : UnmPtSpecA st { Z with G := G' } m OS r σ' := by
  have word : ∀ p i : U64, p ∈ Pt → i.val < 512 → L.mem r (peAF p i) = L.mem s (peAF p i) :=
    fun p i hp hi => mem _ (Or.inl (ptW_peA hp hi))
  have obj : ∀ {p : ObjRef} {o : ArchKernelObj}, σ.kheap p = some (.archObj o) → σ'.kheap p = some (.archObj o) :=
    fun e => HS.keep e (fun _ _ h => by cases h) (fun _ h => by cases h)
  have pg : ∀ {u : U64}, u ∈ OS → ∀ p : U64,
      ((∃ m a v, capA st s u = .PageTable p m a v) ∨ (∃ m a, capA st s u = .Pml4 p m a) ∨
      (∃ a v, capA st s u = .Ept p 0#u64 false a v) ∨
      (∃ q a v, capA st s u = .Ept q 0#u64 false a v ∧ p = wa q 4096#u64) ∨
      ∃ y a, capA st s u = .HighVSpace y false a ∧ p = wa y 4096#u64) → p ∈ Pt := by
    intro u hu p h
    refine link p ?_
    unfold SchedPageA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))))))
  have tab : ∀ ty p, p ∈ Pt → UnmTabA (L := L) st Z m s σ ty p →
      UnmTabA (L := L) st { Z with G := G' } m r σ' ty p := by
    intro ty p hp U
    obtain ⟨t, e, ety, inv⟩ := U.spec
    refine ⟨fun i hi => by rw [word p i hp hi]; exact U.inv i hi, ⟨t, obj e, ety, inv⟩,
      ⟨fun i hi h => U.off.mem i hi
        (footA_schedA (Z := Z) (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) hk hc
          (FootA.monoA (Z := { { Z with G := G' } with S1 := ∅ }) rfl rfl (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) h)),
        U.off.obj⟩⟩
  have src : ∀ u ∈ OS, ∀ c, capA st r u = c → c ≠ .Null → ¬ IsZombieA c → ∃ z ∈ OS, capA st s z = c :=
    fun u hu c e hn hz => fr.src hu e hn hz
  refine { pt := ?_, vs := ?_, s2 := ?_, hv := ?_ }
  · intro u hu p asid va e
    obtain ⟨z, hz, ez⟩ := src u hu _ e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
    exact tab _ p (pg hz p (Or.inl ⟨_, _, _, ez⟩)) (h.pt z hz p asid va ez)
  · intro u hu p asid e
    obtain ⟨z, hz, ez⟩ := src u hu _ e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
    exact tab _ p (pg hz p (Or.inr (Or.inl ⟨_, _, ez⟩))) (h.vs z hz p asid ez)
  · intro u hu p asid va e
    obtain ⟨z, hz, ez⟩ := src u hu _ e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
    have U := h.s2 z hz p asid va ez
    obtain ⟨es, e1, inv⟩ := U.spec
    refine ⟨fun i hi => ?_, es, obj e1, inv⟩
    by_cases h5 : i.val < 512
    · rw [word p i (pg hz p (Or.inr (Or.inr (Or.inl ⟨_, _, ez⟩)))) h5]; exact U.inv i hi
    · obtain ⟨j, hj, ej⟩ := peAF_hiA p i (by omega) hi
      have hp : wa p 4096#u64 ∈ Pt := pg hz _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, _, _, ez, rfl⟩))))
      have := U.inv i hi
      rw [ej] at this ⊢
      rw [word _ j hp hj]; exact this
  · intro u hu p asid e
    obtain ⟨z, hz, ez⟩ := src u hu _ e (by intro h'; cases h') (by rintro ⟨_, _, _, h'⟩; cases h')
    have U := h.hv z hz p asid ez
    obtain ⟨l, e1, inv⟩ := U.spec
    have hp : wa p 4096#u64 ∈ Pt := pg hz _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, _, ez, rfl⟩))))
    exact ⟨fun i hi => by rw [word _ i hp hi]; exact U.inv i hi, l, obj e1, inv⟩

/-! ## The dead objects -/

variable (st) in
/-- An object dead after the step (as an object of some kind) was dead before. -/
def DeadBackA (OS : Set U64) (s r : S) : Prop := ∀ k p, DeadA st OS k r p → DeadA st OS k s p

theorem DeadBackA.of_capTo (h : CapToA st OS s r) : DeadBackA st OS s r := fun _ _ hd => DeadA.backA h hd

/-- The zombie write at `x`: the new cap names (typed) what the old one did. -/
theorem DeadBackA.of_zombie {x : U64}
    (cov : ∀ k p, NamesDA k p (capA st s x) → NamesDA k p (capA st r x))
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y) : DeadBackA st OS s r := fun k p hd u hu hn => by
  by_cases e : u = x
  · subst e; exact hd u hu (cov k p hn)
  · exact hd u hu (by rw [hcap u hu e]; exact hn)

variable {Rp : Set U64} {stack : U64 → List U64}

/-- **`deadExt` across a slot-only step**, from the four facts at the objects dead after. -/
theorem DeadExtA.ofA (HS : SpecSlotA σ σ') (tw : ∀ t ∈ Z.T, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hv : ∀ v ∈ Z.V, DeadA st OS .vcpu r v → ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) → x.vcpuTcb = none)
    (hr : ∀ q ∈ Rp, DeadA st OS .reply r q → ∀ c ∈ Z.C, q ∉ stack c)
    (ha : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → ¬ DeadA st OS .pool r p)
    (ht : ∀ t ∈ Z.T, DeadA st OS .tcb r t → L.mem s (wa t 3664#u64) = 0#u64)
    (vw : ∀ v ∈ Z.V, L.mem r (wa v 24#u64) = L.mem s (wa v 24#u64))
    (hd24 : ∀ v ∈ Z.V, DeadA st OS .vcpu r v → L.mem s (wa v 24#u64) = 0#u64)
    (hrt : ∀ q ∈ Rp, DeadA st OS .reply r q → ∀ y, σ.kheap (specPtr q) = some (.reply y) → y.replyTcb = none) :
    DeadExtA st { Z with G := G' } OS Rp stack r σ' where
  vcpu v hvm hd x e := hv v hvm hd x (HS.back e (fun _ _ h => by cases h) (fun _ h => by cases h))
  reply := hr
  asid i p e := ha i p (by rw [← HS.asid]; exact e)
  tvcpu t htm hd := (tw t htm).trans (ht t htm hd)
  vcDeadRun v hvm hd := (vw v hvm).trans (hd24 v hvm hd)
  replyTcb q hq hd y e := hrt q hq hd y (HS.back e (fun _ _ h => by cases h) (fun _ h => by cases h))

/-- No object dies (swap, zombie write). -/
theorem DeadExtA.stepA (o : DeadExtA st Z OS Rp stack s σ) (HS : SpecSlotA σ σ')
    (tw : ∀ t ∈ Z.T, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (vw : ∀ v ∈ Z.V, L.mem r (wa v 24#u64) = L.mem s (wa v 24#u64)) (h : DeadBackA st OS s r) :
    DeadExtA st { Z with G := G' } OS Rp stack r σ' :=
  DeadExtA.ofA HS tw (fun v hv hd => o.vcpu v hv (h _ _ hd))
    (fun q hq hd => o.reply q hq (h _ _ hd))
    (fun i p e hd => o.asid i p e (h _ _ hd))
    (fun t ht hd => o.tvcpu t ht (h _ _ hd)) vw (fun v hv hd => o.vcDeadRun v hv (h _ _ hd))
    (fun q hq hd => o.replyTcb q hq (h _ _ hd))

/-- An object dead after the emptying of `x` was dead before, or was named by `x`'s cap. -/
theorem DeadA.of_emptyA {x p : U64} {k : DKindA} (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (hd : DeadA st OS k r p) : DeadA st OS k s p ∨ NamesDA k p (capA st s x) := by
  by_cases h : NamesDA k p (capA st s x)
  · exact Or.inr h
  refine Or.inl fun u hu hn => ?_
  by_cases ex : u = x
  · subst ex; exact h hn
  · exact hd u hu (by rw [hcap u hu ex]; exact hn)

/-- **`deadExt` at the emptying of `x`**: only an object `x`'s cap names can die. -/
theorem DeadExtA.emptyA {x : U64} (o : DeadExtA st Z OS Rp stack s σ) (HS : SpecSlotA σ σ')
    (tw : ∀ t ∈ Z.T, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (vw : ∀ v ∈ Z.V, L.mem r (wa v 24#u64) = L.mem s (wa v 24#u64))
    (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (hv : ∀ v ∈ Z.V, NamesDA .vcpu v (capA st s x) → DeadA st OS .vcpu r v →
      ∀ y, σ.kheap (specPtr v) = some (.archObj (.vcpu y)) → y.vcpuTcb = none)
    (hr : ∀ q ∈ Rp, NamesDA .reply q (capA st s x) → DeadA st OS .reply r q → ∀ c ∈ Z.C, q ∉ stack c)
    (ha : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → NamesDA .pool p (capA st s x) →
      ¬ DeadA st OS .pool r p)
    (ht : ∀ t ∈ Z.T, NamesDA .tcb t (capA st s x) → DeadA st OS .tcb r t → L.mem s (wa t 3664#u64) = 0#u64)
    (hd24 : ∀ v ∈ Z.V, NamesDA .vcpu v (capA st s x) → DeadA st OS .vcpu r v → L.mem s (wa v 24#u64) = 0#u64)
    (hrt : ∀ q ∈ Rp, NamesDA .reply q (capA st s x) → DeadA st OS .reply r q →
      ∀ y, σ.kheap (specPtr q) = some (.reply y) → y.replyTcb = none) :
    DeadExtA st { Z with G := G' } OS Rp stack r σ' := by
  refine DeadExtA.ofA HS tw (fun v hvm hd => ?_) (fun q hq hd => ?_) (fun i p e hd => ?_) (fun t htm hd => ?_) vw
    (fun v hvm hd => ?_) (fun q hq hd => ?_)
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.vcpu v hvm h
    · exact hv v hvm n hd
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.reply q hq h
    · exact hr q hq n hd
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.asid i p e h
    · exact ha i p e n hd
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.tvcpu t htm h
    · exact ht t htm n hd
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.vcDeadRun v hvm h
    · exact hd24 v hvm n hd
  · rcases DeadA.of_emptyA hcap hd with h | n
    · exact o.replyTcb q hq h
    · exact hrt q hq n hd

/-! ## TCB zombies have no VCPU -/

/-- Swap and emptying: a zombie cap after was a cap before. -/
theorem zombieNoVcpu_keepA (o : ZombieTcbNoVcpuA st OS s) (zt : ZombieTcbTA st H OS s)
    (tw : ∀ t ∈ H.tcbs, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (src : ∀ u ∈ OS, ∀ p n, capA st r u = .Zombie p capability.ZOMBIE_TCB n →
      ∃ z ∈ OS, capA st s z = .Zombie p capability.ZOMBIE_TCB n) :
    ZombieTcbNoVcpuA st OS r := fun u hu p n e => by
  obtain ⟨z, hz, ez⟩ := src u hu p n e
  exact (tw p (zt z hz p n ez)).trans (o z hz p n ez)

/-- The zombie write at `x`: a new TCB zombie replaces a TCB zombie of the same TCB or a thread with no VCPU. -/
theorem zombieNoVcpu_zombieA {x q zt n : U64} (o : ZombieTcbNoVcpuA st OS s) (ztb : ZombieTcbTA st H OS r)
    (tw : ∀ t ∈ H.tcbs, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64)) (hx : x ∈ OS)
    (new : capA st r x = .Zombie q zt n) (hcap : ∀ y ∈ OS, y ≠ x → capA st r y = capA st s y)
    (old : zt = capability.ZOMBIE_TCB → L.mem s (wa q 3664#u64) = 0#u64) :
    ZombieTcbNoVcpuA st OS r := fun u hu p k e => by
  refine (tw p (ztb u hu p k e)).trans ?_
  by_cases ex : u = x
  · subst ex
    rw [new] at e
    injection e with e1 e2 e3
    subst e1
    exact old e2
  · rw [hcap u hu ex] at e
    exact o u hu p k e

end

/-! ## The TCB fields -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {s r : S} {a : A} {σ : State Unit} {m : McState}

/-- The VCPU `RUN_CALLER` words are kept by a write into the slot words (`SlotApA.vc`). -/
theorem vcRunW_keptA (J : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    ∀ v ∈ Z.V, L.mem r (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv =>
  w.mem_eq (vcAl24A (J.ap.vcAl v hv)) (fun hp => hp.elim (J.ap.vc v hv _ (Or.inr rfl)).2
    (fun hp => (J.ap.vc v hv _ (Or.inr rfl)).1 hp.1))

/-- The TCB fields from 224 are kept by a write into the slot words. -/
theorem tcbFld_keptA (J : JEntTA st AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    ∀ t ∈ H.tcbs, ∀ K : U64, 224 ≤ K.val → K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem r (wa t K) = L.mem s (wa t K) := by
  have wA := writesIn_alA w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw J.ent.os hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J.ent.bxi) wA hB
  exact fun t ht K h0 hK h8 => fld t ht K h0 (by omega) h8

end

end

end Fl4ProofsA64.P3
