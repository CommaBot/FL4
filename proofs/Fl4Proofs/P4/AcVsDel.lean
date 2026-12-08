/-
P4 (DESIGN.md §9), S4a, x86: **the ASID side of the arch finaliser keeps `Integrity` and `PasRefined`**: `setCurrentCr3`, `setVmRoot`,
`findVspaceForAsid` (a read), `deleteAsid`, `deleteAsidPool` (l4v `delete_asid_pas_refined`, `delete_asid_pool_pas_refined`).
`PIV.catch` (an exception handler keeps the triple when the body and the handler do) is the one new combinator.

No premises beyond the authority the arm itself needs (stated per theorem).
-/
import Fl4Proofs.P4.AcVsUnmap
import Fl4Proofs.P4.AcVsAsid
import Fl4Proofs.P4.AcUtIVE
import Fl4Proofs.P4.AcTcbSched
import Fl4Proofs.P4.AcScBase
import Fl4Proofs.P4.AcCsMon
import Fl4Proofs.P4.AcTcbFpu
import Fl4Proofs.P4.AcUtReset1
import Fl4Proofs.P4.AcFinInv

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem PIV.catch {ε α : Type} {m : NonDetE (State Z) ε α} {h : ε → SMonad Z α} (hm : PIVE aag m)
    (hh : ∀ e, PIV aag (h e)) : PIV aag (NonDetE.catch m h) := by
  intro σ hp x hx
  unfold NonDetE.catch at hx
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨I1, P1⟩ := hm σ hp (r, s1) h1
  cases r with
  | ok a =>
    have e := pure_mem h2
    rw [e]
    exact ⟨I1, P1⟩
  | error e =>
    obtain ⟨I2, P2⟩ := hh e s1 P1 x h2
    exact ⟨Integrity.trans I1 I2, P2⟩

theorem PIV.fail {α : Type} : PIV aag (NonDet.fail : SMonad Z α) := by
  intro σ hp x hx
  simp [NonDet.fail] at hx

theorem PIV.getAsidPool (ptr : ObjRef) : PIV aag (getAsidPool ptr : SMonad Z (AsidLowIndex → Option ObjRef)) := by
  unfold Fl4Spec.getAsidPool
  refine PIV.bind (PIV.getObject ptr) fun kobj => ?_
  cases kobj with
  | archObj a =>
    cases a with
    | asidPool pool => exact PIV.pure _
    | _ => exact PIV.fail
  | _ => exact PIV.fail

/-- `setCurrentCr3` changes only the CR3 register of the arch state. -/
theorem setCurrentCr3_piv (c : Cr3) : PIV aag (setCurrentCr3 c : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setCurrentCr3 at hx
  have e : x = ((), { σ with archState := { σ.archState with x64CurrentCr3 := c } }) := hx
  subst e
  exact ⟨{ obj := (Integrity.refl aag σ).obj, cdt := (Integrity.refl aag σ).cdt, irq := (Integrity.refl aag σ).irq,
           rq := (Integrity.refl aag σ).rq, relq := (Integrity.refl aag σ).relq, mem := (Integrity.refl aag σ).mem,
           dev := (Integrity.refl aag σ).dev, asids := (Integrity.refl aag σ).asids, hyp := (Integrity.refl aag σ).hyp,
           fpu := (Integrity.refl aag σ).fpu, io := (Integrity.refl aag σ).io },
    hp.of_same rfl rfl rfl rfl⟩

theorem findVspaceForAsid_pive (asid : Asid) : PIVE aag (findVspaceForAsid asid : NonDetE (State Z) LookupFailure ObjRef) := by
  unfold findVspaceForAsid
  dsimp only
  refine PIVE.bind (PIVE.liftE (PIV.assert _)) fun _ => PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ =>
    PIVE.bind (PIVE.returnOk _) fun poolPtr => ?_
  cases poolPtr with
  | some ptr =>
    exact PIVE.bind (PIVE.liftE (PIV.getAsidPool ptr)) fun pool => PIVE.bind (PIVE.returnOk _) fun pml4 => by
      cases pml4 with
      | some ptr => exact PIVE.returnOk _
      | none => exact PIVE.throwError _
  | none =>
    exact PIVE.bind (PIVE.throwError _) fun pool => PIVE.bind (PIVE.returnOk _) fun pml4 => by
      cases pml4 with
      | some ptr => exact PIVE.returnOk _
      | none => exact PIVE.throwError _

/-- **[H] the TLB / paging-cache maintenance operations keep what `Integrity` sees of the machine** (memory, devices, the FPU view): the
opaque `invalidateASIDImpl` & co. of the machine model, as `FpuBankP` states it for the FPU bank. A hardware assumption of the model; the three fields only say `readFpuStateVal` is kept (all else `machineOpLift` keeps by construction), so
they merge into the unified x86 hardware-model [P] class (next to `FpuBankP`) when the tops are wired. -/
class VsMachP : Prop where
  asid : ∀ v a, FpuKeeps (invalidateASIDImpl v a)
  single : ∀ v a, FpuKeeps (invalidateTranslationSingleASIDImpl v a)
  psc : ∀ v a, FpuKeeps (invalidateLocalPageStructureCacheASIDImpl v a)

theorem hwAsidInvalidate_piv [VsMachP] (asid : Asid) (vspace : ObjRef) :
    PIV aag (hwAsidInvalidate asid vspace : SMonad Z Unit) := by
  unfold hwAsidInvalidate invalidateASID
  exact PIV.doMachineOp (MKp.machineOpLift _ (VsMachP.asid _ _))

theorem getCap_piv (sl : CslotPtr) : PIV aag (getCap sl : SMonad Z Cap) :=
  PIV.ro fun s y hy => (getCap_memC hy).2

/-- `setVmRoot` of any thread: it reads the thread's root cap and the ASID table and writes CR3 only. -/
theorem setVmRoot_piv (tcb : ObjRef) : PIV aag (setVmRoot tcb : SMonad Z Unit) := by
  unfold setVmRoot
  refine PIV.bind (PIV.pure _) fun _ => PIV.bind (getCap_piv _) fun threadRoot => PIV.catch ?_ fun _ =>
    PIV.bind (PIV.gets _) fun _ => setCurrentCr3_piv _
  split
  · refine PIVE.bind (findVspaceForAsid_pive _) fun pml4' => PIVE.bind (PIVE.whenE _ fun _ => PIVE.throwError _) fun _ =>
      PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ => PIVE.whenE _ fun _ => PIVE.liftE (setCurrentCr3_piv _)
  · exact PIVE.throwError _

/-- **Clearing one entry of an ASID pool** (l4v `arch_troa_asidpool_clear`): the entry is cleared by a subject with `control` over the
VSpace it names, and the pool is in the ASID table. -/
theorem Integrity.of_poolClear (σ : State Z) {p : ObjRef} {pool : AsidLowIndex → Option ObjRef} (i : AsidLowIndex)
    (hk : σ.kheap p = some (.archObj (.asidPool pool)))
    (htab : ∃ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some p)
    (hctl : ∀ e, pool i = some e → aag.hasAuthTo {aag.subject} .control e) :
    Integrity aag σ (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      simp only [updHeap, Function.update_self]
      rw [hk]
      refine Relation.ReflTransGen.single (IntegrityAtomic.asidPool _ _ (fun j hne => ?_))
      by_cases hj : j = i
      · subst hj
        refine ⟨Function.update_self .., ?_⟩
        cases hpj : pool j with
        | none => rw [Function.update_self, hpj] at hne; exact absurd rfl hne
        | some e => exact ⟨e, rfl, hctl e hpj⟩
      · exact absurd (by simp [Function.update_of_ne hj]) hne
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun hn pool0 hy => ?_⟩
    by_cases hx : x = p
    · subst hx
      exact ⟨⟨Function.update pool i none, by simp [updHeap]⟩, fun pool' h hne => htab⟩
    · simp only [updHeap, Function.update_of_ne hx] at *
      exact ⟨⟨pool0, hy⟩, fun pool' h hne => by
        rw [hy] at h
        simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
        exact absurd h hne⟩
  hyp x := fun hn v hv => by
    by_cases hx : x = p
    · subst hx; simp [vcpuAt, hk] at hv
    · have e : vcpuAt (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) x = vcpuAt σ x := by
        simp [vcpuAt, updHeap, Function.update_of_ne hx]
      rw [e]; exact Or.inl hv
  fpu x := fun hn => by
    refine fpuOfState_congr ?_ rfl rfl
    by_cases hx : x = p
    · subst hx; simp [tcbOf, updHeap, hk]
    · rw [tcbOf_updHeap_ne σ _ hx]
  io p := Or.inl rfl

/-- `PasRefined` after clearing an ASID pool entry (`VsObjShrink`). -/
theorem PasRefined.of_poolClear {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {pool : AsidLowIndex → Option ObjRef}
    (i : AsidLowIndex) (hk : σ.kheap p = some (.archObj (.asidPool pool))) :
    PasRefined aag (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) := by
  refine PasRefined.of_vsObjShrink hp hk rfl rfl rfl rfl
    { vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
      table := fun q h => by simp [VsTable] at h
      frame := fun q n r h => by simp [VsFrame] at h
      poolEnt := fun r ⟨lo, h⟩ => by
        refine ⟨lo, ?_⟩
        by_cases hlo : lo = i
        · subst hlo; simp [Function.update_self, nativeAsidRoot] at h
        · simpa [Function.update_of_ne hlo] using h
      pool := fun f' f h1 h2 lo v hv => by
        simp only [KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h1 h2
        subst h1 h2
        by_cases hlo : lo = i
        · subst hlo; simp [Function.update_self] at hv
        · simpa [Function.update_of_ne hlo] using hv
      isPool := fun f' h => ⟨pool, rfl⟩ }

theorem getAsidPool_mem {σ : State Z} {ptr : ObjRef} {y : (AsidLowIndex → Option ObjRef) × State Z}
    (h : y ∈ ((getAsidPool ptr : SMonad Z (AsidLowIndex → Option ObjRef)) σ).1) :
    σ.kheap ptr = some (.archObj (.asidPool y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getAsidPool at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | asidPool pool =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- **`deleteAsid`** (l4v `delete_asid_pas_refined`): it clears the pool entry of an ASID whose root is `pml4`; the subject needs `control`
over the entry (`hctl`, for the native root `entry = pml4`: the label of the PML4 the subject's cap names). -/
theorem deleteAsid_piv [VsMachP] (asid : Asid) (pml4 : ObjRef)
    (hctl : ∀ e, asidEntryRoot e = pml4 → aag.hasAuthTo {aag.subject} .control e) :
    PIV aag (deleteAsid asid pml4 : SMonad Z Unit) := by
  intro σ hp x hx
  have triv : x = ((), σ) → Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  unfold deleteAsid at hx
  obtain ⟨⟨tab, s1⟩, h1, h2⟩ := bind_mem hx
  have e1 : (tab, s1) = (σ.archState.x64AsidTable, σ) := h1
  obtain ⟨htab0, hs1⟩ := Prod.mk.inj e1
  subst htab0
  subst s1
  dsimp only at h2
  cases hpp : σ.archState.x64AsidTable (asidHighBitsOf asid) with
  | none => rw [hpp] at h2; exact triv h2
  | some pp =>
    rw [hpp] at h2
    obtain ⟨⟨pool, s2⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨hkp, es2⟩ := getAsidPool_mem h3
    dsimp only at hkp es2 h4
    subst s2
    cases hpl : pool (asidLowBitsOf asid) with
    | none => rw [hpl] at h4; exact triv h4
    | some entry =>
      rw [hpl] at h4
      dsimp only at h4
      unfold NonDet.when at h4
      by_cases hc : asidEntryRoot entry = pml4
      · rw [if_pos hc] at h4
        have hctl' : ∀ e, pool (asidLowBitsOf asid) = some e → aag.hasAuthTo {aag.subject} .control e := fun e he => by
          rw [hpl] at he; cases he; exact hctl _ hc
        by_cases hnat : entry &&& 1 = 0
        · simp only [if_pos hnat] at h4
          obtain ⟨⟨u1, s3⟩, w1, w2⟩ := bind_mem h4
          obtain ⟨I, P⟩ := hwAsidInvalidate_piv asid pml4 σ hp _ w1
          unfold hwAsidInvalidate at w1
          obtain ⟨ms', e, -⟩ := doMachineOp_mem w1
          have e' : s3 = { σ with machineState := ms' } := e
          have hk3 : s3.kheap = σ.kheap := by rw [e']
          have ha3 : s3.archState.x64AsidTable = σ.archState.x64AsidTable := by rw [e']
          obtain ⟨⟨pool', s4⟩, w3, w4⟩ := bind_mem w2
          have e3 := pure_mem w3
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj e3
          subst hp1; subst s4
          obtain ⟨⟨u5, s5⟩, w5, w6⟩ := bind_mem w4
          unfold setAsidPool at w5
          obtain ⟨old, hold, e5⟩ := setObject_memC w5
          obtain ⟨hu5, hs5⟩ := Prod.mk.inj e5
          subst hs5
          have hk3' : s3.kheap pp = some (.archObj (.asidPool pool)) := by rw [hk3]; exact hkp
          have htab : ∃ a, s3.archState.x64AsidTable (asidHighBitsOf a) = some pp := ⟨asid, by rw [ha3]; exact hpp⟩
          have I2 := Integrity.of_poolClear (aag := aag) s3 (asidLowBitsOf asid) hk3' htab hctl'
          have P2 := PasRefined.of_poolClear P (asidLowBitsOf asid) hk3'
          obtain ⟨I3, P3⟩ := (PIV.bind (PIV.gets (fun s : State Z => s.curThread)) fun t => setVmRoot_piv t :
            PIV aag (do let t ← NonDet.gets (fun s : State Z => s.curThread); setVmRoot t)) _ P2 x (by simpa [if_pos hnat] using w6)
          exact ⟨Integrity.trans I (Integrity.trans I2 I3), P3⟩
        · simp only [if_neg hnat] at h4
          obtain ⟨⟨pool', s4⟩, w3, w4⟩ := bind_mem h4
          have e3 := pure_mem w3
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj e3
          subst hp1; subst s4
          obtain ⟨⟨u5, s5⟩, w5, w6⟩ := bind_mem w4
          unfold setAsidPool at w5
          obtain ⟨old, hold, e5⟩ := setObject_memC w5
          obtain ⟨hu5, hs5⟩ := Prod.mk.inj e5
          subst hs5
          have htab : ∃ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some pp := ⟨asid, hpp⟩
          have I2 := Integrity.of_poolClear (aag := aag) σ (asidLowBitsOf asid) hkp htab hctl'
          have P2 := PasRefined.of_poolClear hp (asidLowBitsOf asid) hkp
          have e6 := pure_mem (by simpa [if_neg hnat] using w6)
          rw [e6]
          exact ⟨I2, P2⟩
      · rw [if_neg hc] at h4
        exact triv h4

theorem PIV.mapMv {α β : Type} {f : α → SMonad Z β} (h : ∀ a, PIV aag (f a)) :
    ∀ l : List α, PIV aag (NonDet.mapM f l : SMonad Z (List β))
  | [] => by unfold NonDet.mapM; exact PIV.pure _
  | a :: l => by
    unfold NonDet.mapM
    exact PIV.bind (h a) fun _ => PIV.bind (PIV.mapMv h l) fun _ => PIV.pure _

theorem KH.mapM {α β : Type} {f : α → SMonad Z β} (h : ∀ a, KH (f a)) : ∀ l : List α, KH (NonDet.mapM f l : SMonad Z (List β))
  | [] => by unfold NonDet.mapM; exact KH.pure _
  | a :: l => by
    unfold NonDet.mapM
    exact KH.bind (h a) fun _ => KH.bind (KH.mapM h l) fun _ => KH.pure _

theorem KH.when_ (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : KH m) : KH (NonDet.when c m) := by
  unfold NonDet.when
  exact KH.ite c h (KH.pure _)

theorem hwAsidInvalidate_kh (asid : Asid) (vspace : ObjRef) : KH (hwAsidInvalidate asid vspace : SMonad Z Unit) := by
  unfold hwAsidInvalidate
  exact KH.doMachineOp _

/-- The reach shrinks along a step that keeps the heap and only removes ASID table entries. -/
theorem VsReach.of_tableLe {σ σ' : State Z} (hk : σ'.kheap = σ.kheap)
    (ht : ∀ hi p, σ'.archState.x64AsidTable hi = some p → σ.archState.x64AsidTable hi = some p) {q : ObjRef}
    (hr : VsReach σ' q) : VsReach σ q := by
  induction hr with
  | pool hi p f hp hf => exact .pool hi p f (ht _ _ hp) (by rw [hk] at hf; exact hf)
  | root pl r ko _ hk' hpe ih => exact .root pl r ko ih (by rw [hk] at hk'; exact hk') hpe
  | child q p ko _ hk' ht' ih => exact .child q p ko ih (by rw [hk] at hk'; exact hk') ht'

/-- `PasRefined` after removing ASID table entries (heap, CDT and IRQ nodes kept). -/
theorem PasRefined.of_tableLe {σ σ' : State Z} (hp : PasRefined aag σ) (hk : σ'.kheap = σ.kheap) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ht : ∀ h p, σ'.archState.x64AsidTable h = some p → σ.archState.x64AsidTable h = some p) : PasRefined aag σ' :=
  PasRefined.of_vsShrink hp (fun q ko hn => by rw [hk]) hc hi
    (fun q x hx => by
      obtain ⟨ko, hr, hq, hx'⟩ := hx
      exact ⟨ko, hr.of_tableLe hk ht, by rw [hk] at hq; exact hq, hx'⟩) ht
    (fun asid pp root f hf he => ⟨f, by rw [hk] at hf; exact hf, he⟩)

/-- **Changing the ASID table**, a subject with `control` over every ASID of a changed slot (l4v `integrity_asids`): the new
entries are old ones. -/
theorem Integrity.of_tableChange (σ : State Z) (T : AsidHighIndex → Option ObjRef)
    (hsub : ∀ h p, T h = some p → σ.archState.x64AsidTable h = some p)
    (hasAsid : ∀ a, a ≠ 0 → σ.archState.x64AsidTable (asidHighBitsOf a) ≠ T (asidHighBitsOf a) →
      aag.asidAbs a ∈ ({aag.subject} : Set L)) :
    Integrity aag σ { σ with archState := { σ.archState with x64AsidTable := T } } :=
  { obj := (Integrity.refl aag σ).obj, cdt := (Integrity.refl aag σ).cdt, irq := (Integrity.refl aag σ).irq,
    rq := (Integrity.refl aag σ).rq, relq := (Integrity.refl aag σ).relq, mem := (Integrity.refl aag σ).mem,
    dev := (Integrity.refl aag σ).dev, hyp := (Integrity.refl aag σ).hyp,
    fpu := (Integrity.refl aag σ).fpu, io := (Integrity.refl aag σ).io
    asids := fun x a => ⟨fun hne => ⟨fun y hy => absurd ((hsub _ y hy).trans hy.symm) hne,
        fun a' ha0 hh => hasAsid a' ha0 (by rw [hh]; exact hne)⟩,
      fun hn pool hy => ⟨⟨pool, hy⟩, fun pool' h hne => by
        have h' : σ.kheap x = some (.archObj (.asidPool pool')) := h
        rw [hy] at h'
        simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h'
        exact absurd h' hne⟩⟩ }

/-- **`deleteAsidPool`** (l4v `delete_asid_pool_pas_refined`): it clears the ASID table entry of a pool, the subject having `control`
over every ASID of that pool (an `asidPoolCap` it holds). -/
theorem deleteAsidPool_piv [VsMachP] (base : Asid) (ptr : ObjRef)
    (hasAsid : ∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a ∈ ({aag.subject} : Set L)) :
    PIV aag (deleteAsidPool base ptr : SMonad Z Unit) := by
  intro σ hp x hx
  have triv : x = ((), σ) → Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩
  unfold deleteAsidPool at hx
  obtain ⟨⟨u0, s1⟩, h0, h1⟩ := bind_mem hx
  obtain ⟨-, e0⟩ := h0
  obtain ⟨-, hs1⟩ := Prod.mk.inj e0
  subst s1
  obtain ⟨⟨tab, s2⟩, h2, h3⟩ := bind_mem h1
  have e2 : (tab, s2) = (σ.archState.x64AsidTable, σ) := h2
  obtain ⟨htab0, hs2⟩ := Prod.mk.inj e2
  subst htab0
  subst s2
  dsimp only at h3
  unfold NonDet.when at h3
  by_cases hc : σ.archState.x64AsidTable (asidHighBitsOf base) = some ptr
  · rw [if_pos hc] at h3
    obtain ⟨⟨pool, s3⟩, h4, h5⟩ := bind_mem h3
    obtain ⟨-, es3⟩ := getAsidPool_mem h4
    dsimp only at es3 h5
    subst s3
    obtain ⟨⟨l1, s4⟩, h6, h7⟩ := bind_mem h5
    generalize (uptoEnum (0 : Asid) (((1 : Asid) <<< asidLowBits) - 1)) = lst at h6
    have hw : ∀ offset : Asid, PIV aag (NonDet.when (nativeAsidRoot (pool (ucast asidLowLen offset)) ≠ none)
        (hwAsidInvalidate (base + offset) (the (nativeAsidRoot (pool (ucast asidLowLen offset)))) : SMonad Z Unit)) :=
      fun offset => PIV.when _ fun _ => hwAsidInvalidate_piv _ _
    have hwk : ∀ offset : Asid, KH (NonDet.when (nativeAsidRoot (pool (ucast asidLowLen offset)) ≠ none)
        (hwAsidInvalidate (base + offset) (the (nativeAsidRoot (pool (ucast asidLowLen offset)))) : SMonad Z Unit)) :=
      fun offset => KH.when_ _ (hwAsidInvalidate_kh _ _)
    obtain ⟨I1, P1⟩ := (PIV.mapMv hw lst) σ hp _ h6
    obtain ⟨hk4, ht4⟩ := (KH.mapM hwk lst) σ _ h6
    obtain ⟨⟨t', s5⟩, h8, h9⟩ := bind_mem h7
    have e8 := pure_mem h8
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj e8
    subst hp1; subst s5
    obtain ⟨⟨u9, s6⟩, h10, h11⟩ := bind_mem h9
    have e10 : (u9, s6) = ((), { s4 with archState := { s4.archState with
        x64AsidTable := Function.update σ.archState.x64AsidTable (asidHighBitsOf base) none } }) := h10
    obtain ⟨hu9, hs6⟩ := Prod.mk.inj e10
    subst s6
    have hsub : ∀ h p, (Function.update σ.archState.x64AsidTable (asidHighBitsOf base) none) h = some p →
        s4.archState.x64AsidTable h = some p := fun h p hh => by
      rw [ht4]
      by_cases hb : h = asidHighBitsOf base
      · subst hb; simp at hh
      · simpa [Function.update_of_ne hb] using hh
    have I2 := Integrity.of_tableChange (aag := aag) s4 _ hsub (fun a ha0 hne => by
      apply hasAsid a ha0
      by_contra hb
      apply hne
      rw [ht4]
      simp [Function.update_of_ne hb])
    have P2 : PasRefined aag { s4 with archState := { s4.archState with
        x64AsidTable := Function.update σ.archState.x64AsidTable (asidHighBitsOf base) none } } :=
      PasRefined.of_tableLe P1 rfl rfl rfl hsub
    obtain ⟨I3, P3⟩ := (PIV.bind (PIV.gets (fun s : State Z => s.curThread)) fun t => setVmRoot_piv t :
      PIV aag (do let t ← NonDet.gets (fun s : State Z => s.curThread); setVmRoot t)) _ P2 x h11
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩
  · rw [if_neg hc] at h3
    exact triv h3

end

end Fl4Proofs.P4
