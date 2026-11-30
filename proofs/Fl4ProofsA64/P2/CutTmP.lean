/-
# P2 (AArch64 integration, P2-A64X gen 21): **`TCB_SetTimer` and the timer interrupt at the joint cut** (`st_cutOKG`, `irq_cutOKG`)

The Architect's rulings of 05:59Z (route (b), step 2) and 07:17Z (option (a)): `CutOKG Ex` (`P2/E2EPCutVA.lean`) for
the two timer paths, with no new walk.

* Both paths read kernel-state globals of region `.none` at the **entry's** base `L.ksb s` (`CUR_DOMAIN`,
  `DOMAIN_TIME`; the interrupt also its IRQ state word `ks + 224 + 8 irq`, the kernel root `ks + 48` and the ASID
  table / pools). Their entry records carry no link `L.ksb s = K.ksb`, so `KsNoEA` (stated at `K.ksb`) is carried to
  the entry instead, as `TabNoEA` is: **`KsNoEAt Ex ksb`** (`KsNoEA` at a kernel-state base; `KsNoEA Ex K` is
  `KsNoEAt Ex K.ksb`, `ksNoEAt_of`) in the lifted entry condition: **`VQK`** = `VQ ∧ KsNoEAt` (SetTimer) and
  **`VQTK`** = `VQT ∧ KsNoEAt` (the interrupt, which also reads the ASID table: `TabNoEA`). Both are the epoch
  contract's `KsNoEA` / `TabNoEA` carried to the entry by `L.ksb s = K.ksb` (step 3). No existing `StEnt` / `IrqEnt`
  statement changes.
* The accepted runs, `st_accE` / `irq_accE`: the rule-7 cut run (`set_timer_acc7` / `irq_acc7` with the fire case
  `irq_fw7P`, the bodies of `set_timer_avoidW7.acc` / `irq_avoidW7.acc` / `irq_fw7` stated pointwise) taken at the
  layout `KU K Ex` (the `Ex` words made user words, `P2/AvoidW7AVm.lean`, as the VM paths do): the entry records
  carry over (`StLay.kU`, `IrqLay.kU`, `StEntK.kU`, `IrqEntM.kU`, `RegionOK.kU`; an `Ex` word is region `.none` by
  `ExOKA`, and no global / ASID word the paths read is one by `KsNoEAt` / `TabNoEA`), and that layout's cut read
  set is the joint cut (`r7_kU`).
* The declines, `set_timer_decR` / `irq_decR` (`P2/AvDecTmA.lean`, the decline walks stated once over a read cut)
  at `NvP Ex` (`exOKA_rdCut`, the globals by `KsNoEAt`).
* **`st_cutOKG`** (`CutOKG Ex` at `VQK`), **`irq_cutOKG`** (at `VQTK`), and their PTE instances **`st_cutOKP`**,
  **`irq_cutOKP`** (`RegionOKP`, `KsNoEA`).

Premises: the paths' own and their `AvoidW7` / `AvDecA` ones (`VcNone` [J], SetTimer's `hTT` [J]), `VcUF` [J]
(`VcPremA.vqU`), `ExOKA Ex` [J] (PTE instance: `RegionOKP` [J], `KsNoEA` [J]) and, at the entry, `KsNoEAt` [J]
(SetTimer, interrupt) and `TabNoEA` [J] (interrupt): the epoch contract's, step 3. No [W]. New module; no existing
statement changes.
-/
import Fl4ProofsA64.P2.CutVmP
import Fl4ProofsA64.P2.AvoidW7Fire
import Fl4ProofsA64.P2.AvDecTmA
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKG)

noncomputable section
open Classical

/-- **`KsNoEAt`** [J] (module docstring; `KsNoEA` at a kernel-state base, the epoch contract's carried to an entry):
no word of the kernel-state globals `[ksb, ksb + 223488)` is an `Ex` word. -/
def KsNoEAt (Ex : U64 → Prop) (ksb : U64) : Prop :=
  ∀ o : U64, o.val < 223488 → ¬ Ex (core.num.U64.wrapping_add ksb o)

theorem ksNoEAt_of {Ex : U64 → Prop} {K : KLayout} (h : KsNoEA Ex K) : KsNoEAt Ex K.ksb := h

theorem ksNoEAt_bot (ksb : U64) : KsNoEAt (fun _ => False) ksb := fun _ _ => id

/-- `KsNoEAt` at a state's base is kept by a write (the base is fixed). -/
theorem ksNoEAt_wr {S : Type} {st : machine.Store S} [L : LawfulStore st] {Ex : U64 → Prop} {s : S} {b v : U64}
    (h : KsNoEAt Ex (L.ksb s)) : KsNoEAt Ex (L.ksb (L.wr s b v)) := by
  rw [L.ksb_wr]; exact h

section entry
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`TCB_SetTimer`'s entry condition at the joint cut**: `VcEnt`, `VcOut` and `KsNoEAt` at the entry state. -/
def VQK (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop)
    (P : E2E.LocalPath (own K) cls ko User) (s : P.S) : Prop :=
  E2EVA.VQ K Vc vcpuOf P s ∧ KsNoEAt Ex (P.L.ksb s)

/-- **The timer interrupt's entry condition at the joint cut**: `VQT` and `KsNoEAt` at the entry state. -/
def VQTK (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop)
    (P : E2E.LocalPath (own K) cls ko User) (s : P.S) : Prop :=
  VQT K Vc vcpuOf Ex P s ∧ KsNoEAt Ex (P.L.ksb s)

end entry

/-! ## The entry records at `KU K Ex` -/

section ku
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop} {s : S}

theorem _root_.Fl4ProofsA64.P2.OwnMap.RegionOK.kU (hK : RegionOK K) {U' : U64 → Prop} : RegionOK (KU K U') :=
  ⟨hK.tcb, hK.slot, hK.ntfn, hK.scw, hK.tcbOf, hK.slotOf, hK.ntfnOf⟩

/-- An `Ex` word is region `.none` (`ExOKA.reg`). -/
theorem ExOKA.none (hX : ExOKA Ex K) {b : U64} (hb : Ex b) : region K b = .none := by
  by_contra h
  exact hX.reg b h hb

theorem _root_.Fl4ProofsA64.P2.StLay.kU (hL : StLay K st T Scs Z s) (hX : ExOKA Ex K)
    (hk : KsNoEAt Ex (L.ksb s)) : StLay (KU K Ex) st T Scs Z s :=
  { hL with
    user := fun b hb => (ku_user.1 hb).elim (hL.user b) hX.none
    domU := ku_nu hL.domU (hk layout.ks.CUR_DOMAIN (by simp))
    dtmU := ku_nu hL.dtmU (hk layout.ks.DOMAIN_TIME (by simp)) }

theorem _root_.Fl4ProofsA64.P2.IrqLay.kU {irq : U64} (hY : IrqLay K st Nt irq s) (hk : KsNoEAt Ex (L.ksb s))
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) : IrqLay (KU K Ex) st Nt irq s :=
  { hY with
    iqU := fun hb i hi => ku_nu (hY.iqU hb i hi) (hk i (by have := state_off_valT hb hi; omega))
    krU := ku_nu hY.krU (by unfold krA; exact hk layout.ks.KERNEL_ROOT (by simp))
    tabU := fun hi hhi => ⟨ku_nu (hY.tabU hi hhi).1 (hT hi hhi).1,
      fun lo hlo hne => ku_nu ((hY.tabU hi hhi).2 lo hlo hne) ((hT hi hhi).2 lo hlo hne)⟩ }

theorem _root_.Fl4ProofsA64.P2.StEntK.kU {target : U64} {m : U64 → U64}
    (hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) (hX : ExOKA Ex K) (hk : KsNoEAt Ex (L.ksb s)) :
    StEntK (KU K Ex) st T Cs Ω H Sg Rp Scs Nt Z Ac target m s :=
  ⟨{ hE.ent with lay := hE.ent.lay.kU hX hk }, fun x ha hx => hE.mem x ha fun h => hx (ku_user.2 (Or.inl h))⟩

theorem _root_.Fl4ProofsA64.P2.IrqEntM.kU {irq : U64} {m : U64 → U64}
    (hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s) (hX : ExOKA Ex K) (hk : KsNoEAt Ex (L.ksb s))
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) : IrqEntM (KU K Ex) st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s :=
  ⟨{ hE.ent with lay := hE.ent.lay.kU hX hk, ly := hE.ent.ly.kU hk hT },
    fun x ha hx => hE.mem x ha fun h => hx (ku_user.2 (Or.inl h))⟩

/-- `KU K Ex`'s rule-7 cut of the maximal read set is `K`'s joint cut. -/
theorem r7_kU {lk : S → U64 → Prop} :
    rs7 Vc (rsW (KU K Ex) vcpuOf (MaxR (KU K Ex) st lk s)) = E2EVA.rsE (VEx K Vc vcpuOf Ex) (MaxR K st lk) s := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    refine ⟨⟨h1, h2, fun h => h3 (ku_user.2 (Or.inl h))⟩, fun h => ?_⟩
    rcases h with (h | h) | h
    · exact h5 h
    · exact h4 h
    · exact h3 (ku_user.2 (Or.inr h))
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨⟨h1, h2, fun h => ?_⟩, fun h => h4 (Or.inl (Or.inr h))⟩, fun h => h4 (Or.inl (Or.inl h))⟩
    rcases ku_user.1 h with h | h
    · exact h3 h
    · exact h4 (Or.inr h)

/-- `TabNoEA` at a state is kept by an aligned user write when its ASID-table words are aligned and no user words. -/
theorem tabNoEA_wrS (htab : ∀ hi : U64, hi.val < 128 → Aligned (atAF (L.ksb s) hi) ∧ atAF (L.ksb s) hi ∉ K.user)
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) {b v : U64} (hb : b ∈ K.user) (ha : Aligned b) :
    TabNoEA Ex (L.ksb (L.wr s b v)) (L.mem (L.wr s b v)) := by
  intro hi hhi
  have e : L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    rw [L.mem_wr _ _ _ _ ha (htab hi hhi).1,
      if_neg (fun (h : b = atAF (L.ksb s) hi) => (htab hi hhi).2 (h ▸ hb))]
  rw [L.ksb_wr, e]
  exact hT hi hhi

end ku

/-! ## `TCB_SetTimer` -/

section st
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {target : U64} {m : U64 → U64} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : I64)

/-- **An accepted `TCB_SetTimer` run on the joint cut sets** (`set_timer_acc7` at `KU K Ex`). -/
theorem st_accE (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hX : ExOKA Ex K) {s s' : S} {a a' : A}
    (hE : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hO : VcOut Vc (L.ksb s) (L.mem s)) (hk : KsNoEAt Ex (L.ksb s))
    (h : localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a')) :
    localtimer.handle_set_timer_local
      (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (MaxR K st lk) s) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a n
        target = ok (true, s', a') := by
  have k := set_timer_acc7 (K := KU K Ex) (lk := lk) ar n hA hVn (hE.kU hX hk) ⟨hQ.vof, hQ.ctub⟩ hO h
  rw [r7_kU] at k
  exact k

/-- **`CutOKG Ex` for `TCB_SetTimer` at `VQK`** (module docstring). Premises: `set_timer_avoidW7`'s and
`set_timer_avDecA`'s (`VcNone` [J], `hTT` [J]), `VcUF` [J], `ExOKA Ex` [J]; `KsNoEAt` [J] at the entry (in `VQK`).
No [W]. -/
theorem st_cutOKG (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ K.user → Aligned b →
      StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ K.user)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    (hvq : E2EVA.VcUF st K Vc vcpuOf (StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m)) (hX : ExOKA Ex K) :
    CutOKG Ex K Vc vcpuOf (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
      ar n hA hK hUO hm hEU hlk hNU)
      (VQK K Vc vcpuOf Ex (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
        ar n hA hK hUO hm hEU hlk hNU)) where
  ds := fun s x hp hq hx =>
    (set_timer_avoidW7 (Vc := Vc) (vcpuOf := vcpuOf) ar n hA hK hUO hm hEU hlk hNU hVn).ds s x hp hq.1.1 hx
  acc := fun s a r hp hq h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a') at h
    change localtimer.handle_set_timer_local
      (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (MaxR K st lk) s) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a n
        target = ok (true, s', a')
    exact st_accE ar n hA hVn hX (hp : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) hq.1.1 hq.1.2 hq.2 h
  dec := by
    intro s a r hp hq h hr s' r' hAlt h'
    change localtimer.handle_set_timer_local st ar s a n target = ok r at h
    change localtimer.handle_set_timer_local st ar s' a n target = ok r' at h'
    change localtimer.handle_set_timer_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      n target = ok r'
    rw [nvP_eq]
    have hQ : VcEnt K vcpuOf (L.mem s) (L.curW s) := hq.1.1
    have hk : KsNoEAt Ex (L.ksb s) := hq.2
    exact set_timer_decR ar n hA hK hUO hm hVn hTT (exOKA_rdCut hX)
      (hp : StEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac target m s) hQ.ctub hq.1.2 (fun o ho hn => ⟨hn, hk o ho⟩)
      hAlt h hr h'
  prog := IsProg.on (st_isProg S n target) _ _ _
  vqU := fun s b v hp hq hb ha =>
    ⟨hvq s b v hp hq.1.1 hq.1.2 hb ha, ksNoEAt_wr (st := st) (L := L) (hq.2 : KsNoEAt Ex (L.ksb s))⟩

/-- **`st_cutOKG` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `st_cutOKG`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem st_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp) (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout)
    (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout) (hUO : E2E.UserOK Kp.toKLayout) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, StEnt Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac target s → b ∈ Kp.user → Aligned b →
      StEnt Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac target (L.wr s b v))
    (hlk : ∀ s b v, b ∈ Kp.user → lk (L.wr s b v) = lk s)
    (hNU : ∀ s, StEnt Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac target s → ∀ o : U64, o.val < 4288 →
      L.nodeAt s (L.cpu s) o ∉ Kp.user)
    (hVn : VcNone Kp.toKLayout Kp.vcpus) (hTT : ∀ t, Kp.heap t = some .tcb → t ∈ T)
    (hvq : E2EVA.VcUF st Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (StEntK Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac target m)) :
    CutOKG (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
        ar n hA hK hUO hm hEU hlk hNU)
      (VQK Kp.toKLayout Kp.vcpus Kp.vcpuOf (· ∈ Kp.ptes)
        (set_timer_localPathG2 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
          (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (target := target) (m := m) (lk := lk)
          ar n hA hK hUO hm hEU hlk hNU)) :=
  st_cutOKG ar n hA hK hUO hm hEU hlk hNU hVn hTT hvq (exOKA_pte hKp hks)

end st

/-! ## The timer interrupt -/

section irq
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {irq : U64} {m : U64 → U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **An accepted timer-interrupt run on the joint cut sets** (`irq_acc7` with `irq_fw7P` at `KU K Ex`). -/
theorem irq_accE (hA : P0.ArchTotal ar) (hK : RegionOK K) (hVn : VcNone K Vc) (hPL : PlanLk lk pl)
    (hOL : ObjLay K H Rp) (hX : ExOKA Ex K) {s s' : S} {a a' : A}
    (hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s)
    (hUB : ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : SlotLay K st T s) (hRV : RunVcpuInv st T s) (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s))
    (hO : VcOut Vc (L.ksb s) (L.mem s)) (hT : TabNoEA Ex (L.ksb s) (L.mem s)) (hk : KsNoEAt Ex (L.ksb s))
    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a')) :
    localtimer.handle_timer_irq_local
      (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (MaxR K st lk) s) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq
        pl = ok (true, s', a') := by
  have hE' := hE.kU hX hk hT
  have hQ' : VcEnt (KU K Ex) vcpuOf (L.mem s) (L.curW s) := ⟨hQ.vof, hQ.ctub⟩
  have k := irq_acc7 (K := KU K Ex) (lk := lk) ar hA hK.kU hVn hE' hQ' hO
    (fun hf => irq_fw7P (K := KU K Ex) ar hA hK.kU hVn hPL hOL hE' hUB hSL hRV hQ' hO hf h) h
  rw [r7_kU] at k
  exact k

/-- **`CutOKG Ex` for the timer interrupt at `VQTK`** (module docstring). Premises: `irq_avoidW7G4`'s and
`irq_avDecA`'s (`VcNone` [J]), `VcUF` [J], `ExOKA Ex` [J]; `TabNoEA` [J] and `KsNoEAt` [J] at the entry (in `VQTK`).
No [W]. -/
theorem irq_cutOKG (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s)
    (hVn : VcNone K Vc)
    (hvq : E2EVA.VcUF st K Vc vcpuOf (IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m)) (hX : ExOKA Ex K) :
    CutOKG Ex K Vc vcpuOf (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
      ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe)
      (VQTK K Vc vcpuOf Ex (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
        ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe)) where
  ds := fun s x hp hq hx =>
    (irq_avoidW7G4 (Vc := Vc) (vcpuOf := vcpuOf) ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe hVn).ds
      s x hp hq.1.1.1 hx
  acc := fun s a r hp hq h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s', a') at h
    change localtimer.handle_timer_irq_local
      (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (MaxR K st lk) s) (wsW K Vc vcpuOf (MaxW K st lk s))) ar s a irq
        pl = ok (true, s', a')
    have hE : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s := hp
    exact irq_accE ar hA hK hVn hPL hOL hX hE (hUB s hE) (hSL s hE) (hRVe s hE) hq.1.1.1 hq.1.1.2 hq.1.2 hq.2 h
  dec := by
    intro s a r hp hq h hr s' r' hAlt h'
    change localtimer.handle_timer_irq_local st ar s a irq pl = ok r at h
    change localtimer.handle_timer_irq_local st ar s' a irq pl = ok r' at h'
    change localtimer.handle_timer_irq_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      irq pl = ok r'
    rw [nvP_eq]
    have hQ : VcEnt K vcpuOf (L.mem s) (L.curW s) := hq.1.1.1
    have hk : KsNoEAt Ex (L.ksb s) := hq.2
    exact irq_decR ar hA hK hm hVn (exOKA_rdCut hX) (hp : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s)
      hQ.ctub hq.1.1.2 (fun o ho hn => ⟨hn, hk o ho⟩) hAlt h hr h'
  prog := IsProg.on (irq_isProg S irq pl) _ _ _
  vqU := fun s b v hp hq hb ha => by
    have hY := (hp : IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s).ent.ly
    refine ⟨⟨hvq s b v hp hq.1.1.1 hq.1.1.2 hb ha,
      tabNoEA_wrS (fun hi hhi => ⟨(hY.tab hi hhi).1.1, (hY.tabU hi hhi).1⟩) hq.1.2 hb ha⟩,
      ksNoEAt_wr (st := st) (L := L) (hq.2 : KsNoEAt Ex (L.ksb s))⟩

/-- **`irq_cutOKG` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `irq_cutOKG`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem irq_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp) (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout)
    (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout) (hUO : E2E.UserOK Kp.toKLayout) (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ Kp.user → Aligned b →
      IrqEnt Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ Kp.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay Kp.toKLayout H Rp)
    (hUB : ∀ s, IrqEntM Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay Kp.toKLayout st T s)
    (hRVe : ∀ s, IrqEntM Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s)
    (hVn : VcNone Kp.toKLayout Kp.vcpus)
    (hvq : E2EVA.VcUF st Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (IrqEntM Kp.toKLayout st T Cs Ω H Sg Rp Scs Nt Z Ac irq m)) :
    CutOKG (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
        ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe)
      (VQTK Kp.toKLayout Kp.vcpus Kp.vcpuOf (· ∈ Kp.ptes)
        (irq_localPathG4 (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp)
          (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (irq := irq) (m := m) (pl := pl) (lk := lk)
          ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe)) :=
  irq_cutOKG ar hA hK hUO hm hEU hlk hPL hOL hUB hSL hRVe hVn hvq (exOKA_pte hKp hks)

end irq

end
end Fl4ProofsA64.P2.AvoidWA
