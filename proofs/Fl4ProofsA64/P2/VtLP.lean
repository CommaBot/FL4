/-
# P2 (AArch64 vm timer, line P2-A64VT gen 5): **the VM-timer run as an `E2E.LocalPath` under `ownV`**

`localvm.handle_vm_timer_irq_local` (`vtiBody`, tree `vtiP`, `P2/VtMv.lean`) for the map `OwnMapV.ownV K`, the value
classes `OwnMap.cls` / `OwnMap.ko` of the base layout, user memory `K.user`, `Pre = VtEntA` (`P2/VtEnt.lean`),
`ReadSet = VxRS`, `WriteSet = VxWS`, `DecSet = VmDS` (`update_timestamp`'s two node words), `Acc = (· = true)`:

* `vt_rdTm`: the earliest armed thread's `TmWords` are `VxRS` words (no `IrqOk` needed: `tmw_ownC`);
* **`vt_dec`**: a declined run is the same run on `guard st VxRS VmDS` (`vtimer_decG`, `P2/VtTd.lean`: the head's
  early reads by `vxa_rd0`, `IrqRd` by `vt_rd` once `current_vm_ok` passed, `fire_ok` by `fire_rdGV`);
* `vt_within`, `vt_alt`, `vt_dec_alt`, `vt_readOnce` (`once_of_within`: `VxRS` has no user word), `vt_pathObl`
  (`acc` = `vt_acc`, `move` = `vt_move` / `dec_alt`), `vt_pathSide` (`user_free` from `hEU` / `hlk` and
  `vx_sets_wr`), as P2-A64V's `vxa_withinG` … `vxa_localPathG`;
* **`vt_localPathG`**: the VM-timer run as an `E2E.LocalPath` for `ownV`, **no [W] premise**.

Premises of `vt_localPathG`: **[P]** `hub` (`VtEntA.hub`: the current thread has no bound VCPU, FL4 PR #134),
**[P]** `MasksWr`, **[P]** `hlk` (the locks survive an aligned user write); **[J]** `VtEntA`'s `sl` / `ly` / `aff` /
`iqV` / `nfar` and `VrePre`'s (`VBase`'s fields, `ntw`), `RegionOKV` / `UserOKV` / `VxLay`, `hmA` (`ko`'s memory
agrees with the entry state on every TCB's `AFFINITY`), `hEU` (`VtEntA` survives an aligned user write, as
`vre_localPathG`'s); `hNt` (P1's notifications typed in `H`); `P0.ArchTotal`.
-/
import Fl4ProofsA64.P2.VtMv
import Fl4ProofsA64.P2.VtTd
import Fl4ProofsA64.P2.VreLP
import Fl4ProofsA64.P2.VexitAObl
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV stepOKV_of_stepOK rpermV_of_own wpermV_of_own)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) {irq n : U64} {pl : localtimer.TimerIrqPlan}

/-- **The earliest armed thread's `TmWords` are `VxRS` words** (module docstring). -/
theorem vt_rdTm (hK : RegionOKV K) {s : S} (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64) {w : U64} (ha : Aligned w)
    (hw : TmWords st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)) w) : VxRS (st := st) K Locks s w := by
  have hp := tmw_ownC hK.base E.bxi E.sl E.ly hne hw (lk := Locks s)
  have hu := tmw_nuC E.bxi E.sl E.ly hne hw
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk E.bxi) E.bxi.1.choose_spec.choose_spec.cur hne
  rcases hw with ⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
  · exact vt_tcbR hK E q1 (by omega) (by omega) (by omega) hp
  · exact vt_tcbR hK E q1 (by omega) (by omega) (by omega) hp
  · exact ⟨ha, hu, rpermV_of_own (vt_ntNs hK E hne hb (by simp [layout.ntfn.TAIL_STATE])) hp⟩
  · exact ⟨ha, hu, rpermV_of_own (vt_ntNs hK E hne hb (by simp [layout.ntfn.BOUND_TCB])) hp⟩

/-- **A declined VM-timer run under `ownV`** is the same run on `guard st VxRS VmDS` (module docstring). -/
theorem vt_dec (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hNt : ∀ q ∈ Nt, H q = some .ntfn) {s : S} {a : A}
    {r : Bool × S × A} (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (h : localvm.handle_vm_timer_irq_local st ar s a irq pl n = ok r) (hr : r.1 ≠ true) :
    localvm.handle_vm_timer_irq_local (guard st (VxRS (st := st) K Locks s) (VmDS (st := st) s)) ar s a irq pl n =
      ok r := by
  obtain ⟨b, s', a'⟩ := r
  obtain rfl : b = false := by simpa using hr
  have B := E.toVBase
  have rD : VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) :=
    B.rdKs hK (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
  exact vtimer_decG (gS := guard st (VxRS (st := st) K Locks s) (VmDS (st := st) s))
    (R := VxRS (st := st) K Locks s) (W := VmDS (st := st) s) ar hA E.bxi
    (vxa_rd0 hK B (fun h0 => absurd rfl h0)) (E.rdBn hK)
    (fun hok w ha hw => vt_rd hK E hok ha hw)
    (fun hb i hi => vt_iq E hb hi)
    (fun hne w ha hw => vt_rdTm hK E hne ha hw)
    (fun s1 tip k1 c1 m1 etip esp ct now => fire_rdGV (W := VmDS (st := st) s)
      hK.base E.bxi E.sl E.ly.ntw (lk := Locks s)
      (fun w hp ha hr ht => vt_rpV hK B hp ha hr ht) rD hNt k1 c1 m1 etip esp ct now)
    (fun n' hbn hn => E.rdNq hK hbn hn)
    (Or.inl rfl) (Or.inr rfl) h

/-! ### The assembly (P2-A64V's `vxa_withinG` … `vxa_localPathG` for the VM-timer body) -/

/-- **Every entry run reads only `VxRS` words**: accepted by `vt_acc`, declined by `vt_dec`. -/
theorem vt_within (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hNt : ∀ q ∈ Nt, H q = some .ntfn) {s : S}
    (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s) {a : A} {r : Bool × S × A}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq pl n = ok r) :
    (r.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vtiP irq pl n) s a) ∨
    (r.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vtiP irq pl n) s a) := by
  by_cases hb : r.1 = true
  · obtain ⟨b, s', a'⟩ := r
    obtain rfl : b = true := hb
    have hg := vt_acc (Locks := Locks) ar hA hK hNt E h
    rw [vti_eq] at hg
    exact Or.inl ⟨rfl, (interp_guard _ s a _ hg).2⟩
  · have hg := vt_dec (Locks := Locks) ar hA hK hNt E h hb
    rw [vti_eq] at hg
    exact Or.inr ⟨hb, (interp_guard _ s a r hg).2⟩

theorem vt_alignedD {s : S} (B : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {x : U64}
    (h : VxWS (st := st) K Locks s x ∨ VmDS (st := st) s x) : Aligned x := by
  rcases h with h | rfl | rfl
  · exact h.1
  · exact nodeAt_aligned B.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  · exact nodeAt_aligned B.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])

/-- **An alternative's run answers as the entry's, with the same accesses** (`interp_agr`). -/
theorem vt_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64) {s s' : S}
    (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
    (Al : Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) s s')
    {a : A} {r' : Bool × S × A} (h' : localvm.handle_vm_timer_irq_local st ar s' a irq pl n = ok r') :
    (r'.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vtiP irq pl n) s' a) ∨
    (r'.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vtiP irq pl n) s' a) := by
  have G : Agr st (VxRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  obtain ⟨r0, h0, -⟩ := spec_ex_fd (P0.localvm.handle_vm_timer_irq_local.p0 st ar s a irq pl n L.total hA)
  have e0 := h0
  rw [vti_eq] at h0 h'
  have same : ∀ {W : U64 → Prop}, (∀ b, W b → Aligned b) →
      Within st ar (VxRS (st := st) K Locks s) W (vtiP irq pl n) s a →
      r'.1 = r0.1 ∧ Within st ar (VxRS (st := st) K Locks s) W (vtiP irq pl n) s' a := by
    intro W hWa hW
    obtain ⟨y', hy, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1) hWa _ (vti_noZero irq pl n) s s' a r0 G hW h0
    rw [hy] at h'
    exact ⟨by rw [← ok_inj_ff h'], hW'⟩
  rcases vt_within (Locks := Locks) ar hA hK hNt E e0 with ⟨hb, hW⟩ | ⟨hb, hW⟩
  · obtain ⟨e, hW'⟩ := same (fun _ hq => hq.1) hW
    exact Or.inl ⟨e.trans hb, hW'⟩
  · obtain ⟨e, hW'⟩ := same (fun b hq => vt_alignedD (Locks := Locks) E.toVBase (Or.inr hq)) hW
    exact Or.inr ⟨fun h1 => hb (e ▸ h1), hW'⟩

/-- A write of this core's timestamp word passes `ownV`'s per-write check. -/
theorem vt_stepOKD (hK : RegionOKV K) (hU : UserOKV K) {s : S} (B : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (m0 : U64 → U64) {x : S} {b v : U64} (hb : VmDS (st := st) s b) :
    StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s)
      (L.mem x) (L.mem (L.wr x b v)) := by
  have hr : region K.toKLayout b = .node (L.cpu s) := by
    rcases hb with rfl | rfl
    · exact B.nodeReg _ (by simp [layout.node.CUR_TIME])
    · exact B.nodeReg _ (by simp [layout.node.CONSUMED])
  exact stepOKV_of_stepOK hK (stepOK_node hK.base hU.base B.lay.base (vt_alignedD (Locks := Locks) B (Or.inr hb)) hr)

/-- **`PathObl.dec_alt` of the VM-timer run.** -/
theorem vt_dec_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64) :
    ∀ s a r, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s →
      localvm.handle_vm_timer_irq_local st ar s a irq pl n = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
          s s' →
        localvm.handle_vm_timer_irq_local st ar s' a irq pl n = ok r' →
        ¬ (r'.1 = true) ∧
        localvm.handle_vm_timer_irq_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a irq pl n = ok r' ∧
        localvm.handle_vm_timer_irq_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
          (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a irq pl n =
          ok r' := by
  intro s a r E h hr s' r' Al h'
  have hz := vti_noZero irq pl n
  have G : Agr st (VxRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  rcases vt_within (Locks := Locks) ar hA hK hNt E h with ⟨hb, -⟩ | ⟨-, hW⟩
  · exact absurd hb hr
  have h0 := h
  rw [vti_eq] at h0
  obtain ⟨y', hy, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1)
    (fun b hq => vt_alignedD (Locks := Locks) E.toVBase (Or.inr hq)) _ hz s s' a r G hW h0
  have h'' := h'
  rw [vti_eq, hy] at h''
  have hna : ¬ (r'.1 = true) := by rw [(ok_inj_ff h'').symm]; exact hr
  rw [vti_eq] at h'
  refine ⟨hna, ?_, ?_⟩
  · rw [vti_eq]
    exact interp_guard_of _ hz s' a r' (Within.mono (fun _ _ => trivial) (fun _ h => h) _ s' a hW') h'
  · rw [vti_eq]
    exact interp_mguard_of (W := VmDS (st := st) s) (fun x b v hb => vt_stepOKD hK hU E.toVBase m0 hb) _ hz s' a
      r' hW' h'

/-- **`ReadOnce` of the VM-timer run**: every run from an alternative reads only `VxRS` words, none a user word. -/
theorem vt_readOnce (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64) :
    E2E.ReadOnce st ar (vtiP irq pl n) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      (VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq) (VxRS (st := st) K Locks) := by
  intro s s' a r E Al h
  have h' : localvm.handle_vm_timer_irq_local st ar s' a irq pl n = ok r := by rw [vti_eq]; exact h
  rcases vt_alt ar hmk hA hK hNt m0 E Al h' with ⟨-, hW⟩ | ⟨-, hW⟩ <;>
    exact once_of_within (User := (· ∈ K.user)) (fun q hq => hq.2.1) _ (vti_noZero irq pl n) ∅ ∅ s' a r hW h

/-- **`PathObl` of the VM-timer run** (no [W]: `acc` by `vt_acc`, `move` by `vt_move`). -/
theorem vt_pathObl (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64)
    (hmA : ∀ s, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)) :
    PathObl st (fun m s a => localvm.handle_vm_timer_irq_local m ar s a irq pl n) (fun b => b = true) (ownV K)
      (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks
      (VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) where
  acc := fun s a r E h hb => by
    obtain ⟨b, s', a'⟩ := r
    obtain rfl : b = true := hb
    exact vt_acc ar hA hK hNt E h
  dec_alt := vt_dec_alt ar hmk hA hK hU hNt m0
  read_own := fun _ _ _ h _ => h.2.2
  write_own := by
    rintro s x E (h | h) hu
    · exact h.2.resolve_left hu
    · have hr : region K.toKLayout x = .node (L.cpu s) := by
        rcases h with rfl | rfl
        · exact E.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])
        · exact E.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])
      refine wpermV_of_own (E.toVBase.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) ?_
      show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
      simp only [own, hr]; rfl
  aligned := fun s x E h => vt_alignedD E.toVBase h
  move := by
    intro s a r E h
    by_cases hb : r.1 = true
    · obtain ⟨b, s', a'⟩ := r
      obtain rfl : b = true := hb
      exact vt_move ar hA hK hU hNt E (hmA s E) h
    · exact (vt_dec_alt ar hmk hA hK hU hNt m0 s a r E h hb s r (Alt.refl s) h).2.2

/-- **`PathSide` of the VM-timer run**, `user_free` from `hEU` [J] and `hlk` [P]. -/
theorem vt_pathSide (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hLay : VxLay K) (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64)
    (hEU : ∀ s b v, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    PathSide st (fun m s a => localvm.handle_vm_timer_irq_local m ar s a irq pl n) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks (VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) where
  read_aligned := by
    intro s s' a r E Al h'
    change localvm.handle_vm_timer_irq_local st ar s' a irq pl n = ok r at h'
    show localvm.handle_vm_timer_irq_local _ ar s' a irq pl n = ok r
    have h1 := h'
    rw [vti_eq] at h1 ⊢
    rcases vt_alt ar hmk hA hK hNt m0 E Al h' with ⟨-, hW⟩ | ⟨-, hW⟩ <;>
      exact interp_guard_of _ (vti_noZero irq pl n) s' a r
        (Within.mono (fun _ hq => hq.1) (fun _ _ => trivial) _ s' a hW) h1
  rs_aligned := fun _ _ _ h => h.1
  ko_aligned := fun x hx => vm_ko_aligned hK.base hLay.base m0 x hx
  user_free := fun s b v E hb hba => by
    have hl := hlk s b v hb hba
    obtain ⟨e1, e2, e3⟩ := vx_sets_wr (st := st) (Locks := Locks) hK hU hb hba v hl
    exact ⟨hEU s b v E hb hba, hl, e1, e2, e3⟩

/-- **The VM-timer run as an `E2E.LocalPath` for `ownV`** (module docstring: no [W]; [P] `hub`, `hmk`, `hlk`). -/
def vt_localPathG (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hLay : VxLay K) (hNt : ∀ q ∈ Nt, H q = some .ntfn) (m0 : U64 → U64) (irq : U64)
    (pl : localtimer.TimerIrqPlan) (n : U64)
    (hmA : ∀ s, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (hEU : ∀ s b v, VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := vtiBody S irq pl n
  p := vtiP irq pl n
  Acc := fun b => b = true
  Locks := Locks
  Pre := VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq
  RS := VxRS (st := st) K Locks
  WS := VxWS (st := st) K Locks
  DS := VmDS (st := st)
  isProg := IsProg.on (vti_isProg S irq pl n) ar st _
  obl := vt_pathObl ar hmk hA hK hU hNt m0 hmA
  side := vt_pathSide ar hmk hA hK hU hLay hNt m0 hEU hlk
  once := vt_readOnce ar hmk hA hK hNt m0
  total := fun s a => by
    obtain ⟨r, e, -⟩ := spec_ex_fd (P0.localvm.handle_vm_timer_irq_local.p0 st ar s a irq pl n L.total hA)
    exact ⟨r, e⟩
  masks := hmk

end

end Fl4ProofsA64.P2.PathObl
