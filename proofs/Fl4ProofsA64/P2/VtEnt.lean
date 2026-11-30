/-
# P2 (AArch64 vm timer, line P2-A64VT gen 4): the VM-timer entry facts and its words under rules 7 and 8

`localvm.handle_vm_timer_irq_local` (fl4-sync's `local_vm_timer_irq`, entered from `fl4_entry_vcpu_run` with the
current thread `RUNNING_VM`) over `OwnMapV.ownV K`, with `arm_vm_entry_ready`'s sets `VxRS` / `VxWS`:

* `VtEntA`: `VrePre` (`VBase` + `ntw`) and
  - **[P] `hub`** (`CurUnbound K.vcpuOf (L.curW s)`, the shared `P2/CurUnbound.lean` definition): the current
    thread has no bound VCPU. On this `fl4_entry_vcpu_run` path it is the kernel fix of FL4 PR #134
    (`fl4_entry_vcpu_run` / `vcpu_run_exit` guard with `vcpu::bound == 0`; `decode_set_tcb` / `decode_run` keep
    `RUN_VCPU ≠ 0 → VCPU = 0`);
  - **[J] `sl`** (`StLay`, P2-A64T's layout facts of the timer paths), **[J] `ly`** (`IrqLayC`, `P2/VtOwn.lean`:
    the IRQ layout without `RUN_VCPU = 0`), **[J] `aff`** (p2j `AffSc`, as `irq_rd_own`'s `hAff`), **[J] `iqV`**
    (the IRQ's state word is in no VCPU; x86_64 `VtmEnt.iq`'s third clause: `IrqLayC.iq` only places it in
    region `.none`, where VCPU words lie too), **[J] `nfar`** (x86_64 `VexitEnt.nfar`: the bound notification's
    `TAIL_STATE` is outside P1's TCBs, nodes and SCs);
* `vt_tcbNs` / `vt_ctNs`: a TCB word outside rule 8's offsets, or any word of the unbound current thread, is not
  special (`ownV` is `own` there);
* **`vt_rd`** / **`vt_rdF`**: every word of `IrqRd` / `FireRd` is a `VxRS` word at an accepted run's entry
  (`irq_rd_ownC` / `fire_rd_ownC` with `rpermV_of_own`; the earliest armed thread's words by `VBase.rdTcb`, its
  `STATE` the gate's when it is a bound guest, rule 8);
* **`vt_wr`** / **`vt_wrF`**: every word of `IrqWr` / `FireWr` is a `VxWS` word (`irq_wr_own`, `ftree_own`,
  `fnt_ownC` with `wpermV_of_own`; the current thread's words by `hub`);
* `vt_iq`: the IRQ's state word is a `VxRS` word.

Premises: as listed (`hub` [P]; `sl`, `ly`, `aff`, `iqV`, `nfar` [J]) and `VrePre`'s. P1's `AsidOff` is not asked: the
AArch64 run declines the round-robin arms, the only ones that read the ASID table. No [W].
-/
import Fl4ProofsA64.P2.VreA
import Fl4ProofsA64.P2.VtFOwn
import Fl4ProofsA64.P2.CurUnbound
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special GuestOff rpermV_of_own wpermV_of_own)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The VM-timer path's entry facts** (module docstring). -/
structure VtEntA (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (irq : U64) (s : S) : Prop extends VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] the current thread has no bound VCPU (FL4 PR #134 on this `fl4_entry_vcpu_run` path). -/
  hub : CurUnbound K.vcpuOf (L.curW s)
  /-- [J] P2-A64T's timer-path layout facts. -/
  sl : StLay K.toKLayout st T Scs Z s
  /-- [J] the IRQ layout without `RUN_VCPU = 0` (`IrqLayC`). -/
  ly : IrqLayC K.toKLayout st Nt irq s
  /-- [J] p2j `AffSc`: a bound SC of a thread of `T` is on the thread's home core. -/
  aff : ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t)
  /-- [J] the IRQ's state word is in no VCPU (x86_64 `VtmEnt.iq`). -/
  iqV : irq.val < 5376 → ∀ i, interrupt.state_off irq = ok i →
    ¬ ∃ v, InVcpu K v (core.num.U64.wrapping_add (L.ksb s) i)
  /-- [J] (x86_64 `VexitEnt.nfar`) the bound notification's `TAIL_STATE` lies outside every TCB, node and SC of P1. -/
  nfar : L.mem s (boundA (L.curW s)) ≠ 0#u64 →
    VFar st T Cs Scs Z s (core.num.U64.wrapping_add (L.mem s (boundA (L.curW s))) layout.ntfn.TAIL_STATE)

variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {irq : U64} {s : S}

section words
variable (hK : RegionOKV K) (E : VtEntA st K T Cs Ω H Sg Rp Scs Nt Z Ac irq s)
include hK E

/-- A word of a TCB of `T` at an offset from 256: not special when the TCB is unbound or the offset is not rule 8's. -/
theorem vt_tcbNs {y k : U64} (hy : y ∈ T) (h1 : 256 ≤ k.val) (h2 : k.val < 4096)
    (h : K.vcpuOf y = 0#u64 ∨ ¬ GuestOff k.val) : ¬ Special K (core.num.U64.wrapping_add y k) := by
  have hr : region K.toKLayout (core.num.U64.wrapping_add y k) = .tcb y := E.sl.tcb y hy k h1 h2
  have e : (core.num.U64.wrapping_add y k).val - y.val = k.val := by
    rw [field_val (E.bxi.1.choose_spec.choose_spec.tcbs y hy) h2]; omega
  rintro (⟨v, hv⟩ | ⟨t, hr', hvc, ho⟩)
  · rw [hK.none v _ hv] at hr; cases hr
  · rw [hr] at hr'
    cases hr'
    rw [e] at ho
    rcases h with h | h
    · exact hvc h
    · exact h ho

/-- A word of the current thread at an offset from 256 is not special (`hub`). -/
theorem vt_ctNs {k : U64} (h1 : 256 ≤ k.val) (h2 : k.val < 4096) :
    ¬ Special K (core.num.U64.wrapping_add (L.curW s) k) :=
  vt_tcbNs hK E E.toVBase.cT h1 h2 (Or.inl E.hub)

/-- A word of a non-`.none`, non-TCB region is not special. -/
theorem vt_regNs {b : U64} (h1 : region K.toKLayout b ≠ .none) (h2 : ∀ t, region K.toKLayout b ≠ .tcb t) :
    ¬ Special K b :=
  E.toVBase.nsp hK h1 (fun t e => absurd e (h2 t))

/-- A word of a TCB of `T` at an offset from 1672 (past the FP/SIMD image), readable under `own`, is a `VxRS`
word. -/
theorem vt_tcbR {y k : U64} (hy : y ∈ T) (h1 : 1672 ≤ k.val) (h2 : k.val < 4096) (h8 : k.val % 8 = 0)
    (hp : RPerm (own K.toKLayout) (L.cpu s) (Locks s) (L.mem s) (core.num.U64.wrapping_add y k)) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add y k) :=
  E.toVBase.rdTcb hK (E.hT y hy) (by omega) h2 h8 hp (by unfold OwnMapV.FpOff; omega)

/-- A word of the earliest armed thread's bound notification is no special word. -/
theorem vt_ntNs (hne : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64)
    (hb : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64) {k : U64}
    (hk : k.val < 64) :
    ¬ Special K (core.num.U64.wrapping_add (L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))))
      k) := by
  obtain ⟨q1, -⟩ := tmin_facts (BXI.blk E.bxi) E.bxi.1.choose_spec.choose_spec.cur hne
  have hr := E.ly.ntw _ (E.bxi.2.2.1.2.2.bnd _ q1 hb) k hk
  exact vt_regNs hK E (by rw [hr]; simp) (fun t => by rw [hr]; simp)

/-- **Every word of `IrqRd` is a `VxRS` word** at an accepted run's entry (module docstring). -/
theorem vt_rd (hok : IrqOk st s) {w : U64} (ha : Aligned w) (h : IrqRd st Z s w) :
    VxRS (st := st) K Locks s w := by
  have hp := irq_rd_ownC hK.base E.bxi E.sl E.ly E.aff hok (lk := Locks s) h
  have hu := irq_rd_nuC E.bxi E.sl E.ly h
  have h0 := E.bxi.1.choose_spec.choose_spec
  have hcs : L.cscW s ∈ Scs := E.bxi.2.2.1.2.2.cur
  have own' : ¬ Special K w → VxRS (st := st) K Locks s w := fun hs => ⟨ha, hu, rpermV_of_own hs hp⟩
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, -, -, -, rfl⟩ | h | ⟨hne, rfl | h⟩ | ⟨hne, hw⟩ |
      ⟨k, hk, hk32, -, rfl⟩
  · exact own' (vt_regNs hK E (by rw [E.sl.nd o ho]; simp) (fun t => by rw [E.sl.nd o ho]; simp))
  · exact own' (vt_ctNs hK E h1 h2)
  · exact own' (vt_regNs hK E (by rw [E.sl.sc _ hcs w h]; simp) (fun t => by rw [E.sl.sc _ hcs w h]; simp))
  · obtain ⟨r1, -, -, -, -⟩ := rel_facts E.bxi hne
    exact vt_tcbR hK E r1 (k := 3464#u64) (by simp) (by simp) (by simp) hp
  · obtain ⟨-, -, -, r4, -⟩ := rel_facts E.bxi hne
    exact own' (vt_regNs hK E (by rw [E.sl.sc _ r4 w h]; simp) (fun t => by rw [E.sl.sc _ r4 w h]; simp))
  · obtain ⟨q1, -⟩ := tmin_facts (BXI.blk E.bxi) h0.cur hne
    rcases hw with ⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩ | ⟨hb, rfl | rfl⟩⟩
    · exact vt_tcbR hK E q1 (by omega) (by omega) (by omega) hp
    · exact vt_tcbR hK E q1 (by omega) (by omega) (by omega) hp
    · exact own' (vt_ntNs hK E hne hb (by simp [layout.ntfn.TAIL_STATE]))
    · exact own' (vt_ntNs hK E hne hb (by simp [layout.ntfn.BOUND_TCB]))
  · obtain ⟨p, hr, -, -⟩ := E.ly.cs k hk hk32
    exact own' (vt_regNs hK E (by rw [hr]; simp) (fun t => by rw [hr]; simp))

/-- **Every word of `FireRd` is a `VxRS` word** at an accepted fire-case run's entry (module docstring). -/
theorem vt_rdF (hok : IrqOk st s)
    (hTm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))
    {w : U64} (ha : Aligned w) (h : FireRd st T Z s w) : VxRS (st := st) K Locks s w := by
  have hp := fire_rd_ownC hK.base E.bxi E.sl E.ly E.aff hok hTm (lk := Locks s) h
  have hu := fire_rd_nuC E.bxi E.sl E.ly h
  rcases h with h | ⟨y, hy, -, k, h1, h2, h8, rfl⟩ | ⟨hne, hb, k, hk, -, rfl⟩
  · exact vt_rd hK E hok ha h
  · exact vt_tcbR hK E hy (by omega) (by omega) h8 hp
  · exact ⟨ha, hu, rpermV_of_own (vt_ntNs hK E hne hb hk) hp⟩

/-- **Every word of `IrqWr` is a `VxWS` word** at an accepted run's entry (module docstring). -/
theorem vt_wr (hok : IrqOk st s) {w : U64} (ha : Aligned w) (h : IrqWr st Z s w) :
    VxWS (st := st) K Locks s w := by
  have hp := irq_wr_own E.bxi E.sl hok (lk := Locks s) h
  have hcs : L.cscW s ∈ Scs := E.bxi.2.2.1.2.2.cur
  have hq := scq_of E.bxi.2.2.1.1 E.bxi.2.2.2.2 hcs
  have own' : ¬ Special K w → VxWS (st := st) K Locks s w := fun hs => ⟨ha, Or.inr (wpermV_of_own hs hp)⟩
  have scN : ∀ {b : U64}, InSC (L.cscW s) (Z (L.cscW s)) b → ¬ Special K b := fun hb =>
    vt_regNs hK E (by rw [E.sl.sc _ hcs _ hb]; simp) (fun t => by rw [E.sl.sc _ hcs _ hb]; simp)
  rcases h with ⟨o, ho, -, rfl⟩ | ⟨k, h1, h2, -, rfl⟩ | h | rfl | rfl | rfl | rfl
  · exact own' (vt_regNs hK E (by rw [E.sl.nd o ho]; simp) (fun t => by rw [E.sl.nd o ho]; simp))
  · exact own' (vt_ctNs hK E h1 (by omega))
  · exact own' (scN h.inSC)
  · exact own' (scN hq.2.2.1.1)
  · exact own' (vt_ctNs hK E (k := 3480#u64) (by simp) (by simp))
  · exact own' (vt_ctNs hK E (k := 3488#u64) (by simp) (by simp))
  · exact own' (vt_ctNs hK E (k := 3592#u64) (by simp) (by simp))

/-- **Every word of `FireWr` is a `VxWS` word** at an accepted fire-case run's entry (module docstring). -/
theorem vt_wrF (hok : IrqOk st s)
    (hTm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN)))
    {w : U64} (ha : Aligned w) (h : FireWr st T Z s w) : VxWS (st := st) K Locks s w := by
  have hT : TcbPlaced T := E.bxi.1.choose_spec.choose_spec.tcbs
  rcases h with h | ⟨y, hy, hA, k, h1, h2, h8, rfl⟩ | ⟨hne, hb, k, hk, -, h24, rfl⟩
  · exact vt_wr hK E hok ha h
  · exact ⟨ha, Or.inr (wpermV_of_own (vt_tcbNs hK E hy (by omega) (by omega)
      (Or.inr (by unfold GuestOff OwnMapV.FpOff; omega)))
      (held_core (ftree_own E.sl hT hy hA (by omega) (by omega) h8)))⟩
  · exact ⟨ha, Or.inr (wpermV_of_own (vt_ntNs hK E hne hb hk)
      (held_core (fnt_ownC hK.base E.bxi E.sl E.ly hne (hTm hne) hb hk h24)))⟩

omit hK in
/-- The IRQ's state word is a `VxRS` word. -/
theorem vt_iq (hb : irq.val < 5376) {i : U64} (hi : interrupt.state_off irq = ok i) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) i) := by
  obtain ⟨q1, q2⟩ := E.ly.iq hb i hi
  refine ⟨q1, E.ly.iqU hb i hi, rpermV_of_own ?_ (rperm_none q2 _)⟩
  rintro (hv | ⟨t, hr, -⟩)
  · exact E.iqV hb i hi hv
  · rw [q2] at hr; cases hr

end words

end

end Fl4ProofsA64.P2.PathObl
