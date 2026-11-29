/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): the exit path's sets and entry facts, under rules 7 and 8

For `localvm.handle_arm_vcpu_run_exit_local` (fl4-sync's `local_arm_vcpu_run_exit`, `vc = cur_vcpu(s)` = the
current thread's `RUN_VCPU`, the lock of `vc` held) over `OwnMapV.ownV` (`P2/OwnMapVcpu.lean`):

* `VxRS K Locks s` / `VxWS K Locks s`: the maximal read / write sets (aligned kernel words `ownV` lets this core
  and its locks read at `s`; aligned words that are user memory or that it lets them write); the exit's
  `complete_run` writes the VMM's run frame (user words) and reads the guest's registers (rule 8, `lock vc`);
* `VmDS` (`P2/VmPre.lean`): a declined run writes `update_timestamp`'s two node words;
* `VxLay K` [J]: `VmLayA` of the base layout, plus: VCPU words are neither kernel globals (`vks`) nor user
  memory (`vuser`), VCPUs are aligned (`vA`), and an SC's `REFILL_MAX` and `CORE` are aligned words of its region
  (`scmax`);
* `VBase` (shared with the entry path) / `VxPre` (extends it): x86_64 `VmBase`'s entry facts as A64 `VmPre` has them (`bxi`, `kb`, `nc`, `hT`, `curAff`, `csc`,
  `hSc`, `cscCore`, `tmc`), and for the VCPU: `vcg` [P] (fl4-sync passes `vc = run_vcpu(cur_thread)`), `lkv` [P]
  (fl4-sync's `vcpu_locks(vc)` holds `vc`'s lock), `vcK` [J] (a thread's non-zero `RUN_VCPU` is a VCPU of the
  layout: `decode_run` sets it under the lock, `complete_run` and the VCPU's finalise clear it), `vof` (the
  layout's `vcpuOf` agrees with memory, `OwnMapV.VcpuOfOK`);
* **`vxa_rd0`**: `XRd0 (VxRS K Locks s) vc s`; **`vxa_rd1`**: after the entry's `update_timestamp`,
  `XRd1 (VxRS K Locks s) (L.cscW s) X1` (`P2/VexitAWalk.lean`'s read requirements);
* `vxa_read_own`, `vxa_write_own`, `vxa_aligned`.

Premises: `VxLay` [J], `RegionOKV` [J] (hypothesis), `VxPre`'s fields (x86_64 `VmBase` tags for the shared
ones: `csc` (P1's `DecPre.csc`), `hSc` / `cscCore` / `tmc` [J]; `vcg` / `lkv` [P], `vcK` [J], `vof` [J]).
-/
import Fl4ProofsA64.P2.VexitAWalk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld RegionOK GateField TimerField GField tcbOwner)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special GuestW GuestOff guestOwner VcpuOfOK
  rpermV_of_own wpermV_of_own ownV_guest)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The exit path's layout facts** [J] (module docstring). -/
structure VxLay (K : KLayoutV) : Prop where
  base : VmLayA K.toKLayout
  vks : ∀ v b, InVcpu K v b → ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 256)
  scmax : ∀ c z, K.heap c = some (.sc z) → Aligned (maxA c) ∧ region K.toKLayout (maxA c) = .sc c ∧
    (maxA c).val ≠ c.val + 16 ∧ Aligned (fld c 16#u64)
  vA : ∀ v ∈ K.vcpus, Aligned v
  vuser : ∀ v b, InVcpu K v b → b ∉ K.user

/-- What an accepted exit may read (maximal, rules 7 and 8). -/
def VxRS (K : KLayoutV) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ x ∉ K.user ∧ RPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x

/-- What an accepted exit may write (maximal, rules 7 and 8). -/
def VxWS (K : KLayoutV) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ (x ∈ K.user ∨ WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x)

variable (st) in
/-- **The shared entry facts of the `ARMVCPURun` paths** (x86_64 `VmBase`'s, as A64 `VmPre` has them). -/
structure VBase (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (s : S) : Prop where
  bxi : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s
  lay : VxLay K
  kb : K.ksb = L.ksb s
  nc : (L.cpu s).val < K.ncores
  hT : ∀ t ∈ T, K.heap t = some .tcb
  curAff : L.mem s (affA (L.curW s)) = L.cpu s
  /-- P1's `DecPre.csc`: the current SC is active. -/
  csc : L.cscW s ∈ Ac
  /-- [J] (x86_64 `VmBase.hSc`) the layout's heap types P1's SCs, with their sizes. -/
  hSc : ∀ c ∈ Scs, K.heap c = some (.sc (Z c))
  /-- [J] (x86_64 `VmBase.cscCore`) the current SC's `CORE` is this core. -/
  cscCore : L.mem s (scCoreA (L.cscW s)) = L.cpu s
  /-- [J] (x86_64 `VmBase.tmc`) the earliest timer is armed, in this core's tree. -/
  tmc : L.mem s (tmA (L := L) s) ≠ 0#u64 → L.mem s (tdA (L.mem s (tmA (L := L) s))) ≠ 0#u64 ∧
    OwnMap.treeCore (L.mem s (thA (L.mem s (tmA (L := L) s)))) = L.cpu s
variable (st) in
/-- **The exit path's entry facts** (module docstring). -/
structure VxPre (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (vc : U64) (s : S) : Prop
    extends VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [P] fl4-sync's `local_arm_vcpu_run_exit` passes `vc = localvm::cur_vcpu(s)`, the current thread's
  `RUN_VCPU`. -/
  vcg : vc = L.mem s (runVcpuA (L.curW s))
  /-- [P] it runs the body under `vcpu_locks(vc)`: `vc`'s lock is held. -/
  lkv : vc ≠ 0#u64 → Locks s vc
  /-- [J] a thread's non-zero `RUN_VCPU` is a VCPU of the layout (`decode_run` sets it with `vc`'s lock held;
  `complete_run` and `vcpu::finalise` clear it). -/
  vcK : vc ≠ 0#u64 → vc ∈ K.vcpus
  /-- [J] the layout's gate-only record of the `VCPU` words agrees with memory. -/
  vof : VcpuOfOK K (L.mem s)

variable {A : Type} {ar : machine.Arch A}
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

theorem scCore_fld (c : U64) : scCoreA c = fld c 16#u64 := by
  unfold scCoreA fld layout.sc.CORE; rfl

variable (s) in
/-- **A state that kept what the exit's post-timestamp reads see**: kernel base and core, every aligned word
outside this core's node and the current thread, this core's node words but the two timestamp words, and the
current thread's words at offsets from 552 (past the register block). -/
structure XKeep (X1 : S) : Prop where
  ksb : L.ksb X1 = L.ksb s
  cpu : L.cpu X1 = L.cpu s
  far : ∀ b, Aligned b → region K.toKLayout b ≠ .node (L.cpu s) → region K.toKLayout b ≠ .tcb (L.curW s) →
    L.mem X1 b = L.mem s b
  node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.CUR_TIME.val →
    o.val ≠ layout.node.CONSUMED.val → L.mem X1 (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o)
  ctw : ∀ off : U64, 552 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
    L.mem X1 (fld (L.curW s) off) = L.mem s (fld (L.curW s) off)

theorem XKeep.nodeAt {X1 : S} (h : XKeep (st := st) (K := K) s X1) (o : U64) :
    L.nodeAt X1 (L.cpu X1) o = L.nodeAt s (L.cpu s) o := by
  rw [h.cpu, nodeAt_of_ksb h.ksb]

section rd
variable (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
include P

theorem VBase.np : NodePlaced st T s (L.cpu s) := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := P.bxi
  exact hSQ.nodes _ hSQ.cur

theorem VBase.cT : L.curW s ∈ T := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := P.bxi
  exact hSQ.curT

theorem VBase.nodeReg (o : U64) (ho : o.val < 4288) :
    region K.toKLayout (L.nodeAt s (L.cpu s) o) = .node (L.cpu s) := by
  have hv := nodeAt_val P.np ho
  refine P.lay.base.node _ _ ⟨P.nc, ?_, ?_⟩ <;> rw [hv, P.kb] <;> unfold LawfulStore.nodeBase <;> omega

include hK

/-- A word of no VCPU and no rule-8 offset is not special. -/
theorem VBase.nsp {b : U64} (h1 : region K.toKLayout b ≠ .none)
    (h2 : ∀ t, region K.toKLayout b = .tcb t → ¬ GuestOff (b.val - t.val)) : ¬ Special K b := by
  rintro (⟨v, hv⟩ | ⟨t, hr, -, ho⟩)
  · exact h1 (hK.none v b hv)
  · exact h2 t hr ho

/-- An `own`-readable word off the special words is in `VxRS`. -/
theorem VBase.rdOwn {b : U64} (ha : Aligned b) (hu : b ∉ K.user) (hs : ¬ Special K b)
    (hp : RPerm (own K.toKLayout) (L.cpu s) (Locks s) (L.mem s) b) : VxRS (st := st) K Locks s b :=
  ⟨ha, hu, rpermV_of_own hs hp⟩

theorem VBase.notUser {b : U64} (h : region K.toKLayout b ≠ .none) : b ∉ K.user :=
  fun hu => h (P.lay.base.user b hu).1

theorem VBase.rdNode (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    VxRS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) := by
  have hr := P.nodeReg o ho
  refine P.rdOwn hK (nodeAt_aligned P.np ho h8) (P.notUser hK (by rw [hr]; simp)) (P.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e))
    (Or.inl ?_)
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
  simp only [own, hr]; rfl

theorem VBase.rdKs {o : U64} (ho : o.val < 256) (h8 : o.val % 8 = 0) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.ksb s) o) := by
  obtain ⟨k8, kf⟩ := P.lay.base.ksf
  rw [P.kb] at k8 kf
  have hv : (core.num.U64.wrapping_add (L.ksb s) o).val = (L.ksb s).val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have ha : Aligned (core.num.U64.wrapping_add (L.ksb s) o) := by unfold Aligned; omega
  have hr : region K.toKLayout (core.num.U64.wrapping_add (L.ksb s) o) = .none :=
    P.lay.base.ks _ ha (by rw [hv, P.kb]; omega) (by rw [hv, P.kb]; omega)
  have hs : ¬ Special K (core.num.U64.wrapping_add (L.ksb s) o) := by
    rintro (⟨v, hv'⟩ | ⟨t, hr', -⟩)
    · exact P.lay.vks v _ hv' ⟨by rw [hv, P.kb]; omega, by rw [hv, P.kb]; omega⟩
    · rw [hr] at hr'; cases hr'
  refine P.rdOwn hK ha (fun hu => (P.lay.base.user _ hu).2 ⟨by rw [hv, P.kb]; omega, by rw [hv, P.kb]; omega⟩)
    hs (Or.inr ?_)
  show own K.toKLayout (L.mem s) _ = .gate
  simp only [own, hr]

/-- A word of a TCB at an offset outside the register block: readable when `own` lets it be (a bound guest's
`STATE`, rule 8, is the gate's). -/
theorem VBase.ownTcb {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (m : U64 → U64) : own K.toKLayout m (fld t off) = tcbOwner m t off.val := by
  have hv : (fld t off).val - t.val = off.val := by
    unfold fld; rw [tcb_wadd_val (P.lay.base.tcbA t ht) h2]; omega
  simp only [own, P.lay.base.tcbw t ht off h1 h2, hv]

theorem VBase.rdTcb {t off : U64} (ht : K.heap t = some .tcb) (h1 : 552 ≤ off.val) (h2 : off.val < 4096)
    (h8 : off.val % 8 = 0) (hp : RPerm (own K.toKLayout) (L.cpu s) (Locks s) (L.mem s) (fld t off))
    (hfp : ¬ OwnMapV.FpOff off.val) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add t off) := by
  have hta := P.lay.base.tcbA t ht
  have hr : region K.toKLayout (fld t off) = .tcb t := P.lay.base.tcbw t ht off (by omega) h2
  have hv : (fld t off).val - t.val = off.val := by unfold fld; rw [tcb_wadd_val hta h2]; omega
  have ha : Aligned (core.num.U64.wrapping_add t off) := field_aligned hta h2 h8
  by_cases hs : Special K (fld t off)
  · rcases hs with ⟨v, hv'⟩ | ⟨t', hr', hvc, ho⟩
    · rw [hK.none v _ hv'] at hr; cases hr
    · rw [hr] at hr'
      cases hr'
      have h33 : (fld t off).val - t.val = 3328 := by
        rcases ho with (ho | ho) | ho
        · rw [hv] at ho; omega
        · rw [hv] at ho; exact absurd ho hfp
        · exact ho
      refine ⟨ha, P.notUser hK (b := fld t off) (by rw [hr]; simp), Or.inr ?_⟩
      show ownV K (L.mem s) (fld t off) = .gate
      rw [ownV_guest hK hr hvc ho, h33]
      simp [guestOwner]
  · exact P.rdOwn hK ha (P.notUser hK (b := fld t off) (by rw [hr]; simp)) hs hp

/-- A TCB's gate field. -/
theorem VBase.rdGate {t off : U64} (ht : K.heap t = some .tcb) (h1 : 552 ≤ off.val) (h2 : off.val < 4096)
    (h8 : off.val % 8 = 0) (hg : GateField off.val) : VxRS (st := st) K Locks s (core.num.U64.wrapping_add t off) := by
  refine P.rdTcb hK ht h1 h2 h8 (Or.inr ?_) (by unfold OwnMapV.FpOff; unfold GateField at hg; omega)
  show own K.toKLayout (L.mem s) (fld t off) = .gate
  rw [P.ownTcb hK ht (by omega) h2]
  simp only [tcbOwner, if_pos hg]

/-- A home field of a TCB homed on this core. -/
theorem VBase.rdHome {t off : U64} (ht : K.heap t = some .tcb) (haff : L.mem s (affA t) = L.cpu s)
    (h1 : 552 ≤ off.val) (h2 : off.val < 4096) (h8 : off.val % 8 = 0) (hg : ¬ GateField off.val)
    (htm : ¬ TimerField off.val) (hG : ¬ GField off.val) (hfp : ¬ OwnMapV.FpOff off.val) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add t off) := by
  refine P.rdTcb hK ht h1 h2 h8 (Or.inl ?_) hfp
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) (fld t off))
  rw [P.ownTcb hK ht (by omega) h2]
  simp only [tcbOwner, if_neg hg, if_neg htm, if_neg hG]
  exact haff

/-- A word of an SC region whose `CORE` is this core. -/
theorem VBase.rdSc {c b : U64} (hc : L.mem s (fld c 16#u64) = L.cpu s) (ha : Aligned b)
    (hr : region K.toKLayout b = .sc c) : VxRS (st := st) K Locks s b := by
  refine P.rdOwn hK ha (P.notUser hK (by rw [hr]; simp)) (P.nsp hK (by rw [hr]; simp)
    (fun t e => by rw [hr] at e; cases e)) ?_
  by_cases h16 : b.val = c.val + 16
  · right; show own K.toKLayout (L.mem s) b = .gate; simp only [own, hr, if_pos h16]
  · left; show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) b); simp only [own, hr, if_neg h16]; exact hc

/-- A bound SC of a thread of `T` homed here: its `CORE` is this core and it is a typed SC. -/
theorem VBase.boundSc {t : U64} (htT : t ∈ T) (haff : L.mem s (affA t) = L.cpu s)
    (hne : L.mem s (scA t) ≠ 0#u64) :
    L.mem s (scA t) ∈ Scs ∧ L.mem s (fld (L.mem s (scA t)) 16#u64) = L.cpu s := by
  obtain ⟨⟨Q, Rq, hq⟩, hb, ⟨-, -, hX⟩, -⟩ := P.bxi
  refine ⟨(hX.bound _ htT hne).1, ?_⟩
  rw [← scCore_fld, hX.aff _ htT hne, haff]

/-- An SC's `REFILL_MAX`, for an SC whose `CORE` is this core. -/
theorem VBase.rdMax {c : U64} (hc : c ∈ Scs) (hcore : L.mem s (fld c 16#u64) = L.cpu s) :
    VxRS (st := st) K Locks s (maxA c) := by
  obtain ⟨ha, hr, -, -⟩ := P.lay.scmax c (Z c) (P.hSc c hc)
  exact P.rdSc hK hcore ha hr

/-- An SC's `CORE` word (gate-owned). -/
theorem VBase.rdCore {c : U64} (hc : c ∈ Scs) : VxRS (st := st) K Locks s (scCoreA c) := by
  obtain ⟨-, hr, -, ha16⟩ := P.lay.scmax c (Z c) (P.hSc c hc)
  obtain ⟨h16, h16v⟩ := hK.base.scw c _ hr
  rw [scCore_fld]
  refine P.rdOwn hK ha16 (P.notUser hK (by rw [h16]; simp))
    (P.nsp hK (by rw [h16]; simp) (fun t e => by rw [h16] at e; cases e)) (Or.inr ?_)
  show own K.toKLayout (L.mem s) _ = .gate
  simp only [own, h16, if_pos h16v]

/-- An SC of `Scs` that is active and whose `CORE` is this core: its refill-head words are readable aligned words
of its region. -/
theorem VBase.scHead {c : U64} (hc : c ∈ Scs) (ha : L.rmax s c ≠ 0#u64)
    (hcore : L.mem s (fld c 16#u64) = L.cpu s) :
    RdHead (L := L) (VxRS (st := st) K Locks s) s c ∧
      ∀ b, (b = headA c ∨ b = rtA c (L.rhead s c) ∨ b = raA c (L.rhead s c)) →
        Aligned b ∧ region K.toKLayout b = .sc c := by
  have hwf : RefillsWF st s c (Z c) := (P.bxi.2.2.2.2.all _ hc).1 ha
  have hA : ScAcc (fun b => Aligned b ∧ region K.toKLayout b = .sc c) (fun _ => True) c (Z c) :=
    ⟨fun b hb hi => ⟨hb, P.lay.base.scw c (Z c) (P.hSc c hc) b hi⟩, fun _ _ _ => trivial, trivial⟩
  obtain ⟨h1, h2, h3⟩ := hA.head (L := L) hwf
  refine ⟨⟨P.rdSc hK hcore h1.1 h1.2, P.rdSc hK hcore h2.1 h2.2, P.rdSc hK hcore h3.1 h3.2⟩, ?_⟩
  rintro b (rfl | rfl | rfl)
  exacts [h1, h2, h3]

/-- **The exit's entry-state reads are in `VxRS`.** -/
theorem vxa_rd0 (hvK : vc ≠ 0#u64 → vc ∈ K.vcpus) : XRd0 (st := st) (VxRS (st := st) K Locks s) vc s := by
  have ht := P.hT _ P.cT
  have haff := P.curAff
  have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
  refine
    { nd := fun o ho h8 => P.rdNode hK o ho h8
      ks := fun o ho h8 => P.rdKs hK ho h8
      sta := P.rdHome hK (off := layout.tcb.STATE) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      rv := P.rdHome hK (off := 3672#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      aff := P.rdGate hK (off := 3520#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      yt := P.rdHome hK (off := 3472#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      sc := P.rdGate hK (off := 3464#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      dom := P.rdGate hK (off := 3432#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])
      inq := P.rdHome hK (off := 3592#u64) ht haff (by simp) (by simp) (by simp)
        (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])
      smax := fun hne => by
        obtain ⟨h1, h2⟩ := P.boundSc hK P.cT haff hne
        exact P.rdMax hK h1 h2
      ccore := P.rdCore hK hcur
      vt := fun h0 => by
        have hv := hvK h0
        have e : core.num.U64.wrapping_add vc vcpu.TCB = vc := UScalar.eq_of_val_eq (by
          simp only [core.num.U64.wrapping_add_val_eq, Fl4ProofsA64.P0.Consts.vcpu.TCB.val_eq, U64.size_def,
            U64.numBits]; scalar_tac)
        rw [e]
        exact ⟨P.lay.vA vc hv, P.lay.vuser vc vc (OwnMapV.vtcb_in hv), OwnMapV.rpermV_vtcb hK hv⟩ }

/-- `update_timestamp`'s state keeps every aligned word outside this core's node. -/
theorem VBase.utFar (n : U64) {b : U64} (ha : Aligned b) (hr : region K.toKLayout b ≠ .node (L.cpu s)) :
    L.mem (utW (L := L) s n) b = L.mem s b := by
  refine utW_mem P.np n ha (fun e => hr ?_) (fun e => hr ?_)
  · rw [e]; exact P.nodeReg _ (by simp [layout.node.CUR_TIME])
  · rw [e]; exact P.nodeReg _ (by simp [layout.node.CONSUMED])

/-- ... and this core's node words other than the two timestamp words. -/
theorem VBase.utKeep (n : U64) {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0)
    (h1 : o.val ≠ layout.node.CUR_TIME.val) (h2 : o.val ≠ layout.node.CONSUMED.val) :
    L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) o) =
      L.mem s (L.nodeAt s (L.cpu s) o) := by
  rw [ut_nodeAt]
  have hN := P.np
  refine utW_mem hN n (nodeAt_aligned hN ho h8) (fun e => h1 ?_) (fun e => h2 ?_)
  · have e' := congrArg UScalar.val e
    unfold ctA at e'
    rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CUR_TIME])] at e'
    omega
  · have e' := congrArg UScalar.val e
    unfold cnA at e'
    rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.CONSUMED])] at e'
    omega

/-- A refill head readable at `s` is readable at a state that kept the far words. -/
theorem VBase.keepHead {X1 : S} (hk : XKeep (st := st) (K := K) s X1) {c : U64}
    (h : RdHead (L := L) (VxRS (st := st) K Locks s) s c ∧
      ∀ b, (b = headA c ∨ b = rtA c (L.rhead s c) ∨ b = raA c (L.rhead s c)) →
        Aligned b ∧ region K.toKLayout b = .sc c) :
    RdHead (L := L) (VxRS (st := st) K Locks s) X1 c := by
  obtain ⟨hR, hw⟩ := h
  obtain ⟨ha, hr⟩ := hw _ (Or.inl rfl)
  have e : L.rhead X1 c = L.rhead s c := by
    unfold LawfulStore.rhead
    exact hk.far _ ha (by rw [hr]; simp) (by rw [hr]; simp)
  unfold RdHead at *
  rw [e]; exact hR

/-- `update_timestamp`'s state keeps what the post-timestamp reads see. -/
theorem VBase.utKeepX (n : U64) : XKeep (st := st) (K := K) s (utW (L := L) s n) := by
  refine ⟨utW_ksb s n, utW_cpu s n, fun b ha hr _ => P.utFar hK n ha hr, fun o ho h8 h1 h2 => ?_,
    fun off h1 h2 h8 => ?_⟩
  · have e := P.utKeep hK n ho h8 h1 h2
    rwa [ut_nodeAt] at e
  · have ht := P.hT _ P.cT
    exact P.utFar hK n (field_aligned (P.lay.base.tcbA _ ht) h2 h8)
      (fun e => OwnMap.Region.noConfusion ((P.lay.base.tcbw _ ht off (by omega) h2).symm.trans e))

/-- **The exit's reads after the timestamp are in `VxRS`**, at any state that kept what they see. -/
theorem vxa_rd1K {X1 : S} (hk : XKeep (st := st) (K := K) s X1) :
    XRd1 (st := st) (VxRS (st := st) K Locks s) (L.cscW s) X1 := by
  obtain ⟨⟨Q, Rq, hq⟩, hb, ⟨-, -, hX⟩, -, hS⟩ := P.bxi
  have etm : L.mem X1 (tmA (L := L) X1) = L.mem s (tmA (L := L) s) := by
    show L.mem X1 (L.nodeAt X1 (L.cpu X1) _) = _
    rw [hk.nodeAt]
    exact hk.node _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem X1 (rhA (L := L) X1) = L.mem s (rhA (L := L) s) := by
    show L.mem X1 (L.nodeAt X1 (L.cpu X1) _) = _
    rw [hk.nodeAt]
    exact hk.node _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  refine
    { nd := fun o ho h8 => by rw [hk.nodeAt]; exact P.rdNode hK o ho h8
      td := ?_
      rs := ?_
      suf := ?_ }
  · intro h0
    rw [etm] at h0 ⊢
    have hT := (hX.tm.min _ hq.cur).resolve_left h0
    obtain ⟨hd, hc⟩ := P.tmc h0
    have ht := P.hT _ hT
    revert hd hc ht
    generalize L.mem s (tmA (L := L) s) = y
    intro hd hc ht
    refine P.rdTcb hK (off := 3528#u64) ht (by simp) (by simp) (by simp) (Or.inl ?_) (by simp [OwnMapV.FpOff])
    show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) (fld y 3528#u64))
    rw [P.ownTcb hK ht (by simp) (by simp)]
    have hd' : (L.mem s (fld y OwnMap.oTIMER_DEADLINE)).val ≠ 0 := by
      intro e; apply hd; apply UScalar.eq_of_val_eq
      show (L.mem s (fld y OwnMap.oTIMER_DEADLINE)).val = _
      simp [e]
    have hg : ¬ GateField (3528#u64 : U64).val := by simp [GateField]
    have htf : TimerField (3528#u64 : U64).val := by simp [TimerField]
    simp only [tcbOwner, if_neg hg, if_pos htf, OwnMap.tOwner, if_pos hd']
    exact hc
  · intro h0
    rw [erh] at h0 ⊢
    have hrel := hq.release _ hq.cur
    have hm : L.mem s (rhA (L := L) s) ∈ Rq (L.cpu s) := by
      have hd : L.mem s (rhA (L := L) s) = (Rq (L.cpu s)).headD 0#u64 := hrel.head
      revert hd
      cases Rq (L.cpu s) with
      | nil => exact fun hd => absurd hd h0
      | cons r rs => exact fun hd => by rw [hd]; simp
    have hT := hrel.mem _ hm
    have hin := hq.inR _ hq.cur _ hm
    have hfl := (hq.released _ hT).2 (by rw [hin]; exact hm)
    have hne := hb.r _ hT hfl
    have hsc := (hX.bound _ hT hne).1
    have hcore : L.mem s (fld (L.mem s (scA (L.mem s (rhA (L := L) s)))) 16#u64) = L.cpu s := by
      rw [← scCore_fld, hX.aff _ hT hne, hin]
    have ht := P.hT _ hT
    have esc : L.mem X1 (scA (L.mem s (rhA (L := L) s))) = L.mem s (scA (L.mem s (rhA (L := L) s))) := by
      by_cases hc : L.mem s (rhA (L := L) s) = L.curW s
      · rw [hc]; exact hk.ctw 3464#u64 (by simp) (by simp) (by simp)
      · have hr := P.lay.base.tcbw _ ht 3464#u64 (by simp) (by simp)
        refine hk.far _ (field_aligned (P.lay.base.tcbA _ ht) (by simp) (by simp))
          (fun e => OwnMap.Region.noConfusion (hr.symm.trans e)) (fun e => hc ?_)
        have := hr.symm.trans e
        injection this
    rw [esc]
    exact ⟨P.rdGate hK (off := 3464#u64) ht (by simp) (by simp) (by simp) (by simp [GateField]),
      P.keepHead hK hk (P.scHead hK hsc ((hS.act _ hsc).1 (hb.sact _ hT (Or.inr (Or.inl hfl)) hne)) hcore)⟩
  · have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
    exact P.keepHead hK hk (P.scHead hK hcur ((P.bxi.2.2.2.2.act _ hcur).1 P.csc)
      (by rw [← scCore_fld]; exact P.cscCore))

/-- **The exit's reads after the entry's `update_timestamp` are in `VxRS`.** -/
theorem vxa_rd1 (hA : P0.ArchTotal ar) {a a1 : A} {X1 : S}
    (eu : sched.update_timestamp st ar s a = ok (X1, a1)) :
    L.cpu X1 = L.cpu s ∧ XRd1 (st := st) (VxRS (st := st) K Locks s) (L.cscW s) X1 := by
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  have eS := (Prod.mk.inj (ok_inj_ff eu)).1
  subst eS
  exact ⟨utW_cpu s n, vxa_rd1K hK P (P.utKeepX hK n)⟩

end rd

/-! ## `read_own`, `write_own`, `aligned` -/

theorem vxa_read_own : ∀ s x, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
    VxRS (st := st) K Locks s x → x ∉ K.user → RPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x :=
  fun _ _ _ h _ => h.2.2

/-- `write_own` for `VxWS` / `VmDS`: the timestamp words are this core's node words. -/
theorem vxa_write_own (hK : RegionOKV K) : ∀ s x, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
    (VxWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → x ∉ K.user →
    WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) x := by
  rintro s x P (h | h) hu
  · exact h.2.resolve_left hu
  · have k : ∀ o : U64, o.val < 4288 → WPerm (ownV K) (L.cpu s) (Locks s) (L.mem s) (L.nodeAt s (L.cpu s) o) := by
      intro o ho
      have hr := P.toVBase.nodeReg o ho
      refine wpermV_of_own (P.toVBase.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) ?_
      show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
      simp only [own, hr]; rfl
    rcases h with rfl | rfl
    · exact k _ (by simp [layout.node.CUR_TIME])
    · exact k _ (by simp [layout.node.CONSUMED])

theorem vxa_aligned : ∀ s x, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
    (VxWS (st := st) K Locks s x ∨ VmDS (st := st) s x) → Aligned x := by
  rintro s x P (h | h | h)
  · exact h.1
  · subst h; exact nodeAt_aligned P.toVBase.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  · subst h; exact nodeAt_aligned P.toVBase.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])

end

end Fl4ProofsA64.P2.PathObl
