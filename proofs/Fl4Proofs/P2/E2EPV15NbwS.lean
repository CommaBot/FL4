/-
# P2 (line P2-NBW, generation 4): the NBWait slot at `userV K`, its start fact and family

The NBWait summand of P2/E2EPV15Nbw's `serializable_fl4_V15_pmKADN_C`, as the I/O port slot of P2/E2EPVX4
(`ioSlotX`, `io_avoidPX_path`, `io_avoidPX`, `ioSlotPX`, `IoStartX`, `ioStartX_at`):

* **`NbwArg`** (the I/O port argument and the notification `n`), **`NbwPreX`** (`NbwPre` at `userV K`, `AffAg`, the
  caller's `Q`), **`NbwPremX`** (the record: `ul`, `ko`, `la` layout facts, `iw` (gen 5: proved, `nbwPre_wrL`), `qf` (gen 6: proved in `NbwPremX2.toX`), `kd` [P], as
  `IoPremX`), `NbwPremX.huf`;
* **`nbwSlotX`**: AccessNbwLP's `nbw_localPath` at `userV K` (`SlotU`; `NoVcpuRW` as `ioSlotX`);
* `NbwPre.toUserV` / `NbwPre.toUserP` (`ioPre_userV` / `ioPre_userP` on the `IoPre` field);
* **`nbw_avoidPX_path`** (the path reads no PTE word under `QPs`: `nbw_acc` at `userV K` and `userP K` joined on the
  guard, declines by `nbw_ra_decU` at `userP K`), `nbw_avoidPX`, **`nbwSlotPX`** (`PathsP`: lifted, restricted to
  `QPs` states, PTE-cut);
* (gen 5) **`nbwPre_wrL`**: `NbwPre` is kept by an aligned user-word write at a layout with `UserLayX`, given
  `KernDetS` of the locks (E2EPVX5's `ioPre_wrL` and `cap_wrL` / `lookup_slot_back` for the found slot);
* **`NbwPremX2`** (index convention `hQ`, `kd` [P]; gen 6: `qf` [J] replaced by `hQ` and derived in `.toX` as
  VX5's `IoPremX5.toX2`; gen 5: `iw` dropped, derived in `.toX` by `nbwPre_wrL` at `userV K =
  K.toKLayout` (`userV_empty`), the cores below 64 from the start state's core bound and `UserLayX.nc`; `.toX`
  from a bundle state and `vcpus = ∅`: `UserLayX.ofSlJAt`, `SlJAt.ioLayA`), **`NbwStart`** (the start fact: the record, a chain state with P1's `IoPre`, the inputs of
  SlJNbwPre's `nbwPre_of_slJAt` and the caller's `Q`, its core, locks and memory link, the armed program the cut of the
  slot's body there) and **`nbwStart_at`** (`StartAt` of `nbwSlotPX` at a chain layout with `EpochPteN`: `NbwPre` by
  `nbwPre_of_slJAt`, `QPs` by `qPs_of_convRN`);
* **`ExecCfg.nbw`**: the configuration (`NoV := False`: the plain body is armed, as io).

Premises: the start fact `NbwStart` [P] (glue, as `IoStartX`), with inside it the record's index convention `hQ`
(gen 6: `qf` [J] derived from it; gen 5: `iw` [J] discharged by `nbwPre_wrL`), `kd` [P] and fl4-sync's `local_nbwait` contract [P] (`nbwPre_of_slJAt`'s `hnt`, `nlk`, `slk`).
New module; no existing statement changed.
-/
import Fl4Proofs.P2.E2EPV15Nbw
import Fl4Proofs.P2.E2EPVX4
import Fl4Proofs.P2.AccessNbwLP
import Fl4Proofs.P2.SlJNbwPre
import Fl4Proofs.P2.ViewSafeNbw
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.E2EP
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1 Fl4Proofs.P2 Fl4Proofs.P2.PathObl Fl4Proofs.P2.OwnMapV
  Fl4Proofs.P2.OwnMapP
open Fl4Proofs.P2.E2EV
open Fl4Proofs.P2.OwnMap (KLayout region fld oAFFINITY InW)
open Fl4Proofs.P2.E2E (StartAt SP SerStep LocalPath tr masksOf)
open Fl4Proofs.P2.Serial (Owner Cfg Init ArmInv NoLoc RunAll Step PureGlue hwCfg NextH VEq Safe narrowSP)
open Fl4Proofs.P2.MmuAD (MmuAD)

noncomputable section
open Classical

/-- (P2-NBW gen 4) **The NBWait slot's argument**: the I/O port path's (syscall number, P1's sets, locks, `Q`) and
the notification `n` fl4-sync's `local_nbwait` found. -/
structure NbwArg (S : Type) : Type where
  io : IoArg S
  n : U64

section conv
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {Locks : S → U64 → Prop} {n : U64}

/-- `NbwPre` at `userV K` (`ioPre_userV` on the `IoPre` field; the regions and the heap are the layout's). -/
theorem NbwPre.toUserV {K : KLayoutV} (hK : RegionOKV K) (hks : VcpuKs K)
    (P : NbwPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwPre st (userV K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s :=
  { P with io := ioPre_userV hK hks P.io }

/-- `NbwPre` at `userP K` (`ioPre_userP` on the `IoPre` field). -/
theorem NbwPre.toUserP {K : KLayoutP} (hK : RegionOKP K) (hks : KsNoE (· ∈ K.ptes) K.toKLayoutV)
    (P : NbwPre st (userV K.toKLayoutV) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) :
    NbwPre st (userP K) T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s :=
  { P with io := ioPre_userP hK hks P.io }

end conv

section wrN
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Kl : KLayout} {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {n : U64}

/-- (P2-NBW gen 5) **`NbwPre` is kept by an aligned user-word write, at any layout with `UserLayX`** where the locks
are determined by the words off the user set (`KernDetS`): the `IoPre` field by E2EPVX5's `ioPre_wrL`; the
notification facts are layout facts or kept with the kernel base (`OutsideObjs.ksb`); the locks are the same
(`kd`); the `CAP` lookup at the written state is the one at `s` (`lookup_slot_back` with `cap_wrL` on the walk's
slots, as `ioPre_wrL`'s `fin`). This discharges the NBWait record's former `iw` [J]. -/
theorem nbwPre_wrL (U : UserLayX L Kl) (hCs : ∀ c ∈ Cs, c.val < 64) {s : S}
    (P : NbwPre st Kl Kl.heap.tcbs Cs Ω Kl.heap Sg Kl.heap.replies Kl.heap.scs Kl.heap.ntfns Kl.heap.scBits Ac Locks
      n s)
    (hkd : KernDetS (L := L) Kl.user Locks s) {b : U64} (hb : b ∈ Kl.user) (hba : Aligned b) (v : U64) :
    NbwPre st Kl Kl.heap.tcbs Cs Ω Kl.heap Sg Kl.heap.replies Kl.heap.scs Kl.heap.ntfns Kl.heap.scBits Ac Locks n
      (L.wr s b v) := by
  have hX := U.rx
  have ek : L.ksb (L.wr s b v) = L.ksb s := L.ksb_wr _ _ _
  have eL : Locks (L.wr s b v) = Locks s := hkd _ rfl (L.cpu_wr _ _ _) ek
    (fun x hx hxu => mem_wr_ne' hba hx (fun e => hxu (e ▸ hb)))
  have Gw : Ag st (NU Kl) s (L.wr s b v) := ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun x hx => wr_nu hba hb v hx⟩
  have ecur : L.curW (L.wr s b v) = L.curW s := by
    have hnd : NU Kl (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
      nu_of_region hX (nodeAt_aligned P.io.np (by rw [curth_val]; omega) (by rw [curth_val]))
        (by rw [hX.node _ _ (P.io.inNode _ (by rw [curth_val]; omega))]; intro h; cases h)
    show L.mem (L.wr s b v) (L.nodeAt (L.wr s b v) (L.cpu (L.wr s b v)) layout.node.CUR_THREAD) = _
    rw [Gw.node]; exact Gw.m _ hnd
  have hcS : L.curW s ∈ Kl.slots :=
    (P.io.lay.tslot _ (P.io.hT _ P.io.cT) _ _ (tcb_slot_ctable (L.curW s)) (by simp [layout.tcb.SLOT_CTABLE])).1
  have ecapR : L.mem (L.wr s b v) (regA (L.curW s) layout.reg.CAP) = L.mem s (regA (L.curW s) layout.reg.CAP) := by
    have hr := (P.io.reg (Locks := fun _ _ => True) (r := layout.reg.CAP) (by simp [layout.reg.CAP])).1
    exact wr_nu hba hb v ⟨hr.1, hr.2.1⟩
  obtain ⟨C, hroot, hcl, hsl⟩ := P.io.walk
  exact
  { io := ioPre_wrL U hCs P.io hb hba v
    nt := P.nt
    nreg := P.nreg
    h0 := P.h0
    nout := fun x hx ha => (P.nout x hx ha).ksb ek
    nlk := by rw [eL]; exact P.nlk
    slk := fun y hy => by
      rw [eL]
      rw [ecur, ecapR] at hy
      exact P.slk y (lookup_slot_back (tcb_slot_ctable (L.curW s)) (cap_wrL U.lp hb hba v hcS)
        (fun p r m z hC hm => cap_wrL U.lp hb hba v (hsl p r m z hC hm).1) hcl hroot hy) }

end wrN

section slot
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- (P2-NBW gen 4) **The NBWait path's `Pre`**: `NbwPre` at `userV K`, the map memory's `AFFINITY` agreement and the
caller's `Q` (`IoPreX` with `NbwPre`). -/
abbrev NbwPreX (i : NbwArg S) (K : KLayoutV) (m : U64 → U64) (s : S) : Prop :=
  NbwPre st (userV K) K.heap.tcbs i.io.Cs i.io.Ω K.heap i.io.Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits
      i.io.Ac i.io.Locks i.n s ∧ AffAg st K.toKLayout m s ∧ i.io.Q K m s

/-- (P2-NBW gen 4) **The NBWait record** (module docstring; `IoPremX`'s fields with `NbwPre`). -/
structure NbwPremX (i : NbwArg S) (K : KLayoutV) (m : U64 → U64) : Prop where
  ul : UserLayX L K.toKLayout
  ko : VcpuKsOff K
  la : IoLayA K.toKLayout
  /-- `NbwPre` survives a user / VCPU-data write at a `Pre` state (`IoPremX.iw` with the notification's facts,
  which no user word holds). -/
  iw : ∀ s b v, NbwPreX st i K m s → b ∈ (userV K).user → Aligned b →
    NbwPre st (userV K) K.heap.tcbs i.io.Cs i.io.Ω K.heap i.io.Sg K.heap.replies K.heap.scs K.heap.ntfns
      K.heap.scBits i.io.Ac i.io.Locks i.n (L.wr s b v)
  /-- The caller's `Q` survives such a write (`IoPremX.qf`; gen 6: derived in `NbwPremX2.toX` from `hQ`). -/
  qf : ∀ s b v, NbwPreX st i K m s → b ∈ (userV K).user → Aligned b → i.io.Q K m (L.wr s b v)
  /-- [P] at `Pre` states the locks are determined by the words off `(userV K).user` (`IoPremX.kd`). -/
  kd : ∀ s, NbwPreX st i K m s → KernDetS (L := L) (userV K).user i.io.Locks s

variable {st}

theorem NbwPremX.huf {i : NbwArg S} {K : KLayoutV} {m : U64 → U64} (hK : RegionOKV K) (hU : UserOKV K)
    (h : NbwPremX st i K m) : ∀ s b v, NbwPreX st i K m s → b ∈ (userV K).user → Aligned b →
      NbwPreX st i K m (L.wr s b v) ∧ i.io.Locks (L.wr s b v) = i.io.Locks s ∧
        IoRS (st := st) (userV K) i.io.Locks (L.wr s b v) = IoRS (st := st) (userV K) i.io.Locks s ∧
        IoWS (st := st) (userV K) i.io.Locks (L.wr s b v) = IoWS (st := st) (userV K) i.io.Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s := by
  intro s b v hP hb hba
  have hl := hlk_of_kernelDetU (P := NbwPreX st i K m) h.kd s b v hP hb hba
  have e := ioRWDS_wrVX hK hU h.ul h.ko hP.1.io hb hba v hl
  have haf : AffAg st K.toKLayout m (L.wr s b v) := fun d hd => by
    rw [hP.2.1 d hd]
    exact (wr_nu hba hb v ((userOK_userV hK hU).tcb d hd oAFFINITY (Or.inl rfl))).symm
  exact ⟨⟨h.iw s b v hP hb hba, haf, h.qf s b v hP hb hba⟩, hl, e.1, e.2.1, e.2.2⟩

variable (st)

/-- (P2-NBW gen 4) **The NBWait slot at any layout** (route U: `nbw_localPath` at `userV K`, `Pre := NbwPreX`). -/
def nbwSlotX : SlotU (NbwArg S) where
  Prem i K m := NbwPremX st i K m
  path i K m hK hU h :=
    nbw_localPath (K := userV K) (m0 := m) (Locks := i.io.Locks) ar hA (regionOK_userV hK) (userOK_userV hK hU)
      (ioLayA_userV h.la) i.io.number i.n hm (P := NbwPreX st i K m) (fun s hs => hs.1) (fun s hs => hs.2.1)
      (h.huf hK hU)
  W i K m hK hU h :=
    ⟨fun _ _ _ hr => ioRS_noV hr, fun _ _ hp hw => hw.elim (ioWS_noV hK) fun hd =>
      Or.inl (safeW_noV hK (IoDS.safe hp.1.io hd).2)⟩

/-- (P2-NBW gen 4) **The NBWait path at any layout reads no PTE word under `QPs`** (module docstring). -/
theorem nbw_avoidPX_path (i : NbwArg S) (K : KLayoutP) (m : U64 → U64) (hK : RegionOKP K) (hU : UserOKP K)
    (h : (nbwSlotX st ar hA hm).Prem i K.toKLayoutV m) :
    AvoidE (· ∈ K.ptes) (((nbwSlotX st ar hA hm).path i K.toKLayoutV m hK.base hU.base h).rJ K (fun b hb => hb)) := by
  have preP : ∀ s, NbwPreX st i K.toKLayoutV m s ∧ QPs K st s →
      NbwPre st (userP K) K.heap.tcbs i.io.Cs i.io.Ω K.heap i.io.Sg K.heap.replies K.heap.scs K.heap.ntfns
        K.heap.scBits i.io.Ac i.io.Locks i.n s :=
    fun s hs => NbwPre.toUserP hK hs.2.ks hs.1.1
  have e : ∀ (st' : machine.Store S), Narrow st st' → ∀ s a,
      syscall.handle_nbwait_local st' ar s a i.io.number i.n =
        interp st' ar (R.syscall.handle_nbwait_local i.io.number i.n) s a :=
    fun st' N s a => IsProg.on (nbw_isProg S i.io.number i.n) ar st (fun _ => True) st' N s trivial a
  refine ⟨?_, ?_, IsProg.on (nbw_isProg S i.io.number i.n) ar st _⟩
  · intro s a r hs hr hb
    obtain ⟨hs1, hs2⟩ := hs
    have hs' : NbwPreX st i K.toKLayoutV m s := hs1
    have hq : QPs K st s := hs2
    obtain ⟨b, s1, a1⟩ := r
    have hb' : b = true := hb
    subst hb'
    have hr' : syscall.handle_nbwait_local st ar s a i.io.number i.n = ok (true, s1, a1) := hr
    have g1 := nbw_acc hA (Locks := i.io.Locks) hs'.1 hr'
    have g2 := nbw_acc hA (Locks := i.io.Locks) (preP s ⟨hs', hq⟩) hr'
    have w1 := (interp_guard _ s a _ ((e _ (Narrow.guard _ _ _) s a).symm.trans g1)).2
    have w2 := (interp_guard _ s a _ ((e _ (Narrow.guard _ _ _) s a).symm.trans g2)).2
    show syscall.handle_nbwait_local
      (guard st (rsE (· ∈ K.ptes) (IoRS (st := st) (userV K.toKLayoutV) i.io.Locks) s)
        (IoWS (st := st) (userV K.toKLayoutV) i.io.Locks s)) ar s a i.io.number i.n = ok (true, s1, a1)
    exact (e _ (Narrow.guard _ _ _) s a).trans (guard_of_within (st := st) (L := L) (ar := ar) _ s a _
      ((e _ (Narrow.self _) s a).symm.trans hr')
      (Within.mono (fun b hb => ⟨hb.1, fun hq => hb.2.2.1 (Or.inr hq)⟩) (fun b hb => hb.1) _ s a
        (Fl4Proofs.P2.E2E.within_and _ s a w1 w2)))
  · intro s a r hs hr hn s' r' hA' h'
    obtain ⟨hs1, hs2⟩ := hs
    have hs' : NbwPreX st i K.toKLayoutV m s := hs1
    have hq : QPs K st s := hs2
    have hAl : PathObl.Alt st (IoRS (st := st) (userV K.toKLayoutV) i.io.Locks s) (OwnMap.cls (userV K.toKLayoutV))
        (OwnMap.ko (userV K.toKLayoutV) m) (· ∈ (userV K.toKLayoutV).user) s s' := hA'
    have hr' : syscall.handle_nbwait_local st ar s a i.io.number i.n = ok r := hr
    have h'' : syscall.handle_nbwait_local st ar s' a i.io.number i.n = ok r' := h'
    have hn' : r.1 ≠ true := hn
    have g := nbw_ra_decU hA (preP s ⟨hs', hq⟩) (alt_userP hAl) hr' hn' h''
    show syscall.handle_nbwait_local (guard st (fun b => ¬ b ∈ K.ptes) (fun _ => True)) ar s' a i.io.number i.n =
      ok r'
    exact (e _ (Narrow.guard _ _ _) s' a).trans (interp_mono (st := st) (fun q hq hp => hq.2 (Or.inr hp))
      (fun _ h => h) _ (nbw_noZero i.io.number i.n) s' a r' ((e _ (Narrow.guard _ _ _) s' a).symm.trans g))

/-- (P2-NBW gen 4) **The NBWait slot's family member reads no PTE word under `QPs`** (the empty path where the
record fails; `io_avoidPX`'s argument). -/
theorem nbw_avoidPX (i : NbwArg S) (K : KLayoutP) (m : U64 → U64) (hK : RegionOKP K) (hU : UserOKP K) :
    AvoidP K (((nbwSlotX st ar hA hm).lift (fl4Dflt st ar hm) i K.toKLayoutV m hK.base hU.base).rJ K
      (fun b hb => Or.inl hb)) := by
  by_cases hp : (nbwSlotX st ar hA hm).Prem i K.toKLayoutV m
  · rw [SlotU.lift_eq (fl4Dflt st ar hm) (nbwSlotX st ar hA hm) hp]
    exact avoidE_liftAtV_rJ hK.base _ _ (nbw_avoidPX_path st ar hA hm i K m hK hU hp)
  · exact avoidE_restrQ_noPre (SlotU.noPre (fl4Dflt st ar hm) _ hp)

/-- (P2-NBW gen 4) **The NBWait slot under `ownP`**: lifted, restricted to `QPs` states, PTE-cut. -/
def nbwSlotPX : PathsP (NbwArg S) :=
  fun i K m hK hU => LocalPath.cutLiftP hK hU (fun x hx => ko_pte hK hx m) _ (nbw_avoidPX st ar hA hm i K m hK hU)

/-- (P2-NBW gen 4) **The NBWait path of the family at a record**: the cut lift of `nbwSlotX`'s path. -/
theorem nbwSlotPX_at {j : NbwArg S} {K : KLayoutP} {m : U64 → U64} {hK : RegionOKP K} {hU : UserOKP K}
    (h : (nbwSlotX st ar hA hm).Prem j K.toKLayoutV m) :
    nbwSlotPX st ar hA hm j K m hK hU =
      LocalPath.cutLiftP hK hU (fun x hx => ko_pte hK hx m)
        (((nbwSlotX st ar hA hm).liftAt j K.toKLayoutV m hK.base hU.base h).rJ K (fun b hb => Or.inl hb))
        (avoidE_liftAtV_rJ hK.base _ _ (nbw_avoidPX_path st ar hA hm j K m hK hU h)) :=
  cutLiftP_congr (congrArg (fun P => LocalPath.rJ P K (fun b hb => Or.inl hb)) (SlotU.lift_eq _ _ h)) _ _

/-- (P2-NBW gen 4) **The NBWait record without its layout facts**: the index convention `hQ` and `kd` [P]
(gen 5: `iw` derived in `.toX`; gen 6: `qf` [J] replaced by `hQ` and derived in `.toX`, as `IoPremX5.toX2`). -/
structure NbwPremX2 (i : NbwArg S) (K : KLayoutV) (m : U64 → U64) : Prop where
  /-- Index convention: the index's `Q` is stpost's `IoQ` (as VX5's `IoPremX5.hQ`). -/
  hQ : i.io.Q = fun K' m' s => IoQ st i.io.Cs i.io.Ω i.io.Sg i.io.Ac K'.toKLayout m' s
  /-- [P] -/
  kd : ∀ s, NbwPreX st i K m s → KernDetS (L := L) (userV K).user i.io.Locks s

variable {st}

/-- The record from a bundle state of a layout without VCPU (`UserLayX.ofSlJAt`, `SlJAt.ioLayA`); `iw` by
`nbwPre_wrL`, `qf` from `hQ` as `IoPremX5.toX2` (`IoPre` by `ioPre_wrL`, the `AFFINITY` words are TCB words,
`nu_tcb`). -/
theorem NbwPremX2.toX {K : KLayoutP} {i : NbwArg S} {m : U64 → U64} (h : NbwPremX2 st i K.toKLayoutV m) {σ : S}
    (B : SlJAt (L := L) K.toKLayout σ) (nv : K.vcpus = ∅) (hCs : ∀ c ∈ i.io.Cs, c.val < K.toKLayout.ncores) :
    NbwPremX st i K.toKLayoutV m := by
  have U : UserLayX L (userV K.toKLayoutV) := by rw [userV_empty nv]; exact UserLayX.ofSlJAt B
  have hCs' : ∀ c ∈ i.io.Cs, c.val < 64 := fun c hc => Nat.lt_of_lt_of_le (hCs c hc) (UserLayX.ofSlJAt B).nc
  refine ⟨UserLayX.ofSlJAt B, fun v hv => by rw [nv] at hv; simp at hv, B.ioLayA,
    fun s b v hP hb hba => nbwPre_wrL U hCs' hP.1 (h.kd s hP) hb hba v, fun s b v hP hb hba => ?_, h.kd⟩
  have q : IoQ st i.io.Cs i.io.Ω i.io.Sg i.io.Ac K.toKLayout m s := by
    have h2 := hP.2.2
    rw [h.hQ] at h2
    exact h2
  rw [h.hQ]
  refine ⟨{ ioPre_wrL U hCs' hP.1.io hb hba v with lay := q.1.lay }, fun d hd => ?_⟩
  rw [show L.mem (L.wr s b v) (fld d oAFFINITY) = L.mem s (fld d oAFFINITY) from
    wr_nu hba hb v (nu_tcb U.rx hd (o := oAFFINITY) (by simp [oAFFINITY]) (by simp [oAFFINITY])
      (by simp [oAFFINITY]))]
  exact q.2 d hd

variable (st)

/-- (P2-NBW gen 4) **The NBWait slot's start fact** [P] (module docstring). -/
def NbwStart (Ch : S → Prop) (K : KLayoutP) (m : U64 → U64) (hK : RegionOKP K) (hU : UserOKP K) (c : U64)
    (hs : U64 → Prop) (q : SP) (j : NbwArg S) : Prop :=
  ∃ q0, (NbwPremX2 st j K.toKLayoutV m ∧ ∃ (σ : S) (a : A),
      (Ch σ ∧ IoPre st K.toKLayout K.heap.tcbs j.io.Cs j.io.Ω K.heap j.io.Sg K.heap.replies K.heap.scs K.heap.ntfns
          K.heap.scBits j.io.Ac σ ∧ (∀ c ∈ j.io.Cs, c.val < K.toKLayout.ncores) ∧ K.heap j.n = some .ntfn ∧
        j.io.Locks σ j.n ∧
        (∀ y, cspace.lookup_slot st σ (L.curW σ) (L.mem σ (regA (L.curW σ) layout.reg.CAP)) = ok (.Ok y) →
          j.io.Locks σ y.slot) ∧ j.io.Q K.toKLayoutV m σ) ∧
      L.cpu σ = c ∧ j.io.Locks σ = hs ∧ (∀ x, Aligned x → ¬ x ∈ K.user → L.mem σ x = m x) ∧
      ∀ hP : NbwPremX st j K.toKLayoutV m,
        q0 = ((nbwSlotX st ar hA hm).liftAt j K.toKLayoutV m hK.base hU.base hP).body σ a) ∧
    q = cutP (· ∈ K.ptes) (· ∈ K.user) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) c q0 ∅

variable {st ar hA hm}
variable {A3 : Type} {arI : machine.Arch A3} {AR : A3 → Fl4Spec.Cr3 → Prop} {MR : A3 → Fl4Spec.MachineState → Prop}

/-- (P2-NBW gen 4) **`StartAt` of the NBWait slot** at a chain layout with the epoch's PTE facts (module
docstring). -/
theorem nbwStart_at [Fl4Proofs.P1.PlainStore st] {Ch : S → Prop} {K : KLayoutP} {μ : U64 → U64}
    {hK : RegionOKP K} {hU : UserOKP K} {c : U64} {hs : U64 → Prop} {q : SP} {j : NbwArg S}
    (hC : ∃ σe, ChainOf (L := L) arI AR MR σe K.toKLayout Ch) (hE : EpochPteN K μ)
    (h : NbwStart st ar hA hm Ch K μ hK hU c hs q j) :
    StartAt (nbwSlotPX st ar hA hm j K μ hK hU) c hs μ q := by
  obtain ⟨σe, hC'⟩ := hC
  obtain ⟨s1, ⟨nv, hcv⟩, hk1⟩ := hE
  obtain ⟨q0, ⟨h2, σ, a, ⟨hCσ, hio, hCs, hnt, nlk, slk, hQ⟩, hc, hl, hμ, hb⟩, rfl⟩ := h
  have hJ : SlJAt (L := L) K.toKLayout σ := ChainOf.bun hC' σ hCσ
  have hp := h2.toX hJ nv hCs
  have hpre : NbwPreX st j K.toKLayoutV μ σ :=
    ⟨NbwPre.toUserV hK.base (vcpuKs_empty nv) (nbwPre_of_slJAt hJ hCs hio hnt nlk slk), affAg_of_linkP hK hU hμ,
      hQ⟩
  have hqp : QPs K st σ := qPs_of_convRN (L := L) (L' := L) hcv nv ⟨σ, hJ⟩ hk1 (slJAt_ksb hJ) hμ
  have key : ∀ (P : E2E.LocalPath (OwnMap.own (userV K.toKLayoutV)) (OwnMap.cls (userV K.toKLayoutV))
      (OwnMap.ko (userV K.toKLayoutV) μ) (· ∈ (userV K.toKLayoutV).user)) (W : NoVcpuRW K.toKLayoutV P)
      (hAv : AvoidP K ((LocalPath.liftV hK.base (LocalPath.atV hK.base P W) (noVcpuRd_atV hK.base P W)).rJ K
        (fun b hb => Or.inl hb))),
      P = (nbwSlotX st ar hA hm).path j K.toKLayoutV μ hK.base hU.base hp →
      StartAt (LocalPath.cutLiftP hK hU (fun x hx => ko_pte hK hx μ) _ hAv) c hs μ
        (cutP (· ∈ K.ptes) (· ∈ K.user) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) c q0 ∅) := by
    rintro P W hAv rfl
    have e : q0 = (LocalPath.liftV hK.base (LocalPath.atV hK.base
        ((nbwSlotX st ar hA hm).path j K.toKLayoutV μ hK.base hU.base hp) W) (noVcpuRd_atV hK.base _ W)).body σ a :=
      hb hp
    refine ⟨σ, a, ⟨hpre, hqp⟩, hc, hl, hμ, ?_⟩
    rw [body_cutLiftP hK hU (fun x hx => ko_pte hK hx μ) _ hAv σ a, e, ← hc]
    rfl
  exact key _ _ _ (SlotU.fam_pos _ _ hp)

end slot

/-! ## The configuration -/

section cfg
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] [Fl4Proofs.P1.PlainStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar)

/-- (P2-NBW gen 4) **The NBWait configuration** (`NoV := False`; `VcpuOK` / `AdStep` as `nativePmKAD`'s, though the
sum takes the base's). -/
def ExecCfg.nbw : ExecCfg S (NbwArg S) where
  Fam := nbwSlotPX st ar hA (masksWr_plain st)
  NoV := fun _ => False
  SF := fun Ch K m hK hU c hs q j => NbwStart st ar hA (masksWr_plain st) Ch K m hK hU c hs q j
  VcpuOK := fun K _ => K.vcpus = ∅
  AdStep := fun K E m a x => MmuAD (PWE K E) m a x

end cfg

end
end Fl4Proofs.P2.E2EP
