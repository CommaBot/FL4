/-
P3 (aarch64, A64-P3 non-vacuity witness, part 2): **`JSyscallA` is inhabited.**

`wit_syscallA`: the syscall-entry record at the post-`schedule` state `witS` (`P3/A64WitStA`), against the spec state
`witSA` (`w1`'s with the current thread the root TCB, the current SC the root SC, the action `resume_cur_thread`, the
root TCB's `x0`–`x5` the CNode Copy message) and the ghosts `witZA`, with J5 / J7 concrete (`J5A`, `J7A` at `J7R2A`),
the heap `KtH (w1H …) {kt}` and the arch `w1Ar ar` (as `w1_stage3_one`).

The record is carried from `w1_stage3_one` across the nine changed words by `JStage3A.of_stepFinA`; A64 P1's `BXI`,
`SysL` / `SymL` and `J7A` are carried by their frame lemmas.

Hypotheses (those of `w1_stage3_one`): `AR a bootHwA`, [S] `numNodes = 1`, `sl ≥ MIN_BUDGET`.
`ar` is an arbitrary arch. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitStA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec state and the ghosts -/

/-- The root TCB's registers: the CNode Copy message over `rootRegsA`. -/
def witRegs (c0 : WitMsg) : Fl4SpecA64.Register → Fl4SpecA64.Word
  | .x0 => c0.x0.bv | .x1 => c0.x1.bv | .x2 => c0.x2.bv | .x3 => c0.x3.bv | .x4 => c0.x4.bv | .x5 => c0.x5.bv | .x6 => c0.x6.bv | .faultIP => 4194300
  | r => rootRegsA r

def witTcbA (c0 : WitMsg) : Fl4SpecA64.Tcb :=
  { rootTcbA with
    tcbArch := { rootTcbA.tcbArch with
      tcbContext := { rootTcbA.tcbArch.tcbContext with userRegs := witRegs c0 } } }

/-- **The spec state of the witness** (module docstring). -/
def witSAc (c0 : WitMsg) (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { w1SUA KB IB 1 now mt sl uw with
    kheap := Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA c0)))
    curThread := specPtr (bwv RTb)
    curSc := specPtr (bwv SCb)
    schedulerAction := .resumeCurThread }

/-- **The spec state of the Send witness** (`x0` = 2). -/
abbrev witSA (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit := witSAc WitMsg.copy now mt sl uw

/-- **The ghosts of the witness**: `w1`'s with core 0's current thread and SC. -/
def witZA : XSetsA :=
  { w1ZA KB IB 1 with
    curOf := Function.update (w1ZA KB IB 1).curOf 0 (specPtr (bwv RTb))
    curScOf := Function.update (w1ZA KB IB 1).curScOf 0 (specPtr (bwv SCb)) }

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "σ1" => w1SUA KB IB 1 now mt sl uw
local notation "σ2" => witSAc c0 now mt sl uw
local notation "M1" => w1MA IB 1

/-- The two heaps agree off the root TCB. -/
theorem kh_cases (p : Fl4SpecA64.ObjRef) :
    (σ2).kheap p = (σ1).kheap p ∨
      (p = specPtr (bwv RTb) ∧ (σ1).kheap p = some (.tcb rootTcbA) ∧ (σ2).kheap p = some (.tcb (witTcbA c0))) := by
  by_cases h : p = specPtr (bwv RTb)
  · subst h
    exact Or.inr ⟨rfl, w1KA_rt, Function.update_self _ _ _⟩
  · exact Or.inl (Function.update_of_ne h _ _)

theorem kh_obj {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (hk : ∀ x, ko ≠ .tcb x) :
    (σ2).kheap p = some ko ↔ (σ1).kheap p = some ko := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · rw [e]
  · rw [e1, e2]
    constructor <;> intro h <;> exact absurd (Option.some.inj h).symm (hk _)

/-- A TCB of `σ2` is `σ1`'s, or the root TCB with the new registers. -/
theorem kh_back {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.Tcb} (h : (σ2).kheap p = some (.tcb y)) :
    ∃ x, (σ1).kheap p = some (.tcb x) ∧ (y = x ∨ (x = rootTcbA ∧ y = witTcbA c0)) := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · exact ⟨y, e ▸ h, Or.inl rfl⟩
  · rw [e2] at h
    cases h
    exact ⟨_, e1, Or.inr ⟨rfl, rfl⟩⟩

theorem kh_fwd {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : (σ1).kheap p = some (.tcb x)) :
    ∃ y, (σ2).kheap p = some (.tcb y) ∧ (y = x ∨ (x = rootTcbA ∧ y = witTcbA c0)) := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
  · exact ⟨x, e.trans h, Or.inl rfl⟩
  · rw [e1] at h
    cases h
    exact ⟨_, e2, Or.inr ⟨rfl, rfl⟩⟩

theorem kh_rt : (σ2).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA c0)) := Function.update_self _ _ _

/-- The caps of every spec slot are kept. -/
theorem capAt_eq (c : Fl4SpecA64.CslotPtr) : specCapAtA σ2 c = specCapAtA σ1 c := by
  rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) c.1 with e | ⟨-, e1, e2⟩
  · unfold specCapAtA; rw [e]
  · unfold specCapAtA; rw [e1, e2]; rfl

theorem specSched : SpecSchedA σ1 σ2 where
  kh p := by
    rcases kh_cases (now := now) (mt := mt) (sl := sl) (uw := uw) p with e | ⟨-, e1, e2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨_, _, e1, e2, rfl, rfl, rfl⟩)
  irqS := rfl
  irqN := rfl
  asid := rfl
  vcur := rfl
  cdt := rfl
  orig := rfl

theorem ssz : SSzA σ1 σ2 := fun _ y _ h => ⟨y, (kh_obj (fun _ e => by cases e)).1 h⟩

theorem qkeep : QKeepA σ1 σ2 where
  prio t y h := by
    obtain ⟨x, hx, c⟩ := kh_back h
    refine ⟨x, hx, ?_⟩
    rcases c with rfl | ⟨rfl, rfl⟩ <;> rfl
  ep p x h := ⟨x, (kh_obj (fun _ e => by cases e)).1 h, List.Sublist.refl _⟩
  ntfn p x h := ⟨x, (kh_obj (fun _ e => by cases e)).1 h, List.Sublist.refl _⟩
  sc p y k h := ⟨y, k, (kh_obj (fun _ e => by cases e)).1 h, fun h => ⟨h, id⟩⟩
  rt p y h := ⟨y, (kh_obj (fun _ e => by cases e)).1 h, id⟩
  dom := DomKeepA.ofKey rfl

/-! ## The heap has no endpoint, notification or reply -/

section heap

theorem w1H_kinds {q : U64} {k : HKind} (h : (H1) q = some k) : k ≠ .ep ∧ k ≠ .ntfn ∧ k ≠ .reply := by
  unfold w1H bootH ks64H at h
  split_ifs at h <;> cases h <;> exact ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩

end heap

/-! ## The record -/

section rec
variable {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A} (n : U64)

local notation "KTH" => KtH (w1H KB IB 1) {bwv KTb}

theorem kth_kinds {q : U64} {k : HKind} (h : (KTH) q = some k) : k ≠ .ep ∧ k ≠ .ntfn ∧ k ≠ .reply := by
  by_cases c : q ∈ ({bwv KTb} : Set U64)
  · rw [KtH.kt _ c] at h
    cases h
    exact ⟨fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩
  · have e : (KTH) q = (H1) q := Heap.add_of_not c
    exact w1H_kinds (e ▸ h)

variable
  (J : JStage3EntryA bst AR (w1ZA KB IB 1) (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
    (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv
    (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (w1S KB IB 1 r now mt sl uw) a
    (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1))
include J

theorem hT {t : U64} (ht : t ∈ (KTH).tcbs) : t ∈ (H1).tcbs := by rw [J.tcbs] at ht; exact ht
theorem hT' {t : U64} (ht : t ∈ (H1).tcbs) : t ∈ (KTH).tcbs := by rw [J.tcbs]; exact ht
theorem hTeq : (KTH).tcbs = (H1).tcbs := J.tcbs
theorem hSeq : (KTH).scs = (H1).scs := J.scs

theorem scBitsEq {c : U64} (hc : c ∈ (H1).scs) : (KTH).scBits c = (H1).scBits c := by
  have hc' : c ∈ (KTH).scs := by rw [hSeq AR ar n J]; exact hc
  obtain ⟨z, hz⟩ := hc'
  have n' : c ∉ ({bwv KTb} : Set U64) := fun m => by
    rw [KtH.kt _ m] at hz; cases hz
  have e : (KTH) c = (H1) c := Heap.add_of_not n'
  unfold Heap.scBits
  rw [e]

/-- A word of `Ω` is not changed. -/
theorem omega_keep {b : U64} (hb : b ∈ (KTH).omega) : ¬ WitW b := by
  obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
  have o := q.omega b hb
  intro w
  have c0 : (0#u64 : U64) ∈ bootCs 1 := q.cur
  have t := o.2.1 (bwv RTb) (hT' AR ar n J rtMem1)
  have nd := o.2.2 0#u64 c0
  have e : bL.nodeBase S1 0#u64 = KBn + 223488 := by
    simp [LawfulStore.nodeBase, ksb1, kbv]
  rw [e] at nd
  rw [vRT] at t
  unfold WitW at w
  omega

theorem omegaMem {b : U64} (hb : b ∈ (KTH).omega) : bL.mem S2 b = bL.mem S1 b := mem2 (omega_keep AR ar n J hb)

/-- A TCB word at an offset from 552 is not changed (heap-side form). -/
theorem tfld {t K : U64} (ht : t ∈ (KTH).tcbs) (h : 552 ≤ K.val) (hK : K.val < 4096) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fld_hi (hT AR ar n J ht) hK h

theorem sqi2 {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) S1 Q R) :
    SchedQueuesInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) S2 Q R := by
  have hTP := h.tcbs
  have act0 : bL.actionW S2 = 0#u64 := actW2
  refine inv_of_agree h (by rfl) (by rfl) (fun y hy => ⟨?_, ?_⟩) (fun c hc o ho _ h3 => ?_)
    (fun y hy => inqA2 (hT AR ar n J hy)) (fun y hy => affA2 (hT AR ar n J hy))
    (fun y hy => Or.inl (prioA2 (hT AR ar n J hy))) (Or.inl act0)
    (fun y hy => ⟨stA2 (hT AR ar n J hy), by
      rw [blockA_eq]; exact tfld AR ar n J hy (by simp) (by simp)⟩)
    (fun m => absurd act0 (fun e => (hTP _ m).ne0 (by rw [e]; rfl))) ?_ ?_ ?_
  · rw [nextA_eq']
    exact tfld AR ar n J hy (by simp [nextOff]) (by simp [nextOff])
  · rw [prevA_eq']
    exact tfld AR ar n J hy (by simp [prevOff]) (by simp [prevOff])
  · have hc' : c.val < 128 := by
      have := (J.sr.csN)
      obtain ⟨k, -, k128, hk⟩ := this
      exact lt_of_lt_of_le ((hk c).1 hc) k128
    exact node_keep hc' ho fun _ => by omega
  · obtain ⟨E, EQ, w1, w2, w5, w3, w4, w6⟩ := h.eps
    have noE : ∀ e ∈ E, False := fun e he => by
      rcases (w6.2.2.1 e).1 he with k | k
      · exact (kth_kinds k).1 rfl
      · exact (kth_kinds k).2.1 rfl
    have hsb : ∀ y ∈ (KTH).tcbs, bL.mem S2 (stA y) = bL.mem S1 (stA y) ∧ bL.mem S2 (blockA y) = bL.mem S1 (blockA y) :=
      fun y hy => ⟨stA2 (hT AR ar n J hy), by rw [blockA_eq]; exact tfld AR ar n J hy (by simp) (by simp)⟩
    refine ⟨E, EQ, fun e he => (noE e he).elim, w2, w5, fun e he => (noE e he).elim, fun y hy hyX hb => ?_,
      w6.agree (fun y hy => Or.inl hy) (fun y hy _ _ => hsb y hy) (fun _ _ _ hy => hy)
        (fun e he => (noE e he).elim) (fun e he => (noE e he).elim) (fun e he => (noE e he).elim)⟩
    rw [(hsb y hy).1] at hb
    rw [(hsb y hy).2]; exact w4 y hy hyX hb
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.CUR_THREAD) = bwv RTb from curW2]
    exact hT' AR ar n J rtMem1
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.IDLE_THREAD) = bL.idleW S1 from idleW2]
    exact h.idleT

theorem bxi2 : BXI bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) (KTH).frame (KTH).replies (KTH).scs (KTH).ntfns
    (KTH).scBits (H1).scs S2 := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hSg, hS⟩ : BXI bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH) (KTH).frame (KTH).replies
      (KTH).scs (KTH).ntfns (KTH).scBits (H1).scs S1 := J.sys.ent.bxi
  have hTP := q.tcbs
  have rtT : bwv RTb ∈ (KTH).tcbs := hT' AR ar n J rtMem1
  have scT : bwv SCb ∈ (KTH).scs := by rw [hSeq AR ar n J]; exact w1_rsc
  have scMem : ∀ t ∈ (KTH).tcbs, bL.mem S1 (scA t) ≠ 0#u64 → bL.mem S1 (scA t) ∈ (H1).scs := fun t ht h0 => by
    have := J.sr.rest.scMem t (hT AR ar n J ht) h0
    exact this
  have act0 : bL.actionW S2 = 0#u64 := actW2
  have rtsc : bL.mem S2 (scA (bwv RTb)) = bwv SCb := (scA2 rtMem1).trans rt_scA1
  have sc0 : (bwv SCb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  have idT : bL.idleW S1 ∈ (KTH).tcbs := q.idleT
  have B : BoundInv bst (KTH).tcbs (H1).scs S2 := by
    refine ⟨fun t ht h => ?_, fun t ht h => ?_, fun m => ?_, ?_, fun _ => ?_, ?_, fun t ht _ h0 => ?_⟩
    · rw [inqA2 (hT AR ar n J ht)] at h; rw [scA2 (hT AR ar n J ht)]; exact hB.q t ht h
    · rw [inqA2 (hT AR ar n J ht)] at h; rw [scA2 (hT AR ar n J ht)]; exact hB.r t ht h
    · rw [act0] at m; exact absurd rfl (fun e : (0#u64 : U64) = 0#u64 => (hTP _ m).ne0 (by rfl))
    · rw [idleW2, scA2 (hT AR ar n J idT)]; exact hB.idle
    · rw [curW2, rtsc]; exact sc0
    · rw [idleW2, stA2 (hT AR ar n J idT)]; exact hB.idleNB
    · rw [scA2 (hT AR ar n J ht)] at h0 ⊢; exact scMem t ht h0
  have X : XInv bst (KTH).tcbs (bootCs 1) (KTH).omega (KTH).frame (KTH).replies (KTH).scs (KTH).ntfns
      (KTH).scBits S2 := by
    refine hX.writes hTP writes12 (fun b w hp => ?_) (by rw [cscW2]; exact scT)
      (hX.tn (TmFr.of_writes hTP q.nodes hX.1 writes12 (fun b w tm => ?_))) idleW2
    · have om : b ∈ (KTH).frame → False := fun h => omega_keep AR ar n J (hSg.sub _ h) w
      rcases hp with ⟨r', hr, e⟩ | ⟨c, hc, e⟩ | ⟨t, ht, e⟩ | ⟨k, hk, rfl⟩
      · rcases e with rfl | rfl | rfl
        · exact om (hX.1.tcbW hr)
        · exact om (hX.1.prevW hr)
        · exact om (hX.1.nextW hr)
      · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact om (hX.1.fixW c hc).1
        · exact om (hX.1.fixW c hc).2
        · exact om (hX.1.repW c hc)
        · exact om (hX.1.snW c hc)
        · exact om (hX.1.syW c hc)
        · exact om (hX.1.mxW c hc)
      · have ht' := hT AR ar n J ht
        have key : ∀ K : U64, 552 ≤ K.val → K.val < 4096 → b = wa t K → False := fun K h1 h2 e => by
          rw [e, WitW, fldV ht' h2] at w
          rcases tcbLoc ht' with l | l <;> omega
        rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) (stA_eq t)
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
      · exact om (hX.1.ntW k hk)
    · rcases tm with ⟨t, ht, K, h1, h2, -, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨k, hk, -⟩
      · have ht' := hT AR ar n J ht
        rw [e, WitW, fldV ht' (by omega)] at w
        rcases tcbLoc ht' with l | l <;> omega
      · obtain ⟨j, -, k128, hj⟩ := J.sr.csN
        have hc' : c.val < 128 := lt_of_lt_of_le ((hj c).1 hc) k128
        have o' : o.val < 4288 := by omega
        have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) o'
        rw [e, WitW, v] at w
        omega
      · exact (kth_kinds hk).2.1 rfl
  have SC : SCsOK bst (KTH).tcbs (KTH).omega (KTH).frame (KTH).scs (KTH).scBits (H1).scs S2 := by
    have sg : ∀ b ∈ (KTH).frame, bL.mem S2 b = bL.mem S1 b := fun b h => omegaMem AR ar n J (hSg.sub _ h)
    have hfix : ∀ c ∈ (KTH).scs, bL.mem S2 (maxA c) = bL.mem S1 (maxA c) ∧ bL.mem S2 (headA c) = bL.mem S1 (headA c) ∧
        bL.mem S2 (tailA c) = bL.mem S1 (tailA c) := fun c hc => by
      have hc' : c ∈ (H1).scs := by rw [← hSeq AR ar n J]; exact hc
      exact ⟨scW_keep hc' (by simp [layout.sc.REFILL_MAX]), scW_keep hc' (by simp [layout.sc.REFILL_HEAD]),
        scW_keep hc' (by simp [layout.sc.REFILL_TAIL])⟩
    have wf : ∀ c ∈ (KTH).scs, RefillsWF bst S1 c ((KTH).scBits c) → RefillsWF bst S2 c ((KTH).scBits c) :=
      fun c hc hW => by
        obtain ⟨f3, f4, f5⟩ := hfix c hc
        exact hW.of_hdr f3 (by rw [show bL.rhead S2 c = bL.mem S2 (headA c) from rfl, f4]; exact hW.head_lt)
          (by rw [show bL.rtail S2 c = bL.mem S2 (tailA c) from rfl, f5]; exact hW.tail_lt)
    refine ⟨hS.sub, hS.ks, hS.ksΩ, fun y hy h0 hne b hb => ?_, fun c hc => (hS.all c hc).of_wf (hfix c hc).1 (wf c hc),
      fun c hc => by rw [show bL.rmax S2 c = bL.rmax S1 c from (hfix c hc).1]; exact hS.act c hc,
      fun c hc h0 => hS.spor c hc (by
        have hc' : c ∈ (H1).scs := by rw [← hSeq AR ar n J]; exact hc
        have e : bL.mem S2 (sporA c) = bL.mem S1 (sporA c) := scW_keep hc' (by simp [layout.sc.SPORADIC])
        rw [← e]; exact h0), hS.spSg,
      fun c hc h0 => hS.rep c hc (by
        have hc' : c ∈ (H1).scs := by rw [← hSeq AR ar n J]; exact hc
        have e : bL.mem S2 (scReplyA c) = bL.mem S1 (scReplyA c) := scW_keep hc' (by simp [layout.sc.REPLY])
        rwa [e] at h0), hS.repSg, hS.scKs⟩
    rw [scA2 (hT AR ar n J hy)] at h0 hne hb
    rw [cscW2] at hne ⊢
    have m := scMem y hy h0
    have z : (KTH).scBits (bwv SCb) = 7 := by
      rw [scBitsEq AR ar n J w1_rsc]
      rcases scLoc w1_rsc with h | h
      · rw [vSC] at h; omega
      · exact h.2
    rcases scLoc m with h | h
    · have zy : (KTH).scBits (bL.mem S1 (scA y)) = 8 := (scBitsEq AR ar n J m).trans h.2.2
      unfold InSC at hb
      unfold Outside
      rw [zy] at hb
      rw [z, vSC]
      omega
    · exact absurd h.1 hne
  exact ⟨⟨Q, R, sqi2 AR ar n J q⟩, B, X, ⟨hSg.sub, hSg.ks, hSg.ksΩ⟩, SC⟩

/-- `SysL` and `SymL` at the witness (A64 P1's `SysL.dfN`: no liveness word is written). -/
theorem sys2 : SysL bst (KTH) (bootCs 1) (w1OS KB IB 1) (IB : U64).val ((IB : U64).val + 1 * 8192) S2 ∧
    SymL bst (KTH) (bootCs 1) S2 := by
  have bx := J.sys.ent.bxi
  obtain ⟨⟨Q, R, q⟩, -⟩ := bx
  have cs128 : ∀ c ∈ bootCs 1, c.val < 128 := fun c hc => by
    obtain ⟨k, -, k128, hk⟩ := J.sr.csN
    exact lt_of_lt_of_le ((hk c).1 hc) k128
  have l : LvF bst (KTH).tcbs (bootCs 1) (KTH).replies (KTH).scs (KTH).ntfns LvX.none S1 S2 := by
    refine ⟨rfl, rfl, idleW2, fun c hc => ?_, fun y hy K hK _ => ?_, fun c hc o ho _ => ?_,
      fun k hk => ?_, fun p hp => ?_⟩
    · rw [nodeAt21]
      exact node_keep (cs128 c hc) (by simp [layout.node.DEBUG_TCBS])
        fun _ => by simp [layout.node.DEBUG_TCBS]
    · refine tfld AR ar n J hy ?_ hK.lt.1
      unfold LvO at hK; omega
    · have hc' : c ∈ (H1).scs := by rw [← hSeq AR ar n J]; exact hc
      exact scW_keep hc' (by unfold LvSO at ho; omega)
    · exact ((kth_kinds hk).2.1 rfl).elim
    · exact ((kth_kinds hp).2.2 rfl).elim
  have w' : WritesIn bst S1 S2 (fun b => DfW bst (KTH).tcbs (bootCs 1) (KTH).frame (KTH).scBits ∅ S1 b ∨ False) := by
    refine writes12.mono fun b w => Or.inl (Or.inl ?_)
    have node : ∀ o : U64, o.val < 4288 → o.val ≠ 88 → b.val = (bL.nodeAt S1 0#u64 o).val →
        K8.KW bst (KTH).tcbs (bootCs 1) (KTH).frame ∅ (KTH).scBits ∅ S1 b := fun o h1 h2 e =>
      Or.inr (Or.inl ⟨0#u64, q.cur, o, h1, h2, UScalar.eq_of_val_eq e⟩)
    have v : ∀ o : U64, o.val < 4288 → (bL.nodeAt S1 0#u64 o).val = KBn + 223488 + o.val := fun o ho => by
      rw [nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (by simp) ho]; simp
    rcases w with w | w | w | ⟨w1, w2⟩
    · exact node 0#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 16#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 24#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · have hk : (bwv (b.val - RTb)).val = b.val - RTb := bwv_val (by omega)
      refine Or.inl ⟨bwv RTb, hT' AR ar n J rtMem1, bwv (b.val - RTb), by omega, by omega, by omega,
        ⟨by omega, by omega, by omega, by omega⟩, UScalar.eq_of_val_eq ?_⟩
      rw [fldV rtMem1 (by omega), vRT, hk]
      omega
  have d : DFB bst (KTH) (bootCs 1) (bL.curW S1) ∅ (fun _ => False) S1 S2 :=
    ⟨w', l.mono ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩
  exact SysL.dfN J.sys.ent.heap J.sys.ent.os J.sys.ent.bxi.blk (fun _ h => h.elim) (fun _ _ _ _ _ h => h)
    J.sys.sysl J.symL d l

end rec

end

end Fl4ProofsA64.P3.Wit
