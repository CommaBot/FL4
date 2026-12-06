/-
P4 (DESIGN.md §9), S2-0b, AArch64: **`JStage3EntryA ⇒ AcInvQA`**, and its non-vacuity at `w1`. See `P4/AcInvQA` for the
fields and their scope.

| `AcInvQA` field | from |
|---|---|
| `blkEp`, `blkNtfn` | `JStage3A.blkQ` (`BlkQueuedA`), through `FinCovA.tcb` / `JAtZA.thT` (every spec TCB is a related TCB) |
| `tcbBound` | `TcbRelE.bound` (`EpStateRel.tcb`), A64 P1's `BndS.tb` and `ScExtra0.bnd`, `IpcHeapCovA.ntfn`, `NtfnRel1.bound` |
| `tcbSc`, `scTcb` | `SchedRelA.tcb` / `.sc` (`JAtZA`'s scheduler relation), A64 P1's `ScExtra0.bound` and `TSc`, `ScCovA` |
| `scNtfn` | `ScRelWA.ntfn` (`ScStateRelA`), A64 P1's `BndS.sn` and `ScExtra0.scn`, `IpcHeapCovA.ntfn`, `NtfnRel1.sc` |
| `tcbReply` | `TcbRelE.reply` / `.recv`, A64 P1's `ReplyInv0.reply` / `.recv`, `EpStateRel.reply` |

No new premise: `JStage3EntryA`'s own and `w1_stage3_one`'s ([S] `numNodes = 1`, `AR a bootHwA`, `sl ≥ MIN_BUDGET`).
New module; no existing statement changed.
-/
import Fl4ProofsA64.P4.AcInvQA
import Fl4ProofsA64.P4.AcInvBridgeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A spec TCB is a related TCB: its FL4 address is in `Z.T` and names it back. -/
theorem specTcb_mem
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} (hk : σ.kheap q = some (.tcb x)) :
    fl4Ptr q ∈ Z.T ∧ specPtr (fl4Ptr q) = q :=
  ⟨(X.j.1.thT _).1 (X.finCov.tcb q x hk), specPtr_fl4Ptr q⟩

/-- `blkEp`. -/
theorem blkEp_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {e : ObjRef} (hk : σ.kheap q = some (.tcb x)) (hb : epBlocked x.tcbState = some e) :
    ∃ y, σ.kheap e = some (.endpoint y) ∧ q ∈ y.epQueue := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  have hk' : σ.kheap (specPtr (fl4Ptr q)) = some (.tcb x) := by rw [hq]; exact hk
  obtain ⟨-, y, hy, hm⟩ := X.blkQ.ep _ hT x hk' e hb
  exact ⟨y, hy, by rw [← hq]; exact hm⟩

/-- `blkNtfn`. -/
theorem blkNtfn_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {p : ObjRef} (hk : σ.kheap q = some (.tcb x)) (hb : x.tcbState = .blockedOnNotification p) :
    ∃ y qs, σ.kheap p = some (.notification y) ∧ y.ntfnObj = .waitingNtfn qs ∧ q ∈ qs := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  have hk' : σ.kheap (specPtr (fl4Ptr q)) = some (.tcb x) := by rw [hq]; exact hk
  obtain ⟨-, y, qs, hy, ho, hm⟩ := X.blkQ.ntfn _ hT x hk' p hb
  exact ⟨y, qs, hy, ho, by rw [← hq]; exact hm⟩

/-- `tcbBound`. -/
theorem tcbBound_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {p : ObjRef} (hk : σ.kheap q = some (.tcb x)) (hb : x.tcbBoundNotification = some p) :
    ∃ y, σ.kheap p = some (.notification y) ∧ y.ntfnBoundTcb = some q := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk2, hrel⟩ := X.ep.tcb _ hT
  have hxx : x' = x := by
    rw [hq] at hk2
    exact (KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))).symm.symm ▸ rfl
  subst hxx
  have hb2 := hrel.bound
  rw [hb] at hb2
  have hw : L.mem s (Endp.tBoundA (fl4Ptr q)) ≠ 0#u64 := fun h0 => by
    rw [h0] at hb2; simp [Notif.optRef] at hb2
  have hp : p = specPtr (L.mem s (Endp.tBoundA (fl4Ptr q))) := by
    simpa [Notif.optRef, hw] using hb2
  obtain ⟨hq1, hb1, hx, hsg, hsc⟩ := X.sys.ent.bxi
  have hTH : fl4Ptr q ∈ H.tcbs := X.tcbs ▸ hT
  have hbs := hx.2.2.toScExtra0
  have hN : L.mem s (Endp.tBoundA (fl4Ptr q)) ∈ H.ntfns := hbs.bnd _ hTH hw
  have hNN : L.mem s (Endp.tBoundA (fl4Ptr q)) ∈ N := X.ipcHeapCov.ntfn _ hN
  obtain ⟨y, hy, hrel2⟩ := X.ntfn.ntfn _ hNN
  refine ⟨y, by rw [hp]; exact hy, ?_⟩
  have e1 := hbs.bs.tb _ hTH hw
  have hb3 := hrel2.bound
  have e2 : L.mem s (Notif.nBoundA (L.mem s (Endp.tBoundA (fl4Ptr q)))) = fl4Ptr q := e1
  rw [e2] at hb3
  have h0 : fl4Ptr q ≠ 0#u64 := fun h0 => (X.sq.tcbs _ hTH).ne0 (by simp [h0])
  rw [hb3]
  simp [Notif.optRef, h0, hq]

end


theorem scWA_tcb (c : U64) : scWA c 24#u64 = scTcbA c := by
  unfold scWA scTcbA layout.sc.TCB; rfl

theorem scWA_ntfn (c : U64) : scWA c 40#u64 = scNtfnA c := by
  unfold scWA scNtfnA layout.sc.NTFN; rfl

theorem wa_tcb (c : U64) : wa c 24#u64 = scTcbA c := by
  unfold scTcbA layout.sc.TCB; rfl

theorem ts_reply_eq {w : U64} (h : w.val = 5) : w = sched.TS_BLOCKED_ON_REPLY := by
  have c5 : sched.TS_BLOCKED_ON_REPLY.val = 5 := by unfold sched.TS_BLOCKED_ON_REPLY; rfl
  exact UScalar.eq_of_val_eq (by rw [c5]; exact h)

theorem ts_recv_eq {w : U64} (h : w.val = 3) : w = sched.TS_BLOCKED_ON_RECV := by
  have c3 : sched.TS_BLOCKED_ON_RECV.val = 3 := by unfold sched.TS_BLOCKED_ON_RECV; rfl
  exact UScalar.eq_of_val_eq (by rw [c3]; exact h)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- `tcbSc`. -/
theorem tcbSc_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {sc : ObjRef} (hk : σ.kheap q = some (.tcb x)) (hb : x.tcbSchedContext = some sc) :
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scTcb = some q := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk2, hsc⟩ := X.sr.sch.tcb _ hT
  have hxx : x' = x := by
    rw [hq] at hk2
    exact (KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))).symm.symm ▸ rfl
  subst hxx
  rw [hb] at hsc
  have hw : L.mem s (scA (fl4Ptr q)) ≠ 0#u64 := fun h0 => by
    rw [h0] at hsc; simp [optScA] at hsc
  have hp : sc = scRenA m (L.mem s (scA (fl4Ptr q))) := by simpa [optScA, hw] using hsc
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hTH : fl4Ptr q ∈ H.tcbs := X.tcbs ▸ hT
  have hbs := hx.2.2.toScExtra0
  obtain ⟨hS, e1, -⟩ := hbs.bound _ hTH hw
  have hSC : L.mem s (scA (fl4Ptr q)) ∈ Z.C := X.scs ▸ hS
  obtain ⟨y, k, hy, hyt⟩ := X.sr.sch.sc _ hSC
  refine ⟨y, k, by rw [hp]; exact hy, ?_⟩
  rw [wa_tcb, e1] at hyt
  have h0 : fl4Ptr q ≠ 0#u64 := fun h0 => (X.sq.tcbs _ hTH).ne0 (by simp [h0])
  rw [hyt]
  simp [optRefA, h0, hq]

/-- `scTcb`. -/
theorem scTcb_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : ObjRef} {y : SchedContext} {k : Nat} {t : ObjRef} (hk : σ.kheap p = some (.schedContext y k))
    (hb : y.scTcb = some t) : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some p := by
  obtain ⟨c, hc, hpc⟩ := X.scCov p y k hk
  subst hpc
  obtain ⟨y', k', hk', hrel⟩ := X.sr.scr.sc c hc
  have hyy : y' = y := (KernelObject.schedContext.inj (Option.some.inj (hk'.symm.trans hk))).1
  subst hyy
  have hb2 := hrel.tcb
  rw [hb, scWA_tcb] at hb2
  have hw : L.mem s (scTcbA c) ≠ 0#u64 := fun h0 => by
    rw [h0] at hb2; simp [optRefS] at hb2
  have ht : t = specPtr (L.mem s (scTcbA c)) := Option.some.inj (hb2.trans (optRefS_ne hw))
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hCS : c ∈ H.scs := X.scs ▸ hc
  have hbs := hx.2.2.toScExtra0
  have hwT : L.mem s (scTcbA c) ∈ H.tcbs := hbs.yt.1 c hCS hw
  have hwZ : L.mem s (scTcbA c) ∈ Z.T := X.tcbs ▸ hwT
  have e1 : L.mem s (scA (L.mem s (scTcbA c))) = c := hx.2.2.tsc c hCS (X.scNZ c hc) hw
  obtain ⟨x', hk2, hsc⟩ := X.sr.sch.tcb _ hwZ
  refine ⟨x', by rw [ht]; exact hk2, ?_⟩
  rw [hsc, e1]
  have h0 : c ≠ 0#u64 := X.scNZ c hc
  simp [optScA, h0]
  rfl

/-- `scNtfn`. -/
theorem scNtfn_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : ObjRef} {y : SchedContext} {k : Nat} {nt : ObjRef} (hk : σ.kheap p = some (.schedContext y k))
    (hne : p ≠ idleScPtr) (hb : y.scNtfn = some nt) :
    ∃ z, σ.kheap nt = some (.notification z) ∧ z.ntfnSc = some p := by
  obtain ⟨c, hc, hpc⟩ := X.scCov p y k hk
  subst hpc
  obtain ⟨y', k', hk', hrel⟩ := X.sr.scr.sc c hc
  have hyy : y' = y := (KernelObject.schedContext.inj (Option.some.inj (hk'.symm.trans hk))).1
  subst hyy
  have hb2 := hrel.ntfn
  rw [hb, scWA_ntfn] at hb2
  have hw : L.mem s (scNtfnA c) ≠ 0#u64 := fun h0 => by
    rw [h0] at hb2; simp [optRefS] at hb2
  have hn' : nt = specPtr (L.mem s (scNtfnA c)) := Option.some.inj (hb2.trans (optRefS_ne hw))
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hCS : c ∈ H.scs := X.scs ▸ hc
  have hbs := hx.2.2.toScExtra0
  have hwN : L.mem s (scNtfnA c) ∈ H.ntfns := hbs.scn c hCS hw
  have hwNN : L.mem s (scNtfnA c) ∈ N := X.ipcHeapCov.ntfn _ hwN
  obtain ⟨z, hz, hrel2⟩ := X.ntfn.ntfn _ hwNN
  refine ⟨z, by rw [hn']; exact hz, ?_⟩
  have e1 : L.mem s (Notif.nScA (L.mem s (scNtfnA c))) = c := hbs.bs.sn c hCS (X.scNZ c hc) hw
  have hs3 := hrel2.sc
  rw [e1] at hs3
  have h0 : c ≠ 0#u64 := X.scNZ c hc
  have hnid : scNameA m c = specPtr c := by
    unfold scNameA
    by_cases hh : specPtr c = m.idleScOf m.curCore
    · exfalso
      apply hne
      unfold scNameA
      rw [if_pos hh]
    · rw [if_neg hh]
  rw [hs3, hnid]
  simp [Notif.optRef, h0]

/-- `tcbReply`. -/
theorem tcbReply_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {r : ObjRef} (hk : σ.kheap q = some (.tcb x))
    (hb : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) :
    ∃ z, σ.kheap r = some (.reply z) ∧ z.replyTcb = some q := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk2, hrel⟩ := X.ep.tcb _ hT
  have hxx : x' = x := by
    rw [hq] at hk2
    exact (KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))).symm.symm ▸ rfl
  subst hxx
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hTH : fl4Ptr q ∈ H.tcbs := X.tcbs ▸ hT
  have hrp := hx.2.1.toReplyInv0
  have h0 : fl4Ptr q ≠ 0#u64 := fun h0 => (X.sq.tcbs _ hTH).ne0 (by simp [h0])
  have key : ∃ w, r = specPtr w ∧ w ∈ H.replies ∧ L.mem s (Endp.rTcbA w) = fl4Ptr q := by
    rcases hb with hr | ⟨ep, d, hr⟩
    · have hst := hrel.st
      rw [hr] at hst
      have hs : L.mem s (stA (fl4Ptr q)) = sched.TS_BLOCKED_ON_REPLY := ts_reply_eq (hst.trans rfl)
      obtain ⟨hmem, hrt⟩ := hrp.reply _ hTH hs
      exact ⟨_, (hrel.reply r hr).symm, hmem, hrt⟩
    · have hst := hrel.st
      rw [hr] at hst
      have hs : L.mem s (stA (fl4Ptr q)) = sched.TS_BLOCKED_ON_RECV := ts_recv_eq (hst.trans rfl)
      obtain ⟨hopt, -⟩ := hrel.recv ep (some r) d hr
      have hw : L.mem s (Endp.tReplyA (fl4Ptr q)) ≠ 0#u64 := fun h0 => by
        rw [h0] at hopt; simp [Notif.optRef] at hopt
      have hp : r = specPtr (L.mem s (Endp.tReplyA (fl4Ptr q))) := by simpa [Notif.optRef, hw] using hopt.symm
      obtain ⟨hmem, hrt⟩ := hrp.recv _ hTH hs hw
      exact ⟨_, hp, hmem, hrt⟩
  obtain ⟨w, hrw, hwH, hwt⟩ := key
  have hwR : w ∈ Rp := X.ipcHeapCov.reply _ hwH
  obtain ⟨z, hz, hzt⟩ := X.ep.reply w hwR
  refine ⟨z, by rw [hrw]; exact hz, ?_⟩
  have e2 : L.mem s (Endp.rTcbA w) = fl4Ptr q := hwt
  rw [hzt, e2]
  simp [Notif.optRef, h0, hq]

/-- **`JStage3EntryA ⇒ AcInvQA`**: every field of `AcInvQA` is a consequence of the kernel-entry record (module
docstring). -/
theorem AcInvQA.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : AcInvQA σ where
  blkEp _ _ _ hk hb := blkEp_of X hk hb
  blkNtfn _ _ _ hk hb := blkNtfn_of X hk hb
  tcbBound _ _ _ hk hb := tcbBound_of X hk hb
  tcbSc _ _ _ hk hb := tcbSc_of X hk hb
  scTcb _ _ _ _ hk hb := scTcb_of X hk hb
  scNtfn _ _ _ _ hk hne hb := scNtfn_of X hk hne hb
  tcbReply _ _ _ hk hb := tcbReply_of X hk hb

end

/-! ## Non-vacuity: `w1` -/

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`AcInvQA` at the `w1` boot state on a one-node platform**: `w1_stage3_one` and the bridge. -/
theorem w1_acInvQ {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    AcInvQA (w1SUA KB IB 1 now mt sl uw) :=
  AcInvQA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end

end Fl4ProofsA64.P4
