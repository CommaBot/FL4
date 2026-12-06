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

/-- A thread blocked on a Reply object `r` (waiting for the reply, or receiving with `r` reserved) names a related Reply
object: `r = specPtr w`, `w ∈ H.replies`, and `w`'s TCB word is the thread. -/
theorem blockedReply_key
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {r : ObjRef} (hk : σ.kheap q = some (.tcb x))
    (hb : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) :
    ∃ w, r = specPtr w ∧ w ∈ H.replies ∧ L.mem s (Endp.rTcbA w) = fl4Ptr q := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk2, hrel⟩ := X.ep.tcb _ hT
  have hxx : x' = x := by
    rw [hq] at hk2
    exact (KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))).symm.symm ▸ rfl
  subst hxx
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hTH : fl4Ptr q ∈ H.tcbs := X.tcbs ▸ hT
  have hrp := hx.2.1.toReplyInv0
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
  have key := blockedReply_key X hk hb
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


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-! ## Cap-reachable fields -/

/-- A cap of a slot of a TCB or well-formed CNode, with the slot's FL4 address in `OS` and the FL4 cap related to it
(`AcInvA.ofEntry`'s `capOk` derivation, up to the relation). -/
theorem slotCap_rel
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {cap : Cap} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some cap) : ∃ y, y ∈ OS ∧ CapRelA (capAtA (L.mem s) y) cap := by
  have SR := X.j.1.st
  rcases hh with ⟨t, hk⟩ | ⟨r, cs, hk, hw⟩
  · have hcm : tcbCnodeMap t sl.2 = some cap := by
      unfold capsOfState at hc; rw [hk] at hc; exact hc
    obtain ⟨i, hi, hidx⟩ := tcbCnodeMap_some hcm
    have hth : Z.th (fl4Ptr sl.1) = some .tcb := X.finCov.tcb sl.1 t hk
    obtain ⟨x, hkx, hsl⟩ := SR.tcb _ hth
    rw [specPtr_fl4Ptr, hk] at hkx
    have hxt : x = t := (KernelObject.tcb.inj (Option.some.inj hkx)).symm
    subst hxt
    obtain ⟨ac, hac, hrel⟩ := hsl i hi
    rw [hidx] at hcm
    have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
    subst hc'
    exact ⟨_, hsub _ ⟨fl4Ptr sl.1, Or.inr ⟨hth, i, hi, rfl⟩⟩, hrel⟩
  · have hcm : cs sl.2 = some cap := by
      unfold capsOfState at hc; rw [hk] at hc; exact hc
    have hlen : sl.2.length = r := by
      have : sl.2 ∈ dom cs := by simp [dom, hcm]
      rw [hw] at this; exact this
    have hth : Z.th (fl4Ptr sl.1) = some (.cnode r) := X.finCov.cnode sl.1 r cs hk hw
    obtain ⟨cs', hk', -, hsl⟩ := SR.cnode _ r hth
    rw [specPtr_fl4Ptr, hk] at hk'
    have hcs : cs = cs' := (KernelObject.cnode.inj (Option.some.inj hk')).2
    subst hcs
    obtain ⟨ac, hac, hrel⟩ := hsl sl.2 hlen
    have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
    subst hc'
    have hs := AbsSlotA.isSlot X.j.1.place (sl := sl)
      ⟨fl4Ptr sl.1, (specPtr_fl4Ptr _).symm, Or.inl (by rw [hlen]; exact hth)⟩
    unfold cslotAddrA at hs
    rw [← specPtr_fl4Ptr sl.1] at hs
    exact ⟨_, hsub _ hs, hrel⟩

/-- An endpoint cap names a related endpoint: its FL4 address is in `E`, and the spec endpoint at `p` is related. -/
theorem epCap_obj
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : y ∈ OS) {p : ObjRef} {b r}
    (hrel : CapRelA (capAtA (L.mem s) y) (.endpointCap p b r)) :
    ∃ e ∈ E, specPtr e = p ∧ ∃ x, σ.kheap p = some (.endpoint x) ∧ Endp.EpObjRel (L.mem s) Z.T e x := by
  have hk := X.capTy y hy
  obtain ⟨hw, he⟩ := hrel
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · rw [capAtA_eq] at h
    generalize capA st s y = c at h hk
    cases c <;> simp [absCapA] at h
    rename_i p0 b0 x0 y0 z0 w0
    obtain ⟨rfl, -, -⟩ := h
    have hH : H p0 = some .ep := hk.1 p0 _ _ _ _ _ rfl
    have hE : p0 ∈ E := X.ipcHeapCov.ep p0 hH
    obtain ⟨x, hx, hr⟩ := X.ep.ep p0 hE
    exact ⟨p0, hE, rfl, x, hx, hr⟩
  · cases h

/-- A notification cap names a related notification. -/
theorem ntfnCap_obj
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : y ∈ OS) {p : ObjRef} {b r}
    (hrel : CapRelA (capAtA (L.mem s) y) (.notificationCap p b r)) :
    ∃ nn ∈ N, specPtr nn = p ∧ ∃ x, σ.kheap p = some (.notification x) ∧ Notif.NtfnRel1 (L.mem s) Z.T nn x := by
  have hk := X.capTy y hy
  obtain ⟨hw, he⟩ := hrel
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · rw [capAtA_eq] at h
    generalize capA st s y = c at h hk
    cases c <;> simp [absCapA] at h
    rename_i p0 b0 x0 y0
    obtain ⟨rfl, -, -⟩ := h
    have hH : H p0 = some .ntfn := hk.2.1 p0 _ _ _ rfl
    have hN : p0 ∈ N := X.ipcHeapCov.ntfn p0 hH
    obtain ⟨x, hx, hr⟩ := X.ntfn.ntfn p0 hN
    exact ⟨p0, hN, rfl, x, hx, hr⟩
  · cases h

/-- A reply cap names a related Reply object. -/
theorem replyCap_obj
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : y ∈ OS) {p : ObjRef} {rr}
    (hrel : CapRelA (capAtA (L.mem s) y) (.replyCap p rr)) :
    ∃ r ∈ Rp, specPtr r = p ∧ ∃ x, σ.kheap p = some (.reply x) ∧ x.replyTcb = Notif.optRef (L.mem s (Endp.rTcbA r)) := by
  have hk := X.capTy y hy
  obtain ⟨hw, he⟩ := hrel
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · rw [capAtA_eq] at h
    generalize capA st s y = c at h hk
    cases c <;> simp [absCapA] at h
    rename_i p0 g0
    obtain ⟨rfl, -⟩ := h
    have hH : H p0 = some .reply := hk.2.2.1 p0 _ rfl
    have hR : p0 ∈ Rp := X.ipcHeapCov.reply p0 hH
    obtain ⟨x, hx, hr⟩ := X.ep.reply p0 hR
    exact ⟨p0, hR, rfl, x, hx, hr⟩
  · cases h

/-- `epCap`. -/
theorem epCap_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {p : ObjRef} {b r} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.endpointCap p b r)) :
    ∃ y, σ.kheap p = some (.endpoint y) ∧
      ∀ u ∈ y.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y p x.tcbState := by
  obtain ⟨yv, hyOS, hrel⟩ := slotCap_rel X hsub hh hc
  obtain ⟨e, hE, hep, x, hx, hobj⟩ := epCap_obj X hyOS hrel
  refine ⟨x, hx, fun u hu => ?_⟩
  rcases x with _ | q | q
  · simp [Endpoint.epQueue] at hu
  · obtain ⟨-, xs, -, rfl, hqr, hqd⟩ := hobj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨xt, hkt, hrelt⟩ := X.ep.tcb w (hqr.mem w hw)
    refine ⟨xt, hkt, ?_⟩
    have h4 : Notif.tsCode xt.tcbState = 4 := by rw [← hrelt.st]; exact (hqd w hw).1
    obtain ⟨e', d, hst⟩ := Endp.tsCode_four h4
    have hb := hrelt.blk e' (by rw [hst]; rfl)
    rw [(hqd w hw).2, hep] at hb
    refine ⟨d, ?_⟩
    rw [hst, hb]
  · obtain ⟨-, xs, -, rfl, hqr, hqd⟩ := hobj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨xt, hkt, hrelt⟩ := X.ep.tcb w (hqr.mem w hw)
    refine ⟨xt, hkt, ?_⟩
    have h3 : Notif.tsCode xt.tcbState = 3 := by rw [← hrelt.st]; exact (hqd w hw).1
    obtain ⟨e', r', d, hst⟩ := Endp.tsCode_three h3
    have hb := hrelt.blk e' (by rw [hst]; rfl)
    rw [(hqd w hw).2, hep] at hb
    refine ⟨r', d, ?_⟩
    rw [hst, hb]

/-- `ntfnCap`. -/
theorem ntfnCap_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {p : ObjRef} {b r} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.notificationCap p b r)) :
    ∃ y, σ.kheap p = some (.notification y) ∧
      (∀ q, y.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
        x.tcbState = .blockedOnNotification p) ∧
      (∀ t, y.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some p) := by
  obtain ⟨yv, hyOS, hrel⟩ := slotCap_rel X hsub hh hc
  obtain ⟨nn, hN, hnp, y, hy, hobj⟩ := ntfnCap_obj X hyOS hrel
  refine ⟨y, hy, fun q hq u hu => ?_, fun t ht => ?_⟩
  · have hob := hobj.obj
    rw [hq] at hob
    obtain ⟨-, xs, -, rfl, hqr, hbl⟩ := hob
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨xt, hkt, hrelt⟩ := X.ntfn.tcb w (hqr.mem w hw)
    refine ⟨xt, hkt, ?_⟩
    have h6 : Notif.tsCode xt.tcbState = 6 := by rw [← hrelt.st]; exact (hbl w hw).1
    obtain ⟨m', hst⟩ := Notif.tsCode_six' h6
    have hb := hrelt.blk m' hst
    rw [(hbl w hw).2] at hb
    rw [hst]
    congr 1
    exact hb.symm.trans hnp
  · obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
    have hNH : nn ∈ H.ntfns := X.utIpc.ntfn nn hN
    have hbs := hx.2.2.toScExtra0
    have hb2 := hobj.bound
    rw [ht] at hb2
    have hw0 : L.mem s (Notif.nBoundA nn) ≠ 0#u64 := fun h0 => by
      rw [h0] at hb2; simp [Notif.optRef] at hb2
    have htw : t = specPtr (L.mem s (Notif.nBoundA nn)) := by simpa [Notif.optRef, hw0] using hb2
    have hwT := hobj.bound_mem hw0
    obtain ⟨xt, hkt, hrelt⟩ := X.ep.tcb _ hwT
    refine ⟨xt, by rw [htw]; exact hkt, ?_⟩
    have e1 : L.mem s (boundA (L.mem s (ntfnBtA nn))) = nn := hbs.bs.nt nn hNH hw0
    have e2 : L.mem s (Endp.tBoundA (L.mem s (Notif.nBoundA nn))) = nn := e1
    have hnz : nn ≠ 0#u64 := hx.1.nt0 nn hNH
    rw [hrelt.bound, e2]
    simp [Notif.optRef, hnz, hnp]

/-- `replyCap`. -/
theorem replyCap_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {r : ObjRef} {rr} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.replyCap r rr)) :
    ∃ z, σ.kheap r = some (.reply z) ∧
      ∀ t, z.replyTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
        (x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) := by
  obtain ⟨yv, hyOS, hrel⟩ := slotCap_rel X hsub hh hc
  obtain ⟨rw', hR, hrp, z, hz, hzt⟩ := replyCap_obj X hyOS hrel
  refine ⟨z, hz, fun t ht => ?_⟩
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hRH : rw' ∈ H.replies := X.utIpc.reply rw' hR
  have hrpi := hx.2.1.toReplyInv0
  rw [ht] at hzt
  have hw0 : L.mem s (Endp.rTcbA rw') ≠ 0#u64 := fun h0 => by
    rw [h0] at hzt; simp [Notif.optRef] at hzt
  have htw : t = specPtr (L.mem s (Endp.rTcbA rw')) := by simpa [Notif.optRef, hw0] using hzt
  obtain ⟨-, hwT, hrr, hst⟩ := hrpi.back rw' hRH hw0
  have hwZ : L.mem s (Endp.rTcbA rw') ∈ Z.T := X.tcbs ▸ hwT
  obtain ⟨xt, hkt, hrelt⟩ := X.ep.tcb _ hwZ
  refine ⟨xt, by rw [htw]; exact hkt, ?_⟩
  have hrr' : L.mem s (Endp.tReplyA (L.mem s (Endp.rTcbA rw'))) = rw' := hrr
  have hnz : rw' ≠ 0#u64 := hx.1.rp0 rw' hRH
  rcases hst with hs | hs
  · left
    have h5 : Notif.tsCode xt.tcbState = 5 := by
      have hs2 : L.mem s (stA (L.mem s (Endp.rTcbA rw'))) = sched.TS_BLOCKED_ON_REPLY := hs
      rw [← hrelt.st, hs2]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
    obtain ⟨r', hst'⟩ := Endp.tsCode_five h5
    have hb := hrelt.reply r' hst'
    rw [hrr'] at hb
    rw [hst']
    congr 1
    exact hb.symm.trans hrp
  · right
    have h3 : Notif.tsCode xt.tcbState = 3 := by
      have hs2 : L.mem s (stA (L.mem s (Endp.rTcbA rw'))) = sched.TS_BLOCKED_ON_RECV := hs
      rw [← hrelt.st, hs2]; unfold sched.TS_BLOCKED_ON_RECV; rfl
    obtain ⟨ep, ro, d, hst'⟩ := Endp.tsCode_three h3
    obtain ⟨hopt, -⟩ := hrelt.recv ep ro d hst'
    rw [hrr'] at hopt
    refine ⟨ep, d, ?_⟩
    rw [hst']
    have : ro = some r := by rw [← hopt]; simp [Notif.optRef, hnz, hrp]
    rw [this]

/-! ## Reply ↔ scheduling-context links -/

/-- A spec SC is a related SC: its name is `scNameA m c` for `c ∈ Z.C`, and its reply stack is the related stack. -/
theorem scStack_core
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : ObjRef} {y : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext y k)) :
    ∃ c ∈ Z.C, p = scNameA m c ∧ y.scReplies = (stack c).map specPtr ∧ (∀ w ∈ stack c, w ∈ Rp) ∧
      (stack c).Nodup := by
  obtain ⟨c, hc, hpc⟩ := X.scCov p y k hk
  subst hpc
  obtain ⟨⟨x, n', hx, hxr⟩, hR, hnd, -⟩ := X.reply.stackRel c hc
  have hxy : x = y := (KernelObject.schedContext.inj (Option.some.inj (hx.symm.trans hk))).1
  subst hxy
  exact ⟨c, hc, rfl, hxr, hR, hnd⟩

/-- `scStack`. -/
theorem scStack_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : ObjRef} {y : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext y k)) :
    y.scReplies.Nodup ∧ ∀ r ∈ y.scReplies, ∃ z, σ.kheap r = some (.reply z) ∧
      z.replySc = (if y.scReplies.head? = some r then some p else none) := by
  obtain ⟨c, hc, hpc, hy, hR, hnd⟩ := scStack_core X hk
  refine ⟨by rw [hy]; exact hnd.map (fun _ _ h => specPtr_inj h), fun r hr => ?_⟩
  rw [hy] at hr ⊢
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  obtain ⟨z, hz, -⟩ := X.ep.reply w (hR w hw)
  refine ⟨z, hz, ?_⟩
  have hown := X.reply.owner w (hR w hw) z hz
  by_cases hh : ((stack c).map specPtr).head? = some (specPtr w)
  · rw [if_pos hh]
    have hh' : (stack c).head? = some w := by
      cases hs : stack c with
      | nil => simp [hs] at hh
      | cons a' l => simp [hs] at hh ⊢; exact specPtr_inj hh
    exact (hown p).2 ⟨c, hc, hpc.symm, hh'⟩
  · rw [if_neg hh]
    cases hrs : z.replySc with
    | none => rfl
    | some q =>
      exfalso
      obtain ⟨c', hc', -, hh'⟩ := (hown q).1 hrs
      have hcc : c' = c := X.reply.unique c' hc' c hc w (List.mem_of_mem_head? hh') hw
      subst hcc
      exact hh (by rw [List.head?_map, hh']; rfl)

/-- `scStackUniq`. -/
theorem scStackUniq_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p p' : ObjRef} {y y' : SchedContext} {k k' : Nat} (hk : σ.kheap p = some (.schedContext y k))
    (hk' : σ.kheap p' = some (.schedContext y' k')) {r : ObjRef} (h1 : r ∈ y.scReplies) (h2 : r ∈ y'.scReplies) :
    p = p' := by
  obtain ⟨c, hc, hpc, hy, -, -⟩ := scStack_core X hk
  obtain ⟨c', hc', hpc', hy', -, -⟩ := scStack_core X hk'
  rw [hy] at h1
  rw [hy'] at h2
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h1
  obtain ⟨w', hw', hww⟩ := List.mem_map.1 h2
  have e : w' = w := specPtr_inj hww
  subst e
  have hcc : c = c' := X.reply.unique c hc c' hc' w' hw hw'
  rw [hpc, hpc', hcc]

/-- The `replySc` link of a related Reply object `w ∈ Rp` is the head link of the related stack. -/
theorem replySc_head
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {w : U64} (hw : w ∈ Rp) {z : Reply} (hz : σ.kheap (specPtr w) = some (.reply z)) {p : ObjRef}
    (hp : z.replySc = some p) :
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scReplies.head? = some (specPtr w) := by
  obtain ⟨c, hc, hpc, hh⟩ := (X.reply.owner w hw z hz p).1 hp
  obtain ⟨⟨x, n', hx, hxr⟩, -, -, -⟩ := X.reply.stackRel c hc
  exact ⟨x, n', by rw [← hpc]; exact hx, by rw [hxr, List.head?_map, hh]; rfl⟩

/-- `tcbReplySc`. -/
theorem tcbReplySc_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {r : ObjRef} {z : Reply} {p : ObjRef} (hk : σ.kheap q = some (.tcb x))
    (hb : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d)
    (hz : σ.kheap r = some (.reply z)) (hp : z.replySc = some p) :
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scReplies.head? = some r := by
  obtain ⟨w, hrw, hwH, -⟩ := blockedReply_key X hk hb
  subst hrw
  exact replySc_head X (X.ipcHeapCov.reply _ hwH) hz hp

/-- **`JStage3EntryA ⇒ AcInvQcapA`**, 0 new premises: the slot-typing fact `hsub` is the second component of the concrete
`J5A` slot (`Stage3J5A.lean`), which every P3 top instantiates (`Stage3TcbChainA`'s `Md.J.j5.2.1`). -/
theorem AcInvQcapA.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : AcInvQcapA σ where
  epCap _ _ _ _ hh hc := epCap_of X X.j5.2.1 hh hc
  ntfnCap _ _ _ _ hh hc := ntfnCap_of X X.j5.2.1 hh hc
  replyCap _ _ _ hh hc := replyCap_of X X.j5.2.1 hh hc

/-- `capReplySc`. -/
theorem capReplySc_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {r : ObjRef} {rr} {z : Reply} {p : ObjRef}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.replyCap r rr))
    (hz : σ.kheap r = some (.reply z)) (hp : z.replySc = some p) :
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scReplies.head? = some r := by
  obtain ⟨yv, hyOS, hrel⟩ := slotCap_rel X hsub hh hc
  obtain ⟨rw', hR, hrp, -⟩ := replyCap_obj X hyOS hrel
  subst hrp
  exact replySc_head X hR hz hp

/-- **`JStage3EntryA ⇒ AcInvQrA`**, 0 new premises (`hsub` is `J5A`'s second component, as for `AcInvQcapA`). -/
theorem AcInvQrA.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : AcInvQrA σ where
  scStack _ _ _ hk := scStack_of X hk
  scStackUniq _ _ _ _ _ _ _ hk hk' h1 h2 := scStackUniq_of X hk hk' h1 h2
  tcbReplySc _ _ _ _ _ hk hb hz hp := tcbReplySc_of X hk hb hz hp
  capReplySc _ _ _ _ _ hh hc hz hp := capReplySc_of X X.j5.2.1 hh hc hz hp

end

end

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`AcInvQcapA` at the `w1` boot state on a one-node platform**. -/
theorem w1_acInvQcap {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    AcInvQcapA (w1SUA KB IB 1 now mt sl uw) :=
  AcInvQcapA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`AcInvQrA` at the `w1` boot state on a one-node platform**. -/
theorem w1_acInvQr {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    AcInvQrA (w1SUA KB IB 1 now mt sl uw) :=
  AcInvQrA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end Fl4ProofsA64.P4
