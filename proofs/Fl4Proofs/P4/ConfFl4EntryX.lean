/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's system-call entry `fl4KernelEntrySyscall`** (`Fl4Spec/Ext/Entry`): the
`FaultIP := NextIP - 2` write on the current thread, then `fl4CallKernel`.

`xflev_ip_rr`: the write respects the equivalence for a readable current thread. `xflev_entry_split`: every run of the entry is a
run of `fl4CallKernel` from the written state. `xflev_entry_pair` puts them together, and `xflev_entry_rr` is `xflev_callKernel_rr` on the written states, its premises stated
there ([S] as `xflev_callKernel_rr`; [P] `X86HwP`). Runs that fire different timer sequences are not covered. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4EventX
import Fl4Proofs.P4.ConfIpcReplyX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The current thread's TCB after the write. -/
def xflevTcb (x : Tcb) : Tcb :=
  setReg x faultRegister ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister - 2)

def xflevIP (σ : State DetExt) (x : Tcb) : State DetExt := updK σ σ.curThread (.tcb (xflevTcb x))

theorem xflev_ip_out {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    fl4SyscallFaultIP (Z := DetExt) t σ = ({((), updK σ t (.tcb (xflevTcb x)))}, False) := by
  unfold fl4SyscallFaultIP
  refine xrf_asUser_det hk ?_
  show (getRegister nextInstructionRegister >>= fun n => setRegister faultRegister (n - 2))
    (archTcbContextGet x.tcbArch) = _
  have g : getRegister nextInstructionRegister (archTcbContextGet x.tcbArch) =
      ({((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister, archTcbContextGet x.tcbArch)}, False) := rfl
  rw [nd_bind_one g]
  simp [setRegister, NonDet.modify, NonDet.bind, NonDet.get, NonDet.put, setRegUc]

theorem xflev_ip_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hc : aag.canRead s.curThread) {x : Tcb} (ks : s.kheap s.curThread = some (.tcb x)) :
    t.kheap t.curThread = some (.tcb x) ∧ ReadsEquivX aag (xflevIP s x) (xflevIP t x) ∧
      AffectsEquivX aag l (xflevIP s x) (xflevIP t x) := by
  have kt : t.kheap s.curThread = some (.tcb x) := by
    rw [← kheap_obsX hI hA (Or.inl hc)]
    exact ks
  have W := xbl_write2 hI hA s.curThread (a := .tcb (xflevTcb x)) (b := .tcb (xflevTcb x)) trivial trivial (fun _ => rfl)
  unfold xflevIP
  rw [← hI.curThread]
  exact ⟨kt, W⟩

theorem xflev_entry_split (rep : Bool) (c : Syscall) {σ : State DetExt} {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) :
    ((fl4KernelEntrySyscall rep c : SMonad DetExt Unit) σ).1 =
      ((fl4CallKernel rep (.syscallEvent c) : SMonad DetExt Unit) (xflevIP σ x)).1 := by
  have e : (fl4KernelEntrySyscall rep c : SMonad DetExt Unit) σ =
      (fl4CallKernel rep (.syscallEvent c) : SMonad DetExt Unit) (xflevIP σ x) := by
    unfold fl4KernelEntrySyscall
    rw [nd_gets_bind, nd_bind_one (xflev_ip_out hk)]
    rfl
  rw [e]

/-- **The entry pair**: related written states, and every run of the entry is a run of `fl4CallKernel` from them. -/
theorem xflev_entry_pair (aag : PASX L) (l : L) (rep : Bool) (c : Syscall) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hc : aag.canRead s.curThread) {x : Tcb} (ks : s.kheap s.curThread = some (.tcb x)) :
    ReadsEquivX aag (xflevIP s x) (xflevIP t x) ∧ AffectsEquivX aag l (xflevIP s x) (xflevIP t x) ∧
    (∀ a ∈ ((fl4KernelEntrySyscall rep c : SMonad DetExt Unit) s).1,
      ∃ e ∈ (xflEv rep (.syscallEvent c) (xflevIP s x)).1, ∃ tr u, XflFires tr e.2 u ∧ a ∈ ((xflExit) u).1) ∧
    (∀ b ∈ ((fl4KernelEntrySyscall rep c : SMonad DetExt Unit) t).1,
      ∃ e ∈ (xflEv rep (.syscallEvent c) (xflevIP t x)).1, ∃ tr v, XflFires tr e.2 v ∧ b ∈ ((xflExit) v).1) := by
  obtain ⟨kt, I, A⟩ := xflev_ip_rr aag l hI hA hc ks
  refine ⟨I, A, fun a ha => ?_, fun b hb => ?_⟩
  · rw [xflev_entry_split rep c ks] at ha
    exact xfl_callKernel_split rep _ ha
  · rw [xflev_entry_split rep c kt] at hb
    exact xfl_callKernel_split rep _ hb

/-- **The system-call entry along a common firing sequence**: `xflev_callKernel_rr` on the written states, for the split
runs of the entry (`xflev_entry_pair`). -/
theorem xflev_entry_rr [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (c : Syscall) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hc : aag.canRead s.curThread)
    {tc : Tcb} (ks : s.kheap s.curThread = some (.tcb tc))
    (h : EventPreX aag l (xflevIP s tc) (xflevIP t tc) (.syscallEvent c))
    (hs : XflevEvPre (xflevIP s tc) (.syscallEvent c)) (ht : XflevEvPre (xflevIP t tc) (.syscallEvent c))
    (hOk : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, XflOk aag l tr x.2 y.2)
    (hAw : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u)
    (hAwT : ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1, ChkPreX aag l a.2 b.2)
    (hArm : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ArmSwPreX aag l a'.2 b'.2)
    (hSc : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) a'.2.curThread (schedulable a'.2.curThread a'.2) a'.2.schedulerAction a'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) b'.2.curThread (schedulable b'.2.curThread b'.2) b'.2.schedulerAction b'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ u, XflFires tr x.2 u → ∀ z ∈ ((schedule : SMonad DetExt Unit) u).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1, ∀ v, XflFires tr y.2 v → ∀ z ∈ ((schedule : SMonad DetExt Unit) v).1, ActOneX aag z.2) :
    ∀ e ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ f ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1,
      ∀ u v, XflFires tr e.2 u → XflFires tr f.2 v → ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 := by
  obtain ⟨-, I, A⟩ := xflev_ip_rr aag l hI hA hc ks
  exact xflev_callKernel_rr aag l rep _ tr I A h hs ht hOk hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4Proofs.P4
