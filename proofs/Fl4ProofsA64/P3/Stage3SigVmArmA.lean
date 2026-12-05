/-
P3 (aarch64, A64-P3 asmsig): **`send_signal` on an idle notification whose bound thread runs a guest, at the record**
(`JStage3A.sigVmA`), in the shape of `JStage3A.irqSignalQuietA`: the fires loop's and the interrupt entry's
guest-running arm. From `send_signal_vmA`, the stall being a no-op on one core.

Named premises: [P] `ArchTotal`, `hmb`, `hmax`, `htu`; `hCs`; [S] `numNodes = 1`.

New module.
-/
import Fl4ProofsA64.P3.Stage3SignalVmA
import Fl4ProofsA64.P3.Stage3SigWakeAnyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The guest-running signal arm at the record** (module docstring). -/
theorem JStage3A.sigVmA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hvm : VmSigA σ x) (badge : U64) :
    notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧ ∃ x',
      sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), updK σ (specPtr p) (.notification x'))}, False) ∧
      (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 →
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.1 a (updK σ (specPtr p) (.notification x')) m) ⦄ := by
  obtain ⟨hidle, t, y, hbound, hy, hrun⟩ := hvm
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have hx := J.ntfn.at_ntfn hp hk
  obtain ⟨hb0, -⟩ := optRef_some (hx.bound ▸ hbound)
  have hbT := hx.bound_mem hb0
  have pH : H p = some .ntfn := J.utIpc.ntfn p hp
  have rv1 : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi)
    (show p ∈ H.ntfns from pH) pH rv1
  have body := send_signal_vmA (st := st) (ar := ar) J.iplaced.n s a σ J.ntfn hp hk hidle hbound hy hrun badge
    (fun s' w => J.stall_after_ntfnWrA hCs h1 hp hbT w)
  refine WP.spec_mono (WP.spec_and body rvi) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, hs, R', w⟩, rv'⟩
  simp only [WP.uncurry'_pair] at ha R' w rv' ⊢
  subst ha
  refine ⟨rfl, quietNtfnA x badge.bv, hs, fun sysl symL bxi => ?_⟩
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w.mono fun c h => Or.inr (Or.inl ⟨p, hp, h.1, by unfold NObjW at h; omega⟩)
  have nq : ∀ q, x.ntfnObj ≠ .waitingNtfn q := fun q e => by rw [hidle] at e; cases e
  exact J.of_ntfnQuietA hcore hmb hmax htu hp hk nq badge.bv w R' bxi (J.tcbs ▸ rv') sysl symL
    (J.sys.ent.user.ksb w.1) (J.j57_stepNWA wN _).2

end

end

end Fl4ProofsA64.P3
