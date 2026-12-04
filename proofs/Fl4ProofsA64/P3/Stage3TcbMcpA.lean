/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB SetMCPriority at the record**.

* **`JStage3A.setMcp_stepA`**: the one-word write of the target's MCP and the spec's `set_mcpriority` keep the record
  (`of_stepFinA`; every other relation reads neither the word nor the field).
* **`JSyscallA.setMcpA`**: `decode_invocation` on a Thread cap with the SetMCPriority label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall). The decode succeeds (`he`, `hp`, `hac`, `hle`); the `Err` returns are not lifted.
New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3TcbRestartFrA
import Fl4ProofsA64.P3.Stage3TcbF0A
import Fl4ProofsA64.P3.TcbInvokeMcpA
import Fl4ProofsA64.P3.DelScStallA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec state after `set_mcpriority`. -/
def mcpStateA (σ : State Unit) (t : ObjRef) (y : Tcb) (p : Priority) : State Unit :=
  updKSc σ t (.tcb { y with tcbMcpriority := p })

/-- The FL4 SetMCPriority invocation on a TCB runs to `set_mcpriority`'s state. -/
theorem setMcp_invokeA {σ : State Unit} {t auth : U64} {slot : CslotPtr} {y : Tcb} (p : Priority)
    (hk : σ.kheap (specPtr t) = some (.tcb y)) :
    (fl4InvokeTcb (.threadControlSched (specPtr t) slot none (some (p, specPtr auth)) none none)).run σ =
      ({(.ok [], mcpStateA σ (specPtr t) y p)}, False) := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  have hset : setMcpriority (Z := Unit) (specPtr t) p σ = ({((), mcpStateA σ (specPtr t) y p)}, False) :=
    threadSet_eqSc _ hk
  rw [run_bind_okD (run_returnOkD () σ), run_bind_okD (run_liftE_stD hset)]
  rw [run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`set_mcp` at the record** (module docstring). -/
theorem JStage3A.setMcp_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t p : U64} (ht : t ∈ Z.T) (hp : p.val < 256) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s (mcpA t) p) ∧
      (SysL st H Z.Cs OS ia ie (L.wr s (mcpA t) p) → SymL st H Z.Cs (L.wr s (mcpA t) p) →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U (L.wr s (mcpA t) p) →
        J7A st (J7R2A st ar nA) Z H OS (L.wr s (mcpA t) p)
          (mcpStateA σ (specPtr t) y (BitVec.ofNat 8 p.val)) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          (L.wr s (mcpA t) p) a (mcpStateA σ (specPtr t) y (BitVec.ofNat 8 p.val)) m) := by
  set s' := L.wr s (mcpA t) p with hs'
  set σ' := mcpStateA σ (specPtr t) y (BitVec.ofNat 8 p.val) with hσ'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := Fl4ProofsA64.P1.obj.Tcb.set_mcp.blk (st := st) s t p (BXI.blk J.sys.ent.bxi) htT
    have e : obj.Tcb.set_mcp st t s p = ok s' := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_mcp.wr s t p)
    rw [e, WP.spec_ok] at h
    exact h.1
  refine ⟨blk', fun sysl symL userOK j7 => ?_⟩
  have aM : Aligned (mcpA t) := field_aligned hta (K := 3440#u64) (by simp) (by simp)
  have vM : (mcpA t).val = t.val + 3440 := by
    show (wa t 3440#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3440#u64 : U64).val < 4096)]; rfl
  have w1 : WritesIn st s s' (fun b => b = mcpA t) := writesIn_wr aM
  have PF : PartFrA (st := st) N E Rp Z m s s' σ σ' :=
    tcbSetMCPriority_partA (PartFrA.refl N E Rp Z m s σ) hP.e.tcb ht p _ hy
  have F : SchedFrameA σ σ' := PF.fr
  have f0 : TcbF0WA Z.T (mcpA t) := ⟨t, ht, by omega, by omega, fun k hk => by omega⟩
  -- every TCB word but the written one
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3440 → L.mem s' (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => by
      have hua : TcbAddr u := J.sr.core.tcbs u hu
      refine mem_wr_ne' aM (field_aligned hua h1 h2) fun e => ?_
      have ev := congrArg UScalar.val e
      rw [vM, Notif.tfield_val hua h1] at ev
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      omega
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbMcpriority := BitVec.ofNat 8 p.val }) else σ.kheap q := by
    intro q
    simp only [hσ', mcpStateA, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ'.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧
      w = { z with tcbMcpriority := w.tcbMcpriority } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨{ y with tcbMcpriority := BitVec.ofNat 8 p.val }, by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbMcpriority := w.tcbMcpriority } := by
    intro q w h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨w, h, rfl⟩
  have SR : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable w1 (fun b hb => hb ▸ f0WordOffReadA J.sr.toSchedSRN f0) ?_ ?_
    · refine
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun q x k h => (keepO q _ h (fun _ e => by cases e)).trans h.symm
          tcb := fun q x h => by
            obtain ⟨w, hw, e⟩ := fwdT q x h
            exact ⟨w, hw, by rw [e], by rw [e], by rw [e]⟩
          scBack := fun q x k h => (backO q _ h (fun _ e => by cases e)).trans h.symm
          tcbBack := fun q w h => by
            obtain ⟨z, hz, -⟩ := bwdT q w h
            exact ⟨z, hz⟩
          ntfnBack := fun q z h => ⟨z, backO q _ h (fun _ e => by cases e), rfl⟩ }
    · intro q x z hx hz
      obtain ⟨w, hw, e⟩ := fwdT q x hx
      rw [hz] at hw
      cases hw
      refine Or.inl ⟨by rw [e], fun h => ?_⟩
      rw [e] at h
      exact h
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3440 → L.mem s' b = L.mem s b := fun b hb h =>
    mem_wr_ne' aM hb fun e => h (by rw [← e]; exact vM)
  have feE : FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb fun h => ?_
    have inT : t.val ≤ b.val ∧ b.val < t.val + 4096 := by omega
    rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨u, hu, h1⟩ | h1
    · have := hP.e.et e he t ht; omega
    · have := hP.e.rt r hr t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      rcases h1 with h1 | h1
      · unfold Endp.TF TOffN at h1
        omega
      · unfold TL at h1
        omega
    · have := hP.e.bt _ h1 t ht; omega
  have kvE : Endp.KView σ σ' := by
    refine ⟨fun q z h => keepO q _ h (fun _ e => by cases e), fun q z h => ⟨z, keepO q _ h (fun _ e => by cases e), rfl⟩,
      fun q z h => ?_, F.2.2⟩
    obtain ⟨w, hw, e⟩ := fwdT q z h
    exact ⟨w, hw, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame hP.e feE kvE
  have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
    intro b hb hf
    refine off b hb fun h => ?_
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
    · have := hP.n.disj q hq t ht; omega
    · have hua := hP.e.tcb u hu
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
          b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rw [h1] <;>
          simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
            Notif.prevEp_eq] <;>
          rw [Notif.tfield_val hua] <;> simp
      omega
  have kvN : Notif.KView σ σ' := by
    refine ⟨fun q z h => keepO q _ h (fun _ e => by cases e), fun q z h => ?_⟩
    obtain ⟨w, hw, e⟩ := fwdT q z h
    refine ⟨w, hw, by rw [e], by rw [e]; rfl, by rw [e]⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := J.ntfn.frame hP.n feN kvN
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have dis := hP.e.rt r hr t ht
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by unfold Aligned; rw [hv]; omega) (by omega)
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have bufCover : BufCover st Z.T Bf s' σ' := by
    intro u hu z b sb v hz hb hl
    obtain ⟨x, hx, e⟩ := bwdT _ z hz
    have hb0 : ipcBufOfA b x = some sb := by
      rw [e] at hb
      exact hb
    have hib : IbSame (L := L) s s' u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
      · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu x b sb v hx hb0 hl
  have bufAl : UtBufAlA Z.T σ' := fun u hu z hz => by
    obtain ⟨x, hx, e⟩ := bwdT _ z hz
    rw [e]; exact J.bufAl u hu x hx
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc
    obtain ⟨w, hw, e⟩ := fwdT _ x hx
    exact ⟨w, hw, by rw [e]; exact hf⟩
  have mcp : McpRelA Z.T m (L.mem s') σ' := tcbMcpRel_writeA hP.e.tcb ht J.mcp hy hp
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    have ye : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact tw u hu _ (by simp) (by simp) (by simp)
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hc z k h q hq => ?_⟩
    · obtain ⟨x, hx, e1⟩ := J.yieldRel.tcb u hu
      obtain ⟨w, hw, e⟩ := fwdT _ x hx
      exact ⟨w, hw, by rw [ye u hu, e]; exact e1⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, z, k, hz, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, z, k, keepO _ _ hz (fun _ e => by cases e), e⟩
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc z k (backO _ _ h (fun _ e => by cases e)) q hq
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have sinv : SInvXA σ' m n := by
    refine J.sinv.of_fr
      { tcb := fun q x h => by
          obtain ⟨w, hw, e⟩ := fwdT q x h
          exact ⟨w, hw, by rw [e], by rw [e], by rw [e]⟩
        tcb' := fun q w h => by
          obtain ⟨z, hz, e⟩ := bwdT q w h
          exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩
        sc := fun q z k => ⟨fun h => backO q _ h (fun _ e => by cases e), fun h => keepO q _ h (fun _ e => by cases e)⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl
        time := rfl
        cons := rfl } ?_
    exact J.sinv.irqN.updTcbA hy rfl
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, hs⟩ := J.sidle.f3 c hc
        obtain ⟨w, hw, e⟩ := fwdT _ x hx
        exact ⟨w, hw, by rw [e]; exact hs⟩
      f4 := fun z k h => J.sidle.f4 z k (backO _ _ h (fun _ e => by cases e))
      f5 := fun q z k h => J.sidle.f5 q z k (backO _ _ h (fun _ e => by cases e))
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [key, if_pos e, e, hy]
          rfl
        · rw [key, if_neg e]
      f7 := fun y k h => J.sidle.f7 y k (backO _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := J.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0
      idleBound := fun c hc => by
        have h0 := J.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0 }
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw u hu 3672#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp)
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨w, hw, e⟩ := fwdT u x h
      exact ⟨w, hw, by rw [e]⟩)
    (fun u w h => by
      obtain ⟨z, hz, e⟩ := bwdT u w h
      exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩)
  have Qk : QKeepA σ σ' := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · exact ⟨o, h, QObjA.refl o⟩
  exact J.of_stepFinA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) PF.wr F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 SR ep ntfn reply bufCover bufAl idle mcp yr sinv sidle
    rv blkQ sv

set_option maxHeartbeats 2000000 in
/-- **TCB SetMCPriority at a syscall entry** (module docstring). -/
theorem JSyscallA.setMcpA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetMCPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), L.wr s1 (mcpA t) p, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact tcbSetMCPriority_postA hstall he hp ha hle hr
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have R := J1.setMcp_stepA (st := st) ht hWidth hy
  obtain ⟨-, K⟩ := R
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (mcpStateA σ1 (specPtr t) y (BitVec.ofNat 8 p.val)) m
  have J2 := K sysl symL userOK j7
  refine ⟨xc, σ1, _, _, hkc, rfl, hsp, fun κs => ?_, hdec, Z.Q, Z.R, J2, Sched.BodyEndA.ofTcbUpd J hkc hy rfl⟩
  rw [setMcp_invokeA _ hy]
  rfl

end

end

end Fl4ProofsA64.P3
