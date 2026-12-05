/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority at the record** (the priority write of a thread in no
ready queue and no IPC queue).

* **`JStage3A.prioWr_stepA`**: FL4's `PRIO` word write and the spec's `thread_set_priority` keep the record, given
  P1's facts at the new state. Glue `JStage3A.of_ipcStepUSA` (`IpcKeepA` lets the priority change); the queue
  invariant by `IpcSortedA.of_reorder` (every IPC queue kept, the thread in none); `SchedSRA` by
  `SchedSRA.prioWrA`; `EpStateRel` / `NtfnStateRel` by their `prioWrA`.
* **`JSyscallA.setPrioInactiveA`**: `decode_invocation` on a Thread cap with the SetPriority label for an inactive
  target at a syscall entry (`tcbSetPriority_inactivePerformA` for the program and the spec).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall). The decode succeeds (`he`, `hp`, `hac`, `hle`); the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3PrioSchedA
import Fl4ProofsA64.P3.Stage3PrioIpcA
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.Stage3IpcGlueUA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec state after `thread_set_priority`. -/
def prioStateA (σ : State Unit) (t : ObjRef) (y : Tcb) (p : Priority) : State Unit :=
  updKSc σ t (.tcb { y with tcbPriority := p })

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The priority write at the record, for any post state that differs from the entry by the priority of `t` and
by the ready queues and the scheduler action** (the relations given at the post state). -/
theorem JStage3A.prioG_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t v : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4) (hnb : ∀ p, y.tcbState ≠ .blockedOnNotification p)
    {s' : S} {σ' : State Unit} {Q : U64 → U64 → List U64}
    (key : ∀ q, σ'.kheap q = if q = specPtr t then some (.tcb { y with tcbPriority := BitVec.ofNat 8 v.val })
      else σ.kheap q)
    (eσ : σ' = { prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with
      readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction })
    (wN : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b))
    (tw : ∀ u ∈ Z.T, ∀ O : U64, (O.val < 224 ∨ O.val ∈ [3328, 3336, 3440, 3456, 3472, 3512, 3672]) → O.val % 8 = 0 →
      L.mem s' (wa u O) = L.mem s (wa u O))
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (SR : SchedSRA st { Z with Q := Q } m κ s' σ') (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ') (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n) (sv : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a σ' m := by
  set y' : Tcb := { y with tcbPriority := BitVec.ofNat 8 v.val } with hy'
  have um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [eσ]; rfl
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ'.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨y', by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q w h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨w, h, rfl⟩
  have HS : SpecSchedA σ σ' :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · subst e
          exact Or.inr (Or.inl ⟨y, y', hy, by rw [key, if_pos rfl], rfl, rfl, rfl⟩)
        · exact Or.inl (by rw [key, if_neg e])
      irqS := by rw [eσ]; rfl, irqN := by rw [eσ]; rfl, asid := by rw [eσ]; rfl, vcur := by rw [eσ]; rfl
      cdt := by rw [eσ]; rfl, orig := by rw [eσ]; rfl }
  have SSz : SSzA σ σ' := fun p z k h => ⟨z, backO _ _ h (fun _ c => by cases c)⟩
  have hqE := not_queued_codeA J.ep ht hy hcq
  have hqN := Notif.not_member J.ntfn ht hy hnb
  have Qk : QBlkA (specPtr '' E) (specPtr '' N) σ σ' := by
    refine ⟨J.ipcSorted.of_reorder (t := specPtr t) (yt := y') (by rw [key, if_pos rfl])
      (fun q z e h => ?_) (fun q w e h => ?_) (fun p hp x' h => ?_) (fun p hp x' h => ?_),
      fun hA p z k h ne => hA p z k (backO _ _ h (fun _ c => by cases c)) ne,
      fun p z h => ⟨z, backO _ _ h (fun _ c => by cases c), id⟩, by rw [eσ]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
    · rw [key, if_neg e] at h
      exact ⟨w, h, rfl⟩
    · obtain ⟨e, he, rfl⟩ := hp
      have h0 := backO _ _ h (fun _ c => by cases c)
      exact ⟨x', h0, Or.inl ⟨List.Sublist.refl _, hqE e he x' h0⟩⟩
    · obtain ⟨q, hq, rfl⟩ := hp
      have h0 := backO _ _ h (fun _ c => by cases c)
      exact ⟨x', h0, Or.inl ⟨List.Sublist.refl _, hqN q hq x' h0⟩⟩
  have K : IpcKeepA σ σ' :=
    ⟨fun p z h => by
      obtain ⟨w, hw, e⟩ := fwdT p z h
      exact ⟨w, hw, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
     fun p z k h => ⟨z, k, keepO _ _ h (fun _ c => by cases c), rfl⟩,
     fun p z k h => ⟨z, k, backO _ _ h (fun _ c => by cases c), rfl⟩⟩
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tw u hu 3672#u64 (Or.inr (by simp)) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (Or.inr (by simp)) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (Or.inr (by simp)) (by simp)
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  exact J.of_ipcStepUSA (Q := Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk
    (fun _ _ => by rw [um]) (fun _ _ => rfl) bxi sysl symL userOK j7 SR ep ntfn reply J.deadExt.reply K
    (fun u hu O h1 h2 => tw u hu O (by
      rcases h1 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])) h2) sinv sidle rv blkQ sv

set_option maxHeartbeats 4000000 in
/-- **The priority write at the record** (module docstring). -/
theorem JStage3A.prioWr_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t v : U64} (ht : t ∈ Z.T) (hv : v.val < 256) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4) (hnb : ∀ p, y.tcbState ≠ .blockedOnNotification p)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s (prioA t) v))
    (sysl : SysL st H Z.Cs OS ia ie (L.wr s (prioA t) v)) (symL : SymL st H Z.Cs (L.wr s (prioA t) v))
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U (L.wr s (prioA t) v))
    (j7 : J7A st (J7R2A st ar nA) Z H OS (L.wr s (prioA t) v) (prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val)) m) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
      (L.wr s (prioA t) v) a (prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val)) m := by
  set s' := L.wr s (prioA t) v with hs'
  set y' : Tcb := { y with tcbPriority := BitVec.ofNat 8 v.val } with hy'
  set σ' := prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with hσ'
  have hP := J.iplaced
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have aP : Aligned (prioA t) := (a_prio hta).1
  have vP := val_prio hta
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3448 → L.mem s' b = L.mem s b := fun b hb h =>
    mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  have w1 : WritesIn st s s' (fun b => b = prioA t) := writesIn_wr aP
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3448 →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 => by
    have hua : TcbAddr u := J.sr.core.tcbs u hu
    refine off _ (field_aligned hua h1 h2) ?_
    rw [Notif.tfield_val hua h1]
    by_cases e : u = t
    · subst e; omega
    · have := tcb_disj hP.e ht hu e
      omega
  have key : ∀ q, σ'.kheap q = if q = specPtr t then some (.tcb y') else σ.kheap q := by
    intro q
    simp only [hσ', prioStateA, updKSc_kheap, Function.update_apply]
    rfl
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ'.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨y', by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbPriority := w.tcbPriority } := by
    intro q w h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨w, h, rfl⟩
  -- the write set
  have wN : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    w1.mono fun b hb => Or.inl (Or.inl (Or.inr (Endp.tcbStepWA_of_off hP.e.tcb ht 3448 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hb]; exact vP))))
  have SR : SchedSRA st Z m κ s' σ' := J.sr.prioWrA ht hy hq0 hv
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := EpStateRel.prioWrA J.ep hP.e ht hy hv
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := NtfnStateRel.prioWrA J.ntfn hP.n hP.e ht hy hv
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have dis := hP.e.rt r hr t ht
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv' : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact off _ (by unfold Aligned; rw [hv']; omega) (by omega)
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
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
        act := rfl, time := rfl, cons := rfl } ?_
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
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨w, hw, e⟩ := fwdT u x h
      exact ⟨w, hw, by rw [e]⟩)
    (fun u w h => by
      obtain ⟨z, hz, e⟩ := bwdT u w h
      exact ⟨z, hz, by rw [e], by rw [e]⟩)
  exact J.prioG_stepA (Q := Z.Q) ht hy hcq hnb key rfl wN
    (fun u hu O h1 h2 => by
      have h1' : O.val < 224 ∨ O.val = 3328 ∨ O.val = 3336 ∨ O.val = 3440 ∨ O.val = 3456 ∨ O.val = 3472 ∨ O.val = 3512 ∨
          O.val = 3672 := by simpa using h1
      exact tw u hu O (by omega) h2 (by omega))
    bxi sysl symL userOK j7 SR ep ntfn reply sinv sidle sv

set_option maxHeartbeats 4000000 in
/-- **TCB SetPriority of an inactive thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setPrioInactiveA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (hin : y.tcbState = .inactive) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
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
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  -- the target is not the current thread (inactive vs running)
  have htc : specPtr t ≠ σ.curThread := fun e => by
    have ec : t = L.curW s := specPtr_inj (e.trans J.sr.sch.curThread)
    obtain ⟨z, hz, r0⟩ := J.ep.tcb t ht
    rw [hy] at hz; cases hz
    have h := J.running
    rw [← ec] at h
    have c := r0.st
    rw [hin] at c
    unfold Fl4ProofsA64.P1.Runnable at h
    rcases h with h | h | h <;> rw [show Fl4ProofsA64.P1.stA t = stA t from rfl] at * <;>
      simp_all [Notif.tsCode, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM]
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne htc]; exact hy
  have hSt : StEqA Z.T (L.mem s1) σ1 := fun u hu z hz => (J1.ep.at_tcb hu hz).st
  have P := fun κs : CslotPtr => tcbSetPriority_inactivePerformA (slot := κs) (T := Z.T) (ctx := ⟨len, buf, call, slot, extra⟩)
    hstall he hp ha hle hr J.mcp haT hSt ht hy1 hin
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  -- the target is in no ready queue
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff t ht)
    have y := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnq : ∀ d q, specPtr t ∉ σ1.readyQueues d q := fun d q hm => by
    obtain ⟨z, hz, hr⟩ := J1.sr.run.1 d q _ hm
    rw [hy1] at hz; cases hz
    rw [hin] at hr; cases hr
  have hq0 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := J1.sr.toSchedSRN.qBit0 ht hon1 hnq
  -- BlkOK at the end of set_priority
  have hsp1 : sched.set_priority st s1 t p = ok (L.wr s1 (prioA t) p) := by
    have hWord := hSt t ht y hy1
    rw [hin] at hWord
    have hZero : L.mem s1 (stA t) = 0#u64 := UScalar.eq_of_val_eq hWord
    rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s1 t), bind_ok, hZero]
    simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART,
      sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND,
      sched.TS_BLOCKED_ON_NTFN, ite_false]
    exact eq_of_spec_fd (obj.Tcb.set_prio.spec s1 t p)
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), L.wr s1 (prioA t) p, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbSetPriority_postA hstall he hp ha hle hr,
      hsp1, bind_ok]
  have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  have hcurNe : t ≠ L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) := fun e => htc (by
    rw [show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s1 from rfl] at e
    rw [e, ← J1.sr.sch.curThread]
    rfl)
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s1 (prioA t) p) := by
    have h := sched.set_priority.blk (st := st) s1 t p (BXI.blk J1.sys.ent.bxi) htH hWidth
      (fun e => absurd e hcurNe) (fun e => absurd e hcurNe) (fun e => absurd e hcurNe)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (prioStateA σ1 (specPtr t) y (BitVec.ofNat 8 p.val)) m
  have J2 := J1.prioWr_stepA (st := st) ht hWidth hy1 hq0
    (by rw [hin]; simp [Notif.tsCode]) (fun q h => by rw [hin] at h; cases h)
    (BlkOK.bxi blk) sysl symL userOK j7
  refine ⟨xc, σ1, _, _, hkc, rfl, hsp, fun κs => ?_, hdec, J2, Sched.BodyEndA.ofTcbUpd J hkc hy1 rfl⟩
  have e := (P κs).2.1
  rw [e]
  rfl

end

end

end Fl4ProofsA64.P3
