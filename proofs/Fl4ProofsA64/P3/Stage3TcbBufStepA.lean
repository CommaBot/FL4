/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB `set_ipc_buffer` of zero at the record** (the word write and the spec's
`threadSet tcbIpcBuffer := 0` after the buffer slot was emptied).

* **`bufStateA`** / **`bufStateVA`**: the spec state after the `threadSet` of zero / of a word.
* **`JStage3A.setIpcBuf_stepVA`**: the step below for any 1024-aligned word (`bufAl`).
* **`ipcBufOfA_buf_noneA`**: `ipcBufOfA` is `none` independently of the buffer field when it is `none`.
* **`JStage3A.setIpcBuf_stepA`**: the word at `[t + 3512]` set to 0 and the spec's buffer field set to 0 keep the record
  when the target's IPC-buffer cap is not a usable frame (the emptied slot): the buffer coverage is then vacuous for
  `t` (the relaxed `tcbIpcBuffer` keep of `of_ipcStepFlA`).

No named premise (`hnb` is the emptied slot). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.Stage3TcbRestartFrA
import Fl4ProofsA64.P3.Stage3TcbF0A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec state after `thread_set (tcb_ipc_buffer := 0)`. -/
def bufStateA (σ : State Unit) (t : ObjRef) (y : Tcb) : State Unit :=
  updKSc σ t (.tcb { y with tcbIpcBuffer := 0 })

/-- The spec state after `thread_set (tcb_ipc_buffer := v)` (`bufStateA` is `v = 0`). -/
def bufStateVA (σ : State Unit) (t : ObjRef) (y : Tcb) (v : U64) : State Unit :=
  updKSc σ t (.tcb { y with tcbIpcBuffer := v.bv })

theorem ipcBufOfA_buf_noneA {b : Bool} {y : Tcb} (v : Word) (h : ipcBufOfA b y = none) :
    ipcBufOfA b { y with tcbIpcBuffer := v } = none := by
  unfold ipcBufOfA at h ⊢
  split at h <;> rename_i heq <;> simp_all

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`set_ipc_buffer` of a 1024-aligned word at the record**, on an emptied buffer slot (module docstring). -/
theorem JStage3A.setIpcBuf_stepVA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hnb : ∀ b, ipcBufOfA b y = none) (v : U64) (hv : v.val % 1024 = 0) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s (wa t 3512#u64) v) ∧
      (SysL st H Z.Cs OS ia ie (L.wr s (wa t 3512#u64) v) → SymL st H Z.Cs (L.wr s (wa t 3512#u64) v) →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U (L.wr s (wa t 3512#u64) v) →
        J7A st (J7R2A st ar nA) Z H OS (L.wr s (wa t 3512#u64) v)
          (bufStateVA σ (specPtr t) y v) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          (L.wr s (wa t 3512#u64) v) a (bufStateVA σ (specPtr t) y v) m) := by
  set s' := L.wr s (wa t 3512#u64) v with hs'
  set σ' := bufStateVA σ (specPtr t) y v with hσ'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := Fl4ProofsA64.P1.obj.Tcb.set_ipc_buffer.blk (st := st) s t v (BXI.blk J.sys.ent.bxi) htT
    have e : obj.Tcb.set_ipc_buffer st t s v = ok s' := eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_ipc_buffer.wr s t v)
    rw [e, WP.spec_ok] at h
    exact h.1
  refine ⟨blk', fun sysl symL userOK j7 => ?_⟩
  have aM : Aligned (wa t 3512#u64) := field_aligned hta (K := 3512#u64) (by simp) (by simp)
  have vM : (wa t 3512#u64).val = t.val + 3512 := by
    show (wa t 3512#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3512#u64 : U64).val < 4096)]; rfl
  have w1 : WritesIn st s s' (fun b => b = wa t 3512#u64) := writesIn_wr aM
  have PF : PartFrA (st := st) N E Rp Z m s s' σ σ' :=
    tcbWord_partA (PartFrA.refl N E Rp Z m s σ) hP.e.tcb ht 3512#u64 (by decide) (by decide) (by decide) (by decide) aM
      v hy (y' := { y with tcbIpcBuffer := v.bv }) ⟨rfl, rfl, rfl⟩
  have F : SchedFrameA σ σ' := PF.fr
  have f0 : TcbF0WA Z.T (wa t 3512#u64) := ⟨t, ht, by omega, by omega, fun k hk => by omega⟩
  -- every TCB word but the written one
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u = t → K.val ≠ 3512) → L.mem s' (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => by
      have hua : TcbAddr u := J.sr.core.tcbs u hu
      refine mem_wr_ne' aM (field_aligned hua h1 h2) fun e => ?_
      have ev := congrArg UScalar.val e
      rw [vM, Notif.tfield_val hua h1] at ev
      have a1 : t.val % 4096 = 0 := hta.align
      have a2 : u.val % 4096 = 0 := hua.align
      by_cases hut : u = t
      · have h3' := h3 hut
        subst hut
        omega
      · have : u.val ≠ t.val := fun h => hut (UScalar.eq_of_val_eq h)
        omega
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbIpcBuffer := v.bv }) else σ.kheap q := by
    intro q
    simp only [hσ', bufStateVA, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ'.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧
      w = { z with tcbIpcBuffer := w.tcbIpcBuffer } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨{ y with tcbIpcBuffer := v.bv }, by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧
      w = { z with tcbIpcBuffer := w.tcbIpcBuffer } := by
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
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3512 → L.mem s' b = L.mem s b := fun b hb h =>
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
    intro u hu z b sb w hz hb hl
    by_cases hut : u = t
    · subst hut
      rw [key, if_pos rfl] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      exact absurd hb (by rw [ipcBufOfA_buf_noneA v.bv (hnb b)]; simp)
    · have hx : σ.kheap (specPtr u) = some (.tcb z) := by
        rw [key, if_neg (fun e => hut (specPtr_inj e))] at hz; exact hz
      have hb0 := hb
      have hib : IbSame (L := L) s s' u := by
        refine ⟨?_, ?_, ?_⟩
        · rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp) (fun h => absurd h hut)
        · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp) (fun h => absurd h hut)
        · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp) (fun h => absurd h hut)
      rw [lookup_ipc_buffer_sameA hib] at hl
      exact J.bufCover u hu z b sb w hx hb0 hl
  have bufAl : UtBufAlA Z.T σ' := fun u hu z hz => by
    by_cases hut : u = t
    · subst hut
      rw [key, if_pos rfl] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      exact hv
    · have hx : σ.kheap (specPtr u) = some (.tcb z) := by
        rw [key, if_neg (fun e => hut (specPtr_inj e))] at hz; exact hz
      exact J.bufAl u hu z hx
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc
    obtain ⟨w, hw, e⟩ := fwdT _ x hx
    exact ⟨w, hw, by rw [e]; exact hf⟩
  have mcp : McpRelA Z.T m (L.mem s') σ' :=
    J.mcp.congrA (fun u hu => ⟨tw u hu _ (by simp) (by simp) (fun _ => by simp),
      tw u hu _ (by simp) (by simp) (fun _ => by simp)⟩) fun u hu x hx => by
      obtain ⟨w, hw, e⟩ := fwdT _ x hx
      exact ⟨w, hw, by rw [e], by rw [e]⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    have ye : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact tw u hu _ (by simp) (by simp) (fun _ => by simp)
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
      exact tw u hu 3672#u64 (by simp) (by simp) (fun _ => by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tw u hu 3328#u64 (by simp) (by simp) (fun _ => by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (fun _ => by simp)
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨w, hw, e⟩ := fwdT u x h
      exact ⟨w, hw, by rw [e]⟩)
    (fun u w h => by
      obtain ⟨z, hz, e⟩ := bwdT u w h
      exact ⟨z, hz, by rw [e], by rw [e]⟩)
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
/-- **`set_ipc_buffer` of zero at the record** (module docstring). -/
theorem JStage3A.setIpcBuf_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hnb : ∀ b, ipcBufOfA b y = none) :
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s (wa t 3512#u64) 0#u64) ∧
      (SysL st H Z.Cs OS ia ie (L.wr s (wa t 3512#u64) 0#u64) → SymL st H Z.Cs (L.wr s (wa t 3512#u64) 0#u64) →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U (L.wr s (wa t 3512#u64) 0#u64) →
        J7A st (J7R2A st ar nA) Z H OS (L.wr s (wa t 3512#u64) 0#u64)
          (bufStateA σ (specPtr t) y) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          (L.wr s (wa t 3512#u64) 0#u64) a (bufStateA σ (specPtr t) y) m) :=
  J.setIpcBuf_stepVA ht hy hnb 0#u64 (by simp)

end

end

end Fl4ProofsA64.P3
