/-
P3 (aarch64, A64 P6 guest-A, Wave-11 slot 3, E4/E11 stage 2, part 1): **the unbound spec state and `vb`'s liveness.**

`σub` is the post-`schedule` spec state `richWSA` with the root TCB's `tcbVcpu` and `vb`'s `vcpuTcb` cleared, the spec side of
`rwvmUbS` (`P3/A64WitRichVm1A`). `rwvm2_hkv0` / `rwvm2_hkt0` / `rwvm2_hrun0` are the spec-heap premises of
`vcpu_enter_run_vm_stage3A` at it, `rwvm2_hvc_live` its `¬ DeadA` premise at `rwvmUbS S2`.

Part 2 (`rwvm2_unbind_stage3A`): `JStage3A` across the two-write unbind `root+3664 := 0`, `vb+0 := 0` (spec: `root.tcbVcpu := none`, `vb.vcpuTcb := none`) for any record `J`, via `JStage3A.of_vcpuStepA`.

Hypotheses: `lay1` (part 1); `SActA`, `hNoSw`, root bound to `vb` (part 2). Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichVm1A
import Fl4ProofsA64.P3.Stage3T3ArmsVcpuRunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw

/-- **The unbound spec state**: the root TCB has no VCPU, `vb` no TCB. -/
def rwvm2S (σ : Fl4SpecA64.State Unit) (x : Fl4SpecA64.Tcb) (v : Fl4SpecA64.Vcpu) : Fl4SpecA64.State Unit :=
  updKSc (updKSc σ (specPtr (bwv RTb)) (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := none } }))
    (specPtr (bwv VBn)) (.archObj (.vcpu { v with vcpuTcb := none }))

theorem rwvm2_sp_ne : specPtr (bwv RTb) ≠ specPtr (bwv VBn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vRT', vVB] at this; omega

theorem rwvm2_hkv0 (σ : Fl4SpecA64.State Unit) (x : Fl4SpecA64.Tcb) (v : Fl4SpecA64.Vcpu) :
    (rwvm2S σ x v).kheap (specPtr (bwv VBn)) = some (.archObj (.vcpu { v with vcpuTcb := none })) :=
  updKSc_same _ _ _

theorem rwvm2_hkt0 (σ : Fl4SpecA64.State Unit) (x : Fl4SpecA64.Tcb) (v : Fl4SpecA64.Vcpu) :
    (rwvm2S σ x v).kheap (specPtr (bwv RTb)) =
      some (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := none } }) := by
  unfold rwvm2S
  rw [Fl4ProofsA64.P3.Vcpu.updKSc_other _ rwvm2_sp_ne]
  exact updKSc_same _ _ _

theorem rwvm2_hrun0 : Fl4SpecA64.runnable (witTcbRA c0).tcbState = true := by
  first | rfl | decide | simp [witTcbRA, rootTcbBA, rootTcbA]

/-- `vb` is live at the unbound store: the root CNode slot `58 + 1` still holds its `Vcpu` cap. -/
theorem rwvm2_hvc_live : ¬ DeadA bst (richOS KB IB 1) .vcpu (rwvmUbS S2) (bwv VBn) := by
  intro hd
  have hv : (bwv (vcLo 1 + 32 * 0)).val = vcLo 1 + 32 * 0 := bwv_val (by norm_num)
  have hmem : bwv (vcLo 1 + 32 * 0) ∈ richOS KB IB 1 :=
    Or.inl (Or.inr ⟨58 + 1 + 0, by omega, by rw [hv] <;> omega⟩)
  refine hd _ hmem ?_
  have h8 : (wa (bwv (vcLo 1 + 32 * 0)) 8#u64).val = vcLo 1 + 32 * 0 + 8 := by
    rw [wa_valm, hv]; simp <;> norm_num
  have e : capA bst (rwvmUbS S2) (bwv (vcLo 1 + 32 * 0)) = capA bst (richS KB IB 1 r now mt sl uw) (bwv (vcLo 1 + 32 * 0)) := by
    unfold capA
    rw [rwvmUb_keep (by rw [hv]; norm_num) (by rw [hv]; norm_num),
      rwvmUb_keep (by rw [h8]; norm_num) (by rw [h8]; norm_num),
      ks_keep (Or.inr (Or.inl ⟨by rw [hv]; norm_num, by rw [hv]; norm_num⟩)),
      ks_keep (Or.inr (Or.inl ⟨by rw [h8]; norm_num, by rw [h8]; norm_num⟩))]
  rw [e, capR_vc (kb := KB) (ib := IB) (nc := 1) (k := 0) (by norm_num) hv (by rw [hv]; norm_num)]
  simp [vcC, NamesDA]

end

end Fl4ProofsA64.P3.Wit.RP

/-! ## The unbind step on `JStage3A` (generic over the record) -/

namespace Fl4ProofsA64.P3
open fl4_core_a64

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section unbind

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem rwvm2_wz (x : U64) : wa x 0#u64 = x :=
  UScalar.eq_of_val_eq (by rw [wa_valP]; change (x.val + 0) % 2 ^ 64 = x.val; simp [Nat.mod_eq_of_lt x.bv.isLt])

set_option maxHeartbeats 1600000 in
theorem rwvm2_unbind_stage3A {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hSAct : SActA σ)
    {ct vc : U64} (hct : ct ∈ Z.T) (hvc : vc ∈ Z.V)
    (hbind : L.mem s (wa ct 3664#u64) = vc) (hback : L.mem s vc = ct)
    {x0 : Fl4SpecA64.Tcb} {v0 : Fl4SpecA64.Vcpu}
    (hkt0 : σ.kheap (specPtr ct) = some (.tcb x0)) (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0))) :
    let s1 := L.wr (L.wr s (wa ct 3664#u64) 0#u64) vc 0#u64
    let σ1 := updKSc (updKSc σ (specPtr ct) (.tcb { x0 with tcbArch := { x0.tcbArch with tcbVcpu := none } }))
      (specPtr vc) (.archObj (.vcpu { v0 with vcpuTcb := none }))
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m ∧
    (∀ u, σ1.schedulerAction ≠ .switchThread u) := by
  intro s1 σ1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hVcP := J.vcPlacedA W
  have R6 := J.vcpuRec6A
  have hne_sp : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv0] at hkt0; cases hkt0
  have hHS : VcpuSpecStepA H σ σ1 false :=
    VcpuSpecStepA.ofKey rfl (fun p => by
       by_cases e : p = specPtr vc
       · subst e
         exact Or.inr (Or.inr ⟨v0, _, hkv0, updKSc_same _ _ _, by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
       · by_cases e2 : p = specPtr ct
         · subst e2
           refine Or.inr (Or.inl ⟨x0, { x0 with tcbArch := { x0.tcbArch with tcbVcpu := none } }, hkt0, ?_, ?_⟩)
           · exact (Fl4ProofsA64.P3.Vcpu.updKSc_other _ hne_sp).trans (updKSc_same _ _ _)
           · constructor <;> first | rfl | exact fun _ _ => rfl
         · exact Or.inl ((Fl4ProofsA64.P3.Vcpu.updKSc_other _ e).trans (Fl4ProofsA64.P3.Vcpu.updKSc_other _ e2))) (fun _ h => absurd rfl h)
  have alc : Aligned (wa ct 3664#u64) := aligned_wa (hVcP.al_t ct hct) 3664#u64 (by decide)
  have alv : Aligned vc := hVcP.vc_al hvc
  have hw : WritesIn st s s1 (VcpuWrFootA st false Z OS s) :=
    ⟨(L.ksb_wr _ _ _).trans (L.ksb_wr _ _ _), (L.cpu_wr _ _ _).trans (L.cpu_wr _ _ _), fun q hqa hnf => by
      rw [mem_wr_neA alv hqa (fun e => hnf (Or.inl ⟨vc, hvc, Or.inl e.symm⟩)),
        mem_wr_neA alc hqa (fun e => hnf (Or.inr (Or.inl ⟨ct, hct, 3664#u64, by decide, Or.inr (Or.inl rfl), e.symm⟩)))]⟩
  have osk : OSKeep st OS s s1 := osKeep_of_vcpuWrCoreA (J.toVcpuCoreA hNoSw) R6.vcOS R6.frOff hw
  have hvc_wc : vc ≠ wa ct 3664#u64 := by
    have := hVcP.disj_tcb vc hvc ct hct 0#u64 3664#u64 (by decide) (by decide)
    rwa [rwvm2_wz] at this
  have mv : L.mem s1 vc = 0#u64 := L.mem_wr_same alv
  have mc : L.mem s1 (wa ct 3664#u64) = 0#u64 := by
    rw [mem_wr_neA alv alc hvc_wc]; exact L.mem_wr_same alc
  have hfits : ∀ t ∈ Z.T, TcbAddr t := fun t ht => J.iplaced.e.tcb t ht
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (t = ct → K.val ≠ 3664) →
      L.mem s1 (wa t K) = L.mem s (wa t K) := fun t ht K hK hK8 hne => by
    have hal := field_aligned (hfits t ht) hK hK8
    have n1 : vc ≠ wa t K := by
      have := hVcP.disj_tcb vc hvc t ht 0#u64 K (by decide) hK
      rwa [rwvm2_wz] at this
    have n2 : wa ct 3664#u64 ≠ wa t K :=
      tfield_ne (hfits ct hct) (hfits t ht) (by decide) hK (fun e h => hne e.symm (by
        have h' : (3664 : Nat) = K.val := h
        omega))
    rw [mem_wr_neA alv hal n1, mem_wr_neA alc hal n2]
  have vw : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (v = vc → o.val ≠ 0) →
      L.mem s1 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 hne => by
    have hal := aligned_wa (hVcP.vc_al hv) o ho8
    have n1 : vc ≠ wa v o := by
      by_cases e : v = vc
      · subst e
        have := hVcP.same_vcpu_ne hv (o₁ := 0#u64) (by decide) ho (fun h => hne rfl (by rw [← h]; rfl))
        rwa [rwvm2_wz] at this
      · have := hVcP.disj_vcpu hvc hv (Ne.symm e) (ov₁ := 0#u64) (ov₂ := o) (by decide) ho
        rwa [rwvm2_wz] at this
    have n2 : wa ct 3664#u64 ≠ wa v o := (hVcP.disj_tcb v hv ct hct o 3664#u64 ho (by decide)).symm
    rw [mem_wr_neA alv hal n1, mem_wr_neA alc hal n2]
  have kv : σ1.kheap (specPtr vc) = some (.archObj (.vcpu { v0 with vcpuTcb := none })) := updKSc_same _ _ _
  have kt : σ1.kheap (specPtr ct) = some (.tcb { x0 with tcbArch := { x0.tcbArch with tcbVcpu := none } }) :=
    (Fl4ProofsA64.P3.Vcpu.updKSc_other _ hne_sp).trans (updKSc_same _ _ _)
  have ko : ∀ p, p ≠ specPtr vc → p ≠ specPtr ct → σ1.kheap p = σ.kheap p := fun p h1 h2 =>
    (Fl4ProofsA64.P3.Vcpu.updKSc_other _ h1).trans (Fl4ProofsA64.P3.Vcpu.updKSc_other _ h2)
  have hcore : VcpuCoreA (L := L) Z s1 σ1 :=
    ⟨fun v hv => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv
       by_cases hvv : v = vc
       · subst hvv
         rw [hkv0] at hx; cases hx
         refine ⟨_, kv, ?_, ?_⟩
         · rw [mv]; unfold optRefA; simp
         · rw [vw v hv 24#u64 (by decide) (by decide) (fun _ => by decide)]; exact h2
       · have hv_ne_ct : specPtr v ≠ specPtr ct := fun e => by rw [e, hkt0] at hx; cases hx
         refine ⟨x, by rw [ko _ (fun e => hvv (specPtr_inj e)) hv_ne_ct]; exact hx, ?_, ?_⟩
         · have e0 := vw v hv 0#u64 (by decide) (by decide) (fun e => absurd e hvv)
           rw [rwvm2_wz] at e0; rw [e0]; exact h1
         · rw [vw v hv 24#u64 (by decide) (by decide) (fun _ => by decide)]; exact h2,
     fun p x hx => by
       by_cases e1 : p = specPtr vc
       · subst e1; exact ⟨vc, hvc, rfl⟩
       · by_cases e2 : p = specPtr ct
         · subst e2; rw [kt] at hx; cases hx
         · rw [ko p e1 e2] at hx; exact J.j.2.1.back p x hx,
     fun t ht => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
       have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
       by_cases htt : t = ct
       · subst htt; rw [hkt0] at hx; cases hx
         refine ⟨_, kt, ?_, ?_⟩
         · rw [mc]; unfold optRefA; simp
         · unfold runVcpuA at h2 ⊢
           rw [tw _ ht 3672#u64 (by decide) (by decide) (fun _ => by decide)]; exact h2
       · refine ⟨x, by rw [ko _ hne (fun e => htt (specPtr_inj e))]; exact hx, ?_, ?_⟩
         · rw [tw t ht 3664#u64 (by decide) (by decide) (fun e => absurd e htt)]; exact h1
         · unfold runVcpuA at h2 ⊢
           rw [tw t ht 3672#u64 (by decide) (by decide) (fun _ => by decide)]; exact h2,
     fun y hy => by rw [capAtA_eq, osk.capA (J.j5.2.1 y hy), ← capAtA_eq]; exact J.j.2.1.cap y hy⟩
  have hvcRun : VcRunA st Z.T Z.V s1 :=
    ⟨fun t ht => by
       by_cases htt : t = ct
       · subst htt; exact Or.inl mc
       · rw [tw t ht 3664#u64 (by decide) (by decide) (fun e => absurd e htt)]; exact J.vcRun.tcb t ht,
     fun v hv => by
       rw [vw v hv 24#u64 (by decide) (by decide) (fun _ => by decide)]; exact J.vcRun.vcpu v hv,
     fun v hv => by
       by_cases hvv : v = vc
       · subst hvv; exact Or.inl mv
       · have e0 := vw v hv 0#u64 (by decide) (by decide) (fun e => absurd e hvv)
         rw [rwvm2_wz] at e0; rw [e0]; exact J.vcRun.vtcb v hv,
     fun t ht => by
       unfold runVcpuA; rw [tw t ht 3672#u64 (by decide) (by decide) (fun _ => by decide)]; exact J.vcRun.run t ht,
     fun t ht hnz => by
       by_cases htt : t = ct
       · subst htt; exact absurd mc hnz
       · rw [tw t ht 3664#u64 (by decide) (by decide) (fun e => absurd e htt)] at hnz
         unfold runVcpuA; rw [tw t ht 3672#u64 (by decide) (by decide) (fun _ => by decide)]
         exact J.vcRun.disj t ht hnz⟩
  have hrunVcpu : RunVcpuInv st Z.T s1 := fun t ht hne => by
    unfold runVcpuA at hne; rw [tw t ht 3672#u64 (by decide) (by decide) (fun _ => by decide)] at hne
    rw [stA_eq_wa, tw t ht 3328#u64 (by decide) (by decide) (fun _ => by decide), ← stA_eq_wa]
    exact J.runVcpu t ht hne
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s1 (bufW bp.1 k)).bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hal := J.iplaced.e.balign _ hbw
    obtain ⟨hnv, hnt, -⟩ := (J.toTA hSAct hNoSw).liveOffKerA hal (J.bufOff.frameWordsA hbw).2
    have n1 : vc ≠ bufW bp.1 k := fun e => hnv ⟨vc, hvc, 0#u64, by decide, by decide, by rw [rwvm2_wz]; exact e.symm⟩
    have n2 : wa ct 3664#u64 ≠ bufW bp.1 k := fun e => hnt ct hct 3664#u64 (by decide) e.symm
    rw [mem_wr_neA alv hal n1, mem_wr_neA alc hal n2]
    exact J.ep.buf bp hbp k hk
  have hEpTcb : ∀ t ∈ Z.T, ∃ x, σ1.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s1) t x := fun t ht => by
    obtain ⟨x, hx, hr⟩ := J.ep.tcb t ht
    have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
    have hr1 : TcbRelE Rp (L.mem s1) t x := hr.frame (hfits t ht) (fun b hb htf => by
      have hn : b.val - t.val ≠ 3664 := by
        have hto := htf.2; unfold TOffN at hto
        rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
      obtain ⟨o, ho, ho8, rfl⟩ : ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa t o := by
        have hfit := (J.iplaced.e.tcb t ht).fits; have hal_t := (J.iplaced.e.tcb t ht).align
        have hlt4096 : b.val - t.val < 4096 := by
          have hto := htf.2; unfold TOffN at hto
          rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
        have h1 : b.val - t.val < 2 ^ 64 := by omega
        refine ⟨⟨BitVec.ofNat 64 (b.val - t.val)⟩, ?_, ?_, UScalar.eq_of_val_eq ?_⟩
        · change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact hlt4096
        · change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; have := hb; omega
        · rw [wa_valP]; change b.val = (t.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64
          have htb := htf.1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
      exact tw t ht o ho ho8 (fun _ => by have := tfield_val (hfits t ht) ho; omega))
    by_cases htt : t = ct
    · subst htt; rw [hkt0] at hx; cases hx
      exact ⟨_, kt, { hr1 with }⟩
    · exact ⟨x, by rw [ko _ hne (fun e => htt (specPtr_inj e))]; exact hx, hr1⟩
  have hoval : ∀ i : Nat, i < 64 → (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := fun i hi => by
    change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have rwat : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o.val ≠ 0 →
      L.mem s1 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 hne => vw v hv o ho ho8 (fun _ => hne)
  have key : ∀ v ∈ Z.V, ∀ x : Fl4SpecA64.Vcpu,
      ((∀ i < 64, (L.mem s (wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩)).bv = Fl4SpecA64.fl4VcpuRegGet x i) ∧
        L.mem s (wa v 16#u64) = (if x.vcpuVppiMasked .vppiEventIRQ_VTimer then 1#u64 else 0#u64) ∧
        (L.mem s (wa v 32#u64)).bv = x.vcpuExt.runOffset ∧ (L.mem s (wa v 40#u64)).bv = x.vcpuExt.runOutMask ∧
        (L.mem s (wa v 8#u64)).val ≤ 128) →
      ((∀ i < 64, (L.mem s1 (wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩)).bv = Fl4SpecA64.fl4VcpuRegGet x i) ∧
        L.mem s1 (wa v 16#u64) = (if x.vcpuVppiMasked .vppiEventIRQ_VTimer then 1#u64 else 0#u64) ∧
        (L.mem s1 (wa v 32#u64)).bv = x.vcpuExt.runOffset ∧ (L.mem s1 (wa v 40#u64)).bv = x.vcpuExt.runOutMask ∧
        (L.mem s1 (wa v 8#u64)).val ≤ 128) := fun v hv x ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨fun i hi => by
       rw [rwat v hv _ (by rw [hoval i hi]; omega) (by rw [hoval i hi]; omega) (by rw [hoval i hi]; omega)]
       exact h0 i hi,
     by rw [rwat v hv 16#u64 (by decide) (by decide) (by decide)]; exact h1,
     by rw [rwat v hv 32#u64 (by decide) (by decide) (by decide)]; exact h2,
     by rw [rwat v hv 40#u64 (by decide) (by decide) (by decide)]; exact h3,
     by rw [rwat v hv 8#u64 (by decide) (by decide) (by decide)]; exact h4⟩
  have hSnap : VcpuStateSnapA Z.V (L.mem s1) σ1 :=
    ⟨fun v hv x hkx => by
       by_cases hvv : v = vc
       · subst hvv; rw [kv] at hkx; cases hkx
         exact key v hv _ (R6.snap.snap v hv v0 hkv0)
       · have hv_ne_ct : specPtr v ≠ specPtr ct := fun e => by
           obtain ⟨y, hy, -⟩ := J.j.2.1.obj v hv; rw [e, hkt0] at hy; cases hy
         rw [ko _ (fun e => hvv (specPtr_inj e)) hv_ne_ct] at hkx
         exact key v hv x (R6.snap.snap v hv x hkx),
     fun v hv x hkx => by
       by_cases hvv : v = vc
       · subst hvv; rw [kv] at hkx; cases hkx; exact R6.snap.mask v hv v0 hkv0
       · have hv_ne_ct : specPtr v ≠ specPtr ct := fun e => by
           obtain ⟨y, hy, -⟩ := J.j.2.1.obj v hv; rw [e, hkt0] at hy; cases hy
         rw [ko _ (fun e => hvv (specPtr_inj e)) hv_ne_ct] at hkx
         exact R6.snap.mask v hv x hkx⟩
  have R6_1 : VcpuRec6A st Z H OS Bf s1 σ1 :=
    { snap := hSnap
      vcSym1 := fun t ht hnz => by
        by_cases htt : t = ct
        · subst htt; exact absurd mc hnz
        · rw [tw t ht 3664#u64 (by decide) (by decide) (fun e => absurd e htt)] at hnz ⊢
          have hv_m := (J.vcRun.tcb t ht).resolve_left hnz
          have hs1 := R6.vcSym1 t ht hnz
          by_cases hvv : L.mem s (wa t 3664#u64) = vc
          · exfalso; rw [hvv, hback] at hs1; exact htt hs1.symm
          · have e0 := vw _ hv_m 0#u64 (by decide) (by decide) (fun e => absurd e hvv)
            rw [rwvm2_wz] at e0; rw [e0]; exact hs1
      vcSym2 := fun v hv hnz => by
        rw [vw v hv 24#u64 (by decide) (by decide) (fun _ => by decide)] at hnz ⊢
        have ht_m := (J.vcRun.vcpu v hv).resolve_left hnz
        unfold runVcpuA; rw [tw _ ht_m 3672#u64 (by decide) (by decide) (fun _ => by decide)]
        exact R6.vcSym2 v hv hnz
      vcBack := fun v hv hnz => by
        by_cases hvv : v = vc
        · subst hvv; exact absurd mv hnz
        · have e0 := vw v hv 0#u64 (by decide) (by decide) (fun e => absurd e hvv)
          rw [rwvm2_wz] at e0; rw [e0] at hnz ⊢
          have ht_m := (J.vcRun.vtcb v hv).resolve_left hnz
          have hb := R6.vcBack v hv hnz
          by_cases huc : L.mem s v = ct
          · exfalso; rw [huc, hbind] at hb; exact hvv hb.symm
          · rw [tw _ ht_m 3664#u64 (by decide) (by decide) (fun e => absurd e huc)]; exact hb
      runBack := fun t ht hnz => by
        unfold runVcpuA at hnz ⊢; rw [tw t ht 3672#u64 (by decide) (by decide) (fun _ => by decide)] at hnz ⊢
        have hv_m := (J.vcRun.run t ht).resolve_left hnz
        unfold runVcpuA at hv_m
        rw [vw _ hv_m 24#u64 (by decide) (by decide) (fun _ => by decide)]; exact R6.runBack t ht hnz
      vcOS := R6.vcOS
      frOff := fun y hy p sz r mp ept asid va hcap => by
        rw [hw.1]; exact R6.frOff y hy p sz r mp ept asid va (by rwa [osk.capA hy] at hcap)
      frTh := R6.frTh.keepA (fun y hy => osk.capA hy) fun _ _ e => e
      userFr := R6.userFr.keepA (fun y hy => osk.capA hy) (fun _ _ e => e)
        (fun p sz _ h => by
          rw [ko p (fun e => by rw [e, hkv0] at h; cases h) (fun e => by rw [e, hkt0] at h; cases h)]; exact h)
      bfSpec := R6.bfSpec }
  have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
  have wv : WritesIn st s s1 (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun _ => False)) :=
    ⟨hw.1, hw.2.1, fun q hqa hnq => by
      rw [mem_wr_neA alv hqa (fun e => hnq (Or.inr (Or.inl ⟨vc, hvc, 0#u64, by decide, by decide, by rw [rwvm2_wz]; exact e.symm⟩))),
        mem_wr_neA alc hqa (fun e => hnq (Or.inr (Or.inr (Or.inl ⟨ct, htH, Or.inr (Or.inl e.symm)⟩))))]⟩
  have hi : L.idleW s1 = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
    have hal := nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [wv.2.1, nodeAt_of_ksb wv.1]
    have hfit := J.sys.ent.ksw
    have hcpu128 : (L.cpu s).val < 128 := by
      obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN; have := (pcs _).1 J.sr.sch.cpuCs; omega
    rw [mem_wr_neA alv hal (fun e => hVcP.disj_ks _ ⟨vc, hvc, 0#u64, by decide, by decide, (rwvm2_wz vc).symm⟩
        ⟨by rw [e, hna8, h8]; unfold LawfulStore.nodeBase; omega, by rw [e, hna8, h8]; unfold ksSizeA LawfulStore.nodeBase; omega⟩),
      mem_wr_neA alc hal (fun e => by
        have hd := (J.sq.nodes _ J.sr.sch.cpuCs).disj ct htH
        have hv1 : (wa ct 3664#u64).val = ct.val + 3664 := tfield_val (hfits ct hct) (by decide)
        have hv := congrArg UScalar.val e; rw [hv1, hna8, h8] at hv
        unfold LawfulStore.nodeBase at hd hv; omega)]
  obtain ⟨sysl1, symL1⟩ := sysL_symL_of_vwA J W wv hi (fun _ h => h.elim)
  have hZ : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
  have J1 := JStage3A.of_vcpuStepA J hNoSw R6 hw hHS J.j.1.ar
    (fun b hb => hw.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrCoreA (J.toVcpuCoreA hNoSw) hb))
    hcore hvcRun hrunVcpu hEpTcb hEpBuf
    (fun v hv hd x hx => by
      have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)
      by_cases hvv : v = vc
      · subst hvv; rw [kv] at hx; cases hx; rfl
      · have hv_ne_ct : specPtr v ≠ specPtr ct := fun e => by
          obtain ⟨y, hy, -⟩ := J.j.2.1.obj v hv; rw [e, hkt0] at hy; cases hy
        rw [ko _ (fun e => hvv (specPtr_inj e)) hv_ne_ct] at hx
        exact J.deadExt.vcpu v hv hd0 x hx)
    (fun t ht hd => by
      by_cases htt : t = ct
      · subst htt; exact mc
      · rw [tw t ht 3664#u64 (by decide) (by decide) (fun e => absurd e htt)]
        exact J.deadExt.tvcpu t ht (fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)))
    (fun v hv hd => by
      rw [vw v hv 24#u64 (by decide) (by decide) (fun _ => by decide)]
      exact J.deadExt.vcDeadRun v hv (fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)))
    (fun y hy u num hz => by
      have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [osk.capA hy] at hz
      have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
      by_cases huc : u = ct
      · subst huc; exact mc
      · rw [tw u huT 3664#u64 (by decide) (by decide) (fun e => absurd e huc)]
        exact J.zombieNoVcpu y hy u num hz0)
    (SchedValidA.of_vcpuStepA J.schedValid hHS) R6_1 sysl1 symL1
  rw [hZ] at J1
  exact ⟨J1, fun u => by rw [hHS.act]; exact hNoSw u⟩

end unbind

end

end Fl4ProofsA64.P3
