/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 6): **`set_stage2_root` and the guest tail of `set_vm_root`.**

* `s2root_view`: `set_stage2_root u` (any VTABLE cap, `Ept` included: `ept::find` against `vmS2RootA`) keeps the Stage-1 and
  high-window words of the log and sets the Stage-2 word to the spec's `vmS2RootA` of `u`;
* `vmTail_run`, `tail_view`: the tail of `set_vm_root` (`TS_RUNNING_VM`: `RUN_VCPU` word, the VCPU's guest-TCB word, then
  `set_stage2_root` of the guest) writes the spec's `tailWritesA`;
* [J] `RunLinkA` (record gap, reported): a running thread's nonzero `RUN_VCPU` word is a record VCPU and that VCPU's nonzero
  TCB word is a record thread. `JAtZAX` does not say it (`VcpuCoreA.obj` / `tcb` give the words' meaning only for members of
  `Z.V` / `Z.T`), but FL4 reads the guest's VTABLE slot from raw memory, so without it the spec and FL4 can disagree.

Named premises: [J] `RunLinkA`. New module.
-/
import Fl4ProofsA64.P3.A64ArchSwE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

theorem vcpuTCB_zero : vcpu.TCB = 0#u64 := by unfold vcpu.TCB; rfl

theorem vcpusOf_eq {σ : State Unit} {p : ObjRef} {x : Vcpu} (hk : σ.kheap p = some (.archObj (.vcpu x))) :
    vcpusOf σ p = some x := by
  unfold vcpusOf aobjsOf Fl4Spec.optMap
  rw [hk] <;> rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : WA → HwRootA → Prop} {Z : XSetsA} {s : S} {a : WA} {σ : State Unit} {m : McState} {t : U64}

theorem gtA_eq (s : S) (t : U64) : gtA (L := L) s t = L.mem s (runVcpuA t) := by
  unfold gtA; rw [vcpuTCB_zero]; exact SFF.wadd0' _

/-- **`set_stage2_root u` against `vmS2RootA`** (module docstring). -/
theorem s2root_view (J : JAtZAX (L := L) AR Z s a σ m) {u : U64} (hu : u ∈ Z.T) (a1 : WA) :
    ∃ a', vspace.set_stage2_root st AR1 s a1 u = ok (s, a') ∧ a'.s1 = a1.s1 ∧ a'.hi = a1.hi ∧
      decS2 a'.s2.1 a'.s2.2 = vmS2RootA σ (specPtr u) := by
  obtain ⟨ac, hvt, hrel⟩ := J_vtcap J hu
  rw [set_stage2_root_unf (st := st) AR1, capA_eq, bind_ok]
  by_cases hE : ∃ p i b asid x, capA st s (vtA u) = .Ept p i b asid x
  · obtain ⟨p, i, b, asid, x, hc⟩ := hE
    rw [hc] at hrel ⊢
    have hac : ac = absCapA (.Ept p i b asid x) := hrel.2.symm
    have hi0 : i = 0#u64 := UScalar.eq_of_val_eq hrel.1.1
    have h16 : asid.val < 65536 := by have := hrel.1.2; simpa using this
    show ∃ a', s2Ept (st := st) AR1 s a1 p i b asid = ok (s, a') ∧ _
    unfold s2Ept
    rw [if_pos hi0]
    have hnone : ∃ a', (do let a2 ← AR1.set_stage2_vspace a1 0#u64 0#u64; ok (s, a2) : Result (S × WA)) = ok (s, a') ∧
        a'.s1 = a1.s1 ∧ a'.hi = a1.hi ∧ decS2 a'.s2.1 a'.s2.2 = (none : Option HwRootA) :=
      ⟨{ a1 with s2 := (0#u64, 0#u64) }, by rw [ar1_setStage2, bind_ok], rfl, rfl, by simp [decS2]⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a', h1, h2, h3, h4⟩ := hnone
      refine ⟨a', h1, h2, h3, ?_⟩
      rw [h4]; unfold vmS2RootA; rw [hvt, hac]; rfl
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrel2⟩ := spec_existsA (ept_findA (L := L) J.1.vs (fun r hr => J.2.2.1.obj r hr) h16)
      rw [hr, bind_ok]
      have hspec : vmS2RootA σ (specPtr u) =
          if vspaceForAsid (asidOfA asid) σ = some (specPtr p) ∧ rootKindAt σ (specPtr p) = .stage2 then
            some ⟨specPtr p, some (asidOfA asid)⟩ else none := by
        unfold vmS2RootA; rw [hvt, hac]; simp [absCapA, asidDataA]
      rcases r with r1 | e
      · by_cases he : r1 = p
        · subst he
          obtain ⟨h1, h2, -⟩ := hrel2
          have hasid : asid ≠ 0#u64 := by
            intro h0
            have h1' : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r1) := h1
            rw [h0] at h1'
            have h1'' : vspaceForAsid (BitVec.ofNat 16 0) σ = some (specPtr r1) := h1'
            rw [vspaceForAsid_zeroA] at h1''
            cases h1''
          simp only [bind_ok, ↓reduceIte, eq_self_iff_true, ar1_setStage2]
          refine ⟨{ a1 with s2 := (r1, asid) }, rfl, rfl, rfl, ?_⟩
          rw [hspec, if_pos ⟨h1, h2⟩]
          simp [decS2, decRoot, decAsid, hasid]
        · simp only [bind_ok, he, ↓reduceIte]
          obtain ⟨a', h1, h2, h3, h4⟩ := hnone
          refine ⟨a', h1, h2, h3, ?_⟩
          rw [h4, hspec, if_neg]
          rintro ⟨h1', -⟩
          have h1'' : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r1) := hrel2.1
          exact he (specPtr_inj (Option.some.inj ((show vspaceForAsid (asidOfA asid) σ = _ from h1'').symm.trans h1')))
      · simp only [bind_ok]
        obtain ⟨a', h1, h2, h3, h4⟩ := hnone
        refine ⟨a', h1, h2, h3, ?_⟩
        rw [h4, hspec, if_neg]
        rintro ⟨h1', h2'⟩
        exact hrel2 _ h1' h2'
  · push_neg at hE
    have hne : ∀ p i b asid x, capA st s (vtA u) ≠ .Ept p i b asid x := hE
    rw [s2Arm_nonEpt s a1 _ hne]
    exact ⟨{ a1 with s2 := (0#u64, 0#u64) }, rfl, rfl, rfl,
      by rw [nonEpt_s2Root hrel.2 hne σ _ hvt]; simp [decS2]⟩

/-- [J] **The run links** (module docstring). -/
def RunLinkA (Z : XSetsA) (s : S) (t : U64) : Prop :=
  L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Z.V ∧
    (L.mem s (L.mem s (runVcpuA t)) ≠ 0#u64 → L.mem s (L.mem s (runVcpuA t)) ∈ Z.T)

/-- The tail of `set_vm_root` of a running thread. -/
theorem vmTail_run (s : S) (a1 : WA) (t : U64) (hrun : L.mem s (stA t) = 8#u64) :
    vmTail (st := st) AR1 s a1 t =
      (if (L.mem s (runVcpuA t) != 0#u64) = true then
        (if (L.mem s (L.mem s (runVcpuA t)) != 0#u64) = true then
          vspace.set_stage2_root st AR1 s a1 (L.mem s (L.mem s (runVcpuA t))) else ok (s, a1))
       else ok (s, a1)) := by
  unfold vmTail
  rw [tcb_state_eq, bind_ok, if_pos (by rw [ts_running_eq]; exact hrun), eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift, L.read_eq, vcpuTCB_zero]
  have e : ∀ v : U64, core.num.U64.wrapping_add v 0#u64 = v := fun v => SFF.wadd0' v
  simp only [e]
  rfl

/-- **The tail of `set_vm_root` writes `tailWritesA`** (module docstring). -/
theorem tail_view (J : JAtZAX (L := L) AR Z s a σ m) (ht : t ∈ Z.T) (hRL : RunLinkA (L := L) Z s t) (a1 : WA) :
    ∃ a2, vmTail (st := st) AR1 s a1 t = ok (s, a2) ∧
      witView a2 = (tailWritesA σ (specPtr t)).foldl RootViewA.write (witView a1) := by
  by_cases hrun : L.mem s (stA t) = 8#u64
  · have hrunS : runningVmA σ (specPtr t) := (J_state J ht).2 hrun
    obtain ⟨x, hk, -, hrv⟩ := J.2.1.tcb t ht
    rw [vmTail_run s a1 t hrun]
    by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
    · have hg : runGuestA σ (specPtr t) = none := by
        unfold runGuestA; rw [hk]; simp [hrv, hr0, optRefA]
      refine ⟨a1, ?_, ?_⟩
      · rw [if_neg (by simp [hr0])]
      · unfold tailWritesA; rw [if_pos hrunS, hg]; rfl
    · obtain ⟨hV, hT⟩ := hRL hr0
      obtain ⟨xv, hkv, hvt, -⟩ := J.2.1.obj _ hV
      have hvo := vcpusOf_eq hkv
      have hrv' : x.tcbExt.tcbRunVcpu = some (specPtr (L.mem s (runVcpuA t))) := by
        rw [hrv]; unfold optRefA; rw [if_neg hr0]
      by_cases hg0 : L.mem s (L.mem s (runVcpuA t)) = 0#u64
      · have hg : runGuestA σ (specPtr t) = none := by
          unfold runGuestA; rw [hk]; simp [hrv', hvo, hvt, optRefA, hg0]
        refine ⟨a1, ?_, ?_⟩
        · rw [if_pos (by simpa using hr0), if_neg (by simp [hg0])]
        · unfold tailWritesA; rw [if_pos hrunS, hg]; rfl
      · have hgT := hT hg0
        have hg : runGuestA σ (specPtr t) = some (specPtr (L.mem s (runVcpuA t)), specPtr (L.mem s (L.mem s (runVcpuA t)))) := by
          unfold runGuestA; rw [hk]; simp [hrv', hvo, hvt, optRefA, hg0]
        obtain ⟨a2, h1, h2, h3, h4⟩ := s2root_view J hgT a1
        refine ⟨a2, ?_, ?_⟩
        · rw [if_pos (by simpa using hr0), if_pos (by simpa using hg0), h1]
        · unfold tailWritesA; rw [if_pos hrunS, hg]
          simp [witView, RootViewA.write, h2, h3, h4]
  · have hrunS : ¬ runningVmA σ (specPtr t) := fun h => hrun ((J_state J ht).1 h)
    refine ⟨a1, vmTail_notRun s a1 t hrun, ?_⟩
    unfold tailWritesA; rw [if_neg hrunS]; rfl

end

end

end Fl4ProofsA64.P3.Wit2
