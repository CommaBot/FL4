/-
P3 (AArch64, Stage 6 `dev`, D2): **`JStage3A` across a device Retype's slot writes** (`of_capDerivBfA`'s sibling for
fresh device caps): the write is a write of slot words (`CapW`), the caps of the new state are derived from or fresh
against the old ones (`CapsFromDevA`), the spec side is a slot-only step (`SpecSlotA`). The fields that read caps
come from the `*.devNewA` keeps (`P3/UtDevNewA`); `FrBaseApartA` is a hypothesis (A64 P1's `utEnd_frBaseA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.Stage3CapDerivA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 2000000 in
/-- **`of_capDerivFhA` with the tracked-buffer set changing from `Bf` to `Bf'`** (`of_slotWBfA`). -/
theorem JStage3A.of_devNewA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {Bf' : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S}
    {Rj : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {G' : MdbGhostA} (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (F : CapsFromDevA st OS s s')
    (frBase : FrBaseApartA st OS s')
    (HS : SpecSlotA σ σ') (finCov : FinCovA Z.th σ') (hms : σ'.machineState = σ.machineState)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (hcdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ'.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (origLive : ∀ sl, σ'.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ' sl = some .nullCap → σ'.isOriginalCap sl = false)
    (hsc : ∀ sl a, specCapAtA σ' sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a)
    (hvt : IdleSlotNewA σ σ' m n)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (fhOK' : ∀ t ∈ Z.T, NullOrEp H (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (vfh' : VfhA st Z.T s')
    (symL : SymL st H Z.Cs s')
    (sysl : SysL st H Z.Cs OS ia ie s')
    (jx : JAtZAX (L := L) AR { Z with G := G' } s' a σ' m)
    (sinv : SInvXA σ' m n)
    (ep' : EpStateRel Z.T E Rp Bf' (L.mem s) σ) (iplaced' : IPlacedA N Z.T E Rp Bf')
    (ipcPlace' : IpcSchedPlacementA Z.th N E Rp Bf')
    (bufVs' : ∀ b, BufW Bf' b → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b) (bfSpec' : ∀ bp ∈ Bf', bp.2 = specPtr bp.1)
    (bufCover : BufCover st Z.T Bf' s' σ')
    (bufNative : BufNativeA Z.T (L.mem s'))
    (unmPt : UnmPtSpecA st { Z with G := G' } m OS s' σ')
    (bufOff : BufOffA st { Z with G := G' } OS s' Bf')
    (j5 : J5 { Z with G := G' } H OS s' σ' m)
    (j7 : J7A st Rj { Z with G := G' } H OS s' σ' m) :
    JStage3A st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf' stack κ n J5 (J7A st Rj) s' a σ' m := by
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hH := J.sys.ent.heap
  have wA : WritesIn st s s' (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) :=
    ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have twH : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    fld t ht 3664#u64 (by simp) (by simp) (by simp)
  have tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    twH t (by rw [J.tcbs]; exact ht)
  have um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [hms]
  have dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)) :=
    fun p dev pg h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have sidle : SIdleA σ' m n := by
    refine J.sidle.slotA HS (fun sl a h => ?_) hvt
    rcases hsc sl a h with ⟨sl0, h0⟩ | h1
    · refine Or.inr ⟨fun c hc e => ?_, fun b e => ?_, (J.sidle.f6 sl0).2.2 a h0⟩
      · exact (J.sidle.f6 sl0).1 c hc (e ▸ h0)
      · exact (J.sidle.f6 sl0).2.1 b (e ▸ h0)
    · exact Or.inr h1
  -- a new cap of a kind derivation does not change is the cap of an old typed slot
  have old : ∀ u, IsSlotA Z.th u → ∀ e : capability.Cap, FixedCapA e → e ≠ .Null → capA st s' u = e →
      ∃ v, IsSlotA Z.th v ∧ capA st s v = e := fun u hu e he hn hc => by
    obtain ⟨v, hv, h⟩ := F.fixed (hsub u hu) he hn hc
    refine ⟨v, ?_, h⟩
    by_contra hv'
    exact hn (h.symm.trans (hnul v hv hv'))
  have zwf2 : DelInvA st Z.th s' := fun y hy p zt k h => by
    obtain ⟨v, hv, e⟩ := old y hy (.Zombie p zt k) trivial (by simp) h
    exact J.zwf v hv p zt k e
  have fh2 := fhOK'
  have pt2 : PtCapInA { Z with G := G' } (L.mem s') := fun y hy p a v h => by
    obtain ⟨u, hu, e⟩ := old y hy (.PageTable p true a v) trivial (by simp) h
    exact J.ptCapIn u hu p a v e
  exact JStage3A.of_slotWBfA (ep' := ep') (iplaced' := iplaced') (ipcPlace' := ipcPlace') (bufVs' := bufVs')
    (bfSpec' := bfSpec') (symL := symL) (zwf := zwf2) (fhOK := fh2) (vfh := vfh') (ptCapIn := pt2) (G' := G') J w HS hms hoff sysl jx sinv
    (ObjAllocA.devNewA F (Z := Z) (Z' := { Z with G := G' }) (fun _ _ h => h) J.devUtOff J.objAlloc) (IdleAnchorOffA.devNewA F J.idleAnchor)
    bufCover bufNative
    (DeadExtA.devNewA F (Z := Z) (Z' := { Z with G := G' }) HS rfl rfl rfl tw
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl)))) J.deadExt)
    (SpecFreeA.devNewA F HS hcdt horig J.specFree) (UtBlk39A.devNewA F J.utBlk) unmPt
    (SpecZeroFreeA.devNewA F um J.specZero) origLive nullOrig
    frBase (DevFrDisjA.devNewA F dp J.devUtOff (fun p k hk => Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))) J.devFr) finCov
    (ZombieTcbNoVcpuA.devNewA F J.zombieTcb twH J.zombieNoVcpu) (ZombieTcbTA.devNewA F J.zombieTcb) bufOff
    (UtZombieA.devNewA F J.zombieBnd)
    (DevUtOffA.devNewA F (Z := Z) (Z' := { Z with G := G' }) w.1 (fun _ _ h => h) rfl J.devUtOff)
    sidle (CapTyA.devNewA F J.capTy)
    (J.vcRun.keepA tw (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (J.vcSym1.keepA J.vcRun tw fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
    (J.vcSym2.keepA J.vcRun (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (UtWinCapA.devNewA F J.utWin) (DevWinCapA.devNewA F J.devWin) (UserFrSpecA.devNewA F dp J.userFr) (FrThA.devNewA F (fun _ _ e => e) J.frTh)
    j5 j7


end

end

end Fl4ProofsA64.P3
