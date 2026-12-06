/-
P3 (aarch64, Stage 4, line vsx-D, CP D1): **the entry-invariant side of the record after the pool is made**, the pool
twin of `P3/UtAsmSysA` (`sys.ent`, `sys.sysl`, `SymL`, `poolOff`, `sq`, `tcbs`, `scs`, `ap`, `pp`, `s1`, `ko`, `j7`,
`vsOk`), over the grown typed heap `PoolH H frame 12` and the relation's pools with `frame`.

The invariants at the post state are A64 P1's (`syscall.decode_invocation.makePoolLIEAtX` / `makePoolEndR2`:
`ArmQIEnd`, `S1aR2`), inputs of `PoolAsmSysInA`; the slot and footprint apartness (`SlotApA`) over the grown heap is
proved here.

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtAsmSysA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS OS' U U0 Ac Pp Tb Tb' : Set U64}
  {Lv Lv' : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {J5 : JSlotA S} {s s' : S} {a : A}
  {σ σ' : State Unit} {m : McState} {G' : MdbGhostA} {frame : U64}

/-- **What the pool's making supplies** to the entry-invariant side. -/
structure PoolAsmSysInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (nA : U64) (Z : XSetsA)
    (H : Heap) (OS OS' U Pp Tb Tb' : Set U64) (Lv' : U64 → Nat) (ia ie : Nat) (s s' : S) (σ' : State Unit)
    (m : McState) (G' : MdbGhostA) (frame : U64) : Prop where
  /-- the dropped record: no heap object meets the pool block. -/
  off : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val
  /-- nor does a slot of the new slot set (A64 P1's `OffR`). -/
  osOff : ∀ y ∈ OS', y.val + 32 ≤ frame.val ∨ frame.val + 4096 ≤ y.val
  sub : OS' ⊆ OS
  ksb : L.ksb s' = L.ksb s
  /- A64 P1's end state (`ArmQIEnd`) -/
  sysl : SysL st (PoolH H frame 12) Z.Cs OS' ia ie s'
  symL : SymL st (PoolH H frame 12) Z.Cs s'
  blk : ∃ Ac', BlkOK st (PoolH H frame 12).tcbs Z.Cs (PoolH H frame 12).omega (PoolH H frame 12)
    (PoolH H frame 12).frame (PoolH H frame 12).replies (PoolH H frame 12).scs (PoolH H frame 12).ntfns
    (PoolH H frame 12).scBits Ac' s'
  poolOff : PoolOff st (PoolH H frame 12) Z.Cs OS' s'
  heapOK : HeapOK (PoolH H frame 12)
  os : OSOK (PoolH H frame 12).tcbs (PoolH H frame 12).omega (PoolH H frame 12).frame OS'
  user : Fl4ProofsA64.P1.UserOK st (PoolH H frame 12).tcbs Z.Cs (PoolH H frame 12).omega (PoolH H frame 12) U s'
  ko : HeapKsOff (PoolH H frame 12) (L.ksb s')
  /- the VSpace typing and J7 at the end state -/
  vs : VsTyR st (L.ksb s') (PoolSet st (insert frame Pp) s') ∅ Tb' Lv' s'
  tb : Tb ⊆ Tb'
  j7 : J7A st (J7R2A st ar nA) { Z with Pp := insert frame Z.Pp, G := G' } (PoolH H frame 12) OS' s' σ' m
  /-- the old queue lists over the grown TCBs (the sched bundle). -/
  core : SchedCoreA st (PoolH H frame 12).tcbs Z.Cs s' Z.Q Z.R

/-- **The entry-invariant side of the record after the pool is made**, at the new block set `Ac'`. -/
theorem poolRt_asmSysA
    (J : JStage3A st AR Z H OS U0 Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    (K : PoolAsmSysInA st ar nA Z H OS OS' U Pp Tb Tb' Lv' ia ie s s' σ' m G' frame) :
    ∃ Ac', UtAsmSysOutA st ar nA { Z with Pp := insert frame Z.Pp, G := G' } (PoolH H frame 12) OS' U Ac'
      (insert frame Pp) Tb' Lv' ia ie s' σ' m := by
  have nf : ∀ q k, H q = some k → q ≠ frame := fun q k h e => by
    have := Nat.two_pow_pos k.bits
    rcases K.off q k h with g | g <;> rw [e] at g <;> omega
  have old : ∀ q k, (∀ z, k ≠ .other z) → (PoolH H frame 12) q = some k → H q = some k := fun q k hk h => by
    rcases Heap.add_eq_some.1 h with ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e (hk _)
    · exact e
  have new : ∀ q k, H q = some k → (PoolH H frame 12) q = some k := fun q k h =>
    (Heap.add_of_not (N := (· = frame)) (nf q k h)).trans h
  have eT : (PoolH H frame 12).tcbs = H.tcbs :=
    Set.ext fun q => ⟨fun h => old q _ (fun _ e => by cases e) h, fun h => new q _ h⟩
  have eS : (PoolH H frame 12).scs = H.scs :=
    Set.ext fun q => ⟨fun ⟨z, h⟩ => ⟨z, old q _ (fun _ e => by cases e) h⟩, fun ⟨z, h⟩ => ⟨z, new q _ h⟩⟩
  have eZ : ∀ c ∈ H.scs, (PoolH H frame 12).scBits c = H.scBits c := fun c ⟨z, h⟩ => by
    unfold Heap.scBits
    rw [new c _ h, h]
  have mono : ∀ b, InOS OS' b → InOS OS b := fun _ ⟨y, hy, h⟩ => ⟨y, K.sub hy, h⟩
  have fit : ∀ b : U64, frame.val + 4096 ≤ 2 ^ 64 → ∀ lo : U64, lo.val < 512 → b = peAF frame lo →
      frame.val ≤ b.val ∧ b.val < frame.val + 4096 := fun b f lo h e => by
    rw [e, peAF_valA f h]; omega
  have fr : frame.val + 4096 ≤ 2 ^ 64 := by
    have := K.heapOK.fits frame (.other 12) (Heap.add_of_mem rfl)
    simp only [HKind.bits] at this
    omega
  obtain ⟨Ac', blk⟩ := K.blk
  obtain ⟨⟨Q0, R0, h0⟩, bound, xinv, scsok, sg⟩ := blk
  have sq : SchedQueuesInv st (PoolH H frame 12).tcbs Z.Cs (PoolH H frame 12).omega (PoolH H frame 12) s' Z.Q Z.R :=
    utRt_sqA K.core h0
  have vsOk := utVsOk_of_J7A K.j7 K.vs
  refine ⟨Ac', ?_⟩
  exact
    { sys :=
        { ent := ⟨K.heapOK, ⟨⟨_, _, sq⟩, bound, xinv, sg, scsok⟩, K.os, K.user, K.vs, K.ksb.symm ▸ J.sys.ent.ksw⟩
          sysl := K.sysl }
      symL := K.symL
      poolOff := K.poolOff
      sq := sq
      tcbs := eT.trans J.tcbs
      scs := eS.trans J.scs
      ap :=
        { sca := fun x hx c hc => by
            rw [eS] at hc
            rw [eZ c hc]
            exact J.ap.sca x (K.sub hx) c hc
          irqSt := fun o h1 h2 y hy => K.ksb.symm ▸ J.ap.irqSt o h1 h2 y (K.sub hy)
          vcAl := J.ap.vcAl
          vc := fun v hv b hb => by
            obtain ⟨g1, g2⟩ := J.ap.vc v hv b hb
            exact ⟨fun h => g1 (mono b h), eT.symm ▸ g2⟩
          vs := fun b hb => by
            rw [K.ksb] at hb
            have oldB : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b →
                ¬ InOS OS' b ∧ ∀ t ∈ (PoolH H frame 12).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := fun h => by
              obtain ⟨g1, g2⟩ := J.ap.vs b h
              exact ⟨fun k => g1 (mono b k), eT.symm ▸ g2⟩
            cases hb with
            | asid hi h => exact oldB (.asid hi h)
            | pool p lo hp h =>
              rcases hp with rfl | hp
              · have g := fit _ fr lo h rfl
                refine ⟨fun ⟨y, hy, k1, k2⟩ => ?_, fun t ht => ?_⟩
                · rcases K.osOff y hy with o | o <;> omega
                · rw [eT] at ht
                  have o := K.off t _ ht
                  rw [show HKind.tcb.bits = 12 from rfl] at o
                  omega
              · exact oldB (.pool p lo hp h)
            | pt p i hp h => exact oldB (.pt p i hp h)
            | high y i hy h => exact oldB (.high y i hy h)
          ext := fun b hb => by
            obtain ⟨g1, g2⟩ := J.ap.ext b hb
            exact ⟨fun h => g1 (mono b h), eT.symm ▸ g2⟩ }
      pp := by rw [← J.pp]
      s1 := fun x hx => K.tb (J.s1 hx)
      ko := K.ko
      j7 := K.j7
      vsOk := vsOk }

end

end Fl4ProofsA64.P3
