/-
P3 (aarch64, A64-P3 Untyped, `UtResetA`): **the record across spec `delete_objects`' memory zeroing**.

Spec `delete_objects` zeroes the region's bytes as well as dropping its objects (`utDelStA`); FL4's memory is still
unchanged then. Only two record fields read the spec's bytes: `ep` (the IPC buffer pairs of `Bf` hold FL4's words) and
`specZero`. So the record holds at the zeroed state with the buffer pairs that miss the region (`utBfOffA`).

Named premise:
* [J] `hsbuf`: a retained thread's spec IPC buffer misses the region (derived in `P3/UtSbufA` from the retyped
  childless untyped and the 1024-alignment of the spec's `tcbIpcBuffer`).
-/
import Fl4ProofsA64.P3.UtDropTopA
import Fl4ProofsA64.P3.W1UserBytesA
import Fl4ProofsA64.P3.Stage3BootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

/-- The word at `bufAddr p k` misses `R`, all 8 bytes. -/
def UtBufOffA (R : Set Word) (p : Word) : Prop :=
  ∀ k : Nat, k < 128 → ∀ j : Nat, j < 8 → bufAddr p k + BitVec.ofNat 64 j ∉ R

/-- The buffer pairs whose spec buffer misses `R`. -/
def utBfOffA (R : Set Word) (Bf : Set (U64 × Word)) : Set (U64 × Word) := {bp | bp ∈ Bf ∧ UtBufOffA R bp.2}

theorem ut_loadWordAt_congrA {um um' : Word → Word8} {p : Word}
    (h : ∀ j : Nat, j < 8 → um' (p + BitVec.ofNat 64 j) = um (p + BitVec.ofNat 64 j)) :
    loadWordAt um' p = loadWordAt um p := by
  unfold loadWordAt
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [intUpto_07] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have key : ∀ (c : Int) (j : Nat), j < 8 → (7 - BitVec.ofInt 64 c : Word) = BitVec.ofNat 64 j →
      um' (p + (7 - BitVec.ofInt 64 c)) = um (p + (7 - BitVec.ofInt 64 c)) := by
    intro c j hj e
    rw [e]; exact h j hj
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ 7 (by omega) (by decide)
  · exact key _ 6 (by omega) (by decide)
  · exact key _ 5 (by omega) (by decide)
  · exact key _ 4 (by omega) (by decide)
  · exact key _ 3 (by omega) (by decide)
  · exact key _ 2 (by omega) (by decide)
  · exact key _ 1 (by omega) (by decide)
  · exact key _ 0 (by omega) (by decide)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The record across the zeroing of `R`'s spec bytes** (module docstring). -/
theorem utZeroSpec_stageA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (R : Set Word) (um : Word → Word8)
    (hum : ∀ w, um w = if w ∈ R then 0 else σ.machineState.underlyingMemory w)
    (hsbuf : ∀ t ∈ Z.T, ∀ x b sb, σ.kheap (specPtr t) = some (.tcb x) → ipcBufOfA b x = some sb → UtBufOffA R sb) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp (utBfOffA R Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a
      (withUmA σ um) m := by
  have sub : utBfOffA R Bf ⊆ Bf := fun _ h => h.1
  have bw : ∀ w, BufW (utBfOffA R Bf) w → BufW Bf w := fun w ⟨bp, hbp, rest⟩ => ⟨bp, sub hbp, rest⟩
  have ep : EpStateRel Z.T E Rp (utBfOffA R Bf) (L.mem s) (withUmA σ um) :=
    { ep := J.ep.ep
      reply := J.ep.reply
      tcb := J.ep.tcb
      buf := fun bp hbp k hk => by
        obtain ⟨h1, h2⟩ := J.ep.buf bp hbp.1 k hk
        refine ⟨?_, h2⟩
        have e : loadWordAt um (bufAddr bp.2 k.val) = loadWordAt σ.machineState.underlyingMemory (bufAddr bp.2 k.val) :=
          ut_loadWordAt_congrA fun j hj => by
            rw [hum, ite_eq_right (hbp.2 k.val hk j hj)]
        show _ = loadWordAt um _
        rw [e]; exact h1 }
  have ip : IPlacedA N Z.T E Rp (utBfOffA R Bf) :=
    { n := J.iplaced.n
      e :=
        { tcb := J.iplaced.e.tcb
          ep := J.iplaced.e.ep
          rep := J.iplaced.e.rep
          et := J.iplaced.e.et
          rt := J.iplaced.e.rt
          er := J.iplaced.e.er
          balign := fun w h => J.iplaced.e.balign w (bw w h)
          bt := fun w h => J.iplaced.e.bt w (bw w h)
          be := fun w h => J.iplaced.e.be w (bw w h)
          br := fun w h => J.iplaced.e.br w (bw w h)
          binj := fun bp hbp bq hbq => J.iplaced.e.binj bp (sub hbp) bq (sub hbq) }
      ne := J.iplaced.ne
      nr := J.iplaced.nr
      nb := fun q hq w h => J.iplaced.nb q hq w (bw w h) }
  have unm : UnmPtSpecA st Z m OS s (withUmA σ um) :=
    { pt := fun u hu p asid va h => by
        have g := J.unmPt.pt u hu p asid va h
        exact ⟨g.inv, g.spec, { g.off with }⟩
      vs := fun u hu p asid h => by
        have g := J.unmPt.vs u hu p asid h
        exact ⟨g.inv, g.spec, { g.off with }⟩
      s2 := fun u hu p asid va h => by
        have g := J.unmPt.s2 u hu p asid va h
        exact ⟨g.inv, g.spec⟩
      hv := fun u hu p asid h => by
        have g := J.unmPt.hv u hu p asid h
        exact ⟨g.inv, g.spec⟩ }
  exact
    { J with
      j := JAtZAX_withUmA J.j um
      sidle := J.sidle.congr rfl rfl (BitVec.le_refl _)
      schedValid := ⟨J.schedValid.rq, J.schedValid.act, J.schedValid.blk, J.schedValid.rls⟩
      vcSnap := ⟨J.vcSnap.snap, J.vcSnap.mask⟩
      bfSpec := fun bp h => J.bfSpec bp h.1
      tabInj := J.tabInj
      sr := J.sr.withUmA um
      scCov := J.scCov
      blkQ := ⟨J.blkQ.ep, J.blkQ.ntfn⟩
      scSize := J.scSize
      ep := ep
      ntfn := { J.ntfn with }
      reply := { J.reply with }
      bufCover := fun t ht x b sb w hx hb hl => by
        obtain ⟨h1, h2⟩ := J.bufCover t ht x b sb w hx hb hl
        exact ⟨⟨h1, hsbuf t ht x b sb hx hb⟩, h2⟩
      iplaced := ip
      ipcPlace :=
        { notification := J.ipcPlace.notification
          endpoint := J.ipcPlace.endpoint
          reply := J.ipcPlace.reply
          buffer := fun w h => J.ipcPlace.buffer w (bw w h) }
      idleNoFault := J.idleNoFault
      mcp := J.mcp
      yieldRel := { J.yieldRel with }
      sinv := SInvXA_withUmA J.sinv um
      deadExt := { J.deadExt with }
      specFree := { J.specFree with }
      unmPt := unm
      specZero := fun w hw => by
        show um w = 0
        rw [hum]
        split
        · rfl
        · exact J.specZero w hw
      origLive := J.origLive
      nullOrig := J.nullOrig
      finCov := ⟨J.finCov.cnode, J.finCov.tcb⟩
      devFr := J.devFr
      bufOff :=
        { os := fun b hb => J.bufOff.os b (bw b hb)
          vs := fun b hb => J.bufOff.vs b (bw b hb)
          page := fun b hb => J.bufOff.page b (bw b hb)
          vcw := fun b hb => J.bufOff.vcw b (bw b hb)
          pin := fun bp h => J.bufOff.pin bp (sub h) }
      curVcpuNone := J.curVcpuNone
      domOK := { J.domOK with }
      ipiZero := J.ipiZero
      ipcSorted := J.ipcSorted
      activeReplyScs := J.activeReplyScs
      bufVs := fun b hb => J.bufVs b (bw b hb)
      j5 := J.j5
      j7 := J.j7
      ipcTh := J.ipcTh }

end

end

end Fl4ProofsA64.P3
