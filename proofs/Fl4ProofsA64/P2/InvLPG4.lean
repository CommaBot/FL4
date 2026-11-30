/-
# P2 (line P2-A64I, generation 4): the CNodeCopy / CNodeMint local path with no [W] premise, and both CNode arms

AArch64 only (hand-written). `inv_localPathCM` (`P2/InvCM.lean`, x86_64 slhuf gen 9's statement) keeps `hacc`, `hdec`,
`hmv`, `hra` [W] and the program premise `hpz` (`InvRoW` [W], `InvCMRoAccW` [W]). Here all of them are discharged at
`Pre := InvQCMW … K m0` (x86_64 slhuf gen 13-14's user-write-stable `Q`; x86_64's [W]-free members are the chain-state
`inv_pathsKCM4` / `inv_pathsKCM5`, `P2/InvCMPath8.lean`, with gen 14's raw-zero target, `P2/InvCMPathZ.lean`):

* `hacc := invUAccW_of3 … (invCMBlkUW3_ofZ …)`, `hmv := invMoveW_ofU3 … (invCMBlkGdUW3_ofZ …)` (`P2/InvCMBlk.lean`,
  `P2/InvCMPathZ.lean`; the program premise of `move` is `inv_isProgOn`'s tree);
* `hdec` / `hra` from `invDecW_of` / `invRaW_of` (`P2/InvDec.lean`);
* `hpz` from `inv_hpzCM` (`P2/InvCMOnce.lean`) with `hdo := invCMDecOnceW_of … (invCMTailW_of8 …)`
  (`P2/InvCMDecOnce.lean`, `P2/InvCMTail8.lean`);
* `hSeen` / `hps` / `hSC` from `cmSeen_ofW` / `cmPs_ofW` / `cm_coreW` (`P2/InvCMQ.lean`);
* the dischargers stated at x86_64's `SlJAt K ∧ InvQCMW` are used at `InvJA K ∧ InvQCMW` (`P2/InvJA.lean`); `InvJA K`
  holds at every state from the constant premises `hK`, `hU`, `hLA`, `hz` (as `inv_localPathG3`).

**`inv_localPathCMG4`** premises: `hA`, [J] `hK` (`RegionOK`), [J] `hU` (`UserOK`), [J] `hLA` (`IoLayA`), [J] `hz`
(`0 ∉ K.slots`), [P] `hm` (`MasksWr`), [J] `hcdt` (`InvCdtJ`), [J] `hbuf` (`InvBufJ8`: the receive-side IPC buffer's
128 words are aligned user words), [J] `hbufS` (`InvBufSJ8`: the same for the send-side lookup), [J] `huf` (a user-word
write keeps `InvQCMW` and the sets). On x86_64, `hz` / `hcdt` / `hbuf` / `hbufS` come from `SlJAt` (P3: `hz_of`,
`invCdtJ_of`, `invBufJ8_of`, `invBufSJ8_of`) and `huf` from `hufQCMW_of` ([J] `hIw`, [P] `hlk`, with P3 `SlJAt` fields);
here they are the path's named premises (ruling 8 of gen 1: x86_64's `SlJAt`-derived facts as named [J]). No [W].

**`inv_localPathsG4`**: the CNodeDelete-no-PTE path (`inv_localPathG3`, unchanged) and the Copy / Mint path
(`inv_localPathCMG4`) under one set of premises, as a pair (the two arms have different `Pre` and read sets).

No existing statement changes.
-/
import Fl4ProofsA64.P2.InvLPG3
import Fl4ProofsA64.P2.InvCMPathZ
import Fl4ProofsA64.P2.InvCMTail8
import Fl4ProofsA64.P2.InvCMDZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type}

/-- **The CNodeCopy / CNodeMint local path, no [W] premise** (module docstring): `inv_localPathCM` at
`Pre := InvQCMW … K m0` with `hacc`, `hdec`, `hmv`, `hra` and the program premise discharged. Premises: `hA`, [J] `hK`,
[J] `hU`, [J] `hLA`, [J] `hz`, [P] `hm`, [J] `hcdt`, [J] `hbuf`, [J] `hbufS`, [J] `huf`. -/
noncomputable def inv_localPathCMG4 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOK K)
    (hU : E2E.UserOK K) (hLA : IoLayA K) (hz : (0#u64) ∉ K.slots) (number : I64) (p : localinv.Plan)
    (hm : E2E.MasksWr st)
    (hcdt : InvCdtJ st K (InvQCMW st Cs Ω Sg Ac Locks p K m0))
    (hbuf : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → InvBufJ8 st K s)
    (hbufS : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → InvBufSJ8 st K s)
    (huf : ∀ s b v, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      InvQCMW st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  have hJ : ∀ s : S, InvJA (L := L) K s := fun _ => ⟨hK, hU, hLA, hz⟩
  have hPE : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s →
      IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s :=
    fun _ h => h.1.1.1
  have hSeen : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x :=
    fun s h => cmSeen_ofW (fun _ _ _ hJ' _ => hJ'.slots0) K m0 s (hJ s) h
  have hps : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → IoRS (st := st) K Locks s p.slot ∧
      IoRS (st := st) K Locks s (core.num.U64.wrapping_add p.slot 8#u64) :=
    fun s h => cmPs_ofW K m0 s (hJ s) h
  have hSC : InvSlotCN st K p (InvQCMW st Cs Ω Sg Ac Locks p K m0) := fun _ h => by
    obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcap, hsK, -⟩ := cm_coreW h
    exact ⟨hsK, cp, cr, cg, cgb, hcap⟩
  have hcdt' : InvCdtJ st K (fun s => InvJA (L := L) K s ∧ InvQCMW st Cs Ω Sg Ac Locks p K m0 s) :=
    fun s sl h => hcdt s sl h.2
  have hacc : InvCMAccW st ar number p K Locks (InvQCMW st Cs Ω Sg Ac Locks p K m0) := fun s a s1 a1 hE h =>
    invUAccW_of3 hA (P := fun s => InvJA (L := L) K s ∧ InvQCMW st Cs Ω Sg Ac Locks p K m0 s)
      (fun s h => hPE s h.2) (fun s h => hSeen s h.2) (fun s h => hps s h.2)
      (invCMBlkUW3_ofZ hA hcdt' (fun _ _ => hz) (fun s _ h => hbuf s h) (fun s _ h => hbufS s h))
      s a s1 a1 ⟨hJ s, hE⟩ h
  have hmv : InvMoveW st ar number p K Locks m0 (InvQCMW st Cs Ω Sg Ac Locks p K m0) := fun s a s1 a1 hE h =>
    invMoveW_ofU3 hA (P := fun s => InvJA (L := L) K s ∧ InvQCMW st Cs Ω Sg Ac Locks p K m0 s)
      (fun _ h => h.1.regionOK) (fun _ h => h.1.userOK) (fun _ h => h.1.ioLayA) (fun s h => hPE s h.2)
      (fun s h => hSeen s h.2) (fun s h => hps s h.2) (fun _ h => h.2.1.1.2)
      (inv_isProgOn hA (fun s h => hPE s h.2) (fun s h => hSC s h.2) (inv_isProg S number p))
      (invCMBlkGdUW3_ofZ hA hcdt' (fun _ _ => hz) (fun s _ h => hbuf s h) (fun s _ h => hbufS s h))
      s a s1 a1 ⟨hJ s, hE⟩ h
  have hEnt : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → CMEnt st K Cs Locks p s :=
    fun s h => cmEnt_ofW h h hcdt hz
  have hdo : InvCMDecOnceW st ar number p K Locks (InvQCMW st Cs Ω Sg Ac Locks p K m0) :=
    invCMDecOnceW_of hA hPE (fun _ h => h.1.2.2.1) hEnt (fun _ h => cmSl_ofW h)
      (invCMTailW_of8 hA hPE (fun _ h => h.1.2.2.1) hEnt (fun _ h => cmSl_ofW h) hbuf)
  inv_localPathCM ar hA hK hU number p hm hPE hacc
    (invDecW_of hA (fun _ _ => hK) (fun _ _ => hLA) hPE hSeen) hmv (invRaW_of hA hPE hSeen) huf
    (inv_hpzCM hA hm hPE hSC hSeen hps hacc hdo)

/-- **Both CNode arms of the frame-cap invocation path, no [W] premise**: the CNodeDelete-no-PTE path
(`inv_localPathG3`, at `Pre := InvQL`) and the CNodeCopy / CNodeMint path (`inv_localPathCMG4`, at `Pre := InvQCMW`).
Premises: the union of theirs (`hA`, [J] `hK`, [J] `hU`, [J] `hLA`, [J] `hz`, [P] `hm`; Delete: [J] `hvs`, [J] `hcdt`,
[J] `huf`; Copy / Mint: [J] `hcdtC`, [J] `hbuf`, [J] `hbufS`, [J] `hufC`). -/
noncomputable def inv_localPathsG4 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOK K)
    (hU : E2E.UserOK K) (hLA : IoLayA K) (hz : (0#u64) ∉ K.slots) (number : I64) (p : localinv.Plan)
    (hm : E2E.MasksWr st)
    (hvs : InvVsJ st K (InvQL st Cs Ω Sg Ac Locks p K m0))
    (hcdt : InvCdtJ st K (InvQL st Cs Ω Sg Ac Locks p K m0))
    (huf : ∀ s b v, InvQL st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      InvQL st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (hcdtC : InvCdtJ st K (InvQCMW st Cs Ω Sg Ac Locks p K m0))
    (hbuf : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → InvBufJ8 st K s)
    (hbufS : ∀ s, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → InvBufSJ8 st K s)
    (hufC : ∀ s b v, InvQCMW st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      InvQCMW st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) ×
      E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  (inv_localPathG3 ar hA hK hU hLA hz number p hm hvs hcdt huf,
    inv_localPathCMG4 ar hA hK hU hLA hz number p hm hcdtC hbuf hbufS hufC)

end

end Fl4ProofsA64.P2.PathObl
