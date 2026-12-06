/-
P3 (aarch64, Stage 5, line pool, Step 1): **the shared context of the MakePool record lift**, `PoolCtxA`.

The five bundles `Stage3Pool{Caps,Heap,Spec,Ipc,Sys}A` all run on the *dropped* record `Zd = dropZA D Z` (`D = utDA frame 12`),
the footprint `Expo.w1` from the post-restart state, and the grown record `Zn = { Zd with Pp := insert frame Zd.Pp, G := G' }`
at the grown view `m' = dropMA D m` (`McGrowA m m'`, `dropMA_growA`: no `dropMA D m = m` premise). `PoolCtxA` bundles
the facts every field-group module (`Stage3Pool{Shape,Mem,SysEnd,Rec}A`) reads from `makePool_perform_dropA`'s post, so a
group takes ONE context parameter (AGENTS.md "Proof records" rules 3 and 5; a new fact is a new field).

* `PoolCtxA`: the context (all fields are facts of `makePool_perform_dropA`'s post or its decode-site hypotheses).
* `PoolCtxA.ofDrop`: builds it from that post's conjuncts (the assembly calls it inside `WP.spec_mono`).
* `PoolCtxA.grow`: `McGrowA m m'`.

Named premises: the decode-site [W] holders `holdP`/`holdD` (the parent and destination slots are slots of a spec CNode, as
`Stage3ArmCnCopyA`). No other premise. New definitions only.
-/
import Fl4ProofsA64.P3.UtMakePoolA
import Fl4ProofsA64.P3.McGrowUtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The MakePool lift's shared context** (module docstring). `Zd`/`Hd`/`OSd` are the dropped record's sets, `s`/`s5`
the states before the restart write and after the table write, `σ1` the spec state after the restart (dropped), `σ'` the spec
outcome, `Zn`/`m'` the grown record's sets and view, `m` the view before the drop. -/
structure PoolCtxA (AR : A → HwRootA → Prop) (Zd : XSetsA) (Hd : Heap) (OSd : Set U64) (s s5 : S) (a : A)
    (σ1 σ' : State Unit) (Zn : XSetsA) (m m' : McState) (parent dest : CslotPtr) (frame fi i base : U64) : Prop where
  /-- the grown record is the dropped one with the pool added and the ghost chains replaced. -/
  zn : Zn = { Zd with Pp := insert frame Zd.Pp, G := Zn.G }
  hm : m' = dropMA (utDA frame 12) m
  /-- the FL4 footprint, slot caps and spec outcome shape. -/
  expo : MakePoolExpoA st Hd OSd s s5 σ1 σ' parent dest frame i base
  /-- the core post at the grown record. -/
  jat : JAtZAX (L := L) AR Zn s5 a σ' m'
  tree : TreeA st OSd Zn.G.chains Zn.G.par s5
  /-- (group J5, `Stage3PoolJ5A`) J5's MDB facts at the grown ghost. -/
  j5c : MdbInvA st Zn.G.chains Zn.G.par s5 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Zn.G.chains s5 ∧ HandlersActiveA st Zn.G.chains s5
  /-- no dead joint object in the parent's used prefix (of the dropped record). -/
  dd : DeadDrop4KA Zd Hd frame fi
  hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false
  hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ())
  hcd : capA st s (cslotAddrA dest) = .Null
  hi : i.val < 128
  hfree : L.mem s (atAF (L.ksb s) i) = 0#u64
  hbase : base.val = i.val * 512
  absP : AbsSlotA Zd.th parent
  absD : AbsSlotA Zd.th dest
  /-- [W] the parent slot is a slot of a spec CNode (so `PoolStepA.kh` excludes TCB changes). -/
  holdP : ∃ pp, parent.1 = specPtr pp ∧ Zd.th pp = some (.cnode parent.2.length)
  /-- [W] likewise the destination slot. -/
  holdD : ∃ pp, dest.1 = specPtr pp ∧ Zd.th pp = some (.cnode dest.2.length)

variable {st} {AR : A → HwRootA → Prop} {Zd Zn : XSetsA} {Hd : Heap} {OSd : Set U64} {s s5 : S} {a : A}
  {σ1 σ' : State Unit} {m m' : McState} {parent dest : CslotPtr} {frame fi i base : U64}

/-- The grown view contains the old one (`McGrowA`, R1): replaces the old premise `dropMA D m = m`. -/
theorem PoolCtxA.grow (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base) :
    McGrowA m m' := C.hm ▸ dropMA_growA _ m

/-- A CNode holder of an undropped slot is one of the dropped record, given the slot is abstract there. -/
theorem poolHold_dropA {D : Set ObjRef} {th : TypedHeapA} {sl : CslotPtr} {pp : U64} (hsl : sl.1 = specPtr pp)
    (hc : th pp = some (.cnode sl.2.length)) (hA : AbsSlotA (dropThA D th) sl) :
    ∃ pp, sl.1 = specPtr pp ∧ dropThA D th pp = some (.cnode sl.2.length) := by
  obtain ⟨q, e, h⟩ := hA
  have eq : q = pp := specPtr_inj (e.symm.trans hsl)
  subst eq
  rcases h with h | ⟨h, -⟩
  · exact ⟨q, hsl, h⟩
  · have := (dropThA_someA.1 h).2
    rw [hc] at this
    cases this

/-- **The context from `makePool_perform_dropA`'s post** (its conjuncts, in order, with the decode-site holders on the
undropped typed heap `th`). -/
theorem PoolCtxA.ofDrop {Z : XSetsA} (hZ : Zd = dropZA (utDA frame 12) Z)
    (hn : Zn = { Zd with Pp := insert frame Zd.Pp, G := Zn.G }) (hm : m' = dropMA (utDA frame 12) m)
    (expo : MakePoolExpoA st Hd OSd s s5 σ1 σ' parent dest frame i base)
    (jat : JAtZAX (L := L) AR Zn s5 a σ' m') (tree : TreeA st OSd Zn.G.chains Zn.G.par s5)
    (j5c : MdbInvA st Zn.G.chains Zn.G.par s5 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Zn.G.chains s5 ∧ HandlersActiveA st Zn.G.chains s5)
    (dd : DeadDrop4KA Zd Hd frame fi)
    (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hcd : capA st s (cslotAddrA dest) = .Null) (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
    (hbase : base.val = i.val * 512) (absP : AbsSlotA Zd.th parent) (absD : AbsSlotA Zd.th dest)
    {pp pd : U64} (hP : parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
    (hD : dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length)) :
    PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base := by
  subst hZ
  exact { zn := hn, hm := hm, expo := expo, jat := jat, tree := tree, j5c := j5c, dd := dd, hcp := hcp, hnc := hnc, hcd := hcd,
          hi := hi, hfree := hfree, hbase := hbase, absP := absP, absD := absD,
          holdP := poolHold_dropA hP.1 hP.2 absP, holdD := poolHold_dropA hD.1 hD.2 absD }

end

end

end Fl4ProofsA64.P3
