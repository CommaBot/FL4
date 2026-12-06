/-
P3 (aarch64, A64-P3 Lift 3b labels, SetIPCBuffer ≠ 0, step 2): **placement of a newly tracked IPC buffer** at the state
after the slot-2 delete (before the `cdt::insert`).

The buffer's 128 words `bufW w k` are inserted into `Bf` (`Bf' = insert (w, specPtr w) Bf`). Their placement is not a
record field at the old `Bf`, so it is derived here from **plain hypotheses of these lemmas** (no named premise):

* **`BufLiveA st OS s w`** (post-delete liveness): `w ≠ 0`, `w` is 1024-aligned and each word lies in a live non-device
  `Frame` cap of an `OS` slot (the source cap of the insert, still there after the slot-2 delete).
* **`hag`** (post-delete agreement; delframe's `FrAgA` at the 128 words): FL4's memory and the spec's user memory agree
  on each word.
* **`hth`** (typed-heap cover): the words lie in a typed `other` object of `Z.th`. No record field gives it for a live
  frame (`IpcSchedPlacementA.buffer` is the tracked-buffer instance of it).

From them: `EPlaced` / `IPlacedA` at `Bf'` (`bufNewPlaceA`, heap disjointness from `HeapOK`, `utIpc`, `FrameOK`), the
buffer clause of `IpcSchedPlacementA` (`bufNewPlaceThA`), the endpoint relation's `buf` clause (`EpStateRel.bufGrowA`),
`bufVs` at `Bf'` and the `os` / `vs` / `page` / `vcw` clauses of `BufOffA` for the new words (`bufNewOffA`), and the
assembled `BufOffA` at `Bf'` (`BufOffA.insertA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapInsertTA
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P3.VcpuDelFrameA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **Post-delete liveness of a new buffer** (module docstring): `w ≠ 0`, 1024-aligned, and every word of its 1 KiB
buffer lies in a non-device `Frame` cap of an `OS` slot. -/
def BufLiveA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (w : U64) : Prop :=
  w ≠ 0#u64 ∧ w.val % 1024 = 0 ∧ ∀ k : U64, k.val < 128 → ∃ u ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st s u = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ptr.val ≤ (bufW w k).val ∧ (bufW w k).val < ptr.val + 2 ^ bits.val

theorem bufW_valLiveA {w k : U64} (h : w.val % 1024 = 0) (hk : k.val < 128) : (bufW w k).val = w.val + 8 * k.val := by
  have hb : w.val < 2 ^ 64 := w.bv.isLt
  exact bufW_valA (by omega)

theorem bufW_alignedLiveA {w k : U64} (h : w.val % 1024 = 0) (hk : k.val < 128) : Aligned (bufW w k) := by
  unfold Aligned
  rw [bufW_valLiveA h hk]
  omega

/-- The words of a grown tracked set. -/
theorem BufW_insertA {w : U64} {x : Fl4SpecA64.Word} {Bf : Set (U64 × Fl4SpecA64.Word)} {a : U64} :
    BufW (insert (w, x) Bf) a ↔ (∃ k : U64, k.val < 128 ∧ a = bufW w k) ∨ BufW Bf a := by
  constructor
  · rintro ⟨bp, hbp, k, hk, e⟩
    rcases hbp with rfl | hbp
    · exact Or.inl ⟨k, hk, e⟩
    · exact Or.inr ⟨bp, hbp, k, hk, e⟩
  · rintro (⟨k, hk, e⟩ | ⟨bp, hbp, k, hk, e⟩)
    · exact ⟨(w, x), Or.inl rfl, k, hk, e⟩
    · exact ⟨bp, Or.inr hbp, k, hk, e⟩

/-- **A word of a frame object is off every other heap object.** -/
theorem frameWord_offA {H : Heap} (hH : HeapOK H) {ptr q : U64} {bits : Nat} (hp : H ptr = some (.other bits))
    {kd : HKind} (hq : H q = some kd) (hne : ∀ z, kd ≠ .other z) {b : U64} (h1 : ptr.val ≤ b.val)
    (h2 : b.val < ptr.val + 2 ^ bits) : b.val < q.val ∨ q.val + 2 ^ kd.bits ≤ b.val := by
  by_cases e : q = ptr
  · rw [e, hp] at hq
    exact absurd (Option.some.inj hq).symm (hne _)
  · have := hH.disj ptr (.other bits) q kd hp hq (Ne.symm e)
    have hb : (HKind.other bits).bits = bits := rfl
    rw [hb] at this
    omega

/-- The new words lie in `J7`'s user-frame set. -/
theorem bufNewUbA {OS Ub : Set U64} {s : S} (fu : Fl4ProofsA64.P1.W7.R.ST.FrUb st Ub OS s) {w : U64}
    (h : BufLiveA st OS s w) {k : U64} (hk : k.val < 128) : bufW w k ∈ Ub := by
  obtain ⟨-, h1024, hl⟩ := h
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, l1, l2⟩ := hl k hk
  exact fu u hu ptr size rights x1 x2 x3 x4 hc bits hb _ (bufW_alignedLiveA h1024 hk) l1 l2

section rec
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`IPlacedA` (hence `EPlaced`) at the grown set** (module docstring). -/
theorem JStage3A.bufNewPlaceA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    {w : U64} (hl : BufLiveA st OS s w) :
    IPlacedA N Z.T E Rp (insert (w, specPtr w) Bf) := by
  obtain ⟨Pt, Ub, vr, arm, uf, fo, link, frub, ubal, vcub, hut⟩ := Vcpu.J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hH := J.sys.ent.heap
  have hnew : ∀ k : U64, k.val < 128 → ∃ ptr bits, H ptr = some (.other bits) ∧ ptr.val ≤ (bufW w k).val ∧
      (bufW w k).val < ptr.val + 2 ^ bits := fun k hk => by
    obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, l1, l2⟩ := hl.2.2 k hk
    obtain ⟨q, z, hq, hbz, hq1, hq2⟩ := (fo u hu ptr size rights x1 x2 x3 x4 hc bits hb).obj
    exact ⟨q, z, hq, by omega, by omega⟩
  have P := J.iplaced
  have off : ∀ {q : U64} {kd : HKind}, H q = some kd → (∀ z, kd ≠ .other z) → ∀ k : U64, k.val < 128 →
      (bufW w k).val < q.val ∨ q.val + 2 ^ kd.bits ≤ (bufW w k).val := fun hq hne k hk => by
    obtain ⟨ptr, bits, hp, l1, l2⟩ := hnew k hk
    exact frameWord_offA hH hp hq hne l1 l2
  have bf := bfSpec_insertA J.bfSpec w
  refine ⟨P.n, ⟨P.e.tcb, P.e.ep, P.e.rep, P.e.et, P.e.rt, P.e.er, fun b hb => ?_, fun b hb t ht => ?_,
    fun b hb e he => ?_, fun b hb r hr => ?_, binj_of_bfSpecA bf⟩, P.ne, P.nr, fun nn hn b hb => ?_⟩
  · rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact bufW_alignedLiveA hl.2.1 hk
    · exact P.e.balign b hb
  · rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
      simpa only [HKind.bits, Nat.reducePow] using off htH (fun _ e => by cases e) k hk
    · exact P.e.bt b hb t ht
  · rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · simpa only [HKind.bits, Nat.reducePow] using off (J.utIpc.ep e he) (fun _ e => by cases e) k hk
    · exact P.e.be b hb e he
  · rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · simpa only [HKind.bits, Nat.reducePow] using off (J.utIpc.reply r hr) (fun _ e => by cases e) k hk
    · exact P.e.br b hb r hr
  · rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · simpa only [HKind.bits, Nat.reducePow] using off (J.utIpc.ntfn nn hn) (fun _ e => by cases e) k hk
    · exact P.nb nn hn b hb

/-- **The buffer clause of `IpcSchedPlacementA` at the grown set**, from the typed-heap cover `hth` (module docstring). -/
theorem Endp.IpcSchedPlacementA.growA {th : TypedHeapA} {N E R : Set U64} {Bf : Set (U64 × Word)} {x : Word} {w : U64}
    (P : IpcSchedPlacementA th N E R Bf)
    (hth : ∀ k : U64, k.val < 128 → ∃ p len, th p = some (.other len) ∧ p.val ≤ (bufW w k).val ∧
      (bufW w k).val < p.val + len) : IpcSchedPlacementA th N E R (insert (w, x) Bf) :=
  ⟨P.notification, P.endpoint, P.reply, fun b hb => by
    rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact hth k hk
    · exact P.buffer b hb⟩

/-- **The endpoint relation at the grown set**, from the post-delete agreement `hag` of the new words. -/
theorem Endp.EpStateRel.bufGrowA {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {m : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (h : EpStateRel T E R Bf m σ) {w : U64} (hw : w.val % 1024 = 0)
    (hag : ∀ k : U64, k.val < 128 →
      (m (bufW w k)).bv = loadWordAt σ.machineState.underlyingMemory (specPtr (bufW w k))) :
    EpStateRel T E R (insert (w, specPtr w) Bf) m σ :=
  ⟨h.ep, h.reply, h.tcb, fun bp hbp k hk => by
    rcases hbp with rfl | hbp
    · have e : bufAddr (specPtr w) k.val = specPtr (bufW w k) := bufAddr_specPtrWrapA w k hk
      show (m (bufW w k)).bv = loadWordAt _ (bufAddr (specPtr w) k.val) ∧ (bufAddr (specPtr w) k.val).toNat % 8 = 0
      refine ⟨by rw [e]; exact hag k hk, ?_⟩
      have := bufW_alignedLiveA hw hk
      unfold Aligned at this
      rw [e, specPtr_toNat]
      omega
    · exact h.buf bp hbp k hk⟩

set_option maxHeartbeats 2000000 in
/-- **The new words are off `OS`, the VSpace words, the scheduler pages and the VCPU words** (clauses of `BufOffA`),
and off the reachable VSpace words (`bufVs`), at the state after the delete (module docstring). -/
theorem JStage3A.bufNewOffA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    {w : U64} (hl : BufLiveA st OS s w) :
    (∀ k : U64, k.val < 128 → ¬ InOS OS (bufW w k)) ∧
    (∀ k : U64, k.val < 128 → ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (bufW w k)) ∧
    (∀ k : U64, k.val < 128 → ∀ p, SchedPageA st Z OS s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      bufW w k ≠ wa p o) ∧
    (∀ k : U64, k.val < 128 → ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → bufW w k ≠ wa v o) ∧
    (∀ k : U64, k.val < 128 → ¬ VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) (bufW w k)) := by
  obtain ⟨Pt, Ub, vr, arm, uf, fo, link, frub, ubal, vcub, hut⟩ := Vcpu.J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hU : ∀ k : U64, k.val < 128 → bufW w k ∈ Ub := fun k hk => bufNewUbA frub hl hk
  have sub : VsPtA Z.Pp Z.S1 Z.Y ⊆ Pt := by
    rintro p (h | h | ⟨y, hy, rfl⟩)
    · exact link p (by unfold SchedPageA; exact Or.inl h)
    · exact link p (by unfold SchedPageA; exact Or.inr (Or.inl h))
    · exact link _ (by unfold SchedPageA; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))))))
  have sub' := hut Pp Tb Lv J.sys.ent.vs
  refine ⟨fun k hk => UbFr.offOS uf J.sys.sysl.fo _ (hU k hk),
    fun k hk hv => (VrOK.monoPtA vr sub).ub _ hv.vsR (hU k hk),
    fun k hk p hp o ho1 ho2 e => vr.ub _ (Or.inl ⟨p, link p hp, o, ho1, ho2, e⟩) (hU k hk),
    fun k hk v hv o ho1 ho2 e => vcub _ ⟨v, hv, o, ho1, ho2, e⟩ (hU k hk), fun k hk hv => ?_⟩
  have hbPt : VsR (L.ksb s) Pt (bufW w k) := by
    rcases hv with ⟨p, hp, o, ho1, ho2, e⟩ | has
    · exact Or.inl ⟨p, sub' hp, o, ho1, ho2, e⟩
    · exact Or.inr has
  exact vr.ub _ hbPt (hU k hk)

/-- **`BufOffA` at the grown set** from `BufOffA` at `Bf`, the new words' clauses and the new pair's pin. -/
theorem BufOffA.insertA {Z' : XSetsA} {OS : Set U64} {s : S} {Bf : Set (U64 × Fl4SpecA64.Word)} {w : U64}
    (B : BufOffA st Z' OS s Bf)
    (os : ∀ k : U64, k.val < 128 → ¬ InOS OS (bufW w k))
    (vs : ∀ k : U64, k.val < 128 → ¬ VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s) (bufW w k))
    (page : ∀ k : U64, k.val < 128 → ∀ p, SchedPageA st Z' OS s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      bufW w k ≠ wa p o)
    (vcw : ∀ k : U64, k.val < 128 → ∀ v ∈ Z'.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → bufW w k ≠ wa v o)
    (pin : BufPinA st Z'.T OS s w) : BufOffA st Z' OS s (insert (w, specPtr w) Bf) :=
  ⟨fun b hb => by
    rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact os k hk
    · exact B.os b hb,
  fun b hb => by
    rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact vs k hk
    · exact B.vs b hb,
  fun b hb p hp o ho1 ho2 => by
    rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact page k hk p hp o ho1 ho2
    · exact B.page b hb p hp o ho1 ho2,
  fun b hb v hv o ho1 ho2 => by
    rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
    · exact vcw k hk v hv o ho1 ho2
    · exact B.vcw b hb v hv o ho1 ho2,
  fun bp hbp => by
    rcases hbp with rfl | hbp
    · exact pin
    · exact B.pin bp hbp⟩

end rec

end

end

end Fl4ProofsA64.P3
