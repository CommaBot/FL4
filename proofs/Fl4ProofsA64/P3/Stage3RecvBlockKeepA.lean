/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **keeps for the caller blocking on a receive**.

* **`ep_append_narrowA`**: `ep_append` writes only the endpoint's two words and the `Ep` links of the appended TCB and
  of the queue's members (narrower than `ep_append_full`'s `EWrite`).
* **`ntfnWaitKeep_epAppendA`**: over that footprint, every notification waiter other than the appended thread keeps
  its block word and `Ep` links (`NtfnWaitKeepMA`, the mover being the blocking thread).
* **`qblk_recvBlockA`**: `QBlkA` across the caller's spec TCB update and the ordered insertion into the endpoint's
  queue (`IpcSortedA.of_ins`).

* **`wait_for_sender_block_narrowA`**: the narrow write set of a blocking receive without a reply object.

No premise. New module.
-/
import Fl4ProofsA64.P3.EpRecvBlkA
import Fl4ProofsA64.P3.Stage3SortInsA
import Fl4ProofsA64.P3.Stage3IpcFl4KeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R N : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- **`ep_append`'s narrow write set** (module docstring). -/
theorem ep_append_narrowA (hP : EPlaced T E R Bf) (s : S) {e : U64} (he : e ∈ E) (t : obj.Tcb) (state : U64)
    (xs : List U64) (h : P1.QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs) (ht : t ∈ T) (hnt : t ∉ xs) :
    endpoint.ep_append st s e t state ⦃ s' =>
      WritesIn st s s' (fun b => EW e b ∨ ∃ w ∈ t :: xs, TL w b) ⦄ := by
  refine WP.spec_mono (ep_append_full hP s he t state xs h ht hnt) fun s' ⟨_, _, hA, hW⟩ => ?_
  exact ⟨hW.1, hW.2.1, fun b hb hn => hA b hb ⟨fun c => hn (Or.inl c), fun c => hn (Or.inr c)⟩⟩

/-- **Notification waiters other than the blocking thread are kept** (module docstring). -/
theorem ntfnWaitKeep_epAppendA (hP : EPlaced T E R Bf) (hNE : ∀ q ∈ N, q ∉ E) {s s' : S} {e : U64} (he : e ∈ E)
    {t : U64} (ht : t ∈ T) {xs : List U64} (hxs : ∀ y ∈ xs, y ∈ T) (hB : ∀ y ∈ xs, L.mem s (Notif.tBlockA y) = e)
    (hee : ∀ y ∈ T, e.val + 16 ≤ y.val ∨ y.val + 4096 ≤ e.val)
    (w : WritesIn st s s' (fun b => EW e b ∨ ∃ w ∈ t :: xs, TL w b)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hyt : y ≠ t := fun h => hM (by rw [h])
  have hya := hP.tcb y hy
  have hyx : y ∉ xs := fun h => hNE _ hN (by rw [hB y h]; exact he)
  have key : ∀ b : U64, Aligned b → y.val + 3336 ≤ b.val → b.val < y.val + 4096 →
      (b.val = y.val + 3336 ∨ b.val = y.val + 3496 ∨ b.val = y.val + 3504) → L.mem s' b = L.mem s b := by
    intro b hb h1 h2 h3
    refine w.2.2 b hb ?_
    rintro (c | ⟨u, hu, c⟩)
    · have := hee y hy
      unfold EW at c
      omega
    · have huT : u ∈ T := by
        rcases List.mem_cons.1 hu with rfl | hu
        exacts [ht, hxs u hu]
      have hne : u ≠ y := by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Ne.symm hyt
        · exact fun h => hyx (h ▸ hu)
      have := tcb_disj hP hy huT hne
      unfold TL at c
      omega
  have v1 := val_blk hya
  have v2 := val_next hya
  have v3 := val_prev hya
  exact ⟨key _ (a_blk hya).1 (by omega) (by omega) (Or.inl v1),
    key _ (a_prev hya).1 (by omega) (by omega) (Or.inr (Or.inr v3)),
    key _ (a_next hya).1 (by omega) (by omega) (Or.inr (Or.inl v2))⟩

/-- **A blocking receive without a reply object writes** the caller's state, block and reply words, the scheduler's
words, the endpoint's two words and the `Ep` links of the caller and the queue (`wait_for_sender_blockA`'s `FpA`
covers every TCB's links and block word). -/
theorem wait_for_sender_block_narrowA {SR : S → State Unit → Prop} {Wr : State Unit → S → U64 → Prop}
    (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf) (s : S)
    (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    {xs : List U64} (hQ : P1.QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs) :
    endpoint.wait_for_sender st s t e true 0#u64 ⦃ s' => WritesIn st s s' (fun b =>
      (b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 3360) ∨ Wr σ s b ∨ EW e b ∨
        ∃ w ∈ t :: xs, TL w b) ⦄ := by
  have htq : specPtr t ∉ x.epQueue := not_queued_codeA hR ht hkt (runnable_codeA hsr.1) e he x hk
  have hnt : specPtr e ≠ specPtr t := fun h => by rw [h, hkt] at hk; cases hk
  have htxs : t ∉ xs := fun h => by
    obtain ⟨zs, hz, hzx, -⟩ := (hR.at_ep he hk).queue
    obtain rfl : xs = zs := hQ.unique hP.tcb hz
    exact htq (by rw [hzx]; exact List.mem_map_of_mem h)
  unfold endpoint.wait_for_sender
  simp only [↓reduceIte]
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  step with obj.Tcb.set_block_obj.spec as ⟨s2, hs2⟩
  step with obj.Tcb.set_reply_obj.spec as ⟨s3, hs3⟩
  subst hs1 hs2 hs3
  obtain ⟨hA3, r1, r2, -, -⟩ := block_recv_writesA (L := L) (E := E) (R := R) (Bf := Bf) hP s ht e 0#u64
  obtain ⟨hR1, hSR1⟩ := block_recv_relA hO hP s σ hR hSR ht hkt hsr e 0#u64 (rep := none)
    (by simp [optRef]) (fun h => absurd rfl h) rcvPl0A
  refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s4 ⟨⟨hf4, -⟩, hw4⟩
  have hR4 : EpStateRel T E R Bf (L.mem s4)
      (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) none rcvPl0A }))
        (specPtr t)) := hR1.frame hP hf4 (KView.stsAct' _ _)
  have hk4 : (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) none rcvPl0A }))
      (specPtr t)).kheap (specPtr e) = some (.endpoint x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hQ4 : P1.QueueRel (L.mem s4) T .Ep (qOf (L.mem s4) e) xs := by
    obtain ⟨ys, hq4, -⟩ := (hR4.at_ep he hk4).queue
    obtain rfl : xs = ys := hQ.unique hP.tcb (queue_sameA hP.tcb (hR.at_ep he hk) (hR4.at_ep he hk4) hq4)
    exact hq4
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
  refine WP.spec_mono (ep_append_narrowA hP _ he t _ xs hQ4 ht htxs) fun s' hW6 => ?_
  have W3 : WritesIn st s (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e)
      (tReplyA t) 0#u64) (fun b => b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 3360) :=
    ⟨by simp only [LawfulStore.ksb_wr], by simp only [LawfulStore.cpu_wr], fun b hb hn =>
      hA3 b hb ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr h))⟩⟩
  refine ((W3.trans hw4).trans hW6).mono fun b hb => ?_
  rcases hb with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hF.back (ssz_updK_tcb σ (specPtr t) _) W3.1 h))
  · exact Or.inr (Or.inr h)

end

/-- **`QBlkA` across a blocking receive on an endpoint** (module docstring): the caller's TCB changes keeping its
priority, then the endpoint's queue takes it by priority. -/
theorem qblk_recvBlockA {E N : Set ObjRef} {σ σ' : State Unit} (hs : IpcSortedA E N σ) {t p : ObjRef}
    {xt x1 : Tcb} {x x' : Endpoint} (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap p = some (.endpoint x))
    (hpr : x1.tcbPriority = xt.tcbPriority) (hmem : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y))
    (hq : x'.epQueue = specIns x.epQueue (prioOf σ) xt.tcbPriority t)
    (hk' : σ'.kheap = Function.update (Function.update σ.kheap t (some (.tcb x1))) p (some (.endpoint x')))
    (hd : DomKeepA σ σ') : QBlkA E N σ σ' := by
  have hpt : p ≠ t := fun e => by rw [e, hkt] at hk; cases hk
  have atp : σ'.kheap p = some (.endpoint x') := by rw [hk', Function.update_self]
  have att : σ'.kheap t = some (.tcb x1) := by
    rw [hk', Function.update_of_ne (Ne.symm hpt), Function.update_self]
  have same : ∀ a, a ≠ p → a ≠ t → σ'.kheap a = σ.kheap a := fun a h1 h2 => by
    rw [hk', Function.update_of_ne h1, Function.update_of_ne h2]
  have back : ∀ a ob, σ'.kheap a = some ob → (∀ y, ob ≠ .tcb y) → (∀ y, ob ≠ .endpoint y) →
      σ.kheap a = some ob := fun a ob h n1 n2 => by
    have h1 : a ≠ p := fun e => by rw [e, atp] at h; exact n2 _ (Option.some.inj h).symm
    have h2 : a ≠ t := fun e => by rw [e, att] at h; exact n1 _ (Option.some.inj h).symm
    rwa [same a h1 h2] at h
  refine ⟨?_, ?_, ?_, hd⟩
  · refine hs.of_ins hkt ?_ ?_ ?_ ?_
    · intro a z hz
      by_cases c : a = t
      · subst c; rw [hkt] at hz; cases hz; exact ⟨x1, att, hpr⟩
      · have cp : a ≠ p := fun e => by rw [e, hk] at hz; cases hz
        exact ⟨z, by rw [same a cp c]; exact hz, rfl⟩
    · intro a z hz
      by_cases c : a = t
      · subst c; rw [att] at hz; cases hz; exact ⟨xt, hkt, hpr⟩
      · have cp : a ≠ p := fun e => by rw [e, atp] at hz; cases hz
        exact ⟨z, by rwa [same a cp c] at hz, rfl⟩
    · intro q _ y hy
      by_cases c : q = p
      · subst c; rw [atp] at hy; cases hy
        exact ⟨x, hk, Or.inr ⟨hq, hmem⟩⟩
      · have ct : q ≠ t := fun e => by rw [e, att] at hy; cases hy
        exact ⟨y, by rwa [same q c ct] at hy, Or.inl (List.Sublist.refl _)⟩
    · intro q _ y hy
      exact ⟨y, back q _ hy (fun _ e => by cases e) (fun _ e => by cases e), Or.inl (List.Sublist.refl _)⟩
  · intro h q y k hy
    exact h q y k (back q _ hy (fun _ e => by cases e) (fun _ e => by cases e))
  · intro q y hy
    exact ⟨y, back q _ hy (fun _ e => by cases e) (fun _ e => by cases e), id⟩

end

end Fl4ProofsA64.P3
