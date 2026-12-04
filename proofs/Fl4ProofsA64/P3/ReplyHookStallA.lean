/-
P3 (AArch64, delete hooks W3 Reply): **the stall words of `reply_pop` across its prefix** on one core.

* `replyPopPrepare_keepA`: the prefix `replyPopPrepareA` keeps every aligned word off the SC write set and off the
  reply objects.
* `JStage3TA.runCaller_offA`: a VCPU's `RUN_CALLER` word is such a word.
* `JStage3TA.replyStallA`: the donation's stall hypothesis of `ReplyPopLocalQA` at [S] `numNodes = 1`.

Premises: [P] `hCs`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.ReplyStallA
import Fl4ProofsA64.P3.ReplyRemoveQA
import Fl4ProofsA64.P3.DelNtfnRecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The pop prefix writes SC words and reply words only.** -/
theorem replyPopPrepare_keepA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) :
    replyPopPrepareA (st := st) s r ⦃ s' => ∀ b, Aligned b → ¬ MWrA (st := st) Z m σ s b →
      (∀ q ∈ R, ¬ (q.val ≤ b.val ∧ b.val < q.val + 32)) → L.mem s' b = L.mem s b ⦄ := by
  obtain ⟨ra, nx, pv⟩ := replyHeadWordsA H PE HS hc hl
  obtain ⟨⟨x, n, hk, hL⟩, hm, hn, _⟩ := HS.stackRel sc hc
  have hr : r ∈ R := hm r (by simp [hl])
  obtain ⟨y, hky, hy, hh, hp, ht⟩ := HS.popFacts PE HE hc (by rw [hl]; rfl)
  have hPopp : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) →
      x.scReplies.tail.head? = optRefS (rest.headD 0#u64) := by
    rw [← pv]
    exact hp
  have offR : ∀ (s1 : S) (q v b : U64), q ∈ R → Aligned b →
      (∀ q ∈ R, ¬ (q.val ≤ b.val ∧ b.val < q.val + 32)) →
      L.mem (L.wr s1 (rNextA q) v) b = L.mem s1 b := by
    intro s1 q v b hq hb off
    have na := replyNextPlaceA (Z := Z) PE hq
    refine L.mem_wr_ne na.1 hb fun e => off q hq ?_
    have := na.2
    omega
  unfold replyPopPrepareA
  refine WP.spec_bind (obj.Reply.next.spec s r) ?_
  rintro a rfl
  rw [nx]
  refine WP.spec_bind (obj.Reply.prev.spec s r) ?_
  rintro a rfl
  rw [pv, nextRawEq, bind_ok, ra]
  refine WP.spec_bind (reply_pop_scA H hc hky hy hh hPopp ht) ?_
  rintro s1 ⟨z, k, -, -, -, w1, -⟩
  have available : ∀ d ∈ rest, d ∈ R := fun d hd => hm d (by rw [hl]; exact List.mem_cons_of_mem _ hd)
  have step : (if rest.headD 0#u64 != 0#u64 then obj.Reply.set_next_raw st (rest.headD 0#u64) s1 (sc ||| 1#u64)
      else ok s1) ⦃ s2 => ∀ b, Aligned b → (∀ q ∈ R, ¬ (q.val ≤ b.val ∧ b.val < q.val + 32)) →
        L.mem s2 b = L.mem s1 b ⦄ := by
    cases rest with
    | nil => exact (WP.spec_ok _).2 fun _ _ _ => rfl
    | cons q rest =>
      have hq := available q (by simp)
      have hn : q ≠ 0#u64 := fun e => (PE.rep q hq).2.1 (by rw [e]; rfl)
      simp only [List.headD_cons, show (q != 0#u64) = true from by simpa using hn, ↓reduceIte,
        setNextRawEq, WP.spec_ok]
      exact fun b hb off => offR s1 q _ b hq hb off
  refine WP.spec_bind step ?_
  intro s2 k2
  rw [setNextZeroEq, WP.spec_ok]
  intro b hb hM off
  rw [offR s2 r _ b hr hb off, k2 b hb off]
  exact w1.mem_eq hb hM

end Store
end
end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4SpecA64

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **A VCPU's `RUN_CALLER` word is written by no SC step, and is in no reply object.** -/
theorem JStage3TA.runCaller_offA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R) s a σ m)
    {v : U64} (hv : v ∈ Z.V) :
    Aligned (wa v 24#u64) ∧ ¬ MWrA (st := st) Z m σ s (wa v 24#u64) ∧
      (∀ q ∈ Rp, ¬ (q.val ≤ (wa v 24#u64).val ∧ (wa v 24#u64).val < q.val + 32)) := by
  obtain ⟨Pt, Ub, -, -, arm, -, -, -, -, -, apart, -⟩ := J.j7
  have hH := arm.vh v hv
  have hfit := J.ent.heap.fits v _ hH
  have hal := J.ent.heap.align v _ hH
  simp only [HKind.bits] at hfit hal
  have o24 : (24#u64 : U64).val = 24 := by simp
  have ev : (wa v 24#u64).val = v.val + 24 := by
    rw [wa_valm, o24]; exact Nat.mod_eq_of_lt (by omega)
  have al : Aligned (wa v 24#u64) := by show _ % 8 = 0; rw [ev]; omega
  have inObj : InObj v (.other 12) (wa v 24#u64) := by
    unfold InObj; simp only [HKind.bits]; omega
  have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) (wa v 24#u64) := by
    rintro c ⟨z, hz⟩ ⟨c1, c2⟩
    have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
    have := J.ent.heap.disj v _ c _ hH hz ne
    simp only [HKind.bits] at this
    rw [e] at c2
    omega
  have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v 24#u64 := by
    intro g hg e
    exact apart _ ⟨v, hv, 24#u64, by omega, by omega, rfl⟩ g hg e
  have offI : ¬ IpcObjWA N E Rp (wa v 24#u64) := J.ipc_off_hobjA hH (by simp) inObj
  have off := J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ hsc hg
  exact ⟨al, fun h => off (Or.inl h), fun q hq h => offI (Or.inr (Or.inr ⟨q, hq, h⟩))⟩

/-- **The stall of the donor after the pop prefix is the no-op on one core** (module docstring). -/
theorem JStage3TA.replyStallA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {sc r f : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) (hf : f ∈ Z.T)
    {s1 : S} (hrun : replyPopPrepareA (st := st) s r = ok s1) :
    smp.remote_tcb_stall st ar s1 a f = ok (s1, a) := by
  obtain ⟨s', hr', x, k, hk, -, H1, -, -, -, vc⟩ :=
    spec_existsA (replyPopPrepareRefA J.sr J.ipcPlace J.iplaced.e J.ep J.reply hc hl)
  rw [hrun] at hr'
  cases ok_inj_ff hr'
  obtain ⟨s'', hr'', keep⟩ := spec_existsA (replyPopPrepare_keepA J.sr J.iplaced.e J.ep J.reply hc hl)
  rw [hrun] at hr''
  cases ok_inj_ff hr''
  have aff : ∀ t ∈ Z.T, L.mem s1 (affA t) = L.cpu s1 := fun t ht => by
    rw [J.sr.aff_eq H1 ht ht, J.sr.cpu_eq H1]
    exact J.onCore_single hCs h1 ht
  have vf : L.mem s1 (wa f 3664#u64) = L.mem s (wa f 3664#u64) := vc f hf
  refine stall_single_noopA a (aff f hf) fun h0 h2 => ?_
  rw [vf] at h0 h2 ⊢
  rcases J.vcRun.tcb f hf with e | hv
  · exact absurd e h0
  obtain ⟨al, hM, hR⟩ := J.runCaller_offA hv
  have ew := keep _ al hM hR
  rw [ew] at h2 ⊢
  rcases J.vcRun.vcpu _ hv with e | ht
  · exact absurd e h2
  exact aff _ ht

end

end

end Fl4ProofsA64.P3
