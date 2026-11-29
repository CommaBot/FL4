/-
P1 (aarch64, gen 68): **the reset side of the untyped decode's reset branch** (Architect ruling of 2026-11-28
10:35Z, items 1–2) — what `untyped::retype` with `reset = true` (untyped.rs:266–290) needs between the decode's
restart and the creation over the shrunk sets.

* **`untyped.retype.resetT`**: the reset retype is `reset_untyped`, then on `Ok` the non-reset retype from the
  reset's exit, an error ending it (x86 P3 `retype_reset_wp`, UtRetResetJ, ported).
* **`DropOK.restart`**: QueueHeapDrop's `DropOK` across the decode's restart (`set_thread_state` writes the current
  thread's state word and the core's `SCHED_ACTION` word, `restart_frame`; the action kept or choose-new,
  `vckW2`): a dropped object's words lie in no kept object and off the nodes (`DropOK.nodes`), the kept objects'
  link words are `Ω` words, other TCB fields or other node words (`heap_word`). With it the reset's `ResetOK` at
  the restart state comes from `ResetOK` at the decode's start.
* **`untyped.reset_untyped.wr`**: the RAM reset writes only `RstW` — the region, the slot's two cap words
  (`obj.Slot.set_cap.wrx`) and the preemption point's words (`PPW`) — over gen 67's generic loop `loopR` with
  QueueReset's `RInv` riding along for the preemption point's `BlkOK`. **`capA_keepRst`**: every `OffR` slot but
  the reset's keeps its cap along it (`os_not_ppw`).
* **`RegionIn`** (l4v `valid_untyped`, Untyped_AI: every object meeting an untyped's region lies inside it) and
  **`OSOK.dropR`**: the slots off the region are placed over the dropped heap. **`reset_offCov`**: a slot covered
  by a cap of a slot without descendants of a childless untyped lies off its region (`reset_null`'s argument).
* **Device untypeds** (`is_device`: no `clear_free`, no preemption point, nothing dropped — the region may hold the
  kernel image, so `ResetOK`'s `DropOK` / `RegionOffNodes` are not asked): **`StZ.devRst`**, the cap rewritten with
  free index 0 keeps `StZ ∧ FrameOK ∧ CoverZ` over the same sets; **`untyped.reset_untyped.devZ`** the reset.

No named premise; new definitions and theorems only. Case hypotheses: QueueUtRetype's `ResetOK`, `BlkOK`,
`CapSlotW`, `RegionIn` (all at the decode's start in MdbUtR's record).
-/
import Fl4ProofsA64.P1.MdbRstZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- A word at offset `K` (a multiple of 8 below the size) of a heap object of at least 8 bytes. -/
theorem heap_word {H : Heap} (hH : HeapOK H) {q : U64} {k : HKind} (hq : H q = some k) (hk : 3 ≤ k.bits)
    {K : U64} (h8 : K.val % 8 = 0) (hK : K.val < 2 ^ k.bits) :
    Aligned (wa q K) ∧ (wa q K).val = q.val + K.val ∧ InObj q k (wa q K) := by
  have ha := hH.align q k hq
  have hf := hH.fits q k hq
  have hv : (wa q K).val = q.val + K.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have h8' : 8 ∣ 2 ^ k.bits := by
    have : 2 ^ k.bits = 2 ^ 3 * 2 ^ (k.bits - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  have hq8 : q.val % 8 = 0 := by have := Nat.mod_mod_of_dvd q.val h8'; omega
  refine ⟨?_, hv, ?_, ?_⟩
  · unfold Aligned; rw [hv]; omega
  · rw [hv]; omega
  · rw [hv]; omega

/-- **`DropOK` across the decode's restart** (the current thread's state word and the current core's
`SCHED_ACTION` word written; the action kept or set to choose-new). -/
theorem DropOK.restart {H : Heap} {D : U64 → Prop} {Cs : Set U64} {s s2 : S} (P : DropOK st H D Cs s)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (hw : WritesIn st s s2 (fun b => b = stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hact : L.actionW s2 = L.actionW s ∨ L.actionW s2 = sched.ACTION_CHOOSE_NEW) :
    DropOK st H D Cs s2 := by
  have hH := P.heap
  have hN := q.nodes _ q.cur
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hcA : TcbAddr (L.curW s) := q.tcbs _ hct
  have sv : (stA (L.curW s)).val = (L.curW s).val + 3328 := by rw [stA_eq, field_val hcA (by simp)]; simp
  have nv : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val = L.nodeBase s (L.cpu s) + 16 := by
    rw [nodeAt_val hN (by rw [act_val]; omega), act_val]
  have kw : ∀ b, Aligned b → b.val ≠ (L.curW s).val + 3328 → b.val ≠ L.nodeBase s (L.cpu s) + 16 →
      L.mem s2 b = L.mem s b := fun b ha h1 h2 => hw.2.2 b ha (by
    rintro (e | e)
    · exact h1 (by rw [e, sv])
    · exact h2 (by rw [e, nv]))
  have ksE : ∀ c o, L.nodeAt s2 c o = L.nodeAt s c o := fun c o => nodeAt_of_ksb hw.1 c o
  have nbE : ∀ c, L.nodeBase s2 c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hw.1]
  -- words of a dropped object
  have kd : ∀ p k, H p = some k → D p → ∀ b, Aligned b → InObj p k b → L.mem s2 b = L.mem s b := by
    intro p k hp hD b ha hin
    refine kw b ha (fun e => ?_) (fun e => ?_)
    · have hpc : p ≠ L.curW s := fun e' => P.cur (e' ▸ hD)
      rcases hH.disj p k _ .tcb hp hct hpc with h | h <;> simp only [HKind.bits, InObj] at h hin <;> omega
    · exact P.nodes _ q.cur b (by omega) (by omega) p k hp hD hin
  have kdo : ∀ p k, H p = some k → D p → 3 ≤ k.bits → ∀ K : U64, K.val % 8 = 0 → K.val < 2 ^ k.bits →
      L.mem s2 (wa p K) = L.mem s (wa p K) := fun p k hp hD hk K h8 hK =>
    have w := heap_word hH hp hk h8 hK
    kd p k hp hD _ w.1 w.2.2
  -- words of `Ω`
  have kΩ : ∀ b ∈ H.omega, L.mem s2 b = L.mem s b := fun b hb => by
    have ho := q.omega b hb
    exact kw b ho.1 (fun e => out_ne_field ho hct hcA (K := 3328#u64) (by simp) (by
      rw [field_val hcA (by simp)]; simp; omega)) (fun e => out_ne_node ho q.cur hN (o := layout.node.SCHED_ACTION)
      (by rw [act_val]; omega) (by rw [nodeAt_val hN (by rw [act_val]; omega), act_val]; omega))
  have kΩo : ∀ p k, H p = some k → (k = .reply ∨ (∃ z, k = .sc z) ∨ (∃ z, k = .other z)) → 3 ≤ k.bits →
      ∀ K : U64, K.val % 8 = 0 → K.val < 2 ^ k.bits → L.mem s2 (wa p K) = L.mem s (wa p K) :=
    fun p k hp hk h3 K h8 hK => by
      have w := heap_word hH hp h3 h8 hK
      exact kΩ _ ⟨w.1, p, k, hp, by rcases hk with hk | hk | hk <;> simp_all, w.2.2⟩
  -- fields of a TCB other than the current thread's state word
  have kT : ∀ t ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (t = L.curW s → K.val ≠ 3328) →
      L.mem s2 (wa t K) = L.mem s (wa t K) := fun t ht K hK h8 hne => by
    have htA : TcbAddr t := q.tcbs _ ht
    refine kw _ (field_aligned htA hK h8) (fun e => ?_) (fun e => ?_)
    · rw [field_val htA hK] at e
      have := htA.align; have := hcA.align
      by_cases htc : t = L.curW s
      · subst htc; exact hne rfl (by omega)
      · have : t.val ≠ (L.curW s).val := fun e' => htc (UScalar.eq_of_val_eq e')
        omega
    · rw [field_val htA hK] at e
      have := hN.disj t ht; omega
  -- node words other than `SCHED_ACTION` of the current core
  have kN : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (c = L.cpu s → o.val ≠ 16) →
      L.mem s2 (L.nodeAt s2 c o) = L.mem s (L.nodeAt s c o) := fun c hc o ho h8 hne => by
    have hNc := q.nodes c hc
    rw [ksE]
    refine kw _ (nodeAt_aligned hNc ho h8) (fun e => ?_) (fun e => ?_)
    · have := nodeAt_out hNc ho hct; omega
    · have := node_ne_node hNc hN ho (o' := layout.node.SCHED_ACTION) (by rw [act_val]; omega)
        (fun e' => by rw [act_val]; exact hne e')
      rw [nodeAt_val hN (by rw [act_val]; omega), act_val] at this; exact this e
  have eCur : L.curW s2 = L.curW s := by
    unfold LawfulStore.curW; rw [hw.2.1]
    exact kN _ q.cur _ (by rw [curth0]; omega) (by rw [curth0]) (fun _ => by rw [curth0]; omega)
  have eCsc : L.cscW s2 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA; rw [hw.2.1]
    exact kN _ q.cur _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (fun _ => by simp [layout.node.CUR_SC])
  have eIdle : L.idleW s2 = L.idleW s := by
    unfold LawfulStore.idleW; rw [hw.2.1]
    exact kN _ q.cur _ (by rw [idle8]; omega) (by rw [idle8]) (fun _ => by rw [idle8]; omega)
  refine ⟨hH, P.h0, fun p k hp hD => ?_, by rw [eCur]; exact P.cur, by rw [eCsc]; exact P.csc,
    by rw [hw.1]; exact P.ks, fun c hc b h1 h2 => P.nodes c hc b (by rw [← nbE]; exact h1) (by rw [← nbE]; exact h2),
    fun r hr hrD hh => ?_, fun r hr hrD => ?_, fun c hc hcD => ?_, fun t ht htD => ?_, fun c hc hcD => ?_,
    fun n hn hnD => ?_, fun t ht htD => ?_, fun c hc hcD => ?_, fun y hy hyD => ?_, fun c hc => ?_⟩
  · -- the dropped objects stay dead
    obtain ⟨d1, d2, d3, d4, d5⟩ := P.dead p k hp hD
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun z hq => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := d1 hq
      have T' : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s2 (wa p K) = L.mem s (wa p K) :=
        fun K hK h8 => kdo p .tcb hq hD (by simp [HKind.bits]) K h8 (by simpa [HKind.bits] using hK)
      refine ⟨?_, ?_, ?_, ?_, by rw [eIdle]; exact a5, ?_⟩
      · rw [stA_eq, T' _ (by simp) (by simp), ← stA_eq]; exact a1
      · unfold scA; rw [T' _ (by simp) (by simp)]; exact a2
      · unfold boundA; rw [T' _ (by simp) (by simp)]; exact a3
      · rcases hact with e | e
        · rw [e]; exact a4
        · rw [e]; intro e'
          have := hH.align p .tcb hq
          have := congrArg UScalar.val e'
          simp [sched.ACTION_CHOOSE_NEW, HKind.bits] at *; omega
      · unfold yieldA; rw [T' _ (by simp) (by simp)]; exact a6
    · unfold LawfulStore.epState epTSA
      rw [kdo p .ep hq hD (by simp [HKind.bits]) _ (by simp [layout.ep.TAIL_STATE])
        (by simp [layout.ep.TAIL_STATE, HKind.bits])]
      exact d2 hq
    · obtain ⟨a1, a2, a3⟩ := d3 hq
      have N' : ∀ K : U64, K.val < 64 → K.val % 8 = 0 → L.mem s2 (wa p K) = L.mem s (wa p K) :=
        fun K hK h8 => kdo p .ntfn hq hD (by simp [HKind.bits]) K h8 (by simpa [HKind.bits] using hK)
      refine ⟨?_, ?_, ?_⟩
      · unfold LawfulStore.epState epTSA
        rw [N' _ (by simp [layout.ep.TAIL_STATE]) (by simp [layout.ep.TAIL_STATE])]; exact a1
      · unfold ntfnBtA; rw [N' _ (by simp [layout.ntfn.BOUND_TCB]) (by simp [layout.ntfn.BOUND_TCB])]; exact a2
      · unfold ntfnScA; rw [N' _ (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC])]; exact a3
    · unfold rTcbA
      rw [kdo p .reply hq hD (by simp [HKind.bits]) _ (by simp [layout.reply.TCB])
        (by simp [layout.reply.TCB, HKind.bits])]
      exact d4 hq
    · obtain ⟨a1, a2, a3, a4⟩ := d5 z hq
      have z7 := hH.scmin p z hq
      have C' : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → L.mem s2 (wa p K) = L.mem s (wa p K) :=
        fun K hK h8 => kdo p (.sc z) hq hD (by simp [HKind.bits]; omega) K h8 (by
          simp only [HKind.bits]
          exact lt_of_lt_of_le hK (by
            have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) z7
            simpa using this))
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold scTcbA; rw [C' _ (by simp [layout.sc.TCB]) (by simp [layout.sc.TCB])]; exact a1
      · unfold scReplyA; rw [C' _ (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])]; exact a2
      · unfold scNtfnA; rw [C' _ (by simp [layout.sc.NTFN]) (by simp [layout.sc.NTFN])]; exact a3
      · unfold scYieldFromA
        rw [C' _ (by simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM])]; exact a4
  · unfold rNextA
    rw [kΩo r .reply hr (Or.inl rfl) (by simp [HKind.bits]) _ (by simp [layout.reply.NEXT])
      (by simp [layout.reply.NEXT, HKind.bits])]
    exact P.rnext r hr hrD (by unfold rNextA at hh; rwa [kΩo r .reply hr (Or.inl rfl) (by simp [HKind.bits]) _
      (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT, HKind.bits])] at hh)
  · unfold rPrevA
    rw [kΩo r .reply hr (Or.inl rfl) (by simp [HKind.bits]) _ (by simp [layout.reply.PREV])
      (by simp [layout.reply.PREV, HKind.bits])]
    exact P.rprev r hr hrD
  · obtain ⟨z, hz⟩ := hc
    have z7 := hH.scmin c z hz
    have h7 : (128 : Nat) ≤ 2 ^ z := by
      have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) z7
      simpa using this
    unfold scReplyA
    rw [kΩo c (.sc z) hz (Or.inr (Or.inl ⟨z, rfl⟩)) (by simp [HKind.bits]; omega) _ (by simp [layout.sc.REPLY])
      (by simp [layout.sc.REPLY, HKind.bits]; omega)]
    exact P.screp c ⟨z, hz⟩ hcD
  · unfold boundA; rw [kT t ht _ (by simp) (by simp) (fun _ => by simp)]; exact P.bnd t ht htD
  · obtain ⟨z, hz⟩ := hc
    have z7 := hH.scmin c z hz
    have h7 : (128 : Nat) ≤ 2 ^ z := by
      have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) z7
      simpa using this
    unfold scNtfnA
    rw [kΩo c (.sc z) hz (Or.inr (Or.inl ⟨z, rfl⟩)) (by simp [HKind.bits]; omega) _ (by simp [layout.sc.NTFN])
      (by simp [layout.sc.NTFN, HKind.bits]; omega)]
    exact P.scn c ⟨z, hz⟩ hcD
  · have w := heap_word hH (show H n = some .ntfn from hn) (by simp [HKind.bits]) (K := layout.ntfn.BOUND_TCB)
      (by simp [layout.ntfn.BOUND_TCB]) (by simp [layout.ntfn.BOUND_TCB, HKind.bits])
    have e := kΩ _ ⟨w.1, n, .ntfn, hn, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)), w.2.2⟩
    unfold ntfnBtA; rw [e]; exact P.ntb n hn hnD
  · unfold yieldA; rw [kT t ht _ (by simp) (by simp) (fun _ => by simp)]; exact P.yto t ht htD
  · obtain ⟨z, hz⟩ := hc
    have z7 := hH.scmin c z hz
    have h7 : (128 : Nat) ≤ 2 ^ z := by
      have : 2 ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) z7
      simpa using this
    unfold scYieldFromA
    rw [kΩo c (.sc z) hz (Or.inr (Or.inl ⟨z, rfl⟩)) (by simp [HKind.bits]; omega) _
      (by simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM, HKind.bits]; omega)]
    exact P.yfrom c ⟨z, hz⟩ hcD
  · unfold tlA trA tpA dnA dpA
    rw [kT y hy _ (by simp) (by simp) (fun _ => by simp), kT y hy _ (by simp) (by simp) (fun _ => by simp),
      kT y hy _ (by simp) (by simp) (fun _ => by simp), kT y hy _ (by simp) (by simp) (fun _ => by simp),
      kT y hy _ (by simp) (by simp) (fun _ => by simp)]
    exact P.tl y hy hyD
  · rw [kN c hc _ (by simp [layout.node.TIMER_ROOT]) (by simp [layout.node.TIMER_ROOT])
        (fun _ => by simp [layout.node.TIMER_ROOT]),
      kN c hc _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (fun _ => by simp [layout.node.TIMER_MIN]),
      kN c hc _ (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS])
        (fun _ => by simp [layout.node.DEBUG_TCBS])]
    exact P.node c hc

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- `set_cap` writes the slot's two cap words. -/
theorem obj.Slot.set_cap.wrx {s : S} {x : U64} (hxa : Aligned x) (hx8 : Aligned (wa x 8#u64))
    (c : capability.Cap) :
    obj.Slot.set_cap st x s c ⦃ s' => WritesIn st s s' (fun b => b = x ∨ b = wa x 8#u64) ⦄ := by
  unfold obj.Slot.set_cap
  refine WP.spec_bind (P0.capability.Cap.encode.p0 c) ?_
  rintro ⟨w0, w1⟩ -
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (LawfulStore.write_spec s x w0) fun s2 e2 => ?_
  subst e2
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec _ _ w1) fun s3 e3 => ?_
  subst e3
  exact (writesIn_wr hxa).trans (writesIn_wr hx8)

/-- The words the RAM reset of the untyped `Untyped p sb _ _` at `x` may write, from its start `s0`: the region,
the slot's two cap words and the preemption point's words. -/
def RstW (st : machine.Store S) [L : LawfulStore st] (s0 : S) (x p sb : U64) (b : U64) : Prop :=
  (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ (b = x ∨ b = wa x 8#u64) ∨ PPW st s0 b

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The RAM reset writes only `RstW`** (`reset_untyped` with `ResetOK`, from `BlkOK` over the heap's sets: the
loop's `RInv` gives `BlkOK` at each preemption point). -/
theorem untyped.reset_untyped.wr (hA : P0.ArchTotal ar) {H : Heap} {Cs Ac : Set U64} {s : S}
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {x p sb fi : U64} {dev : Bool} (hxs : CapSlotW H.tcbs H.omega H.frame x)
    (hRk : ResetOK st H Cs s x p sb fi dev) (a : A) :
    untyped.reset_untyped st ar s a x ⦃ r => WritesIn st s r.2.1 (RstW st s x p sb) ⦄ := by
  obtain ⟨hcap, hpal, hfit, P, hnode, hfi, hsb4, hsb64⟩ := hRk
  have hxa : Aligned x := hxs.1
  have hx8 : Aligned (wa x 8#u64) := by
    unfold Aligned at hxa ⊢; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have SW : ∀ s' c, obj.Slot.set_cap st x s' c ⦃ s'' => WritesIn st s' s'' (RstW st s x p sb) ⦄ :=
    fun s' c => WP.spec_mono (obj.Slot.set_cap.wrx hxa hx8 c) fun _ w => w.mono fun _ h => Or.inr (Or.inl h)
  have hcn : untyped.RESET_CHUNK.val = 65536 := by simp [untyped.RESET_CHUNK]
  have hdv : 8 ∣ 2 ^ sb.val := by
    have : 2 ^ sb.val = 2 ^ 3 * 2 ^ (sb.val - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  have hp8 : p.val % 8 = 0 := by have := Nat.mod_mod_of_dvd p.val hdv; omega
  have ZW : ∀ s' (o n : U64), (wa p o).val = p.val + o.val → (wa p o).val % 8 = 0 → n.val % 8 = 0 →
      o.val + n.val ≤ 2 ^ sb.val → WritesIn st s' (L.zr s' (wa p o) n) (RstW st s x p sb) :=
    fun s' o n hv ha hn hle => (writesIn_zr' ha hn (by omega)).mono fun b hb => Or.inl ⟨by omega, by omega⟩
  unfold untyped.reset_untyped
  rw [hcap]
  simp only [bind_ok, untyped.as_untyped]
  split
  · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  split
  · rename_i hd
    simp only [hd, bind_ok]
    exact WP.spec_bind (SW s _) fun s2 w2 => (WP.spec_ok _).2 w2
  rename_i hd
  split
  · simp only [hd, lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun s1 => WritesIn st s s1 (RstW st s x p sb)) ?_
      fun s1 w1 => WP.spec_bind (SW s1 _) fun s2 w2 => (WP.spec_ok _).2 (w1.trans1 (w2.mono fun b hb => by
        rcases hb with hb | hb | hb
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hb)))
    refine WP.spec_bind (shl1_val (x := sb) hsb64) fun n hn => ?_
    refine WP.spec_mono (LawfulStore.clear_free_spec s p n) fun s1 e1 => ?_
    subst e1
    have e0 : wa p 0#u64 = p := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    have := ZW s 0#u64 n (by rw [e0]; simp) (by rw [e0]; exact hp8) (by rw [hn]; exact Nat.mod_eq_zero_of_dvd hdv)
      (by simp [hn])
    rwa [e0] at this
  rename_i hfi0 hsmall
  have hsb16 : 16 ≤ sb.val := by
    have : ¬ sb.val < 16 := fun h => hsmall (by simpa [untyped.RESET_CHUNK_BITS] using h)
    omega
  have hfi0' : fi.val ≠ 0 := fun h => hfi0 (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨kc, hkc⟩ : 65536 ∣ 2 ^ sb.val := by
    have : 2 ^ sb.val = 2 ^ 16 * 2 ^ (sb.val - 16) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
  have hp16 : p.val % 65536 = 0 := by
    have : 65536 ∣ 2 ^ sb.val := ⟨kc, hkc⟩
    have := Nat.mod_mod_of_dvd p.val this; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have h1 : i1 = 65535#u64 := UScalar.eq_of_val_eq (by simp [untyped.RESET_CHUNK] at hi1; simpa using hi1)
  subst h1
  have hoV := mask_chunk_div i
  let I : S → U64 → Prop := fun s' o => RInv st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s s' ∧
    WritesIn st s s' (RstW st s x p sb) ∧ o.val % 65536 = 0 ∧ o.val + 65536 ≤ 2 ^ sb.val
  refine WP.spec_mono (untyped.reset_untyped_loop.loopR (st := st) (ar := ar) (x := x) (p := p) (sb := sb)
    (dev := dev) I I (fun r => WritesIn st s r.2.1 (RstW st s x p sb)) ?_ ?_ ?_ ?_ a
    ⟨RInv.start P hb, WritesIn.refl _ _, by rw [hoV]; omega, by rw [hoV]; omega⟩) fun r h => h
  · rintro s1 o ⟨I1, w1, hm1, ho1⟩
    have hv : (wa p o).val = p.val + o.val := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have hal : Aligned (wa p o) := by unfold Aligned; rw [hv]; omega
    have I2 := I1.clear P.heap hnode (base := wa p o) (n := untyped.RESET_CHUNK) hal (by simp [hcn])
      (by rw [hv, hcn]; omega) (by rw [hv]; omega) (by rw [hv, hcn]; omega)
    have w2 := w1.trans1 (ZW s1 o untyped.RESET_CHUNK hv hal (by simp [hcn]) (by rw [hcn]; omega))
    exact WP.spec_mono (WP.spec_and (I2.setcap P hxs _) (SW _ _)) fun s3 ⟨I3, w3⟩ =>
      ⟨I3, w2.trans1 w3, hm1, ho1⟩
  · rintro s2 a2 ⟨-, w2, -, -⟩; exact w2
  · rintro s2 a2 o ⟨-, w2, -, -⟩; exact w2
  · rintro s2 a2 o ⟨I2, w2, hm2, ho2⟩ hne
    obtain ⟨Ac', hb'⟩ := I2.blk
    refine WP.spec_mono (WP.spec_and (I2.pp hA P.heap a2) (Fl4ProofsA64.P1.sched.preemption_point.pp hA s2 a2 hb'))
      ?_
    rintro r ⟨I3, -, w3⟩
    have w3' : WritesIn st s r.2.1 (RstW st s x p sb) := w2.trans1 (w3.mono fun b hb =>
      Or.inr (Or.inr (PPW.of w2.1 w2.2.1 hb)))
    have hne' : o.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
    refine ⟨fun _ => ⟨I3, w3', ?_, ?_⟩, fun _ _ => w3'⟩ <;>
      simp only [P0.saturating_sub_u64_val, hcn] <;> omega

end arch

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- **The reset retype is the reset followed by the non-reset retype** (untyped.rs:266–290): `Ok` runs the
non-reset retype from the reset's exit, an error returns it (x86 P3 `retype_reset_wp`, UtRetResetJ, ported). -/
theorem untyped.retype.resetT {s : S} {a : A} {slot base nt us dest off len : U64} {dev : Bool}
    {P : core.result.Result Unit error.Exc × S × A → Prop}
    (h : untyped.reset_untyped st ar s a slot ⦃ r =>
      (r.1 = .Ok () → untyped.retype st ar r.2.1 r.2.2 slot false base nt us dest off len dev ⦃ P ⦄) ∧
      ∀ e, r.1 = .Err e → P (.Err e, r.2.1, r.2.2) ⦄) :
    untyped.retype st ar s a slot true base nt us dest off len dev ⦃ P ⦄ := by
  unfold untyped.retype
  simp only [↓reduceIte]
  refine WP.spec_bind h ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, h2⟩
  cases r with
  | Ok u =>
    cases u
    have h := h1 rfl
    unfold untyped.retype at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
    exact h
  | Err e =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    simp only [bind_tc_ok, bind_ok]
    exact (WP.spec_ok _).2 (h2 e rfl)
end arch

/-- **l4v `valid_untyped`** (Untyped_AI): every heap object meeting the region `[lo, hi)` lies inside it. -/
def RegionIn (H : Heap) (lo hi : Nat) : Prop :=
  ∀ q k, H q = some k → MeetsR lo hi q.val (q.val + 2 ^ k.bits) → lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi

/-- **The slots off the region are placed over the dropped heap** (`RegionIn`: a word off the region lies in no
dropped object). -/
theorem OSOK.dropR (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {lo hi : Nat} (hR : RegionIn H lo hi) :
    OSOK (H.drop (RegionD H lo hi)).tcbs (H.drop (RegionD H lo hi)).omega Sg (OffR lo hi OS) := by
  refine ⟨fun y hy => ⟨(hO.slot y hy.1).1, fun o ho h8 => ?_⟩, fun y hy => hO.fit y hy.1,
    fun y hy z hz => hO.disj y hy.1 z hz.1, fun y hy => hO.nz y hy.1⟩
  have hv : (wa y o).val = y.val + o.val := wv (hO.fit y hy.1) ho
  have hoff := hy.2
  have nD : ∀ q k, H q = some k → q.val ≤ (wa y o).val → (wa y o).val < q.val + 2 ^ k.bits →
      ¬ RegionD H lo hi q := by
    intro q k hq h1 h2 hD
    have hD' : MeetsR lo hi q.val (q.val + 2 ^ k.bits) := by simpa [RegionD, hq, Option.elim] using hD
    obtain ⟨g1, g2⟩ := hR q k hq hD'
    omega
  rcases (hO.slot y hy.1).2 o ho h8 with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, p, k, hp, hk, hin⟩, hn⟩
  · have ht' : H t = some .tcb := ht
    have hf := hH.fits t .tcb ht'
    simp only [HKind.bits] at hf
    have hv' : (wa t K).val = t.val + K.val := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    refine Or.inl ⟨t, Heap.mem_tcbs_drop.2 ⟨ht, nD t .tcb ht' (by rw [e, hv']; omega)
      (by rw [e, hv']; simp only [HKind.bits]; omega)⟩, K, hK, e⟩
  · exact Or.inr ⟨⟨ha, p, k, Heap.drop_eq_some.2 ⟨nD p k hp hin.1 hin.2, hp⟩, hk, hin⟩, hn⟩

/-- **A slot covered by a non-descendant cap lies off a childless untyped's region** (`reset_null`'s argument). -/
theorem reset_offCov {s : S} {par : U64 → Option U64} (hU : UtInvA st OS par s) {u p b i : U64} {d : Bool}
    (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d) (hnd : ∀ y, ¬ Mdb.Desc par y u) {z y : U64}
    (hz : z ∈ OS) (hc : CovBy (capA st s z) y) : y.val + 32 ≤ p.val ∨ p.val + 2 ^ b.val ≤ y.val := by
  by_contra hm
  obtain ⟨hp, hnu, h1, h2⟩ := hc
  obtain ⟨rb, rt, -⟩ := ut_rangeA (capA_ut_b hcu) (by
    have := hU.reg u hu (by rw [hcu]; exact physA_ut _ _ _ _); rwa [hcu] at this)
  have hb1 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  have hzu : z ≠ u := fun e => by rw [e, hcu] at hnu; simp [isUtA] at hnu
  have hD : ¬ DisjA (capA st s z) (capA st s u) := by
    unfold DisjA; rw [hcu, rb, rt]; omega
  rcases hU.drange u hu p b i d hcu z hz hzu hp hD with g | g
  · exact hnd z g
  · have := hU.anc z u g (by rw [hcu]; rfl)
    rw [hnu] at this; cases this

set_option maxHeartbeats 1000000 in
/-- **A device untyped's cap rewritten with free index 0 keeps the bundle over the same sets** (no descendants;
device untypeds are outside `ValidUntypedA` / `UtZeroA` / `KsOffA`). -/
theorem StZ.devRst (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s : S} (hSt : StZ st H Cs OS s)
    (hF : FrameOK st H OS s) (hCZ : CoverZ st OS s) {x p b i : U64} (hx : x ∈ OS)
    (hcx : capA st s x = .Untyped p b i true) (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x)
    {w0 w1 : U64} (hd : capability.Cap.decode w0 w1 = ok (.Untyped p b 0#u64 true)) :
    StZ st H Cs OS (L.wr (L.wr s x w0) (wa x 8#u64) w1) ∧ FrameOK st H OS (L.wr (L.wr s x w0) (wa x 8#u64) w1) ∧
      CoverZ st OS (L.wr (L.wr s x w0) (wa x 8#u64) w1) := by
  have hcx' := capA_wr2_self (st := st) (s := s) hO hx hd
  have hk : ∀ y ∈ OS, y ≠ x → capA st (L.wr (L.wr s x w0) (wa x 8#u64) w1) y = capA st s y :=
    fun y hy hyx => capA_wr2_other hO hx hy hyx
  have hl := set_cap_links (st := st) (s := s) (w0 := w0) (w1 := w1) hO hx
  obtain ⟨hA, hz, hK⟩ := hSt
  obtain ⟨hS, hR, hV, hUZ, hC⟩ := hA
  obtain ⟨G, par, hT, -, -⟩ := hS.tree
  have hnd' := hnd G par hT
  have hut0 : isUtA (capA st s x) = true := by rw [hcx]; rfl
  have hut : isUtA (capA st (L.wr (L.wr s x w0) (wa x 8#u64) w1) x) = true := by rw [hcx']; rfl
  have hT' := hT.lowerW hO hx hcx (by simp) hnd' hd
  have hM : MdbS st OS (L.wr (L.wr s x w0) (wa x 8#u64) w1) := by
    refine hS.mdbS.alike hl (fun y hy => ?_) (fun y hy => ?_)
    · by_cases e : y = x
      · rw [e, hcx, hcx']; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [hk y hy e]
    · by_cases e : y = x
      · rw [e, hcx, hcx']; exact AlikeA.ut _ _ _ _ _ _ _ _
      · rw [hk y hy e]; exact AlikeA.refl _
  have ram : ∀ u ∈ OS, ∀ p' b' i', capA st (L.wr (L.wr s x w0) (wa x 8#u64) w1) u = .Untyped p' b' i' false →
      u ≠ x ∧ capA st s u = .Untyped p' b' i' false := fun u hu p' b' i' hc => by
    have hux : u ≠ x := fun e => by rw [e, hcx'] at hc; cases hc
    exact ⟨hux, by rw [← hk u hu hux]; exact hc⟩
  refine ⟨⟨⟨MdbST.of hO.nz hM ⟨G, par, hT'⟩, hR.recapU hut0 hk (fun y hy => (hl y hy).2),
    fun u hu p' b' i' hc => hV u hu p' b' i' (ram u hu p' b' i' hc).2, fun u hu p' b' i' hc a ha h1 h2 => ?_,
    CoverR.recapU (R := CovBy) (fun _ _ h => h.ut) hC hut0 hk (by simp only [L.ksb_wr])⟩, hz.recapU hut hk,
    fun u hu p' b' i' hc => ?_⟩, fun y hy ptr size rights x1 x2 x3 x4 hc => ?_,
    CoverR.recapU (R := CovZ) (fun _ _ h => h.ut) hCZ hut0 hk (by simp only [L.ksb_wr])⟩
  · obtain ⟨hux, hc0⟩ := ram u hu p' b' i' hc
    have a0 := hO.al0 hx
    have a8 := hO.al hx (k := 8#u64) (by simp) (by simp)
    have v8 : (wa x 8#u64).val = x.val + 8 := wv (hO.fit x hx) (by simp)
    have g0 := capw_off hH hV hu hc0 (hO.cw0 hx)
    have g8 := capw_off hH hV hu hc0 (hO.cw hx (k := 8#u64) (by simp) (by simp))
    rw [v8] at g8
    rw [L.mem_wr_ne a8 ha (by omega), L.mem_wr_ne a0 ha (by omega)]
    exact hUZ u hu p' b' i' hc0 a ha h1 h2
  · have g := hK u hu p' b' i' (ram u hu p' b' i' hc).2
    unfold RegionOffNodes LawfulStore.nodeBase at g ⊢
    simp only [LawfulStore.ksb_wr]; exact g
  · have hyx : y ≠ x := fun e => by rw [e, hcx'] at hc; cases hc
    exact hF y hy ptr size rights x1 x2 x3 x4 (by rw [← hk y hy hyx]; exact hc)

/-- **A device untyped's reset** (`reset_untyped`, `is_device`): `Ok`, the arch state kept, the bundle kept over the
same sets, the cap rewritten with free index 0 (or already 0), every other `OS` cap kept and only the slot's two cap
words written. -/
theorem untyped.reset_untyped.devZ {A : Type _} (ar : machine.Arch A) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} (hSt : StZ st H Cs OS s) (hF : FrameOK st H OS s)
    (hCZ : CoverZ st OS s) {x p b i : U64} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i true)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Mdb.Desc par y x) (a : A) :
    untyped.reset_untyped st ar s a x ⦃ r => r.1 = .Ok () ∧ r.2.2 = a ∧
      (StZ st H Cs OS r.2.1 ∧ FrameOK st H OS r.2.1 ∧ CoverZ st OS r.2.1) ∧
      capA st r.2.1 x = .Untyped p b 0#u64 true ∧ (∀ y ∈ OS, y ≠ x → capA st r.2.1 y = capA st s y) ∧
      WritesIn st s r.2.1 (fun w => w = x ∨ w = wa x 8#u64) ⦄ := by
  unfold untyped.reset_untyped
  rw [capA_eq, hcx]
  simp only [bind_ok, untyped.as_untyped]
  split
  · rename_i h0
    exact (WP.spec_ok _).2 ⟨rfl, rfl, ⟨hSt, hF, hCZ⟩, by rw [hcx, h0], fun _ _ _ => rfl, WritesIn.refl _ _⟩
  · have wf : CapRt.EncWf (.Untyped p b 0#u64 true) := by
      have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
      have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p b i true := hcx
      rw [e'] at w; exact w
    obtain ⟨w0, w1, he, hd⟩ := CapRt.decode_encode _ wf
    simp only [↓reduceIte, bind_ok, set_cap_eq he]
    rw [WP.spec_ok]
    have a0 := hO.al0 hx
    have a8 := hO.al hx (k := 8#u64) (by simp) (by simp)
    exact ⟨rfl, rfl, StZ.devRst hH hO hSt hF hCZ hx hcx hnd hd, capA_wr2_self hO hx hd,
      fun y hy hyx => capA_wr2_other hO hx hy hyx, (writesIn_wr a0).trans (writesIn_wr a8)⟩

/-- **An `OS` slot's words are no preemption-point word** (`WuApart`, the nodes off every cap-slot word). -/
theorem os_not_ppw (hO : OSOK H.tcbs H.omega Sg OS) {s : S} {X : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hW : WuApart OS (L.ksb s))
    {y : U64} (hy : y ∈ OS) {k : U64} (hk : k.val < 32) (h8 : k.val % 8 = 0) : ¬ PPW st s (wa y k) := by
  have hcw := hO.cw hy hk h8
  have hv : (wa y k).val = y.val + k.val := wv (hO.fit y hy) hk
  rintro (e | e | e)
  · exact hW y hy ⟨by rw [← e, hv]; omega, by rw [← e, hv]; omega⟩
  · exact capw_ne_node q hcw q.cur (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) e
  · exact capw_ne_node q hcw q.cur (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) e

/-- **An `OffR` slot other than the reset's keeps its cap along the reset's writes** (`RstW`). -/
theorem capA_keepRst (hO : OSOK H.tcbs H.omega Sg OS) {s s1 : S} {X : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hW : WuApart OS (L.ksb s))
    {x p sb : U64} (hx : x ∈ OS) (hw : WritesIn st s s1 (RstW st s x p sb)) {y : U64}
    (hy : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) (hyx : y ≠ x) : capA st s1 y = capA st s y := by
  have nr : ∀ k : U64, k.val < 32 → k.val % 8 = 0 → ¬ RstW st s x p sb (wa y k) := by
    intro k hk h8 h
    have hv : (wa y k).val = y.val + k.val := wv (hO.fit y hy.1) hk
    have v8 : (wa x 8#u64).val = x.val + 8 := wv (hO.fit x hx) (by simp)
    have hd := hO.disj y hy.1 x hx hyx
    rcases h with ⟨h1, h2⟩ | (e | e) | hp
    · rcases hy.2 with g | g <;> omega
    · have := congrArg UScalar.val e; omega
    · have := congrArg UScalar.val e; omega
    · exact os_not_ppw hO q hW hy.1 hk h8 hp
  have n0 := nr 0#u64 (by simp) (by simp)
  rw [SFF.wadd0'] at n0
  unfold capA
  rw [hw.mem_eq (hO.al0 hy.1) n0, hw.mem_eq (hO.al hy.1 (by simp) (by simp)) (nr 8#u64 (by simp) (by simp))]

end ST
end R
end W7

end

end Fl4ProofsA64.P1
