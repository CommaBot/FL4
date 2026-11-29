/-
P1 (aarch64, gen 91): **`LiveNamed` through the deletion: the IrqHandler `delete_one`, the finalisation collector,
the `LoopME` field and the six deletion tops on full `SysL ∧ SymL`** (Architect ruling of 2026-11-28 23:03Z), over
the liveness-monotone finalisers of gens 88–90 (`fin_sc.lvm`, `fin_ep.lvm`, `fin_vcpu.lvm`, `fin_ntfn.lvm`,
`fin_reply.lvm`, `fin_tcb.lvm`) and MdbLive's `NamesA` with the kind match (F3, handoff §95).

* **Names.** **`NamesA.uniq`** (heap disjointness, `HeapOK.disj`: a cap naming `q` whose pointer is the base of a heap
  object names exactly that object), **`NoLiveK`** (a cap of none of the five live kinds), **`om_other`** (an `Ω`
  word off `Sg` that is an object's base is an `other` object: the VCPUs). **`EmL`** (MdbLiveM: the slot may be
  emptied for `LiveNamed`) from a cap naming no live object (**`EmL.ofNoLive`**), a dead object
  (**`EmL.ofDead`**), or a non-final cap (**`EmL.ofNonFin`**, `NamesA.survivor`). **`LiveNamed.finK`**: an `LvM p`
  step killing the cap's object `p` and keeping every `OS` cap gives `LiveNamed` and `EmL` of the slot.
* **Cap-slot steps.** **`LiveAg.ofCwN`** (MdbLiveK's `CwN` words: `LvF.ofCwN`, `LiveAg.ofLv`, `ep_kept`);
  **`obj.Slot.set_cap.ln`** (a `Zombie` written at an `EmL` slot, `LiveNamed.emp`), **`cdt.cap_swap_for_delete.ln`**
  (the exact caps of `cdt.swap.lrWF`: names exchanged), **`sched.preemption_point.ln`** (`PPW`, `OSKeep`),
  **`cdt.empty_slot.ln`** (at an `EmL` slot; the other `OS` caps kept, the slot `Null`).
* **The collector** (ruling items 1, 2): **`finalise_cap.lnL`** (leaf caps: trivial kinds no write, Endpoint /
  Notification / Reply final by their `.lvm` tops, non-final no write), **`cdt.delete_one.ln`** (IrqHandler: the
  IRQ-node slot's notification finalised at the computed finality, then `empty_slot` at an `EmL` state; every `OS` cap
  kept or `Null`), **`finalise_cap.lnS`** (every `ZS` cap: CNode / Zombie no write, Thread `fin_tcb.lvm` with
  `fin_thread.ubV`'s `OSKeep`, VCPU `fin_vcpu.lvm` with `finXT`'s `OSKeep` and `om_other`, SC `fin_sc.lvm` with
  `osk_sc`, IrqHandler `cdt.delete_one.ln`), **`finalise_cap.ln`** (every `ZQ` cap; the arch kinds `K` through
  `FinKT`'s `VsR` frame, `LvF.ofOm`, `JV.vsr`'s `OSKeep`). Post: `LiveNamed` and `EmL` of the finalised slot.
* **The loop field** (ruling item 3) **`LoopME.lnM`**: `LiveNamed` added to a `LoopME` field whose invariant gives
  `MdbST ∧ SVL`, with `Zr ∧ EmL` and `Em ∧ EmL` (`fin` the collector, `setz` from `Zr`'s `EmL`, `setd` a Zombie
  slot, `swap`, `pre`, `emp` from `Em`'s `EmL`, `en` `EmL.null`). **`DelS.fieldL`**: MdbLiveK's `DelS.field` with it.
* **The six deletion tops on `SysL ∧ SymL`** (ruling item 4, beside gen 86's `…sysV`, removed in gen 94): **`cdt.delete.zqIGTsysL`**,
  **`cdt.delete_deferred.zqGsysL`**, **`cdt.delete.zqETMsysL`**, **`threadQETMsysL`**, **`zqETRMsysL`**,
  **`threadQETRMsysL`**: the removed `…sysV` tops' hypotheses with `SysL ∧ SymL` for `SysZ ∧ SVL`; posts `SysL ∧ SymL`.
  (gen 93, ruling item 2, posts strengthened in place) the posts also carry the next deletion's case facts: the
  domain class `DomQ`, the idle word and idle `SC` field, `IrqN`, and QueueZombieQ's `IrqK` (the IRQ-node slots kept
  or emptied), from QueueZombieQ's `cdt.delete.zqIGTMEQ` (the four S2Q tops now instances of `zqIGTsysL`, the thread
  kinds by **`xq_thread`**); `zqGsysL` adds `IrqN` / `IrqK` from its `OKD`.
* (gen 104) **`DelS.fieldS`**: `DelS.fieldB` with `LoopME.ciM` at MdbScP's `IdSc` and MdbCtOff's `LoopME.ctM` — the
  deletion tops' (and MdbLiveY's) one field for `SysL`.

Named premises: none. Case facts: none new on the S2Q tops. The two tops over an abstract arch class `K`
(`zqIGTsysL`, `zqGsysL`) take **`hKL : ∀ c, K c → NoLiveK c`** (the class names no live kind; a state-free fact of
the class, like `FinKT`, discharged for QueueS2K's `S2Q` by **`s2q_noLive`**): a `K` cap is finalised through
`FinKT`'s `VsR` frame only, which kills nothing, so a `K` cap naming a live object could not be emptied.
-/
import Fl4ProofsA64.P1.MdbLiveQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}

/-! ## Names -/

/-- **A cap of none of the five live kinds** (Endpoint 2, Notification 3, Reply 4, Thread 6, SchedContext 11). -/
def NoLiveK (c : capability.Cap) : Prop :=
  kindA c ≠ 2 ∧ kindA c ≠ 3 ∧ kindA c ≠ 4 ∧ kindA c ≠ 6 ∧ kindA c ≠ 11

/-- **A cap naming `q` whose pointer is a heap object's base names exactly that object** (`HeapOK.disj`). -/
theorem NamesA.uniq (hH : HeapOK H) {c : capability.Cap} {q : U64} {k k' : HKind} (hq : H q = some k)
    (hn : NamesA c q k) (hp : H (ptrA c) = some k') : ptrA c = q := by
  by_contra hne
  have h1 := hn.2.1
  have h2 := hn.2.2.1
  have : 1 ≤ 2 ^ k'.bits := Nat.one_le_two_pow
  rcases hH.disj _ _ _ _ hp hq hne with h | h <;> omega

/-- **An `Ω` word off `Sg` that is a heap object's base is an `other` object.** -/
theorem om_other (hH : HeapOK H) {v : U64} (hv : v ∈ H.omega) (hvs : v ∉ H.frame) {k : HKind}
    (hk : H v = some k) : ∃ z, k = .other z := by
  obtain ⟨ha, p, k', hp, hk', hin⟩ := hv
  by_cases e : p = v
  · subst e
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans hp)
    rcases hk' with rfl | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨rfl, hw⟩
    · exact (hvs ⟨ha, p, _, hk, Or.inl rfl, hin⟩).elim
    · exact (hvs ⟨ha, p, _, hk, Or.inr (Or.inl ⟨z, rfl⟩), hin⟩).elim
    · exact ⟨z, rfl⟩
    · exact (hvs ⟨ha, p, _, hk, Or.inr (Or.inr ⟨rfl, hw⟩), hin⟩).elim
  · exfalso
    have : 1 ≤ 2 ^ k.bits := Nat.one_le_two_pow
    unfold InObj at hin
    rcases hH.disj p k' v k hp hk e with h | h <;> omega

/-- **QueueS2K's arch class names no live kind.** -/
theorem s2q_noLive {c : capability.Cap} (h : S2Q c) : NoLiveK c := by
  rcases h with ((((⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) <;> simp [NoLiveK, kindA]

/-- **The slot's cap names no live object**: `EmL`. -/
theorem EmL.ofNoLive {s : S} {x : U64} (h : NoLiveK (capA st s x)) : EmL st H Cs OS s x := by
  intro q k hq hl hn
  have hm := hn.2.2.2.2
  exfalso
  rcases LiveQ.kind hl hq with rfl | rfl | rfl | rfl | ⟨z, rfl⟩
  · exact h.2.2.2.1 hm
  · exact h.1 hm
  · exact h.2.1 hm
  · exact h.2.2.1 hm
  · exact h.2.2.2.2 hm

/-- **The slot's cap points at a dead heap object**: `EmL` (`NamesA.uniq`). -/
theorem EmL.ofDead (hH : HeapOK H) {s : S} {x : U64} {k' : HKind} (hp : H (ptrA (capA st s x)) = some k')
    (hd : ¬ LiveQ st H Cs s (ptrA (capA st s x))) : EmL st H Cs OS s x := by
  intro q k hq hl hn
  rw [← NamesA.uniq hH hq hn hp] at hl
  exact absurd hl hd

/-- **A non-final cap**: `EmL` (`NamesA.survivor`). -/
theorem EmL.ofNonFin {T Ω : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbST st OS s) {x : U64} (hx : x ∈ OS)
    (hf : cdt.is_final_capability_with_cap st s x (capA st s x) = ok false) : EmL st H Cs OS s x :=
  fun _ _ _ _ hn => NamesA.survivor hO hm hx hn hf

/-- **A finaliser killing the cap's object `p`, liveness-monotone off `p`, every `OS` cap kept**: `LiveNamed` after
it, and the slot may be emptied. -/
theorem LiveNamed.finK (hH : HeapOK H) {s s' : S} {x p : U64} {k' : HKind} (LN : LiveNamed st H Cs OS ia ie s)
    (M : LvM st H Cs p s s') (hd : ¬ LiveQ st H Cs s' p) (k : OSKeep st OS s s') (hx : x ∈ OS)
    (hp : ptrA (capA st s x) = p) (hk : H p = some k') :
    LiveNamed st H Cs OS ia ie s' ∧ EmL st H Cs OS s' x := by
  refine ⟨LiveNamed.lvm LN M hd (NamesKept.keepO k), EmL.ofDead hH (k' := k') ?_ ?_⟩
  · rw [k.capA hx, hp]; exact hk
  · rw [k.capA hx, hp]; exact hd

/-! ## Cap-slot steps -/

/-- (gen 120) `LiveAg.ofCwN` from a `BlkOKX` state (its proof, moved). -/
theorem LiveAg.ofCwNX {Xq : Set U64} {B : U64 → Prop} {s s' : S}
    (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) (w : WritesIn st s s' B)
    (hB : ∀ b, Aligned b → B b → CwN st H.tcbs Cs H.omega H.frame (L.ksb s) b) : LiveAg st H Cs s s' :=
  LiveAg.ofLv (LvF.ofCwN (LvC.of_blkX h) w hB) (ep_keptX h w fun b ha hb => by
    rcases hB b ha hb with (⟨t, ht, K, hK, e⟩ | ⟨hm, -⟩) | ⟨c, hc, o, oo, -, -, s1, e1, e⟩
    · exact Or.inr (Or.inl ⟨t, ht, K, by omega, e⟩)
    · exact Or.inl hm
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, oo, s1, e1, e⟩)))

/-- **A step writing only `CwN` words agrees on every liveness word** (from a `BlkOK` state). -/
theorem LiveAg.ofCwN {B : U64 → Prop} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (w : WritesIn st s s' B)
    (hB : ∀ b, Aligned b → B b → CwN st H.tcbs Cs H.omega H.frame (L.ksb s) b) : LiveAg st H Cs s s' :=
  LiveAg.ofCwNX h w hB

section steps
variable {A : Type _} {ar : machine.Arch A}

/-- **A `Zombie` written into an `OS` slot that may be emptied keeps `LiveNamed`.** -/
theorem obj.Slot.set_cap.ln (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) {x p t n : U64}
    (hx : x ∈ OS) (hp : Canon p) (LN : LiveNamed st H Cs OS ia ie s) (E : EmL st H Cs OS s x) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => LiveNamed st H Cs OS ia ie s' ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have w := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := .Zombie p t n) (hO.slot x hx)
  rw [set_cap_zombie, WP.spec_ok] at w ⊢
  exact LiveNamed.emp LN E (LiveAg.ofCwN hb.blk w fun _ _ hb' => Or.inl hb') fun y hy e =>
    capA_wr2_other hO hx hy e

/-- **`cap_swap_for_delete` keeps `LiveNamed`** (`cdt.swap.lrWF`'s exact caps: the two names exchanged). -/
theorem cdt.cap_swap_for_delete.ln (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hS : MdbS st OS s)
    {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (LN : LiveNamed st H Cs OS ia ie s) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => LiveNamed st H Cs OS ia ie s' ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · exact (WP.spec_ok _).2 LN
  · rename_i hne'
    have hne : x1 ≠ x2 := by simpa using hne'
    rw [capA_eq, bind_ok, capA_eq, bind_ok]
    obtain ⟨p1, n1⟩ := hS.lnk hO hx1
    obtain ⟨p2, n2⟩ := hS.lnk hO hx2
    refine WP.spec_mono (cdt.swap.lrWF hO (LR.self s) hx1 hx2 hne hs1 hs2 (CapRt.decodeF_encWf _ _)
      (CapRt.decodeF_encWf _ _) p1 n1 p2 n2) ?_
    rintro s' ⟨hW, -, e1, e2, ek⟩
    refine LiveNamed.ag LN (LiveAg.ofCwN hb.blk hW fun _ _ hb' => Or.inl hb') fun z hz q k hn => ?_
    by_cases a1 : z = x1
    · subst a1; exact ⟨x2, hx2, by rw [e2]; exact hn⟩
    · by_cases a2 : z = x2
      · subst a2; exact ⟨x1, hx1, by rw [e1]; exact hn⟩
      · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact hn⟩

/-- **The preemption point keeps `LiveNamed`** (QueueKeeps's `PPW`: `CwN` words, `OSKeep`). -/
theorem sched.preemption_point.ln (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S} {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hW : WuApart OS (L.ksb s)) (LN : LiveNamed st H Cs OS ia ie s) :
    sched.preemption_point st ar s a ⦃ r => LiveNamed st H Cs OS ia ie r.2.1 ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  obtain ⟨-, wΩ, wnS⟩ := ks_work_units hb.blk
  refine WP.spec_mono (WP.spec_and (sched.preemption_point.pp (Ac := Ac') hP s a hb.blk)
    (sched.preemption_point.jv hP hO hV h hW)) ?_
  rintro r ⟨⟨-, w⟩, -, k, -⟩
  refine LiveNamed.ag LN (LiveAg.ofCwN hb.blk w fun b _ hb' => ?_) (NamesKept.keepO k)
  rcases hb' with rfl | rfl | rfl
  · exact Or.inl (Or.inr ⟨wΩ, wnS⟩)
  · unfold LawfulStore.nodeA
    exact Or.inr ⟨_, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME], by simp [layout.node.CUR_TIME],
      by simp [layout.node.CUR_TIME], s, rfl, rfl⟩
  · unfold LawfulStore.nodeA
    exact Or.inr ⟨_, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED], by simp [layout.node.CONSUMED],
      by simp [layout.node.CONSUMED], s, rfl, rfl⟩

/-- **`empty_slot` at a slot that may be emptied keeps `LiveNamed`**: its words are `OS` slot words and IRQ-state
words; the other `OS` caps kept, the slot `Null`. -/
theorem cdt.empty_slot.ln (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S} {a : A} {x : U64} {cl : capability.Cap}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hcl : ClOK cl) (hap : IrqStApart OS (L.ksb s0)) (LN : LiveNamed st H Cs OS ia ie s) (E : EmL st H Cs OS s x) :
    cdt.empty_slot st ar s a x cl ⦃ r => LiveNamed st H Cs OS ia ie r.1 ∧
      (∀ y ∈ OS, y ≠ x → capA st r.1 y = capA st s y) ∧ capA st r.1 x = .Null ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  have hSg := hb.blk.2.2.2.2
  refine WP.spec_mono (WP.spec_and (cdt.empty_slot.fw hP hO h hx hcl) (cdt.empty_slot.zs hP hO hV h hx hcl hap)) ?_
  rintro r ⟨w, -, k, c0, -, -⟩
  have kc : ∀ y ∈ OS, y ≠ x → capA st r.1 y = capA st s y := fun y hy e =>
    okinj ((capA_eq _ y).symm.trans ((k.cap hy e).trans (capA_eq s y)))
  refine ⟨LiveNamed.emp LN E (LiveAg.ofCwN hb.blk w fun b ha hb' => ?_) kc, kc,
    okinj ((capA_eq _ x).symm.trans c0)⟩
  rcases hb' with h1 | ⟨irq, hi, o, ho, rfl⟩
  · exact Or.inl (os_capw hO ha h1)
  · have hoo : o.val < 223488 := by omega
    refine Or.inl (Or.inr ⟨hSg.ksΩ o hoo (by omega), fun hs => ?_⟩)
    have := hSg.ks _ hs
    rw [ks_val q hoo] at this
    omega

end steps

/-! ## The collector -/

section col
variable {A : Type _} {ar : machine.Arch A} {D : Set U64}

set_option maxHeartbeats 2000000 in
/-- **A leaf cap's finalisation keeps `LiveNamed`, and its slot may be emptied** (the trivial kinds no write;
Endpoint / Notification / Reply final by their `.lvm` tops and `finL`'s `OSKeep`; non-final no write). -/
theorem finalise_cap.lnL (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c) (hl : ZL c) (hm : MdbST st OS s)
    (B : SVL st H Cs OS ia ie s) (LN : LiveNamed st H Cs OS ia ie s) (a : A) (fin : Bool)
    (hf : cdt.is_final_capability_with_cap st s x c = ok fin) :
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      LiveNamed st H Cs OS ia ie r.2.1 ∧ EmL st H Cs OS r.2.1 x ⦄ := by
  have hcx : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  rcases hl with ht | he
  · rw [finalise_cap.triv ar s a ht fin, WP.spec_ok]
    refine ⟨LN, EmL.ofNoLive ?_⟩
    rw [hcx]
    rcases ht with rfl | ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [NoLiveK, kindA]
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  obtain ⟨Ac', hb⟩ := h.1.parts
  cases fin
  · rw [finalise_cap.nonfin ar s a (by
      unfold NonFinK
      rcases he with e | e | e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e))]), WP.spec_ok]
    exact ⟨LN, EmL.ofNonFin hO hm hx (by rw [hcx]; exact hf)⟩
  have F := finL hP hO hA hV h hx hc (Or.inr he) a true
  rcases he with ⟨ep, b0, b1, b2, b3, b4, rfl⟩ | ⟨n, b0, b1, b2, rfl⟩ | ⟨p, g, rfl⟩
  · have hH' := hty.1.1.1 ep b0 b1 b2 b3 b4 rfl
    rw [fin_cap_eq_obj (by simp)] at F ⊢
    refine WP.spec_mono (WP.spec_and F (fin_ep.lvm s a ep b0 b1 b2 b3 b4 hb.blk hH' hO hA B.sym B.vr B.ly)) ?_
    rintro r ⟨⟨-, -, k⟩, -, d, M⟩
    exact LiveNamed.finK hH LN M d k hx (by rw [hcx]; exact ptrA_of rfl) hH'
  · obtain ⟨hn, hH'⟩ := hty.1.1.2.1 n b0 b1 b2 rfl
    rw [fin_cap_eq_obj (by simp)] at F ⊢
    refine WP.spec_mono (WP.spec_and F (fin_ntfn.lvm s a n b0 b1 b2 hb.blk hn hH' hO hA B.sym B.vr B.ly)) ?_
    rintro r ⟨⟨-, -, k⟩, -, d, M⟩
    exact LiveNamed.finK hH LN M d k hx (by rw [hcx]; exact ptrA_of rfl) hH'
  · have hp := hty.1.1.2.2 p g rfl
    rw [fin_cap_eq_obj (by simp)] at F ⊢
    refine WP.spec_mono (WP.spec_and F (fin_reply.lvm hP s a p g hb.blk hp hO hA h.1.1.2 B.sym B.vr B.ly)) ?_
    rintro r ⟨⟨-, -, k⟩, -, d, M⟩
    exact LiveNamed.finK hH LN M d k hx (by rw [hcx]; exact ptrA_of rfl) (show H p = some .reply from hp)

set_option maxHeartbeats 2000000 in
/-- **`delete_one` of an IRQ-node slot holding a notification or `Null` keeps `LiveNamed`** (ruling item 1: the
notification finalised at the computed finality, then `empty_slot` at an `EmL` state); every `OS` cap is kept or
`Null`. -/
theorem cdt.delete_one.ln (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) {s0 s : S} {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hap : IrqStApart OS (L.ksb s0)) {isl : U64} (hisl : isl ∈ OS)
    (hN : ∀ c, obj.Slot.cap st isl s = ok c → IrqNt c) (hm : MdbST st OS s) (B : SVL st H Cs OS ia ie s)
    (LN : LiveNamed st H Cs OS ia ie s) :
    cdt.delete_one st ar s a isl ⦃ r => LiveNamed st H Cs OS ia ie r.1 ∧
      ∀ y ∈ OS, capA st r.1 y = capA st s y ∨ capA st r.1 y = .Null ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.delete_one
  obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st isl s hS)
  rw [hc, bind_ok]
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 c) fun bn _ => ?_
  split
  · exact (WP.spec_ok _).2 ⟨LN, fun _ _ => Or.inl rfl⟩
  obtain ⟨fin, hf⟩ := DPF.spec_tot (P0.cdt.is_final_capability_with_cap.p0 st s isl c hS)
  rw [hf, bind_ok]
  have hl : ZL c := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨n, b0, b1, b2, rfl⟩))
    · exact zl_null
  have hnI : ∀ i, c ≠ .IrqHandler i := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl <;> intro i e <;> cases e
  rw [← fc_eq_fco ar s a fin hnI]
  refine WP.spec_bind (WP.spec_and (finL hP hO hA hV h hisl hc hl a fin)
    (finalise_cap.lnL hP hO hA hV hH h hisl hc hl hm B LN a fin hf)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨-, h2, k2⟩, L2, E2⟩
  try simp only at h2 k2 L2 E2
  try dsimp only
  refine WP.spec_mono (cdt.empty_slot.ln hP hO hV h2 hisl (Or.inl rfl) hap L2 E2) ?_
  rintro r ⟨L3, k3, n3⟩
  refine ⟨L3, fun y hy => ?_⟩
  by_cases e : y = isl
  · subst e; exact Or.inr n3
  · left; rw [k3 y hy e, k2.capA hy]

set_option maxHeartbeats 4000000 in
/-- **A `ZS` cap's finalisation keeps `LiveNamed`, and its slot may be emptied** (module docstring; any finality). -/
theorem finalise_cap.lnS (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hz : ZS Vc D H.scs (L.idleW s) (L.mem s (scA (L.idleW s))) c) (hm : MdbST st OS s)
    (B : SVL st H Cs OS ia ie s) (LN : LiveNamed st H Cs OS ia ie s) (a : A) (fin : Bool)
    (hf : cdt.is_final_capability_with_cap st s x c = ok fin) :
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      LiveNamed st H Cs OS ia ie r.2.1 ∧ EmL st H Cs OS r.2.1 x ⦄ := by
  have hcx : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  rcases hz with ((hl | ⟨p, r, g, b, rfl, -⟩ | ⟨p, t, n, rfl, -⟩) | ⟨p, rfl, hpI, -⟩ | ⟨v, rfl, hv⟩) |
      ⟨p, b, rfl, hp, hp0, hpI⟩ | ⟨irq, rfl⟩
  · exact finalise_cap.lnL hP hO hA hV hH h hx hc hl hm B LN a fin hf
  · exact WP.spec_mono (fin_cnode.z ar s a p r g b fin) fun _ e => by
      rw [e.1]; exact ⟨LN, EmL.ofNoLive (by rw [hcx]; simp [NoLiveK, kindA])⟩
  · rw [fin_zombie.z, WP.spec_ok]
    exact ⟨LN, EmL.ofNoLive (by rw [hcx]; simp [NoLiveK, kindA])⟩
  · -- Thread
    have hpT := hty.1.2.2.2.2.2 p rfl
    cases fin
    · rw [finalise_cap.nonfin ar s a
        (by unfold NonFinK; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))), WP.spec_ok]
      exact ⟨LN, EmL.ofNonFin hO hm hx (by rw [hcx]; exact hf)⟩
    rw [fin_cap_eq_obj (by simp)]
    refine WP.spec_mono (WP.spec_and (fin_tcb.lvm hP s a p h.1.1.1 h.1.1.2 h.2 hV hpT (Ne.symm hpI) hO hA
      B.sym B.vr B.ly) (fin_thread.ubV hP hO hV hA h.1.1.1 h.1.1.2 h.2 a p true hpT hpI)) ?_
    rintro r ⟨⟨-, d, M⟩, -, -, k, -⟩
    exact LiveNamed.finK hH LN M d k hx (by rw [hcx]; exact ptrA_of rfl) (show H p = some .tcb from hpT)
  · -- VCPU (any finality; no live kind)
    have F := finXT (D := D) hP hO hA hV h hx hc (Or.inr (Or.inr ⟨v, rfl, hv⟩)) a fin
    have G := fin_vcpu.lvm hP s a v fin h.1.1.1 h.2 hV hv hO B.sym B.vr B.ly
    rw [fin_cap_eq_obj (by simp)] at F ⊢
    refine WP.spec_mono (WP.spec_and F G) ?_
    rintro r ⟨⟨-, -, k, -, -⟩, -, M⟩
    have hvo := (h.2.obj v hv).1 0#u64 (by simp) (by simp)
    rw [SFF.wadd0'] at hvo
    refine ⟨LiveNamed.transfer LN (fun q k' hq hl _ => ?_) (NamesKept.keepO k), EmL.ofNoLive ?_⟩
    · by_cases e : q = v
      · subst e
        obtain ⟨z, rfl⟩ := om_other hH hvo.2.1 hvo.2.2 hq
        exfalso
        rcases LiveQ.kind hl hq with h' | h' | h' | h' | ⟨_, h'⟩ <;> cases h'
      · exact Or.inl ⟨hq, M q e hl⟩
    · rw [k.capA hx, hcx]; simp [NoLiveK, kindA]
  · -- SC
    obtain ⟨Ac', hb⟩ := h.1.parts
    have hk := scpl_of h hc hp hp0 hpI rfl
    obtain ⟨-, hpl⟩ := hk _ hc
    obtain ⟨-, -, hid⟩ := hpl.2 p b rfl
    have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := fun h0 =>
      h.1.1.1.na _ (hb.2.2.1.2.2.yt.1 p hp h0)
    cases fin
    · rw [finalise_cap.nonfin ar s a (by
        unfold NonFinK; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))]
      rw [WP.spec_ok]
      exact ⟨LN, EmL.ofNonFin hO hm hx (by rw [hcx]; exact hf)⟩
    have F := osk_sc hP hO hA h a true hk hc
    rw [fin_cap_eq_obj (by simp)] at F ⊢
    refine WP.spec_mono (WP.spec_and (fin_sc.lvm hP s a p b hb.blk hp hp0 hna hid hO hA B.sym B.vr B.ly) F) ?_
    rintro r ⟨⟨-, d, M⟩, k, -⟩
    obtain ⟨z, hz⟩ := hp
    exact LiveNamed.finK hH LN M d k hx (by rw [hcx]; exact ptrA_of rfl) hz
  · -- IrqHandler
    have hi : irq.val < 5376 := hty.1.2.1 irq rfl
    cases fin
    · rw [finalise_cap.nonfin ar s a (irqH_nonfin irq), WP.spec_ok]
      exact ⟨LN, EmL.ofNoLive (by rw [hcx]; simp [NoLiveK, kindA])⟩
    unfold objects.finalise_cap
    simp only [↓reduceIte]
    unfold interrupt.deleting_irq_handler
    refine WP.spec_bind (Pₘ := fun r : S × A => LiveNamed st H Cs OS ia ie r.1 ∧
      ∀ y ∈ OS, capA st r.1 y = capA st s y ∨ capA st r.1 y = .Null) ?_ ?_
    · refine WP.spec_bind (interrupt.irq_slot.val s irq) fun isl e => ?_
      subst e
      rw [h.ksb]
      exact cdt.delete_one.ln hP hO hA hV hH h hap (hIO.1 irq hi) (hN irq hi) hm B LN
    · rintro ⟨s2, a2⟩ ⟨L2, k2⟩
      have E2 : EmL st H Cs OS s2 x := by
        rcases k2 x hx with e | e
        · exact EmL.ofNoLive (by rw [e, hcx]; simp [NoLiveK, kindA])
        · exact EmL.null e
      first
      | (simp only [objects.finalise_cap_object, ↓reduceIte, WP.spec_ok]; exact ⟨L2, E2⟩)
      | (simp only [objects.finalise_cap_object, ↓reduceIte]; exact (WP.spec_ok _).2 ⟨L2, E2⟩)
      | (simp [objects.finalise_cap_object, WP.spec_ok]; exact ⟨L2, E2⟩)

/-- **The finalisation collector: every `ZQ` cap's finalisation keeps `LiveNamed`, and its slot may be emptied**
(ruling item 2; any finality): the `ZS` caps by `finalise_cap.lnS`, the arch kinds (`K`, naming no live kind) by
`FinKT`'s `VsR` frame (`LvF.ofOm`, `ep_kept`; `OSKeep` from `JV.vsr`). -/
theorem finalise_cap.ln {K : capability.Cap → Prop} {Ty : S → Prop} {Pt : Set U64} {kb : U64}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt)
    (hK : FinKT st ar kb Pt Ty K) (hKL : ∀ c, K c → NoLiveK c) (hH : HeapOK H) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (hm : MdbST st OS s)
    (B : SVL st H Cs OS ia ie s) (LN : LiveNamed st H Cs OS ia ie s) (a : A) (fin : Bool)
    (hf : cdt.is_final_capability_with_cap st s x c = ok fin) :
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      LiveNamed st H Cs OS ia ie r.2.1 ∧ EmL st H Cs OS r.2.1 x ⦄ := by
  rcases hX with ⟨hz, -⟩ | hk'
  · exact finalise_cap.lnS hP hO hA hV hH h hIO hap hN hx hc hz hm B LN a fin hf
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hcx : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  refine WP.spec_mono (hK s a c fin hY hk hk') ?_
  rintro r ⟨-, w, -⟩
  have f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s r.2.1 := LvF.ofOm (LvC.of_blk hb.blk) hR w
  have kO := (JV.vsr hO hV hR h w).2.1
  refine ⟨LiveNamed.ag LN (LiveAg.ofLv f (ep_kept hb.blk w fun b _ hb' => Or.inl (hR.om b hb')))
    (NamesKept.keepO kO), EmL.ofNoLive ?_⟩
  rw [kO.capA hx, hcx]; exact hKL c hk'

end col

/-! ## The loop field -/

section fld
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **`LiveNamed` added to a `LoopME` field whose invariant gives `MdbST ∧ SVL`**, with `Zr ∧ EmL` and `Em ∧ EmL`
(module docstring, ruling item 3). -/
theorem LoopME.lnM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hH : HeapOK H) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hKL : ∀ c, K c → NoLiveK c) (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0))
    (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbST st OS s ∧ SVL st H Cs OS ia ie s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) (fun s x p t n => Zr s x p t n ∧ EmL st H Cs OS s x)
      (fun s x => Em s x ∧ EmL st H Cs OS s x) (fun s => M s ∧ LiveNamed st H Cs OS ia ie s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finalise_cap.ln hP hO hA hV hR hK hKL hH hC hIO hap hX.2.2 hX.2.1 hC.ksb hx hc hX.1 (hMS s m.1).1
      (hMS s m.1).2 m.2 a f hf))
    fun _ ⟨⟨m1, z1, e1⟩, l, e⟩ => ⟨⟨m1, l⟩, fun p t n h' => ⟨z1 p t n h', e⟩, fun h' => ⟨e1 h', e⟩⟩
  en s x h := ⟨hM.en s x h, EmL.null (okinj ((capA_eq s x).symm.trans h))⟩
  setz s x p t n hC m hx hp hz := WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1)
    (obj.Slot.set_cap.ln hO hC hx hp m.2 hz.2)
  setd s x p t n hC m hx hp hz he hn := WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn)
    (obj.Slot.set_cap.ln hO hC hx hp m.2
      (EmL.ofNoLive (by rw [okinj ((capA_eq s x).symm.trans hz)]; simp [NoLiveK, kindA])))
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.ln hO hC (hMS s m.1).1.mdbS (hDO hp) (hDO hy) (hDC p hp) (hDC y hy) m.2)
  pre s a hC m := WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.ln hP hO hV hC (by rw [hC.ksb]; exact hW) m.2)
  emp s a x cl hC m hx hcl he := WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he.1)
    (WP.spec_mono (cdt.empty_slot.ln hP hO hV hC hx hcl hap m.2 he.2) fun _ h' => h'.1)

end fld

/-! ## The deletion tops on `SysL ∧ SymL` -/

section del
variable {A : Type _} {ar : machine.Arch A} {D : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The deletion loops' field for `SysZ ∧ SVL ∧ LiveNamed`**: MdbLiveK's `DelS.field` with `LoopME.lnM`. -/
theorem DelS.fieldL {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => ((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => ((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') :=
  LoopME.lnM E.arch E.os E.sca E.vc E.heap E.dom E.dcan E.vr hK hKL E.wu E.irq E.irqSt (E.field hK hTy s)
    fun _ m => ⟨m.1.1.1.1.1.1.1.1, m.2⟩

/-- (gen 99) **The deletion loops' field with MdbBufH's `BufInv`** (`CnOmega ∧ BufHold`): `DelS.fieldL` with
`LoopME.bufM`. -/
theorem DelS.fieldB {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => (((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x) ∧
        ZrB H x p)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => (((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') ∧
        BufInv st H OS s') :=
  LoopME.bufM E.arch E.os E.sca E.vc E.heap E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt (E.fieldL hK hTy hKL s)
    fun _ m => m.1.1.1.1.1.1.1.1.1.mdbS

/-- (gen 104) **The deletion tops' field**: `DelS.fieldB` with `LoopME.ciM` at MdbScP's `IdSc` and MdbCtOff's
`LoopME.ctM` (`CtOff` at the start's state-block base). -/
theorem DelS.fieldS {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) (I Is : U64) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => ((((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x) ∧
        ZrB H x p) ∧ ZrO (L.ksb s0) p n)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => (((((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') ∧
        BufInv st H OS s') ∧ CapInv st (IdSc H.scs I Is) OS s') ∧ CtOff st (L.ksb s0) OS s') :=
  LoopME.ctM E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt
    (LoopME.ciM (IdSc.null H.scs I Is) (IdSc.zombie H.scs I Is) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu
      E.irq E.irqSt (E.fieldB hK hTy hKL s) fun _ m => m.1.1.1.1.1.1.1.1.1.1.mdbS)
    fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.mdbS

/-- (gen 108) **The deletion tops' field with MdbFrOff's `FrOff`**: `DelS.fieldS` with `LoopME.ciM` at `FrOffP`
(the start's slot set and state-block base). -/
theorem DelS.fieldF {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) (I Is : U64) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => ((((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x) ∧
        ZrB H x p) ∧ ZrO (L.ksb s0) p n)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => ((((((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') ∧
        BufInv st H OS s') ∧ CapInv st (IdSc H.scs I Is) OS s') ∧ CtOff st (L.ksb s0) OS s') ∧
        FrOff st Cs OS (L.ksb s0) s') :=
  LoopME.ciM (FrOffP.null Cs OS (L.ksb s0)) (FrOffP.zombie Cs OS (L.ksb s0)) E.arch E.os E.sca E.vc E.dom E.dcan
    E.vr hK hTy E.wu E.irq E.irqSt (E.fieldS hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.mdbS

/-- (gen 111) **The deletion tops' field with MdbEptS's `EptSlot`**: `DelS.fieldF` with `LoopME.eptM`. -/
theorem DelS.fieldE {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) (I Is : U64) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => (((((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x) ∧
        ZrB H x p) ∧ ZrO (L.ksb s0) p n) ∧ ZrE H x)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => (((((((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') ∧
        BufInv st H OS s') ∧ CapInv st (IdSc H.scs I Is) OS s') ∧ CtOff st (L.ksb s0) OS s') ∧
        FrOff st Cs OS (L.ksb s0) s') ∧ EptSlot st H OS s') :=
  LoopME.eptM E.arch E.os E.sca E.vc E.heap E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt (E.fieldF hK hTy hKL s I Is)
    (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS) fun _ m => m.1.1.1.2

/-- (gen 112) **The deletion tops' field with MdbIpcAl's `IpcAl`**: `DelS.fieldE` with `LoopME.ipcM`. -/
theorem DelS.fieldI {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (s : S) (I Is : U64) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => (((((ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) ∧ EmL st H Cs OS s x) ∧
        ZrB H x p) ∧ ZrO (L.ksb s0) p n) ∧ ZrE H x)
      (fun s x => EmC st OS s x ∧ EmL st H Cs OS s x)
      (fun s' => ((((((((((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') ∧ LiveNamed st H Cs OS ia ie s') ∧
        BufInv st H OS s') ∧ CapInv st (IdSc H.scs I Is) OS s') ∧ CtOff st (L.ksb s0) OS s') ∧
        FrOff st Cs OS (L.ksb s0) s') ∧ EptSlot st H OS s') ∧ IpcAl st H s') :=
  LoopME.ipcM E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK E.irq (E.fieldE hK hTy hKL s I Is)
    fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion keeps `SysL ∧ SymL`** (`cdt.delete.zqIGTMEQ`, field `DelS.fieldL`); (gen 93) the post
also gives the next deletion's case facts: the domain class `DomQ`, the idle word and idle `SC` field, `IrqN`, and
the IRQ-node slots kept or emptied (`IrqK`). -/
theorem cdt.delete.zqIGTsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) {a : A}
    {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧ DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt h hx
      hxI hD hX hI hIs hN hY (E.fieldI hK hTy hKL s I Is)
      ⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
        CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩)
    fun _ ⟨j, y, ⟨⟨⟨⟨⟨⟨⟨⟨m, v⟩, ln⟩, bi⟩, ci⟩, ct⟩, fo⟩, ep⟩, ia⟩, d, i, is, q⟩ =>
      ⟨j, y, ⟨B.sys.fin E.heap h j E.ub m, ln, v.vr, v.ly, bi.cn, bi.bh, ci.idP.idle i is, ci.scP, CtOff.ks j.ksb ct,
        FrOff.ks j.ksb fo, ep, ia⟩,
        v.sym, d, i, is, q⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion keeps `SysL ∧ SymL`** (`cdt.delete_deferred.zqGME`, field `DelS.fieldL`); (gen 93)
the post also gives `IrqN` and `IrqK` (from its `OKD`). -/
theorem cdt.delete_deferred.zqGsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) {a : A}
    {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is)
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧
        (r.1 = .Ok () → EndE st y r.2.1) ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
      E.irqSt h hy hD hI hIs hN hY (E.fieldI hK hTy hKL s I Is)
      ⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
        CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩)
    fun _ ⟨j, d, o, i, is, yy, ⟨⟨⟨⟨⟨⟨⟨⟨m, v⟩, ln⟩, bi⟩, ci⟩, ct⟩, fo⟩, ep⟩, ia⟩, e⟩ =>
      ⟨j, d, o, i, is, yy, ⟨B.sys.fin E.heap h j E.ub m, ln, v.vr, v.ly, bi.cn, bi.bh, ci.idP.idle i is, ci.scP,
        CtOff.ks j.ksb ct, FrOff.ks j.ksb fo, ep, ia⟩, v.sym, e,
        hN.okd E.irq o,
        IrqK.okd E.irq o⟩

/-- (gen 93) **A non-idle thread cap whose slots lie in the domain is `XQ`** (MdbFinR's `threadQETGE` text). -/
theorem xq_thread {s : S} {x p I Is : U64} (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ I)
    (hpF : p ∉ BufS H.tcbs) (hxB : x ∉ BufS H.tcbs) (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) :
    XQ st K Vc D H.scs H.tcbs I Is x s := fun c hc' => by
  rw [hc] at hc'; rw [← okinj hc']
  refine Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨p, rfl, hid, hcov⟩)), ?_⟩
  rintro p' (⟨r, g, b, e⟩ | e | ⟨t', n', e⟩)
  · cases e
  · cases e; exact ⟨hpF, hxB⟩
  · cases e

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` keeps `SysL ∧ SymL`** (gen 93: `zqIGTsysL` at QueueS2K's `S2Q` class, the VSpace typings as
`Ty`; post with the next deletion's case facts). -/
theorem cdt.delete.zqETMsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧
        DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) r.2.1 ∧ L.idleW r.2.1 = L.idleW s ∧
        L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ IrqN st (L.ksb s0) r.2.1 ∧
        IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTsysL (K := S2Q)
      (Ty := fun s1 => VsTy st (L.ksb s0) Pp Tb Lv s1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits s1) E
      (finKT_s2 E.arch hPl E.vr hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS) (fun _ => s2q_noLive) h hx hxI hD hX
      rfl rfl hN ⟨hY, h2⟩ B Y)
    fun _ ⟨j, ⟨y, z⟩, q⟩ => ⟨j, y, z, q⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` keeps `SysL ∧ SymL`** (gen 93: `zqETMsysL` with `xq_thread`). -/
theorem cdt.delete.threadQETMsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hN : IrqN st (L.ksb s0) s) (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧
        DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) r.2.1 ∧ L.idleW r.2.1 = L.idleW s ∧
        L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ IrqN st (L.ksb s0) r.2.1 ∧
        IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  cdt.delete.zqETMsysL E hPl hPp hTb hTe hHr hS h hx hxI hD (xq_thread hc hid (thread_notBufS E.heap h hx hc) (B.bh.notBuf hx hc bufCap_thread) hcov) hN hY h2 B Y

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` keeps `SysL ∧ SymL`** (gen 93: `zqIGTsysL` at `S2Q` over the reachable tables, as MdbFinR's
`zqETRGE`; post with the next deletion's case facts). -/
theorem cdt.delete.zqETRMsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧
        DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) r.2.1 ∧ L.idleW r.2.1 = L.idleW s ∧
        L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ IrqN st (L.ksb s0) r.2.1 ∧
        IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTsysL (K := S2Q)
      (Ty := fun s1 => VsTy st (L.ksb s0) Pp (VsRt st Pp Hr Tb Lv s) Lv s1 ∧
        S2Ty st hPl.ipa Pp Hr (S2Rt st Pp Te Re bits s) Re bits s1) E
      (finKT_s2 E.arch hPl E.vr hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
        (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
      (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
        (S2OK.sub hS S2Rt_sub)) (fun _ => s2q_noLive) h hx hxI hD hX rfl rfl hN ⟨hY.sub, h2.sub⟩ B Y)
    fun _ ⟨j, ⟨y, z⟩, q⟩ => ⟨j, y.toRsub VsRt_sub (hr_rt hHr.sub), z.toRsub S2Rt_sub, q⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` keeps `SysL ∧ SymL`** (gen 93: `zqETRMsysL` with `xq_thread`). -/
theorem cdt.delete.threadQETRMsysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hN : IrqN st (L.ksb s0) s) (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s)
    (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s) (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧
        DomQ st S2Q Vc D H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) r.2.1 ∧ L.idleW r.2.1 = L.idleW s ∧
        L.mem r.2.1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∧ IrqN st (L.ksb s0) r.2.1 ∧
        IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  cdt.delete.zqETRMsysL E hPl hPp hTb hTe hHr hS h hx hxI hD (xq_thread hc hid (thread_notBufS E.heap h hx hc) (B.bh.notBuf hx hc bufCap_thread) hcov) hN hY h2 B Y

end del

end ST
end R
end W7

end

end Fl4ProofsA64.P1
