/-
P3 (aarch64, A64-P3 Untyped, full-record post, part B): **the record's IPC, reply and SC-linkage fields when new
objects join the sets**.

The old objects are carried by the merged frame lemmas (words and spec objects kept); the new ones hold zero words and
the spec's default objects. Each lemma takes those two facts per field; the assembly discharges them from the
creation (`UtRtRdA`, `CrtE`, the per-type word lemmas) and the spec outcome (`UtNewObjA`).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtRdA
import Fl4ProofsA64.P3.UtRtSchedA
import Fl4ProofsA64.P3.UtObjA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- **The spec heap after a creation**: the new addresses `P` were free and hold `d`; every other object that is no
CNode is as before. -/
structure UtNewObjA (σ σ' : State Unit) (P : ObjRef → Prop) (d : KernelObject) : Prop where
  fresh : ∀ p, P p → σ.kheap p = none
  new : ∀ p, P p → σ'.kheap p = some d
  keep : ∀ p ko, σ.kheap p = some ko → (∀ r cs, ko ≠ .cnode r cs) → σ'.kheap p = some ko
  back : ∀ p ko, σ'.kheap p = some ko → (∀ r cs, ko ≠ .cnode r cs) → σ.kheap p = some ko ∨ (P p ∧ ko = d)
  glob : SpecGlobA σ σ'
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem UtNewObjA.epView {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (N : UtNewObjA σ σ' P d) :
    Endp.KView σ σ' :=
  ⟨fun p x h => N.keep p _ h (fun _ _ e => by cases e),
    fun p x h => ⟨x, N.keep p _ h (fun _ _ e => by cases e), rfl⟩,
    fun p x h => ⟨x, N.keep p _ h (fun _ _ e => by cases e), rfl, rfl, rfl, rfl, rfl⟩, N.um⟩

theorem UtNewObjA.ntfnView {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject} (N : UtNewObjA σ σ' P d) :
    Notif.KView σ σ' :=
  ⟨fun p x h => N.keep p _ h (fun _ _ e => by cases e),
    fun p x h => ⟨x, N.keep p _ h (fun _ _ e => by cases e), rfl, rfl, rfl⟩⟩

theorem utQueue_monoA {m : U64 → U64} {T T' : Set U64} {l : tcbqueue.Link} {q : tcbqueue.Queue} {xs : List U64}
    (h : QueueRel m T l q xs) (sub : T ⊆ T') : QueueRel m T' l q xs :=
  ⟨h.nodup, fun t ht => sub (h.mem t ht), h.head, h.last, h.seg⟩

theorem utEpObj_monoA {m : U64 → U64} {T T' : Set U64} {e : U64} {x : Endpoint} (h : EpObjRel m T e x)
    (sub : T ⊆ T') : EpObjRel m T' e x := by
  cases x with
  | idleEP => exact ⟨h.1, utQueue_monoA h.2 sub⟩
  | sendEP q =>
    obtain ⟨h0, xs, h1, h2, h3, h4⟩ := h
    exact ⟨h0, xs, h1, h2, utQueue_monoA h3 sub, h4⟩
  | recvEP q =>
    obtain ⟨h0, xs, h1, h2, h3, h4⟩ := h
    exact ⟨h0, xs, h1, h2, utQueue_monoA h3 sub, h4⟩

theorem utTcbRelE_monoA {m : U64 → U64} {R R' : Set U64} {t : U64} {x : Tcb} (h : TcbRelE R m t x)
    (sub : R ⊆ R') : TcbRelE R' m t x :=
  { h with recv := fun e r d hs => ⟨(h.recv e r d hs).1, fun hr => sub ((h.recv e r d hs).2 hr)⟩ }

theorem utNtfnRel1_monoA {m : U64 → U64} {T T' : Set U64} {n : U64} {x : Notification} (h : NtfnRel1 m T n x)
    (sub : T ⊆ T') : NtfnRel1 m T' n x := by
  refine ⟨?_, h.bound, fun g => sub (h.bound_mem g), h.sc⟩
  have o := h.obj
  cases hx : x.ntfnObj with
  | idleNtfn =>
    rw [hx] at o
    exact ⟨o.1, utQueue_monoA o.2 sub⟩
  | activeNtfn b =>
    rw [hx] at o
    exact ⟨o.1, utQueue_monoA o.2.1 sub, o.2.2⟩
  | waitingNtfn q =>
    rw [hx] at o
    obtain ⟨h0, xs, h1, h2, h3, h4⟩ := o
    exact ⟨h0, xs, h1, h2, utQueue_monoA h3 sub, h4⟩

/-- **`EpStateRel` with new endpoints, replies and TCBs.** -/
theorem utRt_epStateA {T E R Tn En Rn : Set U64} {Bf : Set (U64 × Word)} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : EpStateRel T E R Bf mem σ) (hP : EPlaced T E R Bf) (hm : Endp.FootEq T E R Bf mem mem')
    (hk : Endp.KView σ σ')
    (he : ∀ e ∈ En, σ'.kheap (specPtr e) = some (.endpoint defaultEp) ∧ mem' (epHeadA e) = 0#u64 ∧
      mem' (epTSA e) = 0#u64)
    (hr : ∀ r ∈ Rn, σ'.kheap (specPtr r) = some (.reply defaultReply) ∧ mem' (Endp.rTcbA r) = 0#u64)
    (ht : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ TcbRelE (R ∪ Rn) mem' t y) :
    EpStateRel (T ∪ Tn) (E ∪ En) (R ∪ Rn) Bf mem' σ' := by
  have h' := h.frame hP hm hk
  refine ⟨fun e g => ?_, fun r g => ?_, fun t g => ?_, h'.buf⟩
  · rcases g with g | g
    · obtain ⟨x, hx, hr'⟩ := h'.ep e g
      exact ⟨x, hx, utEpObj_monoA hr' Set.subset_union_left⟩
    · obtain ⟨k, h0, h8⟩ := he e g
      exact ⟨_, k, ut_epRelA mem' _ e h0 h8⟩
  · rcases g with g | g
    · exact h'.reply r g
    · obtain ⟨k, h0⟩ := hr r g
      exact ⟨_, k, (ut_replyRelA mem' r h0).1⟩
  · rcases g with g | g
    · obtain ⟨x, hx, hr'⟩ := h'.tcb t g
      exact ⟨x, hx, utTcbRelE_monoA hr' Set.subset_union_left⟩
    · exact ht t g

/-- **`NtfnStateRel` with new notifications and TCBs.** -/
theorem utRt_ntfnStateA {N T Nn Tn : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : NtfnStateRel N T mem σ) (hP : NPlaced T N) (hm : Notif.FootEq N T mem mem') (hk : Notif.KView σ σ')
    (hn : ∀ n ∈ Nn, σ'.kheap (specPtr n) = some (.notification defaultNotification) ∧ mem' (epHeadA n) = 0#u64 ∧
      mem' (epTSA n) = 0#u64 ∧ mem' (nBoundA n) = 0#u64 ∧ mem' (nScA n) = 0#u64)
    (ht : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ TcbRel1 mem' t y) :
    NtfnStateRel (N ∪ Nn) (T ∪ Tn) mem' σ' := by
  have h' := h.frame hP hm hk
  refine ⟨fun n g => ?_, fun t g => ?_⟩
  · rcases g with g | g
    · obtain ⟨x, hx, hr⟩ := h'.ntfn n g
      exact ⟨x, hx, utNtfnRel1_monoA hr Set.subset_union_left⟩
    · obtain ⟨k, h0, h8, hb, hs⟩ := hn n g
      exact ⟨_, k, ut_ntfnRelA mem' _ n h0 h8 hb hs⟩
  · rcases g with g | g
    · exact h'.tcb t g
    · exact ht t g

/-- **`ReplyStackRelA` with new replies (on no stack) and new SCs (with empty stacks).** -/
theorem utRt_replyStackA {R C Rn Cn : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    (hlink : ∀ r ∈ R, mem' (rNextA r) = mem (rNextA r) ∧ mem' (rPrevA r) = mem (rPrevA r))
    (hs : ∀ c ∈ C, ∀ x n, σ.kheap (scRef c) = some (.schedContext x n) → σ'.kheap (scRef c) = some (.schedContext x n))
    (hr : ∀ r ∈ R, ∀ x, σ.kheap (specPtr r) = some (.reply x) → σ'.kheap (specPtr r) = some (.reply x))
    (hRd : ∀ r ∈ Rn, r ∉ R) (hCd : ∀ c ∈ Cn, c ∉ C)
    (hRx : ∀ r ∈ R, ∃ x, σ.kheap (specPtr r) = some (.reply x))
    (hrn : ∀ r ∈ Rn, σ'.kheap (specPtr r) = some (.reply defaultReply) ∧ mem' (rNextA r) = 0#u64 ∧
      mem' (rPrevA r) = 0#u64)
    (hcn : ∀ c ∈ Cn, ∃ k, σ'.kheap (scRef c) = some (.schedContext defaultSchedContext k)) :
    ReplyStackRelA mem' (R ∪ Rn) (C ∪ Cn) σ' scRef (fun c => if c ∈ Cn then [] else stack c) := by
  have h' : ReplyStackRelA mem' R C σ' scRef stack := by
    refine h.frame hlink (fun c hc x n hk => ⟨x, n, hs c hc x n hk, rfl⟩) (fun r hrR x' hk => ?_)
    obtain ⟨x, hx⟩ := hRx r hrR
    have := (hr r hrR x hx).symm.trans hk
    cases this
    exact ⟨x', hx, rfl⟩
  have old : ∀ c ∈ C, (if c ∈ Cn then ([] : List U64) else stack c) = stack c := fun c hc =>
    ite_eq_right (fun g => hCd c g hc)
  have neu : ∀ c ∈ Cn, (if c ∈ Cn then ([] : List U64) else stack c) = [] := fun c hc => ite_eq_left hc
  have split : ∀ c, c ∈ C ∪ Cn → ∀ r, r ∈ (if c ∈ Cn then ([] : List U64) else stack c) →
      c ∈ C ∧ r ∈ stack c := by
    rintro c (hc | hc) r g
    · rw [old c hc] at g; exact ⟨hc, g⟩
    · rw [neu c hc] at g; cases g
  have inR : ∀ c ∈ C, ∀ r ∈ stack c, r ∈ R := fun c hc => (h'.stackRel c hc).2.1
  refine ⟨fun c hc => ?_, fun c hc c' hc' r g g' => ?_, fun r hrR x hk p => ?_, fun r hrR hdet => ?_⟩
  · rcases hc with hc | hc
    · rw [old c hc]
      obtain ⟨a, b, c1, d⟩ := h'.stackRel c hc
      exact ⟨a, fun r g => Or.inl (b r g), c1, d⟩
    · rw [neu c hc]
      obtain ⟨k, hk⟩ := hcn c hc
      exact ⟨⟨_, k, hk, rfl⟩, fun r g => (by cases g), List.nodup_nil, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · obtain ⟨a, b⟩ := split c hc r g
    obtain ⟨a', b'⟩ := split c' hc' r g'
    exact h'.unique c a c' a' r b b'
  · rcases hrR with hrR | hrR
    · refine (h'.owner r hrR x hk p).trans ⟨?_, ?_⟩
      · rintro ⟨c, hc, e, hh⟩
        exact ⟨c, Or.inl hc, e, by rw [old c hc]; exact hh⟩
      · rintro ⟨c, hc | hc, e, hh⟩
        · rw [old c hc] at hh; exact ⟨c, hc, e, hh⟩
        · rw [neu c hc] at hh; cases hh
    · rw [(hrn r hrR).1] at hk
      cases hk
      constructor
      · intro g; cases g
      · rintro ⟨c, hc, -, hh⟩
        have g := List.mem_of_head? hh
        obtain ⟨a, b⟩ := split c hc r g
        exact absurd (inR c a r b) (hRd r hrR)
  · rcases hrR with hrR | hrR
    · have d0 : ∀ c ∈ C, r ∉ stack c := fun c hc g => hdet c (Or.inl hc) (by rw [old c hc]; exact g)
      obtain ⟨a, b, c1⟩ := h'.detached r hrR d0
      have lift : ∀ q ∈ R, (∀ c ∈ C, q ∉ stack c) → ∀ c ∈ C ∪ Cn,
          q ∉ (if c ∈ Cn then ([] : List U64) else stack c) := fun q _ hq c hc g => by
        obtain ⟨a', b'⟩ := split c hc q g
        exact hq c a' b'
      refine ⟨a, fun g => ?_, fun g => ?_⟩
      · obtain ⟨q1, q2, q3⟩ := b g
        exact ⟨Or.inl q1, lift _ q1 q2, q3⟩
      · obtain ⟨q1, q2, q3⟩ := c1 g
        exact ⟨Or.inl q1, lift _ q1 q2, q3⟩
    · obtain ⟨-, hnx, hpv⟩ := hrn r hrR
      refine ⟨?_, fun g => absurd hnx g, fun g => absurd hpv g⟩
      rw [hnx]; decide

theorem utRt_mcpA {T Tn : Set U64} {m m' : McState} {mem mem' : U64 → U64} {σ σ' : State Unit} (h : McpRelA T m mem σ)
    (hid : m'.idleThreadOf = m.idleThreadOf)
    (hm : ∀ t ∈ T, mem' (mcpA t) = mem (mcpA t) ∧ mem' (flagsA t) = mem (flagsA t)) (_hk : Endp.KView σ σ')
    (hkeep : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x))
    (hn : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbMcpriority = 0 ∧ mem' (mcpA t) = 0#u64 ∧
      mem' (flagsA t) = 0#u64 ∧ y.tcbFlags = ∅) :
    McpRelA (T ∪ Tn) m' mem' σ' := by
  rintro t (g | g)
  · obtain ⟨x, hx, e, hf⟩ := h t g
    exact ⟨x, hkeep _ _ hx, by rw [(hm t g).1]; exact e,
      fun h' => by rw [hid] at h'; exact (hf h').keep (hm t g).2 rfl⟩
  · obtain ⟨y, hy, e, e0, f0, fe⟩ := hn t g
    refine ⟨y, hy, by rw [e0, e]; rfl, fun _ => ?_⟩
    unfold FlagsOkA
    rw [f0, fe]
    ext f; simp [wordToTcbFlags]

theorem utRt_yieldA {T C Tn Cn : Set U64} {m m' : McState} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (h : YieldRelA T C m mem σ) (hopt : ∀ w, optScA m' w = optScA m w) (hname : ∀ c, scNameA m' c = scNameA m c)
    (hm : ∀ t ∈ T, mem' (yieldA t) = mem (yieldA t))
    (hkt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x))
    (hks : ∀ p x n, σ.kheap p = some (.schedContext x n) → σ'.kheap p = some (.schedContext x n))
    (hsx : ∀ c ∈ C, ∃ y n, σ.kheap (scNameA m c) = some (.schedContext y n))
    (htn : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbYieldTo = none ∧ mem' (yieldA t) = 0#u64)
    (hcn : ∀ c ∈ Cn, ∃ k, σ'.kheap (scNameA m c) = some (.schedContext defaultSchedContext k)) :
    YieldRelA (T ∪ Tn) (C ∪ Cn) m' mem' σ' := by
  refine ⟨fun t g => ?_, fun t g hnz => ?_, fun c g y n hy p hp => ?_⟩
  · rcases g with g | g
    · obtain ⟨x, hx, e⟩ := h.tcb t g
      exact ⟨x, hkt _ _ hx, by rw [hopt, hm t g]; exact e⟩
    · obtain ⟨y, hy, e, e0⟩ := htn t g
      exact ⟨y, hy, by rw [hopt, e0, e]; rfl⟩
  · rcases g with g | g
    · rw [hm t g] at hnz ⊢
      obtain ⟨hc, y, n, hy, hf⟩ := h.toSc t g hnz
      exact ⟨Or.inl hc, y, n, by rw [hname]; exact hks _ _ _ hy, hf⟩
    · obtain ⟨-, -, -, e0⟩ := htn t g
      exact absurd e0 hnz
  · rw [hname] at hy
    rcases g with g | g
    · obtain ⟨y0, n0, h0⟩ := hsx c g
      have := (hks _ _ _ h0).symm.trans hy
      cases this
      obtain ⟨t, ht, e1, e2⟩ := h.frm c g _ _ h0 p hp
      exact ⟨t, Or.inl ht, e1, by rw [hm t ht]; exact e2⟩
    · obtain ⟨k, hk⟩ := hcn c g
      rw [hk] at hy
      cases hy
      cases hp

theorem utRt_idleNoFaultA {m m' : McState} {σ σ' : State Unit} (h : IdleNoFaultA m σ)
    (hi : ∀ c, m'.idleThreadOf c = m.idleThreadOf c)
    (hkt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x)) : IdleNoFaultA m' σ' := fun c hc => by
  obtain ⟨x, hx, hf⟩ := h c hc
  exact ⟨x, by rw [hi]; exact hkt _ _ hx, hf⟩

/-- **`BufNativeA` with new TCBs, whose buffer slots hold the null cap.** -/
theorem utRt_bufNativeA {T Tn : Set U64} {mem mem' : U64 → U64} (h : BufNativeA T mem)
    (hc : ∀ t ∈ T, capAtA mem' (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
      capAtA mem (slotAddrA (specPtr t) (BitVec.ofNat 64 2)))
    (hn : ∀ t ∈ Tn, capAtA mem' (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) = .Null) :
    BufNativeA (T ∪ Tn) mem' := by
  rintro t (g | g)
  · rw [hc t g]; exact h t g
  · rw [hn t g]; trivial

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `lookup_ipc_buffer` reads the TCB's buffer word and its buffer slot's cap. -/
theorem utRt_lookupBufA {s s' : S} {t : U64} (hw : L.mem s' (wa t 3512#u64) = L.mem s (wa t 3512#u64))
    (hc : capA st s' (sbWordA t) = capA st s (sbWordA t)) (b : Bool) :
    msg.lookup_ipc_buffer st s' b t = msg.lookup_ipc_buffer st s b t := by
  have hw' : L.mem s' (ibWordA t) = L.mem s (ibWordA t) := hw
  unfold msg.lookup_ipc_buffer
  rw [ipc_buffer_word, ipc_buffer_word, hw']
  have hs : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  rw [hs]; simp only [bind_ok]
  have e : obj.Slot.cap st (sbWordA t) s' = obj.Slot.cap st (sbWordA t) s := by
    rw [capA_eq, capA_eq, hc]
  rw [e]

/-- **`BufCover` with new TCBs, which have no IPC frame.** -/
theorem utRt_bufCoverA {T Tn : Set U64} {Bf : Set (U64 × Word)} {s s' : S} {σ σ' : State Unit}
    (h : BufCover st T Bf s σ)
    (hk : ∀ t ∈ T, ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → σ.kheap (specPtr t) = some (.tcb x))
    (hw : ∀ t ∈ T, L.mem s' (wa t 3512#u64) = L.mem s (wa t 3512#u64))
    (hc : ∀ t ∈ T, capA st s' (sbWordA t) = capA st s (sbWordA t))
    (hn : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbIpcframe = .nullCap) :
    BufCover st (T ∪ Tn) Bf s' σ' := by
  rintro t (g | g) x b sb w hx hb hl
  · rw [utRt_lookupBufA (hw t g) (hc t g)] at hl
    exact h t g x b sb w (hk t g x hx) hb hl
  · obtain ⟨y, hy, e⟩ := hn t g
    rw [hy] at hx
    cases hx
    unfold ipcBufOfA at hb
    rw [e] at hb
    cases hb

end

theorem utRt_bufAlA {T Tn : Set U64} {σ σ' : State Unit} (h : UtBufAlA T σ)
    (hk : ∀ t ∈ T, ∀ x, σ'.kheap (specPtr t) = some (.tcb x) → σ.kheap (specPtr t) = some (.tcb x))
    (hn : ∀ t ∈ Tn, ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbIpcBuffer = 0) : UtBufAlA (T ∪ Tn) σ' := by
  rintro t (g | g) y hy
  · exact h t g y (hk t g y hy)
  · obtain ⟨z, hz, e⟩ := hn t g
    rw [hz] at hy
    cases hy
    rw [e]; rfl

/-- **`SInvXA` after a creation**: the new TCBs are inactive, the new SCs have no refills, and the new threads join
core 0. -/
theorem utRt_sinvA {m m' : McState} {n : Nat} {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject}
    (h : SInvXA σ m n) (O : UtNewObjA σ σ' P d)
    (hcore : m'.curCore = m.curCore) (hidt : m'.idleThreadOf = m.idleThreadOf) (hids : m'.idleScOf = m.idleScOf)
    (haff : ∀ t c, m'.tcbAffinity t = some c → m.tcbAffinity t = some c ∨ c = 0)
    (hdt : ∀ x, d = .tcb x → x.tcbState ≠ .idleThreadState)
    (hds : ∀ y k, d = .schedContext y k → Fl4SpecA64.scActive y = false)
    (hdf : ∀ x, d = .tcb x → x.tcbFault = none)
    (hI : SpecIrqA σ') : SInvXA σ' m' n := by
  have kt : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x) := fun p x g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have ks : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k) := fun p y k g =>
    O.keep p _ g (fun _ _ e => by cases e)
  have n0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h.mc.curCore_lt
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI, ?_, ?_, ?_, ?_⟩
  · rw [hcore]; exact h.mc.curCore_lt
  · rw [hidt]; exact h.mc.idleThread_inj
  · rw [hids]; exact h.mc.idleSc_inj
  · intro t c g
    rcases haff t c g with g' | g'
    · exact h.mc.affinity_lt t c g'
    · rw [g']; exact n0
  · show σ'.idleThread = m'.idleThreadOf m'.curCore
    rw [O.glob.idle, hidt, hcore]; exact h.view
  · obtain ⟨x, hx⟩ := h.curTcb
    exact ⟨x, by rw [O.glob.cur]; exact kt _ _ hx⟩
  · obtain ⟨x, hx, hs⟩ := h.idleTcb
    exact ⟨x, by rw [O.glob.idle]; exact kt _ _ hx, hs⟩
  · intro t x g hs
    rcases O.back t _ g (fun _ _ e => by cases e) with g' | ⟨-, e⟩
    · rw [hidt]; exact h.onlyIdle t x g' hs
    · exact absurd hs (hdt x e.symm)
  · obtain ⟨x, y, k, h1, h2, h3, h4⟩ := h.idleSc
    exact ⟨x, y, k, by rw [O.glob.idle]; exact kt _ _ h1, h2, ks _ _ _ h3, by rw [O.glob.idle]; exact h4⟩
  · obtain ⟨y, k, g⟩ := h.curSc
    exact ⟨y, k, by rw [O.glob.csc]; exact ks _ _ _ g⟩
  · intro hres dd p
    rw [O.glob.cur, O.glob.rq]; exact h.ctQ (O.glob.act.symm.trans hres) dd p
  · intro dd p c hc
    rw [hidt, O.glob.rq]; exact h.idleQ dd p c hc
  · intro dd p t g
    rw [O.glob.rq] at g
    obtain ⟨x, hx, r⟩ := h.rq dd p t g
    exact ⟨x, kt _ _ hx, r⟩
  · intro t g
    rw [O.glob.rls] at g
    obtain ⟨x, hx⟩ := h.rls t g
    exact ⟨x, kt _ _ hx⟩
  · intro p y k g ha
    rcases O.back p _ g (fun _ _ e => by cases e) with g' | ⟨-, e⟩
    · exact h.rpos p y k g' ha
    · rw [hds y k e.symm] at ha
      cases ha
  · intro t x' hx e hr
    rw [O.glob.rls] at hr
    obtain ⟨x, hx0⟩ := h.rls t hr
    rcases O.back t _ hx (fun _ _ e => by cases e) with g | ⟨hP, -⟩
    · have := KernelObject.tcb.inj (Option.some.inj (hx0.symm.trans g))
      subst this
      rw [O.glob.cons]
      rw [O.glob.csc] at e
      exact h.zc t x hx0 e hr
    · exact absurd (O.fresh t hP) (by rw [hx0]; simp)
  · intro t ht
    rw [O.glob.rls] at ht
    obtain ⟨x, hx, hr⟩ := h.rlsRun t ht
    exact ⟨x, kt _ _ hx, hr⟩
  · intro hc y k hy a
    rw [O.glob.cons] at hc
    rw [O.glob.csc] at hy
    rcases O.back _ _ hy (fun _ _ e => by cases e) with g | ⟨-, e⟩
    · rw [O.glob.time]; exact h.curScReady hc y k g a
    · rw [hds y k e.symm] at a
      cases a
  · intro t x' hx f
    rcases O.back t _ hx (fun _ _ e => by cases e) with g | ⟨-, e⟩
    · exact h.faultSt t x' g f
    · exact absurd (hdf x' e.symm) f

end

end Fl4ProofsA64.P3
