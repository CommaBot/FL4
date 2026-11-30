/-
P1 (aarch64, gen 74): **`LiveNamed`, `ValidReplies` and `A64Layout` through CNode Copy / Mint / Move / Mutate /
Rotate** (Architect ruling of 2026-11-28 13:18Z, item 2 of gen 73), and the syscall-level bundle `SysL`.

* **Names kept** (`NamesKept OS s s'`: every cap naming an object at `s` has an `OS` slot naming it at `s'`):
  `refl`, `trans`, `keepO` (the restart), `of_alike` (every key cap before is `AlikeA`-witnessed after; MdbLive's
  `NamesA` is closed under `AlikeA`, **`NamesA.alike`**). The decode's invariant **`CnP`**: names kept from the
  decode's start, and the writes since then in **`CnW`** (MdbUZS's restart words — the current thread's `STATE` word,
  the core's `SCHED_ACTION` node word — and the cap-slot words `W7.CapW`). Steps **`cdt.move_cap.cnS`**,
  **`cdt.insert_with_cap.cnS`**, **`cdt.swap.cnS`**, restart **`cnR`** (MdbUZS's `MvStep` / `InsStep` / `SwStep` /
  `RsStep`: a written destination was empty, so no naming cap is lost; a moved or copied cap is `AlikeA` its
  source), top **`cnode.decode.cnode_cn`** (`cnode.decode.cnodeQ`).
* **The liveness words** (**`LiveAg H Cs s s'`**: every word `LiveQ` / `ValidReplies` / `A64Layout` read agrees, the
  `STATE` words only in the direction "not `INACTIVE` after ⇒ not `INACTIVE` before"; **`LiveQ.ag`**,
  **`ValidReplies.ag`** (the reply named by a reply-stack link is a heap reply, `ReplyInv`), **`LiveNamed.ag`**).
  **`LiveAg.cnW`**: writes in `CnW` from a `BXI` state (over the heap's sets, `Sg = H.frame`) keep every liveness
  word: TCB words at offsets ≥ 224 miss `W7.CapW` (`tlow_ne_field`), the SC / reply / notification words are frame
  words (`ObjsOK`), the endpoint / notification state words lie in placed endpoints off `Ω` and the nodes
  (`EpsWit`), node words off the TCBs and `Ω` (`NodePlaced`, `OutsideObjs`); the current thread's `STATE` word is
  the restart's own (`Restart`, so it is asked live before, `hcur`).
* **`A64Layout` along cap maps** (as MdbUZD's `KsOffA.of_ub`): **`A64Layout.of_ub`** (`UBm`, the state block and the
  idle thread kept); at boot **`A64Layout.empty`** (null `OS` slots).
* Tops: **`cnode.decode.cnode_live`** (`LiveNamed ∧ ValidReplies ∧ A64Layout` before ⇒ after, with `BXI` and a live
  current thread); the record **`SysL`** (`SysZ`, `LiveNamed`, `ValidReplies`, `A64Layout`) and
  **`syscall.decode_invocation.cnode_sysL`** over QueueInvAll's `DecPre` and MdbLive's `SysPlace` of the invoked
  CNode slot (`Sg = H.frame`).

Named premises: none. MdbUZS's `MvStep` / `InsStep` gained the premise "the destination is empty" (gen 74, in place;
the decode supplies it).

(gen 75) **The untyped decode's words** `UW` (the CNode decode's `CnW`, a hole, `PPW`, and optionally node 0's debug
head and the heap TCBs' `DEBUG_PREV` words) and **`LiveAgN`** (`LiveAg` but those debug links): **`LiveAgN.uw`** keeps
it over a kept heap whose objects miss the hole (and `LiveAg` with no debug word, **`LiveAg.ofN`**); `LiveAg.cnW` is
its instance (proof only). `A64Layout.of_ub` / `.empty` carry the new field `ut0` (proofs only).

(gen 77) `LiveAgN` gained the field `aff` (the TCBs' affinity words agree; `LiveAgN.uw` from its field-word frame),
what MdbLiveS's `sym_end` reads besides the links.

(gen 80) With MdbLive's strengthened `ValidReplies`: `ValidReplies.ag` takes `BorK` (the caller's `STATE` word);
`LiveAgN.uw` also gives every `STATE` word but the current thread's kept; **`BorK.cnW`** (the restart's `STATE`
word is the current thread's, not blocked on reply); `cnode.decode.cnode_live` takes that the current thread is not
blocked on reply (`cnode_sysL` from `DecPre.run`).

(gen 82) `ValidReplies.ag` through MdbLive's `ValidReplies.tr` (proof only).

(gen 101, Architect ruling of 2026-11-29 03:48Z, item 1) `A64Layout.of_ub` takes the idle thread's `SC` word kept
(for MdbLive's new field `idleScIn`), `A64Layout.empty` its placement at boot; **`LiveAg.idleSc`** (the word across a
`LiveAg` step), **`idleSc_of_or`** (kept or cleared, and non-null after by `BoundInv.idle`: kept).

(gen 102, Architect ruling of 2026-11-29 04:12Z, item 2) `SysL` gains **`ci`**: MdbIdP's `IdP` (no cap to the idle
thread, none to the idle SC, no `IoPort` cap) at every `OS` slot, at the state's idle word and idle `SC` field.
**`cnode.decode.cnode_idc`** (MdbCapI's `cnode_ciA` at `IdP.al`, the idle words kept by `LiveAg.cnW`) gives it to
`cnode_sysL`.

(gen 104, Architect ruling of 2026-11-29 05:03Z, G2) `SysL` gains **`ct`**: MdbCtOff's `CtOff` (CNode slots and a
`Zombie`'s first `n` slots off the IRQ node) at the state's state-block base. **`cnode.decode.cnode_ct`** (`cnode_ciA`
at `CtOffP.al`, the base kept by `cnode_cn`'s `WritesIn`) gives it to `cnode_sysL`.
-/
import Fl4ProofsA64.P1.MdbLive
import Fl4ProofsA64.P1.MdbBufH
import Fl4ProofsA64.P1.MdbIdP
import Fl4ProofsA64.P1.MdbScP
import Fl4ProofsA64.P1.MdbCtOff
import Fl4ProofsA64.P1.MdbFrOff
import Fl4ProofsA64.P1.MdbEptS
import Fl4ProofsA64.P1.MdbIpcAl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Naming caps kept -/

/-- **Every cap naming an object at `s` has an `OS` slot naming it at `s'`.** -/
def NamesKept (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) : Prop :=
  ∀ x ∈ OS, ∀ q k, NamesA (capA st s x) q k → ∃ y ∈ OS, NamesA (capA st s' y) q k

theorem NamesKept.refl (s : S) : NamesKept st OS s s := fun x hx _ _ h => ⟨x, hx, h⟩

theorem NamesKept.trans {s1 s2 s3 : S} (h1 : NamesKept st OS s1 s2) (h2 : NamesKept st OS s2 s3) :
    NamesKept st OS s1 s3 := fun x hx q k h => by
  obtain ⟨y, hy, h'⟩ := h1 x hx q k h
  exact h2 y hy q k h'

theorem NamesKept.keepO {s s' : S} (k : OSKeep st OS s s') : NamesKept st OS s s' :=
  fun x hx _ _ h => ⟨x, hx, by rw [k.capA hx]; exact h⟩

/-- `NamesA` is closed under `AlikeA` (same key class, hence the same base). -/
theorem NamesA.alike {c d : capability.Cap} {q : U64} {k : HKind} (hn : NamesA c q k) (ha : AlikeA d c) :
    NamesA d q k := by
  have e := ptrA_of_cls (ha.2 hn.1).1
  exact ⟨ha.1.2 hn.1, by rw [e]; exact hn.2.1, by rw [e]; exact hn.2.2.1, by rw [(ha.2 hn.1).2]; exact hn.2.2.2.1,
    KMatchA.of_kind (ha.2 hn.1).2 hn.2.2.2.2⟩

/-- **Names kept along a cap map with `AlikeA` witnesses for every key cap.** -/
theorem NamesKept.of_alike {s s' : S}
    (hc : ∀ y ∈ OS, RngKeyA (capA st s y) → ∃ z ∈ OS, AlikeA (capA st s' z) (capA st s y)) :
    NamesKept st OS s s' := fun x hx _ _ h => by
  obtain ⟨z, hz, ha⟩ := hc x hx h.1
  exact ⟨z, hz, h.alike ha⟩

/-! ## The CNode decode's invariant -/

/-- **The CNode decode's words**: the cap-slot words and the restart's two words (module docstring). -/
def CnW (st : machine.Store S) [L : LawfulStore st] (T Ω Sg : Set U64) (s0 : S) (b : U64) : Prop :=
  W7.CapW T Ω Sg b ∨ b = stA (L.curW s0) ∨ b = L.nodeAt s0 (L.cpu s0) layout.node.SCHED_ACTION

/-- **The CNode decode's invariant from its start `s0`** (module docstring). -/
def CnP (st : machine.Store S) [L : LawfulStore st] (T Ω Sg OS : Set U64) (s0 s : S) : Prop :=
  NamesKept st OS s0 s ∧ WritesIn st s0 s (CnW st T Ω Sg s0)

variable {T Ω : Set U64}

theorem CnP.step {s0 a s' : S} (h : CnP st T Ω Sg OS s0 a) (hw : WritesIn st a s' (W7.CapW T Ω Sg))
    (hc : ∀ y ∈ OS, RngKeyA (capA st a y) → ∃ z ∈ OS, AlikeA (capA st s' z) (capA st a y)) :
    CnP st T Ω Sg OS s0 s' :=
  ⟨h.1.trans (NamesKept.of_alike hc), (h.2.trans hw).mono fun _ hb => hb.elim id Or.inl⟩

theorem cnR (s0 : S) : RsStep st OS s0 (CnP st T Ω Sg OS s0) :=
  fun _ k w => ⟨NamesKept.keepO k, w.mono fun _ hb => Or.inr hb⟩

/-- **`move_cap`** keeps `CnP` (the destination was empty, the moved cap `AlikeA` the source's). -/
theorem cdt.move_cap.cnS (hO : OSOK T Ω Sg OS) (s0 : S) : MvStep st OS (CnP st T Ω Sg OS s0) := by
  intro a nc x y hma hq hx hy hxy hyc hw _ ha _ hy0
  obtain ⟨pp, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self a) hx hy hxy hyc hw pp nn) ?_
  rintro s' ⟨hW, -, ed, -, ek⟩
  refine hq.step hW fun z hz hk => ?_
  by_cases a1 : z = x
  · exact ⟨y, hy, by rw [ed, a1]; exact ha⟩
  · by_cases a2 : z = y
    · rw [a2, hy0] at hk; exact absurd hk RngKeyA.not_null
    · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact AlikeA.refl _⟩

/-- **`insert_with_cap`** keeps `CnP` (the destination was empty, the new cap `AlikeA` the source's). -/
theorem cdt.insert_with_cap.cnS (hO : OSOK T Ω Sg OS) (s0 : S) : InsStep st OS (CnP st T Ω Sg OS s0) := by
  intro a nc sc x y hma hq hx hy hxy hyc hsc hsc0 hw _ ha _ _ _ hy0
  obtain ⟨-, nn⟩ := hma.lnk hO hx
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self a) hx hy hxy hyc hsc hsc0 hw nn) ?_
  rintro s' ⟨hW, -, ed, -, -, ek, -⟩
  refine hq.step hW fun z hz hk => ?_
  by_cases a1 : z = x
  · exact ⟨y, hy, by rw [ed, a1, hsc]; exact ha⟩
  · by_cases a2 : z = y
    · rw [a2, hy0] at hk; exact absurd hk RngKeyA.not_null
    · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact AlikeA.refl _⟩

/-- **`swap`** keeps `CnP` (the caps exchanged). -/
theorem cdt.swap.cnS (hO : OSOK T Ω Sg OS) (s0 : S) : SwStep st OS (CnP st T Ω Sg OS s0) := by
  intro a c1 c2 x1 x2 hma hq hx1 hx2 hne hs1 hs2 hw1 hw2 _ _ ha1 ha2 _ _
  obtain ⟨p1, n1⟩ := hma.lnk hO hx1
  obtain ⟨p2, n2⟩ := hma.lnk hO hx2
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self a) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨hW, -, e1, e2, ek⟩
  refine hq.step hW fun z hz _ => ?_
  by_cases a1 : z = x1
  · exact ⟨x2, hx2, by rw [e2, a1]; exact ha1⟩
  · by_cases a2 : z = x2
    · exact ⟨x1, hx1, by rw [e1, a2]; exact ha2⟩
    · exact ⟨z, hz, by rw [ek z hz a1 a2]; exact AlikeA.refl _⟩

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `CnP` from its start.** -/
theorem cnode.decode.cnode_cn {A : Type _} {ar : machine.Arch A}
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => CnP st H.tcbs H.omega Sg OS s s' ⦄ :=
  cnode.decode.cnodeQ hO hW q hT hm ⟨NamesKept.refl s, WritesIn.refl s _⟩ (cnR s) (cdt.move_cap.cnS hO s)
    (cdt.insert_with_cap.cnS hO s) (cdt.swap.cnS hO s) a hl c hc hx

/-! ## The liveness words -/

/-- **Every word the liveness facts read agrees** (module docstring). -/
structure LiveAg (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  idle : L.idleW s' = L.idleW s
  st : ∀ t ∈ H.tcbs, L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  tcb : ∀ t ∈ H.tcbs, L.mem s' (scA t) = L.mem s (scA t) ∧ L.mem s' (boundA t) = L.mem s (boundA t) ∧
    L.mem s' (yieldA t) = L.mem s (yieldA t) ∧ L.mem s' (tdA t) = L.mem s (tdA t) ∧
    L.mem s' (dnA t) = L.mem s (dnA t) ∧ L.mem s' (dpA t) = L.mem s (dpA t)
  sc : ∀ c ∈ H.scs, L.mem s' (scTcbA c) = L.mem s (scTcbA c) ∧ L.mem s' (scReplyA c) = L.mem s (scReplyA c) ∧
    L.mem s' (scNtfnA c) = L.mem s (scNtfnA c) ∧ L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c) ∧
    L.mem s' (maxA c) = L.mem s (maxA c)
  ep : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e)
  ntfn : ∀ n ∈ H.ntfns, L.mem s' (ntfnBtA n) = L.mem s (ntfnBtA n) ∧ L.mem s' (ntfnScA n) = L.mem s (ntfnScA n)
  reply : ∀ r ∈ H.replies, L.mem s' (rTcbA r) = L.mem s (rTcbA r) ∧ L.mem s' (rNextA r) = L.mem s (rNextA r) ∧
    L.mem s' (rPrevA r) = L.mem s (rPrevA r)
  dbg : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)

section ag
variable {s s' : S} {q : U64}

theorem DbgIn.ag (h : LiveAg st H Cs s s') (hl : DbgIn st H Cs s' q) : DbgIn st H Cs s q := by
  rcases hl with ⟨y, hy, e⟩ | ⟨c, hc, e⟩
  · obtain ⟨-, -, -, -, e5, e6⟩ := h.tcb y hy
    rw [e5, e6] at e
    exact Or.inl ⟨y, hy, e⟩
  · rw [h.dbg c hc] at e
    exact Or.inr ⟨c, hc, e⟩

/-- **Liveness after ⇒ liveness before** over agreeing words. -/
theorem LiveQ.ag (h : LiveAg st H Cs s s') (hl : LiveQ st H Cs s' q) : LiveQ st H Cs s q := by
  rcases hl with ⟨hk, hT⟩ | ⟨hk, he⟩ | ⟨hk, hn⟩ | ⟨hk, hr⟩ | ⟨hk, hS⟩
  · obtain ⟨e1, e2, e3, e4, -, -⟩ := h.tcb q hk
    refine LiveQ.tcb hk ?_
    rcases hT with a | a | a | a | a | a | ⟨c, hc, a⟩
    · exact Or.inl (h.st q hk a)
    · rw [e1] at a; exact Or.inr (Or.inl a)
    · rw [e2] at a; exact Or.inr (Or.inr (Or.inl a))
    · rw [e3] at a; exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · rw [e4] at a; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (a.ag h))))))
    · rw [(h.sc c hc).2.2.2.1] at a
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, a⟩)))))
  · unfold LawfulStore.epState at he
    rw [h.ep q (Or.inl hk)] at he
    exact Or.inr (Or.inl ⟨hk, he⟩)
  · unfold LawfulStore.epState at hn
    obtain ⟨e1, e2⟩ := h.ntfn q hk
    rw [h.ep q (Or.inr hk), e1, e2] at hn
    exact LiveQ.ntfn hk hn
  · rw [(h.reply q hk).1] at hr
    exact LiveQ.reply hk hr
  · obtain ⟨e1, e2, e3, e4, e5⟩ := h.sc q hk
    refine LiveQ.sc hk ?_
    unfold LiveS LawfulStore.rmax at hS
    rw [e1, e2, e3, e4, e5] at hS
    rcases hS with a | a | a | a | a | ⟨t, ht, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · rw [(h.tcb t ht).2.2.1] at a
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, a⟩))))

/-- **`ValidReplies` over agreeing words** (the named replies are heap replies, `ReplyInv` before); (gen 80) and
blocked-on-reply threads staying so (`BorK`). -/
theorem ValidReplies.ag (VR : ValidReplies st H s) (h : LiveAg st H Cs s s')
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (hB : BorK st H.tcbs s s') : ValidReplies st H s' :=
  VR.tr (RKeep.same hRI.toReplyInv0 (fun c hc => (h.sc c hc).2.1) (fun r hr => (h.reply r hr).2.1)
    (fun r hr => (h.reply r hr).2.2) fun r hr _ hb => hb.keep hRI.toReplyInv0 hr (h.reply r hr).1 hB)

/-- **`LiveNamed` over agreeing words and kept names** (the heap and slots unchanged). -/
theorem LiveNamed.ag {ia ie : Nat} (LN : LiveNamed st H Cs OS ia ie s) (h : LiveAg st H Cs s s')
    (hk : NamesKept st OS s s') : LiveNamed st H Cs OS ia ie s' :=
  LiveNamed.transfer LN (fun _ _ hq hl _ => Or.inl ⟨hq, hl.ag h⟩) hk

/-- **Liveness over a smaller heap is liveness over the larger one** (fewer debug-list / yield-link sources). -/
theorem LiveQ.mono {H' : Heap} (hH : ∀ q k, H' q = some k → H q = some k) (hl : LiveQ st H' Cs s q) :
    LiveQ st H Cs s q := by
  rcases hl with ⟨hk, hT⟩ | ⟨hk, he⟩ | ⟨hk, hn⟩ | ⟨hk, hr⟩ | ⟨hk, hS⟩
  · refine LiveQ.tcb (hH _ _ hk) ?_
    rcases hT with a | a | a | a | a | ⟨⟨y, hy, a⟩ | a⟩ | ⟨c, ⟨z, hc⟩, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨y, hH y .tcb hy, a⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, ⟨z, hH c (.sc z) hc⟩, a⟩)))))
  · exact Or.inr (Or.inl ⟨hH _ _ hk, he⟩)
  · exact LiveQ.ntfn (hH _ _ hk) hn
  · exact LiveQ.reply (hH _ _ hk) hr
  · obtain ⟨z, hz⟩ := hk
    refine LiveQ.sc ⟨z, hH _ _ hz⟩ ?_
    rcases hS with a | a | a | a | a | ⟨t, ht, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hH t .tcb ht, a⟩))))

/-- **`LiveNamed` onto a smaller heap and another slot set** (the reset's drop, gen 75's retype: every kept object's
liveness words agree, every naming cap has a naming cap among the new slots). -/
theorem LiveNamed.shrink {H' : Heap} {OS' : Set U64} {ia ie : Nat} (LN : LiveNamed st H Cs OS ia ie s)
    (hH : ∀ q k, H' q = some k → H q = some k) (h : LiveAg st H' Cs s s')
    (hn : ∀ x ∈ OS, ∀ q k, NamesA (capA st s x) q k → ∃ y ∈ OS', NamesA (capA st s' y) q k) :
    LiveNamed st H' Cs OS' ia ie s' := fun q k hq hl hia => by
  obtain ⟨x, hx, hnx⟩ := LN q k (hH _ _ hq) ((hl.ag h).mono hH) hia
  exact hn x hx q k hnx

end ag

/-! ## (gen 75) The untyped decode's words -/

/-- (gen 75) **The untyped decode's words from its start `s0`**: the CNode decode's (`CnW`: the cap-slot words, the
restart's two), a hole `[lo, hi)` (the reset's region or the source's free part), the preemption point's (`PPW`) and,
when `dbg`, node 0's debug head and the heap TCBs' `DEBUG_PREV` words (a TCB creation's `debug_append`). -/
def UW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s0 : S) (lo hi : Nat) (dbg : Prop) (b : U64) :
    Prop :=
  CnW st H.tcbs H.omega H.frame s0 b ∨ (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b ∨
    (dbg ∧ (b = nwA st s0 ∨ ∃ t, H t = some .tcb ∧ b = dpA t))

/-- (gen 75) **`LiveAg` but the debug links**: every liveness word agrees but the TCBs' `DEBUG_PREV` words and
core 0's debug head; (gen 77) and the TCBs' affinity words agree (what MdbLiveD's `DbgS` reads besides the links). -/
structure LiveAgN (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  idle : L.idleW s' = L.idleW s
  st : ∀ t ∈ H.tcbs, L.mem s' (stA t) ≠ sched.TS_INACTIVE → L.mem s (stA t) ≠ sched.TS_INACTIVE
  tcb : ∀ t ∈ H.tcbs, L.mem s' (scA t) = L.mem s (scA t) ∧ L.mem s' (boundA t) = L.mem s (boundA t) ∧
    L.mem s' (yieldA t) = L.mem s (yieldA t) ∧ L.mem s' (tdA t) = L.mem s (tdA t) ∧
    L.mem s' (dnA t) = L.mem s (dnA t)
  sc : ∀ c ∈ H.scs, L.mem s' (scTcbA c) = L.mem s (scTcbA c) ∧ L.mem s' (scReplyA c) = L.mem s (scReplyA c) ∧
    L.mem s' (scNtfnA c) = L.mem s (scNtfnA c) ∧ L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c) ∧
    L.mem s' (maxA c) = L.mem s (maxA c)
  ep : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e)
  ntfn : ∀ n ∈ H.ntfns, L.mem s' (ntfnBtA n) = L.mem s (ntfnBtA n) ∧ L.mem s' (ntfnScA n) = L.mem s (ntfnScA n)
  reply : ∀ r ∈ H.replies, L.mem s' (rTcbA r) = L.mem s (rTcbA r) ∧ L.mem s' (rNextA r) = L.mem s (rNextA r) ∧
    L.mem s' (rPrevA r) = L.mem s (rPrevA r)
  dbgO : ∀ c ∈ Cs, c ≠ 0#u64 →
    L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)
  aff : ∀ t ∈ H.tcbs, L.mem s' (affA t) = L.mem s (affA t)

/-- (gen 75) `LiveAgN` with the debug links agreeing is `LiveAg`. -/
theorem LiveAg.ofN {H1 : Heap} {s s' : S} (h : LiveAgN st H1 Cs s s')
    (hdp : ∀ t ∈ H1.tcbs, L.mem s' (dpA t) = L.mem s (dpA t))
    (h0 : 0#u64 ∈ Cs → L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS) =
      L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS)) : LiveAg st H1 Cs s s' := by
  refine ⟨h.ksb, h.idle, h.st, fun t ht => ?_, h.sc, h.ep, h.ntfn, h.reply, fun c hc => ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5⟩ := h.tcb t ht
    exact ⟨e1, e2, e3, e4, e5, hdp t ht⟩
  · by_cases e : c = 0#u64
    · subst e; exact h0 hc
    · exact h.dbgO c hc e

set_option maxHeartbeats 2000000 in
/-- (gen 75) **The untyped decode's words keep every liveness word of a kept heap** (module docstring): from a `BXI`
state over `H`, for a heap `H1 ⊆ H` whose objects' words miss the hole, the hole off the nodes and the state block,
writes in `UW` keep `LiveAgN` over `H1`, and `LiveAg` when no debug word is written. -/
theorem LiveAgN.uw {Ac : Set U64} {H1 : Heap} {s0 s' : S} {lo hi : Nat} {dbg : Prop}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (hcur : L.mem s0 (stA (L.curW s0)) ≠ sched.TS_INACTIVE) (h0 : dbg → 0#u64 ∈ Cs)
    (hH1 : ∀ q k, H1 q = some k → H q = some k)
    (hoff : ∀ q k (K : U64), H1 q = some k → K.val < 2 ^ k.bits → ¬ (lo ≤ (wa q K).val ∧ (wa q K).val < hi))
    (hR : RegionOffNodes st Cs s0 lo hi) (hw : WritesIn st s0 s' (UW st H s0 lo hi dbg)) :
    LiveAgN st H1 Cs s0 s' ∧ (¬ dbg → (∀ t ∈ H1.tcbs, L.mem s' (dpA t) = L.mem s0 (dpA t)) ∧
      (0#u64 ∈ Cs → L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS) =
        L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS))) ∧
      (∀ t ∈ H1.tcbs, t ≠ L.curW s0 → L.mem s' (stA t) = L.mem s0 (stA t)) := by
  have hBk := hB.blk
  obtain ⟨-, wΩ, wnS⟩ := ks_work_units hBk
  obtain ⟨⟨Q, R, hQ⟩, -, hX, hSg, -⟩ := hB
  have hT := hQ.tcbs
  have hcT : L.curW s0 ∈ H.tcbs := hQ.curT
  have hN := hQ.nodes _ hQ.cur
  have hsa : (L.nodeAt s0 (L.cpu s0) layout.node.SCHED_ACTION).val = L.nodeBase s0 (L.cpu s0) + 16 := by
    rw [nodeAt_val hN (by rw [act_val]; omega), act_val]
  have hcv : (stA (L.curW s0)).val = (L.curW s0).val + 3328 := by
    rw [stA_eq, field_val (hT _ hcT) (by simp)]; simp
  have hct : (L.nodeA s0 layout.node.CUR_TIME).val = L.nodeBase s0 (L.cpu s0) + 48 := by
    unfold LawfulStore.nodeA; rw [nodeAt_val hN (by simp [layout.node.CUR_TIME])]; simp [layout.node.CUR_TIME]
  have hcn : (L.nodeA s0 layout.node.CONSUMED).val = L.nodeBase s0 (L.cpu s0) + 40 := by
    unfold LawfulStore.nodeA; rw [nodeAt_val hN (by simp [layout.node.CONSUMED])]; simp [layout.node.CONSUMED]
  have hwu : (wa (L.ksb s0) layout.ks.WORK_UNITS).val = (L.ksb s0).val + 40 := by
    rw [ks_val hQ (by simp [layout.ks.WORK_UNITS])]; simp [layout.ks.WORK_UNITS]
  have hdpv : ∀ t ∈ H.tcbs, (dpA t).val = t.val + 3584 := fun t ht => by
    unfold dpA; rw [field_val (hT t ht) (by simp)]; simp
  -- a kept TCB's field word
  have fld : ∀ y, H1 y = some .tcb → ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
      (y = L.curW s0 → K.val ≠ 3328) → (dbg → K.val ≠ 3584) → L.mem s' (wa y K) = L.mem s0 (wa y K) := by
    intro y hy1 K hK0 hK hK8 hne hd
    have hy : y ∈ H.tcbs := hH1 y _ hy1
    refine hw.mem_eq (field_aligned (hT y hy) hK hK8) fun hb => ?_
    rcases hb with ((hl | ⟨hm, -⟩) | e | e) | hl | (e | e | e) | ⟨hdb, e | ⟨t, ht, e⟩⟩
    · exact tlow_ne_field hT hy hK0 hK hl rfl
    · exact out_ne_field (hQ.omega _ hm) hy (hT y hy) hK rfl
    · rw [stA_eq] at e
      exact field_ne (hT y hy) (hT _ hcT) hK (by simp) (fun h h' => hne h (by simpa using h')) e
    · exact node_ne_field hN (by rw [act_val]; omega) hy (hT y hy) hK e.symm
    · exact hoff y .tcb K hy1 (lt_of_lt_of_le hK (by simp [HKind.bits])) hl
    · exact out_ne_field (hQ.omega _ wΩ) hy (hT y hy) hK (by rw [e])
    · exact node_ne_field hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) hy (hT y hy) hK e.symm
    · exact node_ne_field hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) hy (hT y hy) hK e.symm
    · exact node_ne_field (hQ.nodes _ (h0 hdb)) (by rw [debug_val]; omega) hy (hT y hy) hK e.symm
    · exact field_ne (hT y hy) (hT t ht) hK (K2 := 3584#u64) (by simp) (fun _ h' => hd hdb (by simpa using h')) e
  -- a frame word off the hole
  have sig : ∀ b ∈ H.frame, ¬ (lo ≤ b.val ∧ b.val < hi) → L.mem s' b = L.mem s0 b := by
    intro b hb hnh
    have ho := hQ.omega _ (hSg.sub b hb)
    refine hw.mem_eq ho.1 fun hb' => ?_
    rcases hb' with ((hl | ⟨-, hn⟩) | e | e) | hl | (e | e | e) | ⟨hdb, e | ⟨t, ht, e⟩⟩
    · exact tlow_ne_out hT ho hl
    · exact hn hb
    · exact out_ne_field (K := 3328#u64) ho hcT (hT _ hcT) (by simp) (by rw [e, stA_eq])
    · exact out_ne_node ho hQ.cur hN (by rw [act_val]; omega) (by rw [e])
    · exact hnh hl
    · exact wnS (e ▸ hb)
    · exact out_ne_node ho hQ.cur hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
        (by rw [e]; try rfl)
    · exact out_ne_node ho hQ.cur hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
        (by rw [e]; try rfl)
    · exact out_ne_node ho (h0 hdb) (hQ.nodes _ (h0 hdb)) (by rw [debug_val]; omega) (by rw [e]; try rfl)
    · exact out_ne_field (K := 3584#u64) ho ht (hT t ht) (by simp) (by rw [e]; try rfl)
  have sigO : ∀ q k (K : U64), H1 q = some k → K.val < 2 ^ k.bits → wa q K ∈ H.frame →
      L.mem s' (wa q K) = L.mem s0 (wa q K) := fun q k K hq hK hb => sig _ hb (hoff q k K hq hK)
  -- a node word
  have nod : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 40 → o.val ≠ 48 →
      (dbg → c = 0#u64 → o.val ≠ 88) → L.mem s' (L.nodeAt s0 c o) = L.mem s0 (L.nodeAt s0 c o) := by
    intro c hc o ho h8 h16 h40 h48 hd
    have hNc := hQ.nodes c hc
    have hv := nodeAt_val hNc ho
    refine hw.mem_eq (nodeAt_aligned hNc ho h8) fun hb => ?_
    rcases hb with ((hl | ⟨hm, -⟩) | e | e) | hl | (e | e | e) | ⟨hdb, e | ⟨t, ht, e⟩⟩
    · exact tlow_ne_node hT hNc ho hl rfl
    · exact out_ne_node (hQ.omega _ hm) hc hNc ho rfl
    · exact node_ne_field (K := 3328#u64) hNc ho hcT (hT _ hcT) (by simp) (by rw [← stA_eq]; exact e)
    · exact node_ne_node hNc hN ho (by rw [act_val]; omega) (fun _ => by rw [act_val]; exact h16)
        (congrArg UScalar.val e)
    · obtain ⟨g1, g2⟩ := hl
      rw [hv] at g1 g2
      rcases hR.1 c hc with g | g <;> omega
    · have h1 := congrArg UScalar.val e
      rw [hv, hwu] at h1
      simp only [LawfulStore.nodeBase] at h1
      omega
    · exact node_ne_node hNc hN ho (o' := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
        (fun _ => by have : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
                     omega) (congrArg UScalar.val e)
    · exact node_ne_node hNc hN ho (o' := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
        (fun _ => by have : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
                     omega) (congrArg UScalar.val e)
    · exact node_ne_node hNc (hQ.nodes _ (h0 hdb)) ho (by rw [debug_val]; omega)
        (fun e' => by rw [debug_val]; exact hd hdb e') (congrArg UScalar.val e)
    · exact node_ne_field hNc ho ht (hT t ht) (K := 3584#u64) (by simp) e
  -- an endpoint / notification state word
  obtain ⟨E, EQ, hE⟩ := hQ.eps
  have epw : ∀ e, (H1 e = some .ep ∨ H1 e = some .ntfn) → L.mem s' (epTSA e) = L.mem s0 (epTSA e) := by
    intro e he1
    have he : H e = some .ep ∨ H e = some .ntfn := he1.imp (hH1 e _) (hH1 e _)
    have heE : e ∈ E := (hE.2.2.2.2.2.2.2.1 e).2 he
    obtain ⟨hP, hon, -⟩ := hE.1 e heE
    have hv := epTSA_val hP
    have hal := hP.align
    have hnh : ¬ (lo ≤ (epTSA e).val ∧ (epTSA e).val < hi) := by
      rcases he1 with h | h
      · exact hoff e _ layout.ep.TAIL_STATE h (by simp [layout.ep.TAIL_STATE, HKind.bits])
      · exact hoff e _ layout.ep.TAIL_STATE h (by simp [layout.ep.TAIL_STATE, HKind.bits])
    refine hw.mem_eq (by unfold Aligned; rw [hv]; omega) fun hb => ?_
    rcases hb with ((⟨t, ht, K, hK, e'⟩ | ⟨hm, -⟩) | e' | e') | hl | (e' | e' | e') | ⟨hdb, e' | ⟨t, ht, e'⟩⟩
    · have h1 := congrArg UScalar.val e'
      rw [hv, field_val (hT t ht) (by omega)] at h1
      rcases hP.disj t ht with g | g <;> omega
    · rcases hE.2.2.1 e heE _ hm with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, hcv] at h1
      rcases hP.disj _ hcT with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, hsa] at h1
      rcases hon.1 _ hQ.cur with g | g <;> omega
    · exact hnh hl
    · have h1 := congrArg UScalar.val e'
      rw [hv, hwu] at h1
      rcases hon.2 with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, hct] at h1
      rcases hon.1 _ hQ.cur with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, hcn] at h1
      rcases hon.1 _ hQ.cur with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, nodeAt_val (hQ.nodes _ (h0 hdb)) (by rw [debug_val]; omega), debug_val] at h1
      rcases hon.1 _ (h0 hdb) with g | g <;> omega
    · have h1 := congrArg UScalar.val e'
      rw [hv, hdpv t ht] at h1
      rcases hP.disj t ht with g | g <;> omega
  have hO := hX.1
  have ek : L.ksb s' = L.ksb s0 := hw.1
  have ei : L.idleW s' = L.idleW s0 := by
    unfold LawfulStore.idleW
    rw [hw.2.1, nodeAt_of_ksb ek]
    exact nod _ hQ.cur _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega) (by rw [idle8]; omega)
      (by rw [idle8]; omega) (fun _ _ => by rw [idle8]; omega)
  have scb : ∀ c ∈ H1.scs, ∀ K : U64, K.val < 128 → K.val < 2 ^ (H.scBits c) ∧ c ∈ H.scs := by
    rintro c ⟨z, hz⟩ K hK
    have hc : c ∈ H.scs := ⟨z, hH1 c _ hz⟩
    have h7 := (hO.sc c hc).2
    exact ⟨lt_of_lt_of_le hK (le_trans (by norm_num : (128 : Nat) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) h7)), hc⟩
  have scz : ∀ c z, H1 c = some (.sc z) → H.scBits c = z := fun c z hz => by
    unfold Heap.scBits; rw [hH1 c _ hz]
  refine ⟨⟨ek, ei, fun t ht hs => ?_, fun t ht => ?_, fun c hc => ?_, epw,
    fun n hn => ⟨sigO n .ntfn layout.ntfn.BOUND_TCB hn (by simp [layout.ntfn.BOUND_TCB, HKind.bits])
        (hO.ntB n (hH1 n _ hn)).2,
      sigO n .ntfn layout.ntfn.SC hn (by simp [layout.ntfn.SC, HKind.bits]) (hO.ntW n (hH1 n _ hn))⟩,
    fun r hr => ⟨sigO r .reply layout.reply.TCB hr (by simp [layout.reply.TCB, HKind.bits]) (hO.tcbW (hH1 r _ hr)),
      sigO r .reply layout.reply.NEXT hr (by simp [layout.reply.NEXT, HKind.bits]) (hO.nextW (hH1 r _ hr)),
      sigO r .reply layout.reply.PREV hr (by simp [layout.reply.PREV, HKind.bits]) (hO.prevW (hH1 r _ hr))⟩,
    fun c hc hc0 => ?_, fun t ht => fld t ht 3520#u64 (by simp) (by simp) (by simp) (fun _ => by simp)
      (fun _ => by simp)⟩, fun hnd => ⟨fun t ht => fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp)
      (fun h => absurd h hnd), fun hc0 => ?_⟩, fun t ht e => by
        rw [stA_eq]
        exact fld t ht _ (by simp) (by simp) (by simp) (fun h => absurd h e) (fun _ => by simp)⟩
  · by_cases e : t = L.curW s0
    · subst e; exact hcur
    · rw [stA_eq] at hs ⊢
      rw [← fld t ht _ (by simp) (by simp) (by simp) (fun h => absurd h e) (fun _ => by simp)]
      exact hs
  · exact ⟨fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp),
      fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp),
      fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp),
      fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp),
      fld t ht _ (by simp) (by simp) (by simp) (fun _ => by simp) (fun _ => by simp)⟩
  · obtain ⟨z, hz⟩ := hc
    have hzb := scz c z hz
    have hk : ∀ K : U64, K.val < 128 → K.val < 2 ^ (HKind.sc z).bits := fun K hK => by
      have := (scb c ⟨z, hz⟩ K hK).1; rw [hzb] at this; exact this
    have hcH := (scb c ⟨z, hz⟩ 0#u64 (by simp)).2
    exact ⟨sigO c _ layout.sc.TCB hz (hk _ (by simp [layout.sc.TCB])) (hO.fixW c hcH).1,
      sigO c _ layout.sc.REPLY hz (hk _ (by simp [layout.sc.REPLY])) (hO.repW c hcH),
      sigO c _ layout.sc.NTFN hz (hk _ (by simp [layout.sc.NTFN])) (hO.snW c hcH),
      sigO c _ layout.sc.YIELD_FROM hz (hk _ (by simp [layout.sc.YIELD_FROM])) (hO.syW c hcH),
      sigO c _ layout.sc.REFILL_MAX hz (hk _ (by simp [layout.sc.REFILL_MAX])) (hO.mxW c hcH)⟩
  · rw [nodeAt_of_ksb ek]
    exact nod c hc _ (by rw [debug_val]; omega) (by rw [debug_val]) (by rw [debug_val]; omega)
      (by rw [debug_val]; omega) (by rw [debug_val]; omega) (fun _ e => absurd e hc0)
  · rw [nodeAt_of_ksb ek]
    exact nod _ hc0 _ (by rw [debug_val]; omega) (by rw [debug_val]) (by rw [debug_val]; omega)
      (by rw [debug_val]; omega) (by rw [debug_val]; omega) (fun h => absurd h hnd)

/-- **Writes in `CnW` from a `BXI` state keep every liveness word** (module docstring); (gen 75) `LiveAgN.uw` with an
empty hole and no debug word. -/
theorem LiveAg.cnW {Ac : Set U64} {s0 s' : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (hcur : L.mem s0 (stA (L.curW s0)) ≠ sched.TS_INACTIVE)
    (hw : WritesIn st s0 s' (CnW st H.tcbs H.omega H.frame s0)) : LiveAg st H Cs s0 s' := by
  obtain ⟨h1, h2, -⟩ := LiveAgN.uw (lo := 0) (hi := 0) (dbg := False) hB hcur (fun h => h.elim) (fun _ _ h => h)
    (fun _ _ _ _ _ h => by obtain ⟨-, h⟩ := h; omega) ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩
    (hw.mono fun b hb => Or.inl hb)
  exact LiveAg.ofN h1 (h2 id).1 (h2 id).2

/-- (gen 80) **Writes in `CnW` keep every thread blocked on reply** (the restart's `STATE` word is the current
thread's, not blocked on reply). -/
theorem BorK.cnW {Ac : Set U64} {s0 s' : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (hcur : L.mem s0 (stA (L.curW s0)) ≠ sched.TS_INACTIVE)
    (hcr : L.mem s0 (stA (L.curW s0)) ≠ sched.TS_BLOCKED_ON_REPLY)
    (hw : WritesIn st s0 s' (CnW st H.tcbs H.omega H.frame s0)) : BorK st H.tcbs s0 s' :=
  BorK.of_eq _ hcr (LiveAgN.uw (H1 := H) (lo := 0) (hi := 0) (dbg := False) hB hcur (fun h => h.elim)
    (fun _ _ h => h) (fun _ _ _ _ _ h => by obtain ⟨-, h⟩ := h; omega)
    ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩ (hw.mono fun b hb => Or.inl hb)).2.2

/-! ## `A64Layout` along cap maps and at boot -/

theorem A64Layout.of_ub {ia ie : Nat} {s s' : S} (h : A64Layout st H OS ia ie s) (hk : L.ksb s' = L.ksb s)
    (hi : L.idleW s' = L.idleW s) (hs : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s)))
    (hc : UBm st OS s s') : A64Layout st H OS ia ie s' where
  h0 := h.h0
  ksw := by rw [hk]; exact h.ksw
  idleIn := by rw [hi]; exact h.idleIn
  idleScIn := by rw [hs]; exact h.idleScIn
  idleOff u hu p b i hcu := by
    obtain ⟨y0, hy0, hb⟩ := hc u hu
    obtain ⟨i0, hc0, -⟩ := hb p b i hcu
    exact h.idleOff y0 hy0 p b i0 hc0
  ut0 u hu p b i hcu := by
    obtain ⟨y0, hy0, hb⟩ := hc u hu
    obtain ⟨i0, hc0, -⟩ := hb p b i hcu
    exact h.ut0 y0 hy0 p b i0 hc0
  kslo := by rw [hk]; exact h.kslo

/-- **Boot**: null `OS` slots, and (gen 93) no `OS` slot over a low state-block word. -/
theorem A64Layout.empty {ia ie : Nat} {s : S} (h0 : H 0#u64 = none) (hks : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hi : ia ≤ (L.idleW s).val ∧ (L.idleW s).val < ie)
    (hsi : ia ≤ (L.mem s (scA (L.idleW s))).val ∧ (L.mem s (scA (L.idleW s))).val < ie)
    (hn : ∀ x ∈ OS, capA st s x = .Null)
    (hlo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (core.num.U64.wrapping_add (L.ksb s) o).val ∧ (core.num.U64.wrapping_add (L.ksb s) o).val < y.val + 32)) :
    A64Layout st H OS ia ie s :=
  ⟨h0, hks, hi, hsi, fun u hu p b i hc => (by rw [hn u hu] at hc; cases hc),
    fun u hu p b i hc => (by rw [hn u hu] at hc; cases hc), hlo⟩

/-- (gen 101) **The idle thread's `SC` word across a `LiveAg` step** (the idle thread a heap TCB). -/
theorem LiveAg.idleSc {s s' : S} (g : LiveAg st H Cs s s') (hi : L.idleW s ∈ H.tcbs) :
    L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s)) := by
  rw [g.idle]; exact (g.tcb _ hi).1

/-- (gen 101) **The idle thread's `SC` word kept or cleared, and non-null after** (`BoundInv.idle`): kept. -/
theorem idleSc_of_or {s s' : S} (hi : L.idleW s' = L.idleW s)
    (k : L.mem s' (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∨ L.mem s' (scA (L.idleW s)) = 0#u64)
    (h0 : L.mem s' (scA (L.idleW s')) ≠ 0#u64) : L.mem s' (scA (L.idleW s')) = L.mem s (scA (L.idleW s)) := by
  rw [hi] at h0 ⊢
  exact k.resolve_right h0

/-! ## The CNode decode -/

section cn
variable {A : Type _} {ar : machine.Arch A}

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `LiveNamed ∧ ValidReplies ∧ A64Layout`**
(module docstring). -/
theorem cnode.decode.cnode_live {Ac : Set U64} {ia ie : Nat} (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) {s : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hcur : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hcr : L.mem s (stA (L.curW s)) ≠ sched.TS_BLOCKED_ON_REPLY)
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hm : MdbST st OS s)
    (LN : LiveNamed st H Cs OS ia ie s) (VR : ValidReplies st H s) (LY : A64Layout st H OS ia ie s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ =>
      LiveNamed st H Cs OS ia ie s' ∧ ValidReplies st H s' ∧ A64Layout st H OS ia ie s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hB.1
  refine WP.spec_mono (WP.spec_and (cnode.decode.cnode_cn hO hW q hT hm a hl c hc hx)
    (cnode.decode.cnode_ubm hO hW q hT hm a hl c hc hx)) ?_
  rintro ⟨_, _, _⟩ ⟨⟨hk, hw⟩, hu, -⟩
  have g := LiveAg.cnW (Cs := Cs) hB hcur hw
  exact ⟨LN.ag g hk, VR.ag g hB.2.2.1.2.1 (BorK.cnW hB hcur hcr hw), LY.of_ub g.ksb g.idle (g.idleSc q.idleT) hu⟩

/-- (gen 102) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps MdbIdP's `IdP` at every `OS`
slot** (`cnode_ciA` at `IdP.al`; the idle word and its `SC` field kept, `LiveAg.cnW`). -/
theorem cnode.decode.cnode_idc {Ac : Set U64} (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {s : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hcur : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hm : MdbST st OS s)
    (hI : CapInv st (IdP (L.idleW s) (L.mem s (scA (L.idleW s)))) OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ =>
      CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hB.1
  refine WP.spec_mono (WP.spec_and (cnode.decode.cnode_cn hO hW q hT hm a hl c hc hx)
    (cnode.decode.cnode_ciA (fun ha hf h => IdP.al ha hf h) hO hW q hT hm hI a hl c hc hx)) ?_
  rintro ⟨_, _, _⟩ ⟨⟨-, hw⟩, hci⟩
  have g := LiveAg.cnW (Cs := Cs) hB hcur hw
  exact hci.idleMv g.idle (g.idleSc q.idleT)

/-- (gen 104) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps MdbCtOff's `CtOff` at the state
block's base** (`cnode_ciA` at `CtOffP.al`; the base kept, `cnode_cn`'s `WritesIn`). -/
theorem cnode.decode.cnode_ct (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hm : MdbST st OS s) (hC : CtOff st (L.ksb s) OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => CtOff st (L.ksb s') OS s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (cnode.decode.cnode_cn hO hW q hT hm a hl c hc hx)
    (cnode.decode.cnode_ciA (fun ha hf h => CtOffP.al ha hf h) hO hW q hT hm hC a hl c hc hx)) ?_
  rintro ⟨_, _, _⟩ ⟨⟨-, hw⟩, hci⟩
  exact CtOff.ks hw.1 hci

/-- (gen 108) **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps MdbFrOff's `FrOff` at the state
block's base** (`cnode_ciA` at `FrOffP.al`; the base kept, `cnode_cn`'s `WritesIn`). -/
theorem cnode.decode.cnode_fo (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hm : MdbST st OS s) (hC : FrOff st Cs OS (L.ksb s) s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => FrOff st Cs OS (L.ksb s') s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (cnode.decode.cnode_cn hO hW q hT hm a hl c hc hx)
    (cnode.decode.cnode_ciA (fun ha hf h => FrOffP.al ha hf h) hO hW q hT hm hC a hl c hc hx)) ?_
  rintro ⟨_, _, _⟩ ⟨⟨-, hw⟩, hci⟩
  exact FrOff.ks hw.1 hci

end cn

/-! ## The syscall-level bundle -/

/-- **The syscall-level bundle with liveness**: `SysZ`, `LiveNamed`, `ValidReplies`, `A64Layout` over the same heap,
slot set and idle area; (gen 99, Architect ruling of 2026-11-29 02:27Z item 2) MdbBufH's `CnOmega` and `BufHold`. -/
structure SysL (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s : S) :
    Prop where
  sys : SysZ st H Cs OS s
  ln : LiveNamed st H Cs OS ia ie s
  vr : ValidReplies st H s
  ly : A64Layout st H OS ia ie s
  /-- (gen 99) Every CNode cap names a CNode object, every `Zombie`'s base an `Ω` word or a TCB (MdbBufH). -/
  cn : CnOmega st H OS s
  /-- (gen 99) Every IPC-buffer slot holds `Null` or a non-device frame (MdbBufH). -/
  bh : BufHold st H OS s
  /-- (gen 102) No cap to the idle thread or the idle SC, no `IoPort` cap (MdbIdP). -/
  ci : CapInv st (IdP (L.idleW s) (L.mem s (scA (L.idleW s)))) OS s
  /-- (gen 103) Every SC cap names a non-null SC of the heap (MdbScP). -/
  sc : CapInv st (ScCapP H.scs) OS s
  /-- (gen 104) Every CNode cap's slots and every `Zombie`'s first `n` slots are off the IRQ node (MdbCtOff). -/
  ct : CtOff st (L.ksb s) OS s
  /-- (gen 108) Every non-device frame cap's object is off the `OS` slots, the state block and the nodes (MdbFrOff). -/
  fo : FrOff st Cs OS (L.ksb s) s
  /-- (gen 111) Every TCB's `SLOT_EPT` (slot 5) holds `Null` or an `Ept` cap (MdbEptS). -/
  ep : EptSlot st H OS s
  /-- (gen 112) Every TCB's `IPC_BUFFER` word (offset 3512) is 1024-aligned (MdbIpcAl). -/
  ipc : IpcAl st H s

section cn2
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 112) A `CnW` step keeps every `IPC_BUFFER` word (cap-slot words, the current thread's `STATE`, a node word). -/
theorem IbK.of_cnW {T Ω : Set U64} {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s s' : S}
    (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) (w : WritesIn st s s' (CnW st T Ω Sg s)) : IbK st T s s' :=
  IbK.of_w q.tcbs w fun y hy hb => by
    rcases hb with hc | e | e
    · exact ib_not_cw q hy hc
    · rw [stA_eq] at e; exact ib_ne_fld q hy q.curT (by simp) (by simp) e
    · exact ib_ne_node q hy q.cur (by rw [act_val]; omega) e

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation` keep `SysL`**, over the decode's entry
record `DecPre` and the invoked CNode slot's placement `SysPlace`. -/
theorem syscall.decode_invocation.cnode_sysL {U Ac : Set U64} {ia ie : Nat} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have hh : Held st OS s cap := ⟨slot, P.src, okinj ((capA_eq s slot).symm.trans hcap)⟩
  refine syscall.decode_invocation.cnodeG B a len slot cap blk call don fp buf extra hf ?_
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (cnode.decode.cnode_sysZ P.heap P.os P.win q P.ty B.sys a hl cap hc hh P.ext)
    (cnode.decode.cnode_live P.os P.win D.bxi (runnable_ne_inactive D.run) (runnable_ne_reply D.run) P.ty B.sys.stz.1.1 B.ln B.vr B.ly a hl
      cap hc P.ext)) (WP.spec_and (cnode.decode.cnode_buf P.heap P.os P.win q P.ty B.sys.stz.1.1 (BufInv.of B.cn B.bh) a
        hl cap hc hh P.ext) (cnode.decode.cnode_idc P.os P.win D.bxi (runnable_ne_inactive D.run) P.ty B.sys.stz.1.1
        B.ci a hl cap hc P.ext)))
    (WP.spec_and (cnode.decode.cnode_ciA (fun ha hf h => ScCapP.al ha hf h) P.os P.win q P.ty B.sys.stz.1.1 B.sc a hl
      cap hc P.ext) (WP.spec_and (cnode.decode.cnode_ct P.os P.win q P.ty B.sys.stz.1.1 B.ct a hl cap hc P.ext)
        (WP.spec_and (cnode.decode.cnode_fo P.os P.win q P.ty B.sys.stz.1.1 B.fo a hl cap hc P.ext)
          (WP.spec_and (cnode.decode.cnode_ept P.heap P.os P.win q P.ty B.sys.stz.1.1 B.cn B.ep a hl cap hc hh P.ext)
            (cnode.decode.cnode_cn P.os P.win q P.ty B.sys.stz.1.1 a hl cap hc P.ext)))))) ?_
  rintro ⟨_, _, _⟩ ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, h7, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5.cn, h5.bh, h6, h7, h8, h9, h10, B.ipc.keep (IbK.of_cnW q h11.2)⟩

end cn2

end ST
end R
end W7

end

end Fl4ProofsA64.P1
