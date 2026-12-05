/-
P3 (aarch64, A64-P3 Stage-3 D8/D1): **the record clauses added in one batch to `JStage3A`** (`P3/Stage3A`), with
their step-keeping lemmas. A leaf module upstream of the record.

* **[J] `IdleAllA`** (J13; the Untyped line's `P3/UtIdleAllA`, structure unchanged): every core's idle thread and idle
  SC lie in the idle area.
* **[J] `IpcHeapCovA`** (delete-hooks contract §3, N1): the converse of `UtIpcHeapA`.
* **[J] `ZombieTcbNoVcpuA`** (§3, N2): a TCB under a TCB zombie has no VCPU.
* **[J] `ZombieTcbTA`**: every `OS` TCB zombie's base is a heap TCB (the TCB arm of A64 P1's `DelInvP1`). It is what
  keeps `ZombieTcbNoVcpuA` across a step: `CnOmega` only places the base in `Ω` or the TCBs.
* **[J] `BufOffA`**: the tracked IPC-buffer words are off the `OS` slots, the VSpace relation's words, the table pages
  and the VCPU words; and (record edit #8b-C2, 12′) each tracked buffer is pinned (**`BufPinA`**) inside the non-device
  Frame cap of a live TCB's `SLOT_BUFFER` slot, so the tracked words are frame words (`BufOffA.frameWordsA`,
  `BufOffA.ubA`).
* `SchedPageA` moved here from `P3/Stage3J7A` (unchanged).

The other new fields reuse `FrBaseApartA` / `FinCovA` (`P3/CnodeFinalA`) and `DevFrDisjA` (`P3/DevFrDisjA`).
-/
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P3.DevFrDisjA
import Fl4ProofsA64.P3.JointA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P1.QueueVcTy
import Fl4ProofsA64.P1.RunVcpu
import Fl4ProofsA64.P1.MdbFrK
import Fl4ProofsA64.P1.MdbFrUb

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- The pages whose words the scheduler frames need off the scheduler write set. -/
def SchedPageA (Z : XSetsA) (OS : Set U64) (s : S) (p : U64) : Prop :=
  p ∈ Z.Pp ∨ p ∈ Z.S1 ∨ p ∈ Z.T2 ∨ p ∈ Z.X ∨ (∃ r ∈ Z.X, p = wa r 4096#u64) ∨ p ∈ Z.Y ∨
    (∃ y ∈ Z.Y, p = wa y 4096#u64) ∨
    ∃ u ∈ OS, (∃ m a v, capA st s u = .PageTable p m a v) ∨ (∃ m a, capA st s u = .Pml4 p m a) ∨
      (∃ a v, capA st s u = .Ept p 0#u64 false a v) ∨
      (∃ q a v, capA st s u = .Ept q 0#u64 false a v ∧ p = wa q 4096#u64) ∨
      ∃ y a, capA st s u = .HighVSpace y false a ∧ p = wa y 4096#u64

variable (st) in
/-- **The pin of a tracked buffer** (12′): the 128 words of the 1 KiB buffer at `b` are aligned words of the
non-device Frame cap in the `SLOT_BUFFER` slot of a TCB of `T`. -/
def BufPinA (T OS : Set U64) (s : S) (b : U64) : Prop :=
  ∃ t ∈ T, sbWordA t ∈ OS ∧ ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ∀ k : U64, k.val < 128 → Aligned (bufW b k) ∧ ptr.val ≤ (bufW b k).val ∧ (bufW b k).val < ptr.val + 2 ^ bits.val

/-- `BufPinA` along a step keeping each pinning slot's frame (its pointer and size; rights and mapping may change). -/
theorem BufPinA.keepF {T T' OS OS' : Set U64} {s s' : S} {b : U64} (h : BufPinA st T OS s b)
    (hk : ∀ t ∈ T, sbWordA t ∈ OS → ∀ ptr size rights x1 x2 x3 x4,
      capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 →
      t ∈ T' ∧ sbWordA t ∈ OS' ∧
        ∃ r y1 y2 y3 y4, capA st s' (sbWordA t) = .Frame ptr size r false y1 y2 y3 y4) :
    BufPinA st T' OS' s' b := by
  obtain ⟨t, ht, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := h
  obtain ⟨ht', hO', r, y1, y2, y3, y4, hc'⟩ := hk t ht hO ptr size rights x1 x2 x3 x4 hc
  exact ⟨t, ht', hO', ptr, size, r, y1, y2, y3, y4, bits, hc', hs, hw⟩

/-- `BufPinA` along a step keeping every pinning slot's cap. -/
theorem BufPinA.keepC {T T' OS OS' : Set U64} {s s' : S} {b : U64} (h : BufPinA st T OS s b)
    (eT : T' = T) (eO : OS' = OS) (hc : ∀ t ∈ T, sbWordA t ∈ OS → capA st s' (sbWordA t) = capA st s (sbWordA t)) :
    BufPinA st T' OS' s' b :=
  h.keepF fun t ht hO _ _ _ _ _ _ _ e => ⟨eT ▸ ht, eO ▸ hO, _, _, _, _, _, (hc t ht hO).trans e⟩

/-- The 128 words of a pinned buffer lie in every `Ub` bounding the live frames. -/
theorem BufPinA.ubA {T OS Ub : Set U64} {s : S} {b : U64} (h : BufPinA st T OS s b)
    (hF : Fl4ProofsA64.P1.W7.R.ST.FrUb st Ub OS s) {k : U64} (hk : k.val < 128) : bufW b k ∈ Ub := by
  obtain ⟨t, -, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := h
  obtain ⟨al, h1, h2⟩ := hw k hk
  exact hF _ hO ptr size rights x1 x2 x3 x4 hc bits hs _ al h1 h2

variable (st) in
/-- **[J]** The buffer words' placement (module docstring). -/
structure BufOffA (Z : XSetsA) (OS : Set U64) (s : S) (Bf : Set (U64 × Fl4SpecA64.Word)) : Prop where
  os : ∀ b, BufW Bf b → ¬ InOS OS b
  vs : ∀ b, BufW Bf b → ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b
  page : ∀ b, BufW Bf b → ∀ p, SchedPageA st Z OS s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b ≠ wa p o
  vcw : ∀ b, BufW Bf b → ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → b ≠ wa v o
  /-- (record edit #8b-C2, 12′) Every tracked buffer is pinned in a live TCB's `SLOT_BUFFER` frame. -/
  pin : ∀ bp ∈ Bf, BufPinA st Z.T OS s bp.1

/-- (12′) **The tracked buffer words are frame words of `OS`.** -/
theorem BufOffA.frameWordsA {Z : XSetsA} {OS : Set U64} {s : S} {Bf : Set (U64 × Fl4SpecA64.Word)}
    (B : BufOffA st Z OS s Bf) {b : U64} (hb : BufW Bf b) :
    b ∈ Fl4ProofsA64.P1.W7.R.ST.FrameWords st OS s := by
  obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
  obtain ⟨t, -, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := B.pin bp hbp
  obtain ⟨al, h1, h2⟩ := hw k hk
  exact ⟨al, _, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, h1, h2⟩

/-- (12′) **The tracked buffer words are in every user-frame set `Ub` bounding the live frames.** -/
theorem BufOffA.ubA {Z : XSetsA} {OS Ub : Set U64} {s : S} {Bf : Set (U64 × Fl4SpecA64.Word)}
    (B : BufOffA st Z OS s Bf) (hF : Fl4ProofsA64.P1.W7.R.ST.FrUb st Ub OS s) {b : U64} (hb : BufW Bf b) :
    b ∈ Ub := by
  obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
  exact (B.pin bp hbp).ubA hF hk

variable (st) in
/-- **[J] J13** (module docstring). -/
structure IdleAllA (ia ie : Nat) (Cs : Set U64) (m : Fl4SpecA64.McState) (s : S) : Prop where
  tcb : ∀ c ∈ Cs, ia ≤ (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)).val ∧
    (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)).val < ie
  sc : ∀ c ∈ Cs, ia ≤ (L.mem s (L.nodeAt s c layout.node.IDLE_SC)).val ∧
    (L.mem s (L.nodeAt s c layout.node.IDLE_SC)).val < ie
  spec : ∀ c < Fl4SpecA64.fl4A64Platform.numNodes,
    ∃ t : U64, m.idleThreadOf c = specPtr t ∧ ia ≤ t.val ∧ t.val < ie

/-- **[J] N1** (module docstring). -/
structure IpcHeapCovA (H : Heap) (N E Rp : Set U64) : Prop where
  ntfn : ∀ p, H p = some .ntfn → p ∈ N
  ep : ∀ p, H p = some .ep → p ∈ E
  reply : ∀ p, H p = some .reply → p ∈ Rp

/-- **The heap object a pointing cap names**: an Endpoint, Notification, Reply or SchedContext cap points at a heap
object of that kind (Thread: `CapValidA`; IrqHandler: `HandlersActiveA`; Vcpu: J7's `S1aArmCol.vh`). -/
def CapKindA (H : Heap) (c : capability.Cap) : Prop :=
  (∀ p b x y z w, c = .Endpoint p b x y z w → H p = some .ep) ∧
  (∀ p b x y, c = .Notification p b x y → H p = some .ntfn) ∧
  (∀ p g, c = .Reply p g → H p = some .reply) ∧
  (∀ p sz, c = .SchedContext p sz → H p = some (.sc sz.val)) ∧
  (∀ cpu, c = .SchedControl cpu → cpu.val < Fl4SpecA64.fl4A64Platform.numNodes)

variable (st) in
/-- **[J] cap typing** (Architect 17:31Z): every `OS` cap satisfies `CapKindA`. -/
def CapTyA (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, CapKindA H (capA st s u)

variable (st) in
/-- **[J] The VCPU binding words** (record edit #3, Architect 19:30Z; A64 P1's `VcTy.bnd` and `VcObj`'s
`RUN_CALLER` clause): a TCB's VCPU word (`t + 3664`) is `0` or a VCPU of `V`; a VCPU's `RUN_CALLER` word (`v + 24`)
is `0` or a TCB of `T`. -/
structure VcRunA (T V : Set U64) (s : S) : Prop where
  tcb : ∀ t ∈ T, L.mem s (wa t 3664#u64) = 0#u64 ∨ L.mem s (wa t 3664#u64) ∈ V
  vcpu : ∀ v ∈ V, L.mem s (wa v 24#u64) = 0#u64 ∨ L.mem s (wa v 24#u64) ∈ T
  /-- (record edit #5) A VCPU's `TCB` word (`v + 0`) is null or a TCB. -/
  vtcb : ∀ v ∈ V, L.mem s v = 0#u64 ∨ L.mem s v ∈ T
  /-- (record edit #5) A TCB's `RUN_VCPU` word is null or a VCPU. -/
  run : ∀ t ∈ T, L.mem s (runVcpuA t) = 0#u64 ∨ L.mem s (runVcpuA t) ∈ V
  /-- (record edit #8b-C, item 18, `bind_run_disj`) A TCB bound to a VCPU (`+3664`) is not running one. -/
  disj : ∀ t ∈ T, L.mem s (wa t 3664#u64) ≠ 0#u64 → L.mem s (runVcpuA t) = 0#u64

variable (st) in
/-- **[J] N2** (module docstring). -/
def ZombieTcbNoVcpuA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p n, capA st s u = .Zombie p capability.ZOMBIE_TCB n → L.mem s (wa p 3664#u64) = 0#u64

variable (st) in
/-- **[J]** (module docstring) Every `OS` TCB zombie's base is a heap TCB. -/
def ZombieTcbTA (H : Heap) (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p n, capA st s u = .Zombie p capability.ZOMBIE_TCB n → p ∈ H.tcbs

variable (st) in
/-- **[J] D1b-4**: device untyped regions are apart from the record (x86 `DevApart` / `DevSep`). It is stated here,
not in `P3/Stage3D1bA`: `JointObjectA` is downstream of that module. -/
structure DevUtOffA (Z : XSetsA) (H : Heap) (OS : Set U64) (ia ie : Nat) (s : S) : Prop where
  obj : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ∀ p bytes, JointObjectA Z H p bytes →
    p.val + bytes ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val
  ks : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true →
    RegionOffNodes st Z.Cs s q.val (q.val + 2 ^ b.val)
  idle : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ie ≤ q.val ∨ q.val + 2 ^ b.val ≤ ia
  sep : ∀ u ∈ OS, ∀ q b fi, capA st s u = .Untyped q b fi true → ∀ v ∈ OS, ∀ q' b' fi',
    capA st s v = .Untyped q' b' fi' false → q'.val + 2 ^ b'.val ≤ q.val ∨ q.val + 2 ^ b.val ≤ q'.val

/-! ## Keeping the clauses across a step -/

variable {s s' : S} {OS : Set U64}

theorem FrBaseApartA.keepA (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (h : FrBaseApartA st OS s) :
    FrBaseApartA st OS s' := fun y hy z hz fy kz => by
  rw [capE y hy] at fy
  rw [capE z hz] at kz
  rw [capE y hy, capE z hz]
  exact h y hy z hz fy kz

variable (st) in
/-- **[J] (record edit #6, item 12) `UserFrSpecA`**, the non-device twin of `DevFrDisjA`: every `OS` non-device frame
cap's page is a spec non-device data page of the cap's size. -/
def UserFrSpecA (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ y ∈ OS, ∀ p size rights mapped ept asid va,
    capA st s y = .Frame p size rights false mapped ept asid va →
      σ.kheap (specPtr p) = some (.archObj (.dataPage false (frameSizeOfA size)))

theorem UserFrSpecA.keepA {σ σ' : Fl4SpecA64.State Unit} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : UserFrSpecA st OS s σ) : UserFrSpecA st OS s' σ' := fun y hy p size rights mapped ept asid va hc =>
  dp _ _ _ (h y hy p size rights mapped ept asid va ((capE y hy).symm.trans hc))

variable (st) in
/-- **[J] (frth, Architect 21:53Z) `FrThA`**: every live non-device Frame cap of `OS` names an `other` object of the
typed heap `th` of its full size `2 ^ bits` (`size.bits = ok bits`; A64 frame types 7 / 9 / 10). -/
def FrThA (th : TypedHeapA) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p size rights x1 x2 x3 x4 bits,
    capA st s y = .Frame p size rights false x1 x2 x3 x4 → size.bits = ok bits →
      th p = some (.other (2 ^ bits.val))

/-- A frame cap after was a frame cap of the same page and size before (any other fields): `FrThA` is kept when the
typed heap keeps the `other` objects. -/
theorem FrThA.ofSrc {th th' : TypedHeapA} {s' : S}
    (src : ∀ y ∈ OS, ∀ p size rights x1 x2 x3 x4, capA st s' y = .Frame p size rights false x1 x2 x3 x4 →
      ∃ z ∈ OS, ∃ r0 a b c d, capA st s z = .Frame p size r0 false a b c d)
    (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z))
    (h : FrThA st th OS s) : FrThA st th' OS s' := fun y hy p size rights x1 x2 x3 x4 bits hc hb => by
  obtain ⟨z, hz, r0, a, b, c, d, e⟩ := src y hy p size rights x1 x2 x3 x4 hc
  exact thE _ _ (h z hz p size r0 a b c d bits e hb)

theorem FrThA.keepA {th th' : TypedHeapA} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z))
    (h : FrThA st th OS s) : FrThA st th' OS s' :=
  FrThA.ofSrc (fun y hy p size rights x1 x2 x3 x4 hc => ⟨y, hy, rights, x1, x2, x3, x4, (capE y hy).symm.trans hc⟩) thE h

theorem DevFrDisjA.keepA {H : Heap} {σ σ' : Fl4SpecA64.State Unit} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : DevFrDisjA st H OS s σ) : DevFrDisjA st H OS s' σ' := by
  intro y hy p size rights mapped ept asid va hc k hk
  obtain ⟨h1, dev, pg, h2⟩ := h y hy p size rights mapped ept asid va ((capE y hy).symm.trans hc) k hk
  exact ⟨h1, dev, pg, dp _ _ _ h2⟩

theorem FinCovA.keepA {th : TypedHeapA} {σ σ' : Fl4SpecA64.State Unit}
    (cn : ∀ q r cs, σ'.kheap q = some (.cnode r cs) → σ.kheap q = some (.cnode r cs))
    (tc : ∀ q x, σ'.kheap q = some (.tcb x) → ∃ y, σ.kheap q = some (.tcb y))
    (h : FinCovA th σ) : FinCovA th σ' :=
  ⟨fun q r cs hk w => h.cnode q r cs (cn q r cs hk) w, fun q x hk => let ⟨y, hy⟩ := tc q x hk; h.tcb q y hy⟩

theorem IdleAllA.keepA {ia ie : Nat} {Cs : Set U64} {m : Fl4SpecA64.McState}
    (t : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD))
    (k : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC))
    (h : IdleAllA st ia ie Cs m s) : IdleAllA st ia ie Cs m s' :=
  ⟨fun c hc => by rw [t c hc]; exact h.tcb c hc, fun c hc => by rw [k c hc]; exact h.sc c hc, h.spec⟩

theorem DevUtOffA.keepA {Z Z' : XSetsA} {H : Heap} {ia ie : Nat} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (hk : L.ksb s' = L.ksb s) (eJ : ∀ p bytes, JointObjectA Z' H p bytes → JointObjectA Z H p bytes)
    (eC : Z'.Cs = Z.Cs) (h : DevUtOffA st Z H OS ia ie s) : DevUtOffA st Z' H OS ia ie s' := by
  refine ⟨fun u hu q b fi hc p bytes hj => h.obj u hu q b fi ((capE u hu).symm.trans hc) p bytes (eJ p bytes hj),
    fun u hu q b fi hc => ?_, fun u hu q b fi hc => h.idle u hu q b fi ((capE u hu).symm.trans hc),
    fun u hu q b fi hc v hv q' b' fi' hc' =>
      h.sep u hu q b fi ((capE u hu).symm.trans hc) v hv q' b' fi' ((capE v hv).symm.trans hc')⟩
  have hnb : ∀ c, L.nodeBase s' c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, hk]
  have r := h.ks u hu q b fi ((capE u hu).symm.trans hc)
  unfold RegionOffNodes at r ⊢
  rw [eC, hk]
  exact ⟨fun c hcs => by rw [hnb c]; exact r.1 c hcs, r.2⟩

theorem ZombieTcbTA.keepA {H : Heap} (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (h : ZombieTcbTA st H OS s) :
    ZombieTcbTA st H OS s' := fun u hu p n hc => h u hu p n ((capE u hu).symm.trans hc)

theorem ZombieTcbNoVcpuA.keepA {H : Heap} (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (hT : ZombieTcbTA st H OS s) (w : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (h : ZombieTcbNoVcpuA st OS s) : ZombieTcbNoVcpuA st OS s' := fun u hu p n hc => by
  have hc0 := (capE u hu).symm.trans hc
  rw [w p (hT u hu p n hc0)]
  exact h u hu p n hc0

theorem BufOffA.keepA {Z Z' : XSetsA} {Bf : Set (U64 × Fl4SpecA64.Word)} (hk : L.ksb s' = L.ksb s)
    (e1 : Z'.Pp = Z.Pp) (e2 : Z'.S1 = Z.S1) (e3 : Z'.T2 = Z.T2) (e4 : Z'.X = Z.X) (e5 : Z'.Y = Z.Y) (e6 : Z'.V = Z.V)
    (e7 : Z'.T = Z.T) (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (h : BufOffA st Z OS s Bf) :
    BufOffA st Z' OS s' Bf := by
  refine ⟨h.os, fun b hb => by rw [e1, e2, e5, hk]; exact h.vs b hb, fun b hb p hp => ?_,
    fun b hb => by rw [e6]; exact h.vcw b hb,
    fun bp hbp => (h.pin bp hbp).keepC e7 rfl fun _ _ hO => capE _ hO⟩
  refine h.page b hb p ?_
  unfold SchedPageA at hp ⊢
  rw [e1, e2, e3, e4, e5] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
  · rw [capE u hu] at hp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hp⟩))))))

/-- `CapTyA` across a step keeping every `OS` cap. -/
theorem CapTyA.keepA {H : Heap} (h : CapTyA st H OS s) (e : ∀ u ∈ OS, capA st s' u = capA st s u) :
    CapTyA st H OS s' := fun u hu => by rw [e u hu]; exact h u hu

/-- `VcRunA` across a step keeping the TCBs' VCPU words and the VCPUs' `RUN_CALLER` words. -/
theorem VcRunA.keepA {T V : Set U64} (h : VcRunA st T V s)
    (ht : ∀ t ∈ T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hv : ∀ v ∈ V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64))
    (hv0 : ∀ v ∈ V, L.mem s' v = L.mem s v)
    (hr : ∀ t ∈ T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)) : VcRunA st T V s' :=
  ⟨fun t h1 => by rw [ht t h1]; exact h.tcb t h1, fun v h1 => by rw [hv v h1]; exact h.vcpu v h1,
    fun v h1 => by rw [hv0 v h1]; exact h.vtcb v h1, fun t h1 => by rw [hr t h1]; exact h.run t h1,
    fun t h1 h0 => by rw [ht t h1] at h0; rw [hr t h1]; exact h.disj t h1 h0⟩

variable (st) in
/-- **[J] TCB → VCPU symmetry** (record edit #4, Architect 20:21Z): a TCB's VCPU names it back (word `0`). -/
def VcSym1A (T : Set U64) (s : S) : Prop :=
  ∀ t ∈ T, L.mem s (wa t 3664#u64) ≠ 0#u64 → L.mem s (L.mem s (wa t 3664#u64)) = t

variable (st) in
/-- **[J] VCPU → TCB symmetry** (record edit #4): a VCPU's `RUN_CALLER` thread `c` has it as its `RUN_VCPU`. -/
def VcSym2A (V : Set U64) (s : S) : Prop :=
  ∀ v ∈ V, L.mem s (wa v 24#u64) ≠ 0#u64 → L.mem s (runVcpuA (L.mem s (wa v 24#u64))) = v

theorem wa_zeroVcA (v : U64) : wa v 0#u64 = v := by
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]

theorem VcSym1A.keepA {T V : Set U64} (h : VcSym1A st T s) (r : VcRunA st T V s)
    (ht : ∀ t ∈ T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hv : ∀ v ∈ V, L.mem s' v = L.mem s v) : VcSym1A st T s' := fun t h1 h0 => by
  rw [ht t h1] at h0 ⊢
  rcases r.tcb t h1 with e | e
  · exact absurd e h0
  · rw [hv _ e]; exact h t h1 h0

theorem VcSym2A.keepA {T V : Set U64} (h : VcSym2A st V s) (r : VcRunA st T V s)
    (hv : ∀ v ∈ V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64))
    (hc : ∀ t ∈ T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)) : VcSym2A st V s' := fun v h1 h0 => by
  rw [hv v h1] at h0 ⊢
  rcases r.vcpu v h1 with e | e
  · exact absurd e h0
  · rw [hc _ e]; exact h v h1 h0

/-- **[J] blocked ⇒ queued** (record edit #4): a TCB of `T` blocked on an endpoint is in that endpoint's queue (and its
block word names an endpoint of `E`); likewise for notifications (`N`). The converse of `EpStateRel` / `NtfnStateRel`'s
queue membership. -/
structure BlkQueuedA (T E N : Set U64) (m : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop where
  ep : ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∀ e, Fl4SpecA64.epBlocked x.tcbState = some e →
    m (Notif.tBlockA t) ∈ E ∧ ∃ y, σ.kheap e = some (.endpoint y) ∧ specPtr t ∈ y.epQueue
  ntfn : ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∀ p, x.tcbState = .blockedOnNotification p →
    m (Notif.tBlockA t) ∈ N ∧
      ∃ y q, σ.kheap p = some (.notification y) ∧ y.ntfnObj = .waitingNtfn q ∧ specPtr t ∈ q

/-- `BlkQueuedA` across a step keeping the block words, the endpoint and notification objects and every TCB's state
(or writing `Restart`). -/
theorem BlkQueuedA.keepA {T E N : Set U64} {m m' : U64 → U64} {σ σ' : Fl4SpecA64.State Unit}
    (h : BlkQueuedA T E N m σ) (hm : ∀ t ∈ T, m' (Notif.tBlockA t) = m (Notif.tBlockA t))
    (ht : ∀ t ∈ T, ∀ x', σ'.kheap (specPtr t) = some (.tcb x') → x'.tcbState = .restart ∨
      ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = x'.tcbState)
    (he : ∀ p y, σ.kheap p = some (.endpoint y) → σ'.kheap p = some (.endpoint y))
    (hn : ∀ p y, σ.kheap p = some (.notification y) → σ'.kheap p = some (.notification y)) :
    BlkQueuedA T E N m' σ' where
  ep := fun t h1 x' hk e hb => by
    rcases ht t h1 x' hk with r | ⟨x, hx, es⟩
    · rw [r] at hb; simp [Fl4SpecA64.epBlocked] at hb
    · obtain ⟨a, y, b, c⟩ := h.ep t h1 x hx e (es ▸ hb)
      exact ⟨by rw [hm t h1]; exact a, y, he _ _ b, c⟩
  ntfn := fun t h1 x' hk p hb => by
    rcases ht t h1 x' hk with r | ⟨x, hx, es⟩
    · rw [r] at hb; cases hb
    · obtain ⟨a, y, q, b, c, d⟩ := h.ntfn t h1 x hx p (es.trans hb)
      exact ⟨by rw [hm t h1]; exact a, y, q, hn _ _ b, c, d⟩

end

end Fl4ProofsA64.P3
