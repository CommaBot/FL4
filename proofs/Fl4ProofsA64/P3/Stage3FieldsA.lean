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
  b.val % 1024 = 0 ∧ ∃ t ∈ T, sbWordA t ∈ OS ∧ ∃ ptr size rights x1 x2 x3 x4 bits,
    capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 ∧ size.bits = ok bits ∧
    ∀ k : U64, k.val < 128 → Aligned (bufW b k) ∧ ptr.val ≤ (bufW b k).val ∧ (bufW b k).val < ptr.val + 2 ^ bits.val

/-- `BufPinA` along a step keeping each pinning slot's frame (its pointer and size; rights and mapping may change). -/
theorem BufPinA.keepF {T T' OS OS' : Set U64} {s s' : S} {b : U64} (h : BufPinA st T OS s b)
    (hk : ∀ t ∈ T, sbWordA t ∈ OS → ∀ ptr size rights x1 x2 x3 x4,
      capA st s (sbWordA t) = .Frame ptr size rights false x1 x2 x3 x4 →
      t ∈ T' ∧ sbWordA t ∈ OS' ∧
        ∃ r y1 y2 y3 y4, capA st s' (sbWordA t) = .Frame ptr size r false y1 y2 y3 y4) :
    BufPinA st T' OS' s' b := by
  obtain ⟨hb1024, t, ht, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := h
  obtain ⟨ht', hO', r, y1, y2, y3, y4, hc'⟩ := hk t ht hO ptr size rights x1 x2 x3 x4 hc
  exact ⟨hb1024, t, ht', hO', ptr, size, r, y1, y2, y3, y4, bits, hc', hs, hw⟩

/-- `BufPinA` along a step keeping every pinning slot's cap. -/
theorem BufPinA.keepC {T T' OS OS' : Set U64} {s s' : S} {b : U64} (h : BufPinA st T OS s b)
    (eT : T' = T) (eO : OS' = OS) (hc : ∀ t ∈ T, sbWordA t ∈ OS → capA st s' (sbWordA t) = capA st s (sbWordA t)) :
    BufPinA st T' OS' s' b :=
  h.keepF fun t ht hO _ _ _ _ _ _ _ e => ⟨eT ▸ ht, eO ▸ hO, _, _, _, _, _, (hc t ht hO).trans e⟩

/-- The 128 words of a pinned buffer lie in every `Ub` bounding the live frames. -/
theorem BufPinA.ubA {T OS Ub : Set U64} {s : S} {b : U64} (h : BufPinA st T OS s b)
    (hF : Fl4ProofsA64.P1.W7.R.ST.FrUb st Ub OS s) {k : U64} (hk : k.val < 128) : bufW b k ∈ Ub := by
  obtain ⟨-, t, -, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := h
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
  obtain ⟨-, t, -, hO, ptr, size, rights, x1, x2, x3, x4, bits, hc, hs, hw⟩ := B.pin bp hbp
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

theorem _root_.Fl4ProofsA64.P1.W7.R.ST.OSKeep.revA {s s' : S} (k : OSKeep st OS s s') {y : U64} (hy : y ∈ OS) :
    Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [(k y hy).2.2.2]

theorem FrLamA.keepA (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (revE : ∀ u ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s' u = Fl4ProofsA64.P1.W7.R.ST.revA st s u)
    (h : FrLamA st OS s) : FrLamA st OS s' :=
  h.tr (fun y hy p rt mp e asid va hc => ⟨y, hy, p, rt, mp, e, asid, va, by rw [← capE y hy]; exact hc, by rw [capE y hy],
    by rw [capE y hy]⟩)
    (fun z hz pz => ⟨z, hz, by rw [← capE z hz]; exact pz, by rw [capE z hz], by rw [capE z hz],
      fun f r => ⟨by rw [capE z hz]; exact f, by rw [revE z hz]; exact r⟩⟩)

theorem FrBaseApartA.keepA (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (revE : ∀ u ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s' u = Fl4ProofsA64.P1.W7.R.ST.revA st s u)
    (h : FrBaseApartA st OS s) : FrBaseApartA st OS s' :=
  ⟨fun y hy z hz fy kz => by
    rw [capE y hy] at fy
    rw [capE z hz] at kz
    rw [capE y hy, capE z hz]
    exact h.1 y hy z hz fy kz,
   fun y hy z hz fy kz => by
    rw [capE y hy] at fy
    rw [capE z hz] at kz
    rw [capE y hy, capE z hz]
    exact h.2.1 y hy z hz fy kz, FrLamA.keepA capE revE h.2.2⟩

theorem FrBaseApartA.keepOS (osk : OSKeep st OS s s') (h : FrBaseApartA st OS s) : FrBaseApartA st OS s' :=
  h.keepA (fun u hu => osk.capA hu) (fun u hu => osk.revA hu)

theorem mask_page_eqA (q ptr : U64) (k : Nat) (hk : k ≤ 39)
    (hal : ptr.val % 2 ^ k = 0) (hle : ptr.val ≤ q.val) (hlt : q.val < ptr.val + 2 ^ k) :
    (specPtr q &&& ~~~(@Fl4SpecA64.mask 64 k)) = specPtr ptr := by
  have hk64 : k < 64 := by omega
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk64
  have e : ~~~(@Fl4SpecA64.mask 64 k) = BitVec.allOnes 64 <<< k := by
    apply BitVec.eq_of_toNat_eq
    unfold Fl4SpecA64.mask
    rw [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes]
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hcast : ((1 <<< k : Nat) : BitVec 64).toNat = 2 ^ k := by
      change (BitVec.ofNat 64 (1 <<< k)).toNat = 2 ^ k
      rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt64]
    rw [h1, hcast]
    simp only [Nat.shiftLeft_eq]
    have hge1 : 1 ≤ 2 ^ 64 := Nat.lt_trans hpos hlt64
    have hsub : (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1 := by
      have hsum : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64)]
    have hmul : (2 ^ 64 - 1) * 2 ^ k = 2 ^ 64 * (2 ^ k - 1) + (2 ^ 64 - 2 ^ k) := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle' : 2 ^ 64 ≤ 2 ^ 64 * 2 ^ k := Nat.le_mul_of_pos_right _ hpos
      have hle2 : 2 ^ k ≤ 2 ^ 64 := Nat.le_of_lt hlt64
      omega
    have hlt_rem : 2 ^ 64 - 2 ^ k < 2 ^ 64 := Nat.sub_lt (Nat.lt_trans hpos hlt64) hpos
    rw [hsub, hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    exact Nat.sub_sub_sub_cancel_right hpos
  rw [e, ← BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hqlt : (specPtr q).toNat / 2 ^ k * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (specPtr q).isLt
  rw [Nat.mod_eq_of_lt hqlt]
  have hsp_al : (specPtr ptr).toNat % 2 ^ k = 0 := (specPtr_mod ptr hk).trans hal
  have hsp_ptr : (specPtr ptr).toNat = (specPtr ptr).toNat / 2 ^ k * 2 ^ k := by
    have := Nat.div_add_mod (specPtr ptr).toNat (2 ^ k)
    rw [Nat.mul_comm, hsp_al, Nat.add_zero] at this
    exact this.symm
  have hsp_lt : (specPtr ptr).toNat + 2 ^ k ≤ 2 ^ 64 := by
    have h64 : 2 ^ 64 = (2 ^ 64 / 2 ^ k) * 2 ^ k := by
      have hdiv := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (Nat.le_of_lt hk64))
      exact hdiv.symm
    have hq_lt : (specPtr ptr).toNat / 2 ^ k < 2 ^ 64 / 2 ^ k := by
      by_contra hge
      have h1 : 2 ^ 64 / 2 ^ k ≤ (specPtr ptr).toNat / 2 ^ k := Nat.le_of_not_lt hge
      have h2 := Nat.mul_le_mul_right (2 ^ k) h1
      rw [← h64, ← hsp_ptr] at h2
      exact Nat.not_le_of_lt (specPtr ptr).isLt h2
    have h3 := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hq_lt)
    rw [Nat.succ_mul, ← hsp_ptr, ← h64] at h3
    exact h3
  set off : U64 := ⟨BitVec.ofNat 64 (q.val - ptr.val)⟩
  have hoff_val : off.val = q.val - ptr.val := by
    change (BitVec.ofNat 64 (q.val - ptr.val)).toNat = q.val - ptr.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq_eq : q = wa ptr off := by
    apply UScalar.eq_of_val_eq
    rw [wa_valP, hoff_val, Nat.add_sub_of_le hle]
    exact (Nat.mod_eq_of_lt (show q.val < 2 ^ 64 from q.bv.isLt)).symm
  have hsp_q : (specPtr q).toNat = (specPtr ptr).toNat + off.val := by
    rw [hq_eq, specPtr_wa, BitVec.toNat_add]
    change ((specPtr ptr).toNat + off.val) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have hdiv : (specPtr q).toNat / 2 ^ k = (specPtr ptr).toNat / 2 ^ k := by
    apply Nat.div_eq_of_lt_le
    · rw [← hsp_ptr, hsp_q]; exact Nat.le_add_right _ _
    · rw [Nat.succ_mul, ← hsp_ptr, hsp_q]; omega
  rw [hdiv, ← hsp_ptr]


variable (st) in
/-- **[J] (record edit #6, item 12; E0.3 containment) `UserFrSpecA`**, the non-device twin of `DevFrDisjA`: every `OS`
non-device frame cap's range lies in a spec non-device data page, which is the heap's `.other` object `b` of the page's
size (a subframe lies in its source's page; `HeapOK.disj` makes `b` the object `FrameOK` names). -/
def UserFrSpecA (H : Heap) (OS : Set U64) (s : S) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ y ∈ OS, ∀ p size rights mapped ept asid va,
    capA st s y = .Frame p size rights false mapped ept asid va →
      ∃ b pg, H b = some (.other (Fl4SpecA64.pageBitsForSize pg)) ∧
        σ.kheap (specPtr b) = some (.archObj (.dataPage false pg)) ∧ b.val ≤ p.val ∧
        p.val + 2 ^ Fl4SpecA64.pageBitsForSize (frameSizeOfA size) ≤ b.val + 2 ^ Fl4SpecA64.pageBitsForSize pg

theorem UserFrSpecA.keepA {H H' : Heap} {σ σ' : Fl4SpecA64.State Unit}
    (capE : ∀ u ∈ OS, capA st s' u = capA st s u)
    (hg : ∀ q k, H q = some k → H' q = some k)
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (h : UserFrSpecA st H OS s σ) : UserFrSpecA st H' OS s' σ' := fun y hy p size rights mapped ept asid va hc => by
  obtain ⟨b, pg, hb, hk, h1, h2⟩ := h y hy p size rights mapped ept asid va ((capE y hy).symm.trans hc)
  exact ⟨b, pg, hg _ _ hb, dp _ _ _ hk, h1, h2⟩

/-- **A word of a live non-device frame's range is in a spec user frame** (the page containing the frame). -/
theorem UserFrSpecA.inUser {H : Heap} {σ : Fl4SpecA64.State Unit} (hH : HeapOK H) (h : UserFrSpecA st H OS s σ)
    {y p : U64} {size : capability.FrameSize} {rights asid va bits w : U64} {mapped ept : Bool} (hy : y ∈ OS)
    (hc : capA st s y = .Frame p size rights false mapped ept asid va) (hb : size.bits = ok bits)
    (h1 : p.val ≤ w.val) (h2 : w.val < p.val + 2 ^ bits.val) : Fl4SpecA64.inUserFrame (specPtr w) σ := by
  obtain ⟨b, pg, hHb, hk, c1, c2⟩ := h y hy p size rights mapped ept asid va hc
  have hal : b.val % 2 ^ Fl4SpecA64.pageBitsForSize pg = 0 := by
    have := hH.align b _ hHb; simpa [HKind.bits] using this
  have hpb : Fl4SpecA64.pageBitsForSize (frameSizeOfA size) = bits.val := by
    cases size <;> simp [frameSizeOfA, Fl4SpecA64.pageBitsForSize, capability.FrameSize.bits] at hb ⊢ <;>
      cases hb <;> decide
  have hle39 : Fl4SpecA64.pageBitsForSize pg ≤ 39 := by
    cases pg <;> simp [Fl4SpecA64.pageBitsForSize, Fl4SpecA64.pageBits, Fl4SpecA64.ptTranslationBits]
  rw [hpb] at c2
  refine ⟨pg, ?_⟩
  rw [mask_page_eqA w b (Fl4SpecA64.pageBitsForSize pg) hle39 hal (by omega) (by omega)]
  exact hk

variable (st) in
/-- **[J] (frth, Architect 21:53Z) `FrThA`**: every live non-device Frame cap of `OS` lies in an `other` object of the
typed heap `th` (E0.3 containment; bytes `len`) (`size.bits = ok bits`; A64 frame types 7 / 9 / 10). -/
def FrThA (th : TypedHeapA) (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p size rights x1 x2 x3 x4 bits,
    capA st s y = .Frame p size rights false x1 x2 x3 x4 → size.bits = ok bits →
      ∃ b len, th b = some (.other len) ∧ b.val ≤ p.val ∧ p.val + 2 ^ bits.val ≤ b.val + len

/-- A frame cap after was a frame cap of the same page and size before (any other fields): `FrThA` is kept when the
typed heap keeps the `other` objects. -/
theorem FrThA.ofSrc {th th' : TypedHeapA} {s' : S}
    (src : ∀ y ∈ OS, ∀ p size rights x1 x2 x3 x4, capA st s' y = .Frame p size rights false x1 x2 x3 x4 →
      ∃ z ∈ OS, ∃ r0 a b c d, capA st s z = .Frame p size r0 false a b c d)
    (thE : ∀ p z, th p = some (.other z) → th' p = some (.other z))
    (h : FrThA st th OS s) : FrThA st th' OS s' := fun y hy p size rights x1 x2 x3 x4 bits hc hb => by
  obtain ⟨z, hz, r0, a, b, c, d, e⟩ := src y hy p size rights x1 x2 x3 x4 hc
  obtain ⟨b0, len, hb0, h1, h2⟩ := h z hz p size r0 a b c d bits e hb
  exact ⟨b0, len, thE _ _ hb0, h1, h2⟩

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
