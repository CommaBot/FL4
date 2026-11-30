/-
P1 (aarch64, gen 106): **the revoke top without `hDall`** (Architect ruling of 2026-11-29 06:21Z, item 1): the domain
class `DomQ` over `OS` off the IRQ node from `SysL`, `VcCap`, `JV` and the thread-slot placement `hTS`.

* **`TcbSlotsOS T OS`**: every TCB's seven cap slots (`slotIdx t i`, `i < 7`: CTable, VTable, IPC buffer, fault /
  timeout handlers, reply / caller slots; l4v `tcb_cap_cases`) are `OS` slots. State-free, at the level of
  `SlotTyEntV`'s `(∀ t ∈ T, t ∈ OS)` (slot 0) and `VcOK.bcov` (slot 2); a case fact of the revoke top only (below).
* **`OSN OS kb`**: the `OS` slots off the IRQ node at the state block `kb` (the deletion domain of the revoke).
* **`tcb_slot_notIslN`** (sanity check (i) of the ruling): a TCB's slot is no IRQ-node slot — the IRQ-node slots are
  aligned state-block words (`SgOK.ksΩ`), hence `Ω` words, which lie in non-TCB objects (`HeapOK.disj`), while
  `slotIdx t i` lies in the TCB `t` (`i < 7`). So no placement premise beyond `JV` / `A64Layout` is needed.
* **`DomQ.of_sysL`**: on a `JV` state with `SysL` and `VcCap`, given `hTS` and a finaliser class `K ⊇ S2Q`, every cap
  of `OSN OS (ksb s)` is in the class `ZQ` at the idle thread / idle SC of `s`. Per kind: leaves (`TrivK`,
  `EpNtRp`) and `IrqHandler` directly; the VSpace / stage-2 kinds (frames, page tables, roots, ASID pools, EPTs) by
  `K ⊇ S2Q`; `IoPort` impossible (`SysL.ci`); `SchedContext` by `SysL.sc` + `SysL.ci`; `Vcpu` by `VcCap`; CNode /
  `Zombie` slots in `OS` by `SlotTy`'s `CapIn`, off the node by `SysL.ct`, object off `BufS` by `SysL.cn` (`CnOP`);
  `Thread p`: `p ∈ H.tcbs` by `SlotTy`'s `DelCapOK`, `p` no idle thread by `SysL.ci`, its slots in `OS` by `hTS` and
  off the node by `tcb_slot_notIslN`, `p` off `BufS` by `tcb_notBufS`; the holder of a CNode / thread / `Zombie` cap
  off `BufS` by `SysL.bh` (`BufHold.notBuf`).
* Top **`cdt.revoke.sysLT`**: `cdt.revoke` of an `OS` slot on a `DelS` record over `D = OSN OS (ksb s0)`, from
  `JV` / `Ty` / `IrqN` and `SysL ∧ SymL ∧ VcCap` at the start, plus `hTS`, keeps `SysL ∧ SymL ∧ VcCap`
  (MdbLiveY's `cdt.revoke.delQ` with `DomQ.of_sysL`; `hDall` is definitional at this `D`, `VcCap` at the end by
  MdbVcCap's `VcCap.of_domQ`). MdbLiveY's `cdt.revoke.sysL` (with `hDall`) is unchanged.

Named premises: none. **Case fact (ruled, owed at the entry layer):**
* **`hTS : TcbSlotsOS H.tcbs OS`** of `cdt.revoke.sysLT` (not in `SysL`, not in `SlotTyEntV`; parallel to `ScApart` /
  `DelS`). To be discharged from [J] `SlotTyEntV` (a conjunct beside `(∀ t ∈ T, t ∈ OS)`) when the syscall-level top
  is assembled. Sanity check (ii): no existing clause contradicts it — `OSOK.slot` asks `SlotW` of the slot words,
  which TCB words below 224 are (`CapW`; the TCB fields start at 224); `SlotTy` / `BufHold` type the slots' contents
  only (`BufHold` already constrains slot 2, `VcOK.bcov`); `ScApart`, `IrqStApart`, `WuApart`, `VcOK.os`,
  `A64Layout.kslo` place `OS` off SC objects, state-block words and VCPU words, all disjoint from TCB objects
  (`HeapOK.disj`, `ksΩ`).
-/
import Fl4ProofsA64.P1.MdbVcCap
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}

/-! ## The thread-slot placement and the revoke's domain -/

/-- **Every TCB's seven cap slots are `OS` slots** (module docstring; the revoke top's case fact `hTS`). -/
def TcbSlotsOS (T OS : Set U64) : Prop := ∀ t ∈ T, ∀ i : U64, i.val < 7 → slotIdx t i ∈ OS

/-- **The `OS` slots off the IRQ node** at the state block `kb`. -/
def OSN (OS : Set U64) (kb : U64) : Set U64 := {y | y ∈ OS ∧ ¬ IslN kb y}

theorem OSN.sub {kb : U64} : OSN OS kb ⊆ OS := fun _ h => h.1

set_option maxHeartbeats 1000000 in
/-- **A TCB's cap slot is no IRQ-node slot** (module docstring, sanity check (i)). -/
theorem tcb_slot_notIslN (hH : HeapOK H) {s : S} (hSg : SgOK st H.omega Sg s)
    (hks : (L.ksb s).val + 223488 ≤ 2 ^ 64) {t i : U64} (ht : t ∈ H.tcbs) (hi : i.val < 7) :
    ¬ IslN (L.ksb s) (slotIdx t i) := by
  rintro ⟨j, hj, e⟩
  have ht' : H t = some .tcb := ht
  have hf := hH.fits t .tcb ht'
  have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
  rw [h4] at hf
  have hsv : (slotIdx t i).val = t.val + i.val * 32 := by
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hiv : (irqSlotA (L.ksb s) j).val = (L.ksb s).val + 43232 + j.val * 32 := by
    unfold irqSlotA
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have ev := congrArg UScalar.val e
  rw [hsv, hiv] at ev
  have hov : (core.num.U64.wrapping_add 43232#u64 (core.num.U64.wrapping_mul j 32#u64)).val = 43232 + j.val * 32 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hw := hSg.ksΩ _ (by rw [hov]; omega) (by rw [hov]; omega)
  have hwv : (core.num.U64.wrapping_add (L.ksb s)
      (core.num.U64.wrapping_add 43232#u64 (core.num.U64.wrapping_mul j 32#u64))).val =
      (L.ksb s).val + 43232 + j.val * 32 := by
    rw [core.num.U64.wrapping_add_val_eq, hov]
    simp [U64.size_def, U64.numBits]
    omega
  obtain ⟨-, q, k, hq, hk, hin⟩ := hw
  obtain ⟨h1, h2⟩ := hin
  rw [hwv] at h1 h2
  by_cases hqt : q = t
  · subst hqt
    rw [ht'] at hq
    cases hq
    rcases hk with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  have hd := hH.disj t .tcb q k ht' hq (Ne.symm hqt)
  rw [h4] at hd
  omega

/-! ## The domain class from `SysL` -/

section dq
variable {K : capability.Cap → Prop}

/-- The object / holder clause of a cap with no object pointer. -/
theorem objB_none {y : U64} {c : capability.Cap} (h1 : ∀ p r g b, c ≠ .CNode p r g b) (h2 : ∀ p, c ≠ .Thread p)
    (h3 : ∀ p t n, c ≠ .Zombie p t n) : ∀ p, ObjPtr c p → p ∉ BufS T ∧ y ∉ BufS T := by
  rintro p (⟨r, g, b, e⟩ | e | ⟨t', n', e⟩)
  exacts [absurd e (h1 _ _ _ _), absurd e (h2 _), absurd e (h3 _ _ _)]

/-- A leaf cap is `ZQ`. -/
theorem zq_zl {Vc D Scs : Set U64} {I Is y : U64} {c : capability.Cap} (h : ZL c)
    (h1 : ∀ p r g b, c ≠ .CNode p r g b) (h2 : ∀ p, c ≠ .Thread p) (h3 : ∀ p t n, c ≠ .Zombie p t n) :
    ZQ K Vc D Scs T I Is y c :=
  Or.inl ⟨Or.inl (Or.inl (Or.inl h)), objB_none h1 h2 h3⟩

set_option maxHeartbeats 4000000 in
/-- **The domain class over `OS` off the IRQ node, from `SysL`** (module docstring). -/
theorem DomQ.of_sysL {s0 s : S} (hH : HeapOK H)
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (B : SysL st H Cs OS ia ie s) (hV : VcCap st Vc OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (hS2 : ∀ c, S2Q c → K c) :
    DomQ st K Vc (OSN OS (L.ksb s)) H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) s := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hSg := hb.blk.2.2.2.2
  rintro y ⟨hy, hyI⟩ c hc
  have e : capA st s y = c := okinj ((capA_eq s y).symm.trans hc)
  have hT := (h.1.2 y hy).1 c (by rw [DPF.slot_cap_dec] at hc; exact hc)
  have hci := B.ci y hy
  have hsc := B.sc y hy
  have hct := B.ct y hy
  have hcn := B.cn y hy
  have hvc := hV y hy
  rw [e] at hci hsc hct hcn hvc
  have hK : S2Q c → ZQ K Vc (OSN OS (L.ksb s)) H.scs H.tcbs (L.idleW s) (L.mem s (scA (L.idleW s))) y c :=
    fun h' => Or.inr (hS2 c h')
  cases c with
  | Null => exact zq_null
  | Untyped p b f d => exact zq_zl (Or.inl (Or.inr (Or.inl ⟨p, b, f, d, rfl⟩))) (by simp) (by simp) (by simp)
  | Endpoint p b0 b1 b2 b3 b4 =>
    exact zq_zl (Or.inr (Or.inl ⟨p, b0, b1, b2, b3, b4, rfl⟩)) (by simp) (by simp) (by simp)
  | Notification n b0 b1 b2 =>
    exact zq_zl (Or.inr (Or.inr (Or.inl ⟨n, b0, b1, b2, rfl⟩))) (by simp) (by simp) (by simp)
  | Reply p g => exact zq_zl (Or.inr (Or.inr (Or.inr ⟨p, g, rfl⟩))) (by simp) (by simp) (by simp)
  | CNode p r g b =>
    refine Or.inl ⟨Or.inl (Or.inl (Or.inr (Or.inl ⟨p, r, g, b, rfl, fun i hi =>
      ⟨hT.2.1 p r g b rfl i hi, hct.1 p r g b rfl i hi⟩⟩))), ?_⟩
    rintro p' (⟨r', g', b', e'⟩ | e' | ⟨t', n', e'⟩) <;> cases e'
    exact ⟨omega_notBufS hH (CnOP.cbase hH hcn), B.bh.notBuf hy hc bufCap_cnode⟩
  | Thread p =>
    have hp : p ∈ H.tcbs := hT.1.2.2.2.2.2 p rfl
    refine Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨p, rfl, fun e' => hci.1 (by rw [e']), fun i hi =>
      ⟨hTS p hp i hi, tcb_slot_notIslN hH hSg (by have := B.ly.ksw; omega) hp hi⟩⟩)), ?_⟩
    rintro p' (⟨r', g', b', e'⟩ | e' | ⟨t', n', e'⟩) <;> cases e'
    exact ⟨tcb_notBufS hH hp, B.bh.notBuf hy hc bufCap_thread⟩
  | IrqControl => exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (by simp) (by simp) (by simp)
  | IrqHandler irq => exact Or.inl ⟨Or.inr (Or.inr ⟨irq, rfl⟩), objB_none (by simp) (by simp) (by simp)⟩
  | Zombie p t n =>
    exact zq_z (fun i hi => ⟨hT.2.2 p t n rfl i hi, hct.2 p t n rfl i hi⟩) (CnOP.zbase_notBufS hH hcn)
      (B.bh.notBuf hy hc bufCap_zombie)
  | Domain => exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by simp) (by simp) (by simp)
  | SchedContext p b =>
    exact Or.inl ⟨Or.inr (Or.inl ⟨p, b, rfl, (hsc p b rfl).1, (hsc p b rfl).2, fun e' => hci.2.1 b (by rw [e'])⟩),
      objB_none (by simp) (by simp) (by simp)⟩
  | SchedControl w =>
    exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)))))) (by simp) (by simp) (by simp)
  | Frame ptr size rights dev mapped ept asid vaddr =>
    apply hK
    cases dev <;> cases ept <;> simp [S2Q, PtQ, VsQ, VsCap]
  | PageTable p m a v => exact hK (Or.inl (Or.inr (Or.inl ⟨p, m, a, v, rfl⟩)))
  | PageDirectory p m a v => exact hK (Or.inl (Or.inr (Or.inr (Or.inl ⟨p, m, a, v, rfl⟩))))
  | Pdpt p m a v => exact hK (Or.inl (Or.inr (Or.inr (Or.inr ⟨p, m, a, v, rfl⟩))))
  | Pml4 p m a => exact hK (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨p, m, a, rfl⟩)))))
  | Vcpu v => exact Or.inl ⟨Or.inl (Or.inr (Or.inr ⟨v, rfl, hvc v rfl⟩)), objB_none (by simp) (by simp) (by simp)⟩
  | Ept p l m ad v => exact hK (Or.inr (Or.inl ⟨p, l, m, ad, v, rfl⟩))
  | AsidControl =>
    exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (by simp) (by simp) (by simp)
  | AsidPool p b => exact hK (Or.inl (Or.inl (Or.inr (Or.inl ⟨p, b, rfl⟩))))
  | IoPortControl =>
    exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (by simp) (by simp)
      (by simp)
  | IoPort f l o => exact absurd rfl (hci.2.2 f l o)
  | TdxControl =>
    exact zq_zl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      (by simp) (by simp) (by simp)
  | HighVSpace p m a => exact hK (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨p, m, a, rfl⟩)))))

end dq

/-! ## The revoke top -/

section rv
variable {A : Type _} {ar : machine.Arch A} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **`cdt.revoke` keeps `SysL ∧ SymL ∧ VcCap` without `hDall`** (module docstring; case fact `hTS`). -/
theorem cdt.revoke.sysLT {s0 s : S} (E : DelS ar H OS (OSN OS (L.ksb s0)) Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKV : ∀ c, K c → VcCapP Vc c) (hS2 : ∀ c, S2Q c → K c) (hTS : TcbSlotsOS H.tcbs OS) {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hY : Ty s)
    (hN : IrqN st (L.ksb s0) s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hV : VcCap st Vc OS s)
    (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ∧ VcCap st Vc OS r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) E.heap h B hV hTS hS2
  rw [h.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  exact WP.spec_mono (cdt.revoke.delQ E hK hTy hKL hall ⟨h, hY, B, Y, hD, rfl, rfl, hN⟩ hx) fun _ q =>
    ⟨q.1.sys, q.1.sym, VcCap.of_domQ q.1.dom hKV q.1.irq hall⟩

end rv

end ST
end R
end W7

end

end Fl4ProofsA64.P1
