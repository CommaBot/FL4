/-
P3 (aarch64, A64-P3 Stage-3 T3 item G3, part 1): **the `JStage3A → DelIn` adapter** (lead 23:15Z, G3 freeze table
of `handoff/a64-t3-gate1.md`, D rows; the F rows are record fields since record edit #5 and are projected here).

* **`J7UnpA`** / **`J7A.unp`**: the concrete J7 slot `J7A (J7R2A ar n)` unpacked into one named record (`Pt`, `Ub`,
  the R2 sets and level functions, `KTab` at both level functions, `S1aHiK`).
* The state-free rows of `DelS`: `heapWin_p1A` (F1 → A64 P1's `HeapWin`, hence `WinOK`), `JStage3A.winOK`,
  `JStage3A.dcan` (`DCan (OSN OS ksb)` by `OSOK.canon`), `JStage3A.wuApart` (`SysL.ly.kslo` at `WORK_UNITS = 40`),
  `JStage3A.irqOK` (`PlaceA.irq` → `IsSlotA` → J5's `IsSlotA → OS`).
* `VcOK`: `JStage3A.vcOK` — every field but `os` is derived (`sc`, `fit`, `disj` from `VcH` and `HeapOK`; `ubos` by
  `UbFr.offOS`; `ubv` from F2; `bcov` from `S1aCase.ts`). **`VcOK.os` (no `OS` slot covers a VCPU word) is NOT
  derivable from the record** (G3 stop-first, see `JStage3A.vcOK`): `SlotApA.vc` places only the VCPU's `TCB` and
  `RUN_CALLER` words, and an `OS` slot that is no `IsSlotA` slot (J5: then null) may lie in any `other` object,
  a VCPU's included (`SlotPlaced`). It is taken as the named hypothesis `hvos` [J-open, ruling requested].
* `VcTy`: `JStage3A.vcTy` (`obj` from `VcH` + `VcRunA.vtcb` / `.vcpu`, `bnd` / `run` from `VcRunA`, `usr` by
  `UbFr.usrW`, `buf` from F2's `FrUb` (`runBuf_ofFrUbA`), `ks` from J7's `schedApart`).
* `IrqN`: `JStage3A.irqN` (`IrqRelA.node`, the IRQ slot's one-slot CNode (`PlaceA.irq`, `StateRelA.cnode`) and
  `SInvXA.irqN.slot`: the spec slot is null or a notification cap, so the related FL4 cap is).
* **`JStage3A.delIn`**: A64 P1's `DelIn` at the record's heap, `OS`, `Z.V`, J7's `Ub` / `Pt`, `K := S2Q` and the
  R2 typing `VsTyR … ∧ S2TyR …` at the active pool set (as `w0_delIn` / `w1_delIn`), from the record, J5A / J7A,
  [P] `P0.ArchTotal ar`, [P] `ArchPlat ar` (`n = hPl.ipa`) and `hvos`.

Named premises: [P] `P0.ArchTotal`, [P] `ArchPlat` (as the boot witnesses); **`hvos` (open, G3 stop-first)**. New
module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.IrqInvokeSlotsA
import Fl4ProofsA64.P3.CnodeDelDefA
import Fl4ProofsA64.P1.S1aHiDelR
import Fl4ProofsA64.P1.MdbDelIn
import Fl4ProofsA64.P1.MdbDelVsZ
import Fl4ProofsA64.P1.S1aBootV
import Fl4ProofsA64.P1.MdbWin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## J7 unpacked -/

variable (st) in
/-- **The concrete J7 slot, unpacked** (module docstring). -/
structure J7UnpA {A : Type} (ar : machine.Arch A) (n : U64) (Z : XSetsA) (H : Heap) (OS : Set U64) (s : S)
    (Pt Ub Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) : Prop where
  vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt
  pn : PoolNamed st OS s
  col : S1aArmCol st H Z.Cs OS Z.V Ub s
  cc : S1aCapCol st H OS Ub s
  vcc : VcCap st Z.V OS s
  df : DevFrAl st OS s
  h511 : HiCap511 st OS s
  sp : ∀ p, SchedPageA st Z OS s p → p ∈ Pt
  ks : ∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b
  fu : FrUb st Ub OS s
  al : ∀ b ∈ Ub, Aligned b
  vu : ∀ b, VcW Z.V b → b ∉ Ub
  r2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s
  sep : S1aKtUt st OS Kt s
  kt : KTab ar Kt Lv
  ktK : KTab ar Kt KLv
  hiK : S1aHiK st OS Kt KLv s

/-- **`J7A (J7R2A ar n)` unpacked.** -/
theorem J7A.unp {A : Type} {ar : machine.Arch A} {n : U64} {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (h : J7A st (J7R2A st ar n) Z H OS s σ m) :
    ∃ Pt Ub Pp Tb Hr Te Kt : Set U64, ∃ Lv Re bits KLv : U64 → Nat,
      J7UnpA st ar n Z H OS s Pt Ub Pp Tb Hr Te Kt Lv Re bits KLv := by
  obtain ⟨Pt, Ub, vr, pn, col, cc, vcc, df, h511, sp, ks, fu, al, vu, Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, sep, kt,
    KLv, ktK, hiK⟩ := h
  exact ⟨Pt, Ub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits, KLv,
    ⟨vr, pn, col, cc, vcc, df, h511, sp, ks, fu, al, vu, r2, sep, kt, ktK, hiK⟩⟩

/-! ## Generic lemmas -/

/-- **F1 gives A64 P1's `HeapWin`** (`PPTR_BASE + 2^44 ≤ PPTR_TOP`). -/
theorem heapWin_p1A {H : Heap}
    (h : ∀ p k, H p = some k →
      layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44) : HeapWin H :=
  fun p k hp => by
    obtain ⟨h1, h2⟩ := h p k hp
    have e1 := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    have e2 := Fl4ProofsA64.P0.Consts.layout.PPTR_TOP.val_eq
    exact ⟨h1, le_trans h2 (by rw [e1, e2]; norm_num)⟩

/-- An IRQ-node slot is a slot of the typed heap (its one-slot CNode, `PlaceA.irq`). -/
theorem isSlot_irqA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {i : U64} (hi : i.val < 5376) :
    IsSlotA th (irqSlotA kb i) :=
  ⟨irqSlotA kb i, Or.inl ⟨0, hP.irq i hi, 0, by norm_num, by
    rw [slotAddrA_sp]
    apply UScalar.eq_of_val_eq
    show _ = ((irqSlotA kb i).bv + BitVec.ofNat 64 0 * 32#64).toNat
    simp⟩⟩

/-- A spec cap related to an FL4 cap: `nullCap` only for `Null`. -/
theorem capRelA_null {c : capability.Cap} (h : CapRelA c .nullCap) : c = .Null := by
  by_contra hcn
  exact CapEqA.ne_null h.2 hcn h.1 rfl

/-- A spec cap related to an FL4 cap: a notification cap only for a `Notification`. -/
theorem capRelA_ntfn {c : capability.Cap} {r b rs} (h : CapRelA c (.notificationCap r b rs)) :
    ∃ n b0 b1 b2, c = .Notification n b0 b1 b2 := by
  rcases h.2.eq_or_pt with e | ⟨_, _, _, e⟩
  · cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | (simp [absCapA] at e) | (cases e)
  · cases e

/-- An `S2Q` cap is no VCPU cap (any `Vc`). -/
theorem s2q_vcCapPA {Vc : Set U64} {c : capability.Cap} (hc : S2Q c) : VcCapP Vc c := fun v e => by
  subst e; simp [S2Q, PtQ, VsQ, VsCap] at hc

/-- **The run frame of a buffer slot from `FrUb`** (as `RunBuf.frUb`, without an old `RunBuf`). -/
theorem runBuf_ofFrUbA {H : Heap} {OS Ub : Set U64} {s : S} {y : U64} (hH : HeapOK H) (hF : FrameOK st H OS s)
    (hf : FrUb st Ub OS s) (hx : sbWordA y ∈ OS) : RunBuf st Ub s y := by
  intro ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  subst hdev
  have hcap0 : capA st s (sbWordA y) = .Frame ptr size rights false x1 x2 x3 x4 :=
    okinj ((capA_eq s _).symm.trans hcap)
  have hp : H ptr = some (.other bits.val) := hF _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits
  intro i hi
  obtain ⟨hal, hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  exact hf _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits _ hal hin.1 hin.2

/-- A word of a 4 KiB heap object by value. -/
theorem vcw_valA {H : Heap} (hH : HeapOK H) {v o : U64} (hv : H v = some (.other 12)) (ho : o.val < 4096) :
    (wa v o).val = v.val + o.val := by
  have hf := hH.fits v _ hv
  simp only [HKind.bits, Nat.reducePow] at hf
  rw [wa_val]
  exact Nat.mod_eq_of_lt (by omega)

/-- **A VCPU object's words** (`VcWords`): aligned `other`-object words off the frame words. -/
theorem vcWords_ofHA {H : Heap} (hH : HeapOK H) {v : U64} (hv : H v = some (.other 12)) :
    VcWords H.omega H.frame v := by
  intro o ho h8
  have hal := hH.align v _ hv
  simp only [HKind.bits, Nat.reducePow] at hal
  have e := vcw_valA hH hv ho
  have hA : Aligned (wa v o) := by unfold Aligned; rw [e]; omega
  refine ⟨hA, ⟨hA, v, _, hv, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), by
    simp only [InObj, HKind.bits, Nat.reducePow, e]; omega⟩, ?_⟩
  rintro ⟨-, q, k, hq, hk, q1, q2⟩
  rw [e] at q1 q2
  by_cases eq : q = v
  · subst eq
    rw [hv] at hq
    obtain rfl := Option.some.inj hq
    rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · have := hH.disj q k v _ hq hv eq
    simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] at this
    omega

end

/-! ## The rows from the record -/

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- `WinOK` from F1. -/
theorem JStage3A.winOK (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    WinOK H.tcbs H.omega :=
  WinOK.ofHeap (heapWin_p1A J.heapWin)

/-- `DCan` of the `OS` slots off the IRQ node (`OSOK.canon` under F1). -/
theorem JStage3A.dcan (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    DCan (OSN OS (L.ksb s)) :=
  fun _ hy => OSOK.canon J.sys.ent.os J.winOK hy.1

/-- `WuApart`: `WORK_UNITS` (offset 40) is a low state-block word (`SysL.ly.kslo`). -/
theorem JStage3A.wuApart (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    WuApart OS (L.ksb s) :=
  fun y hy => J.sys.sysl.ly.kslo layout.ks.WORK_UNITS
    (by rw [Fl4ProofsA64.P0.Consts.layout.ks.WORK_UNITS.val_eq]; omega) y hy

/-- `IrqOK`: the IRQ-node slots are typed slots, hence `OS` slots (J5). -/
theorem JStage3A.irqOK (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    IrqOK OS (OSN OS (L.ksb s)) (L.ksb s) :=
  ⟨fun _ hi => J.j5.2.1 _ (isSlot_irqA J.j.1.place hi), fun _ hy => hy.2⟩

/-- **`VcOK`** (module docstring): every field derived but `os`, which is the open hypothesis `hvos`. -/
theorem JStage3A.vcOK {A' : Type} {ar : machine.Arch A'} {nA : U64}
    {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    (hvos : ∀ b, VcW Z.V b → ¬ InOS OS b) :
    VcOK H.tcbs H.scs H.scBits OS Z.V Ub := by
  have hH := J.sys.ent.heap
  have vh := W.col.vh
  refine ⟨hvos, ?_, UbFr.offOS W.cc.uf J.sys.sysl.fo, fun b hb hv => W.vu b hv hb, ?_, ?_, ?_⟩
  · rintro b ⟨v, hv, o, ho, h8, rfl⟩ c ⟨z, hc⟩ hin
    have hne : v ≠ c := by
      rintro rfl
      rw [vh v hv] at hc
      cases hc
    have hz : H.scBits c = z := by simp [Heap.scBits, hc]
    rw [hz] at hin
    have e := vcw_valA hH (vh v hv) ho
    have hd := hH.disj v _ c _ (vh v hv) hc hne
    simp only [HKind.bits, Nat.reducePow] at hd
    unfold InSC at hin
    rw [e] at hin
    omega
  · intro t ht
    have e : sbWordA t = slotIdx t 2#u64 := by
      rw [sbWordA_eq]; apply UScalar.eq_of_val_eq
      unfold slotIdx
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    rw [e]
    exact W.col.case.ts t ht 2#u64 (by simp)
  · intro v hv
    have := hH.fits v _ (vh v hv)
    simpa [HKind.bits] using this
  · intro v hv v' hv' hne
    have := hH.disj v _ v' _ (vh v hv) (vh v' hv') hne
    simpa [HKind.bits] using this

/-- **`VcTy`** (module docstring). -/
theorem JStage3A.vcTy {A' : Type} {ar : machine.Arch A'} {nA : U64}
    {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    (hbc : ∀ t ∈ H.tcbs, sbWordA t ∈ OS) :
    VcTy st H.tcbs Z.Cs H.omega H H.frame H.scs H.scBits Z.V Ub s := by
  have hH := J.sys.ent.heap
  have R := J.vcRun
  have hT := J.tcbs
  refine ⟨fun v hv => ⟨vcWords_ofHA hH (W.col.vh v hv), ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    UbFr.usrW hH W.cc.fo W.cc.uf J.sys.sysl.fo W.al J.sys.ent.ksw,
    fun t ht _ => runBuf_ofFrUbA hH W.cc.fo W.fu (hbc t ht), W.ks⟩
  · have e : wa v vcpu.TCB = v := by
      apply UScalar.eq_of_val_eq
      rw [wa_val, show vcpu.TCB.val = 0 by simp [vcpu.TCB], Nat.add_zero]
      exact Nat.mod_eq_of_lt v.bv.isLt
    rw [e, hT]
    exact R.vtcb v hv
  · have e : vcpu.RUN_CALLER = 24#u64 := by simp [vcpu.RUN_CALLER]
    rw [e, hT]
    exact R.vcpu v hv
  · rw [hT] at ht; exact R.tcb t ht
  · rw [hT] at ht; exact R.run t ht

/-- **`IrqN`** (module docstring). -/
theorem JStage3A.irqN (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    IrqN st (L.ksb s) s := by
  intro i hi c hc
  have hcA : capA st s (irqSlotA (L.ksb s) i) = c := okinj ((capA_eq s _).symm.trans hc)
  obtain ⟨cs, hk, -, hr⟩ := J.j.1.st.cnode _ 0 (J.j.1.place.irq i hi)
  obtain ⟨ac, hac, hrel⟩ := hr [] rfl
  rw [slotAddrA_nil] at hrel
  have hnode := J.j.1.irq.node i hi
  have hirq : (BitVec.ofNat 13 i.val).toNat < Fl4SpecA64.fl4IrqCount := by
    rw [BitVec.toNat_ofNat]; unfold Fl4SpecA64.fl4IrqCount; omega
  have hI := J.sinv.irqN.slot (BitVec.ofNat 13 i.val) hirq (.cnode 0 cs) [] ac (by rw [hnode]; exact hk) hac
  rw [capAtA_eq, hcA] at hrel
  rcases hI with rfl | ⟨r, b, rs, rfl⟩
  · exact Or.inr (capRelA_null hrel)
  · exact Or.inl (capRelA_ntfn hrel)

/-- **`DelIn` at the record** (module docstring). -/
theorem JStage3A.delIn {ar : machine.Arch A} {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (W : J7UnpA st ar hPl.ipa Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    (hvos : ∀ b, VcW Z.V b → ¬ InOS OS b) :
    DelIn st ar H Z.Cs OS Z.V Ub Pt S2Q
      (fun q => VsTyR st (L.ksb s) (PoolSet st Pp' s) ∅ Tb' Lv' q ∧
        S2TyR st hPl.ipa (PoolSet st Pp' s) Hr Te Re bits q) s :=
  have R := HiDelTyR.ofR2 W.r2
  have hH := J.sys.ent.heap
  have V := J.vcOK W hvos
  { del := ⟨hA, hH, J.sys.ent.os, J.ap.sca, V, fun _ hy => hy.1, J.dcan,
      fun b hb => (UbFr.omega hH W.cc.fo W.cc.uf W.al b hb).1, W.vr, J.wuApart, J.irqOK, J.ap.irqSt⟩
    fin := finKT_s2R hA hPl W.vr R.pools R.tables R.granules R.high R.stage2
    tyk := tyk_s2R R.pools R.tables R.granules R.high R.stage2
    kl := fun _ hc => s2q_noLive hc
    kv := fun _ hc => s2q_vcCapPA hc
    s2 := fun _ h => h
    ts := W.col.case.ts
    vty := J.vcTy W V.bcov
    ty := R.ty
    irq := J.irqN
    vcc := W.vcc
    fu := W.fu }

end rows

end

end Fl4ProofsA64.P3
