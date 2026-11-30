/-
P1 (aarch64, A64-S1A gen 7): **MakePool's `UbA.pool` at decode level, and the S1a column across a64's DF / DFB / DM
arms** (Architect ruling for gen 7, items 2 and 4; after a64 gen 141's `makePoolLIE` + `PoolPost`, `ArmQI.ofDFB`,
`ArmQI.ofDM`).

* **`syscall.decode_invocation.makePool_ubPoolT`** (item 2): `UbA.pool` (`UbPoolT`) across the MakePool arm. The
  error exits keep the state. The success exit is `makePoolLIE`'s second disjunct: its `PoolPost` gives
  `PoolPost.ubPool`, whose new-entry input is S1aUbW's `SysL.offNoCh`. That reads `UbFr` and aligned `Ub` at the
  decode's start and the source's `ensure_no_children = Ok`.
* **`TabKeep st s s'`** (item 4): the block base and every ASID-table entry kept. It is the pair MdbArmTab's
  `PoolOff.ofTab` / `PoolNamed.ofTab` read. **`TabKeep.ofW`** gets it from a footprint with no `AsW` word (MdbArmTab's
  `tab_of_w`). Its three wrapper instances take the hypotheses of a64's wrappers:
  * **`TabKeep.ofDF`**: the `DF` words, by `DfW.notAsW`;
  * **`TabKeep.ofDFB`**: also the `FrBw` words, by `frObj_notAsW` under `HeapKsOff`;
  * **`TabKeep.ofDM`**: also the `K8.KW … (EH H)` words, by `K8.KW.notAsWE`.
* **`S1aArmCol st H Cs OS Vc Ub s`**: the S1a column at a fixed heap and slot set. It bundles existing facts only:
  `S1aCase` (`SlotPlaced`, `TcbSlotsOS`, `PoolOff`, `PoolObj`), `KsBridge` (S1b's `PlaceA.ks` / `ksIn` / `slotKs`,
  `UbA.ksU`, the table in `Ω`), `NtOffU` (`UbA.nt`), `UbPoolT` (`UbA.pool`) and `VcH`. `PlaceNU` (`placeNU_of`)
  follows from it, and **`TabKeep.poolSet`** keeps its pool set. **`S1aArmCol.ofTab`**: a `TabKeep` step at the same
  heap and slots keeps the column. Each field reads the state only through the block base and the table.
* **One lifter per wrapper**, from an arm's own `…K` post: **`S1aArmCol.liftDF`** (`DF ∧ BlkOK`),
  **`S1aArmCol.liftDFB`** (`(SysL ∧ SymL) ∧ BlkOK ∧ DFB`) and **`S1aArmCol.liftDM`** (`DmPost`). The arms of a64 gens
  140/141 are instances, each a one-term proof at the arm's function: Domain, IRQ Ack, SetTLSBase, SetPACKeys,
  SetFlags, VCPU ReadReg (DF); ReadFPU (DFB); UnbindNotification, SC Unbind / UnbindObject, SC Consumed (DM).

Named premises: none. Case facts: none new (`HeapKsOff`, ruled gen 136, as a64's DFB / DM tops; `ScApart` state-free).
-/
import Fl4ProofsA64.P1.MdbArmDm
import Fl4ProofsA64.P1.S1aUbW
import Fl4ProofsA64.P1.S1aKeep
import Fl4ProofsA64.P1.S1aKsBr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-! ## Item 2: MakePool's `UbA.pool` at decode level -/

/-- **The MakePool arm carries `UbA.pool`** (module docstring). -/
theorem syscall.decode_invocation.makePool_ubPoolT {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool) (buf : U64)
    {Uw : Set U64} (hU : UbFr st OS Uw s) (hal : ∀ b ∈ Uw, Aligned b) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      UbPoolT st Uw s → UbPoolT st Uw s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.makePoolLIE D P B Y hvr hSC a hl len blk call don fp buf) fun r h => by
    obtain ⟨r, s', a'⟩ := r
    rcases h.2 with e | ⟨x, hx, -, p, sb, fi, hc, hsb, he, v, i, base, Pp⟩
    · subst e; exact id
    · have h12 : sb.val = 12 := by rw [hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
      exact Pp.ubPool h12 (SysL.offNoCh B P.os hU hal hx hc he)

/-! ## Item 4: the table frame of the DF / DFB / DM arms -/

variable (st) in
/-- **The block base and every ASID-table entry kept** (module docstring). -/
def TabKeep (s s' : S) : Prop :=
  L.ksb s' = L.ksb s ∧ ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))

section tk
variable {s s' : S}

/-- **`TabKeep` from a footprint with no table word** (MdbArmTab's `tab_of_w`). -/
theorem TabKeep.ofW {Ω Sg Scs Vc' Ub' Pt' : Set U64} {Z : U64 → Nat} {W : U64 → Prop}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub' (L.ksb s) Pt') (w : WritesIn st s s' W) (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) :
    TabKeep st s s' :=
  ⟨w.1, tab_of_w hvr w hW⟩

/-- Every aligned table offset is kept. -/
theorem TabKeep.off (h : TabKeep st s s') {o : U64} (h1 : 772352 ≤ o.val) (h2 : o.val < 773376)
    (h8 : o.val % 8 = 0) : L.mem s' (wa (L.ksb s') o) = L.mem s (wa (L.ksb s) o) := by
  obtain ⟨i, rfl⟩ := atOff_of_off h1 h2 h8
  exact h.2 i

/-- **The pool set is kept.** -/
theorem TabKeep.poolSet (h : TabKeep st s s') (Pp : Set U64) : PoolSet st Pp s' = PoolSet st Pp s := by
  ext p
  constructor
  · rintro ⟨hp, o, h1, h2, h8, e, hne⟩
    exact ⟨hp, o, h1, h2, h8, (h.off h1 h2 h8).symm.trans e, hne⟩
  · rintro ⟨hp, o, h1, h2, h8, e, hne⟩
    exact ⟨hp, o, h1, h2, h8, (h.off h1 h2 h8).trans e, hne⟩

/-- `KsBridge` reads the state only through the block base. -/
theorem KsBridge.ofKsb {Uw : Set U64} (hk : L.ksb s' = L.ksb s) (K : KsBridge st H OS Uw s) :
    KsBridge st H OS Uw s' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk] <;> assumption

end tk

section wrap
variable {Rp Nt Vc' Ub' Pt' : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {slot : U64} {s s' : S}

/-- **`TabKeep` across a `DF` step** (the hypotheses of a64's `ArmQI.ofDF`). -/
theorem TabKeep.ofDF {Ko : Set Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (d : DF st H Cs (L.curW s) Ko s s') :
    TabKeep st s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  exact TabKeep.ofW hvr d.w fun b hd => DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd

/-- **`TabKeep` across a `DFB` step** (the hypotheses of a64's `ArmQI.ofDFB`). -/
theorem TabKeep.ofDFB {Ko : Set Nat} {Bw : U64 → Prop}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs (L.curW s) Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b) : TabKeep st s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  refine TabKeep.ofW hvr d.w fun b hd => ?_
  rcases hd with hd | hw
  · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
  · obtain ⟨ptr, z, hp, hz, h1, h2⟩ := (hBw b hw).2.1
    exact fun ha => frObj_notAsW hks F.ksw hp hz h1 h2 ha

/-- **`TabKeep` across a `DmW` step** (the hypotheses of a64's `ArmQI.ofDM`). -/
theorem TabKeep.ofDM
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (w : WritesIn st s s' (DmW st H Cs s)) : TabKeep st s s' := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  refine TabKeep.ofW hvr w fun b hd => ?_
  rcases hd with hd | hd
  · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
  · exact fun ha => K8.KW.notAsWE P.heap F hvr hks (fun _ he => he) (fun c hc => q.nodes c hc) hd ha

end wrap

/-! ## The S1a column at a fixed heap and slot set -/

variable (st) in
/-- **The S1a column at a fixed heap and slot set** (module docstring; existing facts only). -/
structure S1aArmCol (H : Heap) (Cs OS Vc Ub : Set U64) (s : S) : Prop where
  case : S1aCase st H Cs OS s
  kb : KsBridge st H OS Ub s
  nt : NtOffU H Ub
  pool : UbPoolT st Ub s
  vh : VcH H Vc

/-- `PlaceA`'s non-user fields (`placeNU_of`). -/
theorem S1aArmCol.placeNU {s : S} (C : S1aArmCol st H Cs OS Vc Ub s) (Pp : Set U64) :
    PlaceNU H OS (PoolSet st Pp s) s :=
  placeNU_of C.case Pp

/-- **A `TabKeep` step keeps the column** (module docstring). -/
theorem S1aArmCol.ofTab {s s' : S} (h : TabKeep st s s') (C : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc Ub s' :=
  ⟨⟨C.case.slot, C.case.ts, PoolOff.ofTab h.1 h.2 C.case.po,
      PoolObj.of_tab h.1 (fun j => Or.inl (by have e := h.2 j; rwa [h.1] at e)) C.case.pobj⟩,
    C.kb.ofKsb h.1, C.nt, fun i => by rw [h.2 i]; exact C.pool i, C.vh⟩

/-! ## One lifter per wrapper -/

section lift
variable {Rp Nt Vc' Ub' Pt' : Set U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {slot : U64} {s : S} {α β : Type _} {m : Result (α × S × β)} {Ac' : Set U64}

/-- **The DF lifter**: an arm's `DF ∧ BlkOK` post gives the column across it. -/
theorem S1aArmCol.liftDF {Ko : Set Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (h : m ⦃ r => DF st H Cs (L.curW s) Ko s r.2.1 ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ⦄) :
    m ⦃ r => S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  WP.spec_mono h fun _ d => S1aArmCol.ofTab (TabKeep.ofDF D P B hvr d.1)

/-- **The DFB lifter**: an arm's `(SysL ∧ SymL) ∧ BlkOK ∧ DFB` post gives the column across it. -/
theorem S1aArmCol.liftDFB {Ko : Set Nat} {Bw : U64 → Prop}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (hBw : ∀ b, Bw b → FrBw H OS b)
    (h : m ⦃ r => (SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ∧
      DFB st H Cs (L.curW s) Ko Bw s r.2.1 ⦄) :
    m ⦃ r => S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  WP.spec_mono h fun _ d => S1aArmCol.ofTab (TabKeep.ofDFB D P B hvr hks d.2.2 hBw)

/-- **The DM lifter**: an arm's `DmPost` gives the column across it. -/
theorem S1aArmCol.liftDM
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (h : m ⦃ r => DmPost st H Cs OS ia ie Ac' s r.2.1 ⦄) :
    m ⦃ r => S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  WP.spec_mono h fun _ d => S1aArmCol.ofTab (TabKeep.ofDM D P B hvr hks d.w)

end lift

/-! ## The arms of a64 gens 140 / 141 (instances) -/

section arms
variable {Rp Nt Vc' Ub' Pt' : Set U64} {sl : U64} {s : S}

/-- Domain (MdbLiveX's `domain.decode.dfK`). -/
theorem domain.decode.s1aCol (hA : P0.ArchTotal ar) (a : A) (lbl len buf : U64)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') :
    domain.decode st ar s a lbl len buf extra ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (domain.decode.dfK hA s a lbl len buf extra D)

/-- IRQ Ack (MdbLiveX's `ackDFK`). -/
theorem interrupt.decode_irq_handler.ack_s1aCol (hA : P0.ArchTotal ar) {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (a : A) {lbl : U64} (irq : U64)
    (hl : lbl = fl4_abi.label.IRQAckIRQ) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (interrupt.decode_irq_handler.ackDFK hA D a irq hl)

section tcb
variable {a : A} {lbl t len buf : U64} {call : Bool} {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- TCB SetTLSBase (MdbLiveX's `tlsDFK`). -/
theorem tcb.decode.tls_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hl : lbl = fl4_abi.label.TCBSetTLSBase) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (tcb.decode.tlsDFK hA D hl)

/-- TCB SetPACKeys (MdbPacL's `pacDFK`). -/
theorem tcb.decode.pac_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hl : lbl = fl4_abi.label.TCBSetPACKeys) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (tcb.decode.pacDFK hA D hl)

/-- TCB SetFlags (MdbRegL's `flagsDFK`). -/
theorem tcb.decode.flags_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hl : lbl = fl4_abi.label.TCBSetFlags) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (tcb.decode.flagsDFK hA D hl)

/-- TCB ReadFPU (MdbFpuL's `readFpuLK`, the DFB wrapper). -/
theorem tcb.decode.readFpu_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (hl : lbl = fl4_abi.label.TCBReadFPU) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDFB D P B hvr hks (fun _ h => h) (tcb.decode.readFpuLK hA D P B Y hl)

/-- TCB UnbindNotification (MdbDfM's `unbindNLK`, the DM wrapper). -/
theorem tcb.decode.unbindN_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBUnbindNotification) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDM D P B hvr hks (tcb.decode.unbindNLK hA D P B Y hSA hcap hl)

end tcb

/-- VCPU ReadReg (MdbVcRdL's `decode_read_reg.dfK`). -/
theorem vcpu.decode_read_reg.s1aCol (hA : P0.ArchTotal ar) {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (a : A) (vc len : U64) (call : Bool)
    (buf : U64) :
    vcpu.decode_read_reg st ar s a vc len call buf ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDF D P B hvr (vcpu.decode_read_reg.dfK hA D a vc len call buf)

section sc
variable {a : A} {lbl p b : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- SchedContext UnbindObject / Unbind (MdbDfM's `unbindLK`). -/
theorem schedcontext.decode.unbind_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st sl s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDM D P B hvr hks (schedcontext.decode.unbindLK hA D P B Y hSA hcap hl)

/-- SchedContext Consumed (MdbDfM's `consumedLK`). -/
theorem schedcontext.decode.consumed_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st sl s = ok (.SchedContext p b))
    (hl : lbl = fl4_abi.label.SchedContextConsumed) :
    schedcontext.decode st ar s a lbl p call extra ⦃ r =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub r.2.1 ⦄ :=
  S1aArmCol.liftDM D P B hvr hks (schedcontext.decode.consumedLK hA D P B Y hSA hcap hl)

end sc

end arms

end ST
end R
end W7

end

end Fl4ProofsA64.P1
