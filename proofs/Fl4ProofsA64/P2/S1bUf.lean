/-
# P2 (AArch64, A64-P3 gen 7, stage S1b): vmF's `uf` [J] discharged at the `Ub` bridge layout

`VmFPremA.uf` (`P2/E2EFl4A.lean`) asks that the VM-fault path's `Pre` (`VmPre`), the locks and the sets `VmRS` /
`VmWS` / `VmDS` survive an aligned write of a user word at **every** `VmPre` state of the index. The x86_64
counterpart is `Fl4Proofs/P2/E2EPW11J10.lean` (`vmPre_wrX`, `vmF_uf_of`); this is AArch64's port over the gen-6
bridge (`P2/S1bUb.lean`: `K = layoutA … Ub`, the index's sets P1's, `LayIxb`).

The port differs in one point: x86_64 moves the facts along an agreement on the layout's non-user words (`NU`), which
needs P3's bundle (`SlJAt`) for each frame (`bxi_userJ`, `nuNodeAt`, `nuAsid`). Here the written word is a P1
**`UsrW`** word (`LayIxb.usrW`, `VcTy.usr`), and the two states agree on **every aligned word but the written one**
(`Nb b`, `Agr st (Nb b)`): a write of `b` and `update_timestamp` from two such states (`ut_agU`, P2's `agr_ut`) keep
it. Every frame then follows from `UsrW` (as gen 5's `S1bUserWr`) and from the read set of the entry state
(`vm_rdOf`'s `VmRd`, whose words are off `K.user`, hence `Nb b`: `agr_rsU`).

* **Locks** by the record's new **`kd`** [P] (`KernDetA K.user i.Locks s`, x86_64's `KernDetS`): `KernDetA.wr` (both in
  `P2/KernDetA.lean` since gen 8, with `kd`'s discharge `kd_of_reads_Ub`).
* **`VmRS` / `VmWS` / `VmDS`** (in `vmPre_wrUb`): `own` reads no user word (P2's `own_wr_user`, with the layout's
  `RegionOK` / `UserOK` from `LayWb.lay`), the core and kernel base are kept.
* **`VmPre`'s fields at the written state** (`vmPre_wrUb`): `bxi` (`bxi_wrU`), `rv` (`runVcpuInv_wrU`), `curAff` /
  `csc` / `cscCore` / `tmc` (`cur_wrU`, `usr_tcb`, `usr_node`, `usr_scCore`), `tab` (the table words are `VmRS`
  words, so no user word), the layout fields (state-free, or the kernel base and the core).
* **The `update_timestamp` commutation** (`ut_agU`): `update_timestamp` from `L.wr X b v` ends at a state agreeing
  on `Nb b` with the run from `X`, at the same Arch state (the two clock words are node words of `X`, no `UsrW`
  word). Then `hyp` by **`vmFootHyps_agU`** (`BXI` by `bxi_agU`: P1's `bufw_xfer` along the agreement, as
  `BXI.userWr`; the handler cap by its slot words, `VmRd.fh`; the IPC buffers by `lookup_buf_agree`, TCB words;
  `AsidOff` by the table words), `glue` by the handler cap, `lk` / `hyt` by moving the fault checks back with P2's
  **`vm_checks_back`** (the A64 `vm_chk_back`) along the `VmRS`-agreement; the handler's `YIELD_TO` is a TCB word.
* **`vmF_uf_Ub`**: `VmFPremA.uf` at a `LayIxb` index (`Ub` bridge layout, the index's sets P1's) from `kd`;
  **`VmFPremAb`** (`ix` [J], `mA` [J], `kd` [P]; no `lay`, no `uf`) and **`VmFPremAb.toA`**.
* Gen 9: **`VmFPremAc`** (`ix` [J], `mA` [J], `rd` [P] = `LkKernelReadsA K i.Locks`, the ruled read-locality, in
  place of `kd`), **`VmFPremAc.toB : VmFPremAb`** (`kd_of_kernelReads_Ub`) and `VmFPremAc.toA`.

Premises: `VmFPremAb.kd` [P] (new; the docstring argues it), `VmFPremAb.ix` [J] (`LayIxb`: S1a's `EntryInvA`,
`PlaceA`, `UbA`), `VmFPremAb.mA` [J] (as `VmFPremA.mA`), and the global `MasksWr` [P] (`P2/E2E.lean`, the top's
`hm`) as a hypothesis. No existing statement changed.
-/
import Fl4ProofsA64.P2.S1bUb
import Fl4ProofsA64.P2.VmDec
import Fl4ProofsA64.P2.AccessVcpuRun
import Fl4ProofsA64.P2.E2EFl4A
import Fl4ProofsA64.P2.KernDetA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK own fld oAFFINITY)
open Fl4ProofsA64.P2.PathObl (VmPre VmFootHyps VmRS VmWS VmDS TabRd tmA RPerm WPerm GateOnly VmRd Agr agr_ut
  vm_rdOf vm_checks_back own_wr_user np_of_ksb ep_head_ok)

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop}

/-! ## The agreement off the written word -/

/-- An aligned word other than `b`. -/
def Nb (b y : U64) : Prop := Aligned y ∧ y ≠ b

/-- A write of `b` agrees with its state off `b`. -/
theorem agr_wrU (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {X : S} {b : U64} (hba : Aligned b) (v : U64) :
    Agr st (Nb b) X (L.wr X b v) :=
  ⟨L.cpu_wr _ _ _, L.ksb_wr _ _ _, hm _ _ _, fun _ hy => mem_wr_ne' hba hy.1 (Ne.symm hy.2)⟩

/-- An agreement off a user word is one on any `VmRS` (its words are off `K.user`). -/
theorem agr_rsU {X Y Y' : S} {b : U64} (hb : b ∈ K.user) (G : Agr st (Nb b) Y Y') :
    Agr st (VmRS (st := st) K Locks X) Y Y' :=
  ⟨G.cpu, G.ksb, G.masks, fun y hy => G.mem y ⟨hy.1, fun e => hy.2.1 (by rw [e]; exact hb)⟩⟩

/-- **`BXI` across an agreement off a `UsrW` word** (P1's `bufw_xfer`, as `BXI.userWr`). -/
theorem bxi_agU {Y Y' : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac Y) (hU : UsrW st T Cs H Sg Scs Z Y b)
    (G : Agr st (Nb b) Y Y') : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac Y' :=
  BlkOK.bxi (bufw_xfer (U := {b}) (BXI.blk h) (fun b' hb' => by rw [hb']; exact hU)
    (⟨G.ksb, G.cpu, fun y hy hn => G.mem y ⟨hy, fun e => hn (Or.inr e)⟩⟩ : WritesIn st Y Y' (XferFoot T {b}))).1

/-- A TCB word of `T` is kept by an agreement off a `UsrW` word. -/
theorem tcb_agU {Y Y' : S} {b t : U64} (hU : UsrW st T Cs H Sg Scs Z Y b) (G : Agr st (Nb b) Y Y')
    (hT : TcbPlaced T) (ht : t ∈ T) {o : U64} (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    L.mem Y' (core.num.U64.wrapping_add t o) = L.mem Y (core.num.U64.wrapping_add t o) :=
  G.mem _ ⟨field_aligned (hT t ht) ho h8, fun e => out_ne_field hU.out ht (hT t ht) ho (by rw [e])⟩

variable {A : Type} {ar : machine.Arch A}

/-- **The `update_timestamp` commutation** (module docstring): a run from a state agreeing off a `UsrW` word ends
agreeing off it with the run from `X`, at the same Arch state. -/
theorem ut_agU (hA : P0.ArchTotal ar) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {X X' : S} {b : U64} {T' : Set U64}
    (hN : NodePlaced st T' X (L.cpu X)) (hU : UsrW st T Cs H Sg Scs Z X b) (hc : L.cpu X ∈ Cs)
    (G : Agr st (Nb b) X X') {a a1 : A} {s1' : S} (eu' : sched.update_timestamp st ar X' a = ok (s1', a1)) :
    ∃ s1, sched.update_timestamp st ar X a = ok (s1, a1) ∧ Agr st (Nb b) s1 s1' ∧ L.ksb s1 = L.ksb X := by
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have hN' : NodePlaced st T' X' (L.cpu X') := by rw [G.cpu]; exact np_of_ksb hN G.ksb
  have eu := update_timestamp_ok ar hN hn
  rw [update_timestamp_ok ar hN' hn] at eu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff eu')
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Nb b (L.nodeAt X (L.cpu X) o) := fun o ho h8 =>
    ⟨nodeAt_aligned hN ho h8, fun e => by
      have hv := nodeAt_val hN ho
      have ho' := hU.out.2.2 _ hc
      rw [e] at hv
      omega⟩
  exact ⟨_, eu, agr_ut hm (fun _ h => h.1) G (nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) n, utW_ksb X n⟩

/-- **`VmFootHyps` across an agreement off a `UsrW` word** (module docstring), given a read set `Rr` of `s1` off
the word (`VmRd`: the current thread, the handler slot) and the ASID-table words off it. -/
theorem vmFootHyps_agU {s1 s1' : S} {b : U64} (hU : UsrW st T Cs H Sg Scs Z s1 b) (G : Agr st (Nb b) s1 s1')
    {Rr : U64 → Prop} (hRb : ∀ y, Rr y → Nb b y) (D : VmRd (st := st) Rr T s1)
    (htab : ∀ hi : U64, hi.val < 128 → Nb b (atAF (L.ksb s1) hi))
    (h : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z s1) : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z s1' := by
  have h0 := h.bxi.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have ecur : L.curW s1' = L.curW s1 := by
    show L.mem s1' (L.nodeAt s1' (L.cpu s1') layout.node.CUR_THREAD) =
      L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD)
    rw [G.node]
    exact G.mem _ (hRb _ (D.nd _ (by rw [curth_val]; omega) (by rw [curth_val])))
  refine ⟨bxi_agU h.bxi hU G, ?_, ?_, fun b' hb' => ⟨(h.user b' hb').1.ksb G.ksb, (h.user b' hb').2⟩, ?_, ?_⟩
  · rw [ecur, stA_eq, tcb_agU (t := L.curW s1) hU G hT h0.curT (o := 3328#u64) (by simp) (by simp), ← stA_eq]
    exact h.nb
  · have hc := h.cap
    have hfh := D.fh _ (tcb_slot_val (L.curW s1) layout.tcb.SLOT_FAULT_HANDLER)
    rw [ecur]
    rw [tcb_slot_val, WP.spec_ok] at hc ⊢
    have ecap : obj.Slot.cap st (slotIdx (L.curW s1) layout.tcb.SLOT_FAULT_HANDLER) s1' =
        obj.Slot.cap st (slotIdx (L.curW s1) layout.tcb.SLOT_FAULT_HANDLER) s1 := by
      unfold obj.Slot.cap
      rw [L.read_pair_eq, L.read_pair_eq, G.mem _ (hRb _ hfh.1), G.mem _ (hRb _ hfh.2)]
    rw [ecap]
    exact hc
  · intro y hy
    have ht' : TcbAddr y := hT y hy
    have e1 : L.mem s1' (ibA y) = L.mem s1 (ibA y) := tcb_agU hU G hT hy (o := 3512#u64) (by simp) (by simp)
    have e2 : L.mem s1' (sbA y) = L.mem s1 (sbA y) := by
      rw [sbA_field ht']; exact tcb_agU hU G hT hy (o := 64#u64) (by simp) (by simp)
    have e3 : L.mem s1' (core.num.U64.wrapping_add (sbA y) 8#u64) =
        L.mem s1 (core.num.U64.wrapping_add (sbA y) 8#u64) := by
      rw [sbA8_field ht']; exact tcb_agU hU G hT hy (o := 72#u64) (by simp) (by simp)
    rw [lookup_buf_agree e1 e2 e3]
    exact h.buf y hy
  · intro hi hhi
    rw [G.ksb, G.mem _ (htab hi hhi)]
    exact h.asid hi hhi

/-- **`VmPre` and the sets across a write of a `UsrW` user word at any `VmPre` state** (the locks kept; module
docstring). -/
theorem vmPre_wrUb (hA : P0.ArchTotal ar) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {X : S}
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks X) {b : U64} (hU : UsrW st T Cs H Sg Scs Z X b)
    (hb : b ∈ K.user) (hK : RegionOK K) (hUK : Fl4ProofsA64.P2.E2E.UserOK K) (v : U64)
    (hl : Locks (L.wr X b v) = Locks X) :
    VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr X b v) ∧
      VmRS (st := st) K Locks (L.wr X b v) = VmRS (st := st) K Locks X ∧
      VmWS (st := st) K Locks (L.wr X b v) = VmWS (st := st) K Locks X ∧
      VmDS (st := st) (L.wr X b v) = VmDS (st := st) X := by
  have hba : Aligned b := hU.out.1
  have h0 := P.bxi.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hc : L.cpu X ∈ Cs := h0.cur
  have hN := P.np
  obtain ⟨ec, es⟩ := cur_wrU P.bxi hU v
  have G := agr_wrU hm (X := X) hba v
  have hRb : ∀ y, VmRS (st := st) K Locks X y → Nb b y := fun y hy =>
    ⟨hy.1, fun e => hy.2.1 (by rw [e]; exact hb)⟩
  have eo : own K (L.mem (L.wr X b v)) = own K (L.mem X) := own_wr_user hK hUK hb hba
  have eR : VmRS (st := st) K Locks (L.wr X b v) = VmRS (st := st) K Locks X := by
    funext x; simp only [VmRS, RPerm, GateOnly, eo, hl, L.cpu_wr]
  have eW : VmWS (st := st) K Locks (L.wr X b v) = VmWS (st := st) K Locks X := by
    funext x; simp only [VmWS, WPerm, eo, hl, L.cpu_wr]
  have eD : VmDS (st := st) (L.wr X b v) = VmDS (st := st) X := by
    funext x; simp only [VmDS, L.cpu_wr, nodeAt_wr]
  -- the runs of `update_timestamp` from the written state
  have UT : ∀ a s1' a1, sched.update_timestamp st ar (L.wr X b v) a = ok (s1', a1) →
      ∃ s1, sched.update_timestamp st ar X a = ok (s1, a1) ∧ Agr st (Nb b) s1 s1' ∧ L.ksb s1 = L.ksb X ∧
        VmRd (st := st) (VmRS (st := st) K Locks X) T s1 ∧ L.curW s1' = L.curW s1 := by
    intro a s1' a1 eu'
    obtain ⟨s1, eu, G1, k1⟩ := ut_agU hA hm hN hU hc G eu'
    have D := vm_rdOf hA P eu
    refine ⟨s1, eu, G1, k1, D, ?_⟩
    show L.mem s1' (L.nodeAt s1' (L.cpu s1') layout.node.CUR_THREAD) =
      L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD)
    rw [G1.node]
    exact G1.mem _ (hRb _ (D.nd _ (by rw [curth_val]; omega) (by rw [curth_val])))
  -- the dequeued handler of accepted checks is a thread of `T`
  have hdT : ∀ {s1 : S} {ptr badge dest r : U64}, VmRd (st := st) (VmRS (st := st) K Locks X) T s1 →
      FaultChecks st s1 (L.curW s1) ptr badge dest r → dest ∈ T := by
    intro s1 ptr badge dest r D C
    obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
    obtain ⟨-, -, hd⟩ := D.ep sl ptr badge x y g gr hsl hcap
    have hep := C.ep
    rw [eq_of_spec_fd (obj.Ep.state.spec s1 ptr)] at hep
    have hhd := C.head
    rw [ep_head_ok] at hhd
    have edest : L.mem s1 (epHeadA ptr) = dest := ok_inj_ff hhd
    exact edest ▸ hd (ok_inj_ff hep)
  have eA : ∀ t ∈ T, L.mem (L.wr X b v) (affA t) = L.mem X (affA t) := fun t ht =>
    usr_tcb hU hT ht (o := 3520#u64) (by simp) (by simp) v
  refine ⟨⟨bxi_wrU P.bxi hU v, P.lay, by rw [L.ksb_wr]; exact P.kb, by rw [L.cpu_wr]; exact P.nc, P.hT, ?_, ?_,
    by rw [es]; exact P.csc, P.hSc, ?_, ?_, P.hEp, ?_, ?_, P.hRp, ?_, ?_, runVcpuInv_wrU P.rv hT hU v⟩, eR, eW, eD⟩
  · -- curAff
    rw [ec, L.cpu_wr, eA (L.curW X) h0.curT]; exact P.curAff
  · -- glue
    intro a s1' a1 sl ptr badge x y g gr eu' hsl hcap
    obtain ⟨s1, eu, G1, -, D, ecur⟩ := UT a s1' a1 eu'
    rw [ecur] at hsl
    have hfh := D.fh sl hsl
    have ecap : obj.Slot.cap st sl s1' = obj.Slot.cap st sl s1 := by
      unfold obj.Slot.cap
      rw [L.read_pair_eq, L.read_pair_eq, G1.mem _ (hRb _ hfh.1), G1.mem _ (hRb _ hfh.2)]
    rw [ecap] at hcap
    rw [hl]
    exact P.glue a s1 a1 sl ptr badge x y g gr eu hsl hcap
  · -- cscCore
    rw [es, L.cpu_wr, usr_scCore hU P.bxi.2.2.1.1 P.bxi.2.2.1.2.2.cur v]; exact P.cscCore
  · -- tmc
    intro h1
    have etm : L.mem (L.wr X b v) (tmA (L := L) (L.wr X b v)) = L.mem X (tmA (L := L) X) := by
      show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
      rw [nodeAt_wr, L.cpu_wr]
      exact usr_node hU hN hc (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) v
    rw [etm] at h1 ⊢
    have hmT := (P.tmcT h1).1
    have ed : L.mem (L.wr X b v) (tdA (L.mem X (tmA (L := L) X))) = L.mem X (tdA (L.mem X (tmA (L := L) X))) :=
      usr_tcb hU hT hmT (o := 3528#u64) (by simp) (by simp) v
    have eh : L.mem (L.wr X b v) (thA (L.mem X (tmA (L := L) X))) = L.mem X (thA (L.mem X (tmA (L := L) X))) :=
      usr_tcb hU hT hmT (o := 3568#u64) (by simp) (by simp) v
    rw [ed, eh, L.cpu_wr]
    exact P.tmc h1
  · -- hyp
    intro a s1' a1 eu'
    obtain ⟨s1, eu, G1, k1, D, -⟩ := UT a s1' a1 eu'
    exact vmFootHyps_agU (hU.ksb k1) G1 hRb D (fun hi hhi => by rw [k1]; exact hRb _ (P.tab hi hhi).1)
      (P.hyp a s1 a1 eu)
  · -- lk
    intro a s1' a1 ptr badge dest r eu' C'
    obtain ⟨s1, eu, G1, -, D, ecur⟩ := UT a s1' a1 eu'
    rw [ecur] at C'
    have C := vm_checks_back hm (fun _ h => h.1) ar a D (agr_rsU hb G1) C'
    rw [hl]
    exact P.lk a s1 a1 ptr badge dest r eu C
  · -- hyt
    intro a s1' a1 ptr badge dest r eu' C'
    obtain ⟨s1, eu, G1, -, D, ecur⟩ := UT a s1' a1 eu'
    rw [ecur] at C'
    have C := vm_checks_back hm (fun _ h => h.1) ar a D (agr_rsU hb G1) C'
    have ey : L.mem (L.wr X b v) (yieldA dest) = L.mem X (yieldA dest) :=
      usr_tcb hU hT (hdT D C) (o := 3472#u64) (by simp) (by simp) v
    rw [ey]
    exact P.hyt a s1 a1 ptr badge dest r eu C
  · -- tab
    rw [eR]
    intro hi hhi
    have ht := P.tab hi hhi
    rw [L.ksb_wr, mem_wr_ne' hba ht.1.1 (fun e => ht.1.2.1 (by rw [← e]; exact hb))]
    exact ht

end

/-! ## The lock premise and vmF's `uf` -/

section uf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable {T Cs Sg Scs : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}

/-- A `LayIxb` layout is a `LayWb` one. -/
theorem LayIxb.layWb (h : LayIxb st K T Cs H Sg Scs Z) : ∃ Vc, LayWb st Vc K := by
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, e, E, P, W, hcs, hn, -⟩ := h
  exact ⟨Vc, σ, H, Cs', OS, U, Ac, Pp, Tb, Lv, n, Ub, e, E, P, W, hcs, hn⟩

variable {A : Type} {ar : machine.Arch A}

/-- **`VmFPremA.uf`** [J] **discharged** at a bridge-layout index at `Ub` (`LayIxb`: `K = layoutA … Ub`, the index's
`T` / `Sg` / `Scs` / `Z` / `H` P1's), given `kd` [P] and the global `MasksWr` [P]. -/
theorem vmF_uf_Ub (hA : P0.ArchTotal ar) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {i : E2EA.VmFArgA S}
    (hI : LayIxb st K i.T i.Cs i.H i.Sg i.Scs i.Z) (kd : ∀ s, KernDetA (L := L) K.user i.Locks s) :
    ∀ s b v, VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s →
      b ∈ K.user → Aligned b →
      VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks (L.wr s b v) ∧
        i.Locks (L.wr s b v) = i.Locks s ∧
        VmRS (st := st) K i.Locks (L.wr s b v) = VmRS (st := st) K i.Locks s ∧
        VmWS (st := st) K i.Locks (L.wr s b v) = VmWS (st := st) K i.Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s := by
  intro s b v hP hb hba
  have hl := (kd s).wr hb hba v
  obtain ⟨Vc, hW⟩ := hI.layWb
  obtain ⟨hK, hUK, -, -, -⟩ := hW.lay
  obtain ⟨h1, h2, h3, h4⟩ := vmPre_wrUb hA hm hP (hI.usrW hP.kb.symm hb) hb hK hUK v hl
  exact ⟨h1, hl, h2, h3, h4⟩

variable (st ar) in
/-- **vmF's record at a `Ub` bridge layout, without `lay` and `uf`** (module docstring). -/
structure VmFPremAb (i : E2EA.VmFArgA S) (K : KLayout) (m : U64 → U64) : Prop where
  /-- [J] (S1a: `EntryInvA`, `PlaceA`, `UbA` at some state) the layout is the `Ub` bridge layout and the index's sets
  are P1's. -/
  ix : LayIxb st K i.T i.Cs i.H i.Sg i.Scs i.Z
  /-- [J] `ko`'s memory agrees on TCB affinity words (`VmFPremA.mA`, verbatim). -/
  mA : ∀ s, VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- **`kd`** [P] (x86_64 `VmFPremB.kd`, `KernDetS`): the locks are determined by the core, the kernel base and the
  aligned words off `K.user`. Why: `i.Locks s` is the set of objects fl4-sync's `local_vm_fault` holds on this core
  (`crates/fl4-sync/src/lib.rs`, `held_objects`); the lock words live in the kernel's own memory (the objects' lock
  words and the per-core node), never in user frames (`K.user = Ub`, P1's user-frame words), so a user-mode write
  cannot change which objects are held. -/
  kd : ∀ s, KernDetA (L := L) K.user i.Locks s

/-- **`VmFPremA` from `VmFPremAb`** (`lay` from `LayWb.lay`, `uf` from `vmF_uf_Ub`). -/
theorem VmFPremAb.toA (hA : P0.ArchTotal ar) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {i : E2EA.VmFArgA S}
    {m : U64 → U64} (h : VmFPremAb st ar i K m) : E2EA.VmFPremA st ar i K m :=
  ⟨(Classical.choose_spec h.ix.layWb).lay.2.2.1, h.mA, vmF_uf_Ub hA hm h.ix h.kd⟩

variable (st ar) in
/-- **vmF's record at a `Ub` bridge layout, `kd` replaced by the read-locality** (A64-P3 gen 9; module docstring):
`VmFPremAb` with `kd` [P] replaced by `rd` [P] (`LkKernelReadsA`, `P2/KernDetA.lean`). -/
structure VmFPremAc (i : E2EA.VmFArgA S) (K : KLayout) (m : U64 → U64) : Prop where
  /-- [J] (S1a: `EntryInvA`, `PlaceA`, `UbA` at some state) the layout is the `Ub` bridge layout and the index's sets
  are P1's (`VmFPremAb.ix`, verbatim). -/
  ix : LayIxb st K i.T i.Cs i.H i.Sg i.Scs i.Z
  /-- [J] `ko`'s memory agrees on TCB affinity words (`VmFPremA.mA`, verbatim). -/
  mA : ∀ s, VmPre st ar K i.T i.Cs i.Ω i.U i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks s →
    ∀ d, K.heap d = some .tcb → m (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)
  /-- **`rd`** [P] (ruled 2026-11-30): the lock map reads only aligned kernel words, off P1's object memory or in the
  kernel-state block (`LkKernelReadsA`, whose docstring gives the justification: fl4-store's lock `static TABLE` is
  kernel-image static data outside `K.heap.omega`; `LkKernelReadsA.ghost` for a ghost lock map). -/
  rd : LkKernelReadsA (L := L) K i.Locks

/-- **`VmFPremAb` from `VmFPremAc`** (`kd` from `rd` by `kd_of_kernelReads_Ub`). -/
theorem VmFPremAc.toB {i : E2EA.VmFArgA S} {m : U64 → U64} (h : VmFPremAc st ar i K m) : VmFPremAb st ar i K m :=
  ⟨h.ix, h.mA, kd_of_kernelReads_Ub h.ix h.rd⟩

/-- **`VmFPremA` from `VmFPremAc`** (`VmFPremAc.toB`, then `VmFPremAb.toA`). -/
theorem VmFPremAc.toA (hA : P0.ArchTotal ar) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) {i : E2EA.VmFArgA S}
    {m : U64 → U64} (h : VmFPremAc st ar i K m) : E2EA.VmFPremA st ar i K m :=
  h.toB.toA hA hm

end uf

end

end Fl4ProofsA64.P2.S1b
