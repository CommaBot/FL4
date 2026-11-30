/-
# P2 (P2-A64S gen 6, AArch64): the accepted trap arm runs on `guard st (NU K) ⊤`

AArch64's own text for x86_64 `SlOnceN`'s `fltAcc_nuT` / `sl_trap_acc_guardN` (AArch64's `FltAcc` carries the tail's
`VmTailAcc` with `set_vm_root`'s `VmRootR`, the bound-VCPU word, and `guard_acc` takes `VmFootHyps` / `RunVcpuInv`):

* **`vmRootR_nu`**: `set_vm_root d`'s words at the prefix state are `NU` (`vmRootR_sl` at `NU K`: the TCB words by
  `RegionOKX`, the kernel root, ASID table and pools by `slAccC_nu`, i.e. `SlNUK`);
* **`fltAcc_nuT`**: the accepted trap arm's read words are `NU` (`FltAcc (NU K) ⊤`, `fltAcc_wn`'s facts);
* **`sl_trap_acc_guardN`**: an accepted trap arm runs on `guard st (NU K) ⊤` (`guard_acc` at `R := NU K`).

No premises beyond the entry facts (`SlOF`, P2/SlNUA.lean).
-/
import Fl4ProofsA64.P2.SlOnceN
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : I64} {found : U64 × U64}
  {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- **`set_vm_root d`'s words at the prefix state are `NU`** (`vmRootR_sl` at `NU K`), for a heap TCB `d` of `T`
running no VCPU. -/
theorem vmRootR_nu (hA : P0.ArchTotal ar) {s : S} (B : SlNB (L := L) K s)
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hh : SlHere (st := st) K Z Scs found s) (Ai : SlAccIn (st := st) ar K Locks Z Scs found s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {d : U64} (hdT : d ∈ T) (hdt : K.heap d = some .tcb)
    (hrv : L.mem X (runVcpuA d) = 0#u64) : VmRootR (L := L) (NU K) X d := by
  have C := slAccC_nu ar hA B E Hh Ai LP
  have hX := B.rx
  obtain ⟨⟨Q, Rq, hSQ⟩, -, -, hSg, -⟩ := E.hI a X a1 LP
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hΩ := hSQ.omega
  have hdA := hSQ.tcbs d hdT
  have hAs := E.hAs a X a1 LP
  have hct : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
  have hkr : core.num.U64.wrapping_add (L.ksb X) layout.ks.KERNEL_ROOT ∈ Ω :=
    hSg.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  have hv8 : core.num.U64.wrapping_add (vtA d) 8#u64 = fld d 40#u64 := by
    rw [vtA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  have hh8 : core.num.U64.wrapping_add (hvA d) 8#u64 = fld d 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  have tw : ∀ o : U64, 224 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → NU K (core.num.U64.wrapping_add d o) :=
    fun o h1 h2 h3 => nu_tcb hX hdt h1 h2 h3
  have hvt := nu_tslot B.rok hX hdt (i := layout.tcb.SLOT_VTABLE) (by simp [layout.tcb.SLOT_VTABLE])
  rw [← vtA_slot] at hvt
  -- (224 ruling) slot 6 (`SLOT_HIGH_VSPACE`, TCB offsets 192–223) is a capability slot, read as `VTABLE`'s
  have hhv := nu_tslot B.rok hX hdt (i := layout.tcb.SLOT_HIGH_VSPACE) (by simp [layout.tcb.SLOT_HIGH_VSPACE])
  rw [show slotIdx d layout.tcb.SLOT_HIGH_VSPACE = hvA d by unfold hvA slotIdx layout.cte.SIZE; rfl] at hhv
  have hne : ∀ b, VmRdW (L := L) X d b → L.nodeAt X (L.cpu X) layout.node.CUR_TIME ≠ b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact node_ne_field hN hct hdT hdA (show (3664#u64 : U64).val < 4096 by simp)
    · rw [vtA_eq]; exact node_ne_field hN hct hdT hdA (show (32#u64 : U64).val < 4096 by simp)
    · rw [hv8]; exact node_ne_field hN hct hdT hdA (show (40#u64 : U64).val < 4096 by simp)
    · rw [hvA_eq]; exact node_ne_field hN hct hdT hdA (show (192#u64 : U64).val < 4096 by simp)
    · rw [hh8]; exact node_ne_field hN hct hdT hdA (show (200#u64 : U64).val < 4096 by simp)
    · exact fun e => out_ne_node (hΩ _ hkr) hcC hN hct (congrArg UScalar.val e)
    · rw [stA_eq]; exact node_ne_field hN hct hdT hdA (show (3328#u64 : U64).val < 4096 by simp)
    · exact node_ne_field hN hct hdT hdA (show (3672#u64 : U64).val < 4096 by simp)
    · exact fun e => out_ne_node (hΩ _ (hAs hi hhi).1) hcC hN hct (congrArg UScalar.val e)
    · exact fun e => out_ne_node (hΩ _ ((hAs hi hhi).2.2 hne0 lo hlo).1) hcC hN hct (congrArg UScalar.val e)
  have hR : ∀ b, VmRdW (L := L) X d b → NU K b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact tw 3664#u64 (by simp) (by simp) (by simp)
    · exact hvt.1
    · exact hvt.2
    · exact hhv.1
    · exact hhv.2
    · exact C.kr
    · rw [stA_eq]; exact tw 3328#u64 (by simp) (by simp) (by simp)
    · exact tw 3672#u64 (by simp) (by simp) (by simp)
    · exact (C.tab hi hhi).1
    · exact (C.tab hi hhi).2 lo hlo hne0
  exact vmRootR_of hrv ⟨nodeAt_aligned hN hct (by simp [layout.node.CUR_TIME]), hne⟩
    fun b hb => ⟨(hR b hb).1, hR b hb⟩

set_option maxHeartbeats 4000000 in
/-- **The accepted trap arm's read words are `NU`** (AArch64's `FltAcc` at `NU K`, writes unconstrained). -/
theorem fltAcc_nuT (hA : P0.ArchTotal ar) {s : S} (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hS : SlTrap st s) {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {ptr badge dest r : U64}
    (hc : FaultChecks st X (L.curW s) ptr badge dest r) :
    FltAcc (L := L) K.heap.scBits (NU K) (fun _ => True) X (L.curW s) ptr dest r := by
  have B := F.B
  have E := F.E
  have Hh := F.Hh
  have hK := B.rok
  have hX := B.rx
  have C := slAccC_nu ar hA B E Hh F.Ai LP
  obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have hc0 := E.hSt.1
  obtain ⟨hep, -⟩ := trap_ep ar hA E F.N F.I hS LP hc
  obtain ⟨hdt, -, -, -⟩ := E.hSd hS a X a1 LP hc
  have ecw := lp_cur ar hA E.hT E.hN E.hcT LP
  have hF := E.hF hS a X a1 LP
  have hdT : dest ∈ K.heap.tcbs := (sl_flt_q hF ecw hc dest (Or.inl rfl)).1
  have hrv := sl_flt_rv0 hF (E.hRV a X a1 LP) ecw hc
  obtain ⟨hz, -, -, -⟩ := F.Ai.dsc hS a X a1 LP hc
  have eSc : L.mem X (scA dest) = L.mem s (scA dest) :=
    lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hdt 3464#u64 (by simp) (by simp) (by simp)).2.2
      (not_slDS_tcb hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu hdt (by simp) (by simp) (by simp) (by simp))
  have tw : ∀ y, K.heap y = some .tcb → ∀ o : U64, 224 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      NU K (core.num.U64.wrapping_add y o) := fun y hy o h1 h2 h3 => nu_tcb hX hy h1 h2 h3
  exact
  { tl :=
    { nd := fun o h1 h2 => ⟨(C.nd o h1 h2).1, trivial⟩
      dt := C.dt
      vr := vmRootR_nu ar hA B E Hh F.Ai LP hdT hdt hrv
      dsc0 := tw _ hdt 3464#u64 (by simp) (by simp) (by simp)
      diq := tw _ hdt 3592#u64 (by simp) (by simp) (by simp)
      dyt := tw _ hdt 3472#u64 (by simp) (by simp) (by simp)
      dst := by rw [stA_eq]; exact tw _ hdt 3328#u64 (by simp) (by simp) (by simp)
      dfi := nuReg hX hdt (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
      dni := trivial
      dsw := ⟨trivial, trivial⟩
      spo := by
        rw [eSc]
        obtain ⟨-, am, hin, -⟩ := sc_off hX hz (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
          (by simp [layout.sc.SPORADIC])
        exact nu_sc hX hz am hin
      dsc := by rw [eSc]; exact scAccNU hX hz
      csc := by rw [ecs]; exact scAccNU hX Hh.cs.1
      tm := C.tm
      rh := fun h => ⟨(C.rh h).1, (C.rh h).2.1⟩ }
    cd := C.cd
    rhd := fun h => (C.rh h).2.2
    fh := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact nu_tslot hK hX hc0 (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    eph := ⟨nu_ep hX hep (o := layout.ep.HEAD) (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD]), trivial⟩
    ept := ⟨nu_ep hX hep (o := layout.ep.TAIL_STATE) (by simp [layout.ep.TAIL_STATE])
      (by simp [layout.ep.TAIL_STATE]), trivial⟩
    tfw := ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    tf := fun o ho => tw _ hc0 o (by rcases ho with h | h | h | h <;> omega)
      (by rcases ho with h | h | h | h <;> omega) (by rcases ho with h | h | h | h <;> omega)
    tfl := tw _ hc0 3456#u64 (by simp) (by simp) (by simp)
    treg := nuRegs hX hc0
    trp := trivial
    drp := tw _ hdt 3360#u64 (by simp) (by simp) (by simp)
    daf := tw _ hdt 3520#u64 (by simp) (by simp) (by simp)
    ddo := tw _ hdt 3432#u64 (by simp) (by simp) (by simp)
    dpr := tw _ hdt 3448#u64 (by simp) (by simp) (by simp)
    dvc := tw _ hdt 3664#u64 (by simp) (by simp) (by simp)
    den := tw _ hdt 3496#u64 (by simp) (by simp) (by simp)
    dib := tw _ hdt 3512#u64 (by simp) (by simp) (by simp)
    dbs := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact nu_tslot hK hX hdt (by simp [layout.tcb.SLOT_BUFFER])
    dw := ⟨trivial, trivial⟩
    dreg := fun _ _ => trivial
    nxt := fun _ => trivial
    buf := fun _ _ _ _ _ => trivial
    rt := trivial }

/-- **An accepted trap arm runs on `guard st (NU K) ⊤`** (`guard_acc` at `R := NU K`, `W := ⊤`). -/
theorem sl_trap_acc_guardN (hA : P0.ArchTotal ar) {s : S}
    (F : SlOF (st := st) ar K Locks m0 n found Cs Ω U Sg Ac s)
    (hS : SlTrap st s) {a : A} {s1 : S} {a1 : A}
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s1, a1)) :
    syscall.handle_syscall_local (guard st (NU K) (fun _ => True)) ar s a n found = ok (true, s1, a1) := by
  have E := F.E
  have hX := F.B.rx
  have hpre : PreAcc (L := L) (NU K) (fun _ => True) s :=
    ⟨fun o h1 h2 => ⟨F.B.nuNode E.hN h1 h2, trivial⟩,
      nu_tcb hX E.hSt.1 (o := 3456#u64) (by simp) (by simp) (by simp),
      nuReg hX E.hSt.1 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]), trivial,
      nuReg hX E.hSt.1 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩
  have hhd : ∀ X a1 csc, LocalPre (st := st) ar s a (X, a1) → sched.cur_sc st X = ok csc →
      RdHead (L := L) (NU K) X csc := by
    intro X a1 csc LP hcs
    obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
    have e : csc = L.cscW s := by
      rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) X)] at hcs
      rw [← ok_inj_ff hcs]; exact ecs
    subst e
    exact rdHead_hereN ar hA hX E F.Hh LP F.Hh.cs
  exact syscall.handle_syscall_local.guard_acc (gS := guard st (NU K) (fun _ => True))
    (R := NU K) (W := fun _ => True) ar hA E.hT E.hN E.hcT hpre hhd (E.hI a) (E.hAs a) (E.hRV a)
    (fun h' => E.hF h' a) (fun h' => E.hy0f h' a)
    (fun _ X a1 LP {_p _b _d _r} hc => fltAcc_nuT ar hA F hS LP hc)
    (fun _ _ _ _ {_p _b _d _r} _ => ⟨SWr.of_W (W := fun _ => True) trivial,
      fun _ _ => SWr.of_W (W := fun _ => True) trivial⟩)
    (fun h' => absurd hS h') (fun h' => absurd hS h') (fun h' => absurd hS h') (fun h' => absurd hS h')
    (fun h' => absurd hS h') h

end

end Fl4ProofsA64.P2.PathObl
