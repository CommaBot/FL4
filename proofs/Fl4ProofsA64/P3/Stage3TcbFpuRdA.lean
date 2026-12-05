/-
P3 (aarch64, A64-P3 Stage 3, Lift 3d): **TCB ReadFPU at the record**.

* **`fpuToFrameSpecA`**: the spec's frame store changes user memory only, and only in the 520 bytes at the frame.
* **`fpuReadSpecA`**: the spec's ReadFPU, when the target does not own the FPU, changes user memory only (there).
* **`utVsPt_j7A`**: the record's installed pools and reachable tables are among J7's page-table pages (both typings
  read the same ASID table, so reachability coincides).
* **`JStage3A.fpuRead_stepA`**: the 65-word copy of the target's FPU image into a frame, with the spec's user-memory
  write, keeps the record. The written words are user words (J7's `Ub`, through `FrUb`): off the VSpace words, the
  table pages, the VCPU words (`VrOK`), the kernel-state block (`S1aArmCol.kb`), the `OS` slots and nodes (`SysL.fo`)
  and every typed heap object (`HeapOK.disj`).
* **`JSyscallA.readFpuA`**: `decode_invocation` on a Thread cap with the ReadFPU label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [P] `hflush` (the architecture's flush
call) and `hk : TcbArchKeepsA ar AR`; [S] `h1` (`numNodes = 1`, the remote stall), `howner` (the target does not own
the FPU; known gap: the spec's FPU owner hand-over is not lifted), and **[S] `hbuf`** (the destination frame holds no
word of a tracked IPC buffer).

**Known scope limit (`hbuf`)**: the record relates the words of a tracked IPC buffer to the spec's user memory
(`EpStateRel.buf`) but has no relation between FL4's FPU image of a thread and the spec's `userFpuState`, so the values
the copy writes are not known to agree with the spec's. A ReadFPU into a frame holding a tracked buffer is therefore
not lifted (Architect ruling: option (a)). The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbFpuA
import Fl4ProofsA64.P3.Stage3BufWrA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.UtZeroSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The byte offsets `[0, 520)` of `x` from `fr` that the spec's FPU frame store writes. -/
def FpuByteA (fr x : Fl4SpecA64.Word) : Prop := ∃ k : Nat, k < 520 ∧ x = fr + BitVec.ofNat 64 k

private theorem mapMx_storesA {α : Type} (f v : α → Fl4SpecA64.Word) :
    ∀ (l : List α), (∀ i ∈ l, (f i).toNat % 8 = 0) → ∀ ms : MachineState,
      ∃ um', Fl4Spec.NonDet.mapMx (fun i => storeWord (f i) (v i)) l ms =
          ({((), { ms with underlyingMemory := um' })}, False) ∧
        ∀ x, (∀ i ∈ l, ∀ y : Fl4SpecA64.Word, y.toNat < 8 → x ≠ f i + y) → um' x = ms.underlyingMemory x
  | [], _, ms => ⟨ms.underlyingMemory, rfl, fun _ _ => rfl⟩
  | i :: l, h, ms => by
    have hi := h i (List.mem_cons_self ..)
    obtain ⟨um', e, k⟩ := mapMx_storesA f v l (fun j hj => h j (List.mem_cons_of_mem _ hj))
      { ms with underlyingMemory := storeMem ms.underlyingMemory (f i) (v i) }
    refine ⟨um', ?_, fun x hx => ?_⟩
    · show (storeWord (f i) (v i) >>= fun _ => Fl4Spec.NonDet.mapMx (fun i => storeWord (f i) (v i)) l) ms = _
      rw [nd_bind_oneA (storeWord_eq ms (f i) (v i) hi)]
      exact e
    · rw [k x fun j hj => hx j (List.mem_cons_of_mem _ hj)]
      exact storeMem_other _ _ _ _ (hx i (List.mem_cons_self ..))

/-- **The spec's frame store** (module docstring). -/
theorem fpuToFrameSpecA (ms : MachineState) {fr : Fl4SpecA64.Word} (hfr : fr.toNat % 8 = 0) (img : FpuState) :
    ∃ um', fl4FpuToFrame fr img ms = ({((), { ms with underlyingMemory := um' })}, False) ∧
      ∀ x, ¬ FpuByteA fr x → um' x = ms.underlyingMemory x := by
  have al : ∀ k : Nat, (fr + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := fun k => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have off : ∀ (k : Nat) (x y : Fl4SpecA64.Word), 8 * k + 8 ≤ 520 → y.toNat < 8 →
      x = fr + BitVec.ofNat 64 (8 * k) + y → FpuByteA fr x := by
    intro k x y hk hy e
    refine ⟨8 * k + y.toNat, by omega, ?_⟩
    rw [e]
    have ey : y = BitVec.ofNat 64 y.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    conv_lhs => rw [ey]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨um1, e1, k1⟩ := mapMx_storesA (fun i : Fin fpuRegsLen => fr + BitVec.ofNat 64 (8 * i.val))
    (fun i => img.fpuRegs i) (List.finRange fpuRegsLen) (fun i _ => al i.val) ms
  have a512 : (fr + 512 : Fl4SpecA64.Word).toNat % 8 = 0 := by simpa using al 64
  refine ⟨storeMem um1 (fr + 512) (BitVec.ofNat 64 (img.fpuSr.toNat + img.fpuCr.toNat * 2 ^ 32)), ?_, fun x hx => ?_⟩
  · unfold fl4FpuToFrame
    rw [nd_bind_oneA e1]
    exact storeWord_eq _ _ _ a512
  · rw [storeMem_other _ _ _ _ (fun y hy e => hx (off 64 x y (by omega) hy (by simpa using e)))]
    refine k1 x fun i _ y hy e => hx (off i.val x y ?_ hy e)
    have : i.val < 64 := i.isLt
    omega

/-- **The spec's ReadFPU when the target does not own the FPU** (module docstring). -/
theorem fpuReadSpecA {σ : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    (howner : σ.archState.armCurrentFpuOwner ≠ some t) {fr : Fl4SpecA64.Word} (hfr : fr.toNat % 8 = 0) :
    ∃ um', (.ok [], setUm σ um') ∈ ((invokeFl4Tcb (.fpuTransfer t true fr)).run σ).1 ∧
      ∀ x, ¬ FpuByteA fr x → um' x = σ.machineState.underlyingMemory x := by
  obtain ⟨img, himg⟩ : ∃ img : FpuState, img = y.tcbArch.tcbContext.userFpuState := ⟨_, rfl⟩
  obtain ⟨um', hm, keep⟩ := fpuToFrameSpecA σ.machineState hfr img
  refine ⟨um', ?_, keep⟩
  have hfl : ((), σ) ∈ (fl4FpuFlush (Z := Unit) t σ).1 := by
    unfold fl4FpuFlush
    rw [nd_gets_bindA]
    show ((), σ) ∈ (Fl4Spec.NonDet.when (σ.archState.armCurrentFpuOwner = some t) (saveFpuState t) σ).1
    unfold Fl4Spec.NonDet.when
    rw [if_neg howner]
    exact rfl
  have same : updKSc σ t (.tcb y) = σ := by
    unfold updKSc; rw [← hk, Function.update_eq_self]
  have hus : (img, σ) ∈ (asUser (Z := Unit) t getFPUState σ).1 := by
    refine ⟨(y, σ), ?_, (archTcbContextGet y.tcbArch, σ), rfl,
      ((img, archTcbContextGet y.tcbArch), σ), ⟨by rw [himg]; rfl, rfl⟩, (y, σ), rfl, ((), σ), ?_, rfl⟩
    · rw [Notif.getTcb_eq hk]; exact rfl
    · have e := setObject_eqSc (o' := .tcb y) hk rfl
      change ((), σ) ∈ (setObject t (.tcb y) σ).1
      rw [e, same]; exact rfl
  have hmo : ((), setUm σ um') ∈ (doMachineOp (fl4FpuToFrame fr img) σ).1 := by
    unfold doMachineOp
    rw [nd_gets_bindA, hm, nd_bind_singleA (selectF_oneA _ σ)]
    dsimp only
    rw [nd_modify_bindA]
    exact rfl
  apply mem_liftED
  refine mem_bind_ndD (x := ((), σ)) hfl ?_
  simp only [↓reduceIte]
  refine mem_bind_ndD (x := (img, σ)) hus ?_
  exact mem_bind_ndD (x := ((), setUm σ um')) hmo rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The record's tables are J7's** (module docstring). -/
theorem utVsPt_j7A {Pp Tb Pp' Tb' Pt : Set U64} {Lv Lv' : U64 → Nat} {kb : U64} {s : S}
    (V : VsTyR st kb (PoolSet st Pp s) ∅ Tb Lv s) (V' : VsTyR st kb (PoolSet st Pp' s) ∅ Tb' Lv' s)
    (hkb : kb = L.ksb s) (hp : PoolSet st Pp' s ⊆ Pt) (ht : Tb' ⊆ Pt) :
    utVsPtA st Pp Tb Lv s ⊆ Pt := by
  have pools : PoolSet st Pp s ⊆ PoolSet st Pp' s := by
    rintro p ⟨-, o, h1, h2, h8, e, hne⟩
    have h := V'.tbl o h1 h2 h8 (by rw [hkb, e]; exact hne)
    rwa [hkb, e] at h
  have reach : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p →
      p ∈ Tb ∧ p ∈ Tb' ∧ VsReach st (PoolSet st Pp' s) ∅ Lv' s p ∧ Lv' p = Lv p := by
    intro p h
    induction h with
    | hr h => exact absurd h (Set.notMem_empty _)
    | @root0 p o hpP ho h8 hne htag =>
      have a := (V.pool p hpP o ho h8 hne).1 htag
      have b := (V'.pool p (pools hpP) o ho h8 hne).1 htag
      exact ⟨a.1, b.1, .root0 (pools hpP) ho h8 hne htag, b.2.trans a.2.symm⟩
    | @root2 p o hpP ho h8 htag =>
      have hne : L.mem s (wa p o) ≠ 0#u64 := fun e => by
        rw [e] at htag
        have h0 : ((0#u64 : U64) &&& 3#u64) = 0#u64 := by decide
        rw [h0] at htag
        exact absurd (congrArg UScalar.val htag) (by decide)
      have a := (V.pool p hpP o ho h8 hne).2 htag
      have b := (V'.pool p (pools hpP) o ho h8 hne).2 htag
      exact ⟨a.1, b.1, .root2 (pools hpP) ho h8 htag, b.2.trans a.2.symm⟩
    | @step p o hr hlv ho h8 htag ih =>
      obtain ⟨hT, hT', hr', e⟩ := ih
      have a := V.desc p hT hr hlv o ho h8 htag
      have b := V'.desc p hT' hr' (e ▸ hlv) o ho h8 htag
      exact ⟨a.1, b.1, .step hr' (e ▸ hlv) ho h8 htag, by rw [a.2, b.2, e]⟩
  rintro p (h | ⟨-, h⟩)
  · exact hp (pools h)
  · exact ht (reach p h).2.1

/-- A user word of a frame object (module docstring). -/
def FpuFrameW (H : Heap) (ptr bits : U64) (dst : U64) (b : U64) : Prop :=
  CWW dst 65#u64 b ∧ H ptr = some (.other bits.val)

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a a' : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **ReadFPU's copy at the record** (module docstring). -/
theorem JStage3A.fpuRead_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t fs offset ptr rights asid va bits : U64} {size : capability.FrameSize} {mapped stage2 : Bool}
    (ht : t ∈ Z.T) (hfs : fs ∈ OS) (hfc : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
    (hbits : capability.FrameSize.bits size = ok bits) (hoff : offset.val % 64 = 0)
    (hroom : offset.val + 520 ≤ 2 ^ bits.val)
    (hbuf : ∀ b, BufW Bf b → ¬ (ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val))
    {um' : Fl4SpecA64.Word → Word8}
    (hum : ∀ x, ¬ FpuByteA (specPtr (wa ptr offset)) x → um' x = σ.machineState.underlyingMemory x) :
    let dst := wa ptr offset
    let s' := tcbFpuCopyA st s (wa t layout.tcb.FPU) dst
    tcb.copy_words st s (wa t layout.tcb.FPU) dst 65#u64 = ok s' ∧
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (∀ a' : A, AR a' Z.hw → SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' (setUm σ um') m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a' (setUm σ um') m) := by
  intro dst s'
  have hP := J.iplaced
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have h12 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  have hH : H ptr = some (.other bits.val) :=
    J.sys.sysl.sys.fr fs hfs ptr size rights mapped stage2 asid va hfc bits hbits
  obtain ⟨hfa, -, hW⟩ := frame_words J.sys.ent.heap hH h12 hoff hroom
  have hsrcfit : (wa t layout.tcb.FPU).val + 520 ≤ 2 ^ 64 ∧ Aligned (wa t layout.tcb.FPU) := by
    have vF : (wa t layout.tcb.FPU).val = t.val + 1088 := by rw [Notif.tfield_val hta (by simp)]; simp
    refine ⟨?_, field_aligned hta (by simp) (by simp)⟩
    rw [vF]; have := hta.fits; omega
  have hdfit : dst.val + fl4FpuStateSize ≤ 2 ^ 64 := by
    have h1 := J.sys.ent.heap.fits ptr _ hH
    simp only [HKind.bits] at h1
    have : dst.val = ptr.val + offset.val := by
      show (wa ptr offset).val = _
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : fl4FpuStateSize = 520 := by decide
    omega
  obtain ⟨ecp, wr⟩ := tcbFpuCopy_exactA (st := st) s (wa t layout.tcb.FPU) dst hfa hdfit
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' :=
    (blk_of_capw (BXI.blk J.sys.ent.bxi) wr fun b hb => Or.inr (hW b hb).2).1
  refine ⟨ecp, blk', fun a' har sysl symL userOK j7 => ?_⟩
  -- the written words
  set X : U64 → Prop := CWW dst 65#u64 with hX
  have inF : ∀ b, X b → ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val := fun b hb => (hW b hb).1
  have keep : ∀ b, Aligned b → ¬ X b → L.mem s' b = L.mem s b := fun b hb h => wr.mem_eq hb h
  have kb : L.ksb s' = L.ksb s := wr.1
  have hfo := J.sys.sysl.fo fs hfs ptr size rights mapped stage2 asid va hfc bits hbits
  have osOff : ∀ b, X b → ¬ InOS OS b := by
    rintro b hb ⟨y, hy, g1, g2⟩
    have := inF b hb
    rcases hfo.1 y hy with g | g <;> omega
  have hobj : ∀ q k, H q = some k → (∀ z, k ≠ .other z) → ∀ c : U64, q.val ≤ c.val → c.val < q.val + 2 ^ k.bits →
      ¬ X c := by
    intro q k hq hk c c1 c2 hc
    have hne : q ≠ ptr := by
      rintro rfl
      rw [hH] at hq
      cases hq
      exact hk _ rfl
    have := J.sys.ent.heap.disj q k ptr _ hq hH hne
    have := inF c hc
    simp only [HKind.bits] at *
    omega
  have tcbH : ∀ u ∈ Z.T, H u = some .tcb := fun u hu => by
    have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
    exact this
  have tcbOff : ∀ u ∈ Z.T, ∀ c : U64, u.val ≤ c.val → c.val < u.val + 4096 → ¬ X c := fun u hu c c1 c2 =>
    hobj u .tcb (tcbH u hu) (fun _ h => by cases h) c c1 c2
  have tcbKeep : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K h1 h8
    have hua := J.sr.core.tcbs u hu
    refine keep _ (field_aligned hua h1 h8) ?_
    refine tcbOff u hu _ ?_ ?_ <;> rw [Notif.tfield_val hua h1] <;> omega
  -- J7's user words
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, -, fu, -, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits', R2, -⟩ := J.j7
  have inUb : ∀ b, X b → b ∈ Ub := fun b hb => by
    have hal : Aligned b := by
      obtain ⟨k, -, e⟩ := hb
      have : dst.val % 8 = 0 := hfa
      show b.val % 8 = 0
      omega
    exact fu fs hfs ptr size rights mapped stage2 asid va hfc bits hbits b hal (inF b hb).1 (inF b hb).2
  have vsOff : ∀ b, VsR (L.ksb s) Pt b → ¬ X b := fun b hb hx => vr.ub b hb (inUb b hx)
  have utPt : utVsPtA st Pp Tb Lv s ⊆ Pt :=
    utVsPt_j7A J.sys.ent.vs R2.core.stage1 rfl R2.place.pools R2.place.tables
  have hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ X b := by
    intro b hb
    refine vsOff b ?_
    rcases hb with ⟨p, hp, h⟩ | h
    · exact Or.inl ⟨p, utPt hp, h⟩
    · exact Or.inr h
  have vcwOff : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ X (wa v o) := fun v hv o h1 h8 hx =>
    vcu _ ⟨v, hv, o, h1, h8, rfl⟩ (inUb _ hx)
  have ksOff : ∀ b, X b → b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val := fun b hb =>
    arm.kb.ksU b (inUb b hb)
  have XO : XOffA (st := st) Z H OS s X :=
    { os := osOff
      slot := fun _ y hy h1 h2 hx => osOff _ hx ⟨_, J.j5.2.1 _ hy, h1, h2⟩
      link := fun u hu K hK => by
        have hua := J.sr.core.tcbs u hu
        have hKv : K.val < 4096 := by rcases hK with rfl | rfl <;> simp
        refine tcbOff u hu _ ?_ ?_ <;> rw [Notif.tfield_val hua hKv] <;> omega
      irq := fun i hi hx => by
        have hv := irqWordA_val J.sr.ksFit hi
        rcases ksOff _ hx with h | h <;> omega
      vs := fun b hb => by
        refine vsOff b ?_
        rcases hb.vsR with ⟨p, hp, h⟩ | h
        · refine Or.inl ⟨p, link p ?_, h⟩
          rcases hp with hp | hp | hp
          · exact Or.inl hp
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
        · exact Or.inr h
      page := fun p hp o h1 h8 => vsOff _ (Or.inl ⟨p, link p hp, o, h1, h8, rfl⟩)
      vcw := fun v hv o ho => vcwOff v hv o (by omega) (by omega)
      dom := fun b hd hx => by
        have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
        unfold DomW at hd
        rcases ksOff b hx with h | h <;> omega
      ipi := fun o ho hx => by
        obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
        rcases ksOff _ hx with h | h <;> omega }
  -- the scheduler relation
  have nodeOff : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → ¬ X (L.nodeAt s c o) := by
    intro c hc o ho hx
    have hv := nodeAt_val (J.sq.nodes c hc) ho
    have h := hfo.2.1 c hc
    have := inF _ hx
    rw [hv] at this
    simp only [LawfulStore.nodeBase] at this
    omega
  have kwOff : ∀ o : U64, o.val = 8 ∨ o.val = 16 → ¬ X (wa (L.ksb s) o) := by
    intro o ho hx
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have := inF _ hx
    rcases hfo.2.2 with g | g <;> omega
  have hrd : ∀ b, X b → ¬ SReadA st Z m s σ b := by
    rintro b hb (⟨c, hc, o, ho, rfl⟩ | rfl | rfl | ⟨u, hu, K, hK, rfl⟩ | ⟨c, hc, x, k, hx, h1, h2⟩)
    · exact nodeOff c hc o ho hb
    · exact kwOff _ (Or.inl (by simp)) hb
    · exact kwOff _ (Or.inr (by simp)) hb
    · have hua := J.sr.core.tcbs u hu
      have hKv : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      refine tcbOff u hu _ ?_ ?_ hb <;> rw [Notif.tfield_val hua hKv] <;> omega
    · have hcs : c ∈ H.scs := by rw [J.scs]; exact hc
      obtain ⟨z, hz⟩ := hcs
      have hsz := (J.scSize c hc x k hx).1
      rw [Heap.scBits_eq hz] at hsz
      have : 2 ^ (k + Fl4SpecA64.minSchedContextBits) ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hsz
      exact hobj c (.sc z) hz (fun _ h => by cases h) b h1 (by simp only [HKind.bits]; omega) hb
  set σ' := setUm σ um' with hσ'
  have SR : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable wr hrd ?_ ?_
    · exact
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun _ _ _ _ => rfl
          tcb := fun _ x h => ⟨x, h, rfl, rfl, rfl⟩
          scBack := fun _ _ _ _ => rfl
          tcbBack := fun _ y h => ⟨y, h⟩
          ntfnBack := fun _ y h => ⟨y, h, rfl⟩ }
    · intro q x z hx hz
      have : z = x := by
        change σ.kheap q = _ at hz
        rw [hx] at hz; cases hz; rfl
      subst this
      exact Or.inl ⟨rfl, id⟩
  -- the IPC relations
  have feE : FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    refine keep b hb fun hx => ?_
    rcases hf with ⟨e, he, h1⟩ | ⟨r, hr, h1⟩ | ⟨u, hu, h1⟩ | h1
    · refine hobj e .ep (J.utIpc.ep e he) (fun _ h => by cases h) b ?_ ?_ hx <;> (try simp only [HKind.bits]) <;> omega
    · refine hobj r .reply (J.utIpc.reply r hr) (fun _ h => by cases h) b ?_ ?_ hx <;> (try simp only [HKind.bits]) <;> omega
    · refine tcbOff u hu b ?_ ?_ hx
      · rcases h1 with h1 | h1
        · exact h1.1
        · unfold TL at h1; omega
      · rcases h1 with h1 | h1
        · unfold Endp.TF TOffN at h1; omega
        · unfold TL at h1; omega
    · exact hbuf b h1 (inF b hx)
  have kvE : Endp.KView σ σ :=
    ⟨fun _ _ h => h, fun _ x h => ⟨x, h, rfl⟩, fun _ x h => ⟨x, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have ep0 : EpStateRel Z.T E Rp Bf (L.mem s') σ := J.ep.frame hP.e feE kvE
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine ⟨ep0.ep, ep0.reply, ep0.tcb, fun bp hbp k hk => ?_⟩
    obtain ⟨h1, h2⟩ := ep0.buf bp hbp k hk
    refine ⟨?_, h2⟩
    rw [h1]
    symm
    refine ut_loadWordAt_congrA fun j hj => hum _ fun ⟨i, hi, e⟩ => ?_
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have ba : (bufW bp.1 k).val % 8 = 0 := hP.e.balign _ hbw
    have eb : bufAddr bp.2 k.val = specPtr (bufW bp.1 k) := by
      have em : (bufW bp.1 k).bv = bp.1.bv + BitVec.ofNat 64 (k.val * 8) := by
        apply BitVec.eq_of_toNat_eq
        have h8 : (8#u64 : U64).val = 8 := by simp
        show (bufW bp.1 k).val = _
        unfold bufW
        rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, h8]
        simp [U64.size_def, U64.numBits, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold bufAddr
      rw [J.bfSpec bp hbp, specPtr_def, specPtr_def, em]
      have ew : wordSize = 8 := by decide
      rw [ew, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm pptrShiftA]
    rw [eb] at e
    -- the written bytes are bytes of copied words
    have h8 : (65#u64 : U64).val = 65 := by simp
    have hd : dst.val = ptr.val + offset.val := by
      have h1 := J.sys.ent.heap.fits ptr _ hH
      simp only [HKind.bits] at h1
      show (wa ptr offset).val = _
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e' : (bufW bp.1 k).bv + BitVec.ofNat 64 j = dst.bv + BitVec.ofNat 64 i := by
      rw [specPtr_def, specPtr_def] at e
      have : (bufW bp.1 k).bv + BitVec.ofNat 64 j + pptrShiftA = dst.bv + BitVec.ofNat 64 i + pptrShiftA := by
        rw [show (bufW bp.1 k).bv + BitVec.ofNat 64 j + pptrShiftA =
          (bufW bp.1 k).bv + pptrShiftA + BitVec.ofNat 64 j by ac_rfl, e]
        ac_rfl
      exact (BitVec.add_left_inj _).1 this
    have en := congrArg BitVec.toNat e'
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at en
    change ((bufW bp.1 k).val + j % 2 ^ 64) % 2 ^ 64 = (dst.val + i % 2 ^ 64) % 2 ^ 64 at en
    have hub : (bufW bp.1 k).val < 2 ^ 64 := (bufW bp.1 k).hBounds
    have hfit := J.sys.ent.heap.fits ptr _ hH
    simp only [HKind.bits] at hfit
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (bufW bp.1 k).val + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show dst.val + i < 2 ^ 64 by omega)] at en
    refine hbuf _ hbw ⟨?_, ?_⟩
    · have : dst.val % 8 = 0 := hfa
      omega
    · omega
  have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
    intro b hb hf
    refine keep b hb fun hx => ?_
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
    · refine hobj q .ntfn (J.utIpc.ntfn q hq) (fun _ h => by cases h) b h1 ?_ hx
      simp only [HKind.bits]; omega
    · have hua := J.sr.core.tcbs u hu
      have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
          b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rw [h1] <;>
          simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
            Notif.prevEp_eq] <;>
          rw [Notif.tfield_val hua] <;> simp
      exact tcbOff u hu b (by omega) (by omega) hx
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' :=
    J.ntfn.frame hP.n feN ⟨fun _ _ h => h, fun _ z h => ⟨z, h, rfl, rfl, rfl⟩⟩
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, h, rfl⟩) (fun r _ x' h => ⟨x', h, rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
      refine hobj r .reply (J.utIpc.reply r hr) (fun _ h => by cases h) _ ?_ ?_ <;> (try simp only [HKind.bits]) <;> omega
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s' := by
    have vsr : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb =>
      keep b (J.vsOk.al b hb) (hXvs b hb)
    exact ⟨⟨J.sys.ent.heap, BlkOK.bxi blk', J.sys.ent.os, userOK, (utVsPt_keepA J.sys.ent.vs kb vsr).1,
      by rw [kb]; exact J.sys.ent.ksw⟩, sysl⟩
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨Q0, R0, h0⟩ := (BlkOK.bxi blk').1
    exact SchedQueuesInv.reCoreA h0 (by rw [J.tcbs]; exact SR.core)
  have osk : OSKeep st OS s s' := by
    refine OSKeep.of_off J.sys.ent.os (wr.mono fun _ h => h) fun y hy o o1 o2 h => ?_
    have hv : (wa y o).val = y.val + o.val := by
      have := J.sys.ent.os.fit y hy
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact osOff _ h ⟨y, hy, by omega, by omega⟩
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      have h32 := J.j.1.ksbAl
      have al : Aligned (wa (L.ksb s) (AtOff i)) := by
        show (wa (L.ksb s) (AtOff i)).val % 8 = 0
        omega
      refine keep _ al (hXvs _ (Or.inr ⟨AtOff i, by omega, by omega, by omega, rfl⟩))
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have scCov : ScCovA Z.C m σ' := fun q x k h => J.scCov q x k h
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st Z H OS s' σ' m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        have hv := irqWordA_val J.sr.ksFit hi
        have hal : Aligned (irqWordA (L.ksb s) i) := by
          have := J.sr.toSchedSRN.ksb_al
          show _ % 8 = 0
          omega
        rw [eI]
        exact keep _ hal (XO.irq i hi))⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  have bufCover : BufCover st Z.T Bf s' σ' := by
    intro u hu y b sb v hy hb hl
    have hib : IbSame (L := L) s s' u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tcbKeep u hu _ (by simp) (by simp)
      · rw [sbWordA_eq]; exact tcbKeep u hu _ (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tcbKeep u hu _ (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu y b sb v hy hb hl
  have mcp : McpRelA Z.T m (L.mem s') σ' :=
    J.mcp.congrA (fun u hu => ⟨by unfold mcpA; exact tcbKeep u hu _ (by simp) (by simp),
      by unfold flagsA; exact tcbKeep u hu _ (by simp) (by simp)⟩) fun u hu x hx => ⟨x, hx, rfl, rfl⟩
  have ye : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
    unfold yieldA; exact tcbKeep u hu _ (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J.yieldRel.tcb u hu
      exact ⟨x, hx, by rw [ye u hu]; exact e⟩
    · rw [ye u hu] at h ⊢
      exact J.yieldRel.toSc u hu h
    · obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc y k h p hp
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  have sinv : SInvXA σ' m n := by
    refine J.sinv.of_fr
      { tcb := fun _ x h => ⟨x, h, rfl, rfl, rfl⟩
        tcb' := fun _ y h => ⟨y, h, rfl, rfl, rfl⟩
        sc := fun _ _ _ => Iff.rfl
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl
        time := rfl
        cons := rfl } (J.sinv.irqN.of_eq rfl rfl)
  have sidle : SIdleA σ' m n :=
    { f3 := J.sidle.f3
      f4 := J.sidle.f4
      f5 := J.sidle.f5
      f6 := J.sidle.f6.of_eq fun _ => rfl
      f7 := J.sidle.f7
      idleSlot := J.sidle.idleSlot
      idleBound := J.sidle.idleBound }
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact tcbKeep u hu 3672#u64 (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tcbKeep u hu 3328#u64 (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => Or.inr ⟨x', h, rfl⟩) (fun _ _ h => h) (fun _ _ h => h)
    rw [Notif.tBlockA_eq]; exact tcbKeep u hu 3336#u64 (by simp) (by simp)
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl (fun _ _ _ h => h)
    (fun _ x h => ⟨x, h, rfl⟩) (fun _ y h => ⟨y, h, rfl, rfl⟩)
  have hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x := by
    intro x hf
    by_contra hne
    have hb : FpuByteA (specPtr dst) x := by
      by_contra h
      exact hne (hum x h)
    obtain ⟨k, hk, e⟩ := hb
    have hfit := J.sys.ent.heap.fits ptr _ hH
    simp only [HKind.bits] at hfit
    have hd : dst.val = ptr.val + offset.val := by
      show (wa ptr offset).val = _
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have ex : (fl4Ptr x).val = dst.val + k := by
      have ep : x = specPtr (⟨dst.bv + BitVec.ofNat 64 k⟩ : U64) := by
        rw [e, specPtr_def, specPtr_def]
        change dst.bv + pptrShiftA + BitVec.ofNat 64 k = dst.bv + BitVec.ofNat 64 k + pptrShiftA
        ac_rfl
      rw [ep, fl4Ptr_specPtr]
      change (dst.bv + BitVec.ofNat 64 k).toNat = dst.val + k
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (dst.val + k % 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u, hu, q, b, fi, d, hc, -, f1, f2⟩ := hf
    have hO := J.objAlloc ptr (2 ^ bits.val) (Or.inr (Or.inr (Or.inr ⟨_, hH, by simp [HKind.bits]⟩))) u hu q b fi d hc
    omega
  exact JStage3A.of_schedWrX (symL := symL) (schedValid := sv) (vcX := vcwOff) J XO hXvs J.bufAl
    (wr.mono fun _ h => Or.inr h) (σ' := σ') ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (SSzA.of_kheap rfl) (QKeepA.of_kheap rfl (DomKeepA.ofKey rfl)) hz har (fun _ _ => rfl) sys sq poolOff SR scCov ep ntfn reply
    bufCover J.idleNoFault mcp yr sinv sidle rv blkQ j5 j7

set_option maxHeartbeats 2000000 in
/-- **TCB ReadFPU at a syscall entry** (module docstring). -/
theorem JSyscallA.readFpuA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t fs offset ptr rights asid va bits : U64} {size : capability.FrameSize} {mapped stage2 : Bool}
    {aF : A} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBReadFPU)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some fs)) (hlen : len ≥ 1#u64)
    (hoff : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok offset)
    (hfcap : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
    (hwrite : rights = capability.VM_READ_WRITE) (halign : offset.val % 64 = 0)
    (hbits : capability.FrameSize.bits size = ok bits)
    (hroom : offset.val + 520 ≤ fpuFrameBytesPubA size)
    (hbuf : ∀ b, BufW Bf b → ¬ (ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val))
    (hflush : ar.fpu_flush a t = ok aF) (hk : TcbArchKeepsA ar AR)
    (howner : σ.archState.armCurrentFpuOwner ≠ some (specPtr t)) (hfs : fs ∈ OS) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((invokeFl4Tcb (.fpuTransfer (specPtr t) true (specPtr (wa ptr offset)))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, aF) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 aF σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, osk1, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have h12 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  have hbytes : fpuFrameBytesPubA size = 2 ^ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> rfl
  have hroom' : offset.val + 520 ≤ 2 ^ bits.val := hbytes ▸ hroom
  have hH : H ptr = some (.other bits.val) :=
    J.sys.sysl.sys.fr fs hfs ptr size rights mapped stage2 asid va hfcap bits hbits
  have hfc1 : capA st s1 fs = .Frame ptr size rights false mapped stage2 asid va := by
    rw [osk1.capA hfs]; exact hfcap
  obtain ⟨hfa, -, -⟩ := frame_words J.sys.ent.heap hH h12 halign hroom'
  have hpa : ptr.val % 8 = 0 := by
    have h := J.sys.ent.heap.align ptr _ hH
    simp only [HKind.bits] at h
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by omega : 3 ≤ bits.val) : 2 ^ 3 ∣ 2 ^ bits.val).trans
      (Nat.dvd_of_mod_eq_zero h))
  have hfr : (specPtr (wa ptr offset)).toNat % 8 = 0 := by
    rw [specPtr_def, BitVec.toNat_add, pptrShiftA_eq]
    have h8 : (wa ptr offset).bv.toNat % 8 = 0 := hfa
    have : (0x0000808000000000#64 : BitVec 64).toNat = 0x0000808000000000 := by decide
    rw [this]
    omega
  have hown1 : σ1.archState.armCurrentFpuOwner ≠ some (specPtr t) := howner
  obtain ⟨um', hspec, hum⟩ := fpuReadSpecA hy hown1 hfr
  obtain ⟨ecp, -, K⟩ := J1.fpuRead_stepA ht hfs hfc1 hbits halign hroom' hbuf hum
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), tcbFpuCopyA st s1 (wa t layout.tcb.FPU) (wa ptr offset), aF) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbReadFPU_programA hstall]
    have q := tcbFpuTransfer_exactA (st := st) (ar := ar) (aSanitised := a) (aForget := a) (toFrame := true) he hlen
      hoff (by rw [capA_eq, hfcap])
      (by rw [hwrite]; simp [capability.VM_READ_WRITE, capability.VM_KERNEL_ONLY]) (fun _ => hwrite) halign
      (by
        have e : fl4FpuStateSize = 520 := by decide
        rw [e]; cases size <;> exact hroom) hr hflush (fun h => by cases h) (fun h => by cases h)
      (by
        simp only [↓reduceIte]
        exact ⟨hfa, by
          have h1' := J.sys.ent.heap.fits ptr _ hH
          simp only [HKind.bits] at h1'
          have : (wa ptr offset).val = ptr.val + offset.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
          have e : fl4FpuStateSize = 520 := by decide
          omega⟩)
    simp only [↓reduceIte] at q
    exact q
  have har : AR aF Z.hw := by
    have h0 := hk.fpu_flush a Z.hw t J.toJStage3A.j.1.ar
    rw [hflush, WP.spec_ok] at h0
    exact h0
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec (setUm σ1 um') m
  have J2 := K aF har sysl symL userOK j7
  exact ⟨xc, σ1, _, _, hkc, rfl, hsp, hspec, hdec, Z.Q, Z.R, J2,
    Sched.BodyEndA.ofKeep J hkc (Sched.BodyKeepA.ofKh rfl rfl rfl rfl rfl rfl rfl fun _ => Or.inl rfl)⟩

end

end

end Fl4ProofsA64.P3
