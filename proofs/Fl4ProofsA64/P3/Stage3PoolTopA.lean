/-
P3 (aarch64, Stage 5, line pool, assembly): **the whole record `JStage3A` after `ARMASIDControlMakePool`**, from the four
field-group modules (`Stage3Pool{Shape,Mem,SysEnd,Rec}A`), the shared context `PoolCtxA` and A64 P1's end facts.

* `poolDrop_regionA`, `poolSlotOffA`, `poolOS_eqA`: the dead-object drop `dropHA D` / `dropSetA D` of the 4 KiB block equals
  P1's `H.drop (RegionD ..)` / `OffR ..` (the dropped heap is off the block, the slot words are heap words).
* `PoolEndA`: **A64 P1's end facts at the final state** (the pool-End executor's output) and `Stage3PoolJ5A`'s `j5`, as
  hypotheses of the assembly: the `J7A` transformer `Ee`, `SysL/SymL/BlkOK/PoolOff/HeapOK` over the pool heap, the other table
  words, the VSpace words kept or zeroed (`vsz`), `SchedCoreA`, and the reachable-VSpace growth `hgrow`.
* **`poolRecordA`**: the record at the grown sets (`Zn`, `PoolH Hd frame 12`, `insert frame Pp`, `U' = utUserA ..`).

Named premises: `hdr` [W] (the destination CNode radix is not `0`, decode site) and `PoolEndA` (P1's end state; [P]).
-/
import Fl4ProofsA64.P3.Stage3PoolShapeA
import Fl4ProofsA64.P3.Stage3PoolMemA
import Fl4ProofsA64.P3.Stage3PoolRecA
import Fl4ProofsA64.P3.Stage3PoolSysEndA
import Fl4ProofsA64.P3.UtAsmAllA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3BodyKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section helpers

/-- The dead-object drop of the pool block is P1's region drop, once the dropped heap is off the block. -/
theorem poolDrop_regionA {H0 : Heap} {frame : U64} (hp : frame.val + 2 ^ 12 ≤ 2 ^ 64)
    (hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64)
    (off : ∀ q k, dropHA (utDA frame 12) H0 q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val) :
    dropHA (utDA frame 12) H0 = H0.drop (RegionD H0 frame.val (frame.val + 4096)) := by
  funext q
  refine Option.ext fun k => ?_
  rw [Heap.drop_eq_some]
  have hm := utD_memA (p := frame) (sb := 12) (by norm_num) hp hsp q
  unfold dropHA
  by_cases hD : specPtr q ∈ utDA frame 12
  · simp only [if_pos hD]
    constructor
    · intro h; cases h
    · rintro ⟨hR, h0⟩
      exfalso
      apply hR
      have hq' := hm.1 hD
      unfold RegionD MeetsR
      rw [h0]
      simp only [Option.elim]
      have := Nat.two_pow_pos k.bits
      omega
  · simp only [if_neg hD]
    constructor
    · intro h0
      refine ⟨fun hR => ?_, h0⟩
      have o := off q k (by unfold dropHA; rw [if_neg hD]; exact h0)
      unfold RegionD MeetsR at hR
      rw [h0] at hR
      simp only [Option.elim] at hR
      omega
    · exact fun h => h.2

/-- A cap word of the dropped heap lies in a heap object. -/
theorem poolCapW_objA {Hd : Heap} (hH : HeapOK Hd) {b : U64} (h : W7.CapW Hd.tcbs Hd.omega Hd.frame b) :
    ∃ p k, Hd p = some k ∧ p.val ≤ b.val ∧ b.val < p.val + 2 ^ k.bits := by
  rcases h with ⟨t, ht, K, hK, rfl⟩ | ⟨⟨-, p, k, hp, -, hI⟩, -⟩
  · have htH : Hd t = some .tcb := ht
    have f := hH.fits t _ htH
    simp only [HKind.bits] at f
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨t, .tcb, htH, by omega, by simp only [HKind.bits]; omega⟩
  · exact ⟨p, k, hp, hI⟩

/-- **A slot of the dropped slot set is off the pool block** (its words are heap words, the heap is off the block). -/
theorem poolSlotOffA {Hd : Heap} {frame : U64} {OS : Set U64} (hH : HeapOK Hd) (hO : OSOK Hd.tcbs Hd.omega Hd.frame OS)
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    (hf8 : frame.val % 8 = 0) {y : U64} (hy : y ∈ OS) : y.val + 32 ≤ frame.val ∨ frame.val + 4096 ≤ y.val := by
  obtain ⟨al, hw⟩ := hO.slot y hy
  have fit := hO.fit y hy
  have w0 := poolCapW_objA hH (hw 0#u64 (by decide) (by decide))
  have w3 := poolCapW_objA hH (hw 24#u64 (by decide) (by decide))
  have e0 : (wa y 0#u64).val = y.val := by
    rw [wa_valP, show (0#u64 : U64).val = 0 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (wa y 24#u64).val = y.val + 24 := by
    rw [wa_valP, show (24#u64 : U64).val = 24 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨p0, k0, h0, a0, b0⟩ := w0
  obtain ⟨p3, k3, h3, a3, b3⟩ := w3
  have o0 := off p0 k0 h0
  have o3 := off p3 k3 h3
  have al' : y.val % 8 = 0 := al
  rw [e0] at a0 b0
  rw [e3] at a3 b3
  omega

/-- The slot set of the dropped record is P1's `OffR` of the undropped one. -/
theorem poolOS_eqA {H0 : Heap} {OS0 : Set U64} {frame : U64} (hp : frame.val + 2 ^ 12 ≤ 2 ^ 64)
    (hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64) (hf8 : frame.val % 8 = 0)
    (hH : HeapOK (dropHA (utDA frame 12) H0))
    (hO : OSOK (dropHA (utDA frame 12) H0).tcbs (dropHA (utDA frame 12) H0).omega (dropHA (utDA frame 12) H0).frame
      (dropSetA (utDA frame 12) OS0))
    (off : ∀ q k, dropHA (utDA frame 12) H0 q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val) :
    OffR frame.val (frame.val + 4096) OS0 = dropSetA (utDA frame 12) OS0 := by
  ext y
  have hm := utD_memA (p := frame) (sb := 12) (by norm_num) hp hsp y
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun hD => ?_⟩
    have := hm.1 hD
    omega
  · intro hy
    exact ⟨hy.1, poolSlotOffA hH hO off hf8 hy⟩

/-- `wa kb (AtOff i)` is the table word `atAF kb i`. -/
theorem poolAtOffA {kb i : U64} (hi : i.val < 128) : wa kb (AtOff i) = atAF kb i := by
  unfold AtOff atAF
  have hm : i &&& 127#u64 = i :=
    UScalar.eq_of_val_eq (by rw [and_maskA _ 7 _ rfl]; exact Nat.mod_eq_of_lt hi)
  rw [hm]

/-- The pool page's words are zero (`peAF`, as bytes). -/
theorem poolZeroWordsA {S : Type} {st : machine.Store S} [L : LawfulStore st] {s5 : S} {frame : U64}
    (h : ∀ lo : U64, lo.val < 512 → L.mem s5 (peAF frame lo) = 0#u64) :
    ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s5 (wa frame o) = 0#u64 := by
  intro o ho h8
  let lo : U64 := ⟨BitVec.ofNat 64 (o.val / 8)⟩
  have hlo : lo.val = o.val / 8 := by
    show (BitVec.ofNat 64 (o.val / 8)).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  have := h lo (by omega)
  have e : core.num.U64.wrapping_mul lo 8#u64 = o :=
    UScalar.eq_of_val_eq (by rw [wm8_valA (by omega)]; omega)
  unfold peAF at this
  rw [e] at this
  exact this

/-- The IPC heap coverage over the pool heap (the new object is `.other`). -/
theorem poolIpcHeapCovA {Hd : Heap} {frame : U64} {N E Rp : Set U64} (h : IpcHeapCovA Hd N E Rp) :
    IpcHeapCovA (PoolH Hd frame 12) N E Rp := by
  refine ⟨fun p hp => h.ntfn p ?_, fun p hp => h.ep p ?_, fun p hp => h.reply p ?_⟩ <;>
    rcases Heap.add_eq_some.1 ‹_› with ⟨-, e⟩ | ⟨-, e⟩ <;> first | exact e | cases e

/-- **The spec step keeps the scheduler globals** (`BodyKeepA`), from the step's facts and the last machine time. -/
theorem poolBodyKeepA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {H : Heap}
    {OS : Set U64} {s s' : S} {m : McState} {n : Nat} {x v frame fi i : U64} {D : Set ObjRef}
    {σu σ' : State Unit}
    (P : PoolStepA st Z H OS s s' (detype D σu) σ' m n x v frame fi i)
    (hl : σ'.machineState.lastMachineTime = σu.machineState.lastMachineTime) : BodyKeepA σu σ' := by
  have g := P.glob
  have det : ∀ p w, (detype D σu).kheap p = some w → σu.kheap p = some w := fun p w h => by
    by_cases hp : p ∈ D
    · change (if p ∈ D then none else σu.kheap p) = some w at h
      rw [if_pos hp] at h; cases h
    · change (if p ∈ D then none else σu.kheap p) = some w at h
      rw [if_neg hp] at h; exact h
  refine ⟨g.act, g.time, hl, g.cur, g.csc, g.cons, g.rls, fun p y k h => ?_, fun p x' h => ?_⟩
  · have ne : p ≠ specPtr frame := fun e => by rw [e, P.pool] at h; cases h
    rcases P.kh p ne with e | ⟨r, cs, cs', h1, h2, -⟩
    · exact det p _ (e.symm.trans h)
    · rw [h2] at h; cases h
  · have ne : p ≠ specPtr frame := fun e => by rw [e, P.pool] at h; cases h
    rcases P.kh p ne with e | ⟨r, cs, cs', h1, h2, -⟩
    · exact ⟨x', det p _ (e.symm.trans h), rfl⟩
    · rw [h2] at h; cases h

end helpers

section end_facts
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A64 P1's end facts for MakePool** at the final state `s5`, (`Stage3PoolJ5A`'s `j5` is built from the perform's J5 facts): the hypotheses of the
assembly [P]. `s σ0 m0` is the undropped record's state (the decode state), `s1` the state after the restart write. -/
structure PoolEndA (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (nA : U64)
    (Z0 Zd Zn : XSetsA) (H0 Hd : Heap) (OS0 OSd Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (s s1 s5 : S)
    (σ0 σ' : Fl4SpecA64.State Unit) (m0 m' : Fl4SpecA64.McState) (frame i : U64) : Prop where
  /-- the `J7A` transformer, from the old witnesses to P1's end facts. -/
  Ee : ∀ Pt Ub, J7BodyA st (J7R2A st ar nA) Z0 H0 OS0 s σ0 m0 Pt Ub →
    PoolJ7EndA st ar nA Z0 Zn Hd frame OSd s5 σ' m' Pt Ub
  hHE : HeapOK (PoolH Hd frame 12)
  hsys : SysL st (PoolH Hd frame 12) Zd.Cs OSd ia ie s5
  hsym : SymL st (PoolH Hd frame 12) Zd.Cs s5
  hblk : ∃ Ac', BlkOK st (PoolH Hd frame 12).tcbs Zd.Cs (PoolH Hd frame 12).omega (PoolH Hd frame 12)
    (PoolH Hd frame 12).frame (PoolH Hd frame 12).replies (PoolH Hd frame 12).scs (PoolH Hd frame 12).ntfns
    (PoolH Hd frame 12).scBits Ac' s5
  hpo : PoolOff st (PoolH Hd frame 12) Zd.Cs OSd s5
  /-- the other ASID-table words are kept (`PoolPost.tabI`). -/
  hother : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 → o ≠ AtOff i →
    L.mem s5 (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o)
  vsz : PtZ st (utVsPtA st Pp Tb Lv s) s s5
  hgrow : utVsPtA st (insert frame Pp) Tb Lv s5 ⊆ utVsPtA st Pp Tb Lv s1 ∪ {frame}

end end_facts

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {nA : U64}
variable {AR : A → HwRootA → Prop}

set_option maxHeartbeats 4000000 in
/-- **The record after MakePool** (module docstring). `Jd` is the dropped record at the decode state, `J` the dropped
record after the caller's restart write (`of_restartCurA`), `J0` the undropped `J7A`. -/
theorem poolRecordA {Z Zn : XSetsA} {H0 : Heap} {OS0 U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s s1 s5 : S} {a : A} {σ0 σ1 σd σ' : State Unit} {m m' : McState} {parent dest : CslotPtr}
    {frame fi i base : U64}
    (C : PoolCtxA st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) s s5 a σ1 σ'
      Zn m m' parent dest frame fi i base)
    (Jd : JStage3A st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) U Ac Pp Tb
      Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σd m')
    (J : JStage3A st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) U Ac Pp Tb
      Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m')
    (J0 : J7A st (J7R2A st ar nA) Z H0 OS0 s σ0 m)
    (hs1 : s1 = L.wr s (stA (L.curW s)) sched.TS_RESTART) (hK : OSKeep st (dropSetA (utDA frame 12) OS0) s s1)
    (hR : ∀ p ∈ utDA frame 12, σ1.kheap p = none) (hdr : dest.2.length ≠ 0)
    (End : PoolEndA st ar nA Z (dropZA (utDA frame 12) Z) Zn H0 (dropHA (utDA frame 12) H0) OS0
      (dropSetA (utDA frame 12) OS0) Pp Tb Lv ia ie s s1 s5 σ0 σ' m m' frame i) :
    (∃ Ac', JStage3A st AR Zn (PoolH (dropHA (utDA frame 12) H0) frame 12) (dropSetA (utDA frame 12) OS0)
      (utUserA (PoolH (dropHA (utDA frame 12) H0) frame 12) U) Ac' (insert frame Pp) Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7A st (J7R2A st ar nA)) s5 a σ' m') ∧
    PoolStepA st (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H0) (dropSetA (utDA frame 12) OS0) s1 s5 σ1 σ' m' n
      (cslotAddrA parent) (cslotAddrA dest) frame fi i := by
  obtain ⟨G', hG⟩ : ∃ G', G' = Zn.G := ⟨_, rfl⟩
  have eZn : Zn = { dropZA (utDA frame 12) Z with Pp := insert frame (dropZA (utDA frame 12) Z).Pp, G := G' } := by
    rw [hG]; exact C.zn
  clear hG
  subst eZn
  have e12 : (12#u64 : U64).val = 12 := rfl
  have hks1 : L.ksb s1 = L.ksb s := by rw [hs1]; exact L.ksb_wr _ _ _
  obtain ⟨Sh0, Sh, P⟩ := poolShapeFullA C hs1 J hK hR hdr
  have hxO : cslotAddrA parent ∈ dropSetA (utDA frame 12) OS0 := Jd.j5.2.1 _ (C.absP.isSlot Jd.j.1.place)
  have off := poolHeap_offA Jd.objAlloc C hxO
  -- the pool block's bounds
  have hwin := Jd.utWin (cslotAddrA parent) hxO frame 12#u64 fi C.hcp
  have hbase : layout.PPTR_BASE.val = 18446603336221196288 := by unfold layout.PPTR_BASE; rfl
  rw [hbase, e12] at hwin
  have hp : frame.val + 2 ^ 12 ≤ 2 ^ 64 := by omega
  have hsp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64 := by rw [specPtr_toNat]; omega
  have hfz : frame ≠ 0#u64 := fun e => by
    have h0 : frame.val = 0 := by rw [e]; rfl
    omega
  obtain ⟨hpal, -, -⟩ := Jd.sys.sysl.sys.ur.utv Jd.sys.sysl.sys.stz.1.1 hxO C.hcp
  rw [e12] at hpal
  have hf8 : frame.val % 8 = 0 := by omega
  obtain ⟨-, hks⟩ := Jd.sys.sysl.sys.stz.2.2 _ hxO frame 12#u64 fi C.hcp
  rw [e12] at hks
  have ksb5 : L.ksb s5 = L.ksb s := P.w.1.trans hks1
  -- the other groups
  have asid : ∀ j q, σ'.archState.armAsidTable j = some (specPtr q) →
      q = frame ∨ σ1.archState.armAsidTable j = some (specPtr q) := by
    intro j q h
    rw [Sh.tab] at h
    change Function.update σ1.archState.armAsidTable (BitVec.ofNat 7 i.val) (some (specPtr frame)) j =
      some (specPtr q) at h
    by_cases hj : j = BitVec.ofNat 7 i.val
    · subst hj
      simp only [Function.update_self] at h
      exact Or.inl (specPtr_inj (Option.some.inj h)).symm
    · right
      rw [Function.update_of_ne hj] at h
      exact h
  obtain ⟨CO, HO⟩ := poolMemA C Jd J hs1 hK P.fresh
    (fun p hp => by
      rcases P.kh p hp with h | ⟨r, cs, cs', h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r, cs, cs', h1, h2⟩)) asid
  have RO := poolRt_recA C J P End.hsym
  have hbv := poolRt_bufVsA (Tb' := Tb) (Lv' := Lv) C J P End.hgrow
  have hcore : SchedCoreA st (PoolH (dropHA (utDA frame 12) H0) frame 12).tcbs (dropZA (utDA frame 12) Z).Cs s5
      (dropZA (utDA frame 12) Z).Q (dropZA (utDA frame 12) Z).R := by
    rw [poolHE_tcbs off, Jd.tcbs]; exact Sh0.sched.sr.core
  -- the sys group
  have hj5 : J5A st { dropZA (utDA frame 12) Z with Pp := insert frame (dropZA (utDA frame 12) Z).Pp, G := G' }
      (PoolH (dropHA (utDA frame 12) H0) frame 12) (dropSetA (utDA frame 12) OS0) s5 σ' m' :=
    poolJ5_outA Jd.j5 rfl C.j5c Set.Subset.rfl
    (fun y hy => Jd.j5.2.1 y hy) (fun y hy hn => C.expo.capK y hy (fun e => hn (e ▸ C.absP.isSlot Jd.j.1.place))
      (fun e => hn (e ▸ C.absD.isSlot Jd.j.1.place)))
  obtain ⟨⟨Ac', SO⟩, j5⟩ := poolSysEndA Jd J0 rfl End.Ee
    (poolDrop_regionA hp hsp off) (poolOS_eqA hp hsp hf8 Jd.sys.ent.heap Jd.sys.ent.os off).symm Set.Subset.rfl
    End.hHE rfl ksb5 (by rcases hks with g | g <;> omega) Jd.sys.ent.ksw End.hsys End.hsym End.hblk End.hpo
    (AtOff.v i) (by rw [poolAtOffA C.hi]; exact C.hfree) (by rw [ksb5, poolAtOffA C.hi]; exact C.expo.tab) hfz
    End.hother (poolZeroWordsA C.expo.pool) End.vsz hcore hj5
  refine ⟨⟨Ac', ?_⟩, P⟩
  exact
    { sys := SO.sys
      j := C.jat
      tcbs := SO.tcbs
      scs := SO.scs
      sq := SO.sq
      ap := SO.ap
      pp := SO.pp
      s1 := SO.s1
      ko := SO.ko
      ptH := HO.ptH
      tabInj := Sh0.spec.tabInj
      poolOff := SO.poolOff
      objAlloc := CO.objAlloc
      idleAnchor := CO.idleAnchor
      vsVc := HO.vsVc
      sr := Sh0.sched.sr
      scCov := Sh0.ipc.scCov
      scSize := HO.scSize
      ep := Sh0.ipc.ep
      ntfn := Sh0.ipc.ntfn
      reply := Sh0.ipc.reply
      bufCover := Sh0.ipc.bufCover
      bufNative := Sh0.ipc.bufNative
      iplaced := Sh0.ipc.iplaced
      ipcPlace := Sh0.ipc.ipcPlace
      idleNoFault := Sh0.ipc.idleNoFault
      mcp := Sh0.ipc.mcp
      yieldRel := Sh0.ipc.yieldRel
      sinv := Sh0.ipc.sinv
      setsInH := HO.setsInH
      utIpc := HO.utIpc
      ipcTh := Sh0.ipc.ipcTh
      deadExt := HO.deadExt
      specFree := Sh0.spec.specFree
      utBlk := CO.utBlk
      unmPt := HO.unmPt
      tabS1 := HO.tabS1
      tabExt := HO.tabExt
      specZero := Sh0.spec.specZero
      origLive := Sh0.spec.origLive
      nullOrig := Sh0.spec.nullOrig
      thPos := HO.thPos
      frBase := HO.frBase
      devFr := HO.devFr
      finCov := Sh0.spec.finCov
      idleAll := Sh0.spec.idleAll
      ipcHeapCov := poolIpcHeapCovA Sh0.ipc.ipcHeapCov
      zombieNoVcpu := CO.zombieNoVcpu
      zombieTcb := CO.zombieTcb
      bufOff := HO.bufOff
      vsOk := SO.vsOk
      bufAl := Sh0.ipc.bufAl
      zombieBnd := CO.zombieBnd
      devUtOff := CO.devUtOff
      sidle := Sh0.sched.sidle
      capTy := CO.capTy
      scCpu := Sh0.sched.scCpu
      scNZ := Sh0.sched.scNZ
      vcRun := Sh0.sched.vcRun
      vcSym1 := Sh0.sched.vcSym1
      runVcpu := Sh0.sched.runVcpu
      vcSym2 := Sh0.sched.vcSym2
      blkQ := Sh0.blkQ
      heapWin := RO.heapWin
      coresAll := RO.coresAll
      ptCapIn := RO.ptCapIn
      symL := RO.symL
      fhOK := RO.fhOK
      vfh := RO.vfh
      zwf := RO.zwf
      schedValid := RO.schedValid
      utWin := RO.utWin
      devWin := RO.devWin
      vcBack := RO.vcBack
      runBack := RO.runBack
      vcSnap := RO.vcSnap
      vcOS := RO.vcOS
      userFr := RO.userFr
      frTh := RO.frTh
      bfSpec := Sh0.bfSpec
      curVcpuNone := Sh0.curVcpuNone
      ipcSorted := Sh0.ipc.ipcSorted
      activeReplyScs := Sh0.ipc.activeReplyScs
      domOK := RO.domOK
      ipiZero := RO.ipiZero
      bufVs := hbv
      j5 := j5
      j7 := SO.j7 }


variable (st ar nA AR) in
/-- **The post of the MakePool run with its record** (module docstring): the spec restart and perform, `BodyKeepA`, and the
whole record at the grown sets. -/
def PoolRecPostA (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (a : A)
    (σ : State Unit) (m : McState) (parent dest : CslotPtr) (frame base : U64)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
        ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
  (∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ σ1 = stUpdA σ σ.curThread x .restart) ∧
        ∃ σ' rv, (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
            (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run σ1).1 ∧
          BodyKeepA σ1 σ' ∧
          ∃ (Zn : XSetsA) (Ac' : Set U64), res = (.Ok (), res.2.1, a) ∧
            Zn = { dropZA (utDA frame 12) Z with Pp := insert frame (dropZA (utDA frame 12) Z).Pp, G := Zn.G } ∧
            TreeA st (dropSetA (utDA frame 12) OS) Zn.G.chains Zn.G.par res.2.1 ∧
            JStage3A st AR Zn (PoolH (dropHA (utDA frame 12) H) frame 12) (dropSetA (utDA frame 12) OS)
              (utUserA (PoolH (dropHA (utDA frame 12) H) frame 12) U) Ac' (insert frame (dropSetA (utDA frame 12) Pp))
              Tb Lv ia ie (dropSetA (utDA frame 12) N) (dropSetA (utDA frame 12) E) (dropSetA (utDA frame 12) Rp)
              (dropBfA (utDA frame 12) Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) res.2.1 a σ'
              (dropMA (utDA frame 12) m)

set_option maxHeartbeats 4000000 in
/-- **MakePool's perform with the whole record** (module docstring): `makePool_perform_dropA`'s run, then the record at
the grown sets. `Fin` is the P1 end state (`PoolEndA`) at the run's final state: guarded by the run equation and the
perform's post (`PoolCtxA`), so it is not an all-states premise. `hnvm` is `of_restartCurA`'s, `hCp hCd` and `hdr` [W]. -/
theorem makePool_recordA {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    {parent dest : CslotPtr} {frame fi i base : U64}
    (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hcd : capA st s (cslotAddrA dest) = .Null)
    (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64) (hbase : base.val = i.val * 512)
    (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s
      (.Untyped frame 12#u64 fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex (cslotAddrA parent))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s →
      specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA frame 12)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA frame 12)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hCp : ∃ pp, parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
    (hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length))
    (hdr : dest.2.length ≠ 0)
    (hlast : ∀ (σ1 σ' : State Unit) (rv : List Data),
      (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run σ1).1 →
      σ'.machineState.lastMachineTime = σ1.machineState.lastMachineTime)
    (Fin : ∀ (s5 : S) (σ1 σ' : State Unit) (Zn : XSetsA),
      (Jd : JStage3A st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) U Ac
        (dropSetA (utDA frame 12) Pp) Tb Lv ia ie (dropSetA (utDA frame 12) N) (dropSetA (utDA frame 12) E)
        (dropSetA (utDA frame 12) Rp) (dropBfA (utDA frame 12) Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a
        (detype (utDA frame 12) σ) (dropMA (utDA frame 12) m)) →
      PoolCtxA st AR (dropZA (utDA frame 12) Z) (dropHA (utDA frame 12) H) (dropSetA (utDA frame 12) OS) s s5 a σ1 σ' Zn m
        (dropMA (utDA frame 12) m) parent dest frame fi i base →
      (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let s2 ← obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false)
        let s3 ← st.clear_free s2 frame 4096#u64
        let s4 ← cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest)
        let s5 ← vspace.set_asid_table st s4 i frame
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) = ok (.Ok (), s5, a) →
      PoolEndA st ar nA Z (dropZA (utDA frame 12) Z) Zn H (dropHA (utDA frame 12) H) OS (dropSetA (utDA frame 12) OS)
        (dropSetA (utDA frame 12) Pp) Tb Lv ia ie s (L.wr s (stA (L.curW s)) sched.TS_RESTART) s5 σ σ' m
        (dropMA (utDA frame 12) m) frame i) :
    (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false)
      let s3 ← st.clear_free s2 frame 4096#u64
      let s4 ← cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest)
      let s5 ← vspace.set_asid_table st s4 i frame
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) ⦃ res => PoolRecPostA st ar nA AR Z H OS U Pp Tb Lv ia ie N E Rp Bf stack κ n a σ m parent dest frame base res ⦄ := by
  have main := makePool_perform_dropA J RS hT hYAs hcO hAp hAd hcp hnc hcd hi hfree hbase hdc Dp P othT othC hn
  obtain ⟨res, hres, h⟩ := spec_existsA main
  rw [hres, WP.spec_ok]
  unfold PoolRecPostA
  obtain ⟨σ1, hst, σ', rv, hrun, Zn, hr, hZn, hJ, hTree, hCar, Jd, RS', hD, hAp', hAd', hX, hj5c⟩ := h
  obtain ⟨pp, hpp1, hpp2⟩ := hCp
  obtain ⟨pd, hpd1, hpd2⟩ := hCd
  have C := PoolCtxA.ofDrop (Z := Z) rfl hZn rfl hX hJ hTree hj5c hD hcp hnc hcd hi hfree hbase hAp' hAd'
    ⟨hpp1, hpp2⟩ ⟨hpd1, hpd2⟩
  -- the restart on both records
  obtain ⟨x, hkx, -, hset0, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm
    RS.cur RS.vs RS.vc
  obtain ⟨x', hkx', -, -, J1, -, hOS1, -⟩ := Jd.of_restartCurA RS'.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS'.sym RS'.run hnvm RS'.cur RS'.vs RS'.vc
  have curK : σ.curThread ∉ utDA frame 12 := fun hc => by
    change (if σ.curThread ∈ utDA frame 12 then none else σ.kheap σ.curThread) = some (.tcb x') at hkx'
    rw [if_pos hc] at hkx'
    cases hkx'
  have exx : x' = x := by
    change (if σ.curThread ∈ utDA frame 12 then none else σ.kheap σ.curThread) = some (.tcb x') at hkx'
    rw [if_neg curK, hkx] at hkx'
    injection hkx' with h1
    injection h1 with h2
    exact h2.symm
  have eσ : σ1 = stUpdA σ σ.curThread x .restart := by
    have h := hst.symm.trans hset0
    have h1 := (Prod.mk.inj h).1
    exact (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 h1))
  have eσ1 : detype (utDA frame 12) σ1 = stUpdA (detype (utDA frame 12) σ) (detype (utDA frame 12) σ).curThread x' .restart := by
    rw [eσ, exx]
    exact (ut_detype_updA curK _).symm
  have hR : ∀ p ∈ utDA frame 12, (detype (utDA frame 12) σ1).kheap p = none := fun p hp => by
    change (if p ∈ utDA frame 12 then none else σ1.kheap p) = none
    rw [if_pos hp]
  rw [← eσ1] at J1
  obtain ⟨⟨Ac', hrec⟩, hP⟩ := poolRecordA C Jd J1 J.j7 rfl hOS1 hR hdr (Fin _ _ _ _ Jd C (hres.trans (congrArg ok hr)))
  refine ⟨σ1, hst, ⟨x, hkx, eσ⟩, σ', rv, hrun, ?_, Zn, Ac', hr, hZn, hTree, hrec⟩
  exact poolBodyKeepA hP (hlast σ1 σ' rv hrun)
end top

end

end Fl4ProofsA64.P3
