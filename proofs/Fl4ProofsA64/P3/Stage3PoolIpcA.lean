/-
P3 (aarch64, Stage 4, line vsx-D): **the spec, IPC and scheduler fields of the record after
`ARMASIDControlMakePool`**, the pool twins of `P3/UtAsmIpcA` and `P3/UtAsmSchedA` (the spec side is
`Stage3PoolSpecA`). One transfer from the dropped record (after the caller's restart, so the caller's state word is
not written) to the post state.

`PoolStepA` states the step on the record before it (the dropped record: no joint object meets the pool page). The
FL4 footprint is the cap words, the pool page and the ASID-table word `i`; no CDT, ASID or user-memory word of the
spec is read by these fields. From it:

* `poolRt_clrA`, `poolRt_atOffA`, `poolRt_keepA`: no relation word is written.
* `poolRt_asmIpcSchedA`: `UtAsmSpecOutA`, `UtAsmIpcOutA`, `UtAsmSchedOutA` and `BlkQueuedA` after the step. The
  Retype IPC bundle and `utRt_sidleA` are applied with no new thread, SC or IPC object, at the spec state with the
  old machine and arch state; the fields that depend on the spec state's identity are then restated at the real state.

No named premise: hypotheses only. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolSpecA
import Fl4ProofsA64.P3.UtAsmIpcA
import Fl4ProofsA64.P3.UtAsmSchedA
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P3.UtClrA
import Fl4ProofsA64.P3.UtApIpcA
import Fl4ProofsA64.P3.UtZeroSpecA
import Fl4ProofsA64.P3.Stage3CapSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {x v frame base fi i : U64}

/-- **The step, on the record before it**: `x` is the parent untyped's slot, `v` the destination slot, `frame` the
parent's 4 KiB block, `i` the ASID-table index. -/
structure PoolStepA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (H : Heap) (OS : Set U64) (s s' : S)
    (σ σ' : State Unit) (m : McState) (n : Nat) (x v frame fi i : U64) : Prop where
  mem : x ∈ OS
  cap : capA st s x = .Untyped frame 12#u64 fi false
  slot : IsSlotA Z.th x
  /-- every slot of the typed heap is a slot of the store. -/
  sub : ∀ y, IsSlotA Z.th y → y ∈ OS
  /-- the destination is not a TCB's buffer slot. -/
  vsb : ∀ t ∈ Z.T, v ≠ sbWordA t
  hi : i.val < 128
  /-- no joint object meets the pool page (the dead-object drop). -/
  disj : ∀ q bytes, JointObjectA Z H q bytes → q.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ q.val
  w : WritesIn st s s' (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
    (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = atAF (L.ksb s) i)
  capK : ∀ y ∈ OS, y ≠ x → y ≠ v → capA st s' y = capA st s y
  fresh : σ.kheap (specPtr frame) = none
  pool : σ'.kheap (specPtr frame) = some (.archObj (.asidPool fun _ => none))
  /-- only CNodes change besides the pool. -/
  kh : ∀ p, p ≠ specPtr frame → σ'.kheap p = σ.kheap p ∨
    ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs') ∧
      (wellFormedCnodeN r cs' → wellFormedCnodeN r cs)
  glob : SpecGlobA σ { σ' with machineState := σ.machineState, archState := σ.archState }
  /-- the spec's memory changes only by zeroing bytes of the page. -/
  um : ∀ w, σ'.machineState.underlyingMemory w = σ.machineState.underlyingMemory w ∨
    (σ'.machineState.underlyingMemory w = 0 ∧ ∃ q : U64, w = specPtr q ∧ frame.val ≤ q.val ∧ q.val < frame.val + 4096)
  cdt : ∀ c d, σ'.cdt c = some d → σ.cdt c = some d ∨
    ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → c.1 ≠ specPtr q ∧ d.1 ≠ specPtr q
  tabInj : ∀ i j r, σ'.archState.armAsidTable i = some r → σ'.archState.armAsidTable j = some r → i = j
  irq : SpecIrqA σ'
  newCap : ∀ sl, (∃ sl0, specCapAtA σ' sl = specCapAtA σ sl0) ∨ ∀ c, specCapAtA σ' sl = some c → NoIdleCapV m n c

/-- The pool page holds no object, node or kernel-state word. -/
theorem poolRt_clrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x v frame fi i) :
    UtClrA st Z H s frame.val (frame.val + 4096) := by
  obtain ⟨hnodes, hks⟩ := J.sys.sysl.sys.stz.2.2 x P.mem frame 12#u64 fi P.cap
  have h12 : (12#u64 : U64).val = 12 := rfl
  rw [h12] at hnodes hks
  refine ⟨P.disj, fun c hc => ?_, ?_⟩
  · rcases hnodes c hc with g | g <;> omega
  · rcases hks with g | g <;> omega

/-- **No relation word is an ASID-table word.** -/
theorem poolRt_atOffA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {i b : U64} (hi : i.val < 128) (h : UtWhereA st Z H m s σ b) : b ≠ atAF (L.ksb s) i := by
  intro eb
  have hk : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have v := atAF_valA hk hi
  rw [← eb] at v
  have P := J.j.1.place
  -- a word of a non-CNode object, or of a block of 4096 bytes or more, is off the table
  have obj : ∀ q k, Z.th q = some k → (∀ r, k ≠ .cnode r) → q.val ≤ b.val → b.val < q.val + k.size → False := by
    intro q k hq nc h1 h2
    have ni : ¬ IrqNodeA (L.ksb s) q := by
      rintro ⟨j, hj, e⟩
      have := P.irq j hj
      rw [← e, hq] at this
      exact nc 0 (Option.some.inj this)
    have := P.ks q k hq ni
    unfold ksSizeA at this
    omega
  cases h with
  | tcb t ht h1 h2 =>
    exact obj t _ (ut_tcbThA J ht).1 (fun _ e => by cases e) (by omega) (by simp only [ObjKindA.size]; omega)
  | ibuf t ht e =>
    have w := ut_sbValA J ht
    refine obj t _ (ut_tcbThA J ht).1 (fun _ e => by cases e) ?_ ?_
    · rcases e with e | e <;> rw [e] <;> omega
    · simp only [ObjKindA.size]; rcases e with e | e <;> rw [e] <;> omega
  | other q len hq h1 h2 => exact obj q _ hq (fun _ e => by cases e) h1 h2
  | sc c y k hc hk' ha =>
    have := (J.sr.scp.out c hc y k hk' b ha).2
    unfold ksSizeA at this
    omega
  | node c o hc ho e =>
    have w : b.val = L.nodeBase s c + o.val := by rw [e]; exact nodeAt_val (J.sq.nodes c hc) ho
    obtain ⟨cn, _, hcn, hcs⟩ := J.j.1.csN
    have : c.val < 128 := by have := (hcs c).1 hc; omega
    unfold LawfulStore.nodeBase at w
    omega
  | glob o ho e =>
    have w : b.val = (L.ksb s).val + o.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    omega

/-- A word that no slot of the store holds is not written, if off the page and the table word. -/
theorem poolRt_memA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x v frame fi i) {b : U64} (al : Aligned b) (ns : ¬ InOS OS b)
    (pg : ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096)) (at' : b ≠ atAF (L.ksb s) i) :
    L.mem s' b = L.mem s b := by
  refine P.w.mem_eq al fun h => ?_
  rcases h with (⟨t, ht, K, hK, e⟩ | ⟨h, -⟩) | h | h
  · have ht' : t ∈ Z.T := by rw [← J.tcbs]; exact ht
    have f := (ut_tcbThA J ht').2
    have bv : b.val = t.val + K.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have jlt : K.val / 32 < 7 := by omega
    have sl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 (K.val / 32))) :=
      ⟨_, Or.inr ⟨(ut_tcbThA J ht').1, K.val / 32, by simp [tcbSlotsA]; omega, rfl⟩⟩
    have sv : (slotAddrA (specPtr t) (BitVec.ofNat 64 (K.val / 32))).val = t.val + 32 * (K.val / 32) :=
      slotAddrA_valN (by omega)
    exact ns ⟨_, P.sub _ sl, by omega, by omega⟩
  · exact ns h
  · exact pg h
  · exact at' h

/-- **No word the relations read, outside a TCB's buffer slot, is written.** -/
theorem poolRt_keepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x v frame fi i) {b : U64} (al : Aligned b)
    (h : UtRdA st Z N E Rp Bf m s σ b)
    (sb : (∀ t ∈ Z.T, b ≠ sbWordA t ∧ b ≠ wa (sbWordA t) 8#u64) ∨ SReadA st Z m s σ b) :
    L.mem s' b = L.mem s b := by
  have wh := ut_rd_whereA J h
  have node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → b = L.nodeAt s c o → ¬ InOS OS b := by
    intro c hc o ho e g
    obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
    exact capw_ne_node q (inOS_capw J.sys.ent.os al g) hc ho e
  have ns : ¬ InOS OS b := by
    by_cases hs : SReadA st Z m s σ b
    · by_cases hn : b = nwA st s
      · have h0 : (0#u64 : U64) ∈ Z.Cs := by
          obtain ⟨k, hk, -, h⟩ := J.j.1.csN
          exact (h 0#u64).2 (by simpa using hk)
        exact node 0#u64 h0 layout.node.DEBUG_TCBS (by rw [debug_val]; omega) hn
      · exact (utRt_rdOffA J al (Or.inr ⟨hs, hn⟩)).1
    · have hb : UtRdBA st Z N E Rp Bf b := h.resolve_left hs
      exact (utRt_rdOffA J al (Or.inl ⟨hb, sb.resolve_right hs⟩)).1
  exact poolRt_memA J P al ns (ut_rd_regionA J (poolRt_clrA J P) h) (poolRt_atOffA J P.hi wh)

/-- **The spec, IPC and scheduler fields after MakePool.** `th'` / `H'` are the grown typed heap and heap (the pool is
a ghost `other` object on the page); `OS'` the slot set with its cap split `F` and `hoth` as in `Stage3PoolCapsA`. -/
theorem poolRt_asmIpcSchedA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (P : PoolStepA st Z H OS s s' σ σ' m n x v frame fi i)
    {base : U64} (F : PoolSlotsA st OS OS' s s' x v frame base)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (frame.val + 4096 ≤ q.val ∨ q.val + 2 ^ b.val ≤ frame.val) ∨
        (q.val ≤ frame.val ∧ frame.val + 4096 ≤ q.val + f.val))
    {th' : TypedHeapA} {Pp' : Set U64} {G' : MdbGhostA} (hth : ∀ q k, Z.th q = some k → th' q = some k)
    (hthN : ∀ q k, th' q = some k → Z.th q = some k ∨ (frame.val ≤ q.val ∧ q.val + k.size ≤ frame.val + 4096))
    (hthT : ∀ t, th' t = some .tcb ↔ t ∈ Z.T) (hpl : PlaceA th' (L.ksb s'))
    (horig : ∀ sl, σ'.isOriginalCap sl = true →
      (σ.isOriginalCap sl = true ∧ specCapAtA σ' sl = specCapAtA σ sl) ∨
        ((∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → sl.1 ≠ specPtr q) ∧ AbsSlotA th' sl ∧
          specCapAtA σ' sl ≠ some .nullCap))
    (hN : ∀ q, H' q = some .ntfn → H q = some .ntfn) (hE : ∀ q, H' q = some .ep → H q = some .ep)
    (hR : ∀ q, H' q = some .reply → H q = some .reply) :
    UtAsmSpecOutA st { Z with th := th', Pp := Pp', G := G' } OS' ia ie s' σ' m ∧
    UtAsmIpcOutA st Z.T Z.C th' H' N E Rp Bf stack n s' σ' m ∧
    UtAsmSchedOutA st { Z with th := th', Pp := Pp', G := G' } κ s' σ' m n ∧
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have hks : L.ksb s' = L.ksb s := P.w.1
  have hcpu : L.cpu s' = L.cpu s := P.w.2.1
  have clr := poolRt_clrA J P
  have keepR : ∀ b, Aligned b → UtRdA st Z N E Rp Bf m s σ b →
      (∀ t ∈ Z.T, b ≠ sbWordA t ∧ b ≠ wa (sbWordA t) 8#u64) → L.mem s' b = L.mem s b :=
    fun _ al h g => poolRt_keepA J P al h (Or.inl g)
  have keepS : ∀ b, Aligned b → SReadA st Z m s σ b → L.mem s' b = L.mem s b :=
    fun _ al h => poolRt_keepA J P al (Or.inl h) (Or.inr h)
  have footN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := fun b al h =>
    keepR b al (Or.inr (Or.inr (Or.inl h))) (utRt_sbOffA J (Or.inr h))
  have footE : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := fun b al h =>
    keepR b al (Or.inr (Or.inl h)) (utRt_sbOffA J (Or.inl h))
  have tf : ∀ u ∈ Z.T, u.val + 4096 ≤ 2 ^ 64 := fun u hu => (ut_tcbThA J hu).2
  have sbv : ∀ u ∈ Z.T, (sbWordA u).val = u.val + 64 := fun u hu => (ut_sbValA J hu).1
  have ta : ∀ u ∈ Z.T, u.val % 4096 = 0 := fun u hu => by
    have := J.j.1.place.align u _ (ut_tcbThA J hu).1
    simpa only [ObjKindA.size] using this
  -- a TCB word above the slots is no buffer-slot word
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
      UtRdA st Z N E Rp Bf m s σ (wa u K) → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K k0 k1 k8 g
    have fu := tf u hu
    have au := ta u hu
    have e : (wa u K).val = u.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    refine keepR _ (by show _ % 8 = 0; omega) g fun t ht => ?_
    have v0 := sbv t ht
    have ft := tf t ht
    have at8 := ta t ht
    have v8 : (wa (sbWordA t) 8#u64).val = t.val + 72 := by
      rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, v0]; exact Nat.mod_eq_of_lt (by omega)
    constructor <;> intro h <;> have := congrArg UScalar.val h <;> omega
  have tW : ∀ u ∈ Z.T, ∀ b, (b = mcpA u ∨ b = yieldA u ∨ b = sbWordA u ∨ b = wa (sbWordA u) 8#u64 ∨
      b = wa u 3512#u64 ∨ b = wa u 3664#u64 ∨ b = flagsA u) → UtRdA st Z N E Rp Bf m s σ b :=
    fun u hu b h => Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩)))
  have linkW : ∀ rp ∈ Rp, ∀ K : U64, K = 8#u64 ∨ K = 16#u64 → (wa rp K = rNextA rp ∨ wa rp K = rPrevA rp) →
      L.mem s' (wa rp K) = L.mem s (wa rp K) := by
    intro rp hrp K hK hw
    have R := J.iplaced.e.rep rp hrp
    have K8 : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have e : (wa rp K).val = rp.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa rp K) := by show _ % 8 = 0; omega
    refine keepR _ al (Or.inr (Or.inr (Or.inr (Or.inl ⟨rp, hrp, hw⟩)))) fun t ht => ?_
    have v0 := sbv t ht
    have ft := tf t ht
    have v8 : (wa (sbWordA t) 8#u64).val = t.val + 72 := by
      rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, v0]; exact Nat.mod_eq_of_lt (by omega)
    have d := J.iplaced.e.rt rp hrp t ht
    constructor <;> intro h <;> have := congrArg UScalar.val h <;> omega
  have sbCap : ∀ u ∈ Z.T, capA st s' (sbWordA u) = capA st s (sbWordA u) := by
    intro u hu
    have sl : IsSlotA Z.th (sbWordA u) :=
      ⟨u, Or.inr ⟨(ut_tcbThA J hu).1, 2, by simp [tcbSlotsA], (bufSlot_eqA u).symm⟩⟩
    refine P.capK _ (P.sub _ sl) (fun e => ?_) (fun e => P.vsb u hu e.symm)
    exact ut_rd_slotA J P.mem P.cap P.slot (Or.inl e) (tW u hu _ (Or.inr (Or.inr (Or.inl rfl))))
  -- the creation, at the old machine and arch state
  let σo : State Unit := { σ' with machineState := σ.machineState, archState := σ.archState }
  have O : UtNewObjA σ σo (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) :=
    poolRt_specObjA P.fresh P.pool P.kh P.glob
  have kt : ∀ p y, σ.kheap p = some (.tcb y) → σ'.kheap p = some (.tcb y) := fun p y h =>
    O.keep p _ h (fun _ _ e => by cases e)
  have ks : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k) := fun p y k h =>
    O.keep p _ h (fun _ _ e => by cases e)
  have bt : ∀ p y, σ'.kheap p = some (.tcb y) → σ.kheap p = some (.tcb y) := fun p y h => by
    rcases O.back p _ h (fun _ _ e => by cases e) with g | ⟨-, e⟩
    · exact g
    · cases e
  have bs : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k) := fun p y k h => by
    rcases O.back p _ h (fun _ _ e => by cases e) with g | ⟨-, e⟩
    · exact g
    · cases e
  have irqo : SpecIrqA σo := ⟨P.irq.node, P.irq.slot, P.irq.ref⟩
  -- the spec side
  have spec : UtAsmSpecOutA st { Z with th := th', Pp := Pp', G := G' } OS' ia ie s' σ' m := by
    refine poolRt_asmSpecA J F hoth
      { th := hth, cs := rfl, idleW := fun c hc o ho => ?_, kheapNone := fun q hq off => ?_, um := fun w e => ?_,
        cdt := P.cdt, orig := horig, cnode := fun q r cs e w => ?_, tcb := fun q y e => ⟨y, bt q y e⟩,
        tabInj := P.tabInj }
    · have nc := J.sq.nodes c hc
      have o4 : o.val < 4288 ∧ o.val % 8 = 0 := by
        rcases ho with rfl | rfl <;> simp [layout.node.IDLE_THREAD, layout.node.IDLE_SC]
      have al : Aligned (L.nodeAt s c o) := by
        show _ % 8 = 0
        rw [nodeAt_val nc o4.1]
        have := nc.align
        omega
      rw [nodeAt_ksb hks]
      exact keepS _ al (Or.inl ⟨c, hc, o, o4.1, rfl⟩)
    · have h1 : specPtr q ≠ specPtr frame := fun g => by
        have := specPtr_inj g
        rw [this] at off
        omega
      rcases P.kh _ h1 with g | ⟨r, cs, cs', g, -⟩
      · rw [g]; exact hq
      · rw [hq] at g; cases g
    · rcases P.um w with g | ⟨g, -⟩
      · rw [g]; exact e
      · exact g
    · have h1 : q ≠ specPtr frame := fun g => by rw [g, P.pool] at e; cases e
      rcases P.kh q h1 with g | ⟨r0, cs0, cs1, g0, g1, wf⟩
      · exact ⟨cs, g ▸ e, w⟩
      · have h := Option.some.inj (g1.symm.trans e)
        simp only [KernelObject.cnode.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨cs0, g0, wf w⟩
  have Ki : UtAsmIpcInA st Z th' H H' N E Rp Bf ∅ ∅ ∅ ∅ ∅ (fun _ => False) s s' σ σo m m
      (fun q => q = specPtr frame) (.archObj (.asidPool fun _ => none)) :=
    { spec := O
      grow := ⟨hth, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
        fun _ h => h.elim, fun t ht => (J.sr.thT t).2 ht⟩
      place := hks ▸ hpl
      footE := footE
      footN := footN
      newN := fun _ h => h.elim
      newE := fun _ h => h.elim
      newR := fun _ h => h.elim
      newT := fun _ h => h.elim
      newTslot := fun _ h => h.elim
      newC := fun _ h => h.elim
      newRfresh := fun _ h => h.elim
      newCfresh := fun _ h => h.elim
      oldReply := fun rr h => by
        obtain ⟨y, e, -⟩ := J.ep.reply rr h
        exact ⟨y, e⟩
      link := fun rr h => by
        have e16 : rNextA rr = wa rr 16#u64 := by unfold rNextA layout.reply.NEXT; rfl
        have e8 : rPrevA rr = wa rr 8#u64 := by unfold rPrevA layout.reply.PREV; rfl
        rw [e16, e8]
        exact ⟨linkW rr h _ (Or.inr rfl) (Or.inl e16.symm), linkW rr h _ (Or.inl rfl) (Or.inr e8.symm)⟩
      mcpW := fun u h => ⟨tcbW u h 3440#u64 (by simp) (by simp) (by simp) (tW u h _ (Or.inl rfl)),
        tcbW u h 3456#u64 (by simp) (by simp) (by simp)
          (tW u h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))⟩
      yieldW := fun u h => tcbW u h 3472#u64 (by simp) (by simp) (by simp) (tW u h _ (Or.inr (Or.inl rfl)))
      bufW := fun u h => ⟨tcbW u h 3512#u64 (by simp) (by simp) (by simp)
        (tW u h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), sbCap u h⟩
      bufSlot := fun u h => by
        rw [bufSlot_eqA, capAtA_eq, capAtA_eq]
        exact sbCap u h
      scOld := fun c h => by
        obtain ⟨y, k, e, -⟩ := J.j.1.sch.sc c h
        exact ⟨y, k, e⟩
      optSc := fun _ => rfl
      scName := fun _ => rfl
      curCore := rfl
      idleThreadOf := rfl
      idleScOf := rfl
      affinity := fun _ _ h => Or.inl h
      newTcbState := fun _ e => by cases e
      newTcbFault := fun _ e => by cases e
      newScInactive := fun _ _ e => by cases e
      newScNoRep := fun _ _ e => by cases e
      newScName := fun _ _ _ _ e => by cases e
      irq := irqo
      heapN := fun q h => Or.inl (hN q h)
      heapE := fun q h => Or.inl (hE q h)
      heapR := fun q h => Or.inl (hR q h) }
  have ipc := utRt_asmIpcA J Ki
  simp only [Set.union_empty, Set.mem_empty_iff_false, if_false] at ipc
  -- the buffers' bytes are off the page
  have epo : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine ⟨ipc.ep.ep, ipc.ep.reply, ipc.ep.tcb, fun bp hbp k hk => ?_⟩
    obtain ⟨h1, h2⟩ := ipc.ep.buf bp hbp k hk
    refine ⟨h1.trans ?_, h2⟩
    show loadWordAt σ.machineState.underlyingMemory _ = loadWordAt σ'.machineState.underlyingMemory _
    symm
    refine ut_loadWordAt_congrA fun j hj => ?_
    rcases P.um (bufAddr bp.2 k.val + BitVec.ofNat 64 j) with g | ⟨-, q, e, q1, q2⟩
    · exact g
    exfalso
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have ba : (bufW bp.1 k).val % 8 = 0 := J.iplaced.e.balign _ hbw
    have off : ¬ (frame.val ≤ (bufW bp.1 k).val ∧ (bufW bp.1 k).val < frame.val + 4096) :=
      ut_rd_regionA J clr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hbw)))) :
        UtRdA st Z N E Rp Bf m s σ (bufW bp.1 k))
    have eb : bufAddr bp.2 k.val = specPtr (bufW bp.1 k) := by
      rw [J.bfSpec bp hbp]; exact bufAddr_specPtrWrapA _ _ hk
    have fa := (J.sys.sysl.sys.ur x P.mem frame 12#u64 fi false P.cap).1.1
    rw [show (12#u64 : U64).val = 12 from rfl] at fa
    rw [eb, specPtr_def, specPtr_def] at e
    have e' : (bufW bp.1 k).bv + BitVec.ofNat 64 j = q.bv := by
      have : (bufW bp.1 k).bv + BitVec.ofNat 64 j + pptrShiftA = q.bv + pptrShiftA := by
        rw [← e]; ac_rfl
      exact (BitVec.add_left_inj _).1 this
    have en := congrArg BitVec.toNat e'
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at en
    change ((bufW bp.1 k).val + j % 2 ^ 64) % 2 ^ 64 = q.val at en
    have hub : (bufW bp.1 k).val < 2 ^ 64 := by simpa using (bufW bp.1 k).hBounds
    omega
  -- the scheduler side
  have scK : ∀ c ∈ Z.C, ∀ y k, σ'.kheap (scNameA m c) = some (.schedContext y k) →
      σ.kheap (scNameA m c) = some (.schedContext y k) := fun _ _ y k h => bs _ y k h
  have step : SStepA σ σ' :=
    ⟨⟨P.glob.cur, P.glob.csc, P.glob.idle, P.glob.time, P.glob.cons, P.glob.repr, P.glob.dom, P.glob.domT⟩, P.glob.act, P.glob.rq, P.glob.rls,
      fun p y k h => (ks p y k h).trans h.symm, fun p y h => ⟨y, kt p y h, rfl, rfl, rfl⟩,
      fun p y k h => (bs p y k h).trans h.symm, fun p y h => ⟨y, bt p y h⟩,
      fun p y h => by
        rcases O.back p _ h (fun _ _ e => by cases e) with g | ⟨-, e⟩
        · exact ⟨y, g, rfl⟩
        · cases e⟩
  have nb : NoBlockESc σ σ' := fun p y z h1 h2 => by
    have e := (kt p y h1).symm.trans h2
    cases e
    exact Or.inl ⟨rfl, id⟩
  have off : ∀ b, W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨
      b = atAF (L.ksb s) i → Aligned b → SReadA st Z m s σ b → False := by
    intro b hw al hs
    have wh := ut_rd_whereA J (Or.inl hs : UtRdA st Z N E Rp Bf m s σ b)
    have ns : ¬ InOS OS b := by
      by_cases hn : b = nwA st s
      · have h0 : (0#u64 : U64) ∈ Z.Cs := by
          obtain ⟨k, hk, -, h⟩ := J.j.1.csN
          exact (h 0#u64).2 (by simpa using hk)
        intro g
        obtain ⟨⟨Q, R, q⟩, -⟩ := J.sys.ent.bxi
        exact capw_ne_node q (inOS_capw J.sys.ent.os al g) h0 (show layout.node.DEBUG_TCBS.val < 4288 by
          rw [debug_val]; omega) hn
      · exact (utRt_rdOffA J al (Or.inr ⟨hs, hn⟩)).1
    rcases hw with (⟨t, ht, K, hK, e⟩ | ⟨h, -⟩) | h | h
    · have ht' : t ∈ Z.T := by rw [← J.tcbs]; exact ht
      have f := tf t ht'
      have bv : b.val = t.val + K.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have sl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 (K.val / 32))) :=
        ⟨_, Or.inr ⟨(ut_tcbThA J ht').1, K.val / 32, by simp [tcbSlotsA]; omega, rfl⟩⟩
      have sv : (slotAddrA (specPtr t) (BitVec.ofNat 64 (K.val / 32))).val = t.val + 32 * (K.val / 32) :=
        slotAddrA_valN (by omega)
      exact ns ⟨_, P.sub _ sl, by omega, by omega⟩
    · exact ns h
    · exact ut_rd_regionA J clr (Or.inl hs : UtRdA st Z N E Rp Bf m s σ b) h
    · exact poolRt_atOffA J P.hi wh h
  have srZ := J.sr.stable (s' := s') (σ' := σ') (WritesIn.mono' (B := fun b => (W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
      (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = atAF (L.ksb s) i) ∧ Aligned b) P.w fun _ al h => ⟨h, al⟩)
    (fun b h hs => off b h.1 h.2 hs) step nb
  have sr : SchedSRA st { Z with th := th', Pp := Pp', G := G' } m κ s' σ' :=
    ⟨{ srZ.toSchedSRN with
        rest := { srZ.rest with }
        thT := hthT
        place := hpl
        scp := ⟨srZ.scp.inj, srZ.scp.disj, fun c hc y k e b hb => by
          refine ⟨fun q kd hq => ?_, hks ▸ (J.sr.scp.out c hc y k (scK c hc y k e) b hb).2⟩
          rcases hthN q kd hq with old | ⟨b1, b2⟩
          · exact (J.sr.scp.out c hc y k (scK c hc y k e) b hb).1 q kd old
          · have := ut_rd_regionA J clr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨c, hc, y, k, scK c hc y k e, hb⟩)))) : UtRdA st Z N E Rp Bf m s σ b)
            omega⟩ }, srZ.rd⟩
  -- VCPU words: off the slots (footprint), the page and the table
  have vcK : ∀ y ∈ Z.V, ∀ o : U64, o = 0#u64 ∨ o = 24#u64 → L.mem s' (wa y o) = L.mem s (wa y o) := by
    intro y hy o ho
    have hf : FootNA (L := L) Z s (wa y o) := by
      refine .vcpu y _ hy ?_
      rcases ho with rfl | rfl
      · exact Or.inl (wa_zeroVcA y)
      · exact Or.inr rfl
    have al := FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl _ hf
    refine poolRt_memA J P al (fun g => footN_offA J.toJEntA _ hf (Or.inr ⟨g, fun h => h.elim⟩))
      (ut_foot_regionA J clr (.nslot _ hf)) (fun e => ?_)
    refine J.toJEntA.vsVc _ (.asid i P.hi) ⟨y, hy, o, ?_, ?_, e.symm⟩ <;> rcases ho with rfl | rfl <;> simp
  have vk : ∀ y ∈ Z.V, L.mem s' y = L.mem s y := fun y hy => by
    have := vcK y hy 0#u64 (Or.inl rfl)
    rwa [wa_zeroVcA] at this
  have tvk : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    tcbW t ht 3664#u64 (by simp) (by simp) (by simp)
      (tW t ht _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have runk : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => by
    have hf : FootNA (L := L) Z s (runVcpuA t) := .tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have al := FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl _ hf
    refine poolRt_memA J P al (fun g => footN_offA J.toJEntA _ hf (Or.inr ⟨g, fun h => h.elim⟩))
      (ut_foot_regionA J clr (.nslot _ hf)) (poolRt_atOffA J P.hi ?_)
    rw [show runVcpuA t = wa t 3672#u64 from rfl]
    exact ut_tcbFieldA J ht (by simp) (by simp)
  have stk : ∀ t ∈ Z.T, L.mem s' (stA t) = L.mem s (stA t) := fun t ht => by
    have f := foot_st J.iplaced.n ht
    exact footN _ f.1 f.2
  have tbk : ∀ t ∈ Z.T, L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) := fun t ht => by
    have f := foot_blk J.iplaced.n ht
    exact footN _ f.1 f.2
  have vcRun : VcRunA st Z.T Z.V s' := by
    constructor
    · intro t ht
      rw [tvk t ht]; exact J.vcRun.tcb t ht
    · intro y hy
      rw [vcK y hy 24#u64 (Or.inr rfl)]; exact J.vcRun.vcpu y hy
    · intro y hy
      rw [vk y hy]; exact J.vcRun.vtcb y hy
    · intro t ht
      rw [runk t ht]; exact J.vcRun.run t ht
    · intro t ht h0
      rw [tvk t ht] at h0
      rw [runk t ht]; exact J.vcRun.disj t ht h0
  have sidleo := utRt_sidleA J.sidle O rfl P.glob.idle
    (fun e => by
      have g : fl4Ptr Fl4SpecA64.idleScPtr = frame := by rw [e, fl4Ptr_specPtr]
      have := P.disj (fl4Ptr Fl4SpecA64.idleScPtr) 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
      rw [g] at this
      omega)
    (fun _ _ e => by cases e) P.newCap
  have sched : UtAsmSchedOutA st { Z with th := th', Pp := Pp', G := G' } κ s' σ' m n :=
    { sr := sr
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := vcRun
      sidle := ⟨sidleo.f3, sidleo.f4, sidleo.f5, sidleo.f6, sidleo.f7, sidleo.idleSlot, sidleo.idleBound⟩
      vcSym1 := fun t ht h0 => by
        rw [tvk t ht] at h0 ⊢
        rcases J.vcRun.tcb t ht with e | mem
        · exact absurd e h0
        · rw [vk _ mem]; exact J.vcSym1 t ht h0
      vcSym2 := fun y hy h0 => by
        have e := vcK y hy 24#u64 (Or.inr rfl)
        rw [e] at h0 ⊢
        rcases J.vcRun.vcpu y hy with z | mem
        · exact absurd z h0
        · rw [runk _ mem]; exact J.vcSym2 y hy h0
      runVcpu := fun t ht h => by
        rw [runk t ht] at h
        rw [stk t ht]
        exact J.runVcpu t ht h }
  have blk : BlkQueuedA Z.T E N (L.mem s') σ' :=
    J.blkQ.keepA tbk (fun t _ y h => Or.inr ⟨y, bt _ _ h, rfl⟩)
      (fun p y h => O.keep p _ h (fun _ _ e => by cases e)) (fun p y h => O.keep p _ h (fun _ _ e => by cases e))
  exact ⟨spec,
    { ipc with
      ep := epo
      ntfn := by cases ipc.ntfn; constructor <;> assumption
      reply := by cases ipc.reply; constructor <;> assumption
      yieldRel := by cases ipc.yieldRel; constructor <;> assumption
      sinv := by
        cases ipc.sinv
        constructor <;> first | exact P.irq | assumption },
    sched, blk⟩

end

end Fl4ProofsA64.P3
