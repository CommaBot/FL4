/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the scheduler bundle `UtAsmSchedInA` of a RAM creation
without a reset**, from the record before the creation, the creation's end facts, the core post `JAtZAX` at the grown
sets, the spec side of the IPC bundle (`UtAsmIpcInA`) and the new objects' words.

* `utRtBody_capsNewA`: after the spec body every slot holds an old cap of some slot, or a cap to no idle object.
* `utRt_schedInA`: the bundle.

Hypothesis beyond the creation's facts:
* `coresAll` (record edit #5, Architect-approved 2026-12-04, to be projected from `JStage3A.coresAll` once it lands):
  every platform core has a node.

New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmSchedA
import Fl4ProofsA64.P3.UtApIpcA
import Fl4ProofsA64.P3.UtRtVcpuWordsA
import Fl4ProofsA64.P3.UtRtKeptA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section spec
variable {σ : State Unit} {r : Unit × State Unit} {srcSlot : CslotPtr} {base retypeBase : Word}
  {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {dev : Bool}

/-- A default object holds null caps only. -/
theorem utDefaultObject_specCapA (ht : t ≠ .untyped) {d : Domain} {q : ObjRef} {σ' : State Unit}
    (h : σ'.kheap q = some (defaultObject t dev objSz d)) {sl : CslotPtr} (e : sl.1 = q) {c : Fl4SpecA64.Cap}
    (hc : specCapAtA σ' sl = some c) : c = .nullCap := by
  unfold specCapAtA at hc
  rw [e, h] at hc
  cases hd : defaultObject t dev objSz d with
  | cnode sz cn =>
    rw [hd] at hc
    simp only at hc
    split_ifs at hc
    exact utDefaultObject_capA ht (dev := dev) (n := objSz) (d := d) (b := sl.2) (by rw [hd]; exact hc)
  | tcb x =>
    rw [hd] at hc
    simp only at hc
    exact utDefaultObject_capA ht (dev := dev) (n := objSz) (d := d) (b := sl.2) (by rw [hd]; exact hc)
  | _ => rw [hd] at hc; cases hc

/-- **The caps after the spec body** (module docstring). `idle`: no new address is an idle object. -/
theorem utRtBody_capsNewA
    (hr : r ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1)
    {rS : Nat} {csS : CnodeContents} (hS : σ.kheap srcSlot.1 = some (.cnode rS csS)) {capS : Fl4SpecA64.Cap}
    (hcapS : csS srcSlot.2 = some capS)
    (hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    (hd : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)
    {m : McState} {n : Nat}
    (idle : t ≠ .untyped → ∀ o ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t,
      (∀ c < n, o ≠ m.idleThreadOf c) ∧ o ≠ idleScPtr) :
    ∀ sl, (∃ sl0, specCapAtA r.2 sl = specCapAtA σ sl0) ∨ ∀ c, specCapAtA r.2 sl = some c → NoIdleCapV m n c := by
  obtain ⟨-, hCn, hNew, hK, -, -, -⟩ := utRtBody_invA hr hS hcapS hSa hd
  obtain ⟨idx', hidx⟩ : ∃ i' : Nat, i' = unat (retypeBase + BitVec.ofNat 64 slots.length <<< fl4ObjBitsApi t objSz -
      base) := ⟨_, rfl⟩
  rw [← hidx] at hCn hK
  intro sl
  have nullOk : NoIdleCapV m n .nullCap := ⟨fun c _ h => (by cases h), fun b h => (by cases h), fun _ _ _ h => (by cases h)⟩
  by_cases g : t ≠ .untyped ∧ sl.1 ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t
  · refine Or.inr (fun c hc => ?_)
    rw [utDefaultObject_specCapA g.1 (hNew g.1 _ g.2) rfl hc]
    exact nullOk
  have og : t = .untyped ∨ sl.1 ∉ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t := by
    by_cases e : t = .untyped
    · exact Or.inl e
    exact Or.inr fun mem => g ⟨e, mem⟩
  have eqA : ∀ q, q ≠ srcSlot.1 → ∀ u : Fl4SpecA64.Cap,
      (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2 (some u)))).kheap q = σ.kheap q :=
    fun q h u => Function.update_of_ne h ..
  by_cases c : ∃ sz cn, (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
      (some (.untypedCap dev base (bitsOf capS) idx'))))).kheap sl.1 = some (.cnode sz cn)
  swap
  · have ne : sl.1 ≠ srcSlot.1 := fun e => c ⟨rS, _, by rw [e]; exact Function.update_self ..⟩
    refine Or.inl ⟨sl, ?_⟩
    unfold specCapAtA
    rw [hK _ og (fun sz cn k => c ⟨sz, cn, k⟩), eqA _ ne]
  obtain ⟨sz, cn, k⟩ := c
  obtain ⟨e, dm⟩ := hCn _ sz cn og k
  have wf : wellFormedCnodeN sz (utWritesA t objSz dev
      (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) sl.1 cn) ↔
      wellFormedCnodeN sz cn := by
    unfold wellFormedCnodeN
    have : dom (utWritesA t objSz dev (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t))
        sl.1 cn) = dom cn := by
      ext j
      exact not_congr (dm j)
    rw [this]
  have eR : specCapAtA r.2 sl = if wellFormedCnodeN sz cn then
      utWritesA t objSz dev (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) sl.1 cn sl.2
      else none := by
    unfold specCapAtA
    rw [e]
    simp only [wf]
  by_cases w : wellFormedCnodeN sz cn
  swap
  · refine Or.inr (fun c hc => ?_)
    rw [eR, ite_eq_right w] at hc
    cases hc
  rw [ite_eq_left w] at eR
  rcases utWritesA_casesA (t := t) (bits := objSz) (dev := dev) (q := sl.1) (idx := sl.2)
      (slots.zip (fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t)) cn with h | ⟨y, hy, -, h⟩
  swap
  · refine Or.inr (fun c hc => ?_)
    rw [eR, h] at hc
    obtain rfl := Option.some.inj hc
    have m2 : y.2 ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length objSz t :=
      (List.of_mem_zip (show (y.1, y.2) ∈ _ from hy)).2
    refine ⟨fun c hc' e' => ?_, fun b e' => ?_, fun p' a' v' e' => ?_⟩
    · have : t = .tcbObject ∧ y.2 = m.idleThreadOf c := by
        cases t with
        | tcbObject => injection e' with e1; exact ⟨rfl, e1⟩
        | _ => exact Fl4SpecA64.Cap.noConfusion e'
      exact (idle (by rw [this.1]; simp) _ m2).1 c hc' this.2
    · have : t = .schedContextObject ∧ y.2 = idleScPtr := by
        cases t with
        | schedContextObject => injection e' with e1; exact ⟨rfl, e1⟩
        | _ => exact Fl4SpecA64.Cap.noConfusion e'
      exact (idle (by rw [this.1]; simp) _ m2).2 this.2
    · cases t with
      | archObject aobj => cases aobj <;> cases e'
      | _ => exact Fl4SpecA64.Cap.noConfusion e'
  rw [h] at eR
  by_cases es : sl.1 = srcSlot.1
  · have k' : (setObjA σ srcSlot.1 (.cnode rS (Function.update csS srcSlot.2
        (some (.untypedCap dev base (bitsOf capS) idx'))))).kheap sl.1 = some (.cnode rS (Function.update csS
          srcSlot.2 (some (.untypedCap dev base (bitsOf capS) idx')))) := by rw [es]; exact Function.update_self ..
    rw [k'] at k
    injection (Option.some.inj k) with k1 k2
    subst k1 k2
    by_cases ei : sl.2 = srcSlot.2
    · refine Or.inr (fun c hc => ?_)
      rw [eR, ei, Function.update_self] at hc
      obtain rfl := Option.some.inj hc
      exact ⟨fun c _ h => (by cases h), fun b h => (by cases h), fun _ _ _ h => (by cases h)⟩
    · rw [Function.update_of_ne ei] at eR
      refine Or.inl ⟨sl, ?_⟩
      have dm' : dom (Function.update csS srcSlot.2 (some (.untypedCap dev base (bitsOf capS) idx'))) = dom csS := by
        ext j
        by_cases j1 : j = srcSlot.2
        · subst j1
          show _ ≠ none ↔ _ ≠ none
          rw [Function.update_self, hcapS]
          simp
        · show _ ≠ none ↔ _ ≠ none
          rw [Function.update_of_ne j1]
      have w0 : wellFormedCnodeN rS csS := by
        have := w
        unfold wellFormedCnodeN at this ⊢
        rwa [← dm']
      rw [eR]
      unfold specCapAtA
      rw [es, hS]
      simp only
      rw [ite_eq_left w0]
  · rw [eqA _ es] at k
    refine Or.inl ⟨sl, ?_⟩
    rw [eR]
    unfold specCapAtA
    rw [k]
    simp only
    rw [ite_eq_left w]

end spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned dest off win : U64} {G' : MdbGhostA}

/-- A node word other than node 0's debug head is not the debug head. -/
theorem utRt_nodeNeNwA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288) (h88 : o.val ≠ 88) : L.nodeAt s c o ≠ nwA st s := by
  intro e
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have g := congrArg UScalar.val e
  have e0 : nwA st s = L.nodeAt s 0#u64 layout.node.DEBUG_TCBS := rfl
  rw [e0, nodeAt_val (J.sq.nodes c hc) ho, nodeAt_val (J.sq.nodes 0#u64 h0) (by rw [debug_val]; omega),
    debug_val] at g
  have b : L.nodeBase s c = L.nodeBase s 0#u64 + c.val * 4288 := by
    unfold LawfulStore.nodeBase
    simp
  omega

/-- **The scheduler bundle of a RAM creation without a reset** (module docstring). -/
theorem utRt_schedInA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hb0 : 0 < aligned.val)
    (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    -- the new TCBs' and VCPUs' words
    (X : DbgX st H s nt aligned (zA nt.val us) s' win.val)
    (WT : nt.val = 1 → WinT st s' aligned (zA nt.val us) win.val)
    (TW : nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val s')
    (VW : nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val s')
    -- the spec body
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64) (hsc : nt.val = 5 → 7 ≤ us.val)
    {srcSlot : CslotPtr} (hsrcS : ∃ q, srcSlot.1 = specPtr q ∧ Z.th q = some (.cnode srcSlot.2.length))
    {slots : List CslotPtr} (hlen : slots.length = win.val)
    (hdst : ∀ d ∈ slots, ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length))
    {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val slots false σ).1)
    (K : JAtZAX (L := L) AR (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) s' a' r.2
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)))
    -- the IPC bundle
    (I : UtAsmIpcInA st Z (utRtThA Z.th false nt us aligned win.val) H H' N E Rp Bf
      (UtOfTyA 3 nt us aligned win.val) (UtOfTyA 2 nt us aligned win.val) (UtOfTyA 6 nt us aligned win.val)
      (UtOfTyA 1 nt us aligned win.val) (UtOfTyA 5 nt us aligned win.val) (UtNewA false nt us aligned win.val)
      s s' σ r.2 m (utRtMA m (UtOfTyA 1 nt us aligned win.val))
      (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain))
    -- record edit #5
    (coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k) :
    UtAsmSchedInA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) s s' σ r.2 m
      (utRtMA m (UtOfTyA 1 nt us aligned win.val)) (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val)
      (fun q => t ≠ .untyped ∧ UtNewSpA aligned (zA nt.val us) win.val q)
      (utNewDA t us.val σ.curDomain) n := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  have anchor : ∀ j, j < win.val → specPtr (bjA aligned (zA nt.val us) j) ≠ Fl4SpecA64.idleScPtr := by
    intro j hj
    have v := utRt_newValA W hj
    exact utRet_anchorA (st := st) J.idleAnchor hx hc (by omega) (by omega)
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  have memA : ∀ q, q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t ↔
      UtNewSpA aligned (zA nt.val us) win.val q := fun q => by
    rw [hlen, utRet_addrs_memA htt hus]
    rfl
  have thOff : ∀ q k, Z.th q = some k → ¬ UtNewSpA aligned (zA nt.val us) win.val (specPtr q) := fun q k hq =>
    utRt_relOffA (m := m) J Cl W rfl rfl anchor (Or.inl ⟨q, by rw [hq]; simp, rfl⟩)
  have specFree : ∀ q, UtNewSpA aligned (zA nt.val us) win.val q → σ.kheap q = none := by
    rintro q ⟨j, hj, rfl⟩
    exact utRt_ipcSpecFreeA J hx hc W h1 h2 ⟨j, hj, rfl⟩
  have footK : ∀ b : U64, FootNA (L := L) Z s b → L.mem s' b = L.mem s b := fun b h =>
    utRt_footKeptA J hx hc h1 h2 w h
  -- a new object
  have bjv : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro j hj
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have fit := W.fit
    exact ⟨bjA_val (by have := Nat.two_pow_pos (zA nt.val us).val; omega), by omega⟩
  have bjal : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val % 2 ^ (zA nt.val us).val = 0 := by
    intro j hj
    rw [(bjv j hj).1, Nat.add_mul_mod_self_right]
    exact W.al
  have tcbZ : nt.val = 1 → (zA nt.val us).val = 12 := fun h => by rw [h]; exact zA_1 us
  have tcbAddr : ∀ u ∈ UtOfTyA 1 nt us aligned win.val, TcbAddr u := by
    rintro u ⟨e1, j, hj, rfl⟩
    have z := tcbZ e1
    have v := bjv j hj
    have al := bjal j hj
    have fit := W.fit
    rw [z] at v al fit
    exact ⟨by omega, al, by omega⟩
  -- a word of a new TCB outside `TcbInitK`
  have tcbWz : nt.val = 1 → ∀ j < win.val, ∀ (K : U64) (k : Nat), K.val = k → k < 4096 → k % 8 = 0 →
      ¬ TcbInitK k → L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := by
    intro e1 j hj K k ek hk k8 ni
    have z := tcbZ e1
    have v := bjv j hj
    have fit := W.fit
    have al : aligned.val % 4096 = 0 := by
      have g := W.al
      rwa [z] at g
    have X12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    rw [z, X12] at v fit
    have wv : (wa (bjA aligned (zA nt.val us) j) K).val = aligned.val + j * 4096 + k := by
      rw [wa_valP, ek, v.1]
      exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa (bjA aligned (zA nt.val us) j) K) := by
      show _ % 8 = 0
      rw [wv]
      omega
    have h2' : aligned.val + win.val * 2 ^ (zA nt.val us).val = aligned.val + win.val * 4096 := by rw [z]; norm_num
    rcases WT e1 _ hal (by rw [wv]; omega) (by rw [wv, h2']; omega) with g | ⟨i, -, K', hK, e⟩
    · exact g
    · rw [wv, z, X12] at e
      have hK4 : K' < 4096 := hK.2
      have : K' = k := by omega
      exact absurd (this ▸ hK) ni
  -- the new SCs
  have scT : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, t = .schedContextObject ∧ (zA nt.val us).val = us.val ∧
      7 ≤ us.val := by
    rintro c ⟨e5, -⟩
    refine ⟨(objTypeOfA_some htt us.val).2.2.2.2.2.2 e5, ?_, hsc e5⟩
    rw [zA_valA nt us hn hus, e5]
    unfold zOfA
    simp
  have scSp : ∀ c ∈ UtOfTyA 5 nt us aligned win.val,
      r.2.kheap (specPtr c) = some (.schedContext defaultSchedContext (us.val - minSchedContextBits)) := by
    intro c hc'
    obtain ⟨et, -, -⟩ := scT c hc'
    obtain ⟨-, j, hj, rfl⟩ := hc'
    have o := I.spec.new (specPtr (bjA aligned (zA nt.val us) j)) ⟨by rw [et]; simp, j, hj, rfl⟩
    rw [utNewDA_ne (by rw [et]; simp), et] at o
    exact o
  have scK : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, ∀ k,
      r.2.kheap (specPtr c) = some (.schedContext defaultSchedContext k) →
      k + minSchedContextBits = (zA nt.val us).val := by
    intro c hc' k hk
    obtain ⟨-, ez, h7⟩ := scT c hc'
    rw [scSp c hc'] at hk
    injection (Option.some.inj hk) with _ e
    have : minSchedContextBits = 7 := rfl
    omega
  have scIn : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, ∀ k,
      r.2.kheap (specPtr c) = some (.schedContext defaultSchedContext k) → ∀ b, ScObjA c k b →
      aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro c hc' k hk b hb
    have e := scK c hc' k hk
    obtain ⟨-, j, hj, rfl⟩ := hc'
    have v := bjv j hj
    unfold ScObjA at hb
    rw [e] at hb
    omega
  have scOld : ∀ c' ∈ Z.C, ∀ y k, σ.kheap (scNameA m c') = some (.schedContext y k) → ∀ b, ScObjA c' k b →
      b.val < aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ b.val := by
    intro c' hc' y k hk b hb
    have sz := (J.scSize c' hc' y k hk).1
    have hcs : c' ∈ H.scs := by rw [J.scs]; exact hc'
    have d := Cl.obj c' _ (JointObjectA.of_sc hcs)
    have : 2 ^ (k + minSchedContextBits) ≤ 2 ^ H.scBits c' := Nat.pow_le_pow_right (by norm_num) sz
    unfold ScObjA at hb
    omega
  have idleC : specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC)) = m.idleScOf m.curCore := by
    rw [J.j.1.sch.core]
    exact (J.j.1.sch.idleScOf _ J.j.1.sch.cpuCs).symm
  have newSc : UtNewScA st (utRtThA Z.th false nt us aligned win.val) Z.C (UtOfTyA 5 nt us aligned win.val) m s s' σ r.2 := by
    have nIdle : ∀ c ∈ UtOfTyA 5 nt us aligned win.val, ¬ IdleScA m c := by
      rintro c hc' ⟨k, hk, e⟩
      obtain ⟨cw, hcw, ev⟩ := coresAll k hk
      have g := J.j.1.sch.idleScOf cw hcw
      rw [ev, e] at g
      have ic := J.j.1.idleC cw hcw
      rw [← ut_specPtr_injA g] at ic
      exact I.newCfresh c hc' ic
    refine
      { fresh := I.newCfresh
        nameEq := fun c hc' => ite_eq_right (fun e => by
          have ic := J.j.1.idleC _ J.j.1.sch.cpuCs
          rw [← idleC] at e
          rw [← ut_specPtr_injA e] at ic
          exact I.newCfresh c hc' ic)
        notIdle := nIdle
        notIdlePtr := fun c ⟨_, j, hj, e⟩ => by rw [e]; exact anchor j hj
        obj := fun c hc' => ?_
        core := fun c hc' => ?_
        apart := fun c hc' c' hc'' ne k k' hk hk' b hb hb' => ?_
        off := fun c hc' k hk b hb => ?_
        oldOff := fun c hc' y k hk b hb q kd hq => ?_ }
    · refine ⟨_, scSp c hc', ?_⟩
      obtain ⟨et, ez, h7⟩ := scT c hc'
      have e5 := hc'.1
      obtain ⟨-, j, hj, rfl⟩ := hc'
      have v := bjv j hj
      have al := bjal j hj
      have fit := W.fit
      have ek : us.val - minSchedContextBits + minSchedContextBits = us.val := by
        have : minSchedContextBits = 7 := rfl
        omega
      have wk : ¬ WKA nt := by unfold WKA; omega
      have big : 128 ≤ 2 ^ (zA nt.val us).val := by
        rw [ez, show (128 : Nat) = 2 ^ 7 by norm_num]
        exact Nat.pow_le_pow_right (by norm_num) h7
      have zz : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := by
        intro K k1 k8
        exact utRt_newZeroA J hx hc W h1 h2 Ec wk hj (by omega) k8 (by omega)
          (utRt_newWordA J hx hc W h1 h2 hj K rfl (by omega))
      refine ut_scRelA (st := st) _ (nIdle _ ⟨e5, j, hj, rfl⟩) s' _ _ ?_ ?_ ?_ ?_
      · rw [ek]
        refine ⟨hus, ?_, ?_⟩
        · rw [← ez]; exact al
        · rw [← ez]; omega
      · rw [periodA_eqS]
        exact zz _ (by simp) (by simp)
      · rw [maxA_eqS]
        exact zz _ (by simp) (by simp)
      · intro K hK
        refine zz K ?_ ?_ <;> rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have e5 := hc'.1
      obtain ⟨-, ez, h7⟩ := scT c hc'
      obtain ⟨-, j, hj, rfl⟩ := hc'
      have wk : ¬ WKA nt := by unfold WKA; omega
      have big : 128 ≤ 2 ^ (zA nt.val us).val := by
        rw [ez, show (128 : Nat) = 2 ^ 7 by norm_num]
        exact Nat.pow_le_pow_right (by norm_num) h7
      have kv : layout.sc.CORE.val < 128 ∧ layout.sc.CORE.val % 8 = 0 := by
        unfold layout.sc.CORE; decide
      exact utRt_newZeroA J hx hc W h1 h2 Ec wk hj (by omega) kv.2 (by omega)
        (utRt_newWordA J hx hc W h1 h2 hj _ rfl (by omega))
    · have e := scK c hc' k hk
      have e' := scK c' hc'' k' hk'
      obtain ⟨-, j, hj, rfl⟩ := hc'
      obtain ⟨-, l, hl, rfl⟩ := hc''
      have jl : j ≠ l := fun h => ne (by rw [h])
      have v := bjv j hj
      have v' := bjv l hl
      unfold ScObjA at hb hb'
      rw [e] at hb
      rw [e'] at hb'
      rcases Nat.lt_or_ge j l with g | g
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne g jl.symm))
        rw [Nat.succ_mul] at this
        omega
    · have bw := scIn c hc' k hk b hb
      refine ⟨fun q kd hq => ?_, ?_, fun c' hcc y k' hk' hb' => ?_⟩
      · rcases utRtTh_splitA hq with ⟨-, o⟩ | ⟨g, -⟩
        · rcases utEnd_thDisjA (Z := Z) J.objAlloc hx hc h1 h2 q kd o with g | g <;> omega
        · exact absurd hc'.1 g.2.2.1.1
      · have := Cl.ks
        unfold ksSizeA
        omega
      · rcases scOld c' hcc y k' hk' b hb' with g | g <;> omega
    · have off := scOld c hc' y k hk b hb
      rcases utRtTh_splitA hq with ⟨-, o⟩ | ⟨g, rfl⟩
      · exact (J.sr.scp.out c hc' y k hk b hb).1 q kd o
      · obtain ⟨-, g0, -, j, hj, rfl⟩ := g
        have v := bjv j hj
        rw [utKind_sizeA hn g0 hus]
        omega
  obtain ⟨qS, eqS, hqS⟩ := hsrcS
  obtain ⟨csS, hkS, -, hsS⟩ := J.j.1.st.cnode qS _ hqS
  rw [← eqS] at hkS
  obtain ⟨capS, hcapS, -⟩ := hsS srcSlot.2 rfl
  have hdc : ∀ d ∈ slots, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    intro d hd
    obtain ⟨q, eq, hq⟩ := hdst d hd
    obtain ⟨cs, hk, -⟩ := J.j.1.st.cnode q _ hq
    rw [eq, memA]
    exact ⟨⟨_, cs, hk⟩, thOff q _ hq⟩
  have hSa : srcSlot.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) slots.length us.val t := by
    rw [eqS, memA]
    exact thOff qS _ hqS
  have caps := utRtBody_capsNewA (m := m) (n := n) hr hkS hcapS hSa hdc (fun _ o ho => by
    rw [memA] at ho
    refine ⟨fun c hc' e => ?_, ?_⟩
    · obtain ⟨y, hy, -⟩ := J.sidle.f3 c hc'
      rw [← e, specFree o ho] at hy
      cases hy
    · obtain ⟨j, hj, rfl⟩ := ho
      exact anchor j hj)
  refine
    { spec := I.spec
      eT := rfl
      eC := rfl
      eCs := rfl
      eQ := rfl
      eR := rfl
      subV := Set.subset_union_left
      hks := w.1
      hcpu := w.2.1
      hids := rfl
      hidt := rfl
      hcc := rfl
      sch := K.1.sch
      rest := K.1.rest
      thT := K.1.thT
      place := K.1.place
      hm := fun b al h ne => utRt_rdKeptA J hx hc h1 h2 w al (Or.inr ⟨h, ne⟩)
      hnode := fun c hc' o ho o8 o88 => by
        have nc := J.sq.nodes c hc'
        have al : Aligned (L.nodeAt s c o) := by
          show _ % 8 = 0
          rw [nodeAt_val nc ho]
          have := nc.align
          omega
        have O := utRt_nodeOffA J hc' ho rfl al (utRt_nodeNeNwA J hc' ho o88)
        refine w.mem_eq al ?_
        rintro (h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩)
        · exact O.1 h
        · rw [nodeAt_val nc ho] at g1 g2
          rcases Cl.nodes c hc' with g | g <;> omega
        · exact O.2.2 h
        · exact O.2.1 u hu h
      hTd := fun u hu h => by
        have g := I.grow.newT u hu
        have := I.grow.oldT u h
        rw [I.grow.fresh u g.1] at this
        cases this
      hTa := tcbAddr
      hTnode := fun c hc' u hu => by
        obtain ⟨e1, j, hj, rfl⟩ := hu
        have z := tcbZ e1
        have v := bjv j hj
        have eb : L.nodeBase s' c = L.nodeBase s c := by
          unfold LawfulStore.nodeBase
          rw [w.1]
        rw [eb]
        have X12 : 2 ^ (zA nt.val us).val = 2 ^ 12 := by rw [z]
        rcases Cl.nodes c hc' with g | g <;> omega
      hTw := fun u hu => by
        obtain ⟨e1, j, hj, rfl⟩ := hu
        refine ⟨(X.2.2 j hj e1).2.2.1, ?_, ?_⟩
        · rw [prioA_eq']; exact tcbWz e1 j hj _ 3448 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
        · exact tcbWz e1 j hj 3592#u64 3592 rfl (by omega) (by omega) (by unfold TcbInitK; omega)
      newSc := newSc
      hdt := fun y e => by
        rw [utNewDA_tcbA e]
        exact ⟨rfl, rfl, rfl⟩
      hds := fun y k e => by
        rw [(utNewDA_scA e).2]
        exact ⟨rfl, rfl⟩
      hdn := fun y e => by
        rw [utNewDA_ntfnA e]
        rfl
      scNe := fun c ⟨_, j, hj, e⟩ h => by
        have v := bjv j hj
        rw [← e, h] at v
        have : (0#u64 : U64).val = 0 := rfl
        omega
      tvk := fun u hu => footK _ (.tcb u _ hu (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      tvn := fun u hu => by
        obtain ⟨e1, j, hj, rfl⟩ := hu
        exact TW e1 j hj _ (Or.inr (Or.inl rfl))
      vcw := fun v hv => by
        rcases hv with old | ⟨e12, j, hj, rfl⟩
        · exact Or.inl ⟨old, footK _ (.vcpu v _ old (Or.inr rfl))⟩
        · exact Or.inr ((VW e12 j hj).1 _ (Or.inr rfl))
      vcw0 := fun v hv => by
        rcases hv with old | ⟨e12, j, hj, rfl⟩
        · exact Or.inl old
        · exact Or.inr (by simpa only [wa_zeroVcA] using (VW e12 j hj).1 0#u64 (Or.inl rfl))
      idle := I.spec.glob.idle
      idleSc := fun ⟨_, j, hj, e⟩ => anchor j hj e.symm
      newCap := caps
      vk := fun v hv => footK _ (.vcpu v _ hv (Or.inl rfl))
      runk := fun u hu => footK _ (.tcb u _ hu (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      runn := fun u hu => by
        obtain ⟨e1, j, hj, rfl⟩ := hu
        exact TW e1 j hj _ (Or.inr (Or.inr rfl))
      stk := fun u hu => footK _ (.tcb u _ hu (Or.inl rfl))
      tbk := fun u hu => by
        have f := foot_blk J.iplaced.n hu
        exact I.footN _ f.1 f.2
      newT := fun u hu => by
        obtain ⟨e1, j, hj, rfl⟩ := hu
        have et : t = .tcbObject := by
          have h := e1 ▸ htt
          simp [objTypeOfA, eq_comm] at h
          exact h
        exact ⟨by rw [et]; simp, j, hj, rfl⟩ }

end

end

end Fl4ProofsA64.P3
