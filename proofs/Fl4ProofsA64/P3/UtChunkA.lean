/-
P3 (aarch64, A64-P3 Untyped, `UtResetA`; lead 04:55Z): **the whole record across one chunk step of the reset**.

`utChunk_coreA`: the free-index write itself, RAM or device. `utChunk_stepA`: zero a chunk `[p + off, p + off + n)` of a clear region and rewrite the untyped's free index to
`off`. FL4's `set_cap` succeeds, spec `set_cap` has the outcome, and `JStage3A` (concrete J5, J7 at `J7R2A`), `SymL`,
`UtClrA`, `SysPlace`, `ensure_no_children` and the spec facts about the region hold again, so the step can be iterated.
The preemption point is not covered (contract J8, `PPHypUtA`).

Named premises:
* [J] `symL`: A64 P1's `SymL`.
-/
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.UtClrA
import Fl4ProofsA64.P3.Stage3SchedWrA
import Fl4ProofsA64.P3.UtResetSpecA
import Fl4ProofsA64.P3.SetCapJA
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.TabZeroA
import Fl4ProofsA64.P1.MdbRstZ
import Fl4ProofsA64.P1.S1aR2Transfer
import Fl4ProofsA64.P1.MdbInvA
import Fl4ProofsA64.P1.MdbIrqInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

/-! ## The slot's rewrite with a lower free index -/

/-- **`JAtZAX` across an in-place CNode slot write that keeps the tree** (`JAtZAX.of_setcapA` with the tree after the
write as a hypothesis: the reset lowers the free index, so `UA` does not hold). -/
theorem JAtZAX.of_lowerA {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JAtZAX (L := L) AR Z s a σ m) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW T {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : CslotPtr) {q : U64} (hq : cte.1 = specPtr q) (hth : Z.th q = some (.cnode cte.2.length))
    {c : capability.Cap} {sc : Cap} (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hok : CapObjOkA Z c)
    (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c) (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c)
    (hpt : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) {s2 : S}
    (hset : obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2)
    (hT2 : TreeA st OS Z.G.chains Z.G.par s2) :
    ∃ cs, σ.kheap cte.1 = some (.cnode cte.2.length cs) ∧ wellFormedCnodeN cte.2.length cs ∧
      ((), setObjA σ cte.1 (.cnode cte.2.length (Function.update cs cte.2 (some sc)))) ∈
        (setCap (Z := Unit) sc cte σ).1 ∧
      WritesIn st s s2 (W7.CapW T {b | InOS OS b} ∅) ∧
      JAtZAX (L := L) AR Z s2 a (setObjA σ cte.1 (.cnode cte.2.length (Function.update cs cte.2 (some sc)))) m := by
  have hP1 := J.1.place
  have hab : AbsSlotA Z.th cte := ⟨q, hq, Or.inl hth⟩
  have hcs : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot hP1
  have hos := hsub _ hcs
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  have hw2 : WritesIn st s (L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1)
      (W7.CapW T {b | InOS OS b} ∅) := by
    have := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := c) (osw hO hos)
    rw [set_cap_eq hen, WP.spec_ok] at this
    exact this
  have es2 : s2 = L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1 :=
    okinj (hset.symm.trans (set_cap_eq hen))
  subst es2
  have hcx : capAtA (L.mem (L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1)) (cslotAddrA cte) = c := by
    have hd' := hd
    unfold capAtA
    rw [L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
    rw [CapRt.decode_eq] at hd'
    exact okinj hd'
  have hcapo : ∀ y, IsSlotA Z.th y → y ≠ cslotAddrA cte →
      capAtA (L.mem (L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1)) y = capAtA (L.mem s) y := by
    intro y hy hne
    rw [capAtA_eq, capAtA_eq]
    exact capA_wr2_other hO hos (hsub y hy) hne
  obtain ⟨cs, hk, hwf, -⟩ := J.1.st.cnode q _ hth
  have hk' : σ.kheap cte.1 = some (.cnode cte.2.length cs) := by rw [hq]; exact hk
  have hmem : ((), setObjA σ cte.1 (.cnode cte.2.length (Function.update cs cte.2 (some sc)))) ∈
      (setCap (Z := Unit) sc cte σ).1 := setCap_cnode_memA sc hk' hwf rfl
  have hca' : CapRelA (capAtA (L.mem (L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1))
      (cslotAddrA cte)) sc := by rw [hcx]; exact hca
  obtain ⟨o, idx⟩ := cte
  simp only at hq hth hk hk' hmem hca' hcapo hcs hcx ⊢
  subst hq
  have hSR := StateRelA.setCn (σ' := setObjA σ (specPtr q) (.cnode idx.length (Function.update cs idx (some sc))))
    J.1.st hP1 hth hk rfl hca' hcapo rfl
  have HS : SpecSlotA σ (setObjA σ (specPtr q) (.cnode idx.length (Function.update cs idx (some sc)))) :=
    SpecSlotA.setCn hk rfl (SpecGlobA.ofKey rfl)
  have C1 := J.1.cdt
  have hC : CdtRelA st Z.th (L.wr (L.wr s (cslotAddrA (specPtr q, idx)) w0) (wa (cslotAddrA (specPtr q, idx)) 8#u64) w1)
      (setObjA σ (specPtr q) (.cnode idx.length (Function.update cs idx (some sc)))) Z.G :=
    CdtRelA.mkA (cdtTree_of hT2 hsub fun y hy hn => by
        rw [capA_wr2_other hO hos hy (fun e => hn (e ▸ hcs))]; exact hnul y hy hn)
      C1.cdt C1.cdt_slot
      (fun sl hsl => by rw [revA_wr2A hO hos (hsub _ (hsl.isSlot hP1))]; exact C1.orig sl hsl)
      C1.par_slot C1.po
  refine ⟨cs, hk', hwf, hmem, hw2,
    J.of_slotWrites hw2 (fun b hb hf => hoff b hf hb) hal Z.G HS hSR hC (fun y hy => ?_)
      (PtClosedA.of_set hptc hcx hcapo hrt hpt)⟩
  by_cases hne : y = cslotAddrA (specPtr q, idx)
  · subst hne; rw [hcx]; exact hok
  · rw [hcapo y hy hne]; exact J.capObj hy

/-! ## Spec -/

/-- A CNode slot write is a step that changes at most one CNode. -/
theorem ut_cnStep_setA {σ : State Unit} {p : ObjRef} {r : Nat} {cs cs' : CnodeContents}
    (h : σ.kheap p = some (.cnode r cs)) : UtCnStepA σ (setObjA σ p (.cnode r cs')) := UtCnStepA.set h

/-- **The spec IRQ node across the untyped's slot rewrite**: the CNode is no IRQ node, as its slot held an untyped. -/
theorem ut_specIrq_setA {σ : State Unit} (h : SpecIrqA σ) {p : ObjRef} {r : Nat} {cs : CnodeContents}
    {idx : CnodeIndex} {d d' : Bool} {w : Word} {b i i' : Nat} (hk : σ.kheap p = some (.cnode r cs))
    (hwf : wellFormedCnodeN r cs) (hc : cs idx = some (.untypedCap d w b i)) :
    SpecIrqA (setObjA σ p (.cnode r (Function.update cs idx (some (.untypedCap d' w b i'))))) := by
  have ne : ∀ irq : Irq, σ.interruptIrqNode irq ≠ p := by
    intro irq e
    by_cases hlt : irq.toNat < fl4IrqCount
    · have := h.slot irq hlt _ idx _ (by rw [e]; exact hk) (show capOf (.cnode r cs) idx = _ from hc)
      rcases this with g | ⟨_, _, _, g⟩ <;> cases g
    · exact h.node.2 irq (by omega) r ⟨cs, by rw [e]; exact hk, hwf⟩
  have keep : ∀ irq : Irq,
      (setObjA σ p (.cnode r (Function.update cs idx (some (.untypedCap d' w b i'))))).kheap (σ.interruptIrqNode irq)
        = σ.kheap (σ.interruptIrqNode irq) := fun irq => Function.update_of_ne (ne irq) ..
  refine ⟨⟨⟨h.node.1.1, fun irq hlt => ?_⟩, fun irq hge k => ?_⟩, fun irq hlt o b' a' ho hcap => ?_,
    fun q o b' a' ho hcap => ?_⟩
  · obtain ⟨cs0, h1, h2⟩ := h.node.1.2 irq hlt
    exact ⟨cs0, (keep irq).trans h1, h2⟩
  · rintro ⟨cs0, h1, h2⟩
    exact h.node.2 irq hge k ⟨cs0, (keep irq).symm.trans h1, h2⟩
  · exact h.slot irq hlt o b' a' ((keep irq).symm.trans ho) hcap
  · by_cases e : q = p
    · subst e
      have eo : o = .cnode r (Function.update cs idx (some (.untypedCap d' w b i'))) := by
        have : (setObjA σ q (.cnode r (Function.update cs idx (some (.untypedCap d' w b i'))))).kheap q
            = some (.cnode r (Function.update cs idx (some (.untypedCap d' w b i')))) := Function.update_self ..
        exact Option.some.inj (ho.symm.trans this)
      subst eo
      change Function.update cs idx (some (.untypedCap d' w b i')) b' = some a' at hcap
      by_cases ei : b' = idx
      · subst ei
        rw [Function.update_self] at hcap
        cases hcap
        rintro ⟨_, _, _, _, g⟩
        cases g
      · rw [Function.update_of_ne ei] at hcap
        exact h.ref q _ b' a' hk hcap
    · have : (setObjA σ p (.cnode r (Function.update cs idx (some (.untypedCap d' w b i'))))).kheap q = σ.kheap q :=
        Function.update_of_ne e ..
      exact h.ref q o b' a' (this.symm.trans ho) hcap

/-! ## The step -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- F1–F2 across a step that rewrites CNode contents only. -/
theorem utCn_sactA {σ σ' : State Unit} (h : SActA σ) (H : UtCnStepA σ σ') : SActA σ' := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [H.cur, H.idle]
    exact h.f1 u (by rw [← H.act]; exact hu)
  · obtain ⟨x, hx, hs⟩ := h.f2
    exact ⟨x, by rw [H.cur]; exact H.keep hx (fun _ _ e => by cases e), hs⟩

/-- F3–F6 across a step that rewrites CNode contents only; `hc`: a cap after is an old one or no idle cap. -/
theorem utCn_sidleA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (H : UtCnStepA σ σ')
    (hc : ∀ sl a, specCapAtA σ' sl = some a → specCapAtA σ sl = some a ∨ NoIdleCapV m n a) : SIdleA σ' m n := by
  have back : ∀ p o, (∀ r cs, o ≠ .cnode r cs) → σ'.kheap p = some o → σ.kheap p = some o := by
    intro p o ne g
    rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩
    · rw [← e]; exact g
    · rw [g] at e2
      exact absurd (Option.some.inj e2) (ne _ _)
  have vt : ∀ c < n, vtCapA σ' (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA σ' (m.idleThreadOf c) = none := by
    intro c hc'
    obtain ⟨x, hx, -⟩ := h.f3 c hc'
    exact idleVtSameA (by rw [hx]; exact H.keep hx (fun _ _ e => by cases e)) (h.idleSlot c hc') (h.idleBound c hc')
  refine ⟨fun c hc' => ?_, fun y k hy => h.f4 y k (back _ _ (fun _ _ e => by cases e) hy),
    fun p y k hy he => h.f5 p y k (back _ _ (fun _ _ e => by cases e) hy) (by rw [← H.idle]; exact he),
    h.f6.of_new hc, fun y k hy => by rw [H.time]; exact h.f7 y k (back _ _ (fun _ _ e => by cases e) hy),
    fun c hc' => (vt c hc').1, fun c hc' => (vt c hc').2⟩
  obtain ⟨x, hx, hs⟩ := h.f3 c hc'
  exact ⟨x, H.keep hx (fun _ _ e => by cases e), hs⟩

/-- **The untyped's free-index write keeps the record**, RAM or device (module docstring): from the FL4 step's facts
(`s1` the state after the clear, `s2` after `set_cap`) and `SysL ∧ SymL ∧ BlkOK` at `s2`. -/
theorem utChunk_coreA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] {dev : Bool}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb i off len c x : U64}
    (C : UtClrA st Z H s p.val (p.val + 2 ^ sb.val))
    {Rq Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s extra x)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcx : capA st s x = .Untyped p sb i dev)
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x)
    (hslots : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val)
    (hcv : c.val = p.val + off.val)
    (hon : off.val + len.val ≤ 2 ^ sb.val) 
    (hheap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ.kheap (specPtr q) = none)
    (hlink : ∀ a' c', σ.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q)
    (horig : ∀ a', σ.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q)
    (hz : ∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
      σ.machineState.underlyingMemory w = 0)
    (s1 s2 : S) (hw1 : WritesIn st s s1 (fun b => c.val ≤ b.val ∧ b.val < c.val + len.val))
    (hset : obj.Slot.set_cap st x s1 (.Untyped p sb off dev) = ok s2)
    (hks : L.ksb s2 = L.ksb s) (hcpu : L.cpu s2 = L.cpu s) (kc : ∀ y ∈ OS, y ≠ x → capA st s2 y = capA st s y)
    (hl : ∀ y ∈ OS, L.mem s2 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧
      L.mem s2 (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hcx' : capA st s2 x = .Untyped p sb off dev)
    (hsys : SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2) :
    ∃ σ2, ((), σ2) ∈ (setCap (Z := Unit) (absCapA (.Untyped p sb off dev)) cte σ).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      SymL st H Z.Cs s2 ∧ UtClrA st Z H s2 p.val (p.val + 2 ^ sb.val) ∧
      SysPlace st H Z.Cs H.frame Rq Nt OS s2 extra x ∧ Runnable (L.mem s2 (stA (L.curW s2))) ∧
      capA st s2 x = .Untyped p sb off dev ∧ cdt.ensure_no_children st s2 x = ok (.Ok ()) ∧
      UtCnStepA σ σ2 ∧ σ2.cdt = σ.cdt ∧ σ2.isOriginalCap = σ.isOriginalCap ∧
      (∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ2.kheap (specPtr q) = none) := by
  have hH := J.sys.ent.heap
  have hO := J.sys.ent.os
  have hx : x ∈ OS := P.src
  have hMdb := J.sys.sysl.sys.stz.1.1
  have hRev := J.sys.sysl.sys.stz.1.2.1
  have hV := J.sys.sysl.sys.stz.1.2.2.1
  obtain ⟨hpal, h47, hifull⟩ := J.sys.sysl.sys.ur.utv hMdb hx hcx
  have hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have hoffle : off.val ≤ 2 ^ sb.val := by omega
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  have hxs : IsSlotA Z.th x := hxc ▸ hab.isSlot P3
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hr : obj.Slot.revocable st x s = ok true := hRev x hx (by rw [hcx]; rfl)
  have hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y x := cdt.ensure_no_children.noDesc hO htr hx hcx hr he
  have eO : OffR p.val (p.val + 2 ^ sb.val) OS = OS :=
    Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, hslots y h⟩⟩
  have chunkR : ∀ b : U64, c.val ≤ b.val ∧ b.val < c.val + len.val →
      p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val := fun b h => by omega
  have osk1 : OSKeep st OS s s1 := fun y hy => by
    have hf' := hO.fit y hy
    have v : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have out : ∀ b : U64, y.val ≤ b.val → b.val < y.val + 32 → ¬ (c.val ≤ b.val ∧ b.val < c.val + len.val) :=
      fun b h1 h2 h => by
        have := chunkR b h
        rcases hslots y hy with g | g <;> omega
    have k : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s1 (wa y o) = L.mem s (wa y o) :=
      fun o ho h8 => hw1.mem_eq (hO.al hy ho h8) (out _ (by rw [v o ho]; omega) (by rw [v o ho]; omega))
    exact ⟨hw1.mem_eq (hO.al0 hy) (out _ (le_refl _) (by omega)), k 8#u64 (by simp) (by simp),
      k 16#u64 (by simp) (by simp), k 24#u64 (by simp) (by simp)⟩
  -- the record at the cleared state
  have hJ1 : JAtZAX (L := L) AR Z s1 a σ m :=
    J.toJEntA.writesIn hw1 (fun b hb hfoot => ut_foot_regionA J C hfoot (chunkR b hb)) J.ap.vcAl
  have hks1 : L.ksb s1 = L.ksb s := hw1.1
  have hcpu1 : L.cpu s1 = L.cpu s := hw1.2.1
  have hfn := footN_offA J.toJEntA
  have hfal := FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl
  have hEnc : CapRt.EncWf (.Untyped p sb off dev) := by
    have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
    have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p sb i dev := hcx
    rw [e'] at w; exact w
  -- the old slot relation
  obtain ⟨acx, hacx, hrelx⟩ := ut_absRelA J.j.1.st hab
  have eold : capAtA (L.mem s) (cslotAddrA cte) = .Untyped p sb i dev := by rw [hxc]; exact hcx
  rw [eold] at hrelx
  have eacx : acx = .untypedCap dev (specPtr p) sb.val i.val := (show absCapA (.Untyped p sb i dev) = acx from hrelx.2).symm
  have hca : CapRelA (.Untyped p sb off dev) (absCapA (.Untyped p sb off dev)) :=
    ⟨hrelx.1, CapEqA.of_abs rfl⟩
  have hT2 : TreeA st OS Z.G.chains Z.G.par s2 :=
    htr.lower hx hcx hcx' hoffle hnd kc hl
  obtain ⟨cs, hk, hwf, hmem, -, hJ2⟩ := JAtZAX.of_lowerA hJ1 hO hsub (footNOff_ksA hks1 hcpu1 hfn)
    (footNAl_ksA hks1 hcpu1 hfal) cte hq hth hEnc hca
    (fun y hy hn => (osk1.capA hy).trans (hnul y hy hn))
    ⟨(fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      trivial⟩ (PtSrcA.nopt fun _ _ _ _ h => by cases h)
      (RootSetA.of_noRoot (NoRootKindA.untyped _ _ _ _))
      (Or.inl (PtSetA.of_noPt (NoPtKindA.of_ne fun _ _ _ _ h => by cases h))) (s2 := s2) (by rw [hxc]; exact hset) hT2
  have hcsidx : cs cte.2 = some (.untypedCap dev (specPtr p) sb.val i.val) := by
    unfold specCapAtA at hacx
    rw [hk] at hacx
    simp only [hwf, ↓reduceIte] at hacx
    rw [hacx, eacx]
  have eabs : absCapA (.Untyped p sb off dev) = .untypedCap dev (specPtr p) sb.val off.val := rfl
  set σ2 := setObjA σ cte.1 (.cnode cte.2.length (Function.update cs cte.2 (some (absCapA (.Untyped p sb off dev)))))
    with hσ2
  have H2 : UtCnStepA σ σ2 := ut_cnStep_setA hk
  have hcdt : σ2.cdt = σ.cdt := rfl
  have hor : σ2.isOriginalCap = σ.isOriginalCap := rfl
  -- the whole write set
  have a0x := hO.al0 hx
  have a8x := hO.al hx (k := 8#u64) (by simp) (by simp)
  have osd : ∀ b : U64, x.val ≤ b.val → b.val < x.val + 32 → DomW (L.ksb s) b → False :=
    fun b h1 h2 hd => by
      obtain ⟨o, ho, eo⟩ := hd.wa_exists J.sr.ksFit
      exact J.sys.sysl.ly.kslo o ho x hx (by rw [eo]; exact ⟨h1, h2⟩)
  have hw : WritesIn st s s2 (fun b => (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) := by
    obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
    have es2 : s2 = L.wr (L.wr s1 x w0) (wa x 8#u64) w1 := okinj (hset.symm.trans (set_cap_eq hen))
    refine ⟨hks, hcpu, fun b hb hn => ?_⟩
    rw [es2, L.mem_wr_ne a8x hb (fun e => hn (Or.inr (Or.inr (UScalar.eq_of_val_eq e.symm)))),
      L.mem_wr_ne a0x hb (fun e => hn (Or.inr (Or.inl (UScalar.eq_of_val_eq e.symm))))]
    exact hw1.mem_eq hb fun h => hn (Or.inl (chunkR b h))
  have hmem1 : ∀ b, Aligned b → b ≠ x → b ≠ wa x 8#u64 → L.mem s2 b = L.mem s1 b := by
    obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
    have es2 : s2 = L.wr (L.wr s1 x w0) (wa x 8#u64) w1 := okinj (hset.symm.trans (set_cap_eq hen))
    intro b hb h1 h2
    rw [es2, L.mem_wr_ne a8x hb (fun e => h2 (UScalar.eq_of_val_eq e.symm)),
      L.mem_wr_ne a0x hb (fun e => h1 (UScalar.eq_of_val_eq e.symm))]
  have hW : ∀ b, ((p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) →
      ¬ UtRdA st Z N E Rp Bf m s σ b := by
    rintro b (h | h) hrd
    · exact ut_rd_regionA J C hrd h
    · exact ut_rd_slotA J hx hcx hxs h hrd
  -- the slot's object, and the words off it
  have f32 := hO.fit x hx
  have v8x : (wa x 8#u64).val = x.val + 8 := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
  have inOSx : ∀ b : U64, (b = x ∨ b = wa x 8#u64) → InOS OS b := fun b h =>
    ⟨x, hx, by rcases h with e | e <;> (have := congrArg UScalar.val e; omega),
      by rcases h with e | e <;> (have := congrArg UScalar.val e; omega)⟩
  have xregion : ∀ b : U64, (b = x ∨ b = wa x 8#u64) → ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
    intro b h hb
    have : x.val ≤ b.val ∧ b.val < x.val + 16 := by rcases h with e | e <;> rw [e] <;> omega
    rcases hslots x hx with g | g <;> omega
  have footN : ∀ b, FootNA (L := L) Z s b → L.mem s2 b = L.mem s b := by
    intro b hb
    refine hw.mem_eq (hfal b hb) ?_
    rintro (h | h)
    · exact ut_foot_regionA J C (.nslot _ hb) h
    · refine hfn b hb ?_
      rcases h with e | e <;> rw [e]
      · exact Or.inr ⟨inOSx _ (Or.inl rfl), id⟩
      · exact Or.inr ⟨inOSx _ (Or.inr rfl), id⟩
  have hcap2 : ∀ y ∈ OS, y ≠ x → capA st s2 y = capA st s y := kc
  -- J7's words
  obtain ⟨Pt, Ub, vr, pool, armc, capc, vcc, frd, hic, sched, apart, frub, alub, vcub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2, kt, hkl⟩ :=
    J.j7
  have vsk : VsKeep st (L.ksb s) Pt s s2 := by
    intro b hb
    refine hw.mem_eq (vr.al b hb) ?_
    rintro (h | h)
    · rcases hb with ⟨t, ht, o, ho, -, e⟩ | ⟨o, h1, h2, -, e⟩
      · obtain ⟨-, r, z, hr', g1, g2⟩ := r2.footprint t ht
        have hrf := hH.fits r _ hr'
        simp only [HKind.bits] at hrf
        have v : b.val = t.val + o.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        exact C.inObj (Or.inr (Or.inr (Or.inr ⟨_, hr', rfl⟩))) (by omega) (by simp only [HKind.bits]; omega) h
      · have hk' := J.sys.ent.ksw
        have v : b.val = (L.ksb s).val + o.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        rcases C.ks with g | g <;> omega
    · exact vr.os b hb (inOSx b h)
  have tabW : ∀ j, L.mem s2 (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) := fun j =>
    vsk _ (Or.inr (asW_at _ j))
  have nodeE : ∀ c' o, L.nodeAt s2 c' o = L.nodeAt s c' o := fun c' o => nodeAt_ksb hks c' o
  -- the current thread
  have hcpuCs : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have ecur : L.curW s2 = L.curW s := by
    unfold LawfulStore.curW
    rw [hcpu, nodeE]
    exact footN _ (.node _ _ hcpuCs (Or.inl rfl))
  have hcurT : L.curW s ∈ Z.T := J.sr.curT
  have hrun2 : Runnable (L.mem s2 (stA (L.curW s2))) := by
    rw [ecur, footN _ (.tcb _ _ hcurT (Or.inl rfl))]
    exact hrun
  -- P1's invariants
  have hcurH : H (L.curW s) ≠ none := by
    have : L.curW s ∈ H.tcbs := by rw [J.tcbs]; exact hcurT
    rw [show H (L.curW s) = some .tcb from this]; simp
  have hcscH : H (L.cscW s) ≠ none := by
    have : L.cscW s ∈ H.scs := by rw [J.scs]; exact J.j.1.cscC _ hcpuCs
    obtain ⟨z, hz'⟩ := this
    rw [hz']; simp
  have hclrH : ∀ q k, H q = some k → ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := by
    intro q k h hR
    have g := C.obj q _ (Or.inr (Or.inr (Or.inr ⟨k, h, rfl⟩)))
    unfold RegionD MeetsR at hR
    rw [h] at hR
    simp only [Option.elim] at hR
    omega
  obtain ⟨sysl2, sym2, blk2⟩ := hsys
  -- `ensure_no_children`
  have hxlinks := hl x hx
  have hsh : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s2 y) =
      Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s y) := fun y hy => by
    by_cases e : y = x
    · rw [e, hcx, hcx']; rfl
    · rw [kc y hy e]
  have hbd : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.badgeA (capA st s2 y) =
      Fl4ProofsA64.P1.W7.R.ST.badgeA (capA st s y) := fun y hy => by
    by_cases e : y = x
    · rw [e, hcx, hcx']; rfl
    · rw [kc y hy e]
  have hnx : ∀ y ∈ OS, NxA st s2 y = NxA st s y := fun y hy => by unfold NxA; rw [(hl y hy).2]
  have hrv : ∀ y ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s2 y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := fun y hy => revA_congr (hl y hy).2
  have hfb : ∀ y ∈ OS, fbA st s2 y = fbA st s y := fun y hy => fbA_congr (hl y hy).2
  have hGO : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((htr.lk.members y).1 hy).1
  have hxG : x ∈ Z.G.chains.flatten := (htr.lk.members x).2 ⟨hx, by rw [hcx]; exact fun e => by cases e⟩
  have he2 : cdt.ensure_no_children st s2 x = ok (.Ok ()) := by
    have he' := he
    unfold cdt.ensure_no_children at he' ⊢
    rw [next_eq] at he' ⊢
    rw [hnx x hx]
    simp only [bind_ok, obj.Slot.is_null] at he' ⊢
    by_cases h0 : NxA st s x = 0#u64
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at he' ⊢
      have hmO := hGO _ (htr.lk.next_memA hxG h0)
      have : isPMA st s2 x (NxA st s x) = isPMA st s x (NxA st s x) := by
        unfold isPMA
        rw [hrv x hx, hfb _ hmO]
        exact isPFA_congr (hsh x hx) (hbd x hx) (hsh _ hmO) (hbd _ hmO)
      rw [is_mdb_parent_of_eqA] at he' ⊢
      rw [this]
      exact he'
  -- caps by kind
  have same : ∀ y ∈ OS, ∀ cc : capability.Cap, isUtA cc = false → (capA st s2 y = cc ↔ capA st s y = cc) := by
    intro y hy cc hcc
    by_cases e : y = x
    · rw [e, hcx, hcx']
      constructor <;> (intro h; rw [← h] at hcc; cases hcc)
    · rw [kc y hy e]
  have kept : ∀ (P' : capability.Cap → Prop), P' (.Untyped p sb off dev) → (∀ y ∈ OS, P' (capA st s y)) →
      ∀ y ∈ OS, P' (capA st s2 y) := by
    intro P' hu h y hy
    by_cases e : y = x
    · rw [e, hcx']; exact hu
    · rw [kc y hy e]; exact h y hy
  -- words of the pages of `Pt`
  have ptw : ∀ t ∈ Pt, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s2 (wa t o) = L.mem s (wa t o) :=
    fun t ht o ho h8 => vsk _ (Or.inl ⟨t, ht, o, ho, h8, rfl⟩)
  have pte : ∀ t ∈ Pt, ∀ j : U64, j.val < 512 → L.mem s2 (peAF t j) = L.mem s (peAF t j) := by
    intro t ht j hj
    exact ptw t ht _ (by rw [wm8_valA hj]; omega) (by rw [wm8_valA hj]; omega)
  have image : S1aSlotImage st OS s s2 := by
    have nr : ∀ y ∈ OS, S1aR2Reads (capA st s2 y) → y ≠ x := fun y _ h e => by
      rw [e, hcx'] at h; exact h
    refine ⟨fun y hy h => ⟨y, hy, (kc y hy (nr y hy h)).symm⟩, fun y hy h => ?_, fun y hy z hz' k hky hkz hr0 => ?_⟩
    · have ne : y ≠ x := fun e => by rw [e, hcx] at h; exact h
      exact ⟨y, hy, kc y hy ne⟩
    · have ney : y ≠ x := fun e => by rw [e, hcx'] at hky; cases hky
      have nez : z ≠ x := fun e => by rw [e, hcx'] at hkz; cases hkz
      rw [kc y hy ney] at hky hr0
      rw [kc z hz' nez] at hkz
      exact r2.capRefs.unique y hy z hz' k hky hkz hr0
  have hvsK : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s2 b = L.mem s b := fun b hb => by
    refine hw.mem_eq (J.vsOk.al b hb) ?_
    rintro (h | h)
    · obtain ⟨-, q, k, hq, -, hin⟩ := J.vsOk.om b hb
      exact C.inObj (Or.inr (Or.inr (Or.inr ⟨k, hq, rfl⟩))) hin.1 hin.2 h
    · exact J.vsOk.os b hb (inOSx b h)
  have hvsP := utVsPt_keepA J.sys.ent.vs hks hvsK
  -- J5
  obtain ⟨⟨mdb, irqr, hact⟩, -, -⟩ := J.j5
  have j5' : J5A st Z H OS s2 σ2 m := by
    refine ⟨⟨?_, ?_, ?_⟩, hsub, fun y hy hn => ?_⟩
    · exact mdb.recap_alike htr.lk htr.tree (fun y hy => hsh y (hGO y hy)) (fun y hy => hbd y (hGO y hy))
        (fun y hy => hnx y (hGO y hy)) (fun y hy => hrv y (hGO y hy)) (fun y hy => hfb y (hGO y hy))
    · exact irqr.keepIrq fun y hy irq => same y (hGO y hy) _ rfl
    · refine hact.keepIrq (fun y hy irq h => (same y (hGO y hy) _ rfl).1 h) hks fun irq hirq => ?_
      exact footN _ (.irq irq hirq)
    · have ne : y ≠ x := fun e => hn (e ▸ hxs)
      exact (kc y hy ne).trans (hnul y hy hn)
  -- J7
  have schedSub : ∀ q, SchedPageA st Z OS s2 q → SchedPageA st Z OS s q := by
    intro q h
    rcases h with h | h | h | h | h | h | h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, ?_⟩))))))
      have ne : u ≠ x := fun e => by
        rw [e, hcx'] at h
        rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h
      rw [kc u hu ne] at h
      exact h
  have frameW : FrameWords st OS s2 = FrameWords st OS s := by
    ext b
    constructor <;> rintro ⟨al, y, hy, ptr, size, rights, x1, x2, x3, x4, bts, hcc, rest⟩
    · exact ⟨al, y, hy, ptr, size, rights, x1, x2, x3, x4, bts, (same y hy _ rfl).1 hcc, rest⟩
    · exact ⟨al, y, hy, ptr, size, rights, x1, x2, x3, x4, bts, (same y hy _ rfl).2 hcc, rest⟩
  have capc2 : S1aCapCol st H OS Ub s2 := by
    refine ⟨fun b hb => ?_, ?_, fun y hy ptr size rights x1 x2 x3 x4 h => ?_⟩
    · obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bts, hcc, rest⟩ := capc.uf b hb
      exact ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bts, (same y hy _ rfl).2 hcc, rest⟩
    · have u : UserOffUt st OS (FrameWords st OS s) s := capc.uo
      have off : dev = false → ∀ w ∈ FrameWords st OS s, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ sb.val) := fun hd =>
        UserOffUt.noCh hO u hRev hx (by rw [← hd]; exact hcx) he
      show UserOffUt st OS (FrameWords st OS s2) s2
      rw [frameW]
      refine ⟨fun y hy pp bb ii h w hw' => ?_, fun y hy pp bb ii h hn w hw' => ?_⟩
      · by_cases e : y = x
        · rw [e, hcx'] at h
          injection h with e1 e2 e3 e4
          subst e1 e2
          intro g
          exact off e4 w hw' ⟨by omega, g.2⟩
        · rw [kc y hy e] at h
          exact u.1 y hy pp bb ii h w hw'
      · by_cases e : y = x
        · rw [e, hcx'] at h
          injection h with e1 e2 e3 e4
          subst e1 e2
          exact off e4 w hw'
        · have h' := h
          rw [kc y hy e] at h'
          refine u.2 y hy pp bb ii h' (fun ⟨hz', hsra⟩ => hn ?_) w hw'
          rw [hnx y hy]
          refine ⟨hz', ?_⟩
          rw [sraA_congr (show Fl4ProofsA64.P1.W7.R.ST.shapeA (.Untyped pp bb ii false) =
              Fl4ProofsA64.P1.W7.R.ST.shapeA (.Untyped pp bb ii false) from rfl)
            (hsh _ hz')]
          exact hsra
    · exact capc.fo y hy ptr size rights x1 x2 x3 x4 ((same y hy _ rfl).1 h)
  have hic2 : HiCap511 st OS s2 := by
    intro y hy pp mm aa h
    have h' := (same y hy _ rfl).1 h
    have hp : pp ∈ Pt := by
      refine r2.highFootprint ⟨pp, ?_, Or.inl rfl⟩
      rw [r2.highRoots]
      exact ⟨y, hy, mm, aa, h'⟩
    rw [ptw pp hp 4088#u64 (by simp) (by simp)]
    exact hic y hy pp mm aa h'
  have r22 : S1aR2 st H OS Pt Pp7 Tb7 Hr Te Kt Lv7 Re bits nA s2 := r2.ofImage hks vsk image
  have kt2 : S1aKtUt st OS Kt s2 := by
    intro k hk' y hy pp bb ii d h
    by_cases e : y = x
    · rw [e, hcx'] at h
      injection h with e1 e2 e3 e4
      subst e1 e2
      exact kt k hk' x hx _ _ i _ hcx
    · rw [kc y hy e] at h
      exact kt k hk' y hy pp bb ii d h
  have hik2 : ∃ KLv : U64 → Nat, KTab ar Kt KLv ∧ S1aHiK st OS Kt KLv s2 := by
    obtain ⟨KLv, ktab2, hik⟩ := hkl
    refine ⟨KLv, ktab2, fun t ht hl o ho h8 e => ?_, fun y hy R mm aa h o ho h8 e => ?_⟩
    · rw [ptw t (r2.place.tables (r2.kernelTables.1 ht)) o ho h8] at e ⊢
      exact hik.kt t ht hl o ho h8 e
    · have h' := (same y hy _ rfl).1 h
      have hp : R ∈ Pt := by
        refine r2.highFootprint ⟨R, ?_, Or.inl rfl⟩
        rw [r2.highRoots]
        exact ⟨y, hy, mm, aa, h'⟩
      rw [ptw R hp o (by omega) h8] at e ⊢
      exact hik.hdr y hy R mm aa h' o ho h8 e
  have j72 : J7A st (J7R2A st ar nA) Z H OS s2 σ2 m := by
    refine ⟨Pt, Ub, ?_, ?_, ?_, capc2, ?_, ?_, hic2, fun q h => sched q (schedSub q h), ?_,
      kept (FrUbP Ub) (fun _ _ _ _ _ _ _ h => by cases h) frub, alub, vcub,
      Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r22, kt2, hik2⟩
    · rw [hks]; exact vr
    · intro j
      have h0 := pool j
      rw [vspace.asid_table.eq] at h0 ⊢
      refine (WP.spec_ok _).2 fun hne => ?_
      rw [hks, tabW j] at hne ⊢
      obtain ⟨y, hy, bb, h⟩ := (WP.spec_ok _).1 h0 hne
      exact ⟨y, hy, bb, (same y hy _ rfl).2 h⟩
    · exact armc.ofTab ⟨hks, fun j => by rw [hks]; exact tabW j⟩
    · exact kept (VcCapP Z.V) (fun _ h => by cases h) vcc
    · exact kept DevFrP (fun _ _ _ _ _ _ _ h => by cases h) frd
    · rw [hks]; exact apart
  -- the remaining record fields
  have F : UtFiA st OS x p sb i off dev s s2 := ⟨kc, hcx, hcx'⟩
  have tcbAl : ∀ t ∈ Z.T, t.val % 4096 = 0 ∧ t.val + 4096 ≤ 2 ^ 64 := fun t ht =>
    ⟨P3.align t _ (ut_tcbThA J ht).1, (ut_tcbThA J ht).2⟩
  have fAl : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := by
    intro t ht K h1 h2
    obtain ⟨g1, g2⟩ := tcbAl t ht
    have v : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    show _ % 8 = 0
    omega
  have sbAl : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64) := by
    intro t ht
    obtain ⟨g1, g2⟩ := tcbAl t ht
    have v := ut_sbValA J ht
    refine ⟨fAl t ht _ (by simp) (by simp), ?_, ?_⟩ <;> show _ % 8 = 0 <;> omega
  have rAl : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r) := by
    intro r hr'
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr'
    have e8 : (rPrevA r).val = r.val + 8 := by
      unfold rPrevA layout.reply.PREV
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by
      unfold rNextA layout.reply.NEXT
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    constructor <;> show _ % 8 = 0 <;> omega
  have xobj : ∀ w : U64, ∀ q k, H q = some k → (k ≠ .tcb ∧ ∀ z, k ≠ .other z) → InObj q k w →
      (w = x ∨ w = wa x 8#u64) → False := by
    intro w q k hq' hk' hin hwx
    obtain ⟨-, q', k', hq'', g1, g2, -, g4⟩ := armc.case.slot x hx
    have ne : q ≠ q' := fun e => by
      rw [e, hq''] at hq'
      cases hq'
      rcases g4 with h | ⟨z, h⟩
      · exact hk'.1 h
      · exact hk'.2 z h
    have := hH.disj q k q' k' hq' hq'' ne
    unfold InObj at hin
    have : x.val ≤ w.val ∧ w.val < x.val + 16 := by rcases hwx with e | e <;> rw [e] <;> omega
    omega
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H s2 Z.Q Z.R := by
    refine utFr_sqA (Sg := ∅) J.sq hw (fun y hy K h1 h2 h3 => ?_) (fun c' hc' o ho h8 => ?_) (fun _ hb => hb.elim)
      (fun e hee => ?_)
    · have hyT : y ∈ Z.T := by rw [← J.tcbs]; exact hy
      refine ⟨fAl y hyT K h2 h3, ?_⟩
      obtain ⟨g1, g2⟩ := tcbAl y hyT
      have v : (wa y K).val = y.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hth' := (ut_tcbThA J hyT).1
      rintro (h | h)
      · exact C.inObj (Or.inr (Or.inr (Or.inl ⟨_, hth', rfl⟩))) (by omega) (by simp only [ObjKindA.size]; omega) h
      · have hb : x.val ≤ (wa y K).val ∧ (wa y K).val < x.val + 16 := by rcases h with e | e <;> rw [e] <;> omega
        obtain ⟨k, hk', hsz, hv⟩ := slotVA_of P3 hth (j := blvA cte.2) (by
          have := blvA_lt cte.2
          rw [cnode_size]; omega)
        have ek : k = .cnode cte.2.length := Option.some.inj (hk'.symm.trans hth)
        have ex : slotAddrA (specPtr qc) (BitVec.ofNat 64 (blvA cte.2)) = x := by
          rw [← hxc]
          unfold cslotAddrA
          rw [hq]
          exact (cn_slotV P3 hth rfl).1.symm
        rw [ex] at hv
        have ne : y ≠ qc := fun e => by rw [e, hth] at hth'; cases hth'
        have := P3.apart y qc _ _ hth' hth ne
        rw [ek] at hsz
        simp only [ObjKindA.size] at this
        rw [show 2 ^ (cte.2.length + 5) = (ObjKindA.cnode cte.2.length).size from rfl] at this
        omega
    · refine ⟨nodeAt_aligned (J.sq.nodes c' hc') ho h8, ?_⟩
      have v : (L.nodeAt s c' o).val = L.nodeBase s c' + o.val := nodeAt_val (J.sq.nodes c' hc') ho
      rintro (h | h)
      · rcases C.nodes c' hc' with g | g <;> omega
      · have cw : W7.CapW H.tcbs H.omega H.frame (L.nodeAt s c' o) := by
          rcases h with g | g <;> rw [g]
          · exact hO.cw0 hx
          · exact hO.cw hx (by simp) (by simp)
        obtain ⟨⟨Q, R, qi⟩, -⟩ := J.sys.ent.bxi
        exact capw_ne_node qi cw hc' ho rfl
    · have hk' : ∃ k, H e = some k ∧ (k = .ep ∨ k = .ntfn) := by
        rcases hee with h | h
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
      obtain ⟨k, hk, hkk⟩ := hk'
      have hk'' : k ≠ .tcb ∧ ∀ z, k ≠ .other z := by
        rcases hkk with e' | e' <;> rw [e'] <;> exact ⟨by simp, fun _ => by simp⟩
      have hb4 : 4 ≤ k.bits := by rcases hkk with e' | e' <;> rw [e'] <;> simp [HKind.bits]
      have h16 : 2 ^ 4 ≤ 2 ^ k.bits := Nat.pow_le_pow_right (by decide : 0 < 2) hb4
      have hal := hH.align e k hk
      have hf := hH.fits e k hk
      have h8 : 8 ∣ e.val := by
        have : 2 ^ 3 ∣ 2 ^ k.bits := Nat.pow_dvd_pow 2 (by omega)
        exact (show (8 : Nat) ∣ 2 ^ k.bits from this).trans (Nat.dvd_of_mod_eq_zero hal)
      have word : ∀ b : U64, (b.val = e.val ∨ b.val = e.val + 8) →
          Aligned b ∧ ¬ ((p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) := by
        intro b hb
        refine ⟨?_, ?_⟩
        · show b.val % 8 = 0
          omega
        · have hin : InObj e k b := by unfold InObj; omega
          rintro (h | h)
          · exact C.inObj (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))) hin.1 hin.2 h
          · exact xobj b e k hk hk'' hin h
      have eh : (epHeadA e).val = e.val := by simp [epHeadA]
      have et : (epTSA e).val = e.val + 8 := by
        unfold epTSA
        have e8 : (layout.ep.TAIL_STATE : U64).val = 8 := by unfold layout.ep.TAIL_STATE; rfl
        rw [wa_valP, e8]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨(word _ (Or.inl eh)).1, (word _ (Or.inl eh)).2, (word _ (Or.inr et)).1, (word _ (Or.inr et)).2⟩
  have tab8 : PoolOff st H Z.Cs OS s2 := by
    intro j
    have h0 := J.poolOff j
    rw [vspace.asid_table.eq] at h0 ⊢
    refine (WP.spec_ok _).2 fun hne asid => ?_
    rw [hks, tabW j] at hne ⊢
    have W := (WP.spec_ok _).1 h0 hne asid
    refine { al := W.al, om := W.om, sg := W.sg, os := W.os, ks := ?_ }
    have := W.ks
    unfold RegionOffNodes LawfulStore.nodeBase at this ⊢
    rw [hks]; exact this
  have sinv2 : SInvXA σ2 m n := by
    refine utCn_sinvA J.sinv H2 ?_
    rw [hσ2, eabs]
    exact ut_specIrq_setA J.sinv.irqN hk hwf hcsidx
  have hheap2 : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ2.kheap (specPtr q) = none := by
    intro q h1 h2
    rcases H2.kh (specPtr q) with e | ⟨r, cs0, cs1, e1, -⟩
    · rw [e]; exact hheap q h1 h2
    · rw [hheap q h1 h2] at e1; cases e1
  have tabs : ∀ b, VsR (L.ksb s) Pt b → L.mem s2 b = L.mem s b := vsk
  have unm : UnmPtSpecA st Z m OS s2 σ2 := by
    have tab : ∀ ty pp, pp ∈ Pt → UnmTabA st Z m s σ ty pp → UnmTabA st Z m s2 σ2 ty pp := by
      intro ty pp hp h
      refine ⟨fun j hj => by rw [pte pp hp j hj]; exact h.inv j hj, ?_, h.off.of_ksA hks hcpu⟩
      obtain ⟨t, h1, h2, h3⟩ := h.spec
      exact ⟨t, H2.keep h1 (fun _ _ e => by cases e), h2, h3⟩
    refine ⟨fun u hu pp asid va h => ?_, fun u hu pp asid h => ?_, fun u hu pp asid va h => ?_,
      fun u hu pp asid h => ?_⟩
    · have h' := (same u hu _ rfl).1 h
      exact tab _ _ (r2.pageTables u hu pp false asid va h') (J.unmPt.pt u hu pp asid va h')
    · have h' := (same u hu _ rfl).1 h
      exact tab _ _ (r2.nativeRoots u hu pp false asid h').2 (J.unmPt.vs u hu pp asid h')
    · have h' := (same u hu _ rfl).1 h
      have g := (r2.eptRoots u hu pp 0#u64 false asid va h').2
      have lo : pp ∈ Pt := g ⟨pp, rfl, Or.inl rfl⟩
      have hi : wa pp 4096#u64 ∈ Pt := g ⟨pp, rfl, Or.inr ⟨rfl, rfl⟩⟩
      have u0 := J.unmPt.s2 u hu pp asid va h'
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases hj' : j.val < 512
        · rw [pte pp lo j hj']; exact u0.inv j hj
        · obtain ⟨j', hj2, ej⟩ := peAF_hiA pp j (by omega) hj
          rw [ej, pte _ hi j' hj2, ← ej]; exact u0.inv j hj
      · obtain ⟨es, h1, h2⟩ := u0.spec
        exact ⟨es, H2.keep h1 (fun _ _ e => by cases e), h2⟩
    · have h' := (same u hu _ rfl).1 h
      have hr' : pp ∈ Hr := by rw [r2.highRoots]; exact ⟨u, hu, false, asid, h'⟩
      have hi : wa pp 4096#u64 ∈ Pt := r2.highFootprint ⟨pp, hr', Or.inr ⟨rfl, rfl⟩⟩
      have u0 := J.unmPt.hv u hu pp asid h'
      refine ⟨fun j hj => by rw [pte _ hi j hj]; exact u0.inv j hj, ?_⟩
      obtain ⟨l1, h1, h2⟩ := u0.spec
      exact ⟨l1, H2.keep h1 (fun _ _ e => by cases e), h2⟩
  have nullOrig2 : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := by
    intro sl h
    rw [hor]
    by_contra ho
    have ho' : σ.isOriginalCap sl = true := by simpa using ho
    have hsl := J.origLive sl ho'
    obtain ⟨ac2, e2, hr2⟩ := ut_absRelA hJ2.1.st hsl
    rw [h] at e2
    cases e2
    by_cases ex : cslotAddrA sl = x
    · have es : sl = cte := cslotAddrA_inj P3 hsl hab (ex.trans hxc.symm)
      rw [es] at h
      unfold specCapAtA at h
      rw [show σ2.kheap cte.1 = some (.cnode cte.2.length (Function.update cs cte.2
        (some (absCapA (.Untyped p sb off dev))))) from Function.update_self ..] at h
      simp only [wf_updA _ hwf rfl, ↓reduceIte, Function.update_self] at h
      rw [eabs] at h
      cases h
    · obtain ⟨ac, e1, hr1⟩ := ut_absRelA J.j.1.st hsl
      have hsO := hsub _ (hsl.isSlot P3)
      have ecap : capAtA (L.mem s2) (cslotAddrA sl) = capAtA (L.mem s) (cslotAddrA sl) := kc _ hsO ex
      rw [ecap] at hr2
      have : ac = .nullCap := by
        have h1 := hr1.2
        have h2 := hr2.2
        revert h1 h2
        cases capAtA (L.mem s) (cslotAddrA sl) with
        | PageTable pp mm asid va =>
          cases mm
          · intro h1 h2; exact h1.symm.trans h2
          · intro _ h2
            rcases CapEqA.eq_or_pt h2 with g | ⟨_, _, _, g⟩ <;> cases g
        | _ => intro h1 h2; exact h1.symm.trans h2
      rw [this] at e1
      rw [J.nullOrig sl e1] at ho'
      cases ho'
  have tv : ∀ t ∈ Z.T, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    ut_rd_tcbA hw hW H2 ht (fAl t ht _ (by simp) (by simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  -- D1's clauses: only slot `x`'s cap changed, from the untyped to the untyped
  have capK : ∀ u ∈ OS, u ≠ x → capA st s2 u = capA st s u := fun u hu ne => kc _ hu ne
  have capNU : ∀ u ∈ OS, ∀ cc : capability.Cap, isUtA cc = false → capA st s2 u = cc → u ≠ x ∧ capA st s u = cc := by
    intro u hu cc hcc h
    have ne : u ≠ x := fun e => by
      rw [e, hcx'] at h
      rw [← h] at hcc
      simp [isUtA] at hcc
    exact ⟨ne, (capK u hu ne).symm.trans h⟩
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8
    have e : L.nodeAt s2 c o = L.nodeAt s c o := by
      unfold LawfulStore.nodeAt
      rw [hks]
    rw [e]
    exact hw.mem_eq (nodeAt_aligned (J.sq.nodes c hc) ho h8) fun h =>
      hW _ h (Or.inl (Or.inl ⟨c, hc, o, ho, rfl⟩))
  have frBase2 : FrBaseApartA st OS s2 := by
    have ny : ∀ y, y ∈ OS → isFrA (capA st s2 y) = true → y ≠ x := fun y hy fy e => by
      rw [e, hcx'] at fy; simp [isFrA] at fy
    have nz : ∀ z, z ∈ OS → RngKeyA (capA st s2 z) → z ≠ x := fun z hz kz e => by
      rw [e, hcx'] at kz; exact absurd kz.2.1 (by simp [isUtA])
    refine ⟨fun y hy z hz fy kz => ?_, fun y hy z hz fy kz => ?_, ?_⟩
    · have ny' := ny y hy fy
      have nz' := nz z hz kz
      rw [capK y hy ny'] at fy
      rw [capK z hz nz'] at kz
      rw [capK y hy ny', capK z hz nz']
      exact J.frBase.1 y hy z hz fy kz
    · have ny' := ny y hy fy
      have nz' := nz z hz kz
      rw [capK y hy ny'] at fy
      rw [capK z hz nz'] at kz
      rw [capK y hy ny', capK z hz nz']
      exact J.frBase.2.1 y hy z hz fy kz
    · exact J.frBase.2.2.tr (fun y hy p0 rt mp e asid va hcy => by
          have ny' : y ≠ x := fun h => by rw [h, hcx'] at hcy; cases hcy
          exact ⟨y, hy, p0, rt, mp, e, asid, va, by rw [← capK y hy ny']; exact hcy, by rw [capK y hy ny'],
            by rw [capK y hy ny']⟩)
        (fun z hz pz => by
          by_cases ez : z = x
          · refine ⟨x, hx, (by rw [hcx]; exact physA_ut _ _ _ _), ?_, ?_, fun f _ => ?_⟩
            · rw [ez, hcx', hcx]; unfold baseA; rw [ptrA_ut, ptrA_ut]
            · rw [ez, hcx', hcx]; unfold topA; rw [ptrA_ut, sizeA_ut, ptrA_ut, sizeA_ut]
            · rw [hcx] at f; simp [isFrA] at f
          · exact ⟨z, hz, by rw [← capK z hz ez]; exact pz, by rw [capK z hz ez], by rw [capK z hz ez],
              fun f r => ⟨by rw [capK z hz ez]; exact f, by rw [hrv z hz]; exact r⟩⟩)
  have devFr2 : DevFrDisjA st H OS s2 σ2 := by
    intro y hy q size rights mapped ept asid va hc k hk
    obtain ⟨-, hc0⟩ := capNU y hy _ (by simp [isUtA]) hc
    obtain ⟨h1, dev, pg, h2⟩ := J.devFr y hy q size rights mapped ept asid va hc0 k hk
    exact ⟨h1, dev, pg, H2.keep h2 (fun _ _ e => by cases e)⟩
  have finCov2 : FinCovA Z.th σ2 := by
    have new : σ2.kheap cte.1 = some (.cnode cte.2.length (Function.update cs cte.2
        (some (absCapA (.Untyped p sb off dev))))) := Function.update_self ..
    have old : ∀ q, q ≠ cte.1 → σ2.kheap q = σ.kheap q := fun q e => Function.update_of_ne e ..
    refine ⟨fun q r cs1 hk1 w => ?_, fun q y hk1 => ?_⟩
    · by_cases e : q = cte.1
      · rw [e, new] at hk1
        cases hk1
        rw [e]
        exact J.finCov.cnode _ _ _ hk hwf
      · rw [old q e] at hk1
        exact J.finCov.cnode q r cs1 hk1 w
    · by_cases e : q = cte.1
      · rw [e, new] at hk1
        cases hk1
      · rw [old q e] at hk1
        exact J.finCov.tcb q y hk1
  have idleAll2 : IdleAllA st ia ie Z.Cs m s2 :=
    J.idleAll.keepA (fun c hc => nodeK c hc _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]))
      (fun c hc => nodeK c hc _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]))
  have zTcb2 : ZombieTcbTA st H OS s2 := fun u hu q k hc =>
    J.zombieTcb u hu q k (capNU u hu _ (by simp [isUtA]) hc).2
  have zVc2 : ZombieTcbNoVcpuA st OS s2 := fun u hu q k hc => by
    have hc0 := (capNU u hu _ (by simp [isUtA]) hc).2
    have hq : q ∈ Z.T := by rw [← J.tcbs]; exact J.zombieTcb u hu q k hc0
    rw [tv q hq]
    exact J.zombieNoVcpu u hu q k hc0
  have bufOff2 : BufOffA st Z OS s2 Bf := by
    refine ⟨J.bufOff.os, fun b hb => by rw [hks]; exact J.bufOff.vs b hb, fun b hb q hq => ?_, J.bufOff.vcw,
      fun bp hbp => (J.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => ⟨ht, hO, r, x1, x2, x3, x4, by
        rw [capK _ hO (fun e1 => by rw [e1, hcx] at e; cases e)]; exact e⟩⟩
    refine J.bufOff.page b hb q ?_
    unfold SchedPageA at hq ⊢
    rcases hq with hq | hq | hq | hq | hq | hq | hq | ⟨u, hu, hq⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))
    · have ne : u ≠ x := fun e => by
        rw [e, hcx'] at hq
        simp at hq
      rw [capK u hu ne] at hq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hq⟩))))))
  have sidle2 : SIdleA σ2 m n := utCn_sidleA J.sidle H2 fun sl a h => by
    by_cases es : sl = cte
    · right
      rw [es] at h
      unfold specCapAtA at h
      rw [show σ2.kheap cte.1 = some (.cnode cte.2.length (Function.update cs cte.2
        (some (absCapA (.Untyped p sb off dev))))) from Function.update_self ..] at h
      simp only [wf_updA _ hwf rfl, ↓reduceIte, Function.update_self] at h
      rw [eabs] at h
      cases h
      exact ⟨(fun _ _ e => by cases e), (fun _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    · left
      rw [← h]
      unfold specCapAtA
      by_cases e1 : sl.1 = cte.1
      · rw [e1, hk, show σ2.kheap cte.1 = some (.cnode cte.2.length (Function.update cs cte.2
          (some (absCapA (.Untyped p sb off dev))))) from Function.update_self ..]
        have e2 : sl.2 ≠ cte.2 := fun e => es (Prod.ext e1 e)
        simp only [hwf, wf_updA _ hwf rfl, ↓reduceIte, Function.update_of_ne e2]
      · rw [show σ2.kheap sl.1 = σ.kheap sl.1 from Function.update_of_ne e1 ..]
  have rec2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2
      m :=
    { sys := ⟨utFr_entA J.sys.ent blk2 hks hvsP.1, sysl2⟩
      j := hJ2
      tcbs := J.tcbs
      scs := J.scs
      sq := sq2
      ap := by rw [hks]; exact J.ap
      pp := J.pp
      ipcTh := J.ipcTh
      s1 := J.s1
      ko := by rw [hks]; exact J.ko
      ptH := J.ptH
      tabInj := J.tabInj
      poolOff := tab8
      objAlloc := utFi_objAllocA F J.objAlloc C.obj
      idleAnchor := utFi_idleAnchorA F J.idleAnchor
      vsVc := by rw [hks]; exact J.vsVc
      sr := utFr_schedSRA hw hW H2 J.sr
      scCov := utCn_scCovA J.scCov H2
      scSize := utCn_scSizeA J.scSize H2
      ep := utFr_epA hw hW H2 J.ep J.iplaced.e
      ntfn := utFr_ntfnA hw hW H2 J.ntfn J.iplaced.n
      reply := utFr_replyA hw hW H2 J.reply rAl
      bufCover := utFr_bufCoverA hw hW H2 J.bufCover sbAl
      bufNative := utFr_bufNativeA hw hW H2 J.bufNative fun t ht => (sbAl t ht).2
      iplaced := J.iplaced
      ipcPlace := J.ipcPlace
      idleNoFault := utCn_idleNoFaultA J.idleNoFault H2
      mcp := utFr_mcpA hw hW H2 J.mcp fun t ht => ⟨fAl t ht _ (by simp) (by simp), fAl t ht _ (by simp) (by simp)⟩
      yieldRel := utFr_yieldA hw hW H2 J.yieldRel fun t ht => fAl t ht _ (by simp) (by simp)
      sinv := sinv2
      sidle := sidle2
      setsInH := J.setsInH
      utIpc := J.utIpc
      deadExt := utFi_deadExtA F hx J.deadExt H2 tv fun v hv => footN _ (.vcpu v _ hv (Or.inr rfl))
      specFree := utFi_specFreeA F J.specFree H2 hcdt hor hheap hlink horig
      utBlk := utFi_utBlkA F hx J.utBlk
      unmPt := unm
      tabS1 := fun q h => (J.tabS1 q h).of_ksA hks hcpu
      tabExt := J.tabExt.of_ksA hks hcpu
      specZero := utFi_specZeroA F J.specZero H2 fun _ => hz
      thPos := J.thPos
      origLive := J.origLive
      nullOrig := nullOrig2
      frBase := frBase2
      devFr := devFr2
      finCov := finCov2
      idleAll := idleAll2
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := zVc2
      zombieTcb := zTcb2
      capTy := fun u hu =>
        ⟨fun q b x y z w hc => (J.capTy u hu).1 q b x y z w (capNU u hu _ (by simp [isUtA]) hc).2,
          fun q b x y hc => (J.capTy u hu).2.1 q b x y (capNU u hu _ (by simp [isUtA]) hc).2,
          fun q g hc => (J.capTy u hu).2.2.1 q g (capNU u hu _ (by simp [isUtA]) hc).2,
          fun q sz hc => (J.capTy u hu).2.2.2.1 q sz (capNU u hu _ (by simp [isUtA]) hc).2,
          fun cpu hc => (J.capTy u hu).2.2.2.2 cpu (capNU u hu _ (by simp [isUtA]) hc).2⟩
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA tv (fun v hv => footN _ (.vcpu v _ hv (Or.inr rfl)))
        (fun v hv => footN _ (.vcpu v v hv (Or.inl rfl)))
        (fun t ht => footN _ (.tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      heapWin := J.heapWin
      coresAll := J.coresAll
      symL := sym2
      ptCapIn := fun y hy ptr asid va h => by
        change capA st s2 y = _ at h
        obtain ⟨-, h0⟩ := capNU y (hsub y hy) _ (by simp [isUtA]) h
        exact J.ptCapIn y hy ptr asid va h0
      zwf := fun y hy q zt k h => J.zwf y hy q zt k (capNU y (hsub y hy) _ (by simp [isUtA]) h).2
      fhOK := fun t ht => by
        have isS := isSlot_fhA ((J.sr.thT t).2 ht)
        have was := J.fhOK t ht
        have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ x := fun e => by
          rw [e, hcx] at was
          rcases was with g | ⟨_, _, _, _, _, _, g, -⟩ <;> cases g
        rw [capK _ (hsub _ isS) ne]
        exact was
      vfh := fun t ht => by
        have key : ∀ y, IsSlotA Z.th y → VfhC (capA st s y) → VfhC (capA st s2 y) := fun y hy hv => by
          have ne : y ≠ x := fun e => by
            rw [e, hcx] at hv
            rcases VfhC.shape hv with g | ⟨_, _, _, _, _, _, g⟩ <;> cases g
          rw [capK _ (hsub _ hy) ne]; exact hv
        exact ⟨key _ (isSlot_fhA ((J.sr.thT t).2 ht)) (J.vfh t ht).1,
          key _ (isSlot_tmoA ((J.sr.thT t).2 ht)) (J.vfh t ht).2⟩
      utWin := fun u hu q b f e => by
        by_cases h : u = x
        · rw [h, hcx'] at e
          obtain ⟨e1, e2, -, e4⟩ := capability.Cap.Untyped.inj e
          rw [← e1, ← e2]
          exact J.utWin x hx p sb _ (e4 ▸ hcx)
        · rw [kc u hu h] at e
          exact J.utWin u hu q b f e
      devWin := fun u hu => by
        by_cases h : u = x
        · subst h
          refine ⟨fun q b f e => ?_, fun p' sz r m e a v c => by rw [hcx'] at c; cases c⟩
          rw [hcx'] at e
          obtain ⟨e1, e2, -, e4⟩ := capability.Cap.Untyped.inj e
          rw [← e1, ← e2]
          exact (J.devWin u hx).1 p sb _ (e4 ▸ hcx)
        · rw [kc u hu h]
          exact J.devWin u hu
      vcBack := vcBack_keepA J.vcRun.vtcb (fun v hv => footN _ (.vcpu v v hv (Or.inl rfl))) tv J.vcBack
      runBack := runBack_keepA J.vcRun.run
        (fun t ht => footN _ (.tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        (fun v hv => footN _ (.vcpu v _ hv (Or.inr rfl))) J.runBack
      vcSnap := J.vcSnap.keepA (fun v hv o ho h8 => by
        have hH12 : H v = some (.other 12) := armc.vh v hv
        have al := (vcw_notCapWA hH armc.vh J.vcOS hv ho h8).1
        have hrf := hH.fits v _ hH12
        simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] at hrf
        have ev : (wa v o).val = v.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
        refine hw.mem_eq al ?_
        rintro (h | h)
        · exact C.inObj (Or.inr (Or.inr (Or.inr ⟨_, hH12, rfl⟩))) (a := wa v o) (by omega)
            (by simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow]; omega) h
        · exact J.vcOS _ ⟨v, hv, o, ho, h8, rfl⟩ (inOSx _ h))
        (fun v _ y hy => H2.back hy (fun _ _ e => by cases e))
      vcOS := J.vcOS
      userFr := fun y hy q size rights mapped ept asid va hc => by
        obtain ⟨b, pg, hHb, hk, g1, g2⟩ := J.userFr y hy q size rights mapped ept asid va ((same y hy _ rfl).1 hc)
        exact ⟨b, pg, hHb, H2.keep hk (fun _ _ e => by cases e), g1, g2⟩
      frTh := fun y hy q size rights x1 x2 x3 x4 bits hc hb =>
        J.frTh y hy q size rights x1 x2 x3 x4 bits ((same y hy _ rfl).1 hc) hb
      bfSpec := J.bfSpec
      schedValid := by
        have tcbs : ∀ q y, σ2.kheap q = some (.tcb y) → σ.kheap q = some (.tcb y) := by
          intro q y h
          by_cases e : q = cte.1
          · rw [hσ2, e] at h
            have := Option.some.inj ((Function.update_self (β := fun _ => Option KernelObject) _ _ _).symm.trans h)
            cases this
          · rw [hσ2] at h
            exact (Function.update_of_ne e _ _).symm.trans h
        refine J.schedValid.congr rfl rfl rfl rfl rfl rfl
          (fun q y k h => H2.keep h (fun _ _ e => by cases e))
          (fun t y h => ⟨y, H2.keep h (fun _ _ e => by cases e), rfl⟩)
          (fun t y h => ⟨y, tcbs t y h, rfl, rfl⟩)
      vcSym1 := J.vcSym1.keepA J.vcRun tv fun v hv => footN _ (.vcpu v v hv (Or.inl rfl))
      vcSym2 := J.vcSym2.keepA J.vcRun (fun v hv => footN _ (.vcpu v _ hv (Or.inr rfl)))
        (fun t ht => footN _ (.tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      runVcpu := fun t ht h => by
        rw [footN _ (.tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))] at h
        rw [footN _ (.tcb t _ ht (Or.inl rfl))]
        exact J.runVcpu t ht h
      blkQ := by
        have obj : ∀ q o, (∀ sz cn, o ≠ .cnode sz cn) → σ.kheap q = some o → σ2.kheap q = some o := by
          intro q o ne h
          have e : q ≠ cte.1 := fun e => by
            rw [e, hk] at h
            exact ne _ _ (Option.some.inj h).symm
          rw [hσ2]
          exact (Function.update_of_ne e _ _).trans h
        have tcbs : ∀ q y, σ2.kheap q = some (.tcb y) → σ.kheap q = some (.tcb y) := by
          intro q y h
          by_cases e : q = cte.1
          · rw [hσ2, e] at h
            have := Option.some.inj ((Function.update_self (β := fun _ => Option KernelObject) _ _ _).symm.trans h)
            cases this
          · rw [hσ2] at h
            exact (Function.update_of_ne e _ _).symm.trans h
        refine J.blkQ.keepA (fun t ht => ?_) (fun t _ y h => Or.inr ⟨y, tcbs _ _ h, rfl⟩)
          (fun q y h => obj q _ (fun _ _ g => by cases g) h) (fun q y h => obj q _ (fun _ _ g => by cases g) h)
        refine ut_rd_keepA hw hW ?_ (Or.inr (Or.inr (Or.inl (Or.inr ⟨t, ht, Or.inr (Or.inl rfl)⟩))))
        have : Notif.tBlockA t = wa t 3336#u64 := rfl
        rw [this]
        exact fAl t ht _ (by simp) (by simp)
      bufOff := bufOff2
      curVcpuNone := H2.vcur.trans J.curVcpuNone
      domOK := J.domOK.keepS J.sr.toSchedSRN H2.domk hks hcpu (fun b hb hd => hw.mem_eq hb (fun h => by
        rcases h with h | e | e
        · unfold DomW at hd; rcases C.ks with g | g <;> omega
        · rw [e] at hd; exact osd x (le_refl _) (by omega) hd
        · rw [e] at hd
          have v : (wa x 8#u64).val = x.val + (8#u64 : U64).val := by
            rw [wa_valP]; exact Nat.mod_eq_of_lt (by have := hO.fit x hx; have e8 : (8#u64 : U64).val = 8 := rfl; omega)
          have e8 : (8#u64 : U64).val = 8 := rfl
          exact osd _ (by omega) (by omega) hd))
      ipiZero := J.ipiKeepOf hw (fun o ho h => by
        obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
        have nc := C.nodes _ J.sr.sch.cpuCs
        unfold LawfulStore.nodeBase at nc
        have osi : x.val ≤ (L.nodeAt s (L.cpu s) o).val → (L.nodeAt s (L.cpu s) o).val < x.val + 32 → False :=
          fun h1 h2 => J.ipi_capwA ho (Or.inr ⟨⟨x, hx, h1, h2⟩, id⟩)
        rcases h with ⟨g1, g2⟩ | e | e
        · omega
        · have := congrArg UScalar.val e
          exact osi (by omega) (by omega)
        · have v : (wa x 8#u64).val = x.val + (8#u64 : U64).val := by
            rw [wa_valP]; exact Nat.mod_eq_of_lt (by have := hO.fit x hx; have e8 : (8#u64 : U64).val = 8 := rfl; omega)
          have e8 : (8#u64 : U64).val = 8 := rfl
          have := congrArg UScalar.val e
          exact osi (by omega) (by omega))
      ipcSorted := J.ipcSorted.of_q H2.qkeep
      activeReplyScs := J.activeReplyScs.of_q H2.qkeep
      bufVs := by
        rw [hks, hvsP.2]
        exact J.bufVs
      j5 := j5'
      j7 := j72
      vsOk := by
        unfold UtVsOkA
        rw [hks, hvsP.2]
        exact J.vsOk
      bufAl := fun t ht y hk => by
        rcases H2.kh (specPtr t) with e | ⟨r, cs0, cs1, -, e2⟩
        · exact J.bufAl t ht y (e ▸ hk)
        · rw [e2] at hk
          cases hk
      zombieBnd := fun y hy q t n hc => J.zombieBnd y hy q t n (capNU y hy _ (by simp [isUtA]) hc).2
      devUtOff := by
        have old : ∀ u ∈ OS, ∀ q b fi' d, capA st s2 u = .Untyped q b fi' d → ∃ fi0, capA st s u = .Untyped q b fi0 d := by
          intro u hu q b fi' d h
          by_cases e : u = x
          · rw [e, hcx'] at h
            injection h with e1 e2 e3 e4
            subst e1 e2 e4
            exact ⟨i, by rw [e]; exact hcx⟩
          · exact ⟨fi', (capK u hu e).symm.trans h⟩
        refine ⟨fun u hu q b fi' h p' bytes hj => ?_, fun u hu q b fi' h => ?_, fun u hu q b fi' h => ?_,
          fun u hu q b fi' h v hv q' b' fi'' h' => ?_⟩
        · obtain ⟨fi0, g⟩ := old u hu q b fi' true h
          exact J.devUtOff.obj u hu q b fi0 g p' bytes hj
        · obtain ⟨fi0, g⟩ := old u hu q b fi' true h
          have r := J.devUtOff.ks u hu q b fi0 g
          unfold RegionOffNodes LawfulStore.nodeBase at r ⊢
          rw [hks]
          exact r
        · obtain ⟨fi0, g⟩ := old u hu q b fi' true h
          exact J.devUtOff.idle u hu q b fi0 g
        · obtain ⟨fi0, g⟩ := old u hu q b fi' true h
          obtain ⟨fi1, g'⟩ := old v hv q' b' fi'' false h'
          exact J.devUtOff.sep u hu q b fi0 g v hv q' b' fi1 g' }
  have hty : SlotTy st H.tcbs H.omega H.frame H Rq Nt OS s2 := by
    refine P.ty.frame (x := x) (fun y hy ne => ?_) ?_
    · have f := hO.fit y hy
      have hd := hO.disj y hy x hx ne
      have v : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have out : ∀ b : U64, y.val ≤ b.val → b.val < y.val + 32 →
          ¬ ((p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) := by
        rintro b h1 h2 (h | h)
        · rcases hslots y hy with g | g <;> omega
        · have : x.val ≤ b.val ∧ b.val < x.val + 16 := by rcases h with e | e <;> rw [e] <;> omega
          omega
      have k : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s2 (wa y o) = L.mem s (wa y o) := fun o ho h8 =>
        hw.mem_eq (hO.al hy ho h8) (out _ (by rw [v o ho]; omega) (by rw [v o ho]; omega))
      exact ⟨hw.mem_eq (hO.al0 hy) (out _ (le_refl _) (by omega)), k 8#u64 (by simp) (by simp),
        k 16#u64 (by simp) (by simp), k 24#u64 (by simp) (by simp)⟩
    · obtain ⟨h1, h2, h3⟩ := P.ty x hx
      refine ⟨fun c0 hc0 => ?_, by rw [(hl x hx).1]; exact h2, by rw [(hl x hx).2]; exact h3⟩
      have enew : c0 = .Untyped p sb off dev := by
        rw [CapRt.decode_eq] at hc0
        exact (okinj hc0).symm.trans hcx'
      rw [enew]
      refine ⟨⟨⟨fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun _ _ h => ?_⟩, fun _ h => ?_,
        fun _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ h => ?_⟩,
        fun _ _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> cases h
  have P2 : SysPlace st H Z.Cs H.frame Rq Nt OS s2 extra x :=
    { heap := P.heap, os := P.os, win := P.win, ty := hty, core0 := P.core0, ext := P.ext, src := P.src,
      slotw := P.slotw, wu := by rw [hks]; exact P.wu }
  have C2 : UtClrA st Z H s2 p.val (p.val + 2 ^ sb.val) := by
    refine ⟨C.obj, fun c' hc' => ?_, by rw [hks]; exact C.ks⟩
    have := C.nodes c' hc'
    unfold LawfulStore.nodeBase at this ⊢
    rw [hks]; exact this
  refine ⟨σ2, ?_, rec2, sym2, C2, P2, hrun2, hcx', he2, H2, hcdt, hor, hheap2⟩
  exact hmem

set_option maxHeartbeats 4000000 in
/-- **One chunk step of the reset keeps the record** (module docstring). -/
theorem utChunk_stepA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb i off len c x : U64}
    (C : UtClrA st Z H s p.val (p.val + 2 ^ sb.val))
    {Rq Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s extra x)
    (symL : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcx : capA st s x = .Untyped p sb i false)
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x)
    (hslots : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val)
    (hc : Aligned c) (hcv : c.val = p.val + off.val) (hlen : len.val % 8 = 0)
    (hon : off.val + len.val ≤ 2 ^ sb.val) (hil : i.val ≤ off.val + len.val)
    (hheap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ.kheap (specPtr q) = none)
    (hlink : ∀ a' c', σ.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q)
    (horig : ∀ a', σ.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q)
    (hz : ∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
      σ.machineState.underlyingMemory w = 0) :
    ∃ s2 σ2, obj.Slot.set_cap st x (L.zr s c len) (.Untyped p sb off false) = ok s2 ∧
      ((), σ2) ∈ (setCap (Z := Unit) (absCapA (.Untyped p sb off false)) cte σ).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      SymL st H Z.Cs s2 ∧ UtClrA st Z H s2 p.val (p.val + 2 ^ sb.val) ∧
      SysPlace st H Z.Cs H.frame Rq Nt OS s2 extra x ∧ Runnable (L.mem s2 (stA (L.curW s2))) ∧
      capA st s2 x = .Untyped p sb off false ∧ cdt.ensure_no_children st s2 x = ok (.Ok ()) ∧
      UtCnStepA σ σ2 ∧ σ2.cdt = σ.cdt ∧ σ2.isOriginalCap = σ.isOriginalCap ∧
      (∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ2.kheap (specPtr q) = none) := by
  have hH := J.sys.ent.heap
  have hO := J.sys.ent.os
  have hx : x ∈ OS := P.src
  have hMdb := J.sys.sysl.sys.stz.1.1
  have hRev := J.sys.sysl.sys.stz.1.2.1
  have hV := J.sys.sysl.sys.stz.1.2.2.1
  have hUZ := J.sys.sysl.sys.stz.1.2.2.2.1
  obtain ⟨hpal, h47, -⟩ := J.sys.sysl.sys.ur.utv hMdb hx hcx
  have hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have hoffle : off.val ≤ 2 ^ sb.val := by omega
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have eO : OffR p.val (p.val + 2 ^ sb.val) OS = OS :=
    Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, hslots y h⟩⟩
  have hstep := W7.R.ST.rst_clrset (st := st) (Sg := H.frame) (OS := OS) (x := x) (p := p) (sb := sb) (i := i)
    (off := off) (c := c) (n := len) hH hO hV (by rw [eO]; exact hx) (RstF.refl (st := st) s) hcx
    (by rw [eO]; exact hUZ) hc hcv hlen hon hil hfit
  obtain ⟨s2, hset, hf, hcx', hUZ'⟩ := spec_exists_dut hstep
  rw [eO] at hf hUZ'
  obtain ⟨hks, hcpu, kc, hl⟩ := hf
  have hw1 : WritesIn st s (L.zr s c len) (fun b => c.val ≤ b.val ∧ b.val < c.val + len.val) :=
    writesIn_zr' hc hlen (by omega)
  have hEnc : CapRt.EncWf (.Untyped p sb off false) := by
    have w := CapRt.decodeF_encWf (L.mem s x).bv (L.mem s (wa x 8#u64)).bv
    have e' : CapRt.decodeF (L.mem s x).bv (L.mem s (wa x 8#u64)).bv = .Untyped p sb i false := hcx
    rw [e'] at w; exact w
  have hw : WritesIn st s s2 (fun b => (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ b = x ∨ b = wa x 8#u64) := by
    obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
    have es2 : s2 = L.wr (L.wr (L.zr s c len) x w0) (wa x 8#u64) w1 := okinj (hset.symm.trans (set_cap_eq hen))
    refine ⟨hks, hcpu, fun b hb hn => ?_⟩
    have a0x := hO.al0 hx
    have a8x := hO.al hx (k := 8#u64) (by simp) (by simp)
    rw [es2, L.mem_wr_ne a8x hb (fun e => hn (Or.inr (Or.inr (UScalar.eq_of_val_eq e.symm)))),
      L.mem_wr_ne a0x hb (fun e => hn (Or.inr (Or.inl (UScalar.eq_of_val_eq e.symm))))]
    exact hw1.mem_eq hb fun h => hn (Or.inl (by omega))
  have hcpuCs : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have hcurH : H (L.curW s) ≠ none := by
    have : L.curW s ∈ H.tcbs := by rw [J.tcbs]; exact J.sr.curT
    rw [show H (L.curW s) = some .tcb from this]; simp
  have hcscH : H (L.cscW s) ≠ none := by
    have : L.cscW s ∈ H.scs := by rw [J.scs]; exact J.j.1.cscC _ hcpuCs
    obtain ⟨z, hz'⟩ := this
    rw [hz']; simp
  have hclrH : ∀ q k, H q = some k → ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := by
    intro q k h hR
    have g := C.obj q _ (Or.inr (Or.inr (Or.inr ⟨k, h, rfl⟩)))
    unfold RegionD MeetsR at hR
    rw [h] at hR
    simp only [Option.elim] at hR
    omega
  have hr : obj.Slot.revocable st x s = ok true := hRev x hx (by rw [hcx]; rfl)
  have hndA : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x := fun G par h y =>
    cdt.ensure_no_children.noDesc hO h hx hcx hr he y
  have hsl := utFr_syslA (s' := s2) (i := off) P J.sys.ent.bxi.blk J.sys.sysl symL J.sys.sysl.ly.h0 hclrH hslots
    hcurH hcscH hrun hcx hndA hw kc hcx' hoffle hUZ'
  obtain ⟨σ2, h⟩ := utChunk_coreA J C P hrun hcx he cte hq hth hxc hslots hcv hon hheap hlink horig hz
    (L.zr s c len) s2 hw1 hset hks hcpu kc hl hcx' hsl
  exact ⟨s2, σ2, hset, h⟩

end

end

end Fl4ProofsA64.P3
