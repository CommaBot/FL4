/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 1): **the reply's removal as a liveness-monotone step**, for the
Reply cap invocation (`ipc.do_reply_transfer`).

* **`SysL.dfMDOr`**: MdbDfM's `SysL.dfMDO` with the exempt object named only off the idle area (`LiveNamed` asks no
  more of it).
* **`ipc.reply_remove.rp`**: `reply_remove r i` of the reply's caller `i` (blocked on the reply) is a `DMD 0` step
  with `BlkOK`: every object whose liveness words it writes is live before (MdbLiveP's `fin_reply.lvm` argument: the
  reply, its caller, the stack head's SC and, when it donates, that SC's old thread and the debug-list members),
  `SymL` / `ValidReplies` as MdbLiveR's `fin_reply.lv` / `fin_reply.don`, the idle thread's SC word by
  QueueFinCur's `reply_remove.curR`, `RunVcpuInv` by QueueFinRvReply's `reply_remove.rvi`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the step's start (as `reply_remove.rvi`).
-/
import Fl4ProofsA64.P1.S1aCYieldTo
import Fl4ProofsA64.P1.MdbLiveP
import Fl4ProofsA64.P1.QueueFinRvReply
import Fl4ProofsA64.P1.QueueScKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 1000000 in
/-- **`SysL.dfMDO` with the exempt object named off the idle area only** (module docstring). -/
theorem SysL.dfMDOr {Xq : Set U64} {p : U64} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hSA : ScApart H.scs H.scBits OS)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (B : SysL st H Cs OS ia ie s) (d : DMD st H Cs p s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  have h := hB
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have k : OSKeep st OS s s' :=
    OSKeep.of_kwd7 hO q hSg.sub hSA (fun _ he => he) (K8.FootD.to7 d.w)
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) hH hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (hw.elim kw8_hw dbgw_hw) y0 hy0 p b i hc) u,
      CoverA.keepO hC k d.w.1⟩, ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  refine ⟨⟨sys', LiveNamed.transfer B.ln (fun q k' hq hl hni => ?_) (NamesKept.keepO k), d.vr,
    B.ly.of_ub d.w.1 d.idle d.isc u, B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv d.idle d.isc,
    B.sc.keepO k, CtOff.ks d.w.1 (CapInv.keepO B.ct k), FrOff.ks d.w.1 (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, B.ipc.keep (IbK.of_footDX h d.w)⟩, d.sym⟩
  by_cases e : q = p
  · subst e
    obtain ⟨x, hx, hn⟩ := hp k' hq hni
    exact Or.inr ⟨x, hx, by rw [k.capA hx]; exact hn⟩
  · exact Or.inl ⟨hq, d.lv q e hl⟩

/-- A `DMD p` step whose `p` is live before is a `DMD p'` step. -/
theorem DMD.relabel {p p' : U64} {s s' : S} (d : DMD st H Cs p s s') (hp : LiveQ st H Cs s p) :
    DMD st H Cs p' s s' :=
  ⟨d.w, fun q _ hl => by
    by_cases e : q = p
    · subst e; exact hp
    · exact d.lv q e hl, d.idle, d.isc, d.vr, d.sym⟩

set_option maxHeartbeats 4000000 in
/-- **`reply_remove r i`** of the reply's blocked caller is a `DMD 0` step with `BlkOK` (module docstring). -/
theorem ipc.reply_remove.rp (hA : P0.ArchTotal ar) {s : S} (a : A) (r i : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hRV : RunVcpuInv st H.tcbs s) (hr : r ∈ H.replies)
    (hiT : i ∈ H.tcbs) (hri : L.mem s (rTcbA r) = i) (hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY) :
    ipc.reply_remove st ar s a r i ⦃ s' _ => (BK s') ∧ DMD st H Cs 0#u64 s s' ∧
      L.mem s' (stA i) = sched.TS_INACTIVE ∧ (L.mem s' (scA i) ≠ 0#u64 → L.mem s' (scA i) ∈ Ac) ∧
      RunVcpuInv st H.tcbs s' ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hRI := hX.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hr0 : r ≠ 0#u64 := ne0_of_heap h0 hr
  have hiI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have hine : i ≠ L.idleW s := fun e => h.2.1.idleNB (by rw [← e, hbor]; exact Or.inr rfl)
  have hi0 : i ≠ 0#u64 := ne0_of_heap h0 hiT
  have hrL : LiveQ st H Cs s r := LiveQ.reply hr (by rw [hri]; exact hi0)
  -- the objects live before
  have eD : ∀ q, DbgIT st H.tcbs Cs s q → q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q hq => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hqT : q ∈ H.tcbs := by
      rcases hq with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · have := hz.dn y hy; rw [e] at this; exact this.resolve_left q0
      · have := hz.dp y hy; rw [e] at this; exact this.resolve_left q0
      · have := hz.dh c hc; rw [e] at this; exact this.resolve_left q0
    exact Or.inr (Or.inr (LiveQ.tcb hqT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))
  have eH : ∀ q, q = L.mem s (rNextA r) &&& ~~~1#u64 → headBit (L.mem s (rNextA r)) = true →
      q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q e hb => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hn0 : L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 := by rw [← e]; exact q0
    have hnS := (hRI.next r hr hn0).1 hb
    have hh := hRI.head r hr hb hn0
    rw [← e] at hnS hh
    exact Or.inr (Or.inr (LiveQ.sc hnS (Or.inr (Or.inl (by rw [hh]; exact hr0)))))
  have eB : ∀ c ∈ H.scs, ∀ q, q = L.mem s (scTcbA c) → q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun c hc q e => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hc0 : c ≠ 0#u64 := by obtain ⟨z, hz'⟩ := hc; exact ne0_of_heap h0 hz'
    have ht0 : L.mem s (scTcbA c) ≠ 0#u64 := by rw [← e]; exact q0
    have hT := hX.2.2.yt.1 c hc ht0
    have b := hX.2.2.tsc c hc hc0 ht0
    rw [← e] at hT b
    exact Or.inr (Or.inr (LiveQ.tcb hT (Or.inr (Or.inl (by rw [b]; exact hc0)))))
  have hiE : ∀ q, q = i → q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q e => by
    subst e
    exact Or.inr (Or.inr (LiveQ.tcb hiT (Or.inl fun e => inactive_ne.1 (e.symm.trans hbor))))
  have rem : ∀ s1 : S, K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s1 →
      LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s1 →
      NzX st H Cs (fun q => q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s1 := fun s1 fd Kk => by
    have ek := ep_kept_kwd h fd
    refine NzX.ofLvK Kk (fun e he _ hs => ?_) (fun n hn _ hs => ?_)
    · unfold LawfulStore.epState at hs ⊢; rwa [ek e (Or.inl he)] at hs
    · unfold LawfulStore.epState at hs ⊢; rwa [ek n (Or.inr hn)] at hs
  -- the common close
  have fin : ∀ s1 : S, (BK s1) → K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s1 →
      L.idleW s1 = L.idleW s → SymL st H Cs s1 → ValidReplies st H s1 →
      NzX st H Cs (fun q => q = r ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s1 →
      (L.mem s1 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ∨ L.mem s1 (scA (L.idleW s)) = 0#u64) →
      DMD st H Cs 0#u64 s s1 := fun s1 b1 fd ei Y1 V1 M c1 =>
    DMD.relabel ⟨footD_es fd, LvM.ofNzXL M Y Y1 hz h0, ei, idleSc_of_or ei c1 b1.2.1.idle, V1, Y1⟩ hrL
  by_cases hnd : headBit (L.mem s (rNextA r)) = true → L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 →
      L.mem s (scA i) ≠ 0#u64
  · refine WP.spec_mono (WP.spec_and (WP.spec_and (ipc.reply_remove.lv C a r i hr hiT hRI.toReplyInv0 hnd)
        (ipc.reply_remove.rvi (Es := ∅) hA s a r i h hr hiT hri hbor hRV))
      (WP.spec_and (K8.ipc.reply_remove.blk (Es := ∅) hA s a r i h hr hiT hri hbor hRV)
        (ipc.reply_remove.curR hA s a r i _ h hr hiT hri hbor hiI hine
          (hRV.zero hiT fun e => not_runnable_reply (by rw [← hbor, e]; exact Or.inr (Or.inr rfl)))))) ?_
    rintro ⟨s1, a1⟩ ⟨⟨⟨f, V⟩, ⟨-, -, -, -, -, rv1⟩⟩, ⟨b1, st1, fd, ac1, ei1⟩, c1⟩
    have f' : LvF st H.tcbs Cs H.replies H.scs H.ntfns FinRpX s s1 :=
      f.mono ⟨fun _ _ h => h.2, fun _ _ h => h.2.2, fun _ _ h => h, fun _ _ _ => trivial⟩
    have Y1 : SymL st H Cs s1 := ⟨Y.dbg.lv hz f' fun y j hj => by
        have : j = 3328 := hj
        refine ⟨?_, ?_, ?_⟩ <;> omega,
      Y.yld.lv hX.2.2.yt f' (fun y j hj => by have : j = 3328 := hj; omega)
        fun c j hj => by have : j = 32 := hj; omega⟩
    have V1 : ValidReplies st H s1 := VR.rem hRI h0 hr hiT hri f V
    refine ⟨b1, fin s1 b1 fd ei1 Y1 V1 (rem s1 fd (LvK.ofLv f (fun y k hk => hiE y hk.1)
      (fun c k hk => eH c hk.2.1 hk.1) (fun _ _ hk => (hk : False).elim) fun q hk => ?_)) c1.2.2.1, st1, ac1, rv1⟩
    rcases hk with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, e⟩
    · exact Or.inl e
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · obtain ⟨hb', hn0, hsc⟩ : headBit (L.mem s (rNextA r)) = true ∧ L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 ∧
        L.mem s (scA i) = 0#u64 := by
      by_contra hc
      exact hnd fun a1 a2 => Classical.byContradiction fun a3 => hc ⟨a1, a2, not_not.1 a3⟩
    have hnS : L.mem s (rNextA r) &&& ~~~1#u64 ∈ H.scs := (hRI.next r hr hn0).1 hb'
    have P : DonP st H.tcbs Cs H.omega H.frame H (L.mem s (rNextA r) &&& ~~~1#u64) i s :=
      ⟨h.1, h.2.2.2.2, hX.2.2.yt.1 _ hnS, hX.2.2.core _ hnS,
        hRV.zero hiT (fun hv' => runnable_ne_reply (Or.inr (Or.inr hv')) hbor), Y.dbg, hz⟩
    refine WP.spec_mono (WP.spec_and (WP.spec_and (ipc.reply_remove.don C hA a r i hr hiT hRI.toReplyInv0 hb' hn0 hsc P)
        (ipc.reply_remove.rvi (Es := ∅) hA s a r i h hr hiT hri hbor hRV))
      (WP.spec_and (K8.ipc.reply_remove.blk (Es := ∅) hA s a r i h hr hiT hri hbor hRV)
        (ipc.reply_remove.curR hA s a r i _ h hr hiT hri hbor hiI hine
          (hRV.zero hiT fun e => not_runnable_reply (by rw [← hbor, e]; exact Or.inr (Or.inr rfl)))))) ?_
    rintro ⟨s1, a1⟩ ⟨⟨⟨Kr, V, D', -, k, Kk⟩, ⟨-, -, -, -, -, rv1⟩⟩, ⟨b1, st1, fd, ac1, ei1⟩, c1⟩
    have Y1 : SymL st H Cs s1 := ⟨D', YieldS.yk Y.yld hX.2.2.yt k⟩
    have V1 : ValidReplies st H s1 := VR.remK hRI h0 hr hiT hri Kr V
    refine ⟨b1, fin s1 b1 fd ei1 Y1 V1 (rem s1 fd (Kk.mono fun q hq => ?_)) c1.2.2.1, st1, ac1, rv1⟩
    rcases hq with e | e | e | e | e
    · exact Or.inl e
    · exact hiE q e
    · exact eH q e hb'
    · exact eB _ hnS q e
    · exact eD q e

end Fl4ProofsA64.P1.W7.R.ST
