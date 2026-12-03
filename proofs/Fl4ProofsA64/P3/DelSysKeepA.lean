/-
P3 (AArch64, delete hooks W1): **`SysL` across a `DFB` step without the symmetry record.** A64 P1's
`SysL.dfTX` (MdbLiveX) proves `SysL ∧ SymL` and takes `SymL` only for the second half; the deletion loop's record
carries no `SymL`, so the `SysL` half is restated here (proof copied, same hypotheses minus `SymL`).
**`SysL.ptW_noSymA`** is MdbVsMapA's `PtW.sysK` for it. No named premise; new module.
-/
import Fl4ProofsA64.P1.MdbVsMapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

set_option maxHeartbeats 1000000 in
theorem SysL.dfTX_noSymA {Xq : Set U64} {Ac : Set U64} {Ko : Set Nat} {Bw : U64 → Prop} {s s' : S} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS)
    (hB : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hrun : Runnable (L.mem s (stA (L.curW s))) ∨ LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (hKo : ∀ o : U64, o.val ∈ Ko → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (hBw : ∀ b, Bw b → (b ∈ H.omega ∧ b ∉ H.frame) ∨ ∃ y ∈ H.tcbs, b = wa y 3512#u64)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (d : DFB st H Cs (L.curW s) Ko Bw s s')
    (hI : IpcAl st H s') :
    SysL st H Cs OS ia ie s' := by
  have h := hB
  obtain ⟨Q, R, q⟩ := h.1
  have hSg := h.2.2.2.2
  have hX := h.2.2.1
  -- every `OS` word kept
  have k : OSKeep st OS s s' := OSKeep.of_in hO d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, ho, hl, -, e⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact hKo o ho hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact hBo x hx b h1 h2 hw
  -- `SysZ`
  obtain ⟨⟨⟨hS, hR, hV, hZ, hC⟩, hz, hK⟩, hfr, hcz, hur⟩ := B.sys
  have u := UBm.keepO k
  have hoff := HW.off (Vc := ∅) (Ub := ∅) hH hV hK q
    (fun b hb => by obtain ⟨v, hv, -⟩ := hb; exact absurd hv (Set.notMem_empty v))
    (fun b hb => absurd hb (Set.notMem_empty b))
  have sys' : SysZ st H Cs OS s' := ⟨⟨⟨MdbST.keepO hO hS k, UtRev.keep hR k, ValidUntypedA.keepO hV k,
      UtZeroA.writes hZ d.w (fun y0 hy0 p b i hc w hw => hoff w (hw.elim DfW.hw fun hw =>
        (hBw w hw).elim (fun h => hw_omega h.1) fun ⟨y, hy, e⟩ => Or.inl ⟨y, hy, 3512#u64, by simp, e⟩)
        y0 hy0 p b i hc) u, CoverA.keepO hC k d.w.1⟩,
      ZombiesFinal.recap hz fun _ hy => Or.inl (k.capA hy), KsOffA.of_ub hK d.w.1 u⟩,
    FrameOK.keepO hfr k, CoverZ.keepO hcz k d.w.1, UtRV.keepO hur k⟩
  -- the liveness words
  have he : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
    ep_keptX h d.w fun b _ hb => by
      rcases hb with ((⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, -⟩ | ⟨e, he, -⟩) |
        ⟨o, -, hl, h8, rfl⟩) | hw
      · exact Or.inr (Or.inl ⟨y, hy, K, hK, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩))
      · exact Or.inl (hSg.sub b hb)
      · exact absurd hc (Set.notMem_empty c)
      · exact absurd he (Set.notMem_empty e)
      · exact Or.inl (hSg.ksΩ o (by omega) h8)
      · exact (hBw b hw).elim (fun h => Or.inl h.1) fun ⟨y, hy, e⟩ =>
          Or.inr (Or.inl ⟨y, hy, 3512#u64, by simp, e⟩)
  have g : LiveAg st H Cs s s' :=
    hrun.elim (fun hr => LiveAg.ofLvC d.lv he (runnable_ne_inactive hr)) fun l => LiveAg.ofLv l he
  have bk : BorK st H.tcbs s s' := hrun.elim (fun hr => BorK.of_eq _ (runnable_ne_reply hr) fun t ht htc => by
    rw [stA_eq]
    exact d.lv.t t ht 3328#u64 (by unfold LvO; simp) fun hx => htc (show t = L.curW s ∧ _ from hx).1)
    fun l => BorK.of_lv l fun _ _ h => h.elim
  have hz' : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  refine ⟨sys', B.ln.ag g (NamesKept.keepO k), B.vr.ag g hX.2.1 bk, B.ly.of_ub g.ksb g.idle (g.idleSc q.idleT) u,
    B.cn.keepO k,
    fun x hx hb => by rw [k.capA hx]; exact B.bh x hx hb, (B.ci.keepO k).idleMv g.idle (g.idleSc q.idleT),
    B.sc.keepO k, CtOff.ks g.ksb (CapInv.keepO B.ct k), FrOff.ks g.ksb (CapInv.keepO B.fo k),
    fun x hx hb => by rw [k.capA hx]; exact B.ep x hx hb, hI⟩

/-- **`SysL` and every `OS` word across a `PtW Pt` write step, without `SymL`.** -/
theorem SysL.ptW_noSymA {Pt : Set U64} {Vc' Ub' : Set U64} {s s' : S} {Ac0 : Set U64} (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt)
    (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac0 s)
    (w : WritesIn st s s' (PtW Pt)) : SysL st H Cs OS ia ie s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := hB.1
  have hBw : ∀ b, PtW Pt b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb =>
    ⟨hvr.om b (Or.inl hb), hvr.sg b (Or.inl hb)⟩
  have C := LvC.of_blk hB
  have d : DFB st H Cs (L.curW s) ∅ (PtW Pt) s s' := DFB.ofBw C w hBw
  have hS := SysL.dfTX_noSymA hH hO hB.bxi.blk (Or.inr (LvF.ofCwN C w fun b _ hb => Or.inl (Or.inr (hBw b hb))))
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b h => Or.inl (hBw b h))
    (fun x hx b h1 h2 hv => hvr.os b (Or.inl hv) ⟨x, hx, h1, h2⟩) B d
    (B.ipc.keep (IbK.of_w q.tcbs w fun y hy hb => ib_out q hy (q.omega _ (hBw _ hb).1) rfl))
  exact ⟨hS, OSKeep.of_in hO w fun x hx b _ h1 h2 hF => hvr.os b (Or.inl hF) ⟨x, hx, h1, h2⟩⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
