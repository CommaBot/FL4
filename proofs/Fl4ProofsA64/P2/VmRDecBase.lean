/-
# P2 (AArch64): the declines' moving tools for the VM ReplyRecv local path (P2-A64S)

The pieces of x86_64 `P2/AccessVmDec.lean` that the VM ReplyRecv declines (x86_64 `P2/AccessVmRRD.lean`) use and
that do not name the VM-fault path, over AArch64's extraction and the generated `P2/AccessIoAlt.lean` (`Ag`,
`cst`, `upd_eq`):

* `vm_here_guard`: `schedulable_here t` on a store answering as `st`, `t`'s words after `AFFINITY` only when `t`
  is homed here (AArch64's `fastpath.schedulable_here.guard` / `guard_far`);
* `ro_congr`: a read-only computation answers the same at two `Ag` states;
* `vm_ag_upd`: `update_timestamp` keeps `Ag` (and the Arch state);
* `vm_epP`: an endpoint of P1's heap is placed; `vm_nd_ne`: one domain;
* `VmBase.dsNd`: a declined run's words (`RrDS`) are aligned and decide no owner (`OwnMap.DecW`), so their writes
  are `StepOK` (`OwnMap.stepOK_nondec`; x86_64's `VmBase.dsSafe` / `stepOK_safe` over `IoLayA`).

No premises.
-/
import Fl4ProofsA64.P2.AccessIoAlt
import Fl4ProofsA64.P2.VmRBaseW
import Fl4ProofsA64.P2.MoveOwn
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {T Cs : Set U64} {H : Heap}

/-- **`schedulable_here t`, `t`'s words after `AFFINITY` only when `t` is homed here.** -/
theorem vm_here_guard (s : S) (t : obj.Tcb)
    (hct : R (ctA (L := L) s)) (htm : R (tmA (L := L) s)) (hrh : R (rhA (L := L) s))
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (hdt : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hcd : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haf : R (affA t))
    (hrest : L.mem s (affA t) = L.cpu s →
      R (core.num.U64.wrapping_add t 3432#u64) ∧ R (scA t) ∧ R (inqA t)) :
    fastpath.schedulable_here gS s t = fastpath.schedulable_here st s t := by
  by_cases ha : L.mem s (affA t) = L.cpu s
  · obtain ⟨h1, h2, h3⟩ := hrest ha
    exact fastpath.schedulable_here.guard (gS := gS) s t hct htm hrh htd hrs hdt hcd haf h1 h2 h3
  · exact fastpath.schedulable_here.guard_far (gS := gS) s t hct htm hrh htd hrs hdt haf ha

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64} {H : Heap}

/-- A read-only computation answers the same at two states equal on `R`, given it reads `R` only at
both (its guard lemma at each state). -/
theorem ro_congr {α : Type} {R : U64 → Prop} {x y : S} (h : Ag st R x y) (F : machine.Store S → S → Result α)
    (hF : ∀ z, F (PathObl.guard st R (fun _ => True)) z = F (cst (S := S) (fun a => (PathObl.guard st R (fun _ => True)).read z a)
      (fun a => (PathObl.guard st R (fun _ => True)).read_pair z a) (st.ks_base z) (st.cur_cpu z)) x)
    (gx : F (PathObl.guard st R (fun _ => True)) x = F st x) (gy : F (PathObl.guard st R (fun _ => True)) y = F st y) :
    F st y = F st x := by
  rw [← gx, ← gy, hF y, hF x, ag_cst h]

/-- **`update_timestamp` keeps `Ag`.** -/
theorem vm_ag_upd {A : Type} {ar : machine.Arch A} {R : U64 → Prop} {x y x1 y1 : S} {a a1 a1' : A}
    (hR : ∀ b, R b → Aligned b) (G : Ag st R x y) (rT : R (ctA (L := L) x)) (rN : R (cnA (L := L) x))
    (eu : sched.update_timestamp st ar x a = ok (x1, a1)) (eu' : sched.update_timestamp st ar y a = ok (y1, a1')) :
    a1' = a1 ∧ Ag st R x1 y1 := by
  obtain ⟨now, hn, e1⟩ := upd_eq eu
  obtain ⟨now', hn', e2⟩ := upd_eq eu'
  rw [hn] at hn'
  have en : now' = now := (Prod.mk.inj (ok_inj_ff hn')).1.symm
  have ea : a1' = a1 := (Prod.mk.inj (ok_inj_ff hn')).2.symm
  have eT : ctA (L := L) y = ctA (L := L) x := G.node _
  have eN : cnA (L := L) y = cnA (L := L) x := G.node _
  rw [en, eT, eN] at e2
  have G2 := G.wr hR (a := ctA (L := L) x) (v := now) (hR _ rT)
  rw [G2.m _ rN, G.m _ rT] at e2
  refine ⟨ea, ?_⟩
  rw [e1, e2]
  exact G2.wr hR (hR _ rN)

/-- An endpoint of P1's heap is placed. -/
theorem vm_epP {Ω Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {s1 : S} {ptr : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s1) (hpH : H ptr = some .ep) : EpPlaced T ptr := by
  obtain ⟨⟨Q, R, hSQ⟩, -, -, -, -⟩ := hI
  obtain ⟨E, EQ, hW⟩ := hSQ.eps
  obtain ⟨w1, -, -, -, -, w6⟩ := hW
  exact (w1 ptr ((w6.2.2.1 ptr).2 (Or.inl hpH))).1

theorem vm_nd_ne : ¬ (layout.NUM_DOMAINS != 1#u64) = true := by
  simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]

/-- **A declined VM ReplyRecv run's words are aligned and decide no owner**: the current thread's `FAULT_IP`
(TCB offset 528) and this core's `CUR_TIME` / `CONSUMED`. -/
theorem VmBase.dsNd {K : OwnMap.KLayout} {Ω Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {s : S}
    (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) (hK : OwnMap.RegionOK K) {b : U64} (hb : RrDS (st := st) s b) :
    Aligned b ∧ ¬ OwnMap.DecW K b := by
  rcases hb with rfl | rfl | rfl
  · obtain ⟨k, hk, e⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hk' : k.val = 528 := by rw [hk]; simp [layout.reg.FAULT_IP]
    have ht := P.hT _ P.cT
    have ev : (OwnMap.fld (L.curW s) k).val - (L.curW s).val = k.val := by
      unfold OwnMap.fld; rw [tcb_wadd_val P.tA (by omega)]; omega
    have hr : OwnMap.region K (OwnMap.fld (L.curW s) k) = .tcb (L.curW s) := P.lay.tcbw _ ht k (by omega) (by omega)
    rw [e]
    refine ⟨field_aligned P.tA (by omega) (by omega), OwnMap.nondec_of_region hK (Or.inl ⟨_, hr, ?_⟩)⟩
    have ev' : (core.num.U64.wrapping_add (L.curW s) k).val - (L.curW s).val = k.val := ev
    rw [ev']; omega
  · refine ⟨nodeAt_aligned P.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]),
      OwnMap.nondec_of_region hK (Or.inr (Or.inl ⟨_, P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME]))⟩))⟩
  · refine ⟨nodeAt_aligned P.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]),
      OwnMap.nondec_of_region hK (Or.inr (Or.inl ⟨_, P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED]))⟩))⟩

end

end Fl4ProofsA64.P2.PathObl
