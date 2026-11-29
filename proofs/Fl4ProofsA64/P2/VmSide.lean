/-
# P2 (AArch64): the VM-fault local path's side conditions, `PathSide` (#110, Part A step 4)

* `rdHead_agr`, **`VmRd.alt`**: `VmRd`'s words move to a state equal on them (and grow with the set);
  **`vm_rdAlt`**: `VmRd` for the entry's read set at an alternative's post-`update_timestamp` state;
* **`vm_read_aligned`**: `PathSide.read_aligned` — from an alternative of an entry state, the run reads only
  aligned words. A declining entry: the alternative declines too (`vm_dec_alt`), and `vm_local_dec_gs` runs
  it on `guard st Aligned True` (`VmRd` moved to the alternative's post-`update_timestamp` state; every
  `T` thread's `REPLY_OBJ` / `IN_QUEUES` is an aligned TCB word). An accepting entry: its guarded run on
  `VmRS` / `VmWS` (`hacc`, `PathObl.acc`, Part B) reads only `VmRS` words, and `interp_agr` replays it
  from the alternative with the same accesses;
* **`vm_pathSide`**: `PathSide` for `syscall.handle_vm_fault_local` (`rs_aligned` / `ko_aligned` from
  `P2/VmPre.lean`).

Premises: `VmPre`'s; hypotheses `MasksWr` [P], `RegionOK` / `UserOK` / `VmLayA` [J], a total Arch instance,
and
* `hacc` [W]: `PathObl.acc` of the path (accepted runs on `guard st (VmRS s) (VmWS s)`), Part B's `vm_acc`;
* `huf` [J]: `PathSide.user_free` (as x86_64 `vm_pathSide`'s `huf`): a user-word write keeps `VmPre`,
  `Locks` and the sets.
-/
import Fl4ProofsA64.P2.VmDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld RegionOK GateField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

theorem rdHead_agr {R R' : U64 → Prop} {X X' : S} {c : U64} (G : Agr st R X X') (hRR : ∀ b, R b → R' b)
    (h : RdHead (L := L) R X c) : RdHead (L := L) R' X' c := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : L.rhead X' c = L.rhead X c := by unfold LawfulStore.rhead; exact G.mem _ h1
  unfold RdHead
  rw [e]
  exact ⟨hRR _ h1, hRR _ h2, hRR _ h3⟩

/-- **`VmRd` at a state equal on its words**, for a larger set. -/
theorem VmRd.alt {R R' : U64 → Prop} {X X' : S} (D : VmRd (st := st) R T X) (G : Agr st R X X')
    (hRR : ∀ b, R b → R' b) : VmRd (st := st) R' T X' := by
  have nodeEq : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X' (L.nodeAt X' (L.cpu X') o) = L.mem X (L.nodeAt X (L.cpu X) o) := fun o ho h8 => by
    rw [G.node]; exact G.mem _ (D.nd o ho h8)
  have ecur : L.curW X' = L.curW X :=
    nodeEq _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have ecsc : L.cscW X' = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact nodeEq _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have ecap : ∀ sl, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
      obj.Slot.cap st sl X' = obj.Slot.cap st sl X := fun sl hsl => by
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, G.mem _ (D.fh sl hsl).1, G.mem _ (D.fh sl hsl).2]
  refine
    { nd := fun o ho h8 => by rw [G.node]; exact hRR _ (D.nd o ho h8)
      ks := fun o ho h8 => by rw [G.ksb]; exact hRR _ (D.ks o ho h8)
      fh := fun sl hsl => by
        rw [ecur] at hsl; exact ⟨hRR _ (D.fh sl hsl).1, hRR _ (D.fh sl hsl).2⟩
      ep := fun sl ptr badge x y g gr hsl hcap => by
        rw [ecur] at hsl; rw [ecap sl hsl] at hcap
        obtain ⟨h1, h2, h3⟩ := D.ep sl ptr badge x y g gr hsl hcap
        refine ⟨hRR _ h1, hRR _ h2, fun hst => ?_⟩
        have e1 : L.epState X' ptr = L.epState X ptr := by unfold LawfulStore.epState; rw [G.mem _ h1]
        rw [G.mem _ h2]; exact h3 (e1 ▸ hst)
      gate := fun d hd off h1 h2 h8 hg => hRR _ (D.gate d hd off h1 h2 h8 hg)
      home := fun d hd haff off h1 h2 h8 hg htm hG => by
        have ra := D.gate d hd 3520#u64 (by simp) (by simp) (by simp) (by simp [GateField])
        have e : L.mem X' (affA d) = L.mem X (affA d) := G.mem _ ra
        rw [e, G.cpu] at haff
        exact hRR _ (D.home d hd haff off h1 h2 h8 hg htm hG)
      td := fun h0 => by
        have e : L.mem X' (tmA (L := L) X') = L.mem X (tmA (L := L) X) :=
          nodeEq _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        rw [e] at h0 ⊢; exact hRR _ (D.td h0)
      rs := fun h0 => by
        have e : L.mem X' (rhA (L := L) X') = L.mem X (rhA (L := L) X) :=
          nodeEq _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        rw [e] at h0 ⊢
        obtain ⟨h1, h2⟩ := D.rs h0
        rw [G.mem _ h1]
        exact ⟨hRR _ h1, rdHead_agr G hRR h2⟩
      suf := by rw [ecsc]; exact rdHead_agr G hRR D.suf }

/-- **`VmRd` at an alternative's post-`update_timestamp` state**, for the entry state's read set (`vm_rdOf` at the
entry, moved by `agr_ut`). -/
theorem vm_rdAlt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) {s s' : S}
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (G : Agr st (VmRS (st := st) K Locks s) s s')
    {a a1 : A} {X1 : S} (eu : sched.update_timestamp st ar s' a = ok (X1, a1)) :
    VmRd (st := st) (VmRS (st := st) K Locks s) T X1 := by
  have hRa : ∀ b, VmRS (st := st) K Locks s b → Aligned b := fun _ hb => hb.1
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [G.cpu]; exact np_of_ksb P.np G.ksb
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu0 := update_timestamp_ok ar P.np hn
  rw [update_timestamp_ok ar hN' hn] at eu
  have ex : X1 = utW (L := L) s' n := (Prod.mk.inj (ok_inj_ff eu)).1.symm
  subst ex
  have G1 := agr_ut hmk hRa G (P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) n
  exact (vm_rdOf hA P eu0).alt G1 (fun b hb => hb)

/-- **`PathSide.read_aligned`** for the VM-fault local path. -/
theorem vm_read_aligned (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K)
    (m0 : U64 → U64) (addr code : U64)
    (hacc : ∀ s a r, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      syscall.handle_vm_fault_local st ar s a addr code = ok r → r.1 = true →
      syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s a
        addr code = ok r) :
    ∀ s s' a r, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' →
      syscall.handle_vm_fault_local st ar s' a addr code = ok r →
      syscall.handle_vm_fault_local (guard st (fun b => Aligned b) (fun _ => True)) ar s' a addr code = ok r := by
  intro s s' a r P Al h'
  have hRa : ∀ b, VmRS (st := st) K Locks s b → Aligned b := fun _ hb => hb.1
  have G : Agr st (VmRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  have hp : ∀ (m : machine.Store S) (x : S), syscall.handle_vm_fault_local m ar x a addr code =
      interp m ar (R.syscall.handle_vm_fault_local addr code) x a :=
    fun m x => congrFun (congrFun (vm_isProg S addr code A ar m) x) a
  obtain ⟨r0, h0⟩ := vm_total (L.total) hA addr code s a
  by_cases hb : r0.1 = true
  · have hg := hacc s a r0 P h0 hb
    rw [hp] at hg h0 h' ⊢
    obtain ⟨-, hW⟩ := interp_guard _ s a r0 hg
    obtain ⟨y', -, -, hW'⟩ := interp_agr hmk hRa (fun b hb => hb.1) _ (vm_noZero addr code) s s' a r0 G hW h0
    exact interp_guard_of _ (vm_noZero addr code) s' a r
      (Within.mono (fun b hb => hb.1) (fun _ _ => trivial) _ s' a hW') h'
  · have hna := (vm_dec_alt (m0 := m0) hmk hA hK hU addr code s a r0 P h0 hb s' r Al h').1
    have hN' : NodePlaced st T s' (L.cpu s') := by rw [G.cpu]; exact np_of_ksb P.np G.ksb
    refine vm_local_dec_gs (R := fun b => Aligned b) (W := fun _ => True) (T := T)
      (nodeAt_aligned hN' (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) trivial
      (nodeAt_aligned hN' (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) trivial
      (fun X1 a1 eu => (vm_rdAlt hmk hA P G eu).alt ⟨rfl, rfl, rfl, fun _ _ => rfl⟩ (fun b hb => hb.1))
      (fun d hd => ⟨field_aligned (P.lay.tcbA d (P.hT d hd)) (by simp) (by simp),
        field_aligned (P.lay.tcbA d (P.hT d hd)) (by simp) (by simp)⟩) h' hna

/-- **`PathSide` for the AArch64 VM-fault local path.** -/
theorem vm_pathSide (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K)
    (hLay : VmLayA K) (m0 : U64 → U64) (addr code : U64)
    (hacc : ∀ s a r, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      syscall.handle_vm_fault_local st ar s a addr code = ok r → r.1 = true →
      syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s a
        addr code = ok r)
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    PathSide st (fun m s a => syscall.handle_vm_fault_local m ar s a addr code)
      (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) Locks (VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks)
      (VmRS (st := st) K Locks) (VmWS (st := st) K Locks) (VmDS (st := st)) :=
  ⟨vm_read_aligned hmk hA hK hU m0 addr code hacc, vm_rs_aligned, vm_ko_aligned hK hLay m0, huf⟩

end

end Fl4ProofsA64.P2.PathObl
