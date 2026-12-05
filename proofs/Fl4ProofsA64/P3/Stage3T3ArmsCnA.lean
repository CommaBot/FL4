/-
P3 (aarch64, A64-P3 Stage 3, T3 step 2): **the CNode Copy / Move / Rotate arms at a syscall entry**, `symL` /
`sysl` / `j7` discharged by `JSyscallA.decodeFinA` through the decode equations (`Stage3T3DecEqA`). The binders are
the results of FL4's decode-site checks.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; those of each arm.
-/
import Fl4ProofsA64.P3.Stage3ArmCnCopyA
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.Stage3ArmCnRotA
import Fl4ProofsA64.P3.Stage3ArmCnSwapA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3T3DecEqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **CNode Copy / Mint**, at a syscall entry. -/
theorem JSyscallA.cnodeCopyA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ps pd : U64}
    {nc : capability.Cap}
    {anc : Fl4SpecA64.Cap}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hwf : CapWfA nc)
    (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc)
    (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss)))
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc)
    (hsci : NoIdleCapV m n anc)
    {slot : U64} (hslot : slot ∈ OS) {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {lbl length buf index depth x0 : U64}
    (hlb : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint) (hl4 : ¬ length < 4#u64)
    (hl2 : ¬ length < 2#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {si sdp : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    {root : capability.Cap} (hroot : obj.Slot.cap st x0 s = ok root)
    (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl length buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, false)))
    (hcov : SlotCov st OS s slot)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA (stUpdA σ σ.curThread x .restart) ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hslc) hext hSC (lbl := lbl) (by rcases hlb with h | h <;> subst h <;> simp [DecArmS1aEnt, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  obtain ⟨x1, -, heq, -, -, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate ∧
      lbl ≥ fl4_abi.label.CNodeCopy ∧ lbl ≤ fl4_abi.label.CNodeMutate := by
    have := lblA_revoke; have := lblA_rotate; have := lblA_copy; have := lblA_mutate
    have := lblA_mint; have := lblA_move
    rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  have xs : cslotAddrA ss ∈ OS := J.j5.2.1 _ ((show AbsSlotA Z.th ss from ⟨ps, hCs.1, Or.inl hCs.2⟩).isSlot J.j.1.place)
  have e : cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) =
      cdt.insert_with_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (capA st s (cslotAddrA ss)) (cslotAddrA ss)
        (cslotAddrA sd) := by unfold cdt.insert; rw [capA_eq, bind_ok, hOS1.capA xs]
  have hdec : ∀ s2, cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) false false false false buf extra =
        ok (core.result.Result.Ok (), s2, a) := fun s2 hs2 => by
    rw [(decCnode_copyA (ar := ar) (a := a) (block := false) (call := false) (donate := false) hlbl.1 hlbl.2.1 hlbl.2.2.1 hlbl.2.2.2
      hl2 hl4 hi hd hres hx0 h0 h2 h3 hroot hemp hsrc (capA_eq _ _) hsn hcop hn), heq, bind_ok, if_neg Bool.false_ne_true, ← e, hs2, bind_ok]
  refine JStage3A.cnodeCopyA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hwf := hwf) (hanc := hanc) (hw := hw) (hn := hn) (hD := hD) (hrd := hrd) (hal := hal) (hk := hk) (hsh := hsh) (hsh1 := hsh1) (hbd1 := hbd1) (hbd := hbd) (hirq := hirq) (hz := hz) (hut := hut) (hdo := hdo) (hcv := hcv) (hsci := hsci)
    (symL := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.2.1)
    (sysl := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.1)
    (j7 := fun _ s2 σ2 _ hs2 _ => (D (hdec s2 hs2) σ2).choose_spec.2.2.2.2)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **CNode Move / Mutate**, at a syscall entry. -/
theorem JSyscallA.cnodeMoveA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ps pd : U64}
    {nc : capability.Cap}
    {ac : Fl4SpecA64.Cap}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hca : CapRelA nc ac)
    (hw : CapRt.EncWf nc)
    (hn : nc ≠ .Null)
    (hD : DerivA nc (capA st s (cslotAddrA ss)))
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd : badgeA nc = badgeA (capA st s (cslotAddrA ss)))
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hno : CapObjOkA Z nc)
    (hok : CapOkA σ.interruptIrqNode sd ac)
    (hsci : NoIdleCapV m n ac)
    {slot : U64} (hslot : slot ∈ OS) {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {lbl length buf index depth x0 : U64}
    (hlb : lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate) (hl4 : ¬ length < 4#u64)
    (hl2 : ¬ length < 2#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {si sdp : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    {root : capability.Cap} (hroot : obj.Slot.cap st x0 s = ok root)
    (hemp : cdt.ensure_empty_slot st s (cslotAddrA sd) = ok (.Ok ()))
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl length buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) = ok (.Ok (nc, true)))
    (hcov : SlotCov st OS s slot)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (capMove (Z := Unit) ac ss sd (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := mvGA Z.G (cslotAddrA ss) (cslotAddrA sd) } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hslc) hext hSC (lbl := lbl) (by rcases hlb with h | h <;> subst h <;> simp [DecArmS1aEnt, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  obtain ⟨x1, -, heq, -, -, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate ∧
      lbl ≥ fl4_abi.label.CNodeCopy ∧ lbl ≤ fl4_abi.label.CNodeMutate := by
    have := lblA_revoke; have := lblA_rotate; have := lblA_copy; have := lblA_mutate
    have := lblA_mint; have := lblA_move
    rcases hlb with h | h <;> subst h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  have hdec : ∀ s2, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) false false false false buf extra =
        ok (core.result.Result.Ok (), s2, a) := fun s2 hs2 => by
    rw [(decCnode_copyA (ar := ar) (a := a) (block := false) (call := false) (donate := false) hlbl.1 hlbl.2.1 hlbl.2.2.1 hlbl.2.2.2
      hl2 hl4 hi hd hres hx0 h0 h2 h3 hroot hemp hsrc (capA_eq _ _) hsn hcop hn), heq, bind_ok, if_pos rfl, hs2, bind_ok]
  refine JStage3A.cnodeMoveA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (ss := ss) (sd := sd) (hCs := hCs) (hCd := hCd) (hsn := hsn) (hdn := hdn) (hdc := hdc) (hca := hca) (hw := hw) (hn := hn) (hD := hD) (hal := hal) (hsh := hsh) (hbd := hbd) (hirq := hirq) (hno := hno) (hok := hok) (hsci := hsci)
    (symL := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.2.1)
    (sysl := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.1)
    (j7 := fun _ s2 σ2 _ hs2 _ => (D (hdec s2 hs2) σ2).choose_spec.2.2.2.2)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **CNode Rotate** (three slots), at a syscall entry. -/
theorem JSyscallA.cnodeRotateA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ps pp pd : U64}
    {np : capability.Cap}
    {ap : Fl4SpecA64.Cap}
    {ns : capability.Cap}
    {an : Fl4SpecA64.Cap}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sp sd : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsd : cslotAddrA ss ≠ cslotAddrA sd)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hpc : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hcp : CapRelA np ap)
    (hwp : CapRt.EncWf np)
    (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
    (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np)
    (hokp : CapOkA σ.interruptIrqNode sd ap)
    (hscp : NoIdleCapV m n ap)
    (hcs : CapRelA ns an)
    (hws : CapRt.EncWf ns)
    (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
    (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns)
    (hoks : CapOkA σ.interruptIrqNode sp an)
    (hscs : NoIdleCapV m n an)
    {slot : U64} (hslot : slot ∈ OS) {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {lbl length buf index depth x0 : U64}
    (hlb : lbl = fl4_abi.label.CNodeRotate) (hl8 : ¬ length < 8#u64)
    (hl2 : ¬ length < 2#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {x1' : U64} (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1') (h1 : x1' ≠ 0#u64)
    {pdata sdata : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    (hrot : cnode.rotate_slots st s buf extra (cslotAddrA sd) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
    (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
    (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
    (hcov : SlotCov st OS s slot)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s1 s3 σ1 σ3, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp) (cslotAddrA sd) = ok s1 ∧
      cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 ∧
      ((), σ1) ∈ (capMove (Z := Unit) ap sp sd (stUpdA σ σ.curThread x .restart)).1 ∧
      ((), σ3) ∈ (capMove (Z := Unit) an ss sp σ1).1 ∧
      JStage3A st AR { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } H OS U Ac Pp Tb
        Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hslc) hext hSC (lbl := lbl) (by subst hlb; simp [DecArmS1aEnt, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  obtain ⟨y1, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate := by
    have := lblA_revoke; have := lblA_rotate
    subst hlb; refine ⟨?_, ?_⟩ <;> scalar_tac
  have hdec : ∀ s1 s3, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp) (cslotAddrA sd) = ok s1 →
      cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 →
      syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) false false false false buf extra =
        ok (core.result.Result.Ok (), s3, a) := fun s1 s3 hs1 hs3 => by
    rw [decCnode_rotateA (ar := ar) (a := a) (block := false) (call := false) (donate := false) hlb hlbl.1 hlbl.2 hl2 hl8 hi hd hres
      hx0 h0 hx1 h1 h2 h5 hrot (capA_eq _ _) (capA_eq _ _) hus hup hns hnp, heq, bind_ok, if_neg hsd, hs1, bind_ok, hs3, bind_ok]
  refine JStage3A.cnodeRotateA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (ss := ss) (sp := sp) (sd := sd) (hCs := hCs) (hCp := hCp) (hCd := hCd) (hsp := hsp) (hsd := hsd) (hsn := hsn) (hpn := hpn) (hdn := hdn) (hpc := hpc) (hdc := hdc) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := hokp) (hscp := hscp) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := hoks) (hscs := hscs)
    (symL := fun s1 s3 hs1 hs3 => (D (hdec s1 s3 hs1 hs3) σ).choose_spec.2.1)
    (sysl := fun s1 s3 hs1 hs3 => (D (hdec s1 s3 hs1 hs3) σ).choose_spec.1)
    (j7 := fun _ s1 s3 _ σ3 _ hs1 hs3 _ _ => (D (hdec s1 s3 hs1 hs3) σ3).choose_spec.2.2.2.2)

end

section
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

set_option maxHeartbeats 4000000 in
/-- **CNode Rotate** as a swap, at a syscall entry. -/
theorem JSyscallA.cnodeRotateSwA
    {AR : A → HwRootA → Prop}
    {Z : XSetsA}
    {H : Heap}
    {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat}
    {ia ie : Nat}
    {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64}
    {κ : U64 → U64}
    {n : Nat}
    
    {s : S}
    {a : A}
    {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    {ps pp : U64}
    {np : capability.Cap}
    {ap : Fl4SpecA64.Cap}
    {ns : capability.Cap}
    {an : Fl4SpecA64.Cap}
    {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sp : Fl4SpecA64.CslotPtr)
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null)
    (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hsx : obj.sext48 (cslotAddrA ss) = ok (cslotAddrA ss))
    (hpx : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
    (hcp : CapRelA np ap)
    (hwp : CapRt.EncWf np)
    (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp)))
    (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np)
    (hokp : CapOkA σ.interruptIrqNode ss ap)
    (hscp : NoIdleCapV m n ap)
    (hcs : CapRelA ns an)
    (hws : CapRt.EncWf ns)
    (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss)))
    (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns)
    (hoks : CapOkA σ.interruptIrqNode sp an)
    (hscs : NoIdleCapV m n an)
    {slot : U64} (hslot : slot ∈ OS) {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {lbl length buf index depth x0 : U64}
    (hlb : lbl = fl4_abi.label.CNodeRotate) (hl8 : ¬ length < 8#u64)
    (hl2 : ¬ length < 2#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA ss)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    {x1' : U64} (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1') (h1 : x1' ≠ 0#u64)
    {pdata sdata : U64} (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    (hrot : cnode.rotate_slots st s buf extra (cslotAddrA ss) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
    (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
    (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np)
    (hcov : SlotCov st OS s slot)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capSwap (Z := Unit) an ss ap sp (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D : ∀ {bB bC bD bF : Bool} {len buf' : U64} {rX : core.result.Result Unit error.Exc} {sX : S} {aX : A},
      syscall.decode_invocation st ar s a lbl len slot (.CNode p r gs g) bB bC bD bF buf' extra = ok (rX, sX, aX) →
      ∀ σX : Fl4SpecA64.State Unit, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie sX ∧ SymL st H Z.Cs sX ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' sX ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sX ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS sX σX m := fun hd σX =>
    (J.decodeFinA hA hM hPl hfm hslot hcov (hslc) hext hSC (lbl := lbl) (by subst hlb; simp [DecArmS1aEnt, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
      (fun _ h => by cases h) (fun _ h => by cases h) hd σX m).2
  obtain ⟨y1, -, heq, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hlbl : ¬ lbl < fl4_abi.label.CNodeRevoke ∧ ¬ lbl > fl4_abi.label.CNodeRotate := by
    have := lblA_revoke; have := lblA_rotate
    subst hlb; refine ⟨?_, ?_⟩ <;> scalar_tac
  have hdec : ∀ s2, cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) = ok s2 →
      syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) false false false false buf extra =
        ok (core.result.Result.Ok (), s2, a) := fun s2 hs2 => by
    rw [decCnode_rotateA (ar := ar) (a := a) (block := false) (call := false) (donate := false) hlb hlbl.1 hlbl.2 hl2 hl8 hi hd hres
      hx0 h0 hx1 h1 h2 h5 hrot (capA_eq _ _) (capA_eq _ _) hus hup hns hnp, heq, bind_ok, if_pos rfl, hs2, bind_ok]
  refine JStage3A.cnodeRotateSwA (ar := ar) (nA := hPl.ipa) (J := J.toJStage3A) (RS := RS) (hnvm := hnvm) (ss := ss) (sp := sp) (hCs := hCs) (hCp := hCp) (hsp := hsp) (hsn := hsn) (hpn := hpn) (hsx := hsx) (hpx := hpx) (hcp := hcp) (hwp := hwp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp) (hop := hop) (hokp := hokp) (hscp := hscp) (hcs := hcs) (hws := hws) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds) (hirqs := hirqs) (hos := hos) (hoks := hoks) (hscs := hscs)
    (symL := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.2.1)
    (sysl := fun s2 hs2 => (D (hdec s2 hs2) σ).choose_spec.1)
    (j7 := fun _ s2 σ2 _ hs2 _ => (D (hdec s2 hs2) σ2).choose_spec.2.2.2.2)

end

end

end

end Fl4ProofsA64.P3
