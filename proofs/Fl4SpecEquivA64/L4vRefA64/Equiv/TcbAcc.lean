/-
Equivalence proofs for `Fl4SpecA64/TcbAcc.lean` directly against unmodified
`L4vRefA64.Spec.TcbAcc_A`.

Includes:
- Exact unconditional equivalence of `storeWordOffs`, `setMessageInfo`, and `setMrs`.
- Exact characterization of `replyFromKernel` modulo Delta #2 (`lookup_ipc_buffer` slot 4 vs 2).
-/
import L4vRefA64.Equiv.ArchVSpace

namespace L4vRefA64.Equiv.TcbAcc

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

section TcbAccMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem storeWordOffs_equiv (ptr : ObjRef) (offs : Nat) (v : Word) :
    MRel SR Eq
      (TcbAcc_A.store_word_offs ptr offs v) (Fl4SpecA64.storeWordOffs ptr offs v) := by
  unfold TcbAcc_A.store_word_offs Fl4SpecA64.storeWordOffs
  refine mrel_bind (mrel_get (Rs := SR)) fun sH sL hs => ?_
  have haddr : ptr + BitVec.ofNat 64 (offs * Fl4SpecA64.wordSize) =
      HolAdd.addVal ptr ((holOfNat (α := BitVec 64)) (HolMul.mulVal offs Machine_Word_64_Basics.word_size)) := by
    rw [wordSize_eq]; rfl
  rw [haddr]
  refine mrel_kbind (mrel_assert (inUserFrame_iff hs _)) ?_
  exact mrel_doMachineOp (storeWord_equiv _ v)

theorem setMessageInfo_equiv (thread : ObjRef) (info : Structures_A.message_info) :
    MRel SR Eq
      (TcbAcc_A.set_message_info thread info)
      (Fl4SpecA64.setMessageInfo thread (embMessageInfo info)) := by
  unfold TcbAcc_A.set_message_info Fl4SpecA64.setMessageInfo
  simp only [holFunApp]
  rw [messageInfoToData_eq]
  change MRel SR Eq
    (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.msg_info_register (Structures_A.message_info_to_data info)))
    (Fl4SpecA64.asUser thread (Fl4SpecA64.setRegister (embRegister Machine_A.msg_info_register) (Structures_A.message_info_to_data info)))
  exact asUser_equiv (setRegister_equiv _ _) thread

private theorem theIndex_map_embRegister (xs : List MachineTypes.register) (r : MachineTypes.register) :
    Fl4SpecA64.theIndex (xs.map embRegister) (embRegister r) = holTheIndex xs r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Fl4SpecA64.theIndex, holTheIndex]
    by_cases h : x = r
    · subst h; simp
    · have h' : embRegister x ≠ embRegister r := fun heq => h (embRegister_injective heq)
      simp [h, h', ih]

theorem setMrs_equiv (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    MRel SR Eq
      (TcbAcc_A.set_mrs thread buf msgs) (Fl4SpecA64.setMrs thread buf msgs) := by
  unfold TcbAcc_A.set_mrs Fl4SpecA64.setMrs
  refine mrel_bind (mrel_getsThe (getTcb_equiv thread)) fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_return (Ra := FunRel embUserRegs)
    (by simp [FunRel, embTcb, archTcbGetRegisters_eq])) fun ctxH ctxL hctx => ?_
  subst hctx
  have hmr : Fl4SpecA64.msg_registers = Machine_A.msg_registers.map embRegister := msgRegisters_eq
  have hnew : (fun reg =>
      if reg ∈ Fl4SpecA64.msg_registers.take msgs.length
      then the msgs[Fl4SpecA64.theIndex Fl4SpecA64.msg_registers reg]?
      else embUserRegs ctxH reg) =
    embUserRegs (fun reg =>
      holIf (holMember reg (holListSet (holListTake (holSize msgs) Machine_A.msg_registers)))
        (holNth msgs (holTheIndex Machine_A.msg_registers reg)) (ctxH reg)) := by
    funext reg
    rw [← embRegister_unemb reg]
    generalize unembRegister reg = r
    simp only [embUserRegs, unembRegister_emb, holIf_eq, holMember_eq_true, holListSet_eq,
      holListTake_eq, holSize_list, Set.mem_ofPred_eq]
    have hmem_iff : embRegister r ∈ Fl4SpecA64.msg_registers.take msgs.length ↔
        r ∈ Machine_A.msg_registers.take msgs.length := by
      rw [hmr, ← List.map_take]
      exact ⟨fun h => by
          rcases List.mem_map.mp h with ⟨r', hr', heq⟩
          rw [← embRegister_injective heq]; exact hr',
        fun h => List.mem_map.mpr ⟨r, h, rfl⟩⟩
    by_cases hm : r ∈ Machine_A.msg_registers.take msgs.length
    · have hmL : embRegister r ∈ Fl4SpecA64.msg_registers.take msgs.length := hmem_iff.mpr hm
      simp only [hm, hmL, ↓reduceIte]
      rw [hmr, theIndex_map_embRegister]
      unfold the holNth holTheOpt
      cases msgs[holTheIndex Machine_A.msg_registers r]? <;> rfl
    · have hmL : embRegister r ∉ Fl4SpecA64.msg_registers.take msgs.length := fun h => hm (hmem_iff.mp h)
      simp only [hm, hmL, ↓reduceIte]
  refine mrel_bind (mrel_return (Ra := FunRel embUserRegs) hnew) fun nrH nrL hnr => ?_
  subst hnr
  have hobj : KernelObject.tcb { embTcb tH with
      tcbArch := Fl4SpecA64.archTcbSetRegisters (embUserRegs nrH) (embTcb tH).tcbArch } =
    embKernelObject (.TCB (Structures_A.tcb.tcb_arch_update
      (fun _ => Arch_Structs_A.arch_tcb_set_registers nrH tH.tcb_arch) tH)) := by
    simp [embKernelObject, embTcb, Structures_A.tcb.tcb_arch_update, archTcbSetRegisters_eq]
  rw [hobj]
  refine mrel_kbind (setObject_equiv thread _) ?_
  have hrem : msgs.drop Fl4SpecA64.msg_registers.length =
      holListDrop (holSize Machine_A.msg_registers) msgs := by
    rw [hmr, List.length_map]; rfl
  refine mrel_bind (mrel_return hrem.symm) fun remH remL hrem' => ?_
  subst hrem'
  cases buf with
  | none =>
    simp only [holCaseOption_none]
    refine mrel_return ?_
    rw [hmr, List.length_map, natToLen_eq]
    simp only [holMin, HolOrd.leVal, holSize_list]
    congr 1; rw [Nat.min_def]; split_ifs <;> simp [*]
  | some pptr =>
    simp only [holCaseOption_some]
    have hrange : List.range' (Fl4SpecA64.msg_registers.length + 1)
        (Fl4SpecA64.msgMaxLength + 1 - (Fl4SpecA64.msg_registers.length + 1)) =
      holListUpt (HolAdd.addVal (holSize Machine_A.msg_registers) (HolOne.oneVal (α := Nat)))
        (Nat.succ Structures_A.msg_max_length) := by
      rw [hmr, List.length_map, msgMaxLength_eq]; rfl
    refine mrel_kbind (mrel_zipWithMx (Ra := Eq) (Rb := Eq) (fun xH xL hx vH vL hv => by
      subst hx; subst hv; exact storeWordOffs_equiv pptr xH vH)
      (by rw [hrange]; exact listRel_eq _) (listRel_eq remH)) ?_
    refine mrel_return ?_
    rw [msgMaxLength_eq, natToLen_eq]
    simp only [holFunApp, holMin, HolOrd.leVal, holSize_list]
    congr 1; rw [Nat.min_def]; split_ifs <;> simp [*]

/-- Helper for composing any patched `lookup_ipc_buffer` equivalent with `reply_from_kernel`'s body. -/
theorem replyFromKernel_body_equiv
    {lookupH : HolNonDet (Structures_A.state ZH) (Option ObjRef)}
    {lookupL : SMonad ZL (Option ObjRef)}
    (hlookup : MRel SR Eq lookupH lookupL)
    (thread : ObjRef) (label : Data) (msg : List Data) :
    MRel SR Eq
      (holBind lookupH fun buf =>
        holBind (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.badge_register 0))
          (holKBind (holBind (TcbAcc_A.set_mrs thread buf msg) fun len =>
            TcbAcc_A.set_message_info thread (Structures_A.message_info.MI len 0 0 label))))
      (do
        let buf ← lookupL
        Fl4SpecA64.asUser thread (Fl4SpecA64.setRegister Fl4SpecA64.badge_register 0)
        let len ← Fl4SpecA64.setMrs thread buf msg
        Fl4SpecA64.setMessageInfo thread ⟨len, 0, 0, label⟩) := by
  refine mrel_bind hlookup fun bH bL hb => ?_
  subst hb
  refine mrel_kbind (by
    change MRel SR Eq
      (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.badge_register 0))
      (Fl4SpecA64.asUser thread (Fl4SpecA64.setRegister (embRegister Machine_A.badge_register) 0))
    exact asUser_equiv (setRegister_equiv _ 0) thread) ?_
  refine mrel_bind (setMrs_equiv thread bH msg) fun lenH lenL hlen => ?_
  subst hlen
  exact setMessageInfo_equiv thread (Structures_A.message_info.MI lenH 0 0 label)

end TcbAccMonad

end
end L4vRefA64.Equiv.TcbAcc
