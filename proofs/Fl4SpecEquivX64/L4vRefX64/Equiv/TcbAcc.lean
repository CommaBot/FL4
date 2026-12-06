import L4vRefX64.Equiv.ArchVSpace
import L4vRefX64.Spec.TcbAcc_A

namespace L4vRefX64.Equiv.TcbAcc

open L4vRefX64.Prim
open L4vRefX64.Spec
open L4vRefX64.Rel
open L4vRefX64.Equiv.Machine
open L4vRefX64.Equiv.Structures
open L4vRefX64.Equiv.KHeap
open L4vRefX64.Equiv.ArchVSpace
open Fl4Spec
open Classical

noncomputable section

section TcbAccMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem loadWordOffs_equiv (ptr : ObjRef) (offs : Nat) :
    MRel SR Eq (Tcb_A.load_word_offs ptr offs) (Fl4Spec.loadWordOffs ptr offs) := by
  unfold Tcb_A.load_word_offs Fl4Spec.loadWordOffs
  exact mrel_doMachineOp (loadWord_equiv _)

theorem storeWordOffs_equiv (ptr : ObjRef) (offs : Nat) (v : Word) :
    MRel SR Eq
      (TcbAcc_A.store_word_offs ptr offs v) (Fl4Spec.storeWordOffs ptr offs v) := by
  unfold TcbAcc_A.store_word_offs Fl4Spec.storeWordOffs
  refine mrel_bind (mrel_get (Rs := SR)) fun sH sL hs => ?_
  have haddr : ptr + BitVec.ofNat 64 (offs * Fl4Spec.wordSize) =
      HolAdd.addVal ptr ((holOfNat (α := BitVec 64)) (HolMul.mulVal offs Machine_Word_64_Basics.word_size)) := by
    rw [wordSize_eq]; rfl
  rw [haddr]
  refine mrel_kbind (mrel_assert (inUserFrame_iff hs _)) ?_
  exact mrel_doMachineOp (storeWord_equiv _ v)

theorem setMessageInfo_equiv (thread : ObjRef) (info : Structures_A.message_info) :
    MRel SR Eq
      (TcbAcc_A.set_message_info thread info)
      (Fl4Spec.setMessageInfo thread (embMessageInfo info)) := by
  unfold TcbAcc_A.set_message_info Fl4Spec.setMessageInfo
  simp only [holFunApp]
  rw [messageInfoToData_eq]
  change MRel SR Eq
    (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.msg_info_register (Structures_A.message_info_to_data info)))
    (Fl4Spec.asUser thread (Fl4Spec.setRegister (embRegister Machine_A.msg_info_register) (Structures_A.message_info_to_data info)))
  exact asUser_equiv (setRegister_equiv _ _) thread

private theorem theIndex_map_embRegister (xs : List MachineTypes.register) (r : MachineTypes.register) :
    Fl4Spec.theIndex (xs.map embRegister) (embRegister r) = holTheIndex xs r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Fl4Spec.theIndex, holTheIndex]
    by_cases h : x = r
    · subst h; simp
    · have h' : embRegister x ≠ embRegister r := fun heq => h (embRegister_injective heq)
      simp [h, h', ih]

theorem setMrs_equiv (thread : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    MRel SR Eq
      (TcbAcc_A.set_mrs thread buf msgs) (Fl4Spec.setMrs thread buf msgs) := by
  unfold TcbAcc_A.set_mrs Fl4Spec.setMrs
  refine mrel_bind (mrel_getsThe (getTcb_equiv thread)) fun tH tL ht => ?_
  subst ht
  refine mrel_bind (mrel_return (Ra := FunRel embUserRegs)
    (by simp [FunRel, embTcb, archTcbGetRegisters_eq])) fun ctxH ctxL hctx => ?_
  subst hctx
  have hmr : Fl4Spec.msg_registers = Machine_A.msg_registers.map embRegister := msg_registers_eq
  have hnew : (fun reg =>
      if reg ∈ Fl4Spec.msg_registers.take msgs.length
      then the msgs[Fl4Spec.theIndex Fl4Spec.msg_registers reg]?
      else embUserRegs ctxH reg) =
    embUserRegs (fun reg =>
      holIf (holMember reg (holListSet (holListTake (holSize msgs) Machine_A.msg_registers)))
        (holNth msgs (holTheIndex Machine_A.msg_registers reg)) (ctxH reg)) := by
    funext reg
    rw [← embRegister_unemb reg]
    generalize unembRegister reg = r
    simp only [embUserRegs_embRegister, holIf_eq, holMember_eq_true, holListSet_eq,
      holListTake_eq, holSize_list, Set.mem_ofPred_eq]
    have hmem_iff : embRegister r ∈ Fl4Spec.msg_registers.take msgs.length ↔
        r ∈ Machine_A.msg_registers.take msgs.length := by
      rw [hmr, ← List.map_take]
      exact ⟨fun h => by
          rcases List.mem_map.mp h with ⟨r', hr', heq⟩
          rw [← embRegister_injective heq]; exact hr',
        fun h => List.mem_map.mpr ⟨r, h, rfl⟩⟩
    by_cases hm : r ∈ Machine_A.msg_registers.take msgs.length
    · have hmL : embRegister r ∈ Fl4Spec.msg_registers.take msgs.length := hmem_iff.mpr hm
      simp only [hm, hmL, ↓reduceIte]
      rw [hmr, theIndex_map_embRegister]
      unfold the holNth holTheOpt
      cases msgs[holTheIndex Machine_A.msg_registers r]? <;> rfl
    · have hmL : embRegister r ∉ Fl4Spec.msg_registers.take msgs.length := fun h => hm (hmem_iff.mp h)
      simp only [hm, hmL, ↓reduceIte]
  refine mrel_bind (mrel_return (Ra := FunRel embUserRegs) hnew) fun nrH nrL hnr => ?_
  subst hnr
  have hobj : KernelObject.tcb { embTcb tH with
      tcbArch := Fl4Spec.archTcbSetRegisters (embUserRegs nrH) (embTcb tH).tcbArch } =
    embKernelObject (.TCB (Structures_A.tcb.tcb_arch_update
      (fun _ => Arch_Structs_A.arch_tcb_set_registers nrH tH.tcb_arch) tH)) := by
    simp [embKernelObject, embTcb, Structures_A.tcb.tcb_arch_update, archTcbSetRegisters_eq]
  rw [hobj]
  refine mrel_kbind (setObject_equiv thread _) ?_
  have hrem : msgs.drop Fl4Spec.msg_registers.length =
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
    have hrange : List.range' (Fl4Spec.msg_registers.length + 1)
        (Fl4Spec.msgMaxLength + 1 - (Fl4Spec.msg_registers.length + 1)) =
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

private theorem listRel_length_eq {αH αL : Type} {R : αH → αL → Prop}
    {xs : List αH} {ys : List αL} (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem listRel_take {αH αL : Type} {R : αH → αL → Prop} (n : Nat)
    {xs : List αH} {ys : List αL} (h : ListRel R xs ys) :
    ListRel R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp [ListRel.nil]
  | cons h1 _ ih =>
    cases n with
    | zero => exact ListRel.nil
    | succ k => exact ListRel.cons h1 (ih k)

theorem copyMrs_equiv (sender : ObjRef) (sbuf : Option ObjRef)
    (receiver : ObjRef) (rbuf : Option ObjRef) (n : LengthType) :
    MRel SR Eq
      (Tcb_A.copy_mrs sender sbuf receiver rbuf n)
      (Fl4Spec.copyMrs sender sbuf receiver rbuf n) := by
  unfold Tcb_A.copy_mrs Fl4Spec.copyMrs
  have hregs : ListRel (FunRel embRegister)
      (holListTake (holUnsigned n) Machine_A.msg_registers)
      (Fl4Spec.msg_registers.take (Fl4Spec.unat n)) := by
    have hm : ListRel (FunRel embRegister) Machine_A.msg_registers Fl4Spec.msg_registers := by
      rw [msg_registers_eq]
      induction Machine_A.msg_registers with
      | nil => exact ListRel.nil
      | cons r rs ih => exact ListRel.cons rfl ih
    exact listRel_take n.toNat hm
  refine mrel_bind (mrel_return (Ra := ListRel (FunRel embRegister)) hregs) fun hwH hwL hhw => ?_
  refine mrel_kbind (mrel_mapM (fun rH rL hr => by
    subst hr
    exact mrel_bind (asUser_equiv (getRegister_equiv rH) sender) fun vH vL hv => by
      subst hv; exact asUser_equiv (setRegister_equiv rH vH) receiver) hhw) ?_
  have hcont : ∀ (bmH bmL : List Unit), ListRel Eq bmH bmL → MRel SR Eq
      (holFunApp holReturn (holFunApp (holMin n) (holFunApp Machine_A.nat_to_len (HolAdd.addVal (holSize hwH) (holSize bmH)))))
      (pure (min n (Fl4Spec.natToLen (hwL.length + bmL.length)))) := fun bmH bmL hbm =>
    mrel_return (by
      have h1 := listRel_length_eq hhw
      have h2 := listRel_length_eq hbm
      have hnat : Machine_A.nat_to_len (HolAdd.addVal (holSize hwH) (holSize bmH)) =
          Fl4Spec.natToLen (hwL.length + bmL.length) := by
        rw [← natToLen_eq]; simp only [holSize, HolSize.sizeVal, HolAdd.addVal, h1, h2]; rfl
      simp only [holFunApp, hnat]
      by_cases h : n ≤ Fl4Spec.natToLen (hwL.length + bmL.length) <;>
        simp [holMin, HolOrd.leVal, Min.min, h])
  cases sbuf with
  | none =>
    simp only [holCaseProd, holCaseOption]
    exact mrel_bind (mrel_return ListRel.nil) hcont
  | some sb =>
    cases rbuf with
    | none =>
      simp only [holCaseProd, holCaseOption]
      exact mrel_bind (mrel_return ListRel.nil) hcont
    | some rb =>
      simp only [holCaseProd, holCaseOption]
      have hlen : Fl4Spec.msg_registers.length = Machine_A.msg_registers.length := by
        rw [msg_registers_eq, List.length_map]
      have hrange : holListUpt (HolAdd.addVal (holSize Machine_A.msg_registers) (HolOne.oneVal (α := Nat)))
          (Nat.succ (holUnsigned n)) =
          List.range' (Fl4Spec.msg_registers.length + 1) (Fl4Spec.unat n + 1 - (Fl4Spec.msg_registers.length + 1)) := by
        rw [hlen]; rfl
      refine mrel_bind (by
        rw [hrange]
        exact mrel_mapM (fun xH xL hx => by
          subst hx
          exact mrel_bind (loadWordOffs_equiv sb xH) fun vH vL hv => by
            subst hv; exact storeWordOffs_equiv rb xH vH) (listRel_eq _)) hcont

theorem getMrs_equiv (thread : ObjRef) (buf : Option ObjRef) (info : Structures_A.message_info) :
    MRel SR Eq
      (Tcb_A.get_mrs thread buf info)
      (Fl4Spec.getMrs thread buf (embMessageInfo info)) := by
  unfold Tcb_A.get_mrs Fl4Spec.getMrs
  refine mrel_bind (threadGet_equiv (Ra := fun fH fL => ∀ r, fL (embRegister r) = fH r)
    (fun t r => by
      simp [embTcb, embArchTcb, embUserContext, Fl4Spec.archTcbGetRegisters,
        Arch_Structs_A.arch_tcb_get_registers, holComp]; rfl) thread) fun ctxH ctxL hctx => ?_
  have hcpu : Fl4Spec.msg_registers.map ctxL = holListMap ctxH Machine_A.msg_registers := by
    rw [msg_registers_eq, List.map_map]
    unfold holListMap
    refine List.map_congr_left fun r _ => hctx r
  refine mrel_bind (mrel_return (Ra := Eq) hcpu.symm) fun cpuH cpuL hcpu' => ?_; subst hcpu'
  have hcont : ∀ (bmH bmL : List Word), ListRel Eq bmH bmL → MRel SR Eq
      (holReturn (holFunApp (holListTake (holUnsigned info.mi_length)) (holListAppend cpuH bmH)))
      (pure ((cpuH ++ bmL).take (Fl4Spec.unat (embMessageInfo info).miLength))) := fun bmH bmL hbm => by
    have hbm_eq : bmH = bmL := by
      induction hbm with
      | nil => rfl
      | cons h1 _ ih => subst h1; exact congrArg _ ih
    subst hbm_eq
    exact mrel_return (by
      cases info
      simp [embMessageInfo, holListTake, holListAppend, Fl4Spec.unat, holUnsigned]
      rfl)
  cases buf with
  | none =>
    simp only [holCaseOption]
    exact mrel_bind (mrel_return ListRel.nil) hcont
  | some pptr =>
    simp only [holCaseOption]
    have hlen : Fl4Spec.msg_registers.length = Machine_A.msg_registers.length := by
      rw [msg_registers_eq, List.length_map]
    have hml : Fl4Spec.msgMaxLength = Structures_A.msg_max_length := rfl
    have hrange : holListUpt (HolAdd.addVal (holSize Machine_A.msg_registers) (HolOne.oneVal (α := Nat)))
        (Nat.succ Structures_A.msg_max_length) =
        List.range' (Fl4Spec.msg_registers.length + 1) (Fl4Spec.msgMaxLength + 1 - (Fl4Spec.msg_registers.length + 1)) := by
      rw [hlen, hml]; rfl
    refine mrel_bind (by
      rw [hrange]
      exact mrel_mapM (fun xH xL hx => by subst hx; exact loadWordOffs_equiv pptr xH) (listRel_eq _)) hcont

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
        Fl4Spec.asUser thread (Fl4Spec.setRegister Fl4Spec.badge_register 0)
        let len ← Fl4Spec.setMrs thread buf msg
        Fl4Spec.setMessageInfo thread ⟨len, 0, 0, label⟩) := by
  refine mrel_bind hlookup fun bH bL hb => ?_
  subst hb
  refine mrel_kbind (by
    change MRel SR Eq
      (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.badge_register 0))
      (Fl4Spec.asUser thread (Fl4Spec.setRegister (embRegister Machine_A.badge_register) 0))
    exact asUser_equiv (setRegister_equiv _ 0) thread) ?_
  refine mrel_bind (setMrs_equiv thread bH msg) fun lenH lenL hlen => ?_
  subst hlen
  exact setMessageInfo_equiv thread (Structures_A.message_info.MI lenH 0 0 label)

theorem patched_replyFromKernel_equiv (thread : ObjRef) (msg : Data × List Data) :
    MRel SR Eq (Patched.reply_from_kernel thread msg) (Fl4Spec.replyFromKernel thread msg) := by
  rcases msg with ⟨label, message⟩
  unfold Patched.reply_from_kernel Fl4Spec.replyFromKernel
  simp only [holCaseProd_eq]
  change MRel SR Eq _ (NonDet.bind (NonDet.pure (label, message))
    (fun (l, m) => do
      let buf ← Fl4Spec.lookupIpcBuffer true thread
      Fl4Spec.asUser thread (Fl4Spec.setRegister Fl4Spec.badge_register 0)
      let len ← Fl4Spec.setMrs thread buf m
      Fl4Spec.setMessageInfo thread ⟨len, 0, 0, l⟩))
  rw [IpcCancel.nonDet_bind_pure_left]
  exact replyFromKernel_body_equiv (patched_lookupIpcBuffer_equiv
    (RestRel := RestRel) (ZH := ZH) (ZL := ZL) true thread) thread label message

end TcbAccMonad

end

end L4vRefX64.Equiv.TcbAcc
