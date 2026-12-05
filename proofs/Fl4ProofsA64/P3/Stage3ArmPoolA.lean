/-
P3 (aarch64, Stage 5, line pool, D2): **the `ARMASIDControlMakePool` arm** at `syscall.decode_invocation`.

* `poolPerform_lmA`: every outcome of the spec's MakePool perform keeps `lastMachineTime` (the one `BodyKeepA` field the
  exposed footprint does not carry): `freeMemory` is a run of `storeWord`s, the rest are slot/CDT/heap writes.
* `decodePoolRunA`: FL4's label-58 decode, on the success path (both extra caps, two message words, the untyped, a free
  table index, no CDT children, an empty destination), is exactly `makePool_perform_dropA`'s five-step block.
* **`JStage3A.asidMakePoolA`**: the decode, then `makePool_recordA`: the whole record at the grown sets `Zn`, the dropped
  view `dropMA D m`, `BodyKeepA` of the spec step.

Named premises: those of `makePool_recordA` (`hnvm`, `hCp hCd` [W], `hdr` [W], `Fin` [P] = A64 P1's end state until the
pool-End line lands) and the decode-site facts below ([W]). New module.
-/
import Fl4ProofsA64.P3.Stage3PoolTopA
import Fl4ProofsA64.P3.Stage3PoolFinA
import Fl4ProofsA64.P3.UtRtLastA
import Fl4ProofsA64.P3.Stage3SendBudgetA
import Fl4ProofsA64.P3.UtResetNoErrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

theorem ut_freeMemory_lmA (ptr : Word) (bits : Nat) : UtMopLA (freeMemory ptr bits) := by
  unfold freeMemory
  generalize uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1) = xs
  induction xs with
  | nil => intro ms r hr; obtain rfl : r = ((), ms) := hr; rfl
  | cons p xs ih =>
    intro ms r hr
    unfold NonDet.mapMx at hr
    obtain ⟨x, hx, hr⟩ := hr
    exact (ih _ r hr).trans (storeWord_lmtA p 0 ms x hx)

theorem ut_deleteObjects_lmA (ptr : Word) (bits : Nat) : UtLA (deleteObjects (Z := Unit) ptr bits) := by
  unfold deleteObjects
  exact UtLA.bind (ut_doMachineOp_lmA (ut_freeMemory_lmA ptr bits)) fun _ => ut_modify_lmA fun _ => rfl

theorem ut_retypeRegion_lmA (ptr : ObjRef) (n bits : Nat) (t : ApiObjectType) (dev : Bool) :
    UtLA (retypeRegion (Z := Unit) ptr n bits t dev) := by
  unfold retypeRegion
  refine UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind ?_ fun _ => UtLA.pure _
  unfold NonDet.when
  split_ifs
  · exact UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.pure _) fun _ =>
      ut_modify_lmA fun _ => rfl
  · exact UtLA.pure _

theorem ut_capInsert_lmA (newCap : Cap) (src dst : CslotPtr) : UtLA (capInsert (Z := Unit) newCap src dst) := by
  unfold capInsert
  refine UtLA.bind (ut_getCap_lmA _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (ut_getCap_lmA _) fun _ =>
    UtLA.bind (UtLA.assert _) fun _ => UtLA.bind ?_ fun _ => UtLA.bind (ut_setCap_lmA _ _) fun _ =>
    UtLA.bind (UtLA.gets _) fun _ => UtLA.bind (UtLA.pure _) fun _ => UtLA.bind (UtLA.gets _) fun _ =>
    UtLA.bind (UtLA.gets _) fun _ => UtLA.bind ?_ fun _ => UtLA.bind (ut_doExtendedOp_lmA _) fun _ =>
    ut_setOriginal_lmA _ _
  · unfold setUntypedCapAsFull
    split_ifs
    · exact ut_setCap_lmA _ _
    · exact UtLA.pure _
  · unfold updateCdt
    exact UtLA.bind (UtLA.gets _) fun _ => ut_setCdt_lmA _

/-- **MakePool's perform keeps the last machine time.** -/
theorem poolPerform_lmA {σ1 σ' : State Unit} {rv : List Data} {frame : U64} {dest parent : CslotPtr} {base : Asid}
    (h : (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
      (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent base)))).run σ1).1) :
    σ'.machineState.lastMachineTime = σ1.machineState.lastMachineTime := by
  unfold fl4ArchPerformInvocation archPerformInvocation archNoReturn at h
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 (mem_liftE_invA h)
  have key : UtLA (performAsidControlInvocation (Z := Unit) (.makePool (specPtr frame) dest parent base)) := by
    unfold performAsidControlInvocation
    refine UtLA.bind (ut_deleteObjects_lmA _ _) fun _ => UtLA.bind (ut_getCap_lmA _) fun _ =>
      UtLA.bind (ut_setCap_lmA _ _) fun _ => UtLA.bind (ut_retypeRegion_lmA _ _ _ _ _) fun _ =>
      UtLA.bind (ut_capInsert_lmA _ _ _) fun _ => UtLA.bind (UtLA.assert _) fun _ => UtLA.bind (UtLA.gets _) fun _ =>
      UtLA.bind (UtLA.pure _) fun _ => ut_modify_lmA fun _ => rfl
  have e : σ' = x.2 := congrArg Prod.snd hr
  rw [e]
  exact key σ1 x hx


/-- MakePool's perform returns no data (`archNoReturn`). -/
theorem poolPerform_rvA {σ1 σ' : State Unit} {rv : List Data} {frame : U64} {dest parent : CslotPtr} {base : Asid}
    (h : (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
      (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent base)))).run σ1).1) : rv = [] := by
  unfold fl4ArchPerformInvocation archPerformInvocation archNoReturn at h
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 (mem_liftE_invA h)
  exact congrArg Prod.fst hr

section dec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem poolExtra01A {ex : Aeneas.Std.Array obj.Slot 3#usize} :
    vspace.extra ex 0#usize = ok (if exAtA ex 0 = 0#u64 then none else some (exAtA ex 0)) ∧
    vspace.extra ex 1#usize = ok (if exAtA ex 1 = 0#u64 then none else some (exAtA ex 1)) := by
  constructor
  · exact extra0_eqA (exAtA_idx0 ex)
  · unfold vspace.extra obj.Slot.is_null
    have hidx : ex.index_usize 1#usize = ok (exAtA ex 1) := exAtA_idx1 ex
    simp only [show ¬(1#usize ≥ 3#usize) by decide, ↓reduceIte, hidx, bind_ok]
    by_cases h : exAtA ex 1 = 0#u64 <;> simp [h]

set_option maxHeartbeats 4000000 in
/-- **FL4's label-58 decode on its success path is MakePool's five-step block** (module docstring). -/
theorem decodePoolRunA {ar : machine.Arch A} (s : S) (a : A) (length buf : U64) (cte : CslotPtr)
    (block call cd fp : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (hx0 : exAtA ex 0 ≠ 0#u64) (hx1 : exAtA ex 1 ≠ 0#u64) (hlen2 : length ≥ 2#u64) {a0 a1 : U64}
    (ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0) (ha1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1)
    {frame fi : U64} (hcu : capA st s (exAtA ex 0) = .Untyped frame 12#u64 fi false)
    {i base : U64} (hiOk : vspace.decode_loop0 st s 0#u64 = ok i) (hiLt : i.val < 128)
    (hbaseOk : (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base)
    (hnc : cdt.ensure_no_children st s (exAtA ex 0) = ok (core.result.Result.Ok ()))
    {dst : U64} (hlt : cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 =
      ok (core.result.Result.Ok dst))
    (hcd : capA st s dst = .Null) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length (cslotAddrA cte) .AsidControl
        block call cd fp buf ex =
      (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let s2 ← obj.Slot.set_cap st (exAtA ex 0) s1 (.Untyped frame 12#u64 4096#u64 false)
        let s3 ← st.clear_free s2 frame 4096#u64
        let s4 ← cdt.insert st s3 (.AsidPool frame base) (exAtA ex 0) dst
        let s5 ← vspace.set_asid_table st s4 i frame
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) := by
  have hfull : i ≠ 128#u64 := fun e => by have := congrArg UScalar.val e; simp at this; omega
  have hsz : (12#u64 : U64) = fl4_abi.consts.bits.ASID_POOL :=
    UScalar.eq_of_val_eq (by simp [fl4_abi.consts.bits.ASID_POOL])
  unfold syscall.decode_invocation vspace.decode
  rw [cur_thread_ok, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, poolExtra01A.1, poolExtra01A.2, bind_ok]
  rw [if_neg hx0]; dsimp only
  rw [if_neg hx1]; dsimp only
  rw [if_pos hlen2, ha0, bind_ok, ha1, bind_ok, capA_eq, bind_ok, capA_eq, bind_ok, hiOk, bind_ok]
  unfold vspace.N_ASID_POOLS
  have h128 : (1#u64 <<< fl4_abi.consts.bits.NUM_ASID_POOLS : Result U64) = ok 128#u64 := by
    apply eq_of_spec_fd; unfold fl4_abi.consts.bits.NUM_ASID_POOLS; step*
  rw [h128, bind_ok, if_neg hfull, hbaseOk, bind_ok, hcu]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [if_pos hsz]
  rw [hnc, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [show cspace.lookup_target_slot st s (capA st s (exAtA ex 1)) a0 a1 =
    cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 from rfl, hlt, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold cdt.ensure_empty_slot
  rw [capA_eq, bind_ok, hcd, cap_is_null_nullA]
  simp only [bind_ok, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch]
  have hsh12 : (1#u64 <<< (12#u64 &&& 63#u64)) ⦃ w => w = 4096#u64 ⦄ := by
    step as ⟨w, hw⟩; apply UScalar.eq_of_val_eq; simpa [U64.size, U64.numBits] using hw
  simp only [lift, bind_ok, eq_of_spec_fd hsh12]


end dec

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **The MakePool arm at `syscall.decode_invocation`** (module docstring): the success-path decode facts, then
`makePool_recordA`. `hpa`/`hda` identify the spec slots with the decoded addresses. -/
theorem JStage3A.asidMakePoolA {ar : machine.Arch A} {nA : U64} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    {parent dest : CslotPtr} {frame fi i base : U64}
    (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
    {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s
      (.Untyped frame 12#u64 fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex (cslotAddrA parent))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s →
      specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA frame 12)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA frame 12)
    (hn : nA.val = fl4A64Platform.s2IpaBits) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hCp : ∃ pp, parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
    (hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length)) (hdr : dest.2.length ≠ 0)
    -- the decode site
    (length buf : U64) (cte : CslotPtr) (block call cd fp : Bool)
    {Ud0 Acd0 : Set U64} (D0 : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud0 Acd0 s .AsidControl ex)
    (P0 : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA cte))
    (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hx0 : exAtA ex 0 ≠ 0#u64) (hx1 : exAtA ex 1 ≠ 0#u64) (hlen2 : length ≥ 2#u64) {a0 a1 : U64}
    (ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0) (ha1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1)
    (hpa : cslotAddrA parent = exAtA ex 0) (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hiOk : vspace.decode_loop0 st s 0#u64 = ok i) (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
    (hbaseOk : (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base) (hbase : base.val = i.val * 512)
    (hlt : cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 =
      ok (core.result.Result.Ok (cslotAddrA dest)))
    (hcd : capA st s (cslotAddrA dest) = .Null) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length (cslotAddrA cte) .AsidControl
      block call cd fp buf ex ⦃ res => PoolRecPostA st ar nA AR Z H OS U Pp Tb Lv ia ie N E Rp Bf stack κ n a σ m
        parent dest frame base res ⦄ := by
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length (cslotAddrA cte)
      .AsidControl block call cd fp buf ex = (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let s2 ← obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false)
        let s3 ← st.clear_free s2 frame 4096#u64
        let s4 ← cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest)
        let s5 ← vspace.set_asid_table st s4 i frame
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) := by
    have hcu : capA st s (exAtA ex 0) = .Untyped frame 12#u64 fi false := by rw [← hpa]; exact hcp
    have hnc' : cdt.ensure_no_children st s (exAtA ex 0) = ok (core.result.Result.Ok ()) := by rw [← hpa]; exact hnc
    have e := decodePoolRunA (ar := ar) s a length buf cte block call cd fp ex hx0 hx1 hlen2 ha0 ha1 hcu hiOk hi hbaseOk
      hnc' hlt hcd
    rw [← hpa] at e
    exact e
  rw [hdec]
  exact makePool_recordA J RS hT hYAs hcO hAp hAd hcp hnc hcd hi hfree hbase hdc Dp P othT othC hn hnvm hCp hCd hdr
    (fun _ _ _ h => poolPerform_lmA h)
    (fun s5 σ1 σ' Zn Jd C hr5 => poolFinA (block := block) (call := call) (cd := cd) (fp := fp) J Jd C RS D0 P0 hSC (hdec.trans hr5) rfl)

end arm

end

end Fl4ProofsA64.P3
