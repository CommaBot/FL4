/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, the IPC witness gate 3, part 1: the world and its receive slot** (used by
`ConfWitIpcCapsX`).

`xwk_S q`: the thread `xwp_t1` has a root CNode `xwk_cn` (slot `[00]` the root cap itself, slot `[01]` empty, slot `[10]` a
notification cap) and a receive buffer in a user page whose cap-transfer words name root `0`, index `1`, depth `64`. The two runs
differ in the hidden thread's priority: entries `PasRefined`, related, `s ≠ t`; `getReceiveSlots` returns slot `[01]`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCapsX3
import Fl4Proofs.P4.ConfWitCsX
import Fl4Proofs.P3.Lookup
import Fl4Proofs.P3.EpRecvSend

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwk_cn : ObjRef := 0xA60000#64
def xwk_rb : ObjRef := 0xA50000#64
def xwk_guard : List Bool := List.replicate 62 false
def xwk_root : Cap := .cnodeCap xwk_cn 2 xwk_guard
def xwk_nc : Cap := .notificationCap xwp_n1 0 ∅
def xwk_src : CslotPtr := (xwk_cn, [true, false])
def xwk_dst : CslotPtr := (xwk_cn, [false, true])
def xwk_cs : CnodeContents := fun ix =>
  if ix.length = 2 then some (if ix = [false, false] then xwk_root else if ix = [true, false] then xwk_nc else .nullCap) else none
def xwk_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := xwk_root }
def xwk_objs (q : Priority) : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb xwk_tcb) :: (xwk_cn, .cnode 2 xwk_cs) :: (xwk_rb, .archObj (.dataPage false .x64SmallPage)) :: xww_objs q
/-- The cap-transfer words of the buffer: root `0`, index `1`, depth `64`. -/
def xwk_um : Word → Word8 := fun a => if a = 0xA503F0#64 then 1 else if a = 0xA503F8#64 then 64 else 0
def xwk_S (q : Priority) : State DetExt := setUm (xww_state (xwk_objs q)) xwk_um

theorem xwk_loCn : wAagSX.objAbs xwk_cn = ExL.lo := xwp_lo (by decide)
theorem xwk_loN : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
theorem xwk_lo1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)

theorem xwk_capRoot {p : ObjRef} (hp : wAagSX.objAbs p = ExL.lo) : xww_CapL wAagSX p xwk_root := by
  constructor <;> simp [xwk_root, objRefsAc, objRefs, untypedRange, capIrqsControlled, hp, xwk_loCn]

theorem xwk_capNc : xww_CapL wAagSX xwk_cn xwk_nc := by
  constructor <;> simp [xwk_nc, objRefsAc, objRefs, untypedRange, capIrqsControlled, xwk_loN, xwk_loCn]

theorem xwk_ok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwk_S q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xwk_objs q).lookup p = some ko from h)
  rcases List.mem_cons.mp m with e | m
  · cases e
    have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
    refine ⟨by simp [xww_ObjL, xwk_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, xwk_lo1, a2, xwk_loN], fun i c e => ?_⟩
    have : c = xwk_root ∨ c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwk_tcb, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · exact xwk_capRoot xwk_lo1
    · exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine ⟨trivial, fun i c e => ?_⟩
    have : c = xwk_root ∨ c = xwk_nc ∨ c = .nullCap := by
      simp only [capOf, xwk_cs] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl | rfl
    · exact xwk_capRoot xwk_loCn
    · exact xwk_capNc
    · exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e; exact xws_cleanOk ⟨trivial, trivial⟩
  exact xws_cleanOk (xww_objsOk q _ m)

theorem xwk_pas (q : Priority) : PasRefined wAagSX (xwk_S q) := xws_refined (fun _ _ h => xwk_ok q h) rfl rfl rfl

theorem xwk_t2k (q : Priority) : (xwk_S q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl

/-- The entry pair: related and different. -/
theorem xwk_entry : ReadsEquivX wAagSX (xwk_S 0) (xwk_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xwk_S 0) (xwk_S 1) ∧
    xwk_S 0 ≠ xwk_S 1 := by
  have ne : (0 : Priority) ≠ 1 := by decide
  have j : xwe_Joint (xww_state (Z := DetExt) (xwk_objs 0)) (xww_state (xwk_objs 1)) := by
    refine xwe_joint (fun p h => ?_) (xws_refined (fun _ _ h => xwk_ok 0 h) rfl rfl rfl)
      (xws_refined (fun _ _ h => xwk_ok 1 h) rfl rfl rfl) (fun e => ?_)
    · have e := xwe_lookup 0 1 [] p h
      rw [List.append_nil, List.append_nil] at e
      simp only [xwk_objs, List.lookup_cons, e]
    · let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
      exact ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)
  refine ⟨xix_reads_setUm j.2.2.1 _ _ (fun _ _ => rfl), xix_affects_setUm j.2.2.2.1 _ _ (fun _ _ _ => rfl), fun e => ?_⟩
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

/-! ### The receive slot -/

theorem xwk_catch_ok {α : Type} {m : NonDetE (State DetExt) Unit α} {h : Unit → NonDet (State DetExt) α} {s : State DetExt} {a : α}
    (hm : m.run s = ({(.ok a, s)}, False)) : NonDetE.catch m h s = ({(a, s)}, False) := by
  unfold NonDetE.catch
  show (ExceptT.run m >>= _) s = _
  rw [Fl4Proofs.P3.nd_bind_single hm]
  rfl

theorem xwk_unify_ok {F α : Type} {m : NonDetE (State DetExt) F α} {s : State DetExt} {a : α}
    (hm : m.run s = ({(.ok a, s)}, False)) : (unifyFailure m).run s = ({(.ok a, s)}, False) := by
  unfold unifyFailure NonDetE.handleE
  rw [ExceptT.run_mk]
  show (ExceptT.run m >>= _) s = _
  rw [Fl4Proofs.P3.nd_bind_single hm]
  rfl

theorem xwk_wf : wellFormedCnodeN 2 xwk_cs := by
  unfold wellFormedCnodeN
  ext x
  simp only [dom, xwk_cs, Set.mem_setOf_eq]
  split_ifs <;> simp_all

theorem xwk_getRoot (q : Priority) : getCap (Z := DetExt) (xwk_cn, [false, false]) (xwk_S q) = ({(xwk_root, xwk_S q)}, False) :=
  Fl4Proofs.P3.getCap_cnode (r := 2) (cs := xwk_cs) rfl xwk_wf rfl
theorem xwk_getSrc (q : Priority) : getCap (Z := DetExt) xwk_src (xwk_S q) = ({(xwk_nc, xwk_S q)}, False) :=
  Fl4Proofs.P3.getCap_cnode (r := 2) (cs := xwk_cs) rfl xwk_wf rfl
theorem xwk_getDst (q : Priority) : getCap (Z := DetExt) xwk_dst (xwk_S q) = ({(.nullCap, xwk_S q)}, False) :=
  Fl4Proofs.P3.getCap_cnode (r := 2) (cs := xwk_cs) rfl xwk_wf rfl

theorem xwk_walk (q : Priority) (w : Word) (slot : List Bool) (hg : xwk_guard <+: toBl w) (hs : ((toBl w).drop 62).take 2 = slot)
    (hl : (toBl w).length = 64) :
    (resolveAddressBits' (Z := DetExt) (xwk_root, toBl w)).run (xwk_S q) = ({(.ok ((xwk_cn, slot), []), xwk_S q)}, False) := by
  have g : xwk_guard.length = 62 := by simp [xwk_guard]
  have h := Fl4Proofs.P3.rab_last (Z := DetExt) xwk_cn 2 xwk_guard (toBl w) (xwk_S q) (by omega) hg (by omega)
    (List.drop_eq_nil_of_le (by omega))
  rw [g, hs] at h
  exact h

theorem xwk_slots (q : Priority) :
    getReceiveSlots (Z := DetExt) xwp_t1 (some xwk_rb) (xwk_S q) = ({([xwk_dst], xwk_S q)}, False) := by
  have hal : ∀ k, k < 128 → (bufAddr xwk_rb k).toNat % 8 = 0 := by decide
  have w0 : loadWordAt xwk_um (bufAddr xwk_rb 125) = 0#64 := by decide
  have w1 : loadWordAt xwk_um (bufAddr xwk_rb 126) = 1#64 := by decide
  have w2 : loadWordAt xwk_um (bufAddr xwk_rb 127) = 64#64 := by decide
  have hct := xcp_loadCapTransfer_eq (σ := xwk_S q) hal
  rw [show (xwk_S q).machineState.underlyingMemory = xwk_um from rfl, w0, w1, w2] at hct
  unfold getReceiveSlots
  dsimp only
  rw [Fl4Proofs.P3.nd_bind_single hct]
  unfold emptyOnFailure
  refine xwk_catch_ok ?_
  have look : (lookupCap (Z := DetExt) xwp_t1 (dataToCptr (0#64))).run (xwk_S q) = ({(.ok xwk_root, xwk_S q)}, False) := by
    have th : (lookupSlotForThread (Z := DetExt) xwp_t1 (toBl (0#64 : Word))).run (xwk_S q) =
        ({(.ok ((xwk_cn, [false, false]), []), xwk_S q)}, False) := by
      rw [Fl4Proofs.P3.lookupSlotForThread_eq (tcb := xwk_tcb) (t := xwp_t1) rfl]
      exact xwk_walk q _ _ (by decide) (by decide) (by decide)
    unfold lookupCap
    rw [show dataToCptr (0#64) = toBl (0#64 : Word) from rfl, Fl4Proofs.P3.run_bind_ok th]
    exact Fl4Proofs.P3.run_liftE (xwk_getRoot q)
  rw [Fl4Proofs.P3.run_bind_ok (xwk_unify_ok look)]
  have tgt : (lookupTargetSlot (Z := DetExt) xwk_root (dataToCptr (1#64)) (unat (64#64 : Word))).run (xwk_S q) =
      ({(.ok xwk_dst, xwk_S q)}, False) := by
    have e : unat (64#64 : Word) = 64 := by decide
    have l : (toBl (1#64 : Word)).length = 64 := by decide
    rw [e, show dataToCptr (1#64) = toBl (1#64 : Word) from rfl]
    have w := xwk_walk q 1#64 [false, true] (by decide) (by decide) l
    exact Fl4Proofs.P3.lsfco_walk (Z := DetExt) false xwk_root (toBl (1#64 : Word)) 64 (xwk_S q) rfl (by decide)
      (e := .ok ((xwk_cn, [false, true]), [])) (by rw [l]; exact w)
  rw [Fl4Proofs.P3.run_bind_ok (xwk_unify_ok tgt), Fl4Proofs.P3.run_bind_ok (Fl4Proofs.P3.run_liftE (xwk_getDst q))]
  simp only [NonDetE.whenE, ne_eq, not_true_eq_false, if_false]
  rw [xcp_pure_bind]
  rfl

end

end Fl4Proofs.P4
