/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, the world of the IPC-buffer witnesses**: a sender and a receiver of the subject, each with an
IPC buffer in its own user data page; one byte of the sender's buffer word 5 is non-zero; the two worlds differ at the hidden thread.
The sender's registers and fault are parameters. Here: `PasRefined`, the equivalences, and the facts about the two buffers. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitUtX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- The sender's and the receiver's buffer pages, and their threads. -/
def xwibf_ps : ObjRef := 0x100000#64
def xwibf_pr : ObjRef := 0x102000#64
def xwibf_s : ObjRef := 0xA90000#64
def xwibf_r : ObjRef := 0xA91000#64

def xwibf_frame (p : ObjRef) : Cap := .archObjectCap (.pageCap false p vmReadWrite .vmNoMap .x64SmallPage none)
def xwibf_tcb (p : ObjRef) (ar : ArchTcb) (fl : Option Fault) : Tcb :=
  { defaultTcb xwp_loD with tcbState := .running, tcbIpcframe := xwibf_frame p, tcbArch := ar, tcbFault := fl }
def xwibf_rt : Tcb := xwibf_tcb xwibf_pr (defaultTcb xwp_loD).tcbArch none
def xwibf_extra (st : Tcb) : List (ObjRef × KernelObject) :=
  [(xwibf_ps, .archObj (.dataPage false .x64SmallPage)), (xwibf_pr, .archObj (.dataPage false .x64SmallPage)),
   (xwibf_s, .tcb st), (xwibf_r, .tcb xwibf_rt)]
def xwibf_um : Word → Word8 := fun a => if a = 0x100028#64 then 1 else 0
def xwibf_B (st : Tcb) (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwibf_extra st)
def xwibf_S (st : Tcb) (q : Priority) : State DetExt := setUm (xwibf_B st q) xwibf_um

theorem xwibf_range {b a : ObjRef} (hb : b = xwibf_ps ∨ b = xwibf_pr) (h : a ∈ ptrRange b 12) : a ∉ xwp_hiObjs := by
  obtain ⟨h1, h2⟩ := h
  simp only [xwp_hiObjs, List.mem_cons, List.not_mem_nil, or_false]
  rcases hb with rfl | rfl <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> revert h1 h2 <;> decide

theorem xwibf_capL {t p : ObjRef} (ht : wAagSX.objAbs t = ExL.lo) (hp : p = xwibf_ps ∨ p = xwibf_pr) :
    xww_CapL wAagSX t (xwibf_frame p) := by
  refine ⟨fun q hq => ?_, fun q hq => (by simp [xwibf_frame, untypedRange] at hq), fun r rr h => (by cases h),
    fun i hi => (by simp [xwibf_frame, capIrqsControlled] at hi), fun a h => ?_, fun f l o h => (by cases h), fun h => (by cases h)⟩
  · have m : q ∈ ptrRange p 12 := hq
    rw [ht]
    exact xwp_lo (xwibf_range hp m)
  · cases h
    intro x hx
    simp [acapAsid] at hx

/-- A thread of the world is fine whatever its registers and fault. -/
theorem xwibf_tcbOk {t p : ObjRef} (ht : wAagSX.objAbs t = ExL.lo) (hp : p = xwibf_ps ∨ p = xwibf_pr) (ar : ArchTcb)
    (fl : Option Fault) : xws_Ok t (.tcb (xwibf_tcb p ar fl)) := by
  refine ⟨by simp [xww_ObjL, xwibf_tcb, defaultTcb, tcbStToAuth, xwp_domLo, ht], fun i c e => ?_⟩
  have : c = xwibf_frame p ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xwibf_tcb, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · exact xwibf_capL ht hp
  · exact xws_null _

theorem xwibf_loS : wAagSX.objAbs xwibf_s = ExL.lo := xwp_lo (by decide)
theorem xwibf_loR : wAagSX.objAbs xwibf_r = ExL.lo := xwp_lo (by decide)

theorem xwibf_ok (ar : ArchTcb) (fl : Option Fault) (q : Priority) {p : ObjRef} {ko : KernelObject}
    (h : (xwibf_B (xwibf_tcb xwibf_ps ar fl) q).kheap p = some ko) : xws_Ok p ko := by
  have m := xww_mem (show (xww_objs q ++ xwibf_extra (xwibf_tcb xwibf_ps ar fl)).lookup p = some ko from h)
  rcases List.mem_append.mp m with m | m
  · exact xws_cleanOk (xww_objsOk q _ m)
  simp only [xwibf_extra, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact xws_cleanOk ⟨trivial, trivial⟩
  · exact xws_cleanOk ⟨trivial, trivial⟩
  · exact xwibf_tcbOk xwibf_loS (Or.inl rfl) ar fl
  · exact xwibf_tcbOk xwibf_loR (Or.inr rfl) _ _

theorem xwibf_pasB (ar : ArchTcb) (fl : Option Fault) (q : Priority) : PasRefined wAagSX (xwibf_B (xwibf_tcb xwibf_ps ar fl) q) :=
  xws_refined (fun _ _ h => xwibf_ok ar fl q h) rfl rfl rfl

theorem xwibf_joint (ar : ArchTcb) (fl : Option Fault) :
    ReadsEquivX wAagSX (xwibf_S (xwibf_tcb xwibf_ps ar fl) 0) (xwibf_S (xwibf_tcb xwibf_ps ar fl) 1) ∧
      AffectsEquivX wAagSX ExL.lo (xwibf_S (xwibf_tcb xwibf_ps ar fl) 0) (xwibf_S (xwibf_tcb xwibf_ps ar fl) 1) := by
  have ne : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  have j : xwe_Joint (xwibf_B (xwibf_tcb xwibf_ps ar fl) 0) (xwibf_B (xwibf_tcb xwibf_ps ar fl) 1) :=
    xwe_joint (fun p hp => xwe_lookup 0 1 _ p hp) (xwibf_pasB ar fl 0) (xwibf_pasB ar fl 1)
      (fun e => ne (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e))
  obtain ⟨-, -, r, af, -⟩ := j
  exact ⟨xix_reads_setUm r _ _ fun _ _ => rfl, xix_affects_setUm af _ _ fun _ _ _ => rfl⟩

theorem xwibf_ks (st : Tcb) (q : Priority) : (xwibf_S st q).kheap xwibf_s = some (.tcb st) := rfl
theorem xwibf_kr (st : Tcb) (q : Priority) : (xwibf_S st q).kheap xwibf_r = some (.tcb xwibf_rt) := rfl

theorem xwibf_buf (p : ObjRef) (hp : p = xwibf_ps ∨ p = xwibf_pr) (ar : ArchTcb) (fl : Option Fault) (b : Bool) :
    ipcBufOf b (xwibf_tcb p ar fl) = some p := by
  have e : p + ((xwibf_tcb p ar fl).tcbIpcBuffer &&& mask (pageBitsForSize .x64SmallPage)) = p := by
    have z : (xwibf_tcb p ar fl).tcbIpcBuffer = 0 := rfl
    rw [z]
    rcases hp with rfl | rfl <;> decide
  unfold ipcBufOf
  show (if vmReadWrite ⊆ vmReadWrite ∨ _ then _ else _) = _
  rw [if_pos (Or.inl (Set.Subset.refl _))]
  exact congrArg some e

/-- Every word of the receiver's buffer is aligned and in its user page. -/
theorem xwibf_words (st : Tcb) (q : Priority) {k : Nat} (hk : k < 128) :
    (bufAddr xwibf_pr k).toNat % 8 = 0 ∧ inUserFrame (bufAddr xwibf_pr k) (xwibf_S st q) := by
  have al : ∀ k, k < 128 → (bufAddr xwibf_pr k).toNat % 8 = 0 := by decide
  have pg : ∀ k, k < 128 → bufAddr xwibf_pr k &&& ~~~(mask (pageBitsForSize .x64SmallPage)) = xwibf_pr := by decide
  refine ⟨al k hk, .x64SmallPage, ?_⟩
  rw [pg k hk]
  rfl

theorem xwibf_sread : ∀ a ∈ ptrRange xwibf_ps msgAlignBits, wAagSX.canRead a := fun a ha => by
  refine xwp_read (p := a) (xwibf_range (Or.inl rfl) ?_)
  rw [msgAlignBits_eq] at ha
  exact ⟨ha.1, lt_of_lt_of_le ha.2 (by decide)⟩

theorem xwibf_snw : xwibf_ps.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 := by
  rw [msgAlignBits_eq]; decide

end

end Fl4Proofs.P4
