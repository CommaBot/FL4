/-
P4 (DESIGN.md §9), confidentiality **C5, the front end of a system call** (l4v `handle_invocation_reads_respects`, the lookup phase).

For the invoking thread `t` of the subject's label, whose TCB `x` exists (single-state fact `hk`), the reads of the first phase of `handleInvocation` behave identically in two `ReadsEquiv`-related states:
`getMessageInfo_sim`, `lookupIpcBuffer_sim` (the TCB is the same in both: `tcb_eq_owned`), `getMrs_sim` (the register part from the TCB, the buffer words by `loadWordOffs_sim`), and
`frontM_sim` for the `mFault` phase (`capFaultOnFailure (lookupCapAndSlot)`, `lookupIpcBuffer`, `lookupExtraCaps`).

Single-state premise `hsb`: the invoker's IPC buffer, if it has one, is aligned, does not wrap and is readable (`lookupIpcBuffer_send_buf` supplies the last two). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSysRR
import Fl4ProofsA64.P4.ConfExtraLookup
import Fl4ProofsA64.P4.ConfDecodeSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

theorem NdSim.of_one {S α : Type} {m : NonDet S α} {a : α} {s s' : S} (h : m s = ({(a, s)}, False)) (h' : m s' = ({(a, s')}, False)) :
    NdSim m s s' := by
  have key : ∀ u : S, ∀ x ∈ (({(a, u)}, False) : Set (α × S) × Prop).1, x = (a, u) := fun u x hx => hx
  unfold NdSim NdDet
  rw [h, h']
  refine ⟨Iff.rfl, fun x hx => ?_, fun x hx => ?_, ⟨Set.subsingleton_singleton, fun _ => Set.singleton_nonempty _⟩,
    ⟨Set.subsingleton_singleton, fun _ => Set.singleton_nonempty _⟩⟩
  · rw [key s x hx]; exact ⟨rfl, Set.mem_singleton _⟩
  · rw [key s' x hx]; exact ⟨rfl, Set.mem_singleton _⟩

theorem tcb_eq_owned (aag : PASA L) (l : L) {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) : s.kheap t = s'.kheap t :=
  kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown))

theorem getMessageInfo_sim (aag : PASA L) (l : L) {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) {x : Tcb} (hk : s.kheap t = some (.tcb x)) :
    NdSim (getMessageInfo t : SMonad Z MessageInfo) s s' :=
  NdSim.of_one (getMessageInfo_eqAD hk) (getMessageInfo_eqAD (by rw [← tcb_eq_owned aag l hI hA hown]; exact hk))

theorem lookupIpcBuffer_sim (aag : PASA L) (l : L) {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) {x : Tcb} (hk : s.kheap t = some (.tcb x)) (b : Bool) :
    NdSim (lookupIpcBuffer b t : SMonad Z (Option ObjRef)) s s' :=
  NdSim.of_one (lookupIpcBuffer_eqAD hk b) (lookupIpcBuffer_eqAD (by rw [← tcb_eq_owned aag l hI hA hown]; exact hk) b)

theorem getMrs_sim (aag : PASA L) (l : L) {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') {t : ObjRef}
    (hown : aag.objAbs t = aag.subject) (buf : Option ObjRef) (mi : MessageInfo)
    (hsb : ∀ b, buf = some b → b.toNat % 2 ^ msgAlignBits = 0 ∧ b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a) :
    NdSim (getMrs t buf mi : SMonad Z (List Message)) s s' := by
  have hg := threadGet_sim (f := archTcbGetRegisters ∘ Tcb.tcbArch) (tcb_eq_owned aag l hI hA hown) (s := s) (s' := s')
  cases buf with
  | none =>
    unfold getMrs
    dsimp only
    exact NdSim.bind hg (fun _ _ => NdSim.bind (NdSim.pure _ s s') (fun _ _ => NdSim.bind (NdSim.pure _ s s') (fun _ _ => NdSim.pure _ s s')))
  | some b =>
    obtain ⟨hal, hnw, hrd⟩ := hsb b rfl
    have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
    have hal' : b.toNat % 8 = 0 := by rw [h2] at hal; omega
    unfold getMrs
    dsimp only
    refine NdSim.bind hg (fun _ _ => NdSim.bind (NdSim.pure _ s s') (fun _ _ => NdSim.bind (NdSim.mapM _ (fun x hx => ?_)) (fun _ _ => NdSim.pure _ s s')))
    rw [List.mem_range'_1] at hx
    have hx128 : x < 128 := by
      have h1 : msg_registers.length = 4 := rfl
      have h3 : msgMaxLength = 120 := rfl
      omega
    exact loadWordOffs_sim aag hI b x (bufAddr_align (by simpa [bufAddr] using hal') x hx128) (fun i hi => bufWord_readable hnw hrd hx128 hi)

/-- The `mFault` phase of `handleInvocation` (the same term as in `Syscall.lean`). -/
def frontM (thread : ObjRef) (cptr : CapRef) (info : MessageInfo) :
    FMonad Z (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef) := do
  let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot thread cptr
  let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
  let extracaps ← lookupExtraCaps thread buffer info
  NonDetE.returnOk (slot, cap, extracaps, buffer)

/-- **The `mFault` phase respects the equivalence** (module docstring). -/
theorem frontM_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    {t : ObjRef} (hown : aag.objAbs t = aag.subject) {x : Tcb} (hk : s.kheap t = some (.tcb x)) (cptr : CapRef) (info : MessageInfo)
    (hmi : unat info.miExtraCaps ≤ 3)
    (hsb : ∀ b, ipcBufOfA false x = some b → b.toNat % 2 ^ msgAlignBits = 0 ∧ b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a) :
    NdSimE (frontM t cptr info : FMonad Z (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) s s' := by
  unfold frontM capFaultOnFailure
  refine NdSimE.bind (NdSimE.handleE (lookupCapAndSlot_sim aag l hp hI hA hown cptr) (fun _ _ => NdSimE.throwError _ s s')) (fun p _ => ?_)
  obtain ⟨cap, slot⟩ := p
  refine NdSimE.bind (NdSimE.liftE (lookupIpcBuffer_sim aag l hI hA hown hk false)) (fun buf hb => ?_)
  have hbuf : buf = ipcBufOfA false x := by
    obtain ⟨b0, s0, h0, e0⟩ := liftE_mem hb
    rw [lookupIpcBuffer_eqAD hk false] at h0
    have e1 := Prod.mk.inj (Set.mem_singleton_iff.mp h0)
    have e2 := Except.ok.inj (Prod.mk.inj e0).1
    rw [e2, e1.1]
  refine NdSimE.bind (lookupExtraCaps_sim aag l hp hI hA hown info hmi (fun b hb' => hsb b (hbuf ▸ hb'))) (fun _ _ => NdSimE.returnOk _ s s')

end

end Fl4ProofsA64.P4
