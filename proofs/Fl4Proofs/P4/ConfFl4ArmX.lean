/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: FL4's `TCBSetTimer` through `fl4HandleInvocationR`**. `xc4fl_handle_setTimer` instantiates
`xc4fl_handle_rr` (`ConfFl4HandleX`) for an invoked thread cap whose label is FL4's `setTimer`: the decode is the `NdSimE` of
`decodeFl4SetTimer` (`decodeFl4SetTimer_sim`), the decoded request is always `invokeFl4TCB (setTimer ..)`, and its perform is
`invokeFl4Tcb_quiet_rr` (it changes only the reprogram flag, which no equivalence observes); the tail's premise is kept.
The helpers `xc4fl_step_sim`, `xc4fl_liftME_sim` serve the other extension arms of `ConfFl4ExtX`. [S] the first phase is over
(`firstPhase = false`), the invoked cap is a thread cap, its label is `setTimer`, and the thread's state after `setThreadState restart`
satisfies `TailOkX`. [P] `X86HwP`. No [J]/[W]. Not covered: the other extension arms (`pml4Flush`, `deriveSubframe`, breakpoints,
FPU, IRQControl issue) through the handler; `ConfFl4HandleX` takes their decode and perform as hypotheses, and its front step admits no
extra caps and no IPC buffer, so `deriveSubframe` (which needs an extra cap) reaches only its error reply.
-/
import Fl4Proofs.P4.ConfFl4HandleX
import Fl4Proofs.P4.ConfFl4ExtX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xc4fl_liftME_sim {γ β : Type} {k : γ → β} {d : SEMonad DetExt γ} {s t : State DetExt} (h : NdSimE d s t) :
    NdSimE (NonDetE.liftME k d : SEMonad DetExt β) s t := by
  unfold NonDetE.liftME
  exact NdSimE.bind h (fun _ _ => NdSimE.returnOk _ s t)

/-- FL4's decode step of an invocation without extra caps or buffer, from the decoder on the message words. -/
theorem xc4fl_step_sim {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {thread : ObjRef} (h : FrontPreX aag thread s) (fp : Bool) (cptr : CapRef) (info : MessageInfo) (slot : CslotPtr) (cap : Cap)
    (hd : ∀ args, NdSimE (fl4DecodeInvocation fp info.miLabel args cptr slot cap [] none : SEMonad DetExt Fl4Invocation) s t) :
    NdSimE (xflevStep fp cptr thread info (slot, cap, [], none) : SEMonad DetExt Fl4Invocation) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h
  have bs := getMrs_noneX hk info
  have bt := getMrs_noneX hk' info
  have sim : NdSim (getMrs thread none info : SMonad DetExt (List Message)) s t := by
    refine ⟨by rw [bs, bt], fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · rw [bs] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bt]; exact rfl⟩
    · rw [bt] at hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨rfl, by rw [bs]; exact rfl⟩
    · exact ⟨by rw [bs]; exact Set.subsingleton_singleton, fun _ => by rw [bs]; exact Set.singleton_nonempty _⟩
    · exact ⟨by rw [bt]; exact Set.subsingleton_singleton, fun _ => by rw [bt]; exact Set.singleton_nonempty _⟩
  unfold xflevStep
  dsimp only
  exact NdSimE.bind (NdSimE.liftE sim) (fun args _ => hd args)

theorem xc4fl_ext_gen {label : Data} {e : Fl4TcbExtLabel} (h : fl4TcbExtLabelOf label = some e) :
    genInvocationType label = .invalidInvocation := by
  unfold fl4TcbExtLabelOf at h
  by_contra hn
  rw [if_neg hn] at h
  cases h

/-- `setTimer` on a thread cap: the decode. -/
theorem xc4fl_dec_setTimer {fp : Bool} (hfp : fp = false) {label : Data} (hl : fl4TcbExtLabelOf label = some .setTimer)
    (args : List Data) (cptr : CapRef) (slot : CslotPtr) (p : ObjRef) (s t : State DetExt) :
    NdSimE (fl4DecodeInvocation fp label args cptr slot (.threadCap p) [] none : SEMonad DetExt Fl4Invocation) s t := by
  have hg := xc4fl_ext_gen hl
  unfold fl4DecodeInvocation
  dsimp only
  rw [if_neg (by simp [hfp])]
  unfold fl4DecodeTcbInvocation
  rw [if_neg (by rw [hg]; intro h; cases h), hl]
  dsimp only
  unfold decodeFl4TcbExt
  exact xc4fl_liftME_sim (decodeFl4SetTimer_sim args p)

/-- The decoded request of `setTimer` is `invokeFl4TCB (setTimer ..)`. -/
theorem xc4fl_shape_setTimer {fp : Bool} (hfp : fp = false) {label : Data} (hl : fl4TcbExtLabelOf label = some .setTimer)
    (args : List Data) (cptr : CapRef) (slot : CslotPtr) (p : ObjRef) (σ : State DetExt) {y : Except SyscallError Fl4Invocation × State DetExt}
    (hy : y ∈ ((fl4DecodeInvocation fp label args cptr slot (.threadCap p) [] none : SEMonad DetExt Fl4Invocation) σ).1)
    {oper : Fl4Invocation} (ho : y.1 = Except.ok oper) : ∃ d b, oper = .invokeFl4TCB (.setTimer p d b) := by
  have hg := xc4fl_ext_gen hl
  unfold fl4DecodeInvocation at hy
  dsimp only at hy
  rw [if_neg (by simp [hfp])] at hy
  unfold fl4DecodeTcbInvocation at hy
  rw [if_neg (by rw [hg]; intro h; cases h), hl] at hy
  dsimp only at hy
  obtain ⟨z, hz, e⟩ := (xc4fl_liftME_mem _ _ σ y).mp hy
  unfold decodeFl4TcbExt at hz
  unfold decodeFl4SetTimer at hz
  rcases bindE_mem hz with ⟨a, s1, h1, h2⟩ | ⟨er, s1, h1, h2⟩
  · obtain ⟨ez, -⟩ := Prod.mk.inj (returnOkE_mem h2)
    rw [e] at ho
    simp only [ez, Except.map] at ho
    exact ⟨_, _, (Except.ok.inj ho).symm⟩
  · rw [h2] at e
    rw [e] at ho
    cases ho

/-- **`TCBSetTimer` through `fl4HandleInvocationR`.** -/
theorem xc4fl_handle_setTimer [X86HwP] {aag : PASX L} {l : L} {rep calling blocking canDonate : Bool} {cptr : CapRef}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (front : FrontPreX aag s.curThread s) (refT : PasRefined aag t)
    (reply : calling = true → RfkPreX s.curThread s ∧ RfkPreX s.curThread t) (tail : TailOkX aag calling s.curThread s)
    (fault : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ f, (Except.error f, s) ∈ ((frontX s.curThread cptr info : FMonad DetExt _) s).1 →
        FaultArmPreX aag blocking s.curThread f s t)
    (hcap : ∀ info, (info, s) ∈ ((getMessageInfo s.curThread : SMonad DetExt MessageInfo) s).1 →
      ∀ slot cap, (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot s.curThread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
        ∃ p, cap = .threadCap p ∧ fl4TcbExtLabelOf info.miLabel = some .setTimer)
    (hT : ∀ s1, ((), s1) ∈ ((setThreadState s.curThread .restart : SMonad DetExt Unit) s).1 → TailOkX aag calling s.curThread s1) :
    ERun aag l (fl4HandleInvocationR rep calling blocking canDonate false cptr : PMonad DetExt Unit) s t := by
  refine xc4fl_handle_rr hI hA
    { front := front, refT := refT, reply := reply, tail := tail, fault := fault, dec := ?_, perf := ?_ }
  · intro info hm slot cap hlk
    obtain ⟨p, rfl, hl⟩ := hcap info hm slot cap hlk
    exact xc4fl_step_sim hI hA front false cptr info slot _ (fun args => xc4fl_dec_setTimer rfl hl args cptr slot p s t)
  · intro info hm slot cap oper hlk hd s1 t1 g1 g2 hI1 hA1
    obtain ⟨p, rfl, hl⟩ := hcap info hm slot cap hlk
    have shape : ∃ d b, oper = .invokeFl4TCB (.setTimer p d b) := by
      unfold xflevStep at hd
      dsimp only at hd
      obtain ⟨z, hz, k⟩ := xflev_memE.mp hd
      obtain ⟨w, hw, rfl⟩ := xflev_liftE_mem.mp hz
      exact xc4fl_shape_setTimer rfl hl w.1 cptr slot p w.2 k rfl
    obtain ⟨d, b, rfl⟩ := shape
    refine ⟨invokeFl4Tcb_quiet_rr hI1 hA1 _ trivial, fun reply s2 p1 => ?_⟩
    change (Except.ok reply, s2) ∈ ((invokeFl4Tcb (.setTimer p d b) : PMonad DetExt (List Data)) s1).1 at p1
    unfold invokeFl4Tcb at p1
    obtain ⟨a, sa, ha, e⟩ := liftE_mem p1
    obtain ⟨-, e2⟩ := Prod.mk.inj e
    obtain ⟨⟨v, s3⟩, h1, h2⟩ := bind_mem ha
    obtain ⟨-, e1⟩ := h1
    obtain ⟨⟨u, s4⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨-, e3⟩ := Prod.mk.inj (show (u, s4) = ((), { s3 with reprogramTimer := s3.reprogramTimer || v }) from h3)
    obtain ⟨-, es⟩ := Prod.mk.inj (pure_mem h4)
    obtain ⟨x, hk, hsc, hbuf⟩ := hT s1 g1
    have ek : s2.kheap = s1.kheap := by
      rw [e2, es, e3, show s3 = s1 from e1]
    exact ⟨x, by rw [ek]; exact hk, hsc, hbuf⟩

end

end Fl4Proofs.P4
