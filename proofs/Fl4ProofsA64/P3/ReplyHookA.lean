/-
P3 (AArch64, delete hooks W3 Reply): **the Reply finaliser hook at a state**: the `reply_remove` arm
(`finHookReplyA_removeA`) and the assembly over all arms (`finHookReplyA`): non-final or null thread (no-op), caller
blocked on receive (`cancel_ipc`), caller blocked on reply (`reply_remove`); no other state (`replyCallerA`).

TEMPORARY [J] premises, to be discharged by the batched record edit #4: `StackBlkA` (weak `vr`), `EpQueuedA`
(blocked ⇒ queued), `RunVcpuInv`.
[P] `hA`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.ReplyHookRecvArmA
import Fl4ProofsA64.P3.ReplyHookRemoveA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The Reply finaliser hook at a state, `reply_remove` arm** (`reply_remove`; module docstring). -/
theorem finHookReplyA_removeA {ipa : U64} (s0 : S) (hA : P0.ArchTotal ar) (h1 : fl4A64Platform.numNodes = 1)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    {G : MdbGhostA} {sl : CslotPtr} {p : U64} {g : Bool} {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Reply p g)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Reply p g) ac)
    (hf : f = true ↔ isFinalCap' ac σ) (hft : f = true)
    (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrply : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY)
    -- TEMPORARY [J] (record edit #4): `RunVcpuInv`
    (htmp : ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : McState),
      JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m → RunVcpuInv st H.tcbs s) :
    objects.finalise_cap st ar s a (.Reply p g) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Reply p g ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  subst hft
  have eac : ac = absCapA (.Reply p g) := hac.symm
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, hPA, hZT, hBH, hCT⟩ := W
  have hrv := htmp Q R hw Ac Bf stack m J
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hH : H p = some .reply := (J.capTy _ hOSx).2.2.1 p g hc
  have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
  have unread : ¬ S1aR2Reads (capability.Cap.Reply p g) := fun h => h
  have ht : L.mem s (Endp.rTcbA p) ∈ Z.T := (J.replyCallerA hH h0).1
  obtain ⟨x, hk, hx⟩ := J.ep.tcb _ ht
  obtain ⟨ro, hs⟩ := tsCode_five (ts := x.tcbState) (by
    rw [← hx.st, hrply]; unfold sched.TS_BLOCKED_ON_REPLY; rfl)
  have ero : ro = specPtr p := by
    have back := J.blkA.2.2.1.2.1.back p hH (by show L.mem s (Endp.rTcbA p) ≠ 0#u64; exact h0)
    have hip : L.mem s (tReplyA (L.mem s (Endp.rTcbA p))) = p := back.2.2.1
    rw [← hx.reply ro hs, hip]
  subst ero
  obtain ⟨xr, hkr, hrb⟩ := J.ep.reply p hp
  have hback : xr.replyTcb = some (specPtr (L.mem s (Endp.rTcbA p))) := by rw [hrb, optRef_ne h0]
  rw [fin_cap_eq_obj (by simp)]
  have eprog : objects.finalise_cap_object st ar s a (.Reply p g) true = (do
      let (s1, a1) ← ipc.reply_remove st ar s a p (L.mem s (Endp.rTcbA p))
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
    have et : obj.Reply.tcb st p s = ok (L.mem s (Endp.rTcbA p)) :=
      eq_of_spec_fd (obj.Reply.tcb.spec (L := L) s p)
    have en : obj.Tcb.is_null (L.mem s (Endp.rTcbA p)) = ok false :=
      (eq_of_spec_fd (obj.Tcb.is_null.spec _)).trans (by simp [h0])
    have es : obj.Tcb.state st (L.mem s (Endp.rTcbA p)) s = ok sched.TS_BLOCKED_ON_REPLY :=
      (eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)).trans (congrArg ok hrply)
    simp only [objects.finalise_cap_object, ↓reduceIte, et, en, es, bind_ok, Bool.false_eq_true]
  rw [eprog]
  refine WP.spec_bind (J.replyRemove_recA (ar := ar) hA hH h0 hrply hCs h1 hrv) ?_
  rintro ⟨s', a'⟩ ⟨ha, σ', Q', R', stack', hsp, J', k, kb, cpu, F, vc, hz, off⟩
  dsimp only at ha J' k kb cpu vc hz ⊢
  subst ha
  refine (WP.spec_ok ((capability.Cap.Null, capability.Cap.Null), s', a')).2 ?_
  have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => k.capA hy
  have hc' : capA st s' (cslotAddrA sl) = .Reply p g := (caps _ hOSx).trans hc
  have hmem : ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ') ∈
      (fl4FinaliseCap (Z := Unit) ac true σ).1 := by
    rw [eac]
    simp only [absCapA]
    rw [fl4FinaliseCap_plainA (by intro h; exact h)]
    refine mem_bindA.2 ⟨((), σ'), ?_, rfl⟩
    refine mem_bindA.2 ⟨(some (specPtr (L.mem s (Endp.rTcbA p))), σ), by rw [getReplyTcb_eq hkr, hback]; rfl, ?_⟩
    dsimp only
    refine mem_bindA.2 ⟨(x.tcbState, σ), by rw [getThreadState_eq hk]; rfl, ?_⟩
    dsimp only
    rw [hs]
    dsimp only
    rw [hsp]
    exact rfl
  have D' : DStateA st Z.th OS s' σ' G := DStateA.keepOSA (Z := { Z with G := G, Q := Q', R := R', hw := hw }) D J' k
  -- the reply is on no stack any more
  have hdet' : ∀ q y n', σ'.kheap q = some (.schedContext y n') → specPtr p ∉ y.scReplies := by
    intro q y n' hq hm
    obtain ⟨c, hcc, rfl⟩ := J'.scCov q y n' hq
    obtain ⟨⟨x1, k1, hx1, hL⟩, -⟩ := J'.reply.stackRel c hcc
    rw [hq] at hx1
    cases hx1
    rw [hL, List.mem_map] at hm
    obtain ⟨r, hr, e⟩ := hm
    exact off c hcc (specPtr_inj e ▸ hr)
  have rd : (DelRdA st Rv s' a' σ' G (cslotAddrA sl) ∧ RdThA st OS s' (cslotAddrA sl)) ∧
      J7LA st (J7R2xA st ar ipa (cslotAddrA sl)) { Z with G := G, Q := Q', R := R', hw := hw } H OS s' σ' m := by
    refine ⟨⟨⟨fun r g' h _ => ?_, fun r g' h => (by rw [hc'] at h; cases h),
      fun v h => (by rw [hc'] at h; cases h)⟩, rdThA_of_ne fun t h => by rw [hc'] at h; cases h⟩,
      J'.j7.pinUnreadA (by rw [hc']; exact unread)⟩
    rw [hc'] at h
    cases h
    exact ⟨hdet', hz⟩
  have W' : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)) s' a' σ' G :=
    ⟨⟨kb.trans hcore.1, cpu.trans hcore.2⟩, ⟨Q', R', hw, Ac, Bf, stack', m, J'.mapJ7A fun _ _ => trivial⟩,
      ParentAdjA.keepOS D.lk k hPA,
      ZombieTcbNoVcpuA.keepA caps J.zombieTcb (fun t ht => vc t (J.tcbs ▸ ht)) hZT,
      bufHold_sameA st hBH caps, ctOff_sameA st hCT kb caps⟩
  exact ⟨rfl, trivial, trivial, σ', G, ⟨true, hf, hmem⟩, D', hc', fun y hy _ => Or.inl (caps y hy),
    ⟨fun h => absurd (Or.inl rfl) h, fun _ => W'⟩, fun _ => ⟨rd.1, m, rd.2⟩, fun _ _ _ h => by cases h⟩

/-- **The Reply finaliser hook at a state** (module docstring). -/
theorem finHookReplyA {ipa : U64} (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) (hA : P0.ArchTotal ar)
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {G : MdbGhostA} {sl : CslotPtr} {p : U64} {g : Bool} {ac : Fl4SpecA64.Cap} {f : Bool}
    (D : DStateA st Z.th OS s σ G)
    (W : DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))) s a σ G)
    (hsl : AbsSlotA Z.th sl) (hc : capA st s (cslotAddrA sl) = .Reply p g)
    (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False)) (hac : CapEqA (.Reply p g) ac)
    (hf : f = true ↔ isFinalCap' ac σ)
    -- TEMPORARY [J] (record edit #4)
    (htmp : ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (m : McState),
      JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m →
      StackBlkA st Z.C stack s ∧ EpQueuedA st Z.T E s σ ∧ RunVcpuInv st H.tcbs s) :
    objects.finalise_cap st ar s a (.Reply p g) f false ⦃ r =>
      r.1.1 = .Null ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) ∧
        DStateA st Z.th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = .Reply p g ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar ipa))))
          (DelJWQA st s0 (DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st J7R2tA)))
          r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → DelRdXA st ar Z H OS ipa Rv r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q zt k, r.1.1 = .Zombie q zt k → DelRzA st r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  by_cases hno : f = false ∨ L.mem s (Endp.rTcbA p) = 0#u64
  · refine finHookReplyA_noopA (ar := ar) (AR := AR) (Z := Z) s0 Rv D W hsl hc hg hac hf hno fun ft => ?_
    obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, -⟩ := W
    obtain ⟨hvr, -, -⟩ := htmp Q R hw Ac Bf stack m J
    refine J.reply_offStacksA hvr fun h => ?_
    rcases hno with h0 | h0
    · rw [ft] at h0; cases h0
    · exact h.tcb h0
  have hft : f = true := by
    cases f
    · exact absurd (Or.inl rfl) hno
    · rfl
  have h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64 := fun e => hno (Or.inr e)
  have two : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_REPLY ∨
      L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV := by
    have W' := W
    obtain ⟨-, ⟨Q, R, hw, Ac, Bf, stack, m, J⟩, -⟩ := W'
    exact (J.replyCallerA ((J.capTy _ hOSx).2.2.1 p g hc) h0).2
  rcases two with hr | hr
  · exact finHookReplyA_removeA (ar := ar) (AR := AR) (Z := Z) s0 hA h1 Rv hCs D W hsl hc hg hac hf hft h0 hr
      fun Q R hw Ac Bf stack m J => (htmp Q R hw Ac Bf stack m J).2.2
  · exact finHookReplyA_recvA (ar := ar) (AR := AR) (Z := Z) s0 Rv hCs hmb hmax htu D W hsl hc hg hac hf hft h0 hr
      fun Q R hw Ac Bf stack m J => ⟨(htmp Q R hw Ac Bf stack m J).1, (htmp Q R hw Ac Bf stack m J).2.1⟩

end

end

end Fl4ProofsA64.P3
