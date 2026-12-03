/-
P1 (aarch64, A64-P1 completion, stage 1 (a13), part 1): **node and SC words off the liveness words** (for
SchedControl ConfigureFlags: the remote reschedule, the reprogram flag, `commit_time`, the refills, the SC's core,
badge and sporadic words).

* **`NScW p`**: a word of a core's node (not `DEBUG_TCBS`, not the current core's `IDLE_THREAD`) or a word of an SC
  object that is no liveness word of an SC, but `p`'s `REFILL_MAX`.
* **`LvF.ofNSc`**: writing such words writes only `p`'s `REFILL_MAX` among the liveness words.
* **`DMD.ofNSc`**: such a step from a `BlkOK` state is a `DMD p` step.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCReplyT

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **Node words and SC words off the liveness words** (module docstring). -/
def NScW (st : machine.Store S) [L : LawfulStore st] (Cs Scs : Set U64) (Z : U64 → Nat) (p : U64) (s : S)
    (b : U64) : Prop :=
  (∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ o.val % 8 = 0 ∧ o.val ≠ 88 ∧ (c = L.cpu s → o.val ≠ 8) ∧
    b = L.nodeAt s c o) ∨
  (∃ c ∈ Scs, InSC c (Z c) b ∧ ∀ o : U64, LvSO o.val → b = wa c o → c = p ∧ o.val = 72)

theorem NScW.ksb {Scs : Set U64} {Z : U64 → Nat} {p : U64} {s0 s1 : S} {b : U64} (hk : L.ksb s1 = L.ksb s0)
    (hc : L.cpu s1 = L.cpu s0) (h : NScW st Cs Scs Z p s1 b) : NScW st Cs Scs Z p s0 b := by
  rcases h with ⟨c, hc', o, h1, h2, h3, h4, e⟩ | h
  · exact Or.inl ⟨c, hc', o, h1, h2, h3, fun e' => h4 (e'.trans hc.symm), by rw [e, nodeAt_of_ksb hk]⟩
  · exact Or.inr h

theorem NScW.trans {Scs : Set U64} {Z : U64 → Nat} {p : U64} {s1 s2 s3 : S}
    (w1 : WritesIn st s1 s2 (NScW st Cs Scs Z p s1)) (w2 : WritesIn st s2 s3 (NScW st Cs Scs Z p s2)) :
    WritesIn st s1 s3 (NScW st Cs Scs Z p s1) :=
  (w1.trans w2).mono fun _ hb => hb.elim id (NScW.ksb w1.1 w1.2.1)

section atom
variable {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **Writing `NScW p` words writes only `p`'s `REFILL_MAX` among the liveness words.** -/
theorem LvF.ofNSc {p : U64} {s' : S} (w : WritesIn st s s' (NScW st Cs Scs Z p s)) :
    LvF st T Cs Rp Scs Nt (LvX.sc p 72) s s' := by
  have scO : ∀ b, Aligned b → ∀ c ∈ Scs, InSC c (Z c) b → b ∈ Ω := fun b hb c hc h => C.obj.scW c hc b hb h
  have nd : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 88 ∨ (o.val = 8 ∧ c = L.cpu s)) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 h888
    rw [nodeAt_of_ksb w.1]
    have hal := nodeAt_aligned (C.nodes c hc) ho h8
    refine w.mem_eq hal fun hb => ?_
    rcases hb with ⟨c', hc', o', ho', -, h88', h8', e⟩ | ⟨c', hc', hin, -⟩
    · refine node_ne_node (C.nodes c hc) (C.nodes c' hc') ho ho' (fun ec => ?_) (congrArg UScalar.val e)
      rcases h888 with e1 | ⟨e1, ecpu⟩
      · omega
      · have := h8' (ec.symm.trans ecpu); omega
    · exact out_ne_node (C.om _ (scO _ hal c' hc' hin)) hc (C.nodes c hc) ho rfl
  refine ⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK _ => ?_, fun c hc o hO hx => ?_, fun n hn o hO _ => ?_,
    fun r hr o hO _ => ?_⟩
  · unfold LawfulStore.idleW; rw [w.2.1]
    exact nd _ C.cur _ (by rw [idle8]; omega) (by rw [idle8]) (Or.inr ⟨idle8, rfl⟩)
  · exact nd c hc _ (by rw [debug_val]; omega) (by rw [debug_val]) (Or.inl debug_val)
  · have hal := C.al_t hy hK
    refine w.mem_eq hal fun hb => ?_
    rcases hb with ⟨c', hc', o', ho', -, -, -, e⟩ | ⟨c', hc', hin, -⟩
    · exact node_ne_field (C.nodes c' hc') ho' hy (C.tcb y hy) hK.lt.1 e.symm
    · exact out_ne_field (C.om _ (scO _ hal c' hc' hin)) hy (C.tcb y hy) hK.lt.1 rfl
  · have hal : Aligned (wa c o) := (C.om _ (C.scO hc hO.lt.1 hO.lt.2)).1
    refine w.mem_eq hal fun hb => ?_
    rcases hb with ⟨c', hc', o', ho', -, -, -, e⟩ | ⟨c', hc', hin, hz⟩
    · exact out_ne_node (C.om _ (C.scO hc hO.lt.1 hO.lt.2)) hc' (C.nodes c' hc') ho' (congrArg UScalar.val e).symm
    · by_cases e : c' = c
      · subst e
        obtain ⟨e1, e2⟩ := hz o hO rfl
        exact hx ⟨e1, e2⟩
      · obtain ⟨hv, h128, -⟩ := C.scv hc hO.lt.1
        have := hO.lt; have := hin.1; have := hin.2
        rw [hv] at *
        have := C.obj.scDisj c hc c' hc' (Ne.symm e); omega
  · have hal : Aligned (wa n o) := (C.om _ (C.ntO hn hO)).1
    refine w.mem_eq hal fun hb => ?_
    rcases hb with ⟨c', hc', o', ho', -, -, -, e⟩ | ⟨c', hc', hin, -⟩
    · exact out_ne_node (C.om _ (C.ntO hn hO)) hc' (C.nodes c' hc') ho' (congrArg UScalar.val e).symm
    · obtain ⟨hv, -⟩ := C.ntv hn hO.lt.1
      have := hO.lt; have := hin.1; have := hin.2; have := C.obj.ntOSc n hn c' hc'
      rw [hv] at *; omega
  · have hal : Aligned (wa r o) := (C.om _ (C.rpO hr hO.lt.1 hO.lt.2)).1
    refine w.mem_eq hal fun hb => ?_
    rcases hb with ⟨c', hc', o', ho', -, -, -, e⟩ | ⟨c', hc', hin, -⟩
    · exact out_ne_node (C.om _ (C.rpO hr hO.lt.1 hO.lt.2)) hc' (C.nodes c' hc') ho' (congrArg UScalar.val e).symm
    · obtain ⟨hv, -⟩ := C.rpv hr hO.lt.1
      have := hO.lt; have := hin.1; have := hin.2; have := C.obj.rpSc r hr c' hc'
      rw [hv] at *; omega

end atom

/-- **A `NScW p` step from a `BlkOK` state is a `DMD p` step.** -/
theorem DMD.ofNSc {p : U64} {s s' : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (w : WritesIn st s s' (NScW st Cs H.scs H.scBits p s)) : DMD st H Cs p s s' := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have g : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.sc p 72) s s' := LvF.ofNSc C w
  have f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' := K8.Foot.d (w.mono fun b hb => by
    rcases hb with ⟨c, hc, o, ho, -, h88, -, e⟩ | ⟨c, hc, hin, -⟩
    · exact Or.inr (Or.inl ⟨c, hc, o, ho, h88, e⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, hin⟩))))
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g fun _ _ hk => (hk : False).elim,
    Y.yld.lv hX.2.2.yt g (fun _ _ hk => (hk : False).elim) fun c k hk => by rw [hk.2]; decide⟩
  have V' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun c k hk => by rw [hk.2]; decide)
    (fun _ _ hk => hk) (BorK.of_lv g fun _ _ hk => (hk : False).elim)
  refine DMD.ofK (E := fun q => q = p) h h0 Y Y' V' f
    (LvK.ofLv g (fun _ _ e => (e : False).elim) (fun c k e => e.1) (fun _ _ e => (e : False).elim)
      (fun _ e => (e : False).elim)) (fun q e => Or.inl e) (EpM.ofK (ep_keptX h w fun b _ hb => ?_)) g.idle
    (g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => (e : False).elim)
  rcases hb with ⟨c, hc, o, ho, -, -, -, e⟩ | ⟨c, hc, hin, -⟩
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, e⟩))
  · exact Or.inl (h.2.2.1.1.scW c hc b (by assumption) hin)

end Fl4ProofsA64.P1.W7.R.ST
