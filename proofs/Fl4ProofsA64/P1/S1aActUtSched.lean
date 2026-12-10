import Fl4ProofsA64.P1.S1aActArm2
import Fl4ProofsA64.P1.S1aActUtGrowRun
import Fl4ProofsA64.P1.S1aHiRetype

/-!
P1 (aarch64, Wave 34 slot 2): **the Untyped Retype decode keeps a predicate of the five scheduler words** (`untyped.decode.saKeep`; `SchedAct` is the instance
`untyped.decode.schedAct`).

`untyped::decode` of an `Untyped` cap writes the current thread's `STATE` and the core's `SCHED_ACTION` word (the restart), then the reset's words
(`RstW`) and the creation's (`RFw`). `SchedAct` reads five words: the core's `SCHED_ACTION`, `CUR_THREAD` and `IDLE_THREAD` and the current thread's
`STATE` and `IN_QUEUES`. The proof has the shape of `untyped.decode.keepWords` (S1aHiRetype): `decG`, then the restart (a premise `hrs` of the predicate), then the write
frame of each branch (RAM without reset, device without reset, RAM reset, device reset) avoids the five words.

* **`SaW st s b`**: `b` is one of the five words; **`SaW.aligned`** they are aligned (placement). **`SchedAct.ofSaWal` / `SchedAct.ofSaW`**: a footprint that
  avoids them keeps `SchedAct`; **`SaW.keepP`** the same for any predicate `W` given by a `hkeep` of that shape.
* **`SaW.notCapW` / `.notNode` / `.notNodeC` / `.notDp` / `.notPPW`**: the five words are no cap-slot word, no other node word, no `DP` word, no
  preemption-point word (from the placement facts of `BlkOK`). **`SaW.offRegion`** (the five words lie off an untyped's region, from `KsOffA` and the source's `valid`);
  **`SaW.notRFw`** (a creation's frame).
* **`untyped.decode.saKeep`**: for a predicate `W` that holds after the restart (`hrs`) and is kept by writes avoiding `SaW` (`hkeep`, with the five words aligned),
  `W` before an `Untyped` decode gives `W` after it, for the decode's every result. **`untyped.decode.schedAct`**: `SchedAct`. The premise `hfresh`
  (a RAM source with no children has free index 0) gives that every TCB lies off a reset's region.

No new `[S]`/`[J]`/`[P]`/`[W]` premise; `hfresh` is a state-level fact of the run, supplied by the caller. Not covered: the shared-frame path
(`mask.noShare`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {OS Cs Rp Nt Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

variable (st) in
/-- The five words `SchedAct` reads: the current core's action, current and idle node words, the current thread's state
and queue words. -/
def SaW (s : S) (b : U64) : Prop :=
  (∃ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16) ∧ b = L.nodeAt s (L.cpu s) o) ∨
  (∃ K : U64, (K.val = 3328 ∨ K.val = 3592) ∧ b = wa (L.curW s) K)

/-- The five words are aligned (placement of the nodes and of the current TCB). -/
theorem SaW.aligned {T : Set U64} {s : S} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hct : L.curW s ∈ T) :
    ∀ b, SaW st s b → Aligned b := by
  rintro b (⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩)
  · exact nodeAt_aligned hN (by omega) (by omega)
  · exact field_aligned (hT _ hct) (by omega) (by omega)

theorem SchedAct.ofSaWal {s s' : S} {B : U64 → Prop} (hs : SchedAct st s) (al : ∀ b, SaW st s b → Aligned b)
    (w : WritesIn st s s' B) (h : ∀ b, SaW st s b → ¬ B b) : SchedAct st s' := by
  have a16 : (layout.node.SCHED_ACTION.val = 0 ∨ layout.node.SCHED_ACTION.val = 8 ∨ layout.node.SCHED_ACTION.val = 16) := by
    rw [act_val]; simp
  have a0 : (layout.node.CUR_THREAD.val = 0 ∨ layout.node.CUR_THREAD.val = 8 ∨ layout.node.CUR_THREAD.val = 16) := by
    rw [curth0]; simp
  have a8 : (layout.node.IDLE_THREAD.val = 0 ∨ layout.node.IDLE_THREAD.val = 8 ∨ layout.node.IDLE_THREAD.val = 16) := by
    rw [idle8]; simp
  refine SchedAct.of_writesIn hs w (al _ (Or.inl ⟨_, a16, rfl⟩)) (h _ (Or.inl ⟨_, a16, rfl⟩))
    (al _ (Or.inl ⟨_, a0, rfl⟩)) (h _ (Or.inl ⟨_, a0, rfl⟩))
    (al _ (Or.inl ⟨_, a8, rfl⟩)) (h _ (Or.inl ⟨_, a8, rfl⟩)) ?_ ?_ ?_ ?_
  · exact al _ (Or.inr ⟨3328#u64, Or.inl rfl, (stA_eq _)⟩)
  · exact h _ (Or.inr ⟨3328#u64, Or.inl rfl, (stA_eq _)⟩)
  · exact al _ (Or.inr ⟨3592#u64, Or.inr rfl, (inqA_eq _)⟩)
  · exact h _ (Or.inr ⟨3592#u64, Or.inr rfl, (inqA_eq _)⟩)

theorem SaW.notCapW {T Ω Sg Cs : Set U64} {s : S} {b : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hc : L.cpu s ∈ Cs) (hct : L.curW s ∈ T) (hom : ∀ x ∈ Ω, OutsideObjs st T Cs s x) (hb : SaW st s b) :
    ¬ W7.CapW T Ω Sg b := by
  rintro (hl | ⟨hm, -⟩)
  · rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩
    · exact W7.tlow_ne_node hT hN (by omega) hl rfl
    · exact W7.tlow_ne_field hT hct (by omega) (by omega) hl rfl
  · rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩
    · exact out_ne_node (hom _ hm) hc hN (by omega) rfl
    · exact out_ne_field (hom _ hm) hct (hT _ hct) (by omega) rfl


section blk
variable {T Ω Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

theorem SaW.notNode {s : S} {b o' : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hct : L.curW s ∈ T)
    (hN' : NodePlaced st T s (L.cpu s)) (ho' : o'.val < 4288) (hne : o'.val ≠ 0 ∧ o'.val ≠ 8 ∧ o'.val ≠ 16)
    (hb : SaW st s b) : b ≠ L.nodeAt s (L.cpu s) o' := by
  rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩
  · intro e
    exact node_ne_node hN hN' (by omega) ho' (fun _ => by omega) (congrArg UScalar.val e)
  · exact (node_ne_field hN' ho' hct (hT _ hct) (by omega)).symm

theorem SaW.notNodeC {s : S} {b o' c : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hct : L.curW s ∈ T)
    (hN' : NodePlaced st T s c) (ho' : o'.val < 4288)
    (hne : c = L.cpu s → o'.val ≠ 0 ∧ o'.val ≠ 8 ∧ o'.val ≠ 16) (hb : SaW st s b) : b ≠ L.nodeAt s c o' := by
  rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩
  · intro e
    exact node_ne_node hN hN' (by omega) ho' (fun h => by have := hne h.symm; omega) (congrArg UScalar.val e)
  · exact (node_ne_field hN' ho' hct (hT _ hct) (by omega)).symm

theorem SaW.notDp {s : S} {b t : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hct : L.curW s ∈ T)
    (ht : t ∈ T) (hb : SaW st s b) : b ≠ wa t 3584#u64 := by
  rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK, rfl⟩
  · exact node_ne_field hN (by omega) ht (hT _ ht) (by simp)
  · exact field_ne (hT _ hct) (hT _ ht) (by omega) (by simp) (fun _ => by simp; omega)

theorem SaW.notPPW {s : S} {H : Heap} {Cs : Set U64} (hb : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) {b : U64} (hSa : SaW st s b) : ¬ PPW st s b := by
  have q := hb.1.choose_spec.choose_spec
  have hN := q.nodes _ q.cur
  rintro (e | e | e)
  · obtain ⟨-, hm, hn⟩ := ks_work_units hb
    exact SaW.notCapW (Sg := Sg) q.tcbs hN q.cur q.curT q.omega hSa (Or.inr ⟨e ▸ hm, e ▸ hn⟩)
  · exact SaW.notNode q.tcbs hN q.curT hN (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) hSa e
  · exact SaW.notNode q.tcbs hN q.curT hN (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) hSa e

end blk

section foot
variable {T Ω Sg Cs OS : Set U64}

theorem SaW.offRegion {s : S} {p sb i slot : U64} {lo : Nat} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hc : L.cpu s ∈ Cs) (hct : L.curW s ∈ T) (hK : KsOffA st Cs OS s) (hsl : slot ∈ OS)
    (hcap : capA st s slot = .Untyped p sb i false) (hlo : p.val ≤ lo)
    (htcb : (L.curW s).val + 4096 ≤ lo ∨ p.val + 2 ^ sb.val ≤ (L.curW s).val) {b : U64} (hb : SaW st s b) :
    ¬ (lo ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) := by
  have g := (hK slot hsl p sb i hcap).1 _ hc
  unfold LawfulStore.nodeBase at g
  rcases hb with ⟨o, ho, rfl⟩ | ⟨K, hK', rfl⟩
  · rw [nodeAt_val hN (by omega)]
    unfold LawfulStore.nodeBase
    omega
  · rw [field_val (hT _ hct) (by omega)]
    omega

theorem SaW.notRFw {H1 : Heap} {s : S} {wk : Prop} {base z : U64} {j : Nat} {b : U64}
    (hT : TcbPlaced H1.tcbs) (hN : NodePlaced st H1.tcbs s (L.cpu s)) (hc : L.cpu s ∈ Cs) (hct : L.curW s ∈ H1.tcbs)
    (hom : ∀ x ∈ H1.omega, OutsideObjs st H1.tcbs Cs s x) (hN0 : NodePlaced st H1.tcbs s 0#u64)
    (hwin : wk → ¬ (base.val ≤ b.val ∧ b.val < base.val + j * 2 ^ z.val)) (hb : SaW st s b) :
    ¬ RFw st H1 Sg s wk base z j b := by
  rintro (h | ⟨hw, hl, hu⟩ | h | ⟨t, ht, h⟩)
  · exact SaW.notCapW hT hN hc hct hom hb h
  · exact hwin hw ⟨hl, hu⟩
  · exact SaW.notNodeC hT hN hct hN0 (by simp [layout.node.DEBUG_TCBS]) (fun _ => by simp [layout.node.DEBUG_TCBS])
      hb h
  · exact SaW.notDp hT hN hct (show t ∈ H1.tcbs from ht) hb h

end foot

theorem SaW.keepP {W : S → Prop} {T : Set U64} {s s' : S} {B : U64 → Prop}
    (hkeep : ∀ {s1 s3 : S} {B : U64 → Prop}, W s1 → (∀ b, SaW st s1 b → Aligned b) → WritesIn st s1 s3 B →
      (∀ b, SaW st s1 b → ¬ B b) → W s3)
    (hs : W s) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hct : L.curW s ∈ T) (w : WritesIn st s s' B)
    (h : ∀ b, SaW st s b → ¬ B b) : W s' :=
  hkeep hs (SaW.aligned hT hN hct) w h

set_option maxHeartbeats 8000000 in
theorem untyped.decode.saKeep (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    {W : S → Prop}
    (hkeep : ∀ {s1 s3 : S} {B : U64 → Prop}, W s1 → (∀ b, SaW st s1 b → Aligned b) → WritesIn st s1 s3 B →
      (∀ b, SaW st s1 b → ¬ B b) → W s3)
    (hrs : ∀ s2, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 → W s2)
    (hs : W s) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ => W s' ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have hbx := D.bxi
  have hct : L.curW s ∈ H.tcbs := hbx.1.choose_spec.choose_spec.curT
  have hfit := R.os.fit slot R.src
  have hres : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ t ∈ H.tcbs, t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
    intro hd nc t ht
    subst hd
    obtain ⟨⟨_, _, valid0, _, _⟩, _, _⟩ := R.stz
    have v := valid0 slot R.src p sb fi R.cap t .tcb ht
    have hf : fi.val = 0 := by rw [hfresh rfl nc]; rfl
    simp only [HKind.bits] at v
    omega
  have hzero : (0#u64 : U64).val = 0 := rfl
  have e0 : wa slot 0#u64 = slot := UScalar.eq_of_val_eq (by
    rw [wadd_val (by rw [hzero]; omega), hzero, Nat.add_zero])
  refine untyped.decode.decG (P := fun _ s' => W s') hA a lbl len slot buf p sb fi dev (fun _ => hs)
    (fun h => (mask.noShare h).elim) ?_
  intro s2 reset aligned nt us dest off win e args
  have RS : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧ W s2 := by
    obtain ⟨Q0, R1, q0⟩ := hbx.1
    have r := spec_at (sched.set_thread_state.dfR s (L.curW s) hbx.blk hct D.run) e
    exact ⟨r.1, hrs s2 e⟩
  have q2 := RS.1.1.choose_spec.choose_spec
  have hN2 := q2.nodes _ q2.cur
  have arith := UtArgs.arithA R.ty R.ext R.cap R.utv args
  have ⟨⟨_, _, valid, _, _⟩, _, _⟩ := R.stz
  have capSlot : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW H.tcbs H.omega H.frame b := by
    rintro b (rfl | rfl)
    · exact e0 ▸ W7.capw_to7 (R.slotw.2 0#u64 (by simp) (by simp))
    · exact W7.capw_to7 (R.slotw.2 8#u64 (by simp) (by simp))
  have noCap : ∀ {s3 : S} {b : U64}, SaW st s2 b → (b = slot ∨ b = wa slot 8#u64) → False := fun hb h =>
    SaW.notCapW q2.tcbs hN2 q2.cur q2.curT q2.omega hb (capSlot _ h)
  have noSlot : ∀ {b : U64}, SaW st s2 b → ¬ (b = slot ∨ b = wa slot 8#u64) := fun hb h =>
    SaW.notCapW q2.tcbs hN2 q2.cur q2.curT q2.omega hb (capSlot _ h)
  cases reset
  · -- no reset
    have C := CrtP.of0 R e args
    obtain ⟨hSA, -, hK1⟩ := C.stz
    cases dev
    · have pos : 0 < aligned.val :=
        lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
      refine WP.spec_mono (untyped.retype.liveR hA C pos a) ?_
      rintro _ ⟨E, _⟩
      refine SaW.keepP (W := W) hkeep RS.2 q2.tcbs hN2 q2.curT E.fr fun b hb => SaW.notRFw (Cs := Cs) q2.tcbs hN2 q2.cur q2.curT
        q2.omega (q2.nodes _ R.core0) (fun _ hw => ?_) hb
      obtain ⟨l, u⟩ := hw
      exact SaW.offRegion (lo := p.val + fi.val) q2.tcbs hN2 q2.cur q2.curT hK1 R.src C.cap (by omega)
        (by have := valid slot R.src p sb fi R.cap (L.curW s2) .tcb (show H (L.curW s2) = some .tcb from q2.curT); simp only [HKind.bits] at this; omega) hb
        ⟨le_trans (by simpa using arith.2.2.2.1) l, lt_of_lt_of_le u arith.2.2.2.2.1⟩
    · refine WP.spec_mono (untyped.retype.liveD C a) ?_
      rintro _ ⟨E, _⟩
      refine SaW.keepP (W := W) hkeep RS.2 q2.tcbs hN2 q2.curT E.fr fun b hb => SaW.notRFw (Cs := Cs) q2.tcbs hN2 q2.cur q2.curT
        q2.omega (q2.nodes _ R.core0) (fun wk _ => ?_) hb
      obtain ⟨h1, h12, h14⟩ := arith.1 rfl
      unfold WKA at wk
      omega
  · -- reset
    have resetArgs := args
    obtain ⟨_, _, _, _, _, _, _, _, _, _, resetEq, _⟩ := resetArgs
    obtain ⟨v, nc⟩ := resetEq.1 rfl
    cases v
    cases dev
    · obtain ⟨Ac2, Q2, Rq2, qq, k2, w2, hact, q2b, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ :=
        R.restart e (resetEq.1 rfl)
      have hres1 : ∀ s1, WritesIn st s2 s1 (RstW st s2 slot p sb) → W s1 := fun s1 wr =>
        SaW.keepP (W := W) hkeep RS.2 q2.tcbs hN2 q2.curT wr fun b hb h => by
          rcases h with hr | hsl | hp
          · exact SaW.offRegion (lo := p.val) q2.tcbs hN2 q2.cur q2.curT hSt2.2.2 R.src hcs2 le_rfl
              (hres rfl nc _ q2.curT) hb hr
          · exact noSlot hb hsl
          · exact SaW.notPPW RS.1 hb hp
      refine WP.spec_mono (untyped.retype.stZFCRUGB hA R e a args (fun _ _ s' => W s')
        (fun s1 i hc wr hk hb => hres1 s1 wr) (fun s1 a1 wr hk hb C H' h1 h2 h3 h4 => ?_)) ?_
      · have hs1 := hres1 s1 wr
        obtain ⟨Ac1, hb1⟩ := hb
        have q1 := hb1.1.choose_spec.choose_spec
        have hN1 := q1.nodes _ q1.cur
        obtain ⟨hSA1, -, hK11⟩ := C.stz
        have pos : 0 < aligned.val :=
          lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
        refine WP.spec_mono (untyped.retype.liveR hA C pos a1) ?_
        rintro _ ⟨E, _⟩
        refine SaW.keepP (W := W) hkeep hs1 q1.tcbs hN1 q1.curT E.fr fun b hb' => SaW.notRFw (Cs := Cs) q1.tcbs hN1 q1.cur
          q1.curT q1.omega (q1.nodes _ R.core0) (fun _ hw => ?_) hb'
        obtain ⟨l, u⟩ := hw
        exact SaW.offRegion (lo := p.val) q1.tcbs hN1 q1.cur q1.curT hK11 C.src C.cap le_rfl
          (hres rfl nc _ (show H _ = some .tcb from (Heap.drop_eq_some.1 q1.curT).2)) hb'
          ⟨le_trans (CrtA.of_args R args).pa l, lt_of_lt_of_le u arith.2.2.2.2.1⟩
      · rintro _ ⟨_, _, _, _, _, _, h⟩; exact h
    · refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a args (fun _ _ s' => W s') ?_) ?_
      · intro s1 a1 wr hk C H' h1 h2 h3 h4
        have hb1 := (W7.blk_of_capw RS.1 wr capSlot).1
        have hs1 : W s1 := SaW.keepP (W := W) hkeep RS.2 q2.tcbs hN2 q2.curT wr fun b hb h => noSlot hb h
        have q1 := hb1.1.choose_spec.choose_spec
        have hN1 := q1.nodes _ q1.cur
        refine WP.spec_mono (untyped.retype.liveD C a1) ?_
        rintro _ ⟨E, _⟩
        refine SaW.keepP (W := W) hkeep hs1 q1.tcbs hN1 q1.curT E.fr fun b hb' => SaW.notRFw (Cs := Cs) q1.tcbs hN1 q1.cur
          q1.curT q1.omega (q1.nodes _ R.core0) (fun wk _ => ?_) hb'
        obtain ⟨h1', h12, h14⟩ := arith.1 rfl
        unfold WKA at wk
        omega
      · rintro _ ⟨_, _, _, _, _, _, h⟩; exact h

set_option maxHeartbeats 8000000 in
/-- **The Untyped Retype decode keeps `SchedAct`** (`saKeep` at `W := SchedAct`; module docstring). -/
theorem untyped.decode.schedAct (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (hfresh : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) → fi = 0#u64)
    (hs : SchedAct st s) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨Q0, R1, q0⟩ := D.bxi.1
  exact untyped.decode.saKeep hA D P B cap mask hfresh (W := SchedAct st)
    (fun h al w hB => SchedAct.ofSaWal h al w hB)
    (fun s2 e => spec_at (sched.set_thread_state.schedAct s (L.curW s) sched.TS_RESTART q0 q0.curT hs) e) hs a lbl len buf

end Fl4ProofsA64.P1.W7.R.ST
