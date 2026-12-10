/-
P1 (aarch64, gen 154): **VCPU Run (`decode_run`) to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling of 12:44Z, item
1: the walk on the explicit `SysL` / `VcTy.obj` / `FrameOK` / `FrOff` / `FrUb` facts in place of QueueDecVcpuRunB's
[P] `VcPl` / `VcpuW` / `VcpuStA` / `VcpuObjA`; no `ArmVcHyps`, no `RunVcpuAt`).

* **The carry `RQ s x`** from the decode's state `s`: only **`RnN`** words written (MdbRunW's `RnV` words with the run
  frame `U0 = Ub ∩ FrBw H OS` (A64-S1A gen 30: `∩ FrCw st OS s`, the decode's buffer cap), or a notification's state word), the liveness frame `LvX.tc ct 3328`, `EpM`.
  `RQ.trans`; **`RQ.ofV`** (an `RnV` step: MdbLiveV's `LvF.ofVW`, MdbLiveT's `ep_kept`), **`RQ.ofN`** (the
  notification's `ACTIVE → IDLE` write: MdbSigL's `LvF.wrE`; `EpM` by its new state `IDLE`).
* **`rnn_runW`**: an `RnN` word is a MdbRunF `RunW` word; **`RunW.osk`** (every `OS` word kept, MdbRunF's
  `ofRunW` argument at the decode's state) and **`ArmQIAt.ofRunW0`** (`ofRunW` at the decode's state itself, the
  `DelIn` / `SysL` facts there in place of a `DelR`).
* **`runBuf_of`**: the caller's run frame is in `U0` at any state keeping its buffer slot (`FrameOK` →
  `FrameOK`'s object, MdbFpuL's `frame_words` / `frame_word`, `FrOff`, `FrUb`).
* **`sched.set_thread_state.vm_cur0I`** (QueueDecVcpuRunB's `vm_cur0` with the idle word and the `RUN_VCPU` word kept)
  and **`vcpu.check.rq`** (QueueDecVcpuRunB's `check.ub` with the `RQ` carry; the run VCPU and run frame from the
  explicit facts: `RUN_VCPU ct = vc ∈ Vc`, `runBuf_of`).
* (Wave 31) **`runTailProg`** / **`vcpu.decode_run.pcr`**: the walk up to the `RUN_VCPU` write with the tail as a hook
  (`hTail`) and the error leaves' post as `hErr`; `runS` is its corollary (same statement).
* **`vcpu.decode_run.runQ`**: the checks (state kept), the stall, `OWNER_CPU`, MdbRunW's
  `write_state_from_frame.vcjw`, `RUN_CALLER` / `RUN_OFFSET` / `RUN_OUT_MASK`, `RUN_VCPU(ct) := vc`,
  `set_thread_state ct TS_RUNNING_VM`, `vcpu.check.rq`; closed by MdbRunF's `DMU.ofTc` (`ct` runnable at the decode,
  read as a `DMU 0 0` step: `ct` live before), `SysL.dfMDU` and `ofRunW0`. **`syscall.decode_invocation.run_armQIAt`**.
* (gen 164, main #139 re-extraction after #130 / #134) `decode_run`: the caller may not have a bound VCPU (an error
  leaf), `read_vgic_frame`'s `none` (error) / `some` arms replace `validate_vgic_lrs`, the bound TCB is stalled only
  when not `TS_INACTIVE` (the skip is the identity step), the flushes return the VGIC words — as #139's
  QueueDecVcpuRunB.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ofRunB0`, `ofRunW0`, `vcpu.decode_run.runQ` and `run_armQIAt` also
post `ArmVsK` (last conjunct; MdbRunF's `ofRunBK`).

Named premises: none. Case facts: none new (`DelIn`, `HeapKsOff` as the other arms; `vc ∈ Vc` by `DelIn.vcc` at the
invoked slot).
-/
import Fl4ProofsA64.P1.MdbRunW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

/-! ## The carry -/

/-- **The run's words** (module docstring). -/
def RnN (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc U : Set U64) (ct kb b : U64) : Prop :=
  RnV st H.tcbs Cs Vc U ct kb b ∨ ∃ n, H n = some .ntfn ∧ b = epTSA n

/-- **The run's carry** (module docstring). -/
structure RQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc U : Set U64) (ct : U64) (s s' : S) :
    Prop where
  w : WritesIn st s s' (RnN st H Cs Vc U ct (L.ksb s))
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.tc ct 3328) s s'
  ep : EpM st H s s'

section rq
variable {ct : U64}

theorem RQ.refl (s : S) : RQ st H Cs Vc U ct s s := ⟨WritesIn.refl _ _, LvF.refl _ _, EpM.refl s⟩

theorem RQ.trans {s1 s2 s3 : S} (d1 : RQ st H Cs Vc U ct s1 s2) (d2 : RQ st H Cs Vc U ct s2 s3) :
    RQ st H Cs Vc U ct s1 s3 :=
  ⟨(d1.w.trans d2.w).mono fun _ hb => hb.elim id fun h => h.imp (RnV.ksb d1.w.1) id,
    (d1.lv.trans d2.lv).mono ⟨fun _ _ h => h.elim id id, fun _ _ h => h.elim id id, fun _ _ h => h.elim id id,
      fun _ _ h => h.elim id id⟩, d1.ep.trans d2.ep⟩

/-- **An `RnV` step** (module docstring). -/
theorem RQ.ofV {x x' : S} (h : BK x) (hct : ct ∈ H.tcbs)
    (hU : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits x b)
    (hW : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame)
    (w : WritesIn st x x' (RnV st H.tcbs Cs Vc U ct (L.ksb x))) (hi : L.idleW x' = L.idleW x) :
    RQ st H Cs Vc U ct x x' := by
  refine ⟨w.mono fun _ hb => Or.inl hb, (LvF.ofVW (LvC.of_blk h) (fun b hb => ⟨(hU b hb).out, (hU b hb).sg⟩) hW
    (w.mono fun _ hb => rnv_vw hct hb) hi).mono ⟨fun _ _ e => e, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e⟩,
    EpM.ofK (ep_kept h w fun b _ hb => ?_)⟩
  rcases hb with hb | hv | ⟨y, hy, ⟨K, k1, k2, -, e⟩ | e⟩ | e | ⟨c, hc, o, ho, -, s1, e1, e⟩
  · exact Or.inr (Or.inr (Or.inr (hU b hb).eps))
  · exact Or.inl (hW b hv).1
  · exact Or.inr (Or.inl ⟨y, hy, K, by omega, e⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3672#u64, by simp, e⟩)
  · exact Or.inr (Or.inl ⟨ct, hct, 3328#u64, by simp, e.trans (stA_eq ct)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s1, e1, e⟩))

/-- An endpoint / notification state word other than `n`'s is kept by the write of `n`'s. -/
theorem epTSA_wr_ne {x : S} (h : BK x) {e n v : U64} (he : H e = some .ep ∨ H e = some .ntfn)
    (hn : H n = some .ntfn) (hne : e ≠ n) : L.mem (L.wr x (epTSA n) v) (epTSA e) = L.mem x (epTSA e) := by
  obtain ⟨⟨Q, R, hQ⟩, -⟩ := h
  obtain ⟨E, EQ, hE⟩ := hQ.eps
  obtain ⟨hPn, -, -⟩ := hE.1 n ((hE.2.2.2.2.2.2.2.1 n).2 (Or.inr hn))
  obtain ⟨hPe, -, -⟩ := hE.1 e ((hE.2.2.2.2.2.2.2.1 e).2 he)
  refine L.mem_wr_ne (ep_aligned hPn).2 (ep_aligned hPe).2 fun h1 => hne ?_
  rw [epTSA_val hPn, epTSA_val hPe] at h1
  exact (UScalar.eq_of_val_eq (by omega : e.val = n.val))

/-- **The notification's `ACTIVE → IDLE` write** (module docstring). -/
theorem RQ.ofN {x : S} (h : BK x) {n : U64} (hn : H n = some .ntfn) :
    RQ st H Cs Vc U ct x
      (L.wr x (epTSA n) ((L.mem x (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) := by
  have ha : Aligned (epTSA n) := by
    obtain ⟨⟨Q, R, hQ⟩, -⟩ := h
    obtain ⟨E, EQ, hE⟩ := hQ.eps
    exact (ep_aligned (hE.1 n ((hE.2.2.2.2.2.2.2.1 n).2 (Or.inr hn))).1).2
  refine ⟨(writesIn_wr ha).mono fun b e => Or.inr ⟨n, hn, e⟩, (LvF.wrE h (Or.inr hn)).mono (LvF.none_le _),
    And.intro (fun e he hs => ?_) (fun m hm hs => ?_)⟩
  · have hne : e ≠ n := fun h' => by subst h'; rw [hn] at he; cases he
    unfold LawfulStore.epState at hs ⊢
    rwa [epTSA_wr_ne h (Or.inl he) hn hne] at hs
  · by_cases hne : m = n
    · subst hne
      unfold LawfulStore.epState at hs
      rw [L.mem_wr _ _ _ _ ha ha, if_pos rfl, ts_state, ntfn_idle_val] at hs
      exact absurd hs (by decide)
    · unfold LawfulStore.epState at hs ⊢
      rwa [epTSA_wr_ne h (Or.inr hm) hn hne] at hs

/-- **An `RnN` word is a `RunW` word** (module docstring). -/
theorem rnn_runW {s0 : S} {b : U64} (hU : ∀ b ∈ U, FrBw H OS b ∧ FrCw st OS sd b) (hct : ct ∈ H.tcbs)
    (h : RnN st H Cs Vc U ct (L.ksb s0) b) : RunW st H Cs Vc OS sd s0 b := by
  rcases h with (hb | hv | ⟨y, hy, ⟨K, k1, k2, -, e⟩ | e⟩ | e | ⟨c, hc, o, ho, h88, s1, e1, e⟩) | ⟨n, hn, e⟩
  · exact Or.inr (hU b hb)
  · exact Or.inl (Or.inl (Or.inr (Or.inr hv)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hy, K, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega⟩, e⟩)))
  · exact Or.inl (Or.inr ⟨y, hy, e⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ct, hct, 3328#u64, by simp, by simp, by simp,
      ⟨by simp, by simp, by simp, by simp⟩, e.trans (stA_eq ct)⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨c, hc, o, ho, h88, by rw [e, nodeAt_of_ksb e1]⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, Or.inr hn, Or.inr e⟩))))))

end rq

/-! ## The close at the decode's state -/

/-- **A `RunW` footprint from the decode's state keeps every `OS` word** (MdbRunF's `ofRunW` argument). -/
theorem RunW.osk {s s' : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (h : BK s)
    (w : WritesIn st s s' (RunW st H Cs Vc OS sd s)) : OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := h.1
  have hSg := h.2.2.2.2
  exact OSKeep.of_in I.del.os w fun x hx b hb h1 h2 hF => by
    rcases hF with ((hk | hd | hv) | ⟨y, hy, e⟩) | hf
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q hb hd
    · exact I.del.vc.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)
    · exact hf.1.2.2 x hx ⟨h1, h2⟩

/-- **(gen 155) `ArmQIAt ∧ TabKeep` from the decode's state across a `RunB` footprint** (MdbRunF's `ofRunBK` with
the decode's `DelIn` / `SysL` facts). -/
theorem ArmQIAt.ofRunB0 {s s' : S} {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (B : SysL st H Cs OS ia ie s) (hks : HeapKsOff H (L.ksb s)) (hc0 : 0#u64 ∈ Cs) (h : BK s)
    (w : WritesIn st s s' (RunB st H Cs Vc OS s s)) (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' := by
  obtain ⟨Q, Rq, q⟩ := h.1
  exact ArmQIAt.ofRunBK I.del.heap I.del.vr hks (TabF.of I.del.vr q B.ly.ksw hc0) h w
    (RunB.osk I.del.os I.del.sca I.del.vc h w) hS hb

/-- **`ArmQIAt ∧ TabKeep` from the decode's state across a `RunW` footprint** (module docstring; MdbRunF's
`ofRunW` with the decode's `DelIn` / `SysL` in place of a `DelR`; gen 155: a projection of `ofRunB0`). -/
theorem ArmQIAt.ofRunW0 {s s' : S} {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (B : SysL st H Cs OS ia ie s) (hks : HeapKsOff H (L.ksb s)) (hc0 : 0#u64 ∈ Cs) (h : BK s)
    (w : WritesIn st s s' (RunW st H Cs Vc OS s s)) (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' :=
  ArmQIAt.ofRunB0 I B hks hc0 h (w.mono fun _ h => Or.inl h) hS hb

/-! ## The run frame -/

/-- **The caller's run frame is in `Ub ∩ FrBw`** at any state keeping its buffer slot (module docstring). -/
theorem runBuf_of {s x : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (B : SysL st H Cs OS ia ie s) {y : U64}
    (hx : sbWordA y ∈ OS) (hc : capA st x (sbWordA y) = capA st s (sbWordA y)) :
    RunBuf st {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} x y := by
  intro ptr size rights dev x1 x2 x3 x4 bits sz hcap hdev hrw hbits hsz h63 hlt hge
  subst hdev
  rw [capA_eq, hc] at hcap
  have hcap0 := okinj hcap
  have hH := I.del.heap
  have hp : FrAt H ptr bits := B.sys.fr _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits
  have hFo := (B.fo _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits).1
  have hb64 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  intro i hi
  obtain ⟨hal', hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  show _ ∈ Ub ∧ FrBw H OS _ ∧ FrCw st OS s _
  refine And.intro (I.fu _ hx ptr size rights x1 x2 x3 x4 hcap0 bits hbits _ hal' hin.1 hin.2)
    (And.intro (And.intro (hp.word hH hal' hin) (And.intro (hp.frBw hb64 hin) fun z hz g => ?_))
      ⟨_, hx, ptr, size, rights, x1, x2, x3, x4, bits, hcap0, hbits, hin⟩)
  rcases hFo z hz with g' | g' <;> omega

/-! ## The steps -/

/-- **The current thread made `TS_RUNNING_VM`** keeps `Cur0` (QueueDecVcpuRunB's `vm_cur0`), the idle word and every
thread's `RUN_VCPU` word. -/
theorem sched.set_thread_state.vm_cur0I {s0 s : S} {t : U64} (h : C0 s0 s) (ht : L.curW s = t) :
    sched.set_thread_state st s t sched.TS_RUNNING_VM ⦃ s' => (C0 s0 s') ∧ L.idleW s' = L.idleW s ∧
      ∀ y ∈ H.tcbs, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  subst ht
  obtain ⟨Ac1, hb1⟩ := h.bxi
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := hb1.blk
  have hct : L.curW s ∈ H.tcbs := h0.curT
  have hnb := h.nb
  have rvm : Runnable sched.TS_RUNNING_VM := Or.inr (Or.inr rfl)
  have hnoref : ∀ r ∈ H.replies, L.mem s (rTcbA r) ≠ L.curW s :=
    hX.noref (h0.tcbs _ hct) (fun e => hnb (Or.inr e)) (fun e => hnb (Or.inl (Or.inr (Or.inl e))))
  refine WP.spec_mono (WP.spec_and (sts_all s _ _ Q R h0 hB hX hS hSg hct (runnable_ok rvm).1
    ⟨runnable_ne_reply rvm, runnable_ne_recv rvm⟩ (Or.inr fun hb => hnb (Or.inl hb)) hnoref
    ⟨fun _ _ _ _ _ => rvm, fun _ _ _ => rvm, fun _ => rvm⟩)
    (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ _ h0 hct)) ?_
  rintro s' ⟨⟨h1, hB1, hX1, hS1, hSg1, e1, k⟩, f1⟩
  have hb2 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac1 s' :=
    ⟨⟨Q, R, h1.congrX empty_congr⟩, hB1, hX1, hS1, hSg1⟩
  exact ⟨Cur0.mk h (BlkOK.bxi hb2) k.curW k.cscW (Or.inl (k.scf hct)) k.act
    (Or.inr (by rw [e1]; exact nbr_runnable rvm)) (Foot.cur0w f1 (Set.empty_subset _)), k.idleW,
    fun y hy => k.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) fun _ => ⟨by simp, by simp⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`vcpu::check ct` with the run's carry** (module docstring; QueueDecVcpuRunB's `check.ub`). -/
theorem vcpu.check.rq (hA : P0.ArchTotal ar) {s x : S} {ct vc : U64} (h : C0 s x)
    (d : RQ st H Cs Vc U ct s x) (hy : ct ∈ H.tcbs) (hrv : L.mem x (runVcpuA ct) = vc) (hvc : vc ∈ Vc)
    (hW : ∀ v ∈ Vc, VcWords H.omega H.frame v) (hUs : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b)
    (hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U ct (L.ksb s)) → RunBuf st U x' ct) (a : A) :
    vcpu.check st ar x a ct ⦃ s' _ => (C0 s s') ∧ RQ st H Cs Vc U ct s s' ⦄ := by
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hW v hv o ho h8).2.1, (hW v hv o ho h8).2.2⟩
  have hUx : ∀ {x1 : S}, RQ st H Cs Vc U ct s x1 → ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits x1 b :=
    fun d1 b hb => (hUs b hb).ksb d1.w.1
  obtain ⟨Ac1, hb1⟩ := h.bxi
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, hSg⟩ := hb1.blk
  have hT := hq.tcbs
  have hta := hT ct hy
  have hN := hq.nodes _ hq.cur
  have hct : L.curW x ∈ H.tcbs := hq.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 (And.intro h d)
  rename_i hvm0
  have hvm : L.mem x (stA ct) = sched.TS_RUNNING_VM := by
    rw [← ei]; by_contra hne; exact hvm0 (bne_iff_ne.mpr hne)
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hv0 : L.mem x (core.num.U64.wrapping_add ct 3672#u64) = 0#u64
  · rw [if_pos hv0]
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ x _ L.total) fun ip _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.regW x hta (by simp [layout.reg.FAULT_IP]) (WritesIn.refl _ _))
      fun s1 w1 => ?_
    obtain ⟨F1, -, S1⟩ := UbF.regs h hy w1
    have d1 := d.trans (RQ.ofV hb1.blk hy (hUx d) hWv (rnv_regs hy w1) F1.idle)
    obtain ⟨_, _, _, q1⟩ := Cur0.q F1.cur
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.running_ub F1.cur hy (by rw [S1 ct hy]; exact hvm)
      (F1.rv0 ct hy hv0)) (sts_fine s1 ct sched.TS_RUNNING (q1.nodes _ q1.cur) hta)) fun s2 hw2 => ?_
    obtain ⟨hh, w2⟩ := hw2
    obtain ⟨Ac2, hb2⟩ := F1.cur.bxi
    have w2' : WritesIn st s1 s2 (RnV st H.tcbs Cs Vc U ct (L.ksb s1)) := rnv_sts q1.cur rfl w2
    exact (WP.spec_ok _).2 (And.intro hh.1.cur (d1.trans (RQ.ofV hb2.blk hy (hUx d1) hWv w2' hh.1.idle)))
  rw [if_neg hv0]
  have hvx : L.mem x (wa ct 3672#u64) = vc := hrv
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val x _) fun n en => ?_
  split
  · rename_i hn
    refine WP.spec_bind (obj.Ntfn.state.spec x n) fun i3 ei3 => ?_
    split
    · rename_i hact0
      have hn0 : n ≠ 0#u64 := by simpa using hn
      have hact : L.epState x n = obj.NTFN_ACTIVE := by rw [← ei3]; exact hact0
      have hnH : H n = some .ntfn := by rw [en]; exact hX.2.2.bnd _ hy (by rw [← en]; exact hn0)
      obtain ⟨E, EQ, hEW⟩ := hq.eps
      have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hnH)
      obtain ⟨hE, hEN, -⟩ := hEW.1 n he
      have hTS := epTSA_val hE
      have a2 : Aligned (epTSA n) := (ep_aligned hE).2
      refine WP.spec_bind (obj.Ntfn.badge.any x n) fun bd _ => ?_
      refine WP.spec_bind (obj.Ntfn.set_state.val x n _) fun s1 e1 => ?_
      subst e1
      obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, -, -, -, -⟩ :=
        ntfn_idle_all hq hB hX hS hSg hnH (by rw [hact, ntfn_active_val]; decide)
      have hout : OutsideObjs st H.tcbs Cs x (epTSA n) := by
        refine ⟨a2, fun t ht => ?_, fun c hc => ?_⟩
        · have := hE.disj t ht; rw [hTS]; omega
        · have := hEN.1 c hc; rw [hTS]; omega
      have hw := writesIn_wr (st := st) (s := x)
        (v := (L.mem x (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) a2
      obtain ⟨an, ecs⟩ := ani_of_wi hw hN hq.cur hT fun b e => Or.inl (by rw [e]; exact hout)
      have c1 : C0 s (L.wr x (epTSA n) ((L.mem x (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) :=
        Cur0.mk h (BlkOK.bxi ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩) an.2.2 ecs
          (Or.inl (by rw [scA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)))
          (Or.inl an.1) (Or.inl (by rw [stA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)))
          (hw.mono fun b e => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, Or.inr hnH, Or.inr e⟩)))))
      have d1 := d.trans (RQ.ofN (Vc := Vc) (U := U) (ct := ct) hb1.blk hnH)
      have st1 : L.mem (L.wr x (epTSA n) ((L.mem x (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)))
          (stA ct) = sched.TS_RUNNING_VM := by
        rw [stA_eq, f2 _ hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hvm
      have rv1 : L.mem (L.wr x (epTSA n) ((L.mem x (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)))
          (runVcpuA ct) = vc := by
        unfold runVcpuA; rw [f2 _ hy _ (by simp) (by simp) (by simp) (by simp)]; exact hvx
      obtain ⟨Ac2, hb2⟩ := c1.bxi
      have hbuf := hBuf _ d1.w
      refine WP.spec_mono (WP.spec_and (vcpu.complete_run.ub hA c1 a ct _ _ _ _ hy st1
        (fun _ => by rw [rv1]; exact hW vc hvc) (hUx d1) hbuf)
        (vcpu.complete_run.rnv hA c1 hW (hUx d1) a ct _ _ _ _ hy (fun _ => by rw [rv1]; exact hvc)
          (fun _ => hbuf))) fun r hr => ?_
      obtain ⟨s', a'⟩ := r
      exact And.intro hr.1.1.cur (d1.trans (RQ.ofV hb2.blk hy (hUx d1) hWv hr.2 hr.1.1.idle))
    · exact (WP.spec_ok _).2 (And.intro h d)
  · exact (WP.spec_ok _).2 (And.intro h d)

/-! ## `decode_run` -/

/-- **`decode_run`'s tail** from the state before the `RUN_VCPU` write: `RUN_VCPU(ct) := vc`, the guest's Stage-2 root,
`set_thread_state ct TS_RUNNING_VM`, `vcpu.check`. -/
def runTailProg (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (x : S) (a : A)
    (vc ct vt : U64) : Result (core.result.Result Unit error.Exc × S × A) := do
  let (s9, a4) ← vspace.set_stage2_root st ar (L.wr x (core.num.U64.wrapping_add ct 3672#u64) vc) a vt
  let s10 ← sched.set_thread_state st s9 ct sched.TS_RUNNING_VM
  let (s11, a5) ← vcpu.check st ar s10 a4 ct
  ok (core.result.Result.Ok (), s11, a5)

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errQ" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (hErr _)
  | (simp only [bind_ok, bind_tc_ok, lift, error.illegal, error.truncated, error.range, error.invalid_arg,
      error.invalid_cap]
     first | exact hErr _ | exact (WP.spec_ok _).2 (hErr _)))

set_option hygiene false in
/-- A total step whose value is not needed. -/
local macro "tbQ" : tactic => `(tactic| (refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_))

set_option hygiene false in
/-- `decode_run`'s tail from the stall of the bound TCB (both branches of the VGIC check). -/
local macro "runQ" : tactic => `(tactic| (
  -- #134: the bound TCB is stalled unless it is inactive
  step with obj.Tcb.state.spec as ⟨i18, _⟩
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      UbF st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s r.1 ∧
      WritesIn st s r.1 (RnV st H.tcbs Cs Vc U0 (L.curW s) (L.ksb s)) ∧
      (∀ b ∈ H.omega, L.mem r.1 b = L.mem s b) ∧
      (r.1 = s ∨ smp.remote_tcb_stall st ar s a (L.mem s (wa vc vcpu.TCB)) = ok (r.1, r.2))) ?_ ?_
  · split
    · refine WP.spec_mono (spec_eqv (WP.spec_and (smp.remote_tcb_stall.ub hA c0 a _)
        (smp.remote_tcb_stall.rnv (Vc := Vc) (U := U0) (ct := L.curW s) hA c0 a _))) ?_
      rintro ⟨s2', a1'⟩ ⟨e, ⟨F, -, -⟩, w, k⟩
      exact ⟨F, w, k, Or.inr e⟩
    · exact (WP.spec_ok _).2 ⟨UbF.refl c0, WritesIn.refl _ _, fun _ _ => rfl, Or.inl rfl⟩
  rintro ⟨s2, a1⟩ ⟨F2, w2, k2, hst⟩
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  have d2 := stp c0 (RQ.refl s) w2 F2.idle
  have tc2 : L.mem s2 (wa vc vcpu.TCB) = 0#u64 ∨ L.mem s2 (wa vc vcpu.TCB) ∈ H.tcbs := by
    rw [vcpu.tcb_off, k2 _ (hw 0#u64 (by simp) (by simp)).2.1, ← vcpu.tcb_off]; exact hT0
  step with LawfulStore.cur_cpu_spec as ⟨cc, ecc⟩
  try simp only [lift, bind_ok, L.read_eq]
  -- the flushes (Arch only); #130: with the sanitised VGIC words
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) ?_
  first | (rintro ⟨a2, vg⟩ -) | (intro a2 _)
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  try simp only [lift, bind_ok, L.write_eq]
  have hx8 := hw vcpu.OWNER_CPU (by simp [vcpu.OWNER_CPU]) (by simp [vcpu.OWNER_CPU])
  obtain ⟨F3, -, -⟩ := UbF.omega (v := core.num.U64.wrapping_add cc 1#u64) F2.cur hx8.1 hx8.2.1 hx8.2.2
  have J3 := VcJ.wr (v := core.num.U64.wrapping_add cc 1#u64) (And.intro F2.cur tc2) hw (o := vcpu.OWNER_CPU)
    (by simp [vcpu.OWNER_CPU]) (by simp [vcpu.OWNER_CPU]) (by simp [vcpu.OWNER_CPU])
  have d3 := stp F2.cur d2 (rnv_wr_vc hvc (by simp [vcpu.OWNER_CPU]) (by simp [vcpu.OWNER_CPU]) hx8.1) F3.idle
  have f3 : WritesIn st s2 (L.wr s2 (wa vc vcpu.OWNER_CPU) (core.num.U64.wrapping_add cc 1#u64)) (WsfW H.tcbs vc) :=
    (writesIn_wr hx8.1).mono fun _ e => Or.inl ⟨vcpu.OWNER_CPU, by simp [vcpu.OWNER_CPU], by simp [vcpu.OWNER_CPU],
      by simp [vcpu.OWNER_CPU], e⟩
  refine WP.spec_bind (vcpu.write_state_from_frame.vcjw hA D.user hw _ _ _ _ J3) fun s4 hJ4 => ?_
  obtain ⟨J4, w4⟩ := hJ4
  have f4 : WritesIn st s2 s4 (WsfW H.tcbs vc) := (f3.trans w4).mono fun _ h => h.elim id id
  have i4 : L.idleW s4 = L.idleW (L.wr s2 (wa vc vcpu.OWNER_CPU) (core.num.U64.wrapping_add cc 1#u64)) := by
    obtain ⟨_, _, _, q3⟩ := Cur0.q F3.cur
    refine (ani_of_wi w4 (q3.nodes _ q3.cur) q3.cur q3.tcbs fun b hb => ?_).1.2.1
    rcases hb with ⟨o, -, ho, h8, rfl⟩ | ⟨t, ht, K, k1, k2, -, e⟩
    · exact Or.inl (q3.omega _ (hw o ho h8).2.1)
    · exact Or.inr ⟨t, ht, K, by omega, e⟩
  have d4 := stp F3.cur d3 (rnv_wsf hvc w4) i4
  try simp only [lift, bind_ok, L.write_eq]
  have hx24 := hw vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
  have hx32 := hw vcpu.RUN_OFFSET (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET])
  have hx40 := hw vcpu.RUN_OUT_MASK (by simp [vcpu.RUN_OUT_MASK]) (by simp [vcpu.RUN_OUT_MASK])
  obtain ⟨F5, -, -⟩ := UbF.omega (v := L.curW s) J4.1 hx24.1 hx24.2.1 hx24.2.2
  have d5 := stp J4.1 d4 (rnv_wr_vc hvc (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]) hx24.1) F5.idle
  obtain ⟨F6, -, -⟩ := UbF.omega (v := off) F5.cur hx32.1 hx32.2.1 hx32.2.2
  have d6 := stp F5.cur d5 (rnv_wr_vc hvc (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET]) hx32.1) F6.idle
  obtain ⟨F7, -, -⟩ := UbF.omega (v := outm) F6.cur hx40.1 hx40.2.1 hx40.2.2
  have d7 := stp F6.cur d6 (rnv_wr_vc hvc (by simp [vcpu.RUN_OUT_MASK]) (by simp [vcpu.RUN_OUT_MASK]) hx40.1)
    F7.idle
  have f7 := ((f4.trans (writesIn_wr (v := L.curW s) hx24.1)).trans
    ((writesIn_wr (v := off) hx32.1).trans (writesIn_wr (v := outm) hx40.1))).mono (B := WsfW H.tcbs vc) fun _ h => by
      rcases h with (h | e) | e | e
      · exact h
      · exact Or.inl ⟨vcpu.RUN_CALLER, by simp [vcpu.RUN_CALLER], by simp [vcpu.RUN_CALLER],
          by simp [vcpu.RUN_CALLER], e⟩
      · exact Or.inl ⟨vcpu.RUN_OFFSET, by simp [vcpu.RUN_OFFSET], by simp [vcpu.RUN_OFFSET],
          by simp [vcpu.RUN_OFFSET], e⟩
      · exact Or.inl ⟨vcpu.RUN_OUT_MASK, by simp [vcpu.RUN_OUT_MASK], by simp [vcpu.RUN_OUT_MASK],
          by simp [vcpu.RUN_OUT_MASK], e⟩
  have hrc : L.mem (L.wr (L.wr (L.wr s4 (wa vc vcpu.RUN_CALLER) (L.curW s)) (wa vc vcpu.RUN_OFFSET) off)
      (wa vc vcpu.RUN_OUT_MASK) outm) (wa vc vcpu.RUN_CALLER) = L.curW s := by
    have hfit := I.del.vc.fit vc hvc
    have ev : ∀ o : U64, o.val < 4096 → (wa vc o).val = vc.val + o.val := fun o ho => by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have c24 : vcpu.RUN_CALLER.val = 24 := by simp [vcpu.RUN_CALLER]
    have c32 : vcpu.RUN_OFFSET.val = 32 := by simp [vcpu.RUN_OFFSET]
    have c40 : vcpu.RUN_OUT_MASK.val = 40 := by simp [vcpu.RUN_OUT_MASK]
    have n1 : wa vc vcpu.RUN_OFFSET ≠ wa vc vcpu.RUN_CALLER := fun e => by
      have h := congrArg UScalar.val e
      rw [ev _ (by omega), ev _ (by omega)] at h
      omega
    have n2 : wa vc vcpu.RUN_OUT_MASK ≠ wa vc vcpu.RUN_CALLER := fun e => by
      have h := congrArg UScalar.val e
      rw [ev _ (by omega), ev _ (by omega)] at h
      omega
    rw [L.mem_wr _ _ _ _ hx40.1 hx24.1, if_neg n2, L.mem_wr _ _ _ _ hx32.1 hx24.1, if_neg n1, L.mem_wr_same hx24.1]
  refine WP.spec_mono (hTail s2 _ a a1 a2 hst f7 hrc F7.cur d7) fun q h => ?_
  obtain ⟨r, s', a'⟩ := q
  exact h))

set_option maxHeartbeats 4000000 in
/-- **`decode_run` up to its tail** (`replyTailProg`'s shape): the error leaves keep the state (`hErr`); a run that passes the
checks is the stall of the guest's TCB (or nothing), writes of `vc`'s and TCB registers' words (`WsfW`), then
`runTailProg` (`hTail`, from the carry `Cur0` and `RQ`). -/
theorem vcpu.decode_run.pcr (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) (len : U64) (call : Bool) (buf : U64) {Φ : core.result.Result Unit error.Exc → S → Prop}
    (hErr : ∀ e, Φ (.Err e) s)
    (hTail : ∀ (x0 x : S) (a0 a1 a' : A),
      (x0 = s ∨ smp.remote_tcb_stall st ar s a0 (L.mem s (wa vc vcpu.TCB)) = ok (x0, a1)) →
      WritesIn st x0 x (WsfW H.tcbs vc) → L.mem x (wa vc vcpu.RUN_CALLER) = L.curW s → (C0 s x) →
      RQ st H Cs Vc {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.curW s) s x →
      runTailProg st ar x a' vc (L.curW s) (L.mem s (wa vc vcpu.TCB)) ⦃ q => Φ q.1 q.2.1 ⦄) :
    vcpu.decode_run st ar s a vc len call buf ⦃ r s' _ => Φ r s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hb0 : BK s := D.bxi.blk
  have hT : TcbPlaced H.tcbs := hb0.1.choose_spec.choose_spec.tcbs
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have c0 : C0 s s := (Stalled.refl0 D).cur0 D
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have hw : VcWords H.omega H.frame vc := hW' vc hvc
  have hT0 := (I.vty.obj vc hvc).2.1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  let U0 : Set U64 := {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have stp : ∀ {x x' : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      WritesIn st x x' (RnV st H.tcbs Cs Vc U0 (L.curW s) (L.ksb x)) → L.idleW x' = L.idleW x →
      RQ st H Cs Vc U0 (L.curW s) s x' := fun {x x'} c d w hi => by
    obtain ⟨Ac', hb⟩ := c.bxi
    exact d.trans (RQ.ofV hb.blk hct (fun b hb' => (hUs b hb').ksb d.w.1) hWv w hi)
  unfold vcpu.decode_run
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  refine spec_ite (fun _ => ?_) (fun _ => by errQ)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun off _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun inm _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun outm _ => ?_
  tbQ
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  rw [show obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) by
    simp [obj.Tcb.slot, lift, sbWordA], bind_ok]
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st _ s hS) fun c _ => ?_
  cases c
  all_goals try errQ
  rename_i ptr fsz rights dev x1 x2 x3 x4
  try dsimp only
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (P0.capability.FrameSize.bits.p0 fsz) fun bits _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun size1 _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun hlt => ?_)
  step as ⟨i8, _⟩
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  try simp only [lift, bind_ok, L.read_eq]
  refine spec_ite (fun _ => by errQ) (fun ht0 => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  -- #134: the current thread may not have a bound VCPU
  tbQ
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine spec_ite (fun _ => by errQ) (fun _ => ?_)
  refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
  refine WP.spec_bind (hA.vcpu_gic_version a) fun i12 _ => ?_
  tbQ
  tbQ
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => by runQ)
  refine WP.spec_bind (P0.vcpu.read_vgic_frame.p0 st s _ lrs _ hS) fun o _ => ?_
  rcases o with _ | v
  · try dsimp only
    errQ
  · rcases v with ⟨vh, va⟩
    try dsimp only
    runQ

set_option maxHeartbeats 4000000 in
/-- **`decode_run.runQ` exporting the slot fact** (A64-S1A gen 41). -/
theorem vcpu.decode_run.runS (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc)) (a : A)
    (len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_run st ar s a vc len call buf ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hb0 : BK s := D.bxi.blk
  have hT : TcbPlaced H.tcbs := hb0.1.choose_spec.choose_spec.tcbs
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have c0 : C0 s s := (Stalled.refl0 D).cur0 D
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have hw : VcWords H.omega H.frame vc := hW' vc hvc
  have hT0 := (I.vty.obj vc hvc).2.1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  have E0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧ OSKeep st OS s s :=
    (fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, hb0⟩ id (PoolR.refl s) (ArmVs.refl s))
  -- the run frame
  let U0 : Set U64 := {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have stp : ∀ {x x' : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      WritesIn st x x' (RnV st H.tcbs Cs Vc U0 (L.curW s) (L.ksb x)) → L.idleW x' = L.idleW x →
      RQ st H Cs Vc U0 (L.curW s) s x' := fun {x x'} c d w hi => by
    obtain ⟨Ac', hb⟩ := c.bxi
    exact d.trans (RQ.ofV hb.blk hct (fun b hb' => (hUs b hb').ksb d.w.1) hWv w hi)
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I hb0 (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  -- the close
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
        OSKeep st OS s x := fun {x} c d => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc hb0 B.ly.h0 Y B.vr f d.lv d.ep (runnable_ne_reply D.run)
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (runnable_ne_inactive D.run)⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [B.ly.h0] at hk; cases hk
    have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) hb0 I.del.sca hp0 hp0 B d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunW0 I B hks P.core0 hb0 f hS' hb'.blk
    exact ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I hb0 f⟩
  refine vcpu.decode_run.pcr hA I D P hcap a len call buf (Φ := fun _ s' =>
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s')
    (fun _ => E0) fun x0 x a0 a1 a2 _ _ _ c d => ?_
  unfold runTailProg
  obtain ⟨c8, i8, e8, -⟩ := Cur0.vfC (K := 3672#u64) (v := vc) c hct (Or.inr (by simp))
  have d8 := stp c d (rnv_wr_rv hT hct) i8
  refine WP.spec_bind (set_stage2_root_same hA _ a2 _) ?_
  rintro ⟨s9, a3⟩ e9
  try simp only [uncurry_apply_pair, WP.uncurry'_pair] at e9 ⊢
  subst e9
  obtain ⟨_, _, _, q8⟩ := Cur0.q c8
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.vm_cur0I c8 (Cur0.curEq c8))
    (sts_fine _ (L.curW s) sched.TS_RUNNING_VM (q8.nodes _ q8.cur) (hT _ hct))) fun s10 hs10 => ?_
  obtain ⟨⟨c10, i10, k10⟩, w10⟩ := hs10
  have d10 := stp c8 d8 (rnv_sts q8.cur rfl w10) i10
  refine WP.spec_bind (vcpu.check.rq hA c10 d10 hct (by rw [k10 _ hct]; exact e8) hvc hW' hUs hBuf a3) ?_
  rintro ⟨s11, a4⟩ hs11
  obtain ⟨c11, d11⟩ := hs11
  exact (WP.spec_ok _).2 (fin c11 d11)

set_option maxHeartbeats 4000000 in
/-- **`ARMVCPURun` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem vcpu.decode_run.runQ (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc)) (a : A)
    (len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_run st ar s a vc len call buf ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (vcpu.decode_run.runS hA I D P B Y hks hcap a len call buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact ⟨h.1, h.2.1, h.2.2.1⟩

local macro "lbl_neV" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUReadReg,
    fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUAckVPPI, fl4_abi.label.ARMVCPUReadState,
    fl4_abi.label.ARMVCPUWriteState, fl4_abi.label.ARMVCPURun]))

/-- **`run_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.run_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPURun)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  iterate 7
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neV
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact WP.spec_mono (vcpu.decode_run.runS hA I D P B Y hks hcap a len call buf) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-- **The `Vcpu` arm of `decode_invocation` at Run to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.run_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPURun)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.run_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
