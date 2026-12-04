/-
P3 (aarch64, A64-P3 Stage 3, Lift 3d): **SchedControl ConfigureFlags at the record** (`JSyscallA.scCfgA`).

`decode_invocation` on a SchedControl cap at a syscall entry: `decode_sched_control` writes the caller's `Restart` and
runs `configure_flags` on the extra cap's SC (`cfg_configure_flagsA`); the spec invariants are the walk of
`P3/Stage3ScCfgSpecA`. The record's active-SC set changes (to `Ac'`, from `decodeFinA`); `κ` does not (one core:
the SC's `CORE` word is `0` before and after). The spec effect pins `commit_time`'s zeroed `consumedTime`.

Named premises:
* [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hT` (timer agreement), `hAgree` (minimum budget);
* [S] `h1` (`numNodes = 1`: same core, the remote stall), `hdec` (the spec decoder accepts; the `Err` returns are not
  lifted).

Derived from the record (no longer premises): the cap's core is the current one (`CapTyA`'s `SchedControl` clause,
`numNodes = 1`), the bound thread names the SC back (`ScExtra.tsc`, l4v `sym_refs`), the spec SC has the heap object's
size (`JStage3A.scSize`'s non-idle equality: the SC named by an OS cap is no idle SC).

The arm ends in `Sched.BodyEndA` (the record's `BodyOKA` and the kept current thread): the current SC's head facts at
the end are `configure_flags`' own `OffReadyA` / `OffOKA` (`cfg_configure_flagsA`), the clock is kept (`cfg_tmA`).

Decode-site case hypotheses (not record facts, as in `P3/CnodeCopyA` and the VSpace arms): `hex` (`ExtraRelA`, the
spec's extra caps against FL4's extra slots: the front end's `ExtraOKA.rel1`), `hlen` / `hargs` (the message words),
`hslbl` (the spec label).

New module.
-/
import Fl4ProofsA64.P3.Stage3ScCfgSpecA
import Fl4ProofsA64.P3.ScCfgTopA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3SchedExitFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The record gives the walk's ready-queue placement** (`SchedRestA.rq` / `rqDom` / `prio`, `SchedCoreA.inQ`). -/
theorem rqDomPrio_ofSRA (H' : SchedSRA st Z m κ s σ) : RqDomPrio σ := by
  intro f d p x hx hm
  have hd : d = 0 := by
    by_contra h
    rw [H'.rest.rqDom d p h] at hm
    cases hm
  subst hd
  obtain ⟨q, hq⟩ : ∃ q : U64, q = ⟨p.setWidth 64⟩ := ⟨_, rfl⟩
  have vq : q.val = p.toNat := by
    rw [hq]
    show (p.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans p.isLt (by decide))
  have q256 : q.val < 256 := by rw [vq]; exact p.isLt
  have ep : BitVec.ofNat 8 q.val = p := by rw [vq]; simp
  have h := H'.rest.rq q q256
  rw [ep] at h
  rw [h] at hm
  obtain ⟨u, hu, e⟩ := List.mem_map.1 hm
  have hc := H'.sch.cpuCs
  have huT : u ∈ Z.T := H'.core.memT hc q256 hu
  obtain ⟨y, hy, hdom, -, hpr⟩ := H'.rest.prio u huT
  rw [e, hx] at hy
  cases hy
  have hin := (H'.core.inQ _ hc q q256 u hu).2
  refine ⟨hdom.symm, BitVec.eq_of_toNat_eq ?_⟩
  rw [← vq, ← hpr, hin]

/-! ### The clock across ConfigureFlags (`TmKeepA`: current time, timer flag, last machine time) -/

instance (p : ObjRef) : TmInst (maybeAddEmptyTail (Z := Unit) p) := ⟨by unfold maybeAddEmptyTail; tmres⟩
instance (p : ObjRef) (k : Nat) (b per : Ticks) : TmInst (refillNew (Z := Unit) p k b per) :=
  ⟨by unfold refillNew; tmres⟩
instance (p : ObjRef) (per b : Ticks) (k : Nat) : TmInst (refillUpdate (Z := Unit) p per b k) :=
  ⟨by unfold refillUpdate; tmres⟩
instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    TmInst (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; tmres⟩
instance (t : ObjRef) : TmInst (tcbReleaseEnqueue (Z := Unit) t) :=
  ⟨by unfold tcbReleaseEnqueue readyTimesAppend; tmres⟩
instance (p : ObjRef) : TmInst (postpone (Z := Unit) p) := ⟨by unfold postpone; tmres⟩
instance (p : ObjRef) : TmInst (fl4SchedContextResume (Z := Unit) p) := ⟨by unfold fl4SchedContextResume; tmres⟩

/-- ConfigureFlags keeps the current time and the machine's last time. -/
theorem cfg_tmA (iv : SchedControlInvocation) : TmPresA (invokeFl4SchedControlConfigureFlags (Z := Unit) iv) := by
  unfold invokeFl4SchedControlConfigureFlags
  cases iv
  tmres

/-- **SchedControl ConfigureFlags at a syscall entry** (module docstring). -/
theorem JSyscallA.scCfgA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hT : ScCfgTimeAgreeA ar a) (hAgree : fl4MinBudget = MIN_BUDGET)
    {slot lbl len buf cpu : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedControl cpu)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedControlConfigureFlags)
    {slbl : Data} (hslbl : genInvocationType slbl = .schedControlConfigureFlags)
    {args : List U64} (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    {x0 p sb : U64} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx0n : x0 ≠ 0#u64)
    (hc0 : capA st s x0 = .SchedContext p sb)
    {excaps : List Fl4SpecA64.Cap} (hex : ExtraRelA Z.th (L.mem s) x0 excaps)
    {bS pS : Ticks} {mr : Nat} {bd fl : Word}
    (hdec : (decodeFl4SchedControlInvocation (Z := Unit) slbl (args.map UScalar.bv) excaps).run σ =
      ({(.ok (.invokeSchedControlConfigureFlags (specPtr p) bS pS mr bd fl), σ)}, False)) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeFl4SchedControlConfigureFlags (Z := Unit)
        (.invokeSchedControlConfigureFlags (specPtr p) bS pS mr bd fl) σ1 = ({((), σ2)}, False) ∧
      (∃ y k, σ1.kheap (specPtr p) = some (.schedContext y k) ∧
        σ2.consumedTime = if y.scTcb ≠ none ∧ σ1.curSc = specPtr p then 0 else σ1.consumedTime) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl Ac', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  -- the SchedControl cap's core (`CapTyA`: below `numNodes = 1`, so the current core)
  have hcs : cpu ∈ Z.Cs := by
    have k := (T0.capTy slot hslot).2.2.2.2 cpu hcap
    have c0 := hCs _ J.sr.sch.cpuCs
    rw [h1] at k c0
    have e : cpu = L.cpu s := UScalar.eq_of_val_eq (by omega)
    rw [e]
    exact J.sr.sch.cpuCs
  -- the extra cap's SC
  have hxm : x0 ∈ extra.val := by
    have hl : (0#usize : Usize).val < extra.val.length := by rw [extra.property]; simp
    obtain ⟨y, hy, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra 0#usize hl)
    rw [ok_inj_ff (hx0.symm.trans hy), e]
    exact List.mem_of_getElem? (i := 0) (by simp [hl])
  have hxO : x0 ∈ OS := hext x0 hxm hx0n
  have hH : H p = some (.sc sb.val) := (T0.capTy x0 hxO).2.2.2.1 p sb hc0
  have hpS : p ∈ H.scs := ⟨_, hH⟩
  have hc : p ∈ Z.C := by rw [← J.scs]; exact hpS
  have hci : specPtr p ≠ m.idleScOf m.curCore := T0.ciSc x0 hxO p sb hc0
  have hname : scNameA m p = specPtr p := by unfold scNameA; rw [if_neg hci]
  have hp0 : p ≠ 0#u64 := J.scNZ p hc
  -- the SC's bound thread names it back (`TSc`, l4v `sym_refs` for `sc_tcb` / `tcb_sched_context`)
  have hbound : L.mem s (scTcbA p) ≠ 0#u64 → L.mem s (scA (L.mem s (scTcbA p))) = p :=
    J.sys.ent.bxi.2.2.1.2.2.tsc p hpS hp0
  have hni : NotIdleScA m (scNameA m p) := by
    rw [hname]
    refine ⟨J.sr.sch.scOff p hc hci, fun c hcN => ?_⟩
    have hcc : m.curCore = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (T0.curCore_lt hCs) h1)
    have hc1 : c = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hcN h1)
    have e : c = m.curCore := hc1.trans hcc.symm
    rw [e]
    exact hci
  have hsb64 : sb.val < 64 := by
    obtain ⟨hP, -⟩ := J.sys.ent.bxi.2.2.1.1.sc p hpS
    have h64 := hP.lt64
    have e : H.scBits p = sb.val := by simp [Heap.scBits, hH]
    omega
  -- the spec SC's size (record edit #8b-D (a): equality at a non-idle SC)
  have hsize : ∀ y k, σ.kheap (scNameA m p) = some (.schedContext y k) → k + minSchedContextBits = sb.val :=
    fun y k h => ((J.toJStage3A.scSize p hc y k h).2 hni).trans (by simp [Heap.scBits, hH])
  have hscB : ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ q sz, capA st s x = .SchedContext q sz → sz.val = H.scBits q := by
    intro x hx hxn q sz h
    have e := (T0.capTy x (hext x hx hxn)).2.2.2.1 q sz h
    simp [Heap.scBits, e]
  -- the caller's restart
  obtain ⟨c0, hc0d⟩ : ∃ c, c = L.curW s := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ q, q = L.wr s (stA c0) sched.TS_RESTART := ⟨_, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ q, q = stUpdA σ σ.curThread xc .restart := ⟨_, rfl⟩
  rw [← hc0d] at hst J1 hargs
  rw [← hs1] at hst J1
  rw [← hσ1] at hsp J1
  have hcZ : c0 ∈ Z.T := by rw [hc0d]; exact J.sr.curT
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have farT : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u = c0 → K.val ≠ 3328) →
      L.mem s1 (wa u K) = L.mem s (wa u K) := fun u hu K k1 k2 k3 => by
    rw [hs1]
    refine mem_wr_ne' sA (field_aligned hu k1 k2) ?_
    rw [stA_eq]
    exact field_ne (K2 := K) hca hu (by simp) k1 (fun e => by simpa using Ne.symm (k3 e.symm))
  have sact1 : SActA σ1 :=
    ⟨fun u h => by rw [hσ1] at h ⊢; exact J.sact.f1 u h,
      ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
        Or.inr (Or.inl rfl)⟩⟩
  have nsw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u h => J.noSwitch u (by rw [hσ1] at h; exact h)
  have act1 : σ1.schedulerAction = .resumeCurThread := by rw [hσ1]; exact J.act
  have ccur : σ.curThread = specPtr c0 := by rw [hc0d]; exact J.j.1.sch.curThread
  have hrun : runnable xc.tcbState = true := by
    have hcode := J.yieldQueueA.states c0 hcZ xc (ccur ▸ hkc)
    have hr := J.running
    rw [← hc0d] at hr
    have hv := hnvm
    rw [← hc0d] at hv
    rcases hr with h | h | h
    · rw [h, ts_vals.1] at hcode
      revert hcode
      cases xc.tcbState with
      | running => intro _; rfl
      | restart => intro _; rfl
      | ext e => cases e; simp [tsCodeA]
      | _ => simp [tsCodeA]
    · rw [h, ts_vals.2.1] at hcode
      revert hcode
      cases xc.tcbState with
      | running => intro _; rfl
      | restart => intro _; rfl
      | ext e => cases e; simp [tsCodeA]
      | _ => simp [tsCodeA]
    · exact absurd h hv
  obtain ⟨-, I1, O1, R1, Ac1⟩ := cfgRestartTimingA (st := st) J.sr J.curInv J.offOK J.offReady J.actIdle ccur
    (ccur ▸ hkc) hrun (ccur ▸ hsp)
  -- the SC and its bound thread
  obtain ⟨y0, n0, hk0, hy0⟩ := J.sr.scr.sc p hc
  obtain ⟨y1, n1, hk1, hy1⟩ := J1.sr.scr.sc p hc
  have hkk : σ1.kheap (scNameA m p) = some (.schedContext y0 n0) := by
    simp only [hσ1, stUpdA, setObjA]
    rw [Function.update_of_ne (fun e => by rw [e, hkc] at hk0; cases hk0)]; exact hk0
  rw [hkk] at hk1
  cases hk1
  have optInj : ∀ u v : U64, optRefS u = optRefS v → u = v := fun u v h => by
    by_cases hu : u = 0#u64 <;> by_cases hv : v = 0#u64
    · exact hu.trans hv.symm
    · rw [hu, optRefS_zero, optRefS_ne hv] at h; cases h
    · rw [hv, optRefS_zero, optRefS_ne hu] at h; cases h
    · rw [optRefS_ne hu, optRefS_ne hv] at h
      exact specPtr_inj (Option.some.inj h)
  have hT1 : L.mem s1 (scTcbA p) = L.mem s (scTcbA p) := by
    apply optInj
    rw [scTcbA_eqSc, ← hy1.tcb, ← hy0.tcb]
  have hbx1 := J1.sys.ent.bxi
  have hcpu1 : L.cpu s1 = cpu := by
    have c1 := hCs _ J1.sr.sch.cpuCs
    have c2 := hCs _ hcs
    exact UScalar.eq_of_val_eq (by omega)
  have hcore : L.mem s1 (scCoreA p) = L.cpu s1 := by
    rw [J1.sr.scCore p hc]
    have c1 := J1.scCpu p hc
    have c2 := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hκ : Function.update κ p cpu = κ := by
    rw [← hcpu1, ← hcore, J1.sr.scCore p hc]
    exact Function.update_eq_self _ _
  have bound : ∀ t, L.mem s1 (scTcbA p) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s1 (scA t) = p ∧
        ∀ z, σ1.kheap (specPtr t) = some (.tcb z) → z.tcbSchedContext = some (scNameA m p) := by
    intro t ht h0
    have es : L.mem s (scTcbA p) = t := hT1.symm.trans ht
    have htZ : t ∈ Z.T := by
      rw [← es, ← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 p hpS (es ▸ h0)
    have hta : TcbAddr t := J.sr.core.tcbs t htZ
    have hb : L.mem s1 (scA t) = p := by
      refine (farT t hta 3464#u64 (by simp) (by simp) (fun _ => by simp)).trans ?_
      have h := hbound (es ▸ h0)
      rw [es] at h
      exact h
    refine ⟨htZ, hb, fun z hz => ?_⟩
    obtain ⟨z', h⟩ := J1.sr.sch.tcb t htZ
    have hz' := h.1
    have hsc := h.2
    have ez : z' = z := KernelObject.tcb.inj (Option.some.inj (hz'.symm.trans hz))
    rw [← ez, hsc, hb]
    unfold optScA
    rw [if_neg hp0]
    rfl
  have hLoc : CfgOwnerLocalA (st := st) (ar := ar) Z m s1 a σ1 p := by
    intro h0
    obtain ⟨htZ, hb, hz⟩ := bound (L.mem s1 (scTcbA p)) rfl h0
    have affS : ScAff st H.tcbs s1 := hbx1.2.2.1.2.2.aff
    have eaff := affS.core_eq (by rw [J.tcbs]; exact htZ) (fun h => hp0 (hb.symm.trans h))
    rw [hb] at eaff
    exact ⟨htZ, eaff.trans hcore, hcore, hz,
      (J1.toTA sact1 nsw1).stall_singleA hCs h1 htZ⟩
  -- the spec decoder's invocation and `configure_flags`
  have hct : sched.cur_thread st s = ok c0 := by rw [hc0d]; exact cur_thread_ok s
  have D := cfg_decode_sched_controlA (st := st) (ar := ar) Z.th s a hT σ lbl slbl (iff_of_true hslbl hlbl) cpu len
    buf c0 hct args hlen hargs extra x0 hx0 excaps hex
    (fun _ q z h => by
      obtain ⟨-, e⟩ := capability.Cap.SchedContext.inj (hc0.symm.trans h)
      exact e ▸ hsb64)
    (fun inv r => ∃ (budget period num bd' fl' : U64) (τ : State Unit) (Q : U64 → U64 → List U64)
        (R : U64 → List U64),
      inv = .invokeSchedControlConfigureFlags (specPtr p) budget.bv period.bv num.val bd'.bv fl'.bv ∧
      0 < num.val ∧ r.1 = .Ok () ∧ r.2.2 = a ∧
      invokeFl4SchedControlConfigureFlags (Z := Unit)
        (.invokeSchedControlConfigureFlags (scNameA m p) budget.bv period.bv num.val bd'.bv fl'.bv) σ1 =
          ({((), τ)}, False) ∧
      SchedSRA st {Z with Q := Q, R := R} m (Function.update κ p cpu) r.2.1 τ ∧
      McpRelA Z.T m (L.mem r.2.1) τ ∧ YieldRelA Z.T Z.C m (L.mem r.2.1) τ ∧
      CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧ τ.curThread = σ1.curThread ∧ τ.curSc = σ1.curSc ∧
      MFrA (st := st) Z m s1 r.2.1 σ1 τ)
    (by
      intro q qb bu pu er bd' fl' budget period _ hC _ _ _ _ _ hBu hPe hMb hBp hRef
      obtain ⟨eq, eb⟩ := capability.Cap.SchedContext.inj (hc0.symm.trans hC)
      subst eq eb
      obtain ⟨num, hnum⟩ : ∃ x, x = core.num.U64.wrapping_add er sporadic.MIN_REFILLS := ⟨_, rfl⟩
      have maxEq : Fl4SpecA64.maxNumRefills sb.val = absMax sb.val := by
        unfold absMax Fl4SpecA64.maxNumRefills Fl4SpecA64.sizeofSchedContextT Fl4SpecA64.wordSize
          Fl4SpecA64.refillSizeBytes
        rw [if_neg (by omega)]
      have maxBound : absMax sb.val < 2 ^ 64 := by
        unfold absMax
        rw [if_neg (by omega)]
        have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hsb64
        omega
      have vNum : num.val = er.val + 2 := by
        have v2 : sporadic.MIN_REFILLS.val = 2 := by unfold sporadic.MIN_REFILLS; rfl
        rw [maxEq] at hRef
        rw [hnum, wadd_val (by rw [v2]; omega), v2]
      have hm : num.val ≤ absMax (n0 + minSchedContextBits) := by
        rw [hsize _ _ hk0, ← maxEq, vNum]; exact hRef
      rw [hst, bind_ok, ← hnum]
      refine WP.spec_bind (cfg_configure_flagsA J1.yieldQueueA.sched J1.yieldQueueA.states J1.yieldQueueA.mcp
        J1.yieldQueueA.links I1 O1 R1 Ac1 a hAgree hT hc hp0
        hcpu1.symm hni hLoc hkk budget period num bd' fl' hMb hBp (by omega) hm) ?_
      rintro ⟨s2, a2⟩ ⟨ea, τ, Q, R, e, H2, -, M2, Y2, I2, O2, R2, A2, hCt2, hCs2, W2⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      exact ⟨budget, period, num, bd', fl', τ, Q, R, by rw [hBu, hPe, vNum], by omega, trivial, ea, e, H2, M2, Y2,
        I2, O2, R2, A2, hCt2, hCs2, W2⟩)
  obtain ⟨⟨rr, s2, a2⟩, edec, hpost⟩ := exists_of_specA D
  rcases hpost with ⟨e, e', -, herr, -⟩ | ⟨inv, hinv, budget, period, num, bd', fl', τ, Q, Rl, einv, hnum, hr1, hr2,
    hrun2, H2, M2, Y2, I2, O2, R2, A2, hCt2, hCs2, W2⟩
  · rw [hdec] at herr
    have := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst herr))).1
    cases this
  rw [hdec] at hinv
  have ei := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hinv))).1
  cases ei
  injection einv with _ eb ep em ebd efl
  subst eb ep em ebd efl
  change rr = .Ok () at hr1
  change a2 = a at hr2
  change MFrA (st := st) Z m s1 s2 σ1 τ at W2
  subst hr1 hr2
  rw [hname] at hrun2
  rw [hκ] at H2
  have hdecC : syscall.decode_invocation st ar s a2 lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a2) := by
    unfold syscall.decode_invocation
    rw [hct, bind_ok, hcap]
    exact edec
  -- the spec walk
  rw [hname] at hkk
  have hbt : ∀ t, y0.scTcb = some t → ∃ z, σ1.kheap t = some (.tcb z) ∧ z.tcbSchedContext = some (specPtr p) := by
    intro t ht
    have e : y0.scTcb = optRefS (L.mem s1 (scTcbA p)) := by rw [hy1.tcb, ← scTcbA_eqSc]
    rw [e] at ht
    by_cases h0 : L.mem s1 (scTcbA p) = 0#u64
    · rw [h0, optRefS_zero] at ht; cases ht
    rw [optRefS_ne h0] at ht
    cases ht
    obtain ⟨htZ, -, hz⟩ := bound _ rfl h0
    obtain ⟨z, h⟩ := J1.sr.sch.tcb _ htZ
    have hk := h.1
    exact ⟨z, hk, (hz z hk).trans (congrArg some hname)⟩
  have hmem : ((), τ) ∈ (invokeFl4SchedControlConfigureFlags (Z := Unit)
      (.invokeSchedControlConfigureFlags (specPtr p) budget.bv period.bv num.val bd'.bv fl'.bv) σ1).1 := by
    rw [hrun2]; exact Set.mem_singleton _
  obtain ⟨Lτ, Vτ, P⟩ := cfg_spec_walkA hAgree ⟨J1.sinv, J1.sidle, sact1⟩ J1.schedValid (rqDomPrio_ofSRA J1.sr) act1
    hkk hnum hbt
    (fun e => by
      obtain ⟨z, hz, hb, -⟩ := I1.tcb
      obtain ⟨y, j, hs, hy⟩ := J1.sr.inv.back _ _ _ hz hb
      rw [e, hkk] at hs
      cases hs
      rw [hy]
      exact Option.some_ne_none _)
    (by rw [← hname]; exact hni.1) hmem
  obtain ⟨yf, hyf, F, hact, -⟩ := P.sc
  -- objects across the walk
  have keepO : ∀ q o, σ1.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → τ.kheap q = some o := fun q o h ho => by
    rw [P.other q (fun e => by rw [e, hkk] at h; exact ho _ _ (Option.some.inj h).symm)]; exact h
  have backO : ∀ q o, τ.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → σ1.kheap q = some o := fun q o h ho => by
    rw [← P.other q (fun e => by rw [e, hyf] at h; exact ho _ _ (Option.some.inj h).symm)]; exact h
  have keepT : ∀ q z, σ1.kheap q = some (.tcb z) → τ.kheap q = some (.tcb z) := fun q z h =>
    keepO q _ h (fun _ _ e => by cases e)
  have scF : ∀ q y k, σ1.kheap q = some (.schedContext y k) → ∃ y', τ.kheap q = some (.schedContext y' k) ∧
      y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom := fun q y k h => by
    by_cases e : q = specPtr p
    · rw [e, hkk] at h
      cases h
      exact ⟨yf, by rw [e]; exact hyf, F.2.1, F.2.2.1⟩
    · exact ⟨y, by rw [P.other q e]; exact h, rfl, rfl⟩
  have scB : ∀ q y' k, τ.kheap q = some (.schedContext y' k) → ∃ y, σ1.kheap q = some (.schedContext y k) ∧
      y'.scReplies = y.scReplies ∧ y'.scYieldFrom = y.scYieldFrom ∧ (scActive y = true → scActive y' = true) :=
    fun q y' k h => by
      by_cases e : q = specPtr p
      · rw [e, hyf] at h
        cases h
        exact ⟨y0, by rw [e]; exact hkk, F.2.1, F.2.2.1, fun _ => hact⟩
      · exact ⟨y', by rw [← P.other q e]; exact h, rfl, rfl, id⟩
  have Fr := mcs_cfg_frameA hsp (σ := σ) hrun2
  have F1 : SchedFrameA σ1 τ :=
    frame_of_runA (invokeFl4SchedControlConfigureFlags_presA _) hrun2
  have Qk : QKeepA σ1 τ := QKeepA.ofBwd (fun q o h => by
    by_cases e : q = specPtr p
    · rw [e, hyf] at h
      cases h
      exact ⟨.schedContext y0 n0, by rw [e]; exact hkk, QObjA.ofSc fun hr => ⟨F.2.1 ▸ hr, fun _ => hact⟩⟩
    · exact ⟨o, by rw [← P.other q e]; exact h, QObjA.refl o⟩)
    P.dom
  -- the concrete words
  have wr := W2.wr
  have qk : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3592 → L.mem s2 (wa u K) = L.mem s1 (wa u K) := fun u hu K k1 k2 n1 n2 n3 n4 =>
    wr.mem_eq (field_aligned (J1.sr.core.tcbs u hu) k1 k2) (tcbWordNotMWrA J1.sr.toSchedSRN hu k1 n1 n2 n3 n4)
  have hP := J1.iplaced
  have um : τ.machineState.underlyingMemory = σ1.machineState.underlyingMemory := F1.2.2
  have epq : EpStateRel Z.T E Rp Bf (L.mem s2) τ :=
    J1.ep.frame hP.e (fun b hb hf => wr.mem_eq hb (endpFootOffWrite J1.sr.toSchedSRN J1.ipcPlace hf))
      ⟨fun q _ h => keepO q _ h (fun _ _ e => by cases e),
        fun q x h => ⟨x, keepO q _ h (fun _ _ e => by cases e), rfl⟩,
        fun q x h => ⟨x, keepT q x h, rfl, rfl, rfl, rfl, rfl⟩, um⟩
  have ntq : NtfnStateRel N Z.T (L.mem s2) τ :=
    J1.ntfn.frame hP.n (fun b hb hf => wr.mem_eq hb (notifFootOffMWrA J1.sr.toSchedSRN J1.ipcPlace.notification hf))
      ⟨fun q _ h => keepO q _ h (fun _ _ e => by cases e), fun q x h => ⟨x, keepT q x h, rfl, rfl, rfl⟩⟩
  have rpq : ReplyStackRelA (L.mem s2) Rp Z.C τ (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun c _ y k h => ?_)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ _ e => by cases e), rfl⟩)
    · have hr3 := hP.e.rep r hr
      have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s2 (wa r O) = L.mem s1 (wa r O) := by
        intro O hO
        have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact wr.mem_eq (by unfold Aligned; rw [hv]; omega)
          (otherWordOffMWrA J1.sr.toSchedSRN (J1.ipcPlace.reply r hr) (by omega) (by omega))
      exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
    · obtain ⟨y', h', e, -⟩ := scF _ _ _ h
      exact ⟨y', k, h', e⟩
  have rvq : RunVcpuInv st Z.T s2 := fun u hu h0 => by
    have e1 : L.mem s2 (runVcpuA u) = L.mem s1 (runVcpuA u) := by
      unfold runVcpuA
      exact qk u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : L.mem s2 (Fl4ProofsA64.P1.stA u) = L.mem s1 (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact qk u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [e2]; exact J1.runVcpu u hu (e1 ▸ h0)
  have bqq : BlkQueuedA Z.T E N (L.mem s2) τ :=
    J1.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]
        exact qk u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      (fun u _ y h => Or.inr ⟨y, backO _ _ h (fun _ _ e => by cases e), rfl⟩)
      (fun q y h => keepO q _ h (fun _ _ e => by cases e))
      (fun q y h => keepO q _ h (fun _ _ e => by cases e))
  have K : IpcKeepA σ1 τ :=
    ⟨fun q x h => ⟨x, keepT q x h, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun q y k h => by
        obtain ⟨y', h', -, e⟩ := scF q y k h
        exact ⟨y', k, h', e⟩,
      fun q y' k h => by
        obtain ⟨y, h', -, e, -⟩ := scB q y' k h
        exact ⟨y, k, h', e⟩⟩
  have tw : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 →
      O.val % 8 = 0 →
      L.mem s2 (wa u O) = L.mem s1 (wa u O) :=
    fun u hu O h h8 => qk u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨-, Ac', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h)
    (fun c h => by
      have e : cpu = c := capability.Cap.SchedControl.inj (hcap.symm.trans h)
      exact ⟨e ▸ hcs, hscB⟩) hdecC τ m
  have J2 := J1.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (wr.mono fun _ h => Or.inl (Or.inl h)) F1.1 F1.2.1 Qk um (fun _ _ => rfl) bxi sysl symL userOK j7 H2 epq ntq rpq K
    tw Lτ.sinv Lτ.sidle rvq bqq Vτ
  -- the body-end facts
  have Tm : TmKeepA σ1 τ := cfg_tmA _ σ1 ((), τ) hmem
  have ct : τ.curThread = σ.curThread := hCt2.trans (by rw [hσ1]; rfl)
  have cs : τ.curSc = σ.curSc := hCs2.trans (by rw [hσ1]; rfl)
  have BE : Sched.BodyEndA σ τ m := by
    refine ⟨⟨⟨?_, fun _ _ _ _ _ => ⟨R2, O2⟩, ?_⟩, A2.1, ?_, ?_⟩, ct⟩
    · have v := J.validTime
      unfold ValidMachineTimeA at v ⊢
      rw [Tm.time, Tm.lmt, hσ1]
      exact v
    · intro _ x hx
      rw [ct] at hx
      have h1 : σ1.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
        rw [hσ1]; simp [stUpdA, setObjA]
      have hne : σ.curThread ≠ specPtr p := fun e => by
        rw [e, hkk] at h1; cases h1
      rw [P.other _ hne, h1] at hx
      cases hx
      exact Or.inr (Or.inl rfl)
    · intro h
      rw [cs] at h ⊢
      exact J.curScNotIdle h
    · intro y' k hk _ _ _ o ho
      obtain ⟨x, hx, hxs, -⟩ := I2.tcb
      obtain ⟨z, j, hz, hzt⟩ := H2.inv.back _ x _ hx hxs
      rw [hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hzt] at ho
      rw [← Option.some.inj ho]
      exact I2.notRel
  refine ⟨xc, σ1, τ, s2, hkc, hσ1, hsp, hrun2, ⟨y0, n0, hkk, P.consumed⟩, hdecC, Q, Rl, Ac', J2, BE⟩

end

end

end Fl4ProofsA64.P3
