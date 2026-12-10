/-
P1 (aarch64, A64-P1 Wave-24 slot 3): **`DecRest` without `extra` and `na`** (`DecRest'`, `SnDecMinX'`), the generic way back,
and the entries' weakest siblings `.entN`.

* **The `NodeW` keep lemmas over `(q : SchedQueuesInv …, OSOK, HeapOK)`**: `offNodeQ` (an `Ω` word or a TCB low word is no current-node
  word: `out_ne_node`, `W7.tlow_ne_node`), `slot_keepNodeQ` (a `NodeW` step keeps every `OS` slot's cap: its words are `CapW` words,
  `OSOK.slot`), `idle_keepNodeQ` (`IDLE_THREAD`, offset 8, is no `NodeW` word) and `scTcb_keepNodeQ` (an SC's `TCB` word is an `Ω` word).
  Same proofs as P3/Stage3DecExtraA's `JStage3A.offNode` / `slot_keepNode` / `idle_keepNode` / `scTcb_keepNode`, which hang on
  `JStage3A`; those could become instances of these (Rule R, not done). **`decExtraQ`**: `DecPre.extra` from these and `CapOK` at the
  decode state. So W23's "no base lemma that no `OS` slot word is a node word" was wrong: `SchedQueuesInvX.omega` places `Ω` off the nodes.
* **`na`** (`CanBlock.na : actionW ≠ curW`): `act = 0` and the current thread is a TCB (`BlkOK.curMem`), `0` is no heap object (`SysL.ly.h0`).
* **`DecRest'`** (`DecRest` less `extra` and `na`), **`DecRest'.toRest`** (at a chain state with the decode's `SysPlace`),
  **`SnDecMinX'`**, **`SnDecMinX'.toMinX`**, **`SnDecMinX.toMin`** (`XnoneG`), and the prefix maps **`SnPreG.ofMin'`** / **`CaPreG.ofMin'`**
  (any gate `G`, tail `X` and target decode premise implied by `SnDecMinX G X`): every `.entM` takes an `SnDecMinX'` premise in one line.
* **`.entN`** for W23's eleven `.entM` (`sendC`, `sendC3`, `callC3`, `sendG2`, `callG2`, `sendK`, `callK`, `sendR2`, `callR2`, `sendI`, `callI`).

**What `DecRest'` still carries** (current-thread facts no chain field states): `run`, `act`, `nvm`, `nb`, `nrp`, `nq`, `nr`, `ni`; `hcsc`
(`CUR_SC = SC cur`: `schedule.inv` gives `cscW = scA cur` and `activate_thread.entry` keeps `EntryInv`, whose 8th conjunct is `hcsc`, but only
inside `finish.chainK`'s proof, not as a chain field; discharging it needs the exit strengthened, an existing-file edit); `rv` [J].

Named premises: [P] `P0.ArchTotal` (and `ArchPlat` for I). No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSnDecMin2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

section keep
variable {Qq : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}

/-- An `Ω` word or a TCB low word is no current-node word (P3's `JStage3A.offNode`). -/
theorem offNodeQ (q : SchedQueuesInv st H.tcbs Cs H.omega H s Qq Rq) {b : U64}
    (hb : b ∈ H.omega ∨ W7.TLow H.tcbs b) : ¬ NodeW st s b := by
  rintro ⟨o, ho, -, -, e⟩
  rcases hb with hb | hb
  · exact out_ne_node (q.omega _ hb) q.cur (q.nodes _ q.cur) ho (by rw [e])
  · exact W7.tlow_ne_node q.tcbs (q.nodes _ q.cur) ho hb e.symm

/-- **A `NodeW` step keeps every `OS` slot's cap** (P3's `JStage3A.slot_keepNode`). -/
theorem slot_keepNodeQ {Sg : Set U64} (q : SchedQueuesInv st H.tcbs Cs H.omega H s Qq Rq)
    (hO : OSOK H.tcbs H.omega Sg OS) {s' : S} (w : WritesIn st s s' (NodeW st s)) {x : U64} (hx : x ∈ OS) :
    capA st s' x = capA st s x := by
  have hsw := hO.slot x hx
  have keepw : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa x o) = L.mem s (wa x o) := by
    intro o h1 h2
    have cw := hsw.2 o h1 h2
    have al : Aligned (wa x o) := by
      have := hsw.1
      unfold Aligned at this ⊢
      rw [wa_val, Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 2 ^ 64)]; omega
    exact w.2.2 _ al (offNodeQ q (cw.elim (fun t => Or.inr t) (fun h => Or.inl h.1)))
  have k0 := keepw 0#u64 (by simp) (by simp)
  rw [DPF.wadd0] at k0
  unfold capA
  rw [k0, keepw 8#u64 (by simp) (by simp)]

/-- **A `NodeW` step keeps the idle-thread word** (P3's `JStage3A.idle_keepNode`). -/
theorem idle_keepNodeQ (q : SchedQueuesInv st H.tcbs Cs H.omega H s Qq Rq) {s' : S}
    (w : WritesIn st s s' (NodeW st s)) : L.idleW s' = L.idleW s := by
  have hN := q.nodes _ q.cur
  have h8 : layout.node.IDLE_THREAD.val = 8 := idle8
  unfold LawfulStore.idleW
  rw [w.2.1, nodeAt_of_ksb w.1]
  refine w.2.2 _ (nodeAt_aligned hN (by rw [h8]; omega) (by rw [h8])) ?_
  rintro ⟨o, ho, -, h8', e⟩
  have := congrArg UScalar.val e
  rw [nodeAt_val hN (by rw [h8]; omega), nodeAt_val hN ho, h8] at this
  omega

/-- **A `NodeW` step keeps every SC's `TCB` word** (P3's `JStage3A.scTcb_keepNode`). -/
theorem scTcb_keepNodeQ (q : SchedQueuesInv st H.tcbs Cs H.omega H s Qq Rq) (hH : HeapOK H) {s' : S}
    (w : WritesIn st s s' (NodeW st s)) {p : U64} (hp : p ∈ H.scs) :
    L.mem s' (scTcbA p) = L.mem s (scTcbA p) := by
  obtain ⟨z, hz⟩ := hp
  have hf := hH.fits p _ hz
  have hal := hH.align p _ hz
  have hmin := hH.scmin p z hz
  simp only [show (HKind.sc z).bits = z from rfl] at hf hal
  have h128 : 128 ≤ 2 ^ z := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hmin
  have h8 : p.val % 8 = 0 := by
    have : (8 : Nat) ∣ 2 ^ z := by
      have : 2 ^ z = 2 ^ 3 * 2 ^ (z - 3) := by rw [← pow_add]; congr 1; omega
      rw [this]; exact Dvd.intro _ rfl
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hal))
  have ev : (scTcbA p).val = p.val + 24 := by
    unfold scTcbA
    rw [wa_val, Fl4ProofsA64.P0.Consts.layout.sc.TCB.val_eq]; exact Nat.mod_eq_of_lt (by omega)
  have al : Aligned (scTcbA p) := by unfold Aligned; rw [ev]; omega
  refine w.2.2 _ al (offNodeQ q (Or.inl ⟨al, p, _, hz, Or.inr (Or.inl ⟨z, rfl⟩), ?_⟩))
  unfold InObj; simp only [show (HKind.sc z).bits = z from rfl]; omega

/-- **`DecPre.extra`** from `CapOK` of every `OS` slot at the decode state (P3's `JStage3A.decExtra`). -/
theorem decExtraQ {Sg : Set U64} (q : SchedQueuesInv st H.tcbs Cs H.omega H s Qq Rq) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hC : ∀ x ∈ OS, CapOK st H.tcbs H.replies H.scs H.ntfns H s (capA st s x)) :
    ∀ s', WritesIn st s s' (NodeW st s) → ∀ sl ∈ extra.val, sl ≠ 0#u64 →
      obj.Slot.cap st sl s' ⦃ c => CapOK st H.tcbs H.replies H.scs H.ntfns H s' c ⦄ := by
  intro s' w sl hsl h0
  have hx := hext sl hsl h0
  have C := hC sl hx
  rw [capA_eq, WP.spec_ok, slot_keepNodeQ q hO w hx]
  refine ⟨C.1, C.2.1, fun p b e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := C.2.2 p b e
  exact ⟨h1, h2, by rw [scTcb_keepNodeQ q hH w h1, idle_keepNodeQ q w]; exact h3⟩

end keep

/-- **`CanBlock.na` from `act`** (module docstring). -/
theorem na_of_act {s : S} (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (act : L.actionW s = 0#u64) :
    L.actionW s ≠ L.curW s := by
  intro e
  apply ne0_of_heap B.ly.h0 (BlkOK.curMem hB)
  rw [← e]; exact act

variable (st) in
/-- **`DecRest` without `extra` and `na`** (module docstring; [J] `rv`). -/
structure DecRest' (T : Set U64) (Ac : Set U64) (s : S) : Prop where
  run : Runnable (L.mem s (stA (L.curW s)))
  act : L.actionW s = 0#u64
  hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))
  nb : ¬ Blocked (L.mem s (stA (L.curW s)))
  nrp : L.mem s (stA (L.curW s)) ≠ sched.TS_BLOCKED_ON_REPLY
  nq : (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64
  nr : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64
  ni : L.idleW s ≠ L.curW s
  rv : RunVcpuInv st T s
  nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM

/-- **`DecRest'` gives `DecRest`** at a chain state with the decode's `SysPlace` (module docstring). -/
theorem DecRest'.toRest {s : S} {cap : capability.Cap} {e : Aeneas.Std.Array obj.Slot 3#usize} {sl : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (pl : SysPlace st H Cs H.frame H.replies H.ntfns OS s e sl) (d : DecRest' st H.tcbs Ac s) :
    DecRest st H.tcbs H.replies H.scs H.ntfns H Ac s cap e := by
  obtain ⟨Qq, Rq, q⟩ := D.ch.blk.1
  have hx := decExtraQ (extra := e) q pl.heap pl.os pl.ext
    (fun x hx => CapOK.ofSlot hx pl.ty D.ch.sys D.ch.blk (capA_eq s x))
  exact { extra := hx, run := d.run, act := d.act, hcsc := d.hcsc, nb := d.nb, nrp := d.nrp, nq := d.nq,
          nr := d.nr, na := na_of_act D.ch.sys D.ch.blk d.act, ni := d.ni, rv := d.rv, nvm := d.nvm }

variable (st) in
/-- **`SnDecMinX` over `DecRest'`** (module docstring). -/
def SnDecMinX' (G : capability.Cap → U64 → Prop) (X : S → capability.Cap → U64 → Prop) (H : Heap) (Ac : Set U64) (s : S)
    (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧ DecRest' st H.tcbs Ac s ∧ X s cap info.label

/-- **`SnDecMinX'` gives `SnDecMinX`** at a chain state with the carried `SysPlace`. -/
theorem SnDecMinX'.toMinX {G X} {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (h : SnDecMinX' st G X H Ac s cptr) : SnDecMinX st G X H Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, d, x⟩ := h r1 cap buf info e er ec ei eb ee
  have pl := SysPlace.ofLookups Pz Pz.ty D.ch.sys D.ch.ts (BlkOK.curMem D.ch.blk) er ee
  exact ⟨g, DecRest'.toRest D pl d, x⟩

/-- **`SnDecMinX G XnoneG` gives `SnDecMin G`.** -/
theorem SnDecMinX.toMin {G} {s : S} {cptr : U64} (h : SnDecMinX st G XnoneG H Ac s cptr) : SnDecMin st G H Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨g, r, _⟩ := h r1 cap buf info e a b c d f; ⟨g, r⟩

/-- **The `Send` prefix over `SnDecMinX'` gives it over any decode premise `Dec` that `SnDecMinX` implies** (module docstring). -/
theorem SnPreG.ofMin' (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hD : ∀ s2 c, SnDecMinX st G X H Ac s2 c → Dec s2 c)
    (h : SnPreG st ar (fun s c => SnDecMinX' st G X H Ac s c) H Cs OS Ac extra slot blk s a) :
    SnPreG st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := SnQG st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ ⟨_, _, D2⟩ Pz2 _ hq cptr hc =>
      let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.toMinX D2 Pz2 x), y, z⟩) h

/-- **The `Call` prefix over `SnDecMinX'` gives it over any decode premise `Dec` that `SnDecMinX` implies.** -/
theorem CaPreG.ofMin' (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hD : ∀ s2 c, SnDecMinX st G X H Ac s2 c → Dec s2 c)
    (h : CaPreG st ar (fun s c => SnDecMinX' st G X H Ac s c) H Cs OS Ac extra slot s a) :
    CaPreG st ar Dec H Cs OS Ac extra slot s a :=
  syscall.prefix.addPlace hA a D Pz hU (Q' := CaQG st ar Dec H Cs OS Ac extra slot)
    (fun s2 _ ⟨_, _, D2⟩ Pz2 _ hq cptr hc =>
      let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.toMinX D2 Pz2 x), y, z⟩) h

/-! ## `.entN`: W23's entries over `SnDecMinX'` -/

section entN
variable {number : Std.I64} {blk : Bool}

local notation "SnN" G:max X:max => fun s c => SnDecMinX' st G X H Ac s c

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmC XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => SnDecMinX.toMin) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC3.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmC3 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => SnDecMinX.toMin) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callC3.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (SnN SnArmC3 XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callC3.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => SnDecMinX.toMin) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendG2.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmG2 XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendG2.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callG2.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (SnN SnArmG2 XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callG2.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendK.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmK XnoneG) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendK.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callK.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (SnN SnArmK XnoneG) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callK.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendR2.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmR2 (XR2 st H)) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendR2.entM hA a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callR2.entN (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (SnN SnArmR2 (XR2 st H)) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callR2.entM hA a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendI.entN (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (SnN SnArmI (XI st H)) H Cs OS Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendI.entM hA hPl a hnum D Pz (SnPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU
set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callI.entN (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (SnN SnArmI (XI st H)) H Cs OS Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callI.entM hA hPl a D Pz (CaPreG.ofMin' hA a D Pz hU (fun _ _ => id) hpre) hU

end entN

end Fl4ProofsA64.P1.W7.R.ST
