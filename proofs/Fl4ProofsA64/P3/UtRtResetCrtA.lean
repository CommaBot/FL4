/-
P3 (aarch64, A64-P3 Untyped): **`untyped::decode` for a retype that resets its RAM untyped first**, relation level.

* **`utDecode_resetPostA`**: when the untyped has no CDT child, `untyped::decode` refines
  `fl4DecodeUntypedInvocationVirt`. Either FL4's retype finishes and, for a spec `reset_untyped_cap` outcome `σ3`,
  every outcome of the spec body from `σ3` keeps `JAtZAX` at the grown sets (over the record's sets, or the dropped
  ones when the untyped was used); or it is preempted inside the reset, matching a preempted spec reset, and `JStage3A`
  holds on the dropped sets.

The unused untyped (free index 0) keeps the sets; a used one drops its region (`P3/UtResetA`), then the creation
(`P3/UtRtCreateA`) runs from A64 P1's `CrtP` / `UtEnd` at the reset's exit (`P3/UtCrtResetA`).

Premises:
* [J] `symL` (inside `RS`).
* [S] `othT`, `othC` (B), at the restarted state.
* [J] `hvp`: no VSpace word of the dropped pools and `Tb`, and no ASID-table word, is a preemption-point word, at a
  state satisfying the dropped record (the narrowed form from delete-hooks discharges it once on the entry line).
* [J] `hkw`: a new `HighVSpace` window is in the kernel window. [J] `hT0`: the preemption point's timing facts after
  `delete_objects`.
* [P] `hPost`, `hchunk`, `hn`, `hfm`, `hvirt`, `hfan`, `hnd`, the clock and interrupt facts (`P`, `hC`, `hNow`,
  `hAr`, `hirq`, `hmb`), `hVP`, `hKt` / `hK0`.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRtResetPpA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.UtCrtResetA
import Fl4ProofsA64.P3.UtRtCreateA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The creation's relation post over the sets `Z'` and view `m'`. -/
def UtCrtPostA (AR : A → HwRootA → Prop) (Z' : XSetsA) (m' : McState) (sl : CslotPtr) (p aligned nt us dest off win : U64)
    (t : ApiObjectType) (rd : Nat) (σ3 : State Unit) (s' : S) (a' : A) (st' : machine.Store S) [LawfulStore st'] :
    Prop :=
  ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false σ3).1,
    JAtZAX (S := S) (st := st') AR
      (utRtZA Z' ⟨utGA (cslotAddrA sl) (djA dest off) Z'.G.chains win.val,
          utPA (cslotAddrA sl) (djA dest off) Z'.G.par win.val⟩ nt us aligned win.val
        {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val us) win.val}
        (utCNewA nt aligned (zA nt.val us) win.val)
        {v | nt.val = 12 ∧ v ∈ utBasesA aligned (zA nt.val us) win.val})
      s' a' r.2 (utRtMA m' {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val us) win.val})

set_option maxHeartbeats 4000000 in
/-- **The decode of a retype that resets, to the end of the creation** (module docstring). -/
theorem utDecode_resetPostA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Rp Nt Ud Acd : Set U64}
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb s)
    (hfm : A64FrameMasks st s)
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hnochild : ¬ ∃ x, σ.cdt x = some sl)
    (hnew : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt us dest off win →
      PlaceA (utRtThA (dropThA (utDA p sb.val) Z.th) false nt us aligned win.val) (L.ksb s) ∧
      PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the decode-site's own state has no other core's current thread or SC in the region either
    (othT0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the reset
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hnd : numDomains = 1) {Clock : A → MachineState → Prop} (Pc : NowAgreeA ar Clock)
    (hvp : ∀ (s : S) (a : A) (σ : State Unit),
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rq) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ (dropMA (utDA p sb.val) m) →
      ∀ b, VsR (L.ksb s) (dropSetA (utDA p sb.val) Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (hC : ∀ σ : State Unit, ValidMachineTimeA σ → CounterStepA σ)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hT0 : ∀ xT, σ.kheap σ.curThread = some (.tcb xT) →
      UtPpTimeA Clock a (utDelStA (specPtr p) sb.val (stUpdA σ σ.curThread xT .restart)))
    -- TEMPORARY (record edit #3): `vcRun` across the drop has no source yet.
    (hvcTEMP0 : VcRunA st (dropZA (utDA p sb.val) Z).T (dropZA (utDA p sb.val) Z).V s)
    (hvcTEMP : VcRunA st (dropZA (utDA p sb.val) Z).T (dropZA (utDA p sb.val) Z).V
      (L.wr s (stA (L.curW s)) sched.TS_RESTART))
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    (hkw : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt us dest off win → nt.val = 14 →
      18446603336221196288 ≤ aligned.val) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl true base retypeBase t us slots false ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ (aligned nt usF dest off win : U64) (rd : Nat),
              UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt usF dest off win ∧
              base = specPtr p ∧ retypeBase = specPtr aligned ∧ us = usF.val ∧
              slots = windowSlotsA dest rd off.val win.val ∧
              ((res.1 = .Ok () ∧ ∃ σ3,
                  (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
                  ∃ (Z' : XSetsA) (m' : McState),
                    (Z' = Z ∧ m' = m ∨ Z' = dropZA (utDA p sb.val) Z ∧ m' = dropMA (utDA p sb.val) m) ∧
                    UtCrtPostA AR Z' m' sl p aligned nt usF dest off win t rd σ3 res.2.1 res.2.2 st)
               ∨ (res.1 = .Err .Preempted ∧ ∃ σ3,
                  (.error (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
                  JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS)
                    U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
                    (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rq)
                    (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA))
                    res.2.1 res.2.2 σ3 (dropMA (utDA p sb.val) m)))) res ⦄ := by
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  obtain ⟨qc, hq, hth⟩ := hsrc
  have hAs : AbsSlotA Z.th sl := ⟨qc, hq, Or.inl hth⟩
  have hsO : cslotAddrA sl ∈ OS := hsub _ (hAs.isSlot J.j.1.place)
  have R := UtDecP.of_live D J.sys.sysl.sys P hcapF J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi false := R.cap
  refine utDecode_resetA J ex sl ⟨qc, hq, hth⟩ D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf args hlen
    hargs exs hex hnochild _ ?_
  intro aligned nt us dest off win t rd xT fiv X hU hkT _ _ _
  obtain ⟨x0, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, eal, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨⟨⟩, he⟩ := he
  -- the record and the reset's inputs at the restarted state
  obtain ⟨y, hk, hst, -, Y⟩ := utRstReady_restartA sact J D P hcapF he RS.sym RS.run RS.cur RS.vs RS.vc othT othC
  obtain rfl : y = xT := by
    have h := hk.symm.trans hkT
    injection h with h
    injection h
  set s2 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs2
  set σ2 := stUpdA σ σ.curThread y .restart with hσ2
  have J2 := Y.rec_
  have e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 := hst
  -- the drop's facts at the decode's state
  have C0 := utDropC_of J D P hcapF he RS.sym othT0 othC0 hn
  -- the new base and the window
  have CA := CrtA.of_args R hU
  have hus : us.val < 64 := X.size.1
  have hnn : nt.val < 15 := CA.hn
  have hp0 : 0 < p.val := J.sys.sysl.ly.ut0 _ hsO p sb fi hcap
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit R.utv.1 (by have := R.utv.2.1; omega) p.bv.isLt
  have hArU : UtAr (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb 0#u64 false aligned nt us dest off win :=
    R.arith _ _ _ _ _ _ _ hU
  have hA0 : p.val + (0#u64 : U64).val ≤ aligned.val := hArU.2.2.2.1
  have hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := hArU.2.2.2.2.1
  have hb0 : 0 < aligned.val := by omega
  have hal8 : aligned.val % 8 = 0 := hArU.2.1
  have hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans hAw hpfit
  have hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0 := by
    obtain ⟨-, -, ev⟩ := untyped.retype_size.okA ers
    rw [ev] at eal hv64
    simp only [↓reduceIte] at eal
    have fw : (core.num.U64.wrapping_add p 0#u64).val = p.val := by
      rw [wa_valP, show (0#u64 : U64).val = 0 from rfl]
      refine Nat.mod_eq_of_lt ?_
      have := p.bv.isLt
      simpa using this
    have hw1 : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val :=
      Nat.le_mul_of_pos_left _ (by have := X.window.1; omega)
    have g := align_up_valA hv64 (by rw [fw]; omega) eal
    rw [g]
    exact Nat.mul_mod_left _ _
  obtain ⟨hPd, hPk, hno⟩ := hnew aligned nt us dest off win hU
  have hkw' := fun h => hkw aligned nt us dest off win hU h
  have kb2 : L.ksb s2 = L.ksb s := L.ksb_wr _ _ _
  -- the arithmetic's grown heap
  obtain ⟨-, -, -, -, -, -, -, H', -, hHH', hHn, hEx⟩ := id hArU
  have hsrc' : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length) := ⟨qc, hq, hth⟩
  -- the creation over the dropped sets, after a used untyped's reset
  have drop : ∀ (s3 : S) (a3 : A) (σ3 : State Unit),
      untyped.reset_untyped st ar s2 a (cslotAddrA sl) = ok (core.result.Result.Ok (), s3, a3) →
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rq) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 σ3 (dropMA (utDA p sb.val) m) →
      untyped.retype st ar s3 a3 (cslotAddrA sl) false aligned nt us dest off win false ⦃ res =>
        res.1 = .Ok () ∧ UtCrtPostA AR (dropZA (utDA p sb.val) Z) (dropMA (utDA p sb.val) m) sl p aligned nt us dest off
          win t rd σ3 res.2.1 res.2.2 st ⦄ := by
    intro s3 a3 σ3 eres J3
    obtain ⟨C1, -, hw1⟩ := utCrtP_resetA hA R e a a3 hU eres
    have kb3 : L.ksb s3 = L.ksb s := hw1.1.trans kb2
    rw [C0.heapB, C0.slotsB] at C1
    have C : CrtP st (dropHA (utDA p sb.val) H) Z.Cs (dropHA (utDA p sb.val) H).frame (dropSetA (utDA p sb.val) OS) s3
        (cslotAddrA sl) p sb 0#u64 false aligned nt us dest off win :=
      { heap := C1.heap, os := J3.sys.ent.os, stz := C1.stz, fr := C1.fr, cz := C1.cz, src := C1.src, cap := C1.cap,
        hn := C1.hn, hus := C1.hus, hz := C1.hz, ar := C1.ar, core0 := C1.core0, n0 := C1.n0,
        nc := fun hb => capw_ne_node J3.sq hb C1.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) rfl,
        hd := C1.hd, dO := C1.dO, dn := C1.dn, dc := C1.dc, zO := C1.zO }
    obtain ⟨hdest, hrd, hrd0, yc, rr, gs, g, ySlot, ycap⟩ := X.cnode
    have yS' : IsSlotA (dropThA (utDA p sb.val) Z.th) yc := by
      by_contra h
      have := C0.gone yc (hsub yc ySlot) ySlot h
      rw [this] at ycap
      cases ycap
    have destK : specPtr dest ∉ utDA p sb.val := by
      have := C0.noCap yc yS'
      rw [show capAtA (L.mem s) yc = capA st s yc from rfl, ycap] at this
      exact this
    have X' : UtCtxA st (dropZA (utDA p sb.val) Z).th s σ sl p sb fi false nt us dest off win t rd true fiv :=
      { X with cnode := ⟨dropThA_someA.2 ⟨destK, hdest⟩, hrd, hrd0, yc, rr, gs, g, yS', ycap⟩ }
    obtain ⟨-, -, -, -, hth', -⟩ := utReset_startA J D P hcapF he RS.sym othT0 othC0 hn sl hq hth rfl hvcTEMP0
    have hUe := utEnd_resetA hA R J.sys.sysl.ly e a a3 hU eres hHH' hEx hHn
    rw [C0.heapB, C0.slotsB] at hUe
    exact utCreate_postA hA J3 C X' hcap ⟨qc, hq, hth'⟩ (WP.spec_mono hUe fun _ h => ⟨_, _, h⟩) hb0 hal8 hpf hal2
      (by rw [kb3]; exact hPd) hno hVP hKt hK0 hkw'
  refine utRetype_resetPpA ar sl hq hth Y hn hPost hchunk hnd Pc hvp hC hNow hAr hirq hmb (hT0 y hkT) hvcTEMP aligned nt us dest
    off win _ ?hnoop ?hsmall ?hbig ?hpre
  case hpre =>
    intro s3 a3 σ3 hm J3
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      Or.inr ⟨rfl, σ3, hm, J3⟩⟩
  case hsmall =>
    intro _ _ s3 σ3 eres hm J3 _ _
    refine WP.spec_mono (drop s3 a σ3 eres J3) fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      Or.inl ⟨h.1, σ3, hm, _, _, Or.inr ⟨rfl, rfl⟩, h.2⟩⟩
  case hbig =>
    intro _ _ s3 a3 σ3 _ _ eres hm I _
    refine WP.spec_mono (drop s3 a3 σ3 eres I.rec_) fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      Or.inl ⟨h.1, σ3, hm, _, _, Or.inr ⟨rfl, rfl⟩, h.2⟩⟩
  case hnoop =>
    intro h0 eres hm
    obtain ⟨C1, -, -⟩ := utCrtP_resetA hA R e a a hU eres
    have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb 0#u64 false := by
      rw [← h0]; exact okinj ((capA_eq s2 _).symm.trans Y.cap)
    have offH : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val := by
      intro q k hk
      have g := J2.sys.sysl.sys.stz.1.2.2.1 (cslotAddrA sl) hsO p sb 0#u64 hc2 q k hk
      simpa using g
    have eH : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = H := by
      funext q
      unfold Heap.drop
      cases hk : H q with
      | none => split_ifs <;> rfl
      | some k =>
        have nR : ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := fun hR => by
          unfold RegionD MeetsR at hR
          rw [hk] at hR
          simp only [Option.elim] at hR
          have := offH q k hk
          omega
        rw [ite_eq_right nR]
    have eO : OffR p.val (p.val + 2 ^ sb.val) OS = OS := by
      refine Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨Pt, Ub7, vr, pool, armc, capc, vcc, frd, hic, sched, apart, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, r2,
        kt, ktab⟩ := J2.j7
      obtain ⟨-, q, k, hk, h1, h2, -, -⟩ := armc.case.slot z h
      have := offH q k hk
      have := Nat.two_pow_pos sb.val
      omega
    rw [eH, eO] at C1
    have hUe := utEnd_resetA hA R J.sys.sysl.ly e a a hU eres hHH' hEx hHn
    rw [eH, eO] at hUe
    refine WP.spec_mono (utCreate_postA hA J2 C1 X hcap ⟨qc, hq, hth⟩ (WP.spec_mono hUe fun _ h => ⟨_, _, h⟩) hb0 hal8
      hpf hal2 (by rw [kb2]; exact hPk) hno hVP hKt hK0 hkw') fun res h => ?_
    exact ⟨_, _, _, _, _, rfl, y, hkT, aligned, nt, us, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
      Or.inl ⟨h.1, σ2, hm, Z, m, Or.inl ⟨rfl, rfl⟩, h.2⟩⟩

end

end

end Fl4ProofsA64.P3
