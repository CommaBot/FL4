/-
# P2 (localvm, line P2-LVM gen 4): **an accepted VCPU state invocation on the guarded store** (`vinv_accG`)

* `vinv_dfar`: the work's frame words (`VinvD` and the invoker's `STATE`) are outside this core's node, every thread's
  words but the invoker's registers / `STATE`, and every SC, given that `v`'s non-binding words and the receive
  buffer's words are `VFar`;
* **`vinv_accG`**: from a state with P1's invariant (`BXI`), an accepted `handle_vcpu_invocation_local` is the same
  run on any store `gS` answering as `st` the `IrqRd` reads, the domain words, the invoked slot's words, every aligned
  word of `v` (`VW R v`) and the read buffer's words, and writing as `st` the `IrqWr` words but the invoker's
  `STATE`, `v`'s non-binding words (`VEW`), the receive buffer's words `Bu` (also read), and the invoker's `STATE`
  := `RUNNING` / `RESTART` at a state where it is `RUNNING` / `RESTART` and homed here (`gSt`). The walk:
  `vinv_head_tr` (the checks, with the label fact), the prefix (`lvm_pre`, `lvm_headRd`), the budget and wake
  checks, the buffer lookup, `vcpu.decode.guardS` at the post-prefix state (its `DecH` built from the above),
  `vinvPost.guard`, and `lvm_finishW` at the state after the work (the frame `VinvI`: `vinv_dec_frame` /
  `vinv_post_frame`; the invoker `RUNNING`: `vinv_work_state`).

gen 7: the part of the walk from the post-prefix state on is factored out as **`vinv_ctx`** (`VinvCtx`: the decode's
`DecH0`, the frame lemmas of the real decode and `vinvPost`, `vinvPost` and `finish` on `gS`), shared with the
`ReadOnce` walk (`P2/LvmInvOnce.lean`, which instantiates it at two guards).

No named premises in the walk (hypotheses about `gS`'s read / write sets and the entry state).

Section `own` (gen 4/5): `VinvPEntR` (entry facts beyond `VinvPEnt`: `ven` [J], `usr` [J], `buf` [P], `bufR` [J]),
`vinv_acc_own` (`hAR`), `vinv_move` (`hAm`), and **`vinv_localPathR`** (gen 5): `vinv_localPathG` with those and
`vinv_dec_ownU` (`hDU`); premises `hA`, `hK` [J], `hU` [J], `hm` [P], `hEU` [J], `hlk` [P], the entry facts, and
**`hro` [W]** (`ReadOnce`: accepted runs read user words in two places, WriteRegisters' buffer words `buf + 8(i+1)`,
`4 ≤ i < 15`, and `syscall.reply_error`'s word `7` of the reply buffer on every `Sys` error reply; discharged in gen 7
by `vinv_hro`, `P2/LvmInvOnceT.lean`, whose `vinv_localPathG3` has no [W] premise).
-/
import Fl4Proofs.P2.AccessLvmInvW
import Fl4Proofs.P2.AccessLvmInvD
import Fl4Proofs.P2.AccessLvmPre
import Fl4Proofs.P2.AccessLvmEnterA
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (VW Regs BufW tr_bind_same tr_bind tr_ite)

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **The work's frame words are far** (module docstring). -/
theorem vinv_dfar {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) {v : U64} {Bu : U64 → Prop}
    (fV : ∀ b, VEW v b → VFar st T Cs Scs Z s b) (fBu : ∀ b, Bu b → VFar st T Cs Scs Z s b) {b : U64}
    (hb : VinvD v (L.curW s) Bu b ∨ b = stA (L.curW s)) :
    (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b) ∧
    (∀ z ∈ T, ∀ K : U64, K.val < 4096 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
      core.num.U64.wrapping_add z K ≠ b) ∧ (∀ c ∈ Scs, ¬ InSC c (Z c) b) := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have far : ∀ b, VFar st T Cs Scs Z s b → (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b) ∧
      (∀ z ∈ T, ∀ K : U64, K.val < 4096 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
        core.num.U64.wrapping_add z K ≠ b) ∧ (∀ c ∈ Scs, ¬ InSC c (Z c) b) := fun b f =>
    ⟨fun o ho e => out_ne_node f.1 hcC hN ho (congrArg UScalar.val e),
      fun z hz K hK _ e => out_ne_field f.1 hz (hT z hz) hK (congrArg UScalar.val e), f.2⟩
  have cur : ∀ K : U64, 256 ≤ K.val → K.val ≤ 3328 → K.val % 8 = 0 →
      (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ core.num.U64.wrapping_add (L.curW s) K) ∧
      (∀ z ∈ T, ∀ K' : U64, K'.val < 4096 → (z = L.curW s → K'.val < 256 ∨ 3328 < K'.val) →
        core.num.U64.wrapping_add z K' ≠ core.num.U64.wrapping_add (L.curW s) K) ∧
      (∀ c ∈ Scs, ¬ InSC c (Z c) (core.num.U64.wrapping_add (L.curW s) K)) := fun K h1 h2 h8 =>
    ⟨fun o ho => node_ne_field hN ho hcT ht' (by omega),
      fun z hz K' hK' hne => field_ne (hT z hz) ht' hK' (by omega) (fun e => by have := hne e; omega),
      fun c hc hin => out_ne_field (h0.omega _ ((scq_of hI.2.2.1.1 hI.2.2.2.2 hc).2.1 _
        (field_aligned ht' (by omega) h8) hin)) hcT ht' (by omega) rfl⟩
  rcases hb with (hv | ⟨r, hr, rfl⟩ | hu) | rfl
  · exact far b (fV b hv)
  · obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]; exact cur K (by omega) (by omega) (by omega)
  · exact far b (fBu b hu)
  · rw [stA_eq]; exact cur 3328#u64 (by simp) (by simp) (by simp)

/-- **The work's context at the post-prefix state `s1`** (gen 7; module docstring): the decode's `DecH0` on `gS`, the
frame lemmas of the real decode / `vinvPost` (`dfr`, `sre`, `pfr`, `pok`, `wst`), and `vinvPost` (`post`, the reply
buffer asked only for a `Sys` error) and `finish` (`fin`, at a frame state where the invoker is `RUNNING`) on `gS`. -/
structure VinvCtx {A : Type} (ar : machine.Arch A) (gS st : machine.Store S) [L : LawfulStore st] (R W : U64 → Prop)
    (s s1 : S) (a1 : A) (lbl v buf : U64) (Bu : U64 → Prop) : Prop where
  H : DecH0 gS st R W s1 v buf (VinvD v (L.curW s) Bu)
  ct1 : L.curW s1 = L.curW s
  eL : ∀ rcv, msg.lookup_ipc_buffer st s1 rcv (L.curW s) = msg.lookup_ipc_buffer st s rcv (L.curW s)
  hB1 : ∀ b, msg.lookup_ipc_buffer st s1 true (L.curW s) = ok b → BufW (fun w => Bu w ∧ Aligned w) b
  dfr : ∀ len call ex r1 s2 (a2 : A), vcpu.decode st ar s1 a1 lbl len v call buf ex = ok (r1, s2, a2) →
    VinvI st s1 v (L.curW s) Bu s2
  sre : ∀ s2 s4, WritesIn st s1 s2 (VinvD v (L.curW s) Bu) →
    sched.set_thread_state st s2 (L.curW s) sched.TS_RESTART = ok s4 → VinvI st s1 v (L.curW s) Bu s4
  pfr : ∀ s2 s3 (a2 a3 : A) number r1, VinvI st s1 v (L.curW s) Bu s2 →
    PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) → VinvI st s1 v (L.curW s) Bu s3
  pok : ∀ s2 s3 (a2 a3 : A) number, VinvI st s1 v (L.curW s) Bu s2 →
    PathObl.vinvPost st s2 a2 (L.curW s) number (.Ok ()) = ok (s3, a3) →
      L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING
  wst : ∀ len call ex r1 s2 (a2 : A) number s3 (a3 : A),
    vcpu.decode st ar s1 a1 lbl len v call buf ex = ok (r1, s2, a2) →
    PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) → L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING
  post : ∀ s2 (a2 : A) number r1, VinvI st s1 v (L.curW s) Bu s2 →
    (∀ e, r1 = .Err (.Sys e) → ∀ b, msg.lookup_ipc_buffer st s1 true (L.curW s) = ok b → BufW W b ∧ BufW R b) →
    PathObl.vinvPost gS s2 a2 (L.curW s) number r1 = PathObl.vinvPost st s2 a2 (L.curW s) number r1
  fin : ∀ X (a3 : A), VinvI st s1 v (L.curW s) Bu X → L.mem X (stA (L.curW s)) = sched.TS_RUNNING →
    localvm.finish gS ar X a3 = localvm.finish st ar X a3

set_option maxHeartbeats 4000000 in
/-- **The work's context** (gen 7, factored out of `vinv_accG`): from the entry facts the checks give and the
prefix / wake runs, `VinvCtx` on any `gS` answering the `IrqRd` reads, the domain time word, every aligned word of `v`
and writing the `IrqWr` words but the invoker's `STATE`, `v`'s non-binding words and the `STATE` (`gSt`). -/
theorem vinv_ctx {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {lbl v buf now : U64} {Bu : U64 → Prop}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (gV : VW R v) (gVW : ∀ b, VEW v b → W b) (fV : ∀ b, VEW v b → VFar st T Cs Scs Z s b)
    (fVT : VFar st T Cs Scs Z s (core.num.U64.wrapping_add v vcpu.TCB))
    (hBW : ∀ b, msg.lookup_ipc_buffer st s true (L.curW s) = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (fBu : ∀ w, Bu w → VFar st T Cs Scs Z s w)
    (gSt : IrqOk st s → ∀ Y x, L.mem Y (affA (L.curW s)) = L.cpu s →
      (L.mem Y (stA (L.curW s)) = sched.TS_RUNNING ∨ L.mem Y (stA (L.curW s)) = sched.TS_RESTART) →
      (x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) →
      gS.write Y (stA (L.curW s)) x = st.write Y (stA (L.curW s)) x)
    (hlb : localvm.is_vcpu_state_label lbl = ok true)
    (et0 : L.mem s (core.num.U64.wrapping_add v vcpu.TCB) = L.curW s)
    (eok : localvm.current_vm_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true)
    (hst : L.mem s (stA (L.curW s)) = sched.TS_RUNNING) (esch : sched.is_schedulable st s (L.curW s) = ok true)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true) (hsct : L.mem s (scA (L.curW s)) = L.cscW s)
    (epre : localvm.syscall_prefix st ar s a (L.curW s) = ok (s1, a1))
    (enow : sched.cur_time st s1 = ok now) (eb6 : localvm.awaken_quiet st s1 (L.cpu s) now = ok true) :
    VinvCtx ar gS st R W s s1 a1 lbl v buf Bu := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  have hmaxΩ : maxA (L.cscW s) ∈ Ω := hcq.2.1 _ hcq.2.2.2.2 hcq.2.2.2.1
  obtain ⟨nR, cR, -, rMx, -⟩ := lvm_curRd hI gRd
  obtain ⟨rSt, rSc, rIq⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧ R (inqA (L.curW s)) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ?_, ?_⟩ <;>
      exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rRg : ∀ r : U64, r.val < 384 → R (regA (L.curW s) r) := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned ht' (by simp) (by simp)
  have aV : ∀ b, VEW v b → Aligned b := fun b hb => (fV b hb).1.1
  have dF := fun b (hb : VinvD v (L.curW s) Bu b ∨ b = stA (L.curW s)) => vinv_dfar hI fV fBu hb
  have nS : ∀ b, VinvD v (L.curW s) Bu b → b ≠ stA (L.curW s) := fun b hb e => by
    subst e
    rcases hb with hv | ⟨r, hr, e'⟩ | hu
    · exact out_ne_field (fV _ hv).1 hcT ht' (K := 3328#u64) (by simp) (by rw [stA_eq])
    · obtain ⟨K, hK, e2⟩ := regA_eq ht' hr
      rw [e2, stA_eq] at e'
      exact tcb_word_ne ht' ht' (by simp) (by omega) (fun _ => by simp; omega) e'
    · exact out_ne_field (fBu _ hu).1 hcT ht' (K := 3328#u64) (by simp) (by rw [stA_eq])
  obtain ⟨haff, hy0, -, hcore⟩ := current_vm_ok_true eok
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  replace gWr := gWr hok
  replace gSt := gSt hok
  have wRg : Regs W (L.curW s) := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]
    exact gWr _ (field_aligned ht' (by omega) (by omega)) (Or.inr (Or.inl ⟨K, by omega, by omega, by omega, rfl⟩))
      (fun e' => by
        rw [stA_eq] at e'
        exact tcb_word_ne ht' ht' (by omega) (by simp) (fun _ h => by simp at h; omega) e')
  obtain ⟨k1, c1, uK, -, agΩ1, -, out1, ct1, -⟩ := lvm_pre ar hA hI epre
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have ndR1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s1 (L.cpu s1) o) := fun o h1 h2 => by
    rw [e1N]; exact nR o h1 h2
  have uKc : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 3328 ≤ K.val) →
      L.mem s1 (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K h1 h2 h3 => uK hcT h1 h2 (fun _ => by omega)
  have rB0 : R (sbWordA (L.curW s)) := by
    rw [sbWordA_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨64#u64, by simp, by simp, by simp, rfl⟩)))))
  have rB8 : R (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by
    rw [sbWordA8_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨72#u64, by simp, by simp, by simp, rfl⟩)))))
  have rIb : R (core.num.U64.wrapping_add (L.curW s) 3512#u64) :=
    cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- the post-prefix state `s1`
  have ib1 : IbSame (L := L) s s1 (L.curW s) :=
    ⟨uKc 3512#u64 (by simp) (by simp) (by simp),
      by rw [sbWordA_eq]; exact uKc 64#u64 (by simp) (by simp) (by simp),
      by rw [sbWordA8_eq]; exact uKc 72#u64 (by simp) (by simp) (by simp)⟩
  have eL : ∀ rcv, msg.lookup_ipc_buffer st s1 rcv (L.curW s) = msg.lookup_ipc_buffer st s rcv (L.curW s) :=
    fun rcv => PathObl.lookup_ipc_buffer_sameR rcv ib1
  have hst1 : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [stA_eq, uKc _ (by simp) (by simp) (by simp), ← stA_eq]; exact hst
  have sc1 : L.mem s1 (scA (L.curW s)) = L.cscW s := by
    rw [scA_eq, uKc _ (by simp) (by simp) (by simp), ← scA_eq]; exact hsct
  have hsch1 : sched.is_schedulable st s1 (L.curW s) = ok true := by
    rw [is_schedulable_rel (s := s) (by rw [hst1, hst]) (by rw [sc1, hsct])
      (fun _ => by rw [hsct]; unfold LawfulStore.rmax; exact agΩ1 _ hmaxΩ)
      (by rw [show L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) from
        uKc _ (by simp) (by simp) (by simp)])]
    exact esch
  have hy1 : L.mem s1 (affA (L.curW s)) = L.cpu s1 := by
    rw [c1]; exact (uKc 3520#u64 (by simp) (by simp) (by simp)).trans haff
  have et1 : L.mem s1 (core.num.U64.wrapping_add v vcpu.TCB) = L.curW s1 := by
    rw [ct1, ← et0]; exact out1 _ fVT.1
  -- the words the work keeps
  have kT : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 3328 < K.val) →
      Aligned (core.num.U64.wrapping_add (L.curW s) K) ∧
        ¬ (VinvD v (L.curW s) Bu (core.num.U64.wrapping_add (L.curW s) K) ∨
          core.num.U64.wrapping_add (L.curW s) K = stA (L.curW s)) := fun K h1 h2 h3 =>
    ⟨field_aligned ht' h1 h2, fun hd => (dF _ hd).2.1 _ hcT K h1 (fun _ => h3) rfl⟩
  have kW : ∀ b, VinvK st s1 (L.curW s) b →
      Aligned b ∧ ¬ (VinvD v (L.curW s) Bu b ∨ b = stA (L.curW s)) := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact kT 3464#u64 (by simp) (by simp) (by simp)
    · exact kT 3592#u64 (by simp) (by simp) (by simp)
    · rw [sc1]
      exact ⟨hcq.2.2.2.2, fun hd => (dF _ hd).2.2 _ hcs hcq.2.2.2.1⟩
    · rw [e1N]
      exact ⟨nodeAt_aligned hN (by rw [curth_val]; omega) (by rw [curth_val]),
        fun hd => (dF _ hd).1 _ (by rw [curth_val]; omega) rfl⟩
    · exact kT 3512#u64 (by simp) (by simp) (by simp)
    · rw [sbWordA_eq]; exact kT 64#u64 (by simp) (by simp) (by simp)
    · rw [sbWordA8_eq]; exact kT 72#u64 (by simp) (by simp) (by simp)
    · exact kT 3520#u64 (by simp) (by simp) (by simp)
  have hB1 : ∀ b, msg.lookup_ipc_buffer st s1 true (L.curW s) = ok b → BufW (fun w => Bu w ∧ Aligned w) b :=
    fun b hb => hBW b (by rw [← eL true]; exact hb)
  -- `set_thread_state` of the invoker on `gS`
  have sts : ∀ Y x, VinvI st s1 v (L.curW s) Bu Y → (x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) →
      sched.set_thread_state gS Y (L.curW s) x = sched.set_thread_state st Y (L.curW s) x := fun Y x hY hx => by
    have eN : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt s (L.cpu s) o := fun o => by
      rw [hY.1.2.1, nodeAt_of_ksb hY.1.1, e1N]
    refine sched.set_thread_state.guard_sch Y (L.curW s) x
      (gSt Y x ((hY.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).trans
        (hy1.trans c1)) hY.2 hx)
      (by rw [eN]; exact nR _ (by rw [curth_val]; omega) (by rw [curth_val]))
      (by rw [eN]; exact nR _ (by rw [act_val]; omega) (by rw [act_val])) rSt rSc
      (fun _ => by
        rw [mem_wr_ne' aS (kW _ (Or.inl rfl)).1 (fun e => (kW _ (Or.inl rfl)).2 (Or.inr e.symm)),
          hY.keep kW (Or.inl rfl), sc1]
        exact rMx) rIq (vinv_schI aS kW hsch1 hst1 hY hx)
  have H0 : DecH0 gS st R W s1 v buf (VinvD v (L.curW s) Bu) :=
    { ht := by rw [ct1]; exact ht', hc := ndR1 _ (by rw [curth_val]; omega) (by rw [curth_val]),
      rT := gV _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB]), et := et1,
      rA := by rw [ct1]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hy := by rw [ct1]; exact hy1, rRg := by rw [ct1]; exact rRg, wRg := by rw [ct1]; exact wRg,
      gV := gV, gVW := gVW, aV := aV, rI := by rw [ct1]; exact rIb, rB0 := by rw [ct1]; exact rB0,
      rB8 := by rw [ct1]; exact rB8,
      dV := fun b hb => Or.inl hb, dR := fun b hb => Or.inr (Or.inl (by rw [ct1] at hb; exact hb)),
      cur := fun Y w => by
        rw [ct1]
        have k := kW _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        show L.mem Y (L.nodeAt Y (L.cpu Y) layout.node.CUR_THREAD) = L.curW s
        rw [w.2.1, nodeAt_of_ksb w.1, ← ct1]
        exact w.mem_eq k.1 (fun hd => k.2 (Or.inl hd)),
      hST := fun Y x w hx => by
        rw [ct1]
        exact sts Y x ⟨w.mono fun b hb => Or.inl hb,
          Or.inl (by rw [w.mem_eq aS (fun hd => nS _ hd rfl)]; exact hst1)⟩ hx }
  refine ⟨H0, ct1, eL, hB1, fun _ _ _ _ _ _ hd => vinv_dec_frame ar ct1 ht' et1 hy1 aV aS nS hB1 kW hsch1 hst1 hlb hd,
    fun s2 s4 w e4 => ?_, fun _ _ _ _ _ _ hI2 hp => vinv_post_frame ar ct1 ht' aS nS hB1 kW hsch1 hst1 hI2 hp,
    fun _ _ _ _ _ hI2 hp => vinv_postOk_state ct1 ht' aS nS kW hsch1 hst1 hI2 hp,
    fun _ _ _ _ _ _ _ _ _ hd hp => vinv_work_state ar ct1 ht' et1 hy1 aV aS nS hB1 kW hsch1 hst1 hlb hd hp,
    fun s2 a2 number r1 I2 hbuf => ?_, fun X a3 hX hrun => ?_⟩
  · have I2 : VinvI st s1 v (L.curW s) Bu s2 :=
      ⟨w.mono fun b hb => Or.inl hb, Or.inl (by rw [w.mem_eq aS (fun hd => nS _ hd rfl)]; exact hst1)⟩
    rw [sts_sch (vinv_schI aS kW hsch1 hst1 I2 (Or.inr rfl)) e4]
    exact vinvI_step aS s2 _ _ _ I2 ⟨aS, Or.inr ⟨rfl, Or.inr rfl⟩⟩ (by rw [L.write_eq])
  · refine vinvPost.guard s2 a2 (L.curW s) number r1 rSt wRg rIb rB0 rB8 (fun e he b hb => hbuf e he b ?_)
      (fun hR Y hY => sts Y _ ?_ (Or.inl rfl))
    · rw [← PathObl.lookup_ipc_buffer_sameR true ⟨I2.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        I2.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        I2.keep kW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩]
      exact hb
    · rcases hY with rfl | hY
      · exact I2
      · have w := reply_wiR ht' hY
        refine ⟨I2.1.trans1 (w.mono fun b hb => Or.inl (Or.inr (Or.inl hb))), ?_⟩
        rw [w.mem_eq aS (fun hb => nS _ (Or.inr (Or.inl hb)) rfl)]
        exact I2.2
  · exact lvm_finishW (gS := gS) ar hA hI gRd gWr hD2 hsct hy0 eq epre enow eb6 hX.1
      (fun b hb => dF b hb) (by rw [hrun]; simp [sched.TS_RUNNING, sched.TS_RESTART])
      (Bx := fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
      (fun Y a'' wY => vcpu.check.guard_nvm ar Y a'' _ rSt (by
        rw [wY.mem_eq aS (fun hb => hb.1.1 3328#u64 (by simp) (stA_eq _)), hrun]
        simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]))

set_option maxHeartbeats 4000000 in
/-- **An accepted VCPU state invocation on the guarded store** (module docstring). -/
theorem vinv_accG {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {number : I64} {slot : obj.Slot} {v : U64} {Bu : U64 → Prop}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hsl : R slot) (hsl8 : R (core.num.U64.wrapping_add slot 8#u64))
    (gV : v ≠ 0#u64 → VW R v) (gVW : v ≠ 0#u64 → ∀ b, VEW v b → W b)
    (fV : v ≠ 0#u64 → ∀ b, VEW v b → VFar st T Cs Scs Z s b)
    (fVT : v ≠ 0#u64 → VFar st T Cs Scs Z s (core.num.U64.wrapping_add v vcpu.TCB))
    (hBR : ∀ b, msg.lookup_ipc_buffer st s false (L.curW s) = ok b → BufW R b)
    (hBW : ∀ b, msg.lookup_ipc_buffer st s true (L.curW s) = ok b → BufW (fun w => Bu w ∧ Aligned w) b)
    (gBu : ∀ w, Bu w → W w ∧ R w) (fBu : ∀ w, Bu w → VFar st T Cs Scs Z s w)
    (gSt : IrqOk st s → ∀ Y x, L.mem Y (affA (L.curW s)) = L.cpu s →
      (L.mem Y (stA (L.curW s)) = sched.TS_RUNNING ∨ L.mem Y (stA (L.curW s)) = sched.TS_RESTART) →
      (x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) →
      gS.write Y (stA (L.curW s)) x = st.write Y (stA (L.curW s)) x)
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (true, s', a')) :
    localvm.handle_vcpu_invocation_local gS ar s a number slot v = ok (true, s', a') := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  obtain ⟨nR, cR, -, -, -⟩ := lvm_curRd hI gRd
  have rRg : ∀ r : U64, r.val < 384 → R (regA (L.curW s) r) := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine vinv_head_tr ar hI gRd hD1 hD2 hsl hsl8 (fun hv => gV hv _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB]))
    (fun info _ hlb hx0 hv0 et0 eok hst esch eq hsct => ?_) h
  replace gV := gV hv0
  replace gVW := gVW hv0
  replace fV := fV hv0
  replace fVT := fVT hv0
  obtain ⟨haff, hy0, -, hcore⟩ := current_vm_ok_true eok
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  replace gWr := gWr hok
  replace gSt := gSt hok
  obtain ⟨-, -, hdC⟩ := lvm_headRd (R := R) hI gRd hsct eq
  have nW : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → W (L.nodeAt s (L.cpu s) o) := fun o h1 h2 =>
    gWr _ (nodeAt_aligned hN h1 h2) (Or.inl ⟨o, h1, h2, rfl⟩) (fun e => by
      rw [stA_eq] at e; exact node_ne_field hN h1 hcT ht' (by simp) e)
  have wRg : Regs W (L.curW s) := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]
    exact gWr _ (field_aligned ht' (by omega) (by omega)) (Or.inr (Or.inl ⟨K, by omega, by omega, by omega, rfl⟩))
      (fun e' => by
        rw [stA_eq] at e'
        exact tcb_word_ne ht' ht' (by omega) (by simp) (fun _ h => by simp at h; omega) e')
  unfold vinvTail
  rw [localvm.syscall_prefix.guard (gS := gS) ar s a ht' (rRg _ (by simp [layout.reg.NEXT_IP]))
    (wRg _ (by simp [layout.reg.FAULT_IP]))
    (nR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nW _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
    (nW _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun q epre => ?_)
  obtain ⟨s1, a1⟩ := q
  try simp only [uncurry_apply_pair]
  obtain ⟨k1, c1, uK, hnode1, agΩ1, -, -, -, -⟩ := lvm_pre ar hA hI epre
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have ndR1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s1 (L.cpu s1) o) := fun o h1 h2 => by
    rw [e1N]; exact nR o h1 h2
  have scK1 : ∀ y ∈ T, L.mem s1 (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact uK hy (by simp) (by simp) (fun _ => by simp)
  have agS1 : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem s1 b = L.mem s b := fun c hc b hb hin =>
    agΩ1 b ((scq_of hI.2.2.1.1 hI.2.2.2.2 hc).2.1 b hb hin)
  obtain ⟨rhd, tm1⟩ := lvm_postRd hI gRd k1 c1 hnode1 scK1 agΩ1
  rw [PathObl.sched.cur_time.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])),
    PathObl.sched.consumed.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun now enow => ?_)
  refine tr_bind_same (fun i6 _ => ?_)
  rw [PathObl.sporadic.sufficient.guard (gS := gS) ar s1 a1 (L.cscW s) i6 (hdC s1 agS1)]
  refine tr_bind_same (fun b5 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  have gaq := localvm.awaken_quiet.guard (gS := gS) s1 now
    (ndR1 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tm1
    (ndR1 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) rhd
    (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
  rw [c1] at gaq
  rw [gaq]
  refine tr_bind_same (fun b6 eb6 => ?_)
  refine tr_ite (fun hb6 => ?_) (fun _ h => h)
  subst hb6
  have rB0 : R (sbWordA (L.curW s)) := by
    rw [sbWordA_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨64#u64, by simp, by simp, by simp, rfl⟩)))))
  have rB8 : R (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by
    rw [sbWordA8_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨72#u64, by simp, by simp, by simp, rfl⟩)))))
  have rIb : R (core.num.U64.wrapping_add (L.curW s) 3512#u64) :=
    cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [PathObl.msg.lookup_ipc_buffer.guard (gS := gS) s1 false (L.curW s) (tcb_slot_buf _) rIb rB0 rB8]
  refine tr_bind_same (fun buf ebuf => ?_)
  rw [PathObl.ipc.lookup_extra_caps.guard_zero (gS := gS) s1 _ buf info hx0]
  refine tr_bind_same (fun r _ => ?_)
  rcases r with e | e
  swap
  · exact id
  have C := vinv_ctx (gS := gS) ar hA hI gRd (fun _ => gWr) hD2 gV gVW fV fVT hBW fBu (fun _ => gSt) hlb et0 eok hst
    esch eq hsct epre enow eb6 (buf := buf)
  have H : DecH gS st R W s1 v buf (VinvD v (L.curW s) Bu) :=
    { toDecH0 := C.H,
      bufR := fun j h1 h2 hb0 => by
        have hj : (core.num.U64.wrapping_add j 1#u64).val = j.val + 1 := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, UScalar.size]; omega
        exact hBR buf (by rw [← C.eL false]; exact ebuf) hb0 _ (by rw [hj]; omega),
      bufW := fun b hb hb0 i hi => by
        rw [C.ct1] at hb
        obtain ⟨q1, q2⟩ := C.hB1 b hb hb0 i hi
        exact ⟨(gBu _ q1).1, Or.inr (Or.inr q1), q2⟩ }
  refine tr_bind_same (fun len _ => ?_)
  rw [vcpu.decode.guardS ar H a1 hlb len _ e]
  refine tr_bind_same (fun d edec => ?_)
  obtain ⟨r1, s2, a2⟩ := d
  try simp only [uncurry_apply_pair]
  have I2 := C.dfr _ _ _ _ _ _ edec
  refine tr_bind (fun q epost _ => ?_) (fun q epost => ?_)
  · have epost' : PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok q := epost
    exact (C.post s2 a2 number r1 I2 (fun _ _ b hb => ⟨fun hb0 i hi => (gBu _ (C.hB1 b hb hb0 i hi).1).1,
      fun hb0 i hi => (gBu _ (C.hB1 b hb hb0 i hi).1).2⟩)).trans epost'
  · obtain ⟨s3, a3⟩ := q
    have epost' : PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) := epost
    try simp only [uncurry_apply_pair]
    rw [C.fin _ _ (C.pfr _ _ _ _ _ _ I2 epost') (C.wst _ _ _ _ _ _ _ _ _ edec epost')]
    exact id

end main

section own
open Fl4Proofs.P2.OwnMap Fl4Proofs.P2.PathObl
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV InVcpu RegionOKV UserOKV rpermV_of_own wpermV_of_own' wpermV_vcpu
  stepOKV_of_stepOK vcpu_nondec)
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {slot : obj.Slot} {v n : U64} {lk : S → U64 → Prop}
  {m : U64 → U64}

/-- **The accepted VCPU state invocation's entry facts beyond `VinvPEnt`** (module docstring): `ven` (SysVMEnter's
`VenterPEnt`: [J] `vfit` / `vfar` / `aff0`), `usr` [J] (aligned user words are `UsrW`, as `VexitPEnt.usr`), `buf` [P]
(the receive buffer in aligned user words, as `VexitPEnt.buf`), **`bufR` [J]** (the read buffer — the IPC buffer
WriteRegisters reads — in aligned user words: `BufOK K.user buf ∧ Aligned`). -/
structure VinvPEntR (K : KLayoutV) (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (H : Heap)
    (Sg Scs : Set U64) (Z : U64 → Nat) (m : U64 → U64) (lk : S → U64 → Prop) (slot : obj.Slot) (v : U64) (s : S) :
    Prop extends VinvPEnt K st lk slot v s where
  ven : VenterPEnt K st T Cs Scs Z m v s
  usr : ∀ x, x ∈ K.user → Aligned x → UsrW st T Cs H Sg Scs Z s x
  buf : msg.lookup_ipc_buffer st s true (L.curW s) ⦃ b => BufOK {x | x ∈ K.user ∧ Aligned x} b ⦄
  bufR : msg.lookup_ipc_buffer st s false (L.curW s) ⦃ b => BufOK {x | x ∈ K.user ∧ Aligned x} b ⦄

/-- A buffer placed in aligned user words, as `BufW`. -/
theorem buf_spec_w {s : S} {rcv : Bool} {t : U64} {P : U64 → Prop}
    (hb : msg.lookup_ipc_buffer st s rcv t ⦃ b => BufOK {x | x ∈ K.user ∧ Aligned x} b ⦄)
    (hP : ∀ x, x ∈ K.user → Aligned x → P x) :
    ∀ b, msg.lookup_ipc_buffer st s rcv t = ok b → BufW P b := fun b e => by
  have h := hb
  rw [e, WP.spec_ok] at h
  exact fun h0 i hi => hP _ (h h0 i hi).1 (h h0 i hi).2

set_option maxHeartbeats 4000000 in
/-- **An accepted VCPU state invocation on `PathObl.acc`'s guard** (module docstring). -/
theorem vinv_acc_own (hA : P0.ArchTotal ar) (hK : RegionOKV K) {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VinvPEntR K st T Cs H Sg Scs Z m lk slot v s)
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (true, s', a')) :
    localvm.handle_vcpu_invocation_local (guard st (VexitRS K st lk s) (VexitWS K st lk s)) ar s a number slot v =
      ok (true, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  have ht' : TcbAddr (L.curW s) := hI.1.choose_spec.choose_spec.tcbs _ hI.1.choose_spec.choose_spec.curT
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned ht' (by simp) (by simp)
  exact vinv_accG (gS := guard st (VexitRS K st lk s) (VexitWS K st lk s)) (R := VexitRS K st lk s)
    (W := VexitWS K st lk s) (Bu := fun x => x ∈ K.user ∧ Aligned x) ar hA hI
    (fun w ha hw => ⟨ha, Or.inr (vexit_rd hK hI hL hE.ntw hE.cs hE.aff hE.curAff hE.cscCore hw)⟩)
    (fun hok w ha hw _ => ⟨ha, Or.inr (wpermV_of_own' hK (irq_wr_own hI hL hok hw))⟩)
    ⟨hL.domA, Or.inr (rpermV_of_own hE.ksv.1 (rperm_none hL.dom _))⟩
    ⟨hL.dtmA, Or.inr (rpermV_of_own hE.ksv.2 (rperm_none hL.dtm _))⟩
    hX.slotR.1.1 hX.slotR.2.1
    (fun hv0 o ho h8 => ⟨(hX.ven.vfar o ho h8).1.1,
      Or.inr (vcpu_rd hK (hE.vin hv0).1 hX.ven.vfit ho (hE.vlk hv0))⟩)
    (fun hv0 b hb => ⟨((venter_vfacts hK hE hX.ven hv0).2.2.1 b hb).1.1,
      Or.inr (wpermV_vcpu hK ((venter_vfacts hK hE hX.ven hv0).2.1 b hb).1
        ((venter_vfacts hK hE hX.ven hv0).2.1 b hb).2 (hE.vlk hv0))⟩)
    (fun hv0 => (venter_vfacts hK hE hX.ven hv0).2.2.1)
    (fun _ => hX.ven.vfar _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB]))
    (buf_spec_w hX.bufR fun x hx ha => ⟨ha, Or.inl hx⟩)
    (buf_spec_w hX.buf fun x hx ha => ⟨⟨hx, ha⟩, ha⟩)
    (fun w hw => ⟨⟨hw.2, Or.inl hw.1⟩, ⟨hw.2, Or.inl hw.1⟩⟩)
    (fun w hw => ⟨(hX.usr w hw.1 hw.2).out, (hX.usr w hw.1 hw.2).sc⟩)
    (fun hok Y _ _ _ _ => PathObl.GWr.write (g := guard st (VexitRS K st lk s) (VexitWS K st lk s))
      ⟨aS, Or.inr (wpermV_of_own' hK (irq_wr_own hI hL hok (Or.inr (Or.inl ⟨3328#u64, by simp, by simp, by simp,
        stA_eq _⟩))))⟩ Y _)
    h

set_option maxHeartbeats 4000000 in
/-- **`hAm`: `move` of an accepted VCPU state invocation** under `ownV` (module docstring): `vinv_accG` on the
store whose writes are `ownV`'s `StepOK` (`StWrOKV`), then `interp_gd` (as `venter_move`). -/
theorem vinv_move (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    {F : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A)} {p : SProg Bool}
    (hF : IsProg F p)
    (eF : ∀ mm : machine.Store S, F ar mm = fun s a => localvm.handle_vcpu_invocation_local mm ar s a number slot v)
    {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VinvPEntR K st T Cs H Sg Scs Z m lk slot v s)
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (true, s', a')) :
    localvm.handle_vcpu_invocation_local (mguard st
      (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (lk s)
        (L.mem x) (L.mem y))) ar s a number slot v = ok (true, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  have hcT : L.curW s ∈ T := hI.1.choose_spec.choose_spec.curT
  have heap : K.heap (L.curW s) = some .tcb := hK.base.tcbOf _ _ (hL.tcb _ hcT 3328#u64 (by simp) (by simp))
  have es : stA (L.curW s) = fld (L.curW s) oSTATE := by rw [stA_eq]; rfl
  have hg : localvm.handle_vcpu_invocation_local (gd st (fun _ => True) (StWrOKV st K m (L.cpu s) (lk s))) ar s a
      number slot v = ok (true, s', a') :=
    vinv_accG (gS := gd st (fun _ => True) (StWrOKV st K m (L.cpu s) (lk s))) (R := fun _ => True)
      (W := WAll (StWrOKV st K m (L.cpu s) (lk s))) (Bu := fun x => x ∈ K.user ∧ Aligned x) ar hA hI
      (fun _ _ _ => trivial)
      (fun _ w ha hw hn x _ => stepOKV_of_stepOK hK
        (stepOK_nondec hK.base hU.base ha (irq_wr_nondec hK.base hI hL hw hn)))
      trivial trivial trivial trivial (fun _ _ _ _ => trivial)
      (fun hv0 b hb x _ => stepOKV_of_stepOK hK (stepOK_nondec hK.base hU.base
        ((venter_vfacts hK hE hX.ven hv0).2.2.1 b hb).1.1
        (vcpu_nondec hK ((venter_vfacts hK hE hX.ven hv0).2.1 b hb).1)))
      (fun hv0 => (venter_vfacts hK hE hX.ven hv0).2.2.1)
      (fun _ => hX.ven.vfar _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB]))
      (buf_spec_w hX.bufR fun _ _ _ => trivial)
      (buf_spec_w hX.buf fun x hx ha => ⟨⟨hx, ha⟩, ha⟩)
      (fun w hw => ⟨fun x _ => stepOKV_of_stepOK hK (stepOK_nondec hK.base hU.base hw.2
        (fun hd => (decW_ok hU.base hd).2 hw.1)), trivial⟩)
      (fun w hw => ⟨(hX.usr w hw.1 hw.2).out, (hX.usr w hw.1 hw.2).sc⟩)
      (fun _ X x haffX hXs hx => gd_write (by
        show StWrOKV st K m (L.cpu s) (lk s) X (stA (L.curW s)) x
        unfold StWrOKV
        rw [es]
        exact stepOKV_of_stepOK hK (stepOK_state hK.base hU.base heap haffX
          (by rw [hX.ven.aff0]; exact hE.curAff)
          (fun hq => absurd hq (by
            rw [← es]
            rcases hXs with e | e <;> rw [e] <;> simp [QueuedState, sched.TS_RUNNING, sched.TS_RESTART]))
          (fun hq => absurd hq (by
            rcases hx with rfl | rfl <;> simp [QueuedState, sched.TS_RUNNING, sched.TS_RESTART])))))
      h
  have eP : ∀ mm : machine.Store S, localvm.handle_vcpu_invocation_local mm ar s a number slot v =
      interp mm ar p s a := by
    intro mm
    have e1 := congrFun (congrFun (eF mm) s) a
    have e2 := congrFun (congrFun (hF A ar mm) s) a
    try simp only at e1
    rw [← e1]
    exact e2
  rw [eP] at hg
  rw [eP]
  exact interp_gd (R := fun _ => True) (P := StWrOKV st K m (L.cpu s) (lk s))
    (Q := fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
      (lk s) (L.mem x) (L.mem y)) (I := fun _ => True)
    (fun x q w x' _ hq hw => by
      rw [L.write_eq] at hw
      have e := ok_inj_ff hw
      subst e
      exact ⟨hq, trivial⟩) p s a _ trivial hg

/-- **The VCPU state invocations as a local path under `ownV`, accepted runs and declines discharged**
(Architect ruling, option (1)): `vinv_localPathG` with `Px = VinvPEntR`, `hAR` by `vinv_acc_own`, `hAm` by
`vinv_move`, `hDU` by `vinv_dec_ownU`. Premises: `hA`, `hK` [J], `hU` [J], `hm` [P], `hEU` [J], `hlk` [P],
`VexitEnt`'s and `VinvPEntR`'s fields, and **`hro` [W]** (`ReadOnce` of the tree, module docstring). -/
noncomputable def vinv_localPathR (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st)
    (hro : E2E.ReadOnce st ar (R.vinvBodyG number slot v) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m)
      (· ∈ K.user) (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧
        VinvPEntR K st T Cs H Sg Scs Z m lk slot v s) (VexitRS K st lk))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ VinvPEntR K st T Cs H Sg Scs Z m lk slot v s →
      b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧
        VinvPEntR K st T Cs H Sg Scs Z m lk slot v (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  vinv_localPathG ar hA hK hU hm hro hEU hlk (fun _ _ _ _ hE hX h => vinv_acc_own ar hA hK hE hX h)
    (fun _ _ _ _ hE hX h => vinv_move ar hA hK hU (vinv_isProg S number slot v) (fun _ => rfl) hE hX h)
    (fun _ _ _ _ hE hX h => vinv_dec_ownU ar hA hK hE hX.toVinvPEnt h)

end own

end Fl4Proofs.P2
