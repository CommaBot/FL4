import Fl4ProofsA64.P1.S1aActSendE
import Fl4ProofsA64.P1.S1aActXferX

/-!
P1 (aarch64, Wave 31 slot 1): **`send_ipc` and `handle_timeout` keep the current thread.**

`send_ipc` without donation: the blocking arms by their writes (`send_ipc.blockArm.curW`), the receiving arm and the rest by
`send_ipc.schedActG2CW` (S1aActIpcS2) with the carried predicate `curW s' = curW s`.

`send_ipc.curX` is the form from start-state facts (`send_ipc.schedActX`'s). The first block of
`blockArm.curW`'s proof is `blockArm.schedAct'`'s (S1aActIpcS), copied: that lemma does not state `curW`.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- A write of a current-core node word other than `CUR_THREAD` keeps the current thread. -/
theorem cur_wr_nodeW {T : Set U64} {s : S} {o v : U64} (hN : NodePlaced st T s (L.cpu s)) (ho : o.val < 4288)
    (h8 : o.val % 8 = 0) (hne : o.val ≠ layout.node.CUR_THREAD.val) :
    L.curW (L.wr s (L.nodeAt s (L.cpu s) o) v) = L.curW s := by
  unfold LawfulStore.curW
  simp only [LawfulStore.cpu_wr, nodeAt_wr]
  exact L.mem_wr_ne (nodeAt_aligned hN ho h8) (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
    (fun e => nodeAt_ne hN ho (by rw [curth0]; omega) hne (UScalar.eq_of_val_eq e))

/-- **The blocking arm keeps the current thread.** -/
theorem endpoint.send_ipc.blockArm.curW {A : Type _} (s : S) (a : A) (t e badge f : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hc : CanBlock st T Ac s t) (hH : H e = some .ep) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => L.curW s' = L.curW s ⦄ := by
  have ht := hc.mem
  have hta := h.tcbs t ht
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have step : ∀ (x : S) (K v : U64), SchedBut st t s x → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3592 →
      SchedBut st t s (L.wr x (core.num.U64.wrapping_add t K) v) := fun x K v b hK hK8 h2 =>
    b.trans (SchedBut.wr hT (by rw [b.2.1]; exact hcT) ht
      (by rw [b.2.2.2.2.2.2]; exact hN.ksb b.2.2.2.2.2.1) hK hK8 h2)
  have b0 : SchedBut st t s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  step with obj.Tcb.set_state.spec as ⟨s1, e1⟩
  step with obj.Tcb.set_block_obj.wr as ⟨s2, e2⟩
  step with obj.Tcb.set_block_badge.wr as ⟨s3, e3⟩
  step with obj.Tcb.set_block_flags.wr as ⟨s4, e4⟩
  have h1 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s1 Q R := by
    rw [e1]; exact blk_set_state h hc
  have h2 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s2 Q R := by
    rw [e2]; exact inv_wr_fieldX (K := 3336#u64) h1 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h3 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s3 Q R := by
    rw [e3]; exact inv_wr_fieldX (K := 3344#u64) h2 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h4 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s4 Q R := by
    rw [e4]; exact inv_wr_fieldX (K := 3352#u64) h3 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  rw [stA_eq] at e1
  have b4 : SchedBut st t s s4 := by
    have b1 : SchedBut st t s s1 := e1 ▸ step s _ _ b0 (by simp) (by simp) (by simp)
    have b2 : SchedBut st t s s2 := e2 ▸ step s1 _ _ b1 (by simp [blockA]) (by simp [blockA]) (by simp [blockA])
    have b3 : SchedBut st t s s3 := e3 ▸ step s2 _ _ b2 (by simp) (by simp) (by simp)
    exact e4 ▸ step s3 _ _ b3 (by simp) (by simp) (by simp)
  have w4 : WritesIn st s s4 (BlkFoot st s t 0#u64) := by
    rw [e4, e3, e2, e1]
    exact blk_wr_field hta (blk_wr_field hta (blk_wr_field hta (blk_wr_field (K := 3328#u64) hta
      (WritesIn.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)
  have v4 : L.mem s4 (stA t) = sched.TS_BLOCKED_ON_SEND := by
    rw [e4, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e3, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1, stA_eq]
    exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  refine WP.spec_bind (sched.schedule_tcb.blk s4 t h4 (by rw [v4]; exact blocked_not_runnable (Or.inl rfl))) ?_
  rintro s5 ⟨h5, e5, -⟩
  have ec5 : L.curW s5 = L.curW s := by
    rw [← b4.2.1]
    rcases e5 with e5 | e5
    · rw [e5]
    · rw [e5]
      exact cur_wr_nodeW (h4.nodes _ h4.cur) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [curth0]; simp [layout.node.SCHED_ACTION])
  obtain ⟨w5, -, -, -, -, -⟩ := blk_sched h4 ht w4 b4.1 e5
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 e heE
  obtain ⟨kf, -, -, ke⟩ := blkfoot_keep h hEW ht (fun h0 => absurd rfl h0) w5
  have hqe : L.epQ s5 e = L.epQ s e := by simp only [LawfulStore.epQ, (ke e heE).1, (ke e heE).2]
  have hq5 : QueueRel (L.mem s5) T .Ep (L.epQ s5 e) (EQ e) :=
    { nodup := hq.nodup, mem := hq.mem, head := by rw [hqe]; exact hq.head, last := by rw [hqe]; exact hq.last
      seg := hq.seg.congr fun y hy =>
        ⟨kf y (hq.mem y hy) (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]) (fun _ => by simp [prevOff]),
         kf y (hq.mem y hy) (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff]) (fun _ => by simp [nextOff])⟩ }
  have hn : t ∉ EQ e := fun hm => hc.nb (hEW.2.2.2.1 e heE t hm).2.2
  refine WP.spec_bind (endpoint.ep_append.foot s5 e t obj.EP_SEND (EQ e) h5.tcbs hE hq5 ht hn) fun s6 w6 => ?_
  obtain ⟨E', EQ', hEW'⟩ := h5.eps
  have heE' : e ∈ E' := (hEW'.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨-, -, kn⟩ := epfoot_keep h5 hEW' heE' (fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht
    · exact hq.mem y hy) w6
  refine (WP.spec_ok _).2 ?_
  show L.curW s6 = L.curW s
  exact (kn _ (by rw [curth0]; omega) (by rw [curth0])).trans ec5

/-- **`send_ipc` on an idle or sending endpoint keeps the current thread.** -/
theorem endpoint.send_ipc.block.curW {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (hc : blocking = true → CanBlock st T Ac s t)
    (hH : H e = some .ep) (hst0 : L.epState s e ≠ 2#u64) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => L.curW s' = L.curW s ⦄ := by
  have hst : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64 := by
    rcases ep_state3 h hH with x | x | x
    exacts [Or.inl x, Or.inr x, absurd x hst0]
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · split
    · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
        exact endpoint.send_ipc.blockArm.curW s a t e badge _ Q R h (hc ‹_›) hH
    · simp only [WP.spec_ok, WP.uncurry'_pair]
  · split
    · split
      · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
          exact endpoint.send_ipc.blockArm.curW s a t e badge _ Q R h (hc ‹_›) hH
      · simp only [WP.spec_ok, WP.uncurry'_pair]
    · exfalso
      rename_i h1 h2
      rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
      rcases hst with e0 | e0 <;> rw [← hv] at e0 <;> contradiction

/-- **`send_ipc` without donation keeps the current thread, from one transfer call** (`schedActC`'s premises). -/
theorem endpoint.send_ipc.curC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (s : S) (a : A) (blocking do_call : Bool) (badge : U64) (can_grant can_grant_reply : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hXfer : L.epState s e = 2#u64 → ∀ (X : Set U64) (s1 : S),
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → SchedQueuesInvX st T Cs Ω H X s1 Q R →
      BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 →
      UserOK st T Cs Ω H U s1 →
      ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ⦄)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply false t e
      ⦃ s' _ => L.curW s' = L.curW s ⦄ := by
  have ht := hc.mem
  have hcurN : L.epState s e = 2#u64 → L.actionW s = 0#u64 → L.curW s ≠ (L.epQ s e).head := fun e0 h0 hcc => by
    obtain ⟨-, -, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
    have hds := hds rfl
    exact hc.nb (by rw [← hcc.symm.trans (hcur h0), hds]; exact Or.inr (Or.inl rfl))
  refine WP.spec_mono (endpoint.send_ipc.schedActG2CW hA s a blocking do_call badge can_grant can_grant_reply false t e Q R
    h hB hX hS hSg hU hc (fun x => by cases x) hH hRV hs hcurN (fun x => L.curW x = L.curW s) rfl
    (fun _ _ ec w => ec.trans w)
    (fun e0 => endpoint.send_ipc.block.curW ar s a blocking do_call badge can_grant can_grant_reply false t e Q R h
      (fun _ => hc) hH e0)
    (fun x => by cases x)
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hP1 hw => by
      refine WP.spec_mono (hXfer e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1) fun s2 x => ?_
      obtain ⟨-, -, -, -, -, ea, ec, ei, f, -⟩ := id x
      have hc1 : L.curW s1 ∈ T := h1.curT
      refine ⟨x, hP1.step (hP1.1.keep' (Or.inl ea) ec ei ?_ ?_) (Or.inl ea) ec fun _ => ei, ec.trans hw⟩
      · rw [stA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp)
      · rw [inqA_eq]; exact f _ hc1 _ (by simp) (by simp) (by simp) (by simp))
    ?_) fun _ hh => hh.2.2
  intro s3 cd i r hP3 hi hdT' hdt' hdi he hp hw
  obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
  obtain ⟨hdX, hiR, hiz⟩ := hpu3 hi
  have hi0 : i ≠ 0#u64 := by simpa using hi
  have hnb3 : ¬ Blocked (L.mem s3 (stA t)) := by rw [st3]; exact hc.nb
  have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
  have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
  have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
  have hnrp3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [st3]; exact hc.nrp
  have hcold3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨hnrp3, fun e' => hnb3 (Or.inr (Or.inl e'))⟩
  obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT' hnr3
  have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
    rw [sc3] at h0 ⊢; exact hc.ac h0
  have hcur3 : L.actionW s3 = 0#u64 → L.curW s3 = t := fun h0 => by
    obtain ⟨a0, c0, -⟩ := hp.2 h0
    rw [c0]; exact hcur a0
  have key := spec_of_eq (ipc.reply_push.schedAct hA s3 a t (L.epQ s e).head i cd Q R h3
    (fun y hy => absurd (hXc3 y hy ▸ hy) hdX) (Or.inr hnb3) hB3 hX3 hS3 hSg3 ht htq3 htr3 na3 hidle3 hcold3 hiR hi0 hiz hdT'
    hdt' dq dr da (by rw [ei3]; exact hdi) htA3 rv3 hp.1 hcur3) he
  exact ⟨hp.step key.1 key.2.2.2 key.2.1 key.2.2.1, key.2.1.trans hw⟩

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **`send_ipc` without donation keeps the current thread, from start-state facts** (`send_ipc.schedActX`'s). -/
theorem endpoint.send_ipc.curX (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hU : UserOK st H.tcbs Cs H.omega H ∅ s) (hc : CanBlock st H.tcbs Ac s t) (hH : H e = some .ep)
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply false t e
      ⦃ s' _ => L.curW s' = L.curW s ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine Fl4ProofsA64.P1.endpoint.send_ipc.curC hA s a blocking do_call badge can_grant can_grant_reply t e Q R
    (fun e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 _ => ?_) q hB hX hS hSg hU hc hH hRV hs hcur
  obtain ⟨B1, Y1, -, P1, -⟩ := spec_of_eq (endpoint.ep_dequeue.sysL P h hSA B Y hH e0 hp) eq1
  exact ipc.do_ipc_transfer.xferCallX hA a P1 hSA hTS B1 Y1 ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩ hc.mem
    (ep_head q hH (Or.inr rfl) e0).1 h1

end Fl4ProofsA64.P1.W7.R.ST
