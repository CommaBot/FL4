/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **the blocking send of the current thread at the record**: `send_ipc` with
`blocking = true` on an endpoint that is idle or holds waiting senders. The sender is inserted by priority into the
endpoint's queue.

* `JStage3A.blkQ_sendA`, `JStage3A.ntfnWait_blkA`: `BlkQueuedA` and the notification waiters across it.
* **`JStage3A.sendBlkA`**: the program, the spec outcome (`blkSendA`) and the record, given P1's invariants at the
  new state (`BXI`, `SysL`, `SymL`, `UserOK`, `J7A`; each caller has its own source for them). The sender is any
  runnable current thread, call or not, faulted or not.

[S] the endpoint's state (idle or `SendEP`); `h1` (`numNodes = 1`).
[P] `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3SendBlkSpecA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **`NtfnWaitKeepMA`** from the blocking send's write set: the threads waiting on a notification are not queued on
the endpoint, so no `Ep` link or block word of theirs is written. -/
theorem JStage3A.ntfnWait_blkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E)
    (w : WritesIn st s s' (BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t e)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
    have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hfy := hya.fits
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have sw : ∀ (k : U64), b.val = t.val + k.val → k.val < 4096 → False := fun k h hk => by
      have := apart t ht hyt.symm
      omega
    refine w.mem_eq hal ?_
    rintro (c | c | c | c | c | ⟨v, hv, c⟩ | c)
    · exact sw 3328#u64 (by rw [c]; exact Endp.val_st (hP.e.tcb t ht)) (by simp)
    · exact sw 3336#u64 (by rw [c]; exact Endp.val_blk (hP.e.tcb t ht)) (by simp)
    · exact sw 3344#u64 (by rw [c]; exact Endp.val_badge (hP.e.tcb t ht)) (by simp)
    · exact sw 3352#u64 (by rw [c]; exact Endp.val_flags (hP.e.tcb t ht)) (by simp)
    · have := hP.e.et e he y hy; unfold Endp.EW at c; omega
    · have hvT : v ∈ Z.T := by
        rcases hv with rfl | hv
        · exact ht
        · exact hv.1
      have hvy : v ≠ y := by
        rcases hv with rfl | hv
        · exact hyt.symm
        · intro h
          subst h
          rw [hv.2] at hN
          have := hP.ne e hN e he
          omega
      have := apart v hvT hvy
      have := (hP.e.tcb v hvT).fits
      unfold TL at c
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

/-- **`BlkQueuedA`** across the blocking send: the sender is queued on the endpoint it blocks on. -/
theorem JStage3A.blkQ_sendA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e : U64} (ht : t ∈ Z.T) (he : e ∈ E) {x : Endpoint} {xt : Tcb} {pl : SenderPayload}
    (B : BlkStepA σ σ' (specPtr t) (specPtr e) x xt pl) {i : ObjRef} {Nq : ObjRef → Prop}
    (K : SIKA i (fun o => o = specPtr t) Nq false σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s')) :
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have kept : ∀ u ∈ Z.T, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → specPtr u ≠ specPtr t →
      ∃ z, σ.kheap (specPtr u) = some (.tcb z) ∧ z.tcbState = y.tcbState := fun u _ y hy hM => by
    obtain ⟨z, hz, g⟩ := K.tcbB hy
    exact ⟨z, hz, (g.st.resolve_right fun c => hM c.1).symm⟩
  refine ⟨fun u hu y hy p hb => ?_, fun u hu y hy p hp => ?_⟩
  · by_cases hM : specPtr u = specPtr t
    · have eu : u = t := specPtr_inj hM
      subst eu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hy] at hy1; cases hy1
      have hb' := r'.blk p hb
      rw [B.atT] at hy; cases hy
      simp only [blkTcbA, epBlocked, Option.some.injEq] at hb
      subst hb
      have eq : L.mem s' (Notif.tBlockA u) = e := specPtr_inj hb'
      exact ⟨by rw [eq]; exact he, _, B.atE, mem_specInsA.2 (Or.inl rfl)⟩
    · obtain ⟨z, hz, es⟩ := kept u hu y hy hM
      obtain ⟨hE, q, hq, hm⟩ := J.blkQ.ep u hu z hz p (es ▸ hb)
      obtain ⟨q', hq', hmem⟩ := K.epF hq
      obtain ⟨x1, hx1, r⟩ := J.ep.tcb u hu
      obtain ⟨y1, hy1, r'⟩ := E'.tcb u hu
      rw [hz] at hx1; cases hx1
      rw [hy] at hy1; cases hy1
      have eq : L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) :=
        specPtr_inj ((r'.blk p hb).trans (r.blk p (es ▸ hb)).symm)
      exact ⟨by rw [eq]; exact hE, q', hq', hmem _ hm hM⟩
  · have hM : specPtr u ≠ specPtr t := fun c => by
      rw [c, B.atT] at hy
      cases hy
      cases hp
    obtain ⟨z, hz, es⟩ := kept u hu y hy hM
    obtain ⟨hN, z', q, hq, ho, hm⟩ := J.blkQ.ntfn u hu z hz p (es.trans hp)
    exact ⟨by rw [(wk u hu hM hN).1]; exact hN, z', q, K.ntfnF hq, ho, hm⟩

set_option maxHeartbeats 2000000 in
/-- **The blocking send at the record** (module docstring). -/
theorem JStage3A.sendBlkA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt) (hsc : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ sc)
    (hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) (hns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {p : U64} (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x)
    (call : Bool) (badge : U64) (g gr don : Bool) :
    ∃ s2, endpoint.send_ipc st ar s a true call badge g gr don t p = ok (s2, a) ∧
      sendIpc (Z := Unit) true call badge.bv g gr don (specPtr t) (specPtr p) σ =
        ({((), blkSendA σ (specPtr t) (specPtr p) x xt (sndPlA badge.bv g gr call))}, False) ∧
      WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) ∧
      ∃ Q Rl,
        (BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
          SysL st H Z.Cs OS ia ie s2 → SymL st H Z.Cs s2 → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 →
          J7A st (J7R2A st ar nA) Z H OS s2 (blkSendA σ (specPtr t) (specPtr p) x xt (sndPlA badge.bv g gr call)) m →
          JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) s2 a (blkSendA σ (specPtr t) (specPtr p) x xt (sndPlA badge.bv g gr call)) m) := by
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, J.sr⟩
  have hx := J.ep.at_ep hp hk
  have hsort := prioSorted_of_specA J.iplaced.e.tcb J.ep hx (J.ipcSorted.1 (specPtr p) ⟨p, hp, rfl⟩ x hk)
  have body := send_ipc_block_fpA (st := st) (ar := ar) hO hF J.iplaced.e s a σ J.ep hSR ht hkt hsr hp hk hc hsort
    call badge g gr don
  obtain ⟨⟨s2, a2⟩, eb, ha2, hspec, E2, ⟨Q, Rl, sr2⟩, w, hz⟩ := exists_of_specA body
  simp only at ha2 eb E2 sr2 w
  subst ha2
  have hte : specPtr t ≠ specPtr p := fun h => by rw [h, hk] at hkt; cases hkt
  generalize hσ' : blkSendA σ (specPtr t) (specPtr p) x xt (sndPlA badge.bv g gr call) = σ' at hspec E2 sr2 hz ⊢
  have B : BlkStepA σ σ' (specPtr t) (specPtr p) x xt (sndPlA badge.bv g gr call) := hσ' ▸ blkSendA_step hte
  have wI : WritesIn st s s2 (IpcFpA st Z E Rp Bf m σ s) := w.mono fun b h => by
    have hta := J.iplaced.e.tcb t ht
    have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (twf_ofA k hv hk)⟩)))
    rcases h with c | c | c | c | c | ⟨v, hv, c⟩ | c
    · exact tw 3328 (by rw [c]; exact Endp.val_st hta) (by unfold TWOffN; omega)
    · exact tw 3336 (by rw [c]; exact Endp.val_blk hta) (by unfold TWOffN; omega)
    · exact tw 3344 (by rw [c]; exact Endp.val_badge hta) (by unfold TWOffN; omega)
    · exact tw 3352 (by rw [c]; exact Endp.val_flags hta) (by unfold TWOffN; omega)
    · exact Or.inl (Or.inl ⟨p, hp, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases hv with rfl | hv
        · exact ht
        · exact hv.1
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
    · exact Or.inr c
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have wI' : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI.mono fun _ => Or.inl
  refine ⟨s2, eb, hspec, wN, Q, Rl, fun bxi sysl symL userOK j7 => ?_⟩
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K : SIKA σ.idleThread M (fun _ => False) false σ σ' := B.sika hkt hk rfl
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [h, hkt] at hy
    cases hy
    have := hsr.1
    rw [hs] at this
    exact absurd this (by decide)
  have sinv : SInvXA σ' m n := by
    refine K.sinv J.sinv notM (fun h => hsr.2.2.2 h.symm) ?_ (fun _ h => h.elim) (fun _ h => h.elim) hns
      (fun y hy => by rw [show y = specPtr t from hy]; exact hsr.2.1.2) (J.sidle.rdyA J.sinv)
      (fun q hq x y hx hy hf => by
        rw [show q = specPtr t from hq, B.atT] at hy; cases hy; exact Or.inl ⟨_, _, rfl⟩)
    intro y hy dm pr
    rw [show y = specPtr t from hy]
    exact hsr.2.1.1 dm pr
  have wk := J.ntfnWait_blkA (s' := s2) ht hp w
  have ntfn := J.ntfn_ipcMA wI' K E2 wk (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, hkt] at hy
    cases hy
    have := hsr.1
    rw [h] at this
    exact absurd this (by simp [runnable])) (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, B.atT] at hy
    cases hy
    cases h)
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := fun u _ hu => by
    rw [specPtr_inj (show specPtr u = specPtr t from hu)]; exact hnvm
  have hq : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y) := by
    intro a ha
    obtain ⟨xs, hQ, hxs, -⟩ := hx.queue
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := J.ep.tcb u (hQ.mem u hu)
    exact ⟨y, hy⟩
  exact J.of_ipcStepUSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN (B.specSched hkt hk) hz
    (B.qblk J.ipcSorted hkt hk hq) (fun _ _ => by rw [B.machine]) (fun _ _ => rfl) bxi sysl symL userOK j7
    sr2 E2 ntfn (J.reply_ipcA wI K) J.deadExt.reply K.ipcKeep (J.tw_ipcA wI') sinv (K.sidle J.sidle notM (J.sidle.rdyA J.sinv))
    (J.runVcpu_ipcA wI' K E2 hMv) (J.blkQ_sendA ht hp B K E2 wk) (B.schedValid J.schedValid hkt hk hsc)

end

end

end Fl4ProofsA64.P3
