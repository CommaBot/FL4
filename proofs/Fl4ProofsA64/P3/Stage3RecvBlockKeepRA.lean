/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **keeps for the caller blocking on a receive with a reply object**
(`Stage3RecvBlockA`'s facts plus the reply object's TCB word).

* **`wait_for_sender_block_narrowRA`**: the narrow write set of a blocking receive with a reply object `rv`:
  `BlkRecvFpA` and the reply's TCB word.
* `JStage3A.ntfnWait_rcvRA`, `JStage3A.blkQ_recvRA`: the notification waiters and `BlkQueuedA` across it.

No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockA
import Fl4ProofsA64.P3.Stage3RecvBlkSpecRA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **A blocking receive with a reply object writes** `BlkRecvFpA`'s words and the reply's TCB word. -/
theorem wait_for_sender_block_narrowRA {SR : S → State Unit → Prop} {Wr : State Unit → S → U64 → Prop}
    {T E R : Set U64}
    (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf) (s : S)
    (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    {xs : List U64} (hQ : P1.QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs) {rv : U64} (hrR : rv ∈ R) :
    endpoint.wait_for_sender st s t e true rv ⦃ s' => WritesIn st s s' (fun b =>
      ((b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 3360) ∨ Wr σ s b ∨ EW e b ∨
        ∃ w ∈ t :: xs, TL w b) ∨ b = Endp.rTcbA rv) ⦄ := by
  have hne : rv ≠ 0#u64 := fun h => (hP.rep rv hrR).2.1 (by rw [h]; rfl)
  have htq : specPtr t ∉ x.epQueue := not_queued_codeA hR ht hkt (runnable_codeA hsr.1) e he x hk
  have hnt : specPtr e ≠ specPtr t := fun h => by rw [h, hkt] at hk; cases hk
  have htxs : t ∉ xs := fun h => by
    obtain ⟨zs, hz, hzx, -⟩ := (hR.at_ep he hk).queue
    obtain rfl : xs = zs := hQ.unique hP.tcb hz
    exact htq (by rw [hzx]; exact List.mem_map_of_mem h)
  unfold endpoint.wait_for_sender
  simp only [↓reduceIte]
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  step with obj.Tcb.set_block_obj.spec as ⟨s2, hs2⟩
  step with obj.Tcb.set_reply_obj.spec as ⟨s3, hs3⟩
  subst hs1 hs2 hs3
  obtain ⟨hA3, r1, r2, -, -⟩ := block_recv_writesA (L := L) (E := E) (R := R) (Bf := Bf) hP s ht e rv
  obtain ⟨hR1, hSR1⟩ := block_recv_relA hO hP s σ hR hSR ht hkt hsr e rv (rep := some (specPtr rv))
    (optRef_ne hne) (fun _ => hrR) rcvPl0A
  refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s4 ⟨⟨hf4, -⟩, hw4⟩
  have hR4 : EpStateRel T E R Bf (L.mem s4) (stsAct (updK σ (specPtr t) (.tcb { xt with
      tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)) :=
    hR1.frame hP hf4 (KView.stsAct' _ _)
  have hk4 : (stsAct (updK σ (specPtr t) (.tcb { xt with
      tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)).kheap (specPtr e) =
        some (.endpoint x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt4 : (stsAct (updK σ (specPtr t) (.tcb { xt with
      tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)).kheap (specPtr t) =
        some (.tcb { xt with tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have hne' : (rv != 0#u64) = true := by simpa using hne
  simp only [hne', ↓reduceIte]
  have hB : (do
      let s6 ← obj.Reply.set_tcb st rv s4 t
      ok (s6, t)) ⦃ r => r = (L.wr s4 (Endp.rTcbA rv) t, t) ⦄ :=
    WP.spec_bind (Endp.obj.Reply.set_tcb.spec s4 rv t) fun s6 h6 => by rw [WP.spec_ok, h6]
  refine WP.spec_bind hB ?_
  rintro ⟨s5, t5⟩ h5
  simp only [Prod.mk.injEq] at h5
  obtain ⟨rfl, ht5⟩ := h5
  subst t5
  have hal := (a_rtcb hP hrR).1
  have hag := agree_wr (L := L) (s := s4) (v := t) hal
  obtain ⟨xr, hkr4, -⟩ := hR4.reply rv hrR
  have htne : t ≠ 0#u64 := fun h => (hP.tcb t ht).ne0 (by rw [h]; rfl)
  have hR5 := hR4.upd_reply hP hrR { xr with replyTcb := some (specPtr t) }
    (hag.mono fun b hb => by rw [Endp.rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_ne htne])
  have hre' : specPtr rv ≠ specPtr e := kheap_ne hkr4 hk4 (fun _ h1 h2 => by subst h1; cases h2)
  have hk5 : (updK (stsAct (updK σ (specPtr t) (.tcb { xt with
      tcbState := .blockedOnReceive (specPtr e) (some (specPtr rv)) rcvPl0A })) (specPtr t)) (specPtr rv)
      (.reply { xr with replyTcb := some (specPtr t) })).kheap (specPtr e) = some (.endpoint x) := by
    rw [updK_kheap, Function.update_of_ne hre'.symm]; exact hk4
  have hQ5 : P1.QueueRel (L.mem (L.wr s4 (Endp.rTcbA rv) t)) T .Ep (qOf (L.mem (L.wr s4 (Endp.rTcbA rv) t)) e) xs := by
    obtain ⟨ys, hq5, -⟩ := (hR5.at_ep he hk5).queue
    obtain rfl : xs = ys := hQ.unique hP.tcb (queue_sameA hP.tcb (hR.at_ep he hk) (hR5.at_ep he hk5) hq5)
    exact hq5
  refine WP.spec_mono (ep_append_narrowA hP _ he t _ xs hQ5 ht htxs) fun s' hW6 => ?_
  have W3 : WritesIn st s (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV) (tBlockA t) e)
      (tReplyA t) rv) (fun b => b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 3360) :=
    ⟨by simp only [LawfulStore.ksb_wr], by simp only [LawfulStore.cpu_wr], fun b hb hn =>
      hA3 b hb ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr h))⟩⟩
  have W5 : WritesIn st s4 (L.wr s4 (Endp.rTcbA rv) t) (fun b => b = Endp.rTcbA rv) := writesIn_wr hal
  refine (((W3.trans hw4).trans W5).trans hW6).mono fun b hb => ?_
  rcases hb with ((h | h) | h) | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (hF.back (ssz_updK_tcb σ (specPtr t) _) W3.1 h)))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

/-- **`NtfnWaitKeepMA`** across the blocking receive's write set with the reply object's TCB word. -/
theorem JStage3A.ntfnWait_rcvRA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e r : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hr : r ∈ Rp) {xs : List U64} (hxs : ∀ y ∈ xs, y ∈ Z.T)
    (hB : ∀ y ∈ xs, L.mem s (Notif.tBlockA y) = e)
    (w : WritesIn st s s' (fun b => BlkRecvFpA (fun σ s => MWrA (st := st) Z m σ s) σ s t e xs b ∨ b = Endp.rTcbA r)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have hyx : y ∉ xs := fun h => by
    have := hP.ne _ hN e he
    rw [hB y h] at this
    omega
  have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
    have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hfy := hya.fits
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq hal ?_
    rintro ((c | c | c | ⟨v, hv, c⟩) | c)
    · have := apart t ht hyt.symm
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · have := hP.e.et e he y hy; unfold Endp.EW at c; omega
    · have hvT : v ∈ Z.T := by
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [ht, hxs v hv]
      have hvy : v ≠ y := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hyt.symm
        · exact fun h => hyx (h ▸ hv)
      have := apart v hvT hvy
      have := (hP.e.tcb v hvT).fits
      unfold TL at c
      omega
    · have := hP.e.rt r hr y hy
      rw [c, Endp.rTcbA_val] at hbv
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

/-- **`BlkQueuedA`** across the blocking receive with a reply object: the receiver is queued on the endpoint it blocks on. -/
theorem JStage3A.blkQ_recvRA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {t e r : U64} (ht : t ∈ Z.T) (he : e ∈ E) {x : Endpoint} {xr : Reply} {xt : Tcb} {σb : State Unit}
    (B : RcvStepRA σb σ' (specPtr t) (specPtr e) (specPtr r) x xr xt) {i : ObjRef} {Nq : ObjRef → Prop} {don : Bool}
    (K : SIKA i (fun o => o = specPtr t) Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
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
      simp only [rcvTcbA, epBlocked, Option.some.injEq] at hb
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

end

end

end Fl4ProofsA64.P3
