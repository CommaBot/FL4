/-
P1 (aarch64, gen 89): **liveness monotonicity of the remaining finalisers** (Architect ruling of 2026-11-28 21:58Z),
over MdbLiveM's `LvM` / `NzM`.

* **The notification finaliser** (item 1): **`fin_ntfn.lvm`** — `fin_ntfn.live`'s post and `LvM n`. The two unbinds
  write the `BOUND_NTFN` field of `n`'s bound thread and the `NTFN` word of `n`'s SC, whose old values are `n`
  (`BndS.nt`, `ScExtra0.nsc`), so `NzW.old`; their footprints `Foot … ∅` keep every endpoint word;
  `cancel_all_signals` is monotone (MdbLiveN's `StBM`, `notification.cancel_all_signals.lvm`) and the other
  endpoint / notification states follow its blocked threads (MdbLiveN's `epS_mono`, moved there from MdbLiveE).

* **The reply finaliser** (item 2): **`ipc.cancel_ipc.stbm`** (QueueObjs' `ipc.cancel_ipc.all`: `StBM` and `BlkOK`)
  and **`fin_reply.lvm`** — `fin_reply.live`'s post and `LvM p`, through MdbLiveM's `NzX` off the objects live before
  (`LvM.ofNzXL`): each arm writes liveness words of live objects only (MdbLiveR's `LvK`) — the caller (blocked on the
  reply or waiting to receive), the head's SC (it names the reply), and in the donating arm that SC's old thread and
  the debug-list members `migrate_tcb` relinks (a direct `LvM`, not `NzM`: the donation's `SC` / `TCB` links and the
  new debug head's `prev` go from null to non-null) —; `reply_remove`'s footprint has no endpoint word
  (`ep_kept_kwd`), `cancel_ipc`'s endpoint states follow its blocked threads (`epS_mono`).

Named premises: none. Case facts: none new (`fin_ntfn.lvm` / `fin_reply.lvm` take `fin_ntfn.live` / `fin_reply.live`'s
hypotheses, `fin_reply.live`'s existing [J] `RunVcpuInv` included).
(gen 90) `ipc.cancel_ipc.stbm` moved to MdbLiveT (text unchanged), for `sched.suspend.lv`.
-/
import Fl4ProofsA64.P1.MdbLiveM
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- A liveness word off a written set (unfolding; the remaining disequalities from the context). -/
local macro "lvx_off" : tactic =>
  `(tactic| (simp [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, LvX.sts]; try first | tauto |
      (intro hh; exact absurd (UScalar.eq_of_val_eq hh) ‹_›)))

/-! ## The notification finaliser -/

section ntfin
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- **The final notification cap's finalisation is liveness-monotone off the notification** (module docstring),
beside `fin_ntfn.live`'s post. -/
theorem fin_ntfn.lvm (s : S) (a : A) (n b0 : U64) (b1 b2 : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hn : n ∈ H.ntfns)
    (hH : H n = some .ntfn) (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Notification n b0 b1 b2) true ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 n ∧ LvM st H Cs n s r.2.1 ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have h0 := Ly.h0
  have hN : objects.finalise_cap_object st ar s a (.Notification n b0 b1 b2) true ⦃ r =>
      NzM st H Cs n s r.2.1 ⦄ := by
    unfold objects.finalise_cap_object
    dsimp only
    split
    swap
    · rename_i hf; exact absurd rfl hf
    refine WP.spec_bind (WP.spec_and (schedcontext.maybe_unbind_ntfn.blk s n h hn)
      (schedcontext.maybe_unbind_ntfn.lv s n h hn)) ?_
    rintro s1 ⟨⟨h1, fw1⟩, g1, -⟩
    refine WP.spec_bind (WP.spec_and (notification.unbind_maybe_notification.blkF s1 n h1 hn)
      (notification.unbind_maybe_notification.lv s1 n h1 hn)) ?_
    rintro s2 ⟨⟨h2, fw2⟩, g2, -⟩
    refine WP.spec_bind (notification.cancel_all_signals.lvm s2 n h2 hH) ?_
    rintro s3 ⟨h3, g3, -, -, m3⟩
    refine (WP.spec_ok _).2 ?_
    have ek : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s2 (epTSA e) = L.mem s (epTSA e) := fun e he =>
      (fw2.epQ h1.1.choose_spec.choose_spec h1.2.2.1.1 h1.2.2.2.2.sub he).2.trans
        (fw1.epQ h.1.choose_spec.choose_spec h.2.2.1.1 h.2.2.2.2.sub he).2
    obtain ⟨M1, M2⟩ := epS_mono h2 h3 m3.blk
    have bt1 : L.mem s1 (ntfnBtA n) = L.mem s (ntfnBtA n) :=
      g1.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) (by simp [LvX.u, LvX.nt, LvX.sc, LvX.none,
        layout.ntfn.BOUND_TCB])
    -- TCB words off `STATE` and `BOUND_NTFN`
    have kT : ∀ t ∈ H.tcbs, ∀ K : U64, LvO K.val → K.val ≠ 3328 → K.val ≠ 3368 →
        L.mem s3 (wa t K) = L.mem s (wa t K) := fun t ht K hK h1' h2' =>
      (g3.t t ht K hK h1').trans ((g2.t t ht K hK fun e => e.elim False.elim fun f => h2' f.2).trans
        (g1.t t ht K hK fun e => e.elim False.elim False.elim))
    have kS : ∀ c ∈ H.scs, ∀ o : U64, LvSO o.val → o.val ≠ 40 → L.mem s3 (wa c o) = L.mem s (wa c o) :=
      fun c hc o ho h4 => (g3.c c hc o ho False.elim).trans ((g2.c c hc o ho fun e => e.elim False.elim
        False.elim).trans (g1.c c hc o ho fun e => e.elim False.elim fun f => h4 f.2))
    refine ⟨fun t ht _ hs => ?_, fun t ht _ => ?_, fun c hc _ => ?_, fun e he _ hs => ?_, fun m hm _ hs => ?_,
      fun m hm hmn => ?_, fun r hr _ => ?_, fun c hc q _ _ e => ?_⟩
    · have := m3.sta t ht hs
      rw [stA_eq] at this ⊢
      rwa [g2.t t ht 3328#u64 (by unfold LvO; simp) (by lvx_off),
        g1.t t ht 3328#u64 (by unfold LvO; simp) (by lvx_off)] at this
    · have ht0 : t ≠ 0#u64 := ne0_of_heap h0 ht
      refine ⟨NzW.eq (kT t ht 3464#u64 (by unfold LvO; simp) (by simp) (by simp)), ?_,
        NzW.eq (kT t ht 3472#u64 (by unfold LvO; simp) (by simp) (by simp)),
        NzW.eq (kT t ht 3528#u64 (by unfold LvO; simp) (by simp) (by simp)),
        NzW.eq (kT t ht 3576#u64 (by unfold LvO; simp) (by simp) (by simp)),
        NzW.eq (kT t ht 3584#u64 (by unfold LvO; simp) (by simp) (by simp))⟩
      by_cases et : t = L.mem s (ntfnBtA n)
      · have b := hX.2.2.bs.nt n hn (by rw [← et]; exact ht0)
        rw [← et] at b
        exact NzW.old (by rw [b]; exact ne0_of_heap h0 hH)
      · exact NzW.eq ((g3.t t ht 3368#u64 (by unfold LvO; simp) (by lvx_off)).trans
          ((g2.t t ht 3368#u64 (by unfold LvO; simp) (by rw [bt1]; lvx_off)).trans
            (g1.t t ht 3368#u64 (by unfold LvO; simp) (by lvx_off))))
    · have hc0 : c ≠ 0#u64 := by obtain ⟨z, hz'⟩ := hc; exact ne0_of_heap h0 hz'
      refine ⟨NzW.eq (kS c hc _ (by unfold LvSO; simp [layout.sc.TCB]) (by simp [layout.sc.TCB])),
        NzW.eq (kS c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])), ?_,
        NzW.eq (kS c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM])),
        NzW.eq (kS c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX]))⟩
      by_cases ec : c = L.mem s (ntfnScA n)
      · have b := (hX.2.2.nsc n hn (by rw [← ec]; exact hc0)).2
        rw [← ec] at b
        exact NzW.old (by rw [b]; exact ne0_of_heap h0 hH)
      · exact NzW.eq ((g3.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) False.elim).trans
          ((g2.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) fun e => e.elim False.elim False.elim).trans
            (g1.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) (by lvx_off))))
    · have := M1 e he hs
      unfold LawfulStore.epState at this ⊢
      rwa [ek e (Or.inl he)] at this
    · have := M2 m hm hs
      unfold LawfulStore.epState at this ⊢
      rwa [ek m (Or.inr hm)] at this
    · have k : ∀ o : U64, LvNO o.val → L.mem s3 (wa m o) = L.mem s (wa m o) := fun o ho =>
        (g3.n m hm o ho False.elim).trans ((g2.n m hm o ho fun e => e.elim (fun f => hmn f.1) False.elim).trans
          (g1.n m hm o ho fun e => e.elim (fun f => hmn f.1) False.elim))
      exact ⟨NzW.eq (k _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB])),
        NzW.eq (k _ (by unfold LvNO; simp [layout.ntfn.SC]))⟩
    · have oR : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
      exact NzW.eq ((g3.r r hr _ oR False.elim).trans ((g2.r r hr _ oR fun e => e.elim False.elim False.elim).trans
        (g1.r r hr _ oR fun e => e.elim False.elim False.elim)))
    · rw [g3.hd c hc, g2.hd c hc, g1.hd c hc] at e
      exact Or.inr ⟨c, hc, e⟩
  refine WP.spec_mono (WP.spec_and (fin_ntfn.live s a n b0 b1 b2 h hn hH hOS hSA Y VR Ly) hN) ?_
  rintro r ⟨⟨y', v', l', d'⟩, M⟩
  exact ⟨⟨y', v', l'⟩, d', LvM.ofNzM M Y y' hz h0⟩

end ntfin

/-! ## The reply finaliser -/

section rpfin
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- (gen 89) **The final reply cap's finalisation is liveness-monotone off the reply** (ruling item 2), beside
`fin_reply.live`'s post: every arm writes only liveness words of the reply, of objects live before (the caller,
blocked on the reply or waiting to receive; the head's SC, naming the reply; in the donating arm that SC's old
thread and the debug-list members `migrate_tcb` relinks: MdbLiveR's `LvK`) and keeps or lowers the endpoint states
(`reply_remove`'s footprint has no endpoint word: `ep_kept_kwd`; `cancel_ipc` by `epS_mono`). -/
theorem fin_reply.lvm (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64) (x : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hp : p ∈ H.replies)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hRV : RunVcpuInv st H.tcbs s)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r =>
      SVL st H Cs OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ∧ LvM st H Cs p s r.2.1 ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hRI := hX.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have h0 := Ly.h0
  have hp0 : p ≠ 0#u64 := ne0_of_heap h0 hp
  -- the objects live before
  have eD : ∀ q, DbgIT st H.tcbs Cs s q → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q hq => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hqT : q ∈ H.tcbs := by
      rcases hq with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · have := hz.dn y hy; rw [e] at this; exact this.resolve_left q0
      · have := hz.dp y hy; rw [e] at this; exact this.resolve_left q0
      · have := hz.dh c hc; rw [e] at this; exact this.resolve_left q0
    exact Or.inr (Or.inr (LiveQ.tcb hqT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))
  have eH : ∀ q, q = L.mem s (rNextA p) &&& ~~~1#u64 → headBit (L.mem s (rNextA p)) = true →
      q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q e hb => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hn0 : L.mem s (rNextA p) &&& ~~~1#u64 ≠ 0#u64 := by rw [← e]; exact q0
    have hnS := (hRI.next p hp hn0).1 hb
    have hr := hRI.head p hp hb hn0
    rw [← e] at hnS hr
    exact Or.inr (Or.inr (LiveQ.sc hnS (Or.inr (Or.inl (by rw [hr]; exact hp0)))))
  have eB : ∀ c ∈ H.scs, ∀ q, q = L.mem s (scTcbA c) → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun c hc q e => by
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    have hc0 : c ≠ 0#u64 := by obtain ⟨z, hz'⟩ := hc; exact ne0_of_heap h0 hz'
    have ht0 : L.mem s (scTcbA c) ≠ 0#u64 := by rw [← e]; exact q0
    have hT := hX.2.2.yt.1 c hc ht0
    have b := hX.2.2.tsc c hc hc0 ht0
    rw [← e] at hT b
    exact Or.inr (Or.inr (LiveQ.tcb hT (Or.inr (Or.inl (by rw [b]; exact hc0)))))
  have hN : objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r =>
      NzX st H Cs (fun q => q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s r.2.1 ⦄ := by
    unfold objects.finalise_cap_object
    dsimp only
    split
    swap
    · rename_i hf; exact absurd rfl hf
    refine WP.spec_bind (obj.Reply.tcb.blk s p) fun i ei => ?_
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 (NzX.ofLvK (LvK.refl _ s) (fun _ _ _ h => h) (fun _ _ _ h => h))
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨-, hiT, hip, hst⟩ := hRI.back p hp (by rw [← ei]; exact hi0)
    rw [← ei] at hiT hip hst
    have hiE : ∀ q, q = i → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q := fun q e => by
      subst e
      refine Or.inr (Or.inr (LiveQ.tcb hiT (Or.inl ?_)))
      rcases hst with e | e <;> rw [e]
      · exact inactive_ne.1.symm
      · exact inactive_ne.2.symm
    -- the footprint of `reply_remove` keeps every endpoint word
    have rem : ∀ s1 : S, K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s1 →
        LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s1 →
        NzX st H Cs (fun q => q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) s s1 := fun s1 fd K => by
      have ek := ep_kept_kwd h fd
      refine NzX.ofLvK K (fun e he _ hs => ?_) (fun n hn _ hs => ?_)
      · unfold LawfulStore.epState at hs ⊢; rwa [ek e (Or.inl he)] at hs
      · unfold LawfulStore.epState at hs ⊢; rwa [ek n (Or.inr hn)] at hs
    step with obj.Tcb.state.spec as ⟨v, ev⟩
    split
    · rename_i hv
      have hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY := by rw [← ev, hv]
      by_cases hnd : headBit (L.mem s (rNextA p)) = true → L.mem s (rNextA p) &&& ~~~1#u64 ≠ 0#u64 →
          L.mem s (scA i) ≠ 0#u64
      · refine WP.spec_bind (WP.spec_and (ipc.reply_remove.lv C a p i hp hiT hRI.toReplyInv0 hnd)
          (K8.ipc.reply_remove.blk (Es := ∅) hA s a p i h hp hiT ei.symm hbor hRV)) ?_
        rintro ⟨s1, a1⟩ ⟨⟨f, -⟩, -, -, fd, -, -⟩
        refine (WP.spec_ok _).2 (rem s1 fd (LvK.ofLv f (fun y k hk => hiE y hk.1) (fun c k hk => eH c hk.2.1 hk.1)
          (fun _ _ hk => (hk : False).elim) fun r hk => ?_))
        rcases hk with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, e⟩
        · exact Or.inl e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
      · obtain ⟨hb', hn0, hsc⟩ : headBit (L.mem s (rNextA p)) = true ∧ L.mem s (rNextA p) &&& ~~~1#u64 ≠ 0#u64 ∧
            L.mem s (scA i) = 0#u64 := by
          by_contra hc
          exact hnd fun a1 a2 => Classical.byContradiction fun a3 => hc ⟨a1, a2, not_not.1 a3⟩
        have hnS : L.mem s (rNextA p) &&& ~~~1#u64 ∈ H.scs := (hRI.next p hp hn0).1 hb'
        have P : DonP st H.tcbs Cs H.omega H.frame H (L.mem s (rNextA p) &&& ~~~1#u64) i s :=
          ⟨h.1, h.2.2.2.2, hX.2.2.yt.1 _ hnS, hX.2.2.core _ hnS,
            hRV.zero hiT (fun hv' => runnable_ne_reply (Or.inr (Or.inr hv')) hbor), Y.dbg, hz⟩
        refine WP.spec_bind (WP.spec_and (ipc.reply_remove.don C hA a p i hp hiT hRI.toReplyInv0 hb' hn0 hsc P)
          (K8.ipc.reply_remove.blk (Es := ∅) hA s a p i h hp hiT ei.symm hbor hRV)) ?_
        rintro ⟨s1, a1⟩ ⟨⟨-, -, -, -, -, K⟩, -, -, fd, -, -⟩
        refine (WP.spec_ok _).2 (rem s1 fd (K.mono fun q hq => ?_))
        rcases hq with e | e | e | e | e
        · exact Or.inl e
        · exact hiE q e
        · exact eH q e hb'
        · exact eB _ hnS q e
        · exact eD q e
    split
    · rename_i _ hv
      have hrecv : L.mem s (stA i) = sched.TS_BLOCKED_ON_RECV := by rw [← ev, hv]
      refine WP.spec_bind (WP.spec_and (ipc.cancel_ipc.lvR C a i h.1.choose_spec.choose_spec hiT hrecv
        (fun h0' => (hRI.recv i hiT hrecv h0').1)) (ipc.cancel_ipc.stbm s a i h hiT)) ?_
      rintro ⟨s1, a1⟩ ⟨⟨f, -⟩, h1, m1⟩
      obtain ⟨M1, M2⟩ := epS_mono h h1 m1.blk
      refine (WP.spec_ok _).2 (NzX.ofLvK (LvK.ofLv f (fun y k hk => hiE y hk.1) (fun _ _ hk => (hk : False).elim)
        (fun _ _ hk => (hk : False).elim) fun r hk => Or.inl (hk.2.1.trans hip)) (fun e he _ hs => M1 e he hs)
        (fun n hn _ hs => M2 n hn hs))
    · rename_i hv1 hv2
      exfalso
      rcases hst with e | e
      · exact hv1 (by rw [ev, e])
      · exact hv2 (by rw [ev, e])
  refine WP.spec_mono (WP.spec_and (fin_reply.live hA s a p x h hp hOS hSA hRV Y VR Ly) hN) ?_
  rintro r ⟨⟨y', v', l', d'⟩, M⟩
  exact ⟨⟨y', v', l'⟩, d', LvM.ofNzXL M Y y' hz h0⟩

end rpfin

end ST
end R
end W7

end

end Fl4ProofsA64.P1
