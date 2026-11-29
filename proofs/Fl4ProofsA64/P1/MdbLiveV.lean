/-
P1 (aarch64, gen 85): **the VCPU unbinding on the exact-word frames; the TCB finaliser with a bound VCPU or a run in
flight** (Architect ruling of 2026-11-28 20:05Z, item 1), over MdbLiveF's `LvF` and QueueVsWs's exact VCPU-walk
words `VW`.

* **`LvF.ofVW`**: a step writing only `VW` words (user-frame words `Ub`, VCPU words, a thread's register /
  bound-VCPU / `RUN_VCPU` words, the `STATE` words of the threads of `Cw`, node words other than `DEBUG_TCBS`) writes
  no liveness word but the `STATE` words of `Cw`: the `Ub` words are `UsrW` words (outside the TCBs and nodes, off
  `Sg`: `VcTy.usr`), the VCPU words aligned words of `Ω` off `Sg` (`VcTy.w`), every SC / notification / reply liveness
  word a word of `Sg` (`LvC.sgC` / `.sgN`, `ObjsOK.rword`). **`BorK.of_lvS`**: a frame whose `STATE` words belong
  to threads not blocked on reply keeps the threads blocked on reply.
* **`vcpu.unbind.lv`** (`vcpu.rs` `unbind`): the written liveness set is exactly **`tc c 3328`**, `c` the VCPU's
  `RUN_CALLER` (`complete_run`'s `TS_RUNNING_VM → TS_RUNNING`), with `BorK` (`c` was in `TS_RUNNING_VM`); the run
  frame copy into `c`'s IPC-buffer frame, the VCPU's `RUN_CALLER` / `TCB` / `OWNER_CPU` words, `c`'s and the bound
  thread's `RUN_VCPU` / bound-VCPU / register words are no liveness words. It also serves the VCPU finaliser
  (`vcpu.finalise` = `unbind` + flush). **`vcpu.detach.lv`**: the same for `cancel_run` then `unbind` of the bound
  VCPU (`c` the caller of `p`'s bound VCPU). Both from QueueVsWs's `vcpu.unbind.vw` / `vcpu.detach.vw` (gen 63's
  `RW` walks made exact; `RW` read off `VW`).
* **`fin_tcb.lvV`** / **`fin_tcb.liveV`**: a final TCB cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout`
  and leaves the thread dead **with a bound VCPU or an `ARMVCPURun` in flight** (no `hv0` / `hrv0`): the stall
  (MdbLiveF's `.lv`, QueueUnbindB's `.ub`, QueueVcTyThr's `.ds`), `detach` (`.lv` beside `.ubV`), then MdbLiveT's
  `finThrRest.lv`; the cap slots through QueueVcTyThr's `fin_thread.ubV` (its `OSKeep`).
* (item 2, started) **`vcpu.finalise.lv`** / **`fin_vcpu.live`**: the VCPU kind of `finalise_cap` (any finality)
  keeps `SymL ∧ ValidReplies ∧ A64Layout` (`vcpu.unbind.lv`; the cap slots through `DS`).

Named premises: none. Case facts (all the deletion's `JV` state facts, as QueueVcTyThr's `fin_thread.ubV`): the
deletion state `Cur0` (in place of `BlkOK` and `hna`), `VcTy`, `VcOK`, `RunVcpuInv`, `OSOK`, `ScApart`, `hidle`.
(gen 90) `ep_kept_vw` (moved from MdbLiveM, over any sets); **`fin_tcb.lvV`**'s post strengthened in place with
`∧ LvK (FinE) ∧ EpM` (the stall and `detach` write only the `STATE` words of `RUN_CALLER`s in `TS_RUNNING_VM`,
`LvF.ofVWc` over QueueVsWs's `vcpu.detach.vw`; the stall's `Foot … ∅`, `ep_kept_vw`).
-/
import Fl4ProofsA64.P1.MdbLiveT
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

variable {OS Vc Ub : Set U64}

/-! ## A step of `VW` words -/

/-- The `STATE` words of the threads of `Cw`. -/
def LvX.cw (Cw : U64 → Prop) : LvX := { LvX.none with t := fun a k => Cw a ∧ k = 3328 }

/-- **A step writing only `VW` words** writes no liveness word but the `STATE` words of `Cw` (module docstring). -/
theorem LvF.ofVW {Cw : U64 → Prop} {s s' : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
    (hU : ∀ b ∈ Ub, OutsideObjs st T Cs s b ∧ b ∉ Sg) (hW : ∀ b, VcW Vc b → b ∈ Ω ∧ b ∉ Sg)
    (w : WritesIn st s s' (VW st T Cs Vc Ub (L.ksb s) Cw)) (hi : L.idleW s' = L.idleW s) :
    LvF st T Cs Rp Scs Nt (LvX.cw Cw) s s' := by
  have hT := C.tcb
  have hS : ∀ b ∈ Sg, ¬ VW st T Cs Vc Ub (L.ksb s) Cw b := by
    intro b hb hv
    have ho := C.om b (C.sub b hb)
    rcases hv with h | h | ⟨y, hy, ⟨K, k1, k2, -, e⟩ | e | e | ⟨-, e⟩⟩ | ⟨c, hc, o, oo, -, s1, e1, e⟩
    · exact (hU b h).2 hb
    · exact (hW b h).2 hb
    · exact out_ne_field ho hy (hT y hy) (K := K) (by omega) (by rw [e])
    · exact out_ne_field ho hy (hT y hy) (K := 3664#u64) (by simp) (by rw [e])
    · exact out_ne_field ho hy (hT y hy) (K := 3672#u64) (by simp) (by rw [e])
    · exact out_ne_field ho hy (hT y hy) (K := 3328#u64) (by simp) (by rw [e, stA_eq])
    · rw [nodeAt_of_ksb e1] at e
      exact out_ne_node ho hc (C.nodes c hc) oo (by rw [e])
  refine ⟨w.1, w.2.1, hi, fun c hc => ?_, fun y hy K hK hx => ?_,
    fun c hc o hO _ => w.mem_eq (C.al_c hc hO) (hS _ (C.sgC c hc o hO)),
    fun n hn o hO _ => w.mem_eq (C.al_n hn hO) (hS _ (C.sgN n hn o hO)),
    fun r hr o hO _ => w.mem_eq (C.al_r hr hO) (hS _ (C.obj.rword hr hO.lt.1 hO.lt.2))⟩
  · have hN := C.nodes c hc
    have hD : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
    rw [nodeAt_of_ksb w.1]
    refine w.mem_eq (nodeAt_aligned hN hD (by rw [debug_val])) fun hv => ?_
    rcases hv with h | h | ⟨z, hz, ⟨K, k1, k2, -, e⟩ | e | e | ⟨-, e⟩⟩ | ⟨c', hc', o, oo, h88, s1, e1, e⟩
    · exact out_ne_node (hU _ h).1 hc hN hD rfl
    · exact out_ne_node (C.om _ (hW _ h).1) hc hN hD rfl
    · exact node_ne_field hN hD hz (hT z hz) (by omega) e
    · exact node_ne_field hN hD hz (hT z hz) (by simp) e
    · exact node_ne_field hN hD hz (hT z hz) (by simp) e
    · exact node_ne_field hN hD hz (hT z hz) (K := 3328#u64) (by simp) (e.trans (stA_eq z))
    · rw [nodeAt_of_ksb e1] at e
      exact node_ne_node hN (C.nodes c' hc') hD oo (fun _ => by rw [debug_val]; exact Ne.symm h88)
        (congrArg UScalar.val e)
  · have hya := hT y hy
    have hK' := hK.lt
    refine w.mem_eq (C.al_t hy hK) fun hv => ?_
    rcases hv with h | h | ⟨z, hz, ⟨K', k1, k2, -, e⟩ | e | e | ⟨hc, e⟩⟩ | ⟨c, hc, o, oo, -, s1, e1, e⟩
    · exact out_ne_field (hU _ h).1 hy hya hK'.1 rfl
    · exact out_ne_field (C.om _ (hW _ h).1) hy hya hK'.1 rfl
    · exact field_ne hya (hT z hz) hK'.1 (by omega) (fun _ => by unfold LvO at hK; omega) e
    · exact field_ne hya (hT z hz) hK'.1 (by simp) (fun _ => by unfold LvO at hK; intro h'; simp at h'; omega) e
    · exact field_ne hya (hT z hz) hK'.1 (by simp) (fun _ => by unfold LvO at hK; intro h'; simp at h'; omega) e
    · by_cases hK3 : K.val = 3328
      · by_cases hyz : y = z
        · subst hyz; exact hx (And.intro hc hK3)
        · exact field_ne hya (hT z hz) hK'.1 (K2 := 3328#u64) (by simp) (fun h => absurd h hyz)
            (e.trans (stA_eq z))
      · exact field_ne hya (hT z hz) hK'.1 (K2 := 3328#u64) (by simp) (fun _ => by simpa using hK3)
          (e.trans (stA_eq z))
    · rw [nodeAt_of_ksb e1] at e
      exact node_ne_field (C.nodes c hc) oo hy hya hK'.1 e.symm

/-- **A frame whose `STATE` words belong to threads not blocked on reply keeps the threads blocked on reply.** -/
theorem BorK.of_lvS {X : LvX} {s s' : S} (f : LvF st T Cs Rp Scs Nt X s s')
    (hT : ∀ y k, X.t y k → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY) : BorK st T s s' := fun t ht e => by
  by_cases hx : X.t t 3328
  · exact absurd e (hT _ _ hx)
  · rw [stA_eq] at e ⊢
    rw [f.t t ht 3328#u64 (by unfold LvO; simp) (by simpa using hx)]
    exact e

/-- **The `VW` footprint keeps the endpoint / notification state words** (`Ub` words are apart from them,
`UsrW.eps`; VCPU words lie in `Ω`; the rest are TCB and node words). (gen 90: moved here from MdbLiveM, over any
sets.) -/
theorem ep_kept_vw {s0 s s' : S} {Cw : U64 → Prop}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s)
    (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (w : WritesIn st s s' (VW st T Cs Vc Ub (L.ksb s) Cw)) :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  refine ep_kept hb1.blk w fun b _ hb => ?_
  rcases hb with hb | hb | ⟨y, hy, ⟨K, -, k2, -, rfl⟩ | rfl | rfl | ⟨-, rfl⟩⟩ | ⟨c, hc, o, ho, -, s1, e1, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (hv.usr b hb).eps))
  · exact Or.inl (hv.w hb).2.1
  · exact Or.inr (Or.inl ⟨y, hy, K, by omega, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3664#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3672#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3328#u64, by simp, stA_eq y⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s1, e1, rfl⟩))

/-! ## `unbind` and `detach` -/

section vc
variable {A : Type _} {ar : machine.Arch A}

/-- `LvF.ofVW` at a `Cur0 ∧ VcTy` state. -/
theorem LvF.ofVWc {Cw : U64 → Prop} {s0 s s' : S} (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s)
    (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (w : WritesIn st s s' (VW st T Cs Vc Ub (L.ksb s) Cw))
    (hi : L.idleW s' = L.idleW s) : LvF st T Cs Rp Scs Nt (LvX.cw Cw) s s' := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  exact LvF.ofVW (LvC.of_blk hb1.blk) (fun b hb => ⟨(hv.usr b hb).out, (hv.usr b hb).sg⟩) (fun b hb => (hv.w hb).2)
    w hi

/-- **`vcpu::unbind v`, exactly** (Architect ruling of 2026-11-28 20:05Z, item 1): the only liveness word written is
the `STATE` word of `v`'s `RUN_CALLER` (`complete_run`), which was in `TS_RUNNING_VM` (`BorK`). -/
theorem vcpu.unbind.lv (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (v : U64)
    (hvV : v ∈ Vc) :
    vcpu.unbind st ar s a v ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt (LvX.tc (L.mem s (wa v vcpu.RUN_CALLER)) 3328) s s' ∧ BorK st T s s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (vcpu.unbind.vw hA hO hV h hv a v hvV) (vcpu.unbind.ubV hA hO hV h hv a v hvV)) ?_
  rintro ⟨s', a'⟩ ⟨w, F, -⟩
  have f := LvF.ofVWc h hv w F.idle
  refine ⟨f.mono ⟨fun _ _ e => ⟨e.1.1, e.2⟩, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e⟩,
    BorK.of_lvS f fun y k e => ?_⟩
  rw [e.1.2]; exact runnable_ne_reply (Or.inr (Or.inr rfl))

/-- **`vcpu::detach p`, exactly**: `cancel_run` writes no liveness word, the unbind of `p`'s bound VCPU the `STATE`
word of that VCPU's `RUN_CALLER` only (in `TS_RUNNING_VM`: `BorK`). -/
theorem vcpu.detach.lv (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (p : U64)
    (hp : p ∈ T) :
    vcpu.detach st ar s a p ⦃ s' _ =>
      LvF st T Cs Rp Scs Nt (LvX.tc (L.mem s (wa (L.mem s (wa p 3664#u64)) vcpu.RUN_CALLER)) 3328) s s' ∧
        BorK st T s s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (vcpu.detach.vw hA hO hV h hv a p hp) (vcpu.detach.ubV hA hO hV h hv a p hp)) ?_
  rintro ⟨s', a'⟩ ⟨w, F, -, -⟩
  have f := LvF.ofVWc h hv w F.idle
  refine ⟨f.mono ⟨fun _ _ e => ⟨e.1.1, e.2⟩, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e⟩,
    BorK.of_lvS f fun y k e => ?_⟩
  rw [e.1.2]; exact runnable_ne_reply (Or.inr (Or.inr rfl))

/-- **`vcpu::finalise v`** (`unbind`, then the `Arch` flush): `vcpu.unbind.lv` beside QueueVcTyThr's `.ubV`. -/
theorem vcpu.finalise.lv (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (v : U64)
    (hvV : v ∈ Vc) :
    vcpu.finalise st ar s a v ⦃ s' _ =>
      (LvF st T Cs Rp Scs Nt (LvX.tc (L.mem s (wa v vcpu.RUN_CALLER)) 3328) s s' ∧ BorK st T s s') ∧
        UbF st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s s' ∧ DS st T OS Vc s s' ⦄ := by
  unfold vcpu.finalise
  refine WP.spec_bind (WP.spec_and (vcpu.unbind.lv hA hO hV h hv a v hvV) (vcpu.unbind.ubV hA hO hV h hv a v hvV)) ?_
  rintro ⟨s1, a1⟩ F1
  try simp only [WP.uncurry'_pair, uncurry_apply_pair] at F1 ⊢
  refine WP.spec_bind (hA.vcpu_flush_spec a1 v) fun a2 _ => ?_
  exact (WP.spec_ok _).2 F1

end vc

/-! ## The TCB finaliser with a bound VCPU or a run in flight -/

section thr
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

/-- **The final TCB cap's finalisation, its liveness words, a bound VCPU or a run in flight** (module docstring):
the stall, `detach` (`vcpu.detach.lv`), then `finThrRest.lv`; (gen 90) the liveness words of the objects off
`FinE` kept (`LvK`: `detach` writes the `STATE` words of `RUN_CALLER`s in `TS_RUNNING_VM` only, `LvF.ofVWc`) and the
endpoint states monotone (`EpM`). -/
theorem fin_tcb.lvV (hA : P0.ArchTotal ar) {s0 : S} (s : S) (a : A) (p : U64)
    (h : Cur0 st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s0 s) (hv : VcTy st H.tcbs Cs Ω H Sg H.scs Z Vc Ub s)
    (hO : OSOK H.tcbs Ω Sg OS) (hV : VcOK H.tcbs H.scs Z OS Vc Ub) (hp : p ∈ H.tcbs) (hidle : L.idleW s ≠ p)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) :
    objects.finalise_cap_object st ar s a (.Thread p) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.idleW r.2.1 = L.idleW s ∧
        ¬ LiveT st H Cs r.2.1 p ∧ LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s r.2.1 ∧
        EpM st H s r.2.1 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords Ω Sg v := fun v hv' => (hv.obj v hv').1
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have hB := hb1.blk
  have hX := hB.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  rw [fin_thread_split]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (smp.remote_tcb_stall.ub hA h a p)
    (smp.remote_tcb_stall.ds hA hO hV hW h a p)) (smp.remote_tcb_stall.lv hA s a p hB))
    (smp.remote_tcb_stall.blk hA s a p hB)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨⟨⟨F1, -, -⟩, D1⟩, -, g1⟩, -, f1, -⟩
  try simp only [WP.uncurry'_pair, uncurry_apply_pair]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (vcpu.detach.ubV hA hO hV F1.cur (hv.keepZ D1.2) a1 p hp)
    (vcpu.detach.lv hA hO hV F1.cur (hv.keepZ D1.2) a1 p hp)) (vcpu.detach.vw hA hO hV F1.cur (hv.keepZ D1.2) a1 p hp)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨F2, rv2, -⟩, g2, b2⟩, w2⟩
  try simp only [WP.uncurry'_pair, uncurry_apply_pair]
  have F12 := F1.trans F2
  obtain ⟨Ac2, hb2⟩ := F12.cur.bxi
  have G := g1.trans g2
  have Y2 : SymL st H Cs s2 := ⟨Y.dbg.lv hz G fun y k hk => by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.none] at hk,
    Y.yld.lv hX.2.2.yt G (fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.none] at hk)
      (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.none] at hk)⟩
  have V2 : ValidReplies st H s2 := ValidReplies.lv VR hX.2.1 G
    (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.none] at hk)
    (fun r k hk => by simp [LvX.u, LvX.tc, LvX.none] at hk) ((BorK.of_lv g1 fun _ _ h => False.elim h).trans b2)
  -- (gen 90) the stall and `detach`: the `STATE` words of `RUN_CALLER`s in `TS_RUNNING_VM` only
  have G' := g1.trans (LvF.ofVWc F1.cur (hv.keepZ D1.2) w2 F2.idle)
  have hvm : sched.TS_RUNNING_VM ≠ sched.TS_INACTIVE := fun e =>
    not_runnable_inactive (by rw [← e]; exact Or.inr (Or.inr rfl))
  have hC : ∀ y ∈ H.tcbs, ∀ k, (LvX.none.u (LvX.cw (DtCw st s1 p))).t y k → LiveW st H Cs s y := fun y hy k e => by
    rcases e with e | ⟨⟨-, e⟩, -⟩
    · exact (e : False).elim
    · refine Or.inl ⟨hy, Or.inl fun e0 => hvm (e.symm.trans ?_)⟩
      rw [stA_eq] at e0 ⊢
      rw [g1.t y hy 3328#u64 (by unfold LvO; simp) False.elim]
      exact e0
  have K02 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s2 :=
    LvK.ofLvM G' (fun y hy k e => Or.inr (Or.inr (Or.inr (hC y hy k e))))
      (fun _ _ _ e => by rcases e with e | e <;> exact (e : False).elim)
      (fun _ _ _ e => by rcases e with e | e <;> exact (e : False).elim)
      (fun _ _ e => by rcases e with e | e <;> exact (e : False).elim)
  have M02 : EpM st H s s2 := (EpM.ofFoot hB f1).trans (EpM.ofK (ep_kept_vw F1.cur (hv.keepZ D1.2) w2))
  have nX : ∀ q k, (LvX.none.u (LvX.cw (DtCw st s1 p))).t q k → ¬ DtCw st s1 p q → False := fun q k e hx =>
    e.elim False.elim fun e => hx e.1
  refine WP.spec_mono (finThrRest.lv hA s2 a2 p hb2.blk hp (F12.cur.na p hp) (by rw [F12.idle]; exact hidle) rv2 h0
    Y2 V2) ?_
  rintro r ⟨sy, vr, k, i, d, K, M⟩
  refine ⟨sy, vr, k.trans G.ksb, i.trans G.idle, d, K02.trans (K.mono fun q hq => ?_), M02.trans M⟩
  rcases hq with e | e | e | hw
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · refine Or.inr (Or.inr (Or.inl (e.trans ?_)))
    exact G.t p hp 3368#u64 (by unfold LvO; simp) (by simp [LvX.u, LvX.tc, LvX.none])
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases hw with ⟨hq, a | a | a | a⟩ | ⟨hq, a | a | a⟩ | ⟨hq, a⟩
  · by_cases hx : DtCw st s1 p q
    · exact hC q hq 3328 (Or.inr ⟨hx, rfl⟩)
    · refine Or.inl ⟨hq, Or.inl fun e0 => a ?_⟩
      rw [stA_eq] at e0 ⊢
      rw [G'.t q hq 3328#u64 (by unfold LvO; simp) (nX q _ · hx)]
      exact e0
  · exact Or.inl ⟨hq, Or.inr (Or.inl fun e0 => a ((G'.t q hq 3472#u64 (by unfold LvO; simp)
      fun e => e.elim False.elim fun e => absurd e.2 (by simp)).trans e0))⟩
  · exact Or.inl ⟨hq, Or.inr (Or.inr (Or.inl fun e0 => a ((G'.t q hq 3528#u64 (by unfold LvO; simp)
      fun e => e.elim False.elim fun e => absurd e.2 (by simp)).trans e0)))⟩
  · exact Or.inl ⟨hq, Or.inr (Or.inr (Or.inr (DbgIT.lv G' (fun y k hk => by
      rcases hk with hk | ⟨-, rfl⟩
      · exact (hk : False).elim
      · exact ⟨by decide, by decide⟩) a)))⟩
  · exact Or.inr (Or.inl ⟨hq, Or.inl fun e0 => a ((G'.c q hq _ (by unfold LvSO; simp [layout.sc.TCB])
      fun e => e.elim False.elim False.elim).trans e0)⟩)
  · exact Or.inr (Or.inl ⟨hq, Or.inr (Or.inl fun e0 => a ((G'.c q hq _ (by unfold LvSO; simp [layout.sc.REPLY])
      fun e => e.elim False.elim False.elim).trans e0))⟩)
  · exact Or.inr (Or.inl ⟨hq, Or.inr (Or.inr fun e0 => a ((G'.c q hq _
      (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => e.elim False.elim False.elim).trans e0))⟩)
  · exact Or.inr (Or.inr ⟨hq, fun e0 => a ((G'.r q hq _ (by unfold LvRO; simp [layout.reply.TCB])
      fun e => e.elim False.elim False.elim).trans e0)⟩)

/-- **A final TCB cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the thread dead, a bound
VCPU or a run in flight** (Architect ruling of 2026-11-28 20:05Z, item 1: `fin_tcb.live` without `hv0` / `hrv0`; the
cap slots through QueueVcTyThr's `fin_thread.ubV`). -/
theorem fin_tcb.liveV (hA : P0.ArchTotal ar) {s0 : S} (s : S) (a : A) (p : U64)
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hRV : RunVcpuInv st H.tcbs s) (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hp : p ∈ H.tcbs) (hidle : L.idleW s ≠ p)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Thread p) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ⦄ := by
  refine WP.spec_mono (WP.spec_and (WP.spec_and (fin_tcb.lvV hA s a p h hv hOS hV hp hidle Ly.h0 Y VR)
    (fin_thread.ubV hA hOS hV hSA h hRV hv a p true hp (Ne.symm hidle)))
    (fin_thread.siV hA hOS hV h hv a p true hp (Ne.symm hidle) h.bxi.choose_spec.blk.1.choose_spec.choose_spec.idleT))
    ?_
  rintro r ⟨⟨⟨sy, vr, hk, hi, dead, -⟩, c', -, kO, -⟩, si⟩
  refine ⟨sy, vr, Ly.of_ub hk hi (idleSc_of_or hi si c'.bxi.choose_spec.blk.2.1.idle) (UBm.keepO kO), ?_⟩
  rintro (⟨-, hl⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨⟨w, hk⟩, -⟩)
  · exact dead hl
  all_goals rw [show H p = some .tcb from hp] at hk; cases hk

/-- **A VCPU cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout`** (Architect ruling of 2026-11-28 20:05Z,
item 2, the VCPU kind of `finalise_cap`; any finality): `vcpu.finalise.lv`, the cap slots through its `DS`
(`OSKeep`). -/
theorem fin_vcpu.live (hA : P0.ArchTotal ar) {s0 : S} (s : S) (a : A) (v : U64) (fin : Bool)
    (h : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (hvV : v ∈ Vc) (hOS : OSOK H.tcbs H.omega H.frame OS) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Vcpu v) fin ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ⦄ := by
  cases fin
  · unfold objects.finalise_cap_object
    dsimp only
    split
    · rename_i hf; exact absurd hf (by simp)
    · exact (WP.spec_ok _).2 ⟨Y, VR, Ly⟩
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have hX := hb1.blk.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  refine WP.spec_bind (vcpu.finalise.lv hA hOS hV h hv a v hvV) ?_
  rintro ⟨s1, a1⟩ ⟨⟨f, bk⟩, F, D⟩
  try simp only [WP.uncurry'_pair, uncurry_apply_pair]
  refine (WP.spec_ok _).2 ⟨⟨Y.dbg.lv hz f fun y k hk => by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [LvX.tc, LvX.none] at hk,
    Y.yld.lv hX.2.2.yt f (fun y k hk => by rintro rfl; simp [LvX.tc, LvX.none] at hk)
      (fun c k hk => by rintro rfl; simp [LvX.tc, LvX.none] at hk)⟩,
    ValidReplies.lv VR hX.2.1 f (fun c k hk => by rintro rfl; simp [LvX.tc, LvX.none] at hk)
      (fun r k hk => by simp [LvX.tc, LvX.none] at hk) bk,
    Ly.of_ub f.ksb f.idle (f.idleSc hb1.blk.1.choose_spec.choose_spec.idleT (by simp [LvX.tc])) (UBm.keepO D.1)⟩

end thr

end ST
end R
end W7

end

end Fl4ProofsA64.P1
