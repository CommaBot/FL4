/-
P1 (aarch64, gen 112): **`IpcAl` — every TCB's `IPC_BUFFER` word (offset 3512) is `≡ 0 mod 1024`** (Architect ruling
of 2026-11-29 10:27Z, item 1), MdbLiveC's `SysL` field `ipc`. The only writers of the word are `install_buffer`
(tcb.rs, behind `check_valid_ipc_buffer`: `0` or 1024-aligned) and boot; retype creates TCBs with the word `0`
(the TCB creation writes registers, the domain, the name and the debug links, not 3512).

* **`IpcAl st H s`**, **`IbK st T s s'`** (every TCB's word kept), `IbK.refl` / `.trans`, **`IpcAl.keep`**,
  **`IbK.of_w`** (a write set missing every `IPC_BUFFER` word).
* **Word classes off the `IPC_BUFFER` words**: `ib_out` (a word outside the objects), **`ib_not_kw8`** (QueueFoot8's
  `K8.KW`, which leaves 3512 out since gen 111, and the debug-list words), **`ib_not_vw`** (QueueVsWs's exact VCPU-walk
  words `VW`), **`ib_not_cw`** (cap-slot words `W7.CapW T Ω Sg`: QueueSlotTyDec's `capw_ne_hi`), **`ib_not_os`** (`OS`
  slot words), `ib_not_ks` (state-block words, `SgOK.ksΩ`).
* **The Zombie loop's steps keep every `IPC_BUFFER` word**: the walks (`smp.remote_tcb_stall.vw`, `vcpu.detach.vw`,
  `vcpu.unbind.vw`) and QueueFoot8's `K8` finaliser footprints give **`fin_thread.ib`**, **`fin_vcpu.ib`**,
  **`finL.ib`** (`K8.fin_endpoint.blk`, `K8.fin_ntfn.blk`, `K8.fin_reply.blk`), **`fin_sc.ib`** (`K8.fin_sc.blk`),
  **`cdt.delete_one.ib`** / **`finalise_cap.irq_ib`**, **`finIB`** (every `ZS` cap, QueueVsKeep's `finFW` case split);
  `cdt.empty_slot.ib`, `sched.preemption_point.ib`; **`LoopME.ipcM`** adds `IpcAl` to a `LoopME` field whose invariant
  gives `MdbS` (the swap's write set, MdbVUZ's `ubF`); the VSpace finalisers (`FinKT`) write `VsR` words, `Ω` words by
  `VrOK.om`.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbEptS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Ω Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

/-! ## The fact -/

/-- **Every TCB's `IPC_BUFFER` word (offset 3512) is 1024-aligned** (module docstring). -/
def IpcAl (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) : Prop :=
  ∀ t ∈ H.tcbs, (L.mem s (ibWordA t)).val % 1024 = 0

/-- **Every `IPC_BUFFER` word of `T` kept.** -/
def IbK (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (s s' : S) : Prop :=
  ∀ y ∈ T, L.mem s' (ibWordA y) = L.mem s (ibWordA y)

theorem IbK.refl (s : S) : IbK st T s s := fun _ _ => rfl

theorem IbK.trans {s1 s2 s3 : S} (h1 : IbK st T s1 s2) (h2 : IbK st T s2 s3) : IbK st T s1 s3 :=
  fun y hy => (h2 y hy).trans (h1 y hy)

theorem IpcAl.keep {s s' : S} (h : IpcAl st H s) (k : IbK st H.tcbs s s') : IpcAl st H s' :=
  fun t ht => by rw [k t ht]; exact h t ht

theorem ibWordA_eq (t : U64) : ibWordA t = wa t 3512#u64 := rfl

/-- A write set missing every `IPC_BUFFER` word of `T` keeps them. -/
theorem IbK.of_w {s s' : S} {F : U64 → Prop} (hT : TcbPlaced T) (w : WritesIn st s s' F)
    (hF : ∀ y ∈ T, ¬ F (ibWordA y)) : IbK st T s s' :=
  fun y hy => w.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) (hF y hy)

/-! ## Word classes off the `IPC_BUFFER` words -/

section cls
variable {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

theorem ib_out {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) {y a : U64} (hy : y ∈ T)
    (ha : OutsideObjs st T Cs s a) : ibWordA y ≠ a := fun e =>
  out_ne_field ha hy (q.tcbs y hy) (K := 3512#u64) (by simp) (congrArg UScalar.val e)

theorem ib_ne_fld {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) {y y' K : U64} (hy : y ∈ T) (hy' : y' ∈ T)
    (hK : K.val < 4096) (hne : K.val ≠ 3512) : ibWordA y ≠ wa y' K :=
  field_ne (q.tcbs y hy) (q.tcbs y' hy') (K1 := 3512#u64) (by simp) hK (fun _ h => hne (by simpa using h.symm))

theorem ib_ne_node {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) {y c o : U64} (hy : y ∈ T) (hc : c ∈ Cs)
    (ho : o.val < 4288) : ibWordA y ≠ L.nodeAt s c o := fun e =>
  node_ne_field (q.nodes c hc) ho hy (q.tcbs y hy) (K := 3512#u64) (by simp) e.symm

/-- **No `K8` footprint word or debug-list word is an `IPC_BUFFER` word** (`K8.KW` leaves 3512 out). -/
theorem ib_not_kw8 {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hsc : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → b ∈ Ω) (hsub : ∀ b ∈ Sg, b ∈ Ω) {Es : Set U64} (hE : ∀ e ∈ Es, H e = some .ep ∨ H e = some .ntfn) {y : U64}
    (hy : y ∈ T) : ¬ (K8.KW st T Cs Sg Scs Z Es s (ibWordA y) ∨ DbgW st T Cs s (ibWordA y)) := by
  have hal : Aligned (ibWordA y) := field_aligned (q.tcbs y hy) (by simp) (by simp)
  rintro ((⟨y', hy', K, -, k2, -, ⟨-, -, -, k5⟩, e⟩ | ⟨c, hc, o, ho, -, e⟩ | hm | ⟨c, hc, hin⟩ | ⟨e', he', hb⟩) |
    (⟨y', hy', e | e⟩ | ⟨c, hc, e⟩))
  · exact ib_ne_fld q hy hy' k2 k5 e
  · exact ib_ne_node q hy hc ho e
  · exact ib_out q hy (q.omega _ (hsub _ hm)) rfl
  · exact ib_out q hy (q.omega _ (hsc c hc _ hal hin)) rfl
  · obtain ⟨E, EQ, w1, -, -, -, -, ty⟩ := q.eps
    have heE : e' ∈ E := (ty.2.2.1 e').2 (hE e' he')
    obtain ⟨hE', hEN, -⟩ := w1 e' heE
    obtain ⟨o1, o2⟩ := ep_out hE' hEN
    rcases hb with e | e
    · exact ib_out q hy o1 e
    · exact ib_out q hy o2 e
  · exact ib_ne_fld q hy hy' (K := 3576#u64) (by simp) (by simp) e
  · exact ib_ne_fld q hy hy' (K := 3584#u64) (by simp) (by simp) e
  · exact ib_ne_node q hy hc (by rw [debug_val]; omega) e

/-- (gen 120) `ib_not_blk` at a `BlkOKX` state (its proof, moved). -/
theorem ib_not_blkX {Xq : Set U64} {s : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) {y : U64} (hy : y ∈ T) :
    ¬ (K8.KW st T Cs Sg Scs Z (EH H) s (ibWordA y) ∨ DbgW st T Cs s (ibWordA y)) := by
  obtain ⟨⟨Q0, R0, h0⟩, -, hX, -, hSg⟩ := h
  exact ib_not_kw8 h0 hX.1.scW hSg.sub (fun _ he => he) hy

/-- `ib_not_kw8` at a `BlkOK` state with the heap's endpoints. -/
theorem ib_not_blk {s : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) {y : U64} (hy : y ∈ T) :
    ¬ (K8.KW st T Cs Sg Scs Z (EH H) s (ibWordA y) ∨ DbgW st T Cs s (ibWordA y)) :=
  ib_not_blkX h hy

/-- (gen 120) `IbK.of_footD` from a `BlkOKX` state (its proof, moved). -/
theorem IbK.of_footDX {Xq : Set U64} {s s' : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s)
    (f : K8.FootD st T Cs Sg Scs Z (EH H) s s') : IbK st T s s' :=
  IbK.of_w h.1.choose_spec.choose_spec.tcbs f fun _ hy => ib_not_blkX h hy

/-- A `K8.FootD` step from a `BlkOK` state keeps every `IPC_BUFFER` word. -/
theorem IbK.of_footD {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (f : K8.FootD st T Cs Sg Scs Z (EH H) s s') : IbK st T s s' :=
  IbK.of_footDX h f

/-- A state-block word (below the nodes, aligned) is no `IPC_BUFFER` word. -/
theorem ib_not_ks {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) (hSg : SgOK st Ω Sg s) {y o : U64} (hy : y ∈ T)
    (ho : o.val < 223488) (h8 : o.val % 8 = 0) : ibWordA y ≠ wa (L.ksb s) o :=
  ib_out q hy (q.omega _ (hSg.ksΩ o ho h8))

/-- **No cap-slot word is an `IPC_BUFFER` word** (TCB slots lie below offset 224). -/
theorem ib_not_cw {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) {y : U64} (hy : y ∈ T) :
    ¬ W7.CapW T Ω Sg (ibWordA y) := fun h =>
  W7.R.ST.capw_ne_hi q h hy (K := 3512#u64) (by simp) (by simp) rfl

/-- **No `OS` slot word is an `IPC_BUFFER` word** (an aligned `OS` slot word is a cap-slot word). -/
theorem ib_not_os {OS : Set U64} {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R) (hO : W7.R.ST.OSOK T Ω Sg OS) {y : U64}
    (hy : y ∈ T) : ¬ W7.CapW T {b | W7.R.ST.InOS OS b} ∅ (ibWordA y) := by
  rintro (⟨t, ht, K, hK, e⟩ | ⟨⟨z, hz, h1, h2⟩, -⟩)
  · exact ib_ne_fld q hy ht (by omega) (by omega) e
  have hal : Aligned (ibWordA y) := field_aligned (q.tcbs y hy) (by simp) (by simp)
  have hf := hO.fit z hz
  have hay := hO.al0 hz
  unfold Aligned at hal hay
  have hkv : (⟨BitVec.ofNat 64 ((ibWordA y).val - z.val)⟩ : U64).val = (ibWordA y).val - z.val := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have e : ibWordA y = wa z ⟨BitVec.ofNat 64 ((ibWordA y).val - z.val)⟩ := by
    apply UScalar.eq_of_val_eq
    rw [W7.R.ST.wv hf (by rw [hkv]; omega), hkv]; omega
  exact ib_not_cw q hy (e ▸ hO.cw hz (by rw [hkv]; omega) (by rw [hkv]; omega))

/-- **No exact VCPU-walk word is an `IPC_BUFFER` word.** -/
theorem ib_not_vw {Vc Ub : Set U64} {s : S} (q : SchedQueuesInvX st T Cs Ω H X s Q R)
    (hU : ∀ b ∈ Ub, OutsideObjs st T Cs s b) (hW : ∀ b, W7.R.ST.VcW Vc b → b ∈ Ω) {Cw : U64 → Prop} {y : U64}
    (hy : y ∈ T) : ¬ W7.R.ST.VW st T Cs Vc Ub (L.ksb s) Cw (ibWordA y) := by
  rintro (h | h | ⟨y', hy', ⟨K, -, k2, -, e⟩ | e | e | ⟨-, e⟩⟩ | ⟨c, hc, o, ho, -, s1, e1, e⟩)
  · exact ib_out q hy (hU _ h) rfl
  · exact ib_out q hy (q.omega _ (hW _ h)) rfl
  · exact ib_ne_fld q hy hy' (by omega) (by omega) e
  · exact ib_ne_fld q hy hy' (K := 3664#u64) (by simp) (by simp) e
  · exact ib_ne_fld q hy hy' (K := 3672#u64) (by simp) (by simp) e
  · exact ib_ne_fld q hy hy' (K := 3328#u64) (by simp) (by simp) (e.trans (stA_eq y'))
  · rw [nodeAt_of_ksb e1] at e
    exact ib_ne_node q hy hc ho e

end cls

namespace W7
namespace R
namespace ST

variable {A : Type _} {ar : machine.Arch A}
variable {OS Vc Ub D : Set U64}

/-! ## The finalisers -/

/-- A `VW` step from a `Cur0 ∧ VcTy` state keeps every `IPC_BUFFER` word. -/
theorem IbK.of_vw {s0 s s' : S} (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s)
    (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) {Cw : U64 → Prop}
    (w : WritesIn st s s' (VW st T Cs Vc Ub (L.ksb s) Cw)) : IbK st T s s' := by
  obtain ⟨_, _, _, q⟩ := Cur0.q h
  exact IbK.of_w q.tcbs w fun y hy => ib_not_vw q (fun b hb => (hv.usr b hb).out) (fun b hb => (hv.w hb).2.1) hy

set_option maxHeartbeats 2000000 in
/-- **The thread finaliser keeps every `IPC_BUFFER` word** (QueueVsWs's `fin_thread.fw` walk with the exact `VW`
words of the stall and `detach`, and `K8.finThrRest.blk`'s `K8.FootD`). -/
theorem fin_thread.ib (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (p : U64)
    (fin : Bool) (hp : p ∈ T) (hid : p ≠ L.idleW s) :
    objects.finalise_cap_object st ar s a (.Thread p) fin ⦃ r => IbK st T s r.2.1 ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords Ω Sg v := fun v hv' => (hv.obj v hv').1
  cases fin
  · unfold objects.finalise_cap_object
    dsimp only
    split
    · rename_i hf; exact absurd hf (by simp)
    · exact (WP.spec_ok _).2 (IbK.refl _)
  rw [fin_thread_split]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (smp.remote_tcb_stall.ub hA h a p)
    (smp.remote_tcb_stall.ds hA hO hV hW h a p)) (smp.remote_tcb_stall.vw (Vc := Vc) (Ub := Ub) hA h a p)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨⟨F1, -, -⟩, D1⟩, K1⟩
  try simp only [WP.uncurry'_pair, uncurry_apply_pair]
  have hv1 := hv.keepZ D1.2
  refine WP.spec_bind (WP.spec_and (vcpu.detach.ubV hA hO hV F1.cur hv1 a1 p hp)
    (vcpu.detach.vw hA hO hV F1.cur hv1 a1 p hp)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨F2, rv2, D2⟩, K2⟩
  try simp only [WP.uncurry'_pair, uncurry_apply_pair]
  have F12 := F1.trans F2
  obtain ⟨Ac2, hb2⟩ := F12.cur.bxi
  have hna : L.actionW s2 ≠ p := F12.cur.na p hp
  have hidle : L.idleW s2 ≠ p := by rw [F12.idle]; exact Ne.symm hid
  refine WP.spec_mono (K8.finThrRest.blk hA s2 a2 p hb2.blk hp hna hidle rv2) ?_
  rintro ⟨r1, s3, a3⟩ ⟨-, f8⟩
  exact ((IbK.of_vw h hv K1).trans (IbK.of_vw F1.cur hv1 K2)).trans (IbK.of_footD hb2.blk f8)

/-- `vcpu::finalise` keeps every `IPC_BUFFER` word (`vcpu.unbind.vw`). -/
theorem vcpu.finalise.ib (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (v : U64)
    (hvV : v ∈ Vc) :
    vcpu.finalise st ar s a v ⦃ s' _ => IbK st T s s' ⦄ := by
  unfold vcpu.finalise
  refine WP.spec_bind (vcpu.unbind.vw hP hO hV h hv a v hvV) ?_
  rintro ⟨s1, a1⟩ K1
  try simp only [WP.uncurry'_pair, uncurry_apply_pair] at K1 ⊢
  refine WP.spec_bind (hP.vcpu_flush_spec a1 v) fun a2 _ => ?_
  exact (WP.spec_ok _).2 (IbK.of_vw h hv K1)

/-- **The VCPU finaliser keeps every `IPC_BUFFER` word** (QueueVsWs's `fin_vcpu.fw` text). -/
theorem fin_vcpu.ib (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A) (v : U64)
    (fin : Bool) (hvV : v ∈ Vc) :
    objects.finalise_cap_object st ar s a (.Vcpu v) fin ⦃ r => IbK st T s r.2.1 ⦄ := by
  cases fin
  · unfold objects.finalise_cap_object
    dsimp only
    split
    · rename_i hf; exact absurd hf (by simp)
    · exact (WP.spec_ok _).2 (IbK.refl _)
  · unfold objects.finalise_cap_object
    dsimp only
    split
    · refine WP.spec_bind (vcpu.finalise.ib hP hO hV h hv a v hvV) ?_
      rintro ⟨s1, a1⟩ K1
      try simp only [WP.uncurry'_pair, uncurry_apply_pair] at K1 ⊢
      exact (WP.spec_ok _).2 K1
    · rename_i hf; exact absurd rfl hf

section leaf

set_option maxHeartbeats 2000000 in
/-- **A leaf cap's finalisation keeps every `IPC_BUFFER` word** (QueueVsWs's `finL.fw` over the `K8` lemmas). -/
theorem finL.ib (hP : P0.ArchTotal ar) {s0 s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c) (hk : ZL c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r => IbK st T s r.2.1 ⦄ := by
  rcases hk with ht | he
  · rw [finalise_cap.triv ar s a ht fin]; exact (WP.spec_ok _).2 (IbK.refl _)
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hT := hb.blk.1.choose_spec.choose_spec.tcbs
  rcases he with ⟨ep, b0, b1, b2, b3, b4, rfl⟩ | ⟨n, b0, b1, b2, rfl⟩ | ⟨p, g, rfl⟩
  · have hH : H ep = some .ep := hty.1.1.1 ep b0 b1 b2 b3 b4 rfl
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (K8.fin_endpoint.blk (ar := ar) s a ep b0 b1 b2 b3 b4 fin hb.blk hH) fun r hr =>
      IbK.of_w hT hr.2.2.2 fun y hy hk => ib_not_blk hb.blk hy (Or.inl (K8.KW.mono hk fun e he => by
        rw [Set.mem_singleton_iff.1 he]; exact Or.inl hH))
  · obtain ⟨hn, hH⟩ := hty.1.1.2.1 n b0 b1 b2 rfl
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (K8.fin_ntfn.blk (ar := ar) s a n b0 b1 b2 fin hb.blk hn hH) fun r hr =>
      IbK.of_w hT hr.2.2.2 fun y hy hk => ib_not_blk hb.blk hy (Or.inl (K8.KW.mono hk fun e he => by
        rw [Set.mem_singleton_iff.1 he]; exact Or.inr hH))
  · have hp : p ∈ Rp := hty.1.1.2.2 p g rfl
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (K8.fin_reply.blk (ar := ar) hP s a p g fin hb.blk hp h.1.1.2) fun r hr =>
      IbK.of_footD hb.blk hr.2.2

/-- **An SC cap's finalisation keeps every `IPC_BUFFER` word** (at an `ScPlAt` state; QueueVsWs's `fin_sc.fw` over
`K8.fin_sc.blk`). -/
theorem fin_sc.ib (hP : P0.ArchTotal ar) {s0 s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {x : U64}
    (a : A) (fin : Bool) (hk : ScPlAt st Scs x s) {p b : U64}
    (hc : obj.Slot.cap st x s = ok (.SchedContext p b)) :
    objects.finalise_cap st ar s a (.SchedContext p b) fin false ⦃ r => IbK st T s r.2.1 ⦄ := by
  obtain ⟨-, hpl⟩ := hk _ hc
  obtain ⟨hpS, hp0, hid⟩ := hpl.2 p b rfl
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := fun h0 =>
    h.1.1.1.na _ (hb.2.2.1.2.2.yt.1 p hpS h0)
  rw [fin_cap_eq_obj (by simp)]
  refine WP.spec_mono (K8.fin_sc.blk (ar := ar) hP s a p b fin hb.blk hpS hp0 hna hid) ?_
  rintro r ⟨_, _, _, f⟩
  exact IbK.of_w hb.blk.1.choose_spec.choose_spec.tcbs f fun y hy hk =>
    ib_not_blk hb.blk hy (Or.inl (K8.KW.mono hk (Set.empty_subset _)))

/-- **`empty_slot` of a slot of `OS` with a `ClOK` cleanup keeps every `IPC_BUFFER` word** (QueueVsKeep's
`cdt.empty_slot.fw`: `OS` slot words and an IRQ state word). -/
theorem cdt.empty_slot.ib (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    {s0 s : S} {a : A} {x : U64} {cl : capability.Cap} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hx : x ∈ OS) (hcl : ClOK cl) : cdt.empty_slot st ar s a x cl ⦃ r => IbK st T s r.1 ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  have hSg := hb.blk.2.2.2.2
  refine WP.spec_mono (cdt.empty_slot.fw hP hO h hx hcl) fun r w => IbK.of_w q.tcbs w fun y hy hf => ?_
  rcases hf with hc | ⟨irq, hi, o, ho, e⟩
  · exact ib_not_os q hO hy hc
  · exact ib_not_ks q hSg hy (by omega) (by omega) e

set_option maxHeartbeats 4000000 in
/-- **`delete_one` of an IRQ-node slot holding a notification or `Null`** keeps every `IPC_BUFFER` word
(QueueVsKeep's `cdt.delete_one.fw` walk). -/
theorem cdt.delete_one.ib (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS)
    (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S} {a : A}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {isl : U64} (hisl : isl ∈ OS)
    (hN : ∀ c, obj.Slot.cap st isl s = ok c → IrqNt c) :
    cdt.delete_one st ar s a isl ⦃ r => IbK st T s r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.delete_one
  obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st isl s hS)
  rw [hc, bind_ok]
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 c) fun bn _ => ?_
  split
  · exact (WP.spec_ok _).2 (IbK.refl _)
  refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s isl c hS) fun fin _ => ?_
  have hl : ZL c := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨n, b0, b1, b2, rfl⟩))
    · exact zl_null
  have hnI : ∀ i, c ≠ .IrqHandler i := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl <;> intro i e <;> cases e
  rw [← fc_eq_fco ar s a fin hnI]
  refine WP.spec_bind (WP.spec_and (finL hP hO hA hV h hisl hc hl a fin) (finL.ib hP h hisl hc hl a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨e2, h2, k2⟩, w2⟩
  try simp only at e2 h2 k2 w2
  try dsimp only
  exact WP.spec_mono (cdt.empty_slot.ib hP hO h2 hisl (Or.inl rfl)) fun r w3 => w2.trans w3

set_option maxHeartbeats 2000000 in
/-- **A final IrqHandler cap's `finalise_cap`** keeps every `IPC_BUFFER` word (QueueVsKeep's `irq_fw` text). -/
theorem finalise_cap.irq_ib (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS)
    (hV : VcOK T Scs Z OS Vc Ub) {s0 s : S} {a : A}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) {irq kb' : U64} (hIO : irqSlotA kb' irq ∈ OS)
    (hN : ∀ c, obj.Slot.cap st (irqSlotA kb' irq) s = ok c → IrqNt c) (hk : L.ksb s = kb') :
    objects.finalise_cap st ar s a (.IrqHandler irq) true false ⦃ r => IbK st T s r.2.1 ⦄ := by
  unfold objects.finalise_cap
  simp only [↓reduceIte]
  unfold interrupt.deleting_irq_handler
  refine WP.spec_bind (Pₘ := fun r : S × A => IbK st T s r.1) ?_ ?_
  · refine WP.spec_bind (interrupt.irq_slot.val s irq) fun isl e => ?_
    subst e
    rw [hk]
    exact cdt.delete_one.ib hP hO hA hV h hIO hN
  · rintro ⟨s2, a2⟩ h2
    first
    | (simp only [objects.finalise_cap_object, ↓reduceIte, WP.spec_ok]; exact h2)
    | (simp only [objects.finalise_cap_object, ↓reduceIte]; exact (WP.spec_ok _).2 h2)
    | (simp [objects.finalise_cap_object, WP.spec_ok]; exact h2)

set_option maxHeartbeats 4000000 in
/-- **Every `ZS` cap's finalisation keeps every `IPC_BUFFER` word** (QueueVsKeep's `finFW` case split). -/
theorem finIB (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    {s0 s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (hc : obj.Slot.cap st x s = ok c) (hX : ZS Vc D Scs (L.idleW s) (L.mem s (scA (L.idleW s))) c) (a : A)
    (fin : Bool) : objects.finalise_cap st ar s a c fin false ⦃ r => IbK st T s r.2.1 ⦄ := by
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  rcases hX with ((hl | ⟨p, r, g, b, rfl, -⟩ | ⟨p, t, n, rfl, -⟩) | ⟨p, rfl, hid, -⟩ | ⟨v, rfl, hvV⟩) |
    ⟨p, b, rfl, hp, hp0, hpI⟩ | ⟨irq, rfl⟩
  · exact finL.ib hP h hx hc hl a fin
  · exact WP.spec_mono (fin_cnode.z ar s a p r g b fin) fun r hr => by rw [hr.1]; exact IbK.refl _
  · rw [fin_zombie.z]; exact (WP.spec_ok _).2 (IbK.refl _)
  · have hp : p ∈ T := hty.1.2.2.2.2.2 p rfl
    rw [fin_cap_eq_obj (by simp)]
    exact fin_thread.ib hP hO hV h.1.1.1 h.2 a p fin hp hid
  · rw [fin_cap_eq_obj (by simp)]
    exact fin_vcpu.ib hP hO hV h.1.1.1 h.2 a v fin hvV
  · exact fin_sc.ib hP h a fin (scpl_of h hc hp hp0 hpI rfl) hc
  · have hi : irq.val < 5376 := hty.1.2.1 irq rfl
    cases fin
    · rw [finalise_cap.nonfin ar s a (irqH_nonfin irq), WP.spec_ok]; exact IbK.refl _
    · exact finalise_cap.irq_ib hP hO hA hV h (hIO.1 irq hi) (hN irq hi) h.ksb

set_option maxHeartbeats 2000000 in
/-- **The preemption point keeps every `IPC_BUFFER` word** (its `PPW` words: `WORK_UNITS` and two node words). -/
theorem sched.preemption_point.ib (hP : P0.ArchTotal ar) {s0 s : S} {a : A}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) :
    sched.preemption_point st ar s a ⦃ r => IbK st T s r.2.1 ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  have hSg := hb.blk.2.2.2.2
  refine WP.spec_mono (sched.preemption_point.pp (Ac := Ac') hP s a hb.blk) ?_
  rintro r ⟨-, w⟩
  refine IbK.of_w q.tcbs w fun y hy hp => ?_
  rcases hp with e | e | e
  · exact ib_not_ks q hSg hy (o := layout.ks.WORK_UNITS) (by simp [layout.ks.WORK_UNITS])
      (by simp [layout.ks.WORK_UNITS]) e
  · unfold LawfulStore.nodeA at e
    exact ib_ne_node q hy q.cur (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) e
  · unfold LawfulStore.nodeA at e
    exact ib_ne_node q hy q.cur (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) e

end leaf

/-! ## The deletion loop -/

section fld
variable {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **`IpcAl` added to a `LoopME` field whose invariant gives `MdbS`** (module docstring). -/
theorem LoopME.ipcM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hIO : IrqOK OS D (L.ksb s0))
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em (fun s => M s ∧ IpcAl st H s) where
  fin s a x c f hC m hx hc hX hf := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    have G : objects.finalise_cap st ar s a c f false ⦃ r => IbK st H.tcbs s r.2.1 ⦄ := by
      rcases hX.1 with ⟨hz, -⟩ | hk'
      · exact finIB hP hO hA hV hC hIO hX.2.2 hx hc hz a f
      · refine WP.spec_mono (hK s a c f hX.2.1 hC.ksb hk') fun r ⟨_, w, _⟩ =>
          IbK.of_w q.tcbs w fun y hy hw => ib_out q hy (q.omega _ (hR.om _ hw)) rfl
    exact WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf) G)
      fun _ ⟨⟨m1, z1, e1⟩, k⟩ => ⟨⟨m1, m.2.keep k⟩, z1, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    exact WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz) (WP.spec_mono (W7.obj.Slot.set_cap.capw (hO.slot x hx))
      fun s' w => m.2.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy))
  setd s x p t n hC m hx hp hz he hn := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    exact WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn)
      (WP.spec_mono (W7.obj.Slot.set_cap.capw (hO.slot x hx))
        fun s' w => m.2.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy))
  swap s p y hC m hp hy hne hz := by
    obtain ⟨Ac', hb⟩ := hC.1.parts
    have q := hb.1.choose_spec.choose_spec
    exact WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
      (WP.spec_mono (cdt.cap_swap_for_delete.ubF hO (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy))
        fun s' ⟨w, _⟩ => m.2.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy))
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1) (sched.preemption_point.ib hP hC))
    fun r ⟨h1, k⟩ => ⟨h1, m.2.keep k⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.ib hP hO hC hx hcl)) fun r ⟨h1, k⟩ => ⟨h1, m.2.keep k⟩

end fld

end ST
end R
end W7

end

end Fl4ProofsA64.P1
