/-
# P2 (localvm, line P2-LVM gen 7): `ReadOnce` of the VCPU state invocations, the walk and the 0-[W] top

`P2/LvmInvOnce.lean` (gen 6) has the two racy sites (`once_decWR`: `X86VCPUWriteRegisters`' buffer loop;
`once_vpostE`: the error reply's buffer word). Here the `OnceTree` walk around them and the local path:

* the decode onward (at the post-prefix state `s1`, on `VinvCtx`, `P2/AccessLvmInvA.lean`):
  - `vinvK`: the continuation after `vcpu.decode` (`vinvPost`, `finish`); `vinv_finG` / `vinv_kG`: its run is the run
    on the user-free guard `guard st R0 (¬ User)` from a frame state (`VinvCtx.post` / `fin`), for a non-`Sys` result;
  - **`vinv_decOnce`**: `Once` of the decode onward: `X86VCPUWriteRegisters` with `length ≥ 15` by `once_decWR`
    (continuation by `VinvCtx.sre` / `pok`); a decode error by `vcpu.decode.guardE` on the user-free guard, then
    `once_vpostE` (`Sys`) or the guarded continuation; a successful decode by `vcpu.decode.guardN` on the guard that
    also writes the receive buffer (`once_gstepW`), then the guarded continuation;
* the walk from the root (`R.vinvBodyG` → `R.vinvTailG`), each step on `guard st (VexitRSU s) (· ∉ K.user)` by the
  guard lemmas of `vinv_head_tr` / `vinv_accG`, as `InvCMOnce.invCM_entOnce`: **`vinv_tailOnce`**, **`vinv_entOnce`**
  (`Once` at the entry for every run; `VinvCtx` from `vinv_ctx` at the two guards);
* **`vinv_hro`**: `ReadOnce` of `R.vinvBodyG` at `Pre = VexitEnt ∧ VinvPEntR`: a declined run by `once_of_guardU`
  (`vinv_dec_ownU` + `interp_agree`); an accepted run by `SlOnceL.once_agree` (`vinv_acc_own`) and `vinv_entOnce`;
* **`vinv_localPathG3`**: `vinv_localPathR` with `hro := vinv_hro`: the VCPU state invocations as an
  `E2E.LocalPath` under `ownV`, no [W] premise.

Premises of `vinv_localPathG3`: `hA`, `hK` [J], `hU` [J], `hm` [P], `hEU` [J], `hlk` [P] (as `vinv_localPathR`), and
**[J] `hVU : VcpuNU K`** (no VCPU word is a user word; existing shape, as `venter_localPathG3` / `vexit_localPathPG2`),
needed because the walk reads the VCPU's words on the user-free read set. No other new premise.
-/
import Fl4Proofs.P2.LvmInvOnce
import Fl4Proofs.P2.AccessLvmInvD
import Fl4Proofs.P2.SlOnceL
import Fl4Proofs.P2.IoOnce
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1 Fl4Proofs.P0.Consts
open Fl4Proofs.P2.E2E (Once)

section dec
open Classical
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A} {Rd User : U64 → Prop}

/-- The tree after `vcpu.decode` in `R.vinvTailG`: `vinvPost`, then `finish`. -/
noncomputable def vinvK (ct : obj.Tcb) (number : I64) (r1 : core.result.Result Unit error.Exc) : SProg Bool :=
  (R.vinvPost ct number r1).sbind fun _ => R.localvm.finish.sbind fun _ => SProg.ret true

theorem vinvK_nz (ct : obj.Tcb) (number : I64) (r1 : core.result.Result Unit error.Exc) :
    NoZero (vinvK ct number r1) :=
  NoZero.sbind (R.vinvPost_nz _ _ _) fun _ => NoZero.sbind R.localvm.finish_nz fun _ => trivial

/-- **`finish` from a frame state where the invoker is `RUNNING`, guarded** (`VinvCtx.fin`). -/
theorem vinv_finG {R0 W0 Bu : U64 → Prop} {s s1 : S} {a1 : A} {lbl v buf : U64}
    (C : VinvCtx ar (guard st R0 W0) st R0 W0 s s1 a1 lbl v buf Bu) {s3 : S} {a3 : A} {r : Bool × S × A}
    (hI3 : VinvI st s1 v (L.curW s) Bu s3) (hrun : L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING)
    (h : interp st ar (R.localvm.finish.sbind fun _ => SProg.ret true) s3 a3 = ok r) :
    interp (guard st R0 W0) ar (R.localvm.finish.sbind fun _ => SProg.ret true) s3 a3 = ok r := by
  rw [interp_sbind, R.localvm.finish_eq] at h ⊢
  rw [C.fin s3 a3 hI3 hrun]
  simp only [interp_ret'] at h ⊢
  exact h

/-- **The continuation after a non-`Sys` decode result, guarded** (`VinvCtx.post`, then `vinv_finG`). -/
theorem vinv_kG {R0 W0 Bu : U64 → Prop} {s s1 : S} {a1 : A} {lbl v buf : U64} {number : I64}
    (C : VinvCtx ar (guard st R0 W0) st R0 W0 s s1 a1 lbl v buf Bu) {r1 : core.result.Result Unit error.Exc}
    {s2 : S} {a2 : A} {r : Bool × S × A} (hI2 : VinvI st s1 v (L.curW s) Bu s2)
    (hns : ∀ e, r1 ≠ .Err (.Sys e))
    (hrun : ∀ s3 a3, PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) →
      L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING)
    (h : interp st ar (vinvK (L.curW s) number r1) s2 a2 = ok r) :
    interp (guard st R0 W0) ar (vinvK (L.curW s) number r1) s2 a2 = ok r := by
  unfold vinvK at h ⊢
  rw [interp_sbind, R.vinvPost_eq] at h ⊢
  obtain ⟨x, hx, h⟩ := bind_eq_ok' h
  obtain ⟨⟨s3, a3⟩, h1, rfl⟩ := bind_shape hx
  rw [C.post s2 a2 number r1 hI2 (fun e he => absurd he (hns e)), h1]
  simp only [bind_tc_ok, bind_ok] at h ⊢
  exact vinv_finG C (C.pfr _ _ _ _ _ _ hI2 h1) (hrun s3 a3 h1) h

set_option maxHeartbeats 4000000 in
/-- **`Once` of the decode onward** (module docstring), at the post-prefix state `s1` with the work's context on the
user-free guard (`C`) and the decode's `DecH0` on the guard that also writes the receive buffer `Bu` (`H'`). -/
theorem vinv_decOnce {R0 Bu : U64 → Prop} (hR0 : ∀ q, R0 q → Rd q ∧ ¬ User q)
    {s s1 : S} {a1 : A} {lbl v buf len : U64} {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    {number : I64}
    (C : VinvCtx ar (guard st R0 (fun q => ¬ User q)) st R0 (fun q => ¬ User q) s s1 a1 lbl v buf Bu)
    (H' : DecH0 (guard st R0 (fun q => ¬ User q ∨ Bu q)) st R0 (fun q => ¬ User q ∨ Bu q) s1 v buf
      (VinvD v (L.curW s) Bu))
    (hlb : localvm.is_vcpu_state_label lbl = ok true) {r' : Bool × S × A}
    (h : interp st ar ((R.vcpu.decode lbl len v call buf ex).sbind (vinvK (L.curW s) number)) s1 a1 = ok r')
    (Wd : Set U64) :
    Once st ar Rd User Wd ∅ ((R.vcpu.decode lbl len v call buf ex).sbind (vinvK (L.curW s) number)) s1 a1 := by
  have hNU : ∀ q, ¬ User q → ¬ User q := fun _ h => h
  have kO : ∀ r1 s2 a2, VinvI st s1 v (L.curW s) Bu s2 → (∀ e, r1 ≠ .Err (.Sys e)) →
      (∀ s3 a3, PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) →
        L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING) →
      interp st ar (vinvK (L.curW s) number r1) s2 a2 = ok r' →
      ∀ Wd' T', Once st ar Rd User Wd' T' (vinvK (L.curW s) number r1) s2 a2 :=
    fun r1 s2 a2 hI2 hns hrun hk Wd' T' =>
      once_of_guardR hR0 hNU _ (vinvK_nz _ _ _) Wd' T' s2 a2 r' (vinv_kG C hI2 hns hrun hk)
  by_cases hWR : lbl = fl4_abi.label.X86VCPUWriteRegisters ∧ ¬ len < 15#u64
  · obtain ⟨rfl, hlen⟩ := hWR
    refine once_decWR hR0 hNU C.H hlen h (fun s2 s4 a3 w e4 hk Wd' T' => ?_) Wd
    rw [C.ct1] at e4
    have I4 := C.sre s2 s4 w e4
    exact kO _ _ _ I4 (fun e he => by cases he) (fun s3 a3' hp => C.pok _ _ _ _ _ I4 hp) hk Wd' T'
  have hwr : lbl = fl4_abi.label.X86VCPUWriteRegisters → len < 15#u64 := fun e => by
    by_contra hc; exact hWR ⟨e, hc⟩
  have h' := h
  rw [interp_sbind] at h'
  obtain ⟨⟨r1, s2, a2⟩, hdT, -⟩ := bind_eq_ok' h'
  have hd' : vcpu.decode st ar s1 a1 lbl len v call buf ex = ok (r1, s2, a2) := by
    have hd := hdT
    rw [R.vcpu.decode_eq] at hd
    obtain ⟨y, hy, e⟩ := bind_shape hd
    have ey : y = (r1, s2, a2) := e
    rw [hy, ey]
  have I2 := C.dfr _ _ _ _ _ _ hd'
  by_cases hr1 : r1 = .Ok ()
  · subst hr1
    refine once_gstepW (W0 := fun q => ¬ User q ∨ Bu q) hR0 (R.vcpu.decode_nz _ _ _ _ _ _) h
      (fun r hr => ?_) (fun r hr hk Wd' T' => ?_)
    · rw [R.vcpu.decode_eq] at hr ⊢
      rw [vcpu.decode.guardN ar H' a1 hlb len call ex hwr (fun _ b hb => ?_)]
      · exact hr
      · rw [C.ct1] at hb
        exact fun hb0 i hi => ⟨Or.inr (C.hB1 b hb hb0 i hi).1, Or.inr (Or.inr (C.hB1 b hb hb0 i hi).1),
          (C.hB1 b hb hb0 i hi).2⟩
    · rw [hdT] at hr
      cases ok_inj_ff hr
      exact kO _ _ _ I2 (fun e he => by cases he) (fun s3 a3 hp => C.wst _ _ _ _ _ _ _ _ _ hd' hp) hk Wd' T'
  · refine once_gstep hR0 hNU (R.vcpu.decode_nz _ _ _ _ _ _) h (fun r hr => ?_) (fun r hr hk Wd' _ => ?_)
    · rw [hdT] at hr
      cases ok_inj_ff hr
      rw [R.vcpu.decode_eq, vcpu.decode.guardE ar C.H a1 hlb len call ex hwr hd' hr1]
      simp only [bind_tc_ok, bind_ok]
    · rw [hdT] at hr
      cases ok_inj_ff hr
      have hrun : ∀ s3 a3, PathObl.vinvPost st s2 a2 (L.curW s) number r1 = ok (s3, a3) →
          L.mem s3 (stA (L.curW s)) = sched.TS_RUNNING := fun s3 a3 hp => C.wst _ _ _ _ _ _ _ _ _ hd' hp
      rcases r1 with _ | e1
      · exact absurd rfl hr1
      cases e1 with
      | Sys e2 =>
        have rI : R0 (core.num.U64.wrapping_add (L.curW s) 3512#u64) := by rw [← C.ct1]; exact C.H.rI
        have rB0 : R0 (sbWordA (L.curW s)) := by rw [← C.ct1]; exact C.H.rB0
        have rB8 : R0 (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by rw [← C.ct1]; exact C.H.rB8
        have wRg : Regs (fun q => ¬ User q) (L.curW s) := by rw [← C.ct1]; exact C.H.wRg
        have hk' := hk
        unfold vinvK at hk' ⊢
        have hk2 := hk'
        rw [interp_sbind] at hk2
        obtain ⟨w, hw, hk3⟩ := bind_eq_ok' hk2
        refine once_vpostE hR0 hNU (tcb_slot_buf _) rI rB0 rB8 wRg hk' hw (fun hk4 Wd'' T'' => ?_)
        have hw' := hw
        rw [R.vinvPost_eq] at hw'
        obtain ⟨⟨s3, a3⟩, hp, rfl⟩ := bind_shape hw'
        exact once_of_guardR hR0 hNU _ (NoZero.sbind (f := fun _ => SProg.ret true) R.localvm.finish_nz
          fun _ => trivial) Wd'' T'' s3 a3 r'
          (vinv_finG C (C.pfr _ _ _ _ _ _ I2 hp) (hrun s3 a3 hp) hk4)
      | Fault _ => exact kO _ _ _ I2 (fun e he => by cases he) hrun hk Wd' ∅
      | Lookup _ => exact kO _ _ _ I2 (fun e he => by cases he) hrun hk Wd' ∅
      | Preempted => exact kO _ _ _ I2 (fun e he => by cases he) hrun hk Wd' ∅

end dec

end Fl4Proofs.P2.PathObl

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap
open Fl4Proofs.P2.PathObl (guard IoDS interp SProg NoZero once_gstep once_gstepW once_ite0 once_liftR bind_shape
  interp_agree once_agree once_of_guardU)
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV InVcpu RegionOKV UserOKV rpermV_of_own)
open Fl4Proofs.P2.E2E (Once ReadOnce)

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {slot : obj.Slot} {v n : U64} {lk : S → U64 → Prop}
  {m : U64 → U64}

/-- The walk's guard: the user-free read set `VexitRSU s`, writes of no user word. -/
noncomputable abbrev VinvG (K : KLayoutV) (st : machine.Store S) [L : LawfulStore st] (lk : S → U64 → Prop) (s : S) :
    machine.Store S :=
  guard st (VexitRSU K st lk s) (fun q => q ∉ K.user)

/-- The `IrqRd` words, the domain words are in `VexitRSU` at a VM entry (as `vinv_dec_ownU`). -/
theorem vinv_rdU {s : S} (hK : RegionOKV K) (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) :
    (∀ w, Aligned w → IrqRd st Z s w → VexitRSU K st lk s w) ∧
    VexitRSU K st lk s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) ∧
    VexitRSU K st lk s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) :=
  ⟨fun w ha hw => ⟨⟨ha, Or.inr (vexit_rd hK hE.inv hE.lay hE.ntw hE.cs hE.aff hE.curAff hE.cscCore hw)⟩,
      vexit_rd_nu hE.inv hE.lay hE.ntw hE.cs hw⟩,
    ⟨⟨hE.lay.domA, Or.inr (rpermV_of_own hE.ksv.1 (rperm_none hE.lay.dom _))⟩, hE.lay.domU⟩,
    ⟨⟨hE.lay.dtmA, Or.inr (rpermV_of_own hE.ksv.2 (rperm_none hE.lay.dtm _))⟩, hE.lay.dtmU⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`Once` of `R.vinvTailG` at the entry** (module docstring): the checks, the prefix, the budget and wake checks,
the buffer lookup on `VinvG`, then `vinv_decOnce` with `vinv_ctx` at `VinvG` and at the guard also writing the receive
buffer. `hVU` [J]. -/
theorem vinv_tailOnce (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hVU : VcpuNU K) {s : S} {a : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VinvPEntR K st T Cs H Sg Scs Z m lk slot v s)
    (info : msginfo.MessageInfo) {r : Bool × S × A}
    (h : interp st ar (PathObl.R.vinvTailG (L.curW s) (L.cpu s) info number slot v) s a = ok r) (Wd : Set U64) :
    Once st ar (VexitRS K st lk s) (· ∈ K.user) Wd ∅
      (PathObl.R.vinvTailG (L.curW s) (L.cpu s) info number slot v) s a := by
  have hI := hE.inv
  have hL := hE.lay
  have hR0 : ∀ q, VexitRSU K st lk s q → VexitRS K st lk s q ∧ ¬ q ∈ K.user := fun _ hq => hq
  have hW0 : ∀ q, q ∉ K.user → ¬ q ∈ K.user := fun _ hq => hq
  obtain ⟨gRd, hD1, hD2⟩ := vinv_rdU hK hE
  have h0 := hI.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have ht' : TcbAddr (L.curW s) := h0.tcbs _ hcT
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ h0.cur
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  obtain ⟨nR, cR, -, rMx, rCore⟩ := lvm_curRd hI gRd
  have cR' : ∀ k : U64, 256 ≤ k.val → k.val < 3496 → k.val % 8 = 0 →
      VexitRSU K st lk s (core.num.U64.wrapping_add (L.curW s) k) := fun k h1 h2 h3 =>
    cR k h1 (by omega) h3 (Or.inl (by omega)) (by omega) (by omega)
  have rSt : VexitRSU K st lk s (stA (L.curW s)) := by rw [stA_eq]; exact cR' _ (by simp) (by simp) (by simp)
  obtain ⟨rSc, rIq, rYt, rAf, rDm, rVc⟩ : VexitRSU K st lk s (scA (L.curW s)) ∧ VexitRSU K st lk s (inqA (L.curW s)) ∧
      VexitRSU K st lk s (yieldA (L.curW s)) ∧ VexitRSU K st lk s (affA (L.curW s)) ∧
      VexitRSU K st lk s (domA (L.curW s)) ∧ VexitRSU K st lk s (core.num.U64.wrapping_add (L.curW s) 3664#u64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rRg : ∀ r : U64, r.val < 384 → VexitRSU K st lk s (regA (L.curW s) r) := fun r hr => by
    obtain ⟨k0, hk0, e⟩ := regA_eq ht' hr
    rw [e]; exact cR' k0 (by omega) (by omega) (by omega)
  have nU : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ∉ K.user := fun o ho => hL.nu_node ho
  have aSU : stA (L.curW s) ∉ K.user := by rw [stA_eq]; exact hL.nu_tcb hcT (by simp) (by simp)
  have rgU : ∀ r : U64, r.val < 384 → regA (L.curW s) r ∉ K.user := fun r hr => by
    obtain ⟨k0, hk0, e⟩ := regA_eq ht' hr
    rw [e]; exact hL.nu_tcb hcT (by omega) (by omega)
  -- the label
  unfold PathObl.R.vinvTailG at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  refine once_liftR h (fun b hlb h => ?_)
  cases b
  · rw [if_neg Bool.false_ne_true]; simp only [Once]
  rw [if_pos rfl] at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun hx h => ?_)
  have hx0 : info.extra_caps = 0#u64 := by
    by_contra hne; exact hx (bne_iff_ne.mpr hne)
  -- `virtualization`
  refine once_gstep hR0 hW0 PathObl.AR.virtualization_nz h (fun r h1 => ?_) (fun r h1 hk Wd1 _ => ?_)
  · rw [PathObl.AR.virtualization_eq] at h1 ⊢; exact h1
  replace h := hk
  rw [PathObl.AR.virtualization_eq] at h1
  obtain ⟨i2, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => ?_)
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun hv h => ?_)
  -- the invoked cap
  refine once_gstep hR0 hW0 (PathObl.R.obj.Slot.cap_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd2 _ => ?_)
  · rw [PathObl.R.obj.Slot.cap_eq] at h1 ⊢
    rw [PathObl.obj.Slot.cap.guard (gS := VinvG K st lk s) slot s hX.slotR.1 hX.slotR.2]
    exact h1
  replace h := hk
  rw [PathObl.R.obj.Slot.cap_eq] at h1
  obtain ⟨c, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_liftR h (fun b1 _ h => ?_)
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => ?_)
  -- the VCPU's binding
  refine once_gstep hR0 hW0 (PathObl.R.vcpu.get_nz _ _) h (fun r h1 => ?_) (fun r h1 hk Wd3 _ => ?_)
  · rw [PathObl.R.vcpu.get_eq] at h1 ⊢
    rw [vcpu.get.guard (gS := VinvG K st lk s) s v _ (hX.vtcbR hv)]
    exact h1
  replace h := hk
  rw [PathObl.R.vcpu.get_eq] at h1
  obtain ⟨i3, ei3, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun hi3 h => ?_)
  have et0 : L.mem s (core.num.U64.wrapping_add v vcpu.TCB) = L.curW s := by
    have e3 : i3 = L.curW s := by
      by_contra hne; exact hi3 (bne_iff_ne.mpr hne)
    unfold vcpu.get at ei3
    simp only [lift, bind_ok, L.read_eq] at ei3
    exact (ok_inj_ff ei3).trans e3
  -- `bound`
  refine once_gstep hR0 hW0 (PathObl.R.vcpu.bound_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd4 _ => ?_)
  · rw [PathObl.R.vcpu.bound_eq] at h1 ⊢
    rw [vcpu.bound.guardT (gS := VinvG K st lk s) s _ rVc]
    exact h1
  replace h := hk
  rw [PathObl.R.vcpu.bound_eq] at h1
  obtain ⟨i4, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => ?_)
  -- `cur_sc`, `current_vm_ok`
  refine once_gstep hR0 hW0 PathObl.R.sched.cur_sc_nz h (fun r h1 => ?_) (fun r h1 hk Wd5 _ => ?_)
  · rw [PathObl.R.sched.cur_sc_eq] at h1 ⊢
    rw [PathObl.sched.cur_sc.guard (gS := VinvG K st lk s) s
      (nR _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))]
    exact h1
  replace h := hk
  rw [PathObl.R.sched.cur_sc_eq] at h1
  obtain ⟨csc, ecs, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  have ec : csc = L.cscW s := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) _)] at ecs; exact (ok_inj_ff ecs).symm
  subst ec
  refine once_gstep hR0 hW0 (PathObl.R.localvm.current_vm_ok_nz _ _ _) h (fun r h1 => ?_)
    (fun r h1 hk Wd6 _ => ?_)
  · rw [PathObl.R.localvm.current_vm_ok_eq] at h1 ⊢
    rw [current_vm_ok.guard (gS := VinvG K st lk s) s _ _ _ rAf rYt rSc rCore
      (nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) rDm hD1]
    exact h1
  replace h := hk
  rw [PathObl.R.localvm.current_vm_ok_eq] at h1
  obtain ⟨b2, eb2, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun hb2 h => ?_) (fun _ _ => by simp only [Once])
  subst hb2
  obtain ⟨haff, hy0, hsct, hcore⟩ := current_vm_ok_true eb2
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  -- `state`, `is_schedulable`, `sched_quiet`
  refine once_gstep hR0 hW0 (PathObl.R.obj.Tcb.state_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd7 _ => ?_)
  · rw [PathObl.R.obj.Tcb.state_eq] at h1 ⊢
    rw [PathObl.obj.Tcb.state.guard (gS := VinvG K st lk s) _ s rSt]
    exact h1
  replace h := hk
  rw [PathObl.R.obj.Tcb.state_eq] at h1
  obtain ⟨i5, ei5, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun hi5 h => ?_)
  have hst0 : L.mem s (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [PathObl.state_ok'] at ei5
    rw [ok_inj_ff ei5]
    by_contra hne; exact hi5 (bne_iff_ne.mpr hne)
  refine once_gstep hR0 hW0 (PathObl.R.sched.is_schedulable_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd8 _ => ?_)
  · rw [PathObl.R.sched.is_schedulable_eq] at h1 ⊢
    rw [PathObl.sched.is_schedulable.guard (gS := VinvG K st lk s) s _ rSt rSc (by rw [hsct]; exact rMx) rIq]
    exact h1
  replace h := hk
  rw [PathObl.R.sched.is_schedulable_eq] at h1
  obtain ⟨b3, eb3, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun hb3 h => ?_) (fun _ _ => by simp only [Once])
  subst hb3
  refine once_gstep hR0 hW0 (PathObl.R.localtimer.sched_quiet_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd9 _ => ?_)
  · rw [PathObl.R.localtimer.sched_quiet_eq] at h1 ⊢
    rw [sched_quiet.guard (gS := VinvG K st lk s) s
      (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2
      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]
    exact h1
  replace h := hk
  rw [PathObl.R.localtimer.sched_quiet_eq] at h1
  obtain ⟨b4, eb4, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun hb4 h => ?_) (fun _ _ => by simp only [Once])
  subst hb4
  obtain ⟨-, -, hdC⟩ := lvm_headRd (R := VexitRSU K st lk s) hI gRd hsct eb4
  -- `syscall_prefix`
  refine once_gstep hR0 hW0 (PathObl.R.localvm.syscall_prefix_nz _) h (fun r h1 => ?_)
    (fun r h1 hk Wd10 _ => ?_)
  · rw [PathObl.R.localvm.syscall_prefix_eq] at h1 ⊢
    rw [localvm.syscall_prefix.guard (gS := VinvG K st lk s) ar s a ht' (rRg _ (by simp [layout.reg.NEXT_IP]))
      (rgU _ (by simp [layout.reg.FAULT_IP]))
      (nR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) (nU _ (by simp [layout.node.CUR_TIME]))
      (nR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) (nU _ (by simp [layout.node.CONSUMED]))]
    exact h1
  replace h := hk
  rw [PathObl.R.localvm.syscall_prefix_eq] at h1
  obtain ⟨⟨s1, a1⟩, epre, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  obtain ⟨k1, c1, uK, hnode1, agΩ1, -, -, -, -⟩ := lvm_pre ar hA hI epre
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have ndR1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → VexitRSU K st lk s (L.nodeAt s1 (L.cpu s1) o) :=
    fun o h1 h2 => by rw [e1N]; exact nR o h1 h2
  have scK1 : ∀ y ∈ T, L.mem s1 (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact uK hy (by simp) (by simp) (fun _ => by simp)
  obtain ⟨rhd, tm1⟩ := lvm_postRd hI gRd k1 c1 hnode1 scK1 agΩ1
  -- `cur_time`, `consumed`, `sufficient`
  refine once_gstep hR0 hW0 PathObl.R.sched.cur_time_nz h (fun r h1 => ?_) (fun r h1 hk Wd11 _ => ?_)
  · rw [PathObl.R.sched.cur_time_eq] at h1 ⊢
    rw [PathObl.sched.cur_time.guard (gS := VinvG K st lk s) s1
      (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
    exact h1
  replace h := hk
  rw [PathObl.R.sched.cur_time_eq] at h1
  obtain ⟨now, enow, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_gstep hR0 hW0 PathObl.R.sched.consumed_nz h (fun r h1 => ?_) (fun r h1 hk Wd12 _ => ?_)
  · rw [PathObl.R.sched.consumed_eq] at h1 ⊢
    rw [PathObl.sched.consumed.guard (gS := VinvG K st lk s) s1
      (ndR1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
    exact h1
  replace h := hk
  rw [PathObl.R.sched.consumed_eq] at h1
  obtain ⟨i6, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_gstep hR0 hW0 (PathObl.R.sporadic.sufficient_nz _ _) h (fun r h1 => ?_) (fun r h1 hk Wd13 _ => ?_)
  · rw [PathObl.R.sporadic.sufficient_eq] at h1 ⊢
    rw [PathObl.sporadic.sufficient.guard (gS := VinvG K st lk s) ar s1 a1 (L.cscW s) i6 (hdC s1 fun c hc b hb hin =>
      agΩ1 b ((scq_of hI.2.2.1.1 hI.2.2.2.2 hc).2.1 b hb hin))]
    exact h1
  replace h := hk
  rw [PathObl.R.sporadic.sufficient_eq] at h1
  obtain ⟨b5, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ h => ?_) (fun _ _ => by simp only [Once])
  -- `awaken_quiet`
  refine once_gstep hR0 hW0 (PathObl.R.localvm.awaken_quiet_nz _ _) h (fun r h1 => ?_)
    (fun r h1 hk Wd14 _ => ?_)
  · rw [PathObl.R.localvm.awaken_quiet_eq] at h1 ⊢
    have gaq := localvm.awaken_quiet.guard (gS := VinvG K st lk s) s1 now
      (ndR1 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tm1
      (ndR1 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) rhd
      (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    rw [c1] at gaq
    rw [gaq]
    exact h1
  replace h := hk
  rw [PathObl.R.localvm.awaken_quiet_eq] at h1
  obtain ⟨b6, eb6, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun hb6 h => ?_) (fun _ _ => by simp only [Once])
  subst hb6
  -- the IPC buffer, the extra caps
  have rB0 : VexitRSU K st lk s (sbWordA (L.curW s)) := by
    rw [sbWordA_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨64#u64, by simp, by simp, by simp, rfl⟩)))))
  have rB8 : VexitRSU K st lk s (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by
    rw [sbWordA8_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨72#u64, by simp, by simp, by simp, rfl⟩)))))
  have rIb : VexitRSU K st lk s (core.num.U64.wrapping_add (L.curW s) 3512#u64) :=
    cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine once_gstep hR0 hW0 (PathObl.R.msg.lookup_ipc_buffer_nz _ _) h (fun r h1 => ?_)
    (fun r h1 hk Wd15 _ => ?_)
  · rw [PathObl.R.msg.lookup_ipc_buffer_eq] at h1 ⊢
    rw [PathObl.msg.lookup_ipc_buffer.guard (gS := VinvG K st lk s) s1 false (L.curW s) (tcb_slot_buf _) rIb rB0 rB8]
    exact h1
  replace h := hk
  rw [PathObl.R.msg.lookup_ipc_buffer_eq] at h1
  obtain ⟨buf, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_gstep hR0 hW0 (PathObl.R.ipc.lookup_extra_caps_nz _ _ _) h (fun r h1 => ?_)
    (fun r h1 hk Wd16 _ => ?_)
  · rw [PathObl.R.ipc.lookup_extra_caps_eq] at h1 ⊢
    rw [PathObl.ipc.lookup_extra_caps.guard_zero (gS := VinvG K st lk s) s1 _ buf info hx0]
    exact h1
  replace h := hk
  rw [PathObl.R.ipc.lookup_extra_caps_eq] at h1
  obtain ⟨ec, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  rcases ec with e | e
  swap
  · simp only [Once]
  try dsimp only at h ⊢
  simp only [SProg.blk, PathObl.ite_ret, SProg.sbind] at h ⊢
  -- the decode onward
  obtain ⟨-, eV, fV, -⟩ := venter_vfacts hK hE hX.ven hv
  have gV : PathObl.VW (VexitRSU K st lk s) v := fun o ho h8 =>
    ⟨⟨(hX.ven.vfar o ho h8).1.1, Or.inr (vcpu_rd hK (hE.vin hv).1 hX.ven.vfit ho (hE.vlk hv))⟩,
      vcpu_nu hVU (hE.vin hv).1 hX.ven.vfit ho⟩
  have gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → w ∉ K.user :=
    fun hok w _ hw _ => hL.nu_held (irq_wr_own (lk := lk s) hI hL hok hw)
  have C := vinv_ctx (gS := VinvG K st lk s) (Bu := fun x => x ∈ K.user ∧ Aligned x) ar hA hI gRd gWr hD2 gV
    (fun b hb => hVU _ _ (eV b hb).1) fV
    (hX.ven.vfar _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB])) (buf_spec_w hX.buf fun x hx ha => ⟨⟨hx, ha⟩, ha⟩)
    (fun w hw => ⟨(hX.usr w hw.1 hw.2).out, (hX.usr w hw.1 hw.2).sc⟩)
    (fun _ Y x _ _ _ => PathObl.GWr.write (g := VinvG K st lk s) aSU Y x) hlb et0 eb2 hst0 eb3 eb4 hsct epre
    enow eb6 (buf := buf)
  have C' := vinv_ctx (gS := guard st (VexitRSU K st lk s) (fun q => q ∉ K.user ∨ (q ∈ K.user ∧ Aligned q)))
    (Bu := fun x => x ∈ K.user ∧ Aligned x) ar hA hI gRd (fun hok w ha hw hn => Or.inl (gWr hok w ha hw hn)) hD2 gV
    (fun b hb => Or.inl (hVU _ _ (eV b hb).1)) fV
    (hX.ven.vfar _ (by simp [vcpu.TCB]) (by simp [vcpu.TCB])) (buf_spec_w hX.buf fun x hx ha => ⟨⟨hx, ha⟩, ha⟩)
    (fun w hw => ⟨(hX.usr w hw.1 hw.2).out, (hX.usr w hw.1 hw.2).sc⟩)
    (fun _ Y x _ _ _ => PathObl.GWr.write
      (g := guard st (VexitRSU K st lk s) (fun q => q ∉ K.user ∨ (q ∈ K.user ∧ Aligned q))) (Or.inl aSU) Y x)
    hlb et0 eb2 hst0 eb3 eb4 hsct epre enow eb6 (buf := buf)
  exact PathObl.vinv_decOnce hR0 C C'.H hlb h _

set_option maxHeartbeats 4000000 in
/-- **`Once` of `R.vinvBodyG` at the entry, for every run** (module docstring): the current thread, the core, the
message info, the flags, the syscall number on `VinvG`, then `vinv_tailOnce`. `hVU` [J]. -/
theorem vinv_entOnce (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hVU : VcpuNU K) {s : S} {a : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VinvPEntR K st T Cs H Sg Scs Z m lk slot v s)
    {r : Bool × S × A} (h : interp st ar (PathObl.R.vinvBodyG number slot v) s a = ok r) :
    Once st ar (VexitRS K st lk s) (· ∈ K.user) ∅ ∅ (PathObl.R.vinvBodyG number slot v) s a := by
  have hR0 : ∀ q, VexitRSU K st lk s q → VexitRS K st lk s q ∧ ¬ q ∈ K.user := fun _ hq => hq
  have hW0 : ∀ q, q ∉ K.user → ¬ q ∈ K.user := fun _ hq => hq
  have hI := hE.inv
  obtain ⟨nR, cR, -, -, -⟩ := lvm_curRd hI (vinv_rdU hK hE).1
  have ht' : TcbAddr (L.curW s) := hI.1.choose_spec.choose_spec.tcbs _ hI.1.choose_spec.choose_spec.curT
  have rMi : VexitRSU K st lk s (regA (L.curW s) layout.reg.MSG_INFO) := by
    obtain ⟨k0, hk0, e⟩ := regA_eq ht' (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO])
    have hk' : k0.val = 264 := by rw [hk0]; simp
    rw [e]; exact cR k0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold PathObl.R.vinvBodyG at h ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  -- the current thread
  refine once_gstep hR0 hW0 PathObl.R.sched.cur_thread_nz h (fun r h1 => ?_) (fun r h1 hk Wd1 _ => ?_)
  · rw [PathObl.R.sched.cur_thread_eq] at h1 ⊢
    rw [PathObl.sched.cur_thread.guard (gS := VinvG K st lk s) s (nR _ (by rw [curth_val]; omega) (by rw [curth_val]))]
    exact h1
  replace h := hk
  rw [PathObl.R.sched.cur_thread_eq, cur_thread_ok] at h1
  obtain ⟨t, et, rfl⟩ := bind_shape h1
  cases ok_inj_ff et
  try dsimp only at h ⊢
  try simp only [PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  -- the core
  refine once_gstep hR0 hW0 PathObl.NoZero.curCpu h (fun r h1 => ?_) (fun r h1 hk Wd2 _ => ?_)
  · rw [PathObl.interp_curCpu'] at h1 ⊢
    rw [PathObl.gst_cur_cpu (g := VinvG K st lk s)]
    exact h1
  replace h := hk
  rw [PathObl.interp_curCpu', L.cur_cpu_eq] at h1
  obtain ⟨c, ec, rfl⟩ := bind_shape h1
  cases ok_inj_ff ec
  try dsimp only at h ⊢
  try simp only [PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  -- the message info
  refine once_gstep hR0 hW0 (PathObl.R.msg.msg_info_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd3 _ => ?_)
  · rw [PathObl.R.msg.msg_info_eq] at h1 ⊢
    rw [PathObl.msg.msg_info.guard (gS := VinvG K st lk s) s _ rMi]
    exact h1
  replace h := hk
  rw [PathObl.R.msg.msg_info_eq] at h1
  obtain ⟨info, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => ?_)
  try simp only [PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  -- the flags
  refine once_gstep hR0 hW0 (PathObl.R.obj.Tcb.flags_nz _) h (fun r h1 => ?_) (fun r h1 hk Wd4 _ => ?_)
  · rw [PathObl.R.obj.Tcb.flags_eq] at h1 ⊢
    rw [PathObl.obj.Tcb.flags.guard (gS := VinvG K st lk s) _ s
      (cR _ (by simp) (by simp) (by simp) (Or.inl (by simp)) (by simp) (by simp))]
    exact h1
  replace h := hk
  rw [PathObl.R.obj.Tcb.flags_eq] at h1
  obtain ⟨i, -, rfl⟩ := bind_shape h1
  try dsimp only at h ⊢
  try simp only [PathObl.SProg.sbind_assoc, SProg.sbind] at h ⊢
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => ?_)
  refine once_ite0 h (fun _ h => ?_) (fun _ h => vinv_tailOnce ar hA hK hVU hE hX info h _)
  refine once_ite0 h (fun _ _ => by simp only [Once]) (fun _ h => vinv_tailOnce ar hA hK hVU hE hX info h _)

/-- **`ReadOnce` of the VCPU state invocations' tree** (module docstring): at an alternative `s'` of an entry `s`, a
declined run by `once_of_guardU` (the run on `guard st (VexitRSU s) (IoDS s)`, `vinv_dec_ownU`, carried to `s'` by
`interp_agree`); an accepted run by `once_agree` (the run on `guard st (VexitRS s) (VexitWS s)`, `vinv_acc_own`) from
`vinv_entOnce`. `hVU` [J]. -/
theorem vinv_hro (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hVU : VcpuNU K) (hm : E2E.MasksWr st) :
    ReadOnce st ar (PathObl.R.vinvBodyG number slot v) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m)
      (· ∈ K.user) (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧
        VinvPEntR K st T Cs H Sg Scs Z m lk slot v s) (VexitRS K st lk) := by
  intro s s' a _ hP hAlt _
  have hz := vinv_noZero number slot v
  have eP : ∀ (mm : machine.Store S) (x : S), localvm.handle_vcpu_invocation_local mm ar x a number slot v =
      interp mm ar (PathObl.R.vinvBodyG number slot v) x a :=
    fun mm x => congrFun (congrFun (vinv_isProg S number slot v A ar mm) x) a
  obtain ⟨⟨b, s1, a1⟩, e, -⟩ := spec_ex_fd
    (P0.localvm.handle_vcpu_invocation_local.p0 st ar s a number slot v LawfulStore.total hA)
  cases b
  · have hg := vinv_dec_ownU ar hA hK hP.1 hP.2.toVinvPEnt e
    rw [eP] at hg
    obtain ⟨s1', hg'⟩ := interp_agree hm (fun _ hw => hw.1.1) (fun _ hw => (hP.1.decE hw).1) _ hz s s' a false s1 a1
      hAlt.ksb hAlt.cpu hAlt.masks (fun w hw => hAlt.read w hw.1) hg
    exact once_of_guardU (User := (· ∈ K.user)) (fun q hq => ⟨hq.1, hq.2⟩) _ hz ∅ ∅ s' a _ hg'
  · have hg := vinv_acc_own ar hA hK hP.1 hP.2 e
    rw [eP] at hg
    have e' : interp st ar (PathObl.R.vinvBodyG number slot v) s a = ok (true, s1, a1) := by rw [← eP]; exact e
    exact once_agree hm (fun w hw => hw.1) (fun w hw => hw.1) _ hz s s' a _ ∅ ∅ hAlt.ksb hAlt.cpu hAlt.masks
      hAlt.read hg (vinv_entOnce ar hA hK hVU hP.1 hP.2 e')

/-- **The VCPU state invocations as a local path under `ownV`, no [W] premise** (module docstring):
`vinv_localPathR` with `hro := vinv_hro` (the syscall number `number` explicit). Premises: `hA`, `hK` [J], `hU` [J],
`hm` [P], `hVU` [J] (`VcpuNU`), `hEU`
[J], `hlk` [P], and `VexitEnt`'s / `VinvPEntR`'s fields. -/
noncomputable def vinv_localPathG3 (number : I64) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st) (hVU : VcpuNU K)
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ VinvPEntR K st T Cs H Sg Scs Z m lk slot v s →
      b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧
        VinvPEntR K st T Cs H Sg Scs Z m lk slot v (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  vinv_localPathR (number := number) ar hA hK hU hm (vinv_hro (number := number) ar hA hK hVU hm) hEU hlk

end walk

end Fl4Proofs.P2
