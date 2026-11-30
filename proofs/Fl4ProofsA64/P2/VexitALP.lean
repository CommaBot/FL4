/-
# P2 (AArch64 vcpu run, line P2-A64V gen 6): the `ARMVCPURun` exit as a local path, its accepted half proved

Gen 2's `vxa_localPath` (`P2/VexitAObl.lean`) took the accepted half as two [W] premises, `hacc` (`VxAcc`) and
`hmove` (`VxMove`). Over `VxPreR` (`P2/VexitAR.lean`) both are now theorems:

* **`vxa_accR`**: `VxAcc` for `VxPreR`: an accepted run is the same run on `guard st VxRS VxWS` (`vexitA_gs_of`
  with gen 2's read lemmas `vxa_rd0` / `vxa_rd1`, `hfin` = `vxa_hfinR`, `hfinH` = `vxa_hfinHR`; `W = VxWS`);
* **`vxa_moveR`**: `VxMove` for `VxPreR`: the same walk on P2-A64's checked store `gd st VxRS (PW …)`
  (`P2/MoveSl.lean`: non-deciding words any value, a `STATE` write of a thread homed here with a non-queued value;
  the exit's only deciding write is the current thread's `STATE` `RUNNING_VM → RUNNING`), then `interp_gd` with
  `pw_step` and `OwnMapV.stepOKV_of_stepOK` to `mguard` for `ownV`'s `StepOK`;
* `vxa_withinR`, `vxa_altR`, `vxa_dec_altR`, `vxa_readOnceR`, `vxa_pathOblR`, `vxa_pathSideR`, `vxa_localPathR`:
  gen 2's assembly with `Pre = VxPreR` (the proofs are gen 2's; `VxPre`'s lemmas through `toVxPre`);
* **`vxa_localPathA`**: the exit as an `E2E.LocalPath` for `ownV`, **no [W] premise**.

Premises of `vxa_localPathA`: `WcetConst` [P]; `hg0` [P] (the reported HVC guest is not null, `entry.rs`);
`hmA` [J] (`ko`'s memory agrees with the entry state on every TCB's `AFFINITY`, as P2-A64's `vm_localPath`);
`huf` [J] (`VxPreR` and the sets survive a user write, `PathSide.user_free`, as gen 2); `MasksWr` [P];
`RegionOKV` / `UserOKV` / `VxLay` [J]; `P0.ArchTotal`; `VxPreR`'s fields.

Gen 7: `vxa_withinR` … `vxa_localPathR` are `P2/VexitAObl.lean`'s `…G` assembly at `Pre = VxPreR`
(`hP = VxPreR.toVxPre`), statements unchanged. **`vxa_vfit_of`**: `VxPreR.vfit` from P1's `VcOK.fit` and the
`VcLink` convention [J] (`P2/VcpuLayJ.lean`'s `vfit_of`).
Gen 8: **`vxa_buf_of`**: `VxPreR.buf` (now asked for `vc ≠ 0`) from P1's `VcTy.buf` and `VcLink` (`buf_of`).
-/
import Fl4ProofsA64.P2.VexitAHvcR
import Fl4ProofsA64.P2.VexitAObl
import Fl4ProofsA64.P2.MoveSl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV stepOKV_of_stepOK)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}

/-- **`PathObl.acc` for the exit over `VxPreR`** (module docstring). -/
theorem vxa_accR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (hg0 : ∀ g elr, hvc = some (g, elr) → g ≠ 0#u64) :
    VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc := by
  intro s a r P h hr
  obtain ⟨b, s', a'⟩ := r
  obtain rfl : b = true := hr
  have B := P.toVBase
  have sta := B.ctWR (Locks := Locks) hK P.hub (off := layout.tcb.STATE) (by simp) (by simp) (by simp)
    (by simp [OwnMap.GateField]) (by simp [OwnMap.TimerField]) (by simp [OwnMap.GField])
  exact vexitA_gs_of ar (vxa_rd0 hK B P.vcK)
    (B.nodeWR hK _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
    (B.nodeWR hK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1
    (fun X1 a1 eu => vxa_rd1 hK B hA eu)
    (vxa_hfinR ar hA hw hK P (fun _ h _ => h) (SWr.of_W sta.1) h)
    (vxa_hfinHR ar hA hw hK P (fun _ h _ => h) (SWr.of_W sta.1) hg0 h) h

/-- **`PathObl.move`'s accepted half for the exit over `VxPreR`** (module docstring). -/
theorem vxa_moveR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hg0 : ∀ g elr, hvc = some (g, elr) → g ≠ 0#u64) {m0 : U64 → U64}
    (hmA : ∀ s, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)) :
    VxMove st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) m0 vc stop w1 w2 w3 hvc := by
  intro s a r P h hr
  obtain ⟨b, s', a'⟩ := r
  obtain rfl : b = true := hr
  have B := P.toVBase
  have ht := P.hT _ B.cT
  obtain ⟨hstv, -⟩ := vexitA_split ar h
  have hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b →
      WAll (OwnMap.PW (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)) b :=
    fun b hb hd => OwnMap.wall_nondec hb.1 hd
  have hwS : SWr (gd st (VxRS (st := st) K Locks s) (OwnMap.PW (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
      st (L.curW s) sched.TS_RUNNING := fun x =>
    OwnMap.gd_write_state ht
      ⟨by rw [show fld (L.curW s) oAFFINITY = affA (L.curW s) from rfl]; exact P.curAff,
        fun hq => absurd hq (by
          rw [← OwnMap.stA_fld, hstv]; unfold OwnMap.QueuedState; simp [sched.TS_RUNNING_VM])⟩
      (fun hq => absurd hq (by unfold OwnMap.QueuedState; simp [sched.TS_RUNNING]))
  have hg : localvm.handle_arm_vcpu_run_exit_local
      (gd st (VxRS (st := st) K Locks s) (OwnMap.PW (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) ar s a
      vc stop w1 w2 w3 hvc = ok (true, s', a') :=
    vexitA_gs_of ar (vxa_rd0 hK B P.vcK)
      (hW _ (B.nodeWR hK _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
        (vxa_ndNode hK (B.nodeReg _ (by simp [layout.node.CUR_TIME]))))
      (hW _ (B.nodeWR hK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1
        (vxa_ndNode hK (B.nodeReg _ (by simp [layout.node.CONSUMED]))))
      (fun X1 a1 eu => vxa_rd1 hK B hA eu)
      (vxa_hfinR ar hA hw hK P hW hwS h) (vxa_hfinHR ar hA hw hK P hW hwS hg0 h) h
  rw [vxa_eq] at hg ⊢
  exact interp_gd (I := OwnMap.IW (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))
    (fun x q v x' hI hP hwr => by
      obtain ⟨q1, q2⟩ := OwnMap.pw_step hK.base hU.base (hmA s P) hI hP hwr
      exact ⟨stepOKV_of_stepOK hK q1, q2⟩) _ s a _ (OwnMap.iw_start s) hg

/-- **Every entry run reads only `VxRS` words**: accepted by `hacc`, declined by `vexitA_dec_gs`. -/
theorem vxa_withinR (hA : P0.ArchTotal ar) (hK : RegionOKV K) {s : S}
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    {a : A} {r : Bool × S × A} (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r) :
    (r.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s a) ∨
    (r.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s a) :=
  vxa_withinG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hA hK (fun _ h => h.toVxPre) P hacc h

/-- **An alternative's run answers as the entry's, with the same accesses** (`interp_agr`). -/
theorem vxa_altR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (m0 : U64 → U64) {s s' : S}
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (Al : Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) s s')
    {a : A} {r' : Bool × S × A}
    (h' : localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r') :
    (r'.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s' a) ∨
    (r'.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s' a) :=
  vxa_altG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK m0 (fun _ h => h.toVxPre) P hacc Al h'

/-- **`PathObl.dec_alt` for the exit.** -/
theorem vxa_dec_altR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc) :
    ∀ s a r, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
      localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
          s s' →
        localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r' →
        ¬ (r'.1 = true) ∧
        localvm.handle_arm_vcpu_run_exit_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a
          vc stop w1 w2 w3 hvc = ok r' ∧
        localvm.handle_arm_vcpu_run_exit_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
          (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a
          vc stop w1 w2 w3 hvc = ok r' :=
  vxa_dec_altG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU m0 (fun _ h => h.toVxPre) hacc

/-- **`ReadOnce` for the exit**: every run from an alternative reads only `VxRS` words (`vxa_altR`), none racy. -/
theorem vxa_readOnceR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc) :
    E2E.ReadOnce st ar (vxaP vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) (VxRS (st := st) K Locks) :=
  vxa_readOnceG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK m0 (fun _ h => h.toVxPre) hacc

/-- **`PathObl` for the exit**, its accepted half the premises `hacc` / `hmove` [W]. -/
theorem vxa_pathOblR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (hmove : VxMove st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) m0 vc stop w1 w2 w3 hvc) :
    PathObl st (vxaF ar vc stop w1 w2 w3 hvc) (fun b => b = true) (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) :=
  vxa_pathOblG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU m0 (fun _ h => h.toVxPre) hacc
    hmove

/-- **`PathSide` for the exit**, `user_free` the premise `huf` [J]. -/
theorem vxa_pathSideR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hLay : VxLay K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    PathSide st (vxaF ar vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      Locks (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) :=
  vxa_pathSideG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hLay m0 (fun _ h => h.toVxPre) hacc
    huf

/-- **The `ARMVCPURun` exit as an `E2E.LocalPath` for `ownV`** (module docstring: premises `hacc` / `hmove` [W],
`huf` [J]). -/
def vxa_localPathR (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hLay : VxLay K) (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (hmove : VxMove st K Locks ar (VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) m0 vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  vxa_localPathG (Pre := VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU hLay m0
    (fun _ h => h.toVxPre) hacc hmove huf

/-- **The `ARMVCPURun` exit as an `E2E.LocalPath` for `ownV`, its accepted half proved** (module docstring: no
[W] premise). -/
def vxa_localPathA (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (hU : UserOKV K) (hLay : VxLay K) (m0 : U64 → U64) (stop w1 w2 w3 : U64)
    (hg0 : ∀ g elr, hvc = some (g, elr) → g ≠ 0#u64)
    (hmA : ∀ s, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  vxa_localPathR (stop := stop) (w1 := w1) (w2 := w2) (w3 := w3) hmk hA hK hU hLay m0 (vxa_accR hA hw hK hg0) (vxa_moveR hA hw hK hU hg0 hmA) huf


/-- **`VxPreR.vfit` from P1** (gen 7; `vfit_of`: P1's `VcOK.fit` through the layout convention `VcLink` [J], the run
VCPU a layout VCPU by `VxPre.vcK`): the field is no longer an independent premise once `VcLink` / `VcOK` hold. -/
theorem vxa_vfit_of {OS Vc Ub : Set U64} {s : S}
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hl : VcLink K Cs Nt OS Vc Ub) (hF : W7.R.ST.VcOK T Scs Z OS Vc Ub) : vc ≠ 0#u64 → vc.val + 4096 ≤ 2 ^ 64 :=
  Fl4ProofsA64.P2.PathObl.vfit_of hl hF P.vcK

/-- **`VxPreR.buf` from P1** (gen 8; `buf_of`: P1's `VcTy.buf` / `VcTy.usr` through `VcLink.user`, `Ub = K.user`):
the field is no longer an independent premise once `VcLink` / `VcTy` hold. -/
theorem vxa_buf_of {OS Vc Ub : Set U64} {s : S}
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hl : VcLink K Cs Nt OS Vc Ub) (hT : W7.R.ST.VcTy st T Cs Ω H Sg Scs Z Vc Ub s) :
    vc ≠ 0#u64 → ∃ U : Set U64, (∀ b ∈ U, b ∈ K.user) ∧ (∀ b ∈ U, Aligned b) ∧ RunBuf st U s (L.curW s) :=
  Fl4ProofsA64.P2.PathObl.buf_of hl hT P.toVBase.cT P.vcg

end

end Fl4ProofsA64.P2.PathObl
