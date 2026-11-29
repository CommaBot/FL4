/-
# P2 (AArch64 vcpu run, line P2-A64V gen 8): the exit's entry facts survive a user-word write (`huf`)

`vxa_localPathA` (`P2/VexitALP.lean`) takes `huf` [J]: a write of an aligned user word keeps `VxPreR`, the locks and
the path's sets (`PathSide.user_free`). `VxPreR` alone cannot be kept — its `bxi` needs to know the written word is a
`UsrW` word, which P1's VCPU typing `VcTy` gives for the user-frame words `Ub` — so the path runs from
**`VxPreV`** (`VxPreR` and `VcTy` at the same state; `VcLink` / `VcOK` are state-free conventions / placements):

* **`vxa_userWr`**: a write of `b ∈ K.user` keeps `VxPreR` and `VcTy`: `bxi` / `VcTy` by P1's `BXI.userWrV`
  (`P1/QueueUserWr.lean`, `b ∈ Ub` by `VcLink.user`); every word another field reads is no user word, so is kept:
  this core's node words (`CUR_THREAD`, `CUR_SC`, `TIMER_MIN`; `VBase.rdNode`), TCB words at offsets ≥ 192 of the
  current thread and of the earliest timer's thread (`AFFINITY`, `RUN_VCPU`, `VCPU`, `TIMER_DEADLINE` /
  `TIMER_HEIGHT`; region `.tcb`, the timer thread in `T` by P1's `TimerOK.min`), the current SC's `CORE`
  (`VBase.rdCore`), the ASID table and pool words (`tab`: `VxRS` words), the run VCPU's `TCB` word (`VxLay.vuser`);
  `buf` at the new state is `buf_of` from the new `VcTy`; the sets by `vx_sets_wr`.
* **`vxa_hufV`**: `huf` for `Pre = VxPreV`, from `hlk` [P] alone (a user write keeps the glue's locks, as gen 3's
  `vxa_huf_of`).
* **`vxa_localPathV`**: the exit as an `E2E.LocalPath` over `VxPreV`, with **no `huf` premise** (`vxa_accR` /
  `vxa_moveR` restricted to `VxPreV`, P2/VexitAObl's `vxa_localPathG`).

Premises: `hlk` [P]; `VcLink` [J] (convention), P1's `VcOK` (state-free placement) as hypotheses; the remaining ones of
`vxa_localPathA` (`WcetConst`, `hg0`, `MasksWr` [P], `hmA` [J], `RegionOKV` / `UserOKV` / `VxLay` [J], `VxPreR`'s).
-/
import Fl4ProofsA64.P2.VexitALP
import Fl4ProofsA64.P1.QueueUserWr
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcOK VcTy)
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld oAFFINITY)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac OS Vc Ub : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}

variable (st) in
/-- **The exit's entry facts with P1's VCPU typing** (module docstring). -/
structure VxPreV (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (vc : U64) (Vc Ub : Set U64) (s : S) : Prop
    extends VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s where
  vty : VcTy st T Cs Ω H Sg Scs Z Vc Ub s

/-- A user-word write keeps every aligned word that is no user word. -/
theorem vxu_keep {s : S} {b x : U64} (hb : b ∈ K.user) (hba : Aligned b) (hxa : Aligned x) (hx : x ∉ K.user)
    (v : U64) : L.mem (L.wr s b v) x = L.mem s x :=
  L.mem_wr_ne hba hxa (fun e => hx (UScalar.eq_of_val_eq e ▸ hb))

set_option maxHeartbeats 1000000 in
/-- **A user-word write keeps `VxPreR` and `VcTy`** (module docstring). -/
theorem vxa_userWr (hK : RegionOKV K) (hU : UserOKV K) (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub)
    {s : S} (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    {b : U64} (hb : b ∈ K.user) (hba : Aligned b) (v : U64) (hlk : Locks (L.wr s b v) = Locks s) :
    VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧
      VcTy st T Cs Ω H Sg Scs Z Vc Ub (L.wr s b v) := by
  have B := P.toVBase
  have hBV := BXI.userWrV P.bxi hTy hF (hl.user ▸ hb) v
  have ek : L.ksb (L.wr s b v) = L.ksb s := L.ksb_wr _ _ _
  have ec : L.cpu (L.wr s b v) = L.cpu s := L.cpu_wr _ _ _
  have eN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s b v) (L.nodeAt (L.wr s b v) (L.cpu (L.wr s b v)) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    have hr := B.rdNode hK (Locks := Locks) o ho h8
    rw [ec, nodeAt_of_ksb ek]
    exact vxu_keep hb hba hr.1 hr.2.1 v
  have eT : ∀ t, K.heap t = some .tcb → ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem (L.wr s b v) (core.num.U64.wrapping_add t off) = L.mem s (core.num.U64.wrapping_add t off) := by
    intro t ht off h1 h2 h8
    have hr : region K.toKLayout (fld t off) = .tcb t := P.lay.base.tcbw t ht off h1 h2
    exact vxu_keep hb hba (field_aligned (P.lay.base.tcbA t ht) h2 h8) (B.notUser hK (b := fld t off)
      (by rw [hr]; simp)) v
  have ecur : L.curW (L.wr s b v) = L.curW s :=
    eN _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have ecsc : L.cscW (L.wr s b v) = L.cscW s :=
    eN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have hcT : L.curW s ∈ T := B.cT
  have hcH : K.heap (L.curW s) = some .tcb := P.hT _ hcT
  have eRV : L.mem (L.wr s b v) (runVcpuA (L.curW s)) = L.mem s (runVcpuA (L.curW s)) :=
    eT _ hcH 3672#u64 (by simp) (by simp) (by simp)
  have vcg' : vc = L.mem (L.wr s b v) (runVcpuA (L.curW (L.wr s b v))) := by rw [ecur, eRV]; exact P.vcg
  have eRS := (vx_sets_wr (st := st) hK hU hb hba v hlk).1
  have eAt : ∀ hi : U64, hi.val < 128 →
      L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := fun hi hhi =>
    vxu_keep hb hba (P.tab hi hhi).1.1 (P.tab hi hhi).1.2.1 v
  have hcs : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
  have kb' : K.ksb = L.ksb (L.wr s b v) := by rw [ek]; exact P.kb
  have nc' : (L.cpu (L.wr s b v)).val < K.ncores := by rw [ec]; exact P.nc
  have csc' : L.cscW (L.wr s b v) ∈ Ac := by rw [ecsc]; exact P.csc
  have lkv' : vc ≠ 0#u64 → Locks (L.wr s b v) vc := fun h => by rw [hlk]; exact P.lkv h
  have hub' : K.vcpuOf (L.curW (L.wr s b v)) = 0#u64 := by rw [ecur]; exact P.hub
  have hcT' : L.curW (L.wr s b v) ∈ T := by rw [ecur]; exact hcT
  refine ⟨{
      bxi := hBV.1
      lay := P.lay
      kb := kb'
      nc := nc'
      hT := P.hT
      curAff := ?_
      csc := csc'
      hSc := P.hSc
      cscCore := ?_
      tmc := ?_
      vcg := vcg'
      lkv := lkv'
      vcK := P.vcK
      vof := ?_
      tab := ?_
      asid := ?_
      asidSep := ?_
      hub := hub'
      vfit := P.vfit
      gbind := ?_
      buf := buf_of hl hBV.2 hcT' vcg' }, hBV.2⟩
  · have e : L.mem (L.wr s b v) (affA (L.curW s)) = L.mem s (affA (L.curW s)) :=
      eT _ hcH 3520#u64 (by simp) (by simp) (by simp)
    rw [ecur, ec, e]; exact P.curAff
  · have hr := B.rdCore hK (Locks := Locks) hcs
    have e : L.mem (L.wr s b v) (scCoreA (L.cscW s)) = L.mem s (scCoreA (L.cscW s)) :=
      vxu_keep hb hba hr.1 hr.2.1 v
    rw [ecsc, ec, e]; exact P.cscCore
  · intro h0
    have etm : L.mem (L.wr s b v) (tmA (L := L) (L.wr s b v)) = L.mem s (tmA (L := L) s) :=
      eN _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
    rw [etm] at h0 ⊢
    have hcC : L.cpu s ∈ Cs := P.bxi.1.choose_spec.choose_spec.cur
    have hm : L.mem s (tmA (L := L) s) ∈ T := (P.bxi.2.2.1.2.2.tm.min _ hcC).resolve_left h0
    have hmH := P.hT _ hm
    have ed : L.mem (L.wr s b v) (tdA (L.mem s (tmA (L := L) s))) = L.mem s (tdA (L.mem s (tmA (L := L) s))) :=
      eT _ hmH 3528#u64 (by simp) (by simp) (by simp)
    have eh : L.mem (L.wr s b v) (thA (L.mem s (tmA (L := L) s))) = L.mem s (thA (L.mem s (tmA (L := L) s))) :=
      eT _ hmH 3568#u64 (by simp) (by simp) (by simp)
    rw [ed, eh, ec]; exact P.tmc h0
  · intro t ht
    exact (eT t ht OwnMap.oVCPU (by simp [OwnMap.oVCPU]) (by simp [OwnMap.oVCPU]) (by simp [OwnMap.oVCPU])).trans
      (P.vof t ht)
  · rw [eRS]
    intro hi hhi
    rw [ek]
    refine ⟨(P.tab hi hhi).1, fun lo hlo h0 => ?_⟩
    rw [eAt hi hhi] at h0 ⊢
    exact (P.tab hi hhi).2 lo hlo h0
  · intro hi hhi
    rw [ek, eAt hi hhi]
    exact P.asid hi hhi
  · rw [ek]; exact P.asidSep
  · intro h0
    have hvK := P.vcK h0
    have hf := P.vfit h0
    have e : L.mem (L.wr s b v) vc = L.mem s vc :=
      vxu_keep hb hba (P.lay.vA vc hvK) (P.lay.vuser vc vc ⟨hvK, by unfold OwnMap.InW; omega⟩) v
    rw [e]; exact P.gbind h0

/-- **`huf` for `VxPreV`** from `hlk` [P] (module docstring). -/
theorem vxa_hufV (hK : RegionOKV K) (hU : UserOKV K) (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub)
    (hlk : ∀ (s : S) b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    ∀ s b v, VxPreV st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc Vc Ub s → b ∈ K.user → Aligned b →
      VxPreV st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc Vc Ub (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s := by
  intro s b v P hb hba
  have h := hlk s b v hb hba
  obtain ⟨P', hT'⟩ := vxa_userWr hK hU hl hF P.toVxPreR P.vty hb hba v h
  exact ⟨⟨P', hT'⟩, h, vx_sets_wr hK hU hb hba v h⟩

/-- **The `ARMVCPURun` exit as an `E2E.LocalPath` for `ownV` over `VxPreV`** (module docstring: no `huf`, no [W]). -/
def vxa_localPathV (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (hU : UserOKV K) (hLay : VxLay K) (m0 : U64 → U64) (stop w1 w2 w3 : U64)
    (hl : VcLink K Cs Nt OS Vc Ub) (hF : VcOK T Scs Z OS Vc Ub)
    (hg0 : ∀ g elr, hvc = some (g, elr) → g ≠ 0#u64)
    (hmA : ∀ s, VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (hlk : ∀ (s : S) b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  vxa_localPathG (Pre := VxPreV st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc Vc Ub) (stop := stop) (w1 := w1)
    (w2 := w2) (w3 := w3) (hvc := hvc) hmk hA hK hU hLay m0 (fun _ h => h.toVxPreR.toVxPre)
    (fun s a r P h hr => vxa_accR hA hw hK hg0 s a r P.toVxPreR h hr)
    (fun s a r P h hr => vxa_moveR hA hw hK hU hg0 hmA s a r P.toVxPreR h hr)
    (vxa_hufV hK hU hl hF hlk)

end

end Fl4ProofsA64.P2.PathObl
