/-
# P2 (AArch64 integration, P2-A64X gen 32): **the PageMap slot of `fl4LocPB` keeps P1's `MdbS`**

Architect 15:13Z, item 1. The PageMap slot (`pmSlotP`, `pm_localPathA`) writes one capability slot: the decode's
in-place `set_cap` of the invoked slot `p.slot`, a mapped small `Frame` cap over the slot's `Frame` cap (same object,
same kind; `CapRt.dec_frame_any`: the encoded cap decodes to a `Frame` cap). An accepted run is split as

* the prefix (`prefix_writes`, `IoPre.slot_keep`: no slot word);
* the decode (`dpm_runA3`, `P2/InvPmRunA.lean`): an error leaves the state alone; `Ok` is `set_thread_state` (the
  caller's `IoTW` words), **`set_cap` at `p.slot`** (two words, `set_cap_eq`) and `install_page` (the leaf `e`, a PTE
  word: region `.none`, `RegionOKP.none`);
* the reply (`invRep`): `reply_error_ku8` (the caller's `IoTW` words and user words) or `invRep_ok_ku8` at the layout
  with no user word (`IoTW` words only), `SchedOK` at the decode's end from `pmDecKeep`;
* `after_invocation` of `Ok ()` (no step) and `finish`, run on the store guarded to the non-slot words (`NSl`):
  `pmFinG`'s `FinOK` there, `syscall.finish.guard_resume`, then `guard_frame` of `R.syscall.finish`.

So every slot word but `p.slot`'s two cap words is kept, and those two hold the encoded `Frame` cap: the end state
agrees on the slot words with `s` after the two-word write (**`mem_wr2_congr`**). P1's five in-place `set_cap`
lemmas (`MdbLk` / `RngOneA64` / `KindA` / `NullLk` / `ClsA.set_cap`; Frame → Frame: non-null on both sides, neither a
range key, `isFrA`) give `MdbS` after the write, and `MdbS.keep` moves it to the end state. A declined run writes
the `IoDS` words (`FAULT_IP`, two node words: `io_narNS`), no slot word (**`LocalPath.mdbOfAcc`**).

* **`invTail_rest`**: the accepted tail after the plan check, step by step (`invTail_inv` stops at the check).
* **`inv_accMdbG`**: an accepted `handle_invocation_local` run keeps `MdbS` given its decode block (`FinOK` on the
  store guarded to `NSl`, and `MdbS` from the entry to the reply's end): the prefix, `after_invocation` and `finish`
  are shared with the Delete-with-PTE slot (`P2/MdbKeepDelA.lean`).
* **`pm_blkMdb`**: the PageMap decode block; **`pm_accMdb`**: an accepted PageMap run keeps `MdbS`;
  **`pmSlotP_mdb`**: the slot of `fl4LocPB` (`MdbKeepP`, so `MdbKeepP.toE` gives the `MdbKeepPE` form).

P2-Sync gen 4 (Architect 17:41Z, proofs only, every statement above unchanged): **`inv_accSl`** (the accepted run's
slot words are its decode block's end's, for any predicate `Φ` of that end; `inv_accMdbG` is its `MdbS` instance),
**`PmSl`** / **`pm_blkSl`** (the PageMap block's slot words: the entry's, or the entry's after the two-word `Frame`
write; `pm_blkMdb` now derives `MdbS` from it) and **`pm_accSl`**, for the edit form (`P2/MdbWirePDA.lean`).

Lemma hypotheses (no premise of any top-level theorem): `hS : SlotLayK` (from `EpochAP.slotLay`, as every slot) and,
as the ruling allows, the **state-free `hO : OSOK T Ω Sg K.slots`** (P1's slot-set facts the `set_cap` lemmas read:
alignment, fit, disjointness, no slot at 0). No new [J], [P] or [W]; `EpochAP`, `ExecPA`, `fl4LocPB` and
`serializable_fl4_localVP` are unchanged.
-/
import Fl4ProofsA64.P2.MdbKeepA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA Fl4ProofsA64.P2.E2EP
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own InW RegionOK)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section
open Classical

/-! ## Generic: declined runs off the slots, the two-word write -/

section gen
variable {own : (U64 → U64) → U64 → Owner U64 U64} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64}
  {User : U64 → Prop}

/-- **`MdbS` along a path from its accepted runs**: a declined run writes the `DS` words (`PathObl.dec`), no slot
word, so it keeps every slot's words (`MdbS.keep`). -/
theorem LocalPath.mdbOfAcc (P : E2E.LocalPath own cls ko User) (K : KLayout) (hS : SlotLayK K) (hz : NoZero P.p)
    (hD : ∀ s x, P.Pre s → P.DS s x → ¬ SlotWd K x)
    (hA : ∀ s a r, P.Pre s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
      @W7.R.ST.MdbS P.S P.st P.L K.slots s → @W7.R.ST.MdbS P.S P.st P.L K.slots r.2.1) :
    MdbKeepP K.slots P := by
  letI := P.L
  intro s a r hp h hM
  by_cases hac : P.Acc r.1
  · exact hA s a r hp h hac hM
  have hg := P.obl.dec hp h hac
  rw [P.isProg _ (Narrow.guard _ _ _) s (AltOf.pre hp) a] at hg
  refine W7.R.ST.MdbS.keep hM (osKeep_of_words hS fun b hb hsl => ?_)
  exact guard_frame (fun x hx => P.obl.aligned s x hp (Or.inr hx)) hz hg b hb fun hd => hD s b hp hd hsl

end gen

section wr2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Agreement survives the same two-word write** (at `x0` and `x0 + 8`). -/
theorem mem_wr2_congr {s x : S} {x0 w0 w1 b : U64} (h0 : Aligned x0) (h8 : Aligned (wa x0 8#u64))
    (hb : Aligned b) (e : L.mem x b = L.mem s b) :
    L.mem (L.wr (L.wr x x0 w0) (wa x0 8#u64) w1) b = L.mem (L.wr (L.wr s x0 w0) (wa x0 8#u64) w1) b := by
  by_cases e8 : wa x0 8#u64 = b
  · subst e8; rw [L.mem_wr_same h8, L.mem_wr_same h8]
  rw [mem_wr_ne' h8 hb e8, mem_wr_ne' h8 hb e8]
  by_cases e0 : x0 = b
  · subst e0; rw [L.mem_wr_same h0, L.mem_wr_same h0]
  rw [mem_wr_ne' h0 hb e0, mem_wr_ne' h0 hb e0, e]

/-- **`MdbS` after the in-place write of a `Frame` cap over a `Frame` cap** (P1's five `set_cap` lemmas). -/
theorem MdbS.set_frame {OS T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 OS) {s : S} (hM : W7.R.ST.MdbS st OS s)
    {x0 : U64} (hx : x0 ∈ OS) {fp rt asid va : U64} {fz : capability.FrameSize} {fd fm fe : Bool}
    (hc : W7.R.ST.capA st s x0 = .Frame fp fz rt fd fm fe asid va) (c : capability.Cap)
    (hcf : ∃ p sz r d m e a v, c = .Frame p sz r d m e a v) :
    W7.R.ST.MdbS st OS
      (L.wr (L.wr s x0 ⟨(CapRt.encodeF c).1⟩) (wa x0 8#u64) ⟨(CapRt.encodeF c).2⟩) := by
  obtain ⟨p, sz, r, d, m, e, a, v, rfl⟩ := hcf
  obtain ⟨p', sz', r', d', m', e', a', v', hdf⟩ := CapRt.dec_frame_any p sz r d m e a v
  have hd : capability.Cap.decode ⟨(CapRt.encodeF (.Frame p sz r d m e a v)).1⟩
      ⟨(CapRt.encodeF (.Frame p sz r d m e a v)).2⟩ = ok (.Frame p' sz' r' d' m' e' a' v') := by
    rw [CapRt.decode_eq]; exact congrArg ok hdf
  have nk : ∀ {c : capability.Cap}, W7.R.ST.isFrA c = true → ¬ W7.R.ST.RngKeyA c := fun h k => by
    rw [k.2.2] at h; cases h
  have k0 : ¬ W7.R.ST.RngKeyA (W7.R.ST.capA st s x0) := by rw [hc]; exact nk rfl
  have kk : W7.R.ST.RngKeyA (.Frame p' sz' r' d' m' e' a' v') ↔ W7.R.ST.RngKeyA (W7.R.ST.capA st s x0) :=
    ⟨fun k => absurd k (nk rfl), fun k => absurd k k0⟩
  obtain ⟨G, hM', hRO, hKd, hN, hC⟩ := hM
  have hG : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM'.members y).1 hy).1
  have hnc : (capability.Cap.Frame p' sz' r' d' m' e' a' v') ≠ .Null := fun h => by cases h
  have hc0 : W7.R.ST.capA st s x0 ≠ .Null := by rw [hc]; exact fun h => by cases h
  exact ⟨G, hM'.set_cap hO hx hd hnc hc0, hRO.set_cap hO hG hx hd kk (fun k => absurd k k0),
    hKd.set_cap hO hx hd kk (fun k => absurd k k0), hN.set_cap hO hx hd hnc, hC.set_cap hO hx hd kk
    (fun k => absurd k k0)⟩

end wr2

/-! ## The accepted PageMap run -/

section pm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}

/-- **The accepted tail after the plan check** (the steps `invTail_inv` leaves inside the tail). -/
theorem invTail_rest {s s' : S} {a a' : A} {t nx : U64} {info : msginfo.MessageInfo} {s1 s2 : S} {a1 : A}
    (hb : localinv.is_local_label info.label = ok true) (C : InvChk st ar s a t p nx s1 s2 a1)
    (h : invTail st ar s a t info p = ok (true, s', a')) :
    ∃ buf length cap y z x s5 a4, msg.lookup_ipc_buffer st s2 false t = ok buf ∧
      (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length)
        else ok info.length) = ok length ∧
      obj.Slot.cap st p.slot s2 = ok cap ∧
      syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y ∧
      invRep st t y.2.1 y.2.2 y.1 = ok z ∧
      syscall.after_invocation st ar z.1 z.2.1 z.2.2 = ok (x, s5, a4) ∧ syscall.finish st ar s5 a4 = ok (s', a') := by
  obtain ⟨hnx, hs1, hu, hi3, hi4, hb2, hb3⟩ := C
  unfold invTail at h
  simp only [hb, hnx, lift, bind_ok, hs1, hu, uncurry_apply_pair, ↓reduceIte] at h
  rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2), bind_ok, hi3, bind_ok] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi4, bind_ok] at h
  rw [io_consumed_ok s2, bind_ok] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte, hb2, hb3, bind_ok] at h
  obtain ⟨buf, ebuf, h⟩ := bind_eq_ok h
  obtain ⟨length, elen, h⟩ := bind_eq_ok h
  obtain ⟨cap, ecap, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, s3, a2⟩, ey, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s4, a3, r1⟩, ez, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨x, s5, a4⟩, ex, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s6, a5⟩, ef, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨buf, length, cap, (r, s3, a2), (s4, a3, r1), x, s5, a4, ebuf, elen, ecap, ey, ez, ex, ef⟩

/-- A user word is no slot word (`IoPre.region_kernel`). -/
theorem IoPre.user_nsl {Kl : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
    (P : IoPre st Kl T Cs Ω H Sg Rp Scs Nt Z Ac s) {b : U64} (hb : b ∈ Kl.user) : ¬ SlotWd Kl b :=
  fun ⟨_, hq⟩ => P.region_kernel (Or.inl (by rw [hq]; exact fun h => by cases h)) hb

/-- (P2-Sync gen 4) **An accepted invocation run ends with its decode block's slot words** (module docstring):
the prefix's current SC gives the write set `NSl` (`IoWr`, `io_narNS`); the block `hblk` (the decode and the reply on
`st`) gives `FinOK` on the store guarded to `NSl` and `Φ` at the reply's end; `after_invocation` of `Ok ()` takes no
step and `finish` (`guard_resume`, `R.syscall.finish`) keeps every slot word. -/
theorem inv_accSl (hA : P0.ArchTotal ar) {Kl : KLayout} {T Cs' Ω' Sg' Rp Scs Nt Ac' : Set U64}
    {H : Heap} {Z : U64 → Nat} {number : I64} {s s' : S} {a a' : A}
    (Pb : IoPre st Kl T Cs' Ω' H Sg' Rp Scs Nt Z Ac' s) {Rf : U64 → Prop}
    (hRn : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Rf (L.nodeAt s (L.cpu s) o)) {Φ : S → Prop}
    (hblk : IoWr st (NSl Kl) Z s → ∀ info nx s1 s2 a1 buf length cap y
      (z : S × A × core.result.Result Unit error.Exc), msg.msg_info st s (L.curW s) = ok info →
      InvChk st ar s a (L.curW s) p nx s1 s2 a1 → obj.Slot.cap st p.slot s2 = ok cap →
      syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y →
      invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      (z.2.2 = .Ok () ∧ FinOK (L := L) (guard st Rf (NSl Kl)) Rf (NSl Kl) ar s z.1 z.2.1) ∧ Φ z.1)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    ∃ z1, Φ z1 ∧ ∀ b, Aligned b → SlotWd Kl b → L.mem s' b = L.mem z1 b := by
  obtain ⟨info, emi, -, -, ht⟩ := handle_inv_inv h
  obtain ⟨nx, s1, s2, a1, hb, hnx, hs1, hu, hi3, hi4, -, hb2, hb3⟩ := invTail_inv ht
  have C : InvChk st ar s a (L.curW s) p nx s1 s2 a1 := ⟨hnx, hs1, hu, hi3, hi4, hb2, hb3⟩
  obtain ⟨buf, length, cap, y, z, x, s5, a4, -, -, hcap, hy, hz, hx, hf⟩ := invTail_rest hb C ht
  have w0 := prefix_writes ar hA Pb.tp Pb.np Pb.cT hs1 hu
  have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    have e1 : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
      w0.2.2 _ (field_aligned Pb.tA (by simp) (by simp)) (preW_tcb Pb.tA Pb.np Pb.cT (K := 3464#u64) (by simp) (by simp))
    rw [← e1]; exact (here_facts hb2).sc
  have hW : IoWr st (NSl Kl) Z s := (Pb.ioWrN (Locks := fun _ _ => True) (io_narNS Pb) hsc0).mono fun _ hb => ⟨hb.1.1, hb.2⟩
  obtain ⟨⟨hz2, F⟩, hMz⟩ := hblk hW info nx s1 s2 a1 buf length cap y z emi C hcap hy hz
  rw [hz2, syscall.after_invocation.ok_eq] at hx
  have ex := ok_inj_ff hx
  simp only [Prod.mk.injEq] at ex
  obtain ⟨-, rfl, rfl⟩ := ex
  have hfg : syscall.finish (guard st Rf (NSl Kl)) ar z.1 z.2.1 = ok (s', a') := by
    rw [syscall.finish.guard_resume ar z.1 z.2.1 (LT.nd_at (fun o h1 h2 => ⟨hRn o h1 h2, hW.nd o h1 h2⟩) F.k F.c)
      F.nd F.td F.rs F.ha F.hsw F.hfr F.hact F.hvc]
    exact hf
  have hi : interp (guard st Rf (NSl Kl)) ar R.syscall.finish z.1 z.2.1 = ok ((), s', a') := by
    rw [R.syscall.finish_eq, hfg, bind_tc_ok]
  exact ⟨z.1, hMz, fun b hb hsl => guard_frame (fun _ hx => hx.1) R.syscall.finish_nz hi b hb fun hx => hx.2 hsl⟩

/-- (gen 32) **An accepted invocation run keeps `MdbS` from its decode block** (module docstring; P2-Sync gen 4:
`inv_accSl` at `Φ := (MdbS s → MdbS ·)`). -/
theorem inv_accMdbG (hA : P0.ArchTotal ar) {Kl : KLayout} (hS : SlotLayK Kl) {T Cs' Ω' Sg' Rp Scs Nt Ac' : Set U64}
    {H : Heap} {Z : U64 → Nat} {number : I64} {s s' : S} {a a' : A}
    (Pb : IoPre st Kl T Cs' Ω' H Sg' Rp Scs Nt Z Ac' s) {Rf : U64 → Prop}
    (hRn : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Rf (L.nodeAt s (L.cpu s) o))
    (hblk : IoWr st (NSl Kl) Z s → ∀ info nx s1 s2 a1 buf length cap y
      (z : S × A × core.result.Result Unit error.Exc), msg.msg_info st s (L.curW s) = ok info →
      InvChk st ar s a (L.curW s) p nx s1 s2 a1 → obj.Slot.cap st p.slot s2 = ok cap →
      syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y →
      invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
      (z.2.2 = .Ok () ∧ FinOK (L := L) (guard st Rf (NSl Kl)) Rf (NSl Kl) ar s z.1 z.2.1) ∧
        (W7.R.ST.MdbS st Kl.slots s → W7.R.ST.MdbS st Kl.slots z.1))
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a'))
    (hM : W7.R.ST.MdbS st Kl.slots s) : W7.R.ST.MdbS st Kl.slots s' := by
  obtain ⟨z1, hz1, k⟩ := inv_accSl (Φ := fun z1 => W7.R.ST.MdbS st Kl.slots s → W7.R.ST.MdbS st Kl.slots z1)
    hA Pb hRn hblk h
  exact W7.R.ST.MdbS.keep (hz1 hM) (osKeep_of_words hS k)

variable (st) in
/-- (P2-Sync gen 4) **The slot words of a PageMap decode block's end `z`**: those of the entry `s`, or those of `s`
after the in-place write of a `Frame` cap at `slot` (`MdbS.set_frame`'s two words). -/
def PmSl (Kl : KLayout) (slot : U64) (s z : S) : Prop :=
  (∀ b, Aligned b → SlotWd Kl b → L.mem z b = L.mem s b) ∨
    ∃ c : capability.Cap, (∃ p' sz r d m e a v, c = .Frame p' sz r d m e a v) ∧
      ∀ b, Aligned b → SlotWd Kl b →
        L.mem z b = L.mem (L.wr (L.wr s slot ⟨(CapRt.encodeF c).1⟩) (wa slot 8#u64) ⟨(CapRt.encodeF c).2⟩) b

/-- (P2-Sync gen 4) **The PageMap decode block's slot words** (module docstring; gen 32's `pm_blkMdb` proof with the
conclusion stated on the slot words). -/
theorem pm_blkSl (hA : P0.ArchTotal ar) (hKP : RegionOKP K) {T0 Ω0 Sg0 : Set U64}
    (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) (hS : SlotLayK K.toKLayout) {s : S} {a : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) : PmSl st K.toKLayout p.slot s z.1 := by
  obtain ⟨-, hs1, hu, hi3, -, hb2, -⟩ := id C
  obtain ⟨fp, rt, asid, va, mp, x0, root, rasid, e, hcs, hcs2, hx0, -, hcx2, hcv2, hpe2, hpt, -, hRS, -, -, hsl,
    -, -⟩ := pm_s2A hA hE C
  have hq := hE.1.2.1
  have hG := hE.1.2.2
  have Pb := hq.1.1.1
  have P := Pb.ptU hG
  have N := io_narNS Pb
  have w0 := prefix_writes ar hA Pb.tp Pb.np Pb.cT hs1 hu
  have Hf := here_facts hb2
  -- the words a run writes that are no slot words
  have nR : ∀ r : U64, r.val < 384 → ¬ SlotWd K.toKLayout (regA (L.curW s) r) := fun r hr => (N.reg Pb.tA hr).2
  have nSt : NSl K.toKLayout (stA (L.curW s)) :=
    ⟨(Pb.stw (Locks := Locks)).2.1, N.curW _ (by rw [st_val]; omega) (by rw [st_val]; omega) (by rw [st_val]; omega)⟩
  have nT : ∀ b, IoTW (L.curW s) b → ¬ SlotWd K.toKLayout b := by
    rintro b (⟨r, hr, rfl⟩ | rfl)
    · exact nR r hr
    · exact nSt.2
  have ne : ¬ SlotWd K.toKLayout e := nsl_of_region (hKP.none e hpt) (fun _ h => by cases h)
  have nU : ∀ b, UserW K.ptU b → ¬ SlotWd K.toKLayout b := fun b hb => by
    rcases hb.2 with hu' | hp'
    · exact IoPre.user_nsl Pb hu'
    · exact nsl_of_region (hKP.none b hp') (fun _ h => by cases h)
  have Ent := P.entR (Locks := Locks) hW
  have I := IoS2.of_ent hA Ent hs1 hu Hf.sc
  have hct : L.curW s2 = L.curW s := I.cur
  have ha2 : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at hi3; exact ok_inj_ff hi3
  have hrun : L.mem s2 (stA (L.curW s)) = sched.TS_RESTART ∨ L.mem s2 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [I.st]; exact Ent.run
  have hK0 := SchedOK.of_sw I.F (by rw [hct]; exact Hf.sc) (by rw [hct]; exact Hf.nr)
  rw [hct] at hK0
  have hK : SchedOK (L := L) s2 (L.curW s) := hK0
  -- the prefix
  have kP : ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s2 b = L.mem s b := fun b hb ⟨_, hq'⟩ =>
    let ⟨h1, h2⟩ := OwnMap.region_slot_inv hq'
    Pb.slot_keep w0 h1 h2 hb
  -- the decode
  have hcap' : cap = .Frame fp .Small rt false mp false asid va := by
    rw [hcs2] at hcap; exact (ok_inj_ff hcap).symm
  subst hcap'
  obtain ⟨-, -, -, -, -, -, -, hlab, -, -⟩ := pm_core hq
  rw [(hlab info emi).1, decInv_eq_Pm] at hy
  unfold decPmG at hy
  have hc2 : sched.cur_thread st s2 = ok (L.curW s2) := cur_thread_ok s2
  simp only [hc2, bind_ok, ↓reduceIte] at hy
  have ha0 : msg.syscall_arg st s2 (L.curW s2) buf 0#u64 = ok (L.mem s2 (regA (L.curW s2) layout.reg.X2)) := by
    rw [sarg0_reg, reg_ok]
  have ha1 : msg.syscall_arg st s2 (L.curW s2) buf 1#u64 = ok (L.mem s2 (regA (L.curW s2) layout.reg.X3)) := by
    rw [sarg1_reg, reg_ok]
  have ha2' : msg.syscall_arg st s2 (L.curW s2) buf 2#u64 = ok (L.mem s2 (regA (L.curW s2) layout.reg.X4)) := by
    rw [sarg2_reg, reg_ok]
  have hpe : vspace.lookup_pt_slot st s2 root (L.mem s2 (regA (L.curW s2) layout.reg.X2)) =
      ok { slot := e, shift := vspace.PAGE_BITS } := by rw [hct]; exact hpe2
  have hout := post_of_ok (dpm_runA3 ar hA hc2 hx0 ha0 ha1 ha2' hcx2 hcv2 hpe) hy
  rw [hct] at hout
  -- the user words of the reply
  have tk : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → k.val ≠ 528 →
      L.mem s2 (wa (L.curW s) k) = L.mem s (wa (L.curW s) k) :=
    fun k h1 h2 h3 => w0.2.2 _ (field_aligned Pb.tA h1 h2) (preW_tcb Pb.tA Pb.np Pb.cT h1 h3)
  have hnd : ∀ o : U64, o.val < 4288 → ¬ UserW (KSU8 K.ptU) (L.nodeAt s2 (L.cpu s2) o) := fun o ho => by
    rw [I.cp, nodeAt_of_ksb I.k]; exact not_usu8 (P.node_notUser ho) (P.node_notSlot ho)
  have htf : ∀ k : U64, 224 ≤ k.val → k.val < 4096 → ¬ UserW (KSU8 K.ptU) (wa (L.curW s) k) := fun k h1 h2 =>
    not_usu8 (P.tcb_notUser (P.hT _ P.cT) h1 h2) (P.tcb_notSlot (P.hT _ P.cT) h1 h2)
  have hmx : ¬ UserW (KSU8 K.ptU) (maxA (L.mem s2 (scA (L.curW s)))) := by
    rw [← hct, I.F.i]
    exact not_usu8 (P.sc_notUser (P.hSc _ P.cscS) I.F.q.2.2.2.1) (P.sc_notSlot (P.hSc _ P.cscS) I.F.q.2.2.2.1)
  have O8 : UsrOK (L := L) (KSU8 K.ptU) s2 (L.curW s) := ⟨hnd, htf, hmx⟩
  -- the slot words along the run
  rcases hout with ⟨hy2, -, se, hse, -⟩ | ⟨hok, x1, x2, cp, cz, cr, cd, cm, ce, ca, cv, e', r', as', va', f', at',
    h1, h2, h3⟩
  · -- an error: the reply's error words
    obtain ⟨r, y2, a2⟩ := y
    simp only at hy2 hse hz
    subst hse
    rw [hy2] at hz
    unfold invRep at hz
    obtain ⟨q0, eq0, hz⟩ := bind_eq_ok hz
    cases ok_inj_ff hz
    obtain ⟨s6, es6, e6⟩ := bind_eq_ok eq0
    cases ok_inj_ff e6
    have O : UsrOK (L := L) K.ptU s2 (L.curW s) := ⟨fun o ho hu' => hnd o ho (usu_of_user8 hu'),
      fun k h1 h2 hu' => htf k h1 h2 (usu_of_user8 hu'), fun hu' => hmx (usu_of_user8 hu')⟩
    have hlb : msg.lookup_ipc_buffer st s2 true (L.curW s) = msg.lookup_ipc_buffer st s true (L.curW s) :=
      lookup_buf_keep Pb.tA true tk
    have kr := reply_error_ku8 hK O (KeepU.of_keepA (KeepA.refl ha2 hrun)) (fun b eb hne i hi => by
      have hw := hE.2.2.2.2.2.2 b (by rw [← hlb]; exact eb) hne i hi
      exact ⟨hw.1, Or.inl hw.2⟩) es6
    refine Or.inl fun b hb hsl => ?_
    rw [kr.mem hb (fun ht' => nT b ht' hsl) (fun hu' => nU b hu' hsl), kP b hb hsl]
  · -- `Ok`: the restart, the cap's update, the leaf, the reply
    have hL : Slot8 K.ptU := fun q hq' => ⟨P.lay.slot8 q hq', P.lay.slotf q hq'⟩
    have heU : UserW (KSU8 K.ptU) e := ⟨hRS.1, Or.inl (Or.inr hpt)⟩
    have kx := pmDecKeep ar hA hK O8 ha2 hrun hL hsl heU
      (dpmOut_ofA2 ar (dpmOut_ofA3 ar (Or.inr ⟨hok, x1, x2, cp, cz, cr, cd, cm, ce, ca, cv, e', r', as', va', f',
        at', h1, h2, h3⟩))) hok
    have Fx := kx.sched hK O8
    obtain ⟨r, y2, a2⟩ := y
    simp only at hok h3 hz kx Fx
    subst hok
    obtain ⟨-, kz⟩ := invRep_ok_ku8 (K := { K.toKLayout with user := ∅ }) Fx ⟨fun _ _ hu' => hu'.2,
      fun _ _ _ hu' => hu'.2, fun hu' => hu'.2⟩ (KeepU.of_keepA (KeepA.refl kx.2.1 kx.2.2)) hz
    have k1 := (KeepA.refl ha2 hrun).sts hK (Or.inl rfl) h1
    rw [W7.R.ST.set_cap_eq (CapRt.encode_eq _)] at h2
    cases ok_inj_ff h2
    obtain ⟨a'', ha''⟩ := post_of_ok (ip_st ar hA _ a1 _ e' r' as' va' f' at' false) h3
    have h0 := hO.al0 hsl
    have h8 := hO.al hsl (k := 8#u64) (by simp) (by simp)
    refine Or.inr ⟨.Frame cp cz cr cd cm ce ca cv, ⟨_, _, _, _, _, _, _, _, rfl⟩, fun b hb hsl => ?_⟩
    rw [kz.mem hb (fun ht' => nT b ht' hsl) (fun hu' => hu'.2)]
    have hne : e ≠ b := fun h' => ne (h' ▸ hsl)
    have hy2 : L.mem y2 b = L.mem (L.wr (L.wr x1 p.slot ⟨(CapRt.encodeF (.Frame cp cz cr cd cm ce ca cv)).1⟩)
        (wa p.slot 8#u64) ⟨(CapRt.encodeF (.Frame cp cz cr cd cm ce ca cv)).2⟩) b := by
      rcases ha'' with ha'' | ha'' <;> rw [Prod.mk.injEq] at ha'' <;> rw [ha''.1]
      · exact mem_wr_ne' hRS.1 hb hne
      · rw [mem_wr_ne' hRS.1 hb hne, mem_wr_ne' hRS.1 hb hne]
    rw [hy2]
    exact mem_wr2_congr h0 h8 hb ((k1.mem hb fun ht' => nT b ht' hsl).trans (kP b hb hsl))

/-- (gen 32) **The PageMap decode block keeps `MdbS`** (module docstring), with `FinOK` on the store guarded to the
non-slot words (P2-Sync gen 4: the slot words from `pm_blkSl`, then `MdbS.set_frame`). -/
theorem pm_blkMdb (hA : P0.ArchTotal ar) (hKP : RegionOKP K) {T0 Ω0 Sg0 : Set U64}
    (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) (hS : SlotLayK K.toKLayout) {s : S} {a : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (hW : IoWr st (NSl K.toKLayout) K.heap.scBits s)
    {info : msginfo.MessageInfo} {nx : U64} {s1 s2 : S} {a1 : A} {buf length : U64} {cap : capability.Cap}
    {y : (core.result.Result Unit error.Exc) × S × A} {z : S × A × core.result.Result Unit error.Exc}
    (emi : msg.msg_info st s (L.curW s) = ok info) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1)
    (hcap : obj.Slot.cap st p.slot s2 = ok cap)
    (hy : syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y)
    (hz : invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z) :
    (z.2.2 = .Ok () ∧ FinOK (L := L) (guard st (IoRSR st K.ptU Locks s) (NSl K.toKLayout)) (IoRSR st K.ptU Locks s)
      (NSl K.toKLayout) ar s z.1 z.2.1) ∧
      (W7.R.ST.MdbS st K.toKLayout.slots s → W7.R.ST.MdbS st K.toKLayout.slots z.1) := by
  refine ⟨?_, fun hM => ?_⟩
  · exact pmFinG (gS := guard st (IoRSR st K.ptU Locks s) (NSl K.toKLayout)) hA hE hW (SWr.of_W ⟨((hE.1.2.1.1.1.1).stw (Locks := Locks)).2.1, (io_narNS hE.1.2.1.1.1.1).curW _
      (by rw [st_val]; omega) (by rw [st_val]; omega) (by rw [st_val]; omega)⟩) hE.2.2.2.2.2.2 emi C hcap hy hz
  obtain ⟨fp, rt, asid, va, mp, hcs, hsl, -, -, -⟩ := pm_core hE.1.2.1
  rcases pm_blkSl hA hKP hO hS hE hW emi C hcap hy hz with k | ⟨c, hcf, k⟩
  · exact W7.R.ST.MdbS.keep hM (osKeep_of_words hS k)
  · exact W7.R.ST.MdbS.keep (MdbS.set_frame hO hM hsl
      (ok_inj_ff ((W7.R.ST.capA_eq (st := st) s p.slot).symm.trans hcs)) c hcf) (osKeep_of_words hS k)

/-- (P2-Sync gen 4) **An accepted PageMap run's slot words** are those of its decode block's end (`inv_accSl` at
`pm_blkSl`). -/
theorem pm_accSl (hA : P0.ArchTotal ar) (hKP : RegionOKP K) {T0 Ω0 Sg0 : Set U64}
    (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) (hS : SlotLayK K.toKLayout) {number : I64} {s s' : S} {a a' : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    ∃ z1, PmSl st K.toKLayout p.slot s z1 ∧ ∀ b, Aligned b → SlotWd K.toKLayout b → L.mem s' b = L.mem z1 b :=
  inv_accSl hA hE.1.2.1.1.1.1 (fun o h1 h2 => ((hE.1.2.1.1.1.1.ptU hE.1.2.2).ndR (Locks := Locks) o h1 h2).1)
    (fun hW _ _ _ _ _ _ _ _ _ _ emi C hcap hy hz => ⟨(pm_blkMdb hA hKP hO hS hE hW emi C hcap hy hz).1,
      pm_blkSl hA hKP hO hS hE hW emi C hcap hy hz⟩) h

/-- **An accepted PageMap run keeps `MdbS`** (module docstring; gen 32: `inv_accMdbG` at `pm_blkMdb`). -/
theorem pm_accMdb (hA : P0.ArchTotal ar) (hKP : RegionOKP K) {T0 Ω0 Sg0 : Set U64}
    (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) (hS : SlotLayK K.toKLayout) {number : I64} {s s' : S} {a a' : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a'))
    (hM : W7.R.ST.MdbS st K.toKLayout.slots s) : W7.R.ST.MdbS st K.toKLayout.slots s' :=
  inv_accMdbG hA hS hE.1.2.1.1.1.1
    (fun o h1 h2 => ((hE.1.2.1.1.1.1.ptU hE.1.2.2).ndR (Locks := Locks) o h1 h2).1)
    (fun hW _ _ _ _ _ _ _ _ _ _ emi C hcap hy hz => pm_blkMdb hA hKP hO hS hE hW emi C hcap hy hz) h hM

end pm

/-! ## The PageMap slot -/

section slot
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The PageMap slot of `fl4LocPB` keeps `MdbS`** (module docstring; `hO` is P1's state-free slot-set fact). -/
theorem pmSlotP_mdb (i : InvArgP S) (K : KLayoutP) (m : U64 → U64) (hK : ROKP K) (hS : SlotLayK K.toKLayout)
    {T0 Ω0 Sg0 : Set U64} (hO : W7.R.ST.OSOK T0 Ω0 Sg0 K.toKLayout.slots) :
    MdbKeepP K.toKLayout.slots
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK) := by
  show MdbKeepP K.toKLayout.slots (pmSlotP st ar hA hm i K m hK)
  unfold pmSlotP
  by_cases h : PmPremP st i K m
  · rw [dif_pos h]
    refine LocalPath.mdbOfAcc _ K.toKLayout hS (pm_noZero i.number i.p) ?_ ?_
    · intro s x hp hx
      have hp' : PmPreG st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m s := hp
      have N := io_narNS hp'.1.2.1.1.1.1
      rcases hx with rfl | rfl | rfl
      · exact (N.reg hp'.1.2.1.1.1.1.tA (by simp [layout.reg.FAULT_IP])).2
      · exact (N.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
      · exact (N.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2
    · intro s a r hp hr hac hM
      obtain ⟨b, s', a'⟩ := r
      change b = true at hac
      subst hac
      change syscall.handle_invocation_local st ar s a i.number i.p = ok (true, s', a') at hr
      change W7.R.ST.MdbS st _ s at hM
      change W7.R.ST.MdbS st _ s'
      exact pm_accMdb hA hK.1 hO hS hp hr hM
  · rw [dif_neg h]
    intro s a r hp
    exact hp.elim

end slot

end

end Fl4ProofsA64.P2.E2EVA
