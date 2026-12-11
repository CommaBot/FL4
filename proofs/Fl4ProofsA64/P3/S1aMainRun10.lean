import Fl4ProofsA64.P3.S1aMainStep10Pre
import Fl4ProofsA64.P3.S1aAvoids
import Fl4ProofsA64.P3.S1aMain10
import Fl4ProofsA64.P3.S1aMainSeam67Of
import Fl4ProofsA64.P1.S1aBlkScq
import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P3.S1aMainRunBase
import Fl4ProofsA64.P3.S1aMainUsrApart

/-!
P3 (aarch64, W36 slot 1): **mainline step 10 as a step of the run, from the exit of entry 8** (`main_run_10_of`).

Step 9 (`main_run_9_step`), then the root thread's user step (its `CAP` register := `1002`, the new endpoint's slot) and `SysWait`: `rc_wait_step`
with every premise discharged from step 9's exit, so this is also the **joint witness** of `rc_wait_step`'s premises on the main line.

Premises: those of `main_run_9_step` (`MainRun8Post`, `MIN_BUDGET ≤ sl`, the clock). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "EP" => (bwv (UTb + 8192))

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- The parameters at the exit of step 10: no thread is ready at priority 255. -/
abbrev mainP10 (sl : U64) (y5 : BS) : MainP := (mainP8 sl y5).withV { (mainP8 sl y5).vals with vQ255 := 0#u64 }

/-- **A word of the endpoint object** is in no `OS` slot. -/
theorem os_apart_ep {H : Heap} {OS : Set U64} (hok : HeapOK H) (hsp : SlotPlaced H OS) {e w : U64} (he : H e = some .ep)
    (h1 : e.val ≤ w.val) (h2 : w.val < e.val + 16) : ∀ z ∈ OS, ¬ (z.val ≤ w.val ∧ w.val < z.val + 32) := by
  intro z hz ⟨l1, l2⟩
  obtain ⟨-, q, k, hq, hlo, hhi, -, hk⟩ := hsp z hz
  by_cases hqe : q = e
  · subst hqe
    rw [he] at hq
    cases hq
    rcases hk with hk | ⟨z', hk⟩ <;> cases hk
  · have d := hok.disj q k e .ep hq he hqe
    have e4 : (HKind.ep).bits = 4 := rfl
    rw [e4] at d
    omega

/-- **The words step 10 writes, as places**: the two TCB windows, the core node, the endpoint. -/
theorem waitW_cases {x : BS} {T : Set U64} (hE : EpPlaced T EP) {rt t b : U64} (hr : TcbAddr rt) (ht : TcbAddr t)
    (h : WaitW bst x rt t EP b) :
    (∃ K : U64, K.val < 4096 ∧ 3328 ≤ K.val ∧ (b = wa rt K ∨ b = wa t K)) ∨
    (∃ o : U64, o.val < 4288 ∧ (o = layout.node.SCHED_ACTION ∨ ChooseSwitchOff o.val) ∧ b = bL.nodeAt x (bL.cpu x) o) ∨
    (UTb + 8192 ≤ b.val ∧ b.val < UTb + 8192 + 16) := by
  have vE : (EP).val = UTb + 8192 := bwv_val (by norm_num)
  have R : ∀ K : U64, K.val < 4096 → 3328 ≤ K.val → b = wa rt K → _ := fun K a c e =>
    (Or.inl ⟨K, a, c, Or.inl e⟩ : (∃ K : U64, K.val < 4096 ∧ 3328 ≤ K.val ∧ (b = wa rt K ∨ b = wa t K)) ∨
      (∃ o : U64, o.val < 4288 ∧ (o = layout.node.SCHED_ACTION ∨ ChooseSwitchOff o.val) ∧ b = bL.nodeAt x (bL.cpu x) o) ∨
      (UTb + 8192 ≤ b.val ∧ b.val < UTb + 8192 + 16))
  have Tt : ∀ K : U64, K.val < 4096 → 3328 ≤ K.val → b = wa t K → _ := fun K a c e =>
    (Or.inl ⟨K, a, c, Or.inr e⟩ : (∃ K : U64, K.val < 4096 ∧ 3328 ≤ K.val ∧ (b = wa rt K ∨ b = wa t K)) ∨
      (∃ o : U64, o.val < 4288 ∧ (o = layout.node.SCHED_ACTION ∨ ChooseSwitchOff o.val) ∧ b = bL.nodeAt x (bL.cpu x) o) ∨
      (UTb + 8192 ≤ b.val ∧ b.val < UTb + 8192 + 16))
  rcases h with (h | h | h | h | h | h | h | h) | (⟨w, hw, h | h⟩ | h | ⟨o, ho, hlt, -, h⟩)
  · rw [stA_eq] at h; exact R _ (by simp) (by simp) h
  · exact R _ (by simp) (by simp) h
  · exact R _ (by simp) (by simp) h
  · exact Or.inr (Or.inl ⟨_, by rw [act_val]; omega, Or.inl rfl, h⟩)
  · exact R 3496#u64 (by simp) (by simp) h
  · exact R 3504#u64 (by simp) (by simp) h
  · refine Or.inr (Or.inr ?_); rw [h, epHeadA_val, vE]; omega
  · refine Or.inr (Or.inr ?_); rw [h, epTSA_val hE, vE]; omega
  · have hw' : w = t ∨ w = rt := by simpa using hw
    rcases hw' with rfl | rfl
    · exact Tt 3480#u64 (by simp) (by simp) h
    · exact R 3480#u64 (by simp) (by simp) h
  · have hw' : w = t ∨ w = rt := by simpa using hw
    rcases hw' with rfl | rfl
    · exact Tt 3488#u64 (by simp) (by simp) h
    · exact R 3488#u64 (by simp) (by simp) h
  · rw [inqA_eq] at h; exact Tt _ (by simp) (by simp) h
  · exact Or.inr (Or.inl ⟨o, hlt, Or.inr ho, h⟩)

/-- **The one write-set obligation of step 10**: `WaitW` but `CONSUMED` lies in `wait10R`. -/
theorem wait10_sub {x : BS} {T : Set U64} (hE : EpPlaced T EP) (hN : NodePlaced bst T x (bL.cpu x)) (kx : bL.ksb x = KB)
    (cx : bL.cpu x = 0#u64) {b : U64} (h : WaitW bst x RT TT EP b) (hc : b ≠ bL.nodeA x layout.node.CONSUMED) : InR wait10R b.val := by
  have pt : ∀ lo len : Nat, (lo, len) ∈ wait10R → lo ≤ b.val → b.val < lo + len → InR wait10R b.val := fun lo len m a c => ⟨(lo, len), m, a, c⟩
  have vE : (EP).val = UTb + 8192 := bwv_val (by norm_num)
  have vr : ∀ K : U64, K.val < 4096 → (wa RT K).val = RTb + K.val := fun K hK => by
    rw [waV (by rw [show (RT).val = RTb from vRT]; omega), show (RT).val = RTb from vRT]
  have vt : ∀ K : U64, K.val < 4096 → (wa TT K).val = UTb + 4096 + K.val := fun K hK => by
    rw [waV (by rw [vTT]; omega), vTT]
  have node : ∀ o : U64, o.val < 4288 → (o.val = 16 ∨ ChooseSwitchOff o.val) → b = bL.nodeAt x (bL.cpu x) o → InR wait10R b.val := by
    intro o ho hoff e
    have h40 : o.val ≠ 40 := fun h => hc (by
      rw [e, show o = layout.node.CONSUMED from UScalar.eq_of_val_eq (by rw [h]; simp [layout.node.CONSUMED])]; rfl)
    have v : b.val = KBn + 223488 + o.val := by
      have hb : bL.nodeBase x 0#u64 = KBn + 223488 := by unfold LawfulStore.nodeBase; rw [kx]; simp
      rw [e, nodeAt_val hN ho, cx, hb]
    unfold ChooseSwitchOff at hoff
    have : o.val = 0 ∨ (16 ≤ o.val ∧ o.val < 32 ∧ (o.val = 16 ∨ o.val = 24)) ∨ o.val = 56 ∨ o.val = 80 ∨ o.val = 120 ∨ o.val = 128 ∨ 136 ≤ o.val := by omega
    rcases this with h | ⟨h1, h2, -⟩ | h | h | h | h | h
    · exact pt (KBn + 223488) 8 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 16) 16 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 56) 8 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 80) 8 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 120) 16 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 120) 16 (by decide) (by omega) (by omega)
    · exact pt (KBn + 223488 + 136) 4152 (by decide) (by omega) (by omega)
  have r3 : ∀ K : U64, K.val < 4096 → (3328 ≤ K.val ∧ K.val < 3344 ∨ 3360 ≤ K.val ∧ K.val < 3368 ∨ 3480 ≤ K.val ∧ K.val < 3512) →
      b = wa RT K → InR wait10R b.val := fun K hK hr e => by
    have v : b.val = RTb + K.val := by rw [e, vr K hK]
    rcases hr with h | h | h
    · exact pt (RTb + 3328) 16 (by decide) (by omega) (by omega)
    · exact pt (RTb + 3360) 8 (by decide) (by omega) (by omega)
    · exact pt (RTb + 3480) 32 (by decide) (by omega) (by omega)
  have t3 : ∀ K : U64, K.val < 4096 → (3480 ≤ K.val ∧ K.val < 3496) → b = wa TT K → InR wait10R b.val := fun K hK hr e => by
    have v : b.val = UTb + 4096 + K.val := by rw [e, vt K hK]
    exact pt (UTb + 4096 + 3480) 16 (by decide) (by omega) (by omega)
  rcases h with (h | h | h | h | h | h | h | h) | (⟨w, hw, h | h⟩ | h | ⟨o, ho, hlt, -, h⟩)
  · rw [stA_eq] at h; exact r3 _ (by simp) (by simp) h
  · exact r3 _ (by simp) (by simp) h
  · exact r3 _ (by simp) (by simp) h
  · exact node _ (by rw [act_val]; omega) (Or.inl act_val) h
  · exact r3 3496#u64 (by simp) (by simp) h
  · exact r3 3504#u64 (by simp) (by simp) h
  · have v : b.val = UTb + 8192 := by rw [h, epHeadA_val, vE]
    exact pt (UTb + 8192) 16 (by decide) (by omega) (by omega)
  · have v : b.val = UTb + 8192 + 8 := by rw [h, epTSA_val hE, vE]
    exact pt (UTb + 8192) 16 (by decide) (by omega) (by omega)
  · have hw' : w = TT ∨ w = RT := by simpa using hw
    rcases hw' with rfl | rfl
    · exact t3 3480#u64 (by simp) (by simp) h
    · exact r3 3480#u64 (by simp) (by simp) h
  · have hw' : w = TT ∨ w = RT := by simpa using hw
    rcases hw' with rfl | rfl
    · exact t3 3488#u64 (by simp) (by simp) h
    · exact r3 3488#u64 (by simp) (by simp) h
  · rw [inqA_eq] at h
    have v : b.val = UTb + 4096 + 3592 := by rw [h, vt _ (by simp)]; simp
    exact pt (UTb + 4096 + 3592) 8 (by decide) (by omega) (by omega)
  · exact node o hlt (Or.inr ho) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **Steps 9 and 10 as steps of the run, from the exit of entry 8** (module docstring): step 9's post-condition, then step 10's. -/
theorem main_run_10_of {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {y4 y5 z y y8 : BS}
    (P : MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (g9 : S1aG BS) (y9 : BS) (a9 : WA) (y10 : BS),
      MainRun9Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 g9 y9 a9 ∧
      MainRun10Post r mt sl uw Re bits a Pp g9 (mainP10 sl y5) EP y9 y10 := by
  have M : Main8 g3.H (mainP8 sl y5) y8 := P.2.2.2.2.2.2.2.2
  obtain ⟨g9, y9, a9, P9⟩ := main_run_9_step P hsl ha
  obtain ⟨-, run9, exit9, -, -, R9, hSP, hEP, hEPn, other, old9, keep, ttw, slEp, hhd9, hts9, -, epOut, k9, c9, slNew9, -⟩ := id P9
  have htc : g9.H.tcbs = g3.H.tcbs := by
    ext u
    show g9.H u = some .tcb ↔ g3.H u = some .tcb
    by_cases hu : u = EP
    · rw [hu, hEP, hEPn]; simp
    · rw [other u hu]
  have R : RunCtx bst g9.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y9 := htc ▸ R9
  obtain ⟨Q9, R9q, sq9⟩ := sqi_of_exit exit9
  have hTP : TcbPlaced g9.H.tcbs := sq9.tcbs
  have hrT : RT ∈ g9.H.tcbs := R.inT
  have htT : TT ∈ g9.H.tcbs := htc ▸ M.tIn
  have hT : TcbAddr RT := R.taddr
  have htta : TcbAddr TT := hTP _ htT
  have vr : (RT).val = RTb := vRT
  have vt : (TT).val = UTb + 4096 := vTT
  have vE : (EP).val = UTb + 8192 := bwv_val (by norm_num)
  have tt_align : (TT).val % 4096 = 0 := by rw [vt]
  obtain ⟨M9, -, ID9, -, KDT9, KCD9⟩ := layout3_boot (t := TT) (sl := sl) (y := y9) tt_align (by rw [vt]; omega) (by rw [vt]; norm_num) k9 c9
  -- the root thread's user step: `CAP := 1002`
  set rl : List (U64 × U64) := [(layout.reg.CAP, 1002#u64)] with erl
  have capv : layout.reg.CAP.val = 0 := by simp [layout.reg.CAP, layout.reg.X0]
  have fipv : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have hr : ∀ p ∈ rl, p.1.val < 37 := fun p hp => by
    rw [erl, List.mem_singleton] at hp; rw [hp, capv]; omega
  have hne : ∀ p ∈ rl, p.1.val ≠ 34 := fun p hp => by
    rw [erl, List.mem_singleton] at hp; rw [hp, capv]; omega
  obtain ⟨us, eus⟩ : ∃ us, us = usrS4 RT y9 [] rl := ⟨_, rfl⟩
  obtain ⟨x, ex⟩ : ∃ x, x = rcPre us RT := ⟨_, rfl⟩
  have wU : WritesIn bst y9 x (UsrAW [] rl RT) := by rw [ex, eus]; exact usr_writes hT (by simp) hr y9
  have kx : bL.ksb x = KB := wU.1.trans k9
  have cx : bL.cpu x = 0#u64 := wU.2.1.trans c9
  have uv_ : ∀ b, UsrAW [] rl RT b → b.val = RTb + 256 ∨ b.val = RTb + 528 := by
    rintro b (⟨p, hp, -⟩ | ⟨p, hp, e⟩ | e)
    · simp at hp
    · rw [erl, List.mem_singleton] at hp
      subst hp
      have h : b.val = (RT).val + 256 + 8 * layout.reg.CAP.val := by rw [e]; exact Endp.regA_val hT (i := layout.reg.CAP) (by omega)
      exact Or.inl (by omega)
    · have h : b.val = (RT).val + 256 + 8 * layout.reg.FAULT_IP.val := by
        rw [e]; exact Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
      exact Or.inr (by omega)
  have kU : ∀ b : U64, Aligned b → b.val ≠ RTb + 256 → b.val ≠ RTb + 528 → bL.mem x b = bL.mem y9 b := fun b ab h1 h2 =>
    wU.2.2 b ab (fun h => (uv_ b h).elim h1 h2)
  have Ru : RunCtx bst g9.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) us := by rw [eus]; exact R.usrReg hTP hr
  have exw : x = bL.wr us (Endp.regA RT layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem us (regWA RT layout.reg.NEXT_IP)) 4#u64) := ex
  have Rx : RunCtx bst g9.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) x := exw ▸ Ru.wrFip _
  -- the entry state after the user step, and the chain at `x`
  have ni : bL.idleW y9 ≠ bL.curW y9 := by rw [R.cur]; exact R.nidle
  have hW : ∀ b ∈ (∅ : Set U64), b ∈ g9.Uq ∧ FrBw g9.H g9.OS b ∧ FrCw bst g9.OS y9 b := fun b hb => absurd hb (by simp)
  have w0 : WritesIn bst y9 y9 (fun b => b ∈ (∅ : Set U64)) := WritesIn.refl _ _
  have u : UserRegs bst g9.H.tcbs y9 us := by rw [eus]; exact usrReg_userRegs hrT hr y9
  have uv : UserVcpu bst g9.Vc us us := UserVcpu.refl _
  have E0 := S1aExitState.user exit9 ni hW w0 hSP
  have E2 := (S1aEntryState.userVcpu (S1aEntryState.userRegs E0 u).1 uv).1
  have ux : UserRegs bst g9.H.tcbs us x := by
    rw [exw]; exact UserRegs.step (UserRegs.refl us) hrT (r := layout.reg.FAULT_IP) (by omega) (ut_set_regA us RT layout.reg.FAULT_IP _)
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := (S1aEntryState.userRegs E2 ux).1
  have blk := D.ch.blk
  obtain ⟨⟨Q, Rq, sq⟩, hB, hX, hSC, hSg⟩ := D.ch.blk
  have hcC : bL.cpu x ∈ g9.Cs := sq.cur
  have hN : NodePlaced bst g9.H.tcbs x (bL.cpu x) := sq.nodes _ hcC
  -- the endpoint's placement
  have out : ∀ b, Aligned b → InObj EP .ep b → OutsideObjs bst g9.H.tcbs g3.Cs x b ∧ b ∉ g9.H.omega := fun b ab hi =>
    ⟨htc.symm ▸ (epOut b ab hi).1.ksb (wU.1), (epOut b ab hi).2⟩
  have h03 : (0#u64 : U64) ∈ g3.Cs := by
    obtain ⟨Q8, R8q, sq8⟩ := sqi_of_exit P.2.2.1
    exact M.cpu0 ▸ sq8.cur
  have KDTx : KsDisj (wa KB layout.ks.DOMAIN_TIME) (bwv (IB : U64).val) RT TT (bwv RRb) := by
    have h := KDT9
    rw [k9] at h
    exact h
  obtain ⟨hE, heN, heO, hdtA, hdtW⟩ := main10_geom (x := x) kx cx h03 hTP out KDTx
  -- `MainOld` at `x`
  have ro : RegOff (mainP8 sl y5) y9 :=
    { cn := M.dRsc.cnR, sc := M.dSc.scR, node := (M.dRsc.node_congr (k9.trans M.ksb.symm) (c9.trans M.cpu0.symm)).nR }
  have D9 : MainDisj bst y9 RT TT (bwv SCb) (bwv RRb) := M.dRsc.node_congr (k9.trans M.ksb.symm) (c9.trans M.cpu0.symm)
  have idR : (mainP8 sl y5).idl.val + 4096 ≤ RTb ∨ RTb + 4096 ≤ (mainP8 sl y5).idl.val := by
    have h : (mainP8 sl y5).idl.val + 4096 ≤ (RT).val ∨ (RT).val + 4096 ≤ (mainP8 sl y5).idl.val := ID9.ir
    omega
  have hWpin : ∀ b, Aligned b → UsrAW [] rl (mainP8 sl y5).r b → ¬ MainPinOld (mainP8 sl y5) y9 b := by
    intro b _ hu
    have hv := uv_ b hu
    have scR : (mainP8 sl y5).sc.val + 128 ≤ RTb ∨ RTb + 4096 ≤ (mainP8 sl y5).sc.val := vr ▸ M.dSc.scR
    have rscR : (mainP8 sl y5).rsc.val + 128 ≤ RTb ∨ RTb + 4096 ≤ (mainP8 sl y5).rsc.val := vr ▸ M.dRsc.scR
    have cnR : (mainP8 sl y5).cn.val + 2 ^ 18 ≤ RTb ∨ RTb + 4096 ≤ (mainP8 sl y5).cn.val := vr ▸ M.dRsc.cnR
    have er : (mainP8 sl y5).r.val = RTb := vr
    refine notPinOld_of ⟨by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)
      (fun o ho e => by
        have h3 : (bL.nodeAt y9 (bL.cpu y9) o).val < (RT).val ∨ (RT).val + 4096 ≤ (bL.nodeAt y9 (bL.cpu y9) o).val := D9.nR o ho
        rw [e] at h3
        omega)
      (fun e => by
        have h3 : (wa (bL.ksb y9) layout.ks.DOMAIN_TIME).val < (RT).val ∨ (RT).val + 4096 ≤ (wa (bL.ksb y9) layout.ks.DOMAIN_TIME).val :=
          KDT9.kr
        rw [← e] at h3
        omega)
      (fun e => by
        have h3 : (wa (bL.ksb y9) layout.ks.CUR_DOMAIN).val < (RT).val ∨ (RT).val + 4096 ≤ (wa (bL.ksb y9) layout.ks.CUR_DOMAIN).val :=
          KCD9.kr
        rw [← e] at h3
        omega)
  have oldx : MainOld g9.H (mainP8 sl y5) x := by
    rw [ex, eus]
    exact MainOld.usr (T := g9.H.tcbs) old9 hT (by simp) hr hWpin (by simp) ro R.placed
      { tr := (mainFit_boot TT sl).tr, ti := (mainFit_boot TT sl).ti, scFit := (mainFit_boot TT sl).scFit,
        rscFit := (mainFit_boot TT sl).rscFit, cnFit := (mainFit_boot TT sl).cnFit }
  -- the rest of step 9's exit read at `x`
  have ttx : ∀ F : U64, (224 ≤ F.val ∨ F.val % 32 = 0 ∨ F.val % 32 = 8) → F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3584 →
      bL.mem x (wa TT F) = bL.mem y8 (wa TT F) := fun F h1 h2 h3 h4 => by
    have v : (wa TT F).val = UTb + 4096 + F.val := by rw [waV (by have := htta.fits; omega), vt]
    have lt : RTb + 4096 ≤ UTb := by norm_num
    exact (kU _ (by unfold Aligned; omega) (by omega) (by omega)).trans (ttw F h1 h2 h3 h4)
  have vc : (bwv RRb).val = RRb := vRR
  have cnRR : RRb + 2 ^ 18 ≤ RTb ∨ RTb + 4096 ≤ RRb := by
    have h := M.dRsc.cnR
    change (bwv RRb).val + 2 ^ 18 ≤ (RT).val ∨ (RT).val + 4096 ≤ (bwv RRb).val at h
    rwa [vc, vr] at h
  have cnx : ∀ k : Nat, k < 8192 → ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
      bL.mem x (wa (bwv (RRb + 32 * k)) o) = bL.mem y9 (wa (bwv (RRb + 32 * k)) o) := fun k hk o ho h8 => by
    have lt := cnRR
    have fitR : RRb + 2 ^ 18 ≤ 2 ^ 64 := by norm_num
    have al : RRb % 8 = 0 := by norm_num
    have sv : (bwv (RRb + 32 * k)).val = RRb + 32 * k := bwv_val (by omega)
    have v : (wa (bwv (RRb + 32 * k)) o).val = RRb + 32 * k + o.val := by rw [waV (by omega), sv]
    exact kU _ (by unfold Aligned; omega) (by omega) (by omega)
  have capx : ∀ k : Nat, k < 8192 → capA bst x (bwv (RRb + 32 * k)) = capA bst y9 (bwv (RRb + 32 * k)) := fun k hk => by
    have h0 : wa (bwv (RRb + 32 * k)) 0#u64 = bwv (RRb + 32 * k) := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    have a := cnx k hk 0#u64 (by simp) (by simp)
    rw [h0] at a
    unfold capA
    rw [a, cnx k hk 8#u64 (by simp) (by simp)]
  have slotv : ∀ k : U64, k.val < 8192 → mainSlot (bwv RRb) k = bwv (RRb + 32 * k.val) := fun k hk => by
    apply UScalar.eq_of_val_eq
    have fitR : RRb + 2 ^ 18 ≤ 2 ^ 64 := by norm_num
    rw [mainSlot_val (by rw [vc]; omega) (by omega), vc, bwv_val (by omega)]
  have slNewx : capA bst x (mainSlot (bwv RRb) 1001#u64) = .Thread TT := by
    rw [slotv 1001#u64 (by simp), capx _ (by simp), ← slotv 1001#u64 (by simp)]; exact slNew9
  have tt3 : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3584 → bL.mem x (wa TT K) = bL.mem y8 (wa TT K) :=
    fun K a b c d => ttx K (Or.inl a) b c d
  have xst : bL.mem x (stA TT) = sched.TS_RUNNING := by
    rw [stA_eq, tt3 _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact M.tState
  have xinq : bL.mem x (inqA TT) = sched.Q_QUEUED := by
    rw [inqA_eq, tt3 _ (by simp) (by simp) (by simp) (by simp), ← inqA_eq]; exact M.tInq
  have xty : bL.mem x (yieldA TT) = 0#u64 := (tt3 3472#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tYield
  have xsc : bL.mem x (scA TT) = (mainP8 sl y5).sc := (tt3 3464#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tSc
  have xpt : bL.mem x (prioA TT) = 255#u64 := (tt3 3448#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tPrio
  have cpu8 : bL.cpu y8 = bL.cpu x := M.cpu0.trans cx.symm
  have xat : bL.mem x (affA TT) = bL.cpu x :=
    ((tt3 3520#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tAff).trans cpu8
  have xfl : bL.mem x (wa TT 3456#u64) = 0#u64 := (tt3 3456#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tFlags
  have xprv : bL.mem x (prevA .Sched TT) = 0#u64 :=
    (tt3 3488#u64 (by simp) (by simp) (by simp) (by simp)).trans M.q255.prev
  have xnxt : bL.mem x (nextA .Sched TT) = 0#u64 :=
    (tt3 3480#u64 (by simp) (by simp) (by simp) (by simp)).trans M.q255.next
  have slot0 : slotIdx TT 0#u64 = wa TT 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by rw [vt]; norm_num) (by simp), Endp.tw_val htta (by simp)]; simp
  have slot2 : slotIdx TT 2#u64 = wa TT 64#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by rw [vt]; norm_num) (by simp), Endp.tw_val htta (by simp)]; simp
  have wsum : ∀ a b c : U64, a.val + b.val = c.val → c.val < 4096 → wa (wa TT a) b = wa TT c := fun a b c h hc => by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val htta (by omega), Endp.tw_val htta hc]
    have := htta.fits
    generalize (TT).val = tv at this ⊢
    simp [U64.size_def, U64.numBits]; omega
  have e8 : wa (slotIdx TT 0#u64) 8#u64 = wa TT 8#u64 := by rw [slot0]; exact wsum _ _ _ (by simp) (by simp)
  have e72 : wa (slotIdx TT 2#u64) 8#u64 = wa TT 72#u64 := by rw [slot2]; exact wsum _ _ _ (by simp) (by simp)
  have xcn0 : bL.mem x (slotIdx TT 0#u64) = bL.mem y8 (slotIdx TT 0#u64) ∧
      bL.mem x (wa (slotIdx TT 0#u64) 8#u64) = bL.mem y8 (wa (slotIdx TT 0#u64) 8#u64) := by
    rw [e8, slot0]
    exact ⟨ttx _ (Or.inr (Or.inl (by simp))) (by simp) (by simp) (by simp),
      ttx _ (Or.inr (Or.inr (by simp))) (by simp) (by simp) (by simp)⟩
  have xbuf0 : bL.mem x (slotIdx TT 2#u64) = bL.mem y8 (slotIdx TT 2#u64) ∧
      bL.mem x (wa (slotIdx TT 2#u64) 8#u64) = bL.mem y8 (wa (slotIdx TT 2#u64) 8#u64) := by
    rw [e72, slot2]
    exact ⟨ttx _ (Or.inr (Or.inl (by simp))) (by simp) (by simp) (by simp),
      ttx _ (Or.inr (Or.inr (by simp))) (by simp) (by simp) (by simp)⟩
  have xtcn : capA bst x (slotIdx TT 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    have h := M.tCn
    unfold capA at h ⊢
    rw [xcn0.1, xcn0.2]
    exact h
  have xbuf : capA bst x (slotIdx TT 2#u64) = .Null := by
    have h := M.tNoBuf
    unfold capA at h ⊢
    rw [xbuf0.1, xbuf0.2]
    exact h
  -- the root thread's words
  have xrsc : bL.mem x (scA RT) = bwv SCb := Rx.scw
  have x3368 : bL.mem x (wa RT 3368#u64) = 0#u64 := oldx.rBntfn
  -- the scheduler queue
  have hTPx : TcbPlaced g9.H.tcbs := sq.tcbs
  have headx : (bL.rqQ x (bL.cpu x) 255#u64).head = TT := oldx.q255
  have hQt : Q (bL.cpu x) 255#u64 = [TT] := by
    have h := (sq.ready _ sq.cur).1.rel 255#u64 (by simp)
    have t0 : (TT) ≠ 0#u64 := fun h0 => (hTPx TT htT).ne0 (by simp [h0])
    refine Seg.unique h.seg (ys := [TT]) (p' := 0#u64) ?_ (h.ne0 hTPx) (fun y hy => by rw [List.mem_singleton.mp hy]; exact t0) ?_
    · simp [xprv, xnxt]
    · simpa using h.head.symm.trans headx
  -- the SchedContexts
  have rmx : bL.rmax x (bwv SCb) ≠ 0#u64 := by
    have e := oldx.rscMax
    change bL.mem x (maxA (bwv SCb)) = (mainP8 sl y5).mx at e
    show bL.mem x (maxA (bwv SCb)) ≠ 0#u64
    rw [e]; exact oldx.rscMax0
  have rscIn : (bwv SCb) ∈ g9.H.scs := oldx.rscIn
  have scIn : (mainP8 sl y5).sc ∈ g9.H.scs := oldx.scIn
  have hq : SCq bst x g9.H.omega (bwv SCb) (g9.H.scBits (bwv SCb)) := BlkOK.scq blk rscIn
  have hqs : SCq bst x g9.H.omega (mainP8 sl y5).sc (g9.H.scBits (mainP8 sl y5).sc) := BlkOK.scq blk scIn
  have tsm : bL.rmax x (mainP8 sl y5).sc ≠ 0#u64 := by
    show bL.mem x (maxA (mainP8 sl y5).sc) ≠ 0#u64
    rw [oldx.scMax]; decide
  have htin : SCin bst x g9.H.omega (mainP8 sl y5).sc (g9.H.scBits (mainP8 sl y5).sc) := ⟨hqs.1 tsm, hqs.2.1⟩
  have hba : (bwv SCb) ∈ Ac := (hSC.act (bwv SCb) rscIn).2 rmx
  have hnesc : (mainP8 sl y5).sc ≠ bwv SCb := fun e => by
    have h := congrArg UScalar.val e
    have := oldx.dScs
    change (mainP8 sl y5).sc.val + 128 ≤ (bwv SCb).val ∨ (bwv SCb).val + 128 ≤ (mainP8 sl y5).sc.val at this
    omega
  have rrp : bL.rperiod x (bwv SCb) = 0#u64 := oldx.rscPeriod
  have hhi : bL.rhead x (bwv SCb) = 0#u64 := oldx.rscHead
  have hti : bL.rtail x (bwv SCb) = 1#u64 := oldx.rscTail
  have hraH : bL.mem x (raA (bwv SCb) 0#u64) = sl := oldx.rscRh.2
  have hraT : bL.mem x (raA (bwv SCb) 1#u64) = 0#u64 := oldx.rscRt.2
  have hbud : BudArchOK a x (fun m => m.val ≤ (bL.mem x (raA (bwv SCb) 0#u64)).val ∧
      m.val ≤ (wa (bL.mem x (raA (bwv SCb) 0#u64)) (bL.mem x (raA (bwv SCb) 1#u64))).val) := by
    intro a1x _ mb hmb
    have h := Wit2.ar1_minBudget a1x
    rw [hmb] at h
    simp only [WP.spec_ok] at h
    have hm : mb.val ≤ sl.val := by
      rw [← h] at hsl
      exact BitVec.le_def.1 hsl
    have h0 : wa sl 0#u64 = sl := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    rw [hraH, hraT, h0]
    exact ⟨hm, hm⟩
  have clk : ClockStill (st := bst) AR1 a x := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME) = wNow := oldx.curTime
    show AR1.now a = ok (bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME), _)
    rw [e]; exact main_now a ha
  -- the endpoint's slot and the capability register
  have cap1002 : capA bst x (bwv (RRb + 32 * 1002)) = .Endpoint EP 0#u64 true true true true := by
    rw [capx _ (by norm_num)]
    have e : mainSlot (bwv RRb) 1002#u64 = bwv (RRb + 32 * 1002) := by rw [slotv 1002#u64 (by simp)]; simp
    rw [← e]; exact slEp
  have s1002 : (bwv (RRb + 32 * 1002)).val = RRb + 32 * 1002 := bwv_val (by norm_num)
  have hlk : cspace.lookup_slot bst x RT 1002#u64 = ok (.Ok { slot := bwv (RRb + 32 * 1002), bits_left := 0#u64 }) :=
    rc_lookupSlot Rx.cnode (by rw [vc]; norm_num) (by simp) (by rw [s1002, vc]; simp)
  have hcap : obj.Tcb.reg bst RT x layout.reg.CAP = ok 1002#u64 := by
    rw [tcb_reg_eqA, ex, eus]
    exact congrArg ok (usr_regRd hT hr (by rw [erl]; simp) hne y9 (r := layout.reg.CAP) (v := 1002#u64) (by rw [erl]; simp))
  have hc_ : obj.Slot.cap bst (bwv (RRb + 32 * 1002)) x = ok (.Endpoint EP 0#u64 true true true true) :=
    (capA_eq _ _).trans (congrArg ok cap1002)
  have xhd : bL.mem x (epHeadA EP) = 0#u64 ∧ bL.mem x (epTSA EP) = 0#u64 := by
    have vH : (epHeadA EP).val = UTb + 8192 := by rw [epHeadA_val, vE]
    have vS : (epTSA EP).val = UTb + 8192 + 8 := by rw [epTSA_val hE, vE]
    have lt : RTb + 4096 ≤ UTb := by norm_num
    refine ⟨(kU _ (by unfold Aligned; omega) (by omega) (by omega)).trans hhd9,
      (kU _ (by unfold Aligned; omega) (by omega) (by omega)).trans hts9⟩
  have hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64 := by
    have e := oldx.domTime
    rw [e]; exact oldx.domTime0
  have htI : bL.idleW x ≠ TT := fun e => by
    have h := oldx.idleW.symm.trans e
    have h2 := congrArg UScalar.val h
    change (bwv (IB : U64).val).val = (TT).val at h2
    have lt : IBn + 4096 ≤ UTb ∨ UTb + 2 ^ 20 ≤ IBn := by norm_num
    rw [bwv_val (by rw [ibv]; norm_num), ibv, vt] at h2
    omega
  -- the step
  obtain ⟨b, y10, a', step, hsys, R10, wt, hni, sq10, hcsc, hcons10, hΩ, wz⟩ :=
    rc_wait_step (Kt := {bwv KTb}) (Re := Re) (KLv := fun _ => 1) (n0 := Wit2.ar1_plat.ipa) (ia := (IB : U64).val)
      (ie := (IB : U64).val + 1 * 8192) (K := S2Q) (extra := rcExtra (tcbExt (bwv RRb) epCf)) (gslot := tcbSrc (bwv RRb) epCf) g9
      (T := g9.H.tcbs) (Cs := g9.Cs) (Ω := g9.H.omega) (Sg := g9.H.frame) (Ac := Ac) (H := g9.H) (s := us) (x := x) (a := a)
      (Q := Q) (R := Rq) (zo := g9.H.scBits (bwv SCb)) (zt := g9.H.scBits (mainP8 sl y5).sc) (osc := bwv SCb)
      (tsc := (mainP8 sl y5).sc) (hi := 0#u64) (ti := 1#u64) (t := TT) (cn := bwv RRb) (ib := bwv IPb) (r := RT) (tcn := bwv RRb)
      (e := EP) (cptr := 1002#u64) (slot := bwv (RRb + 32 * 1002)) (bl := 0#u64) (bd := 0#u64) (sd := true) (cg := true) (cgr := true)
      Ru exw clk sq hB hSg hX hSC sq.omega hq rmx rrp oldx.idleSc hhi hti (by simp) oldx.consumed oldx.rsc0 hba hbud
      hlk hcap hc_ x3368 xhd.1 xhd.2 hEP hE heN heO hQt xst xinq xty xsc oldx.sc0 hnesc xpt xat htin oldx.scPeriod htI htT xfl
      xtcn hdt hdtW hdtA
  have run10 := S1aRunG.next run9 ni hW w0 hSP u uv (S1aStepG.same step)
  have exit10 := S1aStepG.exit Wit2.ar1_total E2 (S1aStepG.same step)
  -- `OS` slots are off what the two steps wrote
  obtain ⟨hok, hsp⟩ := heap_slots_of_exit exit9
  have hks : HeapKsOff g9.H KB := by
    obtain ⟨⟨_, _, D9'⟩, -⟩ := exit9
    rw [← k9]; exact D9'.ch.hks
  have hTT : g9.H TT = some .tcb := htT
  have hRT : g9.H RT = some .tcb := hrT
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt x (bL.cpu x) o).val = KBn + 223488 + o.val := fun o ho => by
    have hb : bL.nodeBase x 0#u64 = KBn + 223488 := by
      unfold LawfulStore.nodeBase
      rw [kx]
      simp
    rw [nodeAt_val hN ho, cx, hb]
  have wOS : ∀ b, (UsrAW [] rl RT b ∨ WaitW bst x RT TT EP b) → ∀ z ∈ g9.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
    rintro b (hu | hw)
    · rcases uv_ b hu with h | h
      · have e : b = wa RT 256#u64 := by
          apply UScalar.eq_of_val_eq; rw [waV (by have := hT.fits; simp; omega), vr]; simpa using h
        rw [e]; exact os_apart_tcbw hok hsp hRT hT (by simp) (by simp)
      · have e : b = wa RT 528#u64 := by
          apply UScalar.eq_of_val_eq; rw [waV (by have := hT.fits; simp; omega), vr]; simpa using h
        rw [e]; exact os_apart_tcbw hok hsp hRT hT (by simp) (by simp)
    · rcases waitW_cases hE hT htta hw with ⟨K, hK, hK3, h | h⟩ | ⟨o, ho, -, h⟩ | ⟨h1, h2⟩
      · rw [h]; exact os_apart_tcbw hok hsp hRT hT (by omega) hK
      · rw [h]; exact os_apart_tcbw hok hsp hTT htta (by omega) hK
      · have v := nodeV o ho
        rw [← h] at v
        exact os_apart_node hks hsp (by rw [kbv]; omega) (by rw [kbv]; omega)
      · exact os_apart_ep hok hsp hEP (by rw [vE]; omega) (by rw [vE]; omega)
  have w9 : WritesIn bst y9 y10 (fun b => UsrAW [] rl RT b ∨ WaitW bst x RT TT EP b) := wU.trans wz
  have hSP10 : SysPlace bst g9.H g9.Cs g9.H.frame g9.H.replies g9.H.ntfns g9.OS y10 (rcExtra (tcbExt (bwv RRb) epCf))
      (tcbSrc (bwv RRb) epCf) := sysPlace_noOS hSP w9 wOS
  have esrc : tcbSrc (bwv RRb) epCf = bwv (RRb + 32 * 53) := by
    apply UScalar.eq_of_val_eq
    have h : tcbSrc (bwv RRb) epCf = mainSlot (bwv RRb) 53#u64 := rfl
    rw [h, mainSlot_val (by rw [vc]; norm_num) (by norm_num), vc, bwv_val (n := RRb + 32 * 53) (by norm_num)]
    rfl
  have kz : bL.ksb y10 = bL.ksb x := wz.1
  have cz : bL.cpu y10 = bL.cpu x := wz.2.1
  -- the words after the step
  have wz' : WritesIn bst x y10 (fun b => WaitW bst x RT TT EP b ∧ b ≠ bL.nodeA x layout.node.CONSUMED) :=
    ⟨wz.1, wz.2.1, fun b ab h => by
      by_cases hb : b = bL.nodeA x layout.node.CONSUMED
      · rw [hb]; exact hcons10.trans oldx.consumed.symm
      · exact wz.2.2 b ab (fun hw => h ⟨hw, hb⟩)⟩
  have av := Avoids.of_ranges (W := fun b => WaitW bst x RT TT EP b ∧ b ≠ bL.nodeA x layout.node.CONSUMED)
    (P := fun b => InR pin10R b.val) (fun _ h => wait10_sub hE hN kx cx h.1 h.2) (fun _ h => h) apart10
  have kp : ∀ (b : U64) (lo len : Nat), Aligned b → (lo, len) ∈ pin10R → lo ≤ b.val → b.val < lo + len → bL.mem y10 b = bL.mem x b :=
    fun b lo len al m l u => av.keep wz' al ⟨(lo, len), m, l, u⟩
  have ttz : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → InR pin10R (UTb + 4096 + K.val) → bL.mem y10 (wa TT K) = bL.mem x (wa TT K) :=
    fun K hK h8 p => av.keep wz' (field_aligned htta hK h8) (by rw [field_val htta hK, vt]; exact p)
  have inT : ∀ lo len K : Nat, (UTb + 4096 + lo, len) ∈ pin10R → lo ≤ K → K < lo + len → InR pin10R (UTb + 4096 + K) :=
    fun lo len K m l u => ⟨(UTb + 4096 + lo, len), m, by omega, by omega⟩
  have capz : ∀ k : Nat, k < 8192 → ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
      bL.mem y10 (wa (bwv (RRb + 32 * k)) o) = bL.mem x (wa (bwv (RRb + 32 * k)) o) := fun k hk o ho h8 => by
    have fitR : RRb + 2 ^ 18 ≤ 2 ^ 64 := by norm_num
    have al : RRb % 8 = 0 := by norm_num
    have sv : (bwv (RRb + 32 * k)).val = RRb + 32 * k := bwv_val (by omega)
    have v : (wa (bwv (RRb + 32 * k)) o).val = RRb + 32 * k + o.val := by rw [waV (by omega), sv]
    exact kp _ RRb (2 ^ 18) (by unfold Aligned; omega) (by decide) (by omega) (by omega)
  have capy : ∀ k : Nat, k < 8192 → capA bst y10 (bwv (RRb + 32 * k)) = capA bst x (bwv (RRb + 32 * k)) := fun k hk => by
    have h0 : wa (bwv (RRb + 32 * k)) 0#u64 = bwv (RRb + 32 * k) := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    have a := capz k hk 0#u64 (by simp) (by simp)
    rw [h0] at a
    unfold capA
    rw [a, capz k hk 8#u64 (by simp) (by simp)]
  have slNewy : capA bst y10 (mainSlot (bwv RRb) 1001#u64) = .Thread TT := by
    rw [slotv 1001#u64 (by simp), capy _ (by simp), ← slotv 1001#u64 (by simp)]; exact slNewx
  have slEpy : capA bst y10 (mainSlot (bwv RRb) 1002#u64) = .Endpoint EP 0#u64 true true true true := by
    have e : mainSlot (bwv RRb) 1002#u64 = bwv (RRb + 32 * 1002) := by rw [slotv 1002#u64 (by simp)]; simp
    rw [e, capy _ (by norm_num)]; exact cap1002
  have nullz : capA bst y10 (slotIdx TT 2#u64) = .Null := by
    have a : bL.mem y10 (slotIdx TT 2#u64) = bL.mem x (slotIdx TT 2#u64) := by
      rw [slot2]; exact ttz 64#u64 (by simp) (by simp) (inT 0 80 _ (by decide) (by simp) (by simp))
    have b' : bL.mem y10 (wa (slotIdx TT 2#u64) 8#u64) = bL.mem x (wa (slotIdx TT 2#u64) 8#u64) := by
      rw [e72]; exact ttz 72#u64 (by simp) (by simp) (inT 0 80 _ (by decide) (by simp) (by simp))
    have h := xbuf
    unfold capA at h ⊢
    rw [a, b']; exact h
  have hq10 : (bL.rqQ y10 (bL.cpu y10) 255#u64).head = 0#u64 := by
    have e : bL.cpu y10 = bL.cpu x := cz
    rw [e]
    have h' := (sq10.ready _ (e ▸ sq10.cur : bL.cpu x ∈ g9.Cs)).1.rel 255#u64 (by simp)
    simpa using h'.head
  -- `MainOld` at `y10`
  have G : W3Geo (mainP8 sl y5) mainCf x x :=
    { hk := rfl, hd := rfl, hr := rfl, hcn := rfl, hrsc := rfl, hsc := rfl,
      hidl := by show (bwv (IB : U64).val).val = _; rw [bwv_val (by rw [ibv]; norm_num), ibv]
      hksb := kx, hcpu := cx, hks := rfl, hcs := rfl, ht4 := tt_align,
      htlo := by show _ ≤ (TT).val; omega
      hthi := by show (TT).val + 4096 ≤ _; rw [vt]; norm_num }
  have hWpin10 : ∀ b, Aligned b → (WaitW bst x RT TT EP b ∧ b ≠ bL.nodeA x layout.node.CONSUMED) →
      ¬ MainPinOld (mainP8 sl y5) x b := fun b _ hw hp => av b hw (pinOld_sub G hp)
  have scz : bL.mem y10 (scTcbA (bwv UTb)) = bL.mem x (scTcbA (bwv UTb)) := by
    have v : (scTcbA (bwv UTb)).val = UTb + 24 := by
      have fit : UTb + 128 ≤ 2 ^ 64 := by norm_num
      have c : (layout.sc.TCB).val = 24 := by simp [layout.sc.TCB]
      unfold scTcbA; rw [waV (by rw [vUT]; omega), vUT, c]
    exact kp _ UTb 128 (by have al : UTb % 8 = 0 := by norm_num
                           unfold Aligned; omega) (by decide) (by omega) (by omega)
  have nx : ∀ k : U64, k.val < 8192 → bL.mem y10 (wa (mainSlot (bwv RRb) k) 24#u64) = bL.mem x (wa (mainSlot (bwv RRb) k) 24#u64) :=
    fun k hk => by rw [slotv k hk]; exact capz _ hk 24#u64 (by simp) (by simp)
  have old10 : MainOld g9.H (mainP10 sl y5) y10 :=
    MainOld.of_writes (T := g9.H.tcbs) (v := { (mainP8 sl y5).vals with vQ255 := 0#u64 }) oldx wz' hWpin10 hN
      { tr := (mainFit_boot TT sl).tr, ti := (mainFit_boot TT sl).ti, scFit := (mainFit_boot TT sl).scFit,
        rscFit := (mainFit_boot TT sl).rscFit, cnFit := (mainFit_boot TT sl).cnFit }
      (fun _ h => h)
      { nxCn := (nx 2#u64 (by simp)).trans oldx.nxCn, nxVs := (nx 3#u64 (by simp)).trans oldx.nxVs,
        scTcb := scz.trans oldx.scTcb, q255 := hq10 }
  have ky : bL.ksb y10 = bL.ksb y8 := kz.trans (kx.trans M.ksb.symm)
  have cy : bL.cpu y10 = bL.cpu y8 := cz.trans (cx.trans M.cpu0.symm)
  have main10 : Main10 g9.H (mainP10 sl y5) EP y10 :=
    { old := old10, run := R10, wait := wt
      tPrio := (ttz 3448#u64 (by simp) (by simp) (inT 3432 24 _ (by decide) (by simp) (by simp))).trans xpt
      tAff := ((ttz 3520#u64 (by simp) (by simp) (inT 3520 8 _ (by decide) (by simp) (by simp))).trans xat).trans cz.symm
      tDom := (ttz 3432#u64 (by simp) (by simp) (inT 3432 24 _ (by decide) (by simp) (by simp))).trans
        ((tt3 3432#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tDom)
      tFault := (ttz 3376#u64 (by simp) (by simp) (inT 3376 8 _ (by decide) (by simp) (by simp))).trans
        ((tt3 3376#u64 (by simp) (by simp) (by simp) (by simp)).trans M.tFault)
      tNoBuf := nullz
      rSc := (kp (wa RT 3464#u64) (RTb + 3464) 8 (field_aligned hT (by simp) (by simp)) (by decide)
        (by rw [field_val hT (by simp), vr]; simp) (by rw [field_val hT (by simp), vr]; simp)).trans xrsc
      rDom := old10.rDom
      slNew := slNewy, slEp := slEpy, eAt := rfl, ep := hE, eOut := heO
      ksb := kz.trans kx, cpu0 := cz.trans cx, rIn := hrT, tIn := htT, tcbs := htc ▸ M.tcbs
      dRsc := M.dRsc.node_congr ky cy, dSc := M.dSc.node_congr ky cy
      ksDT := by rw [ky]; exact M.ksDT
      ksCD := by rw [ky]; exact M.ksCD }
  refine ⟨g9, y9, a9, y10, P9, run10, exit10, ⟨b, a', ?_⟩, ?_, ⟨_, Rq, sq10, by rw [cz]; simp⟩, main10⟩
  · show syscall.syscall bst AR1 (usrS4 RT y9 [] rl) a fl4_abi.syscall.SysWait false = ok (b, y10, a')
    rw [← eus]; exact hsys
  · show SysPlace bst g9.H g9.Cs g9.H.frame g9.H.replies g9.H.ntfns g9.OS y10 (rcExtra (tcbExt (bwv RRb) epCf)) (bwv (RRb + 32 * 53))
    rw [← esrc]; exact hSP10

end

end Fl4ProofsA64.P3.Wit
