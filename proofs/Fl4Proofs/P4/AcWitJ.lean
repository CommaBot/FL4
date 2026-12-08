/-
P4 (DESIGN.md §9), X2 gate (a), x86: **the joint witness**: one state for the bundles of the generic syscall bodies
(`ArmEnv`, `ArmFacts`, `RestHooks`, `ArchEnvA`), policy `witAagS`. `σJ a`'s heap is the object list `objsJ a` alone: the root thread of `σw` (with its
`tcbArch` free) and its SC, the idle thread and SC, the notification / endpoint / reply objects of `AcWitK`, the page tables of `AcWitVs` with its ASID
table, and CNodes holding a notification, SC, untyped, endpoint, reply and the arch caps. No Domain cap: `witAagS` may not change domains, so
`ArmEnv.domains` is vacuous here (`σK_armEnv` shows it non-vacuously). Satisfiability only: no invocation runs.
-/
import Fl4Proofs.P4.AcWitK
import Fl4Proofs.P4.AcWitVs
import Fl4Proofs.P4.AcWitSys

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

def cJ : ObjRef := 0x90a000#64
def pJ : ObjRef := 0x90b000#64

def rootJ (a : ArchTcb) : Tcb := { rootTcbV with tcbCtable := .cnodeCap cJ 2 [], tcbArch := a }

def csJ : CnodeContents := fun l =>
  if l = [false, false] then some (.notificationCap nK 0 ∅) else if l = [false, true] then some (.schedContextCap sK 0)
  else if l = [true, false] then some (.untypedCap false pJ 12 0) else if l.length = 2 then some .nullCap else none

def objsJ (a : ArchTcb) : List (ObjRef × KernelObject) :=
  [(rT.bv, .tcb (rootJ a)), (rS.bv, .schedContext rootScV 0), (idleThreadPtr, .tcb idleTcbV), (idleScPtr, .schedContext idleScV 0),
   (nK, .notification ntfnK), (tK, .tcb tcbT), (eK, .endpoint (.sendEP [uK])), (uK, .tcb tcbU), (sK, .schedContext scK 0),
   (wK, .tcb tcbW), (rK, .reply { replyTcb := some vK, replySc := none }), (vK, .tcb tcbV), (cJ, .cnode 2 csJ), (dK, .cnode 1 csD)] ++ objsV

def σJ (a : ArchTcb) : State Unit :=
  { σw with kheap := fun p => (objsJ a).lookup p, archState := { σw.archState with x64AsidTable := σV.archState.x64AsidTable } }

theorem lookup_mem {p : ObjRef} {ko : KernelObject} {l : List (ObjRef × KernelObject)} (h : l.lookup p = some ko) : (p, ko) ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem σJ_tcb {a : ArchTcb} {t : ObjRef} {x : Tcb} (h : (σJ a).kheap t = some (.tcb x)) :
    (t = rT.bv ∧ x = rootJ a) ∨ (t = idleThreadPtr ∧ x = idleTcbV) ∨ (t = tK ∧ x = tcbT) ∨ (t = uK ∧ x = tcbU) ∨
      (t = wK ∧ x = tcbW) ∨ (t = vK ∧ x = tcbV) := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_sc {a : ArchTcb} {p : ObjRef} {y : SchedContext} {k : Nat} (h : (σJ a).kheap p = some (.schedContext y k)) :
    (p = rS.bv ∧ y = rootScV ∧ k = 0) ∨ (p = idleScPtr ∧ y = idleScV ∧ k = 0) ∨ (p = sK ∧ y = scK ∧ k = 0) := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_ntfn {a : ArchTcb} {p : ObjRef} {z : Notification} (h : (σJ a).kheap p = some (.notification z)) : p = nK ∧ z = ntfnK := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_cap {a : ArchTcb} {sl : CslotPtr} {c : Cap} (h : capsOfState (σJ a) sl = some c) :
    c = .nullCap ∨ c = .cnodeCap cJ 2 [] ∨ c = .notificationCap nK 0 ∅ ∨ c = .schedContextCap sK 0 ∨ c = .untypedCap false pJ 12 0 ∨
      c = .endpointCap eK 0 ∅ ∨ c = .replyCap rK ∅ ∨ ∃ ac ∈ capsV, c = .archObjectCap ac := by
  unfold capsOfState at h
  cases e : (σJ a).kheap sl.1 with
  | none => rw [e] at h; cases h
  | some ko =>
    rw [e] at h
    have m := lookup_mem e
    simp only [objsJ, objsV, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    repeat' (rcases (m : _ ∨ _) with m | m)
    all_goals obtain ⟨-, rfl⟩ := m
    all_goals simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, rootJ, rootTcbV, idleTcbV, JBootQ.idleTcbV, tcbT, tcbU, tcbW,
      tcbV, csJ, csD, csV] at h
    all_goals (try split_ifs at h)
    all_goals (try (cases h <;> simp <;> done))
    cases e' : capsV[idxV sl.2]? <;> simp [e'] at h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.mem_of_getElem? e', rfl⟩))))))

theorem σJ_bs (a : ArchTcb) : BoundShape {nK} (σJ a) := fun n hn x t tc h ht hc => by
  rw [Set.mem_singleton_iff] at hn; subst hn
  obtain ⟨-, rfl⟩ := σJ_ntfn h
  cases ht
  cases (show (σJ a).kheap tK = some (.tcb tcbT) from rfl).symm.trans hc
  rfl

theorem σJ_qb (a : ArchTcb) : NtfnQueueBlockedA {nK} (σJ a) := fun n x q _ h hq t ht => by
  obtain ⟨rfl, rfl⟩ := σJ_ntfn h
  cases hq
  rw [List.mem_singleton] at ht; subst ht
  exact ⟨tcbT, rfl, rfl⟩

theorem σJ_bnd (a : ArchTcb) : ∀ t tc n, (σJ a).kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n → n ∈ ({nK} : Set ObjRef) := by
  intro t tc n h hb
  rcases σJ_tcb h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hb
  rfl

theorem σJ_blkQ (a : ArchTcb) : BlkQ (σJ a) where
  ep t x e h hb := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb
    exact ⟨_, rfl, List.mem_singleton.2 rfl⟩
  ntfn t x n h hb := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb
    exact ⟨ntfnK, _, rfl, rfl, List.mem_singleton.2 rfl⟩

theorem σJ_links (a : ArchTcb) : Links (σJ a) where
  scNtfn sc y k n h _ hn := by
    rcases σJ_sc h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hn
    exact ⟨ntfnK, rfl, rfl⟩
  ntfnSc p _ z sc y k h hn hs := by
    obtain ⟨rfl, rfl⟩ := σJ_ntfn h
    cases hn
    cases (show (σJ a).kheap sK = some (.schedContext scK 0) from rfl).symm.trans hs
    rfl
  noIdleSc sc n := fun ⟨sl, _, h⟩ => by
    rcases σJ_cap h with e | e | e | e | e | e | e | ⟨_, _, e⟩ <;> cases e
    decide
  yl :=
    { yFwd := fun sc y k t h ht => by
        rcases σJ_sc h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases ht
        exact ⟨tcbW, rfl, rfl⟩
      yBwd := fun t x sc h hy => by
        rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hy
        exact ⟨scK, 0, rfl, rfl⟩ }

/-- The five reached table addresses read as in `σV`. -/
theorem σJ_asV (a : ArchTcb) {q : ObjRef} (h : q = vP ∨ q = vR ∨ q = v3 ∨ q = v2 ∨ q = v1) : (σJ a).kheap q = σV.kheap q := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem σJ_reach {a : ArchTcb} {q : ObjRef} (h : VsReach (σJ a) q) : VsReach σV q := by
  induction h with
  | pool hi p f ht hk => exact .pool hi p f ht (σJ_asV a (Or.inl (σV_tab ht).2) ▸ hk)
  | root pl r ko _ hk he ih => exact .root pl r ko ih (σJ_asV a (σV_reach ih) ▸ hk) he
  | child q p ko _ hk ht ih => exact .child q p ko ih (σJ_asV a (σV_reach ih) ▸ hk) ht

theorem σJ_rootAligned (a : ArchTcb) : RootAlignedA (σJ a) := fun hi pl ko r ht hk he =>
  σV_rootAligned hi pl ko r ht (σJ_asV a (Or.inl (σV_tab ht).2) ▸ hk) he

theorem σJ_vsAligned (a : ArchTcb) : VsAligned (σJ a) := fun q ko p hr hk ht =>
  σV_vsAligned q ko p (σJ_reach hr) (σJ_asV a (σV_reach (σJ_reach hr)) ▸ hk) ht

set_option hygiene false in
local macro "capJ " h:term : tactic => `(tactic| rcases σJ_cap $h with e | e | e | e | e | e | e | ⟨ac, hac, e⟩ <;> cases e)

theorem σJ_fin (a : ArchTcb) : FinK (σJ a) where
  epCap _ _ _ _ _ h := by
    capJ h
    exact ⟨.sendEP [uK], rfl, fun u hu => by rw [List.mem_singleton.1 hu]; exact ⟨tcbU, rfl, rfl⟩⟩
  ntfnCap _ _ _ _ _ h := by
    capJ h
    refine ⟨ntfnK, rfl, fun q hq u hu => ?_, fun t ht => ?_⟩
    · cases hq; rw [List.mem_singleton.1 hu]; exact ⟨tcbT, rfl, rfl⟩
    · cases ht; exact ⟨tcbT, rfl, rfl⟩
  replyCap _ _ _ _ h := by
    capJ h
    exact ⟨_, rfl, fun t ht => by cases ht; exact ⟨tcbV, rfl, Or.inl rfl⟩⟩
  frame _ _ _ _ _ _ _ _ h := by
    capJ h
    simp [capsV] at hac
    rcases hac with ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ <;> decide
  rootAligned := σJ_rootAligned a
  vsAligned := σJ_vsAligned a
  capVa c hc ac a' v e m := by
    obtain ⟨_, _, h⟩ := hc
    subst e
    capJ h
    simp [capsV] at hac
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [MappedAt] at m
    all_goals (obtain ⟨-, rfl⟩ := m; unfold UserPml4; decide)

theorem σJ_fin'' (a : ArchTcb) : FinK'' (σJ a) := ⟨⟨σJ_fin a, σJ_blkQ a⟩, σJ_links a⟩

theorem σJ_scRep {a : ArchTcb} {p : ObjRef} {y : SchedContext} {k : Nat} (h : (σJ a).kheap p = some (.schedContext y k)) : y.scReplies = [] := by
  rcases σJ_sc h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl

theorem σJ_reply {a : ArchTcb} {p : ObjRef} {z : Reply} (h : (σJ a).kheap p = some (.reply z)) : z.replySc = none := by
  have m := lookup_mem h
  simp only [objsJ, objsV, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  repeat' (rcases (m : _ ∨ _) with m | m)
  all_goals obtain ⟨-, e⟩ := m
  all_goals cases e
  rfl

theorem σJ_q (a : ArchTcb) : AcInvQA (σJ a) where
  blkEp := (σJ_blkQ a).ep
  blkNtfn := (σJ_blkQ a).ntfn
  tcbBound t x n h hb := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb
    exact ⟨ntfnK, rfl, rfl⟩
  tcbSc t x s h hs := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hs
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
  scTcb p y k t h ht := by
    rcases σJ_sc h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases ht
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  scNtfn p y k n h hne hn := by
    rcases σJ_sc h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hn
    exact ⟨ntfnK, rfl, rfl⟩
  tcbReply t x r h hb := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb with hb | ⟨_, _, hb⟩ <;> cases hb
    exact ⟨_, rfl, rfl⟩

theorem σJ_qr (a : ArchTcb) : AcInvQrA (σJ a) where
  scStack p y n h := by rw [σJ_scRep h]; exact ⟨List.nodup_nil, fun r hr => absurd hr (by simp)⟩
  scStackUniq sc y k sc' y' k' r h _ hr _ := by rw [σJ_scRep h] at hr; cases hr
  tcbReplySc t x r z p _ _ hr hp := by rw [σJ_reply hr] at hp; cases hp
  capReplySc sl r rr z p _ _ hr hp := by rw [σJ_reply hr] at hp; cases hp

theorem σJ_ep {a : ArchTcb} {p : ObjRef} {y : Endpoint} (h : (σJ a).kheap p = some (.endpoint y)) : p = eK ∧ y = .sendEP [uK] := by
  simpa [objsJ, objsV] using lookup_mem h

theorem csJ_wf : wellFormedCnodeN 2 csJ := by
  ext l
  by_cases h : l.length = 2
  · simp only [dom, csJ, h, if_true, Set.mem_setOf_eq]
    split_ifs <;> simp
  · have n : ∀ m : List Bool, m.length = 2 → l ≠ m := fun m hm e => h (e ▸ hm)
    simp [dom, csJ, h, n [false, false] rfl, n [false, true] rfl, n [true, false] rfl]

theorem σJ_ipc (a : ArchTcb) : IpcInvA (σJ a) where
  q := σJ_q a
  qr := σJ_qr a
  k := σJ_fin a
  al t x h := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [rootJ, rootTcbV, tcbT, tcbU, tcbW, tcbV, idleTcbV, JBootQ.idleTcbV]
  dv t x dev p R mt sz md h hf := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [rootJ, rootTcbV, tcbT, tcbU, tcbW, tcbV, idleTcbV, JBootQ.idleTcbV] at hf
  dir p y h := by
    obtain ⟨rfl, rfl⟩ := σJ_ep h
    exact ⟨List.nodup_singleton _, fun u hu => by rw [List.mem_singleton.1 hu]; exact ⟨tcbU, rfl, _, rfl⟩⟩
  cur := ⟨⟨rootJ a, rS.bv, rfl, rfl, rfl⟩⟩
  cn sl c _ h o r g e := by
    rcases σJ_cap h with e' | e' | e' | e' | e' | e' | e' | ⟨_, _, e'⟩ <;> rw [e'] at e <;> cases e
    exact ⟨csJ, rfl, csJ_wf⟩

theorem σJ_arch {a : ArchTcb} {sl : CslotPtr} {c : ArchCap} (h : capsOfState (σJ a) sl = some (.archObjectCap c)) : c ∈ capsV := by
  rcases σJ_cap h with e | e | e | e | e | e | e | ⟨ac, hac, e⟩ <;> cases e
  exact hac

local macro "tableJ" h:ident : tactic => `(tactic|
  (have k := σJ_arch $h; simp [capsV] at k
   rcases k with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2 <;> refine ⟨by decide, by decide, fun e => ?_, fun a v e => ?_⟩ <;> cases e
   · exact ⟨_, rfl, fun _ => rfl⟩
   · unfold UserPml4; decide))

theorem σJ_vsCaps (a : ArchTcb) : VsCapsA (σJ a) where
  pool _ p b _ h := by
    have k := σJ_arch h; simp [capsV] at k
    obtain ⟨rfl, rfl⟩ := k
    exact ⟨by decide, _, rfl⟩
  pml4 _ r m _ h hm := by
    have k := σJ_arch h; simp [capsV] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
    exact ⟨_, rfl, fun _ _ => rfl⟩
  page _ dev b R mt sz asid v _ h := by
    have k := σJ_arch h; simp [capsV] at k
    obtain ⟨-, -, -, -, -, -, rfl⟩ := k
    unfold UserPml4; decide
  pageLarge _ dev b R mt md _ h := by
    have k := σJ_arch h; simp [capsV] at k
    obtain ⟨-, rfl, -⟩ := k
    decide
  pt _ _ _ _ h := by tableJ h
  pd _ _ _ _ h := by tableJ h
  pdpt _ _ _ _ h := by tableJ h

theorem σJ_hold {a : ArchTcb} {sl : CslotPtr} {c : Cap} (h : capsOfState (σJ a) sl = some c) : HolderOkA (σJ a) sl.1 := by
  unfold capsOfState at h
  cases e : (σJ a).kheap sl.1 with
  | none => rw [e] at h; cases h
  | some ko =>
    have m := lookup_mem e
    simp only [objsJ, objsV, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    repeat' (rcases (m : _ ∨ _) with m | m)
    all_goals obtain ⟨-, rfl⟩ := m
    all_goals first | exact Or.inl ⟨_, e⟩ | exact Or.inr ⟨2, csJ, e, csJ_wf⟩ | exact Or.inr ⟨1, csD, e, csD_wf⟩ |
      exact Or.inr ⟨4, csV, e, csV_wf⟩ | (rw [e] at h; simp [Fl4Spec.capOf] at h)

theorem σJ_armEnv (a : ArchTcb) : ArmEnv witAagS (σJ a) :=
  ⟨trivial, fun sl _ h => by rcases σJ_cap h with e | e | e | e | e | e | e | ⟨_, _, e⟩ <;> cases e⟩

theorem σJ_facts (a : ArchTcb) : ArmFacts witAagS (σJ a) where
  pas := witAagS_refined _
  ipc := σJ_ipc a
  vfh t x h := by
    rcases σJ_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨Or.inr rfl, Or.inr rfl⟩
  own := rfl
  tcb := ⟨rootJ a, rfl, Or.inl rfl⟩
  buf := ⟨rootJ a, rfl, by simp [rootJ, rootTcbV, idleTcbV], fun _ _ _ _ _ _ hf => by simp [rootJ, rootTcbV, idleTcbV] at hf⟩
  kk := σJ_fin'' a

theorem σJ_arch_env (a : ArchTcb) : ArchEnvA witAagS (σJ a) where
  hv := σJ_vsCaps a
  hal := σJ_vsAligned a
  hra := σJ_rootAligned a
  hinj := fun _ _ _ h h' => (σV_tab h).1.trans (σV_tab h').1.symm
  hfac := fun _ _ _ _ => rfl
  hdom := rfl
  hut sl dev p n f h := by
    rcases σJ_cap h with e | e | e | e | e | e | e | ⟨_, _, e⟩ <;> cases e
    exact ⟨by decide, by decide, by decide, by decide⟩
  notdx := by simp [σJ, σw, JBootQ.σ1, JBootQ.fInitASt, initASt, initArchState]

theorem σJ_hooks (a : ArchTcb) (hcb : 3 ≤ resetChunkBits) (hb : ∀ σp, FrameBatchArm witAagS (σJ a) σp) : RestHooks witAagS (σJ a) {nK} where
  mq := trivial
  bs := σJ_bs a
  qb := σJ_qb a
  bnd := σJ_bnd a
  tag := ⟨witAagS_asidTagClass⟩
  nowrap sl dev p R mt sz md h := by
    have k := σJ_arch h; simp [capsV] at k
    rcases k with ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ <;> decide
  hold s _ c h := σJ_hold h
  arch := σJ_arch_env a
  batch := hb
  chunk := hcb
  replyGrant := Set.mem_univ _

end

end Fl4Proofs.P4
