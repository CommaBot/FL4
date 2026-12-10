/-
P4 (DESIGN.md §9), confidentiality **C5, `handleInvocation`** (l4v `handle_invocation_reads_respects`): the helpers of the last phase and the sequencing.

* `err_bind`: sequencing in the exception monad (two related runs, the same result, related states; the second half from the first half's outcome states).
* `setThreadState_rr`: `setThreadState p ts` of a readable thread whose TCB is equal in both runs (`TcbOk` for the scheduling context's readability: `schedulable_agree`, `stsAct_equiv`).
* `tcbOk_rfkS`: `replyFromKernel` keeps `TcbOk`.
* `tail_rr`: the last step of `handleInvocation`, `getThreadState`; on `restart`: `when calling (replyFromKernel t (0, reply))` then `setThreadState t .running`.

No premises beyond the single-state facts named in each statement. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecBridge
import Fl4ProofsA64.P4.ConfDecodeTop
import Fl4ProofsA64.P4.ConfHandleFault
import Fl4ProofsA64.P4.ConfReplyKernel
import Fl4ProofsA64.P4.ConfInvTopFull
import Fl4ProofsA64.P4.ConfInvSetDomain

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem err_bind {ε α β : Type} (aag : PASA L) (l : L) {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β} {s t : State DetExt}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    (hf : ∀ (a : α) (s1 t1 : State DetExt), (Except.ok a, s1) ∈ (m s).1 → (Except.ok a, t1) ∈ (m t).1 → ReadsEquiv aag s1 t1 →
      AffectsEquiv aag l s1 t1 → ∀ x ∈ ((f a) s1).1, ∀ y ∈ ((f a) t1).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((m >>= f : NonDetE (State DetExt) ε β) s).1, ∀ y ∈ ((m >>= f : NonDetE (State DetExt) ε β) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩ <;> rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
  · obtain ⟨hab, hI1, hA1⟩ := hm _ h1 _ g1
    have hab' : a = b := Except.ok.inj hab
    subst hab'
    exact hf a s1 t1 h1 g1 hI1 hA1 x hx1 y hy1
  · have hab : Except.ok a = Except.error e' := (hm _ h1 _ g1).1
    cases hab
  · have hab : Except.error e = Except.ok b := (hm _ h1 _ g1).1
    cases hab
  · obtain ⟨hee, hI1, hA1⟩ := hm _ h1 _ g1
    have hee' : e = e' := Except.error.inj hee
    subst hee'
    exact ⟨rfl, hI1, hA1⟩

theorem setThreadState_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hP : TcbOk aag s) {x : Tcb} (hks : s.kheap p = some (.tcb x)) (hkt : t.kheap p = some (.tcb x)) (ts : ThreadState) :
    ∀ a ∈ (setThreadState (Z := DetExt) p ts s).1, ∀ b ∈ (setThreadState (Z := DetExt) p ts t).1,
      ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 := by
  intro a ha b hb
  rw [setThreadState_eq ts hks] at ha
  rw [setThreadState_eq ts hkt] at hb
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have hscn : ∀ sc, ({ x with tcbState := ts } : Tcb).tcbSchedContext = some sc → aag.canRead sc :=
    fun sc h => (hP p x sc hks h).1 hp
  have hw := write2_equiv hI hA p (NonArch.tcb { x with tcbState := ts }) (NonArch.tcb { x with tcbState := ts }) (fun _ => rfl)
  have kS : (updK s p (.tcb { x with tcbState := ts })).kheap p = some (.tcb { x with tcbState := ts }) := by simp
  have kT : (updK t p (.tcb { x with tcbState := ts })).kheap p = some (.tcb { x with tcbState := ts }) := by simp
  exact stsAct_equiv hw.1 hw.2 (schedulable_agree hw.1 hw.2 hp kS kT hscn)

theorem tcbOk_updK_tcb {aag : PASA L} {σ : State DetExt} (hP : TcbOk aag σ) {t : ObjRef} {x x' : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hsc : x'.tcbSchedContext = x.tcbSchedContext) : TcbOk aag (updK σ t (.tcb x')) := by
  intro p y sc hp hy
  by_cases e : p = t
  · subst e
    have hp' : y = x' := by simpa [updK] using hp.symm
    subst hp'
    rw [hsc] at hy
    obtain ⟨h1, c, n, h2, h3⟩ := hP p x sc hk hy
    have hne : sc ≠ p := fun e' => by rw [e', hk] at h2; cases h2
    exact ⟨h1, c, n, by simpa [updK, hne] using h2, h3⟩
  · have hp' : σ.kheap p = some (.tcb y) := by simpa [updK, e] using hp
    obtain ⟨h1, c, n, h2, h3⟩ := hP p y sc hp' hy
    have hne : sc ≠ t := fun e' => by rw [e', hk] at h2; cases h2
    exact ⟨h1, c, n, by simpa [updK, hne] using h2, h3⟩

def rfkX (x : Tcb) (label : Data) (msg : List Word) : Tcb :=
  rfkTcb3 (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)) (rfkLen (ipcBufOfA true x) msg) label

theorem rfkS_kheap_self (σ : State DetExt) (t : ObjRef) (x : Tcb) (label : Data) (msg : List Word) :
    (rfkS σ t x label msg).kheap t = some (.tcb (rfkX x label msg)) := by
  simp [rfkS, mrStateD, setUmD, updK, rfkX]

theorem tcbOk_rfkS {aag : PASA L} {σ : State DetExt} (hP : TcbOk aag σ) {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (label : Data)
    (msg : List Word) : TcbOk aag (rfkS σ t x label msg) := by
  have h1 := tcbOk_updK_tcb hP hk (x' := rfkTcb1 x) rfl
  have k1 : (updK σ t (.tcb (rfkTcb1 x))).kheap t = some (.tcb (rfkTcb1 x)) := by simp [updK]
  have h2 := tcbOk_updK_tcb h1 k1 (x' := withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)) rfl
  have k2 : (mrStateD (updK σ t (.tcb (rfkTcb1 x))) t (rfkTcb1 x) (ipcBufOfA true x) msg).kheap t =
      some (.tcb (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg))) := by simp [mrStateD, setUmD, updK]
  have h3 : TcbOk aag (mrStateD (updK σ t (.tcb (rfkTcb1 x))) t (rfkTcb1 x) (ipcBufOfA true x) msg) :=
    TcbOk.of_kheap h2 (by simp [mrStateD, setUmD, updK])
  exact tcbOk_updK_tcb h3 k2 rfl

/-- The last step of `handleInvocation` (the same term as in `Syscall.lean`). -/
def hiTail (thread : ObjRef) (calling : Bool) (reply : List Data) : SMonad DetExt Unit := do
  let state ← getThreadState thread
  match state with
  | .restart => do
    NonDet.when calling <| replyFromKernel thread (0, reply)
    setThreadState thread .running
  | _ => return ()

theorem tail_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hp : aag.canRead p) (hP : TcbOk aag s) {x : Tcb} (hks : s.kheap p = some (.tcb x)) (hkt : t.kheap p = some (.tcb x))
    (calling : Bool) (reply : List Data) (hrs : RfkPre p reply s) (hrt : RfkPre p reply t) :
    ∀ a ∈ (hiTail p calling reply s).1, ∀ b ∈ (hiTail p calling reply t).1, ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 := by
  intro a ha b hb
  unfold hiTail at ha hb
  obtain ⟨y1, hy1, hz1⟩ := bind_mem ha
  obtain ⟨y1', hy1', hz1'⟩ := bind_mem hb
  rw [getThreadState_eq hks] at hy1
  rw [getThreadState_eq hkt] at hy1'
  rw [Set.mem_singleton_iff.mp hy1] at hz1
  rw [Set.mem_singleton_iff.mp hy1'] at hz1'
  dsimp only at hz1 hz1'
  by_cases hr : x.tcbState = .restart
  · rw [hr] at hz1 hz1'
    dsimp only at hz1 hz1'
    obtain ⟨y2, hy2, hz2⟩ := bind_mem hz1
    obtain ⟨y2', hy2', hz2'⟩ := bind_mem hz1'
    obtain ⟨xs, hks', hals⟩ := hrs
    obtain ⟨xt, hkt', halt⟩ := hrt
    have exs : xs = x := KernelObject.tcb.inj (Option.some.inj (hks'.symm.trans hks))
    have ext : xt = x := KernelObject.tcb.inj (Option.some.inj (hkt'.symm.trans hkt))
    rw [exs] at hals
    rw [ext] at halt
    have hfin : ∀ (u u' : State DetExt) (x0 : Tcb), ReadsEquiv aag u u' → AffectsEquiv aag l u u' → TcbOk aag u →
        u.kheap p = some (.tcb x0) → u'.kheap p = some (.tcb x0) →
        ∀ a ∈ (setThreadState (Z := DetExt) p .running u).1, ∀ b ∈ (setThreadState (Z := DetExt) p .running u').1,
          ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 := fun u u' x0 hIu hAu hPu k k' =>
      setThreadState_rr aag l hIu hAu hp hPu k k' .running
    rcases when_memS hy2 with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS hy2' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
    · rw [replyFromKernel_eqD hks 0 reply hals] at hm
      rw [replyFromKernel_eqD hkt 0 reply halt] at hm'
      rw [Set.mem_singleton_iff.mp hm] at hz2
      rw [Set.mem_singleton_iff.mp hm'] at hz2'
      obtain ⟨hI2, hA2⟩ := rfkS_equiv aag l hI hA p x 0 reply
      exact hfin _ _ _ hI2 hA2 (tcbOk_rfkS hP hks 0 reply) (rfkS_kheap_self _ _ _ _ _) (rfkS_kheap_self _ _ _ _ _) a hz2 b hz2'
    · exact absurd hc hc'
    · exact absurd hc' hc
    · rw [e] at hz2
      rw [e'] at hz2'
      exact hfin s t x hI hA hP hks hkt a hz2 b hz2'
  · rcases hts : x.tcbState <;> first
      | exact absurd hts hr
      | (rw [hts] at hz1 hz1'
         dsimp only at hz1 hz1'
         rw [pure_mem hz1, pure_mem hz1']
         exact ⟨hI, hA⟩)

/-- What an `ok` run of the front phase says (single state): the cap is held, the extra caps are held in the subject's slots, the buffer is the thread's. -/
theorem frontM_ok {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) {thread : ObjRef} (hown : aag.objAbs thread = aag.subject)
    {x : Tcb} (hk : σ.kheap thread = some (.tcb x)) {cptr : CapRef} {info : MessageInfo} {slot : CslotPtr} {cap : Cap}
    {ex : List (Cap × CslotPtr)} {buf : Option ObjRef}
    (h : (Except.ok (slot, cap, ex, buf), σ) ∈ ((frontM thread cptr info : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) σ).1) :
    Held aag σ slot cap ∧ (∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1 ∧ HolderOkA σ c.2.1) ∧
      buf = ipcBufOfA false x ∧ (Except.ok (cap, slot), σ) ∈ ((lookupCapAndSlot thread cptr : LFMonad DetExt (Cap × CslotPtr)) σ).1 := by
  unfold frontM at h
  rcases bindE_mem h with ⟨⟨cp, sl⟩, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · cases (Prod.mk.inj h2).1
  obtain ⟨e1, hh⟩ := held_of_lookup hp hown (capFault_ok_mem h1)
  have hlk := capFault_ok_mem h1
  subst e1
  dsimp only at h2
  rcases bindE_mem h2 with ⟨b0, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · cases (Prod.mk.inj h4).1
  obtain ⟨b1, s3, h5, e5⟩ := liftE_mem h3
  rw [lookupIpcBuffer_eqAD hk false] at h5
  have e6 := Prod.mk.inj (Set.mem_singleton_iff.mp h5)
  obtain ⟨hb0, hs2⟩ := Prod.mk.inj (show (Except.ok b0, s2) = (Except.ok b1, s3) from e5)
  have hbuf : b0 = ipcBufOfA false x := (Except.ok.inj hb0).trans e6.1
  have hs2' : s2 = s1 := hs2.trans e6.2
  subst hs2'
  rcases bindE_mem h4 with ⟨ex0, s4, h6, h7⟩ | ⟨e, s4, h6, h7⟩
  swap
  · cases (Prod.mk.inj h7).1
  obtain ⟨hm, hex⟩ := lookupExtraCaps_owned hp hown h6
  have e7 := returnOkE_mem h7
  obtain ⟨e8, e9⟩ := Prod.mk.inj e7
  have e8' := Except.ok.inj e8
  simp only [Prod.mk.injEq] at e8'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e8'
  exact ⟨hh, hex, hbuf, hlk⟩

/-! ### The finalise phase -/

/-- The state after `setThreadState t .restart` of a thread whose TCB is `x`. -/
def restartS (σ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt := stsAct (updK σ t (.tcb { x with tcbState := .restart })) t

theorem setThreadState_restart_mem {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {y : Unit × State DetExt}
    (h : y ∈ (setThreadState (Z := DetExt) t .restart σ).1) : y = ((), restartS σ t x) := by
  rw [setThreadState_eq .restart hk] at h
  exact Set.mem_singleton_iff.mp h

/-- The finalise phase of `handleInvocation` (the same term as in `Syscall.lean`). -/
def finM (thread : ObjRef) (blocking calling canDonate : Bool) (oper : Invocation) : PMonad DetExt Unit := do
  withoutPreemption <| setThreadState thread .restart
  let reply ← performInvocation blocking calling canDonate oper
  withoutPreemption <| hiTail thread calling reply

/-- The single-state facts of the finalise phase for the decoded `oper`: the arm precondition after the restart, and, after the invocation, the reply words fit the thread's buffer. -/
structure FinPreP (aag : PASA L) (Pre : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool)
    (thread : ObjRef) (x : Tcb) (oper : Invocation) (s : State DetExt) : Prop where
  pre2 : Pre oper (restartS s thread x)
  post : ∀ y ∈ (performInvocation blocking calling canDonate oper (restartS s thread x)).1, ∀ r, y.1 = Except.ok r →
    TcbOk aag y.2 ∧ RfkPre thread r y.2

/-- The precondition of the finalise phase in one state. -/
def FinSP (aag : PASA L) (Pre : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool) (thread : ObjRef)
    (oper : Invocation) (s : State DetExt) : Prop :=
  ∃ x, s.kheap thread = some (.tcb x) ∧ TcbOk aag s ∧ aag.objAbs thread = aag.subject ∧ FinPreP aag Pre blocking calling canDonate thread x oper s

/-- `FinPreP` at the arm precondition of `performInvocation_rr2`. -/
abbrev FinPre (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool) :=
  FinPreP aag (TopPre2 aag K W blocking calling canDonate) blocking calling canDonate

/-- `FinSP` at the arm precondition of `performInvocation_rr2`. -/
abbrev FinS (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool) :=
  FinSP aag (TopPre2 aag K W blocking calling canDonate) blocking calling canDonate

theorem finM_rrP (aag : PASA L) (l : L) (Pre : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool)
    (hPerf : ∀ inv, PerfArm aag l (Pre inv) (performInvocation blocking calling canDonate inv)) (thread : ObjRef) (oper : Invocation)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : FinSP aag Pre blocking calling canDonate thread oper s) (ht : FinSP aag Pre blocking calling canDonate thread oper t) :
    ∀ x ∈ ((finM thread blocking calling canDonate oper) s).1, ∀ y ∈ ((finM thread blocking calling canDonate oper) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨xs, hks, hPs, hown, fs⟩ := hs
  obtain ⟨xt, hkt, hPt, -, ft⟩ := ht
  have ex : xt = xs := by
    have := tcb_eq_owned aag l hI hA hown
    rw [hks, hkt] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  subst ex
  have hp : aag.canRead thread := canRead_subject hown
  unfold finM
  refine err_bind aag l (fun x hx y hy => ?_) (fun a s1 t1 h1 g1 hI1 hA1 => ?_)
  · obtain ⟨a, s', h, e⟩ := liftE_mem hx
    obtain ⟨b, t', h', e'⟩ := liftE_mem hy
    obtain ⟨hI', hA'⟩ := setThreadState_rr aag l hI hA hp hPs hks hkt .restart (a, s') h (b, t') h'
    rw [e, e']
    exact ⟨rfl, hI', hA'⟩
  · obtain ⟨a0, s0, h0, e0⟩ := liftE_mem h1
    obtain ⟨b0, t0, g0, f0⟩ := liftE_mem g1
    have es := setThreadState_restart_mem hks h0
    have et := setThreadState_restart_mem hkt g0
    obtain ⟨-, hs1⟩ := Prod.mk.inj (show (Except.ok (), s1) = (Except.ok a0, s0) from e0)
    obtain ⟨-, ht1⟩ := Prod.mk.inj (show (Except.ok (), t1) = (Except.ok b0, t0) from f0)
    have s1e : s1 = restartS s thread xt := hs1.trans (Prod.mk.inj es).2
    have t1e : t1 = restartS t thread xt := ht1.trans (Prod.mk.inj et).2
    subst s1e t1e
    refine err_bind aag l (fun x hx y hy => ?_) (fun r s2 t2 h2 g2 hI2 hA2 => ?_)
    · exact hPerf oper _ _ hI1 hA1 fs.pre2 ft.pre2 x hx y hy
    · obtain ⟨hPs2, hrs⟩ := fs.post (Except.ok r, s2) h2 r rfl
      obtain ⟨hPt2, hrt⟩ := ft.post (Except.ok r, t2) g2 r rfl
      have hrs0 := hrs
      have hrt0 := hrt
      obtain ⟨xs2, hks2, -⟩ := hrs0
      obtain ⟨xt2, hkt2, -⟩ := hrt0
      have ex2 : xt2 = xs2 := by
        have := tcb_eq_owned aag l hI2 hA2 hown
        rw [hks2, hkt2] at this
        exact (KernelObject.tcb.inj (Option.some.inj this)).symm
      subst ex2
      intro x hx y hy
      obtain ⟨a, s', h, e⟩ := liftE_mem hx
      obtain ⟨b, t', h', e'⟩ := liftE_mem hy
      obtain ⟨hI', hA'⟩ := tail_rr aag l hI2 hA2 hp hPs2 hks2 hkt2 calling r hrs hrt (a, s') h (b, t') h'
      rw [e, e']
      exact ⟨rfl, hI', hA'⟩

theorem finM_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (W : Invocation → State DetExt → Prop)
    (blocking calling canDonate : Bool)
    (hW : ∀ inv, ¬ TopCov2 aag inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) (thread : ObjRef) (oper : Invocation)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : FinS aag K W blocking calling canDonate thread oper s) (ht : FinS aag K W blocking calling canDonate thread oper t) :
    ∀ x ∈ ((finM thread blocking calling canDonate oper) s).1, ∀ y ∈ ((finM thread blocking calling canDonate oper) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  finM_rrP aag l _ blocking calling canDonate (performInvocation_rr2 aag l ctx c W blocking calling canDonate hW) thread oper hI hA hs ht

/-! ### The assembly -/

theorem err_bind_nd {ε α β : Type} (aag : PASA L) (l : L) {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β} {s t : State DetExt}
    (hnd : NdSimE m s t) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hf : ∀ a, (Except.ok a, s) ∈ (m s).1 → (Except.ok a, t) ∈ (m t).1 → ∀ x ∈ ((f a) s).1, ∀ y ∈ ((f a) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ x ∈ ((m >>= f : NonDetE (State DetExt) ε β) s).1, ∀ y ∈ ((m >>= f : NonDetE (State DetExt) ε β) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  refine err_bind aag l (fun x hx y hy => ?_) (fun a s1 t1 h1 g1 _ _ => ?_)
  · obtain ⟨e, e1, e2⟩ := ndsim_unique hnd hx hy
    rw [e1, e2]
    exact ⟨e, hI, hA⟩
  · obtain ⟨-, e1, e2⟩ := ndsim_unique hnd h1 g1
    have e1' : s1 = s := e1
    have e2' : t1 = t := e2
    subst e1' e2'
    exact hf a h1 g1

/-- The decode step of `handleInvocation` (the same term as in `Syscall.lean`). -/
def decStep (firstPhase : Bool) (cptr : CapRef) (thread : ObjRef) (info : MessageInfo) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad DetExt Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    decodeInvocation firstPhase info.miLabel args cptr slot cap extracaps buffer

theorem handleInvocation_eq (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) =
      (do
        let thread ← NonDetE.liftE <| NonDet.gets fun s : State DetExt => s.curThread
        let info ← withoutPreemption <| getMessageInfo thread
        syscall (frontM thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
          (decStep firstPhase cptr thread info) (fun err => NonDet.when calling <| replyFromKernel thread <| msgFromSyscallError err)
          (finM thread blocking calling canDonate)) := rfl

/-- The pair relation of the decode phase between the two start states: the [S] facts (finality, for a held thread cap; the arch decoders, for the arch cap the call looks up: `ConfDecodeTop`). -/
structure DecRel (aag : PASA L) (thread : ObjRef) (cptr : CapRef) (s t : State DetExt) : Prop where
  fin : ∀ (sl : CslotPtr) (th : ObjRef), capsOfState s sl = some (.threadCap th) → FinalAgree aag s t
  arch : ∀ (slot : CslotPtr) (cap : Cap),
    (Except.ok (cap, slot), s) ∈ ((lookupCapAndSlot thread cptr : LFMonad DetExt (Cap × CslotPtr)) s).1 →
    ∀ (label : Data) (args : List Data) (ci : CapRef) (a : ArchCap) (ex : List (Cap × CslotPtr)), cap = .archObjectCap a →
      (∀ ec ∈ ex, aag.objAbs ec.2.1 = aag.subject ∧ capsOfState s ec.2 = some ec.1) →
      NdSimE (archDecodeInvocation label args ci slot a ex : SEMonad DetExt ArchInvocation) s t

/-- The single-state precondition of `handleInvocation` for the run's `thread` and `info`. -/
structure HiPreP (aag : PASA L) (K : State DetExt → Prop) (Pre : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (thread : ObjRef) (info : MessageInfo) (s : State DetExt) : Prop where
  cur : s.curThread = thread
  di : DecInv aag K blocking calling canDonate s
  tk : TcbOk aag s
  tcb : ∃ x, s.kheap thread = some (.tcb x) ∧ info = dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register) ∧
    ∀ b, ipcBufOfA false x = some b → b.toNat % 2 ^ msgAlignBits = 0 ∧ b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a
  bound : ∀ sl sc scp sc' n t, Held aag s sl (.schedContextCap sc scp) → s.kheap sc = some (.schedContext sc' n) → sc'.scTcb = some t → aag.canRead t
  flt : ∀ f, (Except.error f, s) ∈ (frontM thread cptr info s).1 → FhNull thread s ∨ ∃ e, FhEp aag thread e f s
  err : ∀ e, RfkPre thread (msgFromSyscallError e).2 s
  fin : ∀ a oper, (Except.ok a, s) ∈ (frontM thread cptr info s).1 → (Except.ok oper, s) ∈ (decStep firstPhase cptr thread info a s).1 →
    FinSP aag Pre blocking calling canDonate thread oper s

/-- `HiPreP` at the arm precondition of `performInvocation_rr2`. -/
abbrev HiPre (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool) :=
  HiPreP aag K (TopPre2 aag K W blocking calling canDonate) blocking calling canDonate

theorem handler_tcb_eq {aag : PASA L} (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {th : ObjRef}
    (hown : aag.objAbs th = aag.subject) {x y : Tcb} (hx : s.kheap th = some (.tcb x)) (hy : t.kheap th = some (.tcb y)) : y = x := by
  have := tcb_eq_owned aag l hI hA hown
  rw [hx, hy] at this
  exact (KernelObject.tcb.inj (Option.some.inj this)).symm

theorem faultArm_rr (aag : PASA L) (l : L) (Rl : State DetExt → State DetExt → Prop) (blocking : Bool) (thread : ObjRef) (f : Fault)
    {Pre : State DetExt → Prop} (hown : aag.objAbs thread = aag.subject) (hP : ∀ s, Pre s → FhNull thread s ∨ ∃ e, FhEp aag thread e f s) :
    ERRr aag l Rl Pre (withoutPreemption (NonDet.when blocking (handleFault thread f) : SMonad DetExt Unit) : PMonad DetExt Unit) := by
  intro s t hI hA _ hs ht x hx y hy
  obtain ⟨a, s', h, e⟩ := liftE_mem hx
  obtain ⟨b, t', h', e'⟩ := liftE_mem hy
  rw [e, e']
  cases blocking
  · unfold NonDet.when at h h'
    rw [if_neg (by decide)] at h h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h')
    exact ⟨rfl, hI, hA⟩
  · unfold NonDet.when at h h'
    rw [if_pos rfl] at h h'
    rcases hP s hs with ⟨x1, hk1, hn1⟩ | ⟨e1, x1, b1, r1, hk1, hh1, hn1⟩ <;> rcases hP t ht with ⟨x2, hk2, hn2⟩ | ⟨e2, x2, b2, r2, hk2, hh2, hn2⟩
    · exact ⟨rfl, ((handleFault_null_rr aag l thread f) s t hI hA ⟨x1, hk1, hn1⟩ ⟨x2, hk2, hn2⟩ (a, s') h (b, t') h').2⟩
    · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
      rw [e12, hn1] at hh2
      cases hh2
    · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
      rw [e12, hh1] at hn2
      cases hn2
    · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
      rw [e12] at hk2 hh2 hn2
      rw [hh1] at hh2
      obtain ⟨rfl, rfl, rfl⟩ := Cap.endpointCap.inj hh2
      exact ⟨rfl, ((handleFault_ep_rr aag l hown f) s t hI hA ⟨x1, b1, r1, hk1, hh1, hn1⟩ ⟨x1, b1, r1, hk2, hh1, hn2⟩ (a, s') h (b, t') h').2⟩

theorem errArm_rr (aag : PASA L) (l : L) (Rl : State DetExt → State DetExt → Prop) (calling : Bool) (thread : ObjRef) (e : SyscallError)
    {Pre : State DetExt → Prop} (hown : aag.objAbs thread = aag.subject) (hP : ∀ s, Pre s → RfkPre thread (msgFromSyscallError e).2 s) :
    ERRr aag l Rl Pre (withoutPreemption (NonDet.when calling (replyFromKernel thread (msgFromSyscallError e)) : SMonad DetExt Unit) : PMonad DetExt Unit) := by
  intro s t hI hA _ hs ht x hx y hy
  obtain ⟨a, s', h, e1⟩ := liftE_mem hx
  obtain ⟨b, t', h', e2⟩ := liftE_mem hy
  rw [e1, e2]
  cases calling
  · unfold NonDet.when at h h'
    rw [if_neg (by decide)] at h h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h')
    exact ⟨rfl, hI, hA⟩
  · unfold NonDet.when at h h'
    rw [if_pos rfl] at h h'
    exact ⟨rfl, replyFromKernel_rr aag l hown (msgFromSyscallError e).1 (msgFromSyscallError e).2 hI hA (hP s hs) (hP t ht) (a, s') h (b, t') h'⟩

/-- The precondition of the whole call in one state. -/
def HiTopP (aag : PASA L) (K : State DetExt → Prop) (Pre : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (s : State DetExt) : Prop := ∃ info, HiPreP aag K Pre blocking calling canDonate firstPhase cptr s.curThread info s

/-- `HiTopP` at the arm precondition of `performInvocation_rr2`. -/
abbrev HiTop (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (blocking calling canDonate : Bool) :=
  HiTopP aag K (TopPre2 aag K W blocking calling canDonate) blocking calling canDonate

/-- `handleInvocation_rr` over any arm precondition `Pre` that `performInvocation` respects (`hPerf`). -/
theorem handleInvocation_rrP (aag : PASA L) (l : L) (K : State DetExt → Prop) (Pre : Invocation → State DetExt → Prop)
    (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hPerf : ∀ inv, PerfArm aag l (Pre inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t) (hs : HiTopP aag K Pre blocking calling canDonate firstPhase cptr s)
    (ht : HiTopP aag K Pre blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rw [handleInvocation_eq]
  obtain ⟨i1, hs⟩ := hs
  obtain ⟨i2, ht⟩ := ht
  obtain ⟨xs, hks, hinf, hsb⟩ := hs.tcb
  obtain ⟨xt, hkt, hinf', hsb'⟩ := ht.tcb
  have hown : aag.objAbs s.curThread = aag.subject := hs.di.own
  have hxe : xt = xs := by
    rw [hs.cur] at hks
    rw [ht.cur, ← hI.curThread, hs.cur] at hkt
    exact handler_tcb_eq l hI hA (hs.cur ▸ hown) hks hkt
  subst hxe
  have hct : s.curThread = t.curThread := hI.curThread
  refine err_bind_nd aag l (NdSimE.liftE (NdSim.gets hct)) hI hA (fun thread h1 g1 => ?_)
  have e1 : thread = s.curThread := by
    obtain ⟨a', s', h, e⟩ := liftE_mem h1
    exact (Except.ok.inj (Prod.mk.inj e).1).symm ▸ (Prod.mk.inj (Set.mem_singleton_iff.mp (show (a', s') ∈ ({(s.curThread, s)} : Set (ObjRef × State DetExt)) from h))).1
  subst e1
  have hks' : s.kheap s.curThread = some (.tcb xt) := hs.cur ▸ hks
  have hkt' : t.kheap s.curThread = some (.tcb xt) := hct ▸ (ht.cur ▸ hkt)
  refine err_bind_nd aag l (NdSimE.liftE (getMessageInfo_sim aag l hI hA hown hks')) hI hA (fun info h2 g2 => ?_)
  have e2 : info = dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register) := by
    obtain ⟨a', s', h, e⟩ := liftE_mem h2
    rw [getMessageInfo_eqAD hks'] at h
    exact (Except.ok.inj (Prod.mk.inj e).1).symm ▸ (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
  subst e2
  subst hinf
  subst hinf'
  have ht' : HiPreP aag K Pre blocking calling canDonate firstPhase cptr s.curThread (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)) t := by
    rw [hct]; exact ht
  intro x hx y hy
  refine syscall_rr_rel aag l (DecRel aag s.curThread cptr) (HiPreP aag K Pre blocking calling canDonate firstPhase cptr s.curThread
    (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register))) (FinSP aag Pre blocking calling canDonate s.curThread)
    (fun s1 t1 hI1 hA1 hR1 hs1 ht1 => ?_) (fun a s1 t1 hI1 hA1 hR1 hs1 ht1 hmem => ?_)
    (fun f => faultArm_rr aag l (DecRel aag s.curThread cptr) blocking s.curThread f hown (fun s1 h => h.1.flt f h.2))
    (fun a e => errArm_rr aag l (DecRel aag s.curThread cptr) calling s.curThread e hown (fun s1 h => h.1.err e))
    (fun oper s1 t1 hI1 hA1 _ hs1 ht1 => finM_rrP aag l Pre blocking calling canDonate hPerf s.curThread oper hI1 hA1 hs1 ht1)
    (fun a oper s1 hs1 h1 h2 => hs1.fin a oper h1 h2) s t hI hA hR hs ht' x hx y hy
  · obtain ⟨x1, hk1, hinf1, hsb1⟩ := hs1.tcb
    have hown1 : aag.objAbs s.curThread = aag.subject := hs1.cur ▸ hs1.di.own
    exact frontM_sim aag l hs1.di.refined hI1 hA1 hown1 hk1 cptr _ (by rw [hinf1]; exact miExtraCaps_le _) hsb1
  · obtain ⟨slot, cap, ex, buf⟩ := a
    obtain ⟨x1, hk1, hinf1, hsb1⟩ := hs1.tcb
    have hown1 : aag.objAbs s.curThread = aag.subject := hs1.cur ▸ hs1.di.own
    obtain ⟨hh, hex, hbuf, hlk⟩ := frontM_ok hs1.di.refined hown1 hk1 hmem
    show NdSimE ((do let args ← NonDetE.liftE <| getMrs s.curThread buf (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register))
                     decodeInvocation firstPhase (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miLabel args cptr slot cap ex buf) :
      SEMonad DetExt Invocation) s1 t1
    refine NdSimE.bind (NdSimE.liftE (getMrs_sim aag l hI1 hA1 hown1 buf _ (fun b hb => hsb1 b (hbuf.symm.trans hb)))) (fun args _ => ?_)
    exact decodeInvocation_sim aag l hs1.di.refined ht1.di.refined hI1 hA1 firstPhase _ args cptr slot cap ex buf
      { held := ⟨hh.own, hh.cap⟩
        exs := fun ec hec => ⟨(hex ec hec).1, (hex ec hec).2.1⟩
        cur := canRead_subject hs1.di.own
        bound := fun sc scp sc' n t0 hc hk hsc => hs1.bound slot sc scp sc' n t0 (hc ▸ hh) hk hsc
        fin := fun th hc => hR1.fin slot th (hc ▸ hh.cap) }
      (fun a' hc => hR1.arch slot cap hlk _ args cptr a' ex hc (fun ec hec => ⟨(hex ec hec).1, (hex ec hec).2.1⟩))

/-- **`handleInvocation` respects the equivalence** (l4v `handle_invocation_reads_respects`): the look-up, decode and perform of an invocation on `State DetExt`, with `performInvocation_rr2`'s
context `ctx` / `c` / `hW`; the single-state precondition is `HiTop`, the pair relation `DecRel`. -/
theorem handleInvocation_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (W : Invocation → State DetExt → Prop)
    (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov2 aag inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t) (hs : HiTop aag K W blocking calling canDonate firstPhase cptr s)
    (ht : HiTop aag K W blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  handleInvocation_rrP aag l K _ blocking calling canDonate firstPhase cptr (performInvocation_rr2 aag l ctx c W blocking calling canDonate hW) hI hA hR hs ht

end

end Fl4ProofsA64.P4
