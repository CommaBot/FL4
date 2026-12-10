/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, the domain-schedule arms of `invokeDomain`** (l4v `invoke_domain_reads_respects`,
`domain_set_start`, `domain_schedule_configure`).

`domainScheduleConfigure` and `domainSetStart` write only the domain-schedule fields (`DomKeyX`, `domainTime`) with arguments that do not depend on
the state but for the list length, which `ReadsEquivX.domSched` gives equal. `domainSetStart` then runs `rescheduleRequired`
(`rescheduleRequired_rrX`, premises `SwOkX` and `hsc` as there). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfSchedRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The domain-schedule fields written by `domainScheduleConfigure` and `domainSetStart`. -/
def domUpd (s : State DetExt) (a : List (Domain × DomainDuration)) (i n : Nat) (dt : Ticks) : State DetExt :=
  { s with domainList := a, domainStartIndex := i, domainIndex := n, domainTime := dt }

omit [HasIoAbs L] in
theorem StatesEquivForX.dfields {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (a a' : List (Domain × DomainDuration)) (i i' n n' : Nat) (dt dt' : Ticks) :
    StatesEquivForX P Q R S T (domUpd s a i n dt) (domUpd t a' i' n' dt') :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

theorem domUpd_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {a a' : List (Domain × DomainDuration)} {i i' n n' : Nat} {dt : Ticks} (hd : (a, n, i) = (a', n', i')) :
    ReadsEquivX aag (domUpd s a i n dt) (domUpd t a' i' n' dt) ∧ AffectsEquivX aag l (domUpd s a i n dt) (domUpd t a' i' n' dt) :=
  ⟨{ hI with states := fun d hd' => StatesEquivForX.dfields (hI.states d hd') a a' i i' n n' dt dt, domainTime := rfl, domSched := hd },
   fun hc => StatesEquivForX.dfields (hA hc) a a' i i' n n' dt dt⟩

theorem domainScheduleConfigure_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (index : Nat) (domain : Domain) (duration : DomainDuration)
    {x y : Unit × State DetExt} (hx : x ∈ ((domainScheduleConfigure index domain duration : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((domainScheduleConfigure index domain duration : SMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have ex : x = ((), domUpd s (s.domainList.set index (domain, duration)) s.domainStartIndex s.domainIndex s.domainTime) := hx
  have ey : y = ((), domUpd t (t.domainList.set index (domain, duration)) t.domainStartIndex t.domainIndex t.domainTime) := hy
  obtain ⟨e1, e2⟩ := Prod.mk.inj hI.domSched
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  obtain ⟨hI', hA'⟩ := domUpd_equiv hI hA (dt := s.domainTime) (a := s.domainList.set index (domain, duration))
    (a' := t.domainList.set index (domain, duration)) (i := s.domainStartIndex) (i' := t.domainStartIndex) (n := s.domainIndex)
    (n' := t.domainIndex) (by rw [e1, e2, e3])
  have hT : t.domainTime = s.domainTime := hI.domainTime.symm
  rw [ex, ey, hT]
  exact ⟨rfl, hI', hA'⟩

theorem domainSetStart_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : SwOkX aag s)
    (hsc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc)
    (index : Nat) {x y : Unit × State DetExt} (hx : x ∈ ((domainSetStart index : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((domainSetStart index : SMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold domainSetStart at hx hy
  obtain ⟨⟨u1, a1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨v1, b1⟩, g1, hy1⟩ := bind_mem hy
  have ea : a1 = { s with domainStartIndex := index } := (Prod.mk.inj h1).2
  have eb : b1 = { t with domainStartIndex := index } := (Prod.mk.inj g1).2
  subst ea eb
  obtain ⟨⟨u2, a2⟩, h2, hx2⟩ := bind_mem hx1
  obtain ⟨⟨v2, b2⟩, g2, hy2⟩ := bind_mem hy1
  have ea : a2 = { { s with domainStartIndex := index } with domainTime := 0 } := (Prod.mk.inj h2).2
  have eb : b2 = { { t with domainStartIndex := index } with domainTime := 0 } := (Prod.mk.inj g2).2
  subst ea eb
  obtain ⟨y3, h3, hx3⟩ := bind_mem hx2
  obtain ⟨z3, g3, hy3⟩ := bind_mem hy2
  have e3 : y3 = (s.domainList.length, _) := h3
  have f3 : z3 = (t.domainList.length, _) := g3
  subst e3 f3
  obtain ⟨⟨u4, a4⟩, h4, hx4⟩ := bind_mem hx3
  obtain ⟨⟨v4, b4⟩, g4, hy4⟩ := bind_mem hy3
  have ea : a4 = domUpd s s.domainList index (s.domainList.length - 2) 0 := (Prod.mk.inj h4).2
  have eb : b4 = domUpd t t.domainList index (t.domainList.length - 2) 0 := (Prod.mk.inj g4).2
  subst ea eb
  have ll : s.domainList.length = t.domainList.length := congrArg List.length (Prod.mk.inj hI.domSched).1
  rw [← ll] at hy4
  obtain ⟨hI', hA'⟩ := domUpd_equiv hI hA (a := s.domainList) (a' := t.domainList) (i := index) (i' := index) (n := s.domainList.length - 2)
    (n' := s.domainList.length - 2) (dt := 0) (by rw [(Prod.mk.inj hI.domSched).1])
  obtain ⟨hI2, hA2, -⟩ := rescheduleRequired_rrX aag l hI' hA' hs hsc hx4 hy4
  exact ⟨rfl, hI2, hA2⟩

end

end Fl4Proofs.P4
