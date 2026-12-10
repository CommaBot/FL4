/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, every CNode invocation** (l4v `invoke_cnode_reads_respects`): delete, revoke and
badged-cancel beside the insert / move / rotate arms of `invokeCnode_rr`.
Premises (`XcdrPre`): for delete and revoke the `rec_del` bundle `RdCtxX` (**[W]**/**[P]**) with `X86HwP`; **[S]** the arm's readability,
labels and, for badged cancel, `XcbsInv` of the endpoint's queue in both runs. No [J].
-/
import Fl4Proofs.P4.ConfCancelBadgedX
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfRevokeX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What each CNode invocation needs of the two start states. -/
def XcdrPre (aag : PASX L) (l : L) (K : State DetExt → Prop) (s t : State DetExt) : CnodeInvocation → Prop
  | .revokeCall slot => RvRX aag l K slot s t
  | .deleteCall slot => RdRX aag l K (.cTEDeleteCall slot true) s t
  | .cancelBadgedSendsCall (.endpointCap ep b _) => b ≠ 0 →
      ∃ z, s.kheap ep = some (.endpoint z) ∧ t.kheap ep = some (.endpoint z) ∧
        XcbsInv aag ep s z.epQueue ∧ XcbsInv aag ep t z.epQueue
  | .cancelBadgedSendsCall _ => True
  | i => CnodeRR aag i ∧ CdtLab aag s ∧ CdtLab aag t

/-- **`invoke_cnode_reads_respects`**, every arm. -/
theorem invokeCnode_rr_all [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (i : CnodeInvocation) (h : XcdrPre aag l K s t i)
    {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((invokeCnode i : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeCnode i : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases i with
  | revokeCall slot => exact capRevoke_rr ctx h hx hy
  | deleteCall slot => exact capDelete_rr ctx h hx hy
  | insertCall cap a b => exact invokeCnode_rr hI hA h.2.1 h.2.2 h.1 hx hy
  | moveCall cap a b => exact invokeCnode_rr hI hA h.2.1 h.2.2 h.1 hx hy
  | rotateCall c1 c2 a b c => exact invokeCnode_rr hI hA h.2.1 h.2.2 h.1 hx hy
  | cancelBadgedSendsCall cap =>
    cases cap with
    | endpointCap ep b r =>
      unfold invokeCnode withoutPreemption at hx hy
      obtain ⟨u, s', hu, rfl⟩ := liftE_mem hx
      obtain ⟨v, t', hv, rfl⟩ := liftE_mem hy
      refine ⟨show (Except.ok u : Except Unit Unit) = Except.ok v from congrArg _ (Subsingleton.elim u v), ?_⟩
      rcases when_memS hu with ⟨hb, hm⟩ | ⟨hb, e⟩ <;> rcases when_memS hv with ⟨hb', hm'⟩ | ⟨hb', e'⟩
      · obtain ⟨z, ks, kt, is, it⟩ := h hb
        exact cancelBadgedSends_rr hI hA ks kt is it hm hm'
      · exact absurd hb hb'
      · exact absurd hb' hb
      · obtain ⟨-, es⟩ := Prod.mk.inj e
        obtain ⟨-, et⟩ := Prod.mk.inj e'
        change ReadsEquivX aag s' t' ∧ AffectsEquivX aag l s' t'
        rw [es, et]; exact ⟨hI, hA⟩
    | _ =>
      unfold invokeCnode at hx
      exact (liftE_fail hx).elim

end

end Fl4Proofs.P4
