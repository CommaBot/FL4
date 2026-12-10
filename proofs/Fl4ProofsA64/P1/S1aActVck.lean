import Fl4ProofsA64.P1.S1aActFinish

/-!
W27 handoff (NOT integrated, has one `sorry`): `vcpu.check` keeps `SchedAct`.
Green: the non-`RUNNING_VM` branch and the `RUN_VCPU = 0` branch (`set_reg.schedAct`, `set_thread_state.schedAct`).
Open (the `sorry`): the bound-notification branch (`Ntfn.set_state` then `vcpu.complete_run`, ~20 write steps); needs the `RQ`-route
walk with `Vc`-word footprints (`hW`/`hvc`) and the run-frame `hBuf` of `vcpu.check.swS`. `hpw` of the `vck` route cannot be given in P1.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {A : Type _} {ar : machine.Arch A}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

theorem vcpu.check.schedAct' (hA : P0.ArchTotal ar) (s : S) (a : A)
    (h : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => SchedAct st s' ⦄ := by
  have hb := EntryInv.vckBlk h
  have hq := h.1.choose_spec.choose_spec
  have hT := hq.tcbs
  have hcT : L.curW s ∈ T := hq.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hvm0
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hv0 : L.mem s (core.num.U64.wrapping_add (L.curW s) 3672#u64) = 0#u64
  · rw [if_pos hv0]
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s _ L.total) fun ip _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP ip (hT _ hcT)
      (by simp [layout.reg.FAULT_IP])) ?_
    rintro s2 ⟨K, hK, e2⟩
    subst e2
    have hK' : K.val < 3328 := by have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
                                  omega
    obtain ⟨h2, -, n2⟩ := regW_all (K := K) (v := ip) hb hcT (by omega) hK' (by omega)
    have hs2 := hs.wrTcb (K := K) (v := ip) hT hcT hcT (hq.nodes _ hq.cur) (by omega) (by omega) (by omega) (by omega)
    refine WP.spec_bind (sched.set_thread_state.schedAct _ _ sched.TS_RUNNING
      h2.1.choose_spec.choose_spec hcT hs2) ?_
    intro s3 h3
    exact (WP.spec_ok _).2 h3
  · rw [if_neg hv0]
    sorry

end

end Fl4ProofsA64.P1
