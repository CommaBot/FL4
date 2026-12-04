/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A): **a `FootD` write keeps the concrete domain words**
(`DomWordsA`): the kernel-state words below 224 are no TCB field, node word, SC word, frame word or endpoint /
notification queue word.  No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3KEntrySchedA
import Fl4ProofsA64.P3.ScDomainA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The `K8` write set lies in the base one. -/
private theorem kw8_kwA {T Cs Sg Scs Es : Set U64} {Z : U64 → Nat} {s : S} {b : U64}
    (h : K8.KW st T Cs Sg Scs Z Es s b) : KW st T Cs Sg Scs Z Es s b := by
  rcases h with ⟨y, hy, K, k1, k2, k3, k4, e⟩ | h
  · exact Or.inl ⟨y, hy, K, by omega, k2, k3, k4.1, e⟩
  · exact Or.inr h

theorem domWords_of_footA {T Cs Ω : Set U64} {H : Heap} {Sg Scs Ac : Set U64} {Z : U64 → Nat} {s s' : S}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} (q : SchedQueuesInv st T Cs Ω H s Q R)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (al : (L.ksb s).val % 8 = 0)
    (w : WritesIn st s s' (fun b => KW st T Cs Sg Scs Z (EH H) s b ∨ DbgW st T Cs s b)) :
    DomWordsA (st := st) s s' := by
  refine ⟨w.1, w.2.1, fun b ba lo hi => ?_⟩
  refine WritesIn.mem_eq w ba fun hF => ?_
  have ba8 : b.val % 8 = 0 := ba
  let o : U64 := ⟨BitVec.ofNat 64 (b.val - (L.ksb s).val)⟩
  have ov : o.val = b.val - (L.ksb s).val := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eb : wa (L.ksb s) o = b := by
    apply UScalar.eq_of_val_eq
    have := b.hBounds
    rw [wa_valm, ov, Nat.mod_eq_of_lt (by scalar_tac)]
    omega
  have hΩ : b ∈ Ω := eb ▸ hSg.ksΩ o (by omega) (by omega)
  have hout := q.omega _ hΩ
  rcases hF with hk | hd
  · rcases hk with ⟨y, hy, K, -, k2, -, -, e⟩ | ⟨c, hc, o', ho', -, e⟩ | hm | ⟨c, hc, hin⟩ | ⟨e', he', hb'⟩
    · exact out_ne_field hout hy (q.tcbs y hy) k2 (by rw [e])
    · exact out_ne_node hout hc (q.nodes c hc) ho' (by rw [e])
    · rcases hSg.ks _ hm with h | h <;> omega
    · have h1 := hin.1
      have h2 := hin.2
      rcases hS.scKs c hc with h | h <;> omega
    · obtain ⟨E, EQ, w1, -, wΩ, -, -, ty⟩ := q.eps
      have heE : e' ∈ E := (ty.2.2.1 e').2 he'
      obtain ⟨hE', -, -⟩ := w1 e' heE
      have := wΩ e' heE b hΩ
      rcases hb' with rfl | rfl
      · rw [epHeadA_val] at this; omega
      · rw [epTSA_val hE'] at this; omega
  · rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
    · exact out_ne_field hout hy (q.tcbs y hy) (K := 3576#u64) (by simp) (by rw [e]; try rfl)
    · exact out_ne_field hout hy (q.tcbs y hy) (K := 3584#u64) (by simp) (by rw [e]; try rfl)
    · exact out_ne_node hout hc (q.nodes c hc) (by rw [debug_val]; omega) (by rw [e])

theorem domWords_of_footDA {T Cs Ω : Set U64} {H : Heap} {Sg Scs Ac : Set U64} {Z : U64 → Nat} {s s' : S}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} (q : SchedQueuesInv st T Cs Ω H s Q R)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (al : (L.ksb s).val % 8 = 0)
    (w : K8.FootD st T Cs Sg Scs Z (EH H) s s') : DomWordsA (st := st) s s' :=
  domWords_of_footA q hS hSg al (WritesIn.mono w fun _ h => Or.imp kw8_kwA id h)

end

end Fl4ProofsA64.P3.Sched
