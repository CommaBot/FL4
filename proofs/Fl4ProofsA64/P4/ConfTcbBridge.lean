/-
P4 (DESIGN.md §9), confidentiality **C5, the TCB arm of the decode → perform bridge, part 1** (the register / suspend / resume / notification / TLS labels).

`TcbPreF` (`ConfInvTopFull`) is the arm precondition of a TCB invocation: its static premises `TcbOkF` and its state precondition. For the labels of `EasyLbl` the static part is **derived** from the decoder's output and the held caps (`tcbOkF_of_decode`):
the invoked thread is the thread cap's (`HeldOwned.threadCap`), the source of a `copyRegisters` is a held extra thread cap, the notification of a bind is held with receive and reset (`decodeBindNotification_owned`).
The named premise of the bridge is `TcbSt aag K W label i s`, guarded by the decoded `i` and its label: for an easy label, the state half (`TcbOkF → TcbPreF`) and `src ≠ d` of a `copyRegisters` (the decoder does not check it: [S]);
for the other labels (sched, caps, configure, set-space, …: the next slices) the whole `TcbPreF` as before. No free `∀ σ` hook. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvTopFull
import Fl4ProofsA64.P4.AcDecodeS2c
import Fl4ProofsA64.P4.AcDecodeTcbSchedS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

section dec
variable {Z : Type} [StateExt Z] {aag : PASA L} {σ : State Z}

theorem decodeSetPriority_fact {args : List Data} {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)}
    {inv : TcbInvocation} {s s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeSetPriority args cap slot ex : SEMonad Z TcbInvocation) s).1) :
    ∃ tg sl fh m p sc, inv = .threadControlSched tg sl fh m p sc ∧ tg = objRefOf cap ∧ sl = slot ∧ InstOk aag (objRefOf cap) fh := by
  unfold decodeSetPriority at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨_, _, h1, h⟩ := bindE_ok h
  rw [(returnOkE_ok h1).1] at h
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, instOk_none _⟩

theorem decodeSetMcpriority_fact {args : List Data} {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)}
    {inv : TcbInvocation} {s s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeSetMcpriority args cap slot ex : SEMonad Z TcbInvocation) s).1) :
    ∃ tg sl fh m p sc, inv = .threadControlSched tg sl fh m p sc ∧ tg = objRefOf cap ∧ sl = slot ∧ InstOk aag (objRefOf cap) fh := by
  unfold decodeSetMcpriority at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨_, _, h1, h⟩ := bindE_ok h
  rw [(returnOkE_ok h1).1] at h
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, instOk_none _⟩

theorem decodeSetSchedParams_fact (hp : PasRefined aag σ) {args : List Data} {cap : Cap} {slot : CslotPtr}
    {ex : List (Cap × CslotPtr)} (hx : ∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1) (ht : aag.objAbs (objRefOf cap) = aag.subject)
    {inv : TcbInvocation} {s s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeSetSchedParams args cap slot ex : SEMonad Z TcbInvocation) s).1) :
    ∃ tg sl fh m p sc, inv = .threadControlSched tg sl fh m p sc ∧ tg = objRefOf cap ∧ sl = slot ∧ InstOk aag (objRefOf cap) fh := by
  unfold decodeSetSchedParams at h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨hl, h⟩ := bindE_when h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  replace h := bindE_ret h
  have hl' : 0 < ex.length ∧ 1 < ex.length ∧ 2 < ex.length := ⟨by omega, by omega, by omega⟩
  obtain ⟨hs2, hc2⟩ := hx _ (the_getElem_mem ex 2 hl'.2.2)
  dsimp only at h
  generalize (the ex[0]?).1 = c0 at h
  cases c0 <;> try (dsimp only at h; thr h)
  dsimp only at h
  replace h := bindE_ret h
  obtain ⟨_, _, h3, h⟩ := bindE_ok h
  obtain ⟨_, _, h4, h⟩ := bindE_ok h
  obtain ⟨scOpt, _, h5, h⟩ := bindE_ok h
  obtain ⟨fh, _, h6, h⟩ := bindE_ok h
  rw [(returnOkE_ok h).1]
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, handlerEp_inst hp ht hs2 hc2 h6⟩

end dec

/-- The TCB labels whose static premise is derived by `tcbOkF_of_decode`. -/
def EasyLbl (label : Data) : Prop :=
  genInvocationType label = .tcbReadRegisters ∨ genInvocationType label = .tcbWriteRegisters ∨ genInvocationType label = .tcbCopyRegisters ∨
  genInvocationType label = .tcbSuspend ∨ genInvocationType label = .tcbResume ∨ genInvocationType label = .tcbBindNotification ∨
  genInvocationType label = .tcbUnbindNotification ∨ genInvocationType label = .tcbSetTLSBase ∨
  genInvocationType label = .tcbSetPriority ∨ genInvocationType label = .tcbSetMCPriority ∨ genInvocationType label = .tcbSetSchedParams

/-- **The state premise of the TCB arm** for the decoded `i` of the label `label` (module docstring). -/
def TcbSt (aag : PASA L) (K : State DetExt → Prop) (W : State DetExt → Prop) (label : Data) (i : TcbInvocation) (s : State DetExt) : Prop :=
  (EasyLbl label → (∀ d src a b c e f, i = .copyRegisters d src a b c e f → src ≠ d) ∧ (TcbOkF aag i → TcbPreF aag K W i s)) ∧
  (¬ EasyLbl label → TcbPreF aag K W i s)

theorem schedOkF {aag : PASA L} {t : ObjRef} {slot : CslotPtr} {fh : Option (Cap × CslotPtr)} {m p : Option (Word8 × ObjRef)} {sc : Option (Option ObjRef)}
    (hto : aag.objAbs t = aag.subject) (hsl : aag.objAbs slot.1 = aag.subject) (hI : InstOk aag t fh) :
    TcbOkF aag (.threadControlSched t slot fh m p sc) := by
  refine ⟨hto, canRead_subject hto, ?_⟩
  rcases fh with _ | ⟨c, src⟩
  · trivial
  · have hs := (hI c src rfl).1
    exact ⟨canRead_subject hs, canRead_subject hsl, hs.trans hto.symm⟩

theorem tcbOkF_of_decode {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) {t : ObjRef} (ht : HeldOwned aag σ (.threadCap t))
    {ex : List (Cap × CslotPtr)} (hex : ∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1) {label : Data} {args : List Data} {slot : CslotPtr}
    (hsl : aag.objAbs slot.1 = aag.subject) {i : TcbInvocation} {s' : State DetExt}
    (hne : ∀ d src a b c e f, i = .copyRegisters d src a b c e f → src ≠ d) (he : EasyLbl label)
    (hd : (Except.ok i, s') ∈ ((decodeTcbInvocation label args (.threadCap t) slot ex : SEMonad DetExt TcbInvocation) σ).1) : TcbOkF aag i := by
  have hto : aag.objAbs t = aag.subject := ht.threadCap hp
  have hx : ∀ c ∈ ex, HeldOwned aag σ c.1 := fun c hc => ⟨c.2, (hex c hc).1, (hex c hc).2⟩
  unfold decodeTcbInvocation at hd
  rcases he with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg <;> rw [hg] at hd
  · obtain ⟨-, f, n, e, rfl⟩ := decodeReadRegisters_ok hd
    exact hto
  · obtain ⟨-, f, vs, e, rfl⟩ := decodeWriteRegisters_ok hd
    exact hto
  · obtain ⟨-, src, a1, b1, c1, d1, e1, rfl, hmem⟩ := decodeCopyRegisters_ok hd
    obtain ⟨x, hxm, ex'⟩ := List.mem_map.1 hmem
    have hs : aag.objAbs src = aag.subject := by
      have := hx x hxm
      rw [ex'] at this
      exact this.threadCap hp
    exact ⟨hto, hs, hne _ _ _ _ _ _ _ rfl⟩
  · rw [(returnOkE_ok hd).1]
    exact canRead_subject hto
  · rw [(returnOkE_ok hd).1]
    exact canRead_subject hto
  · obtain ⟨-, t', n, rfl, h1, -⟩ := decodeBindNotification_owned hp ht hx hd
    exact h1
  · obtain ⟨-, t', rfl, h1⟩ := decodeUnbindNotification_owned ht hp hd
    exact h1
  · unfold decodeSetTlsBase at hd
    obtain ⟨-, h1⟩ := bindE_when hd
    have e := returnOkE_mem h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hto
  · obtain ⟨tg, sl, fh, m, p, sc, rfl, e1, e2, e3⟩ := decodeSetPriority_fact (aag := aag) hd
    obtain rfl : tg = t := e1
    obtain rfl := e2
    exact schedOkF hto hsl e3
  · obtain ⟨tg, sl, fh, m, p, sc, rfl, e1, e2, e3⟩ := decodeSetMcpriority_fact (aag := aag) hd
    obtain rfl : tg = t := e1
    obtain rfl := e2
    exact schedOkF hto hsl e3
  · obtain ⟨tg, sl, fh, m, p, sc, rfl, e1, e2, e3⟩ := decodeSetSchedParams_fact (cap := .threadCap t) hp hex hto hd
    obtain rfl : tg = t := e1
    obtain rfl := e2
    exact schedOkF hto hsl e3

/-- **The TCB arm's precondition from the decode**: `TcbPreF` of the decoded invocation, from `TcbSt`. -/
theorem tcbPre_of_decode {aag : PASA L} {K : State DetExt → Prop} {W : State DetExt → Prop} {σ : State DetExt} (hp : PasRefined aag σ) {t : ObjRef}
    (ht : HeldOwned aag σ (.threadCap t)) {ex : List (Cap × CslotPtr)} (hex : ∀ c ∈ ex, aag.objAbs c.2.1 = aag.subject ∧ capsOfState σ c.2 = some c.1)
    {label : Data} {args : List Data} {slot : CslotPtr} (hsl : aag.objAbs slot.1 = aag.subject) {i : TcbInvocation} {s' : State DetExt}
    (hd : (Except.ok i, s') ∈ ((decodeTcbInvocation label args (.threadCap t) slot ex : SEMonad DetExt TcbInvocation) σ).1)
    (hSt : TcbSt aag K W label i σ) : TcbPreF aag K W i σ := by
  by_cases he : EasyLbl label
  · obtain ⟨hne, hpre⟩ := hSt.1 he
    exact hpre (tcbOkF_of_decode hp ht hex hsl hne he hd)
  · exact hSt.2 he

end

end Fl4ProofsA64.P4
