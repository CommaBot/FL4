/-
P3 (aarch64, A64-P3 Lift 1c, TCB assembly): **`TcbScopeA.invSpecA`**, the TCB group's `InvSpecA` over the whole of
`TcbScopeA` (slice 1: `P3/Stage3InvSpecTcbA`; slice 2: `P3/Stage3InvSpecTcb2A`).

Each arm: its decode succeeds (`TcbScopeA.soundOk`, so the invocation is done), the arm's `Out` gives the restart
and the perform, and the arm's theorem gives the spec decode of the actual cap, label, message words and extra cap.
Needs the front end's length (`len = msgLenA info buf`) and the IPC buffer view (SetPACKeys reads the caller's
registers and buffer words).

Named premises: those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The TCB group's `InvSpecA`** (module docstring). -/
theorem TcbScopeA.invSpecA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : TcbScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {info : msginfo.MessageInfo} {mi : MessageInfo} (hlab : mi.miLabel = lbl.bv) {sl : CslotPtr} {c : Cap}
    {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {args : List Data}
    (hc : CapRelA (capA st s slot) c) (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (hmrs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hdn : done = true := by
    obtain ⟨s0, a0, σ0, e0, -⟩ := TcbScopeA.soundOk hA hM hPl J hfm h
    have e : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
    rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact h2
    · rw [e] at h2; cases h2
  subst hdn
  cases h with
  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl hb =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbUnbindNtfn_invSpecA hslot hcap hc hlab hlbl hb hsp hperf cptr
  | setMcp hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetMcp_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | setPrioInactive hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hin =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetPrio_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | setPrioPlain hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy htc hpl =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetPrio_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | setPrioEp hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hmb hmax htu hy htc hb =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetPrio_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | setPrioNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hmb hmax htu hy htc hb =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetPrio_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | setPrioQueued hCs h1 hslot hcov hcap hext hSC hlbl he hp harg hac hle hy hrun hqc =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetPrio_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hp harg hac hle hsp hperf cptr
  | bindNtfn hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he hns hncap hfree hq hnfree =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbBindNtfn_invSpecA hslot hcap hc hx hlab hlbl he hns hncap hfree hq hnfree hsp hperf cptr
  | setTls hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hne =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetTls_invSpecA hslot hcap hc B hlnI hlab hlbl hlen hv hsp hperf cptr
  | setTlsSelf hCs h1 hslot hcov hcap hext hSC hlbl hlen hv hself =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbSetTls_invSpecA hslot hcap hc B hlnI hlab hlbl hlen hv hsp hperf cptr
  | setPacKeys hCs h1 hslot hcov hcap hext hSC hlbl k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 hlen hflags hmask hprobe hsupported
      hepoch hk hbuf g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
    obtain ⟨xc, hkc, -, hsp, hinv⟩ := hOut
    exact J.tcbSetPacKeys_invSpecA hslot hcap hc B hlnI hBV hmrs hlab hlbl hlen hflags hmask hsupported hkc hsp hinv cptr
  | resumeRunnable hCs h1 hslot hcov hcap hext hlbl hy hrun =>
    obtain ⟨xc, hkc, -, hsp, hperf⟩ := hOut
    exact J.tcbResume_invSpecA hslot hcap hc hlab hlbl hsp hperf cptr
  | writeFpu hCs h1 hslot hcov hcap hext hSC hlbl he hlen hoff hfcap hread halign hroom hflush hsan hrel hk howner hfs =>
    obtain ⟨xc, σ1, -, -, hsp, hperf⟩ := hOut
    exact J.tcbWriteFpu_invSpecA hslot hcap hc hx B hlnI hlab hlbl he hlen hoff hfcap hread halign hroom hsp hperf cptr
  | setFlags hCs h1 hX hslot hcov hcap hext hSC hlbl hlen hclear hset hfl hrel hk howner =>
    obtain ⟨xc, σ1, σ2, d, -, -, hsp, hinv, hcur, hrun⟩ := hOut
    exact J.tcbSetFlags_invSpecA hslot hcap hc B hlnI hlab hlbl hlen hclear hset hsp hinv hcur hrun cptr

end

end

end Fl4ProofsA64.P3
