/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the front-end values at the syscall-entry record**, for discharging the
dispatch scopes' pins (`DecPinA`): from FL4's four prefix successes (message info, IPC buffer, capability lookup,
extra caps) at `JSyscallA`, the spec's front end has the single outcome `FrontPinA`, related to FL4's (`FrontJA`).

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.OuterEntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The front end's values, related to FL4's** (module docstring). -/
structure FrontJA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (s : S) (σ : State Unit)
    (info : msginfo.MessageInfo) (buf slot : U64) (e : Aeneas.Std.Array obj.Slot 3#usize) (mi : MessageInfo)
    (sl : CslotPtr) (c : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (argsU : List U64) :
    Prop where
  pin : FrontPinA th σ slot mi sl c excaps buffer (argsU.map UScalar.bv)
  lab : mi.miLabel = info.label.bv
  cap : CapRelA (capA st s slot) c
  cnode : ∃ p, sl.1 = specPtr p ∧ th p = some (.cnode sl.2.length)
  extra : ExtraOKA th (L.mem s) e excaps
  len : (msgLenA info buf).val = argsU.length
  args : ∀ (i : U64) x, argsU[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x

set_option maxHeartbeats 4000000 in
/-- **`FrontJA` at the syscall-entry record** (module docstring). -/
theorem JSyscallA.frontJA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 : _} {J7 : _} {s : S} {a : A} {σ : State Unit} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e)) :
    ∃ mi sl c excaps buffer argsU, FrontJA st Z.th s σ info buf r1.slot e mi sl c excaps buffer argsU := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  set t := L.curW s with ht
  obtain ⟨info', einfo', -, -, hext, -⟩ := spec_existsA (msg_info_specA (L := L) s t)
  have ei : info' = info := okinj (einfo'.symm.trans einfo)
  subst ei
  set mi := Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register) with hmi
  have hmw := (J.ep.at_tcb htZ hk).regView.1
  have gmi : getMessageInfo (Z := Unit) (specPtr t) σ = ({(mi, σ)}, False) := getMessageInfo_eqA hk
  obtain ⟨buf', ebuf', hbuf0, hbufS⟩ := spec_existsA
    (lookup_buf_full s σ J.j.1.st hth htZ hk J.bufCover J.bufNative false)
  have eb : buf' = buf := okinj (ebuf'.symm.trans ebuf)
  subst eb
  have eIB : lookupIpcBuffer (Z := Unit) false (specPtr t) σ = ({(ipcBufOfA false x, σ)}, False) :=
    lookupIpcBuffer_eqA hk false
  have hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf' (ipcBufOfA false x) := by
    cases ho : ipcBufOfA false x with
    | none => rw [hbuf0.2 ho]; exact bufViewA_none _ _
    | some sb =>
      refine J.ep.bufView (hbufS sb ho) fun h => ?_
      rw [hbuf0.1 h] at ho; cases ho
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv t hth cptr)
  have el : lr = .Ok r1 := okinj (elr'.symm.trans elr)
  subst el
  cases se with
  | error _ => exact hrel.1.elim
  | ok v =>
  obtain ⟨sl, rest⟩ := v
  obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
  obtain ⟨c, hcr, hgc⟩ := J.j.1.st.slot_capA hp1 hp
  have hn : info'.extra_caps.val = unat mi.miExtraCaps := by
    show info'.extra_caps.bv.toNat = _; rw [hext, hmw]
  have hn3 : info'.extra_caps.val ≤ 3 := by
    show info'.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _
  obtain ⟨r2, er2, hx⟩ := spec_existsA
    (lookup_extra_relA J.j.1.st J.j.1.cv hth buf' (ipcBufOfA false x) hBV info' mi hn hn3)
  have ee : r2 = .Ok e := okinj (er2.symm.trans eex)
  subst ee
  obtain ⟨excaps, hrun, hok⟩ := hx
  obtain ⟨args, gargs⟩ : ∃ args, getMrs (Z := Unit) (specPtr t) (ipcBufOfA false x) mi σ = ({(args, σ)}, False) :=
    ⟨_, getMrs_eqA hk _ hBV.al mi⟩
  have eargs : (args.map fun w => (⟨w⟩ : U64)).map UScalar.bv = args := by
    rw [List.map_map]; exact List.map_id _
  have gargs' : getMrs (Z := Unit) (specPtr t) (ipcBufOfA false x) mi σ =
      ({((args.map fun w => (⟨w⟩ : U64)).map UScalar.bv, σ)}, False) := by rw [eargs]; exact gargs
  have hRV : RegViewA (L.mem s) σ t := fun xs h => (J.ep.at_tcb htZ h).regView
  obtain ⟨hlen, hargs, -⟩ := J.j.1.argsJ hRV einfo gmi hBV gargs'
  have hlab : mi.miLabel = info'.label.bv := by
    have hm := msg_info_specA (L := L) s t
    rw [einfo, WP.spec_ok] at hm
    rw [hm.1, hmw]
    exact label_maskA _
  have hcap : CapRelA (capA st s r1.slot) c := by rw [hsl, ← capAtA_eq]; exact hcr
  refine ⟨mi, sl, c, excaps, ipcBufOfA false x, args.map fun w => (⟨w⟩ : U64), ?_, hlab, hcap, ⟨p, hp1, hp⟩, hok,
    by simpa using hlen, hargs⟩
  refine ⟨by rw [ct]; exact gmi, hsl, ⟨p, hp1, Or.inl hp⟩, hgc, by rw [ct]; exact eIB, by rw [ct]; exact hrun, ?_⟩
  rw [eargs, ct]; exact gargs

end

end

end Fl4ProofsA64.P3
