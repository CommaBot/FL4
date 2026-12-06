/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the assembly of the groups' `InvSpecA`** over the dispatch scope
(`DispScope4A`), in the shape of the `InvSpecA` clause of `JSyscallA.invocationA`'s `hScope`: a provider of `hScope`
gives a scope member and then this theorem.

Named premises: those of the scope's arms. New module.
-/
import Fl4ProofsA64.P3.Stage3WrapA
import Fl4ProofsA64.P3.Stage3InvSpecVsA
import Fl4ProofsA64.P3.Stage3InvSpecCnA
import Fl4ProofsA64.P3.Stage3InvSpecIpcA
import Fl4ProofsA64.P3.Stage3InvSpecScA
import Fl4ProofsA64.P3.Stage3InvSpecTcbTopA
import Fl4ProofsA64.P3.Stage3InvSpecTcbPreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The caller's restart at the syscall-entry record** (the spec side of `JEntA.restartA`). -/
theorem JSyscallA.setRestartA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) := by
  intro x hk
  have E0 := J.toJEntA
  have q := E0.sq
  obtain ⟨-, -, -, -, hS⟩ := E0.sys.ent.bxi
  set t := L.curW s with ht_def
  have hct : t ∈ H.tcbs := q.curT
  have htZ : t ∈ Z.T := by rw [← E0.tcbs]; exact hct
  have hcT : σ.curThread = specPtr t := E0.j.1.sch.curThread
  obtain ⟨x', hk', -, hscx⟩ := E0.j.1.sch.tcb t htZ
  rw [hcT] at hk
  have ex : x' = x := by
    have h := hk'.symm.trans hk
    injection h with h; injection h
  subst ex
  have hw0 : L.mem s (scA t) ≠ 0#u64 := J.cur.2
  have hwC : L.mem s (scA t) ∈ Z.C := E0.j.1.rest.scMem t htZ hw0
  have hwH : L.mem s (scA t) ∈ H.scs := by rw [E0.scs]; exact hwC
  have hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64 := (hS.act _ hwH).1 (J.toJStage3A.curSc_act J.actW hw0)
  have hq : specPtr t ∉ σ.releaseQueue := by
    rw [E0.j.1.rest.rel]
    intro hm
    obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
    have e : r = t := specPtr_inj er
    subst e
    have haf := q.inR _ q.cur _ hr
    exact ((q.released _ hct).2 (by rw [haf]; exact hr)) J.cur.1
  obtain ⟨y, k, ey, eyr⟩ := E0.j.1.rest.refillMax _ hwC
  have hsch : schedulable (specPtr t) (stUpdA σ (specPtr t) x' .restart) = true := by
    refine schedulable_ofA (x := { x' with tcbState := .restart }) (by simp [setObjA]) rfl
      (sc := scRenA m (L.mem s (scA t)))
      (by show x'.tcbSchedContext = _; rw [hscx]; unfold optScA; simp [hw0])
      (stUpd_keep hk ey (fun _ h => by cases h)) ?_ hq
    rw [eyr]
    have e2 : L.rmax s (L.mem s (scA t)) = L.mem s (core.num.U64.wrapping_add (L.mem s (scA t)) 72#u64) := by
      unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e2] at hrm
    exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
  rw [hcT]
  exact setThreadState_eqA σ (specPtr t) x' hk .restart (fun _ _ => hsch)

/-- **`InvSpecA` over the dispatch scope** (module docstring). -/
theorem DispScope4A.invSpecA [PlainStore st] {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {slot buf : U64} {blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : State Unit → Prop}
    (h : DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot blk call don fp buf extra Out)
    (hinfo : msg.msg_info st s (L.curW s) = ok info) {cptr : CapRef}
    (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : State Unit)
    (hd : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) blk call don fp buf
      extra = ok (r, s', a')) (hOut : Out σ')
    (done : Bool) (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    (mi : MessageInfo) (sl : CslotPtr) (c : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (args : List Data)
    (hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False))
    (_front : (frontSpecA σ.curThread cptr mi).run σ = ({(.ok (sl, c, excaps, buffer), σ)}, False))
    (hsl : slot = cslotAddrA sl) (hc : CapRelA (capA st s slot) c)
    (_hok : ExtraOKA Z.th (L.mem s) extra excaps) (hab : AbsSlotA Z.th sl)
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (gc : getCap (Z := Unit) sl σ = ({(c, σ)}, False))
    (eib : lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False))
    (hex : (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False))
    (gargs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have F : FrontPinA Z.th σ slot mi sl c excaps buffer args := ⟨hmi, hsl, hab, gc, eib, hex, gargs⟩
  have hst := J.setRestartA
  have done_of : r = .Ok () → done = true := fun e => by
    rcases hdone with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · rw [e] at h; cases h
  have B := J.argsLabA hinfo hBV hmi gargs
  rcases h with h | h | (h | h) | h | h | h | h
  · obtain ⟨s0, a0, σ0, e0, -⟩ := VsScopeA.soundOk hA hM hPl J hfm h
    rw [done_of (Prod.mk.inj (okinj (hd.symm.trans e0))).1]
    exact VsScopeA.invSpecA J.j.1.place h hst hOut F cptr
  · rcases CnScopeA.soundOk hA hM hPl J hfm h with ⟨s0, a0, σ0, e0, -⟩ | ⟨s0, a0, σ0, e0, -, -, -, -, inv, hpin, hO⟩
    · have er := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
      rw [done_of er]
      refine CnScopeA.invSpecA J.j.1.place h hst hOut F cptr fun s2 a2 e2 => ?_
      rw [e2, er] at hd
      cases (Prod.mk.inj (okinj hd)).1
    · have er := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
      have hdf : done = false := by
        rcases hdone with ⟨-, h⟩ | ⟨h, -⟩
        · rw [er] at h; cases h
        · exact h
      subst hdf
      obtain ⟨σ1, hset, hperf, pre⟩ := hO σ' hOut
      refine InvSpecA.ofPinPre J.j.1.place hpin F cptr hset ?_ pre
      have cn : fl4PerformInvocation (Z := Unit) blk call don (.invokeCNode inv) =
          (do fl4InvokeCnode inv; Fl4Spec.NonDetE.returnOk []) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [cn, ExceptT.run_bind]
      exact mem_bindA.2 ⟨(.error (), σ'), hperf, Set.mem_singleton _⟩
  · obtain ⟨s0, a0, σ0, e0, -⟩ := UtScopeA.soundOk hA hPl J hfm h
    rw [done_of (Prod.mk.inj (okinj (hd.symm.trans e0))).1]
    exact UtScopeA.invSpecA J.j.1.place h hst hOut F cptr
  · obtain ⟨s0, a0, σ0, e0, -⟩ := UtPreScopeA.soundPre (m := m) hA hPl J hfm h
    have er := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
    have hdf : done = false := by
      rcases hdone with ⟨-, h⟩ | ⟨h, -⟩
      · rw [er] at h; cases h
      · exact h
    subst hdf
    exact UtPreScopeA.invSpecA J.j.1.place h hst hOut F cptr
  · exact IpcScopeA.invSpecA hA hM hPl J hfm h hinfo hBV hd hOut hdone F hc cptr
  · exact ScScopeA.invSpecA hA hM hPl J hfm h hd hOut hdone B.1 hc _hok B rfl cptr
  · exact TcbScopeA.invSpecA hA hM hPl J hfm h hd hOut hdone B.1 hc _hok B rfl hBV gargs cptr hsl hab
  · exact TcbPreScopeA.invSpecA hA hM hPl J hfm h hd hOut hdone B.1 hc _hok B rfl cptr hsl hab

end

end

end Fl4ProofsA64.P3
