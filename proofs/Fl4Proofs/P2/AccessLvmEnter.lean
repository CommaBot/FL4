/-
# P2 (localvm, line P2-LVM gen 1): **`local_vm_syscall` `SysVMEnter` as an `E2E.LocalPath` under `ownV`**

`venter_localPath`: `localvm.handle_vm_enter_local` (fl4-sync's `local_vm_syscall` for `SysVMEnter`; the syscall
number `number`, the bound VCPU `v`, the glue's notification `n`) for rule 7's map `OwnMapV.ownV K`, the value
classes `OwnMap.cls` / `OwnMap.ko` of the base layout and user memory `K.user`, assembled as `local_vm_exit`'s
`vexit_localPath` (`P2/AccessLvmLP.lean`), with its shapes:

* `Pre = VexitEnt ∧ Px` (`AccessLvmOwn`'s entry facts, which name the same objects: the current thread's VCPU `v`
  and bound notification `n`; `Px` an extra entry predicate, as `vexit_localPath`'s);
* the read / write sets `VexitRS` / `VexitWS` (`AccessLvmSets`: maximal for `ownV`, the glue's locks `lk`);
* `DS = IoDS` (`P2/AccessIoOwn.lean`): a decline after `syscall_prefix` has written the caller's `FAULT_IP` and
  `update_timestamp`'s node `CUR_TIME` / `CONSUMED`, as the I/O port and VM-fault paths' declines.

Proved here:

* `VexitEnt.decE`: the decline words are aligned, held by this core under `own` and decide no owner (`FAULT_IP` a
  register word of the current thread, below `STATE`, homed here by `VexitEnt.curAff`; the node words as
  `VexitEnt.dec`); `venter_write_own` / `venter_aligned`; `ioDS_wr_user` (a user write keeps `IoDS`: the node's
  `CUR_THREAD` word is no user word, `StLay.nu_node`);
* stated for any body `F` with a tree `p` (`IsProg F p`, `NoZero p`) and totality `hT`, so the VCPU-invocation
  path (`P2/AccessLvmInv.lean`) reuses them: `lvms_alt` (every run at an alternative is the entry's, on the
  user-free guard `VexitRSU`, `P2/LvmOnce.lean`, moved by `interp_agree`), `lvms_pathObl`, `lvms_pathSide`,
  **`lvms_localPath`**, `lvms_once_alt` / **`lvms_hro`** (`E2E.ReadOnce` of the tree, `once_of_guardU`, as
  `vtimer_hro`);
* gen 5 (Architect ruling, option (1)): `lvms_tr` (the transfer for any read guard inside `VexitRS`), `lvms_altR` /
  `lvms_accR` / `lvms_pathOblR` / `lvms_pathSideR` and **`lvms_localPathR`**: the same with the accept on
  `PathObl.acc`'s own guard `guard st (VexitRS …) (VexitWS …)` (`hAR`, aligned user reads allowed) and `ReadOnce`
  explicit; `lvms_pathObl` / `lvms_pathSide` / `lvms_localPath` are now their corollaries (`lvms_accR`: a user-free
  accept is such an accept), statements unchanged;
* **`venter_localPathG`**: their instance at `SysVMEnter`'s generated tree, `IsProg` [P], `NoZero` [W]
  (`P2/ProgGenLeLP.lean`) and `ReadOnce` [W] discharged.

Premises of `venter_localPathG`:
* `hA` (a total Arch instance), `hK` [J] `RegionOKV`, `hU` [J] `UserOKV`, `hm` [P] `MasksWr`, `hVU` [J] `VcpuNU`
  (only through `VexitRSU`'s definition; as `vexit_localPathPG2`);
* `VexitEnt`'s fields (`AccessLvmOwn`: `inv`, `lay`, `ntw`, `cs`, `aff`, `curAff`, `cscCore`, `ksv`, `vin`, `vfar`,
  `nfar` [J], `vlk` [P]); `hEU` [J] (`VexitEnt ∧ Px` survives an aligned user write), `hlk` [P] (so do the glue's
  locks), as `vexit_localPath`'s;
* **`hAU` [W]** (acc): an accepted run is the same run on `guard st (VexitRSU …) (VexitWS …)`: the walk of
  `syscall_prefix`, `update_timestamp`, `check_budget_restart`, `vcpu.enter` (the VCPU's VMCS shadow / SVM words,
  `VALID`, `PENDING`: `lock v`'s by rule 7; the current thread's `STATE := RUNNING_VM`) and `finish`;
* **`hAm` [W]** (move): an accepted run is the same run on `mguard` for `ownV`'s `StepOK`;
* **`hDU` [W]** (declines): a declined run is the same run on `guard st (VexitRSU …) (IoDS …)` (its head reads, as
  `vexit_decG`'s, and the `FAULT_IP` write before `update_timestamp`, as the I/O port path's).
-/
import Fl4Proofs.P2.LvmOnce
import Fl4Proofs.P2.ProgGenLeLP
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap
open Fl4Proofs.P2.PathObl (guard mguard RPerm WPerm GateOnly StepOK SProg IsProg NoZero interp interp_agree
  interp_mono interp_guard interp_to_mguard Alt IoDS once_of_guardU)
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV stepOKV_of_stepOK ownDepV wpermV_of_own')
open Fl4Proofs.P2.E2E (Once ReadOnce)
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {v n : U64} {lk : S → U64 → Prop} {m : U64 → U64}

/-- **The decline words** (`IoDS`: the caller's `FAULT_IP`, the node's `CUR_TIME` / `CONSUMED`) are aligned, this
core's under `own`, and decide no owner. -/
theorem VexitEnt.decE {s : S} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) {q : U64}
    (hq : IoDS (st := st) s q) :
    Aligned q ∧ own K.toKLayout (L.mem s) q = .core (L.cpu s) ∧
      ((∃ c, region K.toKLayout q = .node c) ∨ (∃ t, region K.toKLayout q = .tcb t ∧ q.val - t.val < 3328)) := by
  rcases hq with rfl | hq
  · have h0 := hE.inv.1.choose_spec.choose_spec
    have hT : TcbPlaced T := h0.tcbs
    have hcT : L.curW s ∈ T := h0.curT
    have ht' := hT _ hcT
    obtain ⟨k, hk, e⟩ := regA_eq ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hk' : k.val = 392 := by rw [hk]; simp [layout.reg.FAULT_IP]
    rw [e]
    have eo := hE.lay.own_tcb hT (L.mem s) hcT (k := k) (by omega) (by omega)
    unfold fld at eo
    have hr := hE.lay.tcb _ hcT k (by omega) (by omega)
    unfold fld at hr
    refine ⟨field_aligned ht' (by omega) (by omega), ?_, Or.inr ⟨_, hr, by rw [field_val ht' (by omega)]; omega⟩⟩
    rw [eo, tcbOwner, if_neg (by unfold GateField; omega), if_neg (by unfold TimerField; omega),
      if_neg (by unfold GField; omega)]
    exact congrArg Serial.Owner.core hE.curAff
  · obtain ⟨h1, h2, c, h3⟩ := hE.dec hq
    exact ⟨h1, h2, Or.inl ⟨c, h3⟩⟩

/-- `PathObl.write_own` for `VexitWS` / `IoDS`. -/
theorem venter_write_own (hK : RegionOKV K) {s : S} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    {x : U64} (h : VexitWS K st lk s x ∨ IoDS (st := st) s x) (hu : x ∉ K.user) :
    WPerm (ownV K) (L.cpu s) (lk s) (L.mem s) x := by
  rcases h with h | h
  · exact h.2.resolve_left hu
  · obtain ⟨-, e1, -⟩ := hE.decE h
    exact wpermV_of_own' hK (by unfold WPerm; rw [e1]; rfl)

/-- `PathObl.aligned` for `VexitWS` / `IoDS`. -/
theorem venter_aligned {s : S} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) {x : U64}
    (h : VexitWS K st lk s x ∨ IoDS (st := st) s x) : Aligned x := by
  rcases h with h | h
  · exact h.1
  · exact (hE.decE h).1

/-- **A user write keeps `IoDS`** (the node's `CUR_THREAD` word is no user word). -/
theorem ioDS_wr_user {s : S} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) {b : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (v' : U64) : IoDS (st := st) (L.wr s b v') = IoDS (st := st) s := by
  have h0 := hE.inv.1.choose_spec.choose_spec
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ h0.cur
  have ec : L.curW (L.wr s b v') = L.curW s := by
    unfold LawfulStore.curW
    rw [nodeAt_wr, LawfulStore.cpu_wr]
    exact mem_wr_ne' hba (nodeAt_aligned hN (by rw [curth_val]; omega) (by rw [curth_val]))
      (fun e => hE.lay.nu_node (o := layout.node.CUR_THREAD) (by rw [curth_val]; omega) (e ▸ hb))
  funext x
  simp only [IoDS, ec, nodeAt_wr, LawfulStore.cpu_wr]

/-- A decline write passes `ownV`'s per-write check. -/
theorem venter_decQ (hK : RegionOKV K) (hU : UserOKV K) {s : S}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (x : S) {q : U64} (v' : U64)
    (hq : IoDS (st := st) s q) :
    StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (lk s)
      (L.mem x) (L.mem (L.wr x q v')) := by
  obtain ⟨a1, -, hr⟩ := hE.decE hq
  refine stepOKV_of_stepOK hK ⟨fun w hw => absurd (own_keep hK.base hU.base a1 hr x v' w) hw,
    fun w hw _ => ?_⟩
  by_cases hwq : w = q
  · subst hwq
    refine Or.inr (Or.inr ?_)
    rcases hr with ⟨c, hc⟩ | ⟨t, ht, hlt⟩
    · simp only [OwnMap.ko, hc]
    · have : ¬ (w.val - t.val = 3328 ∨ w.val - t.val = 3528) := by omega
      simp only [OwnMap.ko, ht, if_neg this]
  · by_cases hf : OwnMap.ko K.toKLayout m w = .free
    · exact Or.inr (Or.inr hf)
    · exact absurd (mem_wr_ne' a1 (OwnMap.ko_aligned hK.base hU.base m w hf) (fun e => hwq e.symm)) hw

variable {cls : U64 → U64 → U64} {ko : U64 → Serial.ClsOwner U64} {User : U64 → Prop} {Px : S → Prop}
variable {p : SProg Bool}
variable {F : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A)}

/-- **A guarded run at the entry is the alternative's** (`lvms_alt`'s transfer, for any read guard `RA` inside
`VexitRS`: the user-free `VexitRSU` or `VexitRS` itself), by `interp_agree`. -/
theorem lvms_tr (hp : ∀ mm : machine.Store S, F ar mm = interp mm ar p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    {s s' : S} {a : A} {r' : Bool × S × A} {RA W' : U64 → Prop} (hRA : ∀ w, RA w → VexitRS K st lk s w)
    (hAlt : Alt st (VexitRS K st lk s) cls ko User s s') (h' : F ar st s' a = ok r')
    {x : Bool} {s1 : S} {a1 : A} (hWa : ∀ w, W' w → Aligned w)
    (hg : F ar (guard st RA W') s a = ok (x, s1, a1)) :
    r'.1 = x ∧ F ar (guard st RA W') s' a = ok r' := by
  have eP : ∀ (mm : machine.Store S) (x : S),
      F ar mm x a = interp mm ar p x a :=
    fun mm x => congrFun (congrFun (hp mm) x) a
  rw [eP] at hg
  obtain ⟨s1', hg'⟩ := interp_agree hm (fun w hw => (hRA w hw).1) hWa p hz s s' a x s1 a1 hAlt.ksb hAlt.cpu
    hAlt.masks (fun w hw => hAlt.read w (hRA w hw)) hg
  have hst := (interp_guard p s' a _ hg').1
  rw [← eP, h'] at hst
  have e := Result.ok_injective hst
  subst e
  exact ⟨rfl, by rw [eP]; exact hg'⟩

/-- **Every run at an alternative is the entry's** (module docstring), from the user-free accept / decline
premises `hAU` / `hDU`. -/
theorem lvms_alt (hT : ∀ s a, ∃ r, F ar st s a = ok r)
    (hp : ∀ mm : machine.Store S, F ar mm = interp mm ar p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    {s s' : S} {a : A} {r' : Bool × S × A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    (hAU : ∀ s1 a1, F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hDU : ∀ s1 a1, F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1))
    (hAlt : Alt st (VexitRS K st lk s) cls ko User s s')
    (h' : F ar st s' a = ok r') :
    (∃ s1 a1, F ar st s a = ok (true, s1, a1) ∧ r'.1 = true ∧
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s' a =
        ok r') ∨
    (∃ s1 a1, F ar st s a = ok (false, s1, a1) ∧ r'.1 = false ∧
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s' a =
        ok r') := by
  have tr : ∀ {W' : U64 → Prop} {x : Bool} {s1 : S} {a1 : A}, (∀ w, W' w → Aligned w) →
      F ar (guard st (VexitRSU K st lk s) W') s a = ok (x, s1, a1) →
      r'.1 = x ∧ F ar (guard st (VexitRSU K st lk s) W') s' a = ok r' :=
    fun hWa hg => lvms_tr ar hp hz hm (fun _ hw => hw.1) hAlt h' hWa hg
  obtain ⟨r, hr⟩ := hT s a
  obtain ⟨b, s1, a1⟩ := r
  cases b
  · right
    obtain ⟨h1, h2⟩ := tr (fun _ hw => (hE.decE hw).1) (hDU s1 a1 hr)
    exact ⟨s1, a1, hr, h1, h2⟩
  · left
    obtain ⟨h1, h2⟩ := tr (fun _ hw => hw.1) (hAU s1 a1 hr)
    exact ⟨s1, a1, hr, h1, h2⟩

/-- **`lvms_alt` with the accept on `PathObl.acc`'s own guard** (`hAR`: `VexitRS`, aligned user reads allowed). -/
theorem lvms_altR (hT : ∀ s a, ∃ r, F ar st s a = ok r)
    (hp : ∀ mm : machine.Store S, F ar mm = interp mm ar p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    {s s' : S} {a : A} {r' : Bool × S × A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    (hAR : ∀ s1 a1, F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s a = ok (true, s1, a1))
    (hDU : ∀ s1 a1, F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a = ok (false, s1, a1))
    (hAlt : Alt st (VexitRS K st lk s) cls ko User s s')
    (h' : F ar st s' a = ok r') :
    (∃ s1 a1, F ar st s a = ok (true, s1, a1) ∧ r'.1 = true ∧
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s' a = ok r') ∨
    (∃ s1 a1, F ar st s a = ok (false, s1, a1) ∧ r'.1 = false ∧
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s' a = ok r') := by
  obtain ⟨⟨b, s1, a1⟩, hr⟩ := hT s a
  cases b
  · obtain ⟨h1, h2⟩ := lvms_tr ar hp hz hm (fun _ hw => hw.1) hAlt h' (fun _ hw => (hE.decE hw).1) (hDU s1 a1 hr)
    exact Or.inr ⟨s1, a1, hr, h1, h2⟩
  · obtain ⟨h1, h2⟩ := lvms_tr ar hp hz hm (fun _ hw => hw) hAlt h' (fun _ hw => hw.1) (hAR s1 a1 hr)
    exact Or.inl ⟨s1, a1, hr, h1, h2⟩

/-- A user-free accept is an accept on `PathObl.acc`'s guard (`VexitRSU ⊆ VexitRS`). -/
theorem lvms_accR (hp : IsProg (F) p) (hz : NoZero p)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a = ok (true, s1, a1)) :
    ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s a = ok (true, s1, a1) := by
  intro s a s1 a1 hE hX h
  have g := hAU s a s1 a1 hE hX h
  have eP : ∀ (mm : machine.Store S), F ar mm s a = interp mm ar p s a :=
    fun mm => congrFun (congrFun (hp A ar mm) s) a
  rw [eP] at g ⊢
  exact interp_mono (fun _ hw => hw.1) (fun _ hw => hw) p hz s a _ g

/-- **`PathObl` from an accept on `PathObl.acc`'s own guard** (`hAR`, reads of aligned user words allowed), `hAm`,
`hDU`. -/
theorem lvms_pathOblR (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    (hAR : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) s a = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1)) :
    PathObl.PathObl st (fun mm s a => F ar mm s a) (fun b => b = true)
      (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) lk
      (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk) (VexitWS K st lk)
      (IoDS (st := st)) := by
  have eP : ∀ (mm : machine.Store S) (x : S) (a : A),
      F ar mm x a = interp mm ar p x a :=
    fun mm x a => congrFun (congrFun (hp A ar mm) x) a
  have dec : ∀ s a r, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s →
      F ar st s a = ok r → r.1 ≠ true →
      ∀ s' r', Alt st (VexitRS K st lk s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) s s' →
      F ar st s' a = ok r' →
      r'.1 ≠ true ∧
      F ar (guard st (fun _ => True) (IoDS (st := st) s)) s' a = ok r' ∧
      F ar (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) s' a = ok r' := by
    intro s a r hE hr hn s' r' hAlt h'
    rcases lvms_altR ar hT (fun mm => hp A ar mm) hz hm hE.1 (fun s1 a1 => hAR s a s1 a1 hE.1 hE.2)
      (fun s1 a1 => hDU s a s1 a1 hE.1 hE.2) hAlt h' with ⟨s1, a1, e, -, -⟩ | ⟨s1, a1, -, h1, h2⟩
    · rw [hr] at e
      exact absurd (by rw [Result.ok_injective e]) hn
    · rw [eP] at h2
      refine ⟨by rw [h1]; exact Bool.false_ne_true, ?_, ?_⟩
      · rw [eP]; exact interp_mono (fun _ _ => trivial) (fun _ h => h) p hz s' a r' h2
      · rw [eP]
        exact interp_to_mguard (fun x q v' hq => venter_decQ hK hU hE.1 x v' hq) p hz s' a r' h2
  refine ⟨?_, dec, ?_, ?_, ?_, ?_⟩
  · rintro s a ⟨b, s1, a1⟩ hE h hb
    subst hb
    exact hAR s a s1 a1 hE.1 hE.2 h
  · intro s x _ hx hu; exact vexit_read_own hx hu
  · intro s x hE hx hu
    exact venter_write_own hK hE.1 hx hu
  · intro s x hE hx
    exact venter_aligned hE.1 hx
  · rintro s a ⟨b, s1, a1⟩ hE h
    cases b
    · exact (dec s a _ hE h Bool.false_ne_true s _ (Alt.refl s) h).2.2
    · exact hAm s a s1 a1 hE.1 hE.2 h

/-- **`PathObl` for `SysVMEnter`** (module docstring), from `hAU` / `hAm` / `hDU`. -/
theorem lvms_pathObl (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) s a = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1)) :
    PathObl.PathObl st (fun mm s a => F ar mm s a) (fun b => b = true)
      (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) lk
      (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk) (VexitWS K st lk)
      (IoDS (st := st)) :=
  lvms_pathOblR ar hT hK hU hp hz hm
    (lvms_accR ar hp hz hAU) hAm hDU

/-- **`PathSide` from an accept on `PathObl.acc`'s own guard** (`hAR`). -/
theorem lvms_pathSideR (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    (hAR : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s) :
    PathObl.PathSide st (fun mm s a => F ar mm s a) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user) lk (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s)
      (VexitRS K st lk) (VexitWS K st lk) (IoDS (st := st)) := by
  refine ⟨?_, fun s x _ hx => hx.1, OwnMap.ko_aligned hK.base hU.base m, fun s b v' hE hb hba =>
    ⟨hEU s b v' hE hb hba, hlk s b v' hb hba, vexitRS_wr_user hK hU hb hba (hlk s b v' hb hba),
      vexitWS_wr_user hK hU hb hba (hlk s b v' hb hba), ioDS_wr_user hE.1 hb hba v'⟩⟩
  intro s s' a r hE hAlt h
  have eP : ∀ (mm : machine.Store S) (x : S),
      F ar mm x a = interp mm ar p x a :=
    fun mm x => congrFun (congrFun (hp A ar mm) x) a
  rcases lvms_altR ar hT (fun mm => hp A ar mm) hz hm hE.1 (fun s1 a1 => hAR s a s1 a1 hE.1 hE.2)
    (fun s1 a1 => hDU s a s1 a1 hE.1 hE.2) hAlt h with ⟨_, _, -, -, h2⟩ | ⟨_, _, -, -, h2⟩
  · show F ar _ s' a = ok r
    rw [eP] at h2 ⊢
    exact interp_mono (fun _ hw => hw.1) (fun _ _ => trivial) p hz s' a r h2
  · show F ar _ s' a = ok r
    rw [eP] at h2 ⊢
    exact interp_mono (fun _ hw => hw.1.1) (fun _ _ => trivial) p hz s' a r h2

/-- **`PathSide` for `SysVMEnter`** (module docstring). -/
theorem lvms_pathSide (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p)
    (hm : ∀ s a v', st.frame_masks (L.wr s a v') = st.frame_masks s)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s) :
    PathObl.PathSide st (fun mm s a => F ar mm s a) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user) lk (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s)
      (VexitRS K st lk) (VexitWS K st lk) (IoDS (st := st)) :=
  lvms_pathSideR ar hT hK hU hp hz hm
    (lvms_accR ar hp hz hAU) hDU hEU hlk

/-- **An alternative's run of the `SysVMEnter` tree is `Once`** (`once_of_guardU`, as `vtimer_once_alt`). -/
theorem lvms_once_alt (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hp : IsProg F p) (hz : NoZero p)
    (hm : E2E.MasksWr st)
    {s s' : S} {a : A} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    (hAU : ∀ s1 a1, F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hDU : ∀ s1 a1, F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1))
    (hAlt : Alt st (VexitRS K st lk s) cls ko (· ∈ K.user) s s') :
    Once st ar (VexitRS K st lk s) (· ∈ K.user) ∅ ∅ (p) s' a := by
  have eP : ∀ (mm : machine.Store S) (x : S),
      F ar mm x a =
        interp mm ar (p) x a :=
    fun mm x => congrFun (congrFun (hp A ar mm) x) a
  have hR1 : ∀ w, VexitRSU K st lk s w → Aligned w := fun _ hw => hw.1.1
  have tr : ∀ {W' : U64 → Prop} {x : Bool} {s1 : S} {a1 : A}, (∀ w, W' w → Aligned w) →
      F ar (guard st (VexitRSU K st lk s) W') s a = ok (x, s1, a1) →
      Once st ar (VexitRS K st lk s) (· ∈ K.user) ∅ ∅ (p) s' a := by
    intro W' x s1 a1 hWa hg
    rw [eP] at hg
    obtain ⟨s1', hg'⟩ := interp_agree hm hR1 hWa _ hz s s' a x s1 a1 hAlt.ksb hAlt.cpu hAlt.masks
      (fun w hw => hAlt.read w hw.1) hg
    exact once_of_guardU (User := (· ∈ K.user)) (fun q hq => ⟨hq.1, hq.2⟩) _ hz ∅ ∅ s' a _ hg'
  obtain ⟨r, hr⟩ := hT s a
  obtain ⟨b, s1, a1⟩ := r
  cases b
  · exact tr (W' := IoDS (st := st) s) (fun _ hw => (hE.decE hw).1) (hDU s1 a1 hr)
  · exact tr (W' := VexitWS K st lk s) (fun _ hw => hw.1) (hAU s1 a1 hr)

/-- **`ReadOnce` of the `SysVMEnter` tree** (`VenterOnce`, module docstring), from `hAU` / `hDU`. -/
theorem lvms_hro (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hp : IsProg F p) (hz : NoZero p)
    (hm : E2E.MasksWr st)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1)) :
    ReadOnce st ar (p) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user)
      (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk) :=
  fun s _ a _ hE hAlt _ => lvms_once_alt ar hT hp hz hm hE.1 (fun s1 a1 => hAU s a s1 a1 hE.1 hE.2)
    (fun s1 a1 => hDU s a s1 a1 hE.1 hE.2) hAlt

/-- **`lvms_localPath` with the accept on `PathObl.acc`'s own guard** (Architect ruling, option (1)): `hAR` (an
accepted run is the same run on `guard st (VexitRS …) (VexitWS …)`, so aligned user words may be read), `hAm`, `hDU`
(user-free, as `lvms_localPath`'s) and `ReadOnce` (`hro`) explicit. -/
noncomputable def lvms_localPathR (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p) (hm : E2E.MasksWr st)
    (hro : ReadOnce st ar p (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
      (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hAR : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRS K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) s a = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1)) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := F
  p := p
  Acc := fun b => b = true
  Locks := lk
  Pre := fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s
  RS := VexitRS K st lk
  WS := VexitWS K st lk
  DS := IoDS (st := st)
  isProg := PathObl.IsProg.on hp _ _ _
  obl := lvms_pathOblR ar hT hK hU hp hz hm hAR hAm hDU
  side := lvms_pathSideR ar hT hK hU hp hz hm hAR hDU hEU hlk
  once := hro
  total := hT
  masks := hm

/-- **`local_vm_syscall` `SysVMEnter` is a local path under `ownV`** (module docstring), for any tree `p` of the
body; the accepted runs' `acc` / `move` and the declines are the premises `hAU` / `hAm` / `hDU` [W]. -/
noncomputable def lvms_localPath (hT : ∀ s a, ∃ r, F ar st s a = ok r) (hK : RegionOKV K) (hU : UserOKV K)
    (hp : IsProg (F) p) (hz : NoZero p) (hm : E2E.MasksWr st)
    (hro : ReadOnce st ar p (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
      (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) s a =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (true, s1, a1) →
      F ar (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) s a = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      F ar st s a = ok (false, s1, a1) →
      F ar (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) s a =
        ok (false, s1, a1)) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  lvms_localPathR ar hT hK hU hp hz hm hro hEU hlk (lvms_accR ar hp hz hAU) hAm hDU

/-- **`venter_localPath` at the generated tree, `ReadOnce` discharged** (module docstring): `IsProg` / `NoZero` by
`venter_isProg` / `venter_noZero`, `ReadOnce` by `venter_hro`. Premises: `hA`, `hK` [J], `hU` [J], `hm` [P],
`hEU` [J], `hlk` [P], `VexitEnt`'s fields, and **`hAU` / `hAm` / `hDU` [W]**. -/
noncomputable def venter_localPathG (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st)
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vm_enter_local st ar s a number v n = ok (true, s1, a1) →
      localvm.handle_vm_enter_local (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) ar s a number v n =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vm_enter_local st ar s a number v n = ok (true, s1, a1) →
      localvm.handle_vm_enter_local (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) ar s a number v n = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vm_enter_local st ar s a number v n = ok (false, s1, a1) →
      localvm.handle_vm_enter_local (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) ar s a number v n =
        ok (false, s1, a1)) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have hT : ∀ s a, ∃ r, venterBody S number v n ar st s a = ok r := fun s a => by
    obtain ⟨r, e, -⟩ := spec_ex_fd (P0.localvm.handle_vm_enter_local.p0 st ar s a number v n LawfulStore.total hA)
    exact ⟨r, e⟩
  lvms_localPath ar hT hK hU (venter_isProg S number v n) (venter_noZero number v n) hm
    (lvms_hro ar hT (venter_isProg S number v n) (venter_noZero number v n) hm hAU hDU) hEU hlk hAU hAm hDU

end

end Fl4Proofs.P2
