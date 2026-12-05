/-
P3 (aarch64, A64-P3 Untyped, `UtResetA`): **FL4's `reset_untyped` of a used RAM untyped below the chunk size,
refining spec `reset_untyped_cap`, with the whole record**.

* `utDelStA_withUmA`: spec `delete_objects`' state is the detyped state with the region's bytes zeroed.
* `utReset_startA`: the record after the drop and spec `delete_objects`, FL4's state unchanged, with the facts a chunk
  step needs.
* `UtRstInvA`, `utReset_loopA`: the chunk loop, `Ok` or preempted, with the spec's chunk outcomes.
* `utReset_bigA`: a used RAM untyped of at least a chunk, `Ok` or preempted.
* `utReset_smallA`: FL4 returns `Ok` after one clear and the free-index write; the spec has the matching outcome; the
  record holds on the dropped sets.

Named premises:
* [J] `symL`; [S] `othT`, `othC` (B).
* [J] `zb` (`UtZombieA`): a `Zombie`'s count fits its object (`P3/UtSysPlaceA`, which derives from it the `SysPlace`
  over the dropped heap).
* [P] `hPost`: spec `arch_post_reset_untyped`'s cache maintenance has an outcome that keeps the state.
* [P] `hchunk`: the spec's `CONFIG_RESET_CHUNK_BITS` (opaque in the port) is FL4's 16.
* [J] `hpp` (contract J8, `PPHypUtA`): the preemption point keeps the loop invariant and the carried predicate `T`
  (`UtPpHookA.utPp_hookA` gives it for `T := UtPpTimeA`).
* [J] `hT`, `hT0`: `T` survives a chunk's CNode write, and holds after `delete_objects`.
* [W] decode site: `Dp`, `P`, the slot's `ensure_no_children`, and that the untyped cap is in a CNode.
-/
import Fl4ProofsA64.P3.Stage3PreemptA
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.UtChunkA
import Fl4ProofsA64.P3.UtZeroSpecA
import Fl4ProofsA64.P3.UtSbufA
import Fl4ProofsA64.P3.UtSysPlaceA
import Fl4ProofsA64.P3.UtResetRunA
import Fl4ProofsA64.P3.UtResetLoopA
import Fl4ProofsA64.P3.UtKeepCurA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}

/-- The spec's bytes with the region `D` zeroed. -/
def utUm0A (D : Set ObjRef) (σ : State Unit) : Word → Word8 :=
  fun w => if w ∈ D then 0 else σ.machineState.underlyingMemory w

theorem utDelStA_withUmA {pu : Word} {sz : Nat} (hsz : sz < 64) (hfit : pu.toNat + 2 ^ sz ≤ 2 ^ 64) (σ : State Unit) :
    utDelStA pu sz σ =
      withUmA (detype {x | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1} σ) (utUm0A {x | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1} σ) := by
  have hk : 0 < 2 ^ sz := Nat.two_pow_pos _
  have hk' : 2 ^ sz < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsz
  have htop : (pu + 2 ^ sz - 1 : Word).toNat = pu.toNat + 2 ^ sz - 1 := by
    rw [pow2_word hsz]
    exact toNat_add_n_sub1 hk hfit
  have e : (fun x : Word => if pu.toNat ≤ x.toNat ∧ x.toNat < pu.toNat + 2 ^ sz then (0 : Word8)
        else σ.machineState.underlyingMemory x) = utUm0A {x | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1} σ := by
    funext x
    unfold utUm0A
    have iff : (pu.toNat ≤ x.toNat ∧ x.toNat < pu.toNat + 2 ^ sz) ↔
        x ∈ {x : Word | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1} := by
      show _ ↔ pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1
      rw [BitVec.le_def, BitVec.le_def, htop]
      omega
    by_cases h : x ∈ {x : Word | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1}
    · rw [ite_eq_left (iff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun g => h (iff.1 g)), ite_eq_right h]
  unfold utDelStA
  rw [e]
  rfl

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **The record after the drop and spec `delete_objects`** (module docstring). -/
theorem utReset_startA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x) :
    let D := utDA p sb.val
    let σ1 := utDelStA (specPtr p) sb.val σ
    JStage3A st AR (dropZA D Z) (dropHA D H) (dropSetA D OS) U Ac (dropSetA D Pp) Tb Lv ia ie (dropSetA D N)
        (dropSetA D E) (dropSetA D Rp) (utBfOffA D (dropBfA D Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ1
        (dropMA D m) ∧
      SymL st (dropHA D H) Z.Cs s ∧
      UtClrA st (dropZA D Z) (dropHA D H) s p.val (p.val + 2 ^ sb.val) ∧
      (∀ y ∈ dropSetA D OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val) ∧
      (dropZA D Z).th qc = some (.cnode cte.2.length) ∧ x ∈ dropSetA D OS ∧
      (∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ1.kheap (specPtr q) = none) ∧
      (∀ a' c', σ1.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
        a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q) ∧
      (∀ a', σ1.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → a'.1 ≠ specPtr q) ∧
      (∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
        σ1.machineState.underlyingMemory w = 0) ∧
      (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 ∧
      (∀ w : Word, (specPtr p).toNat ≤ w.toNat → w.toNat < (specPtr p).toNat + 2 ^ sb.val →
        σ1.machineState.underlyingMemory w = 0) ∧
      (∃ Rq' Nt' : Set U64, SysPlace st (dropHA D H) Z.Cs (dropHA D H).frame Rq' Nt' (dropSetA D OS) s
        (Array.repeat 3#usize 0#u64) x) := by
  have hsal := J.bufAl
  have zb := J.zombieBnd
  intro D σ1
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  have C := utDropC_of J Dp P hcap he symL othT othC hn
  obtain ⟨J1, Y1⟩ := utDrop_topA J C
  have hx : x ∈ OS := P.src
  have hMdb := J.sys.sysl.sys.stz.1.1
  obtain ⟨hpal, h47, hfi⟩ := J.sys.sysl.sys.ur.utv hMdb hx hcx
  have hsb : sb.val < 64 := by omega
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have P3 : PlaceA Z.th (L.ksb s) := J.j.1.place
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  have hwf : SpNoOvA p sb.val := by
    obtain ⟨ac, -, hr⟩ := ut_absRelA J.j.1.st hab
    have h := hr.1
    rw [hxc, show capAtA (L.mem s) x = capA st s x from rfl, hcx] at h
    exact h
  have hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64 := ut_spNoOvA hsb hwf
  have hD : ∀ z : U64, specPtr z ∈ D ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val := utD_memA hsb hpfit hsp
  have eσ : σ1 = withUmA (detype D σ) (utUm0A D σ) := utDelStA_withUmA hsb hsp σ
  have J2 := utZeroSpec_stageA J1 D (utUm0A D σ) (fun w => rfl) (fun t ht y b sbf hk hb => by
    change (if specPtr t ∈ D then none else σ.kheap (specPtr t)) = some (.tcb y) at hk
    rw [ite_eq_right ht.2] at hk
    exact utSbuf_keptA J Dp P hcap he hsal t ht.1 ht.2 y b sbf hk hb)
  rw [← eσ] at J2
  have hks : (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val :=
    (J.sys.sysl.sys.stz.2.2 x hx p sb fi hcx).2
  have Cl : UtClrA st (dropZA D Z) (dropHA D H) s p.val (p.val + 2 ^ sb.val) :=
    utDrop_clrA J hx hcx hfi hD (J.sys.sysl.sys.stz.2.2 x hx p sb fi hcx).1 hks
  have hslots : ∀ y ∈ dropSetA D OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val := by
    intro y hy
    have h : y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by rw [C.slotsB]; exact hy
    exact h.2
  have xS : IsSlotA Z.th x := hxc ▸ hab.isSlot P3
  have xS' : IsSlotA (dropThA D Z.th) x := by
    by_contra h
    have := C.gone _ hx xS h
    rw [hcx] at this
    cases this
  have xK : specPtr x ∉ D := C.slotOff _ xS'
  have qcK : specPtr qc ∉ D := by
    obtain ⟨q, k, hk, h1, h2⟩ := ut_ownerA P3 (th' := dropThA D Z.th) (fun _ _ h => (dropThA_someA.1 h).2) xS'
    obtain ⟨kq, hq'⟩ := dropThA_someA.1 hk
    obtain ⟨k0, hk0, hsz, hv⟩ := slotVA_of P3 hth (j := blvA cte.2) (by
      have := blvA_lt cte.2
      rw [cnode_size]; omega)
    have ek : k0 = .cnode cte.2.length := Option.some.inj (hk0.symm.trans hth)
    have ex' : slotAddrA (specPtr qc) (BitVec.ofNat 64 (blvA cte.2)) = x := by
      rw [← hxc]
      unfold cslotAddrA
      rw [hq]
      exact (cn_slotV P3 hth rfl).1.symm
    rw [ex'] at hv
    have eq : qc = q := by
      by_contra ne
      have := P3.apart qc q _ _ hth hq' ne
      rw [ek] at hsz
      omega
    rw [eq]; exact kq
  have hheap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ1.kheap (specPtr q) = none := by
    intro q h1 h2
    rw [eσ]
    show (if specPtr q ∈ D then none else σ.kheap (specPtr q)) = none
    rw [ite_eq_left ((hD q).2 ⟨h1, h2⟩)]
  have hlink : ∀ a' c', σ1.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q := by
    intro a' c' h q h1 h2
    rw [eσ] at h
    have g := C.cdt a' c' h
    have mq := (hD q).2 ⟨h1, h2⟩
    exact ⟨fun e => g.1 (e ▸ mq), fun e => g.2 (e ▸ mq)⟩
  have horig : ∀ a', σ1.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
      a'.1 ≠ specPtr q := by
    intro a' h q h1 h2 e
    have g := (absSlot_dropA.1 (J2.origLive a' h)).2
    exact g (e ▸ (hD q).2 ⟨h1, h2⟩)
  have hz : ∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
      σ1.machineState.underlyingMemory w = 0 := by
    intro w h1 h2
    rw [eσ]
    show (if w ∈ D then (0 : Word8) else σ.machineState.underlyingMemory w) = 0
    have mw : specPtr (fl4Ptr w) ∈ D := (hD _).2 ⟨h1, h2⟩
    rw [specPtr_fl4Ptr] at mw
    rw [ite_eq_left mw]
  have hzn : ∀ w : Word, (specPtr p).toNat ≤ w.toNat → w.toNat < (specPtr p).toNat + 2 ^ sb.val →
      σ1.machineState.underlyingMemory w = 0 := by
    intro w h1 h2
    show (if (specPtr p).toNat ≤ w.toNat ∧ w.toNat < (specPtr p).toNat + 2 ^ sb.val then (0 : Word8)
      else σ.machineState.underlyingMemory w) = 0
    rw [ite_eq_left ⟨h1, h2⟩]
  exact ⟨J2, Y1, Cl, hslots, dropThA_someA.2 ⟨qcK, hth⟩, ⟨hx, xK⟩, hheap, hlink, horig, hz, hsp, hzn,
    utSysPlace_recA J Dp P hcap he zb C.heapB C.slotsB⟩

/-- `set_cap` keeps the spec machine state. -/
theorem ut_setCap_msA {cap : Cap} {sl : CslotPtr} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setCap (Z := Unit) cap sl σ).1) : r.2.machineState = σ.machineState := by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, -⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 hr
  subst e1
  have key : ∀ o : KernelObject, r ∈ ((Pure.pure o >>= fun o' => setObject (Z := Unit) oref o') σ1).1 →
      r.2.machineState = σ1.machineState := by
    intro o h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]
  have kfail : ∀ f : KernelObject → NonDet (State Unit) Unit, r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

set_option maxHeartbeats 1000000 in
/-- **A used RAM untyped below the chunk size** (module docstring). -/
theorem utReset_smallA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hfi0 : fi ≠ 0#u64) (hsm : sb.val < 16) (hchunk : resetChunkBits = 16) :
    ∃ s2 σ2, untyped.reset_untyped st ar s a x = ok (core.result.Result.Ok (), s2, a) ∧
      (.ok (), σ2) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s2 a σ2 (dropMA (utDA p sb.val) m) ∧
      SymL st (dropHA (utDA p sb.val) H) Z.Cs s2 ∧ capA st s2 x = .Untyped p sb 0#u64 false ∧
      UtKeepCurA σ σ2 := by
  have hsal := J.bufAl
  have zb := J.zombieBnd
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  obtain ⟨J2, Y1, Cl, hslots, hth', hx', hheap, hlink, horig, hz, hsp, hzn, Rq', Nt', P'⟩ :=
    utReset_startA J Dp P hcap he symL othT othC hn cte hq hth hxc
  have hx : x ∈ OS := P.src
  obtain ⟨hpal, h47, hfi⟩ := J.sys.sysl.sys.ur.utv J.sys.sysl.sys.stz.1.1 hx hcx
  have h4 : 4 ≤ sb.val := J.sys.sysl.sys.ur.ge4 hx hcx
  have hsb : sb.val < 64 := by omega
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have h2pow : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsb
  -- FL4's length
  obtain ⟨len, hlen, hlv⟩ : ∃ len : U64, (1#u64 <<< (sb &&& 63#u64) : Result U64) = ok len ∧ len.val = 2 ^ sb.val := by
    have h63 : (sb &&& 63#u64).val = sb.val := by
      rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have : (1#u64 <<< (sb &&& 63#u64) : Result U64) ⦃ z => z.val = 2 ^ sb.val ⦄ := by
      step as ⟨z, hz1, hz2⟩
      rw [h63] at hz1
      simpa [Nat.shiftLeft_eq, U64.size_def, U64.numBits, Nat.mod_eq_of_lt h2pow] using hz1
    exact spec_exists_dut this
  have h8 : 8 ∣ 2 ^ sb.val := by
    have : 2 ^ 3 ∣ 2 ^ sb.val := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hal : Aligned p := by
    show p.val % 8 = 0
    exact Nat.mod_eq_zero_of_dvd (h8.trans (Nat.dvd_of_mod_eq_zero hpal))
  have e0 : (0#u64 : U64).val = 0 := rfl
  have step := utChunk_stepA (c := p) (off := 0#u64) (len := len) J2 (p := p) (sb := sb) (i := fi) (x := x) Cl P' Y1
    Dp.run hcx he cte hq hth' hxc hslots hal (by rw [e0]; omega) (by rw [hlv]; exact Nat.mod_eq_zero_of_dvd h8)
    (by rw [e0, hlv]; omega) (by rw [e0, hlv]; omega) hheap hlink horig hz
  obtain ⟨s2, σ2, hset, hsc, J3, Y3, -, -, -, hc2, -, hstep, -⟩ := step
  have hsbchunk : sb < untyped.RESET_CHUNK_BITS := by
    unfold untyped.RESET_CHUNK_BITS
    show sb.val < 16
    exact hsm
  have hkeep : UtKeepCurA σ σ2 := by
    have hm : σ2.machineState = (utDelStA (specPtr p) sb.val σ).machineState := ut_setCap_msA hsc
    exact UtKeepCurA.ofDelStep (pu := specPtr p) (sz := sb.val) hstep (by rw [hm]; exact utDelStA_lastA _ _ σ) J3.sinv.curTcb J3.sinv.curSc
  refine ⟨s2, σ2, ut_reset_smallA ar hcx hfi0 hsbchunk hlen hset, ?_, J3, Y3, hc2, hkeep⟩
  -- the spec
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  obtain ⟨ac, hg, hr⟩ := J.j.1.st.getAbsA hab
  have eac : ac = .untypedCap false (specPtr p) sb.val fi.val := by
    have h := hr.2
    rw [hxc, show capAtA (L.mem s) x = capA st s x from rfl, hcx] at h
    exact (show absCapA (.Untyped p sb fi false) = ac from h).symm
  rw [eac] at hg
  have hal8 : (specPtr p).toNat % 8 = 0 := by
    have := specPtr_mod p (n := 3) (by omega)
    have hp8 : p.val % 8 = 0 := hal
    simpa [show 2 ^ 3 = 8 by decide, hp8] using this
  have hD := ut_delete_exA (sz := sb.val) hal8 (by omega) hsb hsp σ
  obtain ⟨ms', hC⟩ := ut_clear_exA hal8 (2 ^ sb.val) (utDelStA (specPtr p) sb.val σ)
  have eC := clear_id hal8 (Nat.mod_eq_zero_of_dvd h8) (Nat.two_pow_pos _) hsp hzn _ hC
  simp only at eC
  rw [eC] at hC
  refine ut_reset_small_memA (σD := utDelStA (specPtr p) sb.val σ) (σC := utDelStA (specPtr p) sb.val σ)
    (σS := σ2) (dev := false) (pu := specPtr p) (sz := sb.val) (fi := fi.val) hg ?_ (Or.inr (by rw [hchunk]; exact hsm)) hD ?_ hsc (hPost σ2)
  · intro h
    exact hfi0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  · unfold NonDet.unless
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hC

/-! ## The chunked case -/

/-- FL4's `set_cap` of the untyped keeps the state block's base. -/
theorem ut_setCap_ksbA {s1 s2 : S} {x p sb off : U64} {d : Bool} (hw : CapRt.EncWf (.Untyped p sb off d))
    (h : obj.Slot.set_cap st x s1 (.Untyped p sb off d) = ok s2) : L.ksb s2 = L.ksb s1 := by
  obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hw
  have e : s2 = L.wr (L.wr s1 x w0) (wa x 8#u64) w1 := okinj (h.symm.trans (set_cap_eq hen))
  rw [e, L.ksb_wr, L.ksb_wr]

theorem utDelSt_actA (σ : State Unit) (pu : Fl4SpecA64.Word) (sz : Nat) :
    (utDelStA pu sz σ).schedulerAction = σ.schedulerAction := rfl

/-- F1–F2 across the reset's `delete_objects`, given that the current thread survives it (`hc`, from the record at
the dropped sets). -/
theorem utDelSt_sactA {σ : State Unit} {pu : Fl4SpecA64.Word} {sz : Nat} (h : SActA σ)
    (hc : ∃ y, (utDelStA pu sz σ).kheap (utDelStA pu sz σ).curThread = some (.tcb y)) :
    SActA (utDelStA pu sz σ) := by
  have kept : ∀ (D : Set ObjRef) (τ : State Unit) q o, (detype D τ).kheap q = some o → τ.kheap q = some o := by
    intro D τ q o g
    change (if q ∈ D then none else τ.kheap q) = some o at g
    split at g
    case isTrue => cases g
    case isFalse => exact g
  obtain ⟨y, hy⟩ := hc
  have back : σ.kheap σ.curThread = some (KernelObject.tcb y) := kept _ _ _ _ hy
  obtain ⟨z, hz, hs⟩ := h.f2
  rw [hz] at back
  cases back
  exact ⟨fun u hu => h.f1 u hu, y, hy, hs⟩

/-- **The clauses `JStage3TA` does not carry** (record edit #4: `vcSym1`, `vcSym2`, `blkQ`) after a step that keeps
the spec heap: the record before and after tie the same spec fields to the same words. -/
theorem utTA_extraA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ σ' : State Unit} {m m' : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (J' : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s' a' σ' m')
    (kh : σ'.kheap = σ.kheap) :
    VcSym1A st Z.T s' ∧ VcSym2A st Z.V s' ∧ BlkQueuedA Z.T E N (L.mem s') σ' := by
  have inj : ∀ x y : U64, optRefA x = optRefA y → x = y := by
    intro x y h
    unfold optRefA at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact specPtr_inj (Option.some.inj h)
  have same : ∀ q o o', σ.kheap q = some o → σ'.kheap q = some o' → o = o' := by
    intro q o o' h h'
    rw [kh, h] at h'
    exact Option.some.inj h'
  have vobj : ∀ v ∈ Z.V, L.mem s' v = L.mem s v ∧ L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) := by
    intro v hv
    obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv
    obtain ⟨y, hy, g1, g2⟩ := J'.j.2.1.obj v hv
    have e := same _ _ _ hx hy
    injection e with e
    injection e with e
    subst e
    exact ⟨inj _ _ (g1.symm.trans h1), inj _ _ (g2.symm.trans h2)⟩
  have tobj : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
      L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := by
    intro t ht
    obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
    obtain ⟨y, hy, g1, g2⟩ := J'.j.2.1.tcb t ht
    have e := same _ _ _ hx hy
    injection e with e
    subst e
    exact ⟨inj _ _ (g1.symm.trans h1), inj _ _ (g2.symm.trans h2)⟩
  refine ⟨J.vcSym1.keepA J.vcRun (fun t ht => (tobj t ht).1) (fun v hv => (vobj v hv).1),
    J.vcSym2.keepA J.vcRun (fun v hv => (vobj v hv).2) (fun t ht => (tobj t ht).2), ?_, ?_⟩
  · intro t ht x hx e hb
    have hx0 : σ.kheap (specPtr t) = some (.tcb x) := by rw [← kh]; exact hx
    obtain ⟨a0, y, hy, mem⟩ := J.blkQ.ep t ht x hx0 e hb
    obtain ⟨x1, h1, r1⟩ := J.ep.tcb t ht
    obtain ⟨x2, h2, r2⟩ := J'.ep.tcb t ht
    rw [hx0] at h1
    rw [hx] at h2
    injection h1 with h1
    injection h1 with h1
    injection h2 with h2
    injection h2 with h2
    subst h1 h2
    have bw : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r2.blk e hb).trans (r1.blk e hb).symm)
    exact ⟨by rw [bw]; exact a0, y, by rw [kh]; exact hy, mem⟩
  · intro t ht x hx q hb
    have hx0 : σ.kheap (specPtr t) = some (.tcb x) := by rw [← kh]; exact hx
    obtain ⟨a0, y, l, hy, ho, mem⟩ := J.blkQ.ntfn t ht x hx0 q hb
    obtain ⟨x1, h1, r1⟩ := J.ntfn.tcb t ht
    obtain ⟨x2, h2, r2⟩ := J'.ntfn.tcb t ht
    rw [hx0] at h1
    rw [hx] at h2
    injection h1 with h1
    injection h1 with h1
    injection h2 with h2
    injection h2 with h2
    subst h1 h2
    have bw : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r2.blk q hb).trans (r1.blk q hb).symm)
    exact ⟨by rw [bw]; exact a0, y, l, by rw [kh]; exact hy, ho, mem⟩

/-- **The reset loop's invariant** at free index `i`: the record on the dropped sets and what a chunk step needs. -/
structure UtRstInvA (st : machine.Store S) [L : LawfulStore st] (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap)
    (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Word))
    (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (nA : U64) (m : McState) (p sb x : U64)
    (Rq Nt : Set U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) (s : S) (a : A) (σ : State Unit) (i : U64) :
    Prop where
  rec_ : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m
  /-- (F1–F2) the pending switch and the current thread's state. -/
  sact : SActA σ
  /-- no thread switch is pending (from the decode site's action word `0`). -/
  noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u
  symL : SymL st H Z.Cs s
  clr : UtClrA st Z H s p.val (p.val + 2 ^ sb.val)
  place : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x
  run : Runnable (L.mem s (stA (L.curW s)))
  cap : capA st s x = .Untyped p sb i false
  noch : cdt.ensure_no_children st s x = ok (.Ok ())
  heap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → σ.kheap (specPtr q) = none
  link : ∀ a' c', σ.cdt a' = some c' → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val →
    a'.1 ≠ specPtr q ∧ c'.1 ≠ specPtr q
  orig : ∀ a', σ.isOriginalCap a' = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ sb.val → a'.1 ≠ specPtr q
  zero : ∀ w : Word, p.val ≤ (fl4Ptr w).val → (fl4Ptr w).val < p.val + 2 ^ sb.val →
    σ.machineState.underlyingMemory w = 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **The chunk loop** from a state satisfying the invariant (module docstring): `Ok` with the spec's chunks all `Ok`,
or the preemption point's error with the spec's matching error. -/
theorem utReset_loopA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {p sb x : U64} {Rq Nt : Set U64}
    {ex : Aeneas.Std.Array obj.Slot 3#usize} {cte : CslotPtr} {qc : U64}
    (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length)) (hxc : cslotAddrA cte = x)
    (hslots : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ y.val)
    (hpal : p.val % 2 ^ sb.val = 0) (hsb16 : 16 ≤ sb.val) (hsb47 : sb.val ≤ 47)
    (hsp : (specPtr p).toNat + 2 ^ sb.val ≤ 2 ^ 64) (hchunk : resetChunkBits = 16)
    (Rpre : U64 → S → A → State Unit → Prop)
    (T : A → State Unit → Prop)
    (hT : ∀ (a : A) (σ σ' : State Unit), T a σ → UtCnStepA σ σ' → σ'.machineState = σ.machineState → T a σ')
    (hpp : ∀ off : U64, off ≠ 0#u64 → PPHypUtA st ar OS
      (fun s a σ => UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ off ∧
        T a σ)
      (Rpre off))
    (σD : State Unit) (k : Nat) {s : S} {a : A} {σ : State Unit} {off i : U64}
    (I : UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hoff : off.val % 65536 = 0) (hon : off.val + 65536 ≤ 2 ^ sb.val) (hil : i.val ≤ off.val + 65536)
    (hT0 : T a σ)
    (hspec : ∀ y, y ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte)
        (List.range (off.val / 65536 + 1)).reverse).run σ).1 →
      y ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte) (List.range (k + 1)).reverse).run σD).1) :
    untyped.reset_untyped_loop st ar s a x p sb false off ⦃ r =>
      (r.1 = .Ok () ∧ ∃ σ', (.ok (), σ') ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte)
            (List.range (k + 1)).reverse).run σD).1 ∧
          UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex r.2.1 r.2.2 σ' 0#u64 ∧
          T r.2.2 σ') ∨
        (r.1 = .Err .Preempted ∧ ∃ σ' off', (.error (), σ') ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte)
            (List.range (k + 1)).reverse).run σD).1 ∧ Rpre off' r.2.1 r.2.2 σ') ⦄ := by
  have hsb : sb.val < 64 := by omega
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := al_fit hpal (by omega) p.bv.isLt
  have hD : ∀ z : U64, specPtr z ∈ utDA p sb.val ↔ p.val ≤ z.val ∧ z.val < p.val + 2 ^ sb.val :=
    utD_memA hsb hpfit hsp
  have h8p : 8 ∣ p.val := by
    have : 8 ∣ 2 ^ sb.val := by
      have : 2 ^ 3 ∣ 2 ^ sb.val := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    exact this.trans (Nat.dvd_of_mod_eq_zero hpal)
  have e64k : (untyped.RESET_CHUNK : U64).val = 65536 := by unfold untyped.RESET_CHUNK; rfl
  unfold untyped.reset_untyped_loop
  apply loop.spec_decr_nat (measure := fun y : S × A × U64 => y.2.2.val)
    (inv := fun y => y.2.2.val % 65536 = 0 ∧ y.2.2.val + 65536 ≤ 2 ^ sb.val ∧ ∃ (σ0 : State Unit) (i0 : U64),
      UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex y.1 y.2.1 σ0 i0 ∧
      i0.val ≤ y.2.2.val + 65536 ∧ T y.2.1 σ0 ∧
      ∀ z, z ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte)
          (List.range (y.2.2.val / 65536 + 1)).reverse).run σ0).1 →
        z ∈ ((NonDetE.mapMEx (utChunkA false (specPtr p) sb.val cte) (List.range (k + 1)).reverse).run σD).1)
  · rintro ⟨s1, a1, o⟩ ⟨ho, hoN, σ0, i0, I0, hi0, T0, hsp0⟩
    simp only at ho hoN I0 hi0 T0 hsp0
    dsimp only
    unfold untyped.reset_untyped_loop.body
    simp only [lift, bind_ok]
    refine WP.spec_bind (LawfulStore.clear_free_spec s1 _ _) fun s3 e3 => ?_
    subst e3
    -- one chunk
    have hcv : (wa p o).val = p.val + o.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have hcal : Aligned (wa p o) := by
      show (wa p o).val % 8 = 0
      rw [hcv]; omega
    have hEnc : CapRt.EncWf (.Untyped p sb o false) := by
      have w := CapRt.decodeF_encWf (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv
      have e' : CapRt.decodeF (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv = .Untyped p sb i0 false := I0.cap
      rw [e'] at w; exact w
    obtain ⟨s2, σ2, hset, hsc, J2, Y2, Cl2, P2, run2, cap2, noch2, H2, cdt2, or2, heap2⟩ :=
      utChunk_stepA (c := wa p o) (off := o) (len := untyped.RESET_CHUNK) I0.rec_ (p := p) (sb := sb) (i := i0)
        (x := x) I0.clr I0.place I0.symL I0.run I0.cap I0.noch cte hq hth hxc hslots hcal hcv
        (by rw [e64k]) (by rw [e64k]; omega) (by rw [e64k]; omega) I0.heap I0.link I0.orig I0.zero
    have ek : L.ksb s2 = L.ksb s1 := (ut_setCap_ksbA hEnc hset).trans (L.ksb_zr _ _ _)
    have K : UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s2 a1 σ2 o :=
      { rec_ := J2, sact := utCn_sactA I0.sact H2,
        noSwitch := fun u => by rw [H2.act]; exact I0.noSwitch u, symL := Y2, clr := Cl2, place := P2, run := run2, cap := cap2, noch := noch2
        heap := heap2
        link := by rw [cdt2]; exact I0.link
        orig := by rw [or2]; exact I0.orig
        zero := fun w h1 h2 => by rw [H2.um]; exact I0.zero w h1 h2 }
    -- the spec's clear is the identity
    have hshift : (specPtr p + (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits)).toNat =
        (specPtr p).toNat + o.val := by
      have e1 : (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits).toNat = o.val := by
        rw [hchunk, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (show o.val / 65536 < 2 ^ 64 by omega)]
        have : o.val / 65536 * 2 ^ 16 = o.val := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, e1]
      have : 0 < 2 ^ sb.val := Nat.two_pow_pos _
      exact Nat.mod_eq_of_lt (by omega)
    have hal8 : (specPtr p + (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits)).toNat % 8 = 0 := by
      rw [hshift]
      have := specPtr_mod p (n := 3) (by omega)
      have : (specPtr p).toNat % 8 = 0 := by
        simpa [show 2 ^ 3 = 8 by decide, Nat.mod_eq_zero_of_dvd h8p] using this
      omega
    have h2c : (2 : Nat) ^ resetChunkBits = 65536 := by rw [hchunk]; rfl
    have htop : (specPtr p + 2 ^ sb.val - 1 : Word).toNat = (specPtr p).toNat + 2 ^ sb.val - 1 := by
      rw [pow2_word hsb]
      exact toNat_add_n_sub1 (Nat.two_pow_pos _) hsp
    have hzc : ∀ w : Word, (specPtr p + (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits)).toNat ≤ w.toNat →
        w.toNat < (specPtr p + (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits)).toNat + 2 ^ resetChunkBits →
        σ0.machineState.underlyingMemory w = 0 := by
      intro w h1 h2
      rw [hshift] at h1 h2
      rw [h2c] at h2
      have mw : w ∈ utDA p sb.val := by
        refine ⟨?_, ?_⟩
        · rw [BitVec.le_def]; omega
        · rw [BitVec.le_def, htop]; omega
      rw [← specPtr_fl4Ptr w] at mw
      have g := (hD _).1 mw
      exact I0.zero w g.1 g.2
    have hfitc : (specPtr p + (BitVec.ofNat 64 (o.val / 65536) <<< resetChunkBits)).toNat + 2 ^ resetChunkBits ≤
        2 ^ 64 := by rw [hshift, h2c]; omega
    obtain ⟨ms', hC⟩ := ut_clear_exA hal8 (2 ^ resetChunkBits) σ0
    have eC := clear_id hal8 (by rw [h2c]) (by rw [h2c]; omega) hfitc hzc _ hC
    simp only at eC
    rw [eC] at hC
    have hS : ((), σ2) ∈ (setCap (Z := Unit) (.untypedCap false (specPtr p) sb.val
        (o.val / 65536 * 2 ^ resetChunkBits)) cte σ0).1 := by
      have e : o.val / 65536 * 2 ^ resetChunkBits = o.val := by rw [h2c]; omega
      rw [e]
      exact hsc
    have TK : T a1 σ2 := hT a1 σ0 σ2 T0 H2 (ut_setCap_msA hsc)
    have erng : (List.range (o.val / 65536 + 1)).reverse =
        (o.val / 65536) :: (List.range (o.val / 65536)).reverse := by
      rw [List.range_succ, List.reverse_append]
      rfl
    refine WP.spec_bind (show obj.Slot.set_cap st x (L.zr s1 (wa p o) untyped.RESET_CHUNK)
        (.Untyped p sb o false) ⦃ s' => s' = s2 ⦄ by rw [hset]; exact (WP.spec_ok _).2 rfl) fun s4 e4 => ?_
    subst e4
    split
    · rename_i h0
      have hpre0 := pp_spec_shortA σ2
      refine (WP.spec_ok _).2 (Or.inl ⟨rfl, σ2, hsp0 _ ?_, h0 ▸ K, TK⟩)
      have e0 : o.val / 65536 = 0 := by rw [h0]; rfl
      rw [erng]
      refine ut_chunks_okA (ut_chunk_memA (i := o.val / 65536) hC hS hpre0) ?_
      rw [e0]
      exact ut_chunks_nilA false (specPtr p) sb.val cte σ2
    rename_i hne
    have ecap : obj.Slot.cap st x s4 = ok (.Untyped p sb o false) := ut_slot_capA cap2
    rw [ecap, bind_ok]
    unfold untyped.as_untyped
    simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (hpp o hne s4 a1 σ2 ⟨K, TK⟩) ?_
    rintro ⟨r, s5, a5⟩ ⟨-, σ3, h⟩
    simp only at h
    try simp only [uncurry_apply_pair]
    rcases h with ⟨hr, hpre, K3, T3⟩ | ⟨hr, hpre, K3⟩
    · subst hr
      have hov : 65536 ≤ o.val := by
        have : o.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by rw [h]; rfl))
        omega
      have hnext : (core.num.U64.saturating_sub o untyped.RESET_CHUNK).val = o.val - 65536 := by
        simp only [Fl4ProofsA64.P0.saturating_sub_u64_val, e64k]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine (WP.spec_ok _).2 ?_
      refine ⟨⟨by rw [hnext]; omega, by rw [hnext]; omega, σ3, o, K3, by rw [hnext]; omega, T3, fun z hz => ?_⟩,
        by simp only [hnext]; omega⟩
      refine hsp0 z ?_
      rw [erng]
      refine ut_chunks_okA (ut_chunk_memA (i := o.val / 65536) hC hS hpre) ?_
      have e : (core.num.U64.saturating_sub o untyped.RESET_CHUNK).val / 65536 + 1 = o.val / 65536 := by
        rw [hnext]; omega
      simp only at hz
      rwa [e] at hz
    · subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      refine (WP.spec_ok _).2 (Or.inr ⟨rfl, σ3, o, hsp0 _ ?_, K3⟩)
      rw [erng]
      exact ut_chunks_errA (ut_chunk_memA (i := o.val / 65536) hC hS hpre)
  · exact ⟨hoff, hon, σ, i, I, hil, hT0, hspec⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **A used RAM untyped of at least a chunk** (module docstring). -/
theorem utReset_bigA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (symL : SymL st H Z.Cs s)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (hxc : cslotAddrA cte = x)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (Rpre : U64 → S → A → State Unit → Prop)
    (T : A → State Unit → Prop)
    (hT : ∀ (a : A) (σ σ' : State Unit), T a σ → UtCnStepA σ σ' → σ'.machineState = σ.machineState → T a σ')
    (hT0 : T a (utDelStA (specPtr p) sb.val σ))
    (hpp : ∀ (Rq' Nt' : Set U64) (off : U64), off ≠ 0#u64 → PPHypUtA st ar (dropSetA (utDA p sb.val) OS)
      (fun s a σ => UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb x Rq' Nt'
        (Array.repeat 3#usize 0#u64) s a σ off ∧ T a σ)
      (Rpre off))
    (hfi0 : fi ≠ 0#u64) (hbig : 16 ≤ sb.val) (hchunk : resetChunkBits = 16) :
    untyped.reset_untyped st ar s a x ⦃ r =>
      (r.1 = .Ok () ∧ ∃ (σ' : State Unit) (Rq' Nt' : Set U64), (.ok (), σ') ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
          UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
            (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
            (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
            (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb x Rq'
            Nt' (Array.repeat 3#usize 0#u64) r.2.1 r.2.2 σ' 0#u64 ∧ T r.2.2 σ') ∨
        (r.1 = .Err .Preempted ∧ ∃ σ' off', (.error (), σ') ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
          Rpre off' r.2.1 r.2.2 σ') ⦄ := by
  have hsal := J.bufAl
  have zb := J.zombieBnd
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  obtain ⟨J2, Y1, Cl, hslots, hth', hx', hheap, hlink, horig, hz, hsp, -, Rq', Nt', P'⟩ :=
    utReset_startA J Dp P hcap he symL othT othC hn cte hq hth hxc
  have hx : x ∈ OS := P.src
  obtain ⟨hpal, h47, hfi⟩ := J.sys.sysl.sys.ur.utv J.sys.sysl.sys.stz.1.1 hx hcx
  have hsb : sb.val < 64 := by omega
  have sactD : SActA (utDelStA (specPtr p) sb.val σ) := utDelSt_sactA sact J2.sinv.curTcb
  have I : UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
      (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
      (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
      (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb x Rq' Nt'
      (Array.repeat 3#usize 0#u64) s a (utDelStA (specPtr p) sb.val σ) fi :=
    { rec_ := J2, sact := sactD,
      noSwitch := fun u => by
        rw [utDelSt_actA, J.j.1.sch.act, Dp.act]
        simp [actOfA],
      symL := Y1, clr := Cl, place := P', run := Dp.run, cap := hcx, noch := he, heap := hheap
      link := hlink, orig := horig, zero := hz }
  -- FL4's first offset
  have hfipos : 0 < fi.val := by
    rcases Nat.eq_zero_or_pos fi.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hfi0
    · exact h
  have e1 : (1#u64 : U64).val = 1 := rfl
  obtain ⟨i1, hi1, hi1v⟩ : ∃ i : U64, (fi - 1#u64 : Result U64) = ok i ∧ i.val = fi.val - 1 := by
    have : (fi - 1#u64 : Result U64) ⦃ z => z.val = fi.val - 1 ⦄ := by
      step as ⟨z, hz'⟩
      omega
    exact spec_exists_dut this
  have h65535 : (untyped.RESET_CHUNK - 1#u64 : Result U64) = ok 65535#u64 := by
    have : (untyped.RESET_CHUNK - 1#u64 : Result U64) ⦃ z => z = 65535#u64 ⦄ := by
      unfold untyped.RESET_CHUNK
      step as ⟨z, hz'⟩
      apply UScalar.eq_of_val_eq
      have : (65535#u64 : U64).val = 65535 := rfl
      have : (65536#u64 : U64).val = 65536 := rfl
      omega
    obtain ⟨z, hz1, hz2⟩ := spec_exists_dut this
    rw [hz1, hz2]
  have hoffv : (i1 &&& ~~~65535#u64).val = (fi.val - 1) / 65536 * 65536 := by
    rw [mask_chunk_div, hi1v]
  have hsbn : ¬ sb < untyped.RESET_CHUNK_BITS := by
    unfold untyped.RESET_CHUNK_BITS
    show ¬ sb.val < 16
    omega
  rw [ut_reset_chunkedA ar hcx hfi0 hsbn hi1 h65535]
  have hdvd : 65536 ∣ 2 ^ sb.val := by
    have : 2 ^ 16 ∣ 2 ^ sb.val := Nat.pow_dvd_pow 2 hbig
    simpa using this
  have hon : (i1 &&& ~~~65535#u64).val + 65536 ≤ 2 ^ sb.val := by
    rw [hoffv]
    obtain ⟨c, hc⟩ := hdvd
    omega
  have ek : (i1 &&& ~~~65535#u64).val / 65536 = (fi.val - 1) / 65536 := by rw [hoffv]; omega
  have loop := utReset_loopA (st := st) (ar := ar) (x := x) (cte := cte) (qc := qc) hq hth' hxc hslots hpal hbig
    (by omega) hsp hchunk Rpre T hT (hpp Rq' Nt') (utDelStA (specPtr p) sb.val σ) ((fi.val - 1) / 65536) I
    (off := i1 &&& ~~~65535#u64) (by rw [hoffv]; omega) hon (by rw [hoffv]; omega) hT0
    (fun y hy => by rw [ek] at hy; exact hy)
  refine WP.spec_mono loop fun r h => ?_
  -- the spec
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  obtain ⟨ac, hg, hr⟩ := J.j.1.st.getAbsA hab
  have eac : ac = .untypedCap false (specPtr p) sb.val fi.val := by
    have h := hr.2
    rw [hxc, show capAtA (L.mem s) x = capA st s x from rfl, hcx] at h
    exact (show absCapA (.Untyped p sb fi false) = ac from h).symm
  rw [eac] at hg
  have h4 : 4 ≤ sb.val := by omega
  have hal8 : (specPtr p).toNat % 8 = 0 := by
    have h8 : 8 ∣ p.val := by
      have : 2 ^ 3 ∣ 2 ^ sb.val := Nat.pow_dvd_pow 2 (by omega)
      exact (show (8 : Nat) ∣ 2 ^ sb.val by simpa using this).trans (Nat.dvd_of_mod_eq_zero hpal)
    have := specPtr_mod p (n := 3) (by omega)
    simpa [show 2 ^ 3 = 8 by decide, Nat.mod_eq_zero_of_dvd h8] using this
  have hD := ut_delete_exA (sz := sb.val) hal8 (by omega) hsb hsp σ
  have eidx : (fi.val - 1) / 2 ^ resetChunkBits + 1 = (fi.val - 1) / 65536 + 1 := by
    rw [hchunk, show (2 : Nat) ^ 16 = 65536 by norm_num]
  have hbig' : resetChunkBits ≤ sb.val := by rw [hchunk]; exact hbig
  rcases h with ⟨hok, σ', hm, K⟩ | ⟨herr, σ', off', hm, K⟩
  · refine Or.inl ⟨hok, σ', Rq', Nt', ?_, K⟩
    refine ut_reset_loop_okA (σD := utDelStA (specPtr p) sb.val σ) (σm := σ') (pu := specPtr p) (sz := sb.val)
      (fi := fi.val) hg hfipos hfi hbig' hD ?_ (hPost σ')
    rw [eidx]; exact hm
  · refine Or.inr ⟨herr, σ', off', ?_, K⟩
    refine ut_reset_loop_errA (σD := utDelStA (specPtr p) sb.val σ) (pu := specPtr p) (sz := sb.val)
      (fi := fi.val) hg hfipos hfi hbig' hD ?_
    rw [eidx]; exact hm

end

end

end Fl4ProofsA64.P3
