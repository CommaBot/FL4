/-
# P2 (sync, gate gen 1): **the `fl4-sync` gate and locks, transcribed**, and the gate side of its refinement to `Serial.Step` (DESIGN §9 item 4, Half 2)

`Serial.lean` proves serializability of an abstract interleaving model of the serial gate and the local paths
(`Serial.Step`). This module ties that model to the runtime that implements it, `crates/fl4-sync/src/lib.rs` and
`crates/fl4-store/src/lock.rs`, by a **hand transcription** of the protocol core into an implementation
configuration `ICfg` and step relation `IStep` (one atomic `Mem` operation, one plain access, or the serial body per
step, under sequentially consistent atomics), and a refinement relation `Rel : ICfg → Serial.Cfg → Prop`.
Nothing in `Serial.lean` or any other existing file changed; `SerialW.lean` adds the weak racy-read step `StepR`.

## The transcription (TRUSTED: fidelity to the Rust is reviewed, not proved)

| Rust (file:line) | Lean |
|---|---|
| `SerialGate` fields `next`, `serving`, `closed`, `active`, `cores` (`lib.rs:77–92`); `TABLE` (`lock.rs:44`) | `ICfg` |
| `try_enter_local` (`lib.rs:117–131`) | `IStepG.tryShut` / `tryOpen` / `arm` / `enter` / `back` / `clear` |
| `leave_local` (`lib.rs:135–137`) | `IStepG.leave` / `leaveF` |
| `local_entry` (`lib.rs:519–565`): the wait loop, `local`, `leave_local` | `idle` → `tryOpen` …; the body `IPc.loc`; `unlk1` / `leave` |
| `acquire` (`lib.rs:143–186`) | `ticket` / `spin` / `turn` / `inherit` / `ldOpen` / `close1` / `fence` / `scanBusy` / `scanClr` / `close2` |
| `serial` (`lib.rs:991–1010`): the body under the gate | `IStepG.body` |
| `release` (`lib.rs:188–197`), called at kernel exit (`fl4-kernel/src/entry.rs:302`, `fl4-kernel-aarch64/src/entry.rs:96`) | `ldServing` / `ldNextEq` / `ldNextNe` / `open0` / `serve` |
| `try_lock_object` (`lock.rs:61–79`) | `IStepL.held` / `full` / `busy` / `free` / `casOk` / `casFail` |
| `unlock_held` (`lock.rs:82–87`) | `IStepG.unlk1` / `unlk` |
| `with_locks` (`lib.rs:851–863`) | `withLocksP` (the lock attempts it issues, as a `Prog`) |
| `lookup_slot_locked` (`lib.rs:603–628`) | `lookupLoopP` / `lookupSlotLockedP` |

Transcription choices (part of what TRUSTED covers):
* Tickets are naturals: `u64` wrapping (`a_add`, `wrapping_add`) agrees with `ℕ` while fewer than `2^64` tickets
  are outstanding, and at most `MAX_CPUS = 128` are.
* `closed` holds only 0, 1, 2 (`lib.rs:65–68`): it is `Serial.Gate` (`opn`, `draining`, `closed`).
* A lock word is 0 or 1 (`lock.rs:72`); `tbl` records which core set it (ghost owner).
* The flag scan (`lib.rs:157–179`) is one phase `scn p t pend`, `pend` the cores not yet seen clear: a load of a
  flag of `d ∈ pend` either clears `d` (`scanClr`) or not (`scanBusy`); the Rust's first pass over `0..cores` and
  its re-polls of `busy` are one order of these steps. `cores` (`set_cores`, before any core starts) is `ICfg.run`;
  cores outside it never step.
* Fences are no-ops under SC; the SeqCst fence of `lib.rs:156` is its own step (`fence`), the acquire fence of
  `lib.rs:182` is folded into the `closed := 2` store (`close2`).
* Diagnostic and policy words are not modelled: `owner` (`lib.rs:185`, `189`; read only by `owner()`, which no
  kernel decision uses), `local_hit` (`lib.rs:537`, `555`; it only bounds how long a core waits, which is the
  nondeterministic choice between `tryShut` and `ticket`), and `run_syscall`'s `policy` loads and stores.
* The serial body's program `p` is fixed when the core takes its ticket (`ticket p`): it is everything the core
  does under the gate between `acquire` returning and `release` (the entry body, or nothing when a remote stall
  cancelled it, `lib.rs:1005`). Racy reads a core makes outside any entry (`local_candidate`, `lib.rs:435–437`)
  change no shared word and are not steps.
* The local path's program `q` is fixed when the core first finds the gate open (`tryOpen q`); its lock attempts
  are `Prog.lock` nodes run by `try_lock_object` (`IStepL`), and its end is `unlock_held` then `leave_local`.

## Named premises (all [P]; no [J], no [W])

* **[P] MM-SB** (Dekker store→load order): the store `active[cpu] := 1` (SeqCst, `lib.rs:125`) is ordered before
  the following load of `closed` (SeqCst, `lib.rs:126`), and the holder's store `closed := 1` (SeqCst, `lib.rs:150`)
  is ordered by the SeqCst fence (`lib.rs:156`) before its relaxed loads of the flags (`lib.rs:164`, `175`); so in
  every execution at least one of "the local path's load sees `closed ≠ 0`" or "the holder's load sees the flag
  set" holds (the SB litmus with these barriers is forbidden on x86_64 (locked store) and AArch64 (`STLR`/`LDAR`,
  `DMB ISH`)). Used by `IStepG.arm` / `enter` / `back` / `close1` / `fence` / `scanClr` / `scanBusy` being atomic
  interleaved steps.
* **[P] MM-DRF** (data-race freedom for the protected words): a plain (volatile) access to a kernel word owned
  through the lock or gate chain reads the latest write in the interleaving. The chain is: lock CAS-acquire
  (`lock.rs:72`) / store-release (`lock.rs:85`); `closed` acquire (`lib.rs:119`) / release (`lib.rs:194`); `serving`
  acquire (`lib.rs:145`) / release (`lib.rs:196`); the holder's acquire fence after the scan (`lib.rs:182`) against
  `leave_local`'s release (`lib.rs:136`). Used by `IStepG.rd` / `rdc` / `wr` and `body` being interleaved steps on
  `ICfg.mem`.
* **[P] MM-RACY** (`SerialW.lean`): a racy aligned 64-bit `read_volatile` returns some value of the word's coherence
  order (no tearing, no out-of-thin-air). Used by `IStepG.rdsR` (any value), matched by `StepR.rdsW`.
  Gate gen 3 (the Architect's ruling of 19:10Z): a speculative read is split by the ghost maps `ICfg.gh` and the
  untracked words `U` (user memory for FL4): `rds` on a word the path holds or the gate owns and not untracked reads
  the current value (**MM-DRF**); `rdsR` on a racy word (not readable, or untracked) whose class neither the gate nor
  this core owns may return any value (**MM-RACY**). A racy read of a word whose class the gate or this core owns is
  no step of the transcription: `E2E.tr` translates such a read to `rdc`, so no started body issues it. Gate gen 4
  (the Architect's ruling of 19:58Z, gap 2, option (a)): fl4-sync's glue does read such words speculatively (the
  CNode's `CAP0`, `ko = .gate`; the current thread's `STATE`, `ko = .core c`) before `.start`, so `rdsC` takes them:
  on a racy word whose class the gate or this core owns, any value of the current value's class (**MM-RACY**, and
  every write to the word in the epoch keeps its class), matched by `StepR.rdsC`.
* **[P] IPI**: a remote call (stall, reschedule) is serviced in a spin loop (`wait()` in `acquire`,
  `service_remote` in `local_entry`) by a core in no local path, and writes only the serviced core's local state;
  its effect is sequenced inside the requesting serial body, which waits for the acknowledgement. A guest's hardware
  writes during a serial body touch only a VCPU the body does not access without a stall first. Used by
  `IStepG.body` being one atomic `Run p` of the body.
  **The kernel exit's `settle_resume_point`** (`fl4-kernel/src/entry.rs:840–872`, before `lock()`; gen 1's
  finding 3) is no step of `GateImpl` and is not folded into the following serial body: if `lock()` services a
  remote stall IPI, `!lock()` is false and the body is skipped, while the remote gate holder observes the
  `FAULT_IP` write right after the stall acknowledgement (`fl4-kernel/src/entry.rs:856`,
  `fl4-kernel-aarch64/src/entry.rs:73–90`). Nor is it a `SerialHw.HwWr` (that needs a word no core owns;
  `ct.FAULT_IP` is `.core c`-owned). It is covered by this premise: `settle_resume_point` runs strictly before
  `lock()` services any remote stall IPI and only reads and writes the `.core c`-owned `NEXT_IP` / `FAULT_IP` of
  core `c`'s current thread, which no other local path reaches and no concurrent gate holder reaches until core
  `c` acknowledges a `remote_tcb_stall` inside `lock()`; so it is sequenced at the tail of core `c`'s preceding
  local entry, before the stall acknowledgement.

## What is proved here

* `Rel ι s` (below): the gate word is the model's gate; `take` is the `closed := 1` store (`close1`), or, with
  `closed = 2` inherited from the predecessor's release, the `serving` acquire (`turn`); each flag load that finds
  a core clear is `scan d`, the fence is the holder's own `scan c`, the `closed := 2` store is `drain`; the release's
  `closed := 0` store (no successor queued) or `serving` store (one queued, gate kept closed) is `serial`; the
  local path's active store is `arm`, its SeqCst load `enter` / `back`, its first unlock store (or, holding none,
  the clearing store) `leave`. Locks: `lk o = some d ↔ o` is one of the objects `d`'s path took; a lock attempt on
  an object the path already took is a stutter (`dedup`), one on an object whose lock word the path holds by a hash
  collision is a successful `lock`, and a collision with another core's word or `MAX_HELD` overflow is `lock false`
  (gen 2). Between the body and the release's decisive store the model's memory is the memory before the body
  (`IPc.pend`).
* **`impl_sim_gate`**: every step of the gate protocol, of the local path's data accesses and of its end
  (`IStepG`) is matched by zero or one `StepR` step keeping `Rel` (gen 3: outside a pending body the model's ghost
  maps are the runtime's, `Rel.gh`; the release's `serial` installs the maps the body left). The lock attempts (`IStepL`), the whole
  `impl_sim` and `impl_exec` are in `GateLock.lean` (gen 2).
* `rel_init`: `Rel` holds at the start (`SerialGate::new`, `lib.rs:95–104`).

## Gate gen 4: hardware writes

`IStepHw ι a x ι'`: the guest of a running VCPU (or the MMU) writes the kernel word `a := x`; only the memory
changes (which words it may write is the instance's premise: `GateExecA.IHwPA`, `HwStepPA`'s [P]). `Rel Q ι s` now
carries the hardware writes `Q` (`HwQ`: each with the memory it was made at) deferred since a pending serial body:
`memP` says the runtime's memory is the body's result `mb` after them (`HwChain mb Q ι.mem`), `qE` that `Q` is empty
with no body pending. With no body pending a hardware write is the model's (`Rel.hwFree`, to `hwCfg`); with one
pending it is deferred (`Rel.hwDefer`). At the release's decisive store (`IDec`) `impl_sim_gate` gives the model's
`serial` to the memory `hqBase Q ι.mem` the body left, after which the model replays `Q` (`hwRun`) and `Rel []`
holds; every other step keeps `Q`. Changed statements: `Rel` (the parameter `Q`, `memP`, `qE`), `Rel.upd` (to any
`Q'`, the new `hqE`), `impl_sim_gate` (the decisive store's replay disjunct), `rel_init` (`Rel []`).
-/
import Fl4P2Base.SerialW
import Fl4P2Base.SerialSafe
import Fl4P2Base.SerialHw

namespace Fl4Proofs.P2.GateImpl

open Fl4Proofs.P2.Serial

noncomputable section

variable {A V C L E : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L] [DecidableEq E]

/-! ## The glue programs the runtime runs -/

/-- `with_locks` (`crates/fl4-sync/src/lib.rs:851–863`) as the program it runs: lock each object of the list once
(`lock_object`, `lib.rs:855`), skipping null ones (`o != 0`, here `isNull`) and ones already in `locked`
(`lib.rs:854`), attempting none after the first failure (`ok`); then `f` on the locked list if all were taken
(`lib.rs:860`), else `dflt` (`R::default()`). Its `unlock_held` (`lib.rs:861`) is the local path's end
(`IStepG.unlk1` / `unlk`). -/
def withLocksP (isNull : L → Bool) (f : List (L × ℕ) → Prog A V L) (dflt : Prog A V L) :
    List (L × ℕ) → List (L × ℕ) → Bool → Prog A V L
  | [], locked, ok => if ok = true then f locked else dflt
  | (o, b) :: r, locked, ok =>
      if ok = true ∧ isNull o = false ∧ o ∉ locked.map Prod.fst then
        .lock o fun ok' => withLocksP isNull f dflt r (locked ++ [(o, b)]) ok'
      else withLocksP isNull f dflt r locked ok

/-- The loop of `lookup_slot_locked` (`lib.rs:613–627`), at most `n` levels: `cspace_step` (`cstep`, line 614; the
`cptr` is closed over), lock the slot (line 615, `None` if taken), read its cap (`readCap`, line 618), and go on
while it is a CNode with bits left (lines 619–623), else return the slot (line 624). -/
def lookupLoopP {K : Type} (cstep : K → ℕ → Option (L × ℕ))
    (readCap : L → (K → Prog A V L) → Prog A V L) (isCNode : K → Bool)
    (k : Option L → Prog A V L) : ℕ → K → ℕ → Prog A V L
  | 0, _, _ => k none
  | n + 1, cap, bits =>
    match cstep cap bits with
    | none => k none
    | some (slot, rest) =>
      .lock slot fun ok =>
        if ok = true then
          readCap slot fun nx =>
            if isCNode nx = true ∧ rest ≠ 0 then lookupLoopP cstep readCap isCNode k n nx rest
            else k (some slot)
        else k none

/-- `lookup_slot_locked` (`lib.rs:603–628`): read the CTable cap of the thread (`root`, line 611, a gate-owned
slot), then `lookupLoopP` for `maxHeld` levels (`lock::MAX_HELD`, line 613) from `wordBits` (line 612). -/
def lookupSlotLockedP {K : Type} (cstep : K → ℕ → Option (L × ℕ))
    (readCap : L → (K → Prog A V L) → Prog A V L) (isCNode : K → Bool) (root : L)
    (maxHeld wordBits : ℕ) (k : Option L → Prog A V L) : Prog A V L :=
  readCap root fun cap => lookupLoopP cstep readCap isCNode k maxHeld cap wordBits

/-! ## Configurations and steps -/

/-- Where a core is in the runtime. Ghost parts: the programs `q0`/`q`/`p` (the entry's), the objects taken `T`,
the words written `W`, the ticket `t` and the memory `m0` before the serial body. -/
inductive IPc (A V C L E : Type) where
  /-- In no entry (or spinning in `local_entry`'s wait loop, `lib.rs:541–553`). -/
  | idle
  /-- `try_enter_local`: loaded `closed = 0` (`lib.rs:119`), the active store next. -/
  | la (q : Prog A V L)
  /-- `try_enter_local`: stored `active := 1` (`lib.rs:125`), the SeqCst load of `closed` next. -/
  | lb (q : Prog A V L)
  /-- `try_enter_local`: loaded `closed ≠ 0` (`lib.rs:126`), the clearing store next (`lib.rs:129`). -/
  | lc
  /-- Running the local path (`lib.rs:554`): `q` left of `q0`, objects taken `T`, words written `W`, lock words
  held `hs` (`lock::Held`, most recent first). -/
  | loc (q0 q : Prog A V L) (T : Set L) (W : Set A) (hs : List E)
  /-- `try_lock_object` of `o` (continuation `k`): loaded the lock word 0 (`lock.rs:71`), the CAS next. -/
  | cas (q0 : Prog A V L) (o : L) (k : Bool → Prog A V L) (T : Set L) (W : Set A) (hs : List E)
  /-- `unlock_held` (`lock.rs:83–86`) after the first release: `hs` left, then `leave_local`. -/
  | fin (hs : List E)
  /-- `acquire`: ticket `t` (`lib.rs:144`), spinning on `serving` (`lib.rs:145–148`). -/
  | tk (p : Prog A V L) (t : ℕ)
  /-- `acquire`: `serving = t` seen, the load of `closed` next (`lib.rs:149`). -/
  | cl (p : Prog A V L) (t : ℕ)
  /-- `acquire`: `closed ≠ 2` loaded, the store `closed := 1` next (`lib.rs:150`). -/
  | st1 (p : Prog A V L) (t : ℕ)
  /-- `acquire`: `closed := 1` stored, the SeqCst fence next (`lib.rs:156`). -/
  | fen (p : Prog A V L) (t : ℕ)
  /-- `acquire`: scanning the flags (`lib.rs:157–179`), `pend` not yet seen clear. -/
  | scn (p : Prog A V L) (t : ℕ) (pend : Set C)
  /-- Holding the gate, the body next (`serial`, `lib.rs:1008`). -/
  | bd (p : Prog A V L) (t : ℕ)
  /-- `release`: body done from `m0`, the load of `serving` next (`lib.rs:190`). -/
  | rl (p : Prog A V L) (t : ℕ) (m0 : A → V)
  /-- `release`: `serving = s` loaded, the load of `next` next (`lib.rs:193`). -/
  | rn (p : Prog A V L) (m0 : A → V) (s : ℕ)
  /-- `release`: no successor queued, the store `closed := 0` next (`lib.rs:194`). -/
  | rc (p : Prog A V L) (m0 : A → V) (s : ℕ)
  /-- `release`: the store `serving := s + 1` next (`lib.rs:196`); `dn`: `closed := 0` was stored. -/
  | rs (p : Prog A V L) (m0 : A → V) (s : ℕ) (dn : Bool)

/-- The runtime's state (`SerialGate`, `lib.rs:77–92`; the lock table, `lock.rs:44`) and kernel memory. -/
structure ICfg (A V C L E : Type) where
  mem : A → V
  /-- `SerialGate::next` (ticket dispenser). -/
  next : ℕ
  /-- `Head::serving`. -/
  serving : ℕ
  /-- `Head::closed`: 0 `opn`, 1 `draining`, 2 `closed`. -/
  closed : Gate
  /-- `SerialGate::active`. -/
  active : C → Bool
  /-- `lock::TABLE`: `none` is 0, `some d` is 1 set by core `d` (ghost owner). -/
  tbl : E → Option C
  pc : C → IPc A V C L E
  /-- The cores the kernel runs (`set_cores`, `lib.rs:109–112`). -/
  run : Set C
  /-- Ghost (gate gen 3): the ownership map, value classes and class owners (`Serial.Cfg.own` / `cls` / `ko`), which
  only a serial body replaces (`IStepG.body`). They classify a speculative read as non-racy or racy (`IStepG.rds` /
  `rdsR`). -/
  gh : ((A → V) → A → Owner C L) × (A → V → V) × (A → ClsOwner C)

/-- The model's ghost maps, as a triple. -/
def ghOf (s : Cfg A V C L) : ((A → V) → A → Owner C L) × (A → V → V) × (A → ClsOwner C) := (s.own, s.cls, s.ko)

/-- One step of core `c` of the gate protocol, the local path's data accesses, and its end. `U`: the untracked words
(user memory for FL4, written by user threads beside the kernel). -/
inductive IStepG (U : A → Prop) (ι : ICfg A V C L E) (c : C) : ICfg A V C L E → Prop
  /-- `try_enter_local`'s first (acquire) load finds `closed ≠ 0` (`lib.rs:119–120`); the core spins on. -/
  | tryShut : ι.pc c = .idle → ι.closed ≠ .opn → IStepG U ι c ι
  /-- `try_enter_local`'s first load finds `closed = 0` (`lib.rs:119`); `q` is the local path's program. -/
  | tryOpen (q : Prog A V L) : ι.pc c = .idle → ι.closed = .opn →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.la q) }
  /-- `active[cpu] := 1`, SeqCst (`lib.rs:125`; **[P] MM-SB**). -/
  | arm {q : Prog A V L} : ι.pc c = .la q →
      IStepG U ι c { ι with active := Function.update ι.active c true,
                            pc := Function.update ι.pc c (.lb q) }
  /-- The SeqCst load of `closed` finds 0 (`lib.rs:126–127`; **[P] MM-SB**): the local path runs. -/
  | enter {q : Prog A V L} : ι.pc c = .lb q → ι.closed = .opn →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q q ∅ ∅ []) }
  /-- The SeqCst load of `closed` finds it non-zero (`lib.rs:126`; **[P] MM-SB**). -/
  | back {q : Prog A V L} : ι.pc c = .lb q → ι.closed ≠ .opn →
      IStepG U ι c { ι with pc := Function.update ι.pc c .lc }
  /-- `active[cpu] := 0`, release (`lib.rs:129–130`). -/
  | clear : ι.pc c = .lc →
      IStepG U ι c { ι with active := Function.update ι.active c false,
                            pc := Function.update ι.pc c .idle }
  /-- A read of a word the path holds or the gate owns (`PhysStore::read`; **[P] MM-DRF**). -/
  | rd {q0 : Prog A V L} {a : A} {k : V → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.rd a k) T W hs →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 (k (ι.mem a)) T W hs) }
  /-- A speculative read of a word the path holds or the gate owns, not untracked: the current value
  (**[P] MM-DRF**; gate gen 3). -/
  | rds {q0 : Prog A V L} {a : A} {k : V → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.rds a k) T W hs → PO c (· ∈ T) (ι.gh.1 ι.mem a) → ¬ U a →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 (k (ι.mem a)) T W hs) }
  /-- A speculative read of a racy word (one the path may not read, or untracked) whose value class neither the
  gate nor this core owns: any value (**[P] MM-RACY**; gate gen 3). -/
  | rdsR {q0 : Prog A V L} {a : A} {k : V → Prog A V L} {T : Set L} {W : Set A} {hs : List E} (v : V) :
      ι.pc c = .loc q0 (.rds a k) T W hs → (¬ PO c (· ∈ T) (ι.gh.1 ι.mem a) ∨ U a) → ι.gh.2.2 a ≠ .gate →
      ι.gh.2.2 a ≠ .core c →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 (k v) T W hs) }
  /-- A speculative read of a racy word whose value class the gate or this core owns: any value of the current
  value's class (**[P] MM-RACY**, and every write to the word in the epoch keeps its class: its class owners are the
  gate and this core; gate gen 4, the Architect's ruling of 19:58Z, gap 2). -/
  | rdsC {q0 : Prog A V L} {a : A} {k : V → Prog A V L} {T : Set L} {W : Set A} {hs : List E} (v : V) :
      ι.pc c = .loc q0 (.rds a k) T W hs → (¬ PO c (· ∈ T) (ι.gh.1 ι.mem a) ∨ U a) →
      (ι.gh.2.2 a = .gate ∨ ι.gh.2.2 a = .core c) → ι.gh.2.1 a v = ι.gh.2.1 a (ι.mem a) →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 (k v) T W hs) }
  /-- A class read (**[P] MM-DRF**: class words change only under the gate or on this core). -/
  | rdc {q0 : Prog A V L} {a : A} {K : V → V → Prop} {k : V → Prog A V L} {T : Set L} {W : Set A}
      {hs : List E} : ι.pc c = .loc q0 (.rdc a K k) T W hs →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 (k (ι.mem a)) T W hs) }
  /-- A write (`PhysStore::write`; **[P] MM-DRF**). -/
  | wr {q0 : Prog A V L} {a : A} {v : V} {k : Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.wr a v k) T W hs →
      IStepG U ι c { ι with mem := Function.update ι.mem a v,
                            pc := Function.update ι.pc c (.loc q0 k T (insert a W) hs) }
  /-- The ghost marker where the glue hands over to the extracted body. -/
  | start {q0 : Prog A V L} {k : Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.start k) T W hs →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.loc q0 k T W hs) }
  /-- The path's program is done: `unlock_held` releases the most recent lock word, store-release
  (`lock.rs:84–85`, via `with_locks`, `lib.rs:861`). -/
  | unlk1 {q0 : Prog A V L} {T : Set L} {W : Set A} {e : E} {r : List E} :
      ι.pc c = .loc q0 .done T W (e :: r) →
      IStepG U ι c { ι with tbl := Function.update ι.tbl e none, pc := Function.update ι.pc c (.fin r) }
  /-- The path's program is done holding no lock word: `leave_local` (`lib.rs:136`, via `lib.rs:557`). -/
  | leave {q0 : Prog A V L} {T : Set L} {W : Set A} : ι.pc c = .loc q0 .done T W [] →
      IStepG U ι c { ι with active := Function.update ι.active c false,
                            pc := Function.update ι.pc c .idle }
  /-- `unlock_held`'s next release (`lock.rs:83–85`). -/
  | unlk {e : E} {r : List E} : ι.pc c = .fin (e :: r) →
      IStepG U ι c { ι with tbl := Function.update ι.tbl e none, pc := Function.update ι.pc c (.fin r) }
  /-- `leave_local` after the releases (`lib.rs:136`). -/
  | leaveF : ι.pc c = .fin [] →
      IStepG U ι c { ι with active := Function.update ι.active c false,
                            pc := Function.update ι.pc c .idle }
  /-- `acquire`: `ticket = next.fetch_add(1)` (`lib.rs:144`); `p` is everything the core does under the gate. -/
  | ticket (p : Prog A V L) : ι.pc c = .idle →
      IStepG U ι c { ι with next := ι.next + 1, pc := Function.update ι.pc c (.tk p ι.next) }
  /-- `acquire`: the acquire load of `serving` is not the ticket (`lib.rs:145–147`). -/
  | spin {p : Prog A V L} {t : ℕ} : ι.pc c = .tk p t → ι.serving ≠ t → IStepG U ι c ι
  /-- `acquire`: the acquire load of `serving` is the ticket (`lib.rs:145`). -/
  | turn {p : Prog A V L} {t : ℕ} : ι.pc c = .tk p t → ι.serving = t →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.cl p t) }
  /-- `acquire`: the relaxed load of `closed` finds 2 (`lib.rs:149`): exclusion inherited. -/
  | inherit {p : Prog A V L} {t : ℕ} : ι.pc c = .cl p t → ι.closed = .closed →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.bd p t) }
  /-- `acquire`: the relaxed load of `closed` does not find 2 (`lib.rs:149`). -/
  | ldOpen {p : Prog A V L} {t : ℕ} : ι.pc c = .cl p t → ι.closed ≠ .closed →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.st1 p t) }
  /-- `acquire`: `closed := 1`, SeqCst (`lib.rs:150`; **[P] MM-SB**). -/
  | close1 {p : Prog A V L} {t : ℕ} : ι.pc c = .st1 p t →
      IStepG U ι c { ι with closed := .draining, pc := Function.update ι.pc c (.fen p t) }
  /-- `acquire`: the SeqCst fence (`lib.rs:156`; **[P] MM-SB**), then the scan of cores `0..cores` but this one
  (`lib.rs:157–167`). -/
  | fence {p : Prog A V L} {t : ℕ} : ι.pc c = .fen p t →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.scn p t (ι.run \ {c})) }
  /-- `acquire`: a relaxed load of `d`'s flag finds it set (`lib.rs:164–165`, `175`; **[P] MM-SB**). -/
  | scanBusy {p : Prog A V L} {t : ℕ} {pend : Set C} (d : C) : ι.pc c = .scn p t pend → d ∈ pend →
      ι.active d = true → IStepG U ι c ι
  /-- `acquire`: a relaxed load of `d`'s flag finds it clear (`lib.rs:164`, `175–176`; **[P] MM-SB**). -/
  | scanClr {p : Prog A V L} {t : ℕ} {pend : Set C} (d : C) : ι.pc c = .scn p t pend → d ∈ pend →
      ι.active d = false →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.scn p t (pend \ {d})) }
  /-- `acquire`: every flag seen clear; the acquire fence (`lib.rs:182`; **[P] MM-DRF**) and `closed := 2`
  (`lib.rs:183`). -/
  | close2 {p : Prog A V L} {t : ℕ} {pend : Set C} : ι.pc c = .scn p t pend → pend = ∅ →
      IStepG U ι c { ι with closed := .closed, pc := Function.update ι.pc c (.bd p t) }
  /-- The serial body, alone (`lib.rs:1008`; **[P] IPI**, **[P] MM-DRF**); it installs the ghost maps `g'` it leaves
  (retype, delete, migration and binding change them). -/
  | body {p : Prog A V L} {t : ℕ} (m' : A → V) (g' : ((A → V) → A → Owner C L) × (A → V → V) × (A → ClsOwner C)) :
      ι.pc c = .bd p t → Run p ι.mem m' →
      IStepG U ι c { ι with mem := m', gh := g', pc := Function.update ι.pc c (.rl p t ι.mem) }
  /-- `release`: the relaxed load of `serving` (`lib.rs:190`). -/
  | ldServing {p : Prog A V L} {t : ℕ} {m0 : A → V} : ι.pc c = .rl p t m0 →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.rn p m0 ι.serving) }
  /-- `release`: the relaxed load of `next` finds no successor (`lib.rs:193`). -/
  | ldNextEq {p : Prog A V L} {m0 : A → V} {s : ℕ} : ι.pc c = .rn p m0 s → ι.next = s + 1 →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.rc p m0 s) }
  /-- `release`: the relaxed load of `next` finds a successor queued (`lib.rs:193`): the gate stays closed. -/
  | ldNextNe {p : Prog A V L} {m0 : A → V} {s : ℕ} : ι.pc c = .rn p m0 s → ι.next ≠ s + 1 →
      IStepG U ι c { ι with pc := Function.update ι.pc c (.rs p m0 s false) }
  /-- `release`: `closed := 0`, release (`lib.rs:194`). -/
  | open0 {p : Prog A V L} {m0 : A → V} {s : ℕ} : ι.pc c = .rc p m0 s →
      IStepG U ι c { ι with closed := .opn, pc := Function.update ι.pc c (.rs p m0 s true) }
  /-- `release`: `serving := s + 1`, release (`lib.rs:196`). -/
  | serve {p : Prog A V L} {m0 : A → V} {s : ℕ} {dn : Bool} : ι.pc c = .rs p m0 s dn →
      IStepG U ι c { ι with serving := s + 1, pc := Function.update ι.pc c .idle }

/-- One step of `try_lock_object` (`crates/fl4-store/src/lock.rs:61–79`) on the local path's next lock attempt,
for the hash `idx` (`index`, `lock.rs:50–57`) and `maxHeld` (`MAX_HELD`, `lock.rs:89`). -/
inductive IStepL (idx : L → E) (maxHeld : ℕ) (ι : ICfg A V C L E) (c : C) : ICfg A V C L E → Prop
  /-- The word is already this path's (`lock.rs:67–69`). -/
  | held {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.lock o k) T W hs → idx o ∈ hs →
      IStepL idx maxHeld ι c { ι with pc := Function.update ι.pc c (.loc q0 (k true) (insert o T) W hs) }
  /-- `held.n == MAX_HELD` (`lock.rs:70`). -/
  | full {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.lock o k) T W hs → idx o ∉ hs → hs.length = maxHeld →
      IStepL idx maxHeld ι c { ι with pc := Function.update ι.pc c (.loc q0 (k false) T W hs) }
  /-- The relaxed load of the word finds it set (`lock.rs:71`). -/
  | busy {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.lock o k) T W hs → idx o ∉ hs → hs.length ≠ maxHeld → ι.tbl (idx o) ≠ none →
      IStepL idx maxHeld ι c { ι with pc := Function.update ι.pc c (.loc q0 (k false) T W hs) }
  /-- The relaxed load of the word finds it clear (`lock.rs:71`): the CAS next. -/
  | free {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .loc q0 (.lock o k) T W hs → idx o ∉ hs → hs.length ≠ maxHeld → ι.tbl (idx o) = none →
      IStepL idx maxHeld ι c { ι with pc := Function.update ι.pc c (.cas q0 o k T W hs) }
  /-- The CAS 0 → 1 (acquire) succeeds (`lock.rs:72`, `76–78`). -/
  | casOk {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .cas q0 o k T W hs → ι.tbl (idx o) = none →
      IStepL idx maxHeld ι c { ι with tbl := Function.update ι.tbl (idx o) (some c),
                                      pc := Function.update ι.pc c (.loc q0 (k true) (insert o T) W (idx o :: hs)) }
  /-- The CAS fails (`lock.rs:72–74`). -/
  | casFail {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A} {hs : List E} :
      ι.pc c = .cas q0 o k T W hs → ι.tbl (idx o) ≠ none →
      IStepL idx maxHeld ι c { ι with pc := Function.update ι.pc c (.loc q0 (k false) T W hs) }

/-- A step of the runtime: by a core the kernel runs, of the gate protocol or of a lock attempt. -/
def IStep (U : A → Prop) (idx : L → E) (maxHeld : ℕ) (ι : ICfg A V C L E) (c : C) (ι' : ICfg A V C L E) :
    Prop :=
  c ∈ ι.run ∧ (IStepG U ι c ι' ∨ IStepL idx maxHeld ι c ι')

/-- The runtime at boot (`SerialGate::new`, `lib.rs:95–104`; `TABLE`, `lock.rs:44`): no ticket out, the gate open,
every core idle with its flag clear. -/
structure IInit (ι : ICfg A V C L E) : Prop where
  sv : ι.serving = ι.next
  opn : ι.closed = .opn
  idle : ∀ d, ι.pc d = .idle
  act : ∀ d, ι.active d = false

/-- **A hardware write** of `a := x` (gate gen 4, the Architect's ruling of 19:58Z, gap 1): the guest of a running
VCPU, or the MMU, writes a kernel word beside the cores (`SerialHw.HwWr`'s runtime side). Only the memory changes;
which words it may write is the instance's premise (for AArch64 `GateExecA.IHwPA`, `HwStepPA`'s [P]). -/
def IStepHw (ι : ICfg A V C L E) (a : A) (x : V) (ι' : ICfg A V C L E) : Prop :=
  ι' = { ι with mem := Function.update ι.mem a x }

/-! ## The refinement relation -/

/-- A lock attempt on an object the path already took is no attempt in the model (the glue model does not re-issue
it, as `held.e.contains(e)` succeeds at once, `lock.rs:67–69`). -/
def dedup : Set L → Prog A V L → Prog A V L
  | _, .done => .done
  | T, .rd a k => .rd a fun v => dedup T (k v)
  | T, .wr a v k => .wr a v (dedup T k)
  | T, .lock l k => @ite _ (l ∈ T) (Classical.propDecidable _) (dedup T (k true))
      (.lock l fun b => dedup (if b = true then insert l T else T) (k b))
  | T, .rds a k => .rds a fun v => dedup T (k v)
  | T, .start k => .start (dedup T k)
  | T, .rdc a K k => .rdc a K fun v => dedup T (k v)

namespace IPc

/-- Running a local path (the model's `.loc`). -/
def isLoc : IPc A V C L E → Prop
  | .loc .. | .cas .. => True
  | .idle | .la _ | .lb _ | .lc | .fin _ | .tk .. | .cl .. | .st1 .. | .fen .. | .scn .. | .bd .. | .rl ..
  | .rn .. | .rc .. | .rs .. => False

/-- The value of the core's active flag. -/
def actv : IPc A V C L E → Bool
  | .lb _ | .lc | .loc .. | .cas .. | .fin _ => true
  | .idle | .la _ | .tk .. | .cl .. | .st1 .. | .fen .. | .scn .. | .bd .. | .rl .. | .rn .. | .rc .. | .rs .. =>
      false

/-- The core's ticket (ghost; in the release phases, the `serving` it loaded). -/
def tick : IPc A V C L E → Option ℕ
  | .tk _ t | .cl _ t | .st1 _ t | .fen _ t | .scn _ t _ | .bd _ t | .rl _ t _ => some t
  | .rn _ _ s | .rc _ _ s | .rs _ _ s _ => some s
  | .idle | .la _ | .lb _ | .lc | .loc .. | .cas .. | .fin _ => none

/-- Its ticket is being served. -/
def atSv : IPc A V C L E → Prop
  | .cl .. | .st1 .. | .fen .. | .scn .. | .bd .. | .rl .. | .rn .. | .rc .. | .rs .. => True
  | .idle | .la _ | .lb _ | .lc | .loc .. | .cas .. | .fin _ | .tk .. => False

/-- It is the model's gate holder, for the gate word `g`. -/
def holds (g : Gate) : IPc A V C L E → Prop
  | .cl _ _ => g = .closed
  | .fen .. | .scn .. | .bd .. | .rl .. | .rn .. | .rc .. => True
  | .rs _ _ _ dn => dn = false
  | .idle | .la _ | .lb _ | .lc | .loc .. | .cas .. | .fin _ | .tk .. | .st1 .. => False

/-- What the gate word is while the core is in this phase. -/
def gOK : IPc A V C L E → Gate → Prop
  | .st1 .., g => g ≠ .closed
  | .fen .., g | .scn .., g => g = .draining
  | .bd .., g | .rl .., g | .rn .., g | .rc .., g => g = .closed
  | .rs _ _ _ dn, g => dn = false → g = .closed
  | .idle, _ | .la _, _ | .lb _, _ | .lc, _ | .loc .., _ | .cas .., _ | .fin _, _ | .tk .., _ | .cl .., _ => True

/-- A serial body done but not yet released in the model: its program and the memory before it. -/
def pend : IPc A V C L E → Option (Prog A V L × (A → V))
  | .rl p _ m0 | .rn p m0 _ | .rc p m0 _ => some (p, m0)
  | .rs p m0 _ dn => if dn = true then none else some (p, m0)
  | .idle | .la _ | .lb _ | .lc | .loc .. | .cas .. | .fin _ | .tk .. | .cl .. | .st1 .. | .fen .. | .scn ..
  | .bd .. => none

/-- The objects the local path took. -/
def taken : IPc A V C L E → Set L
  | .loc _ _ T _ _ | .cas _ _ _ T _ _ => T
  | .idle | .la _ | .lb _ | .lc | .fin _ | .tk .. | .cl .. | .st1 .. | .fen .. | .scn .. | .bd .. | .rl ..
  | .rn .. | .rc .. | .rs .. => ∅

end IPc

/-- The model's phase of a core, for the gate word `g`. -/
def phOf (g : Gate) : IPc A V C L E → Phase A V L
  | .lb q => .arm (dedup ∅ q)
  | .loc q0 q T W _ => .loc (dedup ∅ q0) (dedup T q) W
  | .cas q0 o k T W _ => .loc (dedup ∅ q0) (dedup T (.lock o k)) W
  | .cl p _ => if g = .closed then .ser p else .idle
  | .fen p _ | .scn p _ _ | .bd p _ | .rl p _ _ | .rn p _ _ | .rc p _ _ => .ser p
  | .rs p _ _ dn => if dn = true then .idle else .ser p
  | .idle | .la _ | .lc | .fin _ | .tk .. | .st1 .. => .idle

/-! ## Deferred hardware writes (gate gen 4) -/

/-- Hardware writes deferred while a serial body is pending release: each with the memory it was made at, its word,
its value and the lock owning the word. -/
abbrev HwQ (A V L : Type) := List ((A → V) × A × V × L)

/-- `m'` is `m` after the writes of `q`, each made at the memory it records. -/
inductive HwChain : (A → V) → HwQ A V L → (A → V) → Prop
  | nil (m : A → V) : HwChain m [] m
  | cons {m m' : A → V} {a : A} {x : V} {l : L} {r : HwQ A V L} :
      HwChain (Function.update m a x) r m' → HwChain m ((m, a, x, l) :: r) m'

/-- The memory before the writes of `q` (the first one's), or `m` if there are none. -/
def hqBase : HwQ A V L → (A → V) → (A → V)
  | [], m => m
  | (m0, _) :: _, _ => m0

/-- The model replaying the hardware writes `q` (`SerialHw.hwCfg` for each, in order). -/
def hwRun : Cfg A V C L → HwQ A V L → Cfg A V C L
  | s, [] => s
  | s, (_, a, x, _) :: r => hwRun (hwCfg s a x) r

/-- **The refinement relation** between the runtime and the model (see the module docstring), with the hardware
writes `Q` deferred since the pending serial body (gate gen 4). The first nine fields are the runtime's own
invariants (flags, the Dekker exclusion, the gate word per phase, tickets); the rest map it to the model. -/
structure Rel (Q : HwQ A V L) (ι : ICfg A V C L E) (s : Cfg A V C L) : Prop where
  runI : ∀ d, d ∉ ι.run → ι.pc d = .idle
  act : ∀ d, ι.active d = (ι.pc d).actv
  /-- With `closed = 2` no local path runs. -/
  clo : ι.closed = .closed → ∀ d, ¬ (ι.pc d).isLoc
  /-- A core the holder has seen clear runs no local path (the Dekker handshake). -/
  drn : ∀ c p t pend, ι.pc c = .scn p t pend → ∀ d ∈ ι.run, d ≠ c → d ∉ pend → ¬ (ι.pc d).isLoc
  gph : ∀ d, (ι.pc d).gOK ι.closed
  tlt : ∀ d t, (ι.pc d).tick = some t → t < ι.next
  tdis : ∀ d e t, (ι.pc d).tick = some t → (ι.pc e).tick = some t → d = e
  tsv : ∀ d t, (ι.pc d).tick = some t → (ι.pc d).atSv → t = ι.serving
  gate : s.gate = ι.closed
  hold : ∀ d, s.holder = some d ↔ (ι.pc d).holds ι.closed
  ph : ∀ d, s.ph d = phOf ι.closed (ι.pc d)
  seen : ∀ c p t pend, ι.pc c = .scn p t pend →
    c ∈ s.seen ∧ ∀ d ∈ ι.run, d ≠ c → d ∉ pend → d ∈ s.seen
  lk : ∀ o d, s.lk o = some d ↔ o ∈ (ι.pc d).taken
  /-- Between the body and the release's decisive store, the model is still before the body; the runtime's memory is
  the body's `mb` after the deferred hardware writes `Q` (gate gen 4). -/
  memP : ∀ d p m0, (ι.pc d).pend = some (p, m0) → s.mem = m0 ∧ ∃ mb, Run p m0 mb ∧ HwChain mb Q ι.mem
  memE : (∀ d, (ι.pc d).pend = none) → s.mem = ι.mem
  /-- Gate gen 3: outside a pending body the model's ghost maps are the runtime's. -/
  gh : (∀ d, (ι.pc d).pend = none) → ghOf s = ι.gh
  /-- Gate gen 4: hardware writes are deferred only while a serial body is pending. -/
  qE : (∀ d, (ι.pc d).pend = none) → Q = []

/-! ## Facts about the phases -/

namespace IPc

variable {X : IPc A V C L E}

theorem atSv_tick (h : X.atSv) : ∃ t, X.tick = some t := by
  cases X <;> simp_all [atSv, tick]

theorem holds_atSv {g : Gate} (h : X.holds g) : X.atSv := by
  cases X <;> simp_all [holds, atSv]

theorem gOK_triv {g : Gate} (h : ¬ X.atSv) : X.gOK g := by
  cases X <;> simp_all [gOK, atSv]

theorem pend_atSv {pm : Prog A V L × (A → V)} (h : X.pend = some pm) : X.atSv := by
  cases X <;> simp_all [pend, atSv]

theorem pend_gOK {pm : Prog A V L × (A → V)} {g : Gate} (h : X.pend = some pm) (hg : X.gOK g) :
    g = .closed := by
  cases X <;> (try cases ‹Bool›) <;> simp_all [pend, gOK]

theorem isLoc_actv (h : X.isLoc) : X.actv = true := by
  cases X <;> simp_all [isLoc, actv]

theorem isLoc_natSv (h : X.isLoc) : ¬ X.atSv := by
  cases X <;> simp_all [isLoc, atSv]

theorem isLoc_tick (h : X.isLoc) : X.tick = none := by
  cases X <;> simp_all [isLoc, tick]

theorem isLoc_pend (h : X.isLoc) : X.pend = none := by
  cases X <;> simp_all [isLoc, pend]

theorem isLoc_nscn (h : X.isLoc) (p : Prog A V L) (t : ℕ) (pend : Set C) : X ≠ .scn p t pend := by
  rintro rfl; exact h

end IPc

open IPc

theorem phOf_indep {X : IPc A V C L E} {g g' : Gate} (h : ¬ X.atSv) : phOf g X = phOf g' X := by
  cases X <;> simp_all [atSv, phOf]

/-- A core whose flag is clear is neither arming nor in a local path, in the model. -/
theorem nActive {X : IPc A V C L E} {g : Gate} (h : X.actv = false) : ¬ (phOf g X).Active := by
  cases X <;> simp [actv] at h <;> simp only [phOf] <;> (try split) <;> exact fun h => h

theorem gate_take {g : Gate} (h : g ≠ .closed) : (if g = .opn then Gate.draining else g) = .draining := by
  cases g <;> simp_all

theorem release_ne (lk : L → Option C) (c : C) (o : L) : release lk c o ≠ some c := by
  show (if lk o = some c then none else lk o) ≠ some c
  by_cases h : lk o = some c
  · rw [if_pos h]; exact fun h' => by cases h'
  · rw [if_neg h]; exact h

theorem release_other {lk : L → Option C} {c d : C} {o : L} (hd : d ≠ c) :
    release lk c o = some d ↔ lk o = some d := by
  show (if lk o = some c then none else lk o) = some d ↔ lk o = some d
  by_cases h : lk o = some c
  · rw [if_pos h, h]
    exact ⟨fun h' => (by cases h'), fun h' => absurd (Option.some.inj h') (Ne.symm hd)⟩
  · rw [if_neg h]

/-- Closes a side condition about fixed phases. -/
local macro "gtriv" : tactic => `(tactic| first
  | rfl
  | exact Iff.rfl
  | (intro _ _ _ h; cases h; done)
  | (simp [IPc.isLoc, IPc.gOK, IPc.tick, IPc.atSv, IPc.holds, IPc.taken, IPc.pend, IPc.actv, phOf]; done))

/-! ## Consequences of `Rel` -/

section rel

variable {ι ι' : ICfg A V C L E} {s s' : Cfg A V C L} {c : C} {X Y : IPc A V C L E} {Q Q' : HwQ A V L}

/-- At most one core's ticket is being served. -/
theorem Rel.uniq (R : Rel Q ι s) {a b : C} (ha : (ι.pc a).atSv) (hb : (ι.pc b).atSv) : a = b := by
  obtain ⟨ta, hta⟩ := atSv_tick ha
  obtain ⟨tb, htb⟩ := atSv_tick hb
  have e1 := R.tsv a ta hta ha
  have e2 := R.tsv b tb htb hb
  subst e1; subst e2
  exact R.tdis a b _ hta htb

theorem Rel.tick_serving (R : Rel Q ι s) (hs : (ι.pc c).atSv) : (ι.pc c).tick = some ι.serving := by
  obtain ⟨t, ht⟩ := atSv_tick hs
  rw [ht, R.tsv c t ht hs]

theorem Rel.holder_none (R : Rel Q ι s) (ht : (ι.pc c).tick = some ι.serving)
    (hnh : ¬ (ι.pc c).holds ι.closed) : s.holder = none := by
  cases hh : s.holder with
  | none => rfl
  | some d =>
    have hd := (R.hold d).mp hh
    have e := R.tdis d c ι.serving (R.tick_serving (holds_atSv hd)) ht
    subst e; exact absurd hd hnh

theorem Rel.scn_draining (R : Rel Q ι s) {e : C} {p : Prog A V L} {t : ℕ} {pend : Set C}
    (he : ι.pc e = .scn p t pend) : ι.closed = .draining := by
  have := R.gph e; rw [he] at this; exact this

/-- While a local path runs, no serial body is pending. -/
theorem Rel.nopend (R : Rel Q ι s) (hX : (ι.pc c).isLoc) (d : C) : (ι.pc d).pend = none := by
  cases h : (ι.pc d).pend with
  | none => rfl
  | some pm => exact absurd hX (R.clo (pend_gOK h (R.gph d)) c)

theorem Rel.pendOnly (R : Rel Q ι s) (hcs : (ι.pc c).atSv) (d : C) (hd : d ≠ c) : (ι.pc d).pend = none := by
  cases h : (ι.pc d).pend with
  | none => rfl
  | some pm => exact absurd (R.uniq (pend_atSv h) hcs) hd

theorem Rel.allNone (R : Rel Q ι s) (hc : ι.pc c = X) (hX : X.atSv) (hXp : X.pend = none) (d : C) :
    (ι.pc d).pend = none := by
  by_cases hd : d = c
  · rw [hd, hc]; exact hXp
  · exact R.pendOnly (by rw [hc]; exact hX) d hd

theorem Rel.memP_same (R : Rel Q ι s) (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y)
    (hpd : Y.pend = X.pend) (hm : ι'.mem = ι.mem) (hs : s'.mem = s.mem) :
    ∀ d p m0, (ι'.pc d).pend = some (p, m0) → s'.mem = m0 ∧ ∃ mb, Run p m0 mb ∧ HwChain mb Q ι'.mem := by
  intro d p m0 h
  rw [hs, hm]
  rw [hpc] at h
  by_cases hd : d = c
  · subst hd; rw [Function.update_self, hpd, ← hc] at h; exact R.memP _ _ _ h
  · rw [Function.update_of_ne hd] at h; exact R.memP _ _ _ h

theorem Rel.memE_same (R : Rel Q ι s) (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y)
    (hpd : Y.pend = X.pend) (hm : ι'.mem = ι.mem) (hs : s'.mem = s.mem) :
    (∀ d, (ι'.pc d).pend = none) → s'.mem = ι'.mem := by
  intro h
  rw [hs, hm]
  apply R.memE
  intro d
  have h1 := h d
  rw [hpc] at h1
  by_cases hd : d = c
  · subst hd; rw [Function.update_self, hpd, ← hc] at h1; exact h1
  · rw [Function.update_of_ne hd] at h1; exact h1

/-- With no body pending after a step of `c` that keeps `c`'s pending body, none was pending before. -/
theorem pendNone_prev (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y) (hpd : Y.pend = X.pend)
    (h : ∀ d, (ι'.pc d).pend = none) (d : C) : (ι.pc d).pend = none := by
  have h1 := h d
  rw [hpc] at h1
  by_cases hd : d = c
  · subst hd; rw [Function.update_self, hpd, ← hc] at h1; exact h1
  · rw [Function.update_of_ne hd] at h1; exact h1

theorem Rel.ghE_same (R : Rel Q ι s) (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y)
    (hpd : Y.pend = X.pend) (hg : ι'.gh = ι.gh) (hs : ghOf s' = ghOf s) :
    (∀ d, (ι'.pc d).pend = none) → ghOf s' = ι'.gh := fun h => by
  rw [hs, hg]; exact R.gh (pendNone_prev hc hpc hpd h)

theorem Rel.qE_same (R : Rel Q ι s) (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y)
    (hpd : Y.pend = X.pend) : (∀ d, (ι'.pc d).pend = none) → Q = [] := fun h =>
  R.qE (pendNone_prev hc hpc hpd h)

theorem Rel.hYt_of (R : Rel Q ι s) (hc : ι.pc c = X) (htk : Y.tick = X.tick) (hsvY : Y.atSv → X.atSv)
    (hnx : ι.next ≤ ι'.next) (hsv : ι'.serving = ι.serving) :
    ∀ t, Y.tick = some t →
      t < ι'.next ∧ (∀ d, d ≠ c → (ι.pc d).tick ≠ some t) ∧ (Y.atSv → t = ι'.serving) := by
  intro t h
  have h1 : (ι.pc c).tick = some t := by rw [hc, ← htk]; exact h
  exact ⟨lt_of_lt_of_le (R.tlt c t h1) hnx, fun d hd hd' => hd (R.tdis d c t hd' h1),
    fun ha => by rw [hsv]; exact R.tsv c t h1 (by rw [hc]; exact hsvY ha)⟩

/-- **The frame lemma**: a step of core `c` from phase `X` to `Y` keeps `Rel`, given what it does to `c` and to
the global words; the other cores' fields follow from `Rel` itself (a change of the gate word or of `serving` is
made only by the core being served, so no other core's phase depends on it). -/
theorem Rel.upd {Z : Phase A V L}
    (R : Rel Q ι s) (hc : ι.pc c = X) (hcr : c ∈ ι.run)
    (hpc : ι'.pc = Function.update ι.pc c Y) (hrn : ι'.run = ι.run)
    (hA : ∀ d, d ≠ c → ι'.active d = ι.active d) (hAc : ι'.active c = Y.actv)
    (hG : ι'.closed ≠ ι.closed → X.atSv)
    (hclo : ι'.closed = .closed → (∀ d, d ≠ c → ¬ (ι.pc d).isLoc) ∧ ¬ Y.isLoc)
    (hdrnY : ∀ e p t pend, e ≠ c → ι.pc e = .scn p t pend → c ∉ pend → ¬ Y.isLoc)
    (hdrnc : ∀ p t pend, Y = .scn p t pend → ∀ d ∈ ι.run, d ≠ c → d ∉ pend → ¬ (ι.pc d).isLoc)
    (hgY : Y.gOK ι'.closed)
    (hnx : ι.next ≤ ι'.next) (hsv : ι'.serving ≠ ι.serving → X.atSv)
    (hYt : ∀ t, Y.tick = some t →
      t < ι'.next ∧ (∀ d, d ≠ c → (ι.pc d).tick ≠ some t) ∧ (Y.atSv → t = ι'.serving))
    (hgate : s'.gate = ι'.closed)
    (hH : s'.holder = some c ↔ Y.holds ι'.closed)
    (hHo : ∀ d, d ≠ c → (s'.holder = some d ↔ s.holder = some d))
    (hPf : s'.ph = Function.update s.ph c Z) (hZ : Z = phOf ι'.closed Y)
    (hSo : ∀ e p t pend, e ≠ c → ι.pc e = .scn p t pend → s.seen ⊆ s'.seen)
    (hSc : ∀ p t pend, Y = .scn p t pend →
      c ∈ s'.seen ∧ ∀ d ∈ ι.run, d ≠ c → d ∉ pend → d ∈ s'.seen)
    (hL : ∀ o, s'.lk o = some c ↔ o ∈ Y.taken)
    (hLo : ∀ o d, d ≠ c → (s'.lk o = some d ↔ s.lk o = some d))
    (hmP : ∀ d p m0, (ι'.pc d).pend = some (p, m0) → s'.mem = m0 ∧ ∃ mb, Run p m0 mb ∧ HwChain mb Q' ι'.mem)
    (hmE : (∀ d, (ι'.pc d).pend = none) → s'.mem = ι'.mem)
    (hgE : (∀ d, (ι'.pc d).pend = none) → ghOf s' = ι'.gh)
    (hqE : (∀ d, (ι'.pc d).pend = none) → Q' = []) :
    Rel Q' ι' s' := by
  have hne : ∀ d, d ≠ c → ι'.pc d = ι.pc d := fun d hd => by rw [hpc, Function.update_of_ne hd]
  have hcY : ι'.pc c = Y := by rw [hpc, Function.update_self]
  have hoth : ∀ d, d ≠ c → ι'.closed ≠ ι.closed → ¬ (ι.pc d).atSv :=
    fun d hd hg hs => hd (R.uniq hs (by rw [hc]; exact hG hg))
  have hoth' : ∀ d, d ≠ c → ι'.serving ≠ ι.serving → ¬ (ι.pc d).atSv :=
    fun d hd hg hs => hd (R.uniq hs (by rw [hc]; exact hsv hg))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgate, ?_, ?_, ?_, ?_, hmP, hmE, hgE, hqE⟩
  · intro d hd
    have hdc : d ≠ c := fun h => hd (by rw [hrn, h]; exact hcr)
    rw [hne d hdc]; exact R.runI d (by rw [← hrn]; exact hd)
  · intro d
    by_cases hd : d = c
    · subst hd; rw [hAc, hcY]
    · rw [hA d hd, hne d hd]; exact R.act d
  · intro h d
    by_cases hd : d = c
    · subst hd; rw [hcY]; exact (hclo h).2
    · rw [hne d hd]; exact (hclo h).1 d hd
  · intro e p t pend he d hd hde hdp
    rw [hrn] at hd
    by_cases hec : e = c
    · subst hec
      rw [hcY] at he
      rw [hne d hde]; exact hdrnc p t pend he d hd hde hdp
    · rw [hne e hec] at he
      by_cases hdc : d = c
      · subst hdc; rw [hcY]; exact hdrnY e p t pend hec he hdp
      · rw [hne d hdc]; exact R.drn e p t pend he d hd hde hdp
  · intro d
    by_cases hd : d = c
    · subst hd; rw [hcY]; exact hgY
    · rw [hne d hd]
      by_cases hg : ι'.closed = ι.closed
      · rw [hg]; exact R.gph d
      · exact gOK_triv (hoth d hd hg)
  · intro d t h
    by_cases hd : d = c
    · subst hd; rw [hcY] at h; exact (hYt t h).1
    · rw [hne d hd] at h; exact lt_of_lt_of_le (R.tlt d t h) hnx
  · intro d e t hd he
    by_cases hdc : d = c <;> by_cases hec : e = c
    · rw [hdc, hec]
    · subst hdc; rw [hcY] at hd; rw [hne e hec] at he; exact absurd he ((hYt t hd).2.1 e hec)
    · subst hec; rw [hcY] at he; rw [hne d hdc] at hd; exact absurd hd ((hYt t he).2.1 d hdc)
    · rw [hne d hdc] at hd; rw [hne e hec] at he; exact R.tdis d e t hd he
  · intro d t h hs
    by_cases hd : d = c
    · subst hd; rw [hcY] at h hs; exact (hYt t h).2.2 hs
    · rw [hne d hd] at h hs
      by_cases hsv' : ι'.serving = ι.serving
      · rw [hsv']; exact R.tsv d t h hs
      · exact absurd hs (hoth' d hd hsv')
  · intro d
    by_cases hd : d = c
    · subst hd; rw [hcY]; exact hH
    · rw [hHo d hd, R.hold d, hne d hd]
      by_cases hg : ι'.closed = ι.closed
      · simp only [hg]
      · exact ⟨fun h => absurd (holds_atSv h) (hoth d hd hg),
          fun h => absurd (holds_atSv h) (hoth d hd hg)⟩
  · intro d
    by_cases hd : d = c
    · subst hd; rw [hPf, Function.update_self, hcY]; exact hZ
    · rw [hPf, Function.update_of_ne hd, R.ph d, hne d hd]
      by_cases hg : ι'.closed = ι.closed
      · rw [hg]
      · exact phOf_indep (hoth d hd hg)
  · intro e p t pend he
    by_cases hec : e = c
    · subst hec; rw [hcY] at he; rw [hrn]; exact hSc p t pend he
    · rw [hne e hec] at he
      obtain ⟨h1, h2⟩ := R.seen e p t pend he
      have hsub := hSo e p t pend hec he
      exact ⟨hsub h1, fun d hd hde hdp => hsub (h2 d (by rw [← hrn]; exact hd) hde hdp)⟩
  · intro o d
    by_cases hd : d = c
    · subst hd; rw [hcY]; exact hL o
    · rw [hLo o d hd, R.lk o d, hne d hd]

/-- `Rel.upd` for a step the model does not see (a stutter): only `c`'s phase (and the flag it sets) changes, in a
way the model cannot tell apart. -/
theorem Rel.stut (R : Rel Q ι s) (hc : ι.pc c = X) (hcr : c ∈ ι.run)
    (hpc : ι'.pc = Function.update ι.pc c Y) (hrn : ι'.run = ι.run)
    (hAct : (ι'.active = ι.active ∧ Y.actv = X.actv) ∨ ι'.active = Function.update ι.active c Y.actv)
    (hG : ι'.closed = ι.closed) (hnx : ι'.next = ι.next) (hsv : ι'.serving = ι.serving)
    (hmem : ι'.mem = ι.mem) (hgh : ι'.gh = ι.gh)
    (hloc : Y.isLoc → X.isLoc) (hscn : ∀ p t pend, Y ≠ .scn p t pend)
    (hgO : X.gOK ι.closed → Y.gOK ι.closed)
    (htk : ∀ t, Y.tick = some t → X.tick = some t ∧ (Y.atSv → X.atSv))
    (hho : Y.holds ι.closed ↔ X.holds ι.closed) (hph : phOf ι.closed Y = phOf ι.closed X)
    (hlk : Y.taken = X.taken) (hpd : Y.pend = X.pend) : Rel Q ι' s := by
  have hA : ∀ d, d ≠ c → ι'.active d = ι.active d := by
    intro d hd
    rcases hAct with ⟨h1, _⟩ | h1
    · rw [h1]
    · rw [h1, Function.update_of_ne hd]
  have hAc : ι'.active c = Y.actv := by
    rcases hAct with ⟨h1, h2⟩ | h1
    · rw [h1, h2, R.act c, hc]
    · rw [h1, Function.update_self]
  have hXl : ¬ (ι.pc c).isLoc → ¬ Y.isLoc := fun h hy => h (by rw [hc]; exact hloc hy)
  refine R.upd hc hcr hpc hrn hA hAc (fun h => absurd hG h)
    (fun h => ⟨fun d _ => R.clo (hG.symm.trans h) d, hXl (R.clo (hG.symm.trans h) c)⟩)
    (fun e p t pend he hpe hcp => hXl (R.drn e p t pend hpe c hcr (Ne.symm he) hcp))
    (fun p t pend h => absurd h (hscn p t pend))
    (by rw [hG]; exact hgO (by have := R.gph c; rw [hc] at this; exact this))
    (le_of_eq hnx.symm) (fun h => absurd hsv h) ?_ (by rw [hG]; exact R.gate)
    (by rw [hG, R.hold c, hc]; exact hho.symm) (fun _ _ => Iff.rfl)
    (Function.update_eq_self c s.ph).symm (by rw [R.ph c, hc, hG, hph])
    (fun _ _ _ _ _ _ _ hx => hx) (fun p t pend h => absurd h (hscn p t pend))
    (fun o => by rw [R.lk o c, hc, hlk]) (fun _ _ _ => Iff.rfl)
    (R.memP_same hc hpc hpd hmem rfl) (R.memE_same hc hpc hpd hmem rfl) (R.ghE_same hc hpc hpd hgh rfl)
    (R.qE_same hc hpc hpd)
  intro t h
  obtain ⟨h1, h2⟩ := htk t h
  have h1' : (ι.pc c).tick = some t := by rw [hc]; exact h1
  exact ⟨(by rw [hnx]; exact R.tlt c t h1'), fun d hd hd' => hd (R.tdis d c t hd' h1'),
    fun ha => by rw [hsv]; exact R.tsv c t h1' (by rw [hc]; exact h2 ha)⟩

/-- `Rel.upd` for a step inside a local path whose model step may take or keep locks (a data access or a lock
attempt, gen 2): the model's lock table for `c` is `Y`'s objects, the other cores' entries are kept. -/
theorem Rel.lkStep {Z : Phase A V L} (R : Rel Q ι s) (hc : ι.pc c = X) (hcr : c ∈ ι.run)
    (hX : X.isLoc) (hY : Y.isLoc)
    (hpc : ι'.pc = Function.update ι.pc c Y) (hrn : ι'.run = ι.run) (hact : ι'.active = ι.active)
    (hG : ι'.closed = ι.closed) (hnx : ι'.next = ι.next) (hsv : ι'.serving = ι.serving)
    (hgate : s'.gate = s.gate) (hho : s'.holder = s.holder) (hPf : s'.ph = Function.update s.ph c Z)
    (hZ : Z = phOf ι.closed Y) (hseen : s'.seen = s.seen)
    (hL : ∀ o, s'.lk o = some c ↔ o ∈ Y.taken)
    (hLo : ∀ o d, d ≠ c → (s'.lk o = some d ↔ s.lk o = some d)) (hm : s'.mem = ι'.mem)
    (hgh : ι'.gh = ι.gh) (hgs : ghOf s' = ghOf s) : Rel Q ι' s' := by
  have hXc : (ι.pc c).isLoc := by rw [hc]; exact hX
  refine R.upd hc hcr hpc hrn (fun _ _ => by rw [hact])
    (by rw [hact, R.act c, hc, isLoc_actv hX, isLoc_actv hY]) (fun h => absurd hG h)
    (fun h => absurd hXc (R.clo (hG.symm.trans h) c))
    (fun e p t pend he hpe hcp _ => R.drn e p t pend hpe c hcr (Ne.symm he) hcp hXc)
    (fun p t pend h => absurd h (isLoc_nscn hY p t pend)) (gOK_triv (isLoc_natSv hY))
    (le_of_eq hnx.symm) (fun h => absurd hsv h)
    (fun t h => by rw [isLoc_tick hY] at h; cases h) (by rw [hgate, hG]; exact R.gate)
    (by rw [hho, R.hold c, hc, hG]
        exact ⟨fun h => absurd (holds_atSv h) (isLoc_natSv hX),
          fun h => absurd (holds_atSv h) (isLoc_natSv hY)⟩)
    (fun d _ => by rw [hho]) hPf (by rw [hZ, hG])
    (fun _ _ _ _ _ _ x hx => by rw [hseen]; exact hx) (fun p t pend h => absurd h (isLoc_nscn hY p t pend))
    hL hLo ?_ (fun _ => hm) (fun _ => by rw [hgs, hgh]; exact R.gh (R.nopend hXc)) (fun _ => R.qE (R.nopend hXc))
  intro d p m0 h
  by_cases hd : d = c
  · subst hd; rw [hpc, Function.update_self, isLoc_pend hY] at h; cases h
  · rw [hpc, Function.update_of_ne hd, R.nopend hXc d] at h; cases h

/-- `Rel.upd` for a step inside a local path (a data access matched by the same model step). -/
theorem Rel.locStep {Z : Phase A V L} (R : Rel Q ι s) (hc : ι.pc c = X) (hcr : c ∈ ι.run)
    (hX : X.isLoc) (hY : Y.isLoc)
    (hpc : ι'.pc = Function.update ι.pc c Y) (hrn : ι'.run = ι.run) (hact : ι'.active = ι.active)
    (hG : ι'.closed = ι.closed) (hnx : ι'.next = ι.next) (hsv : ι'.serving = ι.serving)
    (hgate : s'.gate = s.gate) (hho : s'.holder = s.holder) (hPf : s'.ph = Function.update s.ph c Z)
    (hZ : Z = phOf ι.closed Y) (hseen : s'.seen = s.seen) (hlk : s'.lk = s.lk)
    (htk : Y.taken = X.taken) (hm : s'.mem = ι'.mem) (hgh : ι'.gh = ι.gh) (hgs : ghOf s' = ghOf s) :
    Rel Q ι' s' :=
  R.lkStep hc hcr hX hY hpc hrn hact hG hnx hsv hgate hho hPf hZ hseen
    (fun o => by rw [hlk, R.lk o c, hc, htk]) (fun o d _ => by rw [hlk]) hm hgh hgs

/-! ### Hardware writes (gate gen 4) -/

theorem HwChain.base {mb m : A → V} {q : HwQ A V L} (h : HwChain mb q m) : mb = hqBase q m := by
  cases h <;> rfl

theorem HwChain.snoc {mb m : A → V} {q : HwQ A V L} (h : HwChain mb q m) (a : A) (x : V) (l : L) :
    HwChain mb (q ++ [(m, a, x, l)]) (Function.update m a x) := by
  induction h with
  | nil m => exact .cons (.nil _)
  | cons _ ih => exact .cons ih

theorem hqBase_snoc (q : HwQ A V L) (m m' : A → V) (a : A) (x : V) (l : L) :
    hqBase (q ++ [(m, a, x, l)]) m' = hqBase q m := by
  cases q <;> rfl

/-- Replaying hardware writes changes only the memory and the log. -/
theorem hwRun_fix (s : Cfg A V C L) (q : HwQ A V L) :
    (hwRun s q).gate = s.gate ∧ (hwRun s q).holder = s.holder ∧ (hwRun s q).seen = s.seen ∧
      (hwRun s q).lk = s.lk ∧ (hwRun s q).ph = s.ph ∧ ghOf (hwRun s q) = ghOf s := by
  induction q generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons w r ih =>
    obtain ⟨m, a, x, l⟩ := w
    exact ih (hwCfg s a x)

theorem hwRun_mem {m m' : A → V} {q : HwQ A V L} (h : HwChain m q m') {s : Cfg A V C L} (hs : s.mem = m) :
    (hwRun s q).mem = m' := by
  induction h generalizing s with
  | nil => exact hs
  | cons _ ih => exact ih (by show Function.update s.mem _ _ = _; rw [hs])

/-- `Rel` depends on the model state only through its gate, holder, seen set, locks, phases, memory and ghost maps
(not its log). -/
theorem Rel.of_eq {t : Cfg A V C L} (R : Rel Q ι s) (hg : t.gate = s.gate) (hh : t.holder = s.holder)
    (hse : t.seen = s.seen) (hl : t.lk = s.lk) (hp : t.ph = s.ph) (hm : t.mem = s.mem) (hgh : ghOf t = ghOf s) :
    Rel Q ι t := by
  refine ⟨R.runI, R.act, R.clo, R.drn, R.gph, R.tlt, R.tdis, R.tsv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, R.qE⟩
  · rw [hg]; exact R.gate
  · intro d; rw [hh]; exact R.hold d
  · intro d; rw [hp]; exact R.ph d
  · intro c p t pend h; rw [hse]; exact R.seen c p t pend h
  · intro o d; rw [hl]; exact R.lk o d
  · intro d p m0 h; rw [hm]; exact R.memP d p m0 h
  · intro h; rw [hm]; exact R.memE h
  · intro h; rw [hgh]; exact R.gh h

/-- The model's lock `l` is free when no core's path took it. -/
theorem Rel.lk_free (R : Rel Q ι s) {l : L} (h : ∀ d, l ∉ (ι.pc d).taken) : s.lk l = none := by
  cases hl : s.lk l with
  | none => rfl
  | some d => exact absurd ((R.lk l d).mp hl) (h d)

/-- **A hardware write with no serial body pending** is the model's hardware write (`hwCfg`). -/
theorem Rel.hwFree (R : Rel Q ι s) (hp : ∀ d, (ι.pc d).pend = none) (a : A) (x : V) :
    Rel Q { ι with mem := Function.update ι.mem a x } (hwCfg s a x) :=
  ⟨R.runI, R.act, R.clo, R.drn, R.gph, R.tlt, R.tdis, R.tsv, R.gate, R.hold, R.ph, R.seen, R.lk,
    fun d _ _ h => (by cases (hp d).symm.trans h),
    fun _ => (by show Function.update s.mem a x = Function.update ι.mem a x; rw [R.memE hp]),
    fun _ => R.gh hp, fun _ => R.qE hp⟩

/-- **A hardware write while a serial body is pending** is deferred: appended to `Q`, the model unchanged. -/
theorem Rel.hwDefer (R : Rel Q ι s) (hp : ¬ ∀ d, (ι.pc d).pend = none) (a : A) (x : V) (l : L) :
    Rel (Q ++ [(ι.mem, a, x, l)]) { ι with mem := Function.update ι.mem a x } s :=
  ⟨R.runI, R.act, R.clo, R.drn, R.gph, R.tlt, R.tdis, R.tsv, R.gate, R.hold, R.ph, R.seen, R.lk,
    fun d p m0 h => (by
      obtain ⟨h1, mb, hr, hch⟩ := R.memP d p m0 h
      exact ⟨h1, mb, hr, hch.snoc a x l⟩),
    fun h => absurd h hp, fun h => absurd h hp, fun h => absurd h hp⟩

end rel

/-- **The decisive store of a release** (`release`'s `closed := 0`, `lib.rs:194`, or its `serving` store with a
successor queued, `lib.rs:196`): the core held the closed gate and is idle in the model after the step. Defined on
the runtime alone; it is the runtime side of the model's `serial`. -/
def IDec (ι : ICfg A V C L E) (c : C) (ι' : ICfg A V C L E) : Prop :=
  (ι.pc c).holds ι.closed ∧ ι.closed = .closed ∧ phOf ι'.closed (ι'.pc c) = .idle

/-- The model state after `c`'s serial step `p` ending at memory `m`, with gate `keep` and ghost maps `g`
(`Step.serial`'s). -/
abbrev serCfg (s : Cfg A V C L) (c : C) (p : Prog A V L) (m : A → V) (keep : Bool)
    (g : ((A → V) → A → Owner C L) × (A → V → V) × (A → ClsOwner C)) : Cfg A V C L :=
  { s with mem := m, holder := none, ph := Function.update s.ph c .idle, gate := if keep then .closed else .opn,
           log := s.log ++ [p], own := g.1, cls := g.2.1, ko := g.2.2 }

/-! ## The gate side of the simulation -/

/-- **Every gate-protocol step of the runtime is matched by zero or one model step** (`StepR`: a speculative read
may return a stale value, [P] MM-RACY), keeping `Rel`. `IStepG` covers `try_enter_local`, `leave_local`,
`acquire`, the serial body, `release`, the local path's data accesses and `unlock_held`; the lock attempts
(`IStepL`, `try_lock_object`) are gen 2. -/
theorem impl_sim_gate {U : A → Prop} {ι ι' : ICfg A V C L E} {s : Cfg A V C L} {c : C} {Q : HwQ A V L}
    (R : Rel Q ι s) (hcr : c ∈ ι.run) (h : IStepG U ι c ι') :
    ∃ s1, (s1 = s ∨ StepR U s c s1) ∧
      (Rel Q ι' s1 ∨ (IDec ι c ι' ∧ s1.mem = hqBase Q ι.mem ∧ Rel [] ι' (hwRun s1 Q))) := by
  have lift : (∃ s', (s' = s ∨ StepR U s c s') ∧ Rel Q ι' s') →
      ∃ s1, (s1 = s ∨ StepR U s c s1) ∧
        (Rel Q ι' s1 ∨ (IDec ι c ι' ∧ s1.mem = hqBase Q ι.mem ∧ Rel [] ι' (hwRun s1 Q))) :=
    fun ⟨s', h1, h2⟩ => ⟨s', h1, Or.inl h2⟩
  cases h with
  | tryShut _ _ => exact lift ⟨s, Or.inl rfl, R⟩
  | spin _ _ => exact lift ⟨s, Or.inl rfl, R⟩
  | scanBusy _ _ _ _ => exact lift ⟨s, Or.inl rfl, R⟩
  | tryOpen q hc _ =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (by gtriv) (by gtriv) (by gtriv) (by gtriv) rfl rfl⟩
  | @arm q hc =>
    have hph : s.ph c = .idle := by rw [R.ph c, hc]; rfl
    refine lift ⟨_, Or.inr (.step (Step.arm (dedup ∅ q) hph)), R.upd hc hcr rfl rfl
      (fun d hd => Function.update_of_ne hd _ _) (Function.update_self _ _ _) (fun h => absurd rfl h)
      (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) (by gtriv) le_rfl
      (fun h => absurd rfl h) (by gtriv) R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
      (fun _ _ => Iff.rfl) rfl rfl (fun _ _ _ _ _ _ _ hx => hx) (by gtriv)
      (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
      (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
  | @enter q hc hg =>
    refine lift ⟨_, Or.inr (.step (Step.enter (p := dedup ∅ q) (by rw [R.ph c, hc]; rfl) (R.gate.trans hg))),
      R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => absurd (hg.symm.trans h) (by simp)) ?_ (by gtriv) (by gtriv)
      le_rfl (fun h => absurd rfl h) (by gtriv) R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
      (fun _ _ => Iff.rfl) rfl rfl (fun _ _ _ _ _ _ _ hx => hx) (by gtriv)
      (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
      (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    intro e _ _ _ _ he _
    exact absurd ((R.scn_draining he).symm.trans hg) (by simp)
  | @back q hc hg =>
    refine lift ⟨_, Or.inr (.step (Step.back (p := dedup ∅ q) (by rw [R.ph c, hc]; rfl)
        (by rw [R.gate]; exact hg))),
      R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv)
      (by gtriv) le_rfl (fun h => absurd rfl h) (by gtriv) R.gate
      ((R.hold c).trans (by simp [hc, IPc.holds])) (fun _ _ => Iff.rfl) rfl rfl
      (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
      (fun _ _ _ => Iff.rfl) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
  | clear hc =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inr rfl) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (by gtriv) (by gtriv) (by gtriv) (by gtriv) rfl rfl⟩
  | @rd q0 a k T W hs hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.rd a fun v => dedup T (k v)) W := by rw [R.ph c, hc]; rfl
    have hm : s.mem = ι.mem := R.memE (R.nopend (by rw [hc]; trivial))
    exact lift ⟨_, Or.inr (.step (Step.rd hph)), R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by rw [hm]; rfl) rfl rfl rfl hm rfl rfl⟩
  | @rds q0 a k T W hs hc _ _ =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.rds a fun v => dedup T (k v)) W := by rw [R.ph c, hc]; rfl
    have hm : s.mem = ι.mem := R.memE (R.nopend (by rw [hc]; trivial))
    exact lift ⟨_, Or.inr (.step (Step.rds hph)), R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by rw [hm]; rfl) rfl rfl rfl hm rfl rfl⟩
  | @rdsR q0 a k T W hs v hc hp hk1 hk2 =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.rds a fun v => dedup T (k v)) W := by rw [R.ph c, hc]; rfl
    have hnp := R.nopend (by rw [hc]; trivial)
    have hm : s.mem = ι.mem := R.memE hnp
    have hg : ghOf s = ι.gh := R.gh hnp
    have ho : s.own = ι.gh.1 := by rw [← hg]; rfl
    have hko : s.ko = ι.gh.2.2 := by rw [← hg]; rfl
    have hp' : ¬ Perm s c a ∨ U a := hp.imp_left fun h hP => h (by
      rw [← ho, ← hm]
      exact Or.imp_left (fun h' => (heldV_congr (fun l => (R.lk l c).trans (by simp only [hc, IPc.taken])) _).mp
        (heldV_of_held h')) hP)
    exact lift ⟨_, Or.inr (StepR.rdsW v hph hp' (by rw [hko]; exact hk1) (by rw [hko]; exact hk2)),
      R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hm rfl rfl⟩
  | @rdsC q0 a k T W hs v hc hp hk hcl =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.rds a fun v => dedup T (k v)) W := by rw [R.ph c, hc]; rfl
    have hnp := R.nopend (by rw [hc]; trivial)
    have hm : s.mem = ι.mem := R.memE hnp
    have hg : ghOf s = ι.gh := R.gh hnp
    have ho : s.own = ι.gh.1 := by rw [← hg]; rfl
    have hcs : s.cls = ι.gh.2.1 := by rw [← hg]; rfl
    have hko : s.ko = ι.gh.2.2 := by rw [← hg]; rfl
    have hp' : ¬ Perm s c a ∨ U a := hp.imp_left fun h hP => h (by
      rw [← ho, ← hm]
      exact Or.imp_left (fun h' => (heldV_congr (fun l => (R.lk l c).trans (by simp only [hc, IPc.taken])) _).mp
        (heldV_of_held h')) hP)
    exact lift ⟨_, Or.inr (StepR.rdsC v hph hp' (by rw [hko]; exact hk) (by rw [hcs, hm]; exact hcl)),
      R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hm rfl rfl⟩
  | @rdc q0 a K k T W hs hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.rdc a K fun v => dedup T (k v)) W := by
      rw [R.ph c, hc]; rfl
    have hm : s.mem = ι.mem := R.memE (R.nopend (by rw [hc]; trivial))
    exact lift ⟨_, Or.inr (.step (Step.rdc hph)), R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by rw [hm]; rfl) rfl rfl rfl hm rfl rfl⟩
  | @wr q0 a v k T W hs hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.wr a v (dedup T k)) W := by rw [R.ph c, hc]; rfl
    have hm : s.mem = ι.mem := R.memE (R.nopend (by rw [hc]; trivial))
    exact lift ⟨_, Or.inr (.step (Step.wr hph)), R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (by show Function.update s.mem a v = Function.update ι.mem a v; rw [hm]) rfl rfl⟩
  | @start q0 k T W hs hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) (.start (dedup T k)) W := by rw [R.ph c, hc]; rfl
    have hm : s.mem = ι.mem := R.memE (R.nopend (by rw [hc]; trivial))
    exact lift ⟨_, Or.inr (.step (Step.start hph)), R.locStep hc hcr (by trivial) (by trivial) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl hm rfl rfl⟩
  | @unlk1 q0 T W e r hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) .done W := by rw [R.ph c, hc]; rfl
    exact lift ⟨_, Or.inr (.step (Step.leave hph)), R.upd hc hcr rfl rfl (fun _ _ => rfl)
      ((R.act c).trans (by simp [hc, IPc.actv])) (fun h => absurd rfl h)
      (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) (by gtriv) le_rfl
      (fun h => absurd rfl h) (by gtriv) R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
      (fun _ _ => Iff.rfl) rfl rfl (fun _ _ _ _ _ _ _ hx => hx) (by gtriv)
      (fun o => ⟨fun h => absurd h (release_ne _ _ _), fun h => by simp [IPc.taken] at h⟩)
      (fun o d hd => release_other hd) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
  | @leave q0 T W hc =>
    have hph : s.ph c = .loc (dedup ∅ q0) .done W := by rw [R.ph c, hc]; rfl
    exact lift ⟨_, Or.inr (.step (Step.leave hph)), R.upd hc hcr rfl rfl
      (fun d hd => Function.update_of_ne hd _ _) (Function.update_self _ _ _) (fun h => absurd rfl h)
      (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) (by gtriv) le_rfl
      (fun h => absurd rfl h) (by gtriv) R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
      (fun _ _ => Iff.rfl) rfl rfl (fun _ _ _ _ _ _ _ hx => hx) (by gtriv)
      (fun o => ⟨fun h => absurd h (release_ne _ _ _), fun h => by simp [IPc.taken] at h⟩)
      (fun o d hd => release_other hd) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
  | unlk hc =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (by gtriv) (by gtriv) (by gtriv) (by gtriv) rfl rfl⟩
  | leaveF hc =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inr rfl) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (by gtriv) (by gtriv) (by gtriv) (by gtriv) rfl rfl⟩
  | ticket p hc =>
    refine lift ⟨s, Or.inl rfl, R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) (by gtriv)
      (Nat.le_succ _) (fun h => absurd rfl h) ?_ R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
      (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm (by rw [R.ph c, hc]; rfl)
      (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
      (fun _ _ _ => Iff.rfl) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    intro t h
    simp only [IPc.tick, Option.some.injEq] at h
    subst h
    exact ⟨Nat.lt_succ_self _, fun d _ hd => lt_irrefl _ (R.tlt d _ hd),
      fun h => by simp [IPc.atSv] at h⟩
  | @turn p t hc hs =>
    have hYt : ∀ t', (IPc.cl p t : IPc A V C L E).tick = some t' →
        t' < ι.next ∧ (∀ d, d ≠ c → (ι.pc d).tick ≠ some t') ∧
          ((IPc.cl p t : IPc A V C L E).atSv → t' = ι.serving) := by
      intro t' h
      simp only [IPc.tick, Option.some.injEq] at h
      subst h
      exact ⟨R.tlt c t (by rw [hc]; rfl), fun d hd h' => hd (R.tdis d c t h' (by rw [hc]; rfl)),
        fun _ => hs.symm⟩
    by_cases hg : ι.closed = .closed
    · have hnone : s.holder = none :=
        R.holder_none (by rw [hc]; exact congrArg some hs.symm) (by simp [hc, IPc.holds])
      refine lift ⟨_, Or.inr (.step (Step.take p (by rw [R.ph c, hc]; rfl) hnone)), R.upd hc hcr rfl rfl
        (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv])) (fun h => absurd rfl h)
        (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) (by gtriv) le_rfl
        (fun h => absurd rfl h) hYt ?_ ⟨fun _ => hg, fun _ => rfl⟩ ?_ rfl (by simp [phOf, hg]) ?_
        (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
        (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
      · show (if s.gate = .opn then Gate.draining else s.gate) = ι.closed
        simp [R.gate, hg]
      · intro d hd; simp [hnone, Ne.symm hd]
      · intro e _ _ _ _ he
        exact absurd ((R.scn_draining he).symm.trans hg) (by simp)
    · exact lift ⟨s, Or.inl rfl, R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
        (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv)
        (by gtriv) le_rfl (fun h => absurd rfl h) hYt R.gate
        ((R.hold c).trans (by simp [hc, IPc.holds, hg])) (fun _ _ => Iff.rfl)
        (Function.update_eq_self c s.ph).symm (by rw [R.ph c, hc]; simp [phOf, hg])
        (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
        (fun _ _ _ => Iff.rfl) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
  | @inherit p t hc hg =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (fun _ => hg) (by gtriv) (by simp [IPc.holds, hg]) (by simp [phOf, hg]) rfl rfl⟩
  | @ldOpen p t hc hg =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (fun _ => hg) (by gtriv) (by simp [IPc.holds, hg]) (by simp [phOf, hg]) rfl rfl⟩
  | @close1 p t hc =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hnone : s.holder = none := R.holder_none (R.tick_serving hsv0) (by simp [hc, IPc.holds])
    have hg : ι.closed ≠ .closed := by have := R.gph c; rw [hc] at this; exact this
    refine lift ⟨_, Or.inr (.step (Step.take p (by rw [R.ph c, hc]; rfl) hnone)), R.upd hc hcr rfl rfl
      (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv])) (fun _ => trivial)
      (fun h => by simp at h) ?_ (by gtriv) rfl le_rfl (fun h => absurd rfl h)
      (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) ?_ ⟨fun _ => trivial, fun _ => rfl⟩ ?_ rfl rfl ?_
      (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
      (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
    · show (if s.gate = .opn then Gate.draining else s.gate) = Gate.draining
      rw [R.gate]; exact gate_take hg
    · intro d hd; simp [hnone, Ne.symm hd]
    · exact fun e _ _ _ he hpe => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
  | @fence p t hc =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hd0 : ι.closed = .draining := by have := R.gph c; rw [hc] at this; exact this
    have hho : s.holder = some c := (R.hold c).mpr (by rw [hc]; trivial)
    refine lift ⟨_, Or.inr (.step (Step.scan c hho (R.gate.trans hd0) (by rw [R.ph c, hc]; exact fun h => h))),
      R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => absurd (hd0.symm.trans h) (by simp)) ?_ ?_ hd0 le_rfl
      (fun h => absurd rfl h) (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) R.gate
      ⟨fun _ => trivial, fun _ => hho⟩ (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm
      (by rw [R.ph c, hc]; rfl) (fun _ _ _ _ _ _ => Set.subset_insert _ _) ?_
      (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
      (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
    · intro p' t' pend' hY d hd hdc hnp
      injection hY with _ _ h3
      subst h3
      exact (hnp (Set.mem_diff_of_mem hd hdc)).elim
    · intro p' t' pend' hY
      injection hY with _ _ h3
      subst h3
      exact ⟨Set.mem_insert c _, fun d hd hdc hnp => (hnp (Set.mem_diff_of_mem hd hdc)).elim⟩
  | @scanClr p t pend d hc hdp ha =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hd0 : ι.closed = .draining := by have := R.gph c; rw [hc] at this; exact this
    have hho : s.holder = some c := (R.hold c).mpr (by rw [hc]; trivial)
    have hna : ¬ (s.ph d).Active := by rw [R.ph d]; exact nActive ((R.act d).symm.trans ha)
    refine lift ⟨_, Or.inr (.step (Step.scan d hho (R.gate.trans hd0) hna)),
      R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => absurd (hd0.symm.trans h) (by simp)) ?_ ?_ hd0 le_rfl
      (fun h => absurd rfl h) (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) R.gate
      ⟨fun _ => trivial, fun _ => hho⟩ (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm
      (by rw [R.ph c, hc]; rfl) (fun _ _ _ _ _ _ => Set.subset_insert _ _) ?_
      (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl)
      (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
    · intro p' t' pend' hY e he hec hnp
      injection hY with _ _ h3
      subst h3
      by_cases hed : e = d
      · intro hl
        rw [hed] at hl
        have h1 := (R.act d).symm.trans ha
        rw [isLoc_actv hl] at h1
        cases h1
      · exact R.drn c p t pend hc e he hec (fun hp => hnp (Set.mem_diff_of_mem hp hed))
    · intro p' t' pend' hY
      injection hY with _ _ h3
      subst h3
      obtain ⟨h1, h2⟩ := R.seen c p t pend hc
      refine ⟨Set.mem_insert_of_mem _ h1, fun e he hec hnp => ?_⟩
      by_cases hed : e = d
      · rw [hed]; exact Set.mem_insert d _
      · exact Set.mem_insert_of_mem _ (h2 e he hec (fun hp => hnp (Set.mem_diff_of_mem hp hed)))
  | @close2 p t pend hc hpe =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hd0 : ι.closed = .draining := by have := R.gph c; rw [hc] at this; exact this
    have hho : s.holder = some c := (R.hold c).mpr (by rw [hc]; trivial)
    have hall : ∀ d, d ∈ s.seen ∨ s.ph d = .idle := by
      intro d
      obtain ⟨h1, h2⟩ := R.seen c p t pend hc
      by_cases hdr : d ∈ ι.run
      · by_cases hdc : d = c
        · rw [hdc]; exact Or.inl h1
        · exact Or.inl (h2 d hdr hdc (by rw [hpe]; exact fun h => h))
      · right; rw [R.ph d, R.runI d hdr]; rfl
    refine lift ⟨_, Or.inr (.step (Step.drain hho (R.gate.trans hd0) hall)),
      R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun _ => trivial) ?_ ?_ (by gtriv) rfl le_rfl (fun h => absurd rfl h)
      (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) rfl ⟨fun _ => trivial, fun _ => hho⟩
      (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm (by rw [R.ph c, hc]; rfl)
      (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
      (fun _ _ _ => Iff.rfl) (R.memP_same hc rfl rfl rfl rfl) (R.memE_same hc rfl rfl rfl rfl) (R.ghE_same hc rfl rfl rfl rfl) (R.qE_same hc rfl rfl)⟩
    · intro _
      refine ⟨fun d hdc hl => ?_, by gtriv⟩
      by_cases hdr : d ∈ ι.run
      · exact R.drn c p t pend hc d hdr hdc (by rw [hpe]; exact fun h => h) hl
      · rw [R.runI d hdr] at hl; exact hl
    · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
  | @body p t m' g' hc hr =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hnp : ∀ d, (ι.pc d).pend = none := R.allNone hc trivial rfl
    have hQ := R.qE hnp
    subst hQ
    refine lift ⟨s, Or.inl rfl, R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
      (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv) ?_ le_rfl
      (fun h => absurd rfl h) (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) R.gate
      ((R.hold c).trans (by simp [hc, IPc.holds])) (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm
      (by rw [R.ph c, hc]; rfl) (fun _ _ _ _ _ _ _ hx => hx) (by gtriv)
      (fun o => (R.lk o c).trans (by simp [hc, IPc.taken])) (fun _ _ _ => Iff.rfl) ?_ ?_ ?_ ?_⟩
    · have := R.gph c; rw [hc] at this; exact this
    · intro d p' m0 h
      by_cases hd : d = c
      · subst hd
        simp only [Function.update_self, IPc.pend, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨R.memE hnp, m', hr, .nil _⟩
      · simp only [Function.update_of_ne hd] at h
        rw [hnp d] at h; cases h
    · intro h
      have h1 := h c
      simp [IPc.pend] at h1
    · intro h
      have h1 := h c
      simp [IPc.pend] at h1
    · intro h
      have h1 := h c
      simp [IPc.pend] at h1
  | @ldServing p t m0 hc =>
    have ht : t = ι.serving := R.tsv c t (by rw [hc]; rfl) (by rw [hc]; trivial)
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (fun h => h)
      (by
        intro t' h
        simp only [IPc.tick, Option.some.injEq] at h
        subst h
        exact ⟨by rw [ht]; rfl, fun _ => trivial⟩)
      (by gtriv) rfl rfl rfl⟩
  | @ldNextEq p m0 sv hc _ =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (fun h => h) (by gtriv) (by gtriv) rfl rfl rfl⟩
  | @ldNextNe p m0 sv hc _ =>
    exact lift ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (by gtriv)
      (by gtriv) (fun h _ => h) (by gtriv) (by gtriv) (by gtriv) rfl (by gtriv)⟩
  | @open0 p m0 sv hc =>
    have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
    have hcl0 : ι.closed = .closed := by have := R.gph c; rw [hc] at this; exact this
    have hho : s.holder = some c := (R.hold c).mpr (by rw [hc]; trivial)
    obtain ⟨hm0, mb, hr, hch⟩ := R.memP c p m0 (by rw [hc]; rfl)
    have hr' : Run p s.mem mb := by rw [hm0]; exact hr
    have hst : StepR U s c (serCfg s c p mb false ι.gh) :=
      .step (Step.serial false ι.gh.1 ι.gh.2.1 ι.gh.2.2 hho (R.gate.trans hcl0) (by rw [R.ph c, hc]; rfl) hr')
    have R1 : Rel [] { ι with closed := .opn, pc := Function.update ι.pc c (.rs p m0 sv true) }
        (serCfg s c p ι.mem false ι.gh) := by
      refine R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv])) (fun _ => trivial)
        (fun h => by simp at h) ?_ (by gtriv) (by gtriv) le_rfl (fun h => absurd rfl h)
        (R.hYt_of hc rfl (fun _ => trivial) le_rfl rfl) (by simp [serCfg]) (by simp [serCfg, IPc.holds]) ?_ rfl
        (by gtriv) (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
        (fun _ _ _ => Iff.rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
      · intro d hd
        constructor
        · intro h; simp [serCfg] at h
        · intro h; exact absurd (Option.some.inj (hho.symm.trans h)) (Ne.symm hd)
      · intro d p' m0' h
        by_cases hd : d = c
        · subst hd; simp [IPc.pend] at h
        · simp only [Function.update_of_ne hd] at h
          rw [R.pendOnly hsv0 d hd] at h; cases h
    have hf := hwRun_fix (serCfg s c p mb false ι.gh) Q
    exact ⟨_, Or.inr hst, Or.inr ⟨⟨by rw [hc]; trivial, hcl0, by simp [phOf]⟩, hch.base,
      R1.of_eq hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 (hwRun_mem hch rfl) hf.2.2.2.2.2⟩⟩
  | @serve p m0 sv dn hc =>
    cases dn with
    | true =>
      exact lift ⟨s, Or.inl rfl, R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
        (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) (by gtriv) (by gtriv)
        (by gtriv) le_rfl (fun _ => trivial) (by gtriv) R.gate ((R.hold c).trans (by simp [hc, IPc.holds]))
        (fun _ _ => Iff.rfl) (Function.update_eq_self c s.ph).symm (by rw [R.ph c, hc]; rfl)
        (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
        (fun _ _ _ => Iff.rfl) (R.memP_same hc rfl (by simp [IPc.pend]) rfl rfl)
        (R.memE_same hc rfl (by simp [IPc.pend]) rfl rfl) (R.ghE_same hc rfl (by simp [IPc.pend]) rfl rfl)
        (R.qE_same hc rfl (by simp [IPc.pend]))⟩
    | false =>
      have hsv0 : (ι.pc c).atSv := by rw [hc]; trivial
      have hcl0 : ι.closed = .closed := by have := R.gph c; rw [hc] at this; exact this rfl
      have hho : s.holder = some c := (R.hold c).mpr (by rw [hc]; exact rfl)
      obtain ⟨hm0, mb, hr, hch⟩ := R.memP c p m0 (by simp [hc, IPc.pend])
      have hr' : Run p s.mem mb := by rw [hm0]; exact hr
      have hst : StepR U s c (serCfg s c p mb true ι.gh) :=
        .step (Step.serial true ι.gh.1 ι.gh.2.1 ι.gh.2.2 hho (R.gate.trans hcl0) (by rw [R.ph c, hc]; rfl) hr')
      have R1 : Rel [] { ι with serving := sv + 1, pc := Function.update ι.pc c .idle }
          (serCfg s c p ι.mem true ι.gh) := by
        refine R.upd hc hcr rfl rfl (fun _ _ => rfl) ((R.act c).trans (by simp [hc, IPc.actv]))
          (fun h => absurd rfl h) (fun h => ⟨fun d _ => R.clo h d, by gtriv⟩) ?_ (by gtriv) (by gtriv)
          le_rfl (fun _ => trivial) (by gtriv) (by simp [serCfg, hcl0]) (by simp [serCfg, IPc.holds]) ?_ rfl rfl
          (fun _ _ _ _ _ _ _ hx => hx) (by gtriv) (fun o => (R.lk o c).trans (by simp [hc, IPc.taken]))
          (fun _ _ _ => Iff.rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        · exact fun e _ _ _ he hpe _ => absurd (R.uniq (by rw [hpe]; trivial) hsv0) he
        · intro d hd
          constructor
          · intro h; simp [serCfg] at h
          · intro h; exact absurd (Option.some.inj (hho.symm.trans h)) (Ne.symm hd)
        · intro d p' m0' h
          by_cases hd : d = c
          · subst hd; simp [IPc.pend] at h
          · simp only [Function.update_of_ne hd] at h
            rw [R.pendOnly hsv0 d hd] at h; cases h
      have hf := hwRun_fix (serCfg s c p mb true ι.gh) Q
      exact ⟨_, Or.inr hst, Or.inr ⟨⟨by rw [hc]; exact rfl, hcl0, by simp [phOf]⟩, hch.base,
        R1.of_eq hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 (hwRun_mem hch rfl) hf.2.2.2.2.2⟩⟩

/-- **`Rel` at boot**: the runtime of `SerialGate::new` and a model state with the gate open, no holder, every core
idle, no lock taken and the same memory. -/
theorem rel_init {ι : ICfg A V C L E} {s : Cfg A V C L} (hι : IInit ι) (hg : s.gate = .opn)
    (hh : s.holder = none) (hp : ∀ d, s.ph d = .idle) (hl : ∀ o, s.lk o = none) (hm : s.mem = ι.mem)
    (hgh : ghOf s = ι.gh) :
    Rel [] ι s where
  runI d _ := hι.idle d
  act d := by rw [hι.act d, hι.idle d]; rfl
  clo h := by rw [hι.opn] at h; cases h
  drn c p t pend h := by rw [hι.idle c] at h; cases h
  gph d := by rw [hι.idle d]; trivial
  tlt d t h := by rw [hι.idle d] at h; cases h
  tdis d e t h := by rw [hι.idle d] at h; cases h
  tsv d t h := by rw [hι.idle d] at h; cases h
  gate := hg.trans hι.opn.symm
  hold d := by
    rw [hh, hι.idle d]
    exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  ph d := by rw [hp d, hι.idle d]; rfl
  seen c p t pend h := by rw [hι.idle c] at h; cases h
  lk o d := by
    rw [hl o, hι.idle d]
    exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  memP d p m0 h := by rw [hι.idle d] at h; cases h
  memE _ := hm
  gh _ := hgh
  qE _ := rfl

end

end Fl4Proofs.P2.GateImpl
