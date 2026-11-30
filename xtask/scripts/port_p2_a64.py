#!/usr/bin/env python3
"""Generate AArch64 copies of the core-generic P2 guard modules from their x86_64 sources.

The x86_64 module `proofs/Fl4Proofs/P2/<Mod>.lean` is the single canonical source; this script writes
`proofs/Fl4ProofsA64/P2/<Mod>.lean` from it, re-elaborated against the AArch64 extraction (`Fl4CoreA64`).
The two extractions cannot share a Lean environment (they define the same root-level instance names, e.g.
`instDiscriminantExcIsize`), so a proof is reused by re-checking its text over the AArch64 definitions.

Rules (deterministic, applied in order to every module):
  * the renaming `fl4_core` -> `fl4_core_a64`, `Fl4Core.` -> `Fl4CoreA64.`, `Fl4Proofs.` -> `Fl4ProofsA64.`
    (imports, namespaces, opens) — `Fl4P2Base.*` and its namespace `Fl4Proofs.P2.Serial` are shared and
    left alone;
  * per-module rules in MODULES below: `imports` (an x86_64 import replaced by its AArch64 counterpart, or
    dropped with None), `subs` (a numeral that differs on AArch64; each replaced line is marked `-- a64:`),
    `text` (literal replacements, for an A64 delta that is not a numeral), `drop` (declarations left out of
    the A64 copy because their extracted bodies differ there: each named declaration's paragraph — the
    blank-line-separated block holding its header, with its docstring — is replaced by one
    `-- a64: dropped <name>` line; the block must declare that name only).
Each output starts with the stamp line `-- GENERATED from Fl4Proofs/P2/<Mod>.lean by port_p2_a64.py`.
Generated outputs are not hand-edited; they are excluded from the hand-written duplicate scan.

usage: port_p2_a64.py [--check] [PROOFS_DIR]     (PROOFS_DIR defaults to ./proofs)
  --check   regenerate in memory and fail (exit 1) if any output differs from the file on disk.
"""
import os
import re
import sys

STAMP = '-- GENERATED from Fl4Proofs/P2/%s.lean by port_p2_a64.py (do not edit; rerun the script)\n'

# Module -> rules. Order matters only for readability; each module is generated independently.
MODULES = {
    # Generic `E2E.Once` tools (no extracted code).
    'OnceGuard': {},
    'OnceTree': {},
    # Refill / SC callees and `switch_sched_context` (A64 bodies byte-identical to x86_64's).
    'AccessRefill': {},
    'AccessSwitch': {},
    # The tail of `switch_to` (`timer.earliest`, `set_next_interrupt`, `activate_thread`: bodies identical).
    # x86_64 `AccessIo`'s `NodeSt` / `set_thread_state.guardV` and the TCB word helpers are in A64 `AccessVcpu`.
    'AccessTail': {'imports': {'Fl4Proofs.P2.AccessIo': 'Fl4ProofsA64.P2.AccessVcpu'}},
    # Reply objects (`Reply.*`, `reply_unlink`, `reply_remove`, `clear_fault`: bodies identical). The
    # UnknownSyscall reply copy differs on AArch64 (`SYSCALL_MESSAGE`, `msg_register`, loop bodies) and is left out.
    'AccessReply': {
        'imports': {'Fl4Proofs.P2.AccessFault': 'Fl4ProofsA64.P2.AccessTail'},
        'drop': ['faults.copy_mrs_fault_reply_loop0.guard', 'faults.copy_mrs_fault_reply_loop1.guard',
                 'RdBuf', 'faults.copy_mrs_fault_reply.guard', 'faults.handle_fault_reply.guardU'],
        'text': [('Generic over the Arch instance. No premises.',
                  'Generic over the Arch instance. No premises.\n\n'
                  'AArch64 copy: the `copy_mrs_fault_reply` / `handle_fault_reply` lemmas are left out (their\n'
                  'AArch64 bodies differ: `SYSCALL_MESSAGE`, `msg_register`, the loop bodies).')],
    },
    # `RegionOK` / `UserOK` from P1's placement (AArch64 `ks::NODES` = 223488). AArch64 TCBs have seven cap slots
    # (`arch/aarch64/layout.rs`: `SLOT_HIGH_VSPACE` = 6, `NUM_SLOTS` = 7), so the TCB-slot / TCB-word boundary is
    # 224 (`7 * 32`; x86_64: 192, six slots): slot 6's words 192..223 are slot words, not TCB words.
    'OwnLayout': {
        'subs': [('13568', '223488'), ('192', '224')],
        'text': [('aligned inside TCBs (below offset 224) and `other` objects, and user memory off  -- a64: 192->224\n',
                  'aligned inside TCBs (below offset 224: seven slots on AArch64; x86_64: 192) and `other`\n'
                  'objects, and user memory off\n')],
    },
    # `StepOK` by kind of write (TCB offsets are the same on AArch64).
    'MoveOwn': {},
    # `PathObl.move` from a run on the checked store `gd` (`run_gd_mguard`, `gd_write_state`; no extracted code).
    'MoveSl': {},
    # `vmWd_notDecW` only (a `VmWd` word decides no owner; AArch64's `VmWd` in `P2/AccessVmAcc.lean` has x86_64's
    # statement). The VM-path theorems over x86_64 `VmFPre` / `IoRS` are AArch64's own (`P2/AccessVmObl.lean`).
    'AccessVmMv': {
        'imports': {'Fl4Proofs.P2.AccessVmObl': 'Fl4ProofsA64.P2.AccessVmTail'},
        'drop': ['vm_acc_gd', 'vm_move', 'vm_pathObl_mv'],
        'text': [('Premises: `RegionOK` [J], `UserOK` [J] of the layout;',
                  'AArch64 copy: `vmWd_notDecW` only; `vm_acc_gd`, `vm_move` and `vm_pathObl_mv` are AArch64\'s own\n'
                  '(`P2/AccessVmObl.lean`, over AArch64\'s `VmPre` / `VmRS` / `VmWS`).\n\n'
                  'Premises: `RegionOK` [J], `UserOK` [J] of the layout;')],
    },
    # The fast paths' tail `switch_to` (its own body is identical). AArch64 deltas: `TailPld` from the
    # hand-written A64 `P1/TailPld.lean` (x86_64 `P1/FastTailNvm.lean`'s bundle); `set_vm_root`'s read set
    # `VmRootR` (`P2/AccessVmRoot.lean`, x86_64 `RdVm`); `send_pending` reads and clears the second word
    # `IPI_PENDING_HI` (node offset 128), so the node offset sets `Oall` / `O2` gain 128.
    'AccessSwitchTo': {
        'imports': {'Fl4Proofs.P1.FastTailRR': 'Fl4ProofsA64.P1.TailPld',
                    'Fl4Proofs.P2.AccessVm': 'Fl4ProofsA64.P2.AccessVmRoot'},
        'text': [
            ('import Fl4ProofsA64.P2.AccessVmRoot  -- a64: x86_64 P2.AccessVm\n',
             'import Fl4ProofsA64.P2.AccessVmRoot  -- a64: x86_64 P2.AccessVm\n'
             'import Fl4ProofsA64.P1.QueueVsFin  -- a64: `vspace.set_vm_root.same` (x86_64: via P2.AccessVm)\n'),
            ("* `R` holds `set_vm_root d`'s words (`RdVm`),",
             "* `R` holds `set_vm_root d`'s words (`RdVm`; AArch64: `VmRootR`),"),
            ('Generic over the Arch instance up to `P0.ArchTotal` (P1\'s `.fp` lemmas). No\npremises.',
             'Generic over the Arch instance up to `P0.ArchTotal` (P1\'s `.fp` lemmas). No\npremises.\n\n'
             'AArch64 copy: `set_vm_root`\'s read set is `VmRootR` (`P2/AccessVmRoot.lean`); `send_pending`\n'
             'also reads and clears `IPI_PENDING_HI` (node offset 128), which joins the offset sets `Oall` / `O2`.'),
            ('(hRV : RdVm (L := L) R Y d)', '(hRV : VmRootR (L := L) R Y d)  -- a64: RdVm'),
            ('n = 80 ∨ n = 120\n  have hOsw',
             'n = 80 ∨ n = 120 ∨ n = 128  -- a64: IPI_PENDING_HI\n  have hOsw'),
            ('rcases hn with h | h | h | h | h | h | h <;> subst h <;> decide',
             'rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> decide  -- a64: 128'),
            ('let O2 : Nat → Prop := fun n => n = 56 ∨ n = 80 ∨ n = 120\n',
             'let O2 : Nat → Prop := fun n => n = 56 ∨ n = 80 ∨ n = 120 ∨ n = 128  -- a64: IPI_PENDING_HI\n'),
            ('    intro n hn; rcases hn with h | h | h\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))\n',
             '    intro n hn; rcases hn with h | h | h | h  -- a64: 128\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))  -- a64: 120\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))  -- a64: 128\n'),
            ('    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])).2)]\n',
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])).1)  -- a64\n'
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])).2)\n'
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])).2)]  -- a64\n'),
            ('    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING, by simp [O2, layout.node.IPI_PENDING], rfl⟩)) h6\n',
             '    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING, by simp [O2, layout.node.IPI_PENDING], rfl⟩)\n'
             '    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING_HI, by simp [O2, layout.node.IPI_PENDING_HI], rfl⟩)) h6  -- a64\n'),
        ],
    },
}

# Line p2a64t (AArch64 local timer): the `TCB_SetTimer` local path stack (x86_64 `FootTimer*`, `MoveTimer`,
# `PathAgree`, `StOnce`). Hand-written AArch64 modules sit between the generated ones where a lemma's AArch64
# body differs (`FootTimerMay`: `may_run_here`, which also checks for a bound VCPU).
MODULES.update({
    'FootTimer': {
        'imports': {'Fl4Proofs.P1.LocalTimer': 'Fl4ProofsA64.P1.LocalTimerSetRun'},
        'drop': ['may_run_here_true', 'set_timer_decline_walk', 'set_timer_decline_foot'],
        'text': [
            ('import Fl4ProofsA64.P1.LocalTimerSetRun  -- a64: x86_64 P1.LocalTimer\n',
             'import Fl4ProofsA64.P1.LocalTimerSetRun  -- a64: x86_64 P1.LocalTimer\n'
             'import Fl4ProofsA64.P2.AccessSched  -- a64: `aff_ok` (x86_64: via P1.LocalTimer)\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `may_run_here_true` is in `P2/FootTimerMay.lean` (AArch64\'s `may_run_here` also checks\n'
             'for a bound VCPU); the decline walk `set_timer_decline_walk` / `set_timer_decline_foot` is left out\n'
             '(x86_64\'s proof is the `decl_walk` loop; no module of the stack uses it).\n-/'),
        ],
    },
    'FootTimerTree': {'imports': {'Fl4Proofs.P2.FootTimer': 'Fl4ProofsA64.P2.FootTimerMay'}},
    'FootTimerIns': {},
    'FootTimerAcc': {},
    'FootTimerAccEq': {},
    'FootTimerAccStep': {},
    'FootTimerAccLoop': {},
    'FootTimerGE': {},
    'FootTimerGELoop': {},
    'FootTimerGERem': {},
    'FootTimerGEIns': {},
    'FootTimerFound': {},
    # `syscall.finish` after a local invocation. AArch64's `send_pending` also reads and clears `IPI_PENDING_HI`.
    'FootTimerFin': {
        'imports': {'Fl4Proofs.P2.AccessIo': 'Fl4ProofsA64.P2.AccessVcpu'},
        'text': [
            ('    have ipd := nd_at hNd k6.1 k6.2 _ ip ip8\n'
             '    exact smp.send_pending.guard ar s6 a4 ipd.1 ipd.2\n',
             '    have ipd := nd_at hNd k6.1 k6.2 _ ip ip8\n'
             '    have iph := nd_at hNd k6.1 k6.2 layout.node.IPI_PENDING_HI (by simp [layout.node.IPI_PENDING_HI])  -- a64\n'
             '      (by simp [layout.node.IPI_PENDING_HI])\n'
             '    exact smp.send_pending.guard ar s6 a4 ipd.1 iph.1 ipd.2 iph.2  -- a64\n'),
            # x86_64 `AccessIo`'s `state_ok'` (not in AArch64's `AccessVcpu`): P1's `obj.Tcb.state.spec`
            ("state_ok', hs]\n", "eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t), hs]  -- a64: state_ok'\n"),
        ],
    },
    'PathAgree': {},
})

# AArch64 numbers and helpers shared by the `FootTimerSet*` copies: `FAULT_IP` is TCB offset 528 (x86_64 392),
# `SYSCALL_INSN_LEN` 4, `BADGE` / `MSG_INFO` are `X0` / `X1` and message registers 0 / 1 are `X2` / `X3`
# (x86_64 `RDI` / `RSI`, `R10` / `R8`); the prefix is line p2a64's `lvr_prefix` (x86_64 `lt_prefix`).
_ST_SUBS = [('392', '528'), ('layout.reg.RDI', 'layout.reg.X0'), ('layout.reg.RSI', 'layout.reg.X1'),
            ('layout.reg.R10', 'layout.reg.X2'), ('layout.reg.R8', 'layout.reg.X3')]
_ST_PREFIX = [
    ('wrapping_sub nx 2#u64', 'wrapping_sub nx 4#u64'),
    ('  obtain ⟨KF, hKF, hW⟩ := lt_prefix ar hT hN htT es1 eu hA\n',
     '  obtain ⟨-, hW, -⟩ := lvr_prefix ar hT hN et htT es1 eu hA  -- a64: x86_64 lt_prefix\n'
     '  have hKF : (528#u64 : U64).val = 528 := by simp  -- a64\n'),
    ('lt_tcbK hKF hT hN htT hW', 'lt_tcbK hT hN htT hW'),
]
MODULES.update({
    'FootTimerSet': {
        'imports': {'Fl4Proofs.P2.FootTimerIns': 'Fl4ProofsA64.P2.FootTimerPre'},
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            # AArch64's `set_timer_target_ok` also checks that `target` has no bound VCPU
            ('  refine ⟨ha, ?_⟩\n  rw [eq_of_spec_fd (obj.Tcb.timer_deadline.val (L := L) X g)] at h',
             '  refine ⟨ha, ?_⟩\n'
             '  obtain ⟨v, -, h⟩ := bind_eq_ok h  -- a64: the bound-VCPU check\n'
             '  by_cases cv : (v != 0#u64) = true\n'
             '  · rw [if_pos cv] at h; simp at h\n'
             '  rw [if_neg cv] at h\n'
             '  rw [eq_of_spec_fd (obj.Tcb.timer_deadline.val (L := L) X g)] at h'),
            # AArch64's `send_pending` also clears `IPI_PENDING_HI`
            ('  refine WP.spec_mono (smp.send_pending.fp hA s6 a4 (B := B) hN6 hBI) fun r hr => ?_\n',
             '  have hBI2 : B (L.nodeAt s6 (L.cpu s6) layout.node.IPI_PENDING_HI) := by  -- a64: IPI_PENDING_HI\n'
             '    rw [w6.2.1, nodeAt_of_ksb w6.1, eN5]\n'
             '    exact hBn _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])\n'
             '      (by simp [layout.node.IPI_PENDING_HI])\n'
             '  refine WP.spec_mono (smp.send_pending.fp hA s6 a4 (B := B) hN6 hBI hBI2) fun r hr => ?_  -- a64\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `FAULT_IP` at TCB offset 528, `SYSCALL_INSN_LEN` 4, `BADGE` / `MSG_INFO` in `X0` / `X1`;\n'
             'the prefix is `lvr_prefix` (`P1/LocalVcpuKeep.lean`); `set_timer_target_ok` also checks for a bound\n'
             'VCPU; `send_pending` also clears `IPI_PENDING_HI`.\n-/'),
        ],
    },
})


# AArch64 reads two more words on the SetTimer path: the target's VCPU link (TCB offset 3664, a gate field) in
# `set_timer_target_ok`, and `IPI_PENDING_HI` (node offset 128) in `sched_quiet` (`smp.none_pending`).
# `set_timer_target_ok.guard` / `sched_quiet.guard` take them as one more read premise each (`h4`), and
# `StRd` holds the target's VCPU link beside its `AFFINITY` (one disjunct, so the other positions stay).
_TGT_VC = 'core.num.U64.wrapping_add target 3664#u64'
_IPI_HI_R = '(nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))'
MODULES.update({
    'FootTimerSetG': {
        'text': [
            ('    PathObl.obj.Tcb.yield_to.guard t s h3, PathObl.obj.Tcb.sc.guard t s h5,\n',
             '    PathObl.obj.Tcb.yield_to.guard t s h3, vcpu.bound.guardT s t h4, PathObl.obj.Tcb.sc.guard t s h5,  -- a64\n'),
            ('    (h3 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING)) :\n'
             '    localtimer.sched_quiet gS s (L.cpu s) = localtimer.sched_quiet st s (L.cpu s) := by\n'
             '  unfold localtimer.sched_quiet\n'
             '  rw [PathObl.sched.action.guard s h1, PathObl.sched.domain_time.guard s h2, PathObl.obj.node_get.guard s _ _ h3]\n',
             '    (h3 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING))\n'
             '    (h4 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)) :  -- a64: `smp.none_pending`\n'
             '    localtimer.sched_quiet gS s (L.cpu s) = localtimer.sched_quiet st s (L.cpu s) := by\n'
             '  unfold localtimer.sched_quiet smp.none_pending  -- a64\n'
             '  rw [PathObl.sched.action.guard s h1, PathObl.sched.domain_time.guard s h2, PathObl.obj.node_get.guard s _ _ h3,\n'
             '    PathObl.obj.node_get.guard s _ _ h4]  -- a64\n'),
            ('    (h1 : R (affA target)) (h2 : R (tdA target)) (h3 : R (thA target))\n',
             '    (h1 : R (affA target)) (h2 : R (tdA target)) (h3 : R (thA target))\n'
             '    (h4 : R (core.num.U64.wrapping_add target 3664#u64))  -- a64: the target\'s VCPU link\n'),
            ('  rw [if_neg hi] at h ⊢\n  obtain ⟨d, ed, h⟩ := bind_eq_ok h\n',
             '  rw [if_neg hi] at h ⊢\n'
             '  rw [vcpu.bound.guardT s target h4]  -- a64: the bound-VCPU check\n'
             '  obtain ⟨v, ev, h⟩ := bind_eq_ok h\n'
             '  rw [ev]; simp only [bind_ok]\n'
             '  by_cases hv : (v != 0#u64) = true\n'
             '  · rw [if_pos hv] at h ⊢; exact h\n'
             '  rw [if_neg hv] at h ⊢\n'
             '  obtain ⟨d, ed, h⟩ := bind_eq_ok h\n'),
            ('  TW st s (L.cpu s) (StKeys st T s target) w ∨ CallerW (L.curW s) w ∨ w = affA target ∨\n',
             '  TW st s (L.cpu s) (StKeys st T s target) w ∨ CallerW (L.curW s) w ∨\n'
             '    (w = affA target ∨ w = core.num.U64.wrapping_add target 3664#u64) ∨  -- a64: + the target\'s VCPU link\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `may_run_here` and `set_timer_target_ok` also read a VCPU link (TCB offset 3664),\n'
             '`sched_quiet` also `IPI_PENDING_HI`; their guard lemmas take those words, and `StRd` holds the\n'
             'target\'s VCPU link.\n-/'),
        ],
    },
    'FootTimerSetR': {},
    'FootTimerSetRe': {},
    # `Serial.ClsOwner` resolves through x86_64's namespace `Fl4Proofs.P2`; spelled out on AArch64
    'MoveTimer': {'text': [('{ko : U64 → Serial.ClsOwner U64}', '{ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64}')]},
    'FootTimerSetAcc': {
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            ('    sched_quiet.guard s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2\n'
             '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n',
             '    sched_quiet.guard s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2\n'
             '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
             '      ' + _IPI_HI_R + '  -- a64\n'),
            ('      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl rfl))))\n'
             '      (keyR _ tgK _ (by simp) (by simp) (by simp)).1 (keyR _ tgK _ (by simp) (by simp) (by simp)).1 eb\n',
             '      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))  -- a64\n'
             '      (keyR _ tgK _ (by simp) (by simp) (by simp)).1 (keyR _ tgK _ (by simp) (by simp) (by simp)).1\n'
             '      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl (Or.inr rfl))))) eb  -- a64\n'),
        ],
    },
    'FootTimerSetOwn': {
        'text': [
            ('  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | rfl | rfl | rfl | h | ⟨hne, rfl | h⟩\n'
             '  · exact Or.inl (held_core (tw_own hL hT ho h))\n',
             '  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩  -- a64\n'
             '  · exact Or.inl (held_core (tw_own hL hT ho h))\n'),
            ('  · exact gate htg (by simp) (by simp) (Or.inl (by simp))\n',
             '  · exact gate htg (by simp) (by simp) (Or.inl (by simp))\n'
             '  · exact gate htg (by simp) (by simp) (by simp [GateField])  -- a64: the target\'s VCPU link\n'),
            ('  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | rfl | rfl | rfl | h | ⟨hne, rfl | h⟩\n'
             '  · exact hL.nu_own (m := L.mem s) (by rw [tw_own hL hT ho h]; intro e; cases e)\n'
             '  · exact hL.nu_tcb h0.curT h1 h2\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)\n',
             '  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩  -- a64\n'
             '  · exact hL.nu_own (m := L.mem s) (by rw [tw_own hL hT ho h]; intro e; cases e)\n'
             '  · exact hL.nu_tcb h0.curT h1 h2\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)  -- a64: the target\'s VCPU link\n'),
        ],
    },
})

_SQ_OLD = ('(nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) rD2\n'
           '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n')
MODULES.update({
    'FootTimerSetDec': {
        'imports': {'Fl4Proofs.P2.FootTimerSetOwn': 'Fl4ProofsA64.P2.FootTimerDecPre'},
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            (_SQ_OLD, _SQ_OLD[:-2] + '\n      ' + _IPI_HI_R + ']  -- a64\n'),
            ('        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp)) eb\n',
             '        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp))\n'
             '        (gateR htg (by simp) (by simp) (by simp) (by simp [GateField])) eb  -- a64: the VCPU link\n'),
        ],
    },
    'FootTimerSetFar': {
        'text': [
            ('    split at e\n    · simp at e\n    obtain ⟨d, ed, e⟩ := bind_eq_ok e\n',
             '    split at e\n    · simp at e\n'
             '    obtain ⟨v, -, e⟩ := bind_eq_ok e  -- a64: the bound-VCPU check\n'
             '    split at e\n    · simp at e\n'
             '    obtain ⟨d, ed, e⟩ := bind_eq_ok e\n'),
            ('      (hfR htg (by simp) (by simp) (Or.inl (by simp))) eb\n',
             '      (hfR htg (by simp) (by simp) (Or.inl (by simp))) (hfR htg (by simp) (by simp) (Or.inl (by simp))) eb'
             '  -- a64: the VCPU link\n'),
        ],
    },
})

# The obligation, `LocalPath` and `move` of the SetTimer path (AArch64: `FAULT_IP` at 528).
MODULES.update({
    'FootTimerSetObl': {'subs': [('392', '528')]},
    'FootTimerSetLP': {},
    'FootTimerSetMv': {},
})

# `ReadOnce` of the SetTimer tree. `OnceWalk` (x86_64 line hpzg's walking steps) reads AArch64's trees
# (`ProgGenTmTop` holds `R.obj.Slot.cap`); `ProgGenStLP`'s `st_isProg` / `st_noZero` are `P2/SetTimerProg.lean`'s;
# `IoOnce`'s `once_ite0` is `P2/OnceIte.lean` (with `OnceWithin`'s `bind_shape`); x86_64 reaches `set_timer_localPathM`
# through `ProgGenWire`, AArch64 imports `FootTimerSetMv`. `StOnce`'s walk takes AArch64's bound-VCPU check of
# `set_timer_target_ok` (the target's VCPU link, a gate field, is in `MaxR`); its SlJ top-level member
# (`tm_pathsKG2`, over x86_64's slot-lookup glue `SlJStLocTop`, which AArch64 lacks) is left out.
MODULES.update({
    'OnceWalk': {'imports': {'Fl4Proofs.P2.ProgGenL2': 'Fl4ProofsA64.P2.ProgGenTmTop'}},
    'ProgGenStLP': {
        'imports': {'Fl4Proofs.P2.ProgGenLTop': 'Fl4ProofsA64.P2.SetTimerProg'},
        'drop': ['st_isProg', 'st_noZero'],
    },
    'StOnce': {
        'imports': {'Fl4Proofs.P2.ProgGenWire': 'Fl4ProofsA64.P2.FootTimerSetMv',
                    'Fl4Proofs.P2.IoOnce': 'Fl4ProofsA64.P2.OnceIte'},
        'drop': ['tm_pathsKG2', 'tm_pathsKG2_startAt'],
        'text': [
            ('open Fl4Proofs.P2.PathObl (StEntKK lpRestrict SlJAt tm_pathsK)\n', ''),
            ('  have keyR : ∀ y ∈ W0.keys, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → k.val % 8 = 0 →\n',
             '  have rVc : R\' (core.num.U64.wrapping_add target 3664#u64) := ⟨Or.inr (by  -- a64: the VCPU link\n'
             '      have e := hL.own_tcb hT (L.mem s) hE.tg (k := 3664#u64) (by simp) (by simp)\n'
             '      unfold fld at e\n'
             '      unfold GateOnly; rw [e, tcbOwner, if_pos (show GateField (3664#u64).val by simp [GateField])]),\n'
             '    field_aligned (hT _ hE.tg) (by simp) (by simp), nuT hE.tg (by simp) (by simp)⟩\n'
             '  have keyR : ∀ y ∈ W0.keys, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → k.val % 8 = 0 →\n'),
            ('  -- the deadline: the one racy read\n',
             '  -- a64: the bound-VCPU check\n'
             '  refine once_gstep hR0 hW0 (R.vcpu.bound_nz _) h (fun r h1 => ?_) (fun r h1 hk1 Wd5\' _ => ?_)\n'
             '  · rw [R.vcpu.bound_eq] at h1 ⊢\n'
             '    rw [vcpu.bound.guardT (gS := guard st R\' R\') s\' target rVc]\n'
             '    exact h1\n'
             '  replace h := hk1\n'
             '  rw [R.vcpu.bound_eq] at h1\n'
             '  obtain ⟨i2, -, rfl⟩ := bind_shape h1\n'
             '  dsimp only at h ⊢\n'
             '  refine once_ite h (fun _ _ => by simp only [SProg.sbind, Bool.false_eq_true, ↓reduceIte, Once]) (fun _ h => ?_)\n'
             '  try simp only [SProg.sbind_assoc, SProg.sbind] at h ⊢\n'
             '  -- the deadline: the one racy read\n'),
            ('`SlJAtZ.stLay`). Premises otherwise `set_timer_localPathG`\'s minus `hro`.\n-/',
             '`SlJAtZ.stLay`). Premises otherwise `set_timer_localPathG`\'s minus `hro`.\n\n'
             'AArch64 copy: the walk also passes `set_timer_target_ok`\'s bound-VCPU check (the target\'s VCPU link,\n'
             'a gate field, is in `MaxR`); `tm_pathsKG2` / `tm_pathsKG2_startAt` are left out (x86_64\'s slot-lookup\n'
             'glue `SlJStLocTop` has no AArch64 counterpart yet).\n-/'),
        ],
    },
})

# Line p2a64t (AArch64 local timer): the timer-interrupt local path, quiet and round-robin cases (x86_64
# `FootTimerIrq*`, `ProgGenTmLP`, `TmOnce`; the fire case stays the premises `hF` / `hFm`, as on x86_64). AArch64
# deltas: `irqn::MAX` = 5375 (x86_64 127) and `ks::NODES` = 223488 (x86_64 13568); `sched_quiet`'s
# `smp.none_pending` also reads `IPI_PENDING_HI`; `vcpu.check.guard_nvm` is P2-A64's (`P2/AccessVcpu.lean`);
# the four x86_64 P1 helpers are `P2/FootTimerIrqPre.lean`.
_IRQ_NUM = [('127', '5375'), ('13568', '223488')]
# `NEXT_IP` is `ELR_EL1` = register 32, TCB offset 512 (x86_64 368)
_IRQ_NX = [('368', '512')]
_IRQ_NXS = ('layout.reg.NEXT_IP]', 'layout.reg.NEXT_IP, layout.reg.ELR_EL1]')
_IRQ_SQ = ('      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n  have gtdue',
           '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
           '      ' + _IPI_HI_R + '  -- a64\n  have gtdue')
MODULES.update({
    'FootTimerIrqW': {'imports': {'Fl4Proofs.P1.LocalTimer': 'Fl4ProofsA64.P2.FootTimerIrqPre'}},
    'FootTimerIrqRe': {},
    'FootTimerIrqG': {},
    'FootTimerIrqF': {},
    'FootTimerIrqH': {},
    'FootTimerIrqQ': {},
    'FootTimerIrqQF': {'subs': _IRQ_NUM + _IRQ_NX, 'text': [_IRQ_NXS]},
    'FootTimerIrqAcc': {
        'subs': _IRQ_NUM + _IRQ_NX,
        'drop': ['vcpu.check.guard_nvm'],
        'text': [
            _IRQ_SQ, _IRQ_NXS,
            ('open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt)',
             'open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt vcpu.check.guard_nvm)'),
        ],
    },
})

# The round-robin case's walk (verbatim apart from `set_vm_root`'s read set, AArch64 `VmRootR`, in `Ch`, and the
# node offsets: `IPI_PENDING_HI` at 128 moves `L1_BITMAP` to 136, `L2_BITMAP` to 144 (x86_64 136) and
# `READY_QUEUES` to 176 (x86_64 168)).
_IRQ_L2 = [('136', '144')]
MODULES.update({
    'FootTimerIrqRR': {},
    'FootTimerIrqApp': {'subs': _IRQ_L2},
    'FootTimerIrqCh': {
        'subs': _IRQ_L2,
        'imports': {'Fl4Proofs.P2.AccessVm': 'Fl4ProofsA64.P2.AccessVmRoot'},
        'text': [('(hRV : PathObl.RdVm (L := L) R s t)', '(hRV : PathObl.VmRootR (L := L) R s t)  -- a64: RdVm')],
    },
    # P1's `append.foot` (AArch64): the queue / bitmap node words from 136 up, the extra word at 128
    'FootTimerIrqRT': {'subs': _IRQ_L2, 'text': [
        ('  · have h1 : 128 ≤ o.val := ho1\n', '  · have h1 : 136 ≤ o.val := ho1  -- a64: 128->136\n'),
        ('  · have h1 : o.val = 120 := ho1\n', '  · have h1 : o.val = 120 ∨ o.val = 128 := ho1  -- a64: IPI_PENDING_HI\n')]},
    'FootTimerIrqRM': {},
    'FootTimerIrqRW': {},
    'FootTimerIrqRF': {},
    'FootTimerIrqRC': {},
    'FootTimerIrqRS': {'text': [
        ('(Nat.le_of_eq (Eq.symm ho))))), h1, h2,\n',
         '(by rcases ho with h | h <;> omega)))), h1, h2,  -- a64: 120 or 128\n')]},
    'FootTimerIrqRB': {},
    'FootTimerIrqRD': {'text': [
        ('      exact nB _ (by rw [l1Off_val]) (by rw [l1Off_val]; omega) (by rw [l1Off_val])\n',
         '      exact nB _ (by rw [l1Off_val]; omega) (by rw [l1Off_val]; omega) (by rw [l1Off_val])  -- a64: L1 at 136\n')]},
    'FootTimerIrqRSt': {'subs': _IRQ_NUM},
})

# The round-robin case on the guarded store. AArch64's `set_vm_root` reads more than x86_64's `RdVm`
# (`VmRootR`): the bound-VCPU word, the `HIGH_VSPACE` slot, `STATE`, `RUN_VCPU`. `irq_accG_rr*` take two more
# premises: `hHv` (`R` holds the `HIGH_VSPACE` slot's two words, from `IrqLay.hv` [J]) and `hRv` (the current
# thread's `RUN_VCPU` is 0, `IrqLay.rv` [J]); `hRV3` is `irq_vmRootR` (`P2/FootTimerIrqVr.lean`).
_IRQ_HV = ('    (hAs : AsidOff (L := L) Ω Sg s)\n',
           '    (hAs : AsidOff (L := L) Ω Sg s)\n'
           '    (hHv : IrqOk st s → R (hvA (L.curW s)) ∧ R (core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64))  -- a64\n'
           '    (hRv : L.mem s (runVcpuA (L.curW s)) = 0#u64)  -- a64\n')
_IRQ_TAB = ('PathObl.RdTab (L := L) R s)', 'PathObl.TabRd (L := L) R s)')
MODULES.update({
    'FootTimerIrqRG': {
        'imports': {'Fl4Proofs.P2.FootTimerIrqRSt': 'Fl4ProofsA64.P2.FootTimerIrqVr'},
        'subs': _IRQ_NUM + _IRQ_NX + _IRQ_L2,
        'text': [
            _IRQ_SQ, _IRQ_NXS, _IRQ_TAB, _IRQ_HV,
            ('hKr hTab hAs ', 'hKr hTab hAs hHv hRv '),
            ('open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt)',
             'open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt AsidOff vcpu.check.guard_nvm)  -- a64: P2/VmPre.lean, P2/AccessVcpu.lean'),
            ('  have hRV3 : PathObl.RdVm (L := L) R s3 (L.curW s) := by\n'
             '    refine ⟨vtR.1, vtR.2, ?_, ?_⟩\n'
             '    · show R (core.num.U64.wrapping_add (L.ksb s3) _)\n'
             '      rw [k3]\n'
             '      exact hKr\'\n'
             '    · refine fun hi\' hhi => ?_\n'
             '      have aT := hAs hi\' hhi\n'
             '      rw [k3, kS s3 w13 _ aT.1 (fun hin => aT.2.1 ((hS.all _ hcs).2.2 _ (h0.omega _ aT.1).1 hin))]\n'
             '      exact hTab\' hi\' hhi\n',
             '  -- a64: `set_vm_root`\'s read set `VmRootR` (x86_64 `RdVm`), by `irq_vmRootR`\n'
             '  have hRV3 : PathObl.VmRootR (L := L) R s3 (L.curW s) := by\n'
             '    refine irq_vmRootR hT hcT hN hcC h0.omega\n'
             '      (hS.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])) hAs k3\n'
             '      (fun hi\' hhi => ?_) ?_ (cR 3664#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) vtR\n'
             '      (hHv hok) ?_ (cR 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hKr\' hTab\'\n'
             '    · have aT := hAs hi\' hhi\n'
             '      exact kS s3 w13 _ aT.1 (fun hin => aT.2.1 ((hS.all _ hcs).2.2 _ (h0.omega _ aT.1).1 hin))\n'
             '    · rw [show runVcpuA (L.curW s) = core.num.U64.wrapping_add (L.curW s) 3672#u64 from rfl,\n'
             '        tc3 _ hcT 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp)]\n'
             '      exact hRv\n'
             '    · rw [stA_eq]; exact cR 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)\n'),
            ('Named premises: `hAs` [J] (P1 `AsidOff`: the ASID table and pool words are `Ω` words outside the SC frame `Sg`,\n'
             'as `AccessFastRR`\'s).\n-/',
             'Named premises: `hAs` [J] (P1 `AsidOff`: the ASID table and pool words are `Ω` words outside the SC frame `Sg`,\n'
             'as `AccessFastRR`\'s).\n\n'
             'AArch64 copy: `set_vm_root`\'s read set is `VmRootR` (`irq_vmRootR`, `P2/FootTimerIrqVr.lean`), which also\n'
             'holds the current thread\'s bound-VCPU word, `HIGH_VSPACE` slot, `STATE` and `RUN_VCPU`; `irq_accG_rr*` take\n'
             'two more premises: `hHv` [J] (the `HIGH_VSPACE` slot\'s words are readable, from `IrqLay.hv`) and `hRv` [J]\n'
             '(the current thread runs no VCPU, `RUN_VCPU = 0`, `IrqLay.rv`). `irqn::MAX` = 5375, `NEXT_IP` at 512;\n'
             '`sched_quiet` also reads `IPI_PENDING_HI`.\n-/'),
        ],
    },
})

# The case split, `irq_accG` and `PathObl.move` (`irq_move_acc` takes `hRv` [J], for the round-robin case's
# `set_vm_root`); `irqBody` is `P2/TimerProg.lean`'s; an accepted interrupt has `irq ≤ irqn::MAX = 5375`.
MODULES.update({
    'FootTimerIrqLP': {
        'subs': _IRQ_NUM,
        'drop': ['irqBody'],
        'text': [
            ('import Fl4Proofs.P2.FootTimerSetMv\n',
             'import Fl4Proofs.P2.FootTimerSetMv\nimport Fl4Proofs.P2.TimerProg  -- a64: `irqBody`\n'),
            _IRQ_TAB, _IRQ_HV,
            ('irq.val < 128 := by', 'irq.val < 5376 := by  -- a64: irqn::MAX = 5375'),
            ('hKr hTab hAs h\n', 'hKr hTab hAs hHv hRv h  -- a64\n'),
            ('    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s)\n    (hFm :',
             '    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s)\n'
             '    (hRv : L.mem s (runVcpuA (L.curW s)) = 0#u64)  -- a64: the round-robin case\'s `set_vm_root`\n'
             '    (hFm :'),
            ('(fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) hE.asid h\n',
             '(fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) hE.asid (fun _ => ⟨trivial, trivial⟩) hRv h  -- a64\n'),
            ('(`StLay`); `hF` / `hFm` (the fire case, p2j\'s line).\n-/',
             '(`StLay`); `hF` / `hFm` (the fire case, p2j\'s line).\n\n'
             'AArch64 copy: `irq_accG` passes `irq_accG_rr`\'s `hHv` / `hRv` (`P2/FootTimerIrqRG.lean`); `irq_move_acc`\n'
             'takes `hRv` [J] (the current thread\'s `RUN_VCPU` is 0, for the round-robin case\'s `set_vm_root`;\n'
             '`IrqLay.rv`); `irqBody` is `P2/TimerProg.lean`\'s; `irqn::MAX` = 5375.\n-/'),
        ],
    },
})

# Ownership of the timer interrupt's words. `IrqLay` (AArch64): the IRQ range is `irq < 5376`, the ASID table
# has 128 entries; two more [J] fields (Architect ruling 19:38Z): `hv`, the current thread's `HIGH_VSPACE` slot
# cap words lie in its own TCB slot (x86_64's `cs` covers offsets below 192 only), and `rv`, the current thread
# runs no VCPU (`RUN_VCPU = 0`). `irq_hv_rd` reads the `HIGH_VSPACE` words from `hv` (as `irq_rd_own`'s slot case).
MODULES.update({
    'FootTimerIrqOwn': {
        'text': [
            ('iq : irq.val < 128', 'iq : irq.val < 5376'),
            ('iqU : irq.val < 128', 'iqU : irq.val < 5376'),
            ('tab : ∀ hi : U64, hi.val < 2048', 'tab : ∀ hi : U64, hi.val < 128'),
            ('tabU : ∀ hi : U64, hi.val < 2048', 'tabU : ∀ hi : U64, hi.val < 128'),
            ('    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n',
             '    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n'
             '  /-- a64: the current thread\'s `HIGH_VSPACE` slot cap words (TCB offsets 192 / 200, the first 16 bytes of\n'
             '  its TCB slot 6; AArch64\'s `set_vm_root` reads them) lie in its own TCB slot [J]. -/\n'
             '  hv : ∀ k : U64, 192 ≤ k.val → k.val < 208 → ∃ p, region K (core.num.U64.wrapping_add (L.curW s) k) = .slot p ∧\n'
             '    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n'
             '  /-- a64: the current thread runs no VCPU (`RUN_VCPU = 0`) [J]. -/\n'
             '  rv : L.mem s (runVcpuA (L.curW s)) = 0#u64\n'),
            ('/-- **`PathObl.acc` for the timer interrupt**',
             '/-- a64: **the current thread\'s `HIGH_VSPACE` slot words are readable** (`MaxR`, from `IrqLay.hv`, as\n'
             '`irq_rd_own`\'s slot case). -/\n'
             'theorem irq_hv_rd {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)\n'
             '    (hY : IrqLay K st Nt irq s) {lk : S → U64 → Prop} :\n'
             '    MaxR K st lk s (hvA (L.curW s)) ∧ MaxR K st lk s (core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64) := by\n'
             '  have h0 := hI.1.choose_spec.choose_spec\n'
             '  have ht\' := h0.tcbs _ h0.curT\n'
             '  have one : ∀ k : U64, 192 ≤ k.val → k.val < 208 → k.val % 8 = 0 →\n'
             '      MaxR K st lk s (core.num.U64.wrapping_add (L.curW s) k) := by\n'
             '    intro k h1 h2 h8\n'
             '    obtain ⟨p, hr, hts, hlt⟩ := hY.hv k h1 h2\n'
             '    refine ⟨Or.inr ?_, field_aligned ht\' (by omega) h8, hL.nu (by rw [hr]; intro e; cases e)⟩\n'
             '    unfold GateOnly\n'
             '    simp only [own, hr, slotOwner]\n'
             '    rw [if_neg (by omega), if_pos hts]\n'
             '  have e8 : core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 200#u64 := by\n'
             '    rw [hvA_eq]; exact wadd_wadd ht\' (by simp) (by simp) (by simp)\n'
             '  rw [e8, hvA_eq]\n'
             '  exact ⟨one 192#u64 (by simp) (by simp) (by simp), one 200#u64 (by simp) (by simp) (by simp)⟩\n\n'
             '/-- **`PathObl.acc` for the timer interrupt**'),
            ('    hE.asid hF h\n', '    hE.asid (fun _ => irq_hv_rd hI hL hY) hY.rv hF h  -- a64\n'),
            ('`st_rd_own`\'s); `IrqEntK.lay` [J] / `asid` [J]; `hF` (the fire case, p2j\'s line).\n-/',
             '`st_rd_own`\'s); `IrqEntK.lay` [J] / `asid` [J]; `hF` (the fire case, p2j\'s line).\n\n'
             'AArch64 copy: `IrqLay` has the IRQ range `irq < 5376` and a 128-entry ASID table, and two more [J] fields:\n'
             '`hv` (the current thread\'s `HIGH_VSPACE` slot cap words, TCB offsets 192 / 200, lie in its own TCB slot;\n'
             'AArch64\'s `set_vm_root` reads them) and `rv` (the current thread runs no VCPU, `RUN_VCPU = 0`); `irq_hv_rd`\n'
             'reads the `HIGH_VSPACE` words from `hv`.\n-/'),
        ],
    },
})

# The declined runs and the fire-case reads (`may_run_here` also reads the bound-VCPU word, already in x86_64's
# read sets `MayRdC` / the `guardC` premises; `sched_quiet` also `IPI_PENDING_HI`; `READY_QUEUES` at 176), the
# obligation, `LocalPath` (`irq_move_acc` takes `IrqLay.rv`), the `IsProg` / `NoZero` discharge (`irq_isProg` /
# `irq_noZero` are `P2/TimerProg.lean`'s) and `ReadOnce`. `TmOnce`'s SlJ members (`irq_hroJ3`, `irq_pathsJ3G2*`,
# `irq_pathsKG2_startAt`, over x86_64's slot-lookup glue and P3's `SlJAt`) are left out: AArch64 has no P3.
_IRQ_MRH = ('PathObl.obj.Tcb.sc.guard t s h5, eq_of_spec_fd (obj.Tcb.sc.spec s t)]',
            'vcpu.bound.guardT s t h4, PathObl.obj.Tcb.sc.guard t s h5,  -- a64: the bound-VCPU word\n'
            '    eq_of_spec_fd (obj.Tcb.sc.spec s t)]')
_IRQ_DECDOC = ('AArch64 copy: `may_run_here` also reads the bound-VCPU word (in the read sets already), `sched_quiet` also\n'
               '`IPI_PENDING_HI`; `irqn::MAX` = 5375, `READY_QUEUES` at node offset 176.\n-/')
MODULES.update({
    'FootTimerIrqFC': {
        'subs': [('168', '176')],
        'text': [_IRQ_MRH,
                 ('`H`: `fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n-/',
                  '`H`: `fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n\n' + _IRQ_DECDOC)],
    },
    'FootTimerIrqDec': {
        'subs': _IRQ_NUM,
        'text': [
            _IRQ_MRH,
            ('    rD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n',
             '    rD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
             '    ' + _IPI_HI_R + ']  -- a64\n'),
            ('(fun _ hp ha hr hf => mk ⟨hp, ha, hL.nu hr⟩ (Or.inr (Or.inl hf)))',
             '(fun _ hp ha hr _ hf => mk ⟨hp, ha, hL.nu hr⟩ (Or.inr (Or.inl hf)))'),
            ('`fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n-/',
             '`fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n\n' + _IRQ_DECDOC),
        ],
    },
    'FootTimerIrqObl': {
        'text': [
            ('irq_move_acc ar hA hK hUO hp hE.k (hFm', 'irq_move_acc ar hA hK hUO hp hE.k hE.ent.ly.rv (hFm'),
            ('  interp_guard interp_to_mguard StepOK)\n',
             '  interp_guard interp_to_mguard StepOK)\n'
             'open Fl4Proofs.P2.PathObl (AsidOff irqBody)  -- a64: P2/VmPre.lean, P2/TimerProg.lean\n'),
            ('at the canonical instantiation `Nt = H.ntfns`).\n-/',
             'at the canonical instantiation `Nt = H.ntfns`).\n\n'
             'AArch64 copy: `IrqLay` [J] also holds `hv` (the current thread\'s `HIGH_VSPACE` slot words) and `rv` (the\n'
             'current thread runs no VCPU), for the round-robin case\'s `set_vm_root` (`P2/FootTimerIrqOwn.lean`).\n-/'),
        ],
    },
    'ProgGenTmLP': {
        'imports': {'Fl4Proofs.P2.ProgGenTmTop': 'Fl4ProofsA64.P2.TimerProg'},
        'drop': ['irq_isProg', 'irq_noZero'],
    },
    'TmOnce': {
        'imports': {'Fl4Proofs.P2.ProgGenWire': 'Fl4ProofsA64.P2.ProgGenTmLP'},
        'drop': ['irq_hroJ3', 'irq_pathsJ3G2', 'irq_pathsJ3G2_startAt', 'irq_pathsKG2_startAt'],
        'text': [
            ('open Fl4Proofs.P2.PathObl (SlJAt IrqPreK irqPreK_of_chain)\n', ''),
            ('  stays the glue\'s (`SlJAt K σ` and the memory agreement at the start state).\n-/',
             '  stays the glue\'s (`SlJAt K σ` and the memory agreement at the start state).\n\n'
             'AArch64 copy: `irq_once_alt`, `irq_hro` and `irq_localPathG2` only; the SlJ members `irq_hroJ3`,\n'
             '`irq_pathsJ3G2`, `irq_pathsJ3G2_startAt`, `irq_pathsKG2_startAt` are left out (x86_64\'s slot-lookup glue and\n'
             'P3\'s `SlJAt`, which AArch64 lacks).\n-/'),
        ],
    },
})

# --- P2-A64E ---
# The generic cut tools of x86_64's `E2EVCut` (`AgOff`, `sim_off`, `sim_offM`, `sim_offO`, `guard_of_within`,
# `mguard_of_withinM`; no extracted code, no VCPU word): the AArch64 cut lift `P2/E2EVCutA.lean` uses them.
MODULES.update({
    'E2EVCut': {
        'imports': {'Fl4Proofs.P2.E2EVUser': 'Fl4ProofsA64.P2.E2E'},
        'text': [
            ('open fl4_core Fl4Proofs.P1 Fl4Proofs.P2.PathObl Fl4Proofs.P2.E2E Fl4Proofs.P2.OwnMapV\n',
             'open fl4_core Fl4Proofs.P1 Fl4Proofs.P2.PathObl Fl4Proofs.P2.E2E\n'),
            ('For an *accepting* entry the alternative\'s run is the accepted run\'s trace (it reads only `RS` words, equal at\n`s\'\'`), so `AvoidV` needs nothing about it.\n-/',
             'For an *accepting* entry the alternative\'s run is the accepted run\'s trace (it reads only `RS` words, equal at\n`s\'\'`), so `AvoidV` needs nothing about it.\n\n'
             'AArch64 copy: the generic part only (every declaration here is about `SProg` runs and `AgOff`, no ownership\n'
             'map); the AArch64 cut lift over rules 7 and 8 is `P2/E2EVCutA.lean`.\n-/'),
        ],
    },
})

# Line p2a64t gen 8 (AArch64 local timer): the timer interrupt's fire case (x86_64 `FootTimerFire*` and the fire-side
# `FootTimerIrqLPW` / `LPP`). AArch64 deltas beyond the gen-6 rule set (`irqn::MAX`, `ks::NODES`, `NEXT_IP` at 512,
# `IPI_PENDING_HI` at node offset 128, `vcpu.check.guard_nvm` and `irqBody` of A64 `PathObl`): the x86_64 P1 helpers
# `send_signal.tagree` / `set_active.tm` / `FreeCd` are `P2/FootTimerFirePre.lean` (`FreeCd` as `FireFreeCd`);
# AArch64's SC donation needs the woken thread's `RUN_VCPU` 0, so `send_signal.tagree` / `tinvF` take P1's
# [J] `RunVcpuInv` (`hRV`), threaded beside the IPC-buffer placement `BufAt` (`hBA`) from the state after
# `handle_interrupt` (`timer.remove.rvi` across `remove`); `BADGE` is `X0` (x86_64 `RDI`).
_FIRE_NVM = ('open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt bind_guard_congr)',
             'open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt bind_guard_congr vcpu.check.guard_nvm)  -- a64')
_FIRE_GC = [('sched.is_schedulable.guardC', 'sched.is_schedulable.guardCF'),
            ('sched.schedule_tcb.guardC', 'sched.schedule_tcb.guardCF')]
_FIRE_RDI = [('layout.reg.RDI', 'layout.reg.X0')]
_FIRE_RVDOC = ('No named premises.\n-/',
               'No named premises.\n\n'
               'AArch64 copy: the waking signal\'s `send_signal.tagree` / `tinvF` take P1\'s [J] `RunVcpuInv` (`hRV`: the woken\n'
               'thread runs no VCPU, for AArch64\'s SC donation), a hypothesis here beside `BufAt` (`hBA`).\n-/')
_FIRE_RV3 = ('    (hBA : BufAt st T Cs H Sg Scs Z U s3)\n',
             '    (hBA : BufAt st T Cs H Sg Scs Z U s3)\n'
             '    (hRV : RunVcpuInv st T s3)  -- a64: the woken thread runs no VCPU\n')
_FIRE_RVA = ('      BufAt st T Cs H Sg Scs Z U s3)\n    (hSwT',
             '      BufAt st T Cs H Sg Scs Z U s3)\n'
             '    (hRVa : ∀ s2 a2 s3 a3, interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →\n'
             '      RunVcpuInv st T s3)  -- a64: the woken thread runs no VCPU\n    (hSwT')
_FIRE_RVAC = ("(hBA _ _ _ _ ehi') hSwT", "(hBA _ _ _ _ ehi') (hRVa _ _ _ _ ehi') hSwT  -- a64")
MODULES.update({
    'FootTimerFireQ': {},
    'FootTimerFireLk': {},
    'FootTimerFireLkO': {},
    'FootTimerFireC': {},
    'FootTimerFireNx': {},
    'FootTimerFireSch': {},
    'FootTimerFireSw': {},
    # renamed: P2-A64V defines `PathObl.sched.is_schedulable.guardC` / `PathObl.sched.schedule_tcb.guardC`
    'FootTimerFireW': {'subs': _FIRE_GC},
    'FootTimerFireSig': {},
    'FootTimerFireT': {},
    # `L2_BITMAP` at node offset 144 (x86_64 136)
    'FootTimerFireRq': {'subs': _IRQ_L2},
    'FootTimerFireSt': {
        'imports': {'Fl4Proofs.P1.TimerRBSig': 'Fl4ProofsA64.P2.FootTimerFirePre'},
        'text': [
            _FIRE_RVDOC,
            ('(hTI : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n',
             '(hTI : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n'
             '    (hRV : RunVcpuInv st T X)  -- a64: the woken thread runs no VCPU\n'),
            ('  have BA1 : BufAt st T Cs H Sg Scs Z U X1 := hBA.of_fr F1\n',
             '  have BA1 : BufAt st T Cs H Sg Scs Z U X1 := hBA.of_fr F1\n'
             '  have RV1 := timer.remove.rvi X p.tm hTI hRV htW  -- a64\n'
             '  rw [hrm, WP.spec_ok] at RV1\n'),
            ('(hNt _ hnN) BA1.1 BA1.2\n', '(hNt _ hnN) BA1.1 BA1.2 RV1  -- a64\n'),
        ],
    },
    'FootTimerFireP': {
        'subs': _IRQ_NUM,
        'text': [('      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n  have gtdue',
                  '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
                  '      ' + _IPI_HI_R + '  -- a64\n  have gtdue')],
    },
    'FootTimerFireNw': {'subs': _IRQ_NUM + _IRQ_NX, 'text': [_IRQ_NXS, _FIRE_NVM,
        ('import Fl4Proofs.P2.FootTimerFireSch\n',
         'import Fl4Proofs.P2.FootTimerFireSch\nimport Fl4ProofsA64.P1.QueueReset  -- a64: `epTSA_val\'` (x86_64: via P1)\n')]},
    'FootTimerFireOwn': {},
    'FootTimerFireRs': {'subs': _IRQ_NX, 'text': [_IRQ_NXS, _FIRE_NVM]},
    'FootTimerFireLoc': {},
    'FootTimerFireWk': {'subs': _FIRE_RDI + _FIRE_GC},
    'FootTimerFireWt': {},
    'FootTimerFireWf': {'subs': _FIRE_RDI},
    'FootTimerFireWc': {},
    'FootTimerFireWs': {'subs': _FIRE_RDI},
    'FootTimerFireWr': {'subs': _FIRE_RDI},
    'FootTimerFirePk': {},
    'FootTimerFireWp': {},
    'FootTimerFireWa': {
        'subs': _FIRE_RDI,
        'text': [
            _FIRE_RVDOC,
            ('(hTX : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n',
             '(hTX : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n'
             '    (hRV : RunVcpuInv st T X)  -- a64: the woken thread runs no VCPU\n'),
            ('hHN hBA.1 hBA.2\n', 'hHN hBA.1 hBA.2 hRV  -- a64\n'),
        ],
    },
    'FootTimerFireWe': {
        'text': [
            _FIRE_RVDOC,
            ('(hTX : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n',
             '(hTX : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hBA : BufAt st T Cs H Sg Scs Z U X)\n'
             '    (hRV : RunVcpuInv st T X)  -- a64: the woken thread runs no VCPU\n'),
            ('  have BA1 : BufAt st T Cs H Sg Scs Z U X1 := hBA.of_fr F1\n',
             '  have BA1 : BufAt st T Cs H Sg Scs Z U X1 := hBA.of_fr F1\n'
             '  have RV1 := timer.remove.rvi X TM hTX\' hRV hTMT  -- a64\n'
             '  rw [eX1, WP.spec_ok] at RV1\n'),
            ('hT1 BA1 hNN', 'hT1 BA1 RV1 hNN'),
            ('(hNt N hNN) BA1.1 BA1.2)', '(hNt N hNN) BA1.1 BA1.2 RV1)'),
            ('fire_stop_sig hA hTX\' hBA hNt', 'fire_stop_sig hA hTX\' hBA hRV hNt'),
        ],
    },
    'FootTimerFireAw': {
        'subs': _IRQ_NUM,
        'text': [
            _FIRE_RVDOC, _FIRE_RV3,
            # the bitmap / ready-queue node words: from 136 up (AArch64's `IPI_PENDING_HI` is at 128)
            ('    (nY : ∀ o : U64, 128 ≤ o.val → o.val < 4288 → o.val % 8 = 0 →\n',
             '    (nY : ∀ o : U64, 136 ≤ o.val → o.val < 4288 → o.val % 8 = 0 →  -- a64: 128->136\n'),
            ('    have nY\' : ∀ o : U64, 128 ≤ o.val → o.val < 4288 → o.val % 8 = 0 →\n',
             '    have nY\' : ∀ o : U64, 136 ≤ o.val → o.val < 4288 → o.val % 8 = 0 →  -- a64: 128->136\n'),
            ('(p := p) hT3 hBA hNt', '(p := p) hT3 hBA hRV hNt'),
            ('ehi hBA (fun Y', 'ehi hBA hRV (fun Y'),
        ],
    },
    'FootTimerFirePe': {},
    'FootTimerFireTk': {'text': [_FIRE_RVDOC, _FIRE_RV3, ('ehi hBA (fun Y', 'ehi hBA hRV (fun Y')]},
    'FootTimerFireAk': {'text': [_FIRE_RVA, _FIRE_RVAC]},
    'FootTimerFireMk': {'text': [_FIRE_RVA, _FIRE_RVAC]},
    'FootTimerIrqLPW': {'text': [('open Fl4Proofs.P2.PathObl (guard mguard IsProg NoZero StepOK)',
                                  'open Fl4Proofs.P2.PathObl (guard mguard IsProg NoZero StepOK irqBody)  -- a64')]},
    'FootTimerIrqLPP': {'text': [
        ('open Fl4Proofs.P2.PathObl (guard mguard gd IsProg NoZero StepOK)',
         'open Fl4Proofs.P2.PathObl (guard mguard gd IsProg NoZero StepOK irqBody)  -- a64'),
        ('        BufAt st T Cs H Sg Scs Z U s3)\n    (hSwT :',
         '        BufAt st T Cs H Sg Scs Z U s3)\n'
         '    (hRVa : ∀ s a, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a → ¬ NoWake st s →\n'
         '      ∀ s2 a2 s3 a3, interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) → RunVcpuInv st T s3)  -- a64\n'
         '    (hSwT :'),
        ('hOL hPL hU (hSwT s hE)', 'hOL hPL hU (hRVa s a hE hf hw) (hSwT s hE)'),
        ('hOL hPL hU (hSwTm s hE)', 'hOL hPL hU (hRVa s a hE hf hw) (hSwTm s hE)'),
        ('-/\nimport Fl4Proofs.P2.FootTimerFireMk',
         '\nAArch64 copy: `hRVa` [P] (P1\'s [J] `RunVcpuInv` after `handle_interrupt` on a waking fire run: the woken thread\n'
         'runs no VCPU, for AArch64\'s SC donation in `send_signal`; beside `hBA`).\n'
         '-/\nimport Fl4Proofs.P2.FootTimerFireMk'),
    ]},
    # the switch tail (not yet the `schedule` switch block `Sy2` / `Sy`): `send_pending` clears both words of the
    # `IPI_PENDING` pair (`IPI_PENDING_HI` at node offset 128, a `LowFree` word on AArch64)
    'FootTimerFireSwT': {},
    'FootTimerFireSx': {
        'subs': _IRQ_NX + [('FreeCd', 'FireFreeCd'), ('P.tcb_nfree', 'P.tcb_nfreeF'), ('P.cur_nfree', 'P.cur_nfreeF')],
        'text': [
            _IRQ_NXS, _FIRE_NVM,
            ('    (Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) fun r w6\' => ?_\n',
             '    (Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)\n'
             '    (Or.inr ⟨layout.node.IPI_PENDING_HI, by simp [layout.node.IPI_PENDING_HI, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) fun r w6\' => ?_  -- a64: IPI_PENDING_HI\n'),
            ('exact hBn _ (by simp [layout.node.IPI_PENDING, LowFree])))\n',
             'exact hBn _ (by simp [layout.node.IPI_PENDING, LowFree]))\n'
             '    (by rw [w5.2.1, cX, nodeAt_of_ksb (w5.1.trans kX)]; exact hBn _ (by simp [layout.node.IPI_PENDING_HI, LowFree])))  -- a64\n'),
        ],
    },
    # P1's `QFoot` (AArch64): the queue / bitmap node words from 136 up, the `IPI_PENDING` pair 120 / 128
    'FootTimerFireSy0': {'text': [
        ('    (h : L.QFoot s W c (128 ≤ ·) t b) : SWN st T s b := by\n',
         '    (h : L.QFoot s W c (136 ≤ ·) t b) : SWN st T s b := by  -- a64: 128->136\n'),
        ('  · exact Or.inr ⟨o, Or.inr (Or.inr (Or.inr ho)), ho1, ho2, by rw [e, hc]⟩\n',
         '  · exact Or.inr ⟨o, Or.inr (Or.inr (Or.inr (by omega))), ho1, ho2, by rw [e, hc]⟩  -- a64: 136 ≤ o\n'),
        ('  · exact Or.inr ⟨o, Or.inr (Or.inr (Or.inl ho)), ho1, ho2, e⟩\n',
         '  · exact Or.inr ⟨o, Or.inr (Or.inr (ho.imp_right fun h => by omega)), ho1, ho2, e⟩  -- a64: 120 or 128\n'),
    ]},
    'FootTimerFireSy1': {'subs': [('13568', '223488')]},
})

# Line p2a64t gen 9 (AArch64 local timer): `schedule`'s switch block to the woken thread (x86_64 `FootTimerFireSy2` /
# `FootTimerFireSy`). AArch64's `switch_to_thread y` runs `set_vm_root y`, whose read set `VmRootR` (P2-A64's
# `P2/AccessVmRoot.lean`) for a thread running no VCPU is `y`'s bound-VCPU word, VTABLE and HIGH_VSPACE slots, STATE
# and RUN_VCPU, the kernel root and the ASID table (`TabRd`, 128 entries; x86_64 `RdTab`, 2048). So `SwAcc` carries, per
# thread of this core, `RUN_VCPU = 0 → VmRootR` (kept along `SWN` by `VmRootR.keep`: `SWN` writes no `RUN_VCPU` and no
# ASID word), and the switch steps take `RUN_VCPU = 0` of the thread switched to: `sw_guard` of `t`, `choose_guard` of
# the head of the highest ready queue, `schedSw_guard` of the current thread, `w` and the old head of the highest queue
# (`hrvC`; the chosen head is one of them by Sy1's `pick_cases`). `aw_tail_sw*` supply `hrvC` from P1's [J]
# `RunVcpuInv` at the entry state `s` (`hRVs`: `w` is blocked at `s`, the old head is not `TS_RUNNING_VM` at `s` by
# `AwFacts`' top facts; `AwFacts` keeps every `RUN_VCPU` word) and, for the current thread, `hrv0` (`IrqLay.rv`; for
# `aw_tail_sw` from `may_run_here`'s non-VM fact); the HIGH_VSPACE words are `hSlotH` (the caller's `SlotLay`), the
# `VmRootR` at `Y` is gen 6's `irq_vmRootR`. `fire_tail_wk2_core` (x86_64 lvm gen 10, used by x86_64's VM-exit timer
# path only) is left out.
_SY_RVZ = ('    (hrvC : ∀ x, (x = L.curW Y ∨ x = w ∨ ∃ h : U64, h.val < 256 ∧ Q (L.cpu Y) h ≠ [] ∧\n'
           '      (∀ p : U64, p.val < 256 → Q (L.cpu Y) p ≠ [] → p.val ≤ h.val) ∧ x = (Q (L.cpu Y) h).headD 0#u64) →\n'
           '      L.mem Y (runVcpuA x) = 0#u64) :  -- a64: the threads switched to run no VCPU\n')
_SY_HV = ('    (hSlotH : ∀ y, LocT st T s y → R (hvA y) ∧ R (core.num.U64.wrapping_add (hvA y) 8#u64))  -- a64\n'
          '    (hRVs : RunVcpuInv st T s)  -- a64: [J] at the entry state\n')
MODULES.update({
    'FootTimerFireSy2': {
        'subs': [('2048', '128')],
        'text': [
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `switch_to_thread y` reads `set_vm_root y`\'s words `VmRootR` (`P2/AccessVmRoot.lean`; x86_64 `RdVm`),\n'
             'which for a thread running no VCPU are its bound-VCPU word, VTABLE / HIGH_VSPACE slots, STATE, RUN_VCPU, the\n'
             'kernel root and the ASID table (`TabRd`, 128 entries). `SwAcc` holds, per thread of this core, `RUN_VCPU = 0 →\n'
             'VmRootR` (kept along `SWN` by `VmRootR.keep`); `sw_guard` / `choose_guard` / `schedSw_guard` take the\n'
             '`RUN_VCPU = 0` of the thread switched to (`hrv`, `hrvH`, `hrvC`: the current thread, `w`, the old head of the\n'
             'highest queue, by `pick_cases`). Hypotheses, not premises.\n-/'),
            ('import Fl4Proofs.P2.FootTimerIrqApp\n',
             'import Fl4Proofs.P2.FootTimerIrqApp\nimport Fl4ProofsA64.P2.AccessVmTail  -- a64: `VmRootR.keep`\n'),
            ('    R (vtA y) ∧ R (core.num.U64.wrapping_add (vtA y) 8#u64)) ∧\n',
             '    R (vtA y) ∧ R (core.num.U64.wrapping_add (vtA y) 8#u64) ∧\n'
             '    (L.mem Y (runVcpuA y) = 0#u64 → PathObl.VmRootR (L := L) R Y y)) ∧  -- a64: set_vm_root\'s words\n'),
            ('  R (krA (L := L) Y) ∧ PathObl.RdTab (L := L) R Y\n',
             '  R (krA (L := L) Y) ∧ PathObl.TabRd (L := L) R Y  -- a64: RdTab\n'),
            ('  refine ⟨fun o ho h8 => by rw [eN]; exact h1 o ho h8, fun y hy ha => h2 y hy ?_, by rw [hW.1]; exact h3,\n'
             '    by rw [hW.1]; exact h4, by unfold krA; rw [hW.1]; exact h5, fun hi hhi => ?_⟩\n'
             '  · have e : L.mem Z (affA y) = L.mem Y (affA y) := by\n'
             '      unfold affA\n'
             '      exact hW.mem_eq (field_aligned (hT y hy) (by simp) (by simp))\n'
             '        (swn_tcb hT hN hy (by simp) (by simp) (by simp) (by simp))\n'
             '    rw [← e, ha, hW.2.1]\n',
             '  -- a64: the ASID table words and every thread\'s `RUN_VCPU` are outside `SWN`\n'
             '  have eAt : ∀ hi : U64, hi.val < 128 → L.mem Z (atAF (L.ksb Y) hi) = L.mem Y (atAF (L.ksb Y) hi) :=\n'
             '    fun hi hhi => hW.mem_eq (hAt hi hhi).1 (swn_out hT hN hq.cur (hAt hi hhi))\n'
             '  refine ⟨fun o ho h8 => by rw [eN]; exact h1 o ho h8, fun y hy ha => ?_, by rw [hW.1]; exact h3,\n'
             '    by rw [hW.1]; exact h4, by unfold krA; rw [hW.1]; exact h5, fun hi hhi => ?_⟩\n'
             '  · have e : L.mem Z (affA y) = L.mem Y (affA y) := by\n'
             '      unfold affA\n'
             '      exact hW.mem_eq (field_aligned (hT y hy) (by simp) (by simp))\n'
             '        (swn_tcb hT hN hy (by simp) (by simp) (by simp) (by simp))\n'
             '    have erv : L.mem Z (runVcpuA y) = L.mem Y (runVcpuA y) := by\n'
             '      unfold runVcpuA\n'
             '      exact hW.mem_eq (field_aligned (hT y hy) (by simp) (by simp))\n'
             '        (swn_tcb hT hN hy (by simp) (by simp) (by simp) (by simp))\n'
             '    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := h2 y hy (by rw [← e, ha, hW.2.1])\n'
             '    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, fun hrv =>\n'
             '      (c12 (by rw [← erv]; exact hrv)).keep hW.1 hrv eAt⟩\n'),
            ('    (ha : L.mem Z (affA t) = L.cpu Z) (hdq : sched.dequeue gS Z t = sched.dequeue st Z t) :\n'
             '    sched.switch_to_thread gS ar Z a t = sched.switch_to_thread st ar Z a t := by\n'
             '  obtain ⟨nRW, lRW, -, -, hKr, hTab⟩ := hacc\n'
             '  have l := lRW t ht ha\n'
             '  refine sched.switch_to_thread.guard hA Z a t ⟨l.2.2.2.2.2.2.2.2.2.1, l.2.2.2.2.2.2.2.2.2.2, hKr, hTab⟩ hdq\n',
             '    (ha : L.mem Z (affA t) = L.cpu Z) (hrv : L.mem Z (runVcpuA t) = 0#u64)  -- a64\n'
             '    (hdq : sched.dequeue gS Z t = sched.dequeue st Z t) :\n'
             '    sched.switch_to_thread gS ar Z a t = sched.switch_to_thread st ar Z a t := by\n'
             '  obtain ⟨nRW, lRW, -⟩ := hacc\n'
             '  have l := lRW t ht ha\n'
             '  refine sched.switch_to_thread.guard hA Z a t (l.2.2.2.2.2.2.2.2.2.2.2 hrv) hdq  -- a64: VmRootR\n'),
            ('    (hd0 : L.mem Z (core.num.U64.wrapping_add (L.ksb Z) layout.ks.DOMAIN_TIME) ≠ 0#u64) :\n',
             '    (hd0 : L.mem Z (core.num.U64.wrapping_add (L.ksb Z) layout.ks.DOMAIN_TIME) ≠ 0#u64)\n'
             '    (hrvH : ∀ h : U64, h.val < 256 → Q (L.cpu Z) h ≠ [] →\n'
             '      (∀ p : U64, p.val < 256 → Q (L.cpu Z) p ≠ [] → p.val ≤ h.val) →\n'
             '      L.mem Z (runVcpuA ((Q (L.cpu Z) h).headD 0#u64)) = 0#u64) :  -- a64: the head runs no VCPU\n'),
            ('  obtain ⟨h\', hh\', hne\', -, hl1, hhp, ehd, -⟩ := choose_head',
             '  obtain ⟨h\', hh\', hne\', hmax\', hl1, hhp, ehd, -⟩ := choose_head'),
            ('  exact sw_guard hA a _ hZ hacc\' hxT hxa (deq_guard_head _ hZ hacc\' hxT hxa hh\' hxp rfl)\n',
             '  exact sw_guard hA a _ hZ hacc\' hxT hxa (by rw [ehd]; exact hrvH _ hh\' hne\' hmax\')  -- a64\n'
             '    (deq_guard_head _ hZ hacc\' hxT hxa hh\' hxp rfl)\n'),
            ('    (rSt : R (stA (L.curW Y))) (rSc : R (scA (L.curW Y))) (rM : R (maxA (L.mem Y (scA (L.curW Y))))) :\n',
             '    (rSt : R (stA (L.curW Y))) (rSc : R (scA (L.curW Y))) (rM : R (maxA (L.mem Y (scA (L.curW Y)))))\n'
             + _SY_RVZ),
            ('  obtain ⟨Q4, hq4, W4, -, hc4, hsub⟩ := requeue_run (w := w) Y hq hca hwas h4\n'
             '  have acc4 := swacc_mono hq hAt W4 hacc\n',
             '  obtain ⟨Q4, hq4, W4, hg4, hc4, hsub⟩ := requeue_run (w := w) Y hq hca hwas h4\n'
             '  have acc4 := swacc_mono hq hAt W4 hacc\n'
             '  -- a64: `RUN_VCPU` is outside `SWN`\n'
             '  have rvZ : ∀ {Z : S} {x : U64}, x ∈ T → WritesIn st Y Z (SWN st T Y) →\n'
             '      L.mem Z (runVcpuA x) = L.mem Y (runVcpuA x) := fun hx hZ => by\n'
             '    unfold runVcpuA\n'
             '    exact hZ.mem_eq (field_aligned (hT _ hx) (by simp) (by simp))\n'
             '      (swn_tcb hT hN hx (by simp) (by simp) (by simp) (by simp))\n'),
            ('      WritesIn st s4 s5 (SWN st T s4) → Q5 (L.cpu Y) (L.mem s4 (prioA w)) ≠ [] →\n',
             '      WritesIn st s4 s5 (SWN st T s4) → Q5 (L.cpu Y) (L.mem s4 (prioA w)) ≠ [] →\n'
             '      Grow (Q (L.cpu Y)) (Q5 (L.cpu Y)) (L.curW Y) w →  -- a64\n'),
            ('    intro s5 Q5 hq5 W5 hne5\n', '    intro s5 Q5 hq5 W5 hne5 hg5\n'),
            ('    exact choose_guard hA a hq6 (swacc_mono hq hAt W46 hacc) hp4 (by rw [W46.2.1]; exact hne5)\n'
             '      (hdtZ s6 W46)\n',
             '    refine choose_guard hA a hq6 (swacc_mono hq hAt W46 hacc) hp4 (by rw [W46.2.1]; exact hne5)\n'
             '      (hdtZ s6 W46) fun h hh hne hmax => ?_\n'
             '    -- a64: the chosen head is the current thread, `w` or the old head (`pick_cases`)\n'
             '    rw [W46.2.1] at hne hmax ⊢\n'
             '    have hm := headD_mem hne 0#u64\n'
             '    rw [rvZ (hq5.memT hq5.cur hh (by rw [W45.2.1]; exact hm)) W46]\n'
             '    exact hrvC _ (pick_cases hg5 hh hne hmax rfl)\n'),
            ('    (sw_guard hA a w hq4 acc4 hw ha4 (deq_guard_unq s4 w lw4.1 hwq4))\n',
             '    (sw_guard hA a w hq4 acc4 hw ha4 (by rw [rvZ hw W4]; exact hrvC w (Or.inr (Or.inl rfl)))  -- a64\n'
             '      (deq_guard_unq s4 w lw4.1 hwq4))\n'),
            ('    exact tail s5 _ h5.2 h5.1 (app_ne (by rw [ha4, W4.2.1]) (fun hd => (hq4.queued w hw).1 hd))\n',
             '    exact tail s5 _ h5.2 h5.1 (app_ne (by rw [ha4, W4.2.1]) (fun hd => (hq4.queued w hw).1 hd))\n'
             '      (grow_app hg4 (Or.inr rfl) (by rw [ha4, W4.2.1]))  -- a64\n'),
            ('    exact tail s5 _ h5.2 h5.1 (enq_ne (by rw [ha4, W4.2.1]) (fun hd => (hq4.queued w hw).1 hd))\n',
             '    exact tail s5 _ h5.2 h5.1 (enq_ne (by rw [ha4, W4.2.1]) (fun hd => (hq4.queued w hw).1 hd))\n'
             '      (grow_enq hg4 (Or.inr rfl) (by rw [ha4, W4.2.1]))  -- a64\n'),
        ],
    },
    'FootTimerFireSy': {
        'drop': ['fire_tail_wk2_core'],
        'subs': [('2048', '128'), ('13568', '223488')],
        'text': [
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: the switch block\'s `set_vm_root` reads `VmRootR` (`P2/FootTimerFireSy2.lean`); `aw_tail_sw*` /\n'
             '`fire_tail_wk2` take `hSlotH` (the HIGH_VSPACE slot words of this core\'s threads in `R`, beside `hSlot`) and\n'
             'P1\'s [J] `RunVcpuInv` at the entry state (`hRVs`: the woken thread is blocked at `s`, the old head of the highest\n'
             'queue is not `TS_RUNNING_VM` at `s`, and `AwFacts` keeps every `RUN_VCPU` word), `aw_tail_sw_core` also `hrv0`\n'
             '(the current thread runs no VCPU, `IrqLay.rv`; `aw_tail_sw` derives it from `may_run_here`); `fire_tail_wk2`\n'
             'takes `hRV` at `s3` for `fire_wk_aw`. The ASID table is `TabRd` (128 entries). `fire_tail_wk2_core` (x86_64\n'
             'lvm gen 10, used only by x86_64\'s VM-exit timer path) is left out.\n-/'),
            ('import Fl4Proofs.P2.FootTimerFireSy2\n',
             'import Fl4Proofs.P2.FootTimerFireSy2\nimport Fl4ProofsA64.P2.FootTimerIrqVr  -- a64: `irq_vmRootR`\n'),
            ('open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt bind_guard_congr)',
             'open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt bind_guard_congr AsidOff)  -- a64: P2/VmPre.lean'),
            # aw_tail_sw_core: header
            ('    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s)\n'
             '    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)\n'
             '    (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)\n',
             '    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s)\n' + _SY_HV +
             '    (hrv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64)  -- a64: `IrqLay.rv`\n'
             '    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)\n'
             '    (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)\n'),
            ('  have stY : ∀ y ∈ T, y ≠ w → L.mem Y (stA y) = L.mem s (stA y) := fun y hy hyw => by\n',
             '  have rvY : ∀ y ∈ T, L.mem Y (runVcpuA y) = L.mem s (runVcpuA y) := fun y hy => by  -- a64\n'
             '    unfold runVcpuA; exact tY y hy _ (by simp) (by simp) (Or.inr (by simp)) (by simp) (by simp) (fun _ => by simp)\n'
             '  have stY : ∀ y ∈ T, y ≠ w → L.mem Y (stA y) = L.mem s (stA y) := fun y hy hyw => by\n'),
            ('      exact ⟨i1, i2, a1, d1, q1, n1, n2, p1, p2, (hSlot y hl).1, (hSlot y hl).2⟩\n',
             '      exact ⟨i1, i2, a1, d1, q1, n1, n2, p1, p2, (hSlot y hl).1, (hSlot y hl).2, fun hrvY =>  -- a64: VmRootR\n'
             '        irq_vmRootR hT hy hN hcC h0.omega\n'
             '          (hS.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])) hAs kY hAtE hrvY\n'
             '          (rK y hl 3664#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (hSlot y hl)\n'
             '          (hSlotH y hl)\n'
             '          (by rw [stA_eq]; exact rK y hl 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))\n'
             '          (rK y hl 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hKr hTab⟩\n'),
            ('    refine schedSw_guard hA Y aY hq hwT hwaY hact hcaY hwc hwq hdtY hAtY hacc ?_ ?_ ?_\n',
             '    refine schedSw_guard hA Y aY hq hwT hwaY hact hcaY hwc hwq hdtY hAtY hacc ?_ ?_ ?_ ?_\n'),
            ('    · rw [hcurY, scaY _ hcT, hsct]; exact rMc\n',
             '    · rw [hcurY, scaY _ hcT, hsct]; exact rMc\n'
             '    · -- a64: the threads switched to run no VCPU (`RunVcpuInv` at `s`, `RUN_VCPU` kept to `Y`)\n'
             '      intro x hx\n'
             '      rcases hx with e | e | ⟨h, hh, hne, hmax, e⟩ <;> rw [e]\n'
             '      · rw [hcurY, rvY _ hcT]; exact hrv0\n'
             '      · rw [rvY _ hwT]; exact hRVs.blocked hwT wbl\n'
             '      · have hd : (Q (L.cpu Y) h).headD 0#u64 ∈ T := hq.memT hq.cur hh (headD_mem hne 0#u64)\n'
             '        rw [rvY _ hd]\n'
             '        exact hRVs.zero hd (htop (Q (L.cpu Y)) (hq.ready _ hq.cur) h hh hne hmax).2.1\n'),
            # aw_tail_sw
            ('    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s)\n'
             '    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)\n'
             '    (eok : localtimer.current_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true)\n'
             '    (hF :',
             '    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s)\n' + _SY_HV +
             '    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)\n'
             '    (eok : localtimer.current_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true)\n'
             '    (hF :'),
            ('rCD hSW hSlot hKr hTab eq (mrh_yield hmr) hF\n',
             'rCD hSW hSlot hKr hTab hSlotH hRVs\n'
             '    (hRVs.zero hI.1.choose_spec.choose_spec.curT hnvm) eq (mrh_yield hmr) hF  -- a64\n'),
            # fire_tail_wk2
            ('    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s) :\n    FireTailG st gS ar s3 a3 :=\n',
             '    (hKr : R (krA (L := L) s)) (hTab : PathObl.RdTab (L := L) R s)\n' + _SY_HV +
             '    :  -- a64: hSlotH, hRVs\n'
             '    FireTailG st gS ar s3 a3 :=\n'),
            _FIRE_RV3,
            ('ei1 ehi hBA (fun Y aY w haw hF =>', 'ei1 ehi hBA hRV (fun Y aY w haw hF =>  -- a64'),
            ('rCD hSW hSlot hKr hTab eq eok\n          hF hact))',
             'rCD hSW hSlot hKr hTab hSlotH hRVs eq eok\n          hF hact))  -- a64'),
            ('PathObl.RdTab', 'PathObl.TabRd'),
        ],
    },
})

# Line p2a64t gen 9: the timer interrupt local path with the action-`w` tail proved (x86_64 `FootTimerIrqLPP2`) and
# `hBA` from the entry (x86_64 `FootTimerIrqLPP3`). AArch64 deltas: the switch block also reads the HIGH_VSPACE slot
# words (`SlotLayH`, `SlotLay.h`, `slot_maxRH`: `SlotLay` narrowed to TCB offsets 192 / 200), and the waking tail takes
# P1's [J] `RunVcpuInv` at the entry state (`hRVs`) and after `handle_interrupt` (`hRVr`, the run form beside `hBA`);
# `fire_ibFr` also returns that the fire-case prefix keeps every TCB word, from which `irq_rvi_run` gives `hRVr`.
_LPP_RVR = ('    (hRVr : ∀ s1 a1 x s2 a2 s3 a3, sched.update_timestamp st ar s a = ok (s1, a1) →\n'
            '      sched.check_budget st ar s1 a1 = ok (x, s2, a2) → interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →\n'
            '      RunVcpuInv st T s3)  -- a64: the woken thread runs no VCPU\n'
            '    (hRVs : RunVcpuInv st T s)  -- a64: [J] at the entry state\n')
_LPP_RVE = ('    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s) :  -- a64: [J]\n')
MODULES.update({
    'FootTimerIrqLPP2': {
        # x86_64 P1 `vtA_val` (`P1/FastFinInv.lean`), which A64 P1 lacks: copied as `vtA_valF` (A64-LR ports FastFinInv)
        'subs': [('vtA_val', 'vtA_valF')],
        'text': [
            ('theorem slot_maxR {s : S}',
             '/-- AArch64: x86_64 P1\'s `vtA_val` (`P1/FastFinInv.lean`; the VTABLE slot is slot 1 of 32-byte slots on both). -/\n'
             'theorem vtA_valF {t : U64} (h : TcbAddr t) : (vtA t).val = t.val + 32 := by\n'
             '  have := h.fits\n'
             '  unfold vtA layout.tcb.SLOT_VTABLE layout.cte.SIZE\n'
             '  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]\n'
             '  all_goals omega\n\n'
             'theorem slot_maxR {s : S}'),
            ('  slot regions of TCBs — `IrqLay.cs` generalised from the current thread to every local thread).\n-/',
             '  slot regions of TCBs — `IrqLay.cs` generalised from the current thread to every local thread).\n\n'
             'AArch64 copy: the switch block also reads the HIGH_VSPACE slot words of the thread it switches to\n'
             '(`set_vm_root`), from `SlotLay` too (`SlotLayH`, `SlotLay.h`, `slot_maxRH`: TCB offsets 192 / 200); the waking\n'
             'tail takes P1\'s [J] `RunVcpuInv` at the entry state (`hRVs`) and after `handle_interrupt` (`hRVr`, beside\n'
             '`hBA`). `irq_localPathP2` takes them as\n\n'
             '* `hRVa` [P] (`RunVcpuInv` after `handle_interrupt` on a waking fire run, as `irq_localPathP`\'s);\n'
             '* `hRVe` [J] (`RunVcpuInv` at every entry state: P1\'s existing premise, `P1/RunVcpu.lean`).\n-/'),
            ('  exact ⟨one _ (Or.inl (by simp)), one _ (Or.inr (by simp))⟩\n\nend slot\n',
             '  exact ⟨one _ (Or.inl (by simp)), one _ (Or.inr (by simp))⟩\n\n'
             '/-- AArch64: `SlotLay` narrowed to the two words of TCB slot 6 (`hvA y`, `hvA y + 8`: the HIGH_VSPACE slot, which\n'
             '`set_vm_root` also reads). -/\n'
             'def SlotLayH (K : KLayout) (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (s : S) : Prop :=\n'
             '  ∀ y, LocT st T s y → ∀ k : U64, (k.val = 192 ∨ k.val = 200) → ∃ p,\n'
             '    region K (core.num.U64.wrapping_add y k) = .slot p ∧ TcbSlot K p ∧\n'
             '      (core.num.U64.wrapping_add y k).val - p.val < 16\n\n'
             'theorem SlotLay.h {s : S} (h : SlotLay K st T s) : SlotLayH K st T s :=\n'
             '  fun y hy k hk => h y hy k (by omega) (by omega)\n\n'
             'theorem slot_maxRH {s : S} {lk : S → U64 → Prop} (hT : TcbPlaced T) (hSL : SlotLayH K st T s)\n'
             '    (hu : ∀ b ∈ K.user, region K b = .none) {y : U64} (hy : LocT st T s y) :\n'
             '    MaxR K st lk s (hvA y) ∧ MaxR K st lk s (core.num.U64.wrapping_add (hvA y) 8#u64) := by\n'
             '  have hy\' := hT y hy.1\n'
             '  have one : ∀ k : U64, (k.val = 192 ∨ k.val = 200) → MaxR K st lk s (core.num.U64.wrapping_add y k) :=\n'
             '    fun k hk => by\n'
             '    obtain ⟨p, hr, hts, hlt⟩ := hSL y hy k hk\n'
             '    refine ⟨Or.inr ?_, field_aligned hy\' (by omega) (by omega), fun hb => by rw [hu _ hb] at hr; cases hr⟩\n'
             '    unfold GateOnly\n'
             '    simp only [own, hr, slotOwner]\n'
             '    rw [if_neg (by omega), if_pos hts]\n'
             '  have e2 : core.num.U64.wrapping_add (hvA y) 8#u64 = core.num.U64.wrapping_add y 200#u64 := by\n'
             '    rw [hvA_eq]; exact wadd_wadd hy\' (by simp) (by simp) (by simp)\n'
             '  rw [e2, hvA_eq]\n'
             '  exact ⟨one _ (Or.inl (by simp)), one _ (Or.inr (by simp))⟩\n\n'
             'end slot\n'),
            ('    (hSL : SlotLayV K st T s)\n    (hq : IrqFire st ar s a) (hW : ¬ NoWake st s)\n',
             '    (hSL : SlotLayV K st T s)\n    (hSH : SlotLayH K st T s)  -- a64\n' + _LPP_RVR +
             '    (hq : IrqFire st ar s a) (hW : ¬ NoWake st s)\n'),
            ("(hBA _ _ _ _ _ _ _ eu ecb' ehi') hE.asid\n        (fun y hy => slot_maxRV hT hSL hL.user hy)",
             "(hBA _ _ _ _ _ _ _ eu ecb' ehi')\n        (hRVr _ _ _ _ _ _ _ eu ecb' ehi') hE.asid  -- a64\n"
             "        (fun y hy => slot_maxRV hT hSL hL.user hy)"),
            ('            (hY.tabU hi hhi).2 lo hlo hne⟩⟩)\n\nend acc',
             '            (hY.tabU hi hhi).2 lo hlo hne⟩⟩)\n'
             '        (fun y hy => slot_maxRH hT hSH hL.user hy) hRVs  -- a64\n\nend acc'),
            ('    (hq : IrqFire st ar s a) (hW : ¬ NoWake st s)\n'
             '    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1)) :\n',
             _LPP_RVR +
             '    (hq : IrqFire st ar s a) (hW : ¬ NoWake st s)\n'
             '    (h : localtimer.handle_timer_irq_local st ar s a irq pl = ok (true, s1, a1)) :\n'),
            ("(hBA _ _ _ _ _ _ _ eu ecb' ehi') hE.asid\n"
             "        (fun _ _ => ⟨trivial, trivial⟩) trivial (fun _ _ => ⟨trivial, fun _ _ _ => trivial⟩)\n",
             "(hBA _ _ _ _ _ _ _ eu ecb' ehi')\n        (hRVr _ _ _ _ _ _ _ eu ecb' ehi') hE.asid  -- a64\n"
             "        (fun _ _ => ⟨trivial, trivial⟩) trivial (fun _ _ => ⟨trivial, fun _ _ _ => trivial⟩)\n"
             "        (fun _ _ => ⟨trivial, trivial⟩) hRVs  -- a64\n"),
            ('    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s) :\n',
             '    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)\n'
             '    (hRVa : ∀ s a, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a → ¬ NoWake st s →\n'
             '      ∀ s2 a2 s3 a3, interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) → RunVcpuInv st T s3)  -- a64\n'
             + _LPP_RVE),
            ('        (fun _ _ _ _ _ _ _ _ _ e => hU _ _ _ _ e) (hSL s hE).v hf hw h)\n',
             '        (fun _ _ _ _ _ _ _ _ _ e => hU _ _ _ _ e) (hSL s hE).v (hSL s hE).h  -- a64: .h\n'
             '        (fun _ _ _ _ _ _ _ _ _ e => hRVa s a hE hf hw _ _ _ _ e) (hRVe s hE) hf hw h)\n'),
            ('        (fun _ _ _ _ _ _ _ _ _ e => hU _ _ _ _ e) hf hw h)\n',
             '        (fun _ _ _ _ _ _ _ _ _ e => hU _ _ _ _ e)\n'
             '        (fun _ _ _ _ _ _ _ _ _ e => hRVa s a hE hf hw _ _ _ _ e) (hRVe s hE) hf hw h)  -- a64\n'),
        ],
    },
    'FootTimerIrqLPP3': {
        'subs': _IRQ_NUM,
        'text': [
            ('  `T = Heap.tcbs H`).)\n-/',
             '  `T = Heap.tcbs H`).)\n\n'
             'AArch64 copy: `fire_ibFr` also gives that the fire-case prefix keeps every TCB word, so `irq_rvi_run` gives\n'
             '`irq_acc_fire_wk2` / `irq_move_fire_wk2`\'s `hRVr` (P1\'s [J] `RunVcpuInv` after `handle_interrupt`) from\n'
             '`RunVcpuInv` at the entry state; `irq_localPathP3` takes `hSL` as `SlotLay` (the switch block also reads\n'
             'the HIGH_VSPACE slot, `SlotLay.h`; AArch64 has no P3 layout to narrow to) and\n\n'
             '* `hRVe` [J] (`RunVcpuInv` at every entry state: P1\'s existing premise, `P1/RunVcpu.lean`).\n-/'),
            ('    IbFr (L := L) T s s3 := by\n',
             '    IbFr (L := L) T s s3 ∧ ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →  -- a64: every TCB word kept\n'
             '      L.mem s3 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by\n'),
            ('  refine ⟨k3, fun y hy => ⟨?_, ?_, ?_⟩⟩\n',
             '  refine ⟨⟨k3, fun y hy => ⟨?_, ?_, ?_⟩⟩, fun y hy K hK h8 => htcb3 hy hK h8⟩  -- a64\n'),
            ('.of_fr (fire_ibFr ar hA hI eu ei2 eb4 ecb emx hle ei1 ehi)',
             '.of_fr (fire_ibFr ar hA hI eu ei2 eb4 ecb emx hle ei1 ehi).1  -- a64: .1'),
            ('  exact fire_bufAt3 ar hA hI hU hb eu ei2 eb4 ecb\' emx hle ei1 ehi\'\n\nend ba\n',
             '  exact fire_bufAt3 ar hA hI hU hb eu ei2 eb4 ecb\' emx hle ei1 ehi\'\n\n'
             '/-- AArch64: **`hRVr` of `irq_acc_fire_wk2` / `irq_move_fire_wk2`** (the run form) from P1\'s [J] `RunVcpuInv` at\n'
             'the entry state: the fire-case prefix keeps every TCB word (`fire_ibFr`), so every `STATE` and `RUN_VCPU`. -/\n'
             'theorem irq_rvi_run (hA : P0.ArchTotal ar) {s s\' : S} {a a\' : A} {irq : U64} {p : localtimer.TimerIrqPlan}\n'
             '    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hRV : RunVcpuInv st T s)\n'
             '    (hq : IrqFire st ar s a) (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (true, s\', a\')) :\n'
             '    ∀ s1 a1 x s2 a2 s3 a3, sched.update_timestamp st ar s a = ok (s1, a1) →\n'
             '      sched.check_budget st ar s1 a1 = ok (x, s2, a2) → interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →\n'
             '      RunVcpuInv st T s3 := by\n'
             '  intro s1\' a1\' x\' s2\' a2\' s3\' a3\' eu\' ecb\' ehi\'\n'
             '  obtain ⟨mx, now, i2, tip, x, s1, s2, s3, a1, a2, a3, emx, hle, ei1, -, -, -, -, eu, -, -, ei2, eb4, -, -, -,\n'
             '    -⟩ := fire_eqs ar hA hq h\n'
             '  rw [eu] at eu\'\n'
             '  have e1 := ok_inj_ff eu\'\n'
             '  simp only [Prod.mk.injEq] at e1\n'
             '  obtain ⟨rfl, rfl⟩ := e1\n'
             '  have hk := (fire_ibFr ar hA hI eu ei2 eb4 ecb\' emx hle ei1 ehi\').2\n'
             '  exact hRV.keep (fun y hy => by rw [stA_eq]; exact hk y hy _ (by simp) (by simp))\n'
             '    (fun y hy => by unfold runVcpuA; exact hk y hy _ (by simp) (by simp))\n\n'
             'end ba\n'),
            ('    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLayV K st T s) :\n',
             '    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)  -- a64: SlotLayV\n'
             + _LPP_RVE),
            ('        (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) (hSL s hE) hf hw h)\n',
             '        (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) (hSL s hE).v (hSL s hE).h  -- a64\n'
             '        (irq_rvi_run ar hA hE.ent.inv (hRVe s hE) hf h) (hRVe s hE) hf hw h)\n'),
            ('        (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) hf hw h)\n',
             '        (irq_bufAt_run ar hA hE.ent.inv hU hb hf h)\n'
             '        (irq_rvi_run ar hA hE.ent.inv (hRVe s hE) hf h) (hRVe s hE) hf hw h)  -- a64\n'),
        ],
    },
})

HDR = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                 r'(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+(\S*[^\s.])(?!\S)', re.M)
# (a name never ends with `.`: a docstring line `class dropped.` is no header)


def drop_decls(text, names):
    paras = re.split(r'(\n\s*\n)', text)
    left = set(names)
    out = []
    for p in paras:
        decl = HDR.findall(p)
        hit = [n for n in decl if n in left]
        if hit:
            if len(decl) != 1:
                raise SystemExit('port_p2_a64: drop block declares %r, not only %r' % (decl, hit))
            left.discard(hit[0])
            p = '-- a64: dropped %s (AArch64 body differs)' % hit[0]
        out.append(p)
    if left:
        raise SystemExit('port_p2_a64: drop target not found: %r' % sorted(left))
    return ''.join(out)


def port_text(text, rules):
    if rules.get('drop'):
        text = drop_decls(text, rules['drop'])
    imports = rules.get('imports', {})
    subs = rules.get('subs', [])
    out = []
    table = dict(subs)
    pat = (r'(?<![\w.])(' + '|'.join(re.escape(x) for x, _ in subs) + r')(?![\w.])') if subs else None
    for line in text.splitlines(True):
        m = re.match(r'^import\s+(\S+)\s*$', line)
        if m and m.group(1) in imports:
            new = imports[m.group(1)]
            if new is None:
                continue
            line = 'import %s  -- a64: x86_64 %s\n' % (new, m.group(1).replace('Fl4Proofs.', '', 1))
            out.append(line)
            continue
        if pat and not m:
            hits = re.findall(pat, line)
            if hits:
                line = re.sub(pat, lambda mm: table[mm.group(1)], line)
                if '-/' not in line and not line.lstrip().startswith('/-'):
                    line = line.rstrip('\n') + '  -- a64: ' + ', '.join('%s->%s' % (h, table[h]) for h in hits) + '\n'
        out.append(line)
    t = ''.join(out)
    for old, new in rules.get('text', []):
        if old not in t:
            raise SystemExit('port_p2_a64: text rule not found: %r' % old)
        t = t.replace(old, new)
    t = re.sub(r'\bfl4_core\b(?!_a64)', 'fl4_core_a64', t)
    t = re.sub(r'\bFl4Core\.', 'Fl4CoreA64.', t)
    # `Fl4Proofs.P2.Serial` is the shared core-free model's namespace (`Fl4P2Base`): left alone.
    t = re.sub(r'\bFl4Proofs\.(?!P2\.Serial\b)', 'Fl4ProofsA64.', t)
    return t


def generate(root, mod):
    src = os.path.join(root, 'Fl4Proofs', 'P2', mod + '.lean')
    dst = os.path.join(root, 'Fl4ProofsA64', 'P2', mod + '.lean')
    with open(src, encoding='utf-8') as f:
        text = f.read()
    return dst, STAMP % mod + port_text(text, MODULES[mod])


def main():
    args = sys.argv[1:]
    check = '--check' in args
    args = [a for a in args if a != '--check']
    root = args[0] if args else 'proofs'
    bad = 0
    for mod in MODULES:
        dst, out = generate(root, mod)
        if check:
            cur = open(dst, encoding='utf-8').read() if os.path.exists(dst) else None
            if cur != out:
                print('port_p2_a64: %s is out of date' % dst)
                bad = 1
        else:
            with open(dst, 'w', encoding='utf-8') as f:
                f.write(out)
            print('wrote', dst)
    sys.exit(bad)


# --- A64-LR ---
# The x86_64 ReplyRecv fast-path P1 modules (`P1/FastRR`, `FastRRSum`, `FastRRSync`, `FastRRSame`), for the A64
# local-path refinements. `generate` resolves a key as a path under `Fl4Proofs/P2/` (source) and `Fl4ProofsA64/P2/`
# (output), so a `../P1/<Mod>` key reads `Fl4Proofs/P1/<Mod>.lean` and writes `Fl4ProofsA64/P1/<Mod>.lean`.
# AArch64 deltas: `reply_recv_found` / `reply_recv_vm_found` decline on `vcpu.bound s u != 0` before the bound-ntfn
# checks (`RRChecksG.vcpu`, one more walk step in `reply_recv_found_acc`); `handle_fault_reply`'s UnknownSyscall arm
# ends with `trap_extra_reply` (one more bind in `hfr_us`); the syscall entry writes `NEXT_IP - 4` to `FAULT_IP`.
# `RCaps` / `reply_caps_some` (A64 `P1/LocalSys.lean`) and `eq_bind_imp(')` / `eq_ite_imp` (A64
# `P1/LocalVcpuKeep.lean`) already exist with x86_64's statements and are dropped; `u64_sub0` is renamed
# `rr_u64_sub0` (line P2-A64T declares `Fl4ProofsA64.P1.u64_sub0`).
MODULES.update({
    '../P1/FastRR': {
        'imports': {'Fl4Proofs.P1.FastFaultEnt': 'Fl4ProofsA64.P1.LocalSys'},
        'drop': ['eq_bind_imp', "eq_bind_imp'", 'eq_ite_imp', 'RCaps', 'reply_caps_some'],
        'text': [
            ('`switch_to(u)`).\n',
             '`switch_to(u)`).\n\n'
             'AArch64 copy: the checks gain `vcpu.bound s u = 0` (`RRChecksG.vcpu`; `reply_recv_found` and\n'
             '`reply_recv_vm_found` decline on a receiver with a bound VCPU), `handle_fault_reply`\'s UnknownSyscall\n'
             'arm ends with `trap_extra_reply` (`hfr_us`); `RCaps` / `reply_caps_some` are `P1/LocalSys.lean`\'s and\n'
             '`eq_bind_imp` / `eq_bind_imp\'` / `eq_ite_imp` are `P1/LocalVcpuKeep.lean`\'s (same statements).\n'),
            ('  here : ∃ b, fastpath.schedulable_here st s u = ok b ∧ b = true\n',
             '  here : ∃ b, fastpath.schedulable_here st s u = ok b ∧ b = true\n'
             '  vcpu : ∃ i, vcpu.bound st s u = ok i ∧ ¬ (i != 0#u64) = true  -- a64: the bound-VCPU decline\n'),
            ('    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n',
             '    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩  -- a64: `vcpu`\n'),
            ('  obtain ⟨s2, -, h⟩ := bind_eq_ok h\n  have e := ok_inj_ff h\n',
             '  obtain ⟨s2, -, h⟩ := bind_eq_ok h\n'
             '  obtain ⟨s3, -, h⟩ := bind_eq_ok h  -- a64: `trap_extra_reply`\n'
             '  have e := ok_inj_ff h\n'),
        ],
    },
    '../P1/FastRRSum': {
        'text': [('u64_sub0', 'rr_u64_sub0')],
    },
    '../P1/FastRRSync': {},
    '../P1/FastRRSame': {
        'subs': [('2#u64', '4#u64')],
        'text': [
            ('* Top `kernel_entry.entry_of7r`',
             '* AArch64 copy: the syscall entry writes `NEXT_IP - 4` to `FAULT_IP` (`syscall_rr_general`,\n'
             '  `RRPreAtG`).\n'
             '* Top `kernel_entry.entry_of7r`'),
        ],
    },
})


# A64-LR gen 4: the chain `EntryInv` -> `RRPreAt5` / `RRPreAt2` -> `RRPreAtG` (x86_64 `P1/FastRREnt`, `FastRRFoot`,
# `FastRRLk`, `FastTailNvm`, `FastTailRR`), for the hand-written `RRPreAtG.of_inv` (A64 `P1/LocalRRVmInv.lean`).
# AArch64 deltas: the syscall entry writes `NEXT_IP - 4` to `FAULT_IP` (`2#u64` -> `4#u64`); `set_consumed`'s
# message registers are X0 / X2 / X1 (x86_64 RDI / R10 / RSI); `smp.send_pending.fp` takes the second pending word
# `IPI_PENDING_HI`. Declarations A64 already has with x86_64's statements are dropped: `regA`, `reg_ok`, `regA_val`,
# `regA_eq`, `rab_body_*2`, `rab_loop_congr2`, `rab_loop_slot`, `CapSW`, `CnOff` (`P1/LocalVcpuKeep.lean`),
# `TailPld` + accessors, `ne_of_valne` (`P1/TailPld.lean`). The helpers x86_64 takes from `P1/FastFaultInv` /
# `P1/FastFinInv` (fault-path modules) are the hand-written A64 `P1/RRFootBase.lean`; `here_facts` is A64
# `P2/AccessSched.lean`'s. `node_outside_sc` / `is_schedulable_congr` are renamed `rr_*` (line P2-A64T declares
# both in `Fl4ProofsA64.P1`).
_LR4_NOTE = ('\n\nAArch64 copy (A64-LR gen 4): the syscall entry writes `NEXT_IP - 4` to `FAULT_IP`; a declaration marked\n'
             '`-- a64: dropped` exists on AArch64 with the same statement (`P1/LocalVcpuKeep.lean`, `P1/TailPld.lean`).\n-/\n')
MODULES.update({
    '../P1/FastRREnt': {
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import '), ('is_schedulable_congr', 'rr_is_schedulable_congr'),
                 ('import Fl4Proofs.P1.FastRRSame\n',
                  'import Fl4Proofs.P1.FastRRSame\n'
                  'import Fl4ProofsA64.P1.RRFootBase  -- a64: `rTcbA_val0`, `EntryHyps0` / `XG` (x86_64: via FastRR)\n'
                  'import Fl4ProofsA64.P2.AccessSched  -- a64: `is_null_ok`, `here_facts` (x86_64 P1.FastFaultInv)\n')],
    },
    '../P1/FastRRFoot': {
        'imports': {'Fl4Proofs.P1.FastFinInv': 'Fl4ProofsA64.P1.RRFootBase'},
        'drop': ['regA', 'reg_ok', 'regA_val', 'regA_eq'],
        'subs': [('2#u64', '4#u64'), ('13568', '223488')],  # 223488: AArch64 `ks::NODES` (kernel-global area)
        'text': [
            ('\n-/\nimport ', _LR4_NOTE + 'import '),
            ('node_outside_sc', 'rr_node_outside_sc'),
        ],
    },
    '../P1/FastRRLk': {
        'imports': {'Fl4Proofs.P1.RabCongr': 'Fl4ProofsA64.P1.LocalVcpuKeep'},
        'drop': ['rab_body_congr2', 'rab_body_cont2', 'rab_body_done2', 'rab_loop_congr2', 'rab_loop_slot',
                 'CapSW', 'CnOff'],
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import ')],
    },
    '../P1/FastTailNvm': {
        'drop': ['ne_of_valne', 'TailPld', 'TailPld.ksb', 'TailPld.curAl', 'TailPld.tcbAl'],
        'text': [
            ('\n-/\nimport ', _LR4_NOTE + 'import '),
            ('import Fl4Proofs.P1.FastRRLk\n',
             'import Fl4Proofs.P1.FastRRLk\n'
             'import Fl4ProofsA64.P1.TailPld  -- a64: `TailPld` (x86_64: here)\n'
             'import Fl4ProofsA64.P1.QueueVsFin  -- a64: `vspace.set_vm_root.same`\n'),
            ('layout.reg.RDI', 'layout.reg.X0'), ('layout.reg.R10', 'layout.reg.X2'),
            ('layout.reg.RSI', 'layout.reg.X1'),
            ('(Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) ?_',
             '(Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)\n'
             '    (Or.inr ⟨layout.node.IPI_PENDING_HI, by simp [layout.node.IPI_PENDING_HI, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) ?_  -- a64: IPI_PENDING_HI'),
        ],
    },
    '../P1/FastTailRR': {
        'imports': {'Fl4Proofs.P1.FastTailFault': 'Fl4ProofsA64.P1.FastTailNvm'},
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import ')],
    },
})

# --- P2-A64S ---
# Integration of A64-LR with P2-A64T / P2-A64V: P2-A64T declares `Fl4ProofsA64.P1.sporadic.ready_of` (same statement,
# `P2/FootTimerIrqPre.lean`), so the generated `P1/FastRRSum` copy names its own `sporadic.ready_of_rr` (and its user
# `P1/FastRRFoot`).
MODULES['../P1/FastRRSum'].setdefault('text', []).append(('sporadic.ready_of', 'sporadic.ready_of_rr'))
MODULES['../P1/FastRRFoot'].setdefault('text', []).append(('sporadic.ready_of', 'sporadic.ready_of_rr'))

# The accepted VM ReplyRecv fast path (x86_64 `P2/FootSlTail`, `FootSlDefs`, `FootSlRR`, `AccessFastRR`,
# `AccessVmRR`), for the A64 VM ReplyRecv local path. AArch64 deltas: `reply_recv_found` / `reply_recv_vm_found`
# decline on `vcpu.bound s u != 0` (`RRChecksG.vcpu`; the run's checks gain one leaf, `vcpu.bound.guard`);
# `handle_fault_reply`'s UnknownSyscall arm ends with `trap_extra_reply`. `FootSlDefs` takes P1's local-path facts
# from A64 `P1/LocalSys.lean` (x86_64 `FastLocalDecline` / `FastSysLocal`); `FootSlRR` needs only `FootSlDefs` /
# `FootSlTail` of x86_64's `FootSyscall` chain (the trap arm's `FootSlFault` / `FootSyscall` are not ported).
# `AccessFastRR` keeps `rrEnd` / `RrN5` / `rrEnd.guard` / `RrSW`; the non-VM `fastpath.reply_recv_found.guard` and
# its `RrAcc` need the reply-copy guards (`handle_fault_reply.guardU`), which AArch64's `trap_extra_reply` changes,
# and are left out; `obj.Ntfn.state.guard` is A64 `P2/AccessVcpu.lean`'s (same statement).
_S_NOTE = ('\n\nAArch64 copy (P2-A64S): a declaration marked `-- a64: dropped` is not ported (its AArch64 statement or '
           'body differs,\nor AArch64 has it elsewhere with the same statement; `xtask/scripts/port_p2_a64.py`).\n-/\n')
MODULES.update({
    'FootSlTail': {'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                            ('    (cN s5 w5.1 w5.2.1 _ (by simp [layout.node.IPI_PENDING, LowFree]))) ?_\n',
                             '    (cN s5 w5.1 w5.2.1 _ (by simp [layout.node.IPI_PENDING, LowFree]))\n'
                             '    (cN s5 w5.1 w5.2.1 _ (by simp [layout.node.IPI_PENDING_HI, LowFree]))) ?_  -- a64: IPI_PENDING_HI\n')]},
    'FootSlDefs': {
        'imports': {'Fl4Proofs.P1.FastLocalDecline': 'Fl4ProofsA64.P1.LocalSys', 'Fl4Proofs.P1.FastSysLocal': None},
        'subs': [('392', '528')],  # 528: AArch64 `FAULT_IP` (register 34) at `256 + 8 r`
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('  have e1 := set_fip_wr ht\' es1\n',
                  '  have e1 := (fun {v : U64} (h : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1) =>\n'
                  '    (by unfold obj.Tcb.set_reg at h; simp only [lift, bind_ok, L.write_eq] at h; exact (ok_inj_ff h).symm :\n'
                  '      s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) es1  -- a64: x86_64 P1 `set_fip_wr`\n')],
    },
    'FootSlRR': {
        'imports': {'Fl4Proofs.P2.FootSyscall': 'Fl4ProofsA64.P2.FootSlDefs'},
        'text': [('\n-/\nimport ', _S_NOTE + 'import ')],
    },
    'AccessFastRR': {
        'imports': {'Fl4Proofs.P2.AccessFastFault': 'Fl4ProofsA64.P2.AccessFault'},
        'drop': ['obj.Ntfn.state.guard', 'RrAcc', 'fastpath.reply_recv_found.guard'],
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('import Fl4Proofs.P2.FootSlRR\n',
                  'import Fl4Proofs.P2.FootSlRR\n'
                  'import Fl4ProofsA64.P2.AccessSwitchTo  -- a64: x86_64 via AccessFastFault\n'
                  'import Fl4ProofsA64.P2.AccessVcpu  -- a64: `obj.Ntfn.state.guard`\n')],
    },
    'AccessVmRR': {
        'imports': {'Fl4Proofs.P1.FastVm': 'Fl4ProofsA64.P1.LocalRRVmAcc'},
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessFastRR\n',
                  'import Fl4Proofs.P2.AccessFastRR\n'
                  'import Fl4ProofsA64.P2.AccessVmTail  -- a64: `VmRootR.keep`, AArch64 `AsidOff`\n'
                  'import Fl4ProofsA64.P2.FootTimerPre  -- a64: `msg.msg_info.guard` (x86_64 AccessIo)\n'),
                 ('sporadic.sc_sporadic.guard X2 usc (fun _ => K.spo)', 'sporadic.sc_sporadic.guard X2 usc K.spo'),
                 # AArch64's `switch_to` takes `VmRootR` (`set_vm_root` with the Stage-2 and high VSpace roots) where
                 # x86_64 takes `RdVm`; it holds at the dispatch state and moves to the pre-switch state when the
                 # receiver runs no VCPU (`hrv`, P1's `RunVcpuInv` for a thread blocked on a reply).
                 ('  kr : R (krA (L := L) X0)\n  tab : RdTab (L := L) R X0\n', ''),
                 ('  uVt : R (vtA u) ∧ R (core.num.U64.wrapping_add (vtA u) 8#u64)\n',
                  '  uVr : VmRootR (L := L) R X0 u  -- a64: x86_64 `kr` / `tab` / `uVt` (`RdVm`)\n'
                  '  uVc : R (core.num.U64.wrapping_add u 3664#u64)  -- a64: the bound-VCPU decline reads `u`\'s `VCPU`\n'),
                 ('    (hy0 : ∀ u usc, RRChecksG st ar fl4_abi.consts.fault.VMFault X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n',
                  '    (hy0 : ∀ u usc, RRChecksG st ar fl4_abi.consts.fault.VMFault X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n'
                  '    (hrv : ∀ u usc, RRChecksG st ar fl4_abi.consts.fault.VMFault X0 a t rptr ep u usc →\n'
                  '      L.mem X0 (runVcpuA u) = 0#u64)  -- a64: the receiver runs no VCPU\n'),
                 ('''    have hRV : RdVm (L := L) R X15 u := by
      refine ⟨K.uVt.1, K.uVt.2, ?_, ?_⟩
      · show R (core.num.U64.wrapping_add (L.ksb X15) _); rw [k15]; exact K.kr
      · refine fun hi hhi => ?_
        have aT := hAs hi hhi
        rw [k15, keepA _ aT.1 aT.2.1]
        exact K.tab hi hhi
''', '''    have hRV : VmRootR (L := L) R X15 u := by  -- a64: x86_64 `RdVm`
      refine K.uVr.keep k15 ?_ fun hi hhi => ?_
      · rw [show runVcpuA u = core.num.U64.wrapping_add u 3672#u64 from rfl,
          w015.mem_eq (field_aligned hu' (by simp) (by simp))
          (tN u 3672#u64 P.hu (by simp) (by simp) (fun e => absurd e P.hut) (fun _ => by simp))]
        exact hrv u usc C
      · have aT := hAs hi hhi
        exact keepA _ aT.1 aT.2.1
'''),
                 ("    rw [if_pos hb5']\n    rw [obj.Tcb.bound_ntfn.guard t X0 K.tBn]\n",
                  "    rw [if_pos hb5']\n"
                  "    obtain ⟨i15, hv15, hv15'⟩ := C.vcpu  -- a64: the bound-VCPU decline\n"
                  "    rw [vcpu.bound.guard X0 u K.uVc, hv15]; simp only [bind_ok]; rw [if_neg hv15']\n"
                  "    rw [obj.Tcb.bound_ntfn.guard t X0 K.tBn]\n")],
    },
    # the local path's prefix writes `FAULT_IP := NEXT_IP - 4` on AArch64 (x86_64 `- 2`)
    'AccessVmRRL': {
        'imports': {'Fl4Proofs.P2.AccessVmF': 'Fl4ProofsA64.P2.VmDec'},
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessVmRR\n',
                  'import Fl4Proofs.P2.AccessVmRR\n'
                  'import Fl4ProofsA64.P2.FootTimerDecPre  -- a64: `tr_bind` (x86_64 AccessCSpace)\n'),
                 ('`NEXT_IP - 2`', '`NEXT_IP - 4`')],
    },
    # x86_64 `VmBase` over AArch64's `VmLayA` and `VmRS` / `VmWS` (the same definitions as x86_64 `IoRS` / `IoWS`);
    # the owner lemmas are the hand-written `P2/VmRBase.lean`'s (x86_64 `P2/AccessIoOwn.lean`, over `IoLay`).
    'AccessVmPre': {
        'imports': {'Fl4Proofs.P2.AccessIoOwn': 'Fl4ProofsA64.P2.VmRBase', 'Fl4Proofs.P2.AccessVmF': None},
        'drop': ['VmLay'],
        # (A64-P3 gen 3, the 224 ruling) the TCB-word bound 224 and the seven TCB slots (`VmLayA.tcbw` / `.tslot`).
        'subs': [('13568', '223488'), ('192', '224')],
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('(h : obj.Tcb.slot y i = ok sl) (hi : i.val < 6) :',
                  '(h : obj.Tcb.slot y i = ok sl) (hi : i.val < 7) :  -- a64: 6->7'),
                 ('/-- A thread\'s own capability slot `i < 6` (gate-owned). -/',
                  '/-- A thread\'s own capability slot `i < 7` (gate-owned; AArch64 `NUM_SLOTS` = 7). -/'),
                 ('  lay : VmLay K\n', '  lay : VmLayA K  -- a64: x86_64 `VmLay` (`IoLay` + `epw` / `rpw`)\n'),
                 ('obtain ⟨h8, hf⟩ := P.lay.io.slot8 sl h\n',
                  'have h8 := P.lay.slot8 sl h\n  have hf := P.lay.slotf sl h  -- a64: `VmLayA` splits x86_64 `slot8`\n'),
                 ('P.lay.io.', 'P.lay.'), ('P.lay.io', 'P.lay'), ('IoRS', 'VmRS'), ('IoWS', 'VmWS')],
    },
    # The VM ReplyRecv local path's accepted run over AArch64's sets (x86_64 `IoRS` / `IoWS` -> `VmRS` / `VmWS`,
    # the same definitions). AArch64 deltas: `FAULT_IP := NEXT_IP - 4`; `VmRPre` gains `rv` [J] (P1's
    # `RunVcpuInv`: the receiver, blocked on the reply, runs no VCPU), giving the guard's `hrv` (`VmRPre.rrRv`)
    # and `RrAccV.uVr` (`set_vm_root u`'s words, `VmBase.vmRootR` of `P2/VmRBaseW.lean` at the entry, kept by the
    # prefix); `RrAccV.uVc` (the receiver's `VCPU` word, a gate word); `TabRd` (128 ASID entries) for `RdTab`.
    'AccessVmRRA': {
        'imports': {'Fl4Proofs.P2.AccessVmTail': 'Fl4ProofsA64.P2.VmRBaseW'},
        'subs': [('2#u64', '4#u64'), ('392', '528')],
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('IoRS', 'VmRS'), ('IoWS', 'VmWS'), ('RdTab', 'TabRd'),
                 ('  nbt : L.mem s (boundA (L.curW s)) ≠ 0#u64 → L.mem s (fld (L.mem s (boundA (L.curW s))) 24#u64) = L.curW s\n',
                  '  nbt : L.mem s (boundA (L.curW s)) ≠ 0#u64 → L.mem s (fld (L.mem s (boundA (L.curW s))) 24#u64) = L.curW s\n'
                  '  /-- (a64) [J] P1\'s `RunVcpuInv` (`P1/RunVcpu.lean`, as the VM-fault path\'s `VmPre.rv`): a thread with a\n'
                  '  nonzero `RUN_VCPU` is `TS_RUNNING_VM`, so the receiver (blocked on the reply) runs no VCPU. -/\n'
                  '  rv : RunVcpuInv st T s\n'),
                 ('/-- **`RrAccV` for the VM paths\' sets**',
                  '/-- (a64) **The receiver runs no VCPU** at the dispatch state (`VmRPre.rv`; it is blocked on the reply). -/\n'
                  'theorem VmRPre.rrRv {rptr ep : U64} (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)\n'
                  '    {a2 : A} {v n u usc : U64}\n'
                  '    (Pl : RRPl (L := L) T Cs Ω Sg Rp Scs Nt Z (rrX (L := L) s v n) (L.curW s) rptr ep u usc)\n'
                  '    (C : RRChecksG st ar fl4_abi.consts.fault.VMFault (rrX (L := L) s v n) a2 (L.curW s) rptr ep u usc) :\n'
                  '    L.mem (rrX (L := L) s v n) (runVcpuA u) = 0#u64 := by\n'
                  '  have P := Q.base\n'
                  '  rw [show runVcpuA u = core.num.U64.wrapping_add u 3672#u64 from rfl,\n'
                  '    rrX_tcb P.np P.tp P.cT v n Pl.hu (Kx := 3672#u64) (by simp) (by simp) (fun h => absurd h Pl.hut)]\n'
                  '  exact Q.rv.zero Pl.hu (by rw [(rr_u_home P Pl C).2]; simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_RUNNING_VM])\n\n'
                  '/-- **`RrAccV` for the VM paths\' sets**'),
                 ('    kr := by unfold krA; rw [rrX_ksb]; exact P.ksw (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])\n    tab := ?_\n', ''),
                 ('(lt384 (Or.inr (Or.inr (Or.inr rfl))))', '(by simp [layout.reg.MSG_INFO])'),
                 ('    uVt := P.tslot hu (tcb_slot_eq u layout.tcb.SLOT_VTABLE) (by simp [layout.tcb.SLOT_VTABLE])\n',
                  '    uVr := ?_  -- a64: `set_vm_root u`\'s words\n'
                  '    uVc := P.gate (off := 3664#u64) hu (by simp) (by simp) (by simp) (by simp [GateField])\n'),
                 ('  · -- the ASID words\n    intro hi hhi\n    have hA1 := hAs hi hhi\n    rw [rrX_ksb] at hA1 ⊢\n    have e : L.mem (rrX (L := L) s v n) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) :=\n      rrX_out hN hc hcT hcC v n (hq.omega _ hA1.1)\n    rw [e]\n    exact hTab hi hhi\n', ''),
                 ('  · -- the current SC word of `usc`\'s core: this node\'s\n',
                  '  · -- a64: `set_vm_root u`\'s words (`VmRootR`): read at the entry, kept by the prefix\n'
                  '    have hAs0 : AsidOff (L := L) Ω Sg s := fun hi hhi => by\n'
                  '      have h1 := hAs hi hhi\n'
                  '      rw [rrX_ksb] at h1\n'
                  '      rw [← rrX_out hN hc hcT hcC v n (hq.omega _ h1.1)]\n'
                  '      exact h1\n'
                  '    have hrv0 : L.mem s (runVcpuA u) = 0#u64 := Q.rv.zero hu (by\n'
                  '      rw [(rr_u_home P Pl C).2]; simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_RUNNING_VM])\n'
                  '    exact (P.vmRootR hTab hAs0 hu haff hrv0).keep (rrX_ksb s v n) (Q.rrRv Pl C) fun hi hhi =>\n'
                  '      rrX_out hN hc hcT hcC v n (hq.omega _ (hAs0 hi hhi).1)\n'
                  '  · -- the current SC word of `usc`\'s core: this node\'s\n'),
                 ('(fun u usc C => (hP2 u usc C).2) hAs2',
                  '(fun u usc C => (hP2 u usc C).2)\n      (fun u usc C => Q.rrRv (hP2 u usc C).1 C) hAs2  -- a64: `hrv`')],
    },
    'AccessVmRRM': {
        'text': [('\n-/\nimport ', _S_NOTE + 'import '), ('IoRS', 'VmRS'), ('RdTab', 'TabRd')],
    },
    # The generic `Ag` / `cst` tools of x86_64's I/O-port declines (`Ag`, `ag_cst`, `here_ag`, `suff_ag`, `here_congr`,
    # `suff_congr`, `Ag.wr`, `upd_eq`, `upd_fwd`), for the VM ReplyRecv declines; the I/O port path's own walk is
    # not ported (AArch64 has no I/O ports).
    'AccessIoAlt': {
        'imports': {'Fl4Proofs.P2.AccessIoStep': 'Fl4ProofsA64.P2.VmRBase'},
        'drop': ['lib_ag', 'lib_congr', 'CapBack', 'rab_body_back', 'rab_loop_back', 'lookup_back', 'inv_back',
                 'ioTail_true'],
        'text': [('\n-/\nimport ', '\n\nAArch64 copy (P2-A64S): only the generic `Ag` / `cst` tools and `upd_eq` / `upd_fwd` (a64: dropped\n'
                  'declarations are the I/O port path\'s CSpace walk and tail; AArch64 has no I/O ports).\n-/\nimport '),
                 ('io_consumed_ok', 'consumed_ok')],
    },
    # The VM ReplyRecv declines (x86_64 `P2/AccessVmRRD.lean`) over AArch64's sets (`IoRS` -> `VmRS`, `IoDS` ->
    # `RrDS`, `RdTab` -> `TabRd`). AArch64 delta: the fast path's bound-VCPU decline after `sufficient` (`RRChecksG.vcpu`)
    # reads the receiver's `VCPU` word, a gate word (`RrDR.uV`), in `rr_found_chk`, `rr_found_guard_dec` and
    # `rr_chk_back`; a declined run's writes are `StepOK` by `VmBase.dsNd` / `OwnMap.stepOK_nondec` (`P2/VmRDecBase.lean`;
    # x86_64 `dsSafe` / `stepOK_safe` over `IoLayA`), so `rr_dec_alt` takes `UserOK` for x86_64's `IoLayA`.
    'AccessVmRRD': {
        'imports': {'Fl4Proofs.P2.AccessVmDec': 'Fl4ProofsA64.P2.VmRDecBase'},
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('IoRS', 'VmRS'), ('IoDS', 'RrDS'), ('RdTab', 'TabRd'),
                 ('(lt384 (Or.inr (Or.inr (Or.inr rfl))))', '(by simp [layout.reg.MSG_INFO])'),
                 ("    rw [if_pos hb5']\n    rcases C.ntfn",
                  "    rw [if_pos hb5']\n"
                  "    obtain ⟨i15, hv15, hv15'⟩ := C.vcpu  -- a64: the bound-VCPU decline\n"
                  "    rw [hv15]; simp only [bind_ok]; rw [if_neg hv15']\n"
                  "    rcases C.ntfn"),
                 ('    RdHead (L := L) R X (L.mem X (scA u))\n\ntheorem rdHead_top',
                  '    RdHead (L := L) R X (L.mem X (scA u))\n'
                  '  /-- (a64) The receiver\'s `VCPU` word (a gate word), read by the bound-VCPU decline. -/\n'
                  '  uV : ∀ u, L.mem X (rTcbA rptr) = u → u ≠ 0#u64 → R (core.num.U64.wrapping_add u 3664#u64)\n\n'
                  'theorem rdHead_top'),
                 ('    fun _ _ _ _ _ _ => rdHead_top X _⟩', '    fun _ _ _ _ _ _ => rdHead_top X _, fun _ _ _ => trivial⟩'),
                 ('    fun u hu hu0 haff hst hsc => ?_⟩', '    fun u hu hu0 haff hst hsc => ?_, fun u hu hu0 => ?_⟩'),
                 ('c)\n    unfold RdHead at h3 ⊢\n    exact ⟨hRR _ h3.1, hRR _ h3.2.1, hRR _ h3.2.2⟩\n' + '\nsection gen', 'c)\n    unfold RdHead at h3 ⊢\n    exact ⟨hRR _ h3.1, hRR _ h3.2.1, hRR _ h3.2.2⟩\n' + '  · rw [ert] at hu; exact hRR _ (D.uV u hu hu0)  -- a64\n\nsection gen'),
                 ("    rw [sporadic.sufficient.guard (gS := gS) ar X a usc 0#u64 hH]\n"
                  "    refine tr_bind_same (fun _ _ => ?_)\n"
                  "    refine tr_ite (fun _ => ?_) (fun _ h' => h')\n",
                  "    rw [sporadic.sufficient.guard (gS := gS) ar X a usc 0#u64 hH]\n"
                  "    refine tr_bind_same (fun _ _ => ?_)\n"
                  "    refine tr_ite (fun _ => ?_) (fun _ h' => h')\n"
                  "    rw [vcpu.bound.guard (gS := gS) X u (D.uV u hu hu0)]  -- a64: the bound-VCPU decline\n"
                  "    refine tr_bind_same (fun _ _ => ?_)\n"
                  "    refine tr_ite (fun _ h' => h') (fun _ => ?_)\n"),
                 ('((P.scacc (Locks := Locks) hcS hcore).head hWF) }',
                  '((P.scacc (Locks := Locks) hcS hcore).head hWF)\n'
                  '    uV := fun u hu hu0 => P.gate (off := 3664#u64) (uI u hu hu0) (by simp) (by simp) (by simp)\n'
                  '      (by simp [GateField]) }  -- a64'),
                 ('  refine ⟨?_, ?_, ?_, htcb, C.u0, ?_, ?_, ?_, ?_, C.sc0, ?_, ?_, ?_, ?_, ?_, ?_⟩\n',
                  '  have evc : vcpu.bound st y u = vcpu.bound st X u :=  -- a64: the bound-VCPU decline\n'
                  '    ro_congr G1 (fun m z => vcpu.bound m z u) (fun _ => rfl)\n'
                  '      (vcpu.bound.guard (gS := PathObl.guard st R (fun _ => True)) X u (D.uV u hu hu0))\n'
                  '      (vcpu.bound.guard (gS := PathObl.guard st R (fun _ => True)) y u (D.uV u hu hu0))\n'
                  '  refine ⟨?_, ?_, ?_, htcb, C.u0, ?_, ?_, ?_, ?_, C.sc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n'),
                 ('  · exact ⟨bh, by rw [← ehere]; exact hbh, hbt⟩\n',
                  '  · exact ⟨bh, by rw [← ehere]; exact hbh, hbt⟩\n'
                  '  · obtain ⟨i, h1, h2⟩ := C.vcpu; exact ⟨i, by rw [← evc]; exact h1, h2⟩  -- a64\n'),
                 ('(hLA : IoLayA K)', '(hU : E2E.UserOK K)'),
                 ('        obtain ⟨ha, hs⟩ := P.dsSafe hb\n', '        obtain ⟨ha, hs⟩ := P.dsNd hK hb  -- a64: x86_64 `dsSafe`\n'),
                 ('(stepOK_safe (m0 := m0) hK hLA ha hs)', '(OwnMap.stepOK_nondec (m0 := m0) hK hU ha hs)  -- a64: x86_64 `stepOK_safe`')],
    },
    # `PathObl` / `PathSide` / `ReadOnce` of the VM ReplyRecv local path over AArch64's sets; `UserOK` for x86_64's
    # `IoLayA` (`VmBase.dsNd`, `OwnMap.ko_aligned`), `once_of_guardG` (generated `P2/OnceGuard.lean`) for x86_64's
    # `once_of_guard` (same statement).
    'AccessVmRRO': {
        'imports': {'Fl4Proofs.P2.AccessVmObl': 'Fl4ProofsA64.P2.OnceGuard'},
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('(hU : E2E.UserOK K) (hLA : IoLayA K)', '(hU : E2E.UserOK K)'),
                 ('(hK : RegionOK K) (hLA : IoLayA K)', '(hK : RegionOK K) (hU : E2E.UserOK K)'),
                 ('rr_dec_alt hA hK hLA', 'rr_dec_alt hA hK hU'),
                 ('rr_dec_alt (m0 := m0) hA hK hLA', 'rr_dec_alt (m0 := m0) hA hK hU'),
                 ('(hE.1.base.dsSafe hx).1', '(hE.1.base.dsNd hK hx).1'),
                 ('  · by_contra hn\n    exact hx (ko_unaligned hK hLA hn)\n', '  · exact OwnMap.ko_aligned hK hU m0 x hx  -- a64\n'),
                 ('  have hU : ∀ q, IoRS (st := st) K Locks s q → ¬ q ∈ K.user := fun q hq => hq.2.1\n',
                  '  have hUs : ∀ q, IoRS (st := st) K Locks s q → ¬ q ∈ K.user := fun q hq => hq.2.1\n'),
                 ('once_of_guard hU p hz', 'once_of_guardG hUs p hz'),
                 ('import Fl4Proofs.P2.AccessVmRRD\n',
                  'import Fl4Proofs.P2.AccessVmRRD\nimport Fl4ProofsA64.P2.PathAgree  -- a64: `interp_agree`, `interp_mono`\n'),
                 ('IoRS', 'VmRS'), ('IoWS', 'VmWS'), ('IoDS', 'RrDS')],
    },
    # `ReadOnce` of the VM ReplyRecv tree at a receiver homed on another core, by walking the generated tree (x86_64
    # `P2/RrOnce.lean`): `rr_hro` discharges `rr_localPathG`'s `hro` (the hand-written `P2/RrLP.lean`), giving
    # `rr_localPathG2`. AArch64's tree reaches its extra bound-VCPU decline only after an accepted `schedulable_here`,
    # which the walk never passes. The SlJ / P3 members `rr_hroJ`, `rr_localPathJG2` are not ported.
    'RrOnce': {
        'imports': {'Fl4Proofs.P2.ProgGenLvLP': 'Fl4ProofsA64.P2.RrLP'},
        'drop': ['rr_hroJ', 'rr_localPathJG2'],
        'text': [('\n-/\nimport ', _S_NOTE + 'import '),
                 ('    (hLA : IoLayA K) {rptr ep : U64} (hm : E2E.MasksWr st)', '    {rptr ep : U64} (hm : E2E.MasksWr st)'),
                 ('rr_localPathG ar hA hK hU hLA hm hmA huf', 'rr_localPathG ar hA hK hU hm hmA huf'),
                 ('IoRS', 'VmRS'), ('IoWS', 'VmWS'), ('IoDS', 'RrDS')],
    },
})
# The non-VM ReplyRecv fast path's accepted run (x86_64 `P2/AccessFastRR.lean`'s `RrAcc` and
# `fastpath.reply_recv_found.guard`, the half the generated `P2/AccessFastRR.lean` leaves out), as the second AArch64
# output `P2/AccessFastRRU.lean` of the same x86_64 source (`<src>@<dst>` key, `generate` below). AArch64 deltas, as
# `AccessVmRR`'s: the bound-VCPU decline (`RRChecksG.vcpu`, `vcpu.bound.guard`), `set_vm_root`'s `VmRootR` (`RrAcc.uVr`,
# the guard's `hrv`: the receiver runs no VCPU), `RrAcc.uVc` (the receiver's `VCPU` word); and the UnknownSyscall reply's
# `trap_extra_reply` (`faults.handle_fault_reply.guardU` of the hand-written `P2/AccessReplyU.lean`: `RrAcc.uW1`, the
# receiver's `FAULT_W1`).
_generate_x86 = generate


def generate(root, mod):
    if '@' not in mod:
        return _generate_x86(root, mod)
    src_mod, dst_mod = mod.split('@')
    src = os.path.join(root, 'Fl4Proofs', 'P2', src_mod + '.lean')
    dst = os.path.join(root, 'Fl4ProofsA64', 'P2', dst_mod + '.lean')
    with open(src, encoding='utf-8') as f:
        text = f.read()
    return dst, STAMP % src_mod + port_text(text, MODULES[mod])


MODULES['AccessFastRR@AccessFastRRU'] = {
    'imports': {'Fl4Proofs.P2.AccessFastFault': 'Fl4ProofsA64.P2.AccessReplyU', 'Fl4Proofs.P2.FootSlRR': None},
    'drop': ['rrEnd', 'RrN5', 'rrEnd.guard', 'obj.Ntfn.state.guard', 'RrSW'],
    'text': [('\n-/\nimport ', '\n\nAArch64 copy (P2-A64S, `P2/AccessFastRRU.lean`): only `RrAcc` and `fastpath.reply_recv_found.guard`;\n'
              '`rrEnd`, `RrN5`, `rrEnd.guard`, `RrSW` are the generated `P2/AccessFastRR.lean`\'s, `obj.Ntfn.state.guard`\n'
              'A64 `P2/AccessVcpu.lean`\'s. AArch64 deltas: the bound-VCPU decline, `VmRootR` (`uVr`, `hrv`), `uVc`, `uW1`\n'
              '(`xtask/scripts/port_p2_a64.py`).\n-/\nimport '),
             ('  kr : R (krA (L := L) X0)\n  tab : RdTab (L := L) R X0\n', ''),
             ('  uVt : R (vtA u) ∧ R (core.num.U64.wrapping_add (vtA u) 8#u64)\n',
              '  uVr : VmRootR (L := L) R X0 u  -- a64: x86_64 `kr` / `tab` / `uVt` (`RdVm`)\n'
              '  uVc : R (core.num.U64.wrapping_add u 3664#u64)  -- a64: the bound-VCPU decline reads `u`\'s `VCPU`\n'
              '  uW1 : R (core.num.U64.wrapping_add u 3392#u64)  -- a64: `trap_extra_reply` reads `u`\'s `FAULT_W1`\n'),
             ('    (hy0 : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n',
              '    (hy0 : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n'
              '    (hrv : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc →\n'
              '      L.mem X0 (runVcpuA u) = 0#u64)  -- a64: the receiver runs no VCPU\n'),
             ("""    have hRV : RdVm (L := L) R X15 u := by
      refine ⟨K.uVt.1, K.uVt.2, ?_, ?_⟩
      · show R (core.num.U64.wrapping_add (L.ksb X15) _); rw [k15]; exact K.kr
      · refine fun hi hhi => ?_
        have aT := hAs hi hhi
        rw [k15, keepA _ aT.1 aT.2.1]
        exact K.tab hi hhi
""", """    have hRV : VmRootR (L := L) R X15 u := by  -- a64: x86_64 `RdVm`
      refine K.uVr.keep k15 ?_ fun hi hhi => ?_
      · rw [show runVcpuA u = core.num.U64.wrapping_add u 3672#u64 from rfl,
          w015.mem_eq (field_aligned hu' (by simp) (by simp))
          (tN u 3672#u64 P.hu (by simp) (by simp) (fun e => absurd e P.hut) (fun _ => by simp))]
        exact hrv u usc C
      · have aT := hAs hi hhi
        exact keepA _ aT.1 aT.2.1
"""),
             ('sporadic.sc_sporadic.guard X2 usc (fun _ => K.spo)', 'sporadic.sc_sporadic.guard X2 usc K.spo'),
             ("K.tBuf hu' hbw, e4]", "K.tBuf hu' K.uW1 K.uVc hbw, e4]  -- a64: `trap_extra_reply`"),
             ("    rw [if_pos hb5']\n    rw [obj.Tcb.bound_ntfn.guard t X0 K.tBn]\n",
              "    rw [if_pos hb5']\n"
              "    obtain ⟨i15, hv15, hv15'⟩ := C.vcpu  -- a64: the bound-VCPU decline\n"
              "    rw [vcpu.bound.guard X0 u K.uVc, hv15]; simp only [bind_ok]; rw [if_neg hv15']\n"
              "    rw [obj.Tcb.bound_ntfn.guard t X0 K.tBn]\n")],
}
# The fault message's register / buffer copies (x86_64 `P2/AccessFault.lean`; `copy_mrs_fault`, `set_mr`, `buf_set`
# have the same AArch64 bodies) as `P2/AccessFaultU.lean`, for the trap arm. Left out: `Regs` / `BufW` (A64
# `P2/AccessReplyU.lean`'s), `set_fault.guardU` (A64 `P2/AccessFault.lean`'s `set_fault.guard`), the
# `SYSCALL_MESSAGE` facts (12 registers on AArch64, `P2/AccessReplyU.lean`) and `set_mrs_fault.guardU` (AArch64's
# UnknownSyscall message ends with `trap_extra_mrs`: hand-written `P2/AccessTrapMrs.lean`).
MODULES['AccessFault@AccessFaultU'] = {
    'imports': {'Fl4Proofs.P2.AccessTail': 'Fl4ProofsA64.P2.AccessReplyU'},
    'drop': ['Regs', 'BufW', 'faults.set_fault.guardU', 'syscall_message_lt', 'syscall_message_len',
             'faults.set_mrs_fault.guardU'],
    'text': [('Generic over the Arch instance. No premises.\n-/',
              'Generic over the Arch instance. No premises.\n\n'
              'AArch64 copy (P2-A64S, `P2/AccessFaultU.lean`): the register / buffer copies only; a declaration marked\n'
              '`-- a64: dropped` is AArch64\'s elsewhere (`P2/AccessReplyU.lean`, `P2/AccessFault.lean`) or differs\n'
              '(`set_mrs_fault.guardU`: `P2/AccessTrapMrs.lean`; `xtask/scripts/port_p2_a64.py`).\n-/')],
}
# Step 4 of the syscall_local line (gen 3): `FootSlEntry`'s `sl_pre_agree` (the prefix's state agrees with the
# entry state; AccessSyscall's and the Sl* chain's user). `sl_rr_entry_foot` is not ported: no P2 module uses it
# (x86_64's users are P3 `SlOnceR2`), it needs `FootSyscall`'s `FootSl.pre_mono` and AArch64's entry differs.
MODULES['FootSlEntry'] = {
    'subs': [('392', '528')],  # 528: AArch64 `FAULT_IP` (register 34) at `256 + 8 r`
    'drop': ['sl_rr_entry_foot'],
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('import Fl4Proofs.P2.FootSlRR\n',
              'import Fl4Proofs.P2.FootSlRR\n'
              'import Fl4ProofsA64.P1.LocalTimerBase  -- a64: `ut_now` (x86_64 via P1 FastLocalDecline)\n'),
             ('  have e1 := set_fip_wr ht\' es1\n',
              '  have e1 := (fun {v : U64} (h : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1) =>\n'
              '    (by unfold obj.Tcb.set_reg at h; simp only [lift, bind_ok, L.write_eq] at h; exact (ok_inj_ff h).symm :\n'
              '      s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) es1  -- a64: x86_64 P1 `set_fip_wr`\n')],
}
# Gen 4 (the Sl* chain, step 2): `AccessSyscall`, `MoveSyscall`, `DecSl`. AArch64 deltas: the trap arm reads the
# syscall number from the current thread's `X8` after the prefix (`PreAcc.x8`; x86_64: a cast of `n`), the prefix
# writes `NEXT_IP - 4` at TCB offset 528; the trap arm takes the VM-fault line's `VmFootHyps` at the prefix's end
# (`hF`, x86_64 `FaultEntAt` with `hrecv` / `TimerOK`) and both arms P1's `RunVcpuInv` (`hRV`), the hand-written
# `P2/SlFaultA.lean`'s `fastpath.fault.guardS` / `rr_rv0`; `FltAcc` / `ScAcc` monotonicity is `P2/SlFaultA.lean`'s
# (AArch64's `FltAcc`); `RrAcc`'s `uVr` / `uVc` / `uW1` for x86_64's `kr` / `tab` / `uVt`; `tr_bind_same` / `tr_ite`
# from `P2/VmDec.lean` (x86_64 `AccessCSpace`).
_SY_HYP = [
    ('    (hrecv : SlTrap st s → ∀ X a1, LocalPre (st := st) ar s a (X, a1) → ∀ {ptr badge dest r : U64},\n'
     '      FaultChecks st X (L.curW s) ptr badge dest r → L.mem X (stA dest) = sched.TS_BLOCKED_ON_RECV)\n'
     '    (hF : SlTrap st s → ∀ X a1, LocalPre (st := st) ar s a (X, a1) →\n'
     '      FaultEntAt (L := L) T Cs Ω U Sg Rp X (L.curW s))\n',
     '    (hF : SlTrap st s → ∀ X a1, LocalPre (st := st) ar s a (X, a1) →\n'
     '      VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)  -- a64: x86_64 `hrecv`, `FaultEntAt`\n'),
    ('    (hTm : SlTrap st s → ∀ X a1, LocalPre (st := st) ar s a (X, a1) → TimerOK st T Cs X)\n', ''),
    ('    (hAs : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → AsidOff (L := L) Ω Sg X)\n',
     '    (hAs : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → AsidOff (L := L) Ω Sg X)\n'
     '    (hRV : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → RunVcpuInv st T X)  -- a64: P1 `RunVcpuInv`\n'),
]
_SY_FIP = ('  have e1 := set_fip_wr (hT _ hcT) es1\n',
           '  have e1 := (fun {v : U64} (h : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1) =>\n'
           '    (by unfold obj.Tcb.set_reg at h; simp only [lift, bind_ok, L.write_eq] at h; exact (ok_inj_ff h).symm :\n'
           '      s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) es1  -- a64: x86_64 P1 `set_fip_wr`\n')
_SY_NOTE = ('\n\nAArch64 copy (P2-A64S): the trap arm reads the syscall number from `X8` (`PreAcc.x8`), `FAULT_IP :=\n'
            '`NEXT_IP - 4`; the trap arm takes the VM-fault line\'s `VmFootHyps` [J] (`hF`, x86_64 `FaultEntAt` / `hrecv` /\n'
            '`TimerOK`) and both arms P1\'s `RunVcpuInv` [J] (`hRV`), as `P2/SlFaultA.lean` states; a declaration\n'
            'marked `-- a64: dropped` is AArch64\'s elsewhere (`xtask/scripts/port_p2_a64.py`).\n-/\n')
MODULES['AccessSyscall'] = {
    'imports': {'Fl4Proofs.P2.AccessFastRR': 'Fl4ProofsA64.P2.SlFaultA'},
    'text': [('\n-/\nimport ', _SY_NOTE + 'import '),
             ('  fi : W (regA (L.curW s) layout.reg.FAULT_IP)\n',
              '  fi : W (regA (L.curW s) layout.reg.FAULT_IP)\n'
              '  x8 : R (regA (L.curW s) layout.reg.X8)  -- a64: the trap arm reads the syscall number from `X8`\n'),
             ('wrapping_sub nx 2#u64', 'wrapping_sub nx 4#u64'), _SY_FIP] + _SY_HYP + [
             ('    simp only [↓reduceIte, if_pos hf] at h ⊢\n    try simp only [lift, bind_ok] at h ⊢\n'
              '    rw [fastpath.fault.guard ar hA (hI _ _ hP) (hrecv hS _ _ hP) (hF hS _ _ hP) (hy0f hS _ _ hP)\n'
              '      (hTm hS _ _ hP) (hAs _ _ hP) (hRWf hS _ _ hP) (hSWf hS _ _ hP) h]\n',
              '    simp only [↓reduceIte, if_pos hf] at h ⊢\n    try simp only [lift, bind_ok] at h ⊢\n'
              '    obtain ⟨i4, ei4, h⟩ := bind_eq_ok h  -- a64: the syscall number from `X8`\n'
              '    rw [obj.Tcb.reg.guard _ _ _ hpre.x8, ei4]; simp only [bind_ok, bind_tc_ok]\n'
              '    rw [fastpath.fault.guardS ar hA (lp_cur ar hA hT hN hcT hP) (hF hS _ _ hP) (hRV _ _ hP) hcT\n'
              '      (hy0f hS _ _ hP) (hRWf hS _ _ hP) (hSWf hS _ _ hP) h]  -- a64: `VmFootHyps`, `RunVcpuInv`\n'),
             ('(hy0r hS _ _ hP)\n      (hAs _ _ hP)',
              '(hy0r hS _ _ hP)\n      (fun u usc C => rr_rv0 ar (hRV _ _ hP) (hPl hS _ _ hP u usc C).hu C)  -- a64: `hrv`\n'
              '      (hAs _ _ hP)')],
}
_MV_HYP = [
    ('    (hrecv : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → ∀ {ptr badge dest r : U64},\n'
     '      FaultChecks st X (L.curW s) ptr badge dest r → L.mem X (stA dest) = sched.TS_BLOCKED_ON_RECV)\n'
     '    (hF : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → FaultEntAt (L := L) T Cs Ω U Sg Rp X (L.curW s))\n',
     '    (hF : ∀ X a1, LocalPre (st := st) ar s a (X, a1) →\n'
     '      VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X)  -- a64: x86_64 `hrecv`, `FaultEntAt`\n'),
    ('    (hTm : ∀ X a1, LocalPre (st := st) ar s a (X, a1) → TimerOK st T Cs X)\n', ''),
    _SY_HYP[2],
]
MODULES['MoveSyscall'] = {
    'drop': ['ScAcc.wmono', 'FltAcc.wmono'],
    'text': [('\n-/\nimport ', _SY_NOTE + 'import '),
             ('  fi := hW _ K.fi\n', '  fi := hW _ K.fi\n  x8 := K.x8  -- a64\n'),
             ('  kr := K.kr\n  tab := K.tab\n', ''),
             ('  uVt := K.uVt\n', '  uVr := K.uVr  -- a64: x86_64 `uVt`\n  uVc := K.uVc\n  uW1 := K.uW1\n')] + _MV_HYP + [
             ('    (hpre.wmono wn) (fun _ _ _ _ _ => by unfold RdHead; exact ⟨trivial, trivial, trivial⟩) hI hAs\n'
              '    (fun _ => hrecv) (fun _ => hF) (fun _ => hy0f) (fun _ => hTm)\n',
              '    (hpre.wmono wn) (fun _ _ _ _ _ => by unfold RdHead; exact ⟨trivial, trivial, trivial⟩) hI hAs hRV\n'
              '    (fun _ => hF) (fun _ => hy0f)  -- a64\n'),
             ('    (hpre.wmono wn) (fun _ _ _ _ _ => by unfold RdHead; exact ⟨trivial, trivial, trivial⟩) hI hAs\n'
              '    (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS)\n'
              '    (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS)\n',
              '    (hpre.wmono wn) (fun _ _ _ _ _ => by unfold RdHead; exact ⟨trivial, trivial, trivial⟩) hI hAs hRV\n'
              '    (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS) (fun h\' => absurd h\' hS)  -- a64\n')],
}
MODULES['DecSl'] = {
    'imports': {'Fl4Proofs.P2.AccessCSpace': 'Fl4ProofsA64.P2.VmDec'},
    'text': [('\n-/\nimport ', _SY_NOTE + 'import '),
             ('13568#u64', '223488#u64'),
             ('theorem sl_arm_dec_m (h : SlRdEq st m) {x : S} {a : A} {n : I64} {rp ep : U64}',
              'theorem sl_arm_dec_m (h : SlRdEq st m) {x : S} {a : A} {rp ep : U64}'),
             ('wrapping_sub next 2#u64', 'wrapping_sub next 4#u64'),
             ('wrapping_sub nx 2#u64', 'wrapping_sub nx 4#u64'),
             ('          let i4 ← lift (IScalar.hcast .U64 n)\n          fastpath.fault st ar',
              '          let i4 ← obj.Tcb.reg st (L.curW x) s2 layout.reg.X8  -- a64: x86_64 a cast of `n`\n'
              '          fastpath.fault st ar'),
             ('          let i4 ← lift (IScalar.hcast .U64 n)\n          fastpath.fault m ar',
              '          let i4 ← obj.Tcb.reg m (L.curW x) s2 layout.reg.X8  -- a64\n          fastpath.fault m ar'),
             ('  refine tr_ite (fun _ => tr_ite (fun _ ht => fault_dec_m h ht hn)\n    (fun _ ht => rr_dec_m h ht hn)) (fun _ h\' => h\')\n',
              '  refine tr_ite (fun _ => tr_ite (fun _ => ?_) (fun _ ht => rr_dec_m h ht hn)) (fun _ h\' => h\')\n'
              '  rw [h.ro s2 (fun n => obj.Tcb.reg n (L.curW x) s2 layout.reg.X8) (fun _ => rfl)]  -- a64: `X8`\n'
              '  exact tr_bind_same (fun _ _ ht => fault_dec_m h ht hn)\n'),
             ('  fi := by rw [hcur]; exact hpre.fi\n', '  fi := by rw [hcur]; exact hpre.fi\n  x8 := trivial  -- a64\n')] + _SY_HYP + [
             ('hpre hI hAs\n        (hrecv hS) (hF hS) (hy0f hS) (hTm hS) (hRWf hS)',
              'hpre hI hAs hRV\n        (hF hS) (hy0f hS) (hRWf hS)'),
             ('hpre hI hAs\n        (hPl hS)', 'hpre hI hAs hRV\n        (hPl hS)')],
}
# `SlObl`: `SlPreB`'s trap-arm `hF` is the VM-fault line's `VmFootHyps` [J] (x86_64 `hrecv`, `FaultEntAt`; `TimerOK`
# is not needed), and the new `hRV` [J] (P1's `RunVcpuInv`, both arms).
MODULES['SlObl'] = {
    'text': [('\n-/\nimport ', _SY_NOTE + 'import '),
             ('  hAs : ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → AsidOff (L := L) Ω Sg X\n',
              '  hAs : ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → AsidOff (L := L) Ω Sg X\n'
              '  /-- (a64) [J] P1\'s `RunVcpuInv` at the prefix\'s end (`P1/RunVcpu.lean`, as the VM-fault line\'s\n'
              '  `VmPre.rv`): the trap arm\'s handler and the ReplyRecv arm\'s receiver are blocked and run no VCPU. -/\n'
              '  hRV : ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → RunVcpuInv st T X\n'),
             ('  hrecv : SlTrap st s → ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → ∀ {ptr badge dest r : U64},\n'
              '    FaultChecks st X (L.curW s) ptr badge dest r → L.mem X (stA dest) = sched.TS_BLOCKED_ON_RECV\n'
              '  hF : SlTrap st s → ∀ a X a1, LocalPre (st := st) ar s a (X, a1) →\n'
              '    FaultEntAt (L := L) T Cs Ω U Sg Rp X (L.curW s)\n',
              '  /-- (a64) [J] the VM-fault line\'s `VmPre.hyp` bundle at the prefix\'s end (`VmFootHyps`: `BXI`, the\n'
              '  handler cap typed, the user words and buffers placed, `AsidOff`; x86_64 `hrecv` and `FaultEntAt`, whose\n'
              '  parts the chain uses are theorems of it, `P2/SlFaultA.lean`). -/\n'
              '  hF : SlTrap st s → ∀ a X a1, LocalPre (st := st) ar s a (X, a1) →\n'
              '    VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z X\n'),
             ('  hTm : SlTrap st s → ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → TimerOK st T Cs X\n', ''),
             ('(E.hI a) (E.hAs a)\n    (fun h\' => E.hrecv h\' a) (fun h\' => E.hF h\' a) (fun h\' => E.hy0f h\' a) (fun h\' => E.hTm h\' a)\n',
              '(E.hI a) (E.hAs a) (E.hRV a)\n    (fun h\' => E.hF h\' a) (fun h\' => E.hy0f h\' a)  -- a64\n'),
             ('(E.hI a) (E.hAs a)\n      E.hSt (fun h\' => E.hrecv h\' a) (fun h\' => E.hF h\' a) (fun h\' => E.hy0f h\' a) (fun h\' => E.hTm h\' a)\n',
              '(E.hI a) (E.hAs a) (E.hRV a)\n      E.hSt (fun h\' => E.hF h\' a) (fun h\' => E.hy0f h\' a)  -- a64\n')],
}
# `SlThr`: the prefix's `FAULT_IP` at 528; the trap arm's `X8` read before `fastpath.fault`.
MODULES['SlThr'] = {
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('  have e1 := set_fip_wr ht\' es1\n',
              '  have e1 := (fun {v : U64} (h : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v = ok s1) =>\n'
              '    (by unfold obj.Tcb.set_reg at h; simp only [lift, bind_ok, L.write_eq] at h; exact (ok_inj_ff h).symm :\n'
              '      s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) v)) es1  -- a64: x86_64 P1 `set_fip_wr`\n'),
             ('KF.val = 392', 'KF.val = 528'),
             ('    try simp only [lift, bind_ok] at h\n    exact ⟨s2, a1, hP, Or.inl ⟨hS, _, h⟩⟩\n',
              '    try simp only [lift, bind_ok] at h\n'
              '    obtain ⟨i4, -, h4⟩ := bind_eq_ok h  -- a64: the syscall number from `X8`\n'
              '    exact ⟨s2, a1, hP, Or.inl ⟨hS, i4, h4⟩⟩\n')],
}
# `SlDecG`: the declining arms on a store guarded to a read set. AArch64 deltas: the bound-VCPU declines (`fastpath.fault`
# after `schedulable_here`, `reply_recv_found` after `sufficient`) read the thread's `VCPU` word (`DestDec.rest`,
# `UDec.rest` gain it); the trap arm's `X8` read (`PreDec.x8`); `FAULT_IP := NEXT_IP - 4`.
_VC = ('      rw [vcpu.bound.guard (gS := gS) X d (Dd.rest HF.aff).2.2.2.2]  -- a64: the bound-VCPU decline\n'
       '      refine tr_bind_same (fun _ _ => ?_)\n'
       '      refine tr_ite (fun _ h\' => h\') (fun _ => ?_)\n')
MODULES['SlDecG'] = {
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('    R (core.num.U64.wrapping_add d 3432#u64) ∧ R (scA d) ∧ R (inqA d) ∧ R (prioA d)\n',
              '    R (core.num.U64.wrapping_add d 3432#u64) ∧ R (scA d) ∧ R (inqA d) ∧ R (prioA d) ∧\n'
              '      R (core.num.U64.wrapping_add d 3664#u64)  -- a64: the bound-VCPU decline\n'),
             ('      have HF := here_facts (L := L) (show fastpath.schedulable_here st X d = ok true by rw [hb, hbt])\n',
              '      have HF := here_facts (L := L) (show fastpath.schedulable_here st X d = ok true by rw [hb, hbt])\n' + _VC),
             ('(Dd.rest HF.aff).2.2.2]', '(Dd.rest HF.aff).2.2.2.1]'),
             ('      ∀ usc, obj.Tcb.sc st u X = ok usc → usc ≠ 0#u64 → RdHead (L := L) R X usc\n',
              '      (∀ usc, obj.Tcb.sc st u X = ok usc → usc ≠ 0#u64 → RdHead (L := L) R X usc) ∧\n'
              '      R (core.num.U64.wrapping_add u 3664#u64)  -- a64: the bound-VCPU decline\n'),
             ('    obtain ⟨-, -, hpu, hhd⟩ := U.rest HF.aff\n', '    obtain ⟨-, -, hpu, hhd, huv⟩ := U.rest HF.aff\n'),
             ('    rw [sporadic.sufficient.guard (gS := gS) ar X a i5 0#u64 (hhd i5 e5 hn5)]\n'
              '    refine tr_bind_same (fun b6 _ => ?_)\n'
              '    refine tr_ite (fun _ => ?_) (fun _ h\' => h\')\n',
              '    rw [sporadic.sufficient.guard (gS := gS) ar X a i5 0#u64 (hhd i5 e5 hn5)]\n'
              '    refine tr_bind_same (fun b6 _ => ?_)\n'
              '    refine tr_ite (fun _ => ?_) (fun _ h\' => h\')\n'
              '    rw [vcpu.bound.guard (gS := gS) X u huv]  -- a64: the bound-VCPU decline\n'
              '    refine tr_bind_same (fun _ _ => ?_)\n'
              '    refine tr_ite (fun _ h\' => h\') (fun _ => ?_)\n'),
             ('  fi : W (regA (L.curW s) layout.reg.FAULT_IP)\n',
              '  fi : W (regA (L.curW s) layout.reg.FAULT_IP)\n  x8 : R (regA (L.curW s) layout.reg.X8)  -- a64\n'),
             ('theorem sl_pre_dec {T : Set U64} (hA : P0.ArchTotal ar) {s : S} {a : A} {n : I64} {rp ep : U64}',
              'theorem sl_pre_dec {T : Set U64} (hA : P0.ArchTotal ar) {s : S} {a : A} {rp ep : U64}'),
             ('wrapping_sub next 2#u64', 'wrapping_sub next 4#u64'),
             ('          let i4 ← lift (IScalar.hcast .U64 n)\n          fastpath.fault st ar',
              '          let i4 ← obj.Tcb.reg st (L.curW s) s2 layout.reg.X8  -- a64: x86_64 a cast of `n`\n'
              '          fastpath.fault st ar'),
             ('          let i4 ← lift (IScalar.hcast .U64 n)\n          fastpath.fault gS ar',
              '          let i4 ← obj.Tcb.reg gS (L.curW s) s2 layout.reg.X8  -- a64\n          fastpath.fault gS ar'),
             ('  exact tr_ite (fun _ => tr_ite (fun h1 => hfa h1 _ _ _ hP)\n    (fun h1 => hra h1 _ _ hP)) (fun _ h\' => h\')\n',
              '  refine tr_ite (fun _ => tr_ite (fun h1 => ?_) (fun h1 => hra h1 _ _ hP)) (fun _ h\' => h\')\n'
              '  rw [obj.Tcb.reg.guard (gS := gS) _ _ _ hp.x8]  -- a64: `X8`\n'
              '  exact tr_bind_same (fun _ _ => hfa h1 _ _ _ hP)\n'),
             ('hp hhd (n := n) (rp := rp)', 'hp hhd (rp := rp)')],
}
MODULES['SlHome'] = {
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('E.preG.fl, E.preG.nx,\n      Or.inl rfl⟩', 'E.preG.fl, E.preG.nx,\n      Or.inl rfl, E.preG.x8⟩'),
             ('Or.inl (by rw [hcur]; exact E.preG.nx), trivial⟩',
              'Or.inl (by rw [hcur]; exact E.preG.nx), trivial,\n      Or.inl (by rw [hcur]; exact E.preG.x8)⟩'),
             ('(core.num.U64.wrapping_sub nx 2#u64) ht\'', '(core.num.U64.wrapping_sub nx 4#u64) ht\''),
             ('KF.val = 392', 'KF.val = 528')],
}
# `SlLay`: AArch64's ASID table has 128 entries (`atAF`, `ks + 772352`; `RegionOKX.asidT`).
MODULES['SlLay'] = {
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('the 2048 words at `ks_base + 288000`', 'AArch64: the 128 words at `ks_base + 772352`'),
             ('  asidT : ∀ hi : U64, hi.val < 2048 → region K (atAF K.ksb hi)',
              '  asidT : ∀ hi : U64, hi.val < 128 → region K (atAF K.ksb hi)  -- a64: 128 entries\n   ')],
}
# `SlDecL`: `FAULT_IP` at TCB offset 528, `NEXT_IP` (`ELR_EL1`) at 512, `MSG_INFO` is `X1`; `PreAcc.x8` (the current
# thread's `X8`, a home word); the bound-VCPU declines read the decided thread's `VCPU` word (gate-owned).
MODULES['SlDecL'] = {
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('KF.val = 392', 'KF.val = 528'), ('(L.curW s).val + 392', '(L.curW s).val + 528'),
             ('o.val ≠ 392', 'o.val ≠ 528'),
             ('layout.reg.RSI', 'layout.reg.X1'),
             ('  have hKN\' : KN.val = 368 := by rw [hKN]; simp [layout.reg.NEXT_IP]\n  obtain ⟨KF, hKF, eKF⟩ := fip_eq hT hcT\n',
              '  have hKN\' : KN.val = 512 := by rw [hKN]; simp [layout.reg.NEXT_IP]  -- a64: `ELR_EL1`\n'
              '  obtain ⟨KF, hKF, eKF⟩ := fip_eq hT hcT\n'
              '  obtain ⟨KX, hKX, eKX⟩ := regA_eq (hT _ hcT) (r := layout.reg.X8) (by simp [layout.reg.X8])  -- a64\n'
              '  have hKX\' : KX.val = 320 := by rw [hKX]; simp [layout.reg.X8]\n'),
             ('(by simp [GField]) hcA).1, ?_, ?_⟩\n', '(by simp [GField]) hcA).1, ?_, ?_, ?_⟩\n'),
             ('      (by simp only [TimerField]; omega) (by simp only [GField]; omega) hcA).2\n\ntheorem preAcc_of',
              '      (by simp only [TimerField]; omega) (by simp only [GField]; omega) hcA).2\n'
              '  · rw [eKX]  -- a64: `X8`\n'
              '    exact (rs_tcb_home hX hc (by omega) (by omega) (by omega) (by simp only [GateField]; omega)\n'
              '      (by simp only [TimerField]; omega) (by simp only [GField]; omega) hcA).1\n\ntheorem preAcc_of'),
             ('        (by simp [TimerField]) (by simp [GField]) hh).1,\n'
              '      rs_tcb_gate hX ht (by simp) (by simp) (by simp) (by simp [GateField])⟩⟩\n',
              '        (by simp [TimerField]) (by simp [GField]) hh).1,\n'
              '      rs_tcb_gate hX ht (by simp) (by simp) (by simp) (by simp [GateField]),\n'
              '      rs_tcb_gate hX ht (o := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField])⟩⟩  -- a64: `VCPU`\n'),
             ('        rs_tcb_gate hX ht (by simp) (by simp) (by simp) (by simp [GateField]), fun usc eu hne => ?_⟩⟩\n',
              '        rs_tcb_gate hX ht (by simp) (by simp) (by simp) (by simp [GateField]), fun usc eu hne => ?_,\n'
              '        rs_tcb_gate hX ht (o := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField])⟩⟩  -- a64: `VCPU`\n')],
}
# `SlAccL`: the accepted arms' access facts from the ownership map, over AArch64's `FltAcc` / `RrAcc`. AArch64 deltas:
# `FltAcc`'s fields (`tl : VmTailAcc`, the bound-VCPU word `dvc`, `FLAGS` `tfl`, the seven fault words `tfw`), the
# trap arm's `fltAcc_wn` re-stated over them; `set_vm_root`'s words (`VmRootR`, `vmRootR_sl`: x86_64 `RdVm`'s `kr` /
# `tab` / `dvt` / `uVt`), the handler running no VCPU from `SlPreB.hF` / `hRV` (`sl_flt_rv0`, `rr_rv0`);
# `RrAcc.uVc` / `uW1`; `FAULT_IP` at 528; the ASID table's 128 entries (`TabRd`, `SlAccIn.pool`); `PreAcc.x8`.
# `ScAcc.rmono` / `FltAcc.rmono` are `P2/SlFaultA.lean`'s.
_VMROOT_SL = '''/-- (a64) **`set_vm_root d`'s words at the prefix state** (`VmRootR`; x86_64 `RdVm`'s `kr` / `tab` / `dvt`), for a
thread `d` of `T` that is a heap TCB fit for its `STATE` writes and runs no VCPU: its `VCPU`, `VTABLE` slot,
`HIGH_VSPACE` words, `STATE`, `RUN_VCPU`, the kernel root, the ASID table and its pools are `SlRS s` words
(`SlAccC`), and this core's node is off them (`BXI` at the prefix state). -/
theorem vmRootR_sl (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (Hh : SlHere (st := st) K Z Scs found s) (Ai : SlAccIn (st := st) ar K Locks Z Scs found s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {d : U64} (hdT : d ∈ T) (hdt : K.heap d = some .tcb)
    (hds : Safe0 (L.cpu s) (Locks s) (L.mem s) d) (hrv : L.mem X (runVcpuA d) = 0#u64) :
    VmRootR (L := L) (SlRS (st := st) K Locks s) X d := by
  have C := slAccC_of ar hA hK hX E Hh Ai LP
  obtain ⟨⟨Q, Rq, hSQ⟩, -, -, hSg, -⟩ := E.hI a X a1 LP
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hΩ := hSQ.omega
  have hdA := hSQ.tcbs d hdT
  have hAs := E.hAs a X a1 LP
  have hct : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
  have hkr : core.num.U64.wrapping_add (L.ksb X) layout.ks.KERNEL_ROOT ∈ Ω :=
    hSg.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  have hv8 : core.num.U64.wrapping_add (vtA d) 8#u64 = fld d 40#u64 := by
    rw [vtA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  have hh8 : core.num.U64.wrapping_add (hvA d) 8#u64 = fld d 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
  have tw : ∀ o : U64, 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → ¬ GateField o.val → ¬ TimerField o.val →
      SlRS (st := st) K Locks s (core.num.U64.wrapping_add d o) :=
    fun o h1 h2 h3 hg hT => (rw_tcb_safe hX hdt h1 h2 h3 hg hT hds).1
  have hvt := rs_tslot (st := st) hK hX hdt (s := s) (Locks := Locks) (i := layout.tcb.SLOT_VTABLE)
    (by simp [layout.tcb.SLOT_VTABLE])
  rw [← vtA_slot] at hvt
  have hne : ∀ b, VmRdW (L := L) X d b → L.nodeAt X (L.cpu X) layout.node.CUR_TIME ≠ b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact node_ne_field hN hct hdT hdA (show (3664#u64 : U64).val < 4096 by simp)
    · rw [vtA_eq]; exact node_ne_field hN hct hdT hdA (show (32#u64 : U64).val < 4096 by simp)
    · rw [hv8]; exact node_ne_field hN hct hdT hdA (show (40#u64 : U64).val < 4096 by simp)
    · rw [hvA_eq]; exact node_ne_field hN hct hdT hdA (show (192#u64 : U64).val < 4096 by simp)
    · rw [hh8]; exact node_ne_field hN hct hdT hdA (show (200#u64 : U64).val < 4096 by simp)
    · exact fun e => out_ne_node (hΩ _ hkr) hcC hN hct (congrArg UScalar.val e)
    · rw [stA_eq]; exact node_ne_field hN hct hdT hdA (show (3328#u64 : U64).val < 4096 by simp)
    · exact node_ne_field hN hct hdT hdA (show (3672#u64 : U64).val < 4096 by simp)
    · exact fun e => out_ne_node (hΩ _ (hAs hi hhi).1) hcC hN hct (congrArg UScalar.val e)
    · exact fun e => out_ne_node (hΩ _ ((hAs hi hhi).2.2 hne0 lo hlo).1) hcC hN hct (congrArg UScalar.val e)
  have hR : ∀ b, VmRdW (L := L) X d b → SlRS (st := st) K Locks s b := by
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact rs_tcb_gate hX hdt (o := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    · exact hvt.1
    · exact hvt.2
    · rw [hvA_eq]; exact tw 192#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
    · rw [hh8]; exact tw 200#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
    · exact C.kr
    · rw [stA_eq]; exact tw 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
    · exact tw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
    · exact (C.tab hi hhi).1
    · exact (C.tab hi hhi).2 lo hlo hne0
  exact vmRootR_of hrv ⟨nodeAt_aligned hN hct (by simp [layout.node.CUR_TIME]), hne⟩
    fun b hb => ⟨(hR b hb).1, hR b hb⟩

'''
_FLT_WN = '''set_option maxHeartbeats 4000000 in
/-- **The trap arm's access facts from the ownership map**, writes in `SlWN` (AArch64's `FltAcc`: the tail's words
`VmTailAcc` with `set_vm_root`'s `vmRootR_sl`, the handler running no VCPU by `SlPreB.hF` / `hRV`). -/
theorem fltAcc_wn (hA : P0.ArchTotal ar) (hK : RegionOK K) (hX : RegionOKX K) {s : S}
    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)
    (N : SlEnt (st := st) K Locks found s) (Hh : SlHere (st := st) K Z Scs found s)
    (Ai : SlAccIn (st := st) ar K Locks Z Scs found s) (hS : SlTrap st s)
    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {ptr badge dest r : U64}
    (hc : FaultChecks st X (L.curW s) ptr badge dest r) :
    FltAcc (L := L) Z (SlRS (st := st) K Locks s) (SlWN (st := st) K Locks s) X (L.curW s) ptr dest r := by
  have I : SlThrIn (st := st) K Locks found.1 s := slThrIn_of hK hX (preAcc_of ar hX E Hh) E.hSt.1 N
  have C := slAccC_of ar hA hK hX E Hh Ai LP
  obtain ⟨-, -, -, -, ecs, -⟩ := sl_pre_agree (Cs := ∅) ar hA E.hT E.hN E.hcT LP
  have hc0 := E.hSt.1
  have hs0 := E.hSt.2
  obtain ⟨hep, hlk⟩ := trap_ep ar hA E N I hS LP hc
  obtain ⟨hdt, hds, -, -⟩ := E.hSd hS a X a1 LP hc
  have ecw := lp_cur ar hA E.hT E.hN E.hcT LP
  have hF := E.hF hS a X a1 LP
  have hdT : dest ∈ T := (sl_flt_q hF ecw hc dest (Or.inl rfl)).1
  have hrv := sl_flt_rv0 hF (E.hRV a X a1 LP) ecw hc
  have nT : ∀ {t o : U64}, K.heap t = some .tcb → 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      o.val ≠ 528 → ¬ SlDS (L := L) s (core.num.U64.wrapping_add t o) := fun ht h1 h2 h3 h4 =>
    not_slDS_tcb hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu ht h1 h2 h3 h4
  obtain ⟨hz, -, -, hco⟩ := Ai.dsc hS a X a1 LP hc
  have eSc : L.mem X (scA dest) = L.mem s (scA dest) :=
    lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hdt 3464#u64 (by simp) (by simp) (by simp)).2.2
      (nT hdt (by simp) (by simp) (by simp) (by simp))
  obtain ⟨r1, a1h⟩ := hX.epW _ hep layout.ep.HEAD (by simp [layout.ep.HEAD]) (by simp [layout.ep.HEAD])
  obtain ⟨r2, a2h⟩ := hX.epW _ hep layout.ep.TAIL_STATE (by simp [layout.ep.TAIL_STATE])
    (by simp [layout.ep.TAIL_STATE])
  obtain ⟨hrp, hlr⟩ := Ai.frp hS a X a1 LP hc
  obtain ⟨r3, a3h⟩ := hX.rpW _ hrp layout.reply.TCB (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
  have tfw : ∀ o : U64, 3376 ≤ o.val → o.val ≤ 3424 → o.val % 8 = 0 →
      SlWN (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) o) := fun o h1 h2 h3 =>
    (rwn_tcb hK hX hc0 (by omega) (by omega) h3 (by simp only [GateField]; omega)
      (by simp only [TimerField]; omega) hs0 (by omega)).2
  exact
  { tl :=
    { nd := C.nd
      dt := C.dt
      vr := vmRootR_sl ar hA hK hX E Hh Ai LP hdT hdt hds hrv
      dsc0 := rs_tcb_gate hX hdt (o := 3464#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      diq := (rw_tcb_safe hX hdt (o := 3592#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) hds).1
      dyt := (rw_tcb_safe hX hdt (o := 3472#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) hds).1
      dst := by
        rw [stA_eq]
        exact (rw_tcb_safe hX hdt (o := 3328#u64) (by simp) (by simp) (by simp) (by simp [GateField])
          (by simp [TimerField]) hds).1
      dfi := (regs_safe hX hdt hds (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])).1
      dni := (regs_wn hK hX hdt hds (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])).2
      dsw := ⟨(rwn_tcb hK hX hdt (o := 3480#u64) (by simp) (by simp) (by simp) (by simp [GateField])
          (by simp [TimerField]) hds (by simp)).2,
        (rwn_tcb hK hX hdt (o := 3488#u64) (by simp) (by simp) (by simp) (by simp [GateField])
          (by simp [TimerField]) hds (by simp)).2⟩
      spo := by
        rw [eSc]
        obtain ⟨-, am, hin, -⟩ := sc_off hX hz (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
          (by simp [layout.sc.SPORADIC])
        exact (scAcc_here hX hz hco).rd _ am hin
      dsc := by
        rw [eSc]
        exact scAcc_wn hK hX hz hco
      csc := by
        rw [ecs]
        obtain ⟨hz', -, -, hco'⟩ := Hh.cs
        exact scAcc_wn hK hX hz' hco'
      tm := C.tm
      rh := fun h => ⟨(C.rh h).1, (C.rh h).2.1⟩ }
    cd := C.cd
    rhd := fun h => (C.rh h).2.2
    fh := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact ⟨(I.fh hS).1, (I.fh hS).2.1⟩
    eph := slRWN_of_lock hK a1h r1 hlk
    ept := slRWN_of_lock hK a2h r2 hlk
    tfw := ⟨tfw 3376#u64 (by simp) (by simp) (by simp), tfw 3384#u64 (by simp) (by simp) (by simp),
      tfw 3392#u64 (by simp) (by simp) (by simp), tfw 3400#u64 (by simp) (by simp) (by simp),
      tfw 3408#u64 (by simp) (by simp) (by simp), tfw 3416#u64 (by simp) (by simp) (by simp),
      tfw 3424#u64 (by simp) (by simp) (by simp)⟩
    tf := fun o ho => (rwn_tcb hK hX hc0 (by omega) (by omega) (by omega) (by simp only [GateField]; omega)
      (by simp only [TimerField]; omega) hs0 (by omega)).1
    tfl := (preAcc_of ar hX E Hh).fl
    treg := fun _ hr => (regs_safe hX hc0 hs0 hr).1
    trp := (rwn_tcb hK hX hc0 (o := 3360#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) hs0 (by simp)).2
    drp := (rw_tcb_safe hX hdt (o := 3360#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) hds).1
    daf := rs_tcb_gate hX hdt (o := 3520#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    ddo := rs_tcb_gate hX hdt (o := 3432#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    dpr := rs_tcb_gate hX hdt (o := 3448#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    dvc := rs_tcb_gate hX hdt (o := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    den := (rw_tcb_safe hX hdt (o := 3496#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) hds).1
    dib := rs_tcb_gate hX hdt (o := 3512#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    dbs := fun sl hsl => by
      rw [tcb_slot_val] at hsl
      obtain rfl := ok_inj_ff hsl
      exact rs_tslot hK hX hdt (by simp [layout.tcb.SLOT_BUFFER])
    dw := ⟨(rwn_tcb hK hX hdt (o := 3496#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) hds (by simp)).2,
      (rwn_tcb hK hX hdt (o := 3504#u64) (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) hds (by simp)).2⟩
    dreg := fun _ hr => (regs_wn hK hX hdt hds hr).2
    nxt := fun hne => by
      obtain ⟨hnt, hq, hb⟩ := Ai.nq hS a X a1 LP hc hne
      have eSt : L.mem X (stA (L.mem X (nextA .Ep dest))) = L.mem s (stA (L.mem X (nextA .Ep dest))) := by
        rw [stA_eq]
        exact lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hnt 3328#u64 (by simp) (by simp) (by simp)).2.2
          (nT hnt (by simp) (by simp) (by simp) (by simp))
      have eBl : L.mem X (blockA (L.mem X (nextA .Ep dest))) = L.mem s (blockA (L.mem X (nextA .Ep dest))) :=
        lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hnt 3336#u64 (by simp) (by simp) (by simp)).2.2
          (nT hnt (by simp) (by simp) (by simp) (by simp))
      rw [eSt] at hq
      rw [eBl] at hb
      exact ⟨(rw_tcb_q hX hnt (o := 3504#u64) (by simp) (by simp) (by simp) (by simp [GField]) hq
        (by rw [hb]; exact hlk)).2, nonDec_tcb hK hX hnt (o := 3504#u64) (by simp) (by simp) (by simp) (by simp)⟩
    buf := fun rb hrb hne i hi => ⟨(slRW_of_user (Ai.fbuf hS a X a1 LP hc rb hrb hne i hi)).2,
      nonDec_user hK hX (Ai.fbuf hS a X a1 LP hc rb hrb hne i hi)⟩
    rt := (slRWN_of_lock hK a3h r3 hlr).2 }'''
MODULES['SlAccL'] = {
    'drop': ['ScAcc.rmono', 'FltAcc.rmono', 'fltAcc_wn'],
    'text': [('\n-/\nimport ', _S_NOTE + 'import '),
             ('import Fl4Proofs.P2.SlDecL\n',
              'import Fl4Proofs.P2.SlDecL\nimport Fl4ProofsA64.P2.VmRBaseW  -- a64: `node_ne_field`, `out_ne_node`, `wadd_wadd`\n'),
             ('  kr := hR _ K.kr\n  tab hi hhi := ⟨hR _ (K.tab hi hhi).1, fun lo hlo hne => hR _ ((K.tab hi hhi).2 lo hlo hne)⟩\n', ''),
             ('  uVt := ⟨hR _ K.uVt.1, hR _ K.uVt.2⟩\n',
              '  uVr := K.uVr.rmono hR  -- a64: x86_64 `uVt`\n  uVc := hR _ K.uVc\n  uW1 := hR _ K.uW1\n'),
             ('  pool : ∀ hi : U64, hi.val < 2048 →', '  pool : ∀ hi : U64, hi.val < 128 →  -- a64: 128 entries\n   '),
             ('  tab : RdTab (L := L) R X\n', '  tab : TabRd (L := L) R X  -- a64: x86_64 `RdTab`\n'),
             ('o.val ≠ 392', 'o.val ≠ 528'),
             ('-- a64: dropped fltAcc_wn (AArch64 body differs)', _VMROOT_SL + _FLT_WN),
             ('    kr := C.kr\n    tab := C.tab\n    tSt := D.tSt\n', '    tSt := D.tSt\n'),
             ('    uVt := by\n      rw [vtA_slot]\n      exact rs_tslot hK hX hut (by simp [layout.tcb.SLOT_VTABLE])\n',
              '    uVr := vmRootR_sl ar hA hK hX E Hh Ai LP (E.hPl hS a X a1 LP u usc hc).hu hut hus\n'
              '      (rr_rv0 ar (E.hRV a X a1 LP) (E.hPl hS a X a1 LP u usc hc).hu hc)  -- a64: x86_64 `uVt`\n'
              '    uVc := rs_tcb_gate hX hut (o := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField])\n'
              '    uW1 := (rwn_tcb hK hX hut (o := 3392#u64) (by simp) (by simp) (by simp) (by simp [GateField])\n'
              '      (by simp [TimerField]) hus (by simp)).1\n'),
             ('nonDec_node hK hX E.hN Hh.ksb Hh.cpu h1 h2⟩, trivial, trivial, ?_⟩\n  rw [eKF]\n'
              '  exact nonDec_tcb hK hX E.hSt.1 (by omega) (by omega) (by omega) (by omega)\n',
              'nonDec_node hK hX E.hN Hh.ksb Hh.cpu h1 h2⟩, trivial, trivial, ?_, trivial⟩\n  rw [eKF]\n'
              '  exact nonDec_tcb hK hX E.hSt.1 (by omega) (by omega) (by omega) (by omega)\n')],
}
# `SlAccJ`: `SlAccIn`'s P1 parts from `SlPreB.hF` (`VmFootHyps`, via `P2/SlFaultA.lean`'s `sl_flt_q` / `sl_flt_rp`;
# x86_64 `FaultEntAt`'s `FaultEnt.hq` / `hsc` and `hrecv`); the receiver's SC nonzero from `schedulable_here`.
_FLT_Q = 'sl_flt_q (E.hF hS a X a1 LP) (lp_cur ar hA E.hT E.hN E.hcT LP) hc'
MODULES['SlAccJ'] = {
    'imports': {'Fl4Proofs.P1.ScAffInv': 'Fl4ProofsA64.P1.ScAff'},
    'text': [('\n-/\nimport ', _SY_NOTE + 'import '),
             ('  have hce := hXI.core_eq htT hs0\n',
              '  have hce := hXI.2.2.aff.core_eq htT hs0  -- a64: x86_64 P1 `XInv.core_eq` (`P1/ScAffInv.lean`)\n'),
             ('theorem nq_of (hSe : SlSets K T Rp Scs Nt H Z) {s : S}',
              'theorem nq_of (hA : P0.ArchTotal ar) (hSe : SlSets K T Rp Scs Nt H Z) {s : S}'),
             ('''  obtain ⟨⟨Q, R, hSQ⟩, -, -, -, -⟩ := E.hI a X a1 LP
  obtain ⟨Ee, EQ, w1, -, -, w4, -, -, -, k0, k3, -, -⟩ := hSQ.eps
  obtain ⟨-, rest, FE⟩ := (E.hF hS a X a1 LP).2 ptr badge dest r hc
  have hpE : ptr ∈ Ee := (k0 ptr).2 (Or.inl (by rw [← hSe.heap]; exact he))
  have hEQ : EQ ptr = dest :: rest := (w1 ptr hpE).2.2.unique E.hT FE.hq
  cases rest with
  | nil => exact (hne (by simpa using FE.hq.last)).elim
  | cons y ys =>
    have hn : L.mem X (nextA .Ep dest) = y := ((Seg_cons _ _ _ _ _ _).1 FE.hq.seg).2.1
    have hyq : y ∈ EQ ptr := by rw [hEQ]; simp
    obtain ⟨-, hb, -⟩ := w4 ptr hpE y hyq
    have hst : L.mem X (stA y) = L.mem X (stA dest) := k3 ptr hpE y hyq dest (by rw [hEQ]; simp)
    rw [hn]
    exact ⟨hSe.tcb (FE.hq.mem y (by simp)), queued_recv (hst.trans (E.hrecv hS a X a1 LP hc)), hb⟩
''', '''  obtain ⟨hyT, hb, hst⟩ := %s _ (Or.inr ⟨hne, rfl⟩)  -- a64: `VmFootHyps`
  exact ⟨hSe.tcb hyT, queued_recv hst, hb⟩
''' % _FLT_Q),
             ('theorem frp_of (hSe : SlSets K T Rp Scs Nt H Z) {s : S}',
              'theorem frp_of (hA : P0.ArchTotal ar) (hSe : SlSets K T Rp Scs Nt H Z) {s : S}'),
             ('  hSe.reply ((E.hF hS a X a1 LP).2 ptr badge dest r hc).1\n',
              '  hSe.reply (sl_flt_rp (E.hF hS a X a1 LP) (lp_cur ar hA E.hT E.hN E.hcT LP) hc)  -- a64: `VmFootHyps`\n'),
             ('''  obtain ⟨-, hB, hXI, -, hSC⟩ := E.hI a X a1 LP
  obtain ⟨-, rest, FE⟩ := (E.hF hS a X a1 LP).2 ptr badge dest r hc
  have hdT : dest ∈ T := FE.hq.mem dest (by simp)
''', '''  obtain ⟨-, hB, hXI, -, hSC⟩ := E.hI a X a1 LP
  obtain ⟨hdT, -, hrcv⟩ := %s dest (Or.inl rfl)  -- a64: `VmFootHyps`
''' % _FLT_Q),
             ('  have hsc0 : L.mem X (scA dest) ≠ 0#u64 := FE.hsc\n',
              '  have hsc0 : L.mem X (scA dest) ≠ 0#u64 := (here_facts (L := L) hc.here).sc  -- a64\n'),
             ('Or.inl (Or.inr (Or.inl (E.hrecv hS a X a1 LP hc)))', 'Or.inl (Or.inr (Or.inl hrcv))'),
             ('''  obtain ⟨-, rest, FE⟩ := (E.hF hS a X a1 LP).2 ptr badge dest r hc
  have hdT : dest ∈ T := FE.hq.mem dest (by simp)
  have HF := here_facts (L := L) hc.here
''', '''  have hdT : dest ∈ T := (%s dest (Or.inl rfl)).1  -- a64: `VmFootHyps`
  have HF := here_facts (L := L) hc.here
''' % _FLT_Q),
             ('  pool : ∀ hi : U64, hi.val < 2048 →', '  pool : ∀ hi : U64, hi.val < 128 →  -- a64: 128 entries\n   '),
             ('⟨frp_of ar hSe E hS LP hc,', '⟨frp_of ar hA hSe E hS LP hc,'),
             ('nq := fun hS a X a1 LP {_p _b _d _r} hc hne => nq_of ar hSe E hS LP hc',
              'nq := fun hS a X a1 LP {_p _b _d _r} hc hne => nq_of ar hA hSe E hS LP hc')],
}
# `SlHereJ` without P3 (the P2-only cut): `SlAccK.jz` and `rbuf_of` (P3 `JAtZ.rbufAt`) are left out and `SlAccK`
# keeps x86_64's `SlAccJ.rbuf` [J] as its field `rbuf`; `fbuf_of` from `SlPreB.hF` (`VmFootHyps.buf` / `user`).
MODULES['SlHereJ'] = {
    'imports': {'Fl4Proofs.P3.XTopJointRBuf': None},
    'drop': ['rbuf_of'],
    'text': [('\n-/\nimport ', '\n\nAArch64 copy (P2-A64S): the P2-only cut, without P3: `SlAccK.jz` and `rbuf_of` (P3 `JAtZ.rbufAt`) are\n'
              'left out and `SlAccK.rbuf` [J] is x86_64\'s `SlAccJ.rbuf`; `fbuf_of` comes from `SlPreB.hF` (`VmFootHyps.buf` /\n'
              '`user`, x86_64 m61\'s `FaultEnt.hbuf`); `FAULT_IP := NEXT_IP - 4`; the ASID table has 128 entries\n'
              '(`xtask/scripts/port_p2_a64.py`).\n-/\nimport '),
             ('(core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 2#u64)',
              '(core.num.U64.wrapping_sub (L.mem s (regA (L.curW s) layout.reg.NEXT_IP)) 4#u64)'),
             ('theorem fbuf_of (hUu : ∀ b ∈ U, b ∈ K.user) {s : S}',
              'theorem fbuf_of (hA : P0.ArchTotal ar) (hUu : ∀ b ∈ U, b ∈ K.user) {s : S}'),
             ('''  obtain ⟨-, rest, FE⟩ := (E.hF hS a X a1 LP).2 ptr badge dest r hc
  have hb := FE.hbuf
  rw [hrb, WP.spec_ok] at hb
  intro hne i hi
  have hu := hb hne i hi
  exact ⟨(FE.hU _ hu).1.1, hUu _ hu⟩
''', '''  have hF := E.hF hS a X a1 LP  -- a64: `VmFootHyps`
  obtain ⟨hdT, -, -⟩ := %s dest (Or.inl rfl)
  have hb := hF.buf dest hdT
  rw [hrb, WP.spec_ok] at hb
  intro hne i hi
  have hu := hb hne i hi
  exact ⟨(hF.user _ hu).1.1, hUu _ hu⟩
''' % _FLT_Q),
             ('  pool : ∀ hi : U64, hi.val < 2048 →', '  pool : ∀ hi : U64, hi.val < 128 →  -- a64: 128 entries\n   '),
             ('''  /-- [J] the entry state is a state of the joint invariant (`P3.JAtZ`) whose user words
  (`Z.B`) are the layout's, as for `OwnMap.layoutJ` (P2/OwnJAtZ.lean). Gives `SlAccJ.rbuf`
  (`rbuf_of`, P3's `JAtZ.rbufAt`). -/
  jz : ∃ (A' : Type) (arI : machine.Arch A') (AR : A' → Fl4Spec.Cr3 → Prop) (Zx : Fl4Proofs.P3.XSets)
    (Hx : Heap) (Cx Ax : Set U64) (Lst : U64 → List U64) (D : Set U64) (a' : A') (σ : Fl4Spec.State Unit),
    Fl4Proofs.P3.JAtZ (L := L) arI AR Zx Hx Cx Ax Lst D s a' σ ∧ K.user = {b | ∃ wp ∈ Zx.B, wp.1 = b}
''', '''  /-- (a64) [J] as x86_64's `SlAccJ.rbuf` (the P2-only cut: x86_64 derives it from P3's `JAtZ.rbufAt`, `jz`). -/
  rbuf : ¬ SlTrap st s → ∀ a X a1, LocalPre (st := st) ar s a (X, a1) → ∀ buf,
    msg.lookup_ipc_buffer st X false (L.curW s) = ok buf → BufW (fun b => Aligned b ∧ b ∈ K.user) buf
'''),
             ('''  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, J, hKu⟩ := Ak.jz
  exact
  { pool := Ak.pool, frl := Ak.frl
    rbuf := fun _ a X a1 LP buf hb => rbuf_of ar hA hK hX E Hj.ksb Hj.cpu J hKu LP hb
    fbuf := fun hS a X a1 LP {_p _b _d _r} hc rb hrb => fbuf_of ar hUu E hS LP hc rb hrb }
''', '''  exact
  { pool := Ak.pool, frl := Ak.frl
    rbuf := Ak.rbuf  -- a64: the P2-only cut
    fbuf := fun hS a X a1 LP {_p _b _d _r} hc rb hrb => fbuf_of ar hA hUu E hS LP hc rb hrb }
''')],
}
MODULES['SlEntJ'] = {'text': [('\n-/\nimport ', _S_NOTE + 'import ')]}
MODULES['SlLP'] = {'text': [('\n-/\nimport ', _S_NOTE + 'import ')]}
# `ProgGenSyLP`: the generated AArch64 tree `Sy` (`P2/ProgGenSyTop.lean`; x86_64 `ProgGenLTop`): `sl_localPathG`.
MODULES['ProgGenSyLP'] = {
    'imports': {'Fl4Proofs.P2.ProgGenLTop': 'Fl4ProofsA64.P2.ProgGenSyTop'},
    'text': [('\n-/\nimport ', _S_NOTE + 'import ')],
}
# Gen 6 (`ReadOnce` of the syscall entry, `sl_localPathG2`): x86_64's `SlOnce*` chain over the A64 P2 chain. The
# entry facts are bundled in the hand-written `P2/SlNUA.lean`'s `SlOF` (x86_64's `SlOF` with `B : SlNB` for P3's
# `SlJAt`: `RegionOK`, `RegionOKX`, the kernel base and core, and the new [J] `SlNUK` (no kernel-state global, ASID
# table or pool word is a user word); P1's user words `U` stay a parameter, x86_64 fixes them to `K.user`).
# `SlOnceL`: the generic `Once` tools; `loop1_once_iter` / `hfr_once` are AArch64's own (`P2/SlOnceU.lean`: the loop
# bodies call `sanitise_for_tcb`, `handle_fault_reply` ends with `trap_extra_reply`), `us_ne_cap` is
# `P2/AccessReplyU.lean`'s.
_G6_U = [('{Cs Ω Sg Ac : Set U64}', '{Cs Ω U Sg Ac : Set U64}'), ('Cs Ω Sg Ac s)', 'Cs Ω U Sg Ac s)')]
MODULES['SlOnceL'] = {
    'imports': {'Fl4Proofs.P2.ProgGenL21': 'Fl4ProofsA64.P2.ProgGenSyTop',
                'Fl4Proofs.P2.AccessReply': 'Fl4ProofsA64.P2.AccessReplyU'},
    'drop': ['loop1_once_iter', 'us_ne_cap', 'hfr_once'],
    'text': [('\nNo premises.\n-/\nimport ',
              '\nNo premises.\n\nAArch64 copy (P2-A64S): the generic tools and `l1W` / `L1Rd` only; `loop1_once_iter` and `hfr_once` are\n'
              'AArch64\'s own (`P2/SlOnceU.lean`: the loop bodies call `sanitise_for_tcb`, `handle_fault_reply` ends with\n'
              '`trap_extra_reply`), `us_ne_cap` is `P2/AccessReplyU.lean`\'s (`xtask/scripts/port_p2_a64.py`).\n-/\nimport ')],
}
# `SlOnceN`: `interp_guard_meet`, `rrDec_nu`, `sl_dec_guardN`, `sl_once_accN`. `SlOF`, `slOF_of`, the `NU` word
# helpers and `rdHead_hereN` are `P2/SlNUA.lean`'s (AArch64: `SlNUK` for P3's `SlJAt`); `fltAcc_nuT` (AArch64's
# `FltAcc`) and `sl_trap_acc_guardN` (AArch64's `guard_acc` arguments) are `P2/SlNUF.lean`'s; x86_64's `RdTab`
# (`SlJAt.tabNU`, `rdTabN`) is inside AArch64's `VmRootR`. Deltas: `PreDec.x8`, `UDec`'s `VCPU` word, the A64
# `slCom_nu` / `rrDR_nu` / `fltDec_nu` arguments.
MODULES['SlOnceN'] = {
    'subs': [('392', '528')],  # 528: AArch64 `FAULT_IP`
    'imports': {'Fl4Proofs.P2.SlJLk2': 'Fl4ProofsA64.P2.SlNUA', 'Fl4Proofs.P2.ProgGenWire': None,
                'Fl4Proofs.P2.FootTimerIrqJC': None},
    'drop': ['SlOF', 'slOF_of', 'scAccNU', 'nuReg', 'nuRegs', 'rdHead_hereN', 'SlJAt.tabNU', 'rdTabN', 'fltAcc_nuT',
             'sl_trap_acc_guardN'],
    'text': _G6_U + [
        ('\nNo premises beyond the entry facts.\n-/\nimport ',
         '\nNo premises beyond the entry facts.\n\nAArch64 copy (P2-A64S): `interp_guard_meet`, `rrDec_nu`, `sl_dec_guardN`, `sl_once_accN`; `SlOF`,\n'
         '`slOF_of` and the `NU` helpers are `P2/SlNUA.lean`\'s (`SlNUK` [J] for P3\'s `SlJAt`), `fltAcc_nuT` and\n'
         '`sl_trap_acc_guardN` `P2/SlNUF.lean`\'s (AArch64\'s `FltAcc`); x86_64\'s `RdTab` is inside AArch64\'s `VmRootR`\n'
         '(`xtask/scripts/port_p2_a64.py`).\n-/\nimport '),
        ('rrDR_nu ar hA B E F.C hS LP', 'rrDR_nu ar hA B E (slSets_conv K) F.N F.Hh F.Ai hS LP'),
        ('slCom_nu ar hA B E LP', 'slCom_nu ar hA B E F.Hh F.Ai LP'),
        ('        tw 3448#u64 (by simp) (by simp) (by simp), fun usc eu hne => ?_⟩⟩',
         '        tw 3448#u64 (by simp) (by simp) (by simp), fun usc eu hne => ?_,\n'
         '        tw 3664#u64 (by simp) (by simp) (by simp)⟩⟩  -- a64: `VCPU`'),
        ('      nuReg hX E.hSt.1 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]), trivial⟩\n'
         '  refine syscall.handle_syscall_local.guard_dec',
         '      nuReg hX E.hSt.1 (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP]), trivial,\n'
         '      nuReg hX E.hSt.1 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩  -- a64: `X8`\n'
         '  refine syscall.handle_syscall_local.guard_dec'),
        ('(fun _ X a1 n\' LP hf => fastpath.fault.guard_dec (fltDec_nu ar hA F.B E LP) hf hn)',
         '(fun hS X a1 n\' LP hf =>\n'
         '      fastpath.fault.guard_dec (fltDec_nu ar hA F.B E F.N F.Hh F.Ai F.I hS LP) hf hn)'),
    ],
}
# `SlOnceP` (`sl_pre_once`): the trap arm reads the syscall number from the current thread's `X8` (`PreDec.x8`) after
# the prefix, then `fastpath.fault`; `NEXT_IP - 4`, `FAULT_IP` at 528 (`set_fip_wr`, P2/SlFaultA.lean).
MODULES['SlOnceP'] = {
    'imports': {'Fl4Proofs.P2.SlOnceN': 'Fl4ProofsA64.P2.SlNUF'},
    'text': [('\nNo premises.\n-/\nimport ', _S_NOTE + 'import '),
             ('      | (rw [if_pos hi1] at h ⊢; exact hfa (htr hi1) X a1 _ LP h Wd)\n',
              '''      | (rw [if_pos hi1] at h ⊢
         -- a64: the syscall number from `X8`
         refine once_gstep (W0 := W0) hR0 hW0 (R.obj.Tcb.reg_nz _ _) h (fun r h1 => ?_) (fun r h1 hk Wd _ => ?_)
         · rw [R.obj.Tcb.reg_eq] at h1 ⊢
           rw [obj.Tcb.reg.guard (gS := PathObl.guard st R0 W0) _ X _ hp.x8]
           exact h1
         rw [R.obj.Tcb.reg_eq] at h1
         obtain ⟨n8, -, rfl⟩ := bind_shape h1
         dsimp only at hk ⊢
         exact hfa (htr hi1) X a1 _ LP hk Wd)
''')],
}
# `SlOnceA` / `SlOnceB` (the decided thread homed elsewhere): AArch64 deltas `PreDec.x8` (`sl_alt_preDec`), the A64
# `fltDec_nu` arguments, P1's user words `U`.
MODULES['SlOnceA'] = {
    'text': _G6_U + [
        ('\nNo premises beyond the entry facts (`SlOF`).\n-/\nimport ', _S_NOTE + 'import '),
        ('    ?_, ?_, ?_, ?_, ?_⟩\n  · show NU K (L.nodeAt s\' (L.cpu s\') layout.node.CUR_TIME)',
         '    ?_, ?_, ?_, ?_, ?_, ?_⟩\n  · show NU K (L.nodeAt s\' (L.cpu s\') layout.node.CUR_TIME)'),
        ('  · rw [hcur]; exact nuReg hX E.hSt.1 (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])\n',
         '  · rw [hcur]; exact nuReg hX E.hSt.1 (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])\n'
         '  · rw [hcur]  -- a64: `X8`\n'
         '    exact ⟨F.P.preG.x8, nuReg hX E.hSt.1 (r := layout.reg.X8) (by simp [layout.reg.X8])⟩\n'),
        ('fltDec_nu ar hA B E LP', 'fltDec_nu ar hA B E F.N F.Hh F.Ai I hS LP'),
        # a64: `split` exceeds simp's step limit on AArch64's larger `fastpath.fault` tree: `by_cases` instead
        ('  split\n  · simp only [Once]\n  rename_i hi\n  rw [if_neg hi] at h2\n',
         '  by_cases hi : (i != sched.ACTION_RESUME_CURRENT) = true  -- a64: x86_64 `split`\n'
         '  · rw [if_pos hi]; simp only [Once]\n  rw [if_neg hi] at h2 ⊢\n'),
        ('      split\n      · simp only [Once]\n      rename_i hi1\n      rw [if_neg hi1] at h2\n',
         '      by_cases hi1 : (i1 != obj.EP_RECV) = true  -- a64: x86_64 `split`\n'
         '      · rw [if_pos hi1]; simp only [Once]\n      rw [if_neg hi1] at h2 ⊢\n'),
        ('      subst e\n      split\n      · exact ⟨_, interp_ret\' _ _ _ _ _⟩\n      rename_i hz0\n      rw [if_neg hz0] at h2\n',
         '      rw [← e]  -- a64: x86_64 `subst`, `split`\n      by_cases hz0 : v0 = 0#u64\n'
         '      · rw [if_pos hz0]; exact ⟨_, interp_ret\' _ _ _ _ _⟩\n      rw [if_neg hz0] at h2 ⊢\n'),
    ],
}
MODULES['SlOnceB'] = {
    'text': _G6_U + [('\nNo premises beyond the entry facts (`SlOF`).\n-/\nimport ', _S_NOTE + 'import ')],
}
# `SlOnceR1` (`RrAccNB`, `rrAccNB_nu`): AArch64's `RrAcc` fields (`uVr : VmRootR` for x86_64's `kr` / `tab` / `uVt`,
# the receiver's `VCPU` (`uVc`) and `FAULT_W1` (`uW1`) words, AccessFastRRU's rule), `VmRootR.meet`, `vmRootR_nu`
# (P2/SlNUF.lean) with the receiver running no VCPU (`rr_rv0`), FAULT_IP at 528.
MODULES['SlOnceR1'] = {
    'subs': [('392', '528')],
    'imports': {'Fl4Proofs.P2.SlOnce': 'Fl4ProofsA64.P2.SlOnceT'},
    'text': _G6_U + [
        ('\nNo premises beyond the entry facts (`SlOF`).\n-/\nimport ', _S_NOTE + 'import '),
        ('  kr : R (krA (L := L) X0)\n  tab : RdTab (L := L) R X0\n', ''),
        ('  uVt : R (vtA u) ∧ R (core.num.U64.wrapping_add (vtA u) 8#u64)\n',
         '  uVr : VmRootR (L := L) R X0 u  -- a64: x86_64 `kr` / `tab` / `uVt`\n'
         '  uVc : R (core.num.U64.wrapping_add u 3664#u64)  -- a64\n'
         '  uW1 : R (core.num.U64.wrapping_add u 3392#u64)  -- a64\n'),
        ('K.cd, K.kr, K.tab, K.tSt,', 'K.cd, K.tSt,'),
        ('K.uFi, K.uVt, K.eTS,', 'K.uFi, K.uVr, K.uVc, K.uW1, K.eTS,'),
        ('theorem RrAccNB.meet ',
         '/-- (a64) `VmRootR` for two read sets gives it for the meet. -/\n'
         'theorem VmRootR.meet {R1 R2 : U64 → Prop} {X0 : S} {u : U64} (h1 : VmRootR (L := L) R1 X0 u)\n'
         '    (h2 : VmRootR (L := L) R2 X0 u) : VmRootR (L := L) (fun q => R1 q ∧ R2 q) X0 u :=\n'
         '  ⟨h1.1, fun q ha hn => by\n'
         '    by_cases hq : R1 q\n'
         '    · exact h2.2 q ha fun h => hn ⟨hq, h⟩\n'
         '    · exact h1.2 q ha hq⟩\n\n'
         'theorem RrAccNB.meet '),
        ('  kr := ⟨K1.kr, K2.kr⟩\n  tab hi hhi := ⟨⟨(K1.tab hi hhi).1, (K2.tab hi hhi).1⟩, fun lo hlo hne =>\n'
         '    ⟨(K1.tab hi hhi).2 lo hlo hne, (K2.tab hi hhi).2 lo hlo hne⟩⟩\n', ''),
        ('  uVt := ⟨⟨K1.uVt.1, K2.uVt.1⟩, ⟨K1.uVt.2, K2.uVt.2⟩⟩\n',
         '  uVr := VmRootR.meet K1.uVr K2.uVr  -- a64\n  uVc := ⟨K1.uVc, K2.uVc⟩\n  uW1 := ⟨K1.uW1, K2.uW1⟩\n'),
        ('slCom_nu ar hA B E LP', 'slCom_nu ar hA B E F.Hh F.Ai LP'),
        ('rrDR_nu ar hA B E F.C hS LP', 'rrDR_nu ar hA B E (slSets_conv K) F.N F.Hh F.Ai hS LP'),
        ('''    kr := by
      show NU K (core.num.U64.wrapping_add (L.ksb X) layout.ks.KERNEL_ROOT)
      rw [kX]
      exact B.nuKs E.hN (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
    tab := rdTabN ar hA B E Hh LP
''', ''),
        ('''    uVt := by
      rw [vtA_slot]
      exact nu_tslot hK hX hut (by simp [layout.tcb.SLOT_VTABLE])
''', '''    uVr := vmRootR_nu ar hA B E Hh F.Ai LP (E.hPl hS a X a1 LP u usc hc).hu hut
      (rr_rv0 ar (E.hRV a X a1 LP) (E.hPl hS a X a1 LP u usc hc).hu hc)  -- a64: x86_64 `kr` / `tab` / `uVt`
    uVc := tw _ hut 3664#u64 (by simp) (by simp) (by simp)
    uW1 := tw _ hut 3392#u64 (by simp) (by simp) (by simp)
'''),
    ],
}
# `SlOnceR2` (`rr_acc_once`): AccessFastRRU's deltas (the bound-VCPU decline in the checks, `VmRootR` kept to the
# switch with the receiver running no VCPU (`hrv`), `sc_sporadic.guard`'s arity) and AArch64's `hfr_once`
# (P2/SlOnceU.lean: `trap_extra_reply`, the receiver's `FAULT_W1` / `VCPU` words, `t ≠ u`).
MODULES['SlOnceR2'] = {
    'text': [
        ('\n-/\nimport Fl4Proofs.P2.SlOnceR1\n',
         _S_NOTE + 'import Fl4Proofs.P2.SlOnceR1\nimport Fl4ProofsA64.P2.SlOnceU  -- a64: AArch64\'s `hfr_once`\n'),
        ('    rr_gs PathObl.R.obj.Tcb.bound_ntfn_eq (obj.Tcb.bound_ntfn.guard (gS := PathObl.guard st R W) t X0 K.tBn)\n',
         '    -- a64: the bound-VCPU decline\n'
         '    rr_gs PathObl.R.vcpu.bound_eq (vcpu.bound.guard (gS := PathObl.guard st R W) X0 u K.uVc)\n'
         '    obtain ⟨iv, -, rfl⟩ := bind_shape h1\n'
         '    try dsimp only at ht ⊢\n'
         '    rr_dec ((iv != 0#u64) = true)\n'
         '    rr_gs PathObl.R.obj.Tcb.bound_ntfn_eq (obj.Tcb.bound_ntfn.guard (gS := PathObl.guard st R W) t X0 K.tBn)\n'),
        ('    (hy0 : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n',
         '    (hy0 : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc → L.mem X0 (yieldA u) = 0#u64)\n'
         '    (hrv : ∀ u usc, RRChecks st ar X0 a t rptr ep u usc →\n'
         '      L.mem X0 (runVcpuA u) = 0#u64)  -- a64: the receiver runs no VCPU\n'),
        ('''      have hRV : RdVm (L := L) R X15 u := by
        refine ⟨K.uVt.1, K.uVt.2, ?_, ?_⟩
        · show R (core.num.U64.wrapping_add (L.ksb X15) _); rw [k15]; exact K.kr
        · refine fun hi hhi => ?_
          have aT := hAs hi hhi
          rw [k15, keepA _ aT.1 aT.2.1]
          exact K.tab hi hhi
''', '''      have hRV : VmRootR (L := L) R X15 u := by  -- a64: x86_64 `RdVm`
        refine K.uVr.keep k15 ?_ fun hi hhi => ?_
        · rw [show runVcpuA u = core.num.U64.wrapping_add u 3672#u64 from rfl,
            w015.mem_eq (field_aligned hu' (by simp) (by simp))
            (tN u 3672#u64 P.hu (by simp) (by simp) (fun e => absurd e P.hut) (fun _ => by simp))]
          exact hrv u usc C
        · have aT := hAs hi hhi
          exact keepA _ aT.1 aT.2.1
'''),
        ('sporadic.sc_sporadic.guard (gS := PathObl.guard st R W) X2 usc (fun _ => K.spo)',
         'sporadic.sc_sporadic.guard (gS := PathObl.guard st R W) X2 usc K.spo'),
        ('    refine hfr_once hR0 hu\' (fun r hr => hW0 _ (K.uReg r hr)) K.tMi K.uFt.1 K.tReg K.tBuf hty3 _ hh ?_ Wd\n',
         '    refine hfr_once hR0 hu\' ht\' P.hut (fun r hr => hW0 _ (K.uReg r hr)) K.tMi K.uFt.1 K.tReg K.tBuf K.uW1 K.uVc\n'
         '      hty3 _ hh ?_ Wd  -- a64: `trap_extra_reply`\n'),
    ],
}
# --- end P2-A64S ---

# --- A64-S1B ---
# The layout bridge (A64-P3 gen 2, stage S1b). `SlJEnt@SlJLayA`: x86_64 `P2/SlJEnt.lean`'s first section only
# (`regionOKX_of` from `LayP` and its region lemmas), which uses no P3; the rest of the file (the `SlJAt` bundle over
# P3's `JAtZ`) is cut (`cut`: the text from the first marker up to the second is removed), and the module docstring
# replaced. AArch64 delta: the ASID table has 128 entries (`RegionOKX.asidT`).
_generate_lr = generate


def generate(root, mod):
    rules = MODULES[mod]
    if 'cut' not in rules:
        return _generate_lr(root, mod)
    src_mod, dst_mod = mod.split('@')
    src = os.path.join(root, 'Fl4Proofs', 'P2', src_mod + '.lean')
    dst = os.path.join(root, 'Fl4ProofsA64', 'P2', dst_mod + '.lean')
    with open(src, encoding='utf-8') as f:
        text = f.read()
    for a, b in rules['cut']:
        i = text.find(a)
        j = text.find(b, i + len(a)) if i >= 0 else -1
        if i < 0 or j < 0:
            raise SystemExit('port_p2_a64: cut markers not found: %r .. %r' % (a, b))
        text = text[:i] + text[j:]
    return dst, STAMP % src_mod + rules.get('head', '') + port_text(text, rules)


MODULES['SlJEnt@SlJLayA'] = {
    'cut': [('/-\n# P2 (line slj)', 'import Fl4Proofs.P2.SlLP'),
            ('/-! ## The bundled entry premise -/', 'end Fl4Proofs.P2.PathObl')],
    'head': '''/-
# P2 (AArch64, A64-P3 S1b): `RegionOKX` from the placement `LayP`

The P3-free first section of x86_64 `P2/SlJEnt.lean`: `regionOKX_of` (`RegionOKX` from `LayP` and five layout facts)
and its region lemmas (`LayP.slj_slot_uniq`, `slj_region_slot`, `slj_region_obj`, `slj_region_node`). x86_64's
`SlJAt` bundle (over P3's `JAtZ`) is not ported; the AArch64 layout bridge from P1 is `P2/S1bLay.lean`.
AArch64 delta: the ASID table's 128 entries (`asidT`). No premises beyond the theorems' hypotheses.
-/
''',
    'imports': {'Fl4Proofs.P2.SlLP': 'Fl4ProofsA64.P2.SlLay', 'Fl4Proofs.P2.OwnJAtZ': 'Fl4ProofsA64.P2.OwnLayout',
                'Fl4Proofs.P3.XTopJointEntryInv29': None},
    'text': [('(hasid : ∀ hi : U64, hi.val < 2048 →', '(hasid : ∀ hi : U64, hi.val < 128 →  -- a64: 128 entries\n   '),
             # gen 4 (A64-P3 S1b, the 00:45Z ruling: `RegionOKX` at 224, `tslot` for `i < 7`): the TCBs' seven slots.
             ('the TCBs\' six slots are', 'the TCBs\' seven slots (AArch64) are'),
             ('    (hts : ∀ t, K.heap t = some .tcb → ∀ i : U64, i.val < 6 → slotIdx t i ∈ K.slots)\n',
              '    (hts : ∀ t, K.heap t = some .tcb → ∀ i : U64, i.val < 7 → slotIdx t i ∈ K.slots)  -- a64: seven slots\n')],
}
# gen 3: x86_64 `P1/FastFaultEntU.lean`'s `BXI.reΩ` only (the fault-path lemmas after it are cut), as the new A64 P1
# module `P1/BXIReOmega.lean` (the `∈ Ω` half of `AsidOff` at `Heap.omega` with the ASID-table words added,
# `P2/S1bOmega.lean`). AArch64 delta: the kernel-state globals' bound `13568 -> 223488` (`SgOK.ksΩ`).
MODULES['../P1/FastFaultEntU@../P1/BXIReOmega'] = {
    'cut': [('/-\n# The fault fast path\'s reads', 'import Fl4Proofs.P1.FastTailFault'),
            ('variable {A : Type _} (ar : machine.Arch A)', 'end\n\nend Fl4Proofs.P1')],
    'head': '''/-
# P1 (AArch64, A64-P3 S1b gen 3): `BXI` over another word set

x86_64 `P1/FastFaultEntU.lean`'s `BXI.reΩ` (its first declaration; the fault-path lemmas after it are not ported):
`BXI` moves from `Ω` to any `Ω'` whose words are `Ω` words or words of a set `V` placed like kernel words (outside
the TCBs and nodes, off the endpoints and notifications), that holds the frame words `Sg` and the kernel-state
globals. Every invariant of `BXI` reads `Ω` only through "an `Ω` word is outside the TCBs / nodes / endpoints"
(anti-monotone) or "these words are `Ω` words" (`Sg`, the SCs' words, the block). The A64 layout bridge
(`P2/S1bOmega.lean`) takes `Ω' = Heap.omega H ∪` the ASID-table words (x86_64's `OmegaU`), so `AsidOff Ω' Sg` holds.
AArch64 delta: the globals' bound 223488 (`SgOK.ksΩ`). No premises beyond the theorem's hypotheses.
-/
''',
    'imports': {'Fl4Proofs.P1.FastTailFault': 'Fl4ProofsA64.P1.QueueBudget2'},
    'subs': [('13568', '223488')],
}
# --- end A64-S1B ---

# --- P2-A64NB ---
# The NBWait local path's base (x86_64 `par/p2-nbw`'s closure, traced by line P2-A64T gen 10): the x86_64 I/O-port /
# invocation modules `AccessIo*`, `IoOnceB`, `ViewSafeIoAcc`, `InvBlkFin`, `InvDelEnt` (and single declarations of
# `AccessIo`, `AccessCSpace`, `FootVm`) cut to the declarations the NBWait path uses. A key's `keep` lists the
# declarations kept (every other declaration's paragraph becomes one `-- a64: not ported` line; a paragraph declaring a
# kept and a left-out name is an error); `re` lists regex substitutions applied after the other rules. AArch64 deltas:
# `IoPre.lay` is AArch64's `VmLayA` (`P2/VmPre.lean`; P2-A64S's `own_*` lemmas of `P2/VmRBase.lean` serve unchanged);
# the registers `CAP` / `MSG_INFO` / `R10` are `X0` / `X1` / `X2` (`RDI` / `RSI` -> `X0` / `X1`); `FAULT_IP` is TCB
# offset 528 (x86_64 392) and the prefix writes `NEXT_IP - 4`; `ks::NODES` 223488; `Cap.decode`'s extra
# `HighVSpace` arm; the `finish` lemmas x86_64 `FootTimerFin` copies are AArch64's `PathObl.LT.*`.
_NB_LT = ['schedRes', 'check_domain_time_any', 'schedule_res_eq', 'running_ne_vm', r'vcpu\.check\.guard_running',
          'nd_at']
_NB_LT_RE = [(r"(?<![\w.'])(" + '|'.join(_NB_LT) + r")(?![\w'])", r'LT.\1')]
_NB_NOTE = ('\n\nAArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line '
            '`-- a64: not ported`\nmarks one left out (`xtask/scripts/port_p2_a64.py`).\n-/\n')
_NB_REG = [(r'\blayout\.reg\.R10\b', 'layout.reg.X2'), (r'\blayout\.reg\.RDI\b', 'layout.reg.X0'),
           (r'\blayout\.reg\.RSI\b', 'layout.reg.X1')]


def keep_decls(text, names):
    paras = re.split(r'(\n\s*\n)', text)
    left = set(names)
    out = []
    dropped = False
    for p in paras:
        decl = HDR.findall(p)
        if decl:
            hit = [n for n in decl if n in left]
            if hit and len(hit) != len(decl):
                raise SystemExit('port_p2_a64: keep block declares %r, keeps only %r' % (decl, hit))
            if not hit:
                p = '-- a64: not ported %s' % ', '.join(decl)
                dropped = True
            else:
                left.difference_update(hit)
                dropped = False
        elif dropped and p.strip() and p[:1] in ' \t':
            raise SystemExit('port_p2_a64: indented paragraph after a left-out declaration: %r' % p[:60])
        out.append(p)
    if left:
        raise SystemExit('port_p2_a64: keep target not found: %r' % sorted(left))
    return ''.join(out)


# --- P2-A64X gen 15: `set_timer_dec_guardS` (x86_64 line p3mc's `P2/StDecG.lean`) for `TCB_SetTimer`'s `AvDecA` ---
# Only `set_timer_dec_guardS` (the declined run on `MaxR ∩ StRd`); `st_tok_run` / `withinM_of_within` (over x86_64
# `StFhCert`) are not ported. AArch64 deltas as `FootTimerSetDec`'s (`_ST_SUBS`, `sched_quiet`'s
# `IPI_PENDING_HI`, the target's VCPU link in `set_timer_target_ok`), plus AArch64 `StRd`'s target disjunct
# (`affA target ∨ target + 3664`).
_STG_NOTE = ('\n\nAArch64 copy (P2-A64X gen 15, `xtask/scripts/port_p2_a64.py`): `set_timer_dec_guardS` only (`st_tok_run` /\n'
             '`withinM_of_within` are not ported); AArch64 `StRd` also holds the target\'s VCPU link (offset 3664), read\n'
             'by `set_timer_target_ok`.\n-/\n')
MODULES.update({
    'StDecG': {
        'keep': ['set_timer_dec_guardS'],
        'imports': {'Fl4Proofs.P2.StFhCert': None},
        'subs': _ST_SUBS,
        'text': [
            ('\n-/\nimport ', _STG_NOTE + 'import '),
            ('open Fl4Proofs.P2.PathObl (GRd stfh_bind stfh_ite stfh_ret)\n', ''),  # a64: `StFhCert`'s, not ported
            ('open Fl4Proofs.P2.PathObl (Within WithinM SProg)\n', ''),  # a64: its section ports nothing
            ('(Or.inl (by simp))) (Or.inr (Or.inr (Or.inl rfl)))\n',
             '(Or.inl (by simp)))\n    (Or.inr (Or.inr (Or.inl (Or.inl rfl))))  -- a64: StRd\'s target disjunct\n'),
            ('        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp)) eb\n',
             '        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp))\n'
             '        (mk (gateR htg (by simp) (by simp) (by simp) (by simp [GateField]))\n'
             '          (Or.inr (Or.inr (Or.inl (Or.inr rfl))))) eb  -- a64: the VCPU link\n'),
            ('      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n',
             '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
             '      ' + _IPI_HI_R + ']  -- a64\n'),
        ],
    },
})
# --- end P2-A64X gen 15 ---

_generate_s = generate


def generate(root, mod):
    rules = MODULES[mod]
    if 'keep' not in rules and 're' not in rules:
        return _generate_s(root, mod)
    src_mod, dst_mod = mod.split('@') if '@' in mod else (mod, mod)
    src = os.path.join(root, 'Fl4Proofs', 'P2', src_mod + '.lean')
    dst = os.path.join(root, 'Fl4ProofsA64', 'P2', dst_mod + '.lean')
    with open(src, encoding='utf-8') as f:
        text = f.read()
    if 'keep' in rules:
        text = keep_decls(text, rules['keep'])
    t = port_text(text, {k: v for k, v in rules.items() if k not in ('keep', 're')})
    for pat, rep in rules.get('re', []):
        t = re.sub(pat, rep, t)
    return dst, STAMP % src_mod + t


MODULES.update({
    # `rab_body_nonCN` only (the rest is x86_64's p2sl walk; AArch64's syscall line uses `P2/VmDec.lean`).
    'AccessCSpace': {
        'keep': ['rab_body_nonCN'],
        'imports': {'Fl4Proofs.P1.RabCongr': None},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
    # `state_ok'`, `IoRd`, `ActDisj` (AArch64 `P2/AccessVcpu.lean` holds the rest of x86_64 `AccessIo`).
    'AccessIo': {
        'keep': ["state_ok'", 'IoRd', 'ActDisj'],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessCSpace\n',
                  'import Fl4Proofs.P2.AccessCSpace\nimport Fl4ProofsA64.P2.AccessVcpu  -- a64: `nd_wr`, `NodeSt`\n')],
    },
    'AccessIoWalk': {'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                              ('import Fl4Proofs.P1.FastRRLk\n',
                               'import Fl4Proofs.P1.FastRRLk\nimport Fl4ProofsA64.P2.FootTimerDecPre  -- a64: `tr_bind` (and via VmDec `tr_ite` / `tr_bind_same`)\n')]},
    'AccessIoDec': {'keep': ['IoSW'], 'text': [('\n-/\nimport ', _NB_NOTE + 'import ')]},
    'AccessIoInv': {'keep': ['IoK'], 'text': [('\n-/\nimport ', _NB_NOTE + 'import ')]},
    # `finish` with nothing due: the three `guard_nd` lemmas and `guard_resume`; the rest is AArch64's
    # `PathObl.LT` (`P2/FootTimerFin.lean`, x86_64 `FootTimerFin`'s copy of this module).
    'AccessIoFin': {
        'keep': ['timer.fire.guard_nd', 'sched.awaken_loop.guard_nd', 'sched.awaken.guard_nd',
                 'syscall.finish.guard_resume'],
        'imports': {'Fl4Proofs.P1.FastFin': None},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessTail\n',
                  'import Fl4Proofs.P2.AccessTail\nimport Fl4ProofsA64.P2.FootTimerFin  -- a64: `PathObl.LT`\n')],
        're': _NB_LT_RE,
    },
    'FootVm': {
        'keep': ['utW_writes'],
        'imports': {'Fl4Proofs.P1.FastLocalDecline': 'Fl4ProofsA64.P1.LocalVcpuKeep', 'Fl4Proofs.P1.FastIoLocal': None},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
    'AccessIoPath': {
        'keep': ['IoMid', 'FinOK'],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
        're': _NB_REG + _NB_LT_RE,
    },
    'AccessIoKeep': {
        'keep': ['IoTW', 'iotw_field', 'iotw_aligned', 'SchedOK', 'iotw_tcb', 'QOK'],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessIoPath\n',
                  'import Fl4Proofs.P2.AccessIoPath\nimport Fl4ProofsA64.P2.VmRBase  -- a64: `st_val` (P2-A64S)\n')],
    },
})
_NB_DEC13_X86 = """    have h' : (do
      let i ← w0 >>> 48#i32
      let i1 ← lift (i &&& 3#u64)
      let fs ← capability.FrameSize.from_code i1
      let i2 ← w0 >>> 50#i32
      let i3 ← lift (i2 &&& 3#u64)
      let b ← capability.bit w0 52#u64
      let b1 ← capability.bit w0 53#u64
      let b2 ← capability.bit w0 58#u64
      let i4 ← capability.unpack_asid w0 54#u64 w1
      let i5 ← lift (w1 &&& capability.PTR_MASK)
      ok (capability.Cap.Frame p fs i3 b b1 b2 i4 i5)) = ok c := h
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    cases ok_inj_ff h'
    exact ⟨fun _ _ _ _ e => by simp at e, fun _ _ _ e => by simp at e⟩
"""
# a64 (hand): AArch64's frame arm picks the second word's pointer by the `b2` bit (`PTR_MASK` or `unpack_ptr`).
_NB_DEC13_A64 = """    have h' : (do
      let i ← w0 >>> 48#i32
      let i1 ← lift (i &&& 3#u64)
      let fs ← capability.FrameSize.from_code i1
      let i2 ← w0 >>> 50#i32
      let i3 ← lift (i2 &&& 3#u64)
      let b ← capability.bit w0 52#u64
      let b1 ← capability.bit w0 53#u64
      let b2 ← capability.bit w0 58#u64
      let i4 ← capability.unpack_asid w0 54#u64 w1
      if b2
      then
        let i5 ← lift (w1 &&& capability.PTR_MASK)
        ok (capability.Cap.Frame p fs i3 b b1 b2 i4 i5)
      else
        let i5 ← capability.unpack_ptr w1
        ok (capability.Cap.Frame p fs i3 b b1 b2 i4 i5)) = ok c := h  -- a64: the `b2` choice of the pointer word
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    obtain ⟨_, -, h'⟩ := bind_eq_ok h'
    split at h' <;>  -- a64: both pointer choices give a frame cap
      (obtain ⟨_, -, h'⟩ := bind_eq_ok h'
       cases ok_inj_ff h'
       exact ⟨fun _ _ _ _ e => by simp at e, fun _ _ _ e => by simp at e⟩)
"""
MODULES.update({
    # `schedRes` (AArch64 `PathObl.LT`): `send_pending` also writes `IPI_PENDING_HI` (node offset 128), a `SwNode`.
    'AccessIoSw': {
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('  o.val = 16 ∨ o.val = 24 ∨ o.val = 40 ∨ o.val = 56 ∨ o.val = 80 ∨ o.val = 120\n',
                  '  o.val = 16 ∨ o.val = 24 ∨ o.val = 40 ∨ o.val = 56 ∨ o.val = 80 ∨ o.val = 120 ∨ o.val = 128  -- a64: IPI_PENDING_HI\n'),
                 ('`CONSUMED`, `REPROGRAM`, `ARMED`, `IPI_PENDING`. -/', '`CONSUMED`, `REPROGRAM`, `ARMED`, `IPI_PENDING` (AArch64: and `IPI_PENDING_HI`). -/'),
                 ('  unfold PathObl.schedRes at h\n', '  unfold PathObl.LT.schedRes at h  -- a64: `PathObl.LT`\n'),
                 ('    (nB w6 _ (by simp [SwNode, layout.node.IPI_PENDING]))) h)\n',
                  '    (nB w6 _ (by simp [SwNode, layout.node.IPI_PENDING]))\n'
                  '    (nB w6 _ (by simp [SwNode, layout.node.IPI_PENDING_HI]))) h)  -- a64: IPI_PENDING_HI\n')],
        're': _NB_LT_RE,
    },
    # The prefix writes `FAULT_IP` (offset 528, register 34) := `NEXT_IP - 4`; x86_64 P1 `inv_prefix` is AArch64's
    # `lvr_prefix` / `lvr_tK` (`P1/LocalVcpuKeep.lean`).
    'AccessIoMid': {
        'subs': [('392', '528'), ('17', '34'), ('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('  obtain ⟨ecur, tK, -⟩ := inv_prefix ar hT hN hcC (cur_thread_ok s) hcT es1 eu hA\n',
                  '  obtain ⟨-, wP, ecur⟩ := lvr_prefix ar hT hN (cur_thread_ok s) hcT es1 eu hA  -- a64: x86_64 `inv_prefix`\n'
                  '  have tK := lvr_tK hN hcT (hT _ hcT) wP\n')],
        're': _NB_REG,
    },
    'AccessIoEnt': {
        'keep': ['RhSc', 'RhSc.of_bxi', 'IoAcc', 'SwOK.of_bxi', 'SwOK.omT', 'SwOK.ndT', 'SchedOK.of_sw', 'RhSc.frame',
                 'QOK.of_sw', 'IoEnt', 'preW_ioPW', 'preW_tcb', 'IoS2', 'IoS2.of_ent'],
        'subs': [('392', '528'), ('17#u64', '34#u64')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P1.QueueInvAll\n',
                  'import Fl4Proofs.P1.QueueInvAll\nimport Fl4ProofsA64.P2.VmRBase  -- a64: `bxi_rh`, `bxi_scin` (P2-A64S)\n')],
    },
    # `IoPre.lay` is AArch64's `VmLayA` (`P2/VmPre.lean`): P2-A64S's `own_*` (`P2/VmRBase.lean`) serve unchanged;
    # `flags_ok` is A64 P1's (`P1/LocalVcpuKeep.lean`, same statement); `decode_tag`'s frame arm is AArch64's.
    'AccessIoOwn': {
        'keep': ['decode_tag', 'cap_not_nof', 'IoRS', 'IoWS', 'IoDS', 'IoPre', 'IoWr', 'IoPre.tp', 'IoPre.cT',
                 'IoPre.tA', 'IoPre.np', 'IoPre.region_kernel', 'IoPre.inNode', 'IoPre.nd', 'IoPre.home', 'IoPre.gate',
                 'IoPre.reg', 'IoPre.stw', 'IoPre.scacc', 'IoPre.slot', 'IoPre.ksw', 'IoPre.td', 'IoPre.rs',
                 'IoPre.cscS', 'IoPre.cscacc', 'IoPre.cscwf', 'IoPre.iacc', 'IoPre.ent', 'IoPre.mid',
                 'io_consumed_ok'],
        'subs': [('13568', '223488')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.PathBridge\n',
                  'import Fl4Proofs.P2.PathBridge\nimport Fl4ProofsA64.P2.VmPre  -- a64: `VmLayA`\n'),
                 ('  lay : IoLay K\n', '  lay : VmLayA K  -- a64: x86_64 `IoLay` (P2-A64S `VmLayA`, `P2/VmPre.lean`)\n'),
                 ('  obtain ⟨h8, hf⟩ := P.lay.slot8 sl h\n',
                  '  have h8 := P.lay.slot8 sl h\n  have hf := P.lay.slotf sl h  -- a64: `VmLayA` splits x86_64 `slot8`\n'),
                 (_NB_DEC13_X86, _NB_DEC13_A64)],
        're': _NB_REG,
    },
})
# `VmLayA` splits x86_64 `IoLay.slot8` into `slot8` (alignment) and `slotf` (no wrap).
_NB_SLOT8 = [(r'(?m)^(\s*)obtain ⟨(\w+), (\w+)⟩ := ([\w.]+)\.lay\.slot8 (\S+) (\S+)$',
              r'\1have \2 := \4.lay.slot8 \5 \6\n\1have \3 := \4.lay.slotf \5 \6  -- a64: `VmLayA` splits x86_64 `slot8`')]
_NB_PRE = [('392', '528'), ('2#u64', '4#u64')]  # `FAULT_IP` offset; the prefix's `NEXT_IP - 4`
MODULES.update({
    'AccessIoStep': {
        'keep': ['IoLayA', 'DecOff', 'Dec', 'Calm', 'Calm.val', 'gOwner_calm', 'own_congr', 'DecOff.lt',
                 'Dec.aligned', 'SafeW', 'DecOff.mem', 'SafeW.notDec', 'st_region', 'SafeW.notSt', 'ko_unaligned',
                 'SafeW.ko', 'own_wr_safe', 'stepOK_safe'],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('{home : Serial.Owner U64 U64}', '{home : Fl4Proofs.P2.Serial.Owner U64 U64}')],  # the shared model
    },
    'ViewSafeIoAcc': {
        'keep': ['IoNar', 'IoNar.reg', 'IoPre.rsN', 'IoPre.cscaccN', 'IoPre.ioWrN', 'IoPre.iaccN', 'IoPre.entN',
                 'IoPre.midN'],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
        're': _NB_REG,
    },
    'AccessIoDecl': {
        'keep': ['slot_back', 'prefix_slot'],
        'subs': [('17', '34')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessIoAlt\n',
                  'import Fl4Proofs.P2.AccessIoAlt\nimport Fl4ProofsA64.P2.AccessIoOwn  -- a64: `IoPre` (x86_64 via AccessIoAlt)\n')],
        're': _NB_SLOT8,
    },
    'AccessIoDec2': {
        'keep': ['RdEq', 'RdEq.cstE', 'RdEq.ro', 'PreOK', 'node_base_ok', 'node_set_m', 'upd_m'],
        'subs': [('13568', '223488')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
    'AccessIoDecA': {
        'keep': ['IoDS.safe'],
        'subs': [('392', '528')],
        'text': [('\n-/\nimport ', _NB_NOTE + 'import '),
                 ('import Fl4Proofs.P2.AccessIoDec2\n',
                  'import Fl4Proofs.P2.AccessIoDec2\nimport Fl4ProofsA64.P2.AccessIoStep  -- a64: `SafeW` (x86_64 via AccessIoAlt)\n')],
    },
    'AccessIoRa': {
        'keep': ['IoMidD', 'io_alt_midD'],
        'subs': _NB_PRE,
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
        're': _NB_REG + _NB_SLOT8,
    },
    'AccessIoRaU': {
        'keep': ['io_alt_midDU'],
        'subs': _NB_PRE,
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
        're': _NB_REG + _NB_SLOT8,
    },
    'IoOnceB': {
        'subs': _NB_PRE,
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
        're': _NB_REG + _NB_SLOT8,
    },
    'AccessIoMv': {
        'keep': ['safe_notDecW', 'wall_safe', 'IoPre.mvWr', 'IoPre.mvSW'],
        'imports': {'Fl4Proofs.P2.AccessIoObl': 'Fl4ProofsA64.P2.AccessIoStep'},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
    # P3-free cuts: `slot_word_val` is A64 P1's (`P1/QueueSlots.lean`, same statement).
    'InvDelEnt': {
        'keep': ['IoPre.slot_notPreW', 'IoPre.slot_keep', 'slot_inW'],
        'imports': {'Fl4Proofs.P2.InvVs': 'Fl4ProofsA64.P2.AccessIoOwn', 'Fl4Proofs.P3.Encode': None},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
    'InvBlkFin': {
        'keep': ['SlotW', 'KeepS', 'SlotOK', 'KeepS.node', 'KeepS.mem', 'KeepS.nd', 'KeepS.cur', 'KeepS.tcbF',
                 'KeepS.fin', 'SwOK.nodeE', 'SwOK.tcbE', 'SwOK.omE', 'SwOK.frameE', 'SwOK.shrink', 'Slot8',
                 'slotW_of', 'slot_al', 'cap_agree'],
        'imports': {'Fl4Proofs.P3.StPostInvAcc': None},
        'text': [('\n-/\nimport ', _NB_NOTE + 'import ')],
    },
})
# P2-A64NB gen 2: the NBWait chain `AccessNbw*` (x86_64 PR #129's line P2-NBW) -> `nbw_localPathG`. AArch64 deltas:
# the prefix writes `FAULT_IP := NEXT_IP - 4`; `may_receive`'s cap match has the `HighVSpace` arm; `VmLayA` splits
# x86_64 `IoLay.slot8` (`slot8` alignment, `slotf` no wrap); x86_64 `FootTimerFireQ`'s `Ntfn.state.guardQ` /
# `Ntfn.tail.guard` are AArch64 `AccessVcpu`'s `obj.Ntfn.state.guard` / `AccessLeaf`'s `tail_state.guard`;
# x86_64 `FootTimerFireW`'s `maybe_donate_sched_context.guard_nd` is line P2-A64T's AArch64 `FootTimerFireW`'s
# (P2-A64X gen 2 dropped the `NbwDonate` copy `guard_ndN`); x86_64 `AccessIoLP` / `AccessVmDec` /
# `ProgGenNbLP` imports are AArch64's `AccessIoPath` / `VmRDecBase` (`vm_ag_upd`) / `NbwProg`; the LocalPath value is
# `nbw_localPathG` (x86_64 `nbw_localPath`).
_NB_SL8F = [(r"fun q hq' => ([\w.]+)\.lay\.slot8 q hq'",
             r"fun q hq' => ⟨\1.lay.slot8 q hq', \1.lay.slotf q hq'⟩  -- a64: `VmLayA` splits x86_64 `slot8`"),
            (r'(?m)^(\s*)obtain ⟨-, (\w+)⟩ := ([\w.]+)\.lay\.slot8 (\S+) (\S+)$',
             r'\1have \2 := \3.lay.slotf \4 \5  -- a64: `VmLayA` splits x86_64 `slot8`')]
_NB_FIP = [('2#u64', '4#u64')]  # the prefix's `NEXT_IP - 4`
_NB_NOTE2 = ('\n\nAArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the prefix writes `NEXT_IP - 4`; '
             'other deltas are\nmarked `-- a64:`.\n-/\n')
MODULES.update({
    'AccessNbwRecv': {
        'imports': {'Fl4Proofs.P2.AccessIoLP': 'Fl4ProofsA64.P2.AccessIoPath'},
        'text': [('\n-/\nimport ', '\n\nAArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): x86_64 '
                  '`FootTimerFireQ`\'s notification\nleaves are AArch64 `AccessVcpu`\'s `obj.Ntfn.state.guard` and '
                  '`AccessLeaf`\'s `tail_state.guard`.\n-/\nimport '),
                 ('  rw [Fl4Proofs.P2.obj.Ntfn.state.guardQ (gS := gS) n X rts]\n',
                  '  rw [obj.Ntfn.state.guard (gS := gS) n X rts]  -- a64: x86_64 `FootTimerFireQ` `state.guardQ`\n'),
                 ('    unfold obj.Ntfn.set_state\n    rw [Fl4Proofs.P2.obj.Ntfn.tail.guard (gS := gS) n _ rts]\n',
                  '    unfold obj.Ntfn.set_state obj.Ntfn.tail  -- a64: x86_64 `FootTimerFireQ` `Ntfn.tail.guard`\n'
                  '    rw [obj.Ntfn.tail_state.guard (gS := gS) n _ rts]\n')],
    },
    'AccessNbwPath': {
        'subs': _NB_FIP,
        'text': [('\n-/\nimport ', _NB_NOTE2 + 'import '),
                 ('        | capability.Cap.TdxControl => ok (t, false)\n',
                  '        | capability.Cap.TdxControl => ok (t, false)\n'
                  '        | capability.Cap.HighVSpace _ _ _ => ok (t, false)  -- a64: the extra cap arm\n')],
        're': _NB_LT_RE,
    },
    'AccessNbwOwn': {'re': _NB_SLOT8 + _NB_SL8F},
    'AccessNbwAcc': {'subs': _NB_FIP, 'text': [('\n-/\nimport ', _NB_NOTE2 + 'import ')], 're': _NB_SL8F},
    'AccessNbwDec': {
        'subs': _NB_FIP,
        'imports': {'Fl4Proofs.P2.AccessVmDec': 'Fl4ProofsA64.P2.VmRDecBase'},
        'text': [('\n-/\nimport ', _NB_NOTE2 + 'import ')],
        're': _NB_SLOT8 + _NB_SL8F,
    },
    'AccessNbwRa': {'subs': _NB_FIP, 'text': [('\n-/\nimport ', _NB_NOTE2 + 'import ')], 're': _NB_LT_RE},
    'AccessNbwMv': {'imports': {'Fl4Proofs.P2.ProgGenNbLP': 'Fl4ProofsA64.P2.NbwProg'}},
    'AccessNbwLP': {
        'subs': _NB_FIP,
        'text': [('\n-/\nimport ', '\n\nAArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the value is '
                  '`nbw_localPathG`; the prefix\nwrites `NEXT_IP - 4`; the program premise is `P2/NbwProg.lean` '
                  '(line P2-A64T).\n-/\nimport ')],
        're': [(r'\bnbw_localPath\b', 'nbw_localPathG')],
    },
})
# --- end P2-A64NB ---

# --- P2-A64X gen 3 (`FW7`) ---
# Post rules on the generated text (after every rule above and the namespace renaming): each `(old, new)` is a
# literal replacement that must match; `('DOC', para)` inserts `para` before the module docstring's closing `-/`.
# Step 2 (the VCPU facts): `WkCase` carries the woken thread's `VCPU` word (P1 `vcA`, TCB offset 3664) at its state,
# from `may_run_here_vcpu` (`P2/FootTimerMay.lean`); `wk_sig` / `fire_wk_step` return it; `WkCase.tr` keeps it (its
# thread-word keep `kT` widened to `3576 ..< 4096`); `AwFacts` carries it for the woken thread and the head of the
# highest ready queue at the entry state.
_G3_WKDOC = ('AArch64 (P2-A64X gen 3): `WkCase` also carries the woken thread\'s `VCPU` word (P1 `vcA`, TCB offset 3664) as\n'
             'zero at its state (`may_run_here_vcpu`, `P2/FootTimerMay.lean`); `wk_sig` returns it for the woken thread.')
_GEN3 = {
    'FootTimerFireWa': [
        ('DOC', _G3_WKDOC),
        ('    (L.mem X (scA (L.epQ X N).head) = 0#u64 → L.mem X (ntfnScA N) = 0#u64) ∧\n'
         '    L.mem X (yieldA (L.epQ X N).head) = 0#u64) ∨\n',
         '    (L.mem X (scA (L.epQ X N).head) = 0#u64 → L.mem X (ntfnScA N) = 0#u64) ∧\n'
         '    L.mem X (yieldA (L.epQ X N).head) = 0#u64 ∧ L.mem X (vcA (L.epQ X N).head) = 0#u64) ∨  -- a64\n'),
        ('    (L.mem X (replyA t) ≠ 0#u64 → W (rTcbA (L.mem X (replyA t)))) ∧ L.mem X (yieldA t) = 0#u64)\n',
         '    (L.mem X (replyA t) ≠ 0#u64 → W (rTcbA (L.mem X (replyA t)))) ∧ L.mem X (yieldA t) = 0#u64 ∧\n'
         '    L.mem X (vcA t) = 0#u64)  -- a64\n'),
        ('        L.mem X2 (stA w) = sched.TS_RUNNING ∧ L.mem X (yieldA w) = 0#u64 ∧ WkV st T Cs Ω H X X2 N := by\n',
         '        L.mem X2 (stA w) = sched.TS_RUNNING ∧ L.mem X (yieldA w) = 0#u64 ∧ WkV st T Cs Ω H X X2 N ∧\n'
         '        L.mem X (vcA w) = 0#u64 := by  -- a64\n'),
        ('  rcases hwk with ⟨hwt, hcur, haf, hdom, hnd, hyl⟩ | ⟨hidle, hbt, ht0, hrecv, hcur, haf, hdom, hnd, hLkE, rwE, wRt, hyl⟩\n',
         '  rcases hwk with ⟨hwt, hcur, haf, hdom, hnd, hyl, hvc⟩ |\n'
         '    ⟨hidle, hbt, ht0, hrecv, hcur, haf, hdom, hnd, hLkE, rwE, wRt, hyl, hvt⟩  -- a64: hvc, hvt\n'),
        ('    rw [ew] at hcur haf hdom hnd hyl\n', '    rw [ew] at hcur haf hdom hnd hyl hvc\n'),
        ('      hbl, haf, hcur, wrun, hyl, fun b hb ho hΩ h1 h2 _ => wi.mem_eq hb ?_,\n'
         '      fun _ => wna (fun h0 => by unfold scSb; rw [if_pos h0])⟩\n',
         '      hbl, haf, hcur, wrun, hyl, ⟨fun b hb ho hΩ h1 h2 _ => wi.mem_eq hb ?_,\n'
         '      fun _ => wna (fun h0 => by unfold scSb; rw [if_pos h0])⟩, hvc⟩  -- a64\n'),
        ('      fun b hb ho hΩ _ _ h3 => wi.mem_eq hb ?_,\n'
         '      fun hw => absurd (hidle.symm.trans hw) (by unfold obj.NTFN_IDLE obj.NTFN_WAITING; decide)⟩\n',
         '      ⟨fun b hb ho hΩ _ _ h3 => wi.mem_eq hb ?_,\n'
         '      fun hw => absurd (hidle.symm.trans hw) (by unfold obj.NTFN_IDLE obj.NTFN_WAITING; decide)⟩, hvt⟩  -- a64\n'),
    ],
    'FootTimerFireWe': [
        ('DOC', 'AArch64 (P2-A64X gen 3): `fire_wk_step` also returns the woken thread\'s `VCPU` word as zero at `X`.'),
        ('        L.mem Y (stA w) = sched.TS_RUNNING ∧ L.mem X (yieldA w) = 0#u64 ∧ WkV st T Cs Ω H X Y N := by\n',
         '        L.mem Y (stA w) = sched.TS_RUNNING ∧ L.mem X (yieldA w) = 0#u64 ∧ WkV st T Cs Ω H X Y N ∧\n'
         '        L.mem X (vcA w) = 0#u64 := by  -- a64\n'),
        ('  obtain ⟨T2, -, k2, c2, w, hwT, act2, kp, wbl, waf, wcur, wrun, wyl, kv⟩ := ssig X2 a2 eX2\n',
         '  obtain ⟨T2, -, k2, c2, w, hwT, act2, kp, wbl, waf, wcur, wrun, wyl, kv, wvc⟩ := ssig X2 a2 eX2  -- a64: wvc\n'),
        ('    wfacts.2.1, wfacts.2.2, rY, ?_, kV⟩\n',
         '    wfacts.2.1, wfacts.2.2, rY, ?_, kV,\n'
         '    (tk1 w hwT 3664#u64 (by simp) (by simp) (Or.inr (by simp))).symm.trans wvc⟩  -- a64\n'),
    ],
    'FootTimerFireAw': [
        ('DOC', 'AArch64 (P2-A64X gen 3): `WkCase.tr` keeps the `VCPU` word too (its thread-word keep `kT` also covers\n'
                'offsets `3576 ..< 4096`); `AwFacts` also carries, at the entry state `s`, the `VCPU` word of the woken\n'
                'thread (from `fire_wk_step`) and of the head of the highest ready queue (`top_ok_head`,\n'
                '`may_run_here_trueV`) as zero.'),
        ('    (kT : ∀ y ∈ T, ∀ K : U64, K.val < 3528 → K.val % 8 = 0 →\n',
         '    (kT : ∀ y ∈ T, ∀ K : U64, (K.val < 3528 ∨ (3576 ≤ K.val ∧ K.val < 4096)) → K.val % 8 = 0 →  -- a64\n'),
        ('  have kYl : ∀ y ∈ T, L.mem X\' (yieldA y) = L.mem X (yieldA y) := fun y hy => kT y hy 3472#u64 (by simp) (by simp)\n',
         '  have kYl : ∀ y ∈ T, L.mem X\' (yieldA y) = L.mem X (yieldA y) := fun y hy => kT y hy 3472#u64 (by simp) (by simp)\n'
         '  have kVc : ∀ y ∈ T, L.mem X\' (vcA y) = L.mem X (vcA y) := fun y hy => kT y hy 3664#u64 (by simp) (by simp)  -- a64\n'),
        ('  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩\n',
         '  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩  -- a64\n'),
        ('    rw [eS, eQ, kC, kD, kA _ hy, kDm _ hy, kSc _ hy, eNs, kYl _ hy]\n    exact ⟨h1, h2, h3, h4, h5, h6⟩\n',
         '    rw [eS, eQ, kC, kD, kA _ hy, kDm _ hy, kSc _ hy, eNs, kYl _ hy, kVc _ hy]\n'
         '    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩\n'),
        ('kRp _ ht, kYl _ ht]\n    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩\n',
         'kRp _ ht, kYl _ ht, kVc _ ht]\n    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩\n'),
        ('    L.mem s (affA ((Q h).headD 0#u64)) = L.cpu s) ∧\n  (∀ b, Aligned b → b ∈ Ω → b ∉ Sg → L.mem Y b = L.mem s b)\n',
         '    L.mem s (affA ((Q h).headD 0#u64)) = L.cpu s ∧ L.mem s (vcA ((Q h).headD 0#u64)) = 0#u64) ∧  -- a64\n'
         '  (∀ b, Aligned b → b ∈ Ω → b ∉ Sg → L.mem Y b = L.mem s b) ∧\n'
         '  L.mem s (vcA w) = 0#u64  -- a64\n'),
        ('    have kT : ∀ y ∈ T, ∀ K : U64, K.val < 3528 → K.val % 8 = 0 →\n',
         '    have kT : ∀ y ∈ T, ∀ K : U64, (K.val < 3528 ∨ (3576 ≤ K.val ∧ K.val < 4096)) → K.val % 8 = 0 →  -- a64\n'),
        ('      have yl := mrh_yield mrh\n      rw [hpN, eN] at hwt wne aff dom scn yl\n'
         '      exact Or.inl ⟨hwt, by rw [hcur1]; exact wne, aff, dom, scn, yl⟩\n',
         '      have yl := mrh_yield mrh\n      have vc := may_run_here_vcpu mrh  -- a64\n'
         '      rw [hpN, eN] at hwt wne aff dom scn yl vc\n'
         '      exact Or.inl ⟨hwt, by rw [hcur1]; exact wne, aff, dom, scn, yl, vc⟩\n'),
        ('        mrh_yield mrh⟩\n', '        mrh_yield mrh, may_run_here_vcpu mrh⟩  -- a64\n'),
        ('      L.mem s (affA ((Q h).headD 0#u64)) = L.cpu s := by\n',
         '      L.mem s (affA ((Q h).headD 0#u64)) = L.cpu s ∧ L.mem s (vcA ((Q h).headD 0#u64)) = 0#u64 := by  -- a64\n'),
        ('    obtain ⟨-, haf, hvm, -⟩ := may_run_here_true mrh\n    have hyl := mrh_yield mrh\n    refine ⟨?_, ?_, ?_⟩\n',
         '    obtain ⟨-, haf, hvm, hvc, -⟩ := may_run_here_trueV mrh  -- a64\n    have hyl := mrh_yield mrh\n'
         '    refine ⟨?_, ?_, ?_, ?_⟩\n'),
        ('    · exact (htcb1 hdT (K := 3520#u64) (by simp) (by simp)).symm.trans (haf.trans c1)\n',
         '    · exact (htcb1 hdT (K := 3520#u64) (by simp) (by simp)).symm.trans (haf.trans c1)\n'
         '    · exact (htcb1 hdT (K := 3664#u64) (by simp) (by simp)).symm.trans hvc  -- a64\n'),
        ('wbl, waf, wcur, wrun, wyl, kV⟩ :=\n', 'wbl, waf, wcur, wrun, wyl, kV, wvc⟩ :=  -- a64: wvc\n'),
        ('    fun b hb hΩ hSg => (fk.2.2.2 b hb hΩ hSg).trans (hout3 b (h0.omega b hΩ))⟩ aV)\n',
         '    fun b hb hΩ hSg => (fk.2.2.2 b hb hΩ hSg).trans (hout3 b (h0.omega b hΩ)),\n'
         '    (htcb3 hwT (K := 3664#u64) (by simp) (by simp)).symm.trans wvc⟩ aV)  -- a64\n'),
    ],
    'FootTimerFireSy': [
        ('htop, hout⟩ := hF\n', 'htop, hout, hvw⟩ := hF  -- a64: hvw\n'),
        ('    obtain ⟨t1, t2, t3⟩ := htop (Q (L.cpu Y)) (hq.ready _ hq.cur) h hh hne hmax\n',
         '    obtain ⟨t1, t2, t3, t4⟩ := htop (Q (L.cpu Y)) (hq.ready _ hq.cur) h hh hne hmax  -- a64: t4\n'),
        ('= d at t1 t2 t3 hm hc\n', '= d at t1 t2 t3 t4 hm hc\n'),
    ],
}

# Step 1 (the narrowing): `rL` / `wL` at a register offset (the guest registers `256 ..< 552` and the FP/SIMD image
# `1088 ..< 1672`, AArch64's rule-8 lock offsets `RegOffA`) and every `StW` write (`STATE`, rule 8's) ask that the
# thread's `VCPU` word be zero at the entry state or that it be the current thread; the consumers pass it (the woken
# thread `w` / the receiver `t` from `WkCase`, the switch tail's new current thread `d` from `AwFacts` or the current
# thread itself), the producers take it unused.
_G3_VC = '(K.val < 552 ∨ (1088 ≤ K.val ∧ K.val < 1672) → L.mem s (vcA y) = 0#u64 ∨ y = L.curW s)'
_G3_RL = ('    (rL : ∀ y, LocT st T s y → ∀ K : U64, 256 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → ¬ TimerField K.val →\n'
          '      ¬ GField K.val → R (core.num.U64.wrapping_add y K))\n',
          '    (rL : ∀ y, LocT st T s y → ∀ K : U64, 256 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → ¬ TimerField K.val →\n'
          '      ¬ GField K.val → ' + _G3_VC + ' →  -- a64\n'
          '      R (core.num.U64.wrapping_add y K))\n')
_G3_WL = ('      ¬ TimerField K.val → ¬ GField K.val → K.val ≠ 3328 → K.val ≠ 3336 →\n'
          '      W (core.num.U64.wrapping_add y K))\n',
          '      ¬ TimerField K.val → ¬ GField K.val → K.val ≠ 3328 → K.val ≠ 3336 →\n'
          '      ' + _G3_VC + ' →  -- a64\n'
          '      W (core.num.U64.wrapping_add y K))\n')
_G3_SIG = [_G3_RL, _G3_WL]
_G3_NDOC = ('AArch64 (P2-A64X gen 3, the `FW7` narrowing): `rL` / `wL` at a register offset (`256 ..< 552`, `1088 ..< 1672`:\n'
            'rule 8\'s lock offsets) and every `StW` write ask that the thread\'s `VCPU` word (P1 `vcA`) be zero at the\n'
            'entry state or that it be the current thread.')
# the MaxR / `StWrOK` producers: one more (unused) argument
_G3_PACC = [
    ('      (fun y hy K h1 h2 h3 ht hg => ⟨loc_rd_own', '      (fun y hy K h1 h2 h3 ht hg _ => ⟨loc_rd_own'),
    ('      (fun y hy K h1 h2 h3 hga ht hg _ _ =>\n', '      (fun y hy K h1 h2 h3 hga ht hg _ _ _ =>\n'),
    ('      (fun X y v hy _ _ _ => PathObl.GWr.write (g := guard st (MaxR K st lk s) (MaxW K st lk s))\n',
     '      (fun X y v hy _ _ _ _ => PathObl.GWr.write (g := guard st (MaxR K st lk s) (MaxW K st lk s))\n'),
]
_G3_PMOV = [
    ('  have hSW : StW st gS T (lk s) s := fun X y v hy haff hq0 hv => gd_write (by\n',
     '  have hSW : StW st gS T (lk s) s := fun X y v hy _ haff hq0 hv => gd_write (by\n'),
    ('hW hAff (fun _ _ _ _ _ _ _ _ => trivial)\n', 'hW hAff (fun _ _ _ _ _ _ _ _ _ => trivial)\n'),
    ('(fun y hy k h1 h2 h3 hga ht _ n1 n2 x v =>', '(fun y hy k h1 h2 h3 hga ht _ n1 n2 _ x v =>'),
]
_GEN3B = {
    'FootTimerFireWf': [
        ('DOC', _G3_NDOC + ' `wake_wait_fire` takes the woken head\'s `VCPU` word at `X` (`hvw`, from `WkCase`).'),
        ('  ∀ X y v, LocT st T s y → L.mem X (affA y) = L.cpu s →\n',
         '  ∀ X y v, LocT st T s y → (L.mem s (vcA y) = 0#u64 ∨ y = L.curW s) → L.mem X (affA y) = L.cpu s →  -- a64\n'),
        ('    (hnd : L.mem X (scA (L.epQ X N).head) = 0#u64 → L.mem X (ntfnScA N) = 0#u64)\n',
         '    (hnd : L.mem X (scA (L.epQ X N).head) = 0#u64 → L.mem X (ntfnScA N) = 0#u64)\n'
         '    (hvw : L.mem X (vcA (L.epQ X N).head) = 0#u64)  -- a64\n'),
        ('  rw [ew] at hcur haf hdom hnd\n', '  rw [ew] at hcur haf hdom hnd hvw\n'),
        ('  have qS : ∀ z ∈ EQ N,',
         '  have hvs : L.mem s (vcA w) = 0#u64 ∨ w = L.curW s :=  -- a64\n'
         '    Or.inl ((kT w hwT 3664#u64 (by simp) (by simp) (Or.inr (by simp))).symm.trans hvw)\n'
         '  have qS : ∀ z ∈ EQ N,'),
        ('      R (core.num.U64.wrapping_add w K) := rL w hloc\n',
         '      R (core.num.U64.wrapping_add w K) := fun K h1 h2 h3 h4 h5 => rL w hloc K h1 h2 h3 h4 h5 (fun _ => hvs)\n'),
        ('gB1 gB2 gB3 (by omega) (by omega)) hac ?_ P\n', 'gB1 gB2 gB3 (by omega) (by omega) (fun _ => hvs)) hac ?_ P\n'),
        ('  refine hSW Y w _ hloc ?_', '  refine hSW Y w _ hloc hvs ?_'),
    ] + _G3_SIG,
    'FootTimerFireWr': [
        ('DOC', _G3_NDOC + ' `wake_recv_fire` takes the receiver\'s `VCPU` word at `X` (`hvt`, from `WkCase`).'),
        ('    (hnd : L.mem X (scA t) = 0#u64 → L.mem X (ntfnScA N) = 0#u64)\n',
         '    (hnd : L.mem X (scA t) = 0#u64 → L.mem X (ntfnScA N) = 0#u64)\n'
         '    (hvt : L.mem X (vcA t) = 0#u64)  -- a64\n'),
        ('  -- the endpoint queue\'s members',
         '  have hvs : L.mem s (vcA t) = 0#u64 ∨ t = L.curW s :=  -- a64\n'
         '    Or.inl ((kT t htT 3664#u64 (by simp) (by simp) (Or.inr (by simp))).symm.trans hvt)\n'
         '  -- the endpoint queue\'s members'),
        ('      R (core.num.U64.wrapping_add t K) := rL t hloc\n',
         '      R (core.num.U64.wrapping_add t K) := fun K h1 h2 h3 h4 h5 => rL t hloc K h1 h2 h3 h4 h5 (fun _ => hvs)\n'),
        ('      (by simp [GField]) (by simp) (by simp))\n', '      (by simp [GField]) (by simp) (by simp) (fun _ => hvs))\n'),
        ('gB1 gB2 gB3 (by omega) (by omega)) hac\n', 'gB1 gB2 gB3 (by omega) (by omega) (fun _ => hvs)) hac\n'),
        ('    refine hSW Y t v hloc ?_', '    refine hSW Y t v hloc hvs ?_'),
    ] + _G3_SIG,
    'FootTimerFireWa': [
        ('DOC', _G3_NDOC),
        ('kX cX kT hcur hac hwt haf hdom hnd rN wN rL wL', 'kX cX kT hcur hac hwt haf hdom hnd hvc rN wN rL wL'),
        ('hcur hac haf hdom hnd rN\n      rL wL', 'hcur hac haf hdom hnd hvt rN\n      rL wL'),
    ] + _G3_SIG,
    'FootTimerFireWe': [
        ('DOC', _G3_NDOC),
        ('(by simp [TimerField]) (by simp [GField]),\n', '(by simp [TimerField]) (by simp [GField]) (by simp),\n'),
    ] + _G3_SIG,
    'FootTimerFireAw': [('DOC', _G3_NDOC)] + _G3_SIG,
    'FootTimerFireTk': [('DOC', _G3_NDOC)] + _G3_SIG,
    'FootTimerFireSy': [
        ('DOC', _G3_NDOC + ' The switch tail\'s new current thread `d` (`key`) is the current thread, the woken\n'
                'thread or the head of the highest ready queue, whose `VCPU` words `AwFacts` carries.'),
        ('      ¬ (3528 ≤ K.val ∧ K.val ≤ 3568) → K.val ≠ 3496 → K.val ≠ 3504 → R (core.num.U64.wrapping_add y K) :=\n'
         '    fun y hy K h1 h2 h3 h4 h5 h6 => rL y hy K h1 h2 h3 (by unfold TimerField; exact h4) (by unfold GField; omega)\n',
         '      ¬ (3528 ≤ K.val ∧ K.val ≤ 3568) → K.val ≠ 3496 → K.val ≠ 3504 →\n'
         '      ' + _G3_VC + ' → R (core.num.U64.wrapping_add y K) :=  -- a64\n'
         '    fun y hy K h1 h2 h3 h4 h5 h6 h7 =>\n'
         '      rL y hy K h1 h2 h3 (by unfold TimerField; exact h4) (by unfold GField; omega) h7\n'),
        ('      ¬ (3528 ≤ K.val ∧ K.val ≤ 3568) → K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3328 → K.val ≠ 3336 →\n'
         '      W (core.num.U64.wrapping_add y K) :=\n'
         '    fun y hy K h1 h2 h3 hg h4 h5 h6 h7 h8 =>\n'
         '      wL y hy K h1 h2 h3 hg (by unfold TimerField; exact h4) (by unfold GField; omega) h7 h8\n',
         '      ¬ (3528 ≤ K.val ∧ K.val ≤ 3568) → K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3328 → K.val ≠ 3336 →\n'
         '      ' + _G3_VC + ' → W (core.num.U64.wrapping_add y K) :=  -- a64\n'
         '    fun y hy K h1 h2 h3 hg h4 h5 h6 h7 h8 h9 =>\n'
         '      wL y hy K h1 h2 h3 hg (by unfold TimerField; exact h4) (by unfold GField; omega) h7 h8 h9\n'),
        ('(by simp) (by simp) (by simp) (by simp) (by simp) (by simp)',
         '(by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)'),
        ('(by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])\n          (by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])\n',
         '(by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])\n          (by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])\n          (by simp [nextOff])\n'),
        ('(by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])\n          (by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])\n',
         '(by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])\n          (by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])\n          (by simp [prevOff])\n'),
        ('          (by simp [nextOff]) (by simp [nextOff])\n      have p1', '          (by simp [nextOff]) (by simp [nextOff]) (by simp [nextOff])\n      have p1'),
        ('          (by simp [prevOff]) (by simp [prevOff])\n      have i1', '          (by simp [prevOff]) (by simp [prevOff]) (by simp [prevOff])\n      have i1'),
        ('      have i2 : W (inqA y) := wK y hl 3592#u64 (by simp) (by simp) (by simp) (by unfold GateField; simp) (by simp)\n'
         '        (by simp) (by simp) (by simp) (by simp)\n',
         '      have i2 : W (inqA y) := wK y hl 3592#u64 (by simp) (by simp) (by simp) (by unfold GateField; simp) (by simp)\n'
         '        (by simp) (by simp) (by simp) (by simp) (by simp)\n'),
        ('      (L.mem s (scA d) = L.cscW s ∨ L.rmax Y (L.mem s (scA d)) ≠ 0#u64) → SwTail st gS ar X a\' := by\n'
         '    intro X a\' d hW hcur hd d2 d3 d4 d5 d6\n',
         '      (L.mem s (scA d) = L.cscW s ∨ L.rmax Y (L.mem s (scA d)) ≠ 0#u64) →\n'
         '      (L.mem s (vcA d) = 0#u64 ∨ d = L.curW s) → SwTail st gS ar X a\' := by  -- a64\n'
         '    intro X a\' d hW hcur hd d2 d3 d4 d5 d6 d7\n'),
        ('(by omega) (by omega) (by omega) (by omega) (by omega) (by omega)\n',
         '(by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => d7)\n'),
        ('        (by omega) (by omega) (by omega)\n', '        (by omega) (by omega) (by omega) (fun _ => d7)\n'),
        ('      exact hSW X\' d sched.TS_RUNNING hl (by rw [h2, cX])', '      exact hSW X\' d sched.TS_RUNNING hl d7 (by rw [h2, cX])'),
        ('    refine key X a\' _ hW hc hcT haff ?_ ?_ hsc0 (Or.inl hsct)\n',
         '    refine key X a\' _ hW hc hcT haff ?_ ?_ hsc0 (Or.inl hsct) (Or.inr rfl)\n'),
        ('      (by rw [← scaY _ hwT]; exact hwY0) (Or.inr ?_)\n', '      (by rw [← scaY _ hwT]; exact hwY0) (Or.inr ?_) (Or.inl hvw)\n'),
        ('      (by rw [← scaY _ hd]; exact hdY0) (Or.inr ?_)\n', '      (by rw [← scaY _ hd]; exact hdY0) (Or.inr ?_) (Or.inl t4)\n'),
    ] + _G3_SIG,
    'FootTimerFireAk': [('DOC', _G3_NDOC)] + _G3_PACC,
    'FootTimerFireMk': [('DOC', _G3_NDOC)] + _G3_PMOV,
    'FootTimerIrqLPP2': [('DOC', _G3_NDOC)] + _G3_PACC + _G3_PMOV,
}
for _m, _r in _GEN3B.items():
    _GEN3.setdefault(_m, []).extend(_r)

# Step 3 (the cut): `fire_rdG`'s read premise `hR` is asked only for words that, if TCB words, lie at offset 1672 or
# above (every TCB word `fire_ok` reads does: `STATE`, `YIELD`, gate fields, timer fields), so it also holds at the
# rule-7 / rule-8 read cut `rs7 ∘ rsW` (`P2/AvoidW7Fire.lean`).
_GEN3C = {
    'FootTimerIrqFC': [
        ('DOC', 'AArch64 (P2-A64X gen 3): `fire_rdS` / `fire_rdG`\'s `hR` is asked only for words that, when TCB words,\n'
                'lie at offset 1672 or above (outside rule 8\'s register and FP/SIMD offsets), so `fire_rdG` also runs at\n'
                'the rule-7 / rule-8 read cut (`P2/AvoidW7Fire.lean`).'),
        ('    (hR : ∀ w, RPerm (own K) (L.cpu s) lk (L.mem s) w → Aligned w → region K w ≠ .none → R w)\n',
         '    (hR : ∀ w, RPerm (own K) (L.cpu s) lk (L.mem s) w → Aligned w → region K w ≠ .none →\n'
         '      (∀ t, region K w = .tcb t → 1672 ≤ w.val - t.val) → R w)  -- a64\n'),
        # P2-A64X gen 15 (after #133): `fire_rdS`'s `hR` (the offset fact before the `FireDRd` class).
        ('      FireDRd st T Nt Scs s w → R w)\n',
         '      (∀ t, region K w = .tcb t → 1672 ≤ w.val - t.val) → FireDRd st T Nt Scs s w → R w)  -- a64\n'),
        ('  fire_rdS hK hI hL ntw (fun w h1 h2 h3 _ => hR w h1 h2 h3)',
         '  fire_rdS hK hI hL ntw (fun w h1 h2 h3 h4 _ => hR w h1 h2 h3 h4)'),
        ('    rw [e]; intro e; cases e\n  obtain ⟨TM, eTM⟩',
         '    rw [e]; intro e; cases e\n'
         '  have tcbO : ∀ {x k : U64}, x ∈ T → 256 ≤ k.val → k.val < 4096 → 1672 ≤ k.val → ∀ t,  -- a64\n'
         '      region K (core.num.U64.wrapping_add x k) = .tcb t → 1672 ≤ (core.num.U64.wrapping_add x k).val - t.val :=\n'
         '    fun hx h1 h2 h3 t et => by\n'
         '    have e := hL.tcb _ hx _ h1 h2\n'
         '    unfold fld at e\n'
         '    rw [e] at et\n'
         '    obtain rfl := Region.tcb.inj et\n'
         '    rw [field_val (hT _ hx) h2]; omega\n'
         '  obtain ⟨TM, eTM⟩'),
        ('(nodeAt_aligned hN h1 h2) (by rw [hL.nd _ h1]; intro e; cases e)\n',
         '(nodeAt_aligned hN h1 h2) (by rw [hL.nd _ h1]; intro e; cases e)\n'
         '      (fun t e => by rw [hL.nd _ h1] at e; cases e)  -- a64\n'),
        ('(field_aligned (hT _ hx) h2 h8) (treg hx h1 h2)\n',
         '(field_aligned (hT _ hx) h2 h8) (treg hx h1 h2)\n'
         '      (tcbO hx h1 h2 (by unfold GateField at hg; omega))  -- a64\n'),
        ('    refine hR _ ?_ (field_aligned (hT _ hx) h2 h3) (treg hx (by omega) h2)\n',
         '    refine hR _ ?_ (field_aligned (hT _ hx) h2 h3) (treg hx (by omega) h2)\n'
         '      (tcbO hx (by omega) h2 (by omega))  -- a64\n'),
        ('(treg hyT (by omega) (by omega))\n',
         '(treg hyT (by omega) (by omega))\n      (tcbO hyT (by omega) (by omega) (by omega))  -- a64\n'),
        ('(by rw [hL.sc q hq _ hin]; intro e; cases e)\n',
         '(by rw [hL.sc q hq _ hin]; intro e; cases e)\n'
         '      (fun t e => by rw [hL.sc q hq _ hin] at e; cases e)  -- a64\n'),
        ('          (by rw [ntw _ hNN k hk]; intro e; cases e) (Or.inr',
         '          (by rw [ntw _ hNN k hk]; intro e; cases e) (fun t e => by rw [ntw _ hNN k hk] at e; cases e)  -- a64\n'
         '          (Or.inr'),
        ('(fun _ hp ha hr => ⟨hp, ha, hL.nu hr⟩)', '(fun _ hp ha hr _ => ⟨hp, ha, hL.nu hr⟩)'),
    ],
}
for _m, _r in _GEN3C.items():
    _GEN3.setdefault(_m, []).extend(_r)

_generate_g3 = generate


def generate(root, mod):
    dst, t = _generate_g3(root, mod)
    for old, new in _GEN3.get(mod, []):
        if old == 'DOC':
            i = t.index('\n-/\n')
            t = t[:i] + '\n\n' + new + t[i:]
            continue
        if old not in t:
            raise SystemExit('port_p2_a64: gen-3 rule not found in %s: %r' % (mod, old[:80]))
        t = t.replace(old, new)
    return dst, t
# --- end P2-A64X gen 3 ---


# --- P2-A64X gen 4 (dedupe) ---
# Post rules on the generated text, as gen 3's (literal, must match). The A64 copies of two proof blocks become one
# lemma each, statements unchanged: the `etm` / `erh` node-word keeps after the ReplyRecv prefix (`rrX_tm` /
# `rrX_rh`, added to `AccessVmRRA`; used there, in `AccessVmRRD` and in the hand-written `CutRrA`), and the ReplyRecv
# arm's receiver block (`rr_uscA`, added to `SlAccL`; used there, in `SlOnceR1` and in the hand-written `CutSlA`).
_G4_ETM_OLD = '  have etm : L.mem (rrX (L := L) s v n) (tmA (L := L) (rrX (L := L) s v n)) = L.mem s (tmA (L := L) s) := by\n    show L.mem (rrX (L := L) s v n) (L.nodeAt (rrX (L := L) s v n) (L.cpu (rrX (L := L) s v n))\n      layout.node.TIMER_MIN) = _\n    rw [rrX_nodeAt]\n    exact rrX_node hN hc hcT v n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])\n      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])\n  have erh : L.mem (rrX (L := L) s v n) (rhA (L := L) (rrX (L := L) s v n)) = L.mem s (rhA (L := L) s) := by\n    show L.mem (rrX (L := L) s v n) (L.nodeAt (rrX (L := L) s v n) (L.cpu (rrX (L := L) s v n))\n      layout.node.RELEASE_HEAD) = _\n    rw [rrX_nodeAt]\n    exact rrX_node hN hc hcT v n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])\n      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])\n      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])\n'
_G4_ETM_NEW = '  have etm : L.mem (rrX (L := L) s v n) (tmA (L := L) (rrX (L := L) s v n)) = L.mem s (tmA (L := L) s) :=\n    rrX_tm hN hc hcT v n  -- a64 (P2-A64X gen 4)\n  have erh : L.mem (rrX (L := L) s v n) (rhA (L := L) (rrX (L := L) s v n)) = L.mem s (rhA (L := L) s) :=\n    rrX_rh hN hc hcT v n  -- a64 (P2-A64X gen 4)\n'
_G4_USC_OLD = '  have eu : u = slThr st found.1 s := by\n    have h1 := obj.Reply.tcb.blk (st := st) X found.1\n    rw [hc.tcb, WP.spec_ok, slThr_hd_rr ar hA E.hT E.hN E.hcT I hS LP] at h1\n    exact h1\n  have lv : SlLive st found.1 s := slLive_rr (st := st) hS (by rw [← eu]; exact u_ne0 hc.u0)\n  have haf : L.mem s (affA (slThr st found.1 s)) = L.cpu s := by rw [← eu, affA_fld]; exact hus.1\n  have eusc : usc = L.mem s (scA u) := by\n    have h1 := hc.sc\n    rw [tcb_sc_ok] at h1\n    rw [← ok_inj_ff h1]\n    exact lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hut 3464#u64 (by simp) (by simp) (by simp)).2.2\n      (nT hut (by simp) (by simp) (by simp) (by simp))\n  have husc0 : usc ≠ 0#u64 := by\n    obtain ⟨b, hb, hn⟩ := hc.sc0\n    rw [eq_of_spec_fd (obj.Sc.is_null.spec usc)] at hb\n    rw [← ok_inj_ff hb] at hn\n    simpa using hn\n  have Hs := Hh.usc hS lv haf (by rw [← eu, ← eusc]; exact husc0)\n  rw [← eu, ← eusc] at Hs\n  obtain ⟨hz, hin0, hmx0, hco⟩ := Hs\n'
_G4_USC_NEW = '  have Hs := rr_uscA ar hA hX E Hh I hS LP hc hut hus  -- a64 (P2-A64X gen 4)\n  obtain ⟨hz, hin0, hmx0, hco⟩ := Hs\n'
_GEN4 = {
    'AccessVmRRA': [
        ('DOC', 'AArch64 (P2-A64X gen 4): `rrX_tm` / `rrX_rh`, the prefix keeps the node\'s `TIMER_MIN` / `RELEASE_HEAD`\n'
                'words (one lemma for the A64 copies of the `etm` / `erh` keeps).'),
        ('  rw [e]; exact node_ne_field hN ho hcT hc (by omega)\n', "  rw [e]; exact node_ne_field hN ho hcT hc (by omega)\n\n/-- (AArch64, P2-A64X gen 4) The prefix keeps the node's `TIMER_MIN` word (the A64 copies' `etm`). -/\ntheorem rrX_tm (hN : NodePlaced st T s (L.cpu s)) (hc : TcbAddr (L.curW s)) (hcT : L.curW s ∈ T) (v n : U64) :\n    L.mem (rrX (L := L) s v n) (tmA (L := L) (rrX (L := L) s v n)) = L.mem s (tmA (L := L) s) := by\n  show L.mem (rrX (L := L) s v n) (L.nodeAt (rrX (L := L) s v n) (L.cpu (rrX (L := L) s v n))\n    layout.node.TIMER_MIN) = _\n  rw [rrX_nodeAt]\n  exact rrX_node hN hc hcT v n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])\n    (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])\n\n/-- (AArch64, P2-A64X gen 4) The prefix keeps the node's `RELEASE_HEAD` word (the A64 copies' `erh`). -/\ntheorem rrX_rh (hN : NodePlaced st T s (L.cpu s)) (hc : TcbAddr (L.curW s)) (hcT : L.curW s ∈ T) (v n : U64) :\n    L.mem (rrX (L := L) s v n) (rhA (L := L) (rrX (L := L) s v n)) = L.mem s (rhA (L := L) s) := by\n  show L.mem (rrX (L := L) s v n) (L.nodeAt (rrX (L := L) s v n) (L.cpu (rrX (L := L) s v n))\n    layout.node.RELEASE_HEAD) = _\n  rw [rrX_nodeAt]\n  exact rrX_node hN hc hcT v n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])\n    (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])\n    (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])\n"),
        (_G4_ETM_OLD, _G4_ETM_NEW),
    ],
    'AccessVmRRD': [(_G4_ETM_OLD, _G4_ETM_NEW)],
    'SlAccL': [
        ('DOC', 'AArch64 (P2-A64X gen 4): `rr_uscA`, the ReplyRecv arm\'s receiver block as one lemma (its SC homed here).'),
        ("set_option maxHeartbeats 4000000 in\n/-- **The ReplyRecv arm's access facts from the ownership map**", "set_option maxHeartbeats 4000000 in\n/-- (AArch64, P2-A64X gen 4) **The ReplyRecv arm's receiver**: the replied thread's nonzero SC `usc` is homed here\n(`SlHere.usc` at the decided thread, which is `u`); one lemma for the A64 copies of the receiver block\n(`rrAcc_wn`, `SlOnceR1`'s `rrAccNB_nu`, `CutSlA`'s `rrAcc_cut`). -/\ntheorem rr_uscA (hA : P0.ArchTotal ar) (hX : RegionOKX K) {s : S}\n    (E : SlPreB (st := st) ar K Locks m0 n found T Cs Ω U Sg Rp Scs Nt Ac H Z s)\n    (Hh : SlHere (st := st) K Z Scs found s) (I : SlThrIn (st := st) K Locks found.1 s) (hS : ¬ SlTrap st s)\n    {a X a1} (LP : LocalPre (st := st) ar s a (X, a1)) {u usc : U64}\n    (hc : RRChecks st ar X a1 (L.curW s) found.1 found.2 u usc) (hut : K.heap u = some .tcb)\n    (hus : Safe0 (L.cpu s) (Locks s) (L.mem s) u) :\n    ScHere (st := st) K Z Scs s usc := by\n  have hc0 := E.hSt.1\n  have nT : ∀ {t o : U64}, K.heap t = some .tcb → 192 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →\n      o.val ≠ 528 → ¬ SlDS (L := L) s (core.num.U64.wrapping_add t o) := fun ht h1 h2 h3 h4 =>\n    not_slDS_tcb hX E.hN E.hT E.hcT hc0 Hh.ksb Hh.cpu ht h1 h2 h3 h4\n  have eu : u = slThr st found.1 s := by\n    have h1 := obj.Reply.tcb.blk (st := st) X found.1\n    rw [hc.tcb, WP.spec_ok, slThr_hd_rr ar hA E.hT E.hN E.hcT I hS LP] at h1\n    exact h1\n  have lv : SlLive st found.1 s := slLive_rr (st := st) hS (by rw [← eu]; exact u_ne0 hc.u0)\n  have haf : L.mem s (affA (slThr st found.1 s)) = L.cpu s := by rw [← eu, affA_fld]; exact hus.1\n  have eusc : usc = L.mem s (scA u) := by\n    have h1 := hc.sc\n    rw [tcb_sc_ok] at h1\n    rw [← ok_inj_ff h1]\n    exact lp_mem ar hA E.hT E.hN E.hcT LP (hX.tcbW _ hut 3464#u64 (by simp) (by simp) (by simp)).2.2\n      (nT hut (by simp) (by simp) (by simp) (by simp))\n  have husc0 : usc ≠ 0#u64 := by\n    obtain ⟨b, hb, hn⟩ := hc.sc0\n    rw [eq_of_spec_fd (obj.Sc.is_null.spec usc)] at hb\n    rw [← ok_inj_ff hb] at hn\n    simpa using hn\n  have Hs := Hh.usc hS lv haf (by rw [← eu, ← eusc]; exact husc0)\n  rw [← eu, ← eusc] at Hs\n  exact Hs\n\nset_option maxHeartbeats 4000000 in\n/-- **The ReplyRecv arm's access facts from the ownership map**"),
        (_G4_USC_OLD, _G4_USC_NEW),
    ],
    'SlOnceR1': [(_G4_USC_OLD, _G4_USC_NEW)],
}

_generate_g4 = generate


def generate(root, mod):
    dst, t = _generate_g4(root, mod)
    for old, new in _GEN4.get(mod, []):
        if old == 'DOC':
            i = t.index('\n-/\n')
            t = t[:i] + '\n\n' + new + t[i:]
            continue
        if t.count(old) != 1:
            raise SystemExit('port_p2_a64: gen-4 rule not matched once in %s: %r' % (mod, old[:80]))
        t = t.replace(old, new)
    return dst, t
# --- end P2-A64X gen 4 ---


# --- A64-S1B gen 4 (the 224 bound in the syscall-path records) ---
# The Architect's 00:45Z ruling: P2-A64S's `SlLay.RegionOKX` moves to AArch64's 224 bound (`tcbW` from offset 224,
# `tslot` for the seven slots `i < 7`), and with it every syscall-path lemma that reads a TCB word through `tcbW`
# (`192 ≤ o` -> `224 ≤ o`) or a TCB slot through `tslot` (`i < 6` -> `i < 7`); likewise the NBWait / I/O-port
# modules over `VmLayA` (already at 224 since gen 3). `set_vm_root`'s `HIGH_VSPACE` words (TCB offsets 192 / 200) are
# read as slot 6 (`rs_tslot` at `SLOT_HIGH_VSPACE`), as `VmRBaseW.vmRootR` does. Rules apply to the generated text
# (every occurrence; a rule that matches nothing is an error).
_S1B4_TW = [('192 ≤ o.val', '224 ≤ o.val')]
_S1B4_HV_OLD = ('    · rw [hvA_eq]; exact tw 192#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])\n'
                '    · rw [hh8]; exact tw 200#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])\n')
_S1B4_HV_NEW = '    · exact hhv.1\n    · exact hhv.2\n'
_S1B4_SLOTS = [('obj.Tcb.slot (L.curW s) i = ok sl → i.val < 6 →', 'obj.Tcb.slot (L.curW s) i = ok sl → i.val < 7 →')]
_S1B4 = {
    'SlLay': [
        ("  /-- A TCB's six capability slots (below offset 192): slots",
         "  /-- A TCB's seven capability slots (below offset 224; AArch64, x86_64 six below 192): slots"),
        ('  tslot : ∀ t, K.heap t = some .tcb → ∀ i : U64, i.val < 6 →',
         '  tslot : ∀ t, K.heap t = some .tcb → ∀ i : U64, i.val < 7 →  -- a64: seven slots'),
        ("  /-- A TCB's aligned words from offset 192 lie in the TCB's region. -/\n"
         '  tcbW : ∀ t, K.heap t = some .tcb → ∀ o : U64, 192 ≤ o.val',
         "  /-- A TCB's aligned words from offset 224 (AArch64; x86_64 192) lie in the TCB's region. -/\n"
         '  tcbW : ∀ t, K.heap t = some .tcb → ∀ o : U64, 224 ≤ o.val'),
        ('  TCB slots, TCB words from offset 192,', '  TCB slots, TCB words from offset 224 (AArch64),'),
        ('    (hi : i.val < 6) (m : U64 → U64) :', '    (hi : i.val < 7) (m : U64 → U64) :'),
        ('  have hi : (layout.tcb.SLOT_FAULT_HANDLER).val < 6 :=', '  have hi : (layout.tcb.SLOT_FAULT_HANDLER).val < 7 :='),
    ],
    'SlDecL': _S1B4_TW + [('* TCB words from offset 192:', '* TCB words from offset 224 (AArch64):')],
    'SlAccL': _S1B4_TW + [
        ('    (hi : i.val < 6) {s : S} :', '    (hi : i.val < 7) {s : S} :'),
        ('  rw [← vtA_slot] at hvt\n',
         '  rw [← vtA_slot] at hvt\n'
         "  -- (224 ruling) slot 6 (`SLOT_HIGH_VSPACE`, TCB offsets 192–223) is a capability slot, read as `VTABLE`'s\n"
         '  have hhv := rs_tslot (st := st) hK hX hdt (s := s) (Locks := Locks) (i := layout.tcb.SLOT_HIGH_VSPACE)\n'
         '    (by simp [layout.tcb.SLOT_HIGH_VSPACE])\n'
         '  rw [show slotIdx d layout.tcb.SLOT_HIGH_VSPACE = hvA d by unfold hvA slotIdx layout.cte.SIZE; rfl] at hhv\n'),
        (_S1B4_HV_OLD, _S1B4_HV_NEW)],
    'SlOnceN': _S1B4_TW,
    'SlOnceR1': _S1B4_TW,
    'AccessIoOwn': [('(h1 : 192 ≤ off.val)', '(h1 : 224 ≤ off.val)')] + _S1B4_SLOTS,
    'AccessIoRa': _S1B4_SLOTS,
    'AccessIoRaU': _S1B4_SLOTS,
    'IoOnceB': _S1B4_SLOTS,
    'ViewSafeIoAcc': _S1B4_SLOTS,
    'AccessNbwOwn': [('(h1 : 192 ≤ k.val)', '(h1 : 224 ≤ k.val)')],
    'InvBlkFin': [('  tf : ∀ k : U64, 192 ≤ k.val', '  tf : ∀ k : U64, 224 ≤ k.val'),
                  ('the TCB fields from offset 192 and', 'the TCB fields from offset 224 (AArch64) and'),
                  ("`t`'s TCB fields from offset 192 are", "`t`'s TCB fields from offset 224 (AArch64) are")],
}

_generate_s1b4 = generate


def generate(root, mod):
    dst, t = _generate_s1b4(root, mod)
    for old, new in _S1B4.get(mod, []):
        if old not in t:
            raise SystemExit('port_p2_a64: A64-S1B gen-4 rule not found in %s: %r' % (mod, old[:80]))
        t = t.replace(old, new)
    return dst, t
# --- end A64-S1B gen 4 ---

# --- P2-A64VT ---
# The VM-timer local path (`localvm.handle_vm_timer_irq_local`, fl4-sync `local_vm_timer_irq`), from x86_64 line lvm's
# `AccessLvm` / `AccessLvmSplit` / `AccessLvmTw` cut by `keep` (keys `<x86_64 module>@<AArch64 module>`). AArch64
# deltas: the body runs no `vcpu::check` before `check_budget`; its `ok1` declines an expired budget (no
# `round_robin_ok`) and a due timer whose plan has a waiter or a `WAITING` notification; `vm_running` reads the
# current thread's `RUN_VCPU` (TCB offset 3672), not a VCPU's `PENDING`; `sched_quiet` also reads
# `IPI_PENDING_HI`. The hand-written deltas are `P2/VtA.lean` (the tail's split and replay, `vm_running`,
# `finish`'s `vcpu::check`). `_VT_POST` holds literal rules on the generated text (after every rule above).
_VT_NOTE = ('\n\nAArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): the declarations the VM-timer local path uses; '
            'a line\n`-- a64: not ported` marks one left out; other deltas are marked `-- a64:`.\n-/\n')
MODULES.update({
    'AccessLvmSplit@VtSplit': {
        'keep': ['vfinish_split', 'ntfn_state_congr', 'bound_ntfn_congr', 'nq_true'],
        'imports': {'Fl4Proofs.P2.AccessLvmSets': 'Fl4ProofsA64.P2.VreA'},
        'text': [('\n-/\nimport ', _VT_NOTE + 'import ')],
    },
    'AccessLvm@VtHead': {
        'keep': ['vtimerTail', 'vtimerHead', 'vtimer_eq', 'LvmRd'],
        'imports': {'Fl4Proofs.P2.FootTimerSetG': 'Fl4ProofsA64.P2.VtSplit', 'Fl4Proofs.P2.FootTimerIrqF': None,
                    'Fl4Proofs.P2.FootTimerIrqH': None, 'Fl4Proofs.P2.AccessIo': None,
                    'Fl4Proofs.P2.AccessFastRR': None, 'Fl4Proofs.P2.OwnMapVcpu': None},
        'text': [('\n-/\nimport ', _VT_NOTE + 'import ')],
    },
    'AccessLvmTw@VtTw': {
        'keep': ['vtimer_split', 'vtimer_sel', 'vtimerHead.guardE', 'vtimer_accG'],
        'imports': {'Fl4Proofs.P2.AccessLvmPo': 'Fl4ProofsA64.P2.VtA'},
        'text': [('\n-/\nimport ', _VT_NOTE + 'import ')],
    },
})
_VT_FIRE = ('if b7\n{i}then ok true\n{i}else ok false\n',
            'if b7\n{i}then\n{i}  if p.waiter = 0#u64\n{i}  then\n{i}    if p.ntfn = 0#u64\n{i}    then ok true\n'
            '{i}    else\n{i}      let i5 ← obj.Ntfn.state m p.ntfn s1\n{i}      ok (i5 != obj.NTFN_WAITING)\n'
            '{i}  else ok false\n{i}else ok false  -- a64: the plan has no waiter, its notification is not WAITING\n')
_VT_POST = {
    'AccessLvm@VtHead': [
        ('            localtimer.round_robin_ok m\n              ar s1 a1 cpu ct csc now\n',
         '            ok false  -- a64: an expired budget declines\n'),
        ('          localtimer.round_robin_ok m\n            ar s1 a1 cpu ct csc now\n',
         '          ok false  -- a64: an expired budget declines\n'),
        ('              ' + _VT_FIRE[0].format(i='              '), '              ' + _VT_FIRE[1].format(i='              ')),
        ('            ' + _VT_FIRE[0].format(i='            '), '            ' + _VT_FIRE[1].format(i='            ')),
        ('      let (s2, a2) ←\n        vcpu.check m ar s1 a1\n          ct\n      let (_, s3, a3) ←\n'
         '        sched.check_budget m ar\n          s2 a2\n',
         '      let (_, s3, a3) ←\n        sched.check_budget m ar\n          s1 a1  -- a64: no `vcpu::check` before\n'),
        ('  vcpu : R (core.num.U64.wrapping_add ct 3664#u64)\n',
         '  rv : R (runVcpuA ct)  -- a64: `vm_running` reads `RUN_VCPU`\n'),
        ('  ipi : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING)\n',
         '  ipi : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING)\n'
         '  ipiHi : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)  -- a64: `smp.none_pending`\n'),
    ],
    'AccessLvmTw@VtTw': [
        # vtimer_sel: quiet or fire
        ('    IrqQuiet st ar s a ∨ IrqRR st ar s a ∨ IrqFire st ar s a := by\n',
         '    IrqQuiet st ar s a ∨ IrqFire st ar s a := by  -- a64: no round-robin case\n'),
        ('  obtain ⟨s1, a1, now, i2, b4, due, -, -, -, -, -, -, -, eu, enow, -, ei2, eb4, edue, hc, -⟩ :=\n',
         '  obtain ⟨s1, a1, now, i2, b4, due, -, -, -, -, -, eu, enow, -, ei2, eb4, edue, hc, -⟩ :=  -- a64\n'),
        ('RE', r'  \| rr h4 hd _ =>\n.*?  \| fire h4 hd _ =>\n    refine Or\.inr \(Or\.inr (fun [^\n]*)\)\n',
         r'  | fire h4 hd _ _ _ =>  -- a64: VtCase\n    refine Or.inr \1\n'),
        # vtimerHead.guardE: `vm_running` reads `RUN_VCPU`; AArch64's guards
        ('    (hvp : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) ≠ 0#u64 →\n'
         '      R (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)) vcpu.PENDING))\n', ''),
        ('    ntfn_quiet.guard s n hn, vm_running.guard s _ hR.vcpu hvp,\n'
         '    current_vm_ok.guard s _ _ _ hR.aff hR.yld hR.sc hR.scCore hR.idle hR.dom hR.curDom,\n'
         '    sched_quiet.guard s hR.act hR.domTime hR.ipi, hT]\n',
         '    PathObl.localvm.ntfn_quiet.guard s n hn, vm_running.guard s _ hR.rv,  -- a64\n'
         '    PathObl.localvm.current_vm_ok.guard s _ _ _ hR.idle hR.aff hR.yld hR.sc hR.scCore hR.dom hR.curDom,  -- a64\n'
         '    sched_quiet.guard s hR.act hR.domTime hR.ipi hR.ipiHi, hT]  -- a64\n'),
        # vtimer_accG
        ('    (hA : P0.ArchTotal ar) {s s\' : S} {a a\' : A} {irq n v : U64} {p : localtimer.TimerIrqPlan}\n',
         '    (hA : P0.ArchTotal ar) {s s\' : S} {a a\' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}\n'),
        ('RE', r'    \(hKr : IrqOk st s → R \(krA \(L := L\) s\)\).*?\(hRn : ',
         '    (hRn : '),
        ('    (fP : VFar st T Cs Scs Z s (core.num.U64.wrapping_add v vcpu.PENDING))\n', ''),
        ('  obtain ⟨s1, a1, now, i2, b4, due, s2, a2, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, evc1, ecb,\n',
         '  obtain ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, ecb,  -- a64\n'),
        ('  obtain ⟨v\', ev\', hv0, hp0⟩ := vm_running_true evr\n  rw [hvb] at ev\'\n  obtain rfl := ok_inj_ff ev\'\n',
         '  have hv0 := vm_running_true evr  -- a64: `RUN_VCPU ≠ 0`\n'),
        ('  obtain ⟨haff, hy0, hsct, hcore⟩ := current_vm_ok_true eok\n',
         '  obtain ⟨haff, hy0, hsct, hcore⟩ := PathObl.vxa_current_vm_ok_true eok  -- a64\n'),
        ('RE', r'  -- `vcpu\.check` at `s1` reports nothing\n.*?  -- the guarded store: what it admits\n',
         '  -- the guarded store: what it admits (a64: no `vcpu::check` before `check_budget`)\n'),
        ('RE', r'  have gvc1 : vcpu\.check gS .*?hq1\n', ''),
        ('  have rVc : R (core.num.U64.wrapping_add (L.curW s) 3664#u64) :=\n',
         '  have rVc : R (core.num.U64.wrapping_add (L.curW s) 3672#u64) :=  -- a64: `RUN_VCPU`\n'),
        ('      vcpu := rVc\n', '      rv := rVc  -- a64\n'),
        ('      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]) }\n',
         '      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])\n'
         '      ipiHi := nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]) }  -- a64\n'),
        ('RE', r'  have ebv : .*?exact ok_inj_ff hvb\n', ''),
        ('    have eac\' := activate_id ar s5 a5', '    have eac\' := activate_nr ar s5 a5  -- a64: x86_64 `activate_id`\n     '),
        ('RE', r'    -- the final `vcpu\.check` reports nothing\n.*?hRp hRn eb5 hv0 ep5 en5 hq5\n',
         '    -- the final `vcpu.check` reads its words only (a64: AArch64\'s `vcpu::check`, `vcpu.check.guard_idle`)\n'
         '    have hb5 : L.mem s5 (boundA (L.curW s)) = n := by\n'
         '      unfold boundA; rw [G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]\n'
         '      rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en\n'
         '    have hr5 : L.mem s5 (runVcpuA (L.curW s)) ≠ 0#u64 := by\n'
         '      unfold runVcpuA; rw [G.tK4 _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hv0\n'
         '    have hq5 : n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n s5 = ok x → x ≠ obj.NTFN_ACTIVE := fun hn x ex =>\n'
         '      hnq hn x (by rw [← ntfn_state_congr (G.fr4 _ (fN hn))]; exact ex)\n'
         '    have gvc5 := PathObl.vcpu.check.guard_idle (gS := gS) ar s5 a5 (L.curW s) G.rSt rVc hr5 rBn\n'
         '      (fun h0 => by rw [hb5] at h0 ⊢; exact ⟨hRn h0, hq5 h0⟩)\n'),
        ('      exact vtimerTail_replay ar eu G.gu enow G.gnow erel G.gb3 ei2 G.gi2 eb4 G.gb4 edue G.gdue hc G.grr\n'
         '        (fun h => nomatch h) evc1\' gvc1 ecb G.gcb ehi G.ghi gfin\n',
         '      exact vtimerTail_replay ar eu G.gu enow G.gnow erel G.gb3 ei2 G.gi2 eb4 G.gb4 edue G.gdue hc\n'
         '        (fun h => nomatch h) (fun h => nomatch h) ecb G.gcb ehi G.ghi gfin  -- a64\n'),
        ('      (fun _ => by rw [ebv]; exact hRp) hRn', '      hRn'),
        ('  rcases hsel with hq | hq | hq\n', '  rcases hsel with hq | hq  -- a64: no round-robin case\n'),
        ('RE', r'  · obtain ⟨rfl, rfl⟩ := hq s1 a1 now i2 b4 due eu enow ei2 eb4 edue\n    have hrr .*?  · exact hF hq\n',
         '  · exact hF hq\n'),
    ],
}

# gen 3: the fire case (x86_64 `AccessLvmTf`'s `fireTail_vm` / `vtimer_accG_fnw`; the waking case is not needed:
# AArch64 declines it). Deltas as `vtimer_accG`'s, plus `gns` (the AArch64 `ok1`'s notification-state read: an
# `FNt` word) for `vtimerTail_replay`.
MODULES.update({
    'AccessLvmTf@VtTf': {
        'keep': ['fireTail_vm', 'vtimer_accG_fnw'],
        'imports': {'Fl4Proofs.P2.AccessLvmTj': 'Fl4ProofsA64.P2.VtTw'},
        'text': [('\n-/\nimport ', _VT_NOTE + 'import ')],
    },
})
_VT_POST['AccessLvmTf@VtTf'] = [
    ('open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV InVcpu RegionOKV UserOKV rpermV_of_own wpermV_of_own\'\n'
     '  stepOKV_of_stepOK)\n', ''),
    ('    (hA : P0.ArchTotal ar) {s s\' : S} {a a\' : A} {irq n v : U64} {p : localtimer.TimerIrqPlan}\n',
     '    (hA : P0.ArchTotal ar) {s s\' : S} {a a\' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}\n'),
    ('RE', r'    \(hvb : vcpu\.bound .*?\(hRn : ', '    (hRn : '),
    ('    (fP : VFar st T Cs Scs Z s (core.num.U64.wrapping_add v vcpu.PENDING))\n', ''),
    ('RE', r'    \(sP : .*?    \(hq : IrqFire', '    (hq : IrqFire'),
    ('  obtain ⟨s1, a1, now, i2, b4, due, s2, a2, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, evc1, ecb,\n',
     '  obtain ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, erel, ei2, eb4, edue, hc, ecb,  -- a64\n'),
    ('  obtain ⟨v\', ev\', hv0, hp0⟩ := vm_running_true evr\n  rw [hvb] at ev\'\n  obtain rfl := ok_inj_ff ev\'\n',
     '  have hv0 := vm_running_true evr  -- a64: `RUN_VCPU ≠ 0`\n'),
    ('  obtain ⟨haff, hy0, hsct, hcore⟩ := current_vm_ok_true eok\n',
     '  obtain ⟨haff, hy0, hsct, hcore⟩ := PathObl.vxa_current_vm_ok_true eok  -- a64\n'),
    ('    | fire _ _ hf => exact hf\n    | rr h4 _ _ => exact absurd h4 (by decide)\n',
     '    | fire _ _ hf _ _ => exact hf  -- a64: VtCase\n'),
    ('RE', r'  -- `vcpu\.check` at `s1` reports nothing\n.*?  -- the due thread and its notification\n',
     '  -- the due thread and its notification (a64: no `vcpu::check` before `check_budget`)\n'),
    ('  have gWr\' := gWr hok hTm\n',
     '  have gWr\' := gWr hok hTm\n'
     '  -- a64: `ok1` reads the plan\'s notification state (an `FNt` word)\n'
     '  have gns : p.ntfn ≠ 0#u64 → obj.Ntfn.state gS p.ntfn s1 = obj.Ntfn.state st p.ntfn s1 := by\n'
     '    intro hn0\n'
     '    have hb0 : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 := by\n'
     '      rw [← hpN]; exact hn0\n'
     '    obtain ⟨r1, r2⟩ := hO.ntP _ (hX.2.2.bnd _ (tmin_facts (BXI.blk hI) hcC hTM0).1 hb0)\n'
     '    have hv : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]\n'
     '    rw [hpN]\n'
     '    exact PathObl.obj.Ntfn.state.guard (gS := gS) _ s1 (gRd\' _\n'
     '      (by unfold Aligned; rw [ntfn_word_val r1 r2 (by rw [hv]; omega)]; omega)\n'
     '      (Or.inr (Or.inr ⟨hTM0, hb0, _, by rw [hv]; omega, by rw [hv], rfl⟩)))\n'),
    ('RE', r'  have gvc1 : vcpu\.check gS .*?hq1\n', ''),
    ('  have rVc : R (core.num.U64.wrapping_add (L.curW s) 3664#u64) :=\n',
     '  have rVc : R (core.num.U64.wrapping_add (L.curW s) 3672#u64) :=  -- a64: `RUN_VCPU`\n'),
    ('      vcpu := rVc\n', '      rv := rVc  -- a64\n'),
    ('      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]) }\n',
     '      ipi := nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])\n'
     '      ipiHi := nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]) }  -- a64\n'),
    ('RE', r'  have ebv : .*?exact ok_inj_ff hvb\n', ''),
    ('  have eac\' := activate_id ar s5 a5', '  have eac\' := activate_nr ar s5 a5  -- a64: x86_64 `activate_id`\n   '),
    ('RE', r'  -- the final `vcpu\.check` reports nothing\n.*?  have hq5 : ',
     '  -- the final `vcpu.check` reads its words only (a64: AArch64\'s `vcpu::check`, `vcpu.check.guard_idle`)\n'
     '  have hb5 : L.mem s5 (boundA (L.curW s)) = n := by\n'
     '    unfold boundA; rw [tK4 _ (by simp) (by simp) (Or.inl (by simp))]\n'
     '    rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en\n'
     '  have hr5 : L.mem s5 (runVcpuA (L.curW s)) ≠ 0#u64 := by\n'
     '    unfold runVcpuA; rw [tK4 _ (by simp) (by simp) (Or.inr (by simp))]; exact hv0\n'
     '  have hq5 : '),
    ('  have gvc5 := vcpu.check.guard_vmq (gS := gS) ar s5 a5 (L.curW s) v n rSt\' rVc rBn hRp hRn eb5 hv0 ep5 en5 hq5\n',
     '  have gvc5 := PathObl.vcpu.check.guard_idle (gS := gS) ar s5 a5 (L.curW s) rSt\' rVc hr5 rBn\n'
     '    (fun h0 => by rw [hb5] at h0 ⊢; exact ⟨hRn h0, hq5 h0⟩)  -- a64\n'),
    ('      (fun h => nomatch h) (fun _ => gfire1) evc1\' gvc1 ecb G.gcb ehi G.ghi gfin\n',
     '      (fun _ => gfire1) (fun _ => gns) ecb G.gcb ehi G.ghi gfin  -- a64\n'),
    ('    (fun _ => by rw [ebv]; exact hRp) hRn', '    hRn'),
]

# gen 3: the cut-down-layout copy of x86_64 `FootTimerIrqOwn` (Architect ruling 02:01Z): `IrqLayC` is AArch64's
# `IrqLay` without `hv` / `rv` (`RUN_VCPU = 0` is false on the VM-timer path, which checked `RUN_VCPU ≠ 0`); the
# read lemmas over it are renamed with a `C` suffix (P2-A64T's `FootTimerIrqOwn` keeps the originals).
_VT_OWN_NOTE = ('\n\nAArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `IrqLayC` is P2-A64T\'s IRQ layout '
                '(IRQ range\n`irq < 5376`, 128-entry ASID table) without its `hv` / `rv` fields, for the VM-timer path '
                '(whose current\nthread runs a VCPU); `tmw_ownC` / `irq_rd_ownC` / `tmw_nuC` / `irq_rd_nuC` are '
                '`P2/FootTimerIrqOwn.lean`\'s four\nread lemmas over it.\n-/\n')
MODULES.update({
    'FootTimerIrqOwn@VtOwn': {
        'keep': ['IrqLay', 'tmw_own', 'irq_rd_own', 'tmw_nu', 'irq_rd_nu'],
        'imports': {'Fl4Proofs.P2.FootTimerIrqLP': 'Fl4ProofsA64.P2.FootTimerIrqOwn'},
        'text': [
            ('iq : irq.val < 128', 'iq : irq.val < 5376'),
            ('iqU : irq.val < 128', 'iqU : irq.val < 5376'),
            ('tab : ∀ hi : U64, hi.val < 2048', 'tab : ∀ hi : U64, hi.val < 128'),
            ('tabU : ∀ hi : U64, hi.val < 2048', 'tabU : ∀ hi : U64, hi.val < 128'),
            ('\n-/\nimport ', _VT_OWN_NOTE + 'import '),
        ],
    },
})
_VT_REN = {
    'FootTimerIrqOwn@VtOwn': [(r'\bIrqLay\b', 'IrqLayC'), (r'\btmw_own\b', 'tmw_ownC'),
                              (r'\birq_rd_own\b', 'irq_rd_ownC'), (r'\btmw_nu\b', 'tmw_nuC'),
                              (r'\birq_rd_nu\b', 'irq_rd_nuC')],
}

# gen 4: the fire case's read lemmas over the cut-down layout (x86_64 `FootTimerFireOwn`'s `fnt_ownE` / `fnt_own` /
# `fire_rd_own` / `fire_rd_nu`, which use only `IrqLay.ntw`), renamed with a `C` suffix over `IrqLayC`.
_VT_FOWN_NOTE = ('\n\nAArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `fnt_ownEC` / `fnt_ownC` / '
                 '`fire_rd_ownC` /\n`fire_rd_nuC` are `P2/FootTimerFireOwn.lean`\'s read lemmas over `IrqLayC` '
                 '(`P2/VtOwn.lean`), for the\nVM-timer path.\n-/\n')
MODULES.update({
    'FootTimerFireOwn@VtFOwn': {
        'keep': ['fnt_ownE', 'fnt_own', 'fire_rd_own', 'fire_rd_nu'],
        'imports': {'Fl4Proofs.P2.FootTimerFireNw': 'Fl4ProofsA64.P2.FootTimerFireOwn'},
        'text': [('\n-/\nimport ', _VT_FOWN_NOTE + 'import Fl4ProofsA64.P2.VtOwn\nimport ')],
    },
})
_VT_REN['FootTimerFireOwn@VtFOwn'] = [
    (r'\bIrqLay\b', 'IrqLayC'), (r'\birq_rd_own\b', 'irq_rd_ownC'), (r'\birq_rd_nu\b', 'irq_rd_nuC'),
    (r'\bfnt_ownE\b', 'fnt_ownEC'), (r'\bfnt_own\b', 'fnt_ownC'), (r'\bfire_rd_own\b', 'fire_rd_ownC'),
    (r'\bfire_rd_nu\b', 'fire_rd_nuC')]

# gen 4: `fire_rdG` with its read set asked only for words outside rule 8's offsets (x86_64 `FootTimerIrqFC`'s
# `fire_rdG`, renamed `fire_rdGV`): `hR` gains `∀ t, region K w = .tcb t → 1672 ≤ w.val - t.val` (a TCB word past the
# registers and the FP/SIMD image), since under `ownV` a bound guest's registers are its VCPU lock's; `fire_ok` reads
# only TCB fields from offset 3328 (`gateR` / `homeX` now ask `1672 ≤ k`, `tregV` the offset fact).
_VT_FC_NOTE = ('\n\nAArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `fire_rdGV` is `P2/FootTimerIrqFC.lean`\'s '
               'declined-`fire_ok`\nlemma with its read set `R` asked only for TCB words from offset 1672 (past the registers and the '
               'FP/SIMD image, rule 8),\nfor the VM-timer path under `ownV`.\n-/\n')
MODULES.update({
    'FootTimerIrqFC@VtFC': {
        'keep': ['fire_rdS', 'fire_rdG'],  # gen 15 (after #133): `fire_rdG` is `fire_rdS`'s corollary
        'subs': [('168', '176')],
        'imports': {'Fl4Proofs.P2.FootTimerIrqOwn': 'Fl4ProofsA64.P2.FootTimerIrqFC'},
        'text': [('\n-/\nimport ', _VT_FC_NOTE + 'import ')],
    },
})
_VT_POST['FootTimerIrqFC@VtFC'] = [
    ('    (hR : ∀ w, RPerm (own K) (L.cpu s) lk (L.mem s) w → Aligned w → region K w ≠ .none → R w)\n',
     '    (hR : ∀ w, RPerm (own K) (L.cpu s) lk (L.mem s) w → Aligned w → region K w ≠ .none →\n'
     '      (∀ t, region K w = .tcb t → 1672 ≤ w.val - t.val) → R w)  -- a64: rule 8\n'),
    # P2-A64X gen 15 (after #133): `fire_rdS`'s `hR` (the offset fact before the `FireDRd` class), its corollary.
    ('      FireDRd st T Nt Scs s w → R w)\n',
     '      (∀ t, region K w = .tcb t → 1672 ≤ w.val - t.val) → FireDRd st T Nt Scs s w → R w)  -- a64: rule 8\n'),
    ('  fire_rdS hK hI hL ntw (fun w h1 h2 h3 _ => hR w h1 h2 h3)',
     '  fire_rdS hK hI hL ntw (fun w h1 h2 h3 h4 _ => hR w h1 h2 h3 h4)'),
    ('(treg hx (by omega) h2)\n      (Or.inr', '(treg hx (by omega) h2) (tregV hx (by omega) h2)\n      (Or.inr'),
    ('    rw [e]; intro e; cases e\n  obtain ⟨TM, eTM⟩',
     '    rw [e]; intro e; cases e\n'
     '  have tregV : ∀ {x k : U64}, x ∈ T → 1672 ≤ k.val → k.val < 4096 → ∀ t,\n'
     '      region K (core.num.U64.wrapping_add x k) = .tcb t → 1672 ≤ (core.num.U64.wrapping_add x k).val - t.val :=\n'
     '    fun hx h1 h2 t et => by  -- a64\n'
     '      have e := hL.tcb _ hx _ (by omega) h2\n'
     '      unfold fld at e\n'
     '      rw [e] at et\n'
     '      cases et\n'
     '      rw [field_val (hT _ hx) h2]; omega\n'
     '  obtain ⟨TM, eTM⟩'),
    ('(nodeAt_aligned hN h1 h2) (by rw [hL.nd _ h1]; intro e; cases e)',
     '(nodeAt_aligned hN h1 h2) (by rw [hL.nd _ h1]; intro e; cases e)\n'
     '      (fun t e => by rw [hL.nd _ h1] at e; cases e)'),
    ('x ∈ T → 256 ≤ k.val → k.val < 4096 → k.val % 8 = 0 → GateField k.val →',
     'x ∈ T → 1672 ≤ k.val → k.val < 4096 → k.val % 8 = 0 → GateField k.val →'),
    ('hL.own_tcb hT (L.mem s) hx h1 h2', 'hL.own_tcb hT (L.mem s) hx (by omega) h2'),
    ('(treg hx h1 h2)', '(treg hx (by omega) h2) (tregV hx h1 h2)'),
    ('(treg hyT (by omega) (by omega))', '(treg hyT (by omega) (by omega)) (tregV hyT (by omega) (by omega))'),
    ('(by rw [hL.sc q hq _ hin]; intro e; cases e)',
     '(by rw [hL.sc q hq _ hin]; intro e; cases e)\n      (fun t e => by rw [hL.sc q hq _ hin] at e; cases e)'),
    ('(by rw [ntw _ hNN k hk]; intro e; cases e)',
     '(by rw [ntw _ hNN k hk]; intro e; cases e) (fun t e => by rw [ntw _ hNN k hk] at e; cases e)'),
]
_VT_REN['FootTimerIrqFC@VtFC'] = [(r'\bfire_rdG\b', 'fire_rdGV'), (r'\bfire_rdS\b', 'fire_rdSV')]

# gen 5: `move`'s non-deciding fire writes over the cut-down layout (x86_64 `FootTimerFireOwn`'s `fire_wr_nondec`, which
# uses only `IrqLay.ntw`), renamed `fire_wr_nondecC` over `IrqLayC`.
_VT_FWN_NOTE = ('\n\nAArch64 cut-down copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `fire_wr_nondecC` is '
                '`P2/FootTimerFireOwn.lean`\'s\nnon-deciding-writes lemma over `IrqLayC` (`P2/VtOwn.lean`), for the VM-timer '
                'path\'s `move`.\n-/\n')
MODULES.update({
    'FootTimerFireOwn@VtFWn': {
        'keep': ['fire_wr_nondec'],
        'imports': {'Fl4Proofs.P2.FootTimerFireNw': 'Fl4ProofsA64.P2.FootTimerFireOwn'},
        'text': [('\n-/\nimport ', _VT_FWN_NOTE + 'import Fl4ProofsA64.P2.VtOwn\nimport ')],
    },
})
_VT_REN['FootTimerFireOwn@VtFWn'] = [(r'\bIrqLay\b', 'IrqLayC'), (r'\bfire_wr_nondec\b', 'fire_wr_nondecC')]

# gen 5: the decline walk (x86_64 `AccessLvmTd`'s `vtimer_decG`).
_VT_TD_NOTE = ('\n\nAArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): `vtimer_decG` for the AArch64 body. '
               'Deltas (`-- a64:`): the\nhead\'s reads before `current_vm_ok` are `hR0 : XRd0` (no `IrqOk` there: the '
               'run may decline first) and `rBn0`;\n`IrqRd` is asked under `IrqOk` (from `current_vm_ok`); `vm_running` '
               'reads `RUN_VCPU`; `sched_quiet` reads\n`IPI_PENDING_HI`; IRQ bound 5375; `ok1` declines an expired budget '
               'and reads, when the timer fires, the plan\'s\nnotification state (a `TmWords` word: `plan_ntfn`, '
               '`fire_tmHere`); no `vcpu::check` before `check_budget`.\n-/\n')
MODULES.update({
    'AccessLvmTd@VtTd': {
        'keep': ['vtimer_decG'],
        'imports': {'Fl4Proofs.P2.AccessLvmTo': 'Fl4ProofsA64.P2.VtTf'},
        'text': [('\n-/\nimport ', _VT_TD_NOTE + 'import ')],
    },
})

_VT_POST['AccessLvmTd@VtTd'] = [
    ('    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)\n'
     '    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))\n'
     '    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))\n'
     '    (hIq : irq.val < 128 → ',
     '    (hR0 : PathObl.XRd0 (st := st) R 0#u64 s)  -- a64: the head\'s reads before `current_vm_ok`\n'
     '    (rBn0 : R (core.num.U64.wrapping_add (L.curW s) 3368#u64))  -- a64\n'
     '    (gRd : IrqOk st s → ∀ w, Aligned w → IrqRd st Z s w → R w)  -- a64: after `current_vm_ok`\n'
     '    (hIq : irq.val < 5376 → '),
    ('    (hRp : vOf st s ≠ 0#u64 → R (core.num.U64.wrapping_add (vOf st s) vcpu.PENDING))\n', ''),
    ('RE', r'  have nR : ∀ o : U64, o\.val < 4288 → o\.val % 8 = 0 → R \(L\.nodeAt s \(L\.cpu s\) o\) := fun o h1 h2 =>\n'
     r'.*?\(by unfold Aligned scCoreA; rw \[hv, hcv\]; omega\)\n',
     '  have nR : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) := hR0.nd  -- a64: `XRd0`\n'
     '  have hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) :=\n'
     '    hR0.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])\n'
     '  have hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) :=\n'
     '    hR0.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])\n'
     '  have rSt : R (stA (L.curW s)) := hR0.sta\n'
     '  have rSc : R (scA (L.curW s)) := hR0.sc\n'
     '  have rYt : R (yieldA (L.curW s)) := hR0.yt\n'
     '  have rAf : R (affA (L.curW s)) := hR0.aff\n'
     '  have rDm : R (domA (L.curW s)) := hR0.dom\n'
     '  have rVc : R (runVcpuA (L.curW s)) := hR0.rv  -- a64: `vm_running` reads `RUN_VCPU`\n'
     '  have rBn : R (core.num.U64.wrapping_add (L.curW s) 3368#u64) := rBn0\n'
     '  have rCore : R (scCoreA (L.cscW s)) := hR0.ccore\n'),
    ('  have hirq : irq.val ≤ 127 := by\n', '  have hirq : irq.val ≤ 5375 := by  -- a64\n'),
    ('  rw [ntfn_quiet.guard (gS := gS) s n (hRn n hbn\')]\n',
     '  rw [PathObl.localvm.ntfn_quiet.guard (gS := gS) s n (hRn n hbn\')]  -- a64\n'),
    ('  rw [vm_running.guard (gS := gS) s _ rVc (fun hv => hRp hv)]\n',
     '  rw [vm_running.guard (gS := gS) s _ rVc]  -- a64\n'),
    ('  rw [current_vm_ok.guard (gS := gS) s _ _ _ rAf rYt rSc rCore\n'
     '    (nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) rDm hD1]\n',
     '  rw [PathObl.localvm.current_vm_ok.guard (gS := gS) s _ _ _\n'
     '    (nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) rAf rYt rSc rCore rDm hD1]  -- a64\n'),
    ('  obtain ⟨-, -, hsct, -⟩ := current_vm_ok_true eb3\n',
     '  obtain ⟨haff0, -, hsct, hcore0⟩ := PathObl.vxa_current_vm_ok_true eb3  -- a64\n'
     '  -- a64: `IrqRd` under `IrqOk`, which `current_vm_ok` checked\n'
     '  have hok : IrqOk st s := ⟨haff0, hsct, hcore0⟩\n'
     '  have scR : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → Aligned b → R b := fun b hb ha =>\n'
     '    gRd hok _ ha (Or.inr (Or.inr (Or.inl hb)))\n'
     '  have hSc : ScAcc R (fun _ => True) (L.cscW s) (Z (L.cscW s)) :=\n'
     '    ⟨fun b ha hb => scR b hb ha, fun _ _ _ => trivial, trivial⟩\n'),
    ('    hD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n',
     '    hD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
     '    (nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))]  -- a64\n'),
    ('gRd _ ', 'gRd hok _ '),
    ('RE', r'  have grr : localtimer\.round_robin_ok .*?    rwa \[c1\] at this\n', ''),
    ('      rw [grr]; exact e1\n', '      exact e1  -- a64: an expired budget declines\n'),
    ('      rw [gfire1]; exact e1\n',
     '      rw [gfire1]  -- a64: and the plan\'s notification state, a `TmWords` word\n'
     '      revert e1\n'
     '      refine tr_bind_same (fun b7 eb7 => ?_)\n'
     '      refine tr_ite (fun hb7 => ?_) (fun _ h => h)\n'
     '      refine tr_ite (fun _ => ?_) (fun _ h => h)\n'
     '      refine tr_ite (fun _ h => h) (fun hn0 => ?_)\n'
     '      have efo : localtimer.fire_ok st s1 (L.cpu s) (L.curW s) p now = ok true := by rw [← hb7]; exact eb7\n'
     '      obtain ⟨hTM0, hpN⟩ := plan_ntfn etip eb efo\n'
     '      have hb0 : L.mem s (boundA (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) ≠ 0#u64 := by\n'
     '        rw [← hpN]; exact hn0\n'
     '      rw [hpN, PathObl.obj.Ntfn.state.guard (gS := gS) _ s1\n'
     '        (((tmF hTM0).2.2 (fire_tmHere etip eb efo hTM0)).2 hb0).1]\n'
     '      exact id\n'),
    ('      obtain ⟨⟨s2, a2⟩, -, hk⟩ := bind_eq_ok hk\n      try simp only [uncurry_apply_pair] at hk\n'
     '      obtain ⟨⟨x3', '      obtain ⟨⟨x3'),
]

_generate_vt = generate


def generate(root, mod):
    dst, t = _generate_vt(root, mod)
    for r in _VT_POST.get(mod, []):
        if r[0] == 'RE':
            t, k = re.subn(r[1], lambda m, rep=r[2]: m.expand(rep), t, flags=re.S)
            if k != 1:
                raise SystemExit('port_p2_a64: P2-A64VT regex rule hit %d times in %s: %r' % (k, mod, r[1][:60]))
            continue
        old, new = r
        if old not in t:
            raise SystemExit('port_p2_a64: P2-A64VT rule not found in %s: %r' % (mod, old[:80]))
        t = t.replace(old, new)
    for pat, rep in _VT_REN.get(mod, []):
        t, k = re.subn(pat, rep, t)
        if k == 0:
            raise SystemExit('port_p2_a64: P2-A64VT rename %r hit nothing in %s' % (pat, mod))
    return dst, t
# --- end P2-A64VT ---

# --- P2-A64X gen 18: rule 9 (`OwnMapPte`) for the `ownP` chain ---
# The block below is a byte-for-byte copy of line P2-A64I's gen-4 `OwnMapPte` rule (`par/p2-a64i`), so a later merge
# of that branch keeps both copies with the same effect: P2-A64X needs `KLayoutP` / `ownP` for `P2/E2EPCutA.lean` and
# `P2/E2EPA.lean` before that merge.
# P2-A64I gen 4, step 3 (stage 2): **rule 9** of the AArch64 ownership map, the leaf page-table entries (x86_64 pte gen 1
# `OwnMapPte`'s rule 8; AArch64's rules 7 / 8 are the VCPU / bound-guest rules of `P2/OwnMapVcpu.lean`). Ruled (gen 1
# proposal 4/5, Architect): `ownP` over the A64 `ownV`, owner `lock e`, `K.ptes` = the leaf entries of stage-1 user
# tables and of `ArmHighVSpace` windows. AArch64 delta in the proofs: `ownV_off` needs `¬ Special` (VCPU or bound-guest
# word); a PTE word is neither (`novcpu` [J]; `¬ GuestW` from `none`: a guest word lies in a TCB region).
_I4_PTE_DOC = """/-
# P2 (AArch64, line P2-A64I gen 4): **rule 9 of the ownership map**, the leaf page-table entries

`OwnMap.own` (rules 1–6) and `OwnMapV.ownV` (rule 7, VCPUs; rule 8, a bound guest's registers and `STATE`,
`P2/OwnMapVcpu.lean`) give every page-table word to the gate ("everything else", region `.none`). A local
`ARMPageMap`, and a local `CNodeDelete` of a mapped small frame, write one leaf PTE beside the gate, so
`PathObl.write_own` cannot hold for them under `ownV`. This module adds, **beside** `ownV` (unchanged, with all its
users), the AArch64 copy of x86_64's `P2/OwnMapPte.lean` (x86_64's rule 8):

* `KLayoutP`: `KLayoutV` plus the set `ptes` of leaf page-table entries: the 8-byte level-3 (small-page) entries of
  the tables reachable from a `ROOT_S1` pool entry (the user half) **or from a `ROOT_HIGH` pool entry** (an
  `ArmHighVSpace` window, `HIGH_VSPACE_BASE ..< TOP`: `localinv.small_page_entry` goes through
  `vspace::unmap_root`, which accepts both, `crates/fl4-core/src/arch/aarch64/vspace.rs`), that a local path may
  lock. Stage-2 (`ROOT_S2`) tables are not in it: no local path writes them. A ghost the serial entries alone change,
  as `slots`;
* **rule 9**: a word `e ∈ K.ptes` is **`lock e`'s** (`ownP_pte`), whatever memory holds (the owner reads no word);
* `ownP K m b`: `lock b` on a PTE word, `ownV K m b` elsewhere (`ownP_off`); with `K.ptes = ∅` it **is** `ownV`
  (`ownP_empty`).

Why `lock e`: the PTE a local path writes is protected by fl4-store's word lock on that PTE's own address, by the
same code on both architectures: the plan (`crates/fl4-core/src/localinv.rs` `add_pte`; the Delete arm's
`small_page_entry`, the PageMap arm's `page_entry`), the lock (fl4-sync `local_invocation`, `crates/fl4-sync/src/lib.rs`,
locks `(p.locks[i], 8 if i == p.pte else 32)` through `with_locks`; the AArch64 kernel reaches it through
`fl4_sync::run_entry`, `crates/fl4-kernel-aarch64/src/entry.rs`), the gate (the gate holder drains every local core).
Upper page-table levels, the ASID table and the pools change only under the gate (`localinv.rs` module doc): they stay
`.none` / gate-owned here. The PageMap arm's break-before-make (`vspace.install_page`: `0`, TLBI, then the entry) is two
writes of the same locked word; AArch64 TLB invalidation (`invalidate_page`, a broadcast TLBI) is an `Arch` value and
writes no store word.

Carry-over facts, as x86_64's: `ownP_congr` / `ownP_upd_nondec`; **`moveHeldP`**; **`ownDepP`**; **`stepOKP_of_stepOKV`**,
**`stepOKP_pte`**, `wpermP_of_V`, `rpermP_of_V`, **`wpermP_pte`** / `rpermP_pte`, `not_rpermP_pte`, `ownP_vcpu`.

Layout facts `RegionOKP` / `UserOKP` [J] (P1's typed heap and the page-table walk: page-table pages are untyped
`.none` memory, disjoint from every object, slot, node and VCPU; entries are 8-byte aligned and not user memory).
A PTE word is no bound-guest word (rule 8) **by `none`** (a guest word lies in a TCB's region: `ptes_not_guest`), so
only rule 7's disjointness (`novcpu`) is a separate field, as on x86_64. With `K.ptes = ∅` both are `RegionOKV` /
`UserOKV` (`regionOKP_empty`, `userOKP_empty`).

Outside the model, as on x86_64: the hardware access-flag / dirty-state updates of leaf PTEs (FEAT_HAFDBS) with no kernel
lock. Nothing here edits `OwnMap.own` or `OwnMapV.ownV`.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`); the AArch64 deltas are `ptes_not_guest` and `ownV_pte`'s
`¬ Special` step, marked `-- a64:`.
-/
"""
_I4_PTE_VPTE_X86 = """  rw [OwnMapV.ownV_off (hK.novcpu e h)]
  unfold own; rw [hK.none e h]
"""
_I4_PTE_VPTE_A64 = """  -- a64: `ownV_off` needs `¬ Special` (no VCPU word: `novcpu`; no bound-guest word: `ptes_not_guest`)
  rw [OwnMapV.ownV_off (fun hs => hs.elim (hK.novcpu e h) (ptes_not_guest hK h))]
  unfold own; rw [hK.none e h]
"""
_I4_PTE_GUEST = """/-- (a64) **A PTE word is no bound-guest word** (rule 8): a guest word lies in a TCB's region, a PTE word in `.none`. -/
theorem ptes_not_guest (hK : RegionOKP K) {e : U64} (h : e ∈ K.ptes) : ¬ OwnMapV.GuestW K.toKLayoutV e := by
  rintro ⟨t, hr, -⟩
  rw [hK.none e h] at hr
  cases hr

/-- Under `ownV` a PTE word is the gate's ("everything else"). -/
"""
MODULES.update({
    'OwnMapPte': {
        'text': [('/-\n# P2 (line pte, gen 1): **rule 8 of the ownership map**, the leaf page-table entries\n\n`OwnMap.own` (rules 1–6) and `OwnMapV.ownV` (rule 7, VCPUs) give every page-table word to the gate ("everything\nelse", region `.none`). A local `X86PageMap`, and a local `CNodeDelete` of a mapped frame, write one leaf PTE\nbeside the gate, so `PathObl.write_own` cannot hold for them under `ownV`. This module adds, **beside** `ownV`\n(which stays as it is, with all its users):\n\n* `KLayoutP`: `KLayoutV` plus the set `ptes` of leaf page-table entries (8-byte words of the small-page tables\n  below `USER_TOP` that a local path may lock; a ghost the serial entries alone change, as `slots`);\n* **rule 8**: a word `e ∈ K.ptes` is **`lock e`\'s** (`ownP_pte`), whatever memory holds (the owner reads no word);\n* `ownP K m b`: `lock b` on a PTE word, `ownV K m b` elsewhere (`ownP_off`); with `K.ptes = ∅` it **is** `ownV`\n  (`ownP_empty`), so nothing changes for a layout without PTEs.\n\nWhy `lock e` (handoff `stpost.md`, generation 12, "PTE-lock investigation"): the PTE a local path writes is\nprotected by fl4-store\'s word lock on that PTE\'s own address:\n* the plan: `crates/fl4-core/src/localinv.rs` `add_pte` (l. 88-91), Delete l. 225-235, PageMap l. 251-253;\n* the lock: fl4-sync `local_invocation` (`crates/fl4-sync/src/lib.rs` l. 521-545) locks `(p.locks[i], 8 if i ==\n  p.pte else 32)` through `with_locks` → fl4-store `lock::try_lock_object` (a hash collision only declines);\n* the gate: plan, locks and run happen after `try_enter_local`; the gate holder closes and drains every active\n  core (`lib.rs` l. 150-183), which `Serial`\'s gate models;\n* upper page-table levels and the ASID table change only under the gate (`localinv.rs` l. 19-25, 147-149): they\n  stay `.none` / gate-owned here, so a local path may read them (`GateOnly`) and never write them.\n\nCarry-over facts, as `OwnMapVcpu`\'s for rule 7:\n* `ownP_congr` / `ownP_upd_nondec`: owners read only `own`\'s `DecW` words (a PTE decides nothing: `pte_nondec`);\n* **`moveHeldP`**: `Serial.MoveHeld (ownP K)` (from `OwnMapV.moveHeldV` off the PTEs);\n* **`ownDepP`**: `E2E.OwnDep (ownP K) (· ∈ K.user)`;\n* per-write checks: **`stepOKP_of_stepOKV`** (every `StepOK` for `ownV` is one for `ownP`: rule 8\'s owners depend\n  on no memory word), **`stepOKP_pte`** (a write of PTE words moves no owner and has a free class),\n  `wpermP_of_V` (every `ownV` write permission is an `ownP` one: a held `ownV` word is not a PTE),\n  `rpermP_of_V` (off the PTEs), **`wpermP_pte`** / `rpermP_pte` (holding `lock e` permits `e`).\n\nLayout facts `RegionOKP` / `UserOKP` [J] (from P1\'s typed heap and the page-table walk, `HeapOK`: page-table\npages are untyped `.none` memory, disjoint from every object, slot, node and VCPU; entries are 8-byte aligned and\nnot user memory). With `K.ptes = ∅` both are `RegionOKV` / `UserOKV` (`regionOKP_empty`, `userOKP_empty`).\n\nNothing here edits `OwnMap.own`, `OwnMapV.ownV`, `E2E.Paths` / `Exec` or `E2EV.PathsV` / `ExecV`.\n-/\n', _I4_PTE_DOC),
                 ('/-- Under `ownV` a PTE word is the gate\'s ("everything else"). -/\n', _I4_PTE_GUEST),
                 (_I4_PTE_VPTE_X86, _I4_PTE_VPTE_A64),
                 ('/-- **Rule 8**: a leaf PTE', '/-- **Rule 9**: a leaf PTE'),
                 ('/-- A layout without PTE words: rule 8 is void', '/-- A layout without PTE words: rule 9 is void'),
                 ('/-- **Layout facts for rule 8** [J]', '/-- **Layout facts for rule 9** [J]')],
    },
})
# --- end P2-A64X gen 18 ---

if __name__ == '__main__':
    main()
