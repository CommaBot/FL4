/-
P4 (DESIGN.md §9), confidentiality **C4, the finaliser under `trunc`** (exploration: which leaves `finaliseCap` needs).
-/
import Fl4ProofsA64.P4.ConfTruncSim

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

set_option maxHeartbeats 1000000 in
theorem tsl_fin_endpoint (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.endpointCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.endpointCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_notification (r : ObjRef) (a : Badge) (b : CapRights) (fin : Bool) : TS (finaliseCap (.notificationCap r a b) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.notificationCap r a b) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_reply (r : ObjRef) (a : CapRights) (fin : Bool) : TS (finaliseCap (.replyCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.replyCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_thread (r : ObjRef) (fin : Bool) : TS (finaliseCap (.threadCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.threadCap r) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_sc (r : ObjRef) (a : Nat) (fin : Bool) : TS (finaliseCap (.schedContextCap r a) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.schedContextCap r a) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_irq (r : Irq) (fin : Bool) : TS (finaliseCap (.irqHandlerCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.irqHandlerCap r) fin) := by
  simp only [finaliseCap]
  tsim

set_option maxHeartbeats 1000000 in
theorem tsl_fin_arch (r : ArchCap) (fin : Bool) : TS (finaliseCap (.archObjectCap r) fin : SMonad DetExt (Cap × Cap)) (finaliseCap (.archObjectCap r) fin) := by
  simp only [finaliseCap]
  tsim

end

end Fl4ProofsA64.P4
