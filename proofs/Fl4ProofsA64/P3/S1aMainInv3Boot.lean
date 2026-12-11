import Fl4ProofsA64.P3.S1aMainInv3
import Fl4ProofsA64.P3.S1aMainOldBoot

/-!
P3 (aarch64, W36 slot 4): **`main_inv_3` at the main-line parameters** `mainBootP t sl`: the boot-position facts it takes (`W3Geo`, `MainFit`) from `Post3.addr` and the arch facts.
* `mainFit_boot`: `MainFit (mainBootP t sl)` (the root TCB and the idle TCB placed, both SCs and the root CNode fit): numbers.
* `W3Geo.of_post3`: `W3Geo (mainBootP t sl) s4 (rcPre s4 r)` from `Post3.addr` (`UT = bwv UTb`, `nfi = 128`: the window of `t` is `[UTb + 128, UTb + 2^20)` and 4096-aligned) and `ksb s4 = KB`, `cpu s4 = 0` (the chain's arch facts).
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem mainFit_boot (t sl : U64) : MainFit (mainBootP t sl) where
  tr := tcbAddr_lit (n := RTb) vRT (by norm_num) (by norm_num) (by norm_num)
  ti := tcbAddr_lit (n := IBn) (by show (bwv (IB : U64).val).val = _; rw [bwv_val (by rw [ibv]; norm_num), ibv])
    (by norm_num) (by norm_num) (by norm_num)
  scFit := by show (bwv UTb).val + 128 ≤ _; rw [vUT]; norm_num
  rscFit := by show (bwv SCb).val + 128 ≤ _; rw [vSC]; norm_num
  cnFit := by show (bwv RRb).val + 2 ^ 18 ≤ _; rw [vRR]; norm_num

theorem W3Geo.of_post3 {cf : Tcb3Cfg} (hkc : cf.k = 53#u64) (hdc : cf.d = 1001#u64) (hsb : cf.sb = 20#u64) {t sl nfi : U64} {s4 y : BS} {g1 g' : S1aG BS} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (post : Post3 g1 g' s4 y extra (bwv RTb) (bwv RRb) (bwv UTb) nfi t cf) (hnfi : nfi.val = 128)
    (hk : bL.ksb s4 = KB) (hc : bL.cpu s4 = 0#u64) :
    W3Geo (mainBootP t sl) cf s4 (rcPre s4 (bwv RTb)) := by
  have ha := post.addr
  have hks : bL.ksb (rcPre s4 (bwv RTb)) = bL.ksb s4 := LawfulStore.ksb_wr ..
  have hcs : bL.cpu (rcPre s4 (bwv RTb)) = bL.cpu s4 := LawfulStore.cpu_wr ..
  refine { hk := hkc, hd := hdc, hr := rfl, hcn := rfl, hrsc := rfl, hsc := rfl, hidl := ?_, hksb := hks.trans hk, hcpu := hcs.trans hc,
           hks := hks.symm, hcs := hcs.symm, ht4 := ?_, htlo := ?_, hthi := ?_ }
  · show (bwv (IB : U64).val).val = _
    rw [bwv_val (by rw [ibv]; norm_num), ibv]
  · have := ha.1.align
    exact this
  · have h2 := ha.2.1
    rw [vUT, hnfi] at h2
    simpa [mainBootP] using h2
  · have h3 := ha.2.2
    rw [vUT, hsb] at h3
    simpa [mainBootP] using h3

end

end Fl4ProofsA64.P3
