import L4vRefX64.Rel.State

namespace L4vRefX64.Rel

open L4vRefX64.Prim
open L4vRefX64.Spec
open Fl4Spec

noncomputable section

class StateExtRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    (ZH ZL : Type) [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL] where
  exstRel : ZH → ZL → Prop
  extInit_rel : exstRel Deterministic_A.state_ext_class.ext_init StateExt.extInit
  selectSwitch_eq : ∀ zH zL, exstRel zH zL →
    Deterministic_A.state_ext_class.select_switch zH = StateExt.selectSwitch zL
  unwrapExt_rel : ∀ sH sL, StateRel RestRel exstRel sH sL →
    StateExt.selectSwitch sL.exst = true →
    StateRel RestRel (FunRel embDetExt)
      (Deterministic_A.state_ext_class.unwrap_ext sH) (StateExt.unwrapExt sL)
  wrapExt_rel : ∀ fH fL,
    (∀ dH dL, dL = embDetExt dH → fL dL = embDetExt (fH dH)) →
    ∀ zH zL, exstRel zH zL →
    exstRel (Deterministic_A.state_ext_class.wrap_ext fH zH) (StateExt.wrapExt fL zL)
  wrapExtBool_rel : ∀ mH mL,
    MRel (StateRel RestRel (FunRel embDetExt)) Eq mH mL →
    MRel (StateRel RestRel exstRel) Eq
      (Deterministic_A.state_ext_class.wrap_ext_bool mH) (StateExt.wrapExtBool mL)
  wrapExtOp_rel : ∀ mH mL,
    MRel (StateRel RestRel (FunRel embDetExt)) Eq mH mL →
    MRel (StateRel RestRel exstRel) Eq
      (Deterministic_A.state_ext_class.wrap_ext_op mH) (StateExt.wrapExtOp mL)

instance {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop} :
    StateExtRel RestRel Unit Unit where
  exstRel := Eq
  extInit_rel := rfl
  selectSwitch_eq _ _ _ := rfl
  unwrapExt_rel _ _ _ h := by simp [StateExt.selectSwitch] at h
  wrapExt_rel _ _ _ _ _ _ := rfl
  wrapExtBool_rel _ _ _ := by
    change MRel _ Eq (holSelect Set.univ) (NonDet.select Set.univ)
    exact mrel_select (setRel_eq Set.univ)
  wrapExtOp_rel _ _ _ := mrel_return rfl

instance {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop} :
    StateExtRel RestRel Deterministic_A.det_ext DetExt where
  exstRel := FunRel embDetExt
  extInit_rel := by rfl
  selectSwitch_eq _ _ _ := rfl
  unwrapExt_rel _ _ h _ := h
  wrapExt_rel _ _ hf _ _ hz := hf _ _ hz
  wrapExtBool_rel _ _ hm := hm
  wrapExtOp_rel _ _ hm := hm

end

end L4vRefX64.Rel
