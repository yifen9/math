module

public import P0025Complexity.Recognition

@[expose] public section

namespace P0025Complexity

open B0060 B0060.Statements B0127 B0127.Statements

universe u

theorem isPiThree_and {F P : StructCode → Prop} (hF : ComputablePred F) (hP : IsPiThree P) :
    IsPiThree fun c => F c ∧ P c := by
  obtain ⟨_, hc⟩ := hF
  obtain ⟨f, hf, hfP⟩ := hP
  refine ⟨fun x => cond (decide (F x.1)) (f x) false,
    Computable.cond (hc.comp Computable.fst) hf (Computable.const false), fun a => ?_⟩
  show F a ∧ P a ↔ _
  rw [hfP a]
  by_cases hFa : F a
  · simp [hFa]
  · simp [hFa]

theorem isPiTwo_and {F P : StructCode → Prop} (hF : ComputablePred F) (hP : IsPiTwo P) :
    IsPiTwo fun c => F c ∧ P c := by
  obtain ⟨_, hc⟩ := hF
  obtain ⟨f, hf, hfP⟩ := hP
  refine ⟨fun x => cond (decide (F x.1)) (f x) false,
    Computable.cond (hc.comp Computable.fst) hf (Computable.const false), fun a => ?_⟩
  show F a ∧ P a ↔ _
  rw [hfP a]
  by_cases hFa : F a
  · simp [hFa]
  · simp [hFa]

theorem cor_binary_five_upper (orac : Bool) :
    IsPiThree (OnF (HasGadgetCode qaModel.{u} orac)) ∧
      ∀ Q : Model.{u}, Q = faithfulTraceModel.{u} ∨ Q = traceModel.{u} ∨ Q = cstarModel.{u} →
        IsPiTwo (OnF (HasGadgetCode Q orac)) := by
  obtain ⟨h1, -⟩ := B0127.R0308.{u}
  obtain ⟨-, ⟨hqa, -⟩, hrest⟩ := h1 orac
  exact ⟨isPiThree_and computablePred_isBinaryFive hqa,
    fun Q hQ => isPiTwo_and computablePred_isBinaryFive (hrest Q hQ).1⟩

end P0025Complexity
