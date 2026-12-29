module

public import P0044.Theorems

@[expose] public section

namespace P0044

open B0107 Finset

def examplePoint : Point 1 := fun j => if j = 2 then 1 else 0

theorem example_agreement :
    (agreement examplePoint (fun _ => 0) 0 = 1 ∧ agreement examplePoint (fun _ => 0) 1 = 1 ∧
        agreement examplePoint (fun _ => 0) 2 = 0) ∧
      (agreementProduct examplePoint (fun _ => 0) 0 = 1 ∧
        agreementProduct examplePoint (fun _ => 0) 1 = 0 ∧
        agreementProduct examplePoint (fun _ => 0) 2 = 1) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩ <;>
    rw [agreementProduct_eq_of_one] <;> decide

theorem example_representative :
    pivot (fun _ => 0) examplePoint = 0 ∧
      ∀ z : Message 1 (ZMod 2),
        representative (fun _ => 0) (sideInformation (fun _ => 0) z) examplePoint 0 = 0 ∧
          representative (fun _ => 0) (sideInformation (fun _ => 0) z) examplePoint 1 =
            z examplePoint 1 ∧
          representative (fun _ => 0) (sideInformation (fun _ => 0) z) examplePoint 2 =
            z examplePoint 2 + z examplePoint 0 := by
  obtain ⟨-, h0, h1, h2⟩ := example_agreement
  have hp : pivot (fun _ => 0) examplePoint = 0 := by
    unfold pivot
    rw [ite_eq_left h0]
  have n10 : ¬ ((1 : ZMod 2) = 0) := by decide
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hr : ∀ (z : Message 1 (ZMod 2)) (i : Coordinate 1),
      representative (fun _ => 0) (sideInformation (fun _ => 0) z) examplePoint i =
        sideInformation (fun _ => 0) z examplePoint i 0 := by
    intro z i
    change sideInformation (fun _ => 0) z examplePoint i (pivot (fun _ => 0) examplePoint) = _
    rw [hp]
  refine ⟨hp, fun z => ⟨?_, ?_, ?_⟩⟩ <;> rw [hr] <;> unfold sideInformation
  · rw [h0, ite_eq_right n10, ite_eq_left rfl, sub_self]
  · rw [h1, ite_eq_left rfl]
  · rw [h2, h0, ite_eq_right n10, ite_eq_left rfl]
    exact hsub _ _

theorem example_cycleForm (w : Coordinate 1 → ZMod 2) :
    cycleForm (agreement examplePoint (fun _ => 0)) w = w 0 * w 1 + w 1 * w 2 := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := example_agreement
  have hu : (univ : Finset (Coordinate 1)) = {0, 1, 2} := by decide
  have e1 : (0 : Coordinate 1) + 1 = 1 := by decide
  have e2 : (1 : Coordinate 1) + 1 = 2 := by decide
  have e3 : (2 : Coordinate 1) + 1 = 0 := by decide
  rw [cycleForm, hu,
    sum_insert (by decide : (0 : Coordinate 1) ∉ ({1, 2} : Finset (Coordinate 1))),
    sum_insert (by decide : (1 : Coordinate 1) ∉ ({2} : Finset (Coordinate 1))), sum_singleton,
    h0, h1, h2, e1, e2, e3]
  ring

end P0044
