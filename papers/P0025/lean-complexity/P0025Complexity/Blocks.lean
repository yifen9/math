module

public import P0025Complexity.Theorems

@[expose] public section

namespace P0025Complexity

open B0060 B0060.BI B0060.Statements B0060.Statements.BI B0127 B0127.Statements

universe u

open scoped Classical in
theorem block_formula_qa {I : ConstraintSystem} (hI : ¬ SolvableIn qaModel.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (J : Type) [Fintype J] [DecidableEq J]
    {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : qaModel 𝒜) (h : (J → Elt I) → Elt I → 𝒜)
    (hh : IsQHom false ((B I e).pow J) (B I e) h) (w : J → Elt I) (w' : Elt I) :
    h w w' = ∑ ι ∈ Finset.univ.filter (fun ι => w ι = w'), Qι h ι := by
  classical
  have hid : ∀ ι v c, blockEndo h ι v c = if v = c then Qι h ι else 0 := by
    intro ι v c
    have hspec := blockEndo_spec e hh ι
    have h0 : blockEndo h ι .s (.const .col) = 0 := by
      by_contra hne
      exact hI (solution_of_cornerEndo_qa h𝒜 hspec hne)
    exact cornerEndo_id hspec h0 v c
  have hS : ∀ (a : J → Base I) (c : Base I), h (fun ι => .base (a ι)) (.base c) =
      ∑ ι ∈ Finset.univ.filter (fun ι => a ι = c), Qι h ι := by
    intro a c
    rw [h_base_eq_sum e hh a c, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ι _ => hid ι (a ι) c
  have hform : h w w' = (List.ofFn fun j : Fin 4 =>
      ∑ ι ∈ Finset.univ.filter (fun ι => coord I j (w ι) = coord I j w'), Qι h ι).prod := by
    rw [coord_prod e hh w w']
    congr 1
    exact List.ofFn_inj.mpr (funext fun j => hS _ _)
  rw [hform, prod_ofFn_sum_filter (Qι h) (Qι_idem e hh) (Qι_orth e hh) (sum_Qι e hh)]
  refine Finset.sum_congr (Finset.filter_congr fun ι _ => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hc => coord_injective (funext hc), fun hc j => by rw [hc]⟩

theorem power_gadget_card_qa {I : ConstraintSystem} (e : Const I ≃ Fin (Nat.card (Const I)))
    (orac : Bool) (J : Type) [Fintype J] [DecidableEq J] (w w' : J → Elt I)
    (hg : IsGadget qaModel.{u} orac (B I e) ((B I e).pow J) w w') :
    Fintype.card (Elt I) ^ 2 ≤ Fintype.card J := by
  classical
  by_cases hI : SolvableIn qaModel.{u} I
  · exact (not_hasGadget_of_solvable_qa hI e orac ⟨(B I e).pow J, w, w', hg⟩).elim
  have hsurj : Function.Surjective fun ι => (w ι, w' ι) := by
    rintro ⟨a, b⟩
    obtain ⟨𝒜, _, h𝒜, p, hp, hpa, hpb⟩ := hg.1 a b
    have hp0 : IsQHom false ((B I e).pow J) (B I e) p :=
      ⟨hp.1, hp.2.1, hp.2.2.1, fun h => absurd h Bool.false_ne_true⟩
    have h1 : p w a * p w' b = 1 * 1 := by rw [hpa, hpb]
    rw [block_formula_qa hI e J h𝒜 p hp0 w a, block_formula_qa hI e J h𝒜 p hp0 w' b,
      sum_mul_sum_of_orth _ (Qι_idem e hp0) (Qι_orth e hp0), one_mul] at h1
    have := h𝒜.1
    obtain ⟨ι, hι⟩ := Finset.nonempty_of_sum_ne_zero (ne_of_eq_of_ne h1 one_ne_zero)
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hι
    exact ⟨ι, Prod.ext hι.1 hι.2⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  rwa [Fintype.card_prod, ← sq] at hle

end P0025Complexity
