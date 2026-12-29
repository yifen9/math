module

public import P0053.Theorems

@[expose] public section

namespace P0053

open Finset B0167

noncomputable section

variable {n : ℕ}

def permDirichletForm (w : Matrix (Fin n) (Fin n) ℝ) (F : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ x, ∑ y, if x < y then w x y *
    ((∑ p : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * (F p - F (p * Equiv.swap x y)) ^ 2) / 2)
    else 0

theorem cor_count_one_iff (σ : Fin n → Fin n) :
    σ ∈ colourings (fun _ : Fin n => 1) ↔ Function.Bijective σ := by
  constructor
  · intro hσ
    obtain ⟨g, hg⟩ := exists_perm_comp_eq (id_mem_colourings_unit (n := n)) hσ
    rw [← hg]
    exact g.bijective
  · intro hσ
    exact comp_mem_colourings (id_mem_colourings_unit (n := n)) (Equiv.ofBijective σ hσ)

theorem colourings_unit_eq : colourings (fun _ : Fin n => 1) =
    (univ : Finset (Equiv.Perm (Fin n))).map
      ⟨fun p : Equiv.Perm (Fin n) => ⇑p, DFunLike.coe_injective⟩ := by
  ext σ
  rw [cor_count_one_iff, Finset.mem_map]
  constructor
  · intro h
    exact ⟨Equiv.ofBijective σ h, Finset.mem_univ _, rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact p.bijective

theorem card_colourings_unit :
    (colourings (n := n) (fun _ : Fin n => 1)).card = n.factorial := by
  rw [colourings_unit_eq, Finset.card_map, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

theorem sum_fieldLaw_unit_mul (h : (Fin n → Fin n) → ℝ) :
    ∑ σ, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ * h σ =
      ∑ p : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * h p := by
  simp only [fieldLaw_unit_eq, ite_mul, zero_mul]
  rw [card_colourings_unit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    colourings_unit_eq, Finset.sum_map]
  rfl

theorem ent_unit (F : (Fin n → Fin n) → ℝ) :
    ent (fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ))) F =
      ent (fun _ : Equiv.Perm (Fin n) => (n.factorial : ℝ)⁻¹) fun p => F p := by
  unfold ent
  rw [sum_fieldLaw_unit_mul, sum_fieldLaw_unit_mul]

theorem form_unit (w : Matrix (Fin n) (Fin n) ℝ) (F : (Fin n → Fin n) → ℝ) :
    fieldDirichletForm (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) w F =
      permDirichletForm w fun p => F p := by
  unfold fieldDirichletForm permDirichletForm
  simp only [mul_one, div_one, sum_fieldLaw_unit_mul, Equiv.Perm.coe_mul]

theorem cor_interchange_perm (w : Matrix (Fin n) (Fin n) ℝ) :
    interchangeConstant w =
      logSobolevConstant (fun _ : Equiv.Perm (Fin n) => (n.factorial : ℝ)⁻¹)
        (permDirichletForm w) := by
  classical
  unfold interchangeConstant exchangeConstant logSobolevConstant
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun p => f p, lt_of_lt_of_eq hf (ent_unit _), ?_⟩
    dsimp only
    rw [form_unit, ent_unit]
  · rintro ⟨F, hF, rfl⟩
    let f : (Fin n → Fin n) → ℝ := fun σ =>
      if h : Function.Bijective σ then F (Equiv.ofBijective σ h) else 0
    have hf1 : ∀ p : Equiv.Perm (Fin n), f p = F p := fun p => by
      show (if h : Function.Bijective ⇑p then F (Equiv.ofBijective _ h) else 0) = F p
      rw [dite_eq_left p.bijective]
      exact congrArg F (Equiv.ext fun _ => rfl)
    have e1 : (fun p : Equiv.Perm (Fin n) => f p) = F := funext hf1
    have e2 : (fun p : Equiv.Perm (Fin n) => f p ^ 2) = fun p => F p ^ 2 :=
      funext fun p => by rw [hf1]
    refine ⟨f, ?_, ?_⟩
    · show 0 < ent _ fun σ => f σ ^ 2
      rw [ent_unit, e2]
      exact hF
    · dsimp only
      rw [form_unit, ent_unit, e1, e2]

theorem perm_two_cases (p : Equiv.Perm (Fin 2)) : p = 1 ∨ p = Equiv.swap 0 1 := by
  have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have h01 : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  rcases key (p 0) with h0 | h0 <;> rcases key (p 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · left
    refine Equiv.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [h0, Equiv.Perm.coe_one, id_eq]
    · rw [h1, Equiv.Perm.coe_one, id_eq]
  · right
    refine Equiv.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [h0, Equiv.swap_apply_left]
    · rw [h1, Equiv.swap_apply_right]
  · exact absurd (h0.trans h1.symm) h01

theorem sum_perm_two (h : Equiv.Perm (Fin 2) → ℝ) :
    ∑ p, h p = h 1 + h (Equiv.swap 0 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun e => by
    have h0 := congrArg (fun q : Equiv.Perm (Fin 2) => q 0) e
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at h0
    exact absurd h0 (by decide)
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_two_cases p
  rw [huniv, Finset.sum_pair hne]

theorem ent_perm_two (F : Equiv.Perm (Fin 2) → ℝ) (g : Fin 2 → ℝ) (h0 : g 0 = F 1)
    (h1 : g 1 = F (Equiv.swap 0 1)) :
    ent (fun _ : Equiv.Perm (Fin 2) => ((Nat.factorial 2 : ℕ) : ℝ)⁻¹) F =
      ent (fun _ : Fin 2 => ((2 : ℕ) : ℝ)⁻¹) g := by
  unfold ent
  simp only [sum_perm_two, Fin.sum_univ_two, h0, h1, Nat.factorial_two]

theorem form_perm_two (w : Matrix (Fin 2) (Fin 2) ℝ) (F : Equiv.Perm (Fin 2) → ℝ)
    (g : Fin 2 → ℝ) (h0 : g 0 = F 1) (h1 : g 1 = F (Equiv.swap 0 1)) :
    permDirichletForm w F = edgeEnergy w g / ((2 : ℕ) : ℝ) := by
  have c01 : (0 : Fin 2) < 1 := by decide
  have c10 : ¬ (1 : Fin 2) < 0 := by decide
  have c00 : ¬ (0 : Fin 2) < 0 := lt_irrefl _
  have c11 : ¬ (1 : Fin 2) < 1 := lt_irrefl _
  unfold permDirichletForm edgeEnergy
  simp only [Fin.sum_univ_two, sum_perm_two, h0, h1, Nat.factorial_two, ite_eq_left c01,
    ite_eq_right c10, ite_eq_right c00, ite_eq_right c11, one_mul, Equiv.swap_mul_self]
  push_cast
  ring

theorem cor_two_sites (w : Matrix (Fin 2) (Fin 2) ℝ) :
    interchangeConstant w = oneParticleConstant w := by
  rw [cor_interchange_perm]
  unfold oneParticleConstant logSobolevConstant
  congr 1
  ext r
  constructor
  · rintro ⟨F, hF, rfl⟩
    let g : Fin 2 → ℝ := ![F 1, F (Equiv.swap 0 1)]
    have h0 : g 0 = F 1 := rfl
    have h1 : g 1 = F (Equiv.swap 0 1) := rfl
    have e := ent_perm_two (fun p => F p ^ 2) (fun x => g x ^ 2)
      (show g 0 ^ 2 = F 1 ^ 2 by rw [h0]) (show g 1 ^ 2 = F (Equiv.swap 0 1) ^ 2 by rw [h1])
    refine ⟨g, ?_, ?_⟩
    · show 0 < ent _ fun x => g x ^ 2
      rw [← e]
      exact hF
    · dsimp only
      rw [form_perm_two w F g h0 h1, e]
  · rintro ⟨g, hg, rfl⟩
    let F : Equiv.Perm (Fin 2) → ℝ := fun p => g (p 0)
    have h0 : g 0 = F 1 := rfl
    have h1 : g 1 = F (Equiv.swap 0 1) := by
      show g 1 = g (Equiv.swap 0 1 0)
      rw [Equiv.swap_apply_left]
    have e := ent_perm_two (fun p => F p ^ 2) (fun x => g x ^ 2)
      (show g 0 ^ 2 = F 1 ^ 2 by rw [h0]) (show g 1 ^ 2 = F (Equiv.swap 0 1) ^ 2 by rw [h1])
    refine ⟨F, ?_, ?_⟩
    · show 0 < ent _ fun p => F p ^ 2
      rw [e]
      exact hg
    · dsimp only
      rw [form_perm_two w F g h0 h1, e]

end

end P0053
