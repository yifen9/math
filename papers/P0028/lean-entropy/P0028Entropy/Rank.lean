module

public import P0028Entropy.Metric
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0028Entropy

open MeasureTheory Finset Real ProbabilityTheory Matrix B0116

noncomputable section

section Uniform

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Nonempty Ω] in
theorem measureReal_uniformOn_preimage {α : Type*} [DecidableEq α] (g : Ω → α) (k : α) :
    (uniformOn (Set.univ : Set Ω)).real (g ⁻¹' {k}) =
      #(univ.filter fun ω => g ω = k) / Fintype.card Ω := by
  have e : g ⁻¹' {k} = ↑(univ.filter fun ω => g ω = k) := by
    ext ω
    simp
  rw [measureReal_def, e, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem tsum_negMulLog_uniformOn {β : Type*} [DecidableEq β] (g : Ω → β) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ ω₀, #(univ.filter fun ω => g ω = g ω₀) = m) :
    ∑' k, negMulLog ((uniformOn (Set.univ : Set Ω)).real (g ⁻¹' {k})) =
      Real.log ((Fintype.card Ω : ℝ) / m) := by
  have hzero : ∀ k ∉ univ.image g,
      negMulLog ((uniformOn (Set.univ : Set Ω)).real (g ⁻¹' {k})) = 0 := by
    intro k hk
    have he : g ⁻¹' {k} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk (mem_image.2 ⟨ω, mem_univ _, h⟩)
    rw [he, measureReal_empty, negMulLog_zero]
  rw [tsum_eq_sum hzero]
  have hval : ∀ k ∈ univ.image g,
      negMulLog ((uniformOn (Set.univ : Set Ω)).real (g ⁻¹' {k})) =
        negMulLog ((m : ℝ) / Fintype.card Ω) := by
    intro k hk
    obtain ⟨ω₀, -, rfl⟩ := mem_image.1 hk
    rw [measureReal_uniformOn_preimage, hm ω₀]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  have hcard : Fintype.card Ω = #(univ.image g) * m := by
    rw [← card_univ, card_eq_sum_card_image g univ]
    exact sum_const_nat fun k hk => by
      obtain ⟨ω₀, -, rfl⟩ := mem_image.1 hk
      exact hm ω₀
  have hI : (#(univ.image g) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 (univ_nonempty.image g)).ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hN : (Fintype.card Ω : ℝ) = #(univ.image g) * m := by exact_mod_cast hcard
  rw [hN, div_mul_cancel_right₀ hm', mul_div_cancel_right₀ _ hm', Real.negMulLog,
    Real.log_inv, neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]

end Uniform

theorem log_div_log_two {N m k : ℕ} (hm : 0 < m) (h : N = 2 ^ k * m) :
    Real.log ((N : ℝ) / m) / Real.log 2 = k := by
  rw [h]
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0), Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

section Rank

variable {n : ℕ}

def rankLabel (e : (Fin n → ZMod 2) → ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℕ :=
  fun ω => e (ω.2 + A *ᵥ ω.1)

theorem card_fiber_affine (A : Matrix (Fin n) (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) :
    #(univ.filter fun ω : (Fin n → ZMod 2) × (Fin n → ZMod 2) => ω.2 + A *ᵥ ω.1 = c) =
      Fintype.card (Fin n → ZMod 2) := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ω => ω.1.1
      invFun := fun x => ⟨(x, c - A *ᵥ x), sub_add_cancel c (A *ᵥ x)⟩
      left_inv := fun ω => Subtype.ext (Prod.ext rfl (eq_sub_of_add_eq ω.2).symm)
      right_inv := fun _ => rfl }

theorem card_fiber_pair (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (x₀ y₀ : Fin n → ZMod 2) :
    #(univ.filter fun ω : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        ω.2 + A *ᵥ ω.1 = y₀ + A *ᵥ x₀ ∧ ω.2 + B *ᵥ ω.1 = y₀ + B *ᵥ x₀) =
      Fintype.card {z : Fin n → ZMod 2 // (A - B) *ᵥ z = 0} := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ω => ⟨ω.1.1 - x₀, by
        obtain ⟨h1, h2⟩ := ω.2
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
        linear_combination h1 - h2⟩
      invFun := fun z => ⟨(x₀ + z.1, y₀ + A *ᵥ x₀ - A *ᵥ (x₀ + z.1)), by
        have hz := z.2
        rw [Matrix.sub_mulVec] at hz
        refine ⟨sub_add_cancel _ _, ?_⟩
        simp only [Matrix.mulVec_add]
        linear_combination -hz⟩
      left_inv := fun ω => Subtype.ext (Prod.ext (add_sub_cancel x₀ ω.1.1) (by
        show y₀ + A *ᵥ x₀ - A *ᵥ (x₀ + (ω.1.1 - x₀)) = ω.1.2
        rw [add_sub_cancel]
        exact (eq_sub_of_add_eq ω.2.1).symm))
      right_inv := fun z => Subtype.ext (add_sub_cancel_left x₀ z.1) }

theorem card_ker_mul_pow_rank (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Fintype.card {z : Fin n → ZMod 2 // M *ᵥ z = 0} * 2 ^ M.rank = 2 ^ n := by
  classical
  have h1 : Fintype.card {z : Fin n → ZMod 2 // M *ᵥ z = 0} =
      Fintype.card (LinearMap.ker M.mulVecLin) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun z => by simp [LinearMap.mem_ker])
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
  have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp only [Module.finrank_fin_fun] at h3
  rw [h1, h2, ZMod.card, Matrix.rank, ← pow_add, add_comm, h3]

theorem fintype_card_pair : Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) =
    2 ^ n * 2 ^ n := by
  simp [Fintype.card_prod, ZMod.card]

theorem entropy_rankLabel {e : (Fin n → ZMod 2) → ℕ} (he : Function.Injective e)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    entropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
      (rankLabel e A) = n := by
  have hm : ∀ ω₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      #(univ.filter fun ω => rankLabel e A ω = rankLabel e A ω₀) = 2 ^ n := by
    intro ω₀
    have hf : (univ.filter fun ω => rankLabel e A ω = rankLabel e A ω₀) =
        univ.filter fun ω : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          ω.2 + A *ᵥ ω.1 = ω₀.2 + A *ᵥ ω₀.1 :=
      filter_congr fun ω _ => by simp only [rankLabel, he.eq_iff]
    rw [hf, card_fiber_affine]
    simp [ZMod.card]
  rw [entropy_eq_tsum, tsum_negMulLog_uniformOn (rankLabel e A) (by positivity) hm]
  exact log_div_log_two (by positivity) fintype_card_pair

theorem jointEntropy_rankLabel {e : (Fin n → ZMod 2) → ℕ} (he : Function.Injective e)
    (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    jointEntropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
      (rankLabel e A) (rankLabel e B) = n + (A - B).rank := by
  have hk := card_ker_mul_pow_rank (A - B)
  have hpos : 0 < Fintype.card {z : Fin n → ZMod 2 // (A - B) *ᵥ z = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, Matrix.mulVec_zero _⟩⟩
  have hm : ∀ ω₀ : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      #(univ.filter fun ω => (rankLabel e A ω, rankLabel e B ω) =
        (rankLabel e A ω₀, rankLabel e B ω₀)) =
        Fintype.card {z : Fin n → ZMod 2 // (A - B) *ᵥ z = 0} := by
    intro ω₀
    have hf : (univ.filter fun ω => (rankLabel e A ω, rankLabel e B ω) =
        (rankLabel e A ω₀, rankLabel e B ω₀)) =
        univ.filter fun ω : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          ω.2 + A *ᵥ ω.1 = ω₀.2 + A *ᵥ ω₀.1 ∧ ω.2 + B *ᵥ ω.1 = ω₀.2 + B *ᵥ ω₀.1 :=
      filter_congr fun ω _ => by simp only [rankLabel, Prod.mk.injEq, he.eq_iff]
    rw [hf, card_fiber_pair]
  rw [jointEntropy_eq_tsum, tsum_negMulLog_uniformOn
    (fun ω => (rankLabel e A ω, rankLabel e B ω)) hpos hm]
  have hN : Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) =
      2 ^ (n + (A - B).rank) * Fintype.card {z : Fin n → ZMod 2 // (A - B) *ᵥ z = 0} := by
    rw [fintype_card_pair, pow_add, mul_assoc, mul_comm (2 ^ (A - B).rank), hk]
  rw [log_div_log_two hpos hN, Nat.cast_add]

theorem cor_rank_entropy {e : (Fin n → ZMod 2) → ℕ} (he : Function.Injective e)
    (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    entropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
        (rankLabel e A) = n ∧
      jointEntropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
        (rankLabel e A) (rankLabel e B) = n + (A - B).rank ∧
      jointEntropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
          (rankLabel e A) (rankLabel e B) -
        entropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
          (rankLabel e B) = (A - B).rank ∧
      jointEntropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
          (rankLabel e A) (rankLabel e B) -
        entropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
          (rankLabel e A) = (A - B).rank ∧
      maxCondEntropy (uniformOn (Set.univ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
        (rankLabel e A) (rankLabel e B) = (A - B).rank := by
  have h1 := entropy_rankLabel he A
  have h2 := entropy_rankLabel he B
  have h3 := jointEntropy_rankLabel he A B
  refine ⟨h1, h3, by rw [h3, h2]; ring, by rw [h3, h1]; ring, ?_⟩
  unfold maxCondEntropy
  rw [h3, h1, h2, min_self]
  ring

theorem cor_rank_isometry (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ P : Matrix (Fin n) (Fin n) (ZMod 2) → Ω → ℕ,
        (∀ A, Measurable (P A) ∧ FiniteEntropy μ (P A)) ∧
          ∀ A B, maxCondEntropy μ (P A) (P B) = (A - B).rank := by
  have hinj : Function.Injective fun v : Fin n → ZMod 2 => (Fintype.equivFin _ v : ℕ) :=
    fun v w h => (Fintype.equivFin _).injective (Fin.val_injective h)
  exact ⟨(Fin n → ZMod 2) × (Fin n → ZMod 2), inferInstance, uniformOn Set.univ, inferInstance,
    rankLabel fun v => (Fintype.equivFin _ v : ℕ),
    fun A => ⟨measurable_of_finite _, finiteEntropy_of_finite_range _ (Set.finite_range _)⟩,
    fun A B => (cor_rank_entropy hinj A B).2.2.2.2⟩

end Rank

end

end P0028Entropy
