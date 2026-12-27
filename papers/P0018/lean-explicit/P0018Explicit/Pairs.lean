module

public import B0133.Main

@[expose] public section

namespace P0018Explicit

open Finset B0057 B0057.Statements B0057.AffineInvariantFamily B0133
open scoped BigOperators Classical ComplexConjugate

section

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]
  (R : B0057.AffineInvariantFamily q E)

theorem sq_sum_abs_le_card_mul {M n s : ℕ} (V : R.carrier n) (h : Fin M → Fin n → ZMod q) :
    (∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : _ → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π|) ^ 2 ≤
      (Fintype.card (CubeParameter (R.filtration M) s) : ℝ) *
        ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, (patternLaw h (V : _ → E) π -
          R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2 := by
  set ρ := restriction h (V : (Fin n → ZMod q) → E) 0 with hρ
  set Sg := (univ : Finset (CubeParameter (R.filtration M) s)).image (R.cubePattern ρ)
    with hSg
  have hzero : ∀ π, π ∉ Sg → patternLaw h (V : _ → E) π - R.cubeLaw ρ π = 0 := by
    intro π hπ
    have h1 : patternLaw h (V : _ → E) π = 0 := by
      refine Finset.expect_eq_zero fun c _ => ite_eq_right_iff.2 fun hc => ?_
      exfalso
      apply hπ
      rw [← hc, pattern_eq_cubePattern]
      exact mem_image_of_mem _ (mem_univ _)
    have h2 : R.cubeLaw ρ π = 0 := by
      refine Finset.expect_eq_zero fun κ _ => ite_eq_right_iff.2 fun hκ => ?_
      exfalso
      apply hπ
      rw [← hκ]
      exact mem_image_of_mem _ (mem_univ _)
    rw [h1, h2, sub_zero]
  have hDS : ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      |patternLaw h (V : _ → E) π - R.cubeLaw ρ π| =
      ∑ π ∈ Sg, |patternLaw h (V : _ → E) π - R.cubeLaw ρ π| :=
    (sum_subset (subset_univ Sg) fun π _ hπ => by rw [hzero π hπ, abs_zero]).symm
  have hZS : ∑ π ∈ Sg, (patternLaw h (V : _ → E) π - R.cubeLaw ρ π) ^ 2 ≤
      ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        (patternLaw h (V : _ → E) π - R.cubeLaw ρ π) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ Sg) fun _ _ _ => sq_nonneg _
  have hcard : (Sg.card : ℝ) ≤ Fintype.card (CubeParameter (R.filtration M) s) := by
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Sg)
    (f := fun π => |patternLaw h (V : _ → E) π - R.cubeLaw ρ π|)
  simp only [sq_abs] at hcs
  rw [hDS]
  calc _ ≤ Sg.card * ∑ π ∈ Sg, (patternLaw h (V : _ → E) π - R.cubeLaw ρ π) ^ 2 := hcs
    _ ≤ _ := mul_le_mul hcard hZS (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem card_pair_filter_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
        τ < ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw Vh.2 (Vh.1 : _ → E) π -
          R.cubeLaw (restriction Vh.2 (Vh.1 : (Fin n → ZMod q) → E) 0) π|).card : ℝ) ≤
      2 * (Fintype.card (CubeParameter (R.filtration M) s) : ℝ) *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2 *
        (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  set L : ℝ := (Fintype.card (CubeParameter (R.filtration M) s) : ℝ) with hL
  set r := M + (s + 1 + (s + 1)) with hr
  set β : ℝ := (r : ℕ) * (p : ℝ) ^ r / p ^ n with hβ
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set Z : R.carrier n → (Fin M → Fin n → ZMod q) → ℝ := fun V h =>
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
    (patternLaw h (V : _ → E) π - R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2
    with hZ
  have hB : 𝔼 h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
      𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) ≤ β := by
    have e1 : ∀ h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
        𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) =
        𝔼 u : Fin (s + 1 + (s + 1)) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1) := fun h =>
      expect_append_eq (fun u => if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1)
    simp only [e1]
    rw [expect_append_eq (fun u => if HasLeftInverse u then (0 : ℝ) else 1)]
    exact expect_not_hasLeftInverse_le hq he
  have hC : 𝔼 V, 𝔼 h, Z V h ≤ 2 * β := by
    rw [Finset.expect_comm]
    calc 𝔼 h, 𝔼 V, Z V h ≤ 𝔼 h : Fin M → Fin n → ZMod q, 2 *
          𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
            (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) :=
          Finset.expect_le_expect fun h _ => expect_sum_sq_le R h
      _ ≤ 2 * β := by
          rw [← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hcV0 : (0 : ℝ) < Fintype.card (R.carrier n) := by exact_mod_cast Fintype.card_pos
  have hcG0 : (0 : ℝ) < Fintype.card (Fin M → Fin n → ZMod q) := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ V, ∑ h, Z V h ≤ 2 * β *
      (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
    have e1 : ∀ V, 𝔼 h, Z V h =
        (∑ h, Z V h) / (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) :=
      fun V => Fintype.expect_eq_sum_div_card _
    rw [Fintype.expect_eq_sum_div_card] at hC
    simp only [e1] at hC
    rw [← Finset.sum_div, div_div, div_le_iff₀ (mul_pos hcG0 hcV0)] at hC
    linarith
  have hZ0 : ∀ V h, 0 ≤ Z V h := fun V h => sum_nonneg fun π _ => sq_nonneg _
  have hbad : τ ^ 2 * ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
        τ < ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw Vh.2 (Vh.1 : _ → E) π -
          R.cubeLaw (restriction Vh.2 (Vh.1 : (Fin n → ZMod q) → E) 0) π|).card : ℝ) ≤
      L * (2 * β *
        (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q))) := by
    rw [mul_comm (τ ^ 2), ← nsmul_eq_mul, ← sum_const]
    calc _ ≤ ∑ Vh ∈ univ.filter (fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
          τ < ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw Vh.2 (Vh.1 : _ → E) π -
            R.cubeLaw (restriction Vh.2 (Vh.1 : (Fin n → ZMod q) → E) 0) π|),
          L * Z Vh.1 Vh.2 := by
          refine sum_le_sum fun Vh hVh => ?_
          have h1 := (mem_filter.1 hVh).2
          have h2 := sq_sum_abs_le_card_mul R (s := s) Vh.1 Vh.2
          exact (pow_le_pow_left₀ hτ.le h1.le 2).trans h2
      _ ≤ ∑ Vh : R.carrier n × (Fin M → Fin n → ZMod q), L * Z Vh.1 Vh.2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun Vh _ _ => mul_nonneg hL0 (hZ0 Vh.1 Vh.2))
      _ = L * ∑ V, ∑ h, Z V h := by rw [← mul_sum, Fintype.sum_prod_type]
      _ ≤ L * (2 * β *
          (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q))) :=
          mul_le_mul_of_nonneg_left hsum hL0
  have hτ2 : 0 < τ ^ 2 := by positivity
  rw [show ∀ X : ℝ, 2 * L * β / τ ^ 2 * X = L * (2 * β * X) / τ ^ 2 from
    fun X => by ring, le_div_iff₀ hτ2]
  linarith

end

theorem card_pair_not_approx_le {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (M : ℕ) (η : ℝ) (n : ℕ)
    (hT : 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n) :
    ((univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
          ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ,
            ‖𝔼 x, (AddCircle.toCircle
                (phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ) *
              conj (AddCircle.toCircle (P x) : ℂ)‖ ≤
            (2 + cubeCorrelationConstant p k * 2 ^ (k + 2)) *
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => (AddCircle.toCircle (phase p
                ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • Vh.2 i))) : ℂ))‖ +
            1 / (2 * ((M : ℝ) + 1))).card : ℝ) ≤
      η * (Fintype.card (A.family.carrier n) * (q : ℝ) ^ (n * M)) := by
  set C := cubeCorrelationConstant p k with hCdef
  have hC0 : 0 ≤ C := cubeCorrelationConstant_nonneg p k
  have hC : CubeCorrelationBound p k a b C :=
    cubeCorrelationBound_cubeCorrelationConstant p k a b hk ha hb hab hba
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / (2 * (1 + 2 * C) * (M + 1)) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hτC : τ * (1 + 2 * C) = 1 / (2 * ((M : ℝ) + 1)) := by
    rw [hτdef, div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hsub : (univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
          ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ,
            ‖𝔼 x, (AddCircle.toCircle
                (phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ) *
              conj (AddCircle.toCircle (P x) : ℂ)‖ ≤
            (2 + C * 2 ^ (k + 2)) *
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => (AddCircle.toCircle (phase p
                ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • Vh.2 i))) : ℂ))‖ +
            1 / (2 * ((M : ℝ) + 1))) ⊆
      (univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        τ < ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
          |patternLaw Vh.2 (Vh.1 : _ → ResidueTriple p) π -
            A.family.cubeLaw
              (restriction Vh.2 (Vh.1 : (Fin n → ZMod q) → ResidueTriple p) 0) π|) := by
    intro Vh hVh
    refine mem_filter.2 ⟨mem_univ _, lt_of_not_ge fun hle => (mem_filter.1 hVh).2 ?_⟩
    intro P hP F
    have hkey := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC Vh.1 Vh.2 hle P hP F
    linarith
  have hcount := card_pair_filter_le A.family hq he M n (k + 1) hτ
  have hcard : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [pow_mul]
  rw [hcard] at hcount
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hLR : (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) ≤
      (p : ℝ) ^ (5 * cubeParameterExponent k M) := by
    exact_mod_cast card_cubeParameter_le_cubeParameterExponent A M
  have hτ2 : 1 / τ ^ 2 = 4 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 := by
    rw [hτdef]
    field_simp
    ring
  have hr : ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) = ((M + 2 * k + 4 : ℕ) : ℝ) := by
    congr 1
    ring
  have hpow : (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) *
      (p : ℝ) ^ (5 * cubeParameterExponent k M) =
      (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by
    rw [← pow_add]
    congr 1
    ring
  have key : 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
      (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
        (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2 ≤ η := by
    calc 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
          (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
            (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2
        = 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
          (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
            (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by ring
      _ ≤ 2 * (p : ℝ) ^ (5 * cubeParameterExponent k M) *
          (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
            (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by
        gcongr
      _ = 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) / p ^ n := by
        rw [hτ2, ← hpow, hr]
        ring
      _ ≤ η := by
        rw [div_le_iff₀ hpn]
        exact hT
  have hX : (0 : ℝ) ≤ Fintype.card (A.family.carrier n) * (q : ℝ) ^ (n * M) := by positivity
  calc _ ≤ _ := Nat.cast_le.2 (card_le_card hsub)
    _ ≤ _ := hcount
    _ ≤ η * (Fintype.card (A.family.carrier n) * (q : ℝ) ^ (n * M)) :=
        mul_le_mul_of_nonneg_right key hX

end P0018Explicit
