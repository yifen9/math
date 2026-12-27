module

public import P0018Explicit.Dimension
public import P0018Explicit.Pairs

@[expose] public section

namespace P0018Explicit

open Finset B0057 B0057.Statements B0133
open scoped BigOperators ComplexConjugate Classical

noncomputable def residueCircle (q : ℕ) (r : ZMod q) : UnitAddCircle :=
  ((r.val : ℝ) / (q : ℝ) : ℝ)

def secondDigitModP (p : ℕ) (r : ZMod (p ^ 2)) : ZMod p :=
  ((r.val / p : ℕ) : ZMod p)

noncomputable def tripleFunction {V : Type*} (p : ℕ)
    (T : (V → ZMod (p ^ 2)) × (V → ZMod p) × (V → ZMod (p ^ 2))) (x : V) : ℂ :=
  (AddCircle.toCircle (residueCircle (p ^ 2) (T.2.2 x) +
    residueCircle p (secondDigitModP p (T.1 x) * T.2.1 x)) : ℂ)

def translateTable {q n M : ℕ} (f : (Fin n → ZMod q) → ℂ) (h : Fin M → Fin n → ZMod q)
    (x : Fin n → ZMod q) : (Fin M → ZMod q) → ℂ :=
  fun a => f (x + ∑ i, a i • h i)

def TranslateApproximation {q n M : ℕ} [NeZero q] (k : ℕ) (C ε : ℝ)
    (f : (Fin n → ZMod q) → ℂ) (h : Fin M → Fin n → ZMod q) : Prop :=
  ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
    ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ,
      ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤
        C * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (translateTable f h x)‖ + ε

noncomputable def primeFieldTriples (p k n : ℕ) [Fact p.Prime] :
    Finset (((Fin n → ZMod p) → ZMod (p ^ 2)) × ((Fin n → ZMod p) → ZMod p) ×
      ((Fin n → ZMod p) → ZMod (p ^ 2))) :=
  univ.filter fun T =>
    IsNonclassicalPoly (p + 1) (fun x => residueCircle (p ^ 2) (T.1 x)) ∧
    T.2.1 ∈ AddSubgroup.closure {g | ∃ e ≤ k - p - 1,
      ∃ A : Fin e → ((Fin n → ZMod p) →+ ZMod p), ∃ c : Fin e → ZMod p,
        g = fun x => ∏ l, (A l x + c l)} ∧
    IsNonclassicalPoly k (fun x => residueCircle (p ^ 2) (T.2.2 x))

noncomputable def primeSquareTriples (p k n : ℕ) [Fact p.Prime] :
    Finset (((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2)) × ((Fin n → ZMod (p ^ 2)) → ZMod p) ×
      ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2))) :=
  univ.filter fun T =>
    IsNonclassicalPoly 1 T.1 ∧
    (∃ ℓ : (Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2), IsNonclassicalPoly (k - 1) ℓ ∧
      ∀ x, ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (ℓ x) = T.2.1 x) ∧
    IsNonclassicalPoly k T.2.2

def tripleEquiv (X Z₁ Z₂ Z₃ : Type*) :
    (X → Z₁ × Z₂ × Z₃) ≃ (X → Z₁) × (X → Z₂) × (X → Z₃) where
  toFun V := (fun x => (V x).1, fun x => (V x).2.1, fun x => (V x).2.2)
  invFun T x := (T.1 x, T.2.1 x, T.2.2 x)
  left_inv _ := rfl
  right_inv _ := rfl

section Triples

variable {X Z₁ Z₂ Z₃ H : Type*} [AddCommGroup Z₁] [AddCommGroup Z₂] [AddCommGroup Z₃]
  [Fintype H] (K : AddSubgroup (X → Z₁ × Z₂ × Z₃)) [Fintype K]
  (S : Finset ((X → Z₁) × (X → Z₂) × (X → Z₃)))

theorem card_eq_card_of_mem_iff (hS : ∀ T, T ∈ S ↔ (tripleEquiv X Z₁ Z₂ Z₃).symm T ∈ K) :
    S.card = Fintype.card K := by
  rw [← card_univ]
  exact card_bij' (fun T hT => ⟨(tripleEquiv X Z₁ Z₂ Z₃).symm T, (hS T).1 hT⟩)
    (fun V _ => tripleEquiv X Z₁ Z₂ Z₃ V) (fun _ _ => mem_univ _)
    (fun V _ => (hS _).2 V.2) (fun _ _ => rfl) (fun _ _ => rfl)

theorem card_filter_eq_card_filter_of_mem_iff
    (hS : ∀ T, T ∈ S ↔ (tripleEquiv X Z₁ Z₂ Z₃).symm T ∈ K)
    (Ψ : ((X → Z₁) × (X → Z₂) × (X → Z₃)) × H → Prop) [DecidablePred Ψ]
    (Φ : K × H → Prop) [DecidablePred Φ]
    (hΨ : ∀ (V : K) (h : H), Ψ (tripleEquiv X Z₁ Z₂ Z₃ V, h) ↔ Φ (V, h)) :
    ((S ×ˢ (univ : Finset H)).filter Ψ).card = (univ.filter Φ).card := by
  refine card_bij' (fun Th hTh => (⟨(tripleEquiv X Z₁ Z₂ Z₃).symm Th.1,
      (hS Th.1).1 (mem_product.1 (mem_filter.1 hTh).1).1⟩, Th.2))
    (fun Vh _ => (tripleEquiv X Z₁ Z₂ Z₃ Vh.1, Vh.2)) (fun Th hTh => ?_) (fun Vh hVh => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · refine mem_filter.2 ⟨mem_univ _, (hΨ _ _).1 ?_⟩
    exact (mem_filter.1 hTh).2
  · refine mem_filter.2 ⟨mem_product.2 ⟨(hS _).2 Vh.1.2, mem_univ _⟩, (hΨ _ _).2 ?_⟩
    exact (mem_filter.1 hVh).2

end Triples

theorem isNonclassicalPoly_comp_iff {V G G' : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup G'] {d : ℕ} {P : V → G} (φ : G →+ G') (hφ : Function.Injective φ) :
    IsNonclassicalPoly d (fun x => φ (P x)) ↔ IsNonclassicalPoly d P := by
  refine ⟨fun h k x => hφ ?_, fun h => h.comp_hom φ⟩
  rw [map_zero, ← h k x, cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom]

theorem toCircle_injective {p : ℕ} [NeZero p] : Function.Injective (toCircle p) :=
  (injective_iff_map_eq_zero (toCircleHom p)).2 fun _ ha => eq_zero_of_toCircle_eq_zero p ha

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_primeFieldTriples_iff (k n : ℕ)
    (T : ((Fin n → ZMod p) → ZMod (p ^ 2)) × ((Fin n → ZMod p) → ZMod p) ×
      ((Fin n → ZMod p) → ZMod (p ^ 2))) :
    T ∈ primeFieldTriples p k n ↔
      (tripleEquiv _ _ _ _).symm T ∈ (PrimeField.polynomialFamily p k).carrier n := by
  have h2 : 2 + (p - 1) = p + 1 := by
    have := hp.out.one_lt
    omega
  rw [primeFieldTriples, mem_filter]
  constructor
  · rintro ⟨-, h1, hY, hW⟩
    refine PrimeField.mem_polynomialFamily.2 ⟨?_, hY, hW⟩
    show IsNonclassicalPoly (2 + (p - 1)) (fun x => toCircleHom (p ^ 2) (T.1 x))
    rw [h2]
    exact h1
  · intro hT
    obtain ⟨h1, hY, hW⟩ := PrimeField.mem_polynomialFamily.1 hT
    have h1' : IsNonclassicalPoly (2 + (p - 1)) (fun x => toCircleHom (p ^ 2) (T.1 x)) := h1
    rw [h2] at h1'
    exact ⟨mem_univ _, h1', hY, hW⟩

theorem mem_primeSquareTriples_iff (k n : ℕ)
    (T : ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2)) × ((Fin n → ZMod (p ^ 2)) → ZMod p) ×
      ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2))) :
    T ∈ primeSquareTriples p k n ↔
      (tripleEquiv _ _ _ _).symm T ∈ (PrimeSquare.family p k).carrier n := by
  rw [primeSquareTriples, mem_filter]
  constructor
  · rintro ⟨-, h1, hY, hW⟩
    refine (mem_tripleFamily).2 ⟨?_, hY, ?_⟩
    · show IsNonclassicalPoly 1 (fun x => toCircleHom (p ^ 2) (T.1 x))
      exact (isNonclassicalPoly_comp_iff _ toCircle_injective).2 h1
    · show IsNonclassicalPoly k (fun x => toCircleHom (p ^ 2) (T.2.2 x))
      exact (isNonclassicalPoly_comp_iff _ toCircle_injective).2 hW
  · intro hT
    obtain ⟨h1, hY, hW⟩ := (mem_tripleFamily).1 hT
    have h1' : IsNonclassicalPoly 1 (fun x => toCircleHom (p ^ 2) (T.1 x)) := h1
    have hW' : IsNonclassicalPoly k (fun x => toCircleHom (p ^ 2) (T.2.2 x)) := hW
    exact ⟨mem_univ _, (isNonclassicalPoly_comp_iff _ toCircle_injective).1 h1', hY,
      (isNonclassicalPoly_comp_iff _ toCircle_injective).1 hW'⟩

theorem card_fun_fun (M n q : ℕ) [NeZero q] :
    (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [pow_mul]

theorem card_fun_fun_sq (M n : ℕ) :
    (Fintype.card (Fin M → Fin n → ZMod (p ^ 2)) : ℝ) = (p : ℝ) ^ (2 * n * M) := by
  rw [card_fun_fun, Nat.cast_pow, ← pow_mul, mul_assoc]

end Prime

theorem card_not_translateApproximation_le {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (γ : ℕ) (hγ : (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ) (M n : ℕ) :
    ((univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ TranslateApproximation k (2 + cubeCorrelationConstant p k * 2 ^ (k + 2))
          ((p : ℝ) ^ (-(n : ℝ) / 4))
          (fun x => (AddCircle.toCircle (phase p
            ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) ≤
      (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) *
        (p : ℝ) ^ (-(n : ℝ) / 2) *
        (Fintype.card (A.family.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  have hthr := threshold_pow p k hk (cubeCorrelationConstant p k) γ hγ M
  set C := cubeCorrelationConstant p k with hCdef
  have hC0 : 0 ≤ C := cubeCorrelationConstant_nonneg p k
  have hC : CubeCorrelationBound p k a b C :=
    cubeCorrelationBound_cubeCorrelationConstant p k a b (by omega) ha hb hab hba
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1C : 0 < 1 + 2 * C := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (p : ℝ) ^ ((n : ℝ) / 4) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hp0 _
  have hu4 : u ^ 4 = (p : ℝ) ^ n := by
    rw [hu, ← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 4)) 4, ← Real.rpow_mul hp0.le,
      ← Real.rpow_natCast (p : ℝ) n]
    congr 1
    push_cast
    ring
  have hneg4 : (p : ℝ) ^ (-(n : ℝ) / 4) = u⁻¹ := by
    rw [hu, ← Real.rpow_neg hp0.le]
    congr 1
    ring
  have hneg2 : (p : ℝ) ^ (-(n : ℝ) / 2) = (u ^ 2)⁻¹ := by
    rw [hu, ← Real.rpow_natCast ((p : ℝ) ^ ((n : ℝ) / 4)) 2, ← Real.rpow_mul hp0.le,
      ← Real.rpow_neg hp0.le]
    congr 1
    push_cast
    ring
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = u⁻¹ / (1 + 2 * C) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; exact div_pos (inv_pos.2 hu0) h1C
  have hτC : τ * (1 + 2 * C) = (p : ℝ) ^ (-(n : ℝ) / 4) := by
    rw [hτdef, div_mul_cancel₀ _ h1C.ne', hneg4]
  have hsub : (univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ TranslateApproximation k (2 + C * 2 ^ (k + 2)) ((p : ℝ) ^ (-(n : ℝ) / 4))
          (fun x => (AddCircle.toCircle (phase p
            ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2) ⊆
      (univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        τ < ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
          |AffineInvariantFamily.patternLaw Vh.2 (Vh.1 : _ → ResidueTriple p) π -
            A.family.cubeLaw (AffineInvariantFamily.restriction Vh.2
              (Vh.1 : (Fin n → ZMod q) → ResidueTriple p) 0) π|) := by
    intro Vh hVh
    refine mem_filter.2 ⟨mem_univ _, lt_of_not_ge fun hle => (mem_filter.1 hVh).2 ?_⟩
    intro P hP F
    have hkey := A.norm_expect_sub_le_mul_expect_norm (by omega) ha hb hC0 hC Vh.1 Vh.2 hle
      P hP F
    exact (sub_le_iff_le_add.1 hkey).trans_eq (by rw [hτC]; rfl)
  have hcount := card_pair_filter_le A.family hq he M n (k + 1) hτ
  have hLR : (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) ≤
      (p : ℝ) ^ (5 * cubeParameterExponent k M) := by
    exact_mod_cast card_cubeParameter_le_cubeParameterExponent A M
  have hr : ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) = ((M + 2 * k + 4 : ℕ) : ℝ) := by
    congr 1
    ring
  have hpow : (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) *
      (p : ℝ) ^ (5 * cubeParameterExponent k M) =
      (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by
    rw [← pow_add]
    congr 1
    ring
  have hN : (0 : ℝ) ≤
      Fintype.card (A.family.carrier n) * Fintype.card (Fin M → Fin n → ZMod q) := by
    positivity
  have hZ : (0 : ℝ) ≤ (1 + 2 * C) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
      (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by positivity
  have h28 : (2 : ℝ) ≤ 8 * ((M : ℝ) + 1) ^ 2 := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have hmain : 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
      (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
        (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / (p : ℝ) ^ n) / τ ^ 2 ≤
      (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) *
        (u ^ 2)⁻¹ := by
    have hu' : u ≠ 0 := hu0.ne'
    have h1C' : 1 + 2 * C ≠ 0 := h1C.ne'
    have e : 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / (p : ℝ) ^ n) / τ ^ 2 =
        2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
          ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) * (1 + 2 * C) ^ 2 * (u ^ 2)⁻¹ := by
      rw [← hu4, hτdef]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
          ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) * (1 + 2 * C) ^ 2
        ≤ 2 * (p : ℝ) ^ (5 * cubeParameterExponent k M) *
          ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) * (1 + 2 * C) ^ 2 := by gcongr
      _ = 2 * ((1 + 2 * C) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M)) := by
          rw [← hpow, hr]
          ring
      _ ≤ 8 * ((M : ℝ) + 1) ^ 2 * ((1 + 2 * C) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M)) :=
          mul_le_mul_of_nonneg_right h28 hZ
      _ = 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by ring
      _ ≤ _ := hthr
  calc _ ≤ ((univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        τ < ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
          |AffineInvariantFamily.patternLaw Vh.2 (Vh.1 : _ → ResidueTriple p) π -
            A.family.cubeLaw (AffineInvariantFamily.restriction Vh.2
              (Vh.1 : (Fin n → ZMod q) → ResidueTriple p) 0) π|).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := hcount
    _ ≤ (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) *
        (u ^ 2)⁻¹ *
        (Fintype.card (A.family.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) :=
        mul_le_mul_of_nonneg_right hmain hN
    _ = _ := by rw [hneg2]

theorem cor_barrier_count {p q e a b k : ℕ} [Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ M n : ℕ,
      ((univ.filter fun Vh : A.family.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
          (fun x => (AddCircle.toCircle (phase p
            ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          (Fintype.card (A.family.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  obtain ⟨γ, hγ⟩ := exists_gamma p k
  have hC0 := cubeCorrelationConstant_nonneg p k
  exact ⟨2 + cubeCorrelationConstant p k * 2 ^ (k + 2), by positivity,
    5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ, fun M n =>
      card_not_translateApproximation_le hq he hk ha hb hab hba A γ hγ M n⟩

theorem cor_barrier_field_of_equidistribution :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ M n : ℕ,
        (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
          fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M)) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  have hba : k + 1 ≤ 2 + p * (k - p - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  obtain ⟨C, hC, D, h⟩ := cor_barrier_count (pow_one p).symm le_rfl (by omega) (by norm_num)
    (by omega) (by omega) hba (PrimeField.polynomialAdmissible (p := p) k hk)
  refine ⟨C, hC, D, fun M n => ?_⟩
  calc _ = ((univ.filter fun Vh : (PrimeField.polynomialFamily p k).carrier n ×
          (Fin M → Fin n → ZMod p) => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (fun x => (AddCircle.toCircle (phase p
              ((Vh.1 : (Fin n → ZMod p) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeFieldTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h M n
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeFieldTriples_iff k n), card_fun_fun]
        rfl

theorem cor_barrier_square_of_equidistribution :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ M n : ℕ,
        (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
          fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
          ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk
  have hp2 := (Fact.out : p.Prime).two_le
  have hba : k + 1 ≤ 1 + p * (k - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨C, hC, D, h⟩ := cor_barrier_count (e := 2) rfl (by norm_num) hk le_rfl (by omega)
    (by omega) hba (PrimeSquare.admissible (p := p) k hk)
  refine ⟨C, hC, D, fun M n => ?_⟩
  calc _ = ((univ.filter fun Vh : (PrimeSquare.family p k).carrier n ×
          (Fin M → Fin n → ZMod (p ^ 2)) => ¬ TranslateApproximation k C
            ((p : ℝ) ^ (-(n : ℝ) / 4)) (fun x => (AddCircle.toCircle (phase p
              ((Vh.1 : (Fin n → ZMod (p ^ 2)) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (card_filter_eq_card_filter_of_mem_iff _ _
          (mem_primeSquareTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h M n
    _ = _ := by
        rw [card_eq_card_of_mem_iff _ _ (mem_primeSquareTriples_iff k n), card_fun_fun_sq]
        rfl

end P0018Explicit
