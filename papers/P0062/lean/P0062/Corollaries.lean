module

public import P0062.Theorems
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

namespace P0062

open B0177

universe u

theorem rankOf_comap {R : Type u} {S : Type*} [Ring R] [Ring S] (s : SylvesterRank S)
    (f : R →+* S) (x : R) : (s.comap f).rankOf x = s.rankOf (f x) :=
  (s.comap_inducedBy f (Matrix.of fun _ _ => x : RM R 1 1)).symm

theorem isVonNeumannRegular_field (K : Type*) [Field K] : IsVonNeumannRegular K := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · exact ⟨a⁻¹, by rw [mul_inv_cancel₀ ha, one_mul]⟩

theorem cor_envelope_unique {R U₁ U₂ : Type u} [Ring R] [Ring U₁] [Ring U₂]
    (r : SylvesterRank R) (s₁ : SylvesterRank U₁) (s₂ : SylvesterRank U₂)
    (f₁ : R →+* U₁) (f₂ : R →+* U₂) (h₁ : r.InducedBy f₁ s₁) (h₂ : r.InducedBy f₂ s₂)
    (e₁ : IsRingEpi f₁) (e₂ : IsRingEpi f₂) (hU₁ : IsVonNeumannRegular U₁)
    (hU₂ : IsVonNeumannRegular U₂) (hs₁ : s₁.IsFaithful) (hs₂ : s₂.IsFaithful) :
    (∃! e : U₁ ≃+* U₂, (e : U₁ →+* U₂).comp f₁ = f₂) ∧
      ∀ e : U₁ ≃+* U₂, (e : U₁ →+* U₂).comp f₁ = f₂ → s₁.InducedBy (e : U₁ →+* U₂) s₂ := by
  obtain ⟨⟨g, hg, hgu⟩, hall⟩ :=
    thm_epicFactorization.1 R U₁ U₂ r s₁ s₂ f₁ f₂ h₁ h₂ e₁ hU₂ hs₂
  obtain ⟨-, hinj, hsurj⟩ := hall g hg
  have hb : Function.Bijective g := ⟨hinj.2 hs₁, hsurj hU₁ e₂⟩
  refine ⟨⟨RingEquiv.ofBijective g hb, ?_, ?_⟩, fun e he => (hall _ he).1⟩
  · rw [← hg]
    ext x
    simp
  · intro e he
    ext x
    have hx := RingHom.congr_fun (hgu _ he) x
    simpa using hx

theorem cor_envelope_star {R U₁ U₂ : Type u} [Ring R] [StarRing R] [Ring U₁] [StarRing U₁]
    [Ring U₂] [StarRing U₂] (f₁ : R →+* U₁) (f₂ : R →+* U₂) (e₁ : IsRingEpi f₁)
    (hf₁ : ∀ x, f₁ (star x) = star (f₁ x)) (hf₂ : ∀ x, f₂ (star x) = star (f₂ x))
    (e : U₁ ≃+* U₂) (he : (e : U₁ →+* U₂).comp f₁ = f₂) (y : U₁) :
    e (star y) = star (e y) :=
  thm_epicFactorization.2.1 R U₁ U₂ f₁ f₂ e₁ hf₁ hf₂ e he y

theorem cor_regular_of_rankCondition (R : Type u) [Ring R] (h : RankCondition R) :
    ∃ r : SylvesterRank R, r.IsRegular := by
  obtain ⟨U, _, s, hU, -, ⟨φ⟩⟩ := ((thm_regularExtensions R).1).mp h
  exact ⟨s.comap φ, U, inferInstance, s, φ, hU, s.comap_inducedBy φ⟩

theorem cor_countable_target (R : Type u) [Ring R] (h : RankCondition R) (hc : Countable R) :
    ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ Countable U ∧
        (IsSimpleRing R → Function.Injective f) := by
  by_cases hR : IsSimpleRing R
  · obtain ⟨V, _, t, g, hV, ht, hg⟩ := (thm_regularExtensions R).2.1 hR h
    have hr : (t.comap g).IsRegular := ⟨V, inferInstance, t, g, hV, t.comap_inducedBy g⟩
    have hrf : (t.comap g).IsFaithful :=
      (SylvesterRank.InducedBy.injective_iff (t.comap_inducedBy g) ht).mp hg
    obtain ⟨U, _, s, f, hU, hs, -, hinj, hcount, -⟩ :=
      ((thm_regularRealization.{u, 0}).1 R (t.comap g)).2.2 hr
    exact ⟨U, inferInstance, s, f, hU, hs, hcount hc, fun _ => hinj.mpr hrf⟩
  · obtain ⟨r, hr⟩ := cor_regular_of_rankCondition R h
    obtain ⟨U, _, s, f, hU, hs, -, -, hcount, -⟩ :=
      ((thm_regularRealization.{u, 0}).1 R r).2.2 hr
    exact ⟨U, inferInstance, s, f, hU, hs, hcount hc, fun h' => absurd h' hR⟩

theorem cor_int_square (r : SylvesterRank ℤ) (hr : r.IsRegular) (h4 : r.rankOf 4 = 0) :
    r.rankOf 2 = 0 := by
  have h := hr.rankOf_natCast_sq 2
  have e₁ : ((2 : ℕ) : ℤ) ^ 2 = 4 := by norm_num
  have e₂ : ((2 : ℕ) : ℤ) = 2 := by norm_num
  rw [e₁, e₂] at h
  rw [← h, h4]

theorem rankOf_comap_zmod_two (x : ℤ) (hx : (x : ZMod 2) = 0) :
    ((fieldRank (ZMod 2)).comap (Int.castRingHom (ZMod 2))).rankOf x = 0 := by
  rw [rankOf_comap, eq_intCast, hx]
  have h0 : (Matrix.of fun _ _ => (0 : ZMod 2) : RM (ZMod 2) 1 1) = 0 :=
    Matrix.ext fun _ _ => rfl
  change (fieldRank (ZMod 2)).rank (Matrix.of fun _ _ => (0 : ZMod 2) : RM (ZMod 2) 1 1) = 0
  rw [h0]
  exact (fieldRank (ZMod 2)).rank_zero 1 1

theorem cor_int_values :
    {x : ℝ | ∃ r : SylvesterRank ℤ, r.IsRegular ∧ r.rankOf 4 = 0 ∧ r.rankOf 2 = x} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr, h4, rfl⟩
    exact cor_int_square r hr h4
  · rintro rfl
    refine ⟨(fieldRank (ZMod 2)).comap (Int.castRingHom (ZMod 2)),
      ⟨ZMod 2, inferInstance, fieldRank (ZMod 2), Int.castRingHom (ZMod 2),
        isVonNeumannRegular_field (ZMod 2), SylvesterRank.comap_inducedBy _ _⟩,
      rankOf_comap_zmod_two 4 (by decide), rankOf_comap_zmod_two 2 (by decide)⟩

theorem cor_continuous (r : SylvesterRank C(Set.Icc (0 : ℝ) 1, ℂ)) : r.IsRegular := by
  obtain ⟨U, _, _, s, f, hU, -, hf, -⟩ := (thm_regularRealization.{0, 0}).2.1 ℂ _ r
  exact ⟨U, inferInstance, s, f.toRingHom, hU, hf⟩

theorem cor_cutoff (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∃ r : SylvesterRank (ZMod (p ^ 2)),
    (∀ (m n : ℕ) (M : RM (ZMod (p ^ 2)) m n),
      r.rank M = Real.log (Nat.card (Set.range M.mulVec)) / (2 * Real.log p)) ∧
    ¬ r.IsRegular ∧ ∀ n ≤ N, r.SatisfiesMatrixTest n := by
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨r, hr, hreg, hl⟩ := (thm_matrixInequality.{0}).2 p hp
  refine ⟨p, hp, hNp, r, hr, hreg, fun n hn => ?_⟩
  by_contra h
  have h₁ : 2 ^ (p + 1) - 1 ≤ n := hl.2 (show n ∈ {n : ℕ | ¬ r.SatisfiesMatrixTest n} from h)
  have h₂ : p < 2 ^ p := Nat.lt_two_pow_self
  have h₃ : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  omega

theorem cor_regular_iff_int {R : Type u} [Ring R] (r : SylvesterRank R) :
    r.IsRegular ↔ (r.comap (Int.castRingHom R)).IsRegular := by
  rw [regularRankCriterion R r, regularRankCriterion ℤ _]
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  rw [rankOf_comap, rankOf_comap, map_pow, map_natCast]

theorem cor_integer_valued {R : Type u} [Ring R] (r : SylvesterRank R)
    (h : ∀ (m n : ℕ) (A : RM R m n), ∃ z : ℤ, r.rank A = z) : r.IsRegular := by
  by_cases h0 : ∃ p : ℕ, p.Prime ∧ r.rankOf (p : R) = 0
  · obtain ⟨p, hp, hp0⟩ := h0
    exact r.isRegular_of_prime_zero hp hp0
  · push Not at h0
    refine r.isRegular_of_prime_one fun p hp => ?_
    obtain ⟨z, hz⟩ := h 1 1 (Matrix.of fun _ _ => (p : R))
    have hz' : r.rankOf (p : R) = z := hz
    have h₁ := r.rankOf_nonneg (p : R)
    have h₂ := r.rankOf_le_one (p : R)
    have h₃ := h0 p hp
    rw [hz'] at h₁ h₂ h₃ ⊢
    have i₁ : (0 : ℤ) ≤ z := by exact_mod_cast h₁
    have i₂ : z ≤ 1 := by exact_mod_cast h₂
    have i₃ : z ≠ 0 := by exact_mod_cast h₃
    have i₄ : z = 1 := by omega
    rw [i₄, Int.cast_one]

theorem cor_no_state_of_zero_eq_one {R : Type u} [Ring R] (h : (0 : R) = 1) :
    IsEmpty (ProjectiveState R) := by
  refine ⟨fun χ => ?_⟩
  obtain ⟨r, -⟩ := exists_sylvesterRank_extending_state χ
  have := r.nontrivial
  exact zero_ne_one h

theorem rankOf_inducedBy {R : Type u} {U : Type*} [Ring R] [Ring U] {r : SylvesterRank R}
    {s : SylvesterRank U} {f : R →+* U} (hf : r.InducedBy f s) (x : R) :
    s.rankOf (f x) = r.rankOf x :=
  hf (Matrix.of fun _ _ => x : RM R 1 1)

theorem eq_zero_of_isFaithful {U : Type*} [Ring U] {s : SylvesterRank U} (hs : s.IsFaithful)
    {a : U} (h : s.rankOf a = 0) : a = 0 := by
  have h0 := hs (Matrix.of fun _ _ => a : RM U 1 1) h
  simpa using congrFun (congrFun h0 0) 0

theorem cor_realization_char {R : Type u} {U : Type*} [Ring R] [Ring U] (r : SylvesterRank R)
    (s : SylvesterRank U) (f : R →+* U) (hs : s.IsFaithful) (hf : r.InducedBy f s) {p : ℕ}
    (hp : p.Prime) (h : r.rankOf (p : R) = 0) : (p : U) = 0 ∧ CharP U p := by
  have h0 : (p : U) = 0 := by
    refine eq_zero_of_isFaithful hs ?_
    rw [← map_natCast f p, rankOf_inducedBy hf, h]
  have := s.nontrivial
  exact ⟨h0, (CharP.charP_iff_prime_eq_zero hp).2 h0⟩

theorem cor_realization_rat {R : Type u} {U : Type*} [Ring R] [Ring U] (r : SylvesterRank R)
    (s : SylvesterRank U) (f : R →+* U) (hU : IsVonNeumannRegular U) (hs : s.IsFaithful)
    (hf : r.InducedBy f s) (h : ∀ p : ℕ, p.Prime → r.rankOf (p : R) = 1) :
    (∀ p : ℕ, p.Prime → IsUnit (p : U)) ∧ Nonempty (Algebra ℚ U) := by
  have hu : ∀ p : ℕ, p.Prime → IsUnit (p : U) := by
    intro p hp
    have h1 : s.rankOf (p : U) = 1 := by
      rw [← map_natCast f p, rankOf_inducedBy hf, h p hp]
    obtain ⟨b, hb⟩ := hU (p : U)
    have he : (p : U) * b * ((p : U) * b) = (p : U) * b := by
      rw [← mul_assoc, hb]
    have hsum := s.rankOf_add_rankOf_one_sub he
    have hge : s.rankOf ((p : U) * b * p) ≤ s.rankOf ((p : U) * b) := s.rankOf_mul_le _ _
    rw [hb, h1] at hge
    have hz : s.rankOf (1 - (p : U) * b) = 0 :=
      le_antisymm (by linarith) (s.rankOf_nonneg _)
    have hpb : (p : U) * b = 1 := (sub_eq_zero.mp (eq_zero_of_isFaithful hs hz)).symm
    exact ⟨⟨p, b, hpb, by rw [← Nat.cast_comm]; exact hpb⟩, rfl⟩
  exact ⟨hu, algebraRat_of_isUnit_prime hu⟩

theorem directSum_add {R : Type u} [Ring R] {m n s t : ℕ} (A C : RM R m n) (B D : RM R s t) :
    directSum A B + directSum C D = directSum (A + C) (B + D) := by
  have h : directSum A B + directSum C D = (Matrix.fromBlocks A 0 0 B +
      Matrix.fromBlocks C 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  rw [h, Matrix.fromBlocks_add]
  simp only [add_zero, directSum]

theorem directSum_neg {R : Type u} [Ring R] {m n s t : ℕ} (A : RM R m n) (B : RM R s t) :
    -directSum A B = directSum (-A) (-B) := by
  have h : -directSum A B =
      (-Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  rw [h, Matrix.fromBlocks_neg]
  simp only [neg_zero, directSum]

theorem rank_directSum_zero {R : Type u} [Ring R] (r : SylvesterRank R) {m n : ℕ}
    (A : RM R m n) (k l : ℕ) : r.rank (directSum A (0 : RM R k l)) = r.rank A := by
  rw [r.rank_directSum, r.rank_zero, add_zero]

theorem sq_directSum {R : Type u} [Ring R] {n : ℕ} (X : RM R n n) :
    directSum X (0 : RM R n n) ^ 2 = directSum (X ^ 2) (0 : RM R n n) := by
  rw [sq, sq, directSum_mul_directSum, mul_zero]

theorem commutator_directSum {R : Type u} [Ring R] {n : ℕ} (X J : RM R n n) :
    (directSum X (0 : RM R n n) + 1) * directSum J (0 : RM R n n) -
        directSum J (0 : RM R n n) * directSum X (0 : RM R n n) =
      directSum ((X + 1) * J - J * X) (0 : RM R n n) := by
  have e : directSum X (0 : RM R n n) + 1 = directSum (X + 1) (1 : RM R n n) := by
    rw [← directSum_one n n, directSum_add, zero_add]
  rw [e, directSum_mul_directSum, directSum_mul_directSum, sub_eq_add_neg, directSum_neg,
    directSum_add]
  simp only [mul_zero, neg_zero, add_zero, sub_eq_add_neg]

theorem directSum_zero_mul_upper {R : Type u} [Ring R] {n : ℕ} (A : RM R n n) :
    directSum A (0 : RM R n n) * upperTriangular (0 : RM R n n) (1 : RM R n n) (0 : RM R n n) =
      upperTriangular (0 : RM R n n) A (0 : RM R n n) := by
  rw [directSum, upperTriangular, upperTriangular, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp

theorem directSum_add_upper {R : Type u} [Ring R] {n : ℕ} (B A : RM R n n) :
    directSum B (0 : RM R n n) + upperTriangular (0 : RM R n n) A (0 : RM R n n) =
      upperTriangular B A (0 : RM R n n) := by
  have h : directSum B (0 : RM R n n) + upperTriangular (0 : RM R n n) A (0 : RM R n n) =
      (Matrix.fromBlocks B 0 0 0 + Matrix.fromBlocks 0 A 0 0).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := rfl
  rw [h, Matrix.fromBlocks_add]
  simp only [add_zero, zero_add, upperTriangular]

theorem concatCols_eq_submatrix {R : Type u} [Ring R] {n : ℕ} (A B : RM R n n) :
    concatCols A B = (upperTriangular A B (0 : RM R n n)).submatrix (Fin.castAdd n) id := by
  ext i j
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
  rcases k with k | k
  · simp only [concatCols, upperTriangular, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₁]
  · simp only [concatCols, upperTriangular, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂]

theorem cor_matrix_test_product {R : Type u} [Ring R] (r : SylvesterRank R) :
    r.IsRegular ↔ ∀ (n : ℕ) (X J₀ J₁ T : RM R n n),
      r.rank (J₀ * X + J₁ * X * T) ≤ r.rank X + r.rank (X ^ 2) +
        2 * r.rank ((X + 1) * J₀ - J₀ * X) + 2 * r.rank ((X + 1) * J₁ - J₁ * X) := by
  rw [((thm_matrixInequality.{u}).1 R r).1]
  constructor
  · intro h n X J₀ J₁ T
    have key : concatCols (J₀ * X) (J₁ * X) *
        (Matrix.fromRows (1 : RM R n n) T).submatrix finSumFinEquiv.symm id =
        J₀ * X + J₁ * X * T := by
      rw [concatCols, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
        Matrix.submatrix_id_id]
    rw [← key]
    exact (r.rank_mul_le_left _ _).trans (h n X J₀ J₁)
  · intro h n X J₀ J₁
    have hm := h (n + n) (directSum X (0 : RM R n n)) (directSum J₀ (0 : RM R n n))
      (directSum J₁ (0 : RM R n n))
      (upperTriangular (0 : RM R n n) (1 : RM R n n) (0 : RM R n n))
    rw [commutator_directSum, commutator_directSum, sq_directSum, directSum_mul_directSum,
      directSum_mul_directSum, mul_zero, directSum_zero_mul_upper, directSum_add_upper] at hm
    simp only [rank_directSum_zero] at hm
    rw [concatCols_eq_submatrix]
    exact (r.rank_submatrix_le _ _ _).trans hm

theorem rankOf_comap_zmod_four (x : ℤ) (hx : (x : ZMod (2 ^ 2)) = 0) :
    ((lengthRank (ZMod (2 ^ 2))).comap (Int.castRingHom (ZMod (2 ^ 2)))).rankOf x = 0 := by
  rw [rankOf_comap, eq_intCast, hx]
  have h0 : (Matrix.of fun _ _ => (0 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1) = 0 :=
    Matrix.ext fun _ _ => rfl
  change (lengthRank (ZMod (2 ^ 2))).rank
    (Matrix.of fun _ _ => (0 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1) = 0
  rw [h0]
  exact (lengthRank (ZMod (2 ^ 2))).rank_zero 1 1

theorem mulVec_two_apply (v : Fin 1 → ZMod (2 ^ 2)) (i : Fin 1) :
    (Matrix.of fun _ _ => (2 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1).mulVec v i = 2 * v 0 := by
  change ∑ j : Fin 1, (2 : ZMod (2 ^ 2)) * v j = 2 * v 0
  rw [Fin.sum_univ_one]

theorem range_mulVec_two :
    Set.range (Matrix.of fun _ _ => (2 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1).mulVec =
      {0, fun _ => 2} := by
  ext w
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have key : ∀ a : ZMod (2 ^ 2), 2 * a = 0 ∨ 2 * a = 2 := by decide
    rcases key (v 0) with h | h
    · exact Or.inl (funext fun i => (mulVec_two_apply v i).trans h)
    · exact Or.inr (funext fun i => (mulVec_two_apply v i).trans h)
  · rintro (rfl | rfl)
    · exact ⟨0, Matrix.mulVec_zero _⟩
    · exact ⟨fun _ => 1, funext fun i =>
      (mulVec_two_apply (fun _ => 1) i).trans (mul_one 2)⟩

theorem rankOf_comap_zmod_four_two :
    ((lengthRank (ZMod (2 ^ 2))).comap (Int.castRingHom (ZMod (2 ^ 2)))).rankOf 2 = 1 / 2 := by
  have hne : (0 : Fin 1 → ZMod (2 ^ 2)) ≠ fun _ => 2 := by
    intro h
    have h2 : (0 : ZMod (2 ^ 2)) ≠ 2 := by decide
    exact h2 (congrFun h 0)
  have hc : Nat.card (Set.range
      (Matrix.of fun _ _ => (2 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1).mulVec) = 2 := by
    rw [range_mulVec_two, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hl := lengthRank_zmod_eq (p := 2)
    (Matrix.of fun _ _ => (2 : ZMod (2 ^ 2)) : RM (ZMod (2 ^ 2)) 1 1) (hc.trans (pow_one 2).symm)
  rw [rankOf_comap, map_ofNat]
  refine hl.trans ?_
  norm_num

theorem upperTriangular_two_eq :
    upperTriangular (Matrix.of fun _ _ => (2 : ℤ) : RM ℤ 1 1)
        (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1) (Matrix.of fun _ _ => (2 : ℤ) : RM ℤ 1 1) =
      (!![-1, -1; -2, -1] : RM ℤ (1 + 1) (1 + 1)) *
        directSum (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1)
          (Matrix.of fun _ _ => (4 : ℤ) : RM ℤ 1 1) *
        (!![2, -1; -1, 0] : RM ℤ (1 + 1) (1 + 1)) := by
  decide +kernel

theorem cor_int_rank_values (t : ℝ) :
    (∃ r : SylvesterRank ℤ, r.rankOf 4 = 0 ∧ r.rankOf 2 = t) ↔ 0 ≤ t ∧ t ≤ 1 / 2 := by
  constructor
  · rintro ⟨r, h4, rfl⟩
    refine ⟨r.rankOf_nonneg 2, ?_⟩
    have hu : r.rankOf 2 + r.rankOf 2 ≤ r.rank (upperTriangular
        (Matrix.of fun _ _ => (2 : ℤ) : RM ℤ 1 1) (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1)
        (Matrix.of fun _ _ => (2 : ℤ) : RM ℤ 1 1)) := r.le_rank_upperTriangular _ _ _
    have e₁ : r.rank (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1) = 1 := r.rankOf_one
    have e₄ : r.rank (Matrix.of fun _ _ => (4 : ℤ) : RM ℤ 1 1) = 0 := h4
    have hd : r.rank (directSum (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1)
        (Matrix.of fun _ _ => (4 : ℤ) : RM ℤ 1 1)) = 1 := by
      rw [r.rank_directSum, e₁, e₄, add_zero]
    rw [upperTriangular_two_eq] at hu
    have h₁ := r.rank_mul_le_left ((!![-1, -1; -2, -1] : RM ℤ (1 + 1) (1 + 1)) *
      directSum (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1)
        (Matrix.of fun _ _ => (4 : ℤ) : RM ℤ 1 1)) (!![2, -1; -1, 0] : RM ℤ (1 + 1) (1 + 1))
    have h₂ := r.rank_mul_le_right (!![-1, -1; -2, -1] : RM ℤ (1 + 1) (1 + 1))
      (directSum (Matrix.of fun _ _ => (1 : ℤ) : RM ℤ 1 1)
        (Matrix.of fun _ _ => (4 : ℤ) : RM ℤ 1 1))
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨((lengthRank (ZMod (2 ^ 2))).comap (Int.castRingHom (ZMod (2 ^ 2)))).convexComb
      ((fieldRank (ZMod 2)).comap (Int.castRingHom (ZMod 2))) (2 * t) (by linarith)
      (by linarith), ?_, ?_⟩
    · change 2 * t *
          ((lengthRank (ZMod (2 ^ 2))).comap (Int.castRingHom (ZMod (2 ^ 2)))).rankOf 4 +
        (1 - 2 * t) * ((fieldRank (ZMod 2)).comap (Int.castRingHom (ZMod 2))).rankOf 4 = 0
      rw [rankOf_comap_zmod_four 4 (by decide), rankOf_comap_zmod_two 4 (by decide)]
      ring
    · change 2 * t *
          ((lengthRank (ZMod (2 ^ 2))).comap (Int.castRingHom (ZMod (2 ^ 2)))).rankOf 2 +
        (1 - 2 * t) * ((fieldRank (ZMod 2)).comap (Int.castRingHom (ZMod 2))).rankOf 2 = t
      rw [rankOf_comap_zmod_four_two, rankOf_comap_zmod_two 2 (by decide)]
      ring

end P0062
