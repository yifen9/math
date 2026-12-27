module

public import P0018.Theorems

public section

namespace P0018

open Finset B0057 B0057.Statements
open scoped BigOperators ComplexConjugate

theorem ceil_rpow_pos {p : ℕ} (hp : 0 < p) : 0 < ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)

theorem one_div_ceil_rpow_le {p : ℕ} (hp : 0 < p) :
    1 / (⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h0 : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← one_div]
  exact one_div_le_one_div_of_le h0 (Nat.le_ceil _)

theorem cor_prime_field_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), (p : ℝ) ^ (3 / 2 : ℝ) ≤ M → 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
            ∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨c, hc, hmain⟩ := thm_prime_field p k hk
  refine ⟨c / ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊, div_pos hc (Nat.cast_pos.2 (ceil_rpow_pos hp)),
    fun M η hM hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHc⟩ := hn₀ n hn
  exact ⟨f, hf, hg, P₀, hP₀, hcorr, H, hH, fun h hh F =>
    hHc h hh _ (Nat.one_le_iff_ne_zero.2 (ceil_rpow_pos hp).ne') (Nat.ceil_le.2 hM) P₀ hP₀
      ((one_div_ceil_rpow_le hp).trans hcorr) F⟩

theorem cor_prime_square_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), (p : ℝ) ^ (3 / 2 : ℝ) ≤ M → 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
            ∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨c, hc, hmain⟩ := thm_prime_square p k hk
  refine ⟨c / ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊, div_pos hc (Nat.cast_pos.2 (ceil_rpow_pos hp)),
    fun M η hM hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHc⟩ := hn₀ n hn
  exact ⟨f, hf, hg, P₀, hP₀, hcorr, H, hH, fun h hh F =>
    hHc h hh _ (Nat.one_le_iff_ne_zero.2 (ceil_rpow_pos hp).ne') (Nat.ceil_le.2 hM) P₀ hP₀
      ((one_div_ceil_rpow_le hp).trans hcorr) F⟩

theorem cor_prime_field_zero : ∀ (p n k : ℕ) [NeZero p] (f : (Fin n → ZMod p) → ℂ) (c η : ℝ),
    0 < η → ∃ H : Finset (Fin 0 → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * 0) ≤ H.card ∧
      ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ 0 →
        ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
          1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
          ∀ F : ((Fin 0 → ZMod p) → ℂ) → ℂ, c / m ≤
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p n _ _ _ _ _ hη
  have h1 : (univ : Finset (Fin 0 → Fin n → ZMod p)).card = 1 := by
    rw [card_univ]
    exact Fintype.card_unique
  refine ⟨univ, ?_, fun _ _ _ hm1 hm0 => absurd (hm1.trans hm0) (by norm_num)⟩
  rw [h1, mul_zero, pow_zero, mul_one, Nat.cast_one]
  linarith [hη]

theorem cor_prime_square_zero : ∀ (p n k : ℕ) [NeZero p] (f : (Fin n → ZMod (p ^ 2)) → ℂ)
    (c η : ℝ), 0 < η →
    ∃ H : Finset (Fin 0 → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * 0) ≤ H.card ∧
      ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ 0 →
        ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
          1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
          ∀ F : ((Fin 0 → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p n _ _ _ _ _ hη
  have h1 : (univ : Finset (Fin 0 → Fin n → ZMod (p ^ 2))).card = 1 := by
    rw [card_univ]
    exact Fintype.card_unique
  refine ⟨univ, ?_, fun _ _ _ hm1 hm0 => absurd (hm1.trans hm0) (by norm_num)⟩
  rw [h1, mul_zero, pow_zero, mul_one, Nat.cast_one]
  linarith [hη]

theorem cor_gowersNorm_mul_conj {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (P : G → UnitAddCircle) (hP : IsNonclassicalPoly s P) :
    gowersNorm (s + 1) (fun x => f x * conj (AddCircle.toCircle (P x) : ℂ)) =
      gowersNorm (s + 1) f := by
  rw [gowersNorm_eq, gowersNorm_eq, gowersAvg_mul_conj_toCircle f P hP]

theorem cor_filtration_zero {q : ℕ} {E : Type} [AddCommGroup E] (R : AffineInvariantFamily q E)
    (M : ℕ) : R.filtration M 0 = ⊤ :=
  (AddSubgroup.addSubgroupOf_eq_top).2 (R.derivSubgroup_antitone M (Nat.zero_le 1))

theorem cor_hasPadicDegree_one {V : Type*} [AddCommGroup V] (s : ℕ) (R : V → ℤ) :
    HasPadicDegree 1 s R := fun _ _ _ _ _ => by simp

theorem cor_circleDiv_one (k : ℕ) (n : ℤ) : circleDiv 1 k n = 0 :=
  (circleDiv_eq_zero_iff Nat.one_pos k n).2 (by simp)

theorem cor_circleDiv_zero (k : ℕ) (n : ℤ) : circleDiv 0 (k + 1) n = 0 := by
  rw [circleDiv_apply]
  simp

theorem cor_toCircle_zero (a : ZMod 0) : toCircle 0 a = 0 := by
  simp [toCircle]

theorem cor_prime_field_large_eta : ∀ (p n M k : ℕ) [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (c η : ℝ), 1 ≤ η →
    ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
      ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
        ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
          1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
          ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p n M _ _ _ _ _ hη
  refine ⟨∅, ?_, fun h hh => absurd hh (Finset.notMem_empty h)⟩
  rw [Finset.card_empty, Nat.cast_zero]
  have hX := pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (n * M)
  nlinarith [mul_nonneg (sub_nonneg.2 hη) hX]

theorem cor_prime_square_large_eta : ∀ (p n M k : ℕ) [NeZero p]
    (f : (Fin n → ZMod (p ^ 2)) → ℂ) (c η : ℝ), 1 ≤ η →
    ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
      ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
        ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
          1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
          ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p n M _ _ _ _ _ hη
  refine ⟨∅, ?_, fun h hh => absurd hh (Finset.notMem_empty h)⟩
  rw [Finset.card_empty, Nat.cast_zero]
  have hX := pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (2 * n * M)
  nlinarith [mul_nonneg (sub_nonneg.2 hη) hX]

theorem cor_dependent_bound_one_le : ∀ p n r : ℕ, 2 ≤ p → 1 ≤ r → p ^ n ≤ r * p ^ r →
    (1 : ℝ) ≤ r * p ^ r / p ^ n := by
  intro p n r hp _ h
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [le_div_iff₀ (pow_pos hp' n), one_mul]
  exact_mod_cast h

theorem cor_equidistribution_pos (N r p n : ℕ) (τ Q : ℝ) (hp : 0 < p) (hτ : 0 < τ) (hQ : 0 ≤ Q)
    (h : 0 < (1 - (N : ℝ) ^ 2 * ((r : ℝ) * (p : ℝ) ^ r / (p : ℝ) ^ n) / τ ^ 2) * Q) :
    (N : ℝ) ^ 2 * r * (p : ℝ) ^ r < τ ^ 2 * (p : ℝ) ^ n := by
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp) n
  have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
  have h1 : (N : ℝ) ^ 2 * ((r : ℝ) * (p : ℝ) ^ r / (p : ℝ) ^ n) / τ ^ 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) hQ]
  rw [div_lt_one hτ2, ← mul_div_assoc, div_lt_iff₀ hpn] at h1
  linarith

theorem cor_expect_indicator_le_one {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop)
    [DecidablePred P] : 𝔼 v : α, (if P v then (0 : ℝ) else 1) ≤ 1 := by
  calc 𝔼 v : α, (if P v then (0 : ℝ) else 1) ≤ 𝔼 _v : α, (1 : ℝ) :=
        Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const _

theorem cor_hasLeftInverse_le {q r n : ℕ} (hq : q ≠ 1) {y : Fin r → Fin n → ZMod q}
    (hy : HasLeftInverse y) : r ≤ n := by
  obtain ⟨L, hL⟩ := hy
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq
  let C : (Fin r → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) := Fintype.linearCombination (ZMod q) y
  have hC : Function.Injective C := by
    intro a b hab
    rw [← AffineInvariantFamily.apply_combination_of_left_inverse hL a,
      ← AffineInvariantFamily.apply_combination_of_left_inverse hL b]
    exact congrArg L hab
  simpa using LinearMap.finrank_le_finrank_of_injective hC

theorem cor_strong_inverse_fails_field : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∃ η : ℝ, 0 < η ∧ ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ StrictAnti ε ∧
      ∀ M : ℕ, ∃ n : ℕ, ∃ f : (Fin n → ZMod p) → Metric.closedBall (0 : ℂ) 1,
        η ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod p),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod p) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  ε m) →
          (H.card : ℝ) < (p : ℝ) ^ (n * M) / 2 := by
  intro p _ k hk
  obtain ⟨c, hc, hmain⟩ := thm_prime_field p k hk
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(3 / 2 : ℝ)), Real.rpow_pos_of_pos hp _, fun m => c / (2 * ((m : ℝ) + 1)),
    fun m => div_pos hc (by positivity), fun a b hab => ?_, fun M => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show c / (2 * ((b : ℝ) + 1)) < c / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨n₀, hn₀⟩ := hmain M (1 / 4) (by norm_num)
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := hn₀ n₀ le_rfl
  set g : (Fin n₀ → ZMod p) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨n₀, g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod p) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod p) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        c / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : c / (2 * ((m : ℝ) + 1)) < c / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod p)).card = p ^ (n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
  have hsum : H.card + H'.card ≤ p ^ (n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty,
      add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n₀ * M) := pow_pos hp _
  linarith [hH, hsumR, hpos]

theorem cor_strong_inverse_fails_square : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∃ η : ℝ, 0 < η ∧ ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ StrictAnti ε ∧
      ∀ M : ℕ, ∃ n : ℕ, ∃ f : (Fin n → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1,
        η ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  ε m) →
          (H.card : ℝ) < (p : ℝ) ^ (2 * n * M) / 2 := by
  intro p _ k hk
  obtain ⟨c, hc, hmain⟩ := thm_prime_square p k hk
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(3 / 2 : ℝ)), Real.rpow_pos_of_pos hp _, fun m => c / (2 * ((m : ℝ) + 1)),
    fun m => div_pos hc (by positivity), fun a b hab => ?_, fun M => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show c / (2 * ((b : ℝ) + 1)) < c / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨n₀, hn₀⟩ := hmain M (1 / 4) (by norm_num)
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := hn₀ n₀ le_rfl
  set g : (Fin n₀ → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨n₀, g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod (p ^ 2)) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        c / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : c / (2 * ((m : ℝ) + 1)) < c / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod (p ^ 2))).card = p ^ (2 * n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, ← pow_mul, mul_assoc]
  have hsum : H.card + H'.card ≤ p ^ (2 * n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty,
      add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (2 * n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * n₀ * M) := pow_pos hp _
  linarith [hH, hsumR, hpos]

open scoped Classical in
theorem cor_sum_abs_patternLaw_sub_le_two {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E]
    [Fintype E] (R : AffineInvariantFamily q E) {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (ρ : (Fin M → ZMod q) → E) :
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      |AffineInvariantFamily.patternLaw h V π - R.cubeLaw ρ π| ≤ 2 := by
  have key : ∀ {α : Type} [Fintype α] (f : α → Finset (Fin s) → (Fin M → ZMod q) → E),
      ∑ π, (𝔼 x, if f x = π then (1 : ℝ) else 0) ≤ 1 := by
    intro α _ f
    rcases isEmpty_or_nonempty α with hα | hα
    · simp [Finset.univ_eq_empty]
    · rw [← Finset.expect_sum_comm]
      have h1 : ∀ x : α, (∑ π, if f x = π then (1 : ℝ) else 0) = 1 := fun x => by simp
      simp only [h1, Fintype.expect_const, le_refl]
  have hp : ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      AffineInvariantFamily.patternLaw h V π ≤ 1 := by
    unfold AffineInvariantFamily.patternLaw
    convert key (AffineInvariantFamily.pattern h V)
  have hc : ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, R.cubeLaw ρ π ≤ 1 := by
    unfold AffineInvariantFamily.cubeLaw
    convert key (R.cubePattern ρ)
  have hp0 : ∀ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      0 ≤ AffineInvariantFamily.patternLaw h V π := fun π => by
    unfold AffineInvariantFamily.patternLaw
    exact Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ π, |AffineInvariantFamily.patternLaw h V π - R.cubeLaw ρ π|
      ≤ ∑ π, (AffineInvariantFamily.patternLaw h V π + R.cubeLaw ρ π) :=
        Finset.sum_le_sum fun π _ => abs_sub_le_iff.2
          ⟨by linarith [hp0 π, R.cubeLaw_nonneg ρ π], by linarith [hp0 π, R.cubeLaw_nonneg ρ π]⟩
    _ = ∑ π, AffineInvariantFamily.patternLaw h V π + ∑ π, R.cubeLaw ρ π :=
        Finset.sum_add_distrib
    _ ≤ 2 := by linarith

theorem cor_literal_display_constant : ∀ (p n M : ℕ) [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (h : Fin M → Fin n → ZMod p) (P : (Fin n → ZMod p) → UnitAddCircle),
    let F : ((Fin M → ZMod p) → ℂ) → ℂ := fun _ => 𝔼 x, (AddCircle.toCircle (P x) : ℂ)
    LipschitzWith 0 F ∧
      𝔼 x, ((AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))) = 0 := by
  intro p n M _ f h P F
  refine ⟨?_, ?_⟩
  · exact LipschitzWith.const _
  · show 𝔼 x, ((AddCircle.toCircle (P x) : ℂ) - 𝔼 y, (AddCircle.toCircle (P y) : ℂ)) = 0
    rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]

theorem cor_admissible_threshold : ∀ p k : ℕ, 2 ≤ p → p + 1 ≤ k →
    ((k + 1 ≤ p * 2 + (k - p - 1) ∧ k + 1 ≤ 2 + p * (k - p - 1)) ↔ p + 3 ≤ k) := by
  intro p k hp hk
  obtain ⟨j, rfl⟩ : ∃ j, k = p + 1 + j := ⟨k - (p + 1), by omega⟩
  have e : p + 1 + j - p - 1 = j := by omega
  rw [e]
  constructor
  · rintro ⟨-, h2⟩
    by_contra hc
    have hj : j ≤ 1 := by omega
    interval_cases j <;> omega
  · intro h
    refine ⟨by omega, ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 2 := ⟨p - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
    nlinarith [Nat.zero_le (a * b)]

open scoped Classical in
theorem cor_prob_linearIndependent {p q n r : ℕ} [hp : Fact p.Prime] [NeZero q] (hpq : p ∣ q)
    (hrn : r ≤ n) :
    𝔼 y : Fin r → Fin n → ZMod q,
        (if LinearIndependent (ZMod p) (fun i j => ZMod.castHom hpq (ZMod p) (y i j)) then (1 : ℝ)
          else 0) =
      ∏ i : Fin r, (1 - (p : ℝ) ^ i.val / p ^ n) := by
  let red : (Fin r → Fin n → ZMod q) →+ (Fin r → Fin n → ZMod p) :=
    { toFun := fun y i j => ZMod.castHom hpq (ZMod p) (y i j)
      map_zero' := by funext i j; exact map_zero _
      map_add' := fun y y' => by funext i j; exact map_add _ _ _ }
  have hsurj : Function.Surjective red := fun v =>
    ⟨fun i j => ((v i j).val : ZMod q), funext fun i => funext fun j => by
      change ZMod.castHom hpq (ZMod p) _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hred : 𝔼 y : Fin r → Fin n → ZMod q,
      (if LinearIndependent (ZMod p) (fun i j => ZMod.castHom hpq (ZMod p) (y i j)) then (1 : ℝ)
        else 0) =
      𝔼 y : Fin r → Fin n → ZMod q,
        (fun v => if LinearIndependent (ZMod p) v then (1 : ℝ) else 0) (red y) := rfl
  refine hred.trans ((expect_comp_surjective red hsurj
    (fun v => if LinearIndependent (ZMod p) v then (1 : ℝ) else 0)).trans ?_)
  show 𝔼 v : Fin r → Fin n → ZMod p, (if LinearIndependent (ZMod p) v then (1 : ℝ) else 0) = _
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : ∑ v : Fin r → Fin n → ZMod p, (if LinearIndependent (ZMod p) v then (1 : ℝ) else 0) =
      Fintype.card {v : Fin r → Fin n → ZMod p // LinearIndependent (ZMod p) v} := by
    rw [sum_boole, Fintype.card_subtype]
  have hcard : Fintype.card {v : Fin r → Fin n → ZMod p // LinearIndependent (ZMod p) v} =
      ∏ i : Fin r, (p ^ n - p ^ i.val) := by
    rw [← Nat.card_eq_fintype_card]
    have := card_linearIndependent (K := ZMod p) (V := Fin n → ZMod p) (k := r)
      (by rw [Module.finrank_fin_fun]; exact hrn)
    rw [this, ZMod.card, Module.finrank_fin_fun]
  have hall : Fintype.card (Fin r → Fin n → ZMod p) = (p ^ n) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  rw [hsum, hcard, hall]
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
  have hsub : ∀ i : Fin r,
      ((p ^ n - p ^ i.val : ℕ) : ℝ) = (p : ℝ) ^ n * (1 - p ^ i.val / p ^ n) := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (by omega))]
    push_cast
    field_simp
  push_cast
  rw [prod_congr rfl fun i _ => hsub i, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_div_cancel_left₀ _ (pow_ne_zero r hpn.ne')]

theorem cor_beta_le {p n r : ℕ} (hp : 1 < p) (hrn : r ≤ n) :
    1 - ∏ i : Fin r, (1 - (p : ℝ) ^ i.val / p ^ n) ≤ ((p : ℝ) ^ r - 1) / ((p - 1) * p ^ n) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  refine (one_sub_prod_le_sum _ _ (fun i _ => by positivity) (fun i _ => ?_)).trans (le_of_eq ?_)
  · rw [div_le_one hpn]
    exact pow_le_pow_right₀ hp1.le (by have := i.isLt; omega)
  · have hg : ∑ i : Fin r, (p : ℝ) ^ i.val = ((p : ℝ) ^ r - 1) / (p - 1) :=
      (Fin.sum_univ_eq_sum_range (fun i => (p : ℝ) ^ i) r).trans (geom_sum_eq hp1.ne' r)
    rw [← Finset.sum_div, hg, div_div]

open scoped Classical in
theorem cor_expect_not_hasLeftInverse_le_beta {p q e n r : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (hpq : p ∣ q) (hrn : r ≤ n) :
    𝔼 y : Fin r → Fin n → ZMod q, (if HasLeftInverse y then (0 : ℝ) else 1) ≤
      ((p : ℝ) ^ r - 1) / ((p - 1) * p ^ n) := by
  calc 𝔼 y : Fin r → Fin n → ZMod q, (if HasLeftInverse y then (0 : ℝ) else 1)
      ≤ 𝔼 y : Fin r → Fin n → ZMod q, (1 -
          if LinearIndependent (ZMod p) (fun i j => ZMod.castHom hpq (ZMod p) (y i j)) then
            (1 : ℝ) else 0) :=
        Finset.expect_le_expect fun y _ => by
          by_cases hli : LinearIndependent (ZMod p) (fun i j => ZMod.castHom hpq (ZMod p) (y i j))
          · simp only [hasLeftInverse_of_linearIndependent hq hpq hli, hli, ↓reduceIte]
            norm_num
          · simp only [hli, ↓reduceIte]
            split_ifs <;> norm_num
    _ = 1 - ∏ i : Fin r, (1 - (p : ℝ) ^ i.val / p ^ n) := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const, cor_prob_linearIndependent hpq hrn]
    _ ≤ ((p : ℝ) ^ r - 1) / ((p - 1) * p ^ n) := cor_beta_le hp.out.one_lt hrn

end P0018
