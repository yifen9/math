module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122

theorem cor_kappa_least {η : ℝ} (hη : 0 < η) :
    IsLeast ((fun x : ℝ × ℝ => (x.1 + x.2) / (1 + x.1 + x.2)) '' (Set.Ici η ×ˢ Set.Ici η))
      (kappa η) := by
  refine ⟨⟨(η, η), ⟨le_refl η, le_refl η⟩, ?_⟩, ?_⟩
  · show (η + η) / (1 + η + η) = kappa η
    unfold kappa
    congr 1 <;> ring
  · rintro y ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact kappa_le hη hx1 hx2

theorem weightExponent_ge_sharp {η : ℝ} (hη : 0 < η) {g : ℝ × ℝ} (hg1 : η ≤ g.1)
    (hg2 : η ≤ g.2) :
    kappa η * (1 / 10 + kappa η ^ 2 / 40) ≤ weightExponent (kappa η) g := by
  have hk := kappa_le hη hg1 hg2
  rw [add_div] at hk
  have hk0 := (kappa_pos hη).le
  unfold weightExponent
  set p₁ := g.1 / (1 + g.1 + g.2)
  set p₂ := g.2 / (1 + g.1 + g.2)
  have hsq : kappa η ^ 2 ≤ (p₁ + p₂) ^ 2 := pow_le_pow_left₀ hk0 hk 2
  have h2 : (p₁ + p₂) ^ 2 ≤ 2 * (p₁ ^ 2 + p₂ ^ 2) := by nlinarith [sq_nonneg (p₁ - p₂)]
  nlinarith [mul_le_mul_of_nonneg_left (hsq.trans h2) hk0]

theorem cor_branchTotal_le {η : ℝ} (hη : 0 < η) (L : ℕ) :
    branchTotal (kappa η) L (gridFamily η L) ≤
      L * (2 : ℝ) ^ (-(kappa η * (1 / 10 + kappa η ^ 2 / 40) * L)) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hle : ∀ g ∈ gridFamily η L, (2 : ℝ) ^ (-(L * weightExponent (kappa η) g)) ≤
      (2 : ℝ) ^ (-(kappa η * (1 / 10 + kappa η ^ 2 / 40) * L)) := fun g hg =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have := mul_le_mul_of_nonneg_left
        (weightExponent_ge_sharp hη (mem_gridPoints_ge hg).1 (mem_gridPoints_ge hg).2) hL0
      linarith)
  have h1 : branchTotal (kappa η) L (gridFamily η L) ≤ (gridFamily η L).card *
      (2 : ℝ) ^ (-(kappa η * (1 / 10 + kappa η ^ 2 / 40) * L)) := by
    unfold branchTotal
    exact (Finset.sum_le_card_nsmul _ _ _ hle).trans (by rw [nsmul_eq_mul])
  have h3 : 0 ≤ (2 : ℝ) ^ (-(kappa η * (1 / 10 + kappa η ^ 2 / 40) * L)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hGr : ((gridFamily η L).card : ℝ) ≤ L := by exact_mod_cast card_gridFamily_le η L
  nlinarith

theorem reference_gap {κ p₁ p₂ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂)
    (hp : κ ≤ p₁ + p₂) :
    κ * (9 / 10 - κ / 5 + κ ^ 2 / 40) ≤ p₁ + p₂ - exponentProfile κ p₁ p₂ ∧
      29 * κ / 40 ≤ κ * (9 / 10 - κ / 5 + κ ^ 2 / 40) := by
  constructor
  · unfold exponentProfile
    have h1 : 0 ≤ κ * (p₁ - p₂) ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
    have h3 : 0 ≤ κ * (p₁ + p₂ + κ) := mul_nonneg hκ0 (by linarith)
    have h2 : 0 ≤ (p₁ + p₂ - κ) * (1 - κ / 5 + κ * (p₁ + p₂ + κ) / 40) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h1, h2]
  · nlinarith [mul_nonneg (mul_nonneg hκ0 (sub_nonneg.mpr hκ1)) (by linarith : (0 : ℝ) ≤ 7 - κ)]

theorem reference_gap_attained (κ : ℝ) :
    κ / 2 + κ / 2 - exponentProfile κ (κ / 2) (κ / 2) = κ * (9 / 10 - κ / 5 + κ ^ 2 / 40) := by
  unfold exponentProfile
  ring

theorem referenceCoefficient_le_sharp {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (L : ℕ)
    (G : Finset (ℝ × ℝ)) {x : ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2)
    (hκx : κ ≤ (x.1 + x.2) / (1 + x.1 + x.2)) (hQ0 : 0 ≤ branchTotal κ L G)
    (hQ : branchTotal κ L G ≤ 1) :
    |referenceCoefficient κ L G x| ≤ (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) +
        κ * (9 / 10 - κ / 5 + κ ^ 2 / 40)))) := by
  have hd : 0 < 1 + x.1 + x.2 := by linarith
  unfold referenceCoefficient
  have hq1 : 0 ≤ 1 - branchTotal κ L G := by linarith
  have hq2 : (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) ≤ 1 :=
    Real.rpow_le_one hq1 (by linarith) (by linarith)
  have hq3 : 0 ≤ (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) := Real.rpow_nonneg hq1 _
  have h2pos : 0 < (2 : ℝ) ^ (-((x.1 + x.2) * L)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [abs_of_nonneg (mul_nonneg hq3 h2pos.le)]
  refine (mul_le_of_le_one_left h2pos.le hq2).trans (two_rpow_le_two_rpow ?_)
  have hp : (1 + x.1 + x.2) * (x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2)) = x.1 + x.2 := by
    rw [← add_div, mul_div_assoc', mul_comm, mul_div_assoc, div_self hd.ne', mul_one]
  have hk : κ ≤ x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2) := by rwa [← add_div]
  have hp1 : 0 ≤ x.1 / (1 + x.1 + x.2) := div_nonneg hx1 hd.le
  have hp2 : 0 ≤ x.2 / (1 + x.1 + x.2) := div_nonneg hx2 hd.le
  have hgap : exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) +
      κ * (9 / 10 - κ / 5 + κ ^ 2 / 40) ≤ x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2) := by
    have := (reference_gap hκ0 hκ1 hp1 hp2 hk).1
    linarith
  have h5 := mul_le_mul_of_nonneg_left hgap
    (mul_nonneg (Nat.cast_nonneg L) hd.le : (0 : ℝ) ≤ L * (1 + x.1 + x.2))
  have hp' : (L : ℝ) * (1 + x.1 + x.2) * (x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2)) =
      (x.1 + x.2) * L := by
    rw [mul_assoc, hp, mul_comm]
  linarith

end P0040
