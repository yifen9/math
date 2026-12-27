module

public import P0028Cocycle.Theorems
public import B0039.Main

@[expose] public section

namespace P0028Cocycle

open B0039 B0108

noncomputable section

theorem card_ball_le_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) (R : ℝ) :
    (Nat.card {g : Γ | dist o (ρ g o) ≤ R} : ℝ) ≤ (2 : ℝ) ^ (K * (1 + R ^ 2)) := by
  have hfin := finite_of_gaussian ρ o hK hsum hbound R
  rw [Nat.card_eq_card_finite_toFinset hfin]
  have h1 : ∀ g ∈ hfin.toFinset,
      (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    intro g hg
    have hg' : dist o (ρ g o) ≤ R := hfin.mem_toFinset.1 hg
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h0 := dist_nonneg (x := o) (y := ρ g o)
    have h2 : dist o (ρ g o) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hg' 2
    nlinarith
  have h2 : (hfin.toFinset.card : ℝ) * (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ K := by
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    exact h3.trans ((hsum.sum_le_tsum _ fun g _ => (Real.rpow_pos_of_pos two_pos _).le).trans
      hbound)
  have h5 : (2 : ℝ) ^ (K * (1 + R ^ 2)) = (2 : ℝ) ^ K / (2 : ℝ) ^ (-K * R ^ 2) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos two_pos _).ne', ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [h5, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
  exact h2

theorem card_le_of_logb_le {n : ℕ} {K : ℝ} (h : Real.logb 2 n ≤ K) : (n : ℝ) ≤ (2 : ℝ) ^ K := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos two_pos K).le
  · exact (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h0)).1 h

theorem card_subgroup_le_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) (L : Subgroup Γ)
    (hL : ∀ g ∈ L, ρ g o = o) : (Nat.card L : ℝ) ≤ (2 : ℝ) ^ K := by
  have hfin : (L : Set Γ).Finite := (finite_of_gaussian ρ o hK hsum hbound 0).subset
    fun g hg => by
      show dist o (ρ g o) ≤ 0
      rw [hL g hg, dist_self]
  have h := logb_card_le_of_gaussian (fun g => dist o (ρ g o) ^ 2) hK hsum hbound L hfin
    (c := 0) fun g hg => by
      show dist o (ρ g o) ^ 2 ≤ 0
      rw [hL g hg, dist_self]
      norm_num
  rw [mul_zero, add_zero] at h
  exact card_le_of_logb_le h

theorem cor_orbit_count : NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
          (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          Summable (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) ∧
          ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K ∧
          (∀ R : ℝ, {g : Γ | dist o (ρ g o) ≤ R}.Finite ∧
            (Nat.card {g : Γ | dist o (ρ g o) ≤ R} : ℝ) ≤ (2 : ℝ) ^ (K * (1 + R ^ 2))) ∧
          (Nat.card ρ.ker : ℝ) ≤ (2 : ℝ) ^ K ∧
          (Nat.card (stabilizer ρ o) : ℝ) ≤ (2 : ℝ) ^ K := by
  intro hH
  obtain ⟨K, hK, hA⟩ := sofic_gaussian_action hH
  refine ⟨K, hK, fun Γ _ _ hΓ ι _ s c hgen hc1 hs1 hs2 => ?_⟩
  obtain ⟨X, hX, ρ, o, hsi, hsum, hbound⟩ := hA Γ hΓ ι s c hgen hc1 hs1 hs2
  have hK0 : 0 ≤ K := by linarith
  refine ⟨X, hX, ρ, o, hsi, hsum, hbound, fun R => ⟨finite_of_gaussian ρ o hK0 hsum hbound R,
    card_ball_le_of_gaussian ρ o hK0 hsum hbound R⟩, ?_, ?_⟩
  · exact card_subgroup_le_of_gaussian ρ o hK0 hsum hbound ρ.ker fun g hg =>
      (congrArg (fun e : X ≃ᵢ X => e o) (MonoidHom.mem_ker.1 hg)).trans rfl
  · exact card_subgroup_le_of_gaussian ρ o hK0 hsum hbound (stabilizer ρ o) fun g hg =>
      (mem_stabilizer ρ).1 hg

theorem card_ball_le_one_add_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) {R : ℝ} (hR : 0 ≤ R) :
    (Nat.card {g : Γ | dist o (ρ g o) ≤ R} : ℝ) ≤
      1 + ((2 : ℝ) ^ K - 1) * (2 : ℝ) ^ (K * R ^ 2) := by
  classical
  have hfin := finite_of_gaussian ρ o hK hsum hbound R
  rw [Nat.card_eq_card_finite_toFinset hfin]
  have hone : ρ 1 o = o := by
    rw [map_one]
    rfl
  have h1mem : (1 : Γ) ∈ hfin.toFinset := hfin.mem_toFinset.2 (by
    show dist o (ρ 1 o) ≤ R
    rw [hone, dist_self]
    exact hR)
  have hone' : (2 : ℝ) ^ (-K * dist o (ρ 1 o) ^ 2) = 1 := by
    rw [hone, dist_self]
    norm_num
  have hterm : ∀ g ∈ hfin.toFinset.erase 1,
      (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    intro g hg
    have hg' : dist o (ρ g o) ≤ R := hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hg)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h0 := dist_nonneg (x := o) (y := ρ g o)
    have h2 : dist o (ρ g o) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hg' 2
    nlinarith
  have hsumS : ∑ g ∈ hfin.toFinset, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K :=
    (hsum.sum_le_tsum _ fun g _ => (Real.rpow_pos_of_pos two_pos _).le).trans hbound
  have hsplit : (2 : ℝ) ^ (-K * dist o (ρ 1 o) ^ 2) +
      ∑ g ∈ hfin.toFinset.erase 1, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) =
      ∑ g ∈ hfin.toFinset, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) :=
    Finset.add_sum_erase (M := ℝ) hfin.toFinset (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) h1mem
  have hcard : ((hfin.toFinset.erase 1).card : ℝ) * (2 : ℝ) ^ (-K * R ^ 2) ≤
      ∑ g ∈ hfin.toFinset.erase 1, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    have h3 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    exact h3
  have hc : (hfin.toFinset.card : ℝ) = ((hfin.toFinset.erase 1).card : ℝ) + 1 := by
    rw [← Finset.card_erase_add_one h1mem]
    push_cast
    ring
  have hab : (2 : ℝ) ^ (-K * R ^ 2) * (2 : ℝ) ^ (K * R ^ 2) = 1 := by
    rw [← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero]
  have hb : 0 < (2 : ℝ) ^ (K * R ^ 2) := Real.rpow_pos_of_pos two_pos _
  have hma : ((hfin.toFinset.erase 1).card : ℝ) * (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ K - 1 := by
    linarith
  have h4 := mul_le_mul_of_nonneg_right hma hb.le
  rw [mul_assoc, hab, mul_one] at h4
  rw [hc]
  linarith

theorem card_ball_eq_zero_of_neg {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {R : ℝ} (hR : R < 0) :
    Nat.card {g : Γ | dist o (ρ g o) ≤ R} = 0 := by
  have : IsEmpty {g : Γ | dist o (ρ g o) ≤ R} := ⟨fun ⟨g, hg⟩ => by
    have hg' : dist o (ρ g o) ≤ R := hg
    linarith [dist_nonneg (x := o) (y := ρ g o)]⟩
  exact Nat.card_of_isEmpty

theorem cor_orbit_count_sharp : NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
          (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          Summable (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) ∧
          ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K ∧
          ∀ R : ℝ, (0 ≤ R → (Nat.card {g : Γ | dist o (ρ g o) ≤ R} : ℝ) ≤
              1 + ((2 : ℝ) ^ K - 1) * (2 : ℝ) ^ (K * R ^ 2)) ∧
            (R < 0 → Nat.card {g : Γ | dist o (ρ g o) ≤ R} = 0) := by
  intro hH
  obtain ⟨K, hK, hA⟩ := sofic_gaussian_action hH
  refine ⟨K, hK, fun Γ _ _ hΓ ι _ s c hgen hc1 hs1 hs2 => ?_⟩
  obtain ⟨X, hX, ρ, o, hsi, hsum, hbound⟩ := hA Γ hΓ ι s c hgen hc1 hs1 hs2
  have hK0 : 0 ≤ K := by linarith
  exact ⟨X, hX, ρ, o, hsi, hsum, hbound, fun R =>
    ⟨fun hR => card_ball_le_one_add_of_gaussian ρ o hK0 hsum hbound hR,
      fun hR => card_ball_eq_zero_of_neg ρ o hR⟩⟩

end

end P0028Cocycle
