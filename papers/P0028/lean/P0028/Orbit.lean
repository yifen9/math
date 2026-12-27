module

public import P0028.Theorems

@[expose] public section

namespace P0028

open B0039 B0039.Statements

noncomputable section

theorem ncard_le_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) (R : ℝ) :
    ({g : Γ | dist o (ρ g o) ≤ R}.ncard : ℝ) ≤ (2 : ℝ) ^ (K * (1 + R ^ 2)) := by
  classical
  have hfin := finite_of_gaussian ρ o hK hsum hbound R
  set S := hfin.toFinset with hSdef
  have hS : ∀ g ∈ S, (2 : ℝ) ^ (-K * R ^ 2) ≤ (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    intro g hg
    rw [hSdef, Set.Finite.mem_toFinset] at hg
    have h0 : 0 ≤ dist o (ρ g o) := dist_nonneg
    have h1 : dist o (ρ g o) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hg 2
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : (S.card : ℝ) * (2 : ℝ) ^ (-K * R ^ 2) ≤
      ∑ g ∈ S, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    have := Finset.card_nsmul_le_sum S _ _ hS
    rwa [nsmul_eq_mul] at this
  have h3 : ∑ g ∈ S, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤
      ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) :=
    hsum.sum_le_tsum S (fun g _ => by positivity)
  have hc : ({g : Γ | dist o (ρ g o) ≤ R}.ncard) = S.card := Set.ncard_eq_toFinset_card _ hfin
  have hpos : 0 < (2 : ℝ) ^ (-K * R ^ 2) := by positivity
  have e : (2 : ℝ) ^ (K * (1 + R ^ 2)) = (2 : ℝ) ^ K / (2 : ℝ) ^ (-K * R ^ 2) := by
    rw [← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  rw [hc, e, le_div_iff₀ hpos]
  linarith

theorem stabilizer_eq {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) :
    {g : Γ | ρ g o = o} = {g : Γ | dist o (ρ g o) ≤ 0} := by
  ext g
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dist_le_zero, eq_comm]

theorem kernel_subset_stabilizer {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) :
    {g : Γ | ρ g = 1} ⊆ {g : Γ | ρ g o = o} := by
  intro g hg
  rw [Set.mem_ofPred_eq] at hg ⊢
  exact (congrArg (fun e : X ≃ᵢ X => e o) hg).trans rfl

theorem stabilizer_bound_of_gaussian {Γ : Type} [Group Γ] {X : Type} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X) {K : ℝ} (hK : 0 ≤ K)
    (hsum : Summable fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2))
    (hbound : ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K) :
    {g : Γ | ρ g o = o}.Finite ∧ ({g : Γ | ρ g o = o}.ncard : ℝ) ≤ (2 : ℝ) ^ K ∧
      {g : Γ | ρ g = 1}.Finite ∧ ({g : Γ | ρ g = 1}.ncard : ℝ) ≤ (2 : ℝ) ^ K := by
  have hfin : {g : Γ | ρ g o = o}.Finite := by
    rw [stabilizer_eq]
    exact finite_of_gaussian ρ o hK hsum hbound 0
  have hst : ({g : Γ | ρ g o = o}.ncard : ℝ) ≤ (2 : ℝ) ^ K := by
    have h := ncard_le_of_gaussian ρ o hK hsum hbound 0
    rw [show K * (1 + (0 : ℝ) ^ 2) = K by ring] at h
    rwa [stabilizer_eq]
  have hsub := kernel_subset_stabilizer ρ o
  refine ⟨hfin, hst, hfin.subset hsub, le_trans ?_ hst⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem cor_orbit_count : NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
          (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          (∀ R : ℝ, {g : Γ | dist o (ρ g o) ≤ R}.Finite ∧
            ({g : Γ | dist o (ρ g o) ≤ R}.ncard : ℝ) ≤ (2 : ℝ) ^ (K * (1 + R ^ 2))) ∧
          {g : Γ | ρ g o = o}.Finite ∧ ({g : Γ | ρ g o = o}.ncard : ℝ) ≤ (2 : ℝ) ^ K ∧
          {g : Γ | ρ g = 1}.Finite ∧ ({g : Γ | ρ g = 1}.ncard : ℝ) ≤ (2 : ℝ) ^ K := by
  intro hH
  obtain ⟨K, hK, h⟩ := thm_sofic_gaussian_action hH
  refine ⟨K, hK, ?_⟩
  intro Γ _ _ hΓ ι _ s c hgen hc hs hs'
  obtain ⟨X, hX, ρ, o, h1, h2, h3⟩ := h Γ hΓ ι s c hgen hc hs hs'
  have hK0 : 0 ≤ K := by linarith
  exact ⟨X, hX, ρ, o, h1, fun R => ⟨finite_of_gaussian ρ o hK0 h2 h3 R,
    ncard_le_of_gaussian ρ o hK0 h2 h3 R⟩, stabilizer_bound_of_gaussian ρ o hK0 h2 h3⟩

end

end P0028
