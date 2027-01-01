module

public import P0059.Slope

@[expose] public section

namespace P0059

open MeasureTheory ProbabilityTheory B0172 B0172.Statements Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

def OnPropellerOrbit (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
    ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] propeller u v σ i

theorem real_symmDiff {s t : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : (γ).real (symmDiff s t) = (γ).real (s \ t) + (γ).real (t \ s) := by
  rw [symmDiff_def]
  exact measureReal_union disjoint_sdiff_sdiff (ht.diff hs)

theorem sum_real_diff_comm {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hP : IsPartition P) : ∑ i, (γ).real (P i \ A i) = ∑ i, (γ).real (A i \ P i) := by
  have h1 : ∀ i, (γ).real (A i \ P i) = (γ).real (A i) - (γ).real (A i ∩ P i) := fun i ↦ by
    rw [← measureReal_inter_add_sdiff (s := A i) (hP.1 i)]
    ring
  have h2 : ∀ i, (γ).real (P i \ A i) = (γ).real (P i) - (γ).real (A i ∩ P i) := fun i ↦ by
    rw [← measureReal_inter_add_sdiff (s := P i) (hA.1 i), Set.inter_comm]
    ring
  simp only [h1, h2, Finset.sum_sub_distrib, sum_real_eq_one hA, sum_real_eq_one hP]

theorem sum_real_symmDiff {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hP : IsPartition P) :
    ∑ i, (γ).real (symmDiff (A i) (P i)) = 2 * ∑ i, (γ).real (A i \ P i) := by
  simp only [real_symmDiff (hA.1 _) (hP.1 _), Finset.sum_add_distrib, sum_real_diff_comm hA hP]
  ring

theorem moment_sub_moment {S T : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hT : MeasurableSet T) : moment S - moment T = moment (S \ T) - moment (T \ S) := by
  have h1 := moment_diff_add (hS.inter hT) hS Set.inter_subset_left
  have h2 := moment_diff_add (hS.inter hT) hT Set.inter_subset_right
  have e1 : S \ (S ∩ T) = S \ T := Set.ext fun x ↦ by
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have e2 : T \ (S ∩ T) = T \ S := Set.ext fun x ↦ by
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  abel

theorem norm_moment_le_of_real_le {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    {b : ℝ} (hb : 0 ≤ b) (hE' : (γ).real E ≤ min 1 (b ^ 8 / 161280)) : ‖moment E‖ ≤ b := by
  have h0 : 0 ≤ (γ).real E := measureReal_nonneg
  have h1 : (γ).real E ^ 7 ≤ (γ).real E :=
    pow_le_of_le_one h0 (hE'.trans (min_le_left _ _)) (by norm_num)
  have h2 := norm_moment_pow_eight_le hE
  have h3 : ‖moment E‖ ^ 8 ≤ b ^ 8 := by
    have := hE'.trans (min_le_right _ _)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb (by norm_num)).1 h3

theorem noiseStabilitySlope_congr {A A' : Fin k → Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    (hρ : |ρ| < 1) (h : ∀ i, A i =ᵐ[γ] A' i) :
    noiseStabilitySlope ρ A = noiseStabilitySlope ρ A' := by
  have hm : ∀ i, moment (A i) = moment (A' i) := fun i ↦ setIntegral_congr_set (h i)
  unfold noiseStabilitySlope
  split_ifs
  · simp only [hm]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le ρ], by linarith [le_abs_self ρ]⟩
    have hi : (A i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[γ] (A' i).indicator 1 :=
      indicator_ae_eq_of_ae_eq_set (h i)
    rw [measureReal_congr (h i)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hi] with x hx
    rw [hx, ornsteinUhlenbeck_congr_ae hρ' hi x]

theorem propellerDistance_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (u v : EuclideanSpace ℝ (Fin n)) (huv : ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) :
    propellerDistance A ≤ ∑ i, (γ).real (A i \ propeller u v σ i) := by
  have hb2 : ∀ p : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
      ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}, BddBelow (Set.range fun σ : Fin 3 ↪ Fin k ↦
        ∑ i, (γ).real (A i \ propeller p.1.1 p.1.2 σ i)) := fun p ↦
    ⟨0, by rintro _ ⟨σ, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg⟩
  have hb1 : BddBelow (Set.range fun p : {p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) // ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0} ↦
        ⨅ σ : Fin 3 ↪ Fin k, ∑ i, (γ).real (A i \ propeller p.1.1 p.1.2 σ i)) :=
    ⟨0, by
      rintro _ ⟨p, rfl⟩
      exact Real.iInf_nonneg fun σ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg⟩
  exact (ciInf_le hb1 ⟨(u, v), huv⟩).trans (ciInf_le (hb2 ⟨(u, v), huv⟩) σ)

theorem onPropellerOrbit_of_propellerDistance_eq_zero (hd : 2 ≤ n) (hk : 3 ≤ k)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (h : propellerDistance A = 0) : OnPropellerOrbit A := by
  have hne1 := nonempty_orthonormal_pair hd
  have hne2 : Nonempty (Fin 3 ↪ Fin k) := ⟨Fin.castLEEmb hk⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hF : 9 / (8 * Real.pi) ≤ ∑ i, ‖moment (A i)‖ ^ 2 := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = η / (4 * k) := ⟨_, rfl⟩
    have hb : 0 < b := by rw [hb_def]; positivity
    have hδ : 0 < min 1 (b ^ 8 / 161280) := lt_min one_pos (by positivity)
    have h1 : propellerDistance A < min 1 (b ^ 8 / 161280) := h ▸ hδ
    rw [propellerDistance] at h1
    obtain ⟨⟨⟨u, v⟩, hu, hv, huv⟩, hp⟩ := exists_lt_of_ciInf_lt h1
    obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt hp
    have hσ' : ∑ i, (γ).real (A i \ propeller u v σ i) < min 1 (b ^ 8 / 161280) := hσ
    obtain ⟨hP, hPv⟩ := propeller_partition_value hu hv huv σ
    have hσ'' : ∑ i, (γ).real (propeller u v σ i \ A i) < min 1 (b ^ 8 / 161280) := by
      rw [sum_real_diff_comm hA hP]
      exact hσ'
    have hterm : ∀ i, ‖moment (propeller u v σ i)‖ ^ 2 - ‖moment (A i)‖ ^ 2 ≤ 2 * b := by
      intro i
      have hx : ‖moment (A i \ propeller u v σ i)‖ ≤ b :=
        norm_moment_le_of_real_le ((hA.1 i).diff (hP.1 i)) hb.le
          ((Finset.single_le_sum (f := fun j ↦ (γ).real (A j \ propeller u v σ j))
            (fun j _ ↦ measureReal_nonneg) (Finset.mem_univ i)).trans hσ'.le)
      have hy : ‖moment (propeller u v σ i \ A i)‖ ≤ b :=
        norm_moment_le_of_real_le ((hP.1 i).diff (hA.1 i)) hb.le
          ((Finset.single_le_sum (f := fun j ↦ (γ).real (propeller u v σ j \ A j))
            (fun j _ ↦ measureReal_nonneg) (Finset.mem_univ i)).trans hσ''.le)
      have hd : ‖moment (propeller u v σ i) - moment (A i)‖ ≤ 2 * b := by
        rw [moment_sub_moment (hP.1 i) (hA.1 i)]
        exact (norm_sub_le _ _).trans (by linarith)
      have hpa := norm_moment_le_phi_zero (hP.1 i)
      have haa := norm_moment_le_phi_zero (hA.1 i)
      have hphi := phi_zero_le_half
      have hsub := norm_sub_norm_le (moment (propeller u v σ i)) (moment (A i))
      have hp0 := norm_nonneg (moment (propeller u v σ i))
      have ha0 := norm_nonneg (moment (A i))
      have hd0 := norm_nonneg (moment (propeller u v σ i) - moment (A i))
      nlinarith [mul_nonneg (sub_nonneg.2 hsub) (add_nonneg hp0 ha0),
        mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 1 - ‖moment (propeller u v σ i)‖ -
          ‖moment (A i)‖)]
    have hs : ∑ i, (‖moment (propeller u v σ i)‖ ^ 2 - ‖moment (A i)‖ ^ 2) ≤
        ∑ _i : Fin k, 2 * b := Finset.sum_le_sum fun i _ ↦ hterm i
    rw [Finset.sum_sub_distrib, hPv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hkb : (k : ℝ) * (2 * b) = η / 2 := by
      rw [hb_def, show (k : ℝ) * (2 * (η / (4 * k))) = η / 2 * (k / k) by ring,
        div_self hkpos.ne', mul_one]
    linarith
  obtain ⟨-, u, v, σ, hu, hv, huv, hae⟩ :=
    (thm_propeller n k A hA).2 (le_antisymm (thm_propeller n k A hA).1 hF)
  exact ⟨u, v, σ, hu, hv, huv, hae⟩

theorem cor_distance : ∃ c ρ₀ : ℝ, 0 < c ∧ 0 < ρ₀ ∧ ∀ (d k : ℕ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin d))), 2 ≤ d → 3 ≤ k → IsPartition A →
    2 * propellerDistance A = ⨅ (p : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) //
        ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}) (σ : Fin 3 ↪ Fin k),
      ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        (symmDiff (A i) (propeller p.1.1 p.1.2 σ i)) ∧
    massOutsideThreeLargest A ≤ propellerDistance A ∧
    (propellerDistance A = 0 ↔ OnPropellerOrbit A) ∧
    (∀ (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), |ρ| ≤ min ρ₀ (1 / 2) →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      (noiseStabilitySlope ρ A = noiseStabilitySlope ρ (propeller u v σ) ↔
        OnPropellerOrbit A)) ∧
    ∀ (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), |ρ| ≤ ρ₀ →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      propellerDistance A ≤
          √((noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A) / c) ∧
        massOutsideThreeLargest A ≤
          ((noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A) / c) ^
            ((2 : ℝ) / 3) := by
  obtain ⟨c, ρ₀, hc, hρ₀, hB⟩ := thm_stability
  refine ⟨c, ρ₀, hc, hρ₀, fun d k A hd hk hA ↦ ?_⟩
  obtain ⟨hB1, -, -⟩ := hB d k A hd hk hA
  have hne1 := nonempty_orthonormal_pair hd
  have hne2 : Nonempty (Fin 3 ↪ Fin k) := ⟨Fin.castLEEmb hk⟩
  have hD0 := propellerDistance_nonneg hd hk A
  have hα0 := massOutsideThreeLargest_nonneg hk A
  have hgap : ∀ (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (σ : Fin 3 ↪ Fin k), |ρ| ≤ ρ₀ →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
      propellerDistance A ^ 2 ≤
          (noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A) / c ∧
        massOutsideThreeLargest A ^ ((3 : ℝ) / 2) ≤
          (noiseStabilitySlope ρ (propeller u v σ) - noiseStabilitySlope ρ A) / c := by
    intro ρ u v σ hρ hu hv huv
    have h := hB1 ρ u v σ hρ hu hv huv
    have hr := Real.rpow_nonneg hα0 ((3 : ℝ) / 2)
    have hs := sq_nonneg (propellerDistance A)
    constructor
    · rw [le_div_iff₀ hc]
      nlinarith
    · rw [le_div_iff₀ hc]
      nlinarith
  have hzero : propellerDistance A = 0 ↔ OnPropellerOrbit A := by
    refine ⟨onPropellerOrbit_of_propellerDistance_eq_zero hd hk hA, ?_⟩
    rintro ⟨u, v, σ, hu, hv, huv, hae⟩
    refine le_antisymm ((propellerDistance_le u v ⟨hu, hv, huv⟩ σ).trans_eq ?_) hD0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := (ae_eq_set.1 (hae i)).1
    simp [Measure.real, h0]
  refine ⟨?_, ?_, hzero, ?_, ?_⟩
  · rw [propellerDistance, Real.mul_iInf_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    funext p
    rw [Real.mul_iInf_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    funext σ
    rw [sum_real_symmDiff hA (propeller_partition_value p.2.1 p.2.2.1 p.2.2.2 σ).1]
  · refine le_ciInf fun p ↦ le_ciInf fun σ ↦ ?_
    have hbdd : BddBelow (Set.range fun J : {J : Finset (Fin k) // J.card = 3} ↦
        ∑ i ∈ J.1ᶜ, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)) :=
      ⟨0, by rintro _ ⟨J, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg⟩
    refine (ciInf_le hbdd ⟨Finset.univ.map σ, by simp⟩).trans ?_
    calc ∑ i ∈ (Finset.univ.map σ)ᶜ, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)
        = ∑ i ∈ (Finset.univ.map σ)ᶜ, (stdGaussian (EuclideanSpace ℝ (Fin d))).real
            (A i \ propeller p.1.1 p.1.2 σ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : ∀ j, σ j ≠ i := fun j hj ↦ by
            rw [Finset.mem_compl, Finset.mem_map] at hi
            exact hi ⟨j, Finset.mem_univ j, hj⟩
          rw [propeller_apply_of_notMem _ _ σ hi', Set.sdiff_empty]
      _ ≤ ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real
            (A i \ propeller p.1.1 p.1.2 σ i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
  · intro ρ u v σ hρ hu hv huv
    have hρ1 : |ρ| < 1 := (hρ.trans (min_le_right _ _)).trans_lt (by norm_num)
    constructor
    · intro heq
      have h := (hgap ρ u v σ (hρ.trans (min_le_left _ _)) hu hv huv).1
      rw [heq, sub_self, zero_div] at h
      exact hzero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg _)))
    · rintro ⟨u', v', σ', hu', hv', huv', hae⟩
      rw [noiseStabilitySlope_congr hρ1 hae]
      exact noiseStabilitySlope_propeller_eq hu' hv' huv' hu hv huv σ' σ ρ
  · intro ρ u v σ hρ hu hv huv
    obtain ⟨h1, h2⟩ := hgap ρ u v σ hρ hu hv huv
    refine ⟨?_, ?_⟩
    · have := Real.abs_le_sqrt h1
      rwa [abs_of_nonneg hD0] at this
    · have e : massOutsideThreeLargest A =
          (massOutsideThreeLargest A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_mul hα0]
        norm_num
      exact e.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg hα0 _) h2 (by norm_num))

end P0059
