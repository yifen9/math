module

public import P0032.Theorems

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements Filter Topology

noncomputable section

universe u v w w₁ w₂

section Common

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem cor_hyperfinite_iff_of_tendsto [Fintype K] [FiniteDimensional K R]
    (M : ℕ → FinMod.{u, v, w₁} K R) (N : ℕ → FinMod.{u, v, w₂} K R)
    (hM : ∀ n, 0 < (M n).dim) (hN : ∀ n, 0 < (N n).dim)
    (h : ∀ A : Mat R, Tendsto (fun n => normRank (M n) A - normRank (N n) A) atTop (𝓝 0)) :
    Hyperfinite (Set.range M) ↔ Hyperfinite (Set.range N) := by
  refine ⟨thm_transfer K R M N hM hN h, thm_transfer K R N M hN hM fun A => ?_⟩
  have h1 := (h A).neg
  simp only [neg_sub, neg_zero] at h1
  exact h1

theorem cor_hyperfinite_iff_of_common_limit [Fintype K] [FiniteDimensional K R]
    (M : ℕ → FinMod.{u, v, w₁} K R) (N : ℕ → FinMod.{u, v, w₂} K R)
    (hM : ∀ n, 0 < (M n).dim) (hN : ∀ n, 0 < (N n).dim) (l : Mat R → ℝ)
    (hMl : ∀ A : Mat R, Tendsto (fun n => normRank (M n) A) atTop (𝓝 (l A)))
    (hNl : ∀ A : Mat R, Tendsto (fun n => normRank (N n) A) atTop (𝓝 (l A))) :
    Hyperfinite (Set.range M) ↔ Hyperfinite (Set.range N) :=
  cor_hyperfinite_iff_of_tendsto M N hM hN fun A => by
    have h1 := (hMl A).sub (hNl A)
    rwa [sub_self] at h1

end Common

def expLimit (K : Type u) [Field K] [Fintype K] (A : Mat (K × ↥(kronecker K 12))) : ℝ :=
  rinf K (Mat.map (phi0 K) (Mat.map Prod.snd A))

theorem cor_exp_limit (K : Type u) [Field K] [Fintype K] :
    (∃ E : ℕ → FinMod.{u, u, u} K (K × ↥(kronecker K 12)), (∀ n, 0 < (E n).dim) ∧
      ∀ A, Tendsto (fun n => normRank (E n) A) atTop (𝓝 (expLimit K A))) ∧
    ∀ N : ℕ → FinMod.{u, u, w} K (K × ↥(kronecker K 12)), (∀ n, 0 < (N n).dim) →
      ¬ (Hyperfinite (Set.range N) ∧
        ∀ A, Tendsto (fun n => normRank (N n) A) atTop (𝓝 (expLimit K A))) := by
  let E : ℕ → FinMod.{u, u, u} K (K × ↥(kronecker K 12)) :=
    fun n => kmodR (expMats K (subseq K n))
  have hE : ∀ n, 0 < (E n).dim := fun n => by
    show 0 < (kmodR (expMats K (subseq K n))).dim
    rw [kmodR_dim]
    simp [nk]
  have hlim : ∀ A, Tendsto (fun n => normRank (E n) A) atTop (𝓝 (expLimit K A)) := by
    rintro ⟨a, b, B⟩
    exact tendsto_kmodR K B
  refine ⟨⟨E, hE, hlim⟩, fun N hN hNH => ?_⟩
  obtain ⟨hH, hNl⟩ := hNH
  have hEH : Hyperfinite (Set.range E) :=
    (cor_hyperfinite_iff_of_common_limit N E hN hE (expLimit K) hNl hlim).1 hH
  have hns : Tendsto (fun n => nk (subseq K n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) (subseq_spec K).1.tendsto_atTop
  exact not_hyperfinite (fun n => nk (subseq K n)) hns (fun n => expMats K (subseq K n))
    (fun n => expMats_spec K (subseq K n)) hEH

section Param

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem eventually_close_of_testable [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)))
    {p : FinMod.{u, v, w} K R → ℝ} (hp : IsStableParameter p) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Mat R → ℝ) → ℝ, ∀ (M : ℕ → FinMod.{u, v, w} K R) (l : Mat R → ℝ),
      Tendsto (fun i => (M i).dim) atTop atTop →
      (∀ A, Tendsto (fun i => normRank (M i) A) atTop (𝓝 (l A))) →
      ∀ᶠ i in atTop, |G l - p (M i)| ≤ ε := by
  obtain ⟨δ, t, T, n, F, hδ, -, hF⟩ := thm_testable.{u, v, w} K R hall p hp ε hε
  refine ⟨fun l => F fun j => l (T j), fun M l hdim hlim => ?_⟩
  have h1 : ∀ᶠ i in atTop, n ≤ (M i).dim := hdim.eventually_ge_atTop n
  have h2 : ∀ᶠ i in atTop, ∀ j, |l (T j) - normRank (M i) (T j)| ≤ δ := by
    rw [Filter.eventually_all]
    intro j
    have h3 := (hlim (T j)).eventually (Metric.closedBall_mem_nhds (l (T j)) hδ)
    filter_upwards [h3] with i hi
    rw [Real.dist_eq, abs_sub_comm] at hi
    exact hi
  filter_upwards [h1, h2] with i hi1 hi2
  exact hF (M i) hi1 _ hi2

theorem cor_parameter_converges [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)))
    {p : FinMod.{u, v, w} K R → ℝ} (hp : IsStableParameter p)
    (M : ℕ → FinMod.{u, v, w} K R) (l : Mat R → ℝ)
    (hdim : Tendsto (fun i => (M i).dim) atTop atTop)
    (hlim : ∀ A, Tendsto (fun i => normRank (M i) A) atTop (𝓝 (l A))) :
    ∃ x : ℝ, Tendsto (fun i => p (M i)) atTop (𝓝 x) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨G, hG⟩ := eventually_close_of_testable hall hp (by positivity : 0 < ε / 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hG M l hdim hlim)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := abs_le.mp (hN i hi)
  have h2 := abs_le.mp (hN N le_rfl)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem cor_parameter_limit_eq [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)))
    {p : FinMod.{u, v, w} K R → ℝ} (hp : IsStableParameter p)
    (M M' : ℕ → FinMod.{u, v, w} K R) (l : Mat R → ℝ)
    (hdim : Tendsto (fun i => (M i).dim) atTop atTop)
    (hdim' : Tendsto (fun i => (M' i).dim) atTop atTop)
    (hlim : ∀ A, Tendsto (fun i => normRank (M i) A) atTop (𝓝 (l A)))
    (hlim' : ∀ A, Tendsto (fun i => normRank (M' i) A) atTop (𝓝 (l A)))
    {x x' : ℝ} (hx : Tendsto (fun i => p (M i)) atTop (𝓝 x))
    (hx' : Tendsto (fun i => p (M' i)) atTop (𝓝 x')) : x = x' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨G, hG⟩ := eventually_close_of_testable hall hp (half_pos hε)
  have h1 : |G l - x| ≤ ε / 2 :=
    le_of_tendsto ((tendsto_const_nhds.sub hx).abs) (hG M l hdim hlim)
  have h2 : |G l - x'| ≤ ε / 2 :=
    le_of_tendsto ((tendsto_const_nhds.sub hx').abs) (hG M' l hdim' hlim')
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem cor_parameter_common_limit [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)))
    {p : FinMod.{u, v, w} K R → ℝ} (hp : IsStableParameter p)
    (M M' : ℕ → FinMod.{u, v, w} K R) (l : Mat R → ℝ)
    (hdim : Tendsto (fun i => (M i).dim) atTop atTop)
    (hdim' : Tendsto (fun i => (M' i).dim) atTop atTop)
    (hlim : ∀ A, Tendsto (fun i => normRank (M i) A) atTop (𝓝 (l A)))
    (hlim' : ∀ A, Tendsto (fun i => normRank (M' i) A) atTop (𝓝 (l A))) :
    ∃ x : ℝ, Tendsto (fun i => p (M i)) atTop (𝓝 x) ∧
      Tendsto (fun i => p (M' i)) atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := cor_parameter_converges hall hp M l hdim hlim
  obtain ⟨x', hx'⟩ := cor_parameter_converges hall hp M' l hdim' hlim'
  have h := cor_parameter_limit_eq hall hp M M' l hdim hdim' hlim hlim' hx hx'
  subst h
  exact ⟨x, hx, hx'⟩

def homParam (A : FinMod.{u, v, w₁} K R) (M : FinMod.{u, v, w} K R) : ℝ :=
  (finrank K (A.carrier →ₗ[R] M.carrier) : ℝ) / M.dim

def homProbe [FiniteDimensional K R] (A : FinMod.{u, v, w₁} K R) : Mat R :=
  toMat (homMat (Module.finBasis K R)
    (code (Module.finBasis K R) (Module.finBasis K A.carrier)))

theorem homParam_eq [FiniteDimensional K R] (A : FinMod.{u, v, w₁} K R)
    (M : FinMod.{u, v, w} K R) (hM : 0 < M.dim) :
    homParam A M = A.dim - normRank M (homProbe A) := by
  have h := finrank_hom_add_rankOn (Y := M.carrier) (Module.finBasis K R)
    (Module.finBasis K A.carrier)
  rw [Fintype.card_fin] at h
  have h' : (finrank K (A.carrier →ₗ[R] M.carrier) : ℝ) +
      (rankOn K M.carrier (homMat (Module.finBasis K R)
        (code (Module.finBasis K R) (Module.finBasis K A.carrier))) : ℝ) =
      (A.dim : ℝ) * M.dim := by
    exact_mod_cast h
  have hM' : (M.dim : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold homParam homProbe
  rw [normRank_toMat, eq_sub_iff_add_eq, ← add_div, h', mul_div_assoc, div_self hM', mul_one]

theorem cor_hom_testable [FiniteDimensional K R] (A : FinMod.{u, v, w₁} K R) :
    IsTestable (fun M : FinMod.{u, v, w} K R => homParam A M) := by
  intro ε hε
  refine ⟨ε, 1, fun _ => homProbe A, 1, fun x => A.dim - x 0, hε, le_rfl, fun M hM x hx => ?_⟩
  show |(A.dim : ℝ) - x 0 - homParam A M| ≤ ε
  rw [homParam_eq A M hM,
    show (A.dim : ℝ) - x 0 - (A.dim - normRank M (homProbe A)) =
      -(x 0 - normRank M (homProbe A)) by ring, abs_neg]
  exact hx 0

theorem homParam_zero (A : FinMod.{u, v, w₁} K R) (M : FinMod.{u, v, w} K R) (hM : M.dim = 0) :
    homParam A M = 0 := by
  unfold homParam
  rw [hM, Nat.cast_zero, div_zero]

theorem cor_hom_stable [FiniteDimensional K R] (A : FinMod.{u, v, w₁} K R) :
    IsStableParameter (fun M : FinMod.{u, v, w} K R => homParam A M) := by
  have hnn : ∀ M : FinMod.{u, v, w} K R, 0 ≤ homParam A M := fun M => by
    unfold homParam
    positivity
  refine ⟨⟨A.dim, fun M => ?_⟩, fun M N he => ?_, fun ε hε => ?_, fun M => ⟨homParam A M, ?_⟩⟩
  · show |homParam A M| ≤ A.dim
    rw [abs_of_nonneg (hnn M)]
    rcases Nat.eq_zero_or_pos M.dim with h | h
    · rw [homParam_zero A M h]
      positivity
    · rw [homParam_eq A M h]
      linarith [normRank_nonneg M (homProbe A)]
  · obtain ⟨e⟩ := he
    show homParam A M = homParam A N
    have hd : M.dim = N.dim := (e.restrictScalars K).finrank_eq
    rcases Nat.eq_zero_or_pos M.dim with h | h
    · rw [homParam_zero A M h, homParam_zero A N (hd ▸ h)]
    · have hr : normRank M (homProbe A) = normRank N (homProbe A) := by
        rw [normRank_eq, normRank_eq, rankOn_congr e, hd]
      rw [homParam_eq A M h, homParam_eq A N (hd ▸ h), hr]
  · obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((homProbe A).2.1 : ℝ) + 1 := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hcdef]
      positivity
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 2) (ε / (c * 2)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδdef]
      exact lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := by
      rw [hδdef]
      exact min_le_left _ _
    have hδ2 : δ ≤ ε / (c * 2) := by
      rw [hδdef]
      exact min_le_right _ _
    refine ⟨δ, hδ0, fun M P hP => ?_⟩
    show |homParam A M - homParam A (M.ofSubmodule P)| < ε
    have hPM : finrank K P ≤ M.dim := Submodule.finrank_le (P.restrictScalars K)
    rcases Nat.eq_zero_or_pos M.dim with h | h
    · have hP0 : (M.ofSubmodule P).dim = 0 := by
        show finrank K P = 0
        omega
      rw [homParam_zero A M h, homParam_zero A _ hP0, sub_zero, abs_zero]
      exact hε
    · have hd : (0 : ℝ) < M.dim := by exact_mod_cast h
      have hhalf : (1 / 2 : ℝ) * M.dim ≤ (1 - δ) * M.dim :=
        mul_le_mul_of_nonneg_right (by linarith) hd.le
      have hPpos : 0 < finrank K P := by
        have h' : (0 : ℝ) < finrank K P := by linarith
        exact_mod_cast h'
      have hsub := normRank_submodule_sub M P hPpos (homProbe A)
      rw [homParam_eq A M h, homParam_eq A (M.ofSubmodule P) hPpos,
        show (A.dim : ℝ) - normRank M (homProbe A) -
            (A.dim - normRank (M.ofSubmodule P) (homProbe A)) =
          -(normRank M (homProbe A) - normRank (M.ofSubmodule P) (homProbe A)) by ring, abs_neg]
      have hfrac : ((M.dim : ℝ) - finrank K P) / M.dim ≤ ε / (c * 2) := by
        rw [div_le_iff₀ hd]
        nlinarith
      calc |normRank M (homProbe A) - normRank (M.ofSubmodule P) (homProbe A)|
          ≤ ((homProbe A).2.1 + 1) * (M.dim - finrank K P) / M.dim := hsub
        _ = c * (((M.dim : ℝ) - finrank K P) / M.dim) := by
          rw [hcdef]
          ring
        _ ≤ c * (ε / (c * 2)) := mul_le_mul_of_nonneg_left hfrac hc0.le
        _ = ε / 2 := by rw [mul_div_assoc', mul_div_mul_left ε 2 hc0.ne']
        _ < ε := by linarith
  · rcases Nat.eq_zero_or_pos M.dim with h | h
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
      have hk : (M.pow k).dim = 0 := by
        show finrank K (Fin k → M.carrier) = 0
        rw [Module.finrank_pi_fintype]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (Nat.mul_eq_zero.mpr (Or.inr h))
      show homParam A M = homParam A (M.pow k)
      rw [homParam_zero A M h, homParam_zero A _ hk]
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
      have hkd : 0 < (M.pow k).dim := by
        show 0 < finrank K (Fin k → M.carrier)
        rw [Module.finrank_pi_fintype]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_pos hk h
      show homParam A M = homParam A (M.pow k)
      rw [homParam_eq A M h, homParam_eq A _ hkd, normRank_pow M hk]

end Param

end

end P0032
