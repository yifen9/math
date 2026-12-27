module

public import P0027.Theorems

@[expose] public section

namespace P0027

open B0062 B0062.Statements Matrix GroupApproximation

noncomputable section

def sepFun {K : Type*} [CommRing K] {G : Type*} [Group G]
    (g : elementaryGroup (Fin 4) (MonoidAlgebra K G)) : ℝ :=
  (8 : ℝ)⁻¹ * (((entryCount (matrixOf g - 1) : ℕ) : ℝ) ^ 2)⁻¹

theorem sepFun_one {K : Type*} [CommRing K] {G : Type*} [Group G] :
    sepFun (1 : elementaryGroup (Fin 4) (MonoidAlgebra K G)) = 0 := by
  simp [sepFun, entryCount, matrixOf_one]

theorem cor_separation {K : Type*} [CommRing K] {k : Type*} [Field k] {G : Type*} [Group G]
    (f : K →+* k) (hf : Function.Injective f) (hG : IsSofic G) :
    (∀ g : elementaryGroup (Fin 4) (MonoidAlgebra K G), g ≠ 1 → 0 < sepFun g) ∧
    ∀ (F : Finset (elementaryGroup (Fin 4) (MonoidAlgebra K G))) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (θ : elementaryGroup (Fin 4) (MonoidAlgebra K G) → GL (Fin (4 * m)) k),
        0 < m ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin (4 * m)) (Fin (4 * m)) k) -
          (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) *
            (θ h : Matrix (Fin (4 * m)) (Fin (4 * m)) k)).rank : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)) ∧
        ∀ g ∈ F, g ≠ 1 → sepFun g * ((4 * m : ℕ) : ℝ) ≤
          (((θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) - 1).rank : ℝ) := by
  classical
  choose ω hωv hωm hω1 using exists_word_eq (K := K) (G := G)
  refine ⟨fun g hg => ?_, fun F ε hε => ?_⟩
  · unfold sepFun
    have h1 := one_le_entryCount (matrixOf_sub_one_ne_zero hg)
    have h2 : (0 : ℝ) < ((entryCount (matrixOf g - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    positivity
  set cB : elementaryGroup (Fin 4) (MonoidAlgebra K G) →
      elementaryGroup (Fin 4) (MonoidAlgebra K G) → ℕ :=
    fun g h => wordCost (ω (g * h)) + wordCost (ω g ++ ω h) with hcB
  set uA : elementaryGroup (Fin 4) (MonoidAlgebra K G) → Finset G :=
    fun g => wordSupport (ω g) ∪ entrySupport (matrixOf g - 1) ∪
      (entrySupport (matrixOf g - 1) ×ˢ entrySupport (matrixOf g - 1)).image
        (fun vw => vw.2⁻¹ * vw.1) with huA
  set uB : elementaryGroup (Fin 4) (MonoidAlgebra K G) →
      elementaryGroup (Fin 4) (MonoidAlgebra K G) → Finset G :=
    fun g h => wordSupport (ω (g * h)) ∪ wordSupport (ω g ++ ω h) with huB
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      N = ∑ g ∈ F, wordCost (ω g) + ∑ g ∈ F, ∑ h ∈ F, cB g h := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ∑ g ∈ F, entryCount (matrixOf g - 1) + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset G,
      E = F.biUnion uA ∪ F.biUnion fun g => F.biUnion (uB g) := ⟨_, rfl⟩
  have hNg : ∀ g ∈ F, wordCost (ω g) ≤ N := by
    intro g hg
    have h1 : wordCost (ω g) ≤ ∑ g ∈ F, wordCost (ω g) :=
      Finset.single_le_sum (f := fun g => wordCost (ω g)) (fun _ _ => Nat.zero_le _) hg
    rw [hN]
    omega
  have hNgh : ∀ g ∈ F, ∀ h ∈ F, wordCost (ω (g * h)) ≤ N ∧ wordCost (ω g ++ ω h) ≤ N := by
    intro g hg h hh
    have h1 := Finset.single_le_sum (f := cB g) (fun _ _ => Nat.zero_le _) hh
    have h2 := Finset.single_le_sum (f := fun g => ∑ h ∈ F, cB g h)
      (fun _ _ => Nat.zero_le _) hg
    have h3 : cB g h = wordCost (ω (g * h)) + wordCost (ω g ++ ω h) := by rw [hcB]
    constructor <;> rw [hN] <;> omega
  have hTg : ∀ g ∈ F, entryCount (matrixOf g - 1) ≤ T := by
    intro g hg
    have h1 : entryCount (matrixOf g - 1) ≤ ∑ g ∈ F, entryCount (matrixOf g - 1) :=
      Finset.single_le_sum (f := fun g => entryCount (matrixOf g - 1)) (fun _ _ => Nat.zero_le _) hg
    rw [hT]
    omega
  have hEg : ∀ g ∈ F, uA g ⊆ E := fun g hg x hx => by
    rw [hE]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩)
  have hEgh : ∀ g ∈ F, ∀ h ∈ F, uB g h ⊆ E := fun g hg h hh x hx => by
    rw [hE]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨h, hh, hx⟩⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := by
      rw [hT]
      omega
    exact_mod_cast this
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ,
      ε' = min (ε / ((N : ℝ) + 1)) ((4 * (T : ℝ) ^ 2 * ((N : ℝ) + 2))⁻¹) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by
    rw [hε']
    exact lt_min (by positivity) (by positivity)
  have hε'1 : ε' ≤ ε / ((N : ℝ) + 1) := by
    rw [hε']
    exact min_le_left _ _
  have hε'2 : ε' ≤ (4 * (T : ℝ) ^ 2 * ((N : ℝ) + 2))⁻¹ := by
    rw [hε']
    exact min_le_right _ _
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ := hG E ε' hε'pos
  have hd0 : 0 ≤ ε' * (m : ℝ) := by positivity
  have hunit : ∀ g, wordModel f σ (ω g) * wordModel f σ (negWord (ω g)) = 1 :=
    fun g => wordModel_mul_negWord f σ hσ1 _ (hωv g)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) k ≃ₐ[k]
      Matrix (Fin (4 * m)) (Fin (4 * m)) k,
      Φ = Matrix.reindexAlgEquiv k k finProdFinEquiv := ⟨_, rfl⟩
  have hrank : ∀ M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) k, (Φ M).rank = M.rank := by
    intro M
    rw [hΦ, Matrix.coe_reindexAlgEquiv]
    exact Matrix.rank_reindex _ _ M
  have hNε : (N : ℝ) * ε' ≤ ε := by
    have h2 : ε' * ((N : ℝ) + 1) ≤ ε := by
      have := mul_le_mul_of_nonneg_right hε'1 hNpos.le
      rwa [div_mul_cancel₀ _ hNpos.ne'] at this
    nlinarith [hε'pos]
  refine ⟨m, fun g => ⟨Φ (wordModel f σ (ω g)), Φ (wordModel f σ (negWord (ω g))),
    by rw [← map_mul, hunit g, map_one],
    by rw [← map_mul, mul_eq_one_comm.mp (hunit g), map_one]⟩,
    hm, ?_, ?_, ?_⟩
  · apply Units.ext
    show Φ (wordModel f σ (ω 1)) = 1
    rw [hω1 1 rfl, wordModel_nil, map_one]
  · intro g hg h hh
    show (((Φ (wordModel f σ (ω (g * h))) - Φ (wordModel f σ (ω g)) *
      Φ (wordModel f σ (ω h))).rank : ℕ) : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)
    rw [← map_mul, ← map_sub, hrank, ← wordModel_append]
    have hW : wordMat (ω (g * h)) = wordMat (ω g ++ ω h) := by
      rw [wordMat_append, hωm, hωm, hωm, matrixOf_mul]
    have hsub := hEgh g hg h hh
    rw [huB] at hsub
    have hb := rank_wordModel_sub_wordModel_le f σ hσ1 E (ε' * m) hd0 hdef N (ω (g * h))
      (ω g ++ ω h) hW (fun x hx => hsub (Finset.mem_union_left _ hx))
      (fun x hx => hsub (Finset.mem_union_right _ hx)) (hNgh g hg h hh).1 (hNgh g hg h hh).2
    have h8 : (N : ℝ) * (ε' * m) ≤ ε * m := by
      have := mul_le_mul_of_nonneg_right hNε (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    have hεm : 0 ≤ ε * (m : ℝ) := by positivity
    push_cast
    linarith
  · intro g hg hg1
    show (8 : ℝ)⁻¹ * (((entryCount (matrixOf g - 1) : ℕ) : ℝ) ^ 2)⁻¹ * ((4 * m : ℕ) : ℝ) ≤
      (((Φ (wordModel f σ (ω g)) - 1).rank : ℕ) : ℝ)
    rw [← map_one Φ, ← map_sub, hrank]
    have hsub := hEg g hg
    rw [huA] at hsub
    have hlow := rank_wordModel_sub_one_ge f hf σ hσ1 E (ε' * m) hd0 hdef hfix N (ω g)
      (matrixOf g) (hωm g) (matrixOf_sub_one_ne_zero hg1)
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun v hv w hw => hsub (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩))) (hNg g hg)
    rw [Fintype.card_fin] at hlow
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((entryCount (matrixOf g - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← ha] at hlow ⊢
    have ha1 : (1 : ℝ) ≤ a := by
      rw [ha]
      exact_mod_cast one_le_entryCount (matrixOf_sub_one_ne_zero hg1)
    have haT : a ≤ (T : ℝ) := by
      rw [ha]
      exact_mod_cast hTg g hg
    have hapos : 0 < a := by linarith
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (a ^ 2)⁻¹ := ⟨_, rfl⟩
    rw [← hu] at hlow ⊢
    have hu0 : 0 ≤ u := by
      rw [hu]
      positivity
    have hε'3 : ((N : ℝ) + 2) * ε' ≤ 4⁻¹ * u := by
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h2 : ((N : ℝ) + 2) * ε' ≤ (4 * (T : ℝ) ^ 2)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hε'2 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)
        rwa [mul_comm (4 * (T : ℝ) ^ 2) ((N : ℝ) + 2), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hN2, one_mul] at this
      have h3 : (4 * (T : ℝ) ^ 2)⁻¹ ≤ 4⁻¹ * u := by
        rw [hu, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have := pow_le_pow_left₀ hapos.le haT 2
        linarith
      linarith
    have hum : 0 ≤ u * m := by positivity
    have h4 : ((N : ℝ) + 2) * ε' * m ≤ 4⁻¹ * u * m :=
      mul_le_mul_of_nonneg_right hε'3 (Nat.cast_nonneg m)
    push_cast
    linarith

end

end P0027
