module

public import P0027Minors.Theorems
public import B0061.MinorCount

@[expose] public section

namespace P0027Minors

open B0062 B0062.Statements Matrix GroupApproximation

noncomputable section

def elMat {K : Type*} [CommRing K] {G : Type*} [Group G] (g : EL 4 (MonoidAlgebra K G)) :
    Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G) :=
  ((g : GL (Fin 4) (MonoidAlgebra K G)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G))

def sepWeight {K : Type*} [CommRing K] {G : Type*} [Group G]
    (g : EL 4 (MonoidAlgebra K G)) : ℝ :=
  (8 : ℝ)⁻¹ * (((entryCount (elMat g - 1) : ℕ) : ℝ) ^ 2)⁻¹

theorem elMat_mul {K : Type*} [CommRing K] {G : Type*} [Group G]
    (g h : EL 4 (MonoidAlgebra K G)) : elMat (g * h) = elMat g * elMat h := rfl

theorem elMat_one {K : Type*} [CommRing K] {G : Type*} [Group G] :
    elMat (1 : EL 4 (MonoidAlgebra K G)) = 1 := rfl

theorem elMat_sub_one_ne_zero {K : Type*} [CommRing K] {G : Type*} [Group G]
    {g : EL 4 (MonoidAlgebra K G)} (hg : g ≠ 1) : elMat g - 1 ≠ 0 := by
  intro h
  apply hg
  apply Subtype.ext
  apply Units.ext
  rw [sub_eq_zero] at h
  exact h

theorem sepWeight_pos {K : Type*} [CommRing K] {G : Type*} [Group G]
    {g : EL 4 (MonoidAlgebra K G)} (hg : g ≠ 1) : 0 < sepWeight g := by
  have h1 := one_le_entryCount (elMat_sub_one_ne_zero hg)
  have h2 : (0 : ℝ) < ((entryCount (elMat g - 1) : ℕ) : ℝ) := by exact_mod_cast h1
  unfold sepWeight
  positivity

theorem sepWeight_one {K : Type*} [CommRing K] {G : Type*} [Group G] :
    sepWeight (1 : EL 4 (MonoidAlgebra K G)) = 0 := by
  simp [sepWeight, elMat_one, entryCount]

theorem exists_word_EL {K : Type*} [CommRing K] {G : Type*} [Group G]
    (g : EL 4 (MonoidAlgebra K G)) :
    ∃ ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G), IsValidWord ω ∧ wordMat ω = elMat g := by
  have hg : (g : GL (Fin 4) (MonoidAlgebra K G)) ∈
      elementaryGroup (Fin 4) (MonoidAlgebra K G) := by
    rw [← EL_eq_elementaryGroup]
    exact g.2
  exact exists_word hg

theorem exists_wordModel {K : Type*} [CommRing K] {k : Type*} [Field k] {G : Type*} [Group G]
    [DecidableEq G] (f : K →+* k) (hf : Function.Injective f) (hG : IsSofic G)
    (ω : EL 4 (MonoidAlgebra K G) → List (Fin 4 × Fin 4 × MonoidAlgebra K G))
    (hωv : ∀ g, IsValidWord (ω g)) (hωm : ∀ g, wordMat (ω g) = elMat g) (hω1 : ω 1 = [])
    (F : Finset (EL 4 (MonoidAlgebra K G))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)) (θ : EL 4 (MonoidAlgebra K G) → GL (Fin (4 * m)) k),
      0 < m ∧ σ 1 = 1 ∧ θ 1 = 1 ∧
      (∀ g, (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (wordModel f σ (ω g))) ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin (4 * m)) (Fin (4 * m)) k) -
        (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) *
          (θ h : Matrix (Fin (4 * m)) (Fin (4 * m)) k)).rank : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)) ∧
      ∀ g ∈ F, g ≠ 1 → sepWeight g * ((4 * m : ℕ) : ℝ) ≤
        (((θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) - 1).rank : ℝ) := by
  classical
  set cB : EL 4 (MonoidAlgebra K G) → EL 4 (MonoidAlgebra K G) → ℕ :=
    fun g h => wordCost (ω (g * h)) + wordCost (ω g ++ ω h) with hcB
  set uA : EL 4 (MonoidAlgebra K G) → Finset G :=
    fun g => wordSupport (ω g) ∪ entrySupport (elMat g - 1) ∪
      (entrySupport (elMat g - 1) ×ˢ entrySupport (elMat g - 1)).image
        (fun vw => vw.2⁻¹ * vw.1) with huA
  set uB : EL 4 (MonoidAlgebra K G) → EL 4 (MonoidAlgebra K G) → Finset G :=
    fun g h => wordSupport (ω (g * h)) ∪ wordSupport (ω g ++ ω h) with huB
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      N = ∑ g ∈ F, wordCost (ω g) + ∑ g ∈ F, ∑ h ∈ F, cB g h := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ∑ g ∈ F, entryCount (elMat g - 1) + 1 := ⟨_, rfl⟩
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
  have hTg : ∀ g ∈ F, entryCount (elMat g - 1) ≤ T := by
    intro g hg
    have h1 : entryCount (elMat g - 1) ≤ ∑ g ∈ F, entryCount (elMat g - 1) :=
      Finset.single_le_sum (f := fun g => entryCount (elMat g - 1)) (fun _ _ => Nat.zero_le _) hg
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
  refine ⟨m, σ, fun g => ⟨Φ (wordModel f σ (ω g)), Φ (wordModel f σ (negWord (ω g))),
    by rw [← map_mul, hunit g, map_one],
    by rw [← map_mul, mul_eq_one_comm.mp (hunit g), map_one]⟩,
    hm, hσ1, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    show Φ (wordModel f σ (ω 1)) = 1
    rw [hω1, wordModel_nil, map_one]
  · intro g
    show Φ (wordModel f σ (ω g)) = _
    rw [hΦ, Matrix.coe_reindexAlgEquiv]
  · intro g hg h hh
    show (((Φ (wordModel f σ (ω (g * h))) - Φ (wordModel f σ (ω g)) *
      Φ (wordModel f σ (ω h))).rank : ℕ) : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)
    rw [← map_mul, ← map_sub, hrank, ← wordModel_append]
    have hW : wordMat (ω (g * h)) = wordMat (ω g ++ ω h) := by
      rw [wordMat_append, hωm, hωm, hωm, elMat_mul]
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
    show (8 : ℝ)⁻¹ * (((entryCount (elMat g - 1) : ℕ) : ℝ) ^ 2)⁻¹ * ((4 * m : ℕ) : ℝ) ≤
      (((Φ (wordModel f σ (ω g)) - 1).rank : ℕ) : ℝ)
    rw [← map_one Φ, ← map_sub, hrank]
    have hsub := hEg g hg
    rw [huA] at hsub
    have hlow := rank_wordModel_sub_one_ge f hf σ hσ1 E (ε' * m) hd0 hdef hfix N (ω g)
      (elMat g) (hωm g) (elMat_sub_one_ne_zero hg1)
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun v hv w hw => hsub (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩))) (hNg g hg)
    rw [Fintype.card_fin] at hlow
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((entryCount (elMat g - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← ha] at hlow ⊢
    have ha1 : (1 : ℝ) ≤ a := by
      rw [ha]
      exact_mod_cast one_le_entryCount (elMat_sub_one_ne_zero hg1)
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

theorem blk_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k] (p q : Fin 4)
    (A : Matrix ι ι k) (a b : Fin 4) (x y : ι) :
    blk p q A (a, x) (b, y) = if a = p ∧ b = q then A x y else 0 := by
  by_cases ha : a = p
  · by_cases hb : b = q
    · subst ha
      subst hb
      simp [blk, blockInj, blockProj, Matrix.mul_apply]
    · simp [blk, blockInj, blockProj, Matrix.mul_apply, hb]
  · simp [blk, blockInj, blockProj, Matrix.mul_apply, ha]

theorem reindex_wordModel_single {R : Type*} [CommRing R] {k : Type*} [Field k] (f : R →+* k)
    {m : ℕ} (σ : V → Equiv.Perm (Fin m)) (hσ : σ 1 = 1) (i j : Fin 4) (hij : i ≠ j) (u : V)
    (ε : ℤ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (wordModel f σ [(i, j, MonoidAlgebra.single u (ε : R))]) =
      B0139.Statements.blockSubstitution k σ
        (1 + Matrix.single i j (MonoidAlgebra.single u ε)) := by
  have hw : wordModel f σ [(i, j, MonoidAlgebra.single u (ε : R))] =
      1 + blk i j (permModel f σ (MonoidAlgebra.single u (ε : R))) := by
    rw [wordModel_singleton]
    exact blockModel_elementary f σ hσ i j _
  ext a b
  obtain ⟨⟨a1, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b1, y⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [B0139.blockSubstitution_apply k σ hσ i j hij u ε a1 b1 x y, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hw,
    Matrix.add_apply, blk_apply, permModel_single, Matrix.smul_apply, pmat_apply, map_intCast,
    smul_eq_mul, Matrix.one_apply]
  congr 1
  · by_cases h1 : a1 = b1
    · subst h1
      by_cases h2 : x = y
      · subst h2
        simp
      · simp [h2, Ne.symm h2]
    · simp [h1]
  · by_cases h3 : a1 = i ∧ b1 = j
    · obtain ⟨rfl, rfl⟩ := h3
      simp
    · have h3' : ¬ (i = a1 ∧ j = b1) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
      simp [h3, h3']

theorem exists_generatorWord {R : Type*} [CommRing R] [Nontrivial R]
    (g : EL 4 (MonoidAlgebra R V)) :
    ∃ ω : List (Fin 4 × Fin 4 × MonoidAlgebra R V), IsValidWord ω ∧ wordMat ω = elMat g ∧
      (g = 1 → ω = []) ∧ (g ∈ B0139.Statements.elementaryGenerators R →
        ∃ (i j : Fin 4) (u : V) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
          ω = [(i, j, MonoidAlgebra.single u (ε : R))]) := by
  by_cases hS : g ∈ B0139.Statements.elementaryGenerators R
  · obtain ⟨i, j, r, hij, hr, hgm⟩ := hS
    obtain ⟨u, ε, hε, rfl⟩ : ∃ (u : V) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
        r = MonoidAlgebra.single u (ε : R) := by
      rcases hr with rfl | rfl | ⟨w, -, rfl | rfl | rfl | rfl⟩
      · exact ⟨1, 1, Or.inl rfl, by rw [Int.cast_one, MonoidAlgebra.one_def]⟩
      · exact ⟨1, -1, Or.inr rfl, by
          rw [Int.cast_neg, Int.cast_one, MonoidAlgebra.one_def, B0139.neg_monoidAlgebra_single]⟩
      · exact ⟨w, 1, Or.inl rfl, by rw [Int.cast_one, MonoidAlgebra.of_apply]⟩
      · exact ⟨w, -1, Or.inr rfl, by
          rw [Int.cast_neg, Int.cast_one, MonoidAlgebra.of_apply, B0139.neg_monoidAlgebra_single]⟩
      · exact ⟨w⁻¹, 1, Or.inl rfl, by rw [Int.cast_one, MonoidAlgebra.of_apply]⟩
      · exact ⟨w⁻¹, -1, Or.inr rfl, by
          rw [Int.cast_neg, Int.cast_one, MonoidAlgebra.of_apply, B0139.neg_monoidAlgebra_single]⟩
    refine ⟨[(i, j, MonoidAlgebra.single u (ε : R))], ?_, ?_, ?_,
      fun _ => ⟨i, j, u, ε, hij, hε, rfl⟩⟩
    · intro e he
      rw [List.mem_singleton] at he
      rw [he]
      exact hij
    · rw [wordMat_singleton]
      exact hgm.symm
    · intro h1
      subst h1
      exfalso
      have h3 : (1 : Matrix (Fin 4) (Fin 4) (MonoidAlgebra R V)) +
          Matrix.single i j (MonoidAlgebra.single u (ε : R)) = 1 + 0 := by
        rw [add_zero]
        exact hgm.symm
      have h4 := congrArg (fun M => M i j) (add_left_cancel h3)
      simp only [Matrix.single_apply_same, Matrix.zero_apply] at h4
      have h6 := congrArg (fun r => r.coeff u) h4
      rcases hε with rfl | rfl <;> simp [MonoidAlgebra.coeff_single] at h6
  · obtain ⟨ω, hω, hωm⟩ := exists_word_EL g
    by_cases h1 : g = 1
    · refine ⟨[], fun e he => by simp at he, ?_, fun _ => rfl, fun h => absurd h hS⟩
      rw [h1, wordMat_nil, elMat_one]
    · exact ⟨ω, hω, hωm, fun h => absurd h h1, fun h => absurd h hS⟩

theorem rankModels_generatorMinors {R : Type*} [CommRing R] [Nontrivial R] {k : Type*} [Field k]
    (f : R →+* k) (hf : Function.Injective f) (F : Finset (EL 4 (MonoidAlgebra R V))) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (m : ℕ) (θ : EL 4 (MonoidAlgebra R V) → GL (Fin (4 * m)) k), 0 < m ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin (4 * m)) (Fin (4 * m)) k) -
        (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) *
          (θ h : Matrix (Fin (4 * m)) (Fin (4 * m)) k)).rank : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)) ∧
      (∀ g ∈ F, g ≠ 1 → sepWeight g * ((4 * m : ℕ) : ℝ) ≤
        (((θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) - 1).rank : ℝ)) ∧
      ∀ g ∈ B0139.Statements.elementaryGenerators R,
        B0034.Statements.minorCount (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) = 20 ^ m ∧
        ∀ I J, B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J ≠ 0 →
          B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = 1 ∨
            B0034.Statements.minor (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) I J = -1 := by
  classical
  choose ω hωv hωm hω1 hωS using exists_generatorWord (R := R)
  obtain ⟨m, σ, θ, hm, hσ1, hθ1, hθ, hdef, hsep⟩ :=
    exists_wordModel f hf isSofic_V ω hωv hωm (hω1 1 rfl) F ε hε
  refine ⟨m, θ, hm, hθ1, hdef, hsep, fun g hg => ?_⟩
  obtain ⟨i, j, u, e, hij, he, hωg⟩ := hωS g hg
  have hM : (θ g : Matrix (Fin (4 * m)) (Fin (4 * m)) k) =
      B0139.Statements.blockSubstitution k σ
        (1 + Matrix.single i j (MonoidAlgebra.single u e)) := by
    rw [hθ g, hωg]
    exact reindex_wordModel_single f σ hσ1 i j hij u e
  rw [hM]
  exact B0139.minorCount_blockSubstitution_single k σ hσ1 i j hij u e he

end

end P0027Minors
