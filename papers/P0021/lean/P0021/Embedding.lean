module

public import P0021.Chains

@[expose] public section

namespace P0021

open Filter Topology B0080 GroupApproximation MonoidAlgebra

noncomputable section

theorem support_one_apply_subset (p : ℕ) [Fact p.Prime] (P : Type) [Group P] (a b : Fin 3) :
    (((1 : Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) P)) a b).coeff.support : Set P) ⊆
      {1} := by
  rw [Matrix.one_apply]
  split_ifs
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    intro x hx
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  · intro x hx
    simp at hx

theorem iInf_kernelChain_of_residualChain (p : ℕ) [Fact p.Prime] (P : Type) [Group P]
    {L : ℕ → Subgroup P} (hL : IsResidualChain L) : ⨅ j, kernelChain p P L hL.1 j = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  have hfin : (insert 1 (⋃ a : Fin 3, ⋃ b : Fin 3,
      ((matrixEntry p P g a b).coeff.support : Set P))).Finite :=
    (Set.finite_iUnion fun a => Set.finite_iUnion fun b =>
      (matrixEntry p P g a b).coeff.support.finite_toSet).insert 1
  obtain ⟨j, hj⟩ := (hL.eventually_injOn hfin).exists
  have := hL.1 j
  have hk : g ∈ (reductionHom p P (L j)).ker := hg j
  rw [mem_ker_reductionHom] at hk
  refine ext_matrixEntry p P fun a b => ?_
  have h1 : matrixEntry p P g a b =
      (1 : Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) P)) a b := by
    refine eq_of_mapDomain_eq p P hj ?_ ?_ ?_
    · intro x hx
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hx⟩⟩)
    · intro x hx
      have hx1 : x = 1 := support_one_apply_subset p P a b hx
      rw [hx1]
      exact Set.mem_insert _ _
    · rw [hk a b, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · exact (mapDomain_one _).symm
      · exact (mapDomain_zero _).symm
  rw [h1]
  rfl

def rootElement (p : ℕ) [Fact p.Prime] (P : Type) [Group P] (r : MonoidAlgebra (ZMod p) P)
    (hr : augmentation (ZMod p) P r = 0) : augmentationKernel p P :=
  ⟨⟨elementaryUnit (0 : Fin 3) 1 (by decide) r, elementaryUnit_mem (0 : Fin 3) 1 (by decide) r⟩, by
    show _ ∈ (elementaryGroupMap (augmentation (ZMod p) P)).ker
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change elementaryMatrixUnitMap (augmentation (ZMod p) P)
      (elementaryUnit (0 : Fin 3) 1 (by decide) r) = 1
    rw [elementaryMatrixUnitMap_elementaryUnit, hr, elementaryUnit_zero]⟩

def rootVector (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P)
    (v : Fin n → ZMod p) : MonoidAlgebra (ZMod p) P :=
  ∑ i, MonoidAlgebra.single (g i) (v i) - MonoidAlgebra.single 1 (∑ i, v i)

theorem augmentation_rootVector (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ}
    (g : Fin n → P) (v : Fin n → ZMod p) :
    augmentation (ZMod p) P (rootVector p P g v) = 0 := by
  simp only [rootVector, map_sub, map_sum, augmentation_single, sub_self]

theorem rootVector_add (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P)
    (v w : Fin n → ZMod p) :
    rootVector p P g (v + w) = rootVector p P g v + rootVector p P g w := by
  simp only [rootVector, Pi.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  abel

theorem rootVector_zero (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P) :
    rootVector p P g 0 = 0 := by
  simp only [rootVector, Pi.zero_apply, MonoidAlgebra.single_zero, Finset.sum_const_zero,
    sub_self]

theorem coeff_rootVector (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P)
    (hg : Function.Injective g) (h1 : ∀ i, g i ≠ 1) (v : Fin n → ZMod p) (i : Fin n) :
    (rootVector p P g v).coeff (g i) = v i := by
  classical
  simp [rootVector, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, hg.eq_iff, (h1 i).symm]

def rootHom (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P) :
    Multiplicative (Fin n → ZMod p) →* augmentationKernel p P where
  toFun v := rootElement p P (rootVector p P g (Multiplicative.toAdd v))
    (augmentation_rootVector p P g (Multiplicative.toAdd v))
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change elementaryUnit (0 : Fin 3) 1 (by decide)
      (rootVector p P g (Multiplicative.toAdd 1)) = 1
    rw [toAdd_one, rootVector_zero, elementaryUnit_zero]
  map_mul' v w := by
    apply Subtype.ext
    apply Subtype.ext
    change elementaryUnit (0 : Fin 3) 1 (by decide)
      (rootVector p P g (Multiplicative.toAdd (v * w))) =
      elementaryUnit (0 : Fin 3) 1 (by decide) (rootVector p P g (Multiplicative.toAdd v)) *
        elementaryUnit (0 : Fin 3) 1 (by decide) (rootVector p P g (Multiplicative.toAdd w))
    rw [elementaryUnit_mul, toAdd_mul, rootVector_add]

theorem rootHom_injective (p : ℕ) [Fact p.Prime] (P : Type) [Group P] {n : ℕ} (g : Fin n → P)
    (hg : Function.Injective g) (h1 : ∀ i, g i ≠ 1) : Function.Injective (rootHom p P g) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  have h : elementaryUnit (0 : Fin 3) 1 (by decide)
      (rootVector p P g (Multiplicative.toAdd v)) =
      (1 : (Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) P))ˣ) :=
    congrArg (fun x : augmentationKernel p P =>
      ((x : elementaryGroup (Fin 3) (MonoidAlgebra (ZMod p) P)) :
        (Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod p) P))ˣ)) hv
  rw [← elementaryUnit_zero (R := MonoidAlgebra (ZMod p) P) (0 : Fin 3) 1 (by decide)] at h
  have h0 := elementaryUnit_injective (0 : Fin 3) 1 (by decide) h
  have hv0 : Multiplicative.toAdd v = 0 := funext fun i => by
    have hc := coeff_rootVector p P g hg h1 (Multiplicative.toAdd v) i
    rw [h0] at hc
    exact hc.symm.trans rfl
  exact Multiplicative.toAdd.injective (hv0.trans toAdd_one.symm)

theorem augmentationKernel_elementaryAbelian (p : ℕ) [Fact p.Prime] (P : Type) [Group P] (n : ℕ)
    (g : Fin n → P) (hg : Function.Injective g) (h1 : ∀ i, g i ≠ 1) :
    ∃ H : Subgroup (augmentationKernel p P), Nonempty (H ≃* Multiplicative (Fin n → ZMod p)) :=
  ⟨(rootHom p P g).range, ⟨(MonoidHom.ofInjective (rootHom_injective p P g hg h1)).symm⟩⟩

theorem augmentationKernel_elementaryAbelian_of_infinite (p : ℕ) [Fact p.Prime] (P : Type)
    [Group P] [Infinite P] (n : ℕ) :
    ∃ H : Subgroup (augmentationKernel p P), Nonempty (H ≃* Multiplicative (Fin n → ZMod p)) := by
  refine augmentationKernel_elementaryAbelian p P n
    (fun i => Infinite.natEmbedding P (i : ℕ) * (Infinite.natEmbedding P n)⁻¹) ?_ ?_
  · intro i j h
    exact Fin.ext ((Infinite.natEmbedding P).injective (mul_right_cancel h))
  · intro i h
    exact absurd ((Infinite.natEmbedding P).injective (mul_inv_eq_one.mp h)) (Nat.ne_of_lt i.isLt)

theorem exists_kazhdan_embedding_augmentationKernel (p : ℕ) [Fact p.Prime] (F : Type) [Group F]
    [Group.FG F] :
    ∃ (P : Type) (_ : Group P) (κ : F →* P) (ι : F →* augmentationKernel p P), Group.FG P ∧
      Function.Injective κ ∧ HasPropertyT (augmentationKernel p P) ∧ Function.Injective ι ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup (augmentationKernel p P), IsResidualChain c' ∧
          (∀ j, ∃ e, (c' j).index = p ^ e) ∧ ∀ j, (c' j).comap ι = c j := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG F)
  refine ⟨wreathSubgroup S, inferInstance, diagonalEmbedding hS,
    diagonalUnitEmbedding p (wreathSubgroup S) (diagonalEmbedding hS)
      (diagonalEmbedding_mem_commutator hS),
    inferInstance, diagonalEmbedding_injective hS,
    hasPropertyT_of_real (hasKazhdanPropertyT_augmentationKernel p _),
    diagonalUnitEmbedding_injective p _ _ _ (diagonalEmbedding_injective hS), ?_⟩
  intro c hc hidx
  obtain ⟨L, hL, hidxL, hcomap, -⟩ := exists_residualChain hS hp hc hidx
  refine ⟨kernelChain p (wreathSubgroup S) L hL.1,
    ⟨kernelChain_normal p _ L hL.1, fun j => ⟨?_⟩, kernelChain_antitone p _ hL,
      iInf_kernelChain_of_residualChain p _ hL⟩,
    index_kernelChain p _ hL hidxL, fun j => ?_⟩
  · obtain ⟨e, he⟩ := index_kernelChain p _ hL hidxL j
    rw [he]
    exact pow_ne_zero _ hp.ne_zero
  · rw [comap_kernelChain, hcomap]

theorem thm_rank_elementaryAbelian : ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G)
    (a b : ℕ) (A : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G)) (c c' : ℕ → Subgroup G),
    Group.FG G ∧ HasPropertyT G ∧ IsResidualChain c ∧ IsResidualChain c' ∧
    (∀ j, ∃ e, (c j).index = p ^ e) ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
    Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 (b : ℝ)) ∧
    (∀ j, normalizedRank A (c' j) ≤ (b : ℝ) - 1) ∧
    (∃ L : ℝ, Tendsto (fun j => normalizedRank A (c' j)) atTop (𝓝 L)) ∧
    ∀ n : ℕ, ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (Fin n → ZMod p)) := by
  intro p _
  have : CharP (ZMod p) (Lueck.Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, p₁, -, terms⟩, ⟨c₂, h₂, p₂⟩, -⟩ :=
    (Lueck.Setting.ofPrime p).exists_counterexample (ZMod p)
  have hr : Nonempty (Fin r) := by
    rcases r with _ | r
    · exfalso
      have hall : ∀ (H : Subgroup (FreeGroup (Fin 0))) (y : FreeGroup (Fin 0)), y ∈ H := by
        intro H y
        induction y using FreeGroup.induction_on with
        | one => exact H.one_mem
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul x y hx hy => exact H.mul_mem hx hy
      have htop : ∀ H : Subgroup (FreeGroup (Fin 0)), H = ⊤ := fun H =>
        eq_top_iff.mpr fun y _ => hall H y
      have h0 := ge_of_tendsto' h₂ fun j =>
        show (1 : ℝ) ≤ Lueck.normalizedNullity M (c₂.term j) by
          convert terms j using 2
          exact (htop _).trans (htop _).symm
      norm_num at h0
    · exact ⟨0⟩
  obtain ⟨P, _, κ, ι, hfg, hκ, hT, -, hchain⟩ :=
    exists_kazhdan_embedding_augmentationKernel p (FreeGroup (Fin r))
  have : Infinite P := Infinite.of_injective κ hκ
  obtain ⟨d₁, hd₁, hi₁, hc₁⟩ := hchain c₁.term (isResidualChain_term c₁) p₁
  obtain ⟨d₂, hd₂, hi₂, hc₂⟩ := hchain c₂.term (isResidualChain_term c₂) p₂
  refine ⟨augmentationKernel p P, inferInstance, a, b, M.map fun x => x.mapDomain ι, d₂, d₁,
    inferInstance, hT, hd₂, hd₁, hi₂, hi₁, ?_, fun j => ?_, ⟨b - L, ?_⟩,
    fun n => augmentationKernel_elementaryAbelian_of_infinite p P n⟩
  · rw [funext (normalizedRank_map_chain ι M c₂ d₂ hd₂ hc₂)]
    simpa using h₂.const_sub (b : ℝ)
  · rw [normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁]
    linarith [terms j]
  · rw [funext (normalizedRank_map_chain ι M c₁ d₁ hd₁ hc₁)]
    exact h₁.const_sub (b : ℝ)

end

end P0021
