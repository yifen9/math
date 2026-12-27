module

public import P0035.Schreier

@[expose] public section

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

theorem cayley_small_range {G : Type} [Group G] [Fintype G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : (m : ℝ) ≤ 2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2) :
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i = 0 → w i = 0) ∧
      ((univ.filter fun i => w i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
        (1 - ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) ≤ ∑ i, w i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) := by
  refine ⟨hw, fun _ h => h, ?_, fun H _ _ _ π v => ?_⟩
  · refine le_trans ?_ hm
    have h := card_le_univ (univ.filter fun i => w i ≠ 0)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  · have h0 : 0 ≤ ∑ i, w i * ‖π (s i) v - v‖ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    constructor <;> nlinarith

theorem card_filter_lt_pairs (n : ℕ) :
    ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) = n * (n - 1) / 2 := by
  have hsw : (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card :=
    card_nbij' Prod.swap Prod.swap (fun p hp => by simpa using hp) (fun p hp => by simpa using hp)
      (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)
  have hne : (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * n - n := by
    have e : (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (univ : Finset (Fin n)).offDiag := by
      ext p
      simp [mem_offDiag]
    rw [e, offDiag_card, card_univ, Fintype.card_fin]
  have hu : (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
        (univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ne_iff_lt_or_gt
  have hd : Disjoint (univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  rw [hu, card_union_of_disjoint hd, hsw] at hne
  have hn : n ≤ n * n := Nat.le_mul_self n
  set c := (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card
  have h2 : c * 2 + n = n * n := by
    generalize n * n = k at hne hn ⊢
    omega
  have h3 : ((c * 2 + n : ℕ) : ℝ) = ((n * n : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  rw [eq_div_iff two_ne_zero]
  linear_combination h3

theorem quantum_small_range {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) {ε : ℝ}
    (hε : 0 ≤ ε) (hn : (n : ℝ) * (n - 1) / 2 ≤ 2 ^ 76 * n * Real.log n / ε ^ 2) :
    (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = 0 → w i j = 0) ∧
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 p.2 ≠ 0).card : ℝ) ≤
        2 ^ 76 * n * Real.log n / ε ^ 2 ∧
      ∀ d : ℕ,
        (quantumCutHamiltonian n d w - (1 - ε) • quantumCutHamiltonian n d w).PosSemidef ∧
        ((1 + ε) • quantumCutHamiltonian n d w - quantumCutHamiltonian n d w).PosSemidef := by
  refine ⟨hw, fun _ _ h => h, ?_, fun d => ?_⟩
  · refine le_trans ?_ hn
    rw [← card_filter_lt_pairs n]
    have hsub : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 p.2 ≠ 0) ⊆
        univ.filter fun p : Fin n × Fin n => p.1 < p.2 :=
      fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
    exact_mod_cast card_le_card hsub
  · have hS : ∀ v : (Fin n → Fin d) → ℂ,
        0 ≤ ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          w p.1 p.2 * (2⁻¹ * ∑ x, ‖v (x ∘ Equiv.swap p.1 p.2) - v x‖ ^ 2) :=
      fun v => sum_nonneg fun p _ =>
        mul_nonneg (hw _ _) (mul_nonneg (by norm_num) (sum_nonneg fun x _ => sq_nonneg _))
    have hH := isHermitian_quantumCutHamiltonian n d w
    constructor
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        (hH.sub (hH.smul (star_trivial (1 - ε)))) fun v => ?_
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, Complex.real_smul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      nlinarith [hS v]
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        ((hH.smul (star_trivial (1 + ε))).sub hH) fun v => ?_
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        quadratic_quantumCutHamiltonian, Complex.real_smul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      nlinarith [hS v]

theorem connectivityParameter_le {r : ℕ} {n : Type*} [Fintype n] (α : ℝ)
    (A : Fin r → Matrix n n ℝ) : connectivityParameter α A ≤ r + 1 := by
  unfold connectivityParameter
  refine Nat.sInf_le fun T hT => absurd hT ?_
  have h := card_le_univ T
  rw [Fintype.card_fin] at h
  omega

theorem quantumCutHamiltonian_eq_zero {n d : ℕ} (hd : d ≤ 1) (w : Fin n → Fin n → ℝ) :
    quantumCutHamiltonian n d w = 0 := by
  have hs : Subsingleton (Fin n → Fin d) :=
    ⟨fun x y => funext fun k => Fin.ext (by have := (x k).isLt; have := (y k).isLt; omega)⟩
  have h1 : ∀ i j : Fin n, swapOperator n d i j = 1 := by
    intro i j
    ext x y
    rw [swapOperator, of_apply, ite_eq_left (@Subsingleton.elim _ hs _ _), Matrix.one_apply,
      ite_eq_left (@Subsingleton.elim _ hs _ _)]
  simp only [quantumCutHamiltonian, h1, sub_self, smul_zero, sum_const_zero]

theorem permutationLaplacian_swap {n d : ℕ} (i j : Fin n) :
    (permutationLaplacian (Equiv.swap i j) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) =
      (2 : ℂ) • (1 - swapOperator n d i j) := by
  ext x y
  have h : (x = y ∘ Equiv.swap i j) = (y = x ∘ Equiv.swap i j) := by
    apply propext
    constructor
    · intro h
      rw [h, comp_swap_comp_swap]
    · intro h
      rw [h, comp_swap_comp_swap]
  simp only [permutationLaplacian, swapOperator, of_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  simp only [h]
  split_ifs <;> norm_num

theorem cor_cayley_symmetric {G : Type} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hsσ : ∀ i, s (σ i) = (s i)⁻¹) (hwσ : ∀ i, w (σ i) = w i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      (∀ i, w' (σ i) = w' i) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 77 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
        (1 - ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) ≤ ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ∧
        ∑ i, w' i * ‖π (s i) v - v‖ ^ 2 ≤ (1 + ε) * (∑ i, w i * ‖π (s i) v - v‖ ^ 2) := by
  classical
  obtain ⟨u, hu0, hus, huc, hud⟩ := thm_cayley_sparsifiers G hN m s w hw ε hε0 hε1
  let e : Equiv.Perm (Fin m) := Function.Involutive.toPerm σ hσ
  refine ⟨fun i => (u i + u (σ i)) / 2, fun i => div_nonneg (add_nonneg (hu0 i) (hu0 (σ i)))
    zero_le_two, fun i hi => ?_, fun i => ?_, ?_, fun H _ _ _ π v => ?_⟩
  · show (u i + u (σ i)) / 2 = 0
    rw [hus i hi, hus (σ i) ((hwσ i).trans hi)]
    norm_num
  · show (u (σ i) + u (σ (σ i))) / 2 = (u i + u (σ i)) / 2
    rw [hσ i, add_comm]
  · have hsub : (univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0) ⊆
        (univ.filter fun i => u i ≠ 0) ∪ (univ.filter fun i => u i ≠ 0).image σ := by
      intro i hi
      have hne := (mem_filter.mp hi).2
      by_cases h : u i = 0
      · refine mem_union_right _ (mem_image.mpr ⟨σ i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hσ i⟩)
        intro h'
        rw [h, h'] at hne
        norm_num at hne
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (univ.filter fun i => u i ≠ 0)
      ((univ.filter fun i => u i ≠ 0).image σ)
    have h3 := card_image_le (s := univ.filter fun i => u i ≠ 0) (f := σ)
    have h4 : (univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card ≤
        (univ.filter fun i => u i ≠ 0).card + (univ.filter fun i => u i ≠ 0).card := by
      omega
    have h5 : ((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card : ℝ) ≤
        ((univ.filter fun i => u i ≠ 0).card : ℝ) + (univ.filter fun i => u i ≠ 0).card := by
      exact_mod_cast h4
    calc ((univ.filter fun i => (u i + u (σ i)) / 2 ≠ 0).card : ℝ)
        ≤ 2 * (2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2) := by linarith
      _ = 2 ^ 77 * Real.log (Fintype.card G) / ε ^ 2 := by ring
  · have hinv : ∀ g : G, ‖π g⁻¹ v - v‖ = ‖π g v - v‖ := by
      intro g
      have h1 : π g (π g⁻¹ v) = v := by
        rw [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
      calc ‖π g⁻¹ v - v‖ = ‖π g (π g⁻¹ v - v)‖ := ((π g).norm_map _).symm
        _ = ‖π g v - v‖ := by rw [map_sub, h1, norm_sub_rev]
    have hre : ∑ i, u (σ i) * ‖π (s i) v - v‖ ^ 2 = ∑ i, u i * ‖π (s i) v - v‖ ^ 2 := by
      rw [← Equiv.sum_comp e (fun i => u (σ i) * ‖π (s i) v - v‖ ^ 2)]
      refine sum_congr rfl fun i _ => ?_
      show u (σ (σ i)) * ‖π (s (σ i)) v - v‖ ^ 2 = u i * ‖π (s i) v - v‖ ^ 2
      rw [hσ i, hsσ i, hinv]
    have heq : ∑ i, (u i + u (σ i)) / 2 * ‖π (s i) v - v‖ ^ 2 =
        ∑ i, u i * ‖π (s i) v - v‖ ^ 2 := by
      have h : ∑ i, (u i + u (σ i)) / 2 * ‖π (s i) v - v‖ ^ 2 =
          (∑ i, u i * ‖π (s i) v - v‖ ^ 2 + ∑ i, u (σ i) * ‖π (s i) v - v‖ ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun i _ => by ring
      rw [h, hre]
      ring
    simp only [heq]
    exact hud H π v

theorem one_le_connectivityParameter {r : ℕ} {n : Type*} [Fintype n] (α : ℝ)
    (A : Fin r → Matrix n n ℝ) :
    1 ≤ connectivityParameter α A ∧ connectivityParameter α A ≤ r + 1 := by
  refine ⟨?_, connectivityParameter_le α A⟩
  unfold connectivityParameter
  refine le_csInf ⟨r + 1, fun T hT => absurd hT ?_⟩ fun k hk => ?_
  · have h := card_le_univ T
    rw [Fintype.card_fin] at h
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · obtain ⟨i, hi, -⟩ := hk ∅ (Nat.zero_le _)
      exact (notMem_empty i hi).elim
    · exact hpos

theorem exists_exact_reweighting {G : Type*} [Group G] [Fintype G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      (univ.filter fun i => w' i ≠ 0).card ≤ Fintype.card G - 1 ∧
      ∀ d : G → ℝ, IsNegativeType d → ∑ i, w' i * d (s i) = ∑ i, w i * d (s i) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : G → Finset (Fin m), ∀ g j, j ∈ S g ↔ s j = g ∧ w j ≠ 0 :=
    ⟨fun g => univ.filter fun j => s j = g ∧ w j ≠ 0, fun g j => by simp⟩
  obtain ⟨W, hW⟩ : ∃ W : G → ℝ, ∀ g, W g = ∑ j ∈ univ.filter (fun j => s j = g), w j :=
    ⟨_, fun g => rfl⟩
  set w' : Fin m → ℝ := fun i =>
    if s i ≠ 1 ∧ i ∈ S (s i) ∧ ∀ j ∈ S (s i), i ≤ j then W (s i) else 0 with hw'
  have hcond : ∀ i, w' i ≠ 0 → s i ≠ 1 ∧ i ∈ S (s i) ∧ ∀ j ∈ S (s i), i ≤ j := by
    intro i hi
    by_contra h
    exact hi (by simp only [hw']; rw [ite_eq_right h])
  refine ⟨w', fun i => ?_, fun i hi => ?_, ?_, fun d hd => ?_⟩
  · simp only [hw']
    split_ifs
    · rw [hW]
      exact sum_nonneg fun j _ => hw j
    · exact le_rfl
  · by_contra h
    exact ((hS _ _).mp (hcond i h).2.1).2 hi
  · have hmaps : ∀ i ∈ univ.filter (fun i => w' i ≠ 0), s i ∈ univ.erase (1 : G) := by
      intro i hi
      exact mem_erase.mpr ⟨(hcond i (mem_filter.mp hi).2).1, mem_univ _⟩
    have hinj : ∀ i ∈ univ.filter (fun i => w' i ≠ 0), ∀ j ∈ univ.filter (fun i => w' i ≠ 0),
        s i = s j → i = j := by
      intro i hi j hj hij
      obtain ⟨-, hiS, himin⟩ := hcond i (mem_filter.mp hi).2
      obtain ⟨-, hjS, hjmin⟩ := hcond j (mem_filter.mp hj).2
      rw [hij] at hiS himin
      exact le_antisymm (himin j hjS) (hjmin i hiS)
    have hc := card_le_card_of_injOn s
      (fun i hi => Finset.mem_coe.mpr (hmaps i (Finset.mem_coe.mp hi)))
      (fun i hi j hj hij => hinj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij)
    rw [card_erase_of_mem (mem_univ _), card_univ] at hc
    exact hc
  · rw [← sum_fiberwise univ s (fun i => w' i * d (s i)),
      ← sum_fiberwise univ s (fun i => w i * d (s i))]
    refine sum_congr rfl fun g _ => ?_
    have e : ∀ z : Fin m → ℝ, ∑ i ∈ univ.filter (fun i => s i = g), z i * d (s i) =
        (∑ i ∈ univ.filter (fun i => s i = g), z i) * d g := fun z => by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [e, e]
    by_cases hg : g = 1
    · rw [hg, hd.1, mul_zero, mul_zero]
    congr 1
    by_cases hne : (S g).Nonempty
    · obtain ⟨i0, hm, hmin0⟩ : ∃ i0 ∈ S g, ∀ j ∈ S g, i0 ≤ j :=
        ⟨(S g).min' hne, min'_mem _ _, fun j hj => min'_le _ _ hj⟩
      have hs0 : s i0 = g := ((hS g i0).mp hm).1
      rw [sum_eq_single_of_mem i0 (mem_filter.mpr ⟨mem_univ _, hs0⟩) ?_]
      · simp only [hw']
        rw [ite_eq_left ⟨by rw [hs0]; exact hg, by rw [hs0]; exact hm, by rw [hs0]; exact hmin0⟩,
          hW, hs0]
      · intro i hi hne'
        simp only [hw']
        rw [ite_eq_right]
        rintro ⟨-, hiS, himin⟩
        rw [(mem_filter.mp hi).2] at hiS himin
        exact hne' (le_antisymm (himin i0 hm) (hmin0 i hiS))
    · have h1 : ∀ i ∈ univ.filter (fun i => s i = g), w i = 0 := fun i hi => by
        by_contra hw0
        exact hne ⟨i, (hS g i).mpr ⟨(mem_filter.mp hi).2, hw0⟩⟩
      have h2 : ∀ i ∈ univ.filter (fun i => s i = g), w' i = 0 := fun i hi => by
        simp only [hw']
        rw [ite_eq_right]
        rintro ⟨-, hiS, -⟩
        rw [(mem_filter.mp hi).2] at hiS
        exact hne ⟨i, hiS⟩
      rw [sum_eq_zero h1, sum_eq_zero h2]

end P0035
