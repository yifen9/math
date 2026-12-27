module

public import P0035.Theorems

@[expose] public section

namespace P0035

open Finset Matrix B0088

theorem connectivityParameter_matchingFamily_eq {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) : connectivityParameter α (matchingFamily m) = 3 := by
  have h3 : 3 ∈ {k : ℕ | ∀ T : Finset (Fin m), k ≤ T.card → ∃ i ∈ T,
      ((∑ j ∈ T.erase i, matchingFamily m j) -
        α • matchingFamily m i).PosSemidef} := by
    intro T hT
    have hTne : T.Nonempty := card_pos.mp (by omega)
    have hik : T.min' hTne < T.max' hTne := min'_lt_max'_of_card T (by omega)
    have hk' : T.max' hTne ∈ T.erase (T.min' hTne) := mem_erase.mpr ⟨hik.ne', max'_mem T hTne⟩
    have hc : ((T.erase (T.min' hTne)).erase (T.max' hTne)).card = T.card - 2 := by
      rw [card_erase_of_mem hk', card_erase_of_mem (min'_mem T hTne)]
      omega
    obtain ⟨j, hj⟩ : ((T.erase (T.min' hTne)).erase (T.max' hTne)).Nonempty :=
      card_pos.mp (by omega)
    simp only [mem_erase] at hj
    have hij : T.min' hTne < j := lt_of_le_of_ne (min'_le T j hj.2.2) (Ne.symm hj.2.1)
    have hjk : j < T.max' hTne := lt_of_le_of_ne (le_max' T j hj.2.2) hj.1
    exact ⟨j, hj.2.2, posSemidef_of_lt_of_lt (min'_mem T hTne) (max'_mem T hTne) hij hjk
      hα1⟩
  unfold connectivityParameter
  refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ fun k hk => ?_)
  rcases Nat.lt_or_ge k 3 with hlt | hge
  · exfalso
    set a : Fin m := ⟨0, by omega⟩
    set b : Fin m := ⟨1, by omega⟩
    have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by simp [a, b])
    obtain ⟨i, hi, hpsd⟩ := hk {a, b} (by rw [card_pair_eq_two_iff.mpr hab]; omega)
    have hb1 : 1 ≤ m := by omega
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> rw [hi] at hpsd
    · rw [erase_insert (notMem_singleton.mpr hab), sum_singleton] at hpsd
      refine not_posSemidef_sub_smul hα0 (blockVectorHalf m 1) ?_ ?_ hpsd
      · rw [quadratic_blockVectorHalf]
        simp [b]
      · rw [quadratic_blockVectorHalf]
        simp only [a, show ¬(1 < 0 + 1) by omega, ite_false]
        have := blockWeight_pos (m := m) hb1
        linarith
    · rw [pair_comm, erase_insert (notMem_singleton.mpr hab.symm), sum_singleton] at hpsd
      refine not_posSemidef_sub_smul hα0 (blockVectorParity m 1) ?_ ?_ hpsd
      · rw [quadratic_blockVectorParity]
        simp [a]
      · rw [quadratic_blockVectorParity]
        simp only [b, show 1 < 1 + 1 by omega, ite_true]
        have := blockWeight_pos (m := m) hb1
        linarith
  · exact hge

theorem cor_connectivity_threshold (m : ℕ) (hm : 2 ≤ m) :
    ∃ A : Fin m → Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℝ,
      (∀ i, ∃ τ : Equiv.Perm (Fin (4 * (m + 1))), (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
        A i = matchingLaplacian τ) ∧
      (∀ i j, A i * A j = A j * A i) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → connectivityParameter α A = 3) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ μ : Fin m → ℝ,
        ((∑ i, μ i • A i) - (1 - ε) • (∑ i, A i)).PosSemidef →
        ((1 + ε) • (∑ i, A i) - ∑ i, μ i • A i).PosSemidef →
        Real.log m / Real.log (2 / (1 - ε)) ≤ ((univ.filter fun i => μ i ≠ 0).card : ℝ) :=
  ⟨matchingFamily m, fun i => ⟨blockInvolution m (i.val + 1),
    blockInvolution_involutive m _, fun _ h => blockPairing_ne _ _ (congrArg Fin.val h), rfl⟩,
    fun _ _ => matchingLaplacian_mul_comm _ _ fun x => Fin.ext (blockPairing_comm _ _ x.val),
    fun _ hα0 hα1 => connectivityParameter_matchingFamily_eq hm hα0 hα1,
    fun _ hε0 hε1 μ hlow hup => card_support_ge hm hε0 hε1 μ hlow hup⟩

theorem two_smul_matchingLaplacian {X : Type*} [DecidableEq X] (τ : Equiv.Perm X)
    (hτ : ∀ x, τ (τ x) = x) :
    (2 : ℝ) • (1 : Matrix X X ℝ) - (Matrix.of fun x y => if τ x = y then (1 : ℝ) else 0) -
        (Matrix.of fun x y => if τ x = y then (1 : ℝ) else 0)ᵀ =
      (2 : ℝ) • matchingLaplacian τ := by
  ext x y
  have h : τ y = x ↔ τ x = y := ⟨fun h => by rw [← h, hτ], fun h => by rw [← h, hτ]⟩
  simp only [matchingLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply, h, smul_eq_mul]
  split_ifs <;> ring

theorem three_le_connectivityParameter {r : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (hr : 2 ≤ r) (A : Fin r → Matrix X X ℝ)
    (hA : ∀ i, ∃ τ : Equiv.Perm X, (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
      A i = matchingLaplacian τ)
    (hinj : Function.Injective A) {α : ℝ} (hα : 0 < α) :
    3 ≤ connectivityParameter α A := by
  have key : ∀ i j, i ≠ j → ¬(A j - α • A i).PosSemidef := by
    intro i j hij
    obtain ⟨σ, hσ, hσf, hσA⟩ := hA i
    obtain ⟨τ, hτ, -, hτA⟩ := hA j
    have hne : σ ≠ τ := fun h => hij (hinj (by rw [hσA, hτA, h]))
    obtain ⟨x0, hx0⟩ : ∃ x0, σ x0 ≠ τ x0 := by
      by_contra hc
      exact hne (Equiv.ext fun x => Classical.byContradiction fun h => hc ⟨x, h⟩)
    set y : X → ℝ := fun x => if x = x0 ∨ x = τ x0 then 1 else 0 with hy
    have hyτ : ∀ x, y (τ x) = y x := by
      intro x
      have e : (τ x = x0 ∨ τ x = τ x0) ↔ (x = x0 ∨ x = τ x0) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (by rw [← h, hτ])
          · exact Or.inl (τ.injective h)
        · rintro (h | h)
          · exact Or.inr (by rw [h])
          · exact Or.inl (by rw [h, hτ])
      simp only [hy, e]
    refine not_posSemidef_sub_smul hα y ?_ ?_
    · rw [hτA, quadratic_matchingLaplacian τ hτ]
      simp [hyτ]
    · rw [hσA, quadratic_matchingLaplacian σ hσ]
      have h1 : y x0 = 1 := by
        show (if x0 = x0 ∨ x0 = τ x0 then (1 : ℝ) else 0) = 1
        exact ite_eq_left (Or.inl rfl)
      have h2 : y (σ x0) = 0 := by
        show (if σ x0 = x0 ∨ σ x0 = τ x0 then (1 : ℝ) else 0) = 0
        exact ite_eq_right (by rintro (h | h); exacts [hσf x0 h, hx0 h])
      have hs : (y x0 - y (σ x0)) ^ 2 ≤ ∑ x, (y x - y (σ x)) ^ 2 :=
        single_le_sum (f := fun x => (y x - y (σ x)) ^ 2) (fun x _ => sq_nonneg _) (mem_univ x0)
      rw [h1, h2] at hs
      norm_num at hs
      linarith
  unfold connectivityParameter
  refine le_csInf ⟨r + 1, fun T hT => absurd hT ?_⟩ fun k hk => ?_
  · have h := card_le_univ T
    rw [Fintype.card_fin] at h
    omega
  · refine Nat.le_of_not_lt fun hlt => ?_
    set a : Fin r := ⟨0, by omega⟩
    set b : Fin r := ⟨1, by omega⟩
    have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by simp [a, b])
    obtain ⟨i, hi, hpsd⟩ := hk {a, b} (by rw [card_pair_eq_two_iff.mpr hab]; omega)
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> rw [hi] at hpsd
    · rw [erase_insert (notMem_singleton.mpr hab), sum_singleton] at hpsd
      exact key a b hab hpsd
    · rw [pair_comm, erase_insert (notMem_singleton.mpr hab.symm), sum_singleton] at hpsd
      exact key b a hab.symm hpsd

end P0035
