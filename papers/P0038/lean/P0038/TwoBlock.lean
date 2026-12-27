module

public import P0038.Theorems

public section

namespace P0038

open Finset B0055 B0117 B0055.Statements B0117.Statements

theorem cor_perfect_criterion (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [CharP K 2] [PerfectRing K 2] [AddCommGroup V] [Module K V]
    (α : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (r : ℕ),
    (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, α (h ∘ π) = α h) →
    PartitionRankLE (fun h => α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m))) r →
    ∃ (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K),
      (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) ∧
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
        ∀ h, β (h ∘ π) = β h) ∧
      PartitionRankLE (⇑β) (C * (1 + r) ^ C) ∧
      (∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
        twoBlock σ h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) ∧
      (∀ s, PartitionRankLE (⇑σ) s → ∃ S : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
        (∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, S (h ∘ π) = S h) ∧
        PartitionRankLE (fun h => α h - S h) (C * (1 + C * (1 + r) ^ C + s) ^ C)) ∧
      ∀ (S : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (D : ℕ),
        (∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, S (h ∘ π) = S h) →
        PartitionRankLE (fun h => α h - S h) D →
        PartitionRankLE (⇑σ) (C * (1 + C * (1 + r) ^ C + D) ^ C) := by
  obtain ⟨C, hC⟩ := thm_two_block_obstruction m hm
  refine ⟨C, fun K V _ _ hp _ _ α r hα hr => ?_⟩
  obtain ⟨-, hb, hc⟩ := hC K V α r hα hr
  obtain ⟨σ, β, hσ, hβ, hβr, hid⟩ := hb hp
  obtain ⟨h1, h2⟩ := hc σ β _ hσ hβ hβr hid
  exact ⟨σ, β, hσ, hβ, hβr, hid, h1, h2⟩

theorem blockVal_add {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}
    (σ σ' : (Fin s → V) →ₘₗ[K] K) (J : Finset (Fin d)) (h : Fin d → V) :
    blockVal (σ + σ') J h = blockVal σ J h + blockVal σ' J h := by
  unfold blockVal
  split_ifs <;> simp

theorem twoBlockSum_add {K V : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {m : ℕ} (σ σ' : (Fin (m + 1) → V) →ₘₗ[K] K) (a b : Fin (2 * m + 2))
    (h : Fin (2 * m + 2) → V) :
    twoBlockSum (σ + σ') a b h = twoBlockSum σ a b h + twoBlockSum σ' a b h +
      (mixedTwoBlockSum σ σ' a h - mixedTwoBlockSum σ σ' b h) := by
  rw [mixedTwoBlockSum_sub]
  unfold twoBlockSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [blockVal_add, blockVal_add]
  ring

theorem cor_sigma_unique (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (α : (Fin (2 * m + 2) → V) →ₘₗ[K] K)
    (σ σ' : (Fin (m + 1) → V) →ₘₗ[K] K) (β β' : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (b b' : ℕ),
    (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
    (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ' (h ∘ π) = σ' h) →
    (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, β (h ∘ π) = β h) →
    (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
      ∀ h, β' (h ∘ π) = β' h) →
    PartitionRankLE (⇑β) b → PartitionRankLE (⇑β') b' →
    (∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
      twoBlock σ h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) →
    (∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
      twoBlock σ' h + β' h + β' (h ∘ Equiv.swap (penultPos m) (lastPos m))) →
    PartitionRankLE (fun h => σ h - σ' h) (C * (1 + (b + b' + 2 ^ (2 * m + 2))) ^ C) := by
  obtain ⟨C, hC⟩ := partitionRankLE_of_twoBlock m hm
  refine ⟨C, fun K V _ _ _ _ α σ σ' β β' b b' hσ hσ' hβ hβ' hb hb' e1 e2 => ?_⟩
  have hM := mixedTwoBlockSum_isMultilinearOn σ σ' (lastPos m)
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
      ∀ h, Z h = mixedTwoBlockSum σ σ' (lastPos m) h :=
    ⟨hM.1.toMultilinearMapUniv, fun _ => rfl⟩
  have hs : ∀ (π : Equiv.Perm (Fin (m + 1))) h, (σ + σ') (h ∘ π) = (σ + σ') h := by
    intro π h
    simp only [_root_.add_apply, hσ, hσ']
  have hγ : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
      ∀ h, (β + β' + Z) (h ∘ π) = (β + β' + Z) h := by
    intro π hπ h
    simp only [_root_.add_apply, hZ, hβ π hπ, hβ' π hπ,
      mixedTwoBlockSum_comp_perm hσ hσ', hπ]
  have hid : ∀ h, (β + β' + Z) h + (β + β' + Z) (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
      twoBlock (σ + σ') h := by
    intro h
    have e3 := mixedTwoBlockSum_comp_perm hσ hσ' (lastPos m)
      (Equiv.swap (penultPos m) (lastPos m)) h
    rw [Equiv.swap_apply_right] at e3
    have eS := twoBlockSum_add σ σ' (penultPos m) (lastPos m) h
    simp only [← twoBlock_eq_twoBlockSum] at eS
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    simp only [_root_.add_apply, hZ]
    linear_combination (-1 : K) * eS + e1 h + e2 h + e3 +
      (β h + β' h + mixedTwoBlockSum σ σ' (lastPos m) h +
        β (h ∘ Equiv.swap (penultPos m) (lastPos m)) +
        β' (h ∘ Equiv.swap (penultPos m) (lastPos m)) -
        (α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)))) * h2
  have hrk : PartitionRankLE (⇑(β + β' + Z)) (b + b' + 2 ^ (2 * m + 2)) := by
    have := ((decompOn_of_partitionRankLE hb Set.univ).add
      (decompOn_of_partitionRankLE hb' Set.univ)).add hM.2
    refine partitionRankLE_of_decompOn (by omega) (this.congr fun h _ => ?_)
    simp only [_root_.add_apply, hZ]
  have := hC K V (σ + σ') (β + β' + Z) _ hs hγ hid hrk
  exact partitionRankLE_congr this fun h => by
    rw [_root_.add_apply, CharTwo.sub_eq_add]

theorem cor_cocycle_reduction (m : ℕ) {a b c : Fin (2 * m + 2)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [CharP K 2] [AddCommGroup V]
      [Module K V] (α : (Fin (2 * m + 2) → V) →ₘₗ[K] K), IsCocycleForm a b c ⇑α →
      (∀ r : ℕ, PartitionRankLE (⇑α) r →
        ∃ B : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
          (∀ u : Equiv.Perm (Fin (2 * m + 2)), u a = a → ∀ h, B (h ∘ u) = B h) ∧
          PartitionRankLE (⇑B) (C * (1 + r) ^ C) ∧
          ∃ (ν : Type) (_ : Fintype ν) (w : ν → (Fin (m + 1) → V) →ₘₗ[K] K) (e : ν → K),
            Fintype.card ν ≤ C * (1 + r) ^ C ∧
            (∀ i (π : Equiv.Perm (Fin (m + 1))) h, w i (h ∘ π) = w i h) ∧
            ∀ h, α h = B h - B (h ∘ Equiv.swap a b) + ∑ i, e i * twoBlockSum (w i) a b h) ∧
      ∀ {ι : Type} [Fintype ι] (t : ι → Term K V (2 * m + 2)),
        IsExpansion Set.univ (⇑α) (2 * (2 * m + 3) ^ (m + 1) - 1) t →
        ∃ B : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
          (∀ u : Equiv.Perm (Fin (2 * m + 2)), u a = a → ∀ h, B (h ∘ u) = B h) ∧
          PartitionRankLE (⇑B) (C * (1 + Fintype.card ι) ^ C) ∧
          ∀ h, α h = B h - B (h ∘ Equiv.swap a b) := by
  obtain ⟨C₁, h₁⟩ :=
    cocycle_reduction hab hac hbc ((2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2))
  obtain ⟨C₂, h₂⟩ := cocycle_reduction hab hac hbc (2 * (2 * m + 3) ^ (m + 1) - 1)
  refine ⟨C₁ + C₂, fun K V _ _ _ _ α hα => ⟨fun r hr => ?_, fun t ht => ?_⟩⟩
  · obtain ⟨ι, _, t, hc, ht, hT⟩ := decompOn_of_partitionRankLE hr Set.univ
    have hexp : IsExpansion Set.univ (⇑α) ((2 * m + 2) * (2 * m + 2 + 1) ^ (2 * m + 2)) t :=
      ⟨fun i => ⟨(ht i).1, (ht i).2, weight_le (ht i).1.part⟩, hT⟩
    obtain ⟨B, hBm, hBu, hBd, ν, _, w, e, hν, hw, -, hid⟩ :=
      h₁ K V (⇑α) (isMultilinearOn_univ α) hα t hexp
    have hle : polyBound C₁ (Fintype.card ι) ≤ polyBound (C₁ + C₂) r :=
      polyBound_mono (by omega) hc
    exact ⟨hBm.toMultilinearMapUniv, hBu,
      partitionRankLE_of_decompOn (by omega) (hBd.mono hle), ν, inferInstance, w, e,
      hν.trans hle, hw, hid⟩
  · obtain ⟨B, hBm, hBu, hBd, ν, _, w, e, -, -, he, hid⟩ :=
      h₂ K V (⇑α) (isMultilinearOn_univ α) hα t ht
    have hlt : 2 * (2 * m + 3) ^ (m + 1) - 1 < 2 * (2 * m + 3) ^ (m + 1) := by
      have : 0 < (2 * m + 3) ^ (m + 1) := by positivity
      omega
    have he' := he hlt
    refine ⟨hBm.toMultilinearMapUniv, hBu,
      partitionRankLE_of_decompOn (by omega) (hBd.mono (polyBound_mono (by omega) le_rfl)),
      fun h => ?_⟩
    rw [hid h]
    simp only [he', zero_mul, Finset.sum_const_zero, add_zero,
      IsMultilinearOn.toMultilinearMapUniv_apply]

theorem twoBlockSum_comm_field {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i j : Fin (2 * m + 2)) (h : Fin (2 * m + 2) → V) :
    twoBlockSum σ i j h = twoBlockSum σ j i h := by
  unfold twoBlockSum
  refine Finset.sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) ?_ ?_ (fun J _ => compl_compl J)
    (fun J _ => compl_compl J) (fun J _ => ?_)
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hJ ⊢
    exact ⟨card_compl_half hJ.1, hJ.2.2, fun h => h hJ.2.1⟩
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hJ ⊢
    exact ⟨card_compl_half hJ.1, hJ.2.2, fun h => h hJ.2.1⟩
  · simp only [compl_compl]; ring

end P0038
