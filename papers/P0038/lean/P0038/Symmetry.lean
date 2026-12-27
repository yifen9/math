module

public import P0038.Theorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public section

namespace P0038

open Finset B0055 B0117 B0055.Statements B0117.Statements

theorem cor_full_symmetry (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), (Odd d ∨ d = 2 ∨ ringChar K ≠ 2) →
    (∀ π : Equiv.Perm (Fin d), PartitionRankLE (fun h => α h - α (h ∘ π)) r) →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, (∀ (π : Equiv.Perm (Fin d)) h, α' (h ∘ π) = α' h) ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  obtain ⟨C, hC⟩ := thm_approximate_symmetrisation d
  refine ⟨C, fun K V _ _ _ α r hd hα => ?_⟩
  have hcard : (univ : Finset (Fin d)).card = d := by simp
  obtain ⟨α', h1, h2⟩ := hC K V univ α r (by rw [hcard]; exact Or.inr hd) (fun π _ => hα π)
  exact ⟨α', fun π => h1 π (fun i hi => absurd (mem_univ i) hi), h2⟩

theorem cor_no_uniform_constant (k : ℕ) (hk : 4 ≤ k) (hev : Even k) :
    ¬ ∃ C : ℕ, ∀ (n : ℕ) (T : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2),
      (∀ π : Equiv.Perm (Fin k),
        PartitionRankLE (fun h => T h - T (h ∘ π)) ((k - 2).choose (k / 2 - 1))) →
      ∃ S : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2,
        (∀ (π : Equiv.Perm (Fin k)) h, S (h ∘ π) = S h) ∧
          PartitionRankLE (fun h => T h - S h) C := by
  rintro ⟨C', hC'⟩
  obtain ⟨C, hC⟩ := thm_even_order_counterexamples k hk hev
  obtain ⟨T, hT1, hT2⟩ := hC (C * (1 + C') ^ C + 1)
  obtain ⟨S, hS, hTS⟩ := hC' _ T hT1
  exact Nat.not_succ_le_self _ (hT2 S C' hS hTS)

theorem cor_distance_lower_bound (k : ℕ) (hk : 4 ≤ k) (hev : Even k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ∃ T : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2,
      (∀ π : Equiv.Perm (Fin k),
        PartitionRankLE (fun h => T h - T (h ∘ π)) ((k - 2).choose (k / 2 - 1))) ∧
      ∀ (S : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2) (D : ℕ),
        (∀ (π : Equiv.Perm (Fin k)) h, S (h ∘ π) = S h) →
        PartitionRankLE (fun h => T h - S h) D →
        ((n : ℝ) / C) ^ ((C : ℝ)⁻¹) - 1 ≤ D := by
  obtain ⟨C, hC⟩ := thm_even_order_counterexamples k hk hev
  refine ⟨C + 1, by omega, fun n => ?_⟩
  obtain ⟨T, h1, h2⟩ := hC n
  refine ⟨T, h1, fun S D hS hD => ?_⟩
  have hp : C * (1 + D) ^ C ≤ (C + 1) * (1 + D) ^ (C + 1) :=
    polyBound_mono (C := C) (C' := C + 1) (r := D) (r' := D) (by omega) le_rfl
  have hn : n ≤ (C + 1) * (1 + D) ^ (C + 1) := (h2 S D hS hD).trans hp
  have hn' : (n : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * ((1 : ℝ) + D) ^ (C + 1) := by exact_mod_cast hn
  have hc : (0 : ℝ) < ((C + 1 : ℕ) : ℝ) := by positivity
  have h3 : (n : ℝ) / ((C + 1 : ℕ) : ℝ) ≤ ((1 : ℝ) + D) ^ (C + 1) := by
    rw [div_le_iff₀ hc]
    linarith
  have h4 := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hc.le) h3
    (inv_nonneg.2 hc.le)
  have h5 : (((1 : ℝ) + D) ^ (C + 1)) ^ (((C + 1 : ℕ) : ℝ)⁻¹) = 1 + D :=
    Real.pow_rpow_inv_natCast (by positivity) (by omega)
  rw [h5] at h4
  linarith

theorem cor_char_two_even_order (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [CharP K 2] [AddCommGroup V] [Module K V] (α : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (r : ℕ),
    (∀ π : Equiv.Perm (Fin (2 * m + 2)), PartitionRankLE (fun h => α h - α (h ∘ π)) r) →
    ∃ α₁ : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
        ∀ h, α₁ (h ∘ π) = α₁ h) ∧
      PartitionRankLE (fun h => α h - α₁ h) (C * (1 + r) ^ C) ∧
      PartitionRankLE (fun h => α₁ h + α₁ (h ∘ Equiv.swap (penultPos m) (lastPos m)))
        (C * (1 + r) ^ C) ∧
      (∃ (n : ℕ) (c : Fin n → K) (w : Fin n → (Fin (m + 1) → V) →ₘₗ[K] K)
          (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K),
        n ≤ C * (1 + r) ^ C ∧ (∀ i (π : Equiv.Perm (Fin (m + 1))) h, w i (h ∘ π) = w i h) ∧
        (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
          ∀ h, β (h ∘ π) = β h) ∧
        PartitionRankLE (⇑β) (C * (1 + r) ^ C) ∧
        ∀ h, α₁ h + α₁ (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
          ∑ i, c i * twoBlock (w i) h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) ∧
      (PerfectRing K 2 → ∃ (σ : (Fin (m + 1) → V) →ₘₗ[K] K)
          (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K),
        (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) ∧
        (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
          ∀ h, β (h ∘ π) = β h) ∧
        PartitionRankLE (⇑β) (C * (1 + r) ^ C) ∧
        ∀ h, α₁ h + α₁ (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
          twoBlock σ h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) := by
  obtain ⟨C₁, h₁⟩ := thm_approximate_symmetrisation (2 * m + 2)
  obtain ⟨C₃, h₃⟩ := thm_two_block_obstruction m hm
  refine ⟨(C₁ + C₁ + 1) + (C₃ * (1 + (C₁ + C₁ + 1)) ^ C₃ + (C₁ + C₁ + 1) * C₃),
    fun K V _ _ _ _ α r hα => ?_⟩
  have hd2 : 2 ≤ 2 * m + 2 := by omega
  have hA : ({lastPos m}ᶜ : Finset (Fin (2 * m + 2))).card < 2 * m + 2 := by
    rw [card_compl, card_singleton, Fintype.card_fin]; omega
  obtain ⟨α₁, hα₁, hd⟩ := h₁ K V {lastPos m}ᶜ α r (Or.inl hA) (fun π _ => hα π)
  have hsym : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
      ∀ h, α₁ (h ∘ π) = α₁ h := by
    intro π hπ
    refine hα₁ π fun i hi => ?_
    have hi' : i = lastPos m := by simpa using hi
    rw [hi', hπ]
  have hr' : PartitionRankLE (fun h => α₁ h + α₁ (h ∘ Equiv.swap (penultPos m) (lastPos m)))
      (polyBound C₁ r + polyBound C₁ r + r) := by
    have e1 := decompOn_of_partitionRankLE hd Set.univ
    have e2 := (decompOn_of_partitionRankLE hd Set.univ).perm
      (Equiv.swap (penultPos m) (lastPos m))
    rw [map_univ_perm] at e2
    have e3 := decompOn_of_partitionRankLE (hα (Equiv.swap (penultPos m) (lastPos m))) Set.univ
    refine partitionRankLE_of_decompOn hd2 (((e1.add e2).add e3).congr fun h _ => ?_)
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination (α h - α₁ h - α₁ (h ∘ Equiv.swap (penultPos m) (lastPos m))) * h2
  have hb : polyBound C₁ r + polyBound C₁ r + r ≤ polyBound (C₁ + C₁ + 1) r :=
    polyBound_add (C₁ := C₁ + C₁) (C₂ := 1)
      (polyBound_add (C₁ := C₁) (C₂ := C₁) le_rfl le_rfl) (le_polyBound_one r)
  have hc : polyBound C₃ (polyBound C₁ r + polyBound C₁ r + r) ≤
      polyBound (C₃ * (1 + (C₁ + C₁ + 1)) ^ C₃ + (C₁ + C₁ + 1) * C₃) r :=
    polyBound_comp hb
  have hfin : polyBound C₃ (polyBound C₁ r + polyBound C₁ r + r) ≤
      polyBound ((C₁ + C₁ + 1) + (C₃ * (1 + (C₁ + C₁ + 1)) ^ C₃ + (C₁ + C₁ + 1) * C₃)) r :=
    hc.trans (polyBound_mono (by omega) le_rfl)
  obtain ⟨⟨n, c, w, β, hn, hw, hβ, hβr, hid⟩, hpf, -⟩ := h₃ K V α₁ _ hsym hr'
  refine ⟨α₁, hsym, partitionRankLE_mono hd2 hd (polyBound_mono (by omega) le_rfl),
    partitionRankLE_mono hd2 hr' (hb.trans (polyBound_mono (by omega) le_rfl)),
    ⟨n, c, w, β, hn.trans hfin, hw, hβ, partitionRankLE_mono hd2 hβr hfin, hid⟩, fun hp => ?_⟩
  obtain ⟨σ, β', hσ, hβ', hβr', hid'⟩ := hpf hp
  exact ⟨σ, β', hσ, hβ', partitionRankLE_mono hd2 hβr' hfin, hid'⟩

theorem partitionRankLE_zero_of_decompOn {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} {T : (Fin d → V) → K} (hT : DecompOn Set.univ univ T 0) : PartitionRankLE T 0 := by
  obtain ⟨ι, _, t, hc, -, hT⟩ := hT
  have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 hc)
  refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun h => ?_⟩
  rw [hT h fun _ => Set.mem_univ _]
  simp

theorem exists_symmetric_of_card_ne_zero_sharp {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] {d : ℕ} {A : Finset (Fin d)} {a b : Fin d} (haA : a ∈ A) (hbA : b ∈ A)
    (hab : a ≠ b) (hc : (A.card : K) ≠ 0) (α : (Fin d → V) →ₘₗ[K] K)
    (hα : IsSymmetricOn (A.erase a) ⇑α) {r : ℕ}
    (hr : PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) :
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) ((A.card - 1) * r) := by
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hfm : IsMultilinearOn univ
      (fun h : Fin d → V => (A.card : K)⁻¹ * ∑ i ∈ A, α (h ∘ Equiv.swap a i)) := by
    refine (IsMultilinearOn.sum A fun i _ => ?_).const_mul _
    have := (isMultilinearOn_univ α).comp_perm (Equiv.swap a i)
    rwa [map_univ_perm] at this
  refine ⟨hfm.toMultilinearMapUniv, fun σ hσ h => ?_, ?_⟩
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply]
    show (A.card : K)⁻¹ * ∑ i ∈ A, α ((h ∘ σ) ∘ Equiv.swap a i) = _
    rw [sum_swap_comp_perm haA hα hσ h]
  · have D := DecompOn.sum (A.erase a) fun i hi =>
      decompOn_sub_swap hab hbA (mem_of_mem_erase hi) α hα hr
    have D2 := (D.const_mul (A.card : K)⁻¹).congr fun h _ => by
      show (A.card : K)⁻¹ * ∑ i ∈ A.erase a, (α h - α (h ∘ Equiv.swap a i)) =
        α h - hfm.toMultilinearMapUniv h
      rw [Finset.sum_erase A (f := fun i => α h - α (h ∘ Equiv.swap a i)) (by simp),
        IsMultilinearOn.toMultilinearMapUniv_apply, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [card_erase_of_mem haA] at D2
    exact partitionRankLE_of_decompOn hd D2

theorem exists_invariant_of_factorial_ne_zero : ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] {d : ℕ} (A : Finset (Fin d)) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    ((A.card).factorial : K) ≠ 0 → (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) →
      PartitionRankLE (fun h => α h - α (h ∘ π)) r) → ∃ α' : (Fin d → V) →ₘₗ[K] K,
      (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) → ∀ h, α' (h ∘ π) = α' h) ∧
      PartitionRankLE (fun h => α h - α' h) (((A.card).factorial - 1) * r) := by
  intro K V _ _ _ d A α r hfac hα
  have hN : Fintype.card (Equiv.Perm {i // i ∈ A}) = (A.card).factorial := by
    rw [Fintype.card_perm, Fintype.card_coe]
  have hc : (Fintype.card (Equiv.Perm {i // i ∈ A}) : K) ≠ 0 := by rw [hN]; exact hfac
  have hfix : ∀ τ : Equiv.Perm {i // i ∈ A}, ∀ i ∉ A, Equiv.Perm.ofSubtype τ i = i :=
    fun τ _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
  have hfm : IsMultilinearOn univ (fun h : Fin d → V =>
      (Fintype.card (Equiv.Perm {i // i ∈ A}) : K)⁻¹ *
        ∑ τ : Equiv.Perm {i // i ∈ A}, α (h ∘ Equiv.Perm.ofSubtype τ)) := by
    refine (IsMultilinearOn.sum univ fun τ _ => ?_).const_mul _
    have := (isMultilinearOn_univ α).comp_perm (Equiv.Perm.ofSubtype τ)
    rwa [map_univ_perm] at this
  refine ⟨hfm.toMultilinearMapUniv, fun π hπ h => ?_, ?_⟩
  · simp only [IsMultilinearOn.toMultilinearMapUniv_apply]
    have h1 : ∀ x, π x ∈ A ↔ x ∈ A := by
      intro x
      refine ⟨fun hx => ?_, fun hx => perm_apply_mem_of_fix hπ hx⟩
      by_contra hn
      rw [hπ x hn] at hx
      exact hn hx
    have h2 : ∀ x, π x ≠ x → x ∈ A := fun x hx => by
      by_contra hn
      exact hx (hπ x hn)
    have hρ := Equiv.Perm.ofSubtype_subtypePerm h1 h2
    have hs : ∑ τ : Equiv.Perm {i // i ∈ A}, α ((h ∘ π) ∘ Equiv.Perm.ofSubtype τ) =
        ∑ τ : Equiv.Perm {i // i ∈ A}, α (h ∘ Equiv.Perm.ofSubtype τ) := by
      calc ∑ τ : Equiv.Perm {i // i ∈ A}, α ((h ∘ π) ∘ Equiv.Perm.ofSubtype τ)
          = ∑ τ : Equiv.Perm {i // i ∈ A},
              α (h ∘ Equiv.Perm.ofSubtype (Equiv.mulLeft (π.subtypePerm h1) τ)) :=
            Finset.sum_congr rfl fun τ _ => by
              show α ((h ∘ π) ∘ Equiv.Perm.ofSubtype τ) =
                α (h ∘ Equiv.Perm.ofSubtype (π.subtypePerm h1 * τ))
              rw [map_mul, hρ, comp_perm_mul]
        _ = ∑ τ : Equiv.Perm {i // i ∈ A}, α (h ∘ Equiv.Perm.ofSubtype τ) :=
            Equiv.sum_comp (Equiv.mulLeft (π.subtypePerm h1))
              (fun τ => α (h ∘ Equiv.Perm.ofSubtype τ))
    rw [hs]
  · have D := DecompOn.sum (univ.erase (1 : Equiv.Perm {i // i ∈ A})) fun τ _ =>
      decompOn_of_partitionRankLE (hα _ (hfix τ)) Set.univ
    have D2 := (D.const_mul (Fintype.card (Equiv.Perm {i // i ∈ A}) : K)⁻¹).congr fun h _ => by
      show (Fintype.card (Equiv.Perm {i // i ∈ A}) : K)⁻¹ *
          ∑ τ ∈ univ.erase 1, (α h - α (h ∘ Equiv.Perm.ofSubtype τ)) =
        α h - hfm.toMultilinearMapUniv h
      rw [Finset.sum_erase univ (f := fun τ => α h - α (h ∘ Equiv.Perm.ofSubtype τ)) (by simp),
        IsMultilinearOn.toMultilinearMapUniv_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [card_erase_of_mem (mem_univ _), card_univ] at D2
    have D3 := D2.mono (le_of_eq (by rw [hN] :
      (Fintype.card (Equiv.Perm {i // i ∈ A}) - 1) * r = ((A.card).factorial - 1) * r))
    rcases le_or_gt 2 d with hd | hd
    · exact partitionRankLE_of_decompOn hd D3
    · have hA1 : A.card ≤ 1 := by
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        omega
      rw [Nat.factorial_eq_one.2 hA1, Nat.sub_self, zero_mul] at D3 ⊢
      exact partitionRankLE_zero_of_decompOn D3

theorem decompOn_sub_mul {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (α : (Fin d → V) →ₘₗ[K] K) {π σ : Equiv.Perm (Fin d)} {N M : ℕ}
    (hπ : DecompOn Set.univ univ (fun h => α h - α (h ∘ π)) N)
    (hσ : DecompOn Set.univ univ (fun h => α h - α (h ∘ σ)) M) :
    DecompOn Set.univ univ (fun h => α h - α (h ∘ ⇑(π * σ))) (N + M) := by
  have e := hσ.perm π
  rw [map_univ_perm] at e
  refine (hπ.add e).congr fun h _ => ?_
  show α h - α (h ∘ π) + (α (h ∘ π) - α ((h ∘ π) ∘ σ)) = α h - α (h ∘ ⇑(π * σ))
  rw [comp_perm_mul]
  ring

theorem decompOn_sub_swap_of_star {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (α : (Fin d → V) →ₘₗ[K] K) {A : Finset (Fin d)} {a : Fin d} {r : ℕ}
    (hr : ∀ b ∈ A, b ≠ a → PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r)
    {x y : Fin d} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    DecompOn Set.univ univ (fun h => α h - α (h ∘ Equiv.swap x y)) (3 * r) := by
  have hs : ∀ b ∈ A, DecompOn Set.univ univ (fun h => α h - α (h ∘ Equiv.swap a b)) r := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      exact (DecompOn.zero.mono (Nat.zero_le r)).congr fun h _ => by
        rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id, sub_self]
    · exact decompOn_of_partitionRankLE (hr b hb hba) Set.univ
  by_cases hxa : x = a
  · subst hxa
    exact (hs y hy).mono (by omega)
  by_cases hya : y = a
  · subst hya
    rw [Equiv.swap_comm]
    exact (hs x hx).mono (by omega)
  have e : Equiv.swap x y = Equiv.swap a x * Equiv.swap a y * Equiv.swap a x := by
    rw [Equiv.swap_comm a y, Equiv.swap_mul_swap_mul_swap hya (Ne.symm hxy)]
  rw [e]
  exact (decompOn_sub_mul α (decompOn_sub_mul α (hs x hx) (hs y hy)) (hs x hx)).mono (by omega)

theorem decompOn_sub_of_star {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (α : (Fin d → V) →ₘₗ[K] K) {A : Finset (Fin d)} {a : Fin d} {r : ℕ}
    (hr : ∀ b ∈ A, b ≠ a → PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin d)), (∀ i ∉ A, π i = i) → π.support.card ≤ n →
      DecompOn Set.univ univ (fun h => α h - α (h ∘ π)) (n * (3 * r)) := by
  have h0 : ∀ N, DecompOn Set.univ univ
      (fun h => α h - α (h ∘ ⇑(1 : Equiv.Perm (Fin d)))) N := fun N =>
    (DecompOn.zero.mono (Nat.zero_le N)).congr fun h _ => by
      rw [Equiv.Perm.coe_one, Function.comp_id, sub_self]
  intro n
  induction n with
  | zero =>
    intro π _ hπ
    have : π = 1 := Equiv.Perm.support_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 hπ))
    subst this
    exact h0 _
  | succ n ih =>
    intro π hπA hπ
    by_cases h1 : π = 1
    · subst h1
      exact h0 _
    obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by
      by_contra hne
      exact h1 (Equiv.ext fun x => by
        by_contra hx
        exact hne ⟨x, hx⟩)
    have hxA : x ∈ A := by
      by_contra h
      exact hx (hπA x h)
    have hπxA : π x ∈ A := perm_apply_mem_of_fix hπA hxA
    have hσA : ∀ i ∉ A, (Equiv.swap x (π x) * π) i = i := by
      intro i hi
      have hix : i ≠ x := fun e => hi (e ▸ hxA)
      have hipx : i ≠ π x := fun e => hi (e ▸ hπxA)
      rw [Equiv.Perm.mul_apply, hπA i hi, Equiv.swap_apply_of_ne_of_ne hix hipx]
    have hσc : (Equiv.swap x (π x) * π).support.card ≤ n := by
      have := Equiv.Perm.card_support_swap_mul hx
      omega
    have key := decompOn_sub_mul α (decompOn_sub_swap_of_star α hr hxA hπxA (Ne.symm hx))
      (ih _ hσA hσc)
    rw [Equiv.swap_mul_self_mul] at key
    exact key.mono (le_of_eq (by ring))

theorem exists_invariant_of_swaps (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] (A : Finset (Fin d)) (a : Fin d) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (A.card < d ∨ Odd A.card ∨ A.card = 2 ∨ ringChar K ≠ 2) →
    (∀ b ∈ A, b ≠ a → PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) →
    ∃ α' : (Fin d → V) →ₘₗ[K] K,
      (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) → ∀ h, α' (h ∘ π) = α' h) ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  rcases lt_or_ge d 2 with hd | hd
  · refine ⟨0, fun _ _ _ _ _ _ _ α _ _ _ => ⟨α, fun π _ h => ?_, ?_⟩⟩
    · have hπ : h ∘ π = h := funext fun i =>
        congrArg h (Fin.ext (by have := i.isLt; have := (π i).isLt; omega))
      rw [hπ]
    · rw [zero_mul]
      exact partitionRankLE_zero_of_decompOn
        (DecompOn.zero.congr fun h _ => (sub_self (α h)).symm)
  · obtain ⟨C, hC⟩ := thm_approximate_symmetrisation d
    refine ⟨C * (1 + (3 * d * 1 + 3 * d + 1)) ^ C + (3 * d * 1 + 3 * d + 1) * C,
      fun K V _ _ _ A _ α r hA hr => ?_⟩
    have hb : ∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) →
        PartitionRankLE (fun h => α h - α (h ∘ π)) (3 * d * r) := by
      intro π hπ
      have hcard : π.support.card ≤ d := by
        have := card_le_univ π.support
        rwa [Fintype.card_fin] at this
      have D := decompOn_sub_of_star α hr d π hπ hcard
      exact partitionRankLE_of_decompOn hd (D.mono (le_of_eq (by ring)))
    obtain ⟨α', h1, h2⟩ := hC K V A α (3 * d * r) hA hb
    have hL : 3 * d * r ≤ polyBound (3 * d * 1 + 3 * d + 1) r :=
      polyBound_mul (le_polyBound_const (3 * d) r) (le_polyBound_one r)
    exact ⟨α', h1, partitionRankLE_mono hd h2 (polyBound_comp hL)⟩

theorem perm_fin_two_eq_one (u : Equiv.Perm (Fin 2)) (hu : u 0 = 0) : u = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  have hub : u 1 = 1 := by
    rcases eq_or_eq_of_ne_fin_two h01 (u 1) with h | h
    · exact absurd (u.injective (h.trans hu.symm)) h01.symm
    · exact h
  ext i
  rcases eq_or_eq_of_ne_fin_two h01 i with rfl | rfl
  · rw [hu]; rfl
  · rw [hub]; rfl

theorem exists_duals_of_partitionRankLE_two {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] {T : (Fin 2 → V) → K} {r : ℕ} (hT : PartitionRankLE T r) :
    ∃ φ ψ : Fin r → Module.Dual K V, ∀ h, T h = ∑ j, φ j (h 0) * ψ j (h 1) := by
  obtain ⟨A, a, b, hA, hT⟩ := hT
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  have key : ∀ j, ∃ p q : Module.Dual K V, ∀ h : Fin 2 → V,
      a j (fun i => h i) * b j (fun i => h i) = p (h 0) * q (h 1) := by
    intro j
    obtain ⟨i, hi⟩ := eq_singleton_of_fin_two (hA j)
    have ha := isMultilinearOn_of_eq (IsMultilinearOn.of_multilinearMap (A j) (a j)) hi
    have hb := isMultilinearOn_of_eq (IsMultilinearOn.of_multilinearMap ((A j)ᶜ) (b j))
      (congrArg compl hi)
    obtain ⟨p, hp⟩ := ha.exists_dual_of_singleton
    rcases eq_or_eq_of_ne_fin_two h01 i with rfl | rfl
    · have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by
        ext k
        rcases eq_or_eq_of_ne_fin_two h01 k with rfl | rfl <;> simp
      obtain ⟨q, hq⟩ := (isMultilinearOn_of_eq hb hc).exists_dual_of_singleton
      exact ⟨p, q, fun h => congrArg₂ (· * ·) (hp h) (hq h)⟩
    · have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by
        ext k
        rcases eq_or_eq_of_ne_fin_two h01 k with rfl | rfl <;> simp
      obtain ⟨q, hq⟩ := (isMultilinearOn_of_eq hb hc).exists_dual_of_singleton
      exact ⟨q, p, fun h => (congrArg₂ (· * ·) (hp h) (hq h)).trans (mul_comm _ _)⟩
  choose p q hpq using key
  exact ⟨p, q, fun h => by rw [hT h]; exact Finset.sum_congr rfl fun j _ => hpq j h⟩

theorem exists_bilinear_of_duals {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (u v : Fin m → Module.Dual K V) : ∃ β : (Fin 2 → V) →ₘₗ[K] K,
      (∀ h, β h = ∑ k, u k (h 0) * v k (h 1)) ∧ PartitionRankLE (⇑β) m := by
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  have hc : ({1} : Finset (Fin 2)) = {0}ᶜ := by
    ext i
    rcases eq_or_eq_of_ne_fin_two h01 i with rfl | rfl <;> simp
  have hU : ({0} ∪ {1} : Finset (Fin 2)) = univ := eq_univ_of_forall fun i => by
    rcases eq_or_eq_of_ne_fin_two h01 i with rfl | rfl <;> simp
  have hf : IsMultilinearOn univ (fun h : Fin 2 → V => ∑ k, u k (h 0) * v k (h 1)) :=
    IsMultilinearOn.sum univ fun k _ => isMultilinearOn_of_eq
      ((isMultilinearOn_dual_apply (0 : Fin 2) (u k)).mul_of_disjoint (singleton_nonempty _)
        (singleton_nonempty _) (disjoint_singleton.2 h01)
        (isMultilinearOn_dual_apply (1 : Fin 2) (v k))) hU
  refine ⟨hf.toMultilinearMapUniv, fun h => rfl, ?_⟩
  exact partitionRankLE_of_split (fun _ => {0}) (fun k h => u k (h 0)) (fun k h => v k (h 1))
    (fun _ => ⟨singleton_nonempty _, ⟨1, by simp⟩⟩)
    (fun k => isMultilinearOn_dual_apply (0 : Fin 2) (u k))
    (fun k => isMultilinearOn_of_eq (isMultilinearOn_dual_apply (1 : Fin 2) (v k)) hc)
    (fun h => rfl)

theorem exists_alternating_half {K V : Type} [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    ∀ (W : Submodule K (Module.Dual K V)), FiniteDimensional K W → Module.finrank K W ≤ n →
    ∀ B : V →ₗ[K] Module.Dual K V, (∀ x, B x ∈ W) → (∀ x, B x x = 0) →
    ∃ m, m ≤ n / 2 ∧ ∃ u v : Fin m → Module.Dual K V,
      ∀ x y, B x y = ∑ k, (u k x * v k y - u k y * v k x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW hn B hBW hB
  by_cases h0 : ∀ x y, B x y = 0
  · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun x y => by simp [h0]⟩
  obtain ⟨x0, y1, hxy⟩ : ∃ x y, B x y ≠ 0 := by
    by_contra hne
    exact h0 fun x y => by
      by_contra hxy
      exact hne ⟨x, y, hxy⟩
  have hskew : ∀ x y, B y x = -B x y := by
    intro x y
    have := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB x, hB y] at this
    linear_combination this
  obtain ⟨y0, h1⟩ : ∃ y0, B x0 y0 = 1 :=
    ⟨(B x0 y1)⁻¹ • y1, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxy]⟩
  have h2 : B y0 x0 = -1 := by rw [hskew x0 y0, h1]
  have hx0 : B x0 x0 = 0 := hB x0
  have hy0 : B y0 y0 = 0 := hB y0
  obtain ⟨B', hB'⟩ : ∃ B' : V →ₗ[K] Module.Dual K V,
      ∀ x, B' x = B x - B x y0 • B x0 + B x x0 • B y0 :=
    ⟨B - (B.flip y0).smulRight (B x0) + (B.flip x0).smulRight (B y0), fun x => by simp⟩
  have hB'v : ∀ x y, B' x y = B x y - B x y0 * B x0 y + B x x0 * B y0 y := by
    intro x y
    rw [hB']
    simp
  let W1 := W ⊓ LinearMap.ker (Module.Dual.eval K V x0)
  let W2 := W1 ⊓ LinearMap.ker (Module.Dual.eval K V y0)
  have hW1 : W1 < W := by
    refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨inf_le_left, B y0, hBW y0, fun hm => ?_⟩
    have := (Submodule.mem_inf.1 hm).2
    rw [LinearMap.mem_ker, Module.Dual.eval_apply, h2] at this
    exact neg_ne_zero.2 one_ne_zero this
  have hW2 : W2 < W1 := by
    refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨inf_le_left, B x0, Submodule.mem_inf.2 ⟨hBW x0, by
      rw [LinearMap.mem_ker, Module.Dual.eval_apply, hx0]⟩, fun hm => ?_⟩
    have := (Submodule.mem_inf.1 hm).2
    rw [LinearMap.mem_ker, Module.Dual.eval_apply, h1] at this
    exact one_ne_zero this
  have : FiniteDimensional K W1 := Submodule.finiteDimensional_of_le hW1.le
  have hW2f : FiniteDimensional K W2 := Submodule.finiteDimensional_of_le hW2.le
  have hr1 := Submodule.finrank_lt_finrank_of_lt hW1
  have hr2 := Submodule.finrank_lt_finrank_of_lt hW2
  have hB'W : ∀ x, B' x ∈ W2 := by
    intro x
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hB']
      exact W.add_mem (W.sub_mem (hBW x) (W.smul_mem _ (hBW x0))) (W.smul_mem _ (hBW y0))
    · rw [LinearMap.mem_ker, Module.Dual.eval_apply, hB'v, hx0, h2]
      ring
    · rw [LinearMap.mem_ker, Module.Dual.eval_apply, hB'v, h1, hy0]
      ring
  have hB'alt : ∀ x, B' x x = 0 := by
    intro x
    rw [hB'v, hB x, hskew x x0, hskew x y0]
    ring
  obtain ⟨m, hm, u, v, huv⟩ := ih (n - 2) (by omega) W2 hW2f (by omega) B' hB'W hB'alt
  refine ⟨m + 1, by omega, Fin.cons (B.flip y0) u, Fin.cons (B x0) v, fun x y => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.flip_apply]
  rw [← huv x y, hB'v, hskew y0 y, hskew x x0]
  ring

theorem exists_symmetric_bilinear_half : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (α : (Fin 2 → V) →ₘₗ[K] K) (r : ℕ),
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap 0 1)) r → ∃ α' : (Fin 2 → V) →ₘₗ[K] K,
      IsSymmetricOn univ ⇑α' ∧ PartitionRankLE (fun h => α h - α' h) (r / 2) := by
  intro K V _ _ _ α r hr
  obtain ⟨φ, ψ, hφψ⟩ := exists_duals_of_partitionRankLE_two hr
  obtain ⟨B, hB⟩ : ∃ B : V →ₗ[K] Module.Dual K V, ∀ x, B x = ∑ j, φ j x • ψ j :=
    ⟨∑ j, (φ j).smulRight (ψ j), fun x => by simp⟩
  have hBv : ∀ x y, B x y = ∑ j, φ j x * ψ j y := fun x y => by
    rw [hB]
    simp
  have hDv : ∀ h : Fin 2 → V, α h - α (h ∘ Equiv.swap 0 1) = B (h 0) (h 1) := fun h => by
    rw [hφψ, hBv]
  have halt : ∀ x, B x x = 0 := by
    intro x
    have := hDv (fun _ => x)
    exact this.symm.trans (sub_eq_zero.2 rfl)
  have hW : FiniteDimensional K (Submodule.span K (Set.range ψ)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range ψ)
  have hWr : Module.finrank K (Submodule.span K (Set.range ψ)) ≤ r := by
    have := finrank_range_le_card (R := K) ψ
    rw [Fintype.card_fin] at this
    exact this
  have hBW : ∀ x, B x ∈ Submodule.span K (Set.range ψ) := fun x => by
    rw [hB]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨m, hm, u, v, huv⟩ := exists_alternating_half r _ hW hWr B hBW halt
  obtain ⟨β, hβ, hβr⟩ := exists_bilinear_of_duals u v
  have hswap : ∀ h, (α - β) (h ∘ Equiv.swap 0 1) = (α - β) h := by
    intro h
    rw [sub_apply, sub_apply, hβ, hβ]
    have e := hDv h
    rw [huv, Finset.sum_sub_distrib] at e
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linear_combination (-1 : K) * e
  refine ⟨α - β, fun π _ h => invariant_of_swap (f := ⇑(α - β)) (show (0 : Fin 2) ≠ 1 by simp)
    (fun u hu h => by rw [perm_fin_two_eq_one u hu]; rfl) hswap π h, ?_⟩
  have e : (fun h => α h - (α - β) h) = ⇑β := funext fun h => by
    rw [sub_apply]
    ring
  rw [e]
  exact partitionRankLE_mono (le_refl 2) hβr hm

theorem bilinear_half_sharp : ∀ s : ℕ, 1 ≤ s → ∃ (K V : Type) (_ : Field K) (_ : AddCommGroup V)
    (_ : Module K V) (α : (Fin 2 → V) →ₘₗ[K] K),
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap 0 1)) (2 * s) ∧
    ¬ PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap 0 1)) (2 * s - 1) ∧
    ∀ α' : (Fin 2 → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' →
      ¬ PartitionRankLE (fun h => α h - α' h) (s - 1) := by
  intro s hs
  obtain ⟨α, hα, hαr⟩ := exists_bilinear_of_duals (K := ℚ) (V := Fin s ⊕ Fin s → ℚ)
    (fun k => (LinearMap.proj (Sum.inl k) : (Fin s ⊕ Fin s → ℚ) →ₗ[ℚ] ℚ))
    (fun k => (LinearMap.proj (Sum.inr k) : (Fin s ⊕ Fin s → ℚ) →ₗ[ℚ] ℚ))
  have hD : ∀ x y : Fin s ⊕ Fin s → ℚ, α ![x, y] - α (![x, y] ∘ Equiv.swap 0 1) =
      ∑ k, (x (Sum.inl k) * y (Sum.inr k) - y (Sum.inl k) * x (Sum.inr k)) := by
    intro x y
    rw [hα, hα, ← Finset.sum_sub_distrib]
    simp
  have hlow : ∀ n, PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap 0 1)) n → 2 * s ≤ n := by
    intro n hn
    obtain ⟨φ, ψ, hφψ⟩ := exists_duals_of_partitionRankLE_two hn
    have hinj : Function.Injective (LinearMap.pi ψ) := by
      refine (injective_iff_map_eq_zero (LinearMap.pi ψ)).2 fun y hy => ?_
      have hψ : ∀ j, ψ j y = 0 := fun j => by
        have := congrFun hy j
        simpa using this
      have hz : ∀ x : Fin s ⊕ Fin s → ℚ,
          ∑ k, (x (Sum.inl k) * y (Sum.inr k) - y (Sum.inl k) * x (Sum.inr k)) = 0 := by
        intro x
        rw [← hD x y, hφψ]
        simp [hψ]
      funext c
      rcases c with k | k
      · have := hz (Pi.single (Sum.inr k) 1)
        simpa [Pi.single_apply] using this
      · have := hz (Pi.single (Sum.inl k) 1)
        simpa [Pi.single_apply] using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  refine ⟨ℚ, Fin s ⊕ Fin s → ℚ, inferInstance, inferInstance, inferInstance, α, ?_,
    fun h => by have := hlow _ h; omega, fun α' hα' hr => ?_⟩
  · have h1 := decompOn_of_partitionRankLE hαr Set.univ
    have h2 := h1.perm (Equiv.swap 0 1)
    rw [map_univ_perm] at h2
    refine partitionRankLE_of_decompOn (le_refl 2)
      (((h1.add (h2.const_mul (-1))).congr fun h _ => ?_).mono (by omega))
    show α h + -1 * α (h ∘ Equiv.swap 0 1) = α h - α (h ∘ Equiv.swap 0 1)
    ring
  · have e1 := decompOn_of_partitionRankLE hr Set.univ
    have e2 := e1.perm (Equiv.swap 0 1)
    rw [map_univ_perm] at e2
    have hD2 : PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap 0 1)) ((s - 1) + (s - 1)) :=
      partitionRankLE_of_decompOn (le_refl 2) ((e1.add (e2.const_mul (-1))).congr fun h _ => by
        show α h - α' h + -1 * (α (h ∘ Equiv.swap 0 1) - α' (h ∘ Equiv.swap 0 1)) =
          α h - α (h ∘ Equiv.swap 0 1)
        rw [hα' (Equiv.swap 0 1) (fun i hi => absurd (mem_univ i) hi) h]
        ring)
    have := hlow _ hD2
    omega

end P0038
