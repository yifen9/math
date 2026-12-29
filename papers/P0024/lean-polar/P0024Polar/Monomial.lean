module

public import P0024Polar.Boundary
public import B0061.RandomSubmatrix

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139

section Monomial

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {n : ℕ}

theorem mulVec_monomial {C : Matrix (Fin n) (Fin n) (ZMod p)} (σ : Equiv.Perm (Fin n))
    (w : Fin n → ZMod p) (hC : ∀ i j, C i j = if j = σ i then w i else 0) (v : Fin n → ZMod p)
    (i : Fin n) : (C *ᵥ v) i = w i * v (σ i) := by
  simp only [mulVec, dotProduct, hC, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

theorem sideEntropy_monomial {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {C : Matrix (Fin n) (Fin n) (ZMod p)} (σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p)
    (hw : ∀ i, w i ≠ 0) (hC : ∀ i j, C i j = if j = σ i then w i else 0) (S : Finset (Fin n)) :
    sideEntropy μ C S =
      ∑ j : Fin n, if σ.symm j ∈ S then entropyNats μ id else entropyNats μ Prod.snd := by
  let G : Fin n → ZMod p × 𝒴 → (ZMod p × 𝒴) ⊕ 𝒴 :=
    fun j b => if σ.symm j ∈ S then Sum.inl b else Sum.inr b.2
  have hG : ∀ (ω ω' : Fin n → ZMod p × 𝒴),
      ((fun i : ↥(S.disjSum (univ : Finset (Fin n))) => sourceFamily C ω i) =
        fun i : ↥(S.disjSum (univ : Finset (Fin n))) => sourceFamily C ω' i) ↔
      ((fun j => G j (ω j)) = fun j => G j (ω' j)) := by
    intro ω ω'
    rw [restrict_eq_iff]
    constructor
    · intro h
      funext j
      have h2 : (ω j).2 = (ω' j).2 := by
        have := h (Sum.inr j) (by simp)
        simpa [sourceFamily_inr] using this
      by_cases hj : σ.symm j ∈ S
      · have h1 := h (Sum.inl (σ.symm j)) (by simpa using hj)
        simp only [sourceFamily_inl, Sum.inl.injEq, mulVec_monomial σ w hC,
          Equiv.apply_symm_apply] at h1
        have h3 : (ω j).1 = (ω' j).1 := mul_left_cancel₀ (hw _) h1
        have h4 : ω j = ω' j := Prod.ext h3 h2
        simp only [G, hj, ↓reduceIte, h4]
      · simp only [G, hj, ↓reduceIte, h2]
    · intro h i hi
      have hj : ∀ j, G j (ω j) = G j (ω' j) := fun j => congrFun h j
      rcases i with i | j
      · simp only [inl_mem_disjSum] at hi
        have := hj (σ i)
        simp only [G, Equiv.symm_apply_apply, hi, ↓reduceIte, Sum.inl.injEq] at this
        simp only [sourceFamily_inl, mulVec_monomial σ w hC, this]
      · have := hj j
        simp only [sourceFamily_inr]
        by_cases hS : σ.symm j ∈ S
        · simp only [G, hS, ↓reduceIte, Sum.inl.injEq] at this
          rw [this]
        · simp only [G, hS, ↓reduceIte, Sum.inr.injEq] at this
          rw [this]
  unfold sideEntropy setEntropy
  rw [entropyNats_congr _ (g := fun ω j => G j (ω j)) hG, entropyNats_prodLaw fun _ => hμ]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : σ.symm j ∈ S
  · simp only [G, hj, ↓reduceIte]
    exact entropyNats_congr μ fun b b' =>
      ⟨fun h => Sum.inl_injective h, fun h => congrArg Sum.inl h⟩
  · simp only [G, hj, ↓reduceIte]
    exact entropyNats_congr μ fun b b' =>
      ⟨fun h => Sum.inr_injective h, fun h => congrArg Sum.inr h⟩

theorem outputEntropy_monomial {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {C : Matrix (Fin n) (Fin n) (ZMod p)} (σ : Equiv.Perm (Fin n)) (w : Fin n → ZMod p)
    (hw : ∀ i, w i ≠ 0) (hC : ∀ i j, C i j = if j = σ i then w i else 0) (S : Finset (Fin n)) :
    outputEntropy μ C S = S.card * sourceEntropy (p := p) μ := by
  have hS := sideEntropy_monomial hμ σ w hw hC S
  have h0 := sideEntropy_empty hμ C
  rw [Fintype.card_fin] at h0
  have hcount : ∀ c : ℝ, ∑ j : Fin n, (if σ.symm j ∈ S then c else 0) = S.card * c := by
    intro c
    rw [← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hdiff : sideEntropy μ C S - sideEntropy μ C ∅ =
      S.card * (entropyNats μ id - entropyNats μ Prod.snd) := by
    rw [hS, h0, ← hcount]
    rw [show (n : ℝ) * entropyNats μ Prod.snd = ∑ _j : Fin n, entropyNats μ Prod.snd by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul], ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  unfold outputEntropy sourceEntropy
  rw [hdiff, mul_div_assoc]

variable {d : ℕ}

theorem cor_monomial_profile (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hd : 0 < d) (hA : B0034.Statements.IsMonomial A) (hμ : B0139.Statements.IsProbability μ)
    (k : ℕ) :
    (∀ S : Finset (Fin (d ^ k)), outputEntropy μ (B0061.Statements.kronPow A k) S =
      S.card * B0139.Statements.condEntropy p μ Prod.fst Prod.snd) ∧
    ∀ s : ℝ, B0139.Statements.meanOutputEntropy p A μ k s =
        s * B0139.Statements.condEntropy p μ Prod.fst Prod.snd ∧
      B0139.Statements.meanConditionalOutputEntropy p A μ k s =
        B0139.Statements.condEntropy p μ Prod.fst Prod.snd := by
  have hμ' : IsLaw μ := hμ
  obtain ⟨τ, c, hc, hτ⟩ := kronPow_of_isMonomial hA k
  have hf : ∀ S : Finset (Fin (d ^ k)), outputEntropy μ (B0061.Statements.kronPow A k) S =
      S.card * B0139.Statements.condEntropy p μ Prod.fst Prod.snd := fun S => by
    rw [condEntropy_fst_snd]
    exact outputEntropy_monomial hμ' τ c hc hτ S
  exact ⟨hf, fun s => means_of_modular A μ k _ hd hf s⟩

end Monomial

end P0024Polar
