module

public import B0181
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace P0058Spectra

open B0178 B0181 DifferencePolynomial

variable {m n k l : ℕ}

def conjunction (e : List (DifferencePolynomial m k)) (d : List (DifferencePolynomial n l)) :
    List (DifferencePolynomial (m + n) (k + l)) :=
  e.map (rename (Fin.castAdd n) (Fin.castAdd l)) ++ d.map (rename (Fin.natAdd m) (Fin.natAdd k))

theorem eval_append_left {K : Type} [Field K] (σ : Fin k → K ≃+* K) (τ : Fin l → K ≃+* K)
    (x : Fin m → K) (y : Fin n → K) (f : DifferencePolynomial m k) :
    (rename (Fin.castAdd n) (Fin.castAdd l) f).eval (Fin.append σ τ) (Fin.append x y) =
      f.eval σ x := by
  rw [eval_rename]
  simp only [Function.comp_def, Fin.append_left]

theorem eval_append_right {K : Type} [Field K] (σ : Fin k → K ≃+* K) (τ : Fin l → K ≃+* K)
    (x : Fin m → K) (y : Fin n → K) (f : DifferencePolynomial n l) :
    (rename (Fin.natAdd m) (Fin.natAdd k) f).eval (Fin.append σ τ) (Fin.append x y) =
      f.eval τ y := by
  rw [eval_rename]
  simp only [Function.comp_def, Fin.append_right]

theorem eval_ringHom {K L : Type} [Field K] [Field L] (φ : K →+* L) (σ : Fin k → K ≃+* K)
    (τ : Fin k → L ≃+* L) (h : ∀ j z, φ (σ j z) = τ j (φ z)) (x : Fin m → K)
    (f : DifferencePolynomial m k) : φ (f.eval σ x) = f.eval τ (φ ∘ x) := by
  induction f <;> simp_all [DifferencePolynomial.eval]

theorem zmod_finrank_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K]
    [CharP K p] :
    letI := ZMod.algebra K p
    Module.finrank (ZMod p) K ≠ 0 := by
  let := ZMod.algebra K p
  intro h
  have H := FiniteField.pow_finrank_eq_natCard p K
  rw [h, pow_zero] at H
  exact (Finite.one_lt_card (α := K)).ne H

theorem exists_common_finite_field (p : ℕ) [Fact p.Prime] (K₁ K₂ : Type) [Field K₁] [Field K₂]
    [Finite K₁] [Finite K₂] [CharP K₁ p] [CharP K₂ p] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p),
      Nonempty (K₁ →+* L) ∧ Nonempty (K₂ →+* L) := by
  let := ZMod.algebra K₁ p
  let := ZMod.algebra K₂ p
  have hn : Module.finrank (ZMod p) K₁ * Module.finrank (ZMod p) K₂ ≠ 0 :=
    mul_ne_zero (zmod_finrank_ne_zero p K₁) (zmod_finrank_ne_zero p K₂)
  have hr := GaloisField.finrank p hn
  obtain ⟨f₁⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K₁)
    (L := GaloisField p (Module.finrank (ZMod p) K₁ * Module.finrank (ZMod p) K₂))
    (by rw [hr]; exact dvd_mul_right _ _)
  obtain ⟨f₂⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K₂)
    (L := GaloisField p (Module.finrank (ZMod p) K₁ * Module.finrank (ZMod p) K₂))
    (by rw [hr]; exact dvd_mul_left _ _)
  exact ⟨_, inferInstance, inferInstance, inferInstance, ⟨f₁.toRingHom⟩, ⟨f₂.toRingHom⟩⟩

theorem ringHom_frobenius_pow (p : ℕ) [Fact p.Prime] {K L : Type} [Field K] [Field L]
    [Finite L] [CharP L p] (φ : K →+* L) (σ : K ≃+* K) (a : ℕ) (ha : ∀ z, σ z = z ^ (p ^ a))
    (z : K) :
    φ (σ z) = (frobeniusEquiv L p ^ a) (φ z) := by
  rw [ha, map_pow, frobeniusEquiv_pow_apply]

theorem spectrum_conjunction (e₁ d₁ : List (DifferencePolynomial m k))
    (e₂ d₂ : List (DifferencePolynomial n l)) :
    (DifferenceSystem.mk (m + n) (k + l) (conjunction e₁ e₂) (conjunction d₁ d₂)).spectrum =
      (DifferenceSystem.mk m k e₁ d₁).spectrum ∩ (DifferenceSystem.mk n l e₂ d₂).spectrum := by
  ext p
  rw [Set.mem_inter_iff, DifferenceSystem.mem_spectrum_mk, DifferenceSystem.mem_spectrum_mk,
    DifferenceSystem.mem_spectrum_mk]
  constructor
  · rintro ⟨hp, L, _, _, _, σ, x, he, hd⟩
    unfold conjunction at he hd
    have hl : ∀ f : DifferencePolynomial m k,
        (rename (Fin.castAdd n) (Fin.castAdd l) f).eval σ x =
          f.eval (σ ∘ Fin.castAdd l) (x ∘ Fin.castAdd n) := fun f => eval_rename _ _ _ _ f
    have hr : ∀ f : DifferencePolynomial n l,
        (rename (Fin.natAdd m) (Fin.natAdd k) f).eval σ x =
          f.eval (σ ∘ Fin.natAdd k) (x ∘ Fin.natAdd m) := fun f => eval_rename _ _ _ _ f
    refine ⟨⟨hp, L, inferInstance, inferInstance, inferInstance, σ ∘ Fin.castAdd l,
      x ∘ Fin.castAdd n, fun f hf => ?_, fun f hf => ?_⟩, ⟨hp, L, inferInstance, inferInstance,
      inferInstance, σ ∘ Fin.natAdd k, x ∘ Fin.natAdd m, fun f hf => ?_, fun f hf => ?_⟩⟩
    · rw [← hl]
      exact he _ (List.mem_append_left _ (List.mem_map_of_mem hf))
    · rw [← hl]
      exact hd _ (List.mem_append_left _ (List.mem_map_of_mem hf))
    · rw [← hr]
      exact he _ (List.mem_append_right _ (List.mem_map_of_mem hf))
    · rw [← hr]
      exact hd _ (List.mem_append_right _ (List.mem_map_of_mem hf))
  · rintro ⟨⟨hp, K₁, _, _, _, σ₁, x₁, he₁, hd₁⟩, ⟨-, K₂, _, _, _, σ₂, x₂, he₂, hd₂⟩⟩
    have := Fact.mk hp
    choose a ha using fun j => exists_pow_frobenius_eq (p := p) (σ₁ j)
    choose b hb using fun j => exists_pow_frobenius_eq (p := p) (σ₂ j)
    obtain ⟨L, _, _, _, ⟨φ₁⟩, ⟨φ₂⟩⟩ := exists_common_finite_field p K₁ K₂
    let τ₁ : Fin k → L ≃+* L := fun j => frobeniusEquiv L p ^ a j
    let τ₂ : Fin l → L ≃+* L := fun j => frobeniusEquiv L p ^ b j
    have h₁ : ∀ f : DifferencePolynomial m k, φ₁ (f.eval σ₁ x₁) = f.eval τ₁ (φ₁ ∘ x₁) :=
      eval_ringHom φ₁ σ₁ τ₁ (fun j => ringHom_frobenius_pow p φ₁ (σ₁ j) (a j) (ha j)) x₁
    have h₂ : ∀ f : DifferencePolynomial n l, φ₂ (f.eval σ₂ x₂) = f.eval τ₂ (φ₂ ∘ x₂) :=
      eval_ringHom φ₂ σ₂ τ₂ (fun j => ringHom_frobenius_pow p φ₂ (σ₂ j) (b j) (hb j)) x₂
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, Fin.append τ₁ τ₂,
      Fin.append (φ₁ ∘ x₁) (φ₂ ∘ x₂), fun f hf => ?_, fun f hf => ?_⟩
    · unfold conjunction at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [eval_append_left, ← h₁, he₁ g hg, map_zero]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [eval_append_right, ← h₂, he₂ g hg, map_zero]
    · unfold conjunction at hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [eval_append_left, ← h₁]
        exact (map_ne_zero φ₁).mpr (hd₁ g hg)
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [eval_append_right, ← h₂]
        exact (map_ne_zero φ₂).mpr (hd₂ g hg)

theorem isExistentialSpectrum_inter {s t : Set ℕ} (hs : IsExistentialSpectrum s)
    (ht : IsExistentialSpectrum t) : IsExistentialSpectrum (s ∩ t) := by
  obtain ⟨⟨m, k, e₁, d₁⟩, rfl⟩ := hs
  obtain ⟨⟨n, l, e₂, d₂⟩, rfl⟩ := ht
  exact ⟨_, spectrum_conjunction e₁ d₁ e₂ d₂⟩

end P0058Spectra
