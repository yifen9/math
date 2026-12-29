module

public import P0056.Theorems

@[expose] public section

noncomputable section

namespace P0056

open B0166 Module

theorem cor_sharp (F : Type) [Field F] (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ (μ : BilinearProduct F (Fin (n * d) → F)) (V : Submodule F (Fin (n * d) → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧ finrank F V = d ∧
      NonzeroPowers μ n V ∧ n * finrank F V = finrank F (Fin (n * d) → F) := by
  obtain ⟨μ, V, h1, h2, h3, h4⟩ := sharpPowerBound F n d hn hd
  exact ⟨μ, V, h1, h2, h3, h4, by rw [h3, Module.finrank_fin_fun]⟩

theorem cor_power_target (F : Type) [Field F] (p : ℕ) [CharP F p] (hp : p.Prime) (a : ℕ)
    (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A] (μ : BilinearProduct F A)
    (hμ : IsCommAssocProduct μ) (hnil : IsNilpotentProduct (binaryProduct μ))
    (W : Submodule F A) (hW : ConsistsOfPowers μ (p ^ a) W) :
    p ^ a * finrank F W ≤ finrank F A :=
  frobeniusPowerSpaceBound F p hp a A μ hμ hnil W hW

theorem cor_scalar_powers (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (h : PowerSubspaceInequality F n) : Function.Surjective (fun t : F => t ^ n) := by
  by_contra hs
  have ha : ∃ a : F, ∀ b : F, b ^ n ≠ a := by
    by_contra h'
    exact hs fun a => by
      by_contra hb
      exact h' ⟨a, fun b hb' => hb ⟨b, hb'⟩⟩
  obtain ⟨μ, V, hμ, hvan, -, hV, hlt⟩ := missingRootPlane F n hn ha
  have := h (Fin (2 * n - 1) → F) μ hμ ⟨n + 1, hvan⟩ V hV
  omega

theorem cor_binary_form (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a b c : F)
    (hq : ∀ x y : F, a * x ^ 2 + b * x * y + c * y ^ 2 = 0 → x = 0 ∧ y = 0) :
    (∀ s : F, s ^ 2 ≠ b ^ 2 - 4 * a * c) ∧ ¬ PowerSubspaceInequality F 2 := by
  have hns : ∀ s : F, s ^ 2 ≠ b ^ 2 - 4 * a * c := by
    intro s hs
    have ha : a ≠ 0 := by
      intro ha
      exact one_ne_zero (hq 1 0 (by rw [ha]; ring)).1
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    obtain ⟨x, hx⟩ : ∃ x : F, 2 * a * x = s - b :=
      ⟨_, mul_div_cancel₀ (s - b) (mul_ne_zero h2 ha)⟩
    have key : 4 * a * (a * x ^ 2 + b * x * 1 + c * 1 ^ 2) = 0 := by
      linear_combination (2 * a * x + s + b) * hx + hs
    have h0 := hq x 1 ((mul_eq_zero.mp key).resolve_left (mul_ne_zero h4 ha))
    exact one_ne_zero h0.2
  refine ⟨hns, fun h => ?_⟩
  obtain ⟨t, ht⟩ := cor_scalar_powers F 2 le_rfl h (b ^ 2 - 4 * a * c)
  exact hns t ht

theorem cor_char_zero (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) :
    PowerSubspaceInequality F n ∧
    ∃ (k : ℕ) (μ : BilinearProduct F (Fin k → F)) (W : Submodule F (Fin k → F)),
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 2) ∧
      ConsistsOfPowers μ n W ∧ HasRootsWithNonzeroPower μ n n W ∧ k < n * finrank F W := by
  refine ⟨thm_source_bound F n (by omega) (Or.inl inferInstance), ?_⟩
  have hroot : ∀ {k : ℕ} (μ : BilinearProduct F (Fin k → F)) (W : Submodule F (Fin k → F)),
      ConsistsOfPowers μ n W → HasRootsWithNonzeroPower μ n n W := by
    intro k μ W hW w hw hw0
    obtain ⟨r, hr⟩ := hW w hw
    refine ⟨r, hr, ?_⟩
    rw [hr]
    exact hw0
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · obtain ⟨μ, W, hμ, hvan, -, hW, hlt⟩ := thm_target_seven F (by norm_num)
    refine ⟨7, μ, W, hμ, hvan, hW, hroot μ W hW, ?_⟩
    rwa [Module.finrank_fin_fun] at hlt
  · obtain ⟨μ, W, hμ, hvan, -, hW, hlt⟩ :=
      thm_target_three F n h3 (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨3 * n - 1, μ, W, hμ, hvan, hW, hroot μ W hW, ?_⟩
    rwa [Module.finrank_fin_fun] at hlt

def polarFormula {F : Type*} [Field F] (a b c : F) (x y : Fin 3 → F) : Fin 3 → F :=
  ![0, 0, 2 * a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + 2 * c * x 1 * y 1]

def polarProduct {F : Type*} [Field F] (a b c : F) : BilinearProduct F (Fin 3 → F) :=
  LinearMap.mk₂ F (polarFormula a b c)
    (fun x x' y => by
      funext i
      fin_cases i <;> simp [polarFormula]
      ring)
    (fun r x y => by
      funext i
      fin_cases i <;> simp [polarFormula]
      ring)
    (fun x y y' => by
      funext i
      fin_cases i <;> simp [polarFormula]
      ring)
    (fun r x y => by
      funext i
      fin_cases i <;> simp [polarFormula]
      ring)

theorem polarProduct_apply {F : Type*} [Field F] (a b c : F) (x y : Fin 3 → F) :
    polarProduct a b c x y = polarFormula a b c x y := rfl

theorem cor_polar_product (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a b c : F)
    (hq : ∀ x y : F, a * x ^ 2 + b * x * y + c * y ^ 2 = 0 → x = 0 ∧ y = 0) :
    ∃ (μ : BilinearProduct F (Fin 3 → F)) (V : Submodule F (Fin 3 → F)),
      (∀ x y : Fin 3 → F, μ x y =
        ![0, 0, 2 * a * x 0 * y 0 + b * (x 0 * y 1 + x 1 * y 0) + 2 * c * x 1 * y 1]) ∧
      (∀ x : Fin 3 → F, x ∈ V ↔ x 2 = 0) ∧
      IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 3 ∧ finrank F V = 2 ∧
      NonzeroPowers μ 2 V ∧ finrank F (Fin 3 → F) < 2 * finrank F V := by
  let π : (Fin 3 → F) →ₗ[F] F := LinearMap.proj 2
  have hmem : ∀ x : Fin 3 → F, x ∈ LinearMap.ker π ↔ x 2 = 0 := fun x => LinearMap.mem_ker
  have hdim : finrank F (LinearMap.ker π) = 2 := by
    have hr : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr fun t => ⟨fun _ => t, rfl⟩
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  refine ⟨polarProduct a b c, LinearMap.ker π, fun x y => rfl, hmem, ⟨fun x y z => ?_,
    fun x y => ?_⟩, ⟨by norm_num, fun xs z hlen => ?_⟩, hdim, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [polarProduct_apply, polarFormula]
  · funext i
    fin_cases i <;> simp [polarProduct_apply, polarFormula]
    ring
  · rcases xs with _ | ⟨u, _ | ⟨v, _ | ⟨w, xs⟩⟩⟩ <;> simp at hlen
    funext i
    fin_cases i <;> simp [binaryProduct, polarProduct_apply, polarFormula]
  · intro v hv hv0 hpow
    have e : power (polarProduct a b c) 2 v 2 =
        2 * (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2) := by
      rw [power_two, polarProduct_apply]
      change 2 * a * v 0 * v 0 + b * (v 0 * v 1 + v 1 * v 0) + 2 * c * v 1 * v 1 = _
      ring
    rw [hpow, Pi.zero_apply] at e
    have hz : a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2 = 0 :=
      (mul_eq_zero.mp e.symm).resolve_left h2
    obtain ⟨h0, h1⟩ := hq (v 0) (v 1) hz
    apply hv0
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact (hmem v).mp hv
  · simp [hdim]

end P0056
