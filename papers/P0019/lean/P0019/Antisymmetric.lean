module

public import P0019.ProductBasis
public import P0019.Factorial
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace P0019

open B0077 Matrix

def relabelEquiv {ι κ : Type*} (q : ℕ) (τ : ι ≃ κ) : (ι → Fin q) ≃ (κ → Fin q) where
  toFun x := x ∘ τ.symm
  invFun w := w ∘ τ
  left_inv x := funext fun i => by simp
  right_inv w := funext fun j => by simp

@[simp] theorem relabelEquiv_apply {ι κ : Type*} (q : ℕ) (τ : ι ≃ κ) (x : ι → Fin q) (j : κ) :
    relabelEquiv q τ x j = x (τ.symm j) := rfl

theorem vonNeumannEntropy_reducedState_relabel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {q : ℕ} (ψ : (ι → Fin q) → ℂ) (τ : ι ≃ κ) (A : Finset κ) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (fun w => ψ (w ∘ τ)) A) =
      vonNeumannEntropy (reducedState (D := fun _ => q) ψ (A.map τ.symm.toEmbedding)) := by
  set A' := A.map τ.symm.toEmbedding with hA'
  have hmem : ∀ i, i ∈ A' ↔ τ i ∈ A := fun i => by simp [hA', Finset.mem_map_equiv]
  let gA : Configuration (fun _ : κ => q) (· ∈ A) ≃ Configuration (fun _ : ι => q) (· ∈ A') :=
    { toFun := fun x j => x ⟨τ j, (hmem j).1 j.2⟩
      invFun := fun x i => x ⟨τ.symm i, (hmem _).2 (by simp)⟩
      left_inv := fun x => funext fun i => congrArg x (Subtype.ext (by simp))
      right_inv := fun x => funext fun j => congrArg x (Subtype.ext (by simp)) }
  let gB : Configuration (fun _ : κ => q) (· ∉ A) ≃ Configuration (fun _ : ι => q) (· ∉ A') :=
    { toFun := fun x j => x ⟨τ j, fun h => j.2 ((hmem j).2 h)⟩
      invFun := fun x i => x ⟨τ.symm i, fun h => i.2 (by simpa using (hmem _).1 h)⟩
      left_inv := fun x => funext fun i => congrArg x (Subtype.ext (by simp))
      right_inv := fun x => funext fun j => congrArg x (Subtype.ext (by simp)) }
  rw [reducedState_eq_submatrix (D := fun _ => q) (fun w => ψ (w ∘ τ)) A gA gB
    (matricization (D := fun _ => q) ψ A') ?_,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    reducedState_eq_mul_conjTranspose]
  · rfl
  · intro x z
    simp only [matricization]
    congr 1
    funext i
    by_cases h : τ i ∈ A
    · have h' : i ∈ A' := (hmem i).2 h
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, h', gA]
    · have h' : i ∉ A' := fun h'' => h ((hmem i).1 h'')
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, h', gB]

theorem cor_product_basis_sites {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 2 ≤ q)
    (hι : 1 ≤ Fintype.card ι) (ψ : (ι → Fin q) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ u : (ι → Fin q) → ι → Fin q → ℂ,
      (∀ x y, star (productVector (D := fun _ => q) (u x)) ⬝ᵥ
          productVector (D := fun _ => q) (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x => ‖star (productVector (D := fun _ => q) (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
        Fintype.card ι * (Real.binEntropy (min (1 - 1 / (q : ℝ))
            (500 * averageEntanglementEntropy (D := fun _ => q) ψ / Fintype.card ι)) /
              Real.log 2 +
          min (1 - 1 / (q : ℝ))
            (500 * averageEntanglementEntropy (D := fun _ => q) ψ / Fintype.card ι) *
              Real.logb 2 ((q : ℝ) - 1)) := by
  obtain ⟨τ, -⟩ : ∃ τ : ι ≃ Fin (Fintype.card ι), True := ⟨Fintype.equivFin ι, trivial⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : (Fin (Fintype.card ι) → Fin q) → ℂ, φ = fun w => ψ (w ∘ τ) :=
    ⟨_, rfl⟩
  have hφ : star φ ⬝ᵥ φ = 1 := by
    rw [← hψ, hφdef]
    simp only [dotProduct, Pi.star_apply]
    exact Fintype.sum_equiv (relabelEquiv q τ).symm _ _ fun w => rfl
  have hE : averageEntanglementEntropy (D := fun _ => q) φ =
      averageEntanglementEntropy (D := fun _ => q) ψ := by
    rw [hφdef]
    simp only [averageEntanglementEntropy, Fintype.card_fin, vonNeumannEntropy_reducedState_relabel]
    congr 1
    exact Fintype.sum_equiv τ.symm.finsetCongr _ _ fun A => by rw [Equiv.finsetCongr_apply]
  obtain ⟨u, hu, hH⟩ := thm_product_basis_entropy (Fintype.card ι) q hι hq (fun _ => q)
    (fun _ => ⟨le_trans (by norm_num) hq, le_rfl⟩) φ hφ
  rw [hE] at hH
  have hpv : ∀ x y : ι → Fin q,
      productVector (D := fun _ => q) (fun i => u (relabelEquiv q τ x) (τ i)) y =
        productVector (D := fun _ => q) (u (relabelEquiv q τ x)) (relabelEquiv q τ y) := by
    intro x y
    simp only [productVector]
    exact Fintype.prod_equiv τ _ _ fun i => by simp
  have hdot : ∀ (x : ι → Fin q) (f : (Fin (Fintype.card ι) → Fin q) → ℂ),
      star (productVector (D := fun _ => q) (fun i => u (relabelEquiv q τ x) (τ i))) ⬝ᵥ
          (fun w => f (relabelEquiv q τ w)) =
        star (productVector (D := fun _ => q) (u (relabelEquiv q τ x))) ⬝ᵥ f := by
    intro x f
    simp only [dotProduct, Pi.star_apply, hpv]
    exact Fintype.sum_equiv (relabelEquiv q τ) _ _ fun w => rfl
  have hψφ : ψ = fun w => φ (relabelEquiv q τ w) := by
    funext w
    rw [hφdef]
    exact congrArg ψ (funext fun i => by simp)
  refine ⟨fun x i => u (relabelEquiv q τ x) (τ i), fun x y => ?_, ?_⟩
  · beta_reduce
    have e : productVector (D := fun _ => q) (fun i => u (relabelEquiv q τ y) (τ i)) =
        fun w => productVector (D := fun _ => q) (u (relabelEquiv q τ y)) (relabelEquiv q τ w) :=
      funext (hpv y)
    rw [e, hdot x (productVector (D := fun _ => q) (u (relabelEquiv q τ y))), hu]
    by_cases h : x = y
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h ((relabelEquiv q τ).injective h')), ite_eq_right h]
  · beta_reduce
    have hc : ∀ x, star (productVector (D := fun _ => q)
        (fun i => u (relabelEquiv q τ x) (τ i))) ⬝ᵥ ψ =
          star (productVector (D := fun _ => q) (u (relabelEquiv q τ x))) ⬝ᵥ φ := fun x => by
      conv_lhs => rw [hψφ]
      exact hdot x φ
    have hS : shannonEntropy (fun x => ‖star (productVector (D := fun _ => q)
        (fun i => u (relabelEquiv q τ x) (τ i))) ⬝ᵥ ψ‖ ^ 2) =
          shannonEntropy (fun x => ‖star (productVector (D := fun _ => q) (u x)) ⬝ᵥ φ‖ ^ 2) := by
      simp only [shannonEntropy, hc]
      exact Fintype.sum_equiv (relabelEquiv q τ) _ _ fun x => rfl
    rw [hS]
    exact hH

theorem logb_choose_le (r : ℕ) : Real.logb 2 ((2 * r).choose r) ≤ 2 * r := by
  have hC : (((2 * r).choose r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * r) r
  have hpos : (0 : ℝ) < ((2 * r).choose r : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  calc Real.logb 2 ((2 * r).choose r) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * r)) :=
        Real.logb_le_logb_of_le one_lt_two hpos hC
    _ = 2 * r := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        norm_cast

theorem cor_antisymmetric_average (r : ℕ) :
    averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) ≤
      Real.logb 2 ((2 * r).choose r) ∧
    Real.logb 2 ((2 * r).choose r) ≤ 2 * r :=
  ⟨averageEntanglementEntropy_le_of_forall _ fun A =>
    vonNeumannEntropy_reducedState_permutationMatrixState_le A, logb_choose_le r⟩

theorem binEntropy_mul_le {r : ℕ} (hr : 2000 ≤ r) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 2 * r) :
    (r : ℝ) * r * (Real.binEntropy (min (1 / 2) (500 * E / (r * r))) / Real.log 2) ≤
      2000 * Real.logb 2 r.factorial := by
  have hl := Real.log_pos one_lt_two
  have hr0 : (2000 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1000 / r := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos (by norm_num) hrpos
  have hph : p ≤ 2⁻¹ := by
    rw [hp, div_le_iff₀ hrpos]
    linarith
  have hp1 : 0 < 1 - p := by linarith
  have hpr : p * r = 1000 := by rw [hp]; exact div_mul_cancel₀ _ hrpos.ne'
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min (1 / 2) (500 * E / (r * r)) := ⟨_, rfl⟩
  rw [← hα]
  have hα0 : 0 ≤ α := by
    rw [hα]
    exact le_min (by norm_num) (div_nonneg (by linarith) (by positivity))
  have hαp : α ≤ p := by
    rw [hα]
    refine (min_le_right _ _).trans ?_
    rw [hp, div_le_div_iff₀ (mul_pos hrpos hrpos) hrpos]
    nlinarith
  have hb1 : Real.binEntropy α ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hα0, hαp.trans hph⟩ ⟨hp0.le, hph⟩ hαp
  have hb2 : Real.binEntropy p ≤ p * (Real.log r - Real.log 1000) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have e1 : Real.log p = Real.log 1000 - Real.log r := by
      rw [hp, Real.log_div (by norm_num) hrpos.ne']
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp1)
    rw [Real.log_inv] at h1
    have h2 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
      rw [mul_sub, mul_inv_cancel₀ hp1.ne', mul_one]
      ring
    have h3 : (1 - p) * (-Real.log (1 - p)) ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h1 hp1.le
    rw [e1]
    linarith
  have h1000 : 1 ≤ Real.log 1000 := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 1000)
    rwa [Real.log_exp] at h
  have h9 : 2 * Real.log 3 ≤ Real.log r := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by linarith : (9 : ℝ) ≤ r)
    have e : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hfac := log_factorial_ge r (by omega)
  have key : (r : ℝ) * r * Real.binEntropy α ≤ 2000 * Real.log r.factorial := by
    have s1 : (r : ℝ) * r * Real.binEntropy α ≤
        r * r * (p * (Real.log r - Real.log 1000) + p) :=
      mul_le_mul_of_nonneg_left (hb1.trans hb2) (by positivity)
    have s2 : (r : ℝ) * r * (p * (Real.log r - Real.log 1000) + p) =
        1000 * r * (Real.log r - Real.log 1000 + 1) := by
      linear_combination (r : ℝ) * (Real.log r - Real.log 1000 + 1) * hpr
    nlinarith [mul_le_mul_of_nonneg_left h1000 hrpos.le, mul_le_mul_of_nonneg_left h9 hrpos.le]
  calc (r : ℝ) * r * (Real.binEntropy α / Real.log 2) =
      (r * r * Real.binEntropy α) / Real.log 2 := by ring
    _ ≤ 2000 * Real.log r.factorial / Real.log 2 := div_le_div_of_nonneg_right key hl.le
    _ = 2000 * Real.logb 2 r.factorial := by rw [Real.logb]; ring

theorem cor_antisymmetric_basis_le_mul (r : ℕ) (hr : 2000 ≤ r) :
    (∃ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) ∧
      shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) ≤
        2000 * Real.logb 2 r.factorial) ∧
    ∀ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
      Real.logb 2 r.factorial ≤ shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hψ, -, -, hlow⟩ := thm_antisymmetric_state r hr1
  refine ⟨?_, hlow⟩
  have hcard : ((Fintype.card (Fin r × Fin r) : ℕ) : ℝ) = r * r := by simp
  have hcard1 : 1 ≤ Fintype.card (Fin r × Fin r) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨u, hu, hH⟩ := cor_product_basis_sites (ι := Fin r × Fin r) (q := 2) le_rfl hcard1
    (permutationMatrixState r) hψ
  refine ⟨u, hu, hH.trans ?_⟩
  have hE0 := averageEntanglementEntropy_nonneg (D := fun _ : Fin r × Fin r => 2)
    (permutationMatrixState r) hψ
  have hE := (cor_antisymmetric_average r).1.trans (cor_antisymmetric_average r).2
  calc _ = (r : ℝ) * r * (Real.binEntropy (min (1 / 2) (500 *
        averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) / (r * r))) /
          Real.log 2) := by
        rw [hcard]
        norm_num
    _ ≤ _ := binEntropy_mul_le hr hE0 hE

theorem cor_antisymmetric_no_linear_bound (c : ℝ) : ∃ r : ℕ, 1 ≤ r ∧
    ∀ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
      c * (averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) + 1) <
        shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈3 * |c|⌉₊ + 1 := ⟨_, rfl⟩
  have h2N : 0 < 2 ^ N := pow_pos (by norm_num) N
  refine ⟨3 * 2 ^ N, by omega, fun u hu => ?_⟩
  have hl := Real.log_pos one_lt_two
  obtain ⟨hψ, -, -, hlow⟩ := thm_antisymmetric_state (3 * 2 ^ N) (by omega)
  have hrR : ((3 * 2 ^ N : ℕ) : ℝ) = 3 * 2 ^ N := by norm_num
  have hr0 : (0 : ℝ) < ((3 * 2 ^ N : ℕ) : ℝ) := by rw [hrR]; positivity
  have hr1 : (1 : ℝ) ≤ ((3 * 2 ^ N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * 2 ^ N by omega)
  have hlogr : Real.log ((3 * 2 ^ N : ℕ) : ℝ) = Real.log 3 + N * Real.log 2 := by
    rw [hrR, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hfac := log_factorial_ge (3 * 2 ^ N) (by omega)
  rw [hlogr] at hfac
  have hF : ((3 * 2 ^ N : ℕ) : ℝ) * N ≤ Real.logb 2 ((3 * 2 ^ N).factorial) := by
    rw [Real.logb, le_div_iff₀ hl]
    linarith
  have hE0 := averageEntanglementEntropy_nonneg (D := fun _ : Fin (3 * 2 ^ N) × Fin (3 * 2 ^ N) =>
    2) (permutationMatrixState (3 * 2 ^ N)) hψ
  have hE := (cor_antisymmetric_average (3 * 2 ^ N)).1.trans
    (cor_antisymmetric_average (3 * 2 ^ N)).2
  have hcN : 3 * |c| < N := by
    have := Nat.le_ceil (3 * |c|)
    rw [hN]
    push_cast
    linarith
  have h1 : c * (averageEntanglementEntropy (D := fun _ => 2)
      (permutationMatrixState (3 * 2 ^ N)) + 1) ≤
        |c| * (averageEntanglementEntropy (D := fun _ => 2)
          (permutationMatrixState (3 * 2 ^ N)) + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have h2 : |c| * (averageEntanglementEntropy (D := fun _ => 2)
      (permutationMatrixState (3 * 2 ^ N)) + 1) ≤ |c| * (3 * ((3 * 2 ^ N : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have h3 : |c| * (3 * ((3 * 2 ^ N : ℕ) : ℝ)) < ((3 * 2 ^ N : ℕ) : ℝ) * N := by
    nlinarith
  have h4 := hlow u hu
  linarith

theorem vonNeumannEntropy_reducedState_le_card_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → Fin 2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset ι) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) ψ A) ≤ A.card := by
  have h := vonNeumannEntropy_le_logb_rank (posSemidef_reducedState (D := fun _ => 2) ψ A)
    ((trace_reducedState ψ A).trans hψ) (R := 2 ^ A.card) (by
      refine (Matrix.rank_le_card_width _).trans (le_of_eq ?_)
      simp [Fintype.card_pi])
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  exact h

theorem two_pow_le_choose {r m : ℕ} (hr : r ≤ 3) (hm : 2 * m ≤ r * r) :
    2 ^ m ≤ (2 * r).choose r := by
  interval_cases r <;> (have hm4 : m ≤ 4 := by omega) <;> interval_cases m <;>
    first | omega | decide

theorem cor_antisymmetric_small {r : ℕ} (hr : r ≤ 3) (ψ : (Fin r × Fin r → Fin 2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset (Fin r × Fin r)) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) ψ A) ≤ Real.logb 2 ((2 * r).choose r) := by
  have h1 := vonNeumannEntropy_reducedState_le_card_two ψ hψ A
  have h2 := vonNeumannEntropy_reducedState_le_card_two ψ hψ Aᶜ
  rw [vonNeumannEntropy_reducedState_compl] at h2
  have hkc : Aᶜ.card = r * r - A.card := by
    rw [Finset.card_compl]
    simp
  rw [hkc] at h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min A.card (r * r - A.card) := ⟨_, rfl⟩
  have hS : vonNeumannEntropy (reducedState (D := fun _ => 2) ψ A) ≤ m := by
    rw [hm, Nat.cast_min]
    exact le_min h1 h2
  have hm2 : 2 * m ≤ r * r := by
    have := min_le_left A.card (r * r - A.card)
    have := min_le_right A.card (r * r - A.card)
    omega
  have hpow := two_pow_le_choose hr hm2
  have hC : (0 : ℝ) < ((2 * r).choose r : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  refine hS.trans ((Real.le_logb_iff_rpow_le one_lt_two hC).mpr ?_)
  rw [Real.rpow_natCast]
  exact_mod_cast hpow

theorem cor_antisymmetric_rank_small {r : ℕ} (hr : r ≤ 3) (ψ : (Fin r × Fin r → Fin 2) → ℂ)
    (A : Finset (Fin r × Fin r)) :
    (matricization (D := fun _ => 2) ψ A).rank ≤ (2 * r).choose r := by
  have hh : (matricization (D := fun _ => 2) ψ A).rank ≤ 2 ^ A.card := by
    refine (Matrix.rank_le_card_height _).trans (le_of_eq ?_)
    simp [Fintype.card_pi]
  have hw : (matricization (D := fun _ => 2) ψ A).rank ≤ 2 ^ (r * r - A.card) := by
    refine (Matrix.rank_le_card_width _).trans (le_of_eq ?_)
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min A.card (r * r - A.card) := ⟨_, rfl⟩
  have hS : (matricization (D := fun _ => 2) ψ A).rank ≤ 2 ^ m := by
    rcases le_total A.card (r * r - A.card) with h | h
    · rw [hm, min_eq_left h]
      exact hh
    · rw [hm, min_eq_right h]
      exact hw
  have hm2 : 2 * m ≤ r * r := by
    have := min_le_left A.card (r * r - A.card)
    have := min_le_right A.card (r * r - A.card)
    omega
  exact hS.trans (two_pow_le_choose hr hm2)

theorem antisymmetric_regime {r : ℕ} (hr : 2000 ≤ r) :
    500 * averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) /
        (r : ℝ) ^ 2 ≤ 1 / 2 ∧
    0 < averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) := by
  obtain ⟨hψ, -, -, hlow⟩ := thm_antisymmetric_state r (by omega)
  have hE0 := averageEntanglementEntropy_nonneg (D := fun _ : Fin r × Fin r => 2)
    (permutationMatrixState r) hψ
  have hE := (cor_antisymmetric_average r).1.trans (cor_antisymmetric_average r).2
  have hr0 : (2000 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ r - 2000)]
  · by_contra hneg
    have hE00 : averageEntanglementEntropy (D := fun _ : Fin r × Fin r => 2)
        (permutationMatrixState r) = 0 := le_antisymm (not_lt.mp hneg) hE0
    have hcard1 : 1 ≤ Fintype.card (Fin r × Fin r) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    obtain ⟨u, hu, hH⟩ := cor_product_basis_sites (ι := Fin r × Fin r) (q := 2) le_rfl hcard1
      (permutationMatrixState r) hψ
    have hb : (Fintype.card (Fin r × Fin r) : ℝ) *
        (Real.binEntropy (min (1 - 1 / ((2 : ℕ) : ℝ)) (500 * 0 / Fintype.card (Fin r × Fin r))) /
            Real.log 2 +
          min (1 - 1 / ((2 : ℕ) : ℝ)) (500 * 0 / Fintype.card (Fin r × Fin r)) *
            Real.logb 2 (((2 : ℕ) : ℝ) - 1)) = 0 := by
      rw [mul_zero, zero_div, min_eq_right (show (0 : ℝ) ≤ 1 - 1 / ((2 : ℕ) : ℝ) by norm_num),
        Real.binEntropy_zero]
      ring
    rw [hE00, hb] at hH
    have h4 := hlow u hu
    have hpos : 0 < Real.logb 2 r.factorial :=
      Real.logb_pos one_lt_two
        (by exact_mod_cast (Nat.one_lt_factorial.mpr (by omega : 1 < r)))
    linarith

theorem cor_antisymmetric_log_factor (c : ℝ) : ∃ r : ℕ, 2000 ≤ r ∧
    500 * averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) /
        (r : ℝ) ^ 2 ≤ 1 / 2 ∧
    0 < averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) ∧
    ∀ u : (Fin r × Fin r → Fin 2) → Fin r × Fin r → Fin 2 → ℂ,
      (∀ x y, star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ
          productVector (D := fun _ => 2) (u y) = if x = y then 1 else 0) →
      c * averageEntanglementEntropy (D := fun _ => 2) (permutationMatrixState r) <
        shannonEntropy (fun x =>
          ‖star (productVector (D := fun _ => 2) (u x)) ⬝ᵥ permutationMatrixState r‖ ^ 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈3 * |c|⌉₊ + 11 := ⟨_, rfl⟩
  have h2N : 2048 ≤ 2 ^ N := by
    calc 2048 = 2 ^ 11 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr : 2000 ≤ 3 * 2 ^ N := by omega
  obtain ⟨hreg, hpos⟩ := antisymmetric_regime hr
  refine ⟨3 * 2 ^ N, hr, hreg, hpos, fun u hu => ?_⟩
  have hl := Real.log_pos one_lt_two
  obtain ⟨hψ, -, -, hlow⟩ := thm_antisymmetric_state (3 * 2 ^ N) (by omega)
  have hrR : ((3 * 2 ^ N : ℕ) : ℝ) = 3 * 2 ^ N := by norm_num
  have hr0 : (0 : ℝ) < ((3 * 2 ^ N : ℕ) : ℝ) := by rw [hrR]; positivity
  have hlogr : Real.log ((3 * 2 ^ N : ℕ) : ℝ) = Real.log 3 + N * Real.log 2 := by
    rw [hrR, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hfac := log_factorial_ge (3 * 2 ^ N) (by omega)
  rw [hlogr] at hfac
  have hF : ((3 * 2 ^ N : ℕ) : ℝ) * N ≤ Real.logb 2 ((3 * 2 ^ N).factorial) := by
    rw [Real.logb, le_div_iff₀ hl]
    linarith
  have hE := (cor_antisymmetric_average (3 * 2 ^ N)).1.trans
    (cor_antisymmetric_average (3 * 2 ^ N)).2
  have hcN : 3 * |c| + 10 < N := by
    have := Nat.le_ceil (3 * |c|)
    rw [hN]
    push_cast
    linarith
  have h1 : c * averageEntanglementEntropy (D := fun _ => 2)
      (permutationMatrixState (3 * 2 ^ N)) ≤
        |c| * averageEntanglementEntropy (D := fun _ => 2)
          (permutationMatrixState (3 * 2 ^ N)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
  have h2 : |c| * averageEntanglementEntropy (D := fun _ => 2)
      (permutationMatrixState (3 * 2 ^ N)) ≤ |c| * (2 * ((3 * 2 ^ N : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hE (abs_nonneg c)
  have h3 : |c| * (2 * ((3 * 2 ^ N : ℕ) : ℝ)) < ((3 * 2 ^ N : ℕ) : ℝ) * N := by
    have := mul_pos hr0 (show (0 : ℝ) < N - 2 * |c| by linarith [abs_nonneg c])
    nlinarith
  have h4 := hlow u hu
  linarith

theorem rank_matricization_permutationMatrixState_le_factorial (r : ℕ)
    (A : Finset (Fin r × Fin r)) :
    (matricization (D := fun _ => 2) (permutationMatrixState r) A).rank ≤ r.factorial := by
  let c : ℂ := (Real.sqrt r.factorial : ℂ)
  let P : Matrix (∀ _ : {p // p ∈ A}, Fin 2) (Equiv.Perm (Fin r)) ℂ :=
    fun y σ => if y = permutationMatrixRestrict A σ then ((Equiv.Perm.sign σ : ℤ) : ℂ) / c else 0
  let Q : Matrix (Equiv.Perm (Fin r)) (∀ _ : {p // p ∉ A}, Fin 2) ℂ :=
    fun σ z => if z = permutationMatrixRestrictCompl A σ then 1 else 0
  have hM : matricization (D := fun _ => 2) (permutationMatrixState r) A = P * Q := by
    ext y z
    simp only [matricization, permutationMatrixState_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : y = permutationMatrixRestrict A σ ∧ z = permutationMatrixRestrictCompl A σ
    · rw [ite_eq_left ((symm_eq_permutationMatrix_iff A y z σ).mpr h)]
      simp [P, Q, h.1, h.2, c]
    · rw [ite_eq_right (fun h' => h ((symm_eq_permutationMatrix_iff A y z σ).mp h'))]
      by_cases h₁ : y = permutationMatrixRestrict A σ
      · have h₂ : ¬ z = permutationMatrixRestrictCompl A σ := fun h₂ => h ⟨h₁, h₂⟩
        simp [P, Q, h₂]
      · simp [P, Q, h₁]
  rw [hM]
  calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Equiv.Perm (Fin r)) := Matrix.rank_le_card_width P
    _ = r.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

open scoped ComplexOrder in
theorem vonNeumannEntropy_reducedState_permutationMatrixState_le_min (r : ℕ)
    (A : Finset (Fin r × Fin r)) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (permutationMatrixState r) A) ≤
      Real.logb 2 ((min r.factorial ((2 * r).choose r) : ℕ) : ℝ) := by
  have h1 : vonNeumannEntropy (reducedState (D := fun _ => 2) (permutationMatrixState r) A) ≤
      Real.logb 2 (r.factorial : ℝ) := by
    apply vonNeumannEntropy_le_logb_rank (posSemidef_reducedState _ _)
    · rw [trace_reducedState, permutationMatrixState_norm]
    · rw [reducedState_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
      exact rank_matricization_permutationMatrixState_le_factorial r A
  have h2 := vonNeumannEntropy_reducedState_permutationMatrixState_le A
  rcases le_total r.factorial ((2 * r).choose r) with h | h
  · rw [min_eq_left h]
    exact h1
  · rw [min_eq_right h]
    exact h2

end P0019
