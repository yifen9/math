module

public import P0035.Sparsifiers

@[expose] public section

universe u v

namespace P0035

open Finset Matrix B0088
open scoped ComplexOrder

section Action

variable {G : Type u} [Group G] {X : Type v} [Fintype X] [DecidableEq X]

def actionLaplacian (ρ : G →* Equiv.Perm X) (g : G) : Matrix X X ℂ :=
  Matrix.of fun x y => (if x = y then (2 : ℂ) else 0) - (if y = ρ g x then 1 else 0) -
    (if x = ρ g y then 1 else 0)

noncomputable def schreierLaplacian {m : ℕ} (ρ : G →* Equiv.Perm X) (s : Fin m → G)
    (w : Fin m → ℝ) : Matrix X X ℂ :=
  ∑ i, (w i : ℂ) • actionLaplacian ρ (s i)

theorem actionLaplacian_mulVec (ρ : G →* Equiv.Perm X) (g : G) (v : X → ℂ) (x : X) :
    (actionLaplacian ρ g *ᵥ v) x = 2 * v x - v (ρ g x) - v ((ρ g).symm x) := by
  have h1 : ∑ y, (if x = y then (2 : ℂ) else 0) * v y = 2 * v x := by
    rw [sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) fun h => (h (mem_univ _)).elim]
    simp
  have h2 : ∑ y, (if y = ρ g x then (1 : ℂ) else 0) * v y = v (ρ g x) := by
    rw [sum_eq_single (ρ g x) (fun y _ hy => by simp [hy]) fun h => (h (mem_univ _)).elim]
    simp
  have h3 : ∑ y, (if x = ρ g y then (1 : ℂ) else 0) * v y = v ((ρ g).symm x) := by
    rw [sum_eq_single ((ρ g).symm x) (fun y _ hy => ?_) fun h => (h (mem_univ _)).elim]
    · simp
    · have hne : x ≠ ρ g y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
  simp only [actionLaplacian, mulVec, dotProduct, of_apply, sub_mul, sum_sub_distrib]
  rw [h1, h2, h3]

theorem quadratic_actionLaplacian (ρ : G →* Equiv.Perm X) (g : G) (v : X → ℂ) :
    star v ⬝ᵥ (actionLaplacian ρ g *ᵥ v) = ((∑ x, ‖v (ρ g x) - v x‖ ^ 2 : ℝ) : ℂ) := by
  have hc : ∑ x, star (v x) * v ((ρ g).symm x) = ∑ x, star (v (ρ g x)) * v x := by
    have := Equiv.sum_comp (ρ g) fun x => star (v x) * v ((ρ g).symm x)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm
  have hd : ∑ x, star (v (ρ g x)) * v (ρ g x) = ∑ x, star (v x) * v x :=
    Equiv.sum_comp (ρ g) fun x => star (v x) * v x
  have hn : ∀ x, ((‖v (ρ g x) - v x‖ ^ 2 : ℝ) : ℂ) =
      star (v (ρ g x) - v x) * (v (ρ g x) - v x) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  have e1 : ∑ x, star (v x) * (2 * v x - v (ρ g x) - v ((ρ g).symm x)) =
      2 * ∑ x, star (v x) * v x - ∑ x, star (v x) * v (ρ g x) -
        ∑ x, star (v x) * v ((ρ g).symm x) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, star (v (ρ g x) - v x) * (v (ρ g x) - v x) =
      ∑ x, star (v (ρ g x)) * v (ρ g x) - ∑ x, star (v (ρ g x)) * v x -
        ∑ x, star (v x) * v (ρ g x) + ∑ x, star (v x) * v x := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [star_sub]; ring
  simp only [dotProduct, Pi.star_apply, actionLaplacian_mulVec, Complex.ofReal_sum, hn]
  rw [e1, e2, hc, hd]
  ring

omit [Fintype X] in
theorem isHermitian_actionLaplacian (ρ : G →* Equiv.Perm X) (g : G) :
    (actionLaplacian ρ g).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  simp only [actionLaplacian, of_apply, star_sub, apply_ite (star : ℂ → ℂ), star_one, star_zero,
    star_ofNat, eq_comm (a := y) (b := x)]
  ring

theorem quadratic_schreierLaplacian {m : ℕ} (ρ : G →* Equiv.Perm X) (s : Fin m → G)
    (w : Fin m → ℝ) (v : X → ℂ) :
    star v ⬝ᵥ (schreierLaplacian ρ s w *ᵥ v) =
      ((∑ i, w i * ∑ x, ‖v (ρ (s i) x) - v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [schreierLaplacian, sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, quadratic_actionLaplacian, smul_eq_mul]
  simp only [Complex.ofReal_mul]

omit [Fintype X] in
theorem isHermitian_schreierLaplacian {m : ℕ} (ρ : G →* Equiv.Perm X) (s : Fin m → G)
    (w : Fin m → ℝ) : (schreierLaplacian ρ s w).IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun i _ => ?_
  rw [← isHermitian_iff_isSelfAdjoint]
  exact (isHermitian_actionLaplacian ρ (s i)).smul (Complex.conj_ofReal (w i))

end Action

theorem isNegativeType_actionEnergy {G : Type u} [Group G] [Fintype G] {X : Type v} [Fintype X]
    (ρ : G →* Equiv.Perm X) (v : X → ℂ) :
    IsNegativeType fun g => ∑ x, ‖v (ρ g x) - v x‖ ^ 2 := by
  have hs : ∀ g : G, ∑ x, ‖v (ρ g⁻¹ x) - v x‖ ^ 2 = ∑ x, ‖v (ρ g x) - v x‖ ^ 2 := by
    intro g
    calc ∑ x, ‖v (ρ g⁻¹ x) - v x‖ ^ 2 = ∑ x, ‖v (ρ g⁻¹ (ρ g x)) - v (ρ g x)‖ ^ 2 :=
          (Equiv.sum_comp (ρ g) fun x => ‖v (ρ g⁻¹ x) - v x‖ ^ 2).symm
      _ = ∑ x, ‖v (ρ g x) - v x‖ ^ 2 := sum_congr rfl fun x _ => by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply,
            norm_sub_rev]
  refine isNegativeType_of_sum_norm_sq (κ := X) (E := ℂ) (fun a x => v (ρ a⁻¹ x))
    (fun a b => ?_) hs
  show ∑ x, ‖v (ρ b⁻¹ x) - v (ρ a⁻¹ x)‖ ^ 2 = ∑ x, ‖v (ρ (a⁻¹ * b) x) - v x‖ ^ 2
  rw [← hs (a⁻¹ * b)]
  calc ∑ x, ‖v (ρ b⁻¹ x) - v (ρ a⁻¹ x)‖ ^ 2
      = ∑ x, ‖v (ρ b⁻¹ (ρ a x)) - v (ρ a⁻¹ (ρ a x))‖ ^ 2 :=
        (Equiv.sum_comp (ρ a) fun x => ‖v (ρ b⁻¹ x) - v (ρ a⁻¹ x)‖ ^ 2).symm
    _ = ∑ x, ‖v (ρ (a⁻¹ * b)⁻¹ x) - v x‖ ^ 2 := sum_congr rfl fun x _ => by
        have h1 : ρ a⁻¹ (ρ a x) = x := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        have h2 : ρ (a⁻¹ * b)⁻¹ x = ρ b⁻¹ (ρ a x) := by
          rw [_root_.mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]
        rw [h1, h2]

theorem cor_schreier_form {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G) {m : ℕ}
    (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (X : Type v) [Fintype X] (ρ : G →* Equiv.Perm X) (f : X → ℂ),
        (1 - ε) * ∑ i, w i * ∑ x, ‖f (ρ (s i) x) - f x‖ ^ 2 ≤
          ∑ i, w' i * ∑ x, ‖f (ρ (s i) x) - f x‖ ^ 2 ∧
        ∑ i, w' i * ∑ x, ‖f (ρ (s i) x) - f x‖ ^ 2 ≤
          (1 + ε) * ∑ i, w i * ∑ x, ‖f (ρ (s i) x) - f x‖ ^ 2 := by
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_negative_type hN s w hw hε0 hε1
  refine ⟨w', h0, hs, hc, ?_⟩
  intro X _ ρ f
  exact hd _ (isNegativeType_actionEnergy ρ f)

theorem cor_schreier {G : Type u} [Group G] [Fintype G] (hN : 2 ≤ Fintype.card G) {m : ℕ}
    (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ (X : Type v) [Fintype X] [DecidableEq X] (ρ : G →* Equiv.Perm X),
        (schreierLaplacian ρ s w' - (1 - ε) • schreierLaplacian ρ s w).PosSemidef ∧
        ((1 + ε) • schreierLaplacian ρ s w - schreierLaplacian ρ s w').PosSemidef := by
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_negative_type hN s w hw hε0 hε1
  refine ⟨w', h0, hs, hc, ?_⟩
  intro X _ _ ρ
  have hH := isHermitian_schreierLaplacian ρ s
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((hH w').sub ((hH w).smul (star_trivial (1 - ε)))) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_schreierLaplacian,
      quadratic_schreierLaplacian, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real]
    have := (hd _ (isNegativeType_actionEnergy ρ f)).1
    beta_reduce at this
    linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (((hH w).smul (star_trivial (1 + ε))).sub (hH w')) fun f => ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quadratic_schreierLaplacian,
      quadratic_schreierLaplacian, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real]
    have := (hd _ (isNegativeType_actionEnergy ρ f)).2
    beta_reduce at this
    linarith

def rightRegular (G : Type u) [Group G] : G →* Equiv.Perm G where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [mul_assoc]

def cayleyLaplacian {G : Type u} [Group G] [DecidableEq G] (g : G) : Matrix G G ℂ :=
  Matrix.of fun x y => (if x = y then (2 : ℂ) else 0) - (if y = x * g then 1 else 0) -
    (if x = y * g then 1 else 0)

noncomputable def cayleySum {G : Type u} [Group G] [DecidableEq G] {m : ℕ} (s : Fin m → G)
    (w : Fin m → ℝ) : Matrix G G ℂ :=
  ∑ i, (w i : ℂ) • cayleyLaplacian (s i)

theorem cayleyLaplacian_eq {G : Type u} [Group G] [DecidableEq G] (g : G) :
    cayleyLaplacian g = actionLaplacian (rightRegular G) g⁻¹ := by
  ext x y
  simp [cayleyLaplacian, actionLaplacian, rightRegular]

theorem cor_cayley {G : Type u} [Group G] [Fintype G] [DecidableEq G] (hN : 2 ≤ Fintype.card G)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      (cayleySum s w' - (1 - ε) • cayleySum s w).PosSemidef ∧
      ((1 + ε) • cayleySum s w - cayleySum s w').PosSemidef := by
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_schreier.{u, u} hN (fun i => (s i)⁻¹) w hw hε0 hε1
  have e : ∀ z : Fin m → ℝ,
      cayleySum s z = schreierLaplacian (rightRegular G) (fun i => (s i)⁻¹) z :=
    fun z => by simp only [cayleySum, schreierLaplacian, cayleyLaplacian_eq]
  simp only [e]
  exact ⟨w', h0, hs, hc, hd G (rightRegular G)⟩

def tensorAction (n d : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → Fin d) where
  toFun g :=
    { toFun := fun x => x ∘ g.symm
      invFun := fun x => x ∘ g
      left_inv := fun x => by
        ext i
        simp
      right_inv := fun x => by
        ext i
        simp }
  map_one' := by
    ext x i
    simp [Equiv.Perm.one_def]
  map_mul' g h := by
    ext x i
    simp [Equiv.Perm.mul_def]

def permutationLaplacian {n d : ℕ} (g : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => (if x = y then (2 : ℂ) else 0) - (if y = x ∘ g then 1 else 0) -
    (if x = y ∘ g then 1 else 0)

noncomputable def permutationSum {n d k : ℕ} (g : Fin k → Equiv.Perm (Fin n)) (w : Fin k → ℝ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ l, (w l : ℂ) • permutationLaplacian (g l)

theorem permutationLaplacian_eq {n d : ℕ} (g : Equiv.Perm (Fin n)) :
    (permutationLaplacian g : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) =
      actionLaplacian (tensorAction n d) g⁻¹ := by
  have h : ∀ z : Fin n → Fin d, (tensorAction n d) g⁻¹ z = z ∘ g := fun z => by
    simp [tensorAction, Equiv.Perm.inv_def]
  ext x y
  simp only [permutationLaplacian, actionLaplacian, of_apply]
  exact congrArg₂ _ (congrArg₂ _ rfl (if_congr (by rw [h]) rfl rfl)) (if_congr (by rw [h]) rfl rfl)

theorem cor_tensor_permutations {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (g : Fin k → Equiv.Perm (Fin n))
    (w : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Fin k → ℝ, (∀ l, 0 ≤ w' l) ∧ (∀ l, w l = 0 → w' l = 0) ∧
      ((univ.filter fun l => w' l ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (n.factorial : ℝ) / ε ^ 2 ∧
      ∀ d : ℕ,
        ((permutationSum g w' : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
          (1 - ε) • permutationSum g w).PosSemidef ∧
        ((1 + ε) • (permutationSum g w : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) -
          permutationSum g w').PosSemidef := by
  have hN : 2 ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact hn.trans (Nat.self_le_factorial n)
  obtain ⟨w', h0, hs, hc, hd⟩ := cor_schreier.{0, 0} hN (fun l => (g l)⁻¹) w hw hε0 hε1
  rw [Fintype.card_perm, Fintype.card_fin] at hc
  have e : ∀ (d : ℕ) (z : Fin k → ℝ),
      (permutationSum g z : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) =
        schreierLaplacian (tensorAction n d) (fun l => (g l)⁻¹) z :=
    fun d z => by simp only [permutationSum, schreierLaplacian, permutationLaplacian_eq]
  simp only [e]
  exact ⟨w', h0, hs, hc, fun d => hd _ (tensorAction n d)⟩

end P0035
