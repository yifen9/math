module

public import P0027Minors.Theorems
public import B0061.MinorCount
public import Mathlib.Algebra.Field.ULift

@[expose] public section

namespace P0027Minors

open B0062 B0062.Statements Matrix

universe u v

theorem minorCount_pmat (k : Type*) [Field k] {N : ℕ} (π : Equiv.Perm (Fin N)) :
    B0034.Statements.minorCount (pmat k π) = 2 ^ N := by
  have hB : ∀ x y, pmat k π x y = if y = π⁻¹ x then (fun _ => (1 : k)) x else 0 := by
    intro x y
    rw [pmat_apply]
    by_cases h : π y = x
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, B0139.MonomialMatrix.perm_inv_apply_self])]
    · rw [ite_eq_right h,
        ite_eq_right fun h' => h (by rw [h', B0139.MonomialMatrix.perm_apply_inv_self])]
  have e : {q : Finset (Fin N) × Finset (Fin N) // q.2 = q.1.map π⁻¹.toEmbedding} ≃
      Finset (Fin N) :=
    { toFun := fun q => q.1.1
      invFun := fun I => ⟨(I, I.map π⁻¹.toEmbedding), rfl⟩
      left_inv := fun q => by
        obtain ⟨⟨I, J⟩, h⟩ := q
        dsimp only at h
        subst h
        rfl
      right_inv := fun I => rfl }
  have e1 : {q : Finset (Fin N) × Finset (Fin N) //
      B0034.Statements.minor (pmat k π) q.1 q.2 ≠ 0} ≃
      {q : Finset (Fin N) × Finset (Fin N) // q.2 = q.1.map π⁻¹.toEmbedding} :=
    Equiv.subtypeEquivRight fun q =>
      B0061.minor_ne_zero_iff_of_perm π⁻¹ (fun _ => 1) (fun _ => one_ne_zero) hB q.1 q.2
  unfold B0034.Statements.minorCount
  rw [Nat.card_congr e1, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fin]

theorem permModels (k : Type*) [Field k] (G : Type*) [Group G] (hG : IsSofic G)
    (F : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ ε * n) ∧
      (∀ g ∈ F, g ≠ 1 → (1 / 4 : ℝ) * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
      ∀ g, Real.logb 2 (B0034.Statements.minorCount (θ g : Matrix (Fin n) (Fin n) k)) = n := by
  classical
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ := hG F (min ε (1 / 2)) (lt_min hε (by norm_num))
  let θ : G → GL (Fin m) k := fun g => ⟨pmat k (σ g), pmat k (σ g)⁻¹,
    by rw [← pmat_mul, mul_inv_cancel, pmat_one], by rw [← pmat_mul, inv_mul_cancel, pmat_one]⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨m, θ, hm, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    show pmat k (σ 1) = 1
    rw [hσ1, pmat_one]
  · intro g hg h hh
    show (((pmat k (σ (g * h)) - pmat k (σ g) * pmat k (σ h)).rank : ℕ) : ℝ) ≤ ε * m
    rw [← pmat_mul]
    have h1 : (((pmat k (σ (g * h)) - pmat k (σ g * σ h)).rank : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card : ℝ) := by
      exact_mod_cast rank_pmat_sub_le (k := k) (σ (g * h)) (σ g * σ h)
    have h2 := hdef g hg h hh
    have h3 : min ε (1 / 2) * (m : ℝ) ≤ ε * m :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hm0
    linarith
  · intro g hg hg1
    show (1 / 4 : ℝ) * m ≤ (((pmat k (σ g) - 1).rank : ℕ) : ℝ)
    have hpm : (⟨σ g, 1⟩ : B0139.MonomialMatrix m k).toMatrix = pmat k (σ g) := by
      ext x y
      rw [B0139.MonomialMatrix.toMatrix_apply, pmat_apply]
      by_cases h : σ g y = x
      · simp [h]
      · simp [h, Ne.symm h]
    have h5 : (Finset.univ.filter fun j => σ g j ≠ j).card ≤
        2 * ((⟨σ g, 1⟩ : B0139.MonomialMatrix m k).toMatrix - 1).rank := by
      refine (Finset.card_le_card ?_).trans (B0139.MonomialMatrix.card_moved_le _)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Or.inl hj
    rw [hpm] at h5
    have h6 : ((Finset.univ.filter fun j => σ g j ≠ j).card : ℝ) ≤
        2 * (((pmat k (σ g) - 1).rank : ℕ) : ℝ) := by exact_mod_cast h5
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun j => σ g j = j)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hc' : ((Finset.univ.filter fun j => σ g j = j).card : ℝ) +
        ((Finset.univ.filter fun j => σ g j ≠ j).card : ℝ) = m := by exact_mod_cast hc
    have hfx := hfix g hg hg1
    have h4 : min ε (1 / 2) * (m : ℝ) ≤ 1 / 2 * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
    linarith
  · intro g
    show Real.logb 2 (B0034.Statements.minorCount (pmat k (σ g))) = m
    rw [minorCount_pmat]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem sofic_of_rankModels (G : Type u) [Group G] (S : Set G) (hS : S.Finite)
    (hcl : Subgroup.closure S = ⊤)
    (h : ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (k : Type v) (_ : Field k) (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
            ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
        ∀ s ∈ S, Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) ≤
          (1 + ε) * n) :
    IsSofic G := by
  obtain ⟨c, hc, hmod⟩ := h
  by_contra hns
  have hR : B0139.Statements.RankModelsNeedManyMinors.{u, v} G S :=
    thm_obstruction G S hS hcl hns
  obtain ⟨F, η, hη, hF⟩ := hR c hc
  obtain ⟨k, _, n, θ, hn, hθ1, hdef, hsep, hlog⟩ := hmod F (η / 2) (half_pos hη)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdef' : ∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
      (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
        η * n := fun g hg h hh =>
    (hdef g hg h hh).trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le)
  obtain ⟨s, hs, hs'⟩ := hF k n θ hn hθ1 hdef' hsep
  have h1 := hlog s hs
  nlinarith [mul_pos hη hn']

theorem cor_criterion_field (k : Type v) [Field k] (G : Type u) [Group G] (S : Set G)
    (hS : S.Finite) (hcl : Subgroup.closure S = ⊤) :
    IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
            ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
        ∀ s ∈ S, Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) ≤
          (1 + ε) * n := by
  constructor
  · intro hG
    refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, θ, hn, h1, h2, h3, h4⟩ := permModels k G hG F ε hε
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨n, θ, hn, h1, h2, h3, fun s _ => by rw [h4 s]; nlinarith⟩
  · rintro ⟨c, hc, hmod⟩
    refine sofic_of_rankModels G S hS hcl ⟨c, hc, fun F ε hε => ?_⟩
    obtain ⟨n, θ, h⟩ := hmod F ε hε
    exact ⟨k, inferInstance, n, θ, h⟩

theorem cor_criterion (G : Type u) [Group G] (S : Set G) (hS : S.Finite)
    (hcl : Subgroup.closure S = ⊤) :
    IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (k : Type v) (_ : Field k) (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
            ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
        ∀ s ∈ S, Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) ≤
          (1 + ε) * n := by
  refine ⟨fun hG => ?_, sofic_of_rankModels G S hS hcl⟩
  obtain ⟨c, hc, hmod⟩ := (cor_criterion_field (ULift.{v} ℚ) G S hS hcl).mp hG
  refine ⟨c, hc, fun F ε hε => ?_⟩
  obtain ⟨n, θ, h⟩ := hmod F ε hε
  exact ⟨ULift.{v} ℚ, inferInstance, n, θ, h⟩

def swapMonomial (K : Type*) [Field K] {n : ℕ} (a b : Fin n) : B0139.MonomialMatrix n K :=
  ⟨Equiv.swap a b, 1⟩

theorem card_ne_swapMonomial (K : Type*) [Field K] [DecidableEq K] {n : ℕ} (a b : Fin n)
    (hab : a ≠ b) :
    (Finset.univ.filter fun j =>
      (swapMonomial K a b).perm j ≠ (1 : B0139.MonomialMatrix n K).perm j ∨
        (swapMonomial K a b).weight j ≠ (1 : B0139.MonomialMatrix n K).weight j).card = 2 ∧
      ((swapMonomial K a b).toMatrix - (1 : B0139.MonomialMatrix n K).toMatrix).rank = 1 := by
  have hset : (Finset.univ.filter fun j =>
      (swapMonomial K a b).perm j ≠ (1 : B0139.MonomialMatrix n K).perm j ∨
        (swapMonomial K a b).weight j ≠ (1 : B0139.MonomialMatrix n K).weight j) = {a, b} := by
    ext j
    simp [swapMonomial, B0139.MonomialMatrix.one_perm, B0139.MonomialMatrix.one_weight,
      Equiv.swap_apply_ne_self_iff, hab]
  have hcard : (Finset.univ.filter fun j =>
      (swapMonomial K a b).perm j ≠ (1 : B0139.MonomialMatrix n K).perm j ∨
        (swapMonomial K a b).weight j ≠ (1 : B0139.MonomialMatrix n K).weight j).card = 2 := by
    rw [hset, Finset.card_pair hab]
  refine ⟨hcard, le_antisymm ?_ ?_⟩
  · let C : Matrix (Fin n) (Fin 1) K := Matrix.of fun x _ =>
      (if x = b then 1 else 0) - (if x = a then 1 else 0)
    let R : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ y =>
      (if y = a then 1 else 0) - (if y = b then 1 else 0)
    have hM : (swapMonomial K a b).toMatrix - (1 : B0139.MonomialMatrix n K).toMatrix = C * R := by
      ext x y
      simp only [Matrix.sub_apply, B0139.MonomialMatrix.toMatrix_apply, swapMonomial,
        B0139.MonomialMatrix.one_perm, B0139.MonomialMatrix.one_weight, Pi.one_apply,
        Units.val_one, Equiv.Perm.one_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        C, R]
      rcases eq_or_ne y a with rfl | hya
      · rw [Equiv.swap_apply_left]
        split_ifs <;> simp_all
      · rcases eq_or_ne y b with rfl | hyb
        · rw [Equiv.swap_apply_right]
          split_ifs <;> simp_all
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
          split_ifs <;> simp_all
    rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h := B0139.MonomialMatrix.card_ne_le (swapMonomial K a b) 1
    rw [hcard] at h
    omega

def dblPerm {m : ℕ} (f : Bool) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m × Bool) where
  toFun z := (p z.1, z.2 ^^ (f && decide (p z.1 = z.1)))
  invFun z := (p⁻¹ z.1, z.2 ^^ (f && decide (p⁻¹ z.1 = z.1)))
  left_inv z := by
    obtain ⟨x, i⟩ := z
    show (p⁻¹ (p x), (i ^^ (f && decide (p x = x))) ^^ (f && decide (p⁻¹ (p x) = p x))) = (x, i)
    rw [B0139.MonomialMatrix.perm_inv_apply_self,
      show decide (x = p x) = decide (p x = x) from decide_eq_decide.mpr eq_comm,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv z := by
    obtain ⟨y, j⟩ := z
    show (p (p⁻¹ y), (j ^^ (f && decide (p⁻¹ y = y))) ^^ (f && decide (p (p⁻¹ y) = p⁻¹ y))) =
      (y, j)
    rw [B0139.MonomialMatrix.perm_apply_inv_self,
      show decide (y = p⁻¹ y) = decide (p⁻¹ y = y) from decide_eq_decide.mpr eq_comm,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem dblPerm_apply {m : ℕ} (f : Bool) (p : Equiv.Perm (Fin m)) (z : Fin m × Bool) :
    dblPerm f p z = (p z.1, z.2 ^^ (f && decide (p z.1 = z.1))) := rfl

theorem dblPerm_false_one {m : ℕ} : dblPerm false (1 : Equiv.Perm (Fin m)) = 1 :=
  Equiv.ext fun z => by simp [dblPerm_apply]

theorem dblPerm_true_ne {m : ℕ} (p : Equiv.Perm (Fin m)) (z : Fin m × Bool) :
    dblPerm true p z ≠ z := by
  obtain ⟨x, i⟩ := z
  intro h
  rw [dblPerm_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  rw [h1] at h2
  cases i <;> simp at h2

theorem dblPerm_mul_apply_eq {m : ℕ} (a b c : Equiv.Perm (Fin m)) (fa fb fc : Bool)
    (x : Fin m) (i : Bool) (hc : c x = a (b x)) (hb : (fb && decide (b x = x)) = false)
    (ha : (fa && decide (a (b x) = b x)) = false) (hc' : (fc && decide (c x = x)) = false) :
    dblPerm fc c (x, i) = dblPerm fa a (dblPerm fb b (x, i)) := by
  show (c x, i ^^ (fc && decide (c x = x))) =
    (a (b x), (i ^^ (fb && decide (b x = x))) ^^ (fa && decide (a (b x) = b x)))
  rw [hb, ha, hc', hc]
  simp only [Bool.xor_false]

theorem card_filter_and_le {m : ℕ} (P : Prop) [Decidable P] (Q : Fin m → Prop) [DecidablePred Q]
    (b : ℝ) (hb : 0 ≤ b) (h : P → ((Finset.univ.filter Q).card : ℝ) ≤ b) :
    ((Finset.univ.filter fun x => P ∧ Q x).card : ℝ) ≤ b := by
  by_cases hP : P
  · refine le_trans ?_ (h hP)
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
  · have h0 : (Finset.univ.filter fun x => P ∧ Q x) = ∅ :=
      Finset.filter_false_of_mem fun x _ hx => hP hx.1
    rw [h0, Finset.card_empty, Nat.cast_zero]
    exact hb

theorem permModels_half (k : Type*) [Field k] (G : Type*) [Group G] (hG : IsSofic G)
    (F : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ ε * n) ∧
      (∀ g ∈ F, g ≠ 1 → (1 / 2 : ℝ) * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
      ∀ g, Real.logb 2 (B0034.Statements.minorCount (θ g : Matrix (Fin n) (Fin n) k)) = n := by
  classical
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ :=
    hG (F ∪ (F ×ˢ F).image fun x => x.1 * x.2) (ε / 4) (by positivity)
  have hmemF : ∀ g ∈ F, g ∈ F ∪ (F ×ˢ F).image fun x => x.1 * x.2 :=
    fun g hg => Finset.mem_union_left _ hg
  have hmemFF : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ F ∪ (F ×ˢ F).image fun x => x.1 * x.2 :=
    fun g hg h hh => Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  let e : Fin m × Bool ≃ Fin (m * 2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  let τ : G → Equiv.Perm (Fin (m * 2)) := fun g => e.permCongr (dblPerm (decide (g ≠ 1)) (σ g))
  have hτ : ∀ g y, τ g y = e (dblPerm (decide (g ≠ 1)) (σ g) (e.symm y)) := fun g y => rfl
  let θ : G → GL (Fin (m * 2)) k := fun g => ⟨pmat k (τ g), pmat k (τ g)⁻¹,
    by rw [← pmat_mul, mul_inv_cancel, pmat_one], by rw [← pmat_mul, inv_mul_cancel, pmat_one]⟩
  refine ⟨m * 2, θ, by omega, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    show pmat k (τ 1) = 1
    have h1 : τ 1 = 1 := Equiv.ext fun y => by
      rw [hτ, hσ1, show decide ((1 : G) ≠ 1) = false by simp, dblPerm_false_one]
      simp
    rw [h1, pmat_one]
  · intro g hg h hh
    show (((pmat k (τ (g * h)) - pmat k (τ g) * pmat k (τ h)).rank : ℕ) : ℝ) ≤
      ε * ((m * 2 : ℕ) : ℝ)
    rw [← pmat_mul]
    have h1 : (((pmat k (τ (g * h)) - pmat k (τ g * τ h)).rank : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun y => τ (g * h) y ≠ (τ g * τ h) y).card : ℝ) := by
      exact_mod_cast rank_pmat_sub_le (k := k) (τ (g * h)) (τ g * τ h)
    have h2e := B0139.card_filter_equiv e.symm (fun z =>
      dblPerm (decide (g * h ≠ 1)) (σ (g * h)) z ≠
        dblPerm (decide (g ≠ 1)) (σ g) (dblPerm (decide (h ≠ 1)) (σ h) z))
    have h2 : (Finset.univ.filter fun y => τ (g * h) y ≠ (τ g * τ h) y).card =
        (Finset.univ.filter fun z => dblPerm (decide (g * h ≠ 1)) (σ (g * h)) z ≠
          dblPerm (decide (g ≠ 1)) (σ g) (dblPerm (decide (h ≠ 1)) (σ h) z)).card := by
      rw [← h2e]
      congr 1
      apply Finset.filter_congr
      intro y _
      rw [Equiv.Perm.mul_apply, hτ, hτ, hτ, Equiv.symm_apply_apply]
      exact e.injective.ne_iff
    let A := Finset.univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)
    let B := Finset.univ.filter fun x => h ≠ 1 ∧ σ h x = x
    let C := Finset.univ.filter fun x => g ≠ 1 ∧ σ g (σ h x) = σ h x
    let D := Finset.univ.filter fun x => g * h ≠ 1 ∧ σ (g * h) x = x
    have h3 : (Finset.univ.filter fun z => dblPerm (decide (g * h ≠ 1)) (σ (g * h)) z ≠
        dblPerm (decide (g ≠ 1)) (σ g) (dblPerm (decide (h ≠ 1)) (σ h) z)).card ≤
          (A ∪ (B ∪ (C ∪ D))).card * 2 := by
      calc _ ≤ ((A ∪ (B ∪ (C ∪ D))) ×ˢ (Finset.univ : Finset Bool)).card := by
            apply Finset.card_le_card
            rintro ⟨x, i⟩ hz
            rw [Finset.mem_product]
            refine ⟨?_, Finset.mem_univ _⟩
            rw [Finset.mem_filter] at hz
            by_contra hx
            simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, not_or, not_and, not_not] at hx
            obtain ⟨hb1, hb2, hb3, hb4⟩ := hx
            apply hz.2
            refine dblPerm_mul_apply_eq _ _ _ _ _ _ x i hb1 ?_ ?_ ?_
            · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              tauto
            · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              tauto
            · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              tauto
        _ = (A ∪ (B ∪ (C ∪ D))).card * 2 := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have hS : (A ∪ (B ∪ (C ∪ D))).card ≤ A.card + (B.card + (C.card + D.card)) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
    have cA : (A.card : ℝ) ≤ ε / 4 * m := hdef g (hmemF g hg) h (hmemF h hh)
    have cB : (B.card : ℝ) ≤ ε / 4 * m :=
      card_filter_and_le (h ≠ 1) (fun x => σ h x = x) _ (by positivity)
        fun hh1 => hfix h (hmemF h hh) hh1
    have cC : (C.card : ℝ) ≤ ε / 4 * m := by
      have hCe := B0139.card_filter_equiv (σ h) (fun y => g ≠ 1 ∧ σ g y = y)
      show ((Finset.univ.filter fun x => g ≠ 1 ∧ σ g (σ h x) = σ h x).card : ℝ) ≤ ε / 4 * m
      rw [hCe]
      exact card_filter_and_le (g ≠ 1) (fun y => σ g y = y) _ (by positivity)
        fun hg1 => hfix g (hmemF g hg) hg1
    have cD : (D.card : ℝ) ≤ ε / 4 * m :=
      card_filter_and_le (g * h ≠ 1) (fun x => σ (g * h) x = x) _ (by positivity)
        fun hgh1 => hfix (g * h) (hmemFF g hg h hh) hgh1
    have h3' : ((Finset.univ.filter fun z => dblPerm (decide (g * h ≠ 1)) (σ (g * h)) z ≠
        dblPerm (decide (g ≠ 1)) (σ g) (dblPerm (decide (h ≠ 1)) (σ h) z)).card : ℝ) ≤
          ((A ∪ (B ∪ (C ∪ D))).card : ℝ) * 2 := by exact_mod_cast h3
    have hS' : ((A ∪ (B ∪ (C ∪ D))).card : ℝ) ≤
        (A.card : ℝ) + ((B.card : ℝ) + ((C.card : ℝ) + (D.card : ℝ))) := by exact_mod_cast hS
    rw [h2] at h1
    push_cast
    linarith
  · intro g _ hg1
    show (1 / 2 : ℝ) * ((m * 2 : ℕ) : ℝ) ≤ (((pmat k (τ g) - 1).rank : ℕ) : ℝ)
    have hne : ∀ j, τ g j ≠ j := by
      intro j hj
      rw [hτ] at hj
      apply dblPerm_true_ne (σ g) (e.symm j)
      have h' := congrArg e.symm hj
      rw [Equiv.symm_apply_apply, show decide (g ≠ 1) = true from decide_eq_true hg1] at h'
      exact h'
    have hpm : (⟨τ g, 1⟩ : B0139.MonomialMatrix (m * 2) k).toMatrix = pmat k (τ g) := by
      ext x y
      rw [B0139.MonomialMatrix.toMatrix_apply, pmat_apply]
      by_cases h : τ g y = x
      · simp [h]
      · simp [h, Ne.symm h]
    have h5 : (Finset.univ : Finset (Fin (m * 2))).card ≤
        2 * ((⟨τ g, 1⟩ : B0139.MonomialMatrix (m * 2) k).toMatrix - 1).rank := by
      refine (Finset.card_le_card ?_).trans (B0139.MonomialMatrix.card_moved_le _)
      intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl (hne j)
    rw [hpm, Finset.card_univ, Fintype.card_fin] at h5
    have h6 : ((m * 2 : ℕ) : ℝ) ≤ 2 * (((pmat k (τ g) - 1).rank : ℕ) : ℝ) := by
      exact_mod_cast h5
    linarith
  · intro g
    show Real.logb 2 (B0034.Statements.minorCount (pmat k (τ g))) = ((m * 2 : ℕ) : ℝ)
    rw [minorCount_pmat, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]

def colFold {n : ℕ} (k : Type*) [Field k] (T : Finset (Fin n)) (r : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun s y => if y ∈ T then (if s = y then 1 else 0)
    else if r y ∈ T then -(if s = r y then 1 else 0) else 0

theorem mul_colFold {n : ℕ} {k : Type*} [Field k] (M : Matrix (Fin n) (Fin n) k)
    (T : Finset (Fin n)) (r : Fin n → Fin n) (x y : Fin n) :
    (M * colFold k T r) x y = if y ∈ T then M x y else if r y ∈ T then -M x (r y) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h1 : y ∈ T
  · simp [colFold, h1]
  · by_cases h2 : r y ∈ T
    · simp [colFold, h1, h2]
    · simp [colFold, h1, h2]

theorem rank_pmat_sub_one_le_half (k : Type*) [Field k] {n : ℕ} (p : Equiv.Perm (Fin n))
    (hp : p * p = 1) : ((pmat k p - 1).rank : ℝ) ≤ n / 2 := by
  classical
  have hpp : ∀ y, p (p y) = y := fun y => by
    rw [← Equiv.Perm.mul_apply, hp, Equiv.Perm.one_apply]
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = Finset.univ.filter fun y => y < p y := ⟨_, rfl⟩
  have hM : pmat k p - 1 = (pmat k p - 1) * colFold k T p := by
    ext x y
    rw [mul_colFold]
    by_cases h1 : y ∈ T
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : p y ∈ T
      · simp only [h1, h2, ↓reduceIte]
        rw [Matrix.sub_apply, Matrix.sub_apply, pmat_apply, pmat_apply, Matrix.one_apply,
          Matrix.one_apply, hpp]
        simp only [@eq_comm _ x]
        ring
      · have hy : p y = y := by
          rw [hT] at h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 h2
          rw [hpp] at h2
          exact le_antisymm h1 h2
        simp only [h1, h2, ↓reduceIte]
        rw [Matrix.sub_apply, pmat_apply, Matrix.one_apply, hy]
        simp only [@eq_comm _ x, sub_self]
  have hQ : (colFold k T p).rank ≤ T.card := B0034.rank_le_of_zero_rows _ T fun s hs y => by
    by_cases h1 : y ∈ T
    · have hsy : s ≠ y := fun h => hs (h ▸ h1)
      simp [colFold, h1, hsy]
    · by_cases h2 : p y ∈ T
      · have hsy : s ≠ p y := fun h => hs (h ▸ h2)
        simp [colFold, h1, h2, hsy]
      · simp [colFold, h1, h2]
  have hdisj : Disjoint T (T.image p) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy'
    rw [hT] at hy ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ht
    rw [hpp] at hy
    exact lt_asymm ht hy
  have hu := Finset.card_union_add_card_inter T (T.image p)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero,
    Finset.card_image_of_injective T p.injective] at hu
  have hle := Finset.card_le_univ (T ∪ T.image p)
  rw [Fintype.card_fin] at hle
  have hr : (pmat k p - 1).rank ≤ T.card := by
    rw [hM]
    exact (Matrix.rank_mul_le_right _ _).trans hQ
  have h2 : ((2 * (pmat k p - 1).rank : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hr).trans (by omega)
  push_cast at h2
  linarith

end P0027Minors
