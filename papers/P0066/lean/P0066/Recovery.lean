module

public import P0066.Correlation
public import P0066.Order

@[expose] public section

namespace P0066

open B0182 B0182.Statements Finset
open scoped BigOperators ComplexConjugate

theorem outsideCost_const (m : ℕ) [NeZero m] {G : Type*} [AddCommGroup G] [Fintype G] (M : ℕ)
    (h : Fin M → G) (f : G → ℂ) (P : G → UnitAddCircle) :
    let F₀ : EuclideanSpace ℂ (Fin M → ZMod m) → ℂ := fun _ => 𝔼 x, (AddCircle.toCircle (P x) : ℂ)
    LipschitzWith (M : NNReal) F₀ ∧ (∀ z, ‖F₀ z‖ ≤ 1) ∧
      ‖𝔼 x, ((AddCircle.toCircle (P x) : ℂ) -
        F₀ (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t)))‖ = 0 := by
  intro F₀
  refine ⟨LipschitzWith.const' _, fun _ => ?_, ?_⟩
  · refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    simp
  · simp only [F₀]
    rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self, norm_zero]

theorem gowersNorm_one_eq {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    gowersNorm 1 f = ‖𝔼 x, f x‖ := by
  change ‖B0057.gowersAvg 1 f‖ ^ ((2 : ℝ) ^ 1)⁻¹ = _
  rw [gowersAvg_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    pow_one, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem gowersNorm_const {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (c : ℂ) :
    gowersNorm (k + 1) (fun _ : G => c) = ‖c‖ := by
  unfold gowersNorm
  simp only [prod_iterate_conj, Fintype.expect_const]
  rw [norm_pow, Complex.norm_real, norm_norm]
  have e : ((2 : ℝ) ^ (k + 1)) = ((2 * 2 ^ k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity)]

theorem one_div_ceil_le {η : ℝ} (hη : 0 < η) : 1 / (⌈1 / η⌉₊ : ℝ) ≤ η := by
  have h1 : 1 / η ≤ ⌈1 / η⌉₊ := Nat.le_ceil _
  have h2 := one_div_le_one_div_of_le (by positivity) h1
  rwa [one_div_one_div] at h2

theorem recovery_order_zero (m : ℕ) [NeZero m] {G : Type*} [AddCommGroup G] [Fintype G] {η : ℝ}
    (hη : 0 < η) (f : G → ℂ) (hg : η ≤ gowersNorm 1 f) (h : Fin ⌈1 / η⌉₊ → G) :
    1 ≤ ⌈1 / η⌉₊ ∧ ∃ P : G → UnitAddCircle, IsNonclassicalPoly 0 P ∧
      ∃ F : EuclideanSpace ℂ (Fin ⌈1 / η⌉₊ → ZMod m) → ℂ, LipschitzWith (⌈1 / η⌉₊ : NNReal) F ∧
        (∀ z, ‖F z‖ ≤ 1) ∧ 1 / (⌈1 / η⌉₊ : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
          F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ = 0 := by
  refine ⟨Nat.ceil_pos.2 (by positivity), fun _ => 0, fun a x => by simp [cubeDiff],
    fun _ => 1, LipschitzWith.const' _, fun _ => by simp, ?_, by simp⟩
  rw [gowersNorm_one_eq] at hg
  simpa using (one_div_ceil_le hη).trans hg

theorem recovery_trivial_modulus {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : ∀ g : G, 1 • g = 0) (k : ℕ) {η : ℝ} (hη : 0 < η) (f : G → ℂ)
    (hg : η ≤ gowersNorm (k + 1) f) (h : Fin ⌈1 / η⌉₊ → G) :
    1 ≤ ⌈1 / η⌉₊ ∧ ∃ P : G → UnitAddCircle, IsNonclassicalPoly k P ∧
      ∃ F : EuclideanSpace ℂ (Fin ⌈1 / η⌉₊ → ZMod 1) → ℂ, LipschitzWith (⌈1 / η⌉₊ : NNReal) F ∧
        (∀ z, ‖F z‖ ≤ 1) ∧ 1 / (⌈1 / η⌉₊ : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
          F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ = 0 := by
  have hf : f = fun _ => f 0 := funext fun y => by rw [show y = 0 by simpa using hG y]
  refine ⟨Nat.ceil_pos.2 (by positivity), fun _ => 0, fun a x => by simp [cubeDiff],
    fun _ => 1, LipschitzWith.const' _, fun _ => by simp, ?_, by simp⟩
  rw [hf, gowersNorm_const] at hg
  rw [hf]
  simpa using (one_div_ceil_le hη).trans hg

theorem recovery_order_zero_optimal {G : Type*} [AddCommGroup G] [Fintype G] {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (k : ℕ) :
    (∀ x : G, ‖(fun _ : G => (η : ℂ)) x‖ ≤ 1) ∧ gowersNorm (k + 1) (fun _ : G => (η : ℂ)) = η ∧
      ∀ (P : G → UnitAddCircle) (j : ℕ), 1 ≤ j →
        1 / (j : ℝ) ≤ ‖𝔼 x, (η : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ → ⌈1 / η⌉₊ ≤ j := by
  refine ⟨fun _ => by simpa [abs_of_pos hη] using hη1, ?_, fun P j hj hc => ?_⟩
  · rw [gowersNorm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  · have h1 : ‖𝔼 x, (η : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤ η := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
      simp [abs_of_pos hη]
    have h2 : 1 / (j : ℝ) ≤ η := hc.trans h1
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_le_iff₀ hj'] at h2
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hη]
    linarith

def UniformStrongInverseFrac (m k : ℕ) [NeZero m] (ρ : ℝ) {ι : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → ∃ M : ℕ, 1 ≤ M ∧ ∀ (i : ι)
    (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) → η ≤ gowersNorm (k + 1) f →
      ∃ H : Finset (Fin M → G i), (1 - ρ) * (Fintype.card (G i) : ℝ) ^ M ≤ H.card ∧
        ∀ h ∈ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ ∃ P : G i → UnitAddCircle, IsNonclassicalPoly k P ∧
          ∃ F : EuclideanSpace ℂ (Fin M → ZMod m) → ℂ, LipschitzWith (M : NNReal) F ∧
            (∀ z, ‖F z‖ ≤ 1) ∧ 1 / (j : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
              F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ < ε j

def blockCoeff {m ℓ M : ℕ} (b : Fin ℓ) (a : Fin M → ZMod m) : Fin (ℓ * M) → ZMod m :=
  fun t => if (finProdFinEquiv.symm t).1 = b then a (finProdFinEquiv.symm t).2 else 0

theorem sum_blockCoeff {m ℓ M : ℕ} {G : Type*} [AddCommGroup G] (b : Fin ℓ) (a : Fin M → ZMod m)
    (h : Fin (ℓ * M) → G) :
    ∑ t, (blockCoeff b a t).val • h t = ∑ t, (a t).val • h (finProdFinEquiv (b, t)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp [blockCoeff]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [blockCoeff, hb']
  · intro hb
    exact absurd (Finset.mem_univ b) hb

theorem blockCoeff_injective {m ℓ M : ℕ} (b : Fin ℓ) :
    Function.Injective (blockCoeff (m := m) (M := M) b) := by
  intro a a' haa
  funext t
  have := congrFun haa (finProdFinEquiv (b, t))
  simpa [blockCoeff] using this

theorem lipschitzWith_pullback {α β : Type*} [Fintype α] [Fintype β] (R : α → β)
    (hR : Function.Injective R) :
    LipschitzWith 1
      (fun z : EuclideanSpace ℂ β => (WithLp.toLp 2 fun a => z (R a) : EuclideanSpace ℂ α)) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ a, dist (z (R a)) (w (R a)) ^ 2
      = ∑ b ∈ Finset.univ.image R, dist (z b) (w b) ^ 2 := by
        rw [Finset.sum_image fun x _ y _ hxy => hR hxy]
    _ ≤ ∑ b, dist (z b) (w b) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

theorem uniformStrongInverseFrac_of_uniformStrongInverse (m k : ℕ) [NeZero m] {ι : Type*}
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {ρ : ℝ} (hρ : 0 < ρ)
    (hG : UniformStrongInverse m k G) : UniformStrongInverseFrac m k ρ G := by
  classical
  intro η hη ε hε
  obtain ⟨M, hM1, hM⟩ := hG η hη ε hε
  obtain ⟨ℓ, hℓ⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1 / 2 : ℝ) < 1)
  have hLρ : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ ρ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ ℓ)).trans hℓ.le
  have hML : M ≤ (ℓ + 1) * M := le_mul_of_one_le_left (Nat.zero_le M) (by omega)
  refine ⟨(ℓ + 1) * M, hM1.trans hML, fun i f hf hg => ?_⟩
  obtain ⟨H, hH, hgood⟩ := hM i f hf hg
  let e : (Fin ((ℓ + 1) * M) → G i) ≃ (Fin (ℓ + 1) → Fin M → G i) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have he : ∀ h' b t, e h' b t = h' (finProdFinEquiv (b, t)) := fun _ _ _ => rfl
  let H' : Finset (Fin ((ℓ + 1) * M) → G i) :=
    (Fintype.piFinset fun _ : Fin (ℓ + 1) => Hᶜ)ᶜ.map e.symm.toEmbedding
  refine ⟨H', ?_, fun h' hh' => ?_⟩
  · have hN : (Fintype.card (Fin M → G i) : ℝ) = (Fintype.card (G i) : ℝ) ^ M := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hc : ((Hᶜ).card : ℝ) ≤ (1 / 2) * (Fintype.card (G i) : ℝ) ^ M := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ H), hN]
      linarith
    have h1 : H'.card = Fintype.card (Fin (ℓ + 1) → Fin M → G i) -
        (Fintype.piFinset fun _ : Fin (ℓ + 1) => Hᶜ).card := by
      rw [Finset.card_map, Finset.card_compl]
    have h2 : (H'.card : ℝ) = ((Fintype.card (G i) : ℝ) ^ M) ^ (ℓ + 1) -
        ((Hᶜ).card : ℝ) ^ (ℓ + 1) := by
      rw [h1, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_pow, hN]
    rw [h2, mul_comm (ℓ + 1) M, pow_mul]
    have hcL : ((Hᶜ).card : ℝ) ^ (ℓ + 1) ≤ ((1 / 2) * (Fintype.card (G i) : ℝ) ^ M) ^ (ℓ + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
    rw [mul_pow] at hcL
    have hAL : 0 ≤ ((Fintype.card (G i) : ℝ) ^ M) ^ (ℓ + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hLρ hAL]
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hh'
    rw [Finset.mem_compl, Fintype.mem_piFinset] at hu
    push Not at hu
    obtain ⟨b, hb⟩ := hu
    rw [Finset.mem_compl, not_not] at hb
    obtain ⟨j, hj1, hjM, P, hP, F, hFl, hFb, hcorr, herr⟩ := hgood (u b) hb
    have hu' : ∀ t, (e.symm u) (finProdFinEquiv (b, t)) = u b t := fun t =>
      (he (e.symm u) b t).symm.trans (congrFun (congrFun (e.apply_symm_apply u) b) t)
    refine ⟨j, hj1, hjM.trans hML, P, hP,
      fun z => F (WithLp.toLp 2 fun a => z (blockCoeff b a)), ?_, fun _ => hFb _, hcorr, ?_⟩
    · refine (hFl.comp (lipschitzWith_pullback _ (blockCoeff_injective b))).weaken ?_
      rw [mul_one]
      exact_mod_cast hML
    · simp only [Equiv.toEmbedding_apply, sum_blockCoeff, hu']
      exact herr

theorem cor_family_frac (m k : ℕ) [NeZero m] {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hm : ∀ i (g : G i), m • g = 0)
    (hcond : k ≤ 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m →
      BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
        (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p))))
    {ρ : ℝ} (hρ : 0 < ρ) : UniformStrongInverseFrac m k ρ G :=
  uniformStrongInverseFrac_of_uniformStrongInverse m k G hρ ((thm_family m k G hm).2 hcond)

theorem sum_conj_character_eq_zero (k : ℕ) :
    ∑ x : Fin (k + 1) → ZMod 2, conj (AddCircle.toCircle
      (ZMod.toAddCircle (x 0)) : ℂ) = 0 := by
  classical
  set χ : (Fin (k + 1) → ZMod 2) → ℂ := fun x => conj (AddCircle.toCircle
    (ZMod.toAddCircle (x 0)) : ℂ) with hχ
  set e0 : Fin (k + 1) → ZMod 2 := Pi.single 0 1 with he0
  have hshift : ∀ x, χ (x + e0) = χ x * χ e0 := by
    intro x
    simp only [hχ, Pi.add_apply, map_add, AddCircle.toCircle_add, Circle.coe_mul, map_mul]
  have hne : χ e0 ≠ 1 := by
    intro h
    have h1 : (AddCircle.toCircle (ZMod.toAddCircle (e0 0)) : ℂ) = 1 := by
      have := congrArg conj h
      simpa [hχ] using this
    rw [Circle.coe_eq_one, ← AddCircle.toCircle_zero] at h1
    have h2 := ZMod.toAddCircle_injective (N := 2)
      ((AddCircle.injective_toCircle one_ne_zero h1).trans (map_zero _).symm)
    rw [he0, Pi.single_eq_same] at h2
    exact absurd h2 (by decide)
  have h1 : ∑ x, χ (x + e0) = ∑ x, χ x := Equiv.sum_comp (Equiv.addRight e0) χ
  rw [Finset.sum_congr rfl fun x _ => hshift x, ← Finset.sum_mul] at h1
  have h2 : (∑ x, χ x) * (χ e0 - 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne)

theorem gowersNorm_example_pos (k : ℕ) (hk : 1 ≤ k) :
    ((1 + 1 / ((2 : ℝ) ^ (k + 1) - 1)) / (2 : ℝ) ^ (k + 1)) ≤
      gowersNorm (k + 1) (fun x : Fin (k + 1) → ZMod 2 =>
        if x = 0 then (1 : ℂ) else -(((1 / ((2 : ℝ) ^ (k + 1) - 1)) : ℝ) : ℂ)) := by
  classical
  set u : ℝ := 1 / ((2 : ℝ) ^ (k + 1) - 1) with hu
  set f : (Fin (k + 1) → ZMod 2) → ℂ := fun x => if x = 0 then (1 : ℂ) else -(u : ℂ) with hf
  let L : (Fin (k + 1) → ZMod 2) →+ UnitAddCircle :=
    ZMod.toAddCircle.comp (Pi.evalAddMonoidHom (fun _ => ZMod 2) 0)
  have hP0 : B0057.Statements.IsNonclassicalPoly k (fun x => L x) :=
    (B0057.isNonclassicalPoly_hom L).mono hk
  refine le_trans ?_ (B0057.norm_expect_mul_conj_le_gowersNorm f _ hP0)
  have hsum : ∑ x, f x * conj (AddCircle.toCircle (L x) : ℂ) = ((1 + u : ℝ) : ℂ) := by
    have hdec : ∀ x, f x * conj (AddCircle.toCircle (L x) : ℂ) =
        ((1 + u : ℝ) : ℂ) * ((if x = 0 then 1 else 0) * conj (AddCircle.toCircle (L x) : ℂ)) -
          (u : ℂ) * conj (AddCircle.toCircle (L x) : ℂ) := by
      intro x
      by_cases hx : x = 0
      · simp only [hf, hx, ↓reduceIte]
        push_cast
        ring
      · simp only [hf, hx, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl fun x _ => hdec x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hz := sum_conj_character_eq_zero k
    have hz' : ∑ x, conj (AddCircle.toCircle (L x) : ℂ) = 0 := hz
    rw [hz', mul_zero, sub_zero]
    simp [L]
  rw [Fintype.expect_eq_sum_div_card, hsum, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpos : (0 : ℝ) < 1 + u := by
    rw [hu]
    have : (1 : ℝ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    have : 0 < 1 / ((2 : ℝ) ^ (k + 1) - 1) := div_pos one_pos (by linarith)
    linarith
  rw [show (((1 + u : ℝ) : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ)) = (((1 + u) / 2 ^ (k + 1) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem norm_sub_le_sum_of_isNonclassicalPoly (k : ℕ) {P : (Fin (k + 1) → ZMod 2) → UnitAddCircle}
    (hP : IsNonclassicalPoly k P) (θ : UnitAddCircle) :
    ‖(AddCircle.toCircle (P 0) : ℂ) - AddCircle.toCircle θ‖ ≤
      ∑ x ∈ Finset.univ.erase (0 : Fin (k + 1) → ZMod 2),
        ‖(AddCircle.toCircle (P x) : ℂ) - AddCircle.toCircle θ‖ := by
  classical
  let v : Finset (Fin (k + 1)) → (Fin (k + 1) → ZMod 2) := fun S => ∑ i ∈ S, Pi.single i 1
  have hvapp : ∀ S i, v S i = if i ∈ S then 1 else 0 := by
    intro S i
    simp [v, Finset.sum_apply, Pi.single_apply]
  have hvinj : Function.Injective v := by
    intro S S' h
    ext i
    have := congrFun h i
    rw [hvapp, hvapp] at this
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all
  have hv0 : v ∅ = 0 := Finset.sum_empty
  have hcube : ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P (v S) = 0 := by
    have := hP (fun i => Pi.single i 1) 0
    simpa only [cubeDiff, zero_add] using this
  have hconst : ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • θ = 0 :=
    B0057.isNonclassicalPoly_const (V := Fin (k + 1) → ZMod 2) k θ (fun i => Pi.single i 1) 0
  have hsum0 : ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • (P (v S) - θ) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hcube, hconst, sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.card_empty, Nat.sub_zero,
    hv0] at hsum0
  have h1 : ‖(AddCircle.toCircle (((-1 : ℤ) ^ (k + 1)) • (P 0 - θ)) : ℂ) - 1‖ =
      ‖(AddCircle.toCircle (P 0 - θ) : ℂ) - 1‖ := by
    rcases neg_one_pow_eq_or ℤ (k + 1) with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul, B0057.norm_toCircle_neg_sub_one]
  have key : ‖(AddCircle.toCircle (P 0 - θ) : ℂ) - 1‖ ≤
      ∑ S ∈ Finset.univ.erase ∅, ‖(AddCircle.toCircle (P (v S) - θ) : ℂ) - 1‖ := by
    rw [← h1, eq_neg_of_add_eq_zero_left hsum0, B0057.norm_toCircle_neg_sub_one]
    exact B0057.norm_toCircle_sum_sign_sub_one_le _ (fun S => k + 1 - S.card)
      (fun S => P (v S) - θ)
  simp only [← B0057.norm_toCircle_sub] at key
  refine key.trans ?_
  rw [← Finset.sum_image (f := fun x => ‖(AddCircle.toCircle (P x) : ℂ) -
    AddCircle.toCircle θ‖) (fun S _ S' _ h => hvinj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  intro x hx
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_univ _⟩
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS)
  have := congrFun h0 i
  simp only [hvapp, hi, ↓reduceIte, Pi.zero_apply] at this
  exact absurd this (by decide)

theorem not_uniformStrongInverseFrac_one (k : ℕ) (hk : 1 ≤ k) :
    ¬ UniformStrongInverseFrac 2 k 0 (fun _ : Unit => Fin (k + 1) → ZMod 2) := by
  classical
  intro hfrac
  set N : ℝ := (2 : ℝ) ^ (k + 1) with hN
  have hN4 : (4 : ℝ) ≤ N := by
    rw [hN, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set u : ℝ := 1 / ((2 : ℝ) ^ (k + 1) - 1) with hu
  have hu0 : 0 < u := div_pos one_pos (by linarith)
  have hu3 : u ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have huN : (u : ℂ) * (N : ℂ) = 1 + (u : ℂ) := by
    have h : u * N = 1 + u := by
      have hd : N - 1 ≠ 0 := by linarith
      have hu' : u = 1 / (N - 1) := by rw [hu, hN]
      rw [hu']
      field_simp
      ring
    exact_mod_cast h
  have hcardG : (Fintype.card (Fin (k + 1) → ZMod 2) : ℝ) = N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hN]
    push_cast
    rfl
  set f : (Fin (k + 1) → ZMod 2) → ℂ := fun x => if x = 0 then (1 : ℂ) else -(u : ℂ) with hf
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hf, hx]
    · simp only [hf, hx, ↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu0]
      linarith
  have hη := (gowersNorm_example_pos k hk)
  have hηpos : 0 < gowersNorm (k + 1) f := by
    refine lt_of_lt_of_le ?_ hη
    have : (0 : ℝ) < 1 + u := by linarith
    positivity
  obtain ⟨M, -, hM⟩ := hfrac (gowersNorm (k + 1) f) hηpos (fun j => 1 / (5 * ((j : ℝ) + 1)))
    (fun j => by positivity)
  obtain ⟨H, hH, hgood⟩ := hM () f hf1 le_rfl
  have hHu : H = Finset.univ := by
    refine Finset.eq_univ_of_card H (le_antisymm (Finset.card_le_univ H) ?_)
    have h1 : ((Fintype.card (Fin M → Fin (k + 1) → ZMod 2) : ℕ) : ℝ) ≤ H.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      simpa using hH
    exact_mod_cast h1
  obtain ⟨j, hj1, -, P, hP, F, -, -, hcorr, herr⟩ := hgood 0 (hHu ▸ Finset.mem_univ _)
  have hin : ∀ x, (WithLp.toLp 2 fun a : Fin M → ZMod 2 =>
      f (x + ∑ t, (a t).val • (0 : Fin M → Fin (k + 1) → ZMod 2) t)) =
      WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x := by
    intro x
    simp
  simp only [hin] at herr
  set c1 : ℂ := F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => -(u : ℂ)) with hc1
  obtain ⟨θ, hθ⟩ := B0057.exists_toCircle_near c1
  set w : (Fin (k + 1) → ZMod 2) → ℂ := fun x => (AddCircle.toCircle (P x) : ℂ) with hw
  set ζ : ℂ := (AddCircle.toCircle θ : ℂ) with hζ
  set T := Finset.univ.erase (0 : Fin (k + 1) → ZMod 2) with hT
  set Sg := ∑ x ∈ T, ‖w x - ζ‖ with hSg
  have hA : ‖w 0 - ζ‖ ≤ Sg := norm_sub_le_sum_of_isNonclassicalPoly k hP θ
  set E := 𝔼 x, ‖w x - F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x)‖ with hE
  have hB : Sg ≤ 2 * (N * E) := by
    have h1 : Sg ≤ ∑ x ∈ T, 2 * ‖w x - F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x)‖ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      have hfx : f x = -(u : ℂ) := by simp [hf, hx0]
      rw [hfx, ← hc1]
      exact hθ _ (B0057.norm_toCircle _)
    have h2 : ∑ x ∈ T, ‖w x - F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x)‖ ≤
        ∑ x, ‖w x - F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _
    have h3 : ∑ x, ‖w x - F (WithLp.toLp 2 fun _ : Fin M → ZMod 2 => f x)‖ = N * E := by
      rw [hE, Fintype.expect_eq_sum_div_card, hcardG]
      field_simp
    rw [← Finset.mul_sum] at h1
    linarith
  have hcardC : ((Fintype.card (Fin (k + 1) → ZMod 2) : ℕ) : ℂ) = (N : ℂ) := by
    exact_mod_cast hcardG
  have hsumE : ∑ x, f x * conj (w x) =
      ((1 + u : ℝ) : ℂ) * conj (w 0 - ζ) - (u : ℂ) * ∑ x, conj (w x - ζ) := by
    have h1 : ∀ x, f x * conj (w x) =
        ((1 + u : ℝ) : ℂ) * ((if x = 0 then 1 else 0) * conj (w x)) - (u : ℂ) * conj (w x) := by
      intro x
      by_cases hx : x = 0
      · simp only [hf, hx, ↓reduceIte]
        push_cast
        ring
      · simp only [hf, hx, ↓reduceIte]
        ring
    have h2 : ∑ x, conj (w x - ζ) = ∑ x, conj (w x) - (N : ℂ) * conj ζ := by
      simp only [map_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [hcardC]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h2, map_sub]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast
    linear_combination -(conj ζ) * huN
  have hnorm : ‖∑ x, f x * conj (w x)‖ ≤ (1 + 3 * u) * Sg := by
    rw [hsumE]
    calc _ ≤ ‖((1 + u : ℝ) : ℂ) * conj (w 0 - ζ)‖ + ‖(u : ℂ) * ∑ x, conj (w x - ζ)‖ :=
          norm_sub_le _ _
      _ ≤ (1 + u) * ‖w 0 - ζ‖ + u * ∑ x, ‖w x - ζ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + u),
            abs_of_pos hu0]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hu0.le)
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [Complex.norm_conj]
      _ = (1 + 2 * u) * ‖w 0 - ζ‖ + u * Sg := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1) → ZMod 2)), ← hT,
            ← hSg]
          ring
      _ ≤ (1 + 3 * u) * Sg := by
          nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 + 2 * u)]
  have hNpos : 0 < N := by linarith
  have hcorr' : 1 / (j : ℝ) ≤ ‖𝔼 x, f x * conj (w x)‖ := hcorr
  rw [Fintype.expect_eq_sum_div_card, hcardC, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hNpos] at hcorr'
  have herr' : E < 1 / (5 * ((j : ℝ) + 1)) := herr
  have hE0 : 0 ≤ E := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖∑ x, f x * conj (w x)‖ / N ≤ 4 * E := by
    rw [div_le_iff₀ hNpos]
    calc _ ≤ (1 + 3 * u) * Sg := hnorm
      _ ≤ (1 + 3 * u) * (2 * (N * E)) := mul_le_mul_of_nonneg_left hB (by linarith)
      _ ≤ 2 * (2 * (N * E)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * E * N := by ring
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have h3 : 4 * (1 / (5 * ((j : ℝ) + 1))) < 1 / j := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hj0]
    nlinarith
  linarith

theorem exists_toCircle_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : UnitAddCircle, (AddCircle.toCircle θ : ℂ) = z := by
  refine ⟨((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have e : (2 * Real.pi / 1 * (Complex.arg z / (2 * Real.pi)) : ℝ) = Complex.arg z := by
    field_simp
  rw [e]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

theorem recovery_eta_one (m k : ℕ) [NeZero m] {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : 1 ≤ gowersNorm (k + 1) f) (h : Fin 1 → G) :
    ∃ P : G → UnitAddCircle, IsNonclassicalPoly k P ∧
      (∀ x, f x = (AddCircle.toCircle (P x) : ℂ)) ∧
      ∃ F : EuclideanSpace ℂ (Fin 1 → ZMod m) → ℂ, LipschitzWith ((1 : ℕ) : NNReal) F ∧
        (∀ z, ‖F z‖ ≤ 1) ∧
        1 / ((1 : ℕ) : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
          F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ = 0 := by
  classical
  have hA : ‖B0057.gowersAvg (k + 1) f‖ = 1 := by
    have e : gowersNorm (k + 1) f = ‖B0057.gowersAvg (k + 1) f‖ ^ ((2 : ℝ) ^ (k + 1))⁻¹ := rfl
    refine le_antisymm (norm_gowersAvg_le_one f hf) (not_lt.1 fun hlt => ?_)
    have := Real.rpow_lt_one (norm_nonneg _) hlt (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹)
    rw [← e] at this
    linarith
  have hre : (B0057.gowersAvg (k + 1) f).re = 1 := by
    rw [← B0057.norm_gowersAvg (by omega), hA]
  set T : G → (Fin (k + 1) → G) → ℂ := fun x h => B0057.cubeProduct (fun _ => f) x h with hT
  have hTle : ∀ x h, ‖T x h‖ ≤ 1 := fun x h => B0057.norm_cubeProduct_le_one _ (fun _ => hf) x h
  have hre' : 𝔼 x, 𝔼 h, (T x h).re = 1 := by
    have e : B0057.gowersAvg (k + 1) f = 𝔼 x, 𝔼 h, T x h := rfl
    rw [e, Complex.re_expect] at hre
    simpa only [Complex.re_expect] using hre
  have hsum : 𝔼 x, 𝔼 h, (1 - (T x h).re) = 0 := by
    simp only [Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hre', sub_self]
  have hnn : ∀ x h, 0 ≤ 1 - (T x h).re := fun x h => by
    linarith [Complex.re_le_norm (T x h), hTle x h]
  have hT1 : ∀ x h, T x h = 1 := by
    intro x h
    have h1 := (Finset.expect_eq_zero_iff_of_nonneg fun x _ =>
      Finset.expect_nonneg fun h _ => hnn x h).1 hsum x (Finset.mem_univ _)
    have h2 := (Finset.expect_eq_zero_iff_of_nonneg fun h _ => hnn x h).1 h1 h (Finset.mem_univ _)
    have hr : (T x h).re = 1 := by linarith
    have hsq : ‖T x h‖ ^ 2 = (T x h).re ^ 2 + (T x h).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have him2 : (T x h).im ^ 2 ≤ 0 := by nlinarith [hTle x h, norm_nonneg (T x h)]
    have him : (T x h).im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm him2 (sq_nonneg _))
    exact Complex.ext (by rw [hr, Complex.one_re]) (by rw [him, Complex.one_im])
  have hnorm1 : ∀ x, ‖f x‖ = 1 := by
    intro x
    have h0 := hT1 x 0
    simp only [hT, B0057.cubeProduct, B0057.cubeSum, Pi.zero_apply, ite_self,
      Finset.sum_const_zero, add_zero, B0057.conjPow] at h0
    rw [prod_iterate_conj] at h0
    have h0' : ‖f x‖ ^ (2 * 2 ^ k) = 1 := by exact_mod_cast h0
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 h0'
  choose P hP using fun x => exists_toCircle_eq (hnorm1 x)
  have hpoly : IsNonclassicalPoly k P := by
    intro h x
    have h1 := hT1 x h
    simp only [hT, B0057.cubeProduct, ← hP, B0057.conjPow_toCircle] at h1
    rw [← B0057.coe_toCircle_sum, Circle.coe_eq_one, ← AddCircle.toCircle_zero] at h1
    have h2 := AddCircle.injective_toCircle one_ne_zero h1
    have e : ∀ ω : Fin (k + 1) → Bool,
        B0057.cubeSum ω h = ∑ i ∈ Finset.univ.filter (fun i => ω i), h i := fun ω => by
      rw [B0057.cubeSum, Finset.sum_filter]
    simp only [e] at h2
    rw [B0057.sum_bool_cube_eq (fun S => ((-1 : ℤ) ^ S.card) • P (x + ∑ i ∈ S, h i))] at h2
    show ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P (x + ∑ i ∈ S, h i) = 0
    have e2 : ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P (x + ∑ i ∈ S, h i) =
        ((-1 : ℤ) ^ (k + 1)) • ∑ S : Finset (Fin (k + 1)),
          ((-1 : ℤ) ^ S.card) • P (x + ∑ i ∈ S, h i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS : S.card ≤ k + 1 := by simpa using Finset.card_le_univ S
      rw [smul_smul, B0057.neg_one_pow_sub hS]
    rw [e2, h2, smul_zero]
  have hproj : LipschitzWith 1 (fun z : EuclideanSpace ℂ (Fin 1 → ZMod m) => z 0) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa using PiLp.norm_apply_le (z - w) 0
  refine ⟨P, hpoly, fun x => (hP x).symm, fun z => radialRetraction (z 0),
    (lipschitzWith_radialRetraction.comp hproj).weaken (by simp),
    fun z => norm_radialRetraction_le _, ?_, ?_⟩
  · have hc : ∀ x, f x * conj (AddCircle.toCircle (P x) : ℂ) = 1 := by
      intro x
      rw [hP x, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1 x]
      simp
    simp only [hc, Fintype.expect_const, norm_one]
    norm_num
  · have hd : ∀ x, radialRetraction ((WithLp.toLp 2 fun a : Fin 1 → ZMod m =>
        f (x + ∑ t, (a t).val • h t)) 0) = (AddCircle.toCircle (P x) : ℂ) := by
      intro x
      simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero, add_zero]
      rw [radialRetraction_of_norm_le (hnorm1 x).le, hP x]
    simp only [hd, sub_self, norm_zero, Finset.expect_const_zero]

end P0066
