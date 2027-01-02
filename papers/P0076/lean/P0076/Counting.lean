module

public import P0076.Theorems

@[expose] public section

noncomputable section

namespace P0076

open B0199 B0199.Cyclic B0198.Arithmetic B0198.Twists NumberField Filter Topology

def scaleChar {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L]
    (u : (ZMod p)ˣ) (χ : PChar p F L) : PChar p F L :=
  ⟨(AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (u : ZMod p))).comp χ.1, χ.2.comp _⟩

theorem scaleChar_apply {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L]
    (u : (ZMod p)ˣ) (χ : PChar p F L) (g : Gal(L/F)) :
    (scaleChar u χ).1 g = Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd (χ.1 g)) :=
  rfl

theorem ker_scaleChar {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L]
    (u : (ZMod p)ˣ) (χ : PChar p F L) : (scaleChar u χ).1.ker = χ.1.ker := by
  ext g
  simp only [MonoidHom.mem_ker, scaleChar_apply, ofAdd_eq_one, mul_eq_zero, u.ne_zero, false_or,
    toAdd_eq_zero]

theorem scaleChar_ne_one {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L]
    (u : (ZMod p)ˣ) (χ : PChar p F L) (hχ : χ.1 ≠ 1) : (scaleChar u χ).1 ≠ 1 := by
  intro h
  apply hχ
  ext g
  have hg : g ∈ (scaleChar u χ).1.ker := by rw [MonoidHom.mem_ker, h, MonoidHom.one_apply]
  rw [ker_scaleChar] at hg
  rw [MonoidHom.one_apply]
  exact MonoidHom.mem_ker.mp hg

theorem fieldOf_scaleChar {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] (u : (ZMod p)ˣ) (χ : PChar p F L) :
    fieldOf p L (scaleChar u χ) = fieldOf p L χ := by
  unfold fieldOf
  rw [ker_scaleChar]

def pairChar (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
    [Algebra F L] (q : IntermediateField F L × (ZMod p)ˣ) : PChar p F L :=
  scaleChar q.2 (fieldCharacter p L q.1)

theorem ncard_discSample (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (X : ℝ) :
    (discSample p L X : Set (PChar p F L)).ncard = (p - 1) * (cyclicFields p F L X).ncard := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hinj : Set.InjOn (pairChar p L) (cyclicFields p F L X ×ˢ (Set.univ : Set (ZMod p)ˣ)) := by
    rintro ⟨B, u⟩ ⟨hB, -⟩ ⟨B', u'⟩ ⟨hB', -⟩ h
    simp only [pairChar] at h
    have hBB : B = B' := by
      have h1 := congrArg (fieldOf p L) h
      rw [fieldOf_scaleChar, fieldOf_scaleChar, (fieldCharacter_spec hB).2,
        (fieldCharacter_spec hB').2] at h1
      exact h1
    subst hBB
    obtain ⟨g, hg⟩ := surjective_of_ne_one (fieldCharacter p L B) (fieldCharacter_spec hB).1
      (Multiplicative.ofAdd 1)
    have h2 := congrArg (fun χ : PChar p F L => Multiplicative.toAdd (χ.1 g)) h
    simp only [scaleChar_apply, hg, toAdd_ofAdd, mul_one] at h2
    rw [Units.ext h2]
  have himg : (discSample p L X : Set (PChar p F L)) =
      pairChar p L '' (cyclicFields p F L X ×ˢ (Set.univ : Set (ZMod p)ˣ)) := by
    ext χ
    constructor
    · intro hχ
      have hB : fieldOf p L χ ∈ cyclicFields p F L X :=
        ⟨finiteDimensional_fieldOf χ, isGalois_fieldOf χ, finrank_fieldOf χ hχ.1, hχ.2⟩
      obtain ⟨h0, h1⟩ := fieldCharacter_spec hB
      have hker : χ.1.ker = (fieldCharacter p L (fieldOf p L χ)).1.ker := by
        rw [← fixingSubgroup_fieldOf χ, ← fixingSubgroup_fieldOf (fieldCharacter p L _), h1]
      obtain ⟨g, hg⟩ := surjective_of_ne_one _ h0 (Multiplicative.ofAdd 1)
      have hk0 : Multiplicative.toAdd (χ.1 g) ≠ 0 := by
        intro h
        have hgk : g ∈ χ.1.ker := MonoidHom.mem_ker.mpr (toAdd_eq_zero.mp h)
        rw [hker, MonoidHom.mem_ker, hg] at hgk
        exact one_ne_zero (ofAdd_eq_one.mp hgk)
      refine ⟨(fieldOf p L χ, Units.mk0 _ hk0), ⟨hB, Set.mem_univ _⟩, ?_⟩
      apply Subtype.ext
      ext h
      simp only [pairChar, scaleChar_apply, Units.val_mk0]
      set m := (Multiplicative.toAdd ((fieldCharacter p L (fieldOf p L χ)).1 h)).val with hmdef
      have hm : (fieldCharacter p L (fieldOf p L χ)).1 (g ^ m) =
          (fieldCharacter p L (fieldOf p L χ)).1 h := by
        rw [map_pow, hg, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, hmdef, ZMod.natCast_zmod_val,
          ofAdd_toAdd]
      have hmem : (g ^ m)⁻¹ * h ∈ χ.1.ker := by
        rw [hker, MonoidHom.mem_ker, map_mul, map_inv, hm, inv_mul_cancel]
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at hmem
      have hm' : Multiplicative.toAdd ((fieldCharacter p L (fieldOf p L χ)).1 h) = (m : ZMod p) :=
        (ZMod.natCast_zmod_val _).symm
      rw [hm', ← hmem, ← ofAdd_toAdd (χ.1 g ^ m), toAdd_pow, nsmul_eq_mul, mul_comm]
    · rintro ⟨⟨B, u⟩, ⟨hB, -⟩, rfl⟩
      obtain ⟨h0, h1⟩ := fieldCharacter_spec hB
      refine ⟨scaleChar_ne_one u _ h0, ?_⟩
      simp only [pairChar]
      rw [fieldOf_scaleChar, h1]
      exact hB.2.2.2
  rw [himg, hinj.ncard_image, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
    ZMod.card_units, mul_comm]

theorem eventually_cyclicFields_ge (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L] {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hev : ∀ᶠ X in atTop, c₀ * X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ (kappa p F L - 1) ≤
      ((cyclicFields p F L X).ncard : ℝ)) :
    ∀ᶠ X in atTop,
      c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 1) ^ (kappa p F L - 1) *
          scale p F L (supportBound p F X) ≤ ((cyclicFields p F L X).ncard : ℝ) ∧
        ((p : ℝ) - 1) * (c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) *
          ((p : ℝ) - 1) ^ (kappa p F L - 1) * scale p F L (supportBound p F X)) ≤
          ((discSample p L X : Set (PChar p F L)).ncard : ℝ) := by
  have hκ : 0 ≤ kappa p F L - 1 := by linarith [Moment.Arith.one_le_kappa p F L]
  have hd1 : 1 ≤ absoluteDiscriminant F := B0198.Arithmetic.one_le_absoluteDiscriminant F
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := B0199.Cyclic.sub_one_pos_real (p := p)
  have hdp : 0 < absoluteDiscriminant F ^ p := pow_pos (by linarith) p
  filter_upwards [hev, eventually_ge_atTop (absoluteDiscriminant F ^ p), eventually_gt_atTop 0]
    with X hX hXd hX0
  have hsc : scale p F L (supportBound p F X) =
      supportBound p F X * Real.log (supportBound p F X) ^ (kappa p F L - 1) := rfl
  have hs1 : 1 ≤ supportBound p F X := by
    unfold supportBound
    exact Real.one_le_rpow (by rw [le_div_iff₀ hdp, one_mul]; exact hXd) (by positivity)
  have hD : 0 < absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hsX : X ^ (1 / ((p : ℝ) - 1)) =
      absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * supportBound p F X := by
    unfold supportBound
    rw [Real.div_rpow hX0.le hdp.le, ← Real.rpow_natCast_mul (by linarith : (0 : ℝ) ≤
      absoluteDiscriminant F) p, mul_one_div]
    field_simp [hD.ne']
  have hlogs : Real.log (supportBound p F X) =
      (Real.log X - p * Real.log (absoluteDiscriminant F)) / ((p : ℝ) - 1) := by
    unfold supportBound
    rw [Real.log_rpow (div_pos hX0 hdp), Real.log_div hX0.ne' hdp.ne', Real.log_pow]
    ring
  have hlogs0 : 0 ≤ Real.log (supportBound p F X) := Real.log_nonneg hs1
  have hlogd : 0 ≤ (p : ℝ) * Real.log (absoluteDiscriminant F) :=
    mul_nonneg (Nat.cast_nonneg p) (Real.log_nonneg hd1)
  have hlogle : ((p : ℝ) - 1) * Real.log (supportBound p F X) ≤ Real.log X := by
    have he : ((p : ℝ) - 1) * Real.log (supportBound p F X) =
        Real.log X - p * Real.log (absoluteDiscriminant F) := by
      rw [hlogs]
      field_simp [hp1.ne']
    linarith
  have hpow : ((p : ℝ) - 1) ^ (kappa p F L - 1) * Real.log (supportBound p F X) ^ (kappa p F L - 1)
      ≤ Real.log X ^ (kappa p F L - 1) := by
    rw [← Real.mul_rpow hp1.le hlogs0]
    exact Real.rpow_le_rpow (mul_nonneg hp1.le hlogs0) hlogle hκ
  have hmain : c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) *
      ((p : ℝ) - 1) ^ (kappa p F L - 1) * scale p F L (supportBound p F X) ≤
      c₀ * X ^ (1 / ((p : ℝ) - 1)) * Real.log X ^ (kappa p F L - 1) := by
    rw [hsX, hsc]
    have h0 : 0 ≤ c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * supportBound p F X :=
      mul_nonneg (mul_nonneg hc₀ hD.le) (by linarith)
    calc c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) *
          ((p : ℝ) - 1) ^ (kappa p F L - 1) *
          (supportBound p F X * Real.log (supportBound p F X) ^ (kappa p F L - 1))
        = (c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * supportBound p F X) *
          (((p : ℝ) - 1) ^ (kappa p F L - 1) *
            Real.log (supportBound p F X) ^ (kappa p F L - 1)) := by ring
      _ ≤ (c₀ * absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * supportBound p F X) *
          Real.log X ^ (kappa p F L - 1) := mul_le_mul_of_nonneg_left hpow h0
      _ = c₀ * (absoluteDiscriminant F ^ ((p : ℝ) / ((p : ℝ) - 1)) * supportBound p F X) *
          Real.log X ^ (kappa p F L - 1) := by ring
  refine ⟨hmain.trans hX, ?_⟩
  rw [ncard_discSample p F L X, Nat.cast_mul, B0199.Cyclic.cast_sub_one]
  exact mul_le_mul_of_nonneg_left (hmain.trans hX) hp1.le

end P0076
