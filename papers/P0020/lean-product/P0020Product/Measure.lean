module

public import P0020Product.Costs

@[expose] public section

namespace P0020Product

open Matrix B0076 B0076.Statements
open B0059 (Ad matrixUnit sqNorm IsSumLinear)
open B0059.Statements (Op IsLOStar IsLOCC IsLOCCChannel traceAnc embedAnc)
open scoped ENNReal Kronecker

noncomputable def measurePrepare (n : ℕ) : Op (Fin n × Fin n) :=
  fun X => ∑ j, ∑ b, Ad (matrixUnit j j ⊗ₖ matrixUnit j b) X

theorem matrixUnit_gram {ι : Type} [Fintype ι] [DecidableEq ι] (p q r : ι) :
    (matrixUnit p q)ᴴ * matrixUnit p r = (matrixUnit q r : Matrix ι ι ℂ) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · by_cases hx : x = q <;> by_cases hy : y = r <;> simp [matrixUnit, hx, hy]
  · intro z _ hz
    simp [matrixUnit, hz]
  · simp

theorem sum_matrixUnit_diag {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∑ j, (matrixUnit j j : Matrix ι ι ℂ) = 1 := by
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h
      simp [matrixUnit]
    · simp [matrixUnit, Matrix.one_apply_ne h, Ne.symm h]
  · intro j _ hj
    simp [matrixUnit, Ne.symm hj]
  · simp

theorem sum_matrixUnit_gram {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    ∑ b, (matrixUnit j b)ᴴ * (matrixUnit j b : Matrix ι ι ℂ) = 1 := by
  simp only [matrixUnit_gram]
  exact sum_matrixUnit_diag

theorem isLOCCChannel_of_isLOCC {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Λ : Op (A × B)} (h : IsLOCC Λ) : IsLOCCChannel Λ := by
  refine ⟨1, 1, _, fun _ => 1, fun _ => 1,
    B0059.IsLOCC.reindex (Equiv.prodUnique A (Fin 1)).symm (Equiv.prodUnique B (Fin 1)).symm h,
    by simp, by simp, fun X => ?_⟩
  have e1 : Matrix.reindex (((Equiv.prodUnique A (Fin 1)).symm.prodCongr
      (Equiv.prodUnique B (Fin 1)).symm).symm)
      (((Equiv.prodUnique A (Fin 1)).symm.prodCongr (Equiv.prodUnique B (Fin 1)).symm).symm)
      (embedAnc X (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))) = X := by
    ext p q
    simp [embedAnc]
  rw [e1]
  ext p q
  simp [traceAnc]

theorem measurePrepare_isLOCC (n : ℕ) : IsLOCC (measurePrepare n) := by
  have hΛ : ∀ j : Fin n, IsLOCC (fun X => ∑ l : Fin 1, ∑ b,
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ matrixUnit j b) * X *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ matrixUnit j b)ᴴ) := fun j =>
    IsLOCC.product 1 n (fun _ => 1) (fun b => matrixUnit j b) (by simp) (sum_matrixUnit_gram j)
  have h := B0059.IsLOCC.alice_round (β := Fin n) (fun j : Fin n => matrixUnit j j)
    (by simp only [matrixUnit_gram]; exact sum_matrixUnit_diag) _ hΛ
  convert h using 1
  funext X
  simp only [measurePrepare, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show ∀ Y, ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ matrixUnit j b) * Y *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ matrixUnit j b)ᴴ =
        Ad ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ matrixUnit j b) Y from fun _ => rfl,
    B0059.ad_kron_ad, Matrix.one_mul, Matrix.mul_one]

theorem measurePrepare_isLOCCChannel (n : ℕ) : IsLOCCChannel (measurePrepare n) :=
  isLOCCChannel_of_isLOCC (measurePrepare_isLOCC n)

noncomputable def diagWitness {n : ℕ} (o : Fin n) (N : Op (Fin n × Fin n)) : ℂ :=
  ∑ j, N (matrixUnit (j, o) (j, o)) (j, j) (j, j)

theorem diagWitness_isSumLinear {n : ℕ} (o : Fin n) : IsSumLinear (diagWitness o) :=
  B0059.IsSumLinear.sum Finset.univ fun j =>
    B0059.isSumLinear_entry (matrixUnit (j, o) (j, o)) (j, j) (j, j)

theorem diagWitness_measurePrepare {n : ℕ} (o : Fin n) :
    diagWitness o (measurePrepare n) = n := by
  have h : ∀ j i b : Fin n, Ad (matrixUnit i i ⊗ₖ matrixUnit i b) (matrixUnit (j, o) (j, o))
      (j, j) (j, j) = if j = i ∧ o = b then 1 else 0 := by
    intro j i b
    rw [B0059.ad_matrixUnit_apply, kronecker_apply]
    by_cases hi : j = i <;> by_cases hb : o = b <;> simp [matrixUnit, hi, hb]
  have h2 : ∀ j : Fin n, ∑ i, ∑ b, (if j = i ∧ o = b then (1 : ℂ) else 0) = 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single o]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simp only [diagWitness, measurePrepare, Matrix.sum_apply, h, h2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem diagWitness_ad {n : ℕ} (o : Fin n) (K L : Matrix (Fin n) (Fin n) ℂ) :
    diagWitness o (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      ∑ j, ((‖K j j‖ ^ 2 * ‖L j o‖ ^ 2 : ℝ) : ℂ) := by
  simp only [diagWitness]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (K ⊗ₖ L) * matrixUnit (j, o) (j, o) * (K ⊗ₖ L)ᴴ =
    Ad (K ⊗ₖ L) (matrixUnit (j, o) (j, o)) from rfl, B0059.ad_matrixUnit_apply, kronecker_apply,
    B0059.mul_star_self_eq, norm_mul, mul_pow]

theorem sum_sq_norm_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n) :
    ∑ x, ‖M x y‖ ^ 2 = sqNorm (M *ᵥ Pi.single y 1) := by
  simp only [Matrix.mulVec_single_one, sqNorm]
  exact Finset.sum_congr rfl fun x _ => rfl

theorem col_bound {n : ℕ} {r : ℕ} {K : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1) (F : Finset ℕ) (y : Fin n) :
    ∑ i ∈ F, ∑ l, ∑ x, ‖K i l x y‖ ^ 2 ≤ 1 := by
  simp only [sum_sq_norm_col]
  exact (B0059.instr_finset_le hK _ F).trans_eq (B0059.sqNorm_single y)

theorem diag_bound {n : ℕ} {r : ℕ} {K : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1) (F : Finset ℕ) (y : Fin n) :
    ∑ i ∈ F, ∑ l, ‖K i l y y‖ ^ 2 ≤ 1 :=
  calc ∑ i ∈ F, ∑ l, ‖K i l y y‖ ^ 2 ≤ ∑ i ∈ F, ∑ l, ∑ x, ‖K i l x y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
          Finset.single_le_sum (f := fun x => ‖K i l x y‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ y)
    _ ≤ 1 := col_bound hK F y

theorem sum_reorder {n : ℕ} {r s : ℕ} (F₁ F₂ : Finset ℕ) (f : ℕ → Fin r → Fin n → ℝ)
    (g : ℕ → Fin s → Fin n → ℝ) :
    ∑ i ∈ F₁, ∑ j' ∈ F₂, ∑ l, ∑ m, ∑ j, f i l j * g j' m j =
      ∑ j, (∑ i ∈ F₁, ∑ l, f i l j) * (∑ j' ∈ F₂, ∑ m, g j' m j) := by
  calc ∑ i ∈ F₁, ∑ j' ∈ F₂, ∑ l, ∑ m, ∑ j, f i l j * g j' m j
      = ∑ i ∈ F₁, ∑ j' ∈ F₂, ∑ l, ∑ j, ∑ m, f i l j * g j' m j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i ∈ F₁, ∑ j' ∈ F₂, ∑ j, ∑ l, ∑ m, f i l j * g j' m j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
    _ = ∑ i ∈ F₁, ∑ j, ∑ j' ∈ F₂, ∑ l, ∑ m, f i l j * g j' m j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i ∈ F₁, ∑ j' ∈ F₂, ∑ l, ∑ m, f i l j * g j' m j := Finset.sum_comm
    _ = ∑ j, ∑ i ∈ F₁, ∑ l, ∑ j' ∈ F₂, ∑ m, f i l j * g j' m j :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, (∑ i ∈ F₁, ∑ l, f i l j) * (∑ j' ∈ F₂, ∑ m, g j' m j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]

theorem diag_majorant {n r s : ℕ} {K : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ}
    {L : ℕ → Fin s → Matrix (Fin n) (Fin n) ℂ}
    (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1)
    (hL : HasSum (fun j => ∑ m, (L j m)ᴴ * L j m) 1) (o : Fin n) (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ∑ l, ∑ m, ∑ j, ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 ≤ 1 := by
  classical
  have hsub : ∑ p ∈ F, ∑ l, ∑ m, ∑ j, ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 ≤
      ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ∑ l, ∑ m, ∑ j,
        ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
        Finset.sum_nonneg fun j _ => by positivity
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hprod : ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ∑ l, ∑ m, ∑ j,
        ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 =
      ∑ i ∈ F.image Prod.fst, ∑ j' ∈ F.image Prod.snd, ∑ l, ∑ m, ∑ j,
        ‖K i l j j‖ ^ 2 * ‖L j' m j o‖ ^ 2 := by
    rw [Finset.sum_product]
  have hre := sum_reorder (F.image Prod.fst) (F.image Prod.snd)
    (fun i l j => ‖K i l j j‖ ^ 2) (fun j' m j => ‖L j' m j o‖ ^ 2)
  beta_reduce at hre
  have hle : ∑ j, (∑ i ∈ F.image Prod.fst, ∑ l, ‖K i l j j‖ ^ 2) *
        (∑ j' ∈ F.image Prod.snd, ∑ m, ‖L j' m j o‖ ^ 2) ≤
      ∑ j, ∑ j' ∈ F.image Prod.snd, ∑ m, ‖L j' m j o‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := diag_bound hK (F.image Prod.fst) j
    have h2 : 0 ≤ ∑ j' ∈ F.image Prod.snd, ∑ m, ‖L j' m j o‖ ^ 2 :=
      Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun m _ => by positivity
    nlinarith
  have hsw : ∑ j, ∑ j' ∈ F.image Prod.snd, ∑ m, ‖L j' m j o‖ ^ 2 =
      ∑ j' ∈ F.image Prod.snd, ∑ m, ∑ j, ‖L j' m j o‖ ^ 2 := by
    exact (Finset.sum_comm : ∑ j, ∑ j' ∈ F.image Prod.snd, ∑ m, ‖L j' m j o‖ ^ 2 = _).trans
      (Finset.sum_congr rfl fun j' _ => Finset.sum_comm)
  have hc := col_bound hL (F.image Prod.snd) o
  rw [hprod, hre] at hsub
  linarith

theorem diagWitness_ad_sum {n r s : ℕ} (o : Fin n) (K : ℕ → Fin r → Matrix (Fin n) (Fin n) ℂ)
    (L : ℕ → Fin s → Matrix (Fin n) (Fin n) ℂ) (a : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    diagWitness o (fun X => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) =
        (a p.1 p.2 : ℂ) *
          ((∑ l, ∑ m, ∑ j, ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 : ℝ) : ℂ) := by
  rw [(diagWitness_isSumLinear o).map_ad_sum]
  simp only [Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => diagWitness_ad o _ _

theorem norm_real_mul_le (z x : ℝ) (hz : |z| ≤ 1) (hx : 0 ≤ x) : ‖(z : ℂ) * (x : ℂ)‖ ≤ x := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hx]
  exact mul_le_of_le_one_left hx hz

theorem diagWitness_loStar {n : ℕ} (o : Fin n) {G : Op (Fin n × Fin n)} (hG : IsLOStar G) :
    ‖diagWitness o G‖ ≤ 1 := by
  obtain ⟨r, s, K, L, a, hK, hL, ha, hGX⟩ := hG
  have hg : ∀ p : ℕ × ℕ, 0 ≤ ∑ l, ∑ m, ∑ j, ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2 :=
    fun p => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun j _ => by positivity
  have h1 := (diagWitness_isSumLinear o).map_hasSum hGX
  simp only [diagWitness_ad_sum o K L a] at h1
  refine B0059.norm_le_one_of_majorant (κ := ℕ × ℕ)
    (g := fun p : ℕ × ℕ => ∑ l, ∑ m, ∑ j, ‖K p.1 l j j‖ ^ 2 * ‖L p.2 m j o‖ ^ 2) ?_ ?_ ?_ h1
  · exact hg
  · intro F
    exact diag_majorant hK hL o F
  · intro p
    exact norm_real_mul_le _ _ (ha p.1 p.2) (hg p)

theorem measurePrepare_lower (n m : ℕ) (o : Fin n) (c : Fin m → ℝ)
    (G : Fin m → Op (Fin n × Fin n)) (hG : ∀ t, IsLOStar (G t))
    (hdec : ∀ X, measurePrepare n X = ∑ t, (c t : ℂ) • G t X) :
    (n : ℝ) ≤ ∑ t, |c t| :=
  B0059.cost_ge (diagWitness_isSumLinear o) IsLOStar (fun _ h => diagWitness_loStar o h)
    (by rw [diagWitness_measurePrepare, Complex.ofReal_natCast]) c G hG hdec

theorem cost_loStar_measurePrepare_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) ≤ cost IsLOStar (measurePrepare n) := by
  unfold cost
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun h => ?_
  have h1 := measurePrepare_lower n m ⟨0, hn⟩ c G h.1 h.2
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h1

theorem cost_locc_measurePrepare_le (n : ℕ) : cost IsLOCCChannel (measurePrepare n) ≤ 1 :=
  (cost_le_of_hasDecomposition (hasDecomposition_of_mem (S := IsLOCCChannel)
    (measurePrepare_isLOCCChannel n))).trans_eq ENNReal.ofReal_one

theorem cor_measurePrepare (n : ℕ) (hn : 1 ≤ n) :
    IsLOCCChannel (measurePrepare n) ∧ cost IsLOCCChannel (measurePrepare n) ≤ 1 ∧
      (n : ℝ≥0∞) ≤ cost IsLOStar (measurePrepare n) ∧
      (n : ℝ≥0∞) ≤ maxCostRatio (Fin n) (Fin n) ∧
      maxCostRatio (Fin n) (Fin n) ≤ 32 * (n : ℝ≥0∞) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hup := cost_locc_measurePrepare_le n
  have hlo := cost_loStar_measurePrepare_ge n hn
  have h0 : cost IsLOCCChannel (measurePrepare n) ≠ 0 := by
    intro h
    have hb := cor_min_bound_locc (measurePrepare n)
    rw [h, mul_zero] at hb
    have hpos : (0 : ℝ≥0∞) < n := by exact_mod_cast (show 0 < n by omega)
    exact absurd (hlo.trans hb) (not_le.mpr hpos)
  have htop : cost IsLOCCChannel (measurePrepare n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hup
  refine ⟨measurePrepare_isLOCCChannel n, hup, hlo, ?_, ?_⟩
  · unfold maxCostRatio
    refine le_iSup_of_le (measurePrepare n) (le_iSup_of_le h0 (le_iSup_of_le htop ?_))
    calc (n : ℝ≥0∞) = n / 1 := (div_one _).symm
      _ ≤ cost IsLOStar (measurePrepare n) / cost IsLOCCChannel (measurePrepare n) :=
          ENNReal.div_le_div hlo hup
  · calc maxCostRatio (Fin n) (Fin n)
        ≤ 16 * ((Fintype.card (Fin n) : ℝ≥0∞) + Fintype.card (Fin n)) := maxCostRatio_le _ _
      _ = 32 * (n : ℝ≥0∞) := by
          rw [Fintype.card_fin]
          ring

end P0020Product
