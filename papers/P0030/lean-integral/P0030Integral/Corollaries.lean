module

public import B0091
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace P0030Integral

open Matrix B0091 Module

universe u v w

theorem local_loss_antitone {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c c' : ℝ}
    (hc : 0 < c) (hcc : c ≤ c') (p e : ℕ) :
    max 0 ((∑ x, Real.log (imageCard (p ^ e) (F x))) / (c' * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) ≤
    max 0 ((∑ x, Real.log (imageCard (p ^ e) (F x))) / (c * (Fintype.card G : ℝ)) -
      (∑ x, ∑ y, Real.log (imageCard (p ^ e) (F (x * y) - F x - F y))) /
        (Fintype.card G : ℝ) ^ 2) := by
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hnum : 0 ≤ ∑ x, Real.log (imageCard (p ^ e) (F x)) :=
    Finset.sum_nonneg fun x _ => Real.log_natCast_nonneg _
  exact max_le_max le_rfl (sub_le_sub_right (div_le_div_of_nonneg_left hnum (mul_pos hc hg)
    (mul_le_mul_of_nonneg_right hcc hg.le)) _)

theorem map_intCast_mul {R : Type*} [CommRing R] {k l o : Type*} [Fintype l]
    (A : Matrix k l ℤ) (B : Matrix l o ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.mul_apply]

theorem map_intCast_one {R : Type*} [CommRing R] {k : Type*} [DecidableEq k] :
    (1 : Matrix k k ℤ).map (Int.cast : ℤ → R) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem range_mulVecLin_mul_of_mul_eq_one {R : Type*} [CommRing R] {k l o : Type*}
    [Fintype l] [Fintype o] [DecidableEq l] (A : Matrix k l R) (B : Matrix l o R)
    (C : Matrix o l R) (h : B * C = 1) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_range.2 ⟨B *ᵥ w, by simp⟩
  · intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hx
    refine LinearMap.mem_range.2 ⟨C *ᵥ u, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      h, Matrix.mul_one]

theorem card_range_mul_of_mul_eq_one {R : Type*} [CommRing R] {k l o : Type*} [Fintype k]
    [Fintype l] [Fintype o] [DecidableEq l] (A : Matrix k l R) (B : Matrix l o R)
    (C : Matrix l k R) (h : C * A = 1) :
    Nat.card (LinearMap.range (A * B).mulVecLin) = Nat.card (LinearMap.range B.mulVecLin) := by
  have hinj : Function.Injective A.mulVecLin := fun u v huv => by
    have h2 := congrArg (fun z => C *ᵥ z) huv
    simpa [h] using h2
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Nat.card_congr (Submodule.equivMapOfInjective _ hinj _).toEquiv.symm

theorem card_range_diagonal {R : Type*} [CommRing R] {o : Type*} [Fintype o] [DecidableEq o]
    (d : o → R) :
    Nat.card (LinearMap.range (diagonal d).mulVecLin) =
      ∏ i, Nat.card (Set.range fun x : R => d i * x) := by
  have hmem : ∀ v : o → R, v ∈ LinearMap.range (diagonal d).mulVecLin ↔
      ∀ i, v i ∈ Set.range fun x : R => d i * x := by
    intro v
    constructor
    · intro hv i
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
      exact ⟨w i, by simp [Matrix.mulVec_diagonal]⟩
    · intro hv
      have hv' : ∀ i, ∃ x, d i * x = v i := hv
      choose w hw using hv'
      exact LinearMap.mem_range.2 ⟨w, funext fun i => by simp [Matrix.mulVec_diagonal, hw i]⟩
  exact (Nat.card_congr ((Equiv.subtypeEquivRight hmem).trans Equiv.subtypePiEquivPi)).trans
    Nat.card_pi

theorem card_range_intCast_mul {p : ℕ} (hp : p.Prime) (k : ℕ) (a : ℤ) (ha : a ≠ 0) :
    Nat.card (Set.range fun x : ZMod (p ^ k) => (a : ZMod (p ^ k)) * x) =
      p ^ (k - min k (a.natAbs.factorization p)) := by
  have hq : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hset : (Set.range fun x : ZMod (p ^ k) => (a : ZMod (p ^ k)) * x) =
      ((AddSubgroup.zmultiples (a : ZMod (p ^ k)) : AddSubgroup (ZMod (p ^ k))) :
        Set (ZMod (p ^ k))) := by
    ext y
    rw [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨j, by rw [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ZMod (p ^ k)), by rw [zsmul_eq_mul, mul_comm]⟩
  have h1 : Nat.card (Set.range fun x : ZMod (p ^ k) => (a : ZMod (p ^ k)) * x) =
      addOrderOf (a : ZMod (p ^ k)) := by
    rw [hset]
    exact Nat.card_zmultiples _
  have h2 : addOrderOf (a : ZMod (p ^ k)) = addOrderOf ((a.natAbs : ℕ) : ZMod (p ^ k)) := by
    rcases Int.natAbs_eq a with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, addOrderOf_neg]
  rw [h1, h2, ZMod.addOrderOf_coe _ hq]
  have hc : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p ^ k) a.natAbs)
  have hjv : j ≤ a.natAbs.factorization p := by
    refine (hp.pow_dvd_iff_le_factorization hc).1 ?_
    rw [← hjeq]
    exact Nat.gcd_dvd_right _ _
  have hmin : min k (a.natAbs.factorization p) ≤ j := by
    have h3 : p ^ min k (a.natAbs.factorization p) ∣ (p ^ k).gcd a.natAbs :=
      Nat.dvd_gcd (Nat.pow_dvd_pow p (min_le_left _ _))
        ((Nat.pow_dvd_pow p (min_le_right _ _)).trans (Nat.ordProj_dvd a.natAbs p))
    rw [hjeq] at h3
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h3
  have hj' : j = min k (a.natAbs.factorization p) := le_antisymm (le_min hj hjv) hmin
  rw [hjeq, hj', Nat.pow_div (min_le_left _ _) hp.pos]

theorem natCast_sub_min (k v : ℕ) : ((k - min k v : ℕ) : ℝ) = max 0 ((k : ℝ) - v) := by
  rcases le_total k v with h | h
  · rw [min_eq_left h, Nat.sub_self, Nat.cast_zero, max_eq_left]
    have : (k : ℝ) ≤ v := by exact_mod_cast h
    linarith
  · rw [min_eq_right h, Nat.cast_sub h, max_eq_right]
    have : (v : ℝ) ≤ k := by exact_mod_cast h
    linarith

theorem rank_eq_of_mul_eq_one_left {K : Type*} [Field K] {k : Type*} [Fintype k] {r : ℕ}
    (A : Matrix k (Fin r) K) (L : Matrix (Fin r) k K) (h : L * A = 1) : A.rank = r := by
  refine le_antisymm ((Matrix.rank_le_card_width A).trans (Fintype.card_fin r).le) ?_
  have h1 := Matrix.rank_mul_le_right L A
  rwa [h, Matrix.rank_one, Fintype.card_fin] at h1

theorem rank_eq_of_mul_eq_one_right {K : Type*} [Field K] {k : Type*} [Fintype k] {r : ℕ}
    (C : Matrix (Fin r) k K) (R : Matrix k (Fin r) K) (h : C * R = 1) : C.rank = r := by
  refine le_antisymm ((Matrix.rank_le_card_height C).trans (Fintype.card_fin r).le) ?_
  have h1 := Matrix.rank_mul_le_left C R
  rwa [h, Matrix.rank_one, Fintype.card_fin] at h1

theorem exists_det_ne_zero_left {K : Type*} [Field K] {k : Type*} [Fintype k] {r : ℕ}
    (A : Matrix k (Fin r) K) (hA : A.rank = r) :
    ∃ e : Fin r → k, Function.Injective e ∧ (A.submatrix e id).det ≠ 0 := by
  obtain ⟨e, he, hli⟩ := exists_linearIndependent_col Aᵀ r (by rw [Matrix.rank_transpose, hA])
  have hu : IsUnit (A.submatrix e id) :=
    (linearIndependent_row_iff_isUnit (A := A.submatrix e id)).1 hli
  exact ⟨e, he, ((isUnit_iff_isUnit_det _).1 hu).ne_zero⟩

theorem exists_det_ne_zero_right {K : Type*} [Field K] {k : Type*} [Fintype k] {r : ℕ}
    (C : Matrix (Fin r) k K) (hC : C.rank = r) :
    ∃ e : Fin r → k, Function.Injective e ∧ (C.submatrix id e).det ≠ 0 := by
  obtain ⟨e, he, hli⟩ := exists_linearIndependent_col C r hC
  have hu : IsUnit (C.submatrix id e) :=
    (linearIndependent_col_iff_isUnit (A := C.submatrix id e)).1 hli
  exact ⟨e, he, ((isUnit_iff_isUnit_det _).1 hu).ne_zero⟩

theorem not_dvd_det_of_map {p : ℕ} {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℤ)
    (h : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0) : ¬ (p : ℤ) ∣ A.det := by
  intro hd
  apply h
  have h1 : ((A.det : ℤ) : ZMod p) = (A.map (Int.cast : ℤ → ZMod p)).det :=
    (Int.castRingHom (ZMod p)).map_det A
  rw [← h1]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd

theorem sum_repr_single {m : Type*} [Fintype m] [DecidableEq m] {ι : Type*}
    (b : Basis ι ℤ (m → ℤ)) (x : m → ℤ) (t : ι) :
    ∑ j, b.repr (Pi.single j 1) t * x j = b.repr x t := by
  have h := congrArg (b.coord t) (pi_eq_sum_univ' x)
  simp only [map_sum, map_smul, Basis.coord_apply, smul_eq_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

noncomputable section

def smithLeft {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ι : Type*}
    {r : ℕ} (T : Matrix m n ℤ) (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    Matrix (Fin r) m ℤ :=
  fun i j => S.bM.repr (Pi.single j 1) (S.f i)

def smithBasis {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ι : Type*}
    {r : ℕ} (T : Matrix m n ℤ) (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    Matrix m (Fin r) ℤ :=
  fun j i => S.bM (S.f i) j

def smithRange {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ι : Type*}
    {r : ℕ} (T : Matrix m n ℤ) (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    Matrix m (Fin r) ℤ :=
  fun j i => (S.bN i : m → ℤ) j

def smithCoord {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ι : Type*}
    {r : ℕ} (T : Matrix m n ℤ) (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    Matrix (Fin r) n ℤ :=
  LinearMap.toMatrix' (S.bN.equivFun.toLinearMap ∘ₗ T.mulVecLin.rangeRestrict)

def smithRight {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ι : Type*}
    {r : ℕ} (T : Matrix m n ℤ) (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    Matrix n (Fin r) ℤ :=
  fun l i => (LinearMap.mem_range.1 (S.bN i).2).choose l

end

theorem smith_a_ne_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) (i : Fin r) : S.a i ≠ 0 := by
  intro h
  apply S.bN.ne_zero i
  have h1 := S.snf i
  rw [h, zero_smul] at h1
  exact Subtype.ext h1

theorem smithLeft_mul_smithBasis {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    smithLeft T S * smithBasis T S = 1 := by
  classical
  ext i i'
  change ∑ j, S.bM.repr (Pi.single j 1) (S.f i) * S.bM (S.f i') j =
    (1 : Matrix (Fin r) (Fin r) ℤ) i i'
  rw [sum_repr_single S.bM (S.bM (S.f i')) (S.f i), Basis.repr_self, Finsupp.single_apply,
    Matrix.one_apply]
  by_cases h : i = i'
  · subst h
    simp
  · have h1 : ¬ S.f i' = S.f i := fun h' => h (S.f.injective h').symm
    simp [h1, h]

theorem smithRange_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    smithRange T S = smithBasis T S * diagonal S.a := by
  ext j i
  rw [Matrix.mul_diagonal]
  change (S.bN i : m → ℤ) j = S.bM (S.f i) j * S.a i
  rw [S.snf i, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem smithRange_mulVec {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r)
    (x : LinearMap.range T.mulVecLin) :
    smithRange T S *ᵥ S.bN.equivFun x = (x : m → ℤ) := by
  funext j
  change ∑ i, (S.bN i : m → ℤ) j * S.bN.equivFun x i = (x : m → ℤ) j
  conv_rhs => rw [← S.bN.sum_equivFun x]
  rw [Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem smithCoord_mulVec {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) (w : n → ℤ) :
    smithCoord T S *ᵥ w = S.bN.equivFun (T.mulVecLin.rangeRestrict w) := by
  rw [smithCoord, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem eq_smithRange_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    T = smithRange T S * smithCoord T S := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, smithCoord_mulVec,
    smithRange_mulVec]
  rfl

theorem smithCoord_mul_smithRight {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    smithCoord T S * smithRight T S = 1 := by
  ext i i'
  have hw : T.mulVecLin.rangeRestrict (fun l => smithRight T S l i') = S.bN i' :=
    Subtype.ext (LinearMap.mem_range.1 (S.bN i').2).choose_spec
  change (smithCoord T S *ᵥ fun l => smithRight T S l i') i =
    (1 : Matrix (Fin r) (Fin r) ℤ) i i'
  rw [smithCoord_mulVec, hw, Basis.equivFun_self, Matrix.one_apply]
  by_cases h : i = i'
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem imageCard_smith {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) (q : ℕ) :
    imageCard q T = ∏ i, Nat.card (Set.range fun x : ZMod q => (S.a i : ZMod q) * x) := by
  have hT : T.map (Int.cast : ℤ → ZMod q) =
      ((smithBasis T S).map Int.cast * (diagonal S.a).map Int.cast) *
        (smithCoord T S).map Int.cast := by
    rw [← map_intCast_mul, ← map_intCast_mul, ← smithRange_eq T S, ← eq_smithRange_mul T S]
  have hCR : (smithCoord T S).map (Int.cast : ℤ → ZMod q) *
      (smithRight T S).map (Int.cast : ℤ → ZMod q) = 1 := by
    rw [← map_intCast_mul, smithCoord_mul_smithRight, map_intCast_one]
  have hLB : (smithLeft T S).map (Int.cast : ℤ → ZMod q) *
      (smithBasis T S).map (Int.cast : ℤ → ZMod q) = 1 := by
    rw [← map_intCast_mul, smithLeft_mul_smithBasis, map_intCast_one]
  unfold imageCard
  rw [hT, range_mulVecLin_mul_of_mul_eq_one _ _ _ hCR,
    card_range_mul_of_mul_eq_one _ _ _ hLB,
    Matrix.diagonal_map (f := (Int.cast : ℤ → ZMod q)) Int.cast_zero]
  exact card_range_diagonal _

theorem smith_log_imageCard {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    Real.log (imageCard (p ^ k) T) =
      ∑ i, max 0 ((k : ℝ) - ((S.a i).natAbs.factorization p : ℝ)) * Real.log p := by
  have hc : ∀ i, Nat.card (Set.range fun x : ZMod (p ^ k) => (S.a i : ZMod (p ^ k)) * x) =
      p ^ (k - min k ((S.a i).natAbs.factorization p)) := fun i =>
    card_range_intCast_mul hp k _ (smith_a_ne_zero T S i)
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ((p ^ (k - min k ((S.a i).natAbs.factorization p)) : ℕ) : ℝ) ≠ 0 := fun i _ => by
    exact_mod_cast (pow_pos hp.pos _).ne'
  rw [imageCard_smith T S, Finset.prod_congr rfl fun i _ => hc i, Nat.cast_prod,
    Real.log_prod hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Real.log_pow, natCast_sub_min]

theorem smith_rank {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    r = rationalRank T := by
  have hZ : smithLeft T S * T * smithRight T S = diagonal S.a := by
    calc smithLeft T S * T * smithRight T S
        = smithLeft T S * (smithBasis T S * diagonal S.a * smithCoord T S) * smithRight T S := by
          rw [← smithRange_eq T S, ← eq_smithRange_mul T S]
      _ = (smithLeft T S * smithBasis T S) * diagonal S.a *
          (smithCoord T S * smithRight T S) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal S.a := by
          rw [smithLeft_mul_smithBasis, smithCoord_mul_smithRight, Matrix.one_mul,
            Matrix.mul_one]
  have hQ : (smithLeft T S).map (Int.cast : ℤ → ℚ) * T.map (Int.cast : ℤ → ℚ) *
      (smithRight T S).map (Int.cast : ℤ → ℚ) = diagonal fun i => (S.a i : ℚ) := by
    rw [← map_intCast_mul, ← map_intCast_mul, hZ,
      Matrix.diagonal_map (f := (Int.cast : ℤ → ℚ)) Int.cast_zero]
  unfold rationalRank
  apply le_antisymm
  · calc r = Fintype.card {i // (S.a i : ℚ) ≠ 0} :=
          (Fintype.card_fin r).symm.trans (Fintype.card_congr (Equiv.subtypeUnivEquiv
            fun i => Int.cast_ne_zero.2 (smith_a_ne_zero T S i))).symm
      _ = (diagonal fun i => (S.a i : ℚ)).rank := (Matrix.rank_diagonal _).symm
      _ = ((smithLeft T S).map (Int.cast : ℤ → ℚ) * T.map (Int.cast : ℤ → ℚ) *
          (smithRight T S).map (Int.cast : ℤ → ℚ)).rank := by rw [hQ]
      _ ≤ ((smithLeft T S).map (Int.cast : ℤ → ℚ) * T.map (Int.cast : ℤ → ℚ)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (T.map (Int.cast : ℤ → ℚ)).rank := Matrix.rank_mul_le_right _ _
  · rw [eq_smithRange_mul T S, map_intCast_mul]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)

theorem smith_minor {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) (e : Fin r → m)
    (f : Fin r → n) :
    (T.submatrix e f).det = (∏ i, S.a i) *
      (((smithBasis T S).submatrix e id).det * ((smithCoord T S).submatrix id f).det) := by
  have h : (T.submatrix e f).det = ((smithRange T S * smithCoord T S).submatrix e f).det := by
    rw [← eq_smithRange_mul T S]
  rw [h, Matrix.submatrix_mul _ _ e id f Function.bijective_id, Matrix.det_mul,
    smithRange_eq T S, Matrix.submatrix_mul _ _ e id id Function.bijective_id, Matrix.det_mul,
    Matrix.submatrix_id_id, Matrix.det_diagonal]
  ring

theorem smith_determinantalDivisor {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    determinantalDivisor (rationalRank T) T = ∏ i, |S.a i| := by
  rw [← smith_rank T S]
  have hprod : (∏ i, S.a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => smith_a_ne_zero T S i
  obtain ⟨s, hs⟩ : (∏ i, S.a i) ∣ determinantalDivisor r T :=
    Finset.dvd_gcd fun x _ => ⟨_, smith_minor T S x.1 x.2⟩
  have hs1 : s.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hps => ?_
    have := Fact.mk hp
    have hLB : (smithLeft T S).map (Int.cast : ℤ → ZMod p) *
        (smithBasis T S).map (Int.cast : ℤ → ZMod p) = 1 := by
      rw [← map_intCast_mul, smithLeft_mul_smithBasis, map_intCast_one]
    have hCR : (smithCoord T S).map (Int.cast : ℤ → ZMod p) *
        (smithRight T S).map (Int.cast : ℤ → ZMod p) = 1 := by
      rw [← map_intCast_mul, smithCoord_mul_smithRight, map_intCast_one]
    obtain ⟨e, he, hde⟩ := exists_det_ne_zero_left _ (rank_eq_of_mul_eq_one_left _ _ hLB)
    obtain ⟨f, hf, hdf⟩ := exists_det_ne_zero_right _ (rank_eq_of_mul_eq_one_right _ _ hCR)
    have hX := not_dvd_det_of_map ((smithBasis T S).submatrix e id) hde
    have hY := not_dvd_det_of_map ((smithCoord T S).submatrix id f) hdf
    have hd : determinantalDivisor r T ∣ (T.submatrix e f).det :=
      determinantalDivisor_dvd r T (⟨e, he⟩, ⟨f, hf⟩)
    rw [hs, smith_minor T S e f] at hd
    have hsd := (mul_dvd_mul_iff_left hprod).1 hd
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    rcases hpz.dvd_or_dvd ((Int.natCast_dvd.2 hps).trans hsd) with h | h
    · exact hX h
    · exact hY h
  have hd0 := determinantalDivisor_nonneg r T
  rw [← abs_of_nonneg hd0, hs, abs_mul, Finset.abs_prod, Int.abs_eq_natAbs s, hs1, Nat.cast_one,
    mul_one]

theorem smith_form_identities {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) :
    r = rationalRank T ∧ determinantalDivisor (rationalRank T) T = ∏ i, |S.a i| ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, Real.log (imageCard (p ^ k) T) =
        ∑ i, max 0 ((k : ℝ) - ((S.a i).natAbs.factorization p : ℝ)) * Real.log p :=
  ⟨smith_rank T S, smith_determinantalDivisor T S, fun _ hp k => smith_log_imageCard T S hp k⟩

end P0030Integral
