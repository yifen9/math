module

public import P0030Integral.Arithmetic

@[expose] public section

namespace P0030Integral

open Matrix B0091 Module

universe u v w

noncomputable def modLoss {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (c : ℝ)
    (q : ℕ) : ℝ :=
  (∑ x, Real.log (imageCard q (F x))) / (c * (Fintype.card G : ℝ)) -
    (∑ x, ∑ y, Real.log (imageCard q (F (x * y) - F x - F y))) / (Fintype.card G : ℝ) ^ 2

theorem card_range_intCast_mul_eq {q : ℕ} (hq : q ≠ 0) (a : ℤ) :
    Nat.card (Set.range fun x : ZMod q => (a : ZMod q) * x) = q / q.gcd a.natAbs := by
  have hset : (Set.range fun x : ZMod q => (a : ZMod q) * x) =
      ((AddSubgroup.zmultiples (a : ZMod q) : AddSubgroup (ZMod q)) : Set (ZMod q)) := by
    ext y
    rw [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨j, by rw [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ZMod q), by rw [zsmul_eq_mul, mul_comm]⟩
  have h1 : Nat.card (Set.range fun x : ZMod q => (a : ZMod q) * x) =
      addOrderOf (a : ZMod q) := by
    rw [hset]
    exact Nat.card_zmultiples _
  have h2 : addOrderOf (a : ZMod q) = addOrderOf ((a.natAbs : ℕ) : ZMod q) := by
    rcases Int.natAbs_eq a with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, addOrderOf_neg]
  rw [h1, h2, ZMod.addOrderOf_coe _ hq]

theorem exists_smith {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m n ℤ) :
    ∃ r : ℕ, Nonempty (Basis.SmithNormalForm (LinearMap.range T.mulVecLin) m r) :=
  ⟨_, ⟨(Submodule.smithNormalForm (Pi.basisFun ℤ m) (LinearMap.range T.mulVecLin)).2⟩⟩

theorem imageCard_eq_prod_div {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ι : Type*} {r : ℕ} (T : Matrix m n ℤ)
    (S : Basis.SmithNormalForm (LinearMap.range T.mulVecLin) ι r) {q : ℕ} (hq : q ≠ 0) :
    imageCard q T = ∏ i, q / q.gcd (S.a i).natAbs := by
  rw [imageCard_smith T S q]
  exact Finset.prod_congr rfl fun i _ => card_range_intCast_mul_eq hq (S.a i)

theorem imageCard_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m n ℤ) {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) :
    imageCard (q₁ * q₂) T = imageCard q₁ T * imageCard q₂ T := by
  obtain ⟨r, ⟨S⟩⟩ := exists_smith T
  rw [imageCard_eq_prod_div T S (mul_ne_zero h₁ h₂), imageCard_eq_prod_div T S h₁,
    imageCard_eq_prod_div T S h₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ h, Nat.gcd_comm q₁, Nat.gcd_comm q₂,
    Nat.div_mul_div_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)]

theorem imageCard_pos {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m n ℤ) {q : ℕ} (hq : q ≠ 0) : 0 < imageCard q T := by
  obtain ⟨r, ⟨S⟩⟩ := exists_smith T
  rw [imageCard_eq_prod_div T S hq]
  exact Finset.prod_pos fun i _ => Nat.div_pos (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hq))
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq))

theorem imageCard_mod_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (T : Matrix m n ℤ) : imageCard 1 T = 1 := by
  obtain ⟨r, ⟨S⟩⟩ := exists_smith T
  rw [imageCard_eq_prod_div T S one_ne_zero]
  simp

theorem log_imageCard_of_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (T : Matrix m n ℤ) {p : ℕ} (hp : p.Prime) {e : ℕ}
    (he : (determinantalDivisor (rationalRank T) T).natAbs.factorization p ≤ e) :
    Real.log (imageCard (p ^ e) T) = ((e : ℝ) * rationalRank T -
      (determinantalDivisor (rationalRank T) T).natAbs.factorization p) * Real.log p := by
  obtain ⟨r, ⟨S⟩⟩ := exists_smith T
  obtain ⟨h1, h2⟩ := smith_defect_eq T S hp e
  have hmin : ∀ i, min (e : ℝ) ((S.a i).natAbs.factorization p : ℝ) =
      ((S.a i).natAbs.factorization p : ℝ) := by
    intro i
    apply min_eq_right
    have : (S.a i).natAbs.factorization p ≤ e :=
      calc (S.a i).natAbs.factorization p ≤ ∑ j, (S.a j).natAbs.factorization p :=
            Finset.single_le_sum (f := fun j => (S.a j).natAbs.factorization p)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = (determinantalDivisor (rationalRank T) T).natAbs.factorization p := h2.symm
        _ ≤ e := he
    exact_mod_cast this
  simp only [hmin] at h1
  rw [← Finset.sum_mul] at h1
  rw [h2, Nat.cast_sum]
  linarith

theorem modLoss_mul {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (c : ℝ)
    {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) :
    modLoss F c (q₁ * q₂) = modLoss F c q₁ + modLoss F c q₂ := by
  have hl : ∀ T : Matrix m n ℤ, Real.log (imageCard (q₁ * q₂) T) =
      Real.log (imageCard q₁ T) + Real.log (imageCard q₂ T) := fun T => by
    rw [imageCard_mul T h h₁ h₂, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (imageCard_pos T h₁).ne')
        (by exact_mod_cast (imageCard_pos T h₂).ne')]
  unfold modLoss
  simp only [hl, Finset.sum_add_distrib]
  ring

theorem modLoss_one {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (c : ℝ) :
    modLoss F c 1 = 0 := by
  simp [modLoss, imageCard_mod_one]

theorem modLoss_prod {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (c : ℝ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ → ℕ) :
    modLoss F c (∏ p ∈ s, p ^ k p) = ∑ p ∈ s, modLoss F c (p ^ k p) := by
  induction s using Finset.induction_on with
  | empty => simp [modLoss_one]
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ k a) (∏ p ∈ s, p ^ k p) :=
      Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _
        ((Nat.coprime_primes hpa (hs' p hp)).2 fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      modLoss_mul F c hcop (pow_ne_zero _ hpa.ne_zero)
        (Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs' p hp).ne_zero), ih hs']

theorem modLoss_factorization {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (c : ℝ)
    {q : ℕ} (hq : q ≠ 0) :
    modLoss F c q = ∑ p ∈ q.primeFactors, modLoss F c (p ^ q.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq]
  rw [Finsupp.prod, Nat.support_factorization]
  exact modLoss_prod F c q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    q.factorization

theorem sum_affine {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (e L : ℝ) :
    ∑ i ∈ s, (e * a i - b i) * L = (e * ∑ i ∈ s, a i - ∑ i ∈ s, b i) * L := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]

theorem sum_affine_two {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a b : ι → κ → ℝ)
    (e L : ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (e * a i j - b i j) * L =
      (e * ∑ i ∈ s, ∑ j ∈ t, a i j - ∑ i ∈ s, ∑ j ∈ t, b i j) * L := by
  rw [Finset.sum_congr rfl fun i _ => sum_affine t (a i) (b i) e L, sum_affine]

theorem modLoss_le {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c : ℝ}
    (hc : 0 < c)
    (hrank : (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      c * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ))
    {p : ℕ} (hp : p.Prime) {V : ℕ}
    (hF : ∀ x, (determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization p ≤ V)
    (hD : ∀ x y, (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)).natAbs.factorization p ≤ V) {e : ℕ} (he : V ≤ e) :
    modLoss F c (p ^ e) ≤ modLoss F c (p ^ V) := by
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hL : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have key : ∀ e' : ℕ, V ≤ e' → modLoss F c (p ^ e') =
      ((e' : ℝ) * ∑ x, (rationalRank (F x) : ℝ) - ∑ x,
        ((determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization p : ℝ)) *
          Real.log p / (c * (Fintype.card G : ℝ)) -
      ((e' : ℝ) * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ) -
        ∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
          (F (x * y) - F x - F y)).natAbs.factorization p : ℝ)) * Real.log p /
        (Fintype.card G : ℝ) ^ 2 := by
    intro e' he'
    unfold modLoss
    rw [Finset.sum_congr rfl fun x _ => log_imageCard_of_le (F x) hp ((hF x).trans he'),
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        log_imageCard_of_le (F (x * y) - F x - F y) hp ((hD x y).trans he'),
      sum_affine, sum_affine_two]
  have hκ : (∑ x, (rationalRank (F x) : ℝ)) / (c * (Fintype.card G : ℝ)) ≤
      (∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)) / (Fintype.card G : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hc hg) (pow_pos hg 2)]
    have := mul_le_mul_of_nonneg_left hrank hg.le
    nlinarith
  rw [key e he, key V le_rfl]
  have hev : (0 : ℝ) ≤ (e : ℝ) - V := by
    have : (V : ℝ) ≤ e := by exact_mod_cast he
    linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hev hL) (sub_nonpos.2 hκ)
  have hid : ∀ A B WA WB : ℝ, ((e : ℝ) * A - WA) * Real.log p / (c * (Fintype.card G : ℝ)) -
      ((e : ℝ) * B - WB) * Real.log p / (Fintype.card G : ℝ) ^ 2 -
      ((((V : ℕ) : ℝ) * A - WA) * Real.log p / (c * (Fintype.card G : ℝ)) -
      (((V : ℕ) : ℝ) * B - WB) * Real.log p / (Fintype.card G : ℝ) ^ 2) =
      ((e : ℝ) - V) * Real.log p *
        (A / (c * (Fintype.card G : ℝ)) - B / (Fintype.card G : ℝ) ^ 2) := by
    intro A B WA WB
    ring
  linarith [hid (∑ x, (rationalRank (F x) : ℝ))
    (∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ))
    (∑ x, ((determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization p : ℝ))
    (∑ x, ∑ y, ((determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)).natAbs.factorization p : ℝ))]

theorem modLoss_sup {G : Type u} [Group G] [Fintype G] {m : Type v} {n : Type w}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) {c : ℝ}
    (hc : 0 < c)
    (hrank : (Fintype.card G : ℝ) * ∑ x, (rationalRank (F x) : ℝ) ≤
      c * ∑ x, ∑ y, (rationalRank (F (x * y) - F x - F y) : ℝ)) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ ∃ k : ℕ → ℕ,
      (∀ p, p.Prime → p ∉ P → ∀ e, max 0 (modLoss F c (p ^ e)) = 0) ∧
      (∀ p, p.Prime → ∀ e, max 0 (modLoss F c (p ^ e)) ≤ max 0 (modLoss F c (p ^ k p))) ∧
      modLoss F c (∏ p ∈ P, p ^ k p) = ∑ p ∈ P, max 0 (modLoss F c (p ^ k p)) ∧
      ∀ q, q ≠ 0 → modLoss F c q ≤ modLoss F c (∏ p ∈ P, p ^ k p) := by
  set N : ℕ := (∏ x, (determinantalDivisor (rationalRank (F x)) (F x)).natAbs) *
    ∏ x, ∏ y, (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
      (F (x * y) - F x - F y)).natAbs
  have hN : N ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ => ?_)
    · exact Int.natAbs_ne_zero.2 (determinantalDivisor_ne_zero _)
    · exact Int.natAbs_ne_zero.2 (determinantalDivisor_ne_zero _)
  have hvF : ∀ p, p.Prime → ∀ x,
      (determinantalDivisor (rationalRank (F x)) (F x)).natAbs.factorization p ≤
        N.factorization p := fun p hp x =>
    (hp.pow_dvd_iff_le_factorization hN).1 ((Nat.ordProj_dvd _ p).trans
      (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _))
  have hvD : ∀ p, p.Prime → ∀ x y,
      (determinantalDivisor (rationalRank (F (x * y) - F x - F y))
        (F (x * y) - F x - F y)).natAbs.factorization p ≤ N.factorization p :=
    fun p hp x y => (hp.pow_dvd_iff_le_factorization hN).1 ((Nat.ordProj_dvd _ p).trans
      (Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y' =>
        (determinantalDivisor (rationalRank (F (x * y') - F x - F y'))
          (F (x * y') - F x - F y')).natAbs) (Finset.mem_univ y)).trans
        (Finset.dvd_prod_of_mem (fun x' => ∏ y', (determinantalDivisor
          (rationalRank (F (x' * y') - F x' - F y')) (F (x' * y') - F x' - F y')).natAbs)
          (Finset.mem_univ x))) _))
  have hle : ∀ p, p.Prime → ∀ e, N.factorization p ≤ e →
      modLoss F c (p ^ e) ≤ modLoss F c (p ^ N.factorization p) := fun p hp e he =>
    modLoss_le F hc hrank hp (hvF p hp) (hvD p hp) he
  have hex : ∀ p : ℕ, ∃ k : ℕ, p.Prime → ∀ e, modLoss F c (p ^ e) ≤ modLoss F c (p ^ k) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨k, -, hmax⟩ := Finset.exists_max_image (Finset.range (N.factorization p + 1))
        (fun e => modLoss F c (p ^ e)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      refine ⟨k, fun _ e => ?_⟩
      by_cases he : e ≤ N.factorization p
      · exact hmax e (Finset.mem_range.2 (Nat.lt_succ_of_le he))
      · exact (hle p hp e (by omega)).trans
          (hmax _ (Finset.mem_range.2 (Nat.lt_succ_self _)))
    · exact ⟨0, fun h => absurd h hp⟩
  choose k hk using hex
  have hk0 : ∀ p, p.Prime → 0 ≤ modLoss F c (p ^ k p) := fun p hp => by
    have := hk p hp 0
    rwa [pow_zero, modLoss_one] at this
  have hP0 : ∀ p, p.Prime → p ∉ N.primeFactors → N.factorization p = 0 := fun p hp hP =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hP (Nat.mem_primeFactors.2 ⟨hp, hd, hN⟩)
  have hout : ∀ p, p.Prime → p ∉ N.primeFactors → ∀ e, modLoss F c (p ^ e) ≤ 0 :=
    fun p hp hP e => by
      have h1 := hle p hp e (by rw [hP0 p hp hP]; exact Nat.zero_le e)
      rwa [hP0 p hp hP, pow_zero, modLoss_one] at h1
  have hPp : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine ⟨N.primeFactors, hPp, k, fun p hp hP e => max_eq_left (hout p hp hP e),
    fun p hp e => max_le_max le_rfl (hk p hp e), ?_, fun q hq => ?_⟩
  · rw [modLoss_prod F c _ hPp k]
    exact Finset.sum_congr rfl fun p hp => (max_eq_right (hk0 p (hPp p hp))).symm
  · rw [modLoss_factorization F c hq, modLoss_prod F c _ hPp k]
    have hU : ∀ p ∈ q.primeFactors ∪ N.primeFactors, p.Prime := fun p hp => by
      rcases Finset.mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    calc ∑ p ∈ q.primeFactors, modLoss F c (p ^ q.factorization p)
        ≤ ∑ p ∈ q.primeFactors, modLoss F c (p ^ k p) :=
          Finset.sum_le_sum fun p hp => hk p (Nat.prime_of_mem_primeFactors hp) _
      _ ≤ ∑ p ∈ q.primeFactors ∪ N.primeFactors, modLoss F c (p ^ k p) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun p hp _ => hk0 p (hU p hp)
      _ = ∑ p ∈ N.primeFactors, modLoss F c (p ^ k p) :=
          (Finset.sum_subset Finset.subset_union_right fun p hp hpN =>
            le_antisymm (hout p (hU p hp) hpN _) (hk0 p (hU p hp))).symm

end P0030Integral
