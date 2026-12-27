module

public import P0026Inverse.Theorems
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace P0026Inverse

open Finset B0056 B0069
open scoped BigOperators

noncomputable section

def torsionSub (G : Type*) [AddCommGroup G] (k : ℕ) : AddSubgroup G where
  carrier := {x | k • x = 0}
  add_mem' := fun {a b} (ha : k • a = 0) (hb : k • b = 0) =>
    show k • (a + b) = 0 by rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := show k • (0 : G) = 0 from nsmul_zero k
  neg_mem' := fun {a} (ha : k • a = 0) => show k • (-a) = 0 by rw [smul_neg, ha, neg_zero]

theorem mem_torsionSub {G : Type*} [AddCommGroup G] {k : ℕ} {x : G} :
    x ∈ torsionSub G k ↔ k • x = 0 :=
  Iff.rfl

theorem zsmul_eq_zero_of_dvd {G : Type*} [AddCommGroup G] {k : ℕ} {x : G} (hx : k • x = 0)
    {z : ℤ} (hz : (k : ℤ) ∣ z) : z • x = 0 := by
  obtain ⟨c, rfl⟩ := hz
  rw [mul_comm, mul_smul, natCast_zsmul, hx, smul_zero]

theorem inverse_of_addEquiv {V W : Type} [AddCommGroup V] [Fintype V] [AddCommGroup W]
    [Fintype W] (e : V ≃+ W) (s d : ℕ) (B : ℝ → ℝ)
    (h : ∀ g : W → ℂ, (∀ w, ‖g w‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : W → UnitAddCircle, IsPolynomialOfDegreeAtMost d P ∧
        B η ≤ ‖𝔼 w, g w * (AddCircle.toCircle (-P w) : ℂ)‖) :
    ∀ g : V → ℂ, (∀ v, ‖g v‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
      ∃ P : V → UnitAddCircle, IsPolynomialOfDegreeAtMost d P ∧
        B η ≤ ‖𝔼 v, g v * (AddCircle.toCircle (-P v) : ℂ)‖ := by
  intro g hg η hη hηg
  have hn : gowersNorm s (fun w => g (e.symm w)) = gowersNorm s g := by
    rw [gowersNorm_eq, gowersNorm_eq, gowersAvg_comp_addEquiv e.symm s g]
  obtain ⟨P, hP, hB⟩ := h (fun w => g (e.symm w)) (fun w => hg _) η hη (by rw [hn]; exact hηg)
  refine ⟨fun v => P (e v), hP.comp_addMonoidHom e.toAddMonoidHom, hB.trans (le_of_eq ?_)⟩
  have h1 := expect_comp_addEquiv e (fun w => g (e.symm w) * (AddCircle.toCircle (-P w) : ℂ))
  simp only [AddEquiv.symm_apply_apply] at h1
  rw [← h1]

theorem exists_addEquiv_fin_zmod (p : ℕ) (hp : p.Prime) (V : Type) [AddCommGroup V] [Fintype V]
    (hV : ∀ v : V, p • v = 0) : ∃ r : ℕ, Nonempty (V ≃+ (Fin r → ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let inst : Module (ZMod p) V := AddCommMonoid.zmodModule hV
  have hfin : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hfree : Module.Free (ZMod p) V := @Module.Free.of_divisionRing (ZMod p) V _ _ inst
  exact ⟨_, ⟨(@Module.finBasis (ZMod p) V _ _ inst hfree _ hfin).equivFun.toAddEquiv⟩⟩

theorem exists_addEquiv_pi_torsionSub {n : ℕ} (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (G : Type) [AddCommGroup G]
    (hG : ∀ x : G, (∏ i, m i) • x = 0) : Nonempty ((∀ i, torsionSub G (m i)) ≃+ G) := by
  classical
  have hpair : Pairwise (Function.onFun IsCoprime fun i => ((m i : ℕ) : ℤ)) :=
    fun i j h => Nat.isCoprime_iff_coprime.2 (hcop h)
  have hb : ∀ i, ∃ e : ℤ, (m i : ℤ) ∣ e - 1 ∧ ∀ j, j ≠ i → (m j : ℤ) ∣ e := by
    intro i
    have hc : Nat.Coprime (m i) (∏ j ∈ univ.erase i, m j) :=
      Nat.Coprime.prod_right fun j hj => hcop (ne_of_mem_erase hj).symm
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
    refine ⟨v * ((∏ j ∈ univ.erase i, m j : ℕ) : ℤ), ⟨-u, by linear_combination huv⟩,
      fun j hji => ?_⟩
    exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem m (mem_erase.2 ⟨hji, mem_univ j⟩))) v
  choose e he1 he2 using hb
  have hmem : ∀ i (x : G), e i • x ∈ torsionSub G (m i) := by
    intro i x
    have hd : ((∏ j, m j : ℕ) : ℤ) ∣ (m i : ℤ) * e i := by
      rw [Nat.cast_prod]
      refine Fintype.prod_dvd_of_coprime hpair fun j => ?_
      by_cases hji : j = i
      · rw [hji]
        exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (he2 i j hji) _
    have h := zsmul_eq_zero_of_dvd (hG x) hd
    rw [mul_smul, natCast_zsmul] at h
    exact h
  have hsum : ∀ x : G, ∑ i, e i • x = x := by
    intro x
    have hd : ((∏ j, m j : ℕ) : ℤ) ∣ ∑ i, e i - 1 := by
      rw [Nat.cast_prod]
      refine Fintype.prod_dvd_of_coprime hpair fun j => ?_
      have hs : ∑ i, e i - 1 = (e j - 1) + ∑ i ∈ univ.erase j, e i := by
        rw [← Finset.add_sum_erase univ e (mem_univ j)]
        ring
      rw [hs]
      exact dvd_add (he1 j) (Finset.dvd_sum fun i hi => he2 i j (ne_of_mem_erase hi).symm)
    have h := zsmul_eq_zero_of_dvd (hG x) hd
    rwa [sub_smul, one_smul, sub_eq_zero, Finset.sum_smul] at h
  refine ⟨{ toFun := fun y => ∑ i, (y i : G)
            invFun := fun x i => ⟨e i • x, hmem i x⟩
            left_inv := fun y => ?_
            right_inv := fun x => hsum x
            map_add' := fun y z => Finset.sum_add_distrib (f := fun i => (y i : G))
              (g := fun i => (z i : G)) }⟩
  funext i
  apply Subtype.ext
  show e i • ∑ j, (y j : G) = y i
  rw [Finset.smul_sum, Finset.sum_eq_single i]
  · have h := zsmul_eq_zero_of_dvd (mem_torsionSub.1 (y i).2) (he1 i)
    rwa [sub_smul, one_smul, sub_eq_zero] at h
  · intro j _ hji
    exact zsmul_eq_zero_of_dvd (mem_torsionSub.1 (y j).2) (he2 i j hji)
  · intro h
    exact absurd (mem_univ i) h

theorem exists_primeFactors_fin (a : ℕ) (ha : Squarefree a) :
    ∃ (n : ℕ) (q : Fin n → ℕ), (∀ i, q i ∈ a.primeFactors) ∧ Function.Injective q ∧
      ∏ i, q i = a := by
  refine ⟨_, fun i => (a.primeFactors.equivFin.symm i : ℕ),
    fun i => (a.primeFactors.equivFin.symm i).2,
    fun i j h => a.primeFactors.equivFin.symm.injective (Subtype.ext h), ?_⟩
  rw [Fintype.prod_equiv a.primeFactors.equivFin.symm
    (fun i => (a.primeFactors.equivFin.symm i : ℕ)) (fun x : a.primeFactors => (x : ℕ))
    (fun _ => rfl), Finset.prod_coe_sort (s := a.primeFactors) (f := fun p => p),
    Nat.prod_primeFactors_of_squarefree ha]

theorem cor_squarefree (s : ℕ) (hs : 2 ≤ s) (a : ℕ) (ha : Squarefree a)
    (hfac : ∀ p ∈ a.primeFactors, ∀ [NeZero p], ∃ c D : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ D ∧
      ∀ (r : ℕ) (g : (Fin r → ZMod p) → ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 < η →
        η ≤ gowersNorm s g → ∃ P : (Fin r → ZMod p) → UnitAddCircle,
          IsPolynomialOfDegreeAtMost (s - 1) P ∧
            c * η ^ D ≤ ‖𝔼 x, g x * (AddCircle.toCircle (-P x) : ℂ)‖) :
    ∃ b C : ℝ, 0 < b ∧ 1 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, a • x = 0) → ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ →
        δ ≤ gowersNorm s f → ∃ P : G → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
          b * δ ^ C ≤ ‖𝔼 x, f x * (AddCircle.toCircle (-P x) : ℂ)‖ := by
  classical
  obtain ⟨n, q, hqmem, hqinj, hqprod⟩ := exists_primeFactors_fin a ha
  have hqp : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hqmem i)
  have hcop : Pairwise (fun i j => Nat.Coprime (q i) (q j)) :=
    fun i j h => (Nat.coprime_primes (hqp i) (hqp j)).2 fun h' => h (hqinj h')
  have hfac' : ∀ i, ∃ c D : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ D ∧
      ∀ (V : Type) [AddCommGroup V] [Fintype V], (∀ v : V, q i • v = 0) →
        ∀ g : V → ℂ, (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 < η → η ≤ gowersNorm s g →
          ∃ P : V → UnitAddCircle, IsPolynomialOfDegreeAtMost (s - 1) P ∧
            c * η ^ D ≤ ‖𝔼 x, g x * (AddCircle.toCircle (-P x) : ℂ)‖ := by
    intro i
    have : NeZero (q i) := ⟨(hqp i).ne_zero⟩
    obtain ⟨c, D, hc0, hc1, hD, h⟩ := hfac (q i) (hqmem i)
    refine ⟨c, D, hc0, hc1, hD, fun V _ _ hV => ?_⟩
    obtain ⟨r, ⟨e⟩⟩ := exists_addEquiv_fin_zmod (q i) (hqp i) V hV
    exact inverse_of_addEquiv e s (s - 1) (fun η => c * η ^ D) (h r)
  choose c D hc0 hc1 hD hinv using hfac'
  have hle := (Finset.le_fold_min _).1 (le_refl (univ.fold min (1 : ℝ) c))
  have hpos : 0 < univ.fold min (1 : ℝ) c := (Finset.lt_fold_min _).2 ⟨one_pos, fun i _ => hc0 i⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((((∏ i, 2 ^ (s + 1) *
      min (40 * q i + 45) (240 * (1 + Nat.log 2 (q i))) ^ (s - 2) : ℕ) : ℝ) *
        ∏ i, 2 * D i + 1) ^ (2 ^ s - 1 : ℕ)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ ∏ i, 2 * D i := Finset.prod_nonneg fun i _ => by linarith [hD i]
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact one_le_pow₀ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hB0))
  have h2s : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨univ.fold min 1 c ^ T, ((2 ^ s : ℕ) : ℝ) * T, Real.rpow_pos_of_pos hpos T,
    one_le_mul_of_one_le_of_one_le h2s hT1, ?_⟩
  intro G _ _ hG f hf δ hδ hδf
  obtain ⟨Φ⟩ := exists_addEquiv_pi_torsionSub q hcop G (by rw [hqprod]; exact hG)
  have : ∀ i, Fintype (torsionSub G (q i)) := fun i => Fintype.ofFinite _
  have htors : ∀ i, ∀ v : torsionSub G (q i), q i • v = 0 :=
    fun i v => Subtype.ext (mem_torsionSub.1 v.2)
  refine inverse_of_addEquiv Φ.symm s (s - 1)
    (fun δ => univ.fold min 1 c ^ T * δ ^ (((2 ^ s : ℕ) : ℝ) * T)) ?_ f hf δ hδ hδf
  intro g hg η hη hηg
  obtain ⟨Q, -, hQs, hb⟩ := thm_inverse n s hs q (fun i => (hqp i).pos) hcop
    (fun i => torsionSub G (q i)) htors (univ.fold min 1 c) D hpos hle.1 hD
    (fun i g' hg' η' hη' hηg' => by
      obtain ⟨P, hP, h⟩ := hinv i (torsionSub G (q i)) (htors i) g' hg' η' hη' hηg'
      exact ⟨P, hP, (mul_le_mul_of_nonneg_right (hle.2 i (mem_univ i))
        (Real.rpow_nonneg hη'.le _)).trans h⟩) g hg η hη hηg
  rw [← hT] at hb
  refine ⟨fun x => ∑ i, Q i (x i), hQs, ?_⟩
  show univ.fold min 1 c ^ T * η ^ (((2 ^ s : ℕ) : ℝ) * T) ≤ _
  rw [Real.rpow_natCast_mul hη.le, ← Real.mul_rpow hpos.le (by positivity)]
  exact hb

end

end P0026Inverse
