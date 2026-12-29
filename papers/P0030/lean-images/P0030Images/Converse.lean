module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements
open scoped Matrix

universe u v w w'

theorem mulVec_blocks {S : Type*} [CommRing S] {ι m n : Type*} [Fintype ι] [Fintype n]
    (D : ι → Matrix m n S) (v : ι × n → S) :
    (Matrix.of fun i q => D q.1 i q.2 : Matrix m (ι × n) S) *ᵥ v =
      ∑ p, D p *ᵥ fun j => v (p, j) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_apply]

theorem logImage_blocks_le {S : Type*} [CommRing S] [Finite S] {ι m n : Type*} [Fintype ι]
    [Fintype m] [Fintype n] (D : ι → Matrix m n S) :
    logImage (Matrix.of fun i q => D q.1 i q.2 : Matrix m (ι × n) S) ≤ ∑ p, logImage (D p) := by
  classical
  set M : Matrix m (ι × n) S := Matrix.of fun i q => D q.1 i q.2
  let g : (∀ p, Set.range (D p).mulVec) → m → S := fun y => ∑ p, (y p : m → S)
  have hsub : Set.range M.mulVec ⊆ Set.range g := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun p => ⟨D p *ᵥ fun j => v (p, j), _, rfl⟩, ?_⟩
    exact (mulVec_blocks D v).symm
  have hc : Nat.card (Set.range M.mulVec) ≤ ∏ p, Nat.card (Set.range (D p).mulVec) :=
    calc Nat.card (Set.range M.mulVec) ≤ Nat.card (Set.range g) :=
          Nat.card_mono (Set.toFinite _) hsub
      _ ≤ Nat.card (∀ p, Set.range (D p).mulVec) := Finite.card_range_le g
      _ = ∏ p, Nat.card (Set.range (D p).mulVec) := Nat.card_pi
  have hpos : ∀ p ∈ (univ : Finset ι), ((Nat.card (Set.range (D p).mulVec) : ℕ) : ℝ) ≠ 0 :=
    fun p _ => by exact_mod_cast (natCard_range_pos (D p)).ne'
  simp only [logImage_eq]
  calc Real.log (Nat.card (Set.range M.mulVec)) ≤
        Real.log (∏ p, ((Nat.card (Set.range (D p).mulVec) : ℕ) : ℝ)) :=
        Real.log_le_log (by exact_mod_cast natCard_range_pos M) (by exact_mod_cast hc)
    _ = ∑ p, Real.log (Nat.card (Set.range (D p).mulVec)) := Real.log_prod hpos

theorem mulVec_mem_range_blocks {S : Type*} [CommRing S] {ι m n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] (D : ι → Matrix m n S) (p : ι) (v : n → S) :
    D p *ᵥ v ∈
      LinearMap.range (Matrix.of fun i q => D q.1 i q.2 : Matrix m (ι × n) S).mulVecLin := by
  refine LinearMap.mem_range.mpr ⟨fun q => if q.1 = p then v q.2 else 0, ?_⟩
  rw [Matrix.mulVecLin_apply, mulVec_blocks, Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    have e : ∀ j, (if b = p then v j else (0 : S)) = 0 := fun j => ite_eq_right hb
    simp only [e]
    exact Matrix.mulVec_zero _
  · intro h
    exact absurd (mem_univ p) h

theorem logImage_le_sum_of_unit_abelianization {G : Type u} [Group G] [Fintype G] {S : Type v}
    [CommRing S] [Finite S] (hG : IsUnit (Nat.card (Group.Abelianization G) : S)) {m : Type w}
    {n : Type w'} [Fintype m] [Fintype n] (F : G → Matrix m n S) (x : G) :
    logImage (F x) ≤ ∑ a, ∑ b, logImage (F (a * b) - F a - F b) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix m ((G × G) × n) S,
      M = Matrix.of fun i q => (F (q.1.1 * q.1.2) - F q.1.1 - F q.1.2) i q.2 := ⟨_, rfl⟩
  have hDU : ∀ a b v, (F (a * b) - F a - F b) *ᵥ v ∈ LinearMap.range M.mulVecLin := by
    intro a b v
    rw [hM]
    exact mulVec_mem_range_blocks (fun p : G × G => F (p.1 * p.2) - F p.1 - F p.2) (a, b) v
  have hMle : logImage M ≤ ∑ a, ∑ b, logImage (F (a * b) - F a - F b) := by
    rw [hM]
    refine (logImage_blocks_le (fun p : G × G => F (p.1 * p.2) - F p.1 - F p.2)).trans
      (le_of_eq ?_)
    exact Fintype.sum_prod_type _
  set U : Submodule S (m → S) := LinearMap.range M.mulVecLin
  let φ : G → ((n → S) →ₗ[S] ((m → S) ⧸ U)) := fun y => U.mkQ ∘ₗ (F y).mulVecLin
  have hφ : ∀ a b, φ (a * b) = φ a + φ b := by
    intro a b
    refine LinearMap.ext fun v => ?_
    simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Matrix.mulVecLin_apply]
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    have h := hDU a b v
    rwa [Matrix.sub_mulVec, Matrix.sub_mulVec, sub_sub] at h
  have hφ1 : φ 1 = 0 := by
    have h := hφ 1 1
    rw [one_mul] at h
    simpa using h
  let ψ : G →* Multiplicative ((n → S) →ₗ[S] ((m → S) ⧸ U)) :=
    { toFun := fun y => Multiplicative.ofAdd (φ y)
      map_one' := by
        show Multiplicative.ofAdd (φ 1) = 1
        rw [hφ1, ofAdd_zero]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (φ (a * b)) = Multiplicative.ofAdd (φ a) *
          Multiplicative.ofAdd (φ b)
        rw [hφ, ofAdd_add] }
  have hψ : ∀ y, ψ y = Multiplicative.ofAdd (φ y) := fun _ => rfl
  have h2 := congrArg (Group.Abelianization.lift ψ)
    (pow_card_eq_one' (x := Group.Abelianization.of x))
  rw [map_pow, Group.Abelianization.lift_apply_of, map_one, hψ] at h2
  have h3 : Nat.card (Group.Abelianization G) • φ x = 0 := by
    rw [← toAdd_ofAdd (Nat.card (Group.Abelianization G) • φ x), ofAdd_nsmul, h2, toAdd_one]
  rw [← Nat.cast_smul_eq_nsmul S] at h3
  have h4 : φ x = 0 := hG.smul_eq_zero.mp h3
  have hsub : Set.range (F x).mulVec ⊆ Set.range M.mulVec := by
    rintro _ ⟨v, rfl⟩
    have h5 : (Submodule.Quotient.mk (F x *ᵥ v) : (m → S) ⧸ U) = 0 := LinearMap.congr_fun h4 v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero U).mp h5)
    exact ⟨w, hw⟩
  have hc : Nat.card (Set.range (F x).mulVec) ≤ Nat.card (Set.range M.mulVec) :=
    Nat.card_mono (Set.toFinite _) hsub
  calc logImage (F x) ≤ logImage M := by
        rw [logImage_eq, logImage_eq]
        exact Real.log_le_log (by exact_mod_cast natCard_range_pos _) (by exact_mod_cast hc)
    _ ≤ _ := hMle

theorem mean_le_sq_of_unit_abelianization {G : Type u} [Group G] [Fintype G] {S : Type v}
    [CommRing S] [Finite S] (hG : IsUnit (Nat.card (Group.Abelianization G) : S)) {m : Type w}
    {n : Type w'} [Fintype m] [Fintype n] (F : G → Matrix m n S) :
    (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
      (Fintype.card G : ℝ) ^ 2 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) := by
  calc (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
        (Fintype.card G : ℝ) * ∑ _x : G, ∑ a, ∑ b, logImage (F (a * b) - F a - F b) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun x _ => logImage_le_sum_of_unit_abelianization hG F x)
          (Nat.cast_nonneg _)
    _ = (Fintype.card G : ℝ) ^ 2 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end P0030Images
