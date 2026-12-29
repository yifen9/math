module

public import P0036Cayley.Theorems

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

theorem certificateFieldSize_two : certificateFieldSize 2 = 64 := by
  have h : Nat.clog 2 5 = 3 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))
  rw [certificateFieldSize, h]
  norm_num

theorem certificateFieldSize_three : certificateFieldSize 3 = 81 := by
  have h : Nat.clog 3 5 = 2 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num))
  rw [certificateFieldSize, h]
  norm_num

theorem certificateFieldSize_of_five_le {p : ℕ} (hp : 5 ≤ p) : certificateFieldSize p = p ^ 2 := by
  rw [certificateFieldSize, Nat.clog_eq_one (by norm_num) hp, pow_one]

theorem cor_distortion_two (M : ℕ) (hM : 2 ^ 74 ≤ M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          Real.log M / (6 * Real.pi * 4097 * Real.log 64) ≤ L := by
  have hM' : 4 * certificateFieldSize 2 ^ 12 ≤ M := by
    rw [certificateFieldSize_two]
    calc 4 * 64 ^ 12 = 2 ^ 74 := by norm_num
      _ ≤ M := hM
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, X, i1, i2, x, _, hcat, hdim, hfin, hinj, hd⟩ :=
    thm_distortion.{u} 2 Nat.prime_two M hM'
  have h64 : ((certificateFieldSize 2 : ℕ) : ℝ) = 64 := by
    rw [certificateFieldSize_two]
    norm_num
  refine ⟨X, i1, i2, x, hcat, hdim, hfin, hinj, fun d hdm L hL => ?_⟩
  calc Real.log M / (6 * Real.pi * 4097 * Real.log 64) =
      Real.log M / (6 * Real.pi * (((certificateFieldSize 2 : ℕ) : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize 2)) := by
        rw [h64]
        norm_num
    _ ≤ L := hd d hdm L hL

theorem cor_prior_distortion : B0082.Statements.DistortionLowerBound.{u} := by
  have hpos : 0 < 6 * Real.pi * 4097 * Real.log 64 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num))
      (Real.log_pos (by norm_num))
  refine ⟨1 / (6 * Real.pi * 4097 * Real.log 64), one_div_pos.2 hpos, 2 ^ 74, fun M hM => ?_⟩
  obtain ⟨X, i1, i2, x, h1, h2, h3, h4, h5⟩ := cor_distortion_two.{u} M hM
  refine ⟨X, i1, i2, x, h1, h2, h3, h4, fun d hd L hL => ?_⟩
  calc 1 / (6 * Real.pi * 4097 * Real.log 64) * Real.log M =
      Real.log M / (6 * Real.pi * 4097 * Real.log 64) := by ring
    _ ≤ L := h5 d hd L hL

theorem cor_prior_separation : B0082.Statements.LogarithmicCertificateSeparation.{u} := by
  intro p hp
  have := Fact.mk hp
  let : Fintype (GaloisField p (2 * Nat.clog p 5)) := Fintype.ofFinite _
  refine ⟨2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) * (3 + 4 * Real.log (certificateFieldSize p)),
    fun j => (thm_separation.{u} p j).choose, fun j => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (thm_separation.{u} p j).choose_spec
  exact ⟨h1, h2, h3, h4, h5, h6,
    ⟨GaloisField p (2 * Nat.clog p 5), inferInstance, inferInstance, inferInstance, h7⟩, h8, h9⟩

theorem one_le_of_two_sided {X : Type*} [MetricSpace X] {M : ℕ} (hM : 2 ≤ M)
    {x : Fin M → X} (hx : Function.Injective x) (d : Fin M → Fin M → ℝ) (L : ℝ)
    (h : ∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) : 1 ≤ L := by
  have h01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨h1, h2⟩ := h _ _ h01
  have hpos : 0 < dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) := dist_pos.2 (hx.ne h01)
  by_contra hL
  have := mul_lt_mul_of_pos_right (not_le.mp hL) hpos
  linarith

end P0036Cayley
