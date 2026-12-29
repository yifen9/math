module

public import P0033.Domain

public section

namespace P0033

open B0103 Finset

theorem example_layerWeight (v : ℕ) :
    layerWeight 2 ![2] ![1] v = if 2 ≤ v then 1 else 0 := by
  simp [layerWeight]

theorem example_rootDegree :
    rootDegree 2 ![2] ![1] 1 = 1 ∧ rootDegree 2 ![2] ![1] 2 = 1 ∧
      rootDegree 2 ![2] ![1] 3 = 2 := by
  simp only [rootDegree, example_layerWeight]
  decide

theorem example_binomialMap_apply (x : CyclicProduct 2 ![2]) :
    binomialMap 2 ![2] ![1] x = (((x 0).val : ℝ) / 2 : ℝ) := by
  simp [binomialMap]

theorem example_mem : (![1] : Fin 1 → ℕ) ∈ binomialIndices 2 ![2] := by
  rw [mem_binomialIndices]
  decide

theorem cor_example_degrees :
    IsLeast {k : ℕ | ∃ Q : CyclicProduct 2 ![2] → UnitAddCircle, HasDegreeAtMost k Q ∧
        2 ^ (1 - 1) • Q = binomialMap 2 ![2] ![1]} 1 ∧
      IsLeast {k : ℕ | ∃ Q : CyclicProduct 2 ![2] → UnitAddCircle, HasDegreeAtMost k Q ∧
        2 ^ (2 - 1) • Q = binomialMap 2 ![2] ![1]} 1 ∧
      IsLeast {k : ℕ | ∃ Q : CyclicProduct 2 ![2] → UnitAddCircle, HasDegreeAtMost k Q ∧
        2 ^ (3 - 1) • Q = binomialMap 2 ![2] ![1]} 2 := by
  have he : ∀ i, 1 ≤ (![2] : Fin 1 → ℕ) i := by decide
  have hmono : Monotone (![2] : Fin 1 → ℕ) := fun i j _ =>
    le_of_eq (congrArg _ (Subsingleton.elim i j))
  obtain ⟨h1, h2, h3⟩ := example_rootDegree
  refine ⟨?_, ?_, ?_⟩
  · have h := cor_singleRoot Nat.prime_two he hmono example_mem (R := 1) le_rfl
    rwa [h1] at h
  · have h := cor_singleRoot Nat.prime_two he hmono example_mem (R := 2) (by norm_num)
    rwa [h2] at h
  · have h := cor_singleRoot Nat.prime_two he hmono example_mem (R := 3) (by norm_num)
    rwa [h3] at h

theorem cor_example_fourthRoot :
    ∃ Q : CyclicProduct 2 ![2] → UnitAddCircle, HasDegreeAtMost 2 Q ∧
      4 • Q = binomialMap 2 ![2] ![1] := by
  obtain ⟨Q, hQ, hQe⟩ := cor_example_degrees.2.2.1
  exact ⟨Q, hQ, hQe⟩

theorem example_half_ne_zero : (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  have h2 : (2 * m : ℝ) = 1 := by
    rw [hm]
    norm_num
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

theorem cor_example_noChain :
    ¬ ∃ Q₁ Q₂ Q₃ : CyclicProduct 2 ![2] → UnitAddCircle,
      Q₁ = binomialMap 2 ![2] ![1] ∧ 2 • Q₂ = Q₁ ∧ 2 • Q₃ = Q₂ ∧
        HasDegreeAtMost 1 Q₁ ∧ HasDegreeAtMost 1 Q₂ ∧ HasDegreeAtMost 2 Q₃ := by
  rintro ⟨Q₁, Q₂, Q₃, h1, h21, h32, -, hd2, hd3⟩
  obtain ⟨g, hg⟩ : ∃ g : CyclicProduct 2 ![2], g = fun _ => 1 := ⟨_, rfl⟩
  have hg4 : g + g + g + g = 0 := by
    rw [hg]
    funext i
    fin_cases i
    decide
  have hb0 : binomialMap 2 ![2] ![1] 0 = 0 := binomialMap_zero_point Nat.prime_two (by decide)
  have hprod : ∏ i : Fin 1, (g i).val.choose ((![1] : Fin 1 → ℕ) i) = 1 := by
    rw [hg]
    decide
  have hbg : binomialMap 2 ![2] ![1] g = (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) := by
    unfold binomialMap
    rw [hprod]
    norm_num
  have hQ4 : (4 : ℕ) • Q₃ = binomialMap 2 ![2] ![1] := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_smul, h32, h21, h1]
  have e0 := hd3 (fun _ => g) 0
  have e1 := hd3 (fun _ => g) g
  have f0 := hd2 (fun _ => g) 0
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, fwdDiff,
    zero_add] at e0 e1 f0
  rw [hg4] at e1
  rw [← h32] at f0
  simp only [Pi.smul_apply] at f0
  have hE0 : Q₃ (g + g + g) - 3 • Q₃ (g + g) + 3 • Q₃ g - Q₃ 0 = 0 := by
    rw [← e0]
    abel
  have hE1 : Q₃ 0 - 3 • Q₃ (g + g + g) + 3 • Q₃ (g + g) - Q₃ g = 0 := by
    rw [← e1]
    abel
  have hF0 : 2 • Q₃ (g + g) - 4 • Q₃ g + 2 • Q₃ 0 = 0 := by
    rw [← f0]
    abel
  have hkey : 4 • Q₃ g - 4 • Q₃ 0 = 0 := by
    have h : 4 • Q₃ g - 4 • Q₃ 0 =
        (-3 : ℤ) • (Q₃ (g + g + g) - 3 • Q₃ (g + g) + 3 • Q₃ g - Q₃ 0) +
          (-1 : ℤ) • (Q₃ 0 - 3 • Q₃ (g + g + g) + 3 • Q₃ (g + g) - Q₃ g) +
          (-3 : ℤ) • (2 • Q₃ (g + g) - 4 • Q₃ g + 2 • Q₃ 0) := by
      abel
    rw [h, hE0, hE1, hF0]
    simp
  have h4g := congrFun hQ4 g
  have h40 := congrFun hQ4 0
  rw [Pi.smul_apply, hbg] at h4g
  rw [Pi.smul_apply, hb0] at h40
  rw [h4g, h40, sub_zero] at hkey
  exact example_half_ne_zero hkey

noncomputable def exampleCubeRoot (x : CyclicProduct 2 ![2]) : UnitAddCircle :=
  ((((x 0).val : ℝ) / 8 + (((x 0).val.choose 2 : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle)

theorem exampleSquare_shift (m t : ℕ) :
    ((((m + 4 * t : ℕ) : ℝ) ^ 2 / 8 : ℝ) : UnitAddCircle) =
      ((((m : ℝ) ^ 2 / 8 : ℝ)) : UnitAddCircle) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨((m * t + 2 * t ^ 2 : ℕ) : ℤ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  ring

theorem exampleCubeRoot_eq (y : CyclicProduct 2 ![2]) (m : ℕ) (hm : (y 0).val % 4 = m % 4) :
    exampleCubeRoot y = ((((m : ℝ) ^ 2 / 8 : ℝ)) : UnitAddCircle) := by
  have hlt : (y 0).val < 4 := by
    have h := ZMod.val_lt (y 0)
    simpa using h
  have hreal : (((y 0).val : ℝ) / 8 + (((y 0).val.choose 2 : ℕ) : ℝ) / 4 : ℝ) =
      ((y 0).val : ℝ) ^ 2 / 8 := by
    rw [Nat.cast_choose_two (K := ℝ)]
    ring
  have hmv : m = (y 0).val + 4 * (m / 4) := by omega
  rw [exampleCubeRoot, hreal, hmv, exampleSquare_shift]

theorem exampleCubeRoot_val_add (y : CyclicProduct 2 ![2]) :
    ((y + generator 2 ![2] 0) 0).val = ((y 0).val + 1) % 4 := by
  have h1 : (1 : ZMod (2 ^ (![2] : Fin 1 → ℕ) 0)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    simp
  rw [Pi.add_apply, generator_apply_self, ZMod.val_add, h1]
  simp

theorem cor_exampleCubeRoot :
    HasDegreeAtMost 2 exampleCubeRoot ∧ 4 • exampleCubeRoot = binomialMap 2 ![2] ![1] := by
  have h3' : ∀ x, _root_.fwdDiff (generator 2 ![2] 0) (_root_.fwdDiff (generator 2 ![2] 0)
      (_root_.fwdDiff (generator 2 ![2] 0) exampleCubeRoot)) x = 0 := by
    intro x
    have e0 := exampleCubeRoot_eq x (x 0).val rfl
    have e1 := exampleCubeRoot_eq (x + generator 2 ![2] 0) ((x 0).val + 1)
      (by rw [exampleCubeRoot_val_add]; omega)
    have e2 := exampleCubeRoot_eq (x + generator 2 ![2] 0 + generator 2 ![2] 0) ((x 0).val + 2)
      (by rw [exampleCubeRoot_val_add, exampleCubeRoot_val_add]; omega)
    have e3 := exampleCubeRoot_eq
      (x + generator 2 ![2] 0 + generator 2 ![2] 0 + generator 2 ![2] 0) ((x 0).val + 3)
      (by rw [exampleCubeRoot_val_add, exampleCubeRoot_val_add, exampleCubeRoot_val_add]; omega)
    simp only [_root_.fwdDiff]
    rw [e3, e2, e1, e0]
    simp only [← AddCircle.coe_sub]
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [zero_smul]
    push_cast
    ring
  have h3 : (_root_.fwdDiff (generator 2 ![2] 0))^[3] exampleCubeRoot = 0 := funext h3'
  refine ⟨?_, ?_⟩
  · rw [hasDegreeAtMost_iff_basisDiffsVanish two_ne_zero]
    refine basisDiffsVanish_of_diffs two_ne_zero fun α hα => ?_
    have hα0 : α = Pi.single 0 (α 0) := funext fun i => by
      rw [Subsingleton.elim i 0, Pi.single_eq_same]
    rw [Fin.sum_univ_one] at hα
    rw [hα0, multiFwdDiff_single_iterate, show α 0 = (α 0 - 3) + 3 by omega,
      Function.iterate_add_apply, h3]
    exact congrFun (iterate_fwdDiff_zero _ _) 0
  · funext x
    rw [Pi.smul_apply, exampleCubeRoot_eq x (x 0).val rfl, example_binomialMap_apply,
      ← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨(((x 0).val.choose 2 : ℕ) : ℤ), ?_⟩
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, Nat.cast_choose_two (K := ℝ), nsmul_eq_mul]
    push_cast
    ring

end P0033
