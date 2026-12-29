module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

universe u v w w'

theorem exists_selection {G : Type*} [Group G] [Fintype G] {M : Type*} [AddCommGroup M]
    (μ : M → ℝ) (hadd : ∀ x y, μ (x + y) ≤ μ x + μ y) (hneg : ∀ x, μ (-x) = μ x) (F : G → M) :
    ∃ B : G → M, B 1 = 0 ∧
      (∀ g h, (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) ≤
        6 * ∑ x, ∑ y, μ (F (x * y) - F x - F y)) ∧
      (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) ≤ 3 * ∑ x, ∑ y, μ (F (x * y) - F x - F y) := by
  classical
  have hq0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set T := ∑ x, ∑ y, μ (F (x * y) - F x - F y) with hT
  let L : G → G → M := fun h x => F (h * x) - F x
  have hL : ∀ h, ∑ x, ∑ u, μ (L h u - L h x) ≤ 2 * T := by
    intro h
    have e : ∀ x y, L h (x * y) - L h x =
        (F (h * x * y) - F (h * x) - F y) - (F (x * y) - F x - F y) := by
      intro x y
      simp only [L, mul_assoc]
      abel
    calc ∑ x, ∑ u, μ (L h u - L h x) = ∑ x, ∑ y, μ (L h (x * y) - L h x) :=
          sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ ≤ ∑ x, ∑ y, (μ (F (h * x * y) - F (h * x) - F y) + μ (F (x * y) - F x - F y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [e, sub_eq_add_neg]
            exact (hadd _ _).trans (by rw [hneg])
      _ = ∑ x, ∑ y, μ (F (h * x * y) - F (h * x) - F y) + T := by
          simp only [sum_add_distrib, hT]
      _ = T + T := by
          rw [Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => ∑ y, μ (F (h * x * y) - F (h * x) - F y))
            (fun x => ∑ y, μ (F (x * y) - F x - F y)) fun _ => rfl]
      _ = 2 * T := by ring
  have hmin : ∀ h, ∃ x₀, ∀ x, ∑ u, μ (L h u - L h x₀) ≤ ∑ u, μ (L h u - L h x) := by
    intro h
    obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (fun x => ∑ u, μ (L h u - L h x))
      univ_nonempty
    exact ⟨x₀, fun x => hx₀ x (mem_univ x)⟩
  choose x₀ hx₀ using hmin
  let B : G → M := fun h => L h (x₀ h)
  have hB : ∀ h, (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) ≤ 2 * T := by
    intro h
    calc (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) = ∑ _x : G, ∑ u, μ (L h u - B h) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ x, ∑ u, μ (L h u - L h x) := sum_le_sum fun x _ => hx₀ h x
      _ ≤ 2 * T := hL h
  have hB' : ∑ h, ∑ u, μ (L h u - B h) ≤ 2 * T := by
    have h1 : (Fintype.card G : ℝ) * ∑ h, ∑ u, μ (L h u - B h) ≤
        (Fintype.card G : ℝ) * (2 * T) := by
      calc (Fintype.card G : ℝ) * ∑ h, ∑ u, μ (L h u - B h) =
            ∑ h, (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) := by rw [mul_sum]
        _ ≤ ∑ _h : G, 2 * T := sum_le_sum fun h _ => hB h
        _ = (Fintype.card G : ℝ) * (2 * T) := by rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h1 hq0
  refine ⟨B, by simp [B, L], fun g h => ?_, ?_⟩
  · have e : ∀ x, B (g * h) - B g - B h =
        -(L (g * h) x - B (g * h)) + (L g (h * x) - B g) + (L h x - B h) := by
      intro x
      simp only [L, mul_assoc]
      abel
    have hx : ∀ x, μ (B (g * h) - B g - B h) ≤
        μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h) := by
      intro x
      rw [e x]
      refine (hadd _ _).trans (add_le_add ((hadd _ _).trans ?_) le_rfl)
      rw [hneg]
    have hsum : (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) ≤
        ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) + ∑ x, μ (L h x - B h) := by
      calc (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) =
            ∑ _x : G, μ (B (g * h) - B g - B h) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ∑ x, (μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h)) :=
            sum_le_sum fun x _ => hx x
        _ = ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
            ∑ x, μ (L h x - B h) := by
          rw [sum_add_distrib, sum_add_distrib, Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => μ (L g (h * x) - B g)) (fun u => μ (L g u - B g)) fun _ => rfl]
    calc (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) =
          (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * μ (B (g * h) - B g - B h)) := by ring
      _ ≤ (Fintype.card G : ℝ) * (∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
          ∑ x, μ (L h x - B h)) := mul_le_mul_of_nonneg_left hsum hq0.le
      _ = (Fintype.card G : ℝ) * ∑ x, μ (L (g * h) x - B (g * h)) +
          (Fintype.card G : ℝ) * ∑ u, μ (L g u - B g) +
          (Fintype.card G : ℝ) * ∑ x, μ (L h x - B h) := by ring
      _ ≤ 2 * T + 2 * T + 2 * T := add_le_add (add_le_add (hB _) (hB _)) (hB _)
      _ = 6 * T := by ring
  · have hx : ∀ h x, μ (B h - F h) ≤ μ (L h x - B h) + μ (F (h * x) - F h - F x) := by
      intro h x
      have e : B h - F h = -(L h x - B h) + (F (h * x) - F h - F x) := by
        simp only [L]
        abel
      rw [e]
      exact (hadd _ _).trans (by rw [hneg])
    calc (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) = ∑ h, ∑ _x : G, μ (B h - F h) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ h, ∑ x, (μ (L h x - B h) + μ (F (h * x) - F h - F x)) :=
          sum_le_sum fun h _ => sum_le_sum fun x _ => hx h x
      _ = ∑ h, ∑ x, μ (L h x - B h) + T := by simp only [sum_add_distrib, hT]
      _ ≤ 2 * T + T := add_le_add hB' le_rfl
      _ = 3 * T := by ring

theorem cor_selection_image {G : Type u} [Group G] [Fintype G] {S : Type v} [CommRing S]
    [Finite S] {m : Type w} {n : Type w'} [Fintype m] [Fintype n] (F : G → Matrix m n S) :
    ∃ B : G → Matrix m n S, B 1 = 0 ∧
      (∀ g h, (Fintype.card G : ℝ) ^ 2 * logImage (B (g * h) - B g - B h) ≤
        6 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y)) ∧
      (Fintype.card G : ℝ) * ∑ h, logImage (B h - F h) ≤
        3 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) :=
  exists_selection (M := Matrix m n S) logImage (fun x y => logImage_add_le x y)
    (fun x => logImage_neg x) F

theorem cor_additive_eq_zero {G : Type u} [Group G] [Fintype G] {S : Type v} [CommRing S]
    [Finite S] (hG : IsUnit (Fintype.card G : S)) {m : Type w} {n : Type w'} [Fintype m]
    [Fintype n] (F : G → Matrix m n S) (hF : ∀ x y, F (x * y) = F x + F y) (x : G) :
    F x = 0 := by
  classical
  have hD : ∀ a b, logImage (F (a * b) - F a - F b) ≤ 0 := fun a b =>
    le_of_eq (by rw [hF, add_sub_cancel_left, sub_self, logImage_zero])
  have h := prop_unit_exponent G S m n F 0 hD x (Fintype.card G) Fintype.card_pos
    pow_card_eq_one hG
  rw [mul_zero] at h
  have h0 : logImage (F x) = 0 := le_antisymm h (logImage_nonneg _)
  have hpos : (0 : ℝ) < Nat.card (LinearMap.range (F x).mulVecLin) := by
    exact_mod_cast Nat.card_pos
  have h1 : Nat.card (LinearMap.range (F x).mulVecLin) = 1 := by
    rw [logImage] at h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact absurd h hpos.ne'
    · exact_mod_cast h
    · linarith
  obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp h1
  ext i j
  have e : (⟨(F x).mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (F x).mulVecLin) = 0 := Subsingleton.elim _ _
  have e' := congrArg (fun v : LinearMap.range (F x).mulVecLin => (v : m → S) i) e
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using e'

theorem cor_hom_eq_zero {G : Type u} [Group G] [Fintype G] {k : Type v} [Field k]
    (hG : (Fintype.card G : k) ≠ 0) {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {W : Type w'} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (F : G → V →ₗ[k] W) (hF : ∀ x y, F (x * y) = F x + F y) (x : G) : F x = 0 := by
  have h := thm_groups G k hG V W F
  have h0 : ∀ x y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) = 0 := by
    intro x y
    rw [hF, add_sub_cancel_left, sub_self, LinearMap.range_zero, finrank_bot]
  simp only [h0, sum_const_zero, mul_zero, nonpos_iff_eq_zero, mul_eq_zero,
    Fintype.card_ne_zero, false_or, sum_eq_zero_iff, mem_univ, true_implies] at h
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (h x))

theorem additive_hom_eq_zero {G : Type u} [Group G] [Fintype G] {k : Type v} [Field k]
    (hG : (Fintype.card G : k) ≠ 0) {V : Type w} [AddCommGroup V] [Module k V]
    {W : Type w'} [AddCommGroup W] [Module k W] (F : G → V →ₗ[k] W)
    (hF : ∀ x y, F (x * y) = F x + F y) (x : G) : F x = 0 := by
  have h1 : F 1 = 0 := by
    have h := hF 1 1
    rw [one_mul] at h
    simpa using h
  have hp : ∀ n : ℕ, F (x ^ n) = n • F x := by
    intro n
    induction n with
    | zero => rw [pow_zero, zero_nsmul, h1]
    | succ n ih => rw [pow_succ, hF, ih, succ_nsmul]
  have h2 : (Fintype.card G : k) • F x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← hp, pow_card_eq_one, h1]
  exact (smul_eq_zero.mp h2).resolve_left hG

theorem exists_selection_of_zero {G : Type*} [Group G] [Fintype G] {M : Type*} [AddCommGroup M]
    (μ : M → ℝ) (hadd : ∀ x y, μ (x + y) ≤ μ x + μ y) (hneg : ∀ x, μ (-x) = μ x) (h0 : μ 0 = 0)
    (F : G → M) :
    ∃ B : G → M, B 1 = 0 ∧
      (∀ g h, (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) ≤
        6 * ∑ x, ∑ y, μ (F (x * y) - F x - F y)) ∧
      (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) ≤ 2 * ∑ x, ∑ y, μ (F (x * y) - F x - F y) := by
  classical
  have hq0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hnn : ∀ x, 0 ≤ μ x := fun x => by
    have h := hadd x (-x)
    rw [add_neg_cancel, h0, hneg] at h
    linarith
  set T := ∑ x, ∑ y, μ (F (x * y) - F x - F y) with hT
  let L : G → G → M := fun h x => F (h * x) - F x
  have hL : ∀ h, ∑ x, ∑ u, μ (L h u - L h x) ≤ 2 * T := by
    intro h
    have e : ∀ x y, L h (x * y) - L h x =
        (F (h * x * y) - F (h * x) - F y) - (F (x * y) - F x - F y) := by
      intro x y
      simp only [L, mul_assoc]
      abel
    calc ∑ x, ∑ u, μ (L h u - L h x) = ∑ x, ∑ y, μ (L h (x * y) - L h x) :=
          sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ ≤ ∑ x, ∑ y, (μ (F (h * x * y) - F (h * x) - F y) + μ (F (x * y) - F x - F y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [e, sub_eq_add_neg]
            exact (hadd _ _).trans (by rw [hneg])
      _ = ∑ x, ∑ y, μ (F (h * x * y) - F (h * x) - F y) + T := by
          simp only [sum_add_distrib, hT]
      _ = T + T := by
          rw [Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => ∑ y, μ (F (h * x * y) - F (h * x) - F y))
            (fun x => ∑ y, μ (F (x * y) - F x - F y)) fun _ => rfl]
      _ = 2 * T := by ring
  have hmin : ∀ h, ∃ x₀, ∀ x, ∑ u, μ (L h u - L h x₀) ≤ ∑ u, μ (L h u - L h x) := by
    intro h
    obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (fun x => ∑ u, μ (L h u - L h x))
      univ_nonempty
    exact ⟨x₀, fun x => hx₀ x (mem_univ x)⟩
  choose x₀ hx₀ using hmin
  let R : G → ℝ := fun h => ∑ u, μ (L h u - F h)
  let B : G → M := fun h => if R h < ∑ u, μ (L h u - L h (x₀ h)) then F h else L h (x₀ h)
  have hBx : ∀ h x, ∑ u, μ (L h u - B h) ≤ ∑ u, μ (L h u - L h x) := by
    intro h x
    by_cases hc : R h < ∑ u, μ (L h u - L h (x₀ h))
    · have e : B h = F h := ite_eq_left hc
      rw [e]
      exact hc.le.trans (hx₀ h x)
    · have e : B h = L h (x₀ h) := ite_eq_right hc
      rw [e]
      exact hx₀ h x
  have hBR : ∀ h, ∑ u, μ (L h u - B h) ≤ R h := by
    intro h
    by_cases hc : R h < ∑ u, μ (L h u - L h (x₀ h))
    · have e : B h = F h := ite_eq_left hc
      exact (congrArg (fun b => ∑ u, μ (L h u - b)) e).le
    · have e : B h = L h (x₀ h) := ite_eq_right hc
      rw [e]
      exact not_lt.mp hc
  have hz : ∀ u, L 1 u = 0 := fun u => by simp only [L, one_mul, sub_self]
  have hB1 : B 1 = 0 := by
    have hc : ¬ R 1 < ∑ u, μ (L 1 u - L 1 (x₀ 1)) := by
      rw [not_lt]
      simp only [hz, sub_self, h0, sum_const_zero]
      exact sum_nonneg fun u _ => hnn _
    have e : B 1 = L 1 (x₀ 1) := ite_eq_right hc
    rw [e, hz]
  have hB : ∀ h, (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) ≤ 2 * T := by
    intro h
    calc (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) = ∑ _x : G, ∑ u, μ (L h u - B h) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ x, ∑ u, μ (L h u - L h x) := sum_le_sum fun x _ => hBx h x
      _ ≤ 2 * T := hL h
  refine ⟨B, hB1, fun g h => ?_, ?_⟩
  · have e : ∀ x, B (g * h) - B g - B h =
        -(L (g * h) x - B (g * h)) + (L g (h * x) - B g) + (L h x - B h) := by
      intro x
      simp only [L, mul_assoc]
      abel
    have hx : ∀ x, μ (B (g * h) - B g - B h) ≤
        μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h) := by
      intro x
      rw [e x]
      refine (hadd _ _).trans (add_le_add ((hadd _ _).trans ?_) le_rfl)
      rw [hneg]
    have hsum : (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) ≤
        ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) + ∑ x, μ (L h x - B h) := by
      calc (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) =
            ∑ _x : G, μ (B (g * h) - B g - B h) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ∑ x, (μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h)) :=
            sum_le_sum fun x _ => hx x
        _ = ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
            ∑ x, μ (L h x - B h) := by
          rw [sum_add_distrib, sum_add_distrib, Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => μ (L g (h * x) - B g)) (fun u => μ (L g u - B g)) fun _ => rfl]
    calc (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) =
          (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * μ (B (g * h) - B g - B h)) := by ring
      _ ≤ (Fintype.card G : ℝ) * (∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
          ∑ x, μ (L h x - B h)) := mul_le_mul_of_nonneg_left hsum hq0.le
      _ = (Fintype.card G : ℝ) * ∑ x, μ (L (g * h) x - B (g * h)) +
          (Fintype.card G : ℝ) * ∑ u, μ (L g u - B g) +
          (Fintype.card G : ℝ) * ∑ x, μ (L h x - B h) := by ring
      _ ≤ 2 * T + 2 * T + 2 * T := add_le_add (add_le_add (hB _) (hB _)) (hB _)
      _ = 6 * T := by ring
  · have hx : ∀ h x, μ (B h - F h) ≤ μ (L h x - B h) + μ (L h x - F h) := by
      intro h x
      have e : B h - F h = -(L h x - B h) + (L h x - F h) := by abel
      rw [e]
      exact (hadd _ _).trans (by rw [hneg])
    have hRT : ∑ h, R h = T := by
      rw [hT]
      refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => ?_
      show μ (F (h * u) - F u - F h) = μ (F (h * u) - F h - F u)
      rw [sub_right_comm]
    calc (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) = ∑ h, ∑ _x : G, μ (B h - F h) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ h, ∑ x, (μ (L h x - B h) + μ (L h x - F h)) :=
          sum_le_sum fun h _ => sum_le_sum fun x _ => hx h x
      _ = ∑ h, (∑ x, μ (L h x - B h) + R h) :=
          sum_congr rfl fun h _ => sum_add_distrib
      _ ≤ ∑ h, (R h + R h) := sum_le_sum fun h _ => add_le_add (hBR h) le_rfl
      _ = 2 * T := by rw [← hRT, mul_sum]; exact sum_congr rfl fun h _ => by ring

theorem card_mul_sum_le_of_uniform_of_zero {G : Type*} [Group G] [Fintype G] {M : Type*}
    [AddCommGroup M] (μ : M → ℝ) (hadd : ∀ x y, μ (x + y) ≤ μ x + μ y)
    (hneg : ∀ x, μ (-x) = μ x) (h0 : μ 0 = 0) (C : ℝ) (F : G → M)
    (hU : ∀ (B : G → M) (r : ℝ), B 1 = 0 → (∀ g h, μ (B (g * h) - B g - B h) ≤ r) →
      ∀ h, μ (B h) ≤ C * r) :
    (Fintype.card G : ℝ) * ∑ x, μ (F x) ≤ (6 * C + 2) * ∑ x, ∑ y, μ (F (x * y) - F x - F y) := by
  have hsub : ∀ x y, μ (x - y) ≤ μ x + μ y := fun x y => by
    rw [sub_eq_add_neg]
    exact (hadd _ _).trans (by rw [hneg])
  have hq0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨B, hB1, hBd, hBF⟩ := exists_selection_of_zero μ hadd hneg h0 F
  set T := ∑ x, ∑ y, μ (F (x * y) - F x - F y) with hT
  have hBr := hU B (6 * T / (Fintype.card G : ℝ) ^ 2) hB1 fun g h => by
    rw [le_div_iff₀ (pow_pos hq0 2), mul_comm]
    exact hBd g h
  have hr : (Fintype.card G : ℝ) ^ 2 * (6 * T / (Fintype.card G : ℝ) ^ 2) = 6 * T := by
    field_simp
  have hF : ∀ h, μ (F h) ≤ μ (B h) + μ (B h - F h) := fun h => by
    have := hsub (B h) (B h - F h)
    rwa [sub_sub_cancel] at this
  calc (Fintype.card G : ℝ) * ∑ x, μ (F x) ≤
        (Fintype.card G : ℝ) * ∑ x, (μ (B x) + μ (B x - F x)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hF x) hq0.le
    _ = (Fintype.card G : ℝ) * ∑ x, μ (B x) + (Fintype.card G : ℝ) * ∑ x, μ (B x - F x) := by
        rw [sum_add_distrib, mul_add]
    _ ≤ (Fintype.card G : ℝ) * ∑ _x : G, C * (6 * T / (Fintype.card G : ℝ) ^ 2) + 2 * T :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hBr x) hq0.le) hBF
    _ = C * ((Fintype.card G : ℝ) ^ 2 * (6 * T / (Fintype.card G : ℝ) ^ 2)) + 2 * T := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ = (6 * C + 2) * T := by
        rw [hr]
        ring

theorem mean_rank_218 (G : Type u) [Group G] [Fintype G] (k : Type v) [Field k]
    (hG : (Fintype.card G : k) ≠ 0) (V : Type w) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Type w') [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      218 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) := by
  let F' : G → Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k V)) k := fun z =>
    LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W) (F z)
  have key := card_mul_sum_le_of_uniform_of_zero
    (fun M : Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k V)) k => (M.rank : ℝ))
    (fun x y => by exact_mod_cast B0074.rank_add_le x y) (fun x => by simp only [B0074.rank_neg])
    (by simp only [Matrix.rank_zero, Nat.cast_zero]) 36 F'
    fun B r hB1 hB h => rank_le_of_defect_le hG B r hB1 hB h
  have e1 : ∀ x, Module.finrank k (LinearMap.range (F x)) = (F' x).rank := fun x =>
    finrank_range_eq_rank_toMatrix _
  have e2 : ∀ x y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) =
      (F' (x * y) - F' x - F' y).rank := fun x y => by
    rw [finrank_range_eq_rank_toMatrix]
    simp only [F', map_sub]
  simp only [e1, e2]
  have h : (Fintype.card G : ℝ) * ∑ x, ((F' x).rank : ℝ) ≤
      218 * ∑ x, ∑ y, ((F' (x * y) - F' x - F' y).rank : ℝ) :=
    key.trans (le_of_eq (by norm_num))
  exact_mod_cast h

theorem mean_image_152 {G : Type u} [Group G] [Fintype G] {S : Type v} [CommRing S] [Finite S]
    (hG : IsUnit (Fintype.card G : S)) {m : Type w} {n : Type w'} [Fintype m] [Fintype n]
    (F : G → Matrix m n S) :
    (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
      152 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) :=
  (card_mul_sum_le_of_uniform_of_zero (fun T : Matrix m n S => logImage T) logImage_add_le
    logImage_neg logImage_zero 25 F fun B r _ hB h =>
      prop_unit_exponent G S m n B r hB h (Fintype.card G) Fintype.card_pos
        pow_card_eq_one hG).trans (le_of_eq (by norm_num))

end P0030Images
