module

public import P0060.Basic

public section

namespace P0060

open B0174.Statements Filter

theorem exists_select {Y : ℕ → Type*} (ok : ∀ j, Y j → Prop) (close : ∀ j, ℝ → Y j → Prop)
    (cond : ℕ → ℕ → Prop) (hmono : ∀ j a b (y : Y j), a ≤ b → close j a y → close j b y)
    (h0 : ∀ j, ∃ y, ok j y) (hrep : ∀ j m, cond j m → ∃ y, ok j y ∧ close j (1 / (m + 1 : ℝ)) y)
    (hev : ∀ m, ∀ᶠ j in atTop, cond j m) :
    ∃ y : ∀ j, Y j, (∀ j, ok j (y j)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, close j ε (y j) := by
  classical
  have hpt : ∀ j, ∃ z : Y j, ok j z ∧ ∀ m, m ≤ j → cond j m →
      ∃ m', m ≤ m' ∧ close j (1 / (m' + 1 : ℝ)) z := by
    intro j
    by_cases h : ∃ m, m ≤ j ∧ cond j m
    · obtain ⟨m₀, hm₀, hc₀⟩ := h
      obtain ⟨z, hz, hzc⟩ := hrep j _ (Nat.findGreatest_spec hm₀ hc₀)
      exact ⟨z, hz, fun m hm hc => ⟨_, Nat.le_findGreatest hm hc, hzc⟩⟩
    · obtain ⟨z, hz⟩ := h0 j
      exact ⟨z, hz, fun m hm hc => absurd ⟨m, hm, hc⟩ h⟩
  choose y hy hyc using hpt
  refine ⟨y, hy, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  filter_upwards [hev M, eventually_ge_atTop M] with j hj hjM
  obtain ⟨m', hm', hc⟩ := hyc j M hjM hj
  refine hmono j _ _ _ ?_ hc
  have hle : ((M : ℝ) + 1) ≤ (m' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm' 1
  have h1 : 1 / ((m' : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hle
  linarith

theorem cor_heightSequence (r : ℕ) (hr : 1 ≤ r) (F : ℕ → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] (K : ℕ → ℕ) (C : ∀ j, Fin r → Matrix (Fin (K j)) (Fin (K j)) (F j))
    (hunit : ∀ j i, IsUnit (C j i))
    (hcomm : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ i i', ((C j i * C j i' - C j i' * C j i).rank : ℝ) ≤ δ * K j)
    (hheight : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ i, B0034.Statements.graphHeight (C j i) ≤ (Real.log 2 / 2 + δ) * K j) :
    ∃ C' : ∀ j, Fin r → Matrix (Fin (K j)) (Fin (K j)) (F j),
      (∀ j i, IsUnit (C' j i) ∧ B0034.Statements.IsMonomial (C' j i)) ∧
      (∀ j i i', C' j i * C' j i' = C' j i' * C' j i) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i, ((C j i - C' j i).rank : ℝ) ≤ ε * K j := by
  choose δ hδ hrep using fun m : ℕ => B0174.R0444.{0}.1 r hr (1 / (m + 1 : ℝ)) (by positivity)
  obtain ⟨y, hy, hclose⟩ := exists_select
    (Y := fun j => Fin r → Matrix (Fin (K j)) (Fin (K j)) (F j))
    (fun _ B => (∀ i, IsUnit (B i) ∧ B0034.Statements.IsMonomial (B i)) ∧
      ∀ i i', B i * B i' = B i' * B i)
    (fun j a B => ∀ i, ((C j i - B i).rank : ℝ) ≤ a * K j)
    (fun j m => (∀ i i', ((C j i * C j i' - C j i' * C j i).rank : ℝ) ≤ δ m * K j) ∧
      ∀ i, B0034.Statements.graphHeight (C j i) ≤ (Real.log 2 / 2 + δ m) * K j)
    (fun _ _ _ _ hab h i => (h i).trans
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)))
    (fun _ => ⟨fun _ => 1, fun _ => ⟨isUnit_one, isMonomial_one _⟩, fun _ _ => rfl⟩)
    (fun j m hjm => by
      obtain ⟨B, hB, hBc, hBr⟩ := hrep m (F j) (K j) (C j) (hunit j) hjm.1 hjm.2
      exact ⟨B, ⟨hB, hBc⟩, hBr⟩)
    (fun m => (hcomm (δ m) (hδ m)).and (hheight (δ m) (hδ m)))
  exact ⟨y, fun j i => (hy j).1 i, fun j => (hy j).2, hclose⟩

theorem cor_monomialSequence (r : ℕ) (hr : 1 ≤ r) (F : ℕ → Type) [∀ j, Field (F j)]
    (N : ℕ → ℕ) (C : ∀ j, Fin r → Matrix (Fin (N j)) (Fin (N j)) (F j))
    (hcomm : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ i i', ((C j i * C j i' - C j i' * C j i).rank : ℝ) ≤ δ * N j)
    (hcoord : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ i,
      (∃ M, B0034.Statements.IsMonomial M ∧ ((C j i - M).rank : ℝ) ≤ δ * N j) ∨
        ((1 - δ) * N j ≤ (C j i).rank ∧
          Real.logb 2 (B0034.Statements.minorCount (C j i)) ≤ (C j i).rank + δ * N j)) :
    ∃ B : ∀ j, Fin r → Matrix (Fin (N j)) (Fin (N j)) (F j),
      (∀ j i, IsUnit (B j i) ∧ B0034.Statements.IsMonomial (B j i)) ∧
      (∀ j i i', B j i * B j i' = B j i' * B j i) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i, ((C j i - B j i).rank : ℝ) ≤ ε * N j := by
  choose δ hδ hrep using fun m : ℕ => B0174.R0445 r hr (1 / (m + 1 : ℝ)) (by positivity)
  obtain ⟨y, hy, hclose⟩ := exists_select
    (Y := fun j => Fin r → Matrix (Fin (N j)) (Fin (N j)) (F j))
    (fun _ B => (∀ i, IsUnit (B i) ∧ B0034.Statements.IsMonomial (B i)) ∧
      ∀ i i', B i * B i' = B i' * B i)
    (fun j a B => ∀ i, ((C j i - B i).rank : ℝ) ≤ a * N j)
    (fun j m => (∀ i i', ((C j i * C j i' - C j i' * C j i).rank : ℝ) ≤ δ m * N j) ∧
      ∀ i, (∃ M, B0034.Statements.IsMonomial M ∧ ((C j i - M).rank : ℝ) ≤ δ m * N j) ∨
        ((1 - δ m) * N j ≤ (C j i).rank ∧
          Real.logb 2 (B0034.Statements.minorCount (C j i)) ≤ (C j i).rank + δ m * N j))
    (fun _ _ _ _ hab h i => (h i).trans
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)))
    (fun _ => ⟨fun _ => 1, fun _ => ⟨isUnit_one, isMonomial_one _⟩, fun _ _ => rfl⟩)
    (fun j m hjm => by
      obtain ⟨B, hB, hBc, hBr⟩ := hrep m (F j) (N j) (C j) hjm.1 hjm.2
      exact ⟨B, ⟨hB, hBc⟩, hBr⟩)
    (fun m => (hcomm (δ m) (hδ m)).and (hcoord (δ m) (hδ m)))
  exact ⟨y, fun j i => (hy j).1 i, fun j => (hy j).2, hclose⟩

end P0060
