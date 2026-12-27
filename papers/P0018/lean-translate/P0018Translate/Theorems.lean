module

public import B0131.Verify

@[expose] public section

namespace P0018Translate

open Finset B0057 B0057.Statements B0131 B0131.Statements
open scoped BigOperators ComplexConjugate

theorem thm_field : B0131.Statements.StrongInverseFailsPrimeFieldInvPrime := B0131.R0321

theorem thm_square : B0131.Statements.StrongInverseFailsPrimeSquareInvPrime := B0131.R0322

theorem thm_admissible {p q e a b k : ℕ} [Fact p.Prime] [NeZero q] (hq : q = p ^ e)
    (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k + 1 ≤ p * a + b)
    (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ :=
  strongInverseFails_of_admissible_invPrime hq he hk ha hb hab hba A

theorem cor_field_old : B0057.Statements.StrongInverseFailsPrimeField :=
  strongInverseFailsPrimeField_of_invPrime B0131.R0321

theorem cor_square_old : B0057.Statements.StrongInverseFailsPrimeSquare :=
  strongInverseFailsPrimeSquare_of_invPrime B0131.R0322

theorem cor_field_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := B0131.R0321 p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, hg, P₀, hP₀, hcorr, H, hH, hHp, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem cor_square_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
            (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := B0131.R0322 p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h M η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  exact ⟨f, hf1, hg, P₀, hP₀, hcorr, H, hH, hHp, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem cor_strong_inverse_field : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ StrictAnti ε ∧
      ∀ M : ℕ, ∃ n : ℕ, ∃ f : (Fin n → ZMod p) → Metric.closedBall (0 : ℂ) 1,
        1 / (p : ℝ) ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod p),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod p) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  ε m) →
          (H.card : ℝ) ≤ (p : ℝ) ^ (n * M) / 4 ∧ (H.card : ℝ) < (p : ℝ) ^ (n * M) / 2 := by
  intro p _ k hk
  obtain ⟨c, hc, hmain⟩ := B0131.R0321 p k hk
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun m => c / (2 * ((m : ℝ) + 1)), fun m => div_pos hc (by positivity),
    fun a b hab => ?_, fun M => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show c / (2 * ((b : ℝ) + 1)) < c / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨n₀, hn₀⟩ := hmain M (1 / 4) (by norm_num)
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := hn₀ n₀ le_rfl
  set g : (Fin n₀ → ZMod p) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨n₀, g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod p) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod p) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        c / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : c / (2 * ((m : ℝ) + 1)) < c / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod p)).card = p ^ (n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
  have hsum : H.card + H'.card ≤ p ^ (n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty, add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n₀ * M) := pow_pos hp _
  constructor <;> linarith [hH, hsumR, hpos]

theorem cor_strong_inverse_square : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ StrictAnti ε ∧
      ∀ M : ℕ, ∃ n : ℕ, ∃ f : (Fin n → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1,
        1 / (p : ℝ) ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  ε m) →
          (H.card : ℝ) ≤ (p : ℝ) ^ (2 * n * M) / 4 ∧ (H.card : ℝ) < (p : ℝ) ^ (2 * n * M) / 2 := by
  intro p _ k hk
  obtain ⟨c, hc, hmain⟩ := B0131.R0322 p k hk
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun m => c / (2 * ((m : ℝ) + 1)), fun m => div_pos hc (by positivity),
    fun a b hab => ?_, fun M => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show c / (2 * ((b : ℝ) + 1)) < c / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨n₀, hn₀⟩ := hmain M (1 / 4) (by norm_num)
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := hn₀ n₀ le_rfl
  set g : (Fin n₀ → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨n₀, g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod (p ^ 2)) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        c / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : c / (2 * ((m : ℝ) + 1)) < c / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod (p ^ 2))).card = p ^ (2 * n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, ← pow_mul, mul_assoc]
  have hsum : H.card + H'.card ≤ p ^ (2 * n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty, add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (2 * n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * n₀ * M) := pow_pos hp _
  constructor <;> linarith [hH, hsumR, hpos]

theorem sum_append_zero_smul {q n M t : ℕ} (a : Fin M → ZMod q)
    (h : Fin (M + t) → Fin n → ZMod q) :
    ∑ j, Fin.append a (0 : Fin t → ZMod q) j • h j = ∑ i, a i • h (Fin.castAdd t i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero]

theorem le_expect_of_append {q n M t : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    (h : Fin (M + t) → Fin n → ZMod q) (P : (Fin n → ZMod q) → UnitAddCircle) (b : ℝ)
    (hb : ∀ F : ((Fin (M + t) → ZMod q) → ℂ) → ℂ,
      b ≤ 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖)
    (F : ((Fin M → ZMod q) → ℂ) → ℂ) :
    b ≤ 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
      F (fun a => f (x + ∑ i, a i • h (Fin.castAdd t i)))‖ := by
  have e := hb (fun T => F (fun a => T (Fin.append a 0)))
  simp only [sum_append_zero_smul] at e
  exact e

theorem split_injective {α : Type*} {M t : ℕ} :
    Function.Injective (fun h : Fin (M + t) → α =>
      ((fun i => h (Fin.castAdd t i)), (fun i => h (Fin.natAdd M i)))) := by
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  funext j
  induction j using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

theorem card_le_card_image_mul {α : Type*} [Fintype α] [DecidableEq α] {M t : ℕ}
    (H : Finset (Fin (M + t) → α)) :
    H.card ≤ (H.image fun h i => h (Fin.castAdd t i)).card * Fintype.card α ^ t := by
  calc H.card = (H.image fun h : Fin (M + t) → α =>
          ((fun i => h (Fin.castAdd t i)), (fun i => h (Fin.natAdd M i)))).card :=
        (Finset.card_image_of_injective H split_injective).symm
    _ ≤ ((H.image fun h i => h (Fin.castAdd t i)) ×ˢ (univ : Finset (Fin t → α))).card := by
        refine Finset.card_le_card ?_
        intro z hz
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨h, hh, rfl⟩, Finset.mem_univ _⟩
    _ = _ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

theorem card_image_ge {α : Type*} [Fintype α] [DecidableEq α] {M t : ℕ}
    (hα : 0 < Fintype.card α) (H : Finset (Fin (M + t) → α)) (η : ℝ)
    (hH : (1 - η) * (Fintype.card α : ℝ) ^ (M + t) ≤ H.card) :
    (1 - η) * (Fintype.card α : ℝ) ^ M ≤ (H.image fun h i => h (Fin.castAdd t i)).card := by
  have hle : (H.card : ℝ) ≤
      (H.image fun h i => h (Fin.castAdd t i)).card * (Fintype.card α : ℝ) ^ t := by
    exact_mod_cast card_le_card_image_mul H
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  have hX : (0 : ℝ) < (Fintype.card α : ℝ) ^ t := pow_pos hα' t
  have key : (1 - η) * (Fintype.card α : ℝ) ^ M * (Fintype.card α : ℝ) ^ t ≤
      (H.image fun h i => h (Fin.castAdd t i)).card * (Fintype.card α : ℝ) ^ t :=
    calc (1 - η) * (Fintype.card α : ℝ) ^ M * (Fintype.card α : ℝ) ^ t =
          (1 - η) * (Fintype.card α : ℝ) ^ (M + t) := by ring
      _ ≤ H.card := hH
      _ ≤ _ := hle
  by_contra hcon
  have hlt := mul_lt_mul_of_pos_right (not_le.1 hcon) hX
  linarith

theorem cor_field_phase_all : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := B0131.R0321 p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h (M + (p - M)) η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have e : ∀ L : ℕ, (Fintype.card (Fin n → ZMod p) : ℝ) ^ L = (p : ℝ) ^ (n * L) := by
    intro L
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [pow_mul]
  have hα : 0 < Fintype.card (Fin n → ZMod p) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos hp0 n
  refine ⟨f, hf1, hg, P₀, hP₀, hcorr, H.image fun h i => h (Fin.castAdd (p - M) i), ?_, ?_, ?_⟩
  · have hc := card_image_ge hα H η (by rw [e]; exact hH)
    rw [e] at hc
    exact hc
  · intro h' hh' m hm1 hmM P hP hcm F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P _
      (fun F' => hHp h hh m hm1 (by omega) P hP hcm F') F
  · intro h' hh' F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P₀ _
      (fun F' => hHp h hh p (Fact.out : p.Prime).one_lt.le (by omega) P₀ hP₀ hcorr F') F

theorem cor_square_phase_all : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
            (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk
  obtain ⟨c, hc, h⟩ := B0131.R0322 p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h (M + (p - M)) η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := hn₀ n hn
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have e : ∀ L : ℕ, (Fintype.card (Fin n → ZMod (p ^ 2)) : ℝ) ^ L = (p : ℝ) ^ (2 * n * L) := by
    intro L
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_assoc]
  have hα : 0 < Fintype.card (Fin n → ZMod (p ^ 2)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (pow_pos hp0 2) n
  refine ⟨f, hf1, hg, P₀, hP₀, hcorr, H.image fun h i => h (Fin.castAdd (p - M) i), ?_, ?_, ?_⟩
  · have hc := card_image_ge hα H η (by rw [e]; exact hH)
    rw [e] at hc
    exact hc
  · intro h' hh' m hm1 hmM P hP hcm F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P _
      (fun F' => hHp h hh m hm1 (by omega) P hP hcm F') F
  · intro h' hh' F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P₀ _
      (fun F' => hHp h hh p (Fact.out : p.Prime).one_lt.le (by omega) P₀ hP₀ hcorr F') F

end P0018Translate
