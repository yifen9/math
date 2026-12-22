module

public import P0002.Pebbling.ChainSuperconcentrator
public import P0002.ConstantSpace

@[expose] public section

namespace P0002

open Finset B0006 B0006.Statements GilbertTarjan

theorem cor_hierarchy (k : ℕ) (hk : 0 < k) :
    ∃ (c : ℝ) (S L : ℕ), 0 < c ∧ ∀ n : ℕ,
      2 ^ n ≤ (quadraticGraph n).vertices.card ∧
      (quadraticGraph n).vertices.card ≤ 30272 * 4 ^ n ∧
      (∀ A ∈ xorSubstitute (formula (quadraticGraph n)) (bits k),
        ProperClause A ∧ A.card ≤ 3 * (k + 1)) ∧
      (∃ d l, Refutes (xorSubstitute (formula (quadraticGraph n)) (bits k)) (k + 1) S
          Syntactic d l ∧ l ≤ L * ((quadraticGraph n).vertices.card + 1)) ∧
      ∀ s d l, Refutes (xorSubstitute (formula (quadraticGraph n)) (bits k)) k s Semantic d l →
        c * ((quadraticGraph n).vertices.card : ℝ) ^ (2 * (k : ℝ))⁻¹ ≤ s := by
  obtain ⟨S, L, up⟩ := exists_refutes_xorSubstitute_formula k
  obtain ⟨c₀, hc₀, low⟩ := cor_bwpeb_root k hk
  have hpos : (0 : ℝ) < (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨c₀ / (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹, S, L, div_pos hc₀ hpos, fun n =>
    ⟨pow_le_card_quadraticGraph_vertices n, card_quadraticGraph_vertices_le n, fun A hA => ?_, ?_,
      ?_⟩⟩
  · obtain ⟨A', hA', hA⟩ := mem_biUnion.mp hA
    have w : A'.card ≤ 3 := by
      rcases mem_insert.mp hA' with rfl | old
      · simp
      obtain ⟨v, hv, rfl⟩ := mem_image.mp old
      exact (card_insert_le ..).trans
        (Nat.succ_le_succ (card_image_le.trans (card_quadraticGraph_parents_le n v hv)))
    exact (expansion_size (r := k + 1) w (fun _ _ => (row_card ..).le)).2 A hA
  · obtain ⟨rank, hrank⟩ := quadraticGraph_rank_lt n
    exact up _ _ rank (apart k _) (fun i _ => row_card (k + 1) i)
      (card_quadraticGraph_parents_le n) hrank
  · intro s d l h
    obtain ⟨p, hp, hps⟩ := low s d l _ _ (apart k _) (fun i _ => row_card (k + 1) i) h
    have h2 : 2 ^ n ≤ p := by
      have := pow_le_bwPrice_quadraticGraph n
      rw [hp] at this
      exact_mod_cast this
    have hV : ((quadraticGraph n).vertices.card : ℝ) ≤ 30272 * (p : ℝ) ^ 2 := by
      have h1 := card_quadraticGraph_vertices_le n
      have h3 : 4 ^ n ≤ p ^ 2 := by
        rw [show (4 : ℕ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        exact Nat.pow_le_pow_left h2 2
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h3)
    have hr : (0 : ℝ) ≤ (2 * (k : ℝ))⁻¹ := by positivity
    have key : ((quadraticGraph n).vertices.card : ℝ) ^ (2 * (k : ℝ))⁻¹ ≤
        (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ * (p : ℝ) ^ ((k : ℝ)⁻¹) := by
      calc _ ≤ (30272 * (p : ℝ) ^ 2) ^ (2 * (k : ℝ))⁻¹ := Real.rpow_le_rpow (by positivity) hV hr
        _ = (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ * ((p : ℝ) ^ 2) ^ (2 * (k : ℝ))⁻¹ :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ * (p : ℝ) ^ ((k : ℝ)⁻¹) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    calc c₀ / (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ *
          ((quadraticGraph n).vertices.card : ℝ) ^ (2 * (k : ℝ))⁻¹
        ≤ c₀ / (30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ *
          ((30272 : ℝ) ^ (2 * (k : ℝ))⁻¹ * (p : ℝ) ^ ((k : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left key (div_pos hc₀ hpos).le
      _ = c₀ * (p : ℝ) ^ ((k : ℝ)⁻¹) := by field_simp
      _ ≤ s := hps

end P0002
