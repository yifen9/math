import P0008.Additions

namespace P0008

open Finset B0004 B0004.Statements

private theorem card_mul_beta_le (P : CSP) (e : ℕ) (h : 2 * P.w ≤ e) :
    ((reduceCSP P e).card : ℝ) * (reduceCSP P e).beta ≤ 1024 * ((P.cons.length : ℝ) + 1) := by
  obtain ⟨hM, hb⟩ := cor_compiler P e h
  have hM' : (0 : ℝ) < (reduceCSP P e).card := by exact_mod_cast hM
  rw [le_div_iff₀ hM'] at hb
  linarith

theorem cor_budget {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ) :
    (reduceClique 0 G k).Exact3 ∧ ((reduceClique 0 G k).Sat ↔ HasClique G k) ∧
      (reduceClique 0 G k).card ≤ 2 ^ 14 * (k * k + 1) * (N + 1) ^ 4 ∧
      ((reduceClique 0 G k).card : ℝ) * (reduceClique 0 G k).beta ≤ 1024 * ((k : ℝ) * k + 1) ∧
      ∀ x, (reduceClique 0 G k).Holds x → (reduceClique 0 G k).exceptions x = 18 * (k * k) := by
  unfold reduceClique
  have hl : cliqueLevel 0 N k = 4 * bitsFor N := by simp [cliqueLevel]
  have h2w : 2 * (cliqueCSP G k).w ≤ cliqueLevel 0 N k := by
    rw [hl]
    show 2 * (2 * bitsFor N) ≤ 4 * bitsFor N
    omega
  obtain ⟨h1, h2, -, -, h5, -⟩ := prop_compiler _ _ h2w
  have hlen := cliqueCSP_len G k
  have hlen' : ((cliqueCSP G k).cons.length : ℝ) = (k : ℝ) * k := by exact_mod_cast hlen
  refine ⟨h1, h2.trans (cliqueCSP_sat G k), ?_, ?_, fun x hx => ?_⟩
  · calc _ ≤ 1024 * (k * k + 1) * 2 ^ cliqueLevel 0 N k := h5.trans (le_of_eq (by rw [hlen]))
      _ ≤ 1024 * (k * k + 1) * (16 * (N + 1) ^ 4) :=
          Nat.mul_le_mul_left _ (by rw [hl]; exact two_pow_bits N)
      _ = 2 ^ 14 * (k * k + 1) * (N + 1) ^ 4 := by ring
  · rw [← hlen']
    exact card_mul_beta_le _ _ h2w
  · rw [prop_daexc _ _ x hx, hlen]

theorem lem_gate_counts :
    cnt false false = 32 ∧ cnt false true = 32 ∧ cnt true false = 8 ∧ cnt true true = 0 ∧
      pcnt false = 4 ∧ pcnt true = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end P0008
