module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122 B0122.Statements Matrix

theorem two_rpow_le_of_kappa {κ a b : ℝ} (L : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : κ * (1 + a + b) ≤ a + b) :
    (2 : ℝ) ^ (-((a + b) * L)) ≤ (2 : ℝ) ^ (-(κ * L * (1 + a + b) / 10)) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h5 := mul_le_mul_of_nonneg_right hk hL0
  have h6 : 0 ≤ (a + b) * L := mul_nonneg (by linarith) hL0
  have h7 : κ * L * (1 + a + b) = κ * (1 + a + b) * L := by ring
  rw [h7]
  linarith

theorem norm_branchSum_le {κ : ℝ} (hκ : 0 ≤ κ) {L : ℕ} {G : Finset (ℝ × ℝ)} (hG : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) {W : ℝ × ℝ → ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hW : ∀ g ∈ G, ‖W g x‖ ≤ 1) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2)
    (hk : κ * (1 + x.1 + x.2) ≤ x.1 + x.2) :
    ‖branchSum κ L G W x‖ ≤ (1 + L) * (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hQ0 := branchTotal_nonneg κ L G
  have hp : 0 ≤ 1 + x.1 + x.2 := by linarith
  have hE0 : 0 ≤ (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have href : 0 ≤ referenceCoefficient κ L G x ∧
      referenceCoefficient κ L G x ≤ (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by
    unfold referenceCoefficient
    have h1 : 0 ≤ (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) := Real.rpow_nonneg (by linarith) _
    have h2 : (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) hp
    have h3 : 0 ≤ (2 : ℝ) ^ (-((x.1 + x.2) * L)) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have h4 := two_rpow_le_of_kappa L hx1 hx2 hk
    refine ⟨mul_nonneg h1 h3, ?_⟩
    calc (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) * (2 : ℝ) ^ (-((x.1 + x.2) * L))
        ≤ 1 * (2 : ℝ) ^ (-((x.1 + x.2) * L)) := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by rw [one_mul]; exact h4
  have hbr : ∀ g ∈ G, ‖(branchCoefficient κ L g x : ℂ) * W g x‖ ≤
      (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by
    intro g hg
    have hb0 : 0 ≤ branchCoefficient κ L g x := by
      rw [branchCoefficient_eq]
      exact (Real.rpow_pos_of_pos (by norm_num) _).le
    have hb : branchCoefficient κ L g x ≤ (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by
      rw [branchCoefficient_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hw := weightExponent_ge hκ g
      have hf1 : (0 : ℝ) ≤ x.1 * ⌊L * leftBondFraction κ g⌋₊ :=
        mul_nonneg hx1 (Nat.cast_nonneg _)
      have hf2 : (0 : ℝ) ≤ x.2 * ⌊L * rightBondFraction κ g⌋₊ :=
        mul_nonneg hx2 (Nat.cast_nonneg _)
      have hLp : 0 ≤ (L : ℝ) * (1 + x.1 + x.2) := mul_nonneg hL0 hp
      have h8 := mul_le_mul_of_nonneg_left hw hLp
      have h9 : κ * L * (1 + x.1 + x.2) / 10 = L * (1 + x.1 + x.2) * (κ / 10) := by ring
      rw [h9]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
    calc branchCoefficient κ L g x * ‖W g x‖ ≤ branchCoefficient κ L g x * 1 :=
          mul_le_mul_of_nonneg_left (hW g hg) hb0
      _ ≤ (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by rw [mul_one]; exact hb
  have hsum : ‖∑ g ∈ G, (branchCoefficient κ L g x : ℂ) * W g x‖ ≤
      L * (2 : ℝ) ^ (-(κ * L * (1 + x.1 + x.2) / 10)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hbr).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hE0
  unfold branchSum
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg href.1]
  linarith [href.2]

theorem kappa_mul_le {η a b : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    kappa η * (1 + a + b) ≤ a + b := by
  have h := kappa_le hη ha hb
  rwa [le_div_iff₀ (by linarith)] at h

theorem cor_overlap_small {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      PhaseFamilies (qubitsPerSite η) η f Ref Ψ ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, η ≤ a → η ≤ b →
        ‖renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L) (upperRightQuarter L) a b‖ ≤
          (1 + L) * (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10)) := by
  rw [qubitsPerSite_eq_blockCount]
  obtain ⟨L₀, s, σ, -, hL₀, hs, h⟩ := explicit_families_qubitsPerSite hη hf hf1
  refine ⟨_, _, h, fun L hL a b ha hb => ?_⟩
  have ha0 : 0 < a := hη.trans_le ha
  have hb0 : 0 < b := hη.trans_le hb
  have hk := kappa_mul_le hη ha hb
  rw [boxFamily_box, phaseVector]
  split_ifs with hLL
  · have hQ : branchTotal (kappa η) L (gridFamily η L) ≤ 1 :=
      ((branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)).trans
        (hL₀ L hLL)).trans (by norm_num)
    have hG0 : ∀ g ∈ gridFamily η L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun g hg =>
      ⟨hη.le.trans (mem_gridPoints_ge hg).1, hη.le.trans (mem_gridPoints_ge hg).2⟩
    rw [renyiOverlap_superposedVector (one_le_blockCount η) hL (card_gridFamily_le η L) hQ
      (kappa_pos hη).le (kappa_lt_one hη).le hG0 (hs L) ha0 hb0]
    exact norm_branchSum_le (x := (a, b)) (kappa_pos hη).le (card_gridFamily_le η L) hQ
      (fun g hg => norm_markedOverlap_pow_le ha0.le hb0.le (hs L g hg).1 (hs L g hg).2 _ _)
      ha0.le hb0.le hk
  · rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_referenceVector (one_le_blockCount η) hL,
      Complex.norm_real, half_rpow_mul_pow,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le]
    have h1 := two_rpow_le_of_kappa L ha0.le hb0.le hk
    have h2 : 0 ≤ (2 : ℝ) ^ (-(kappa η * L * (1 + a + b) / 10)) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith

theorem renyiOverlap_superposedVector_edge_le {L N : ℕ} {κ : ℝ} {G : Finset (ℝ × ℝ)}
    {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool} (hN : 1 ≤ N) (hL : 1 ≤ L) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hG : ∀ g ∈ G, 0 ≤ g.1 ∧ 0 ≤ g.2) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (renyiOverlap (superposedVector L N κ G s σ) (insert (leftEdgeNeighbour L) (leftHalf L))
        (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
      0 < (renyiOverlap (superposedVector L N κ G s σ)
        (insert (leftEdgeNeighbour L) (leftHalf L)) (lowerRightQuarter L)
        (upperRightQuarter L) a b).re := by
  rcases hQ.lt_or_eq with hQ' | hQ'
  · exact renyiOverlap_superposedVector_edge hN hL hM hQ' hκ0 hκ1 hG hs ha hb
  have hcard : 0 < G.card := by
    rcases Nat.eq_zero_or_pos G.card with h | h
    · exfalso
      rw [Finset.card_eq_zero] at h
      rw [h, branchTotal, Finset.sum_empty] at hQ'
      norm_num at hQ'
    · exact h
  rw [renyiOverlap_eq_replicaOverlap, replicaOverlap_superposedVector_eq hN hM hQ
    leftHalf_subset_edge edge_regions ha hb, replicaOverlap_referenceVector_edge hN hL,
    ← Complex.ofReal_mul]
  have hterm : ∀ j : Fin G.card,
      ((branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) : ℝ) : ℂ) *
        replicaOverlap (gridBranch L N κ G s σ j)
          (qubitsOn (2 * N) (box L) (insert (leftEdgeNeighbour L) (leftHalf L) ∪
            lowerRightQuarter L))
          (qubitsOn (2 * N) (box L) (lowerRightQuarter L ∪ upperRightQuarter L)) a b =
        ((branchWeight κ L (G.equivFin.symm j) ^ (1 + a + b) *
          ((((1 / 2 : ℝ) ^ a) ^ bondCountA κ L (G.equivFin.symm j) *
            ((1 / 2 : ℝ) ^ b) ^ bondCountC κ L (G.equivFin.symm j)) *
          ((1 - s (G.equivFin.symm j)) ^ (1 + a + b) + s (G.equivFin.symm j) ^ (1 + a + b) *
            ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2))) ^ N) : ℝ) : ℂ) := by
    intro j
    have hg := hG _ (Finset.coe_mem (G.equivFin.symm j))
    have hsj := hs _ (Finset.coe_mem (G.equivFin.symm j))
    rw [gridBranch, replicaOverlap_branchVector_edge hN hL (bondCountA_le hκ0 hκ1 hg.1 hg.2)
      (bondCountC_le hκ0 hκ1 hg.1 hg.2) _ hsj.1 hsj.2 _ ha hb, ← Complex.ofReal_mul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have h0 : 0 ≤ (1 - branchTotal κ L G) ^ (1 + a + b) * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) ^ L :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by norm_num) _)) _)
  refine add_pos_of_nonneg_of_pos h0
    (Finset.sum_pos (fun j _ => ?_) ⟨⟨0, hcard⟩, Finset.mem_univ _⟩)
  have hsj := hs _ (Finset.coe_mem (G.equivFin.symm j))
  have hw := Real.rpow_pos_of_pos (branchWeight_pos κ L (G.equivFin.symm j)) (1 + a + b)
  have hA : 0 < (1 / 2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < (1 / 2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < (1 / 6 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 < (1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2) :=
    mul_pos hA (by linarith)
  have hE : 0 < (1 - s (G.equivFin.symm j)) ^ (1 + a + b) + s (G.equivFin.symm j) ^ (1 + a + b) *
      ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2)) := by
    rcases hsj.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by linarith) _)
        (mul_nonneg (Real.rpow_nonneg hsj.1 _) hK.le)
    · rw [h, sub_self, Real.zero_rpow (by linarith : (0 : ℝ) < 1 + a + b).ne', Real.one_rpow,
        zero_add, one_mul]
      exact hK
  exact mul_pos hw (mul_pos (mul_pos (pow_pos hA _) (pow_pos hB _)) (pow_pos hE _))

end P0040
