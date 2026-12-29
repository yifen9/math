module

public import P0017Scalar.LogRatio

public section

universe u

namespace P0017Scalar

open B0073 Filter Topology
open B0083.Network (degreeReduction)
open Classical

theorem cor_card_split_reduce (N : Network) (k n : ℕ) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) :
    Fintype.card (degreeReduction (B0126.Network.splitNetwork N k n)).V =
      4 * (n * Fintype.card N.E + k * Fintype.card N.S) +
        16 * (n * Fintype.card N.E + k * Fintype.card N.S) *
          (2 * (n * Fintype.card N.E) + k * Fintype.card N.S) := by
  have key : ∀ y z : ℕ, 2 * z + (1 + 4 * (2 * y + 2 * z)) * (2 * (2 * y + 2 * z) - 2 * z) =
      4 * (y + z) + 16 * (y + z) * (2 * y + z) := by
    intro y z
    have e : 2 * (2 * y + 2 * z) - 2 * z = 4 * y + 2 * z := by omega
    rw [e]
    ring
  have h := (card_degreeReduction_eq (B0126.Network.splitNetwork_isSimple (k := k) (n := n)
    hloop).1 B0126.Network.splitNetwork_hasLeafTerminals).2
  rw [card_splitNetwork_edge, B0126.Network.card_splitNetwork_session, mul_assoc 2 n,
    mul_assoc 2 k] at h
  exact h.trans (key _ _)

section

open B0073.Construction Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem fiberSize_le_pow (hk : 2 ≤ k) : fiberSize p k ≤ fieldOrder p k ^ (k - 1) := by
  have h0 : 0 < fieldOrder p k := fieldOrder_pos
  let ψ : RightFiber p k ⟨0, h0⟩ → (Fin (k - 1) → codingField p k) := fun r i =>
    r.1.1 ⟨i.val + 2, by omega⟩
  have hc : ∀ x : RightFiber p k ⟨0, h0⟩, x.1.1 ⟨0, by omega⟩ = label p k ⟨0, h0⟩ := fun x => by
    have := color_eq_of_colorIndex_inr x.2
    simpa [coordinate] using this
  have hz : ∀ x : RightFiber p k ⟨0, h0⟩, x.1.1 ⟨1, by omega⟩ = 0 := fun x => by
    have := x.1.2
    simpa [coordinate, show 1 < k + 1 by omega] using this
  have hψ : Function.Injective ψ := by
    intro r r' h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    rcases j with ⟨j, hj⟩
    rcases j with _ | _ | j
    · exact (hc r).trans (hc r').symm
    · exact (hz r).trans (hz r').symm
    · exact congrFun h ⟨j, by omega⟩
  have := Fintype.card_le_of_injective ψ hψ
  rwa [Fintype.card_fun, Fintype.card_fin, card_codingField] at this

theorem two_mul_exponent_le (hk : 2 ≤ k) : 2 * exponent p k ≤ 6 * k := by
  have hp := (Fact.out : p.Prime).one_lt
  have hx : 1 < k ^ 3 := by have := eight_le_cube hk; omega
  have h1 : p ^ (exponent p k - 1) < k ^ 3 := by
    have := Nat.pow_pred_clog_lt_self p hx
    simpa [← exponent_eq hp hk] using this
  have h2 : 2 ^ (exponent p k - 1) ≤ p ^ (exponent p k - 1) := Nat.pow_le_pow_left hp _
  have h3 : k ^ 3 < 2 ^ (3 * k) := by
    rw [pow_mul']
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have h4 : exponent p k - 1 < 3 * k := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc)
    omega
  omega

theorem network_edge_bounds (hk : 2 ≤ k) :
    fieldOrder p k ^ (k + 1) ≤ Fintype.card (network p k).E ∧
      2 * (Fintype.card (network p k).E + Fintype.card (network p k).S) ≤
        9 * fieldOrder p k ^ (k + 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hE : Fintype.card (network p k).E = Fintype.card (CoreBaseEdge p k) +
      Fintype.card (PathIndex p k) * pathLength k + Fintype.card (Demand p k) * 2 := by
    show Fintype.card (Edge p k) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hS : Fintype.card (network p k).S = Fintype.card (Demand p k) := rfl
  rw [hE, hS, card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    have h1 := earlyCount_add_degreeBound hp hk
    have h2 := four_mul_degreeBound_le hp hk
    unfold middleCount lateStart; omega
  have hq := sixtyfour_le_fieldOrder hp hk
  have hL : 2 * pathLength k ≤ k + 5 := by unfold pathLength; omega
  have hA2 : 2 * earlyCount p k ≤ fieldOrder p k := by omega
  have hh1 := pow_le_fiberSize (p := p) hk
  have hh2 := fiberSize_le_pow (p := p) hk
  have hQ : 4 * (earlyCount p k * (earlyCount p k - 1)) +
      8 * middleCount p k * earlyCount p k * pathLength k ≤
        7 * (fieldOrder p k * fieldOrder p k) := by
    have q1 : 4 * (earlyCount p k * (earlyCount p k - 1)) ≤ fieldOrder p k * fieldOrder p k := by
      calc 4 * (earlyCount p k * (earlyCount p k - 1))
          ≤ (2 * earlyCount p k) * (2 * earlyCount p k) := by
            have : earlyCount p k - 1 ≤ earlyCount p k := Nat.sub_le _ _
            nlinarith
        _ ≤ fieldOrder p k * fieldOrder p k := Nat.mul_le_mul hA2 hA2
    have q2 : 8 * middleCount p k * earlyCount p k * pathLength k ≤
        6 * (fieldOrder p k * fieldOrder p k) := by
      rcases (show k = 2 ∨ 3 ≤ k by omega) with h2 | h3
      · subst h2
        have hL2 : pathLength 2 = 3 := rfl
        rw [hL2, ← hMq]
        nlinarith [Nat.zero_le (middleCount p 2 * middleCount p 2),
          Nat.zero_le (earlyCount p 2 * earlyCount p 2)]
      · have hM := middleCount_le hp hk
        have hD := degreeBound_add_one_le hp hk
        have hs := cube_le_baseOrder (k := k) hp
        have hqe := fieldOrder_eq (p := p) (k := k)
        have hMs : middleCount p k ≤ 2 * k * baseOrder p k := by
          have : 2 * k * baseOrder p k = 2 * (k * baseOrder p k) := by ring
          omega
        have hk3 : 2 * k * (k + 5) ≤ 3 * baseOrder p k := by
          have : 2 * k * (k + 5) ≤ 3 * k ^ 3 := by
            nlinarith [Nat.mul_le_mul_left (k * k) h3, Nat.mul_le_mul_left k h3]
          omega
        have hMk : middleCount p k * (k + 5) ≤ 3 * fieldOrder p k := by
          calc middleCount p k * (k + 5) ≤ 2 * k * baseOrder p k * (k + 5) :=
                Nat.mul_le_mul_right _ hMs
            _ = baseOrder p k * (2 * k * (k + 5)) := by ring
            _ ≤ baseOrder p k * (3 * baseOrder p k) := Nat.mul_le_mul_left _ hk3
            _ = 3 * fieldOrder p k := by rw [hqe]; ring
        calc 8 * middleCount p k * earlyCount p k * pathLength k =
              2 * (middleCount p k * (2 * earlyCount p k) * (2 * pathLength k)) := by ring
          _ ≤ 2 * (middleCount p k * fieldOrder p k * (k + 5)) := by gcongr
          _ = 2 * fieldOrder p k * (middleCount p k * (k + 5)) := by ring
          _ ≤ 2 * fieldOrder p k * (3 * fieldOrder p k) := Nat.mul_le_mul_left _ hMk
          _ = 6 * (fieldOrder p k * fieldOrder p k) := by ring
    omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have h4 : 4 * (earlyCount p k * (earlyCount p k - 1) * fiberSize p k) +
      2 * (middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k) ≤
        7 * (fieldOrder p k * (fieldOrder p k * fiberSize p k)) := by
    calc 4 * (earlyCount p k * (earlyCount p k - 1) * fiberSize p k) +
          2 * (middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k) =
          (4 * (earlyCount p k * (earlyCount p k - 1)) +
            8 * middleCount p k * earlyCount p k * pathLength k) * fiberSize p k := by ring
      _ ≤ 7 * (fieldOrder p k * fieldOrder p k) * fiberSize p k := Nat.mul_le_mul_right _ hQ
      _ = 7 * (fieldOrder p k * (fieldOrder p k * fiberSize p k)) := by ring
  have hX1 : fieldOrder p k ^ (k + 1) ≤ fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have e : fieldOrder p k ^ (k + 1) =
        fieldOrder p k * (fieldOrder p k * fieldOrder p k ^ (k - 1)) := by
      rw [← pow_succ', ← pow_succ']
      congr 1
      omega
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh1)
  have hX2 : fieldOrder p k * (fieldOrder p k * fiberSize p k) ≤ fieldOrder p k ^ (k + 1) := by
    have e : fieldOrder p k ^ (k + 1) =
        fieldOrder p k * (fieldOrder p k * fieldOrder p k ^ (k - 1)) := by
      rw [← pow_succ', ← pow_succ']
      congr 1
      omega
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh2)
  generalize fieldOrder p k * (fieldOrder p k * fiberSize p k) = X at hdel h4 hX1 hX2 ⊢
  generalize earlyCount p k * (earlyCount p k - 1) * fiberSize p k = D at hdel h4 ⊢
  generalize middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k * pathLength k = P at h4 ⊢
  constructor <;> omega

theorem cor_scalar_card_eq (hk : 2 ≤ k) :
    Fintype.card (B0126.Network.scalarNetwork p k).V =
      4 * (2 * exponent p k * Fintype.card (network p k).E +
          2 * exponent p k * Fintype.card (network p k).S) +
        16 * (2 * exponent p k * Fintype.card (network p k).E +
          2 * exponent p k * Fintype.card (network p k).S) *
          (2 * (2 * exponent p k * Fintype.card (network p k).E) +
            2 * exponent p k * Fintype.card (network p k).S) :=
  cor_card_split_reduce (network p k) _ _ (network_isSimple hk).1

theorem log_card_scalarNetwork (hk : 2 ≤ k) :
    12 * (k * Real.log k) ≤ Real.log (Fintype.card (B0126.Network.scalarNetwork p k).V) ∧
      Real.log (Fintype.card (B0126.Network.scalarNetwork p k).V) ≤
        Real.log 26244 + (12 * k + 14) * Real.log k + (4 * k + 4) * Real.log p := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨hqE, hES⟩ := network_edge_bounds (p := p) hk
  have hb := two_mul_exponent_le (p := p) hk
  have hb1 : 1 ≤ 2 * exponent p k := by have := exponent_pos (p := p) (k := k); omega
  have hV := cor_scalar_card_eq (p := p) hk
  have hq6 := le_fieldOrder (p := p) (k := k) hp
  have hqle := fieldOrder_le (p := p) hk
  generalize Fintype.card (B0126.Network.scalarNetwork p k).V = V at hV ⊢
  generalize 2 * exponent p k = b at hb hb1 hV
  generalize Fintype.card (network p k).E = E at hqE hES hV
  generalize Fintype.card (network p k).S = S at hES hV
  generalize fieldOrder p k = q at hqE hES hq6 hqle
  have hy : q ^ (k + 1) ≤ b * E := hqE.trans (Nat.le_mul_of_pos_left E hb1)
  have hyz : 2 * (b * E + b * S) ≤ 2 * (27 * k * q ^ (k + 1)) := by
    calc 2 * (b * E + b * S) = b * (2 * (E + S)) := by ring
      _ ≤ (6 * k) * (9 * q ^ (k + 1)) := Nat.mul_le_mul hb hES
      _ = 2 * (27 * k * q ^ (k + 1)) := by ring
  generalize b * E = y at hy hyz hV
  generalize b * S = z at hyz hV
  have hlow : (q ^ (k + 1)) * (q ^ (k + 1)) ≤ V := by
    have := Nat.mul_le_mul hy hy
    rw [hV]
    nlinarith [Nat.zero_le (y * z), Nat.zero_le (z * z), Nat.zero_le (y * y)]
  have hup : V ≤ 26244 * (k * q ^ (k + 1)) ^ 2 := by
    have h1 : V ≤ 36 * ((y + z) * (y + z)) := by
      rw [hV]
      nlinarith [Nat.le_mul_self (y + z), Nat.zero_le ((y + z) * z)]
    have h2 : y + z ≤ 27 * k * q ^ (k + 1) := by omega
    have h3 := Nat.mul_le_mul h2 h2
    calc V ≤ 36 * ((y + z) * (y + z)) := h1
      _ ≤ 36 * ((27 * k * q ^ (k + 1)) * (27 * k * q ^ (k + 1))) := Nat.mul_le_mul_left _ h3
      _ = 26244 * (k * q ^ (k + 1)) ^ 2 := by ring
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by
    have : 0 < k ^ 6 := pow_pos (by omega) 6
    exact_mod_cast lt_of_lt_of_le this hq6
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlowR : ((q : ℝ) ^ (k + 1)) * ((q : ℝ) ^ (k + 1)) ≤ V := by exact_mod_cast hlow
  have hupR : (V : ℝ) ≤ 26244 * ((k : ℝ) * (q : ℝ) ^ (k + 1)) ^ 2 := by exact_mod_cast hup
  have hq6R : (k : ℝ) ^ 6 ≤ q := by exact_mod_cast hq6
  have hqleR : (q : ℝ) ≤ (p : ℝ) ^ 2 * (k : ℝ) ^ 6 := by exact_mod_cast hqle
  have hlq6 : 6 * Real.log k ≤ Real.log q := by
    have := Real.log_le_log (pow_pos hk0 6) hq6R
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlqp : Real.log q ≤ 2 * Real.log p + 6 * Real.log k := by
    have := Real.log_le_log hq0 hqleR
    rwa [Real.log_mul (pow_pos hp0 2).ne' (pow_pos hk0 6).ne', Real.log_pow, Real.log_pow,
      Nat.cast_ofNat, Nat.cast_ofNat] at this
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hpq : (0 : ℝ) < (q : ℝ) ^ (k + 1) := pow_pos hq0 _
  constructor
  · have h1 := Real.log_le_log (mul_pos hpq hpq) hlowR
    rw [Real.log_mul hpq.ne' hpq.ne', Real.log_pow] at h1
    push_cast at h1
    have hlq0 : 0 ≤ Real.log q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlq6 hk0.le]
  · have hV0 : (0 : ℝ) < V := lt_of_lt_of_le (mul_pos hpq hpq) hlowR
    have h1 := Real.log_le_log hV0 hupR
    rw [Real.log_mul (by norm_num) (pow_pos (mul_pos hk0 hpq) 2).ne', Real.log_pow,
      Real.log_mul hk0.ne' hpq.ne', Real.log_pow] at h1
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_left hlqp (show (0 : ℝ) ≤ k + 1 by linarith)]

theorem cor_scalar_size_uniform (hk : 2 ≤ k) :
    Real.log (Fintype.card (B0126.Network.scalarNetwork p k).V) ≤
      (53 / 2 + 6 * (Real.log p / Real.log 2)) * (k * Real.log k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := (log_card_scalarNetwork (p := p) hk).2
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  have h15 : Real.log 26244 ≤ 15 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (show (26244 : ℝ) ≤ 2 ^ 15 by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hr : Real.log p ≤ Real.log p / Real.log 2 * Real.log k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlk hlp
  have hr' := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 6 * k by linarith)
  have hkk : 0 ≤ ((29 / 2) * k - 29) * Real.log k :=
    mul_nonneg (by linarith) (hl2.le.trans hlk)
  have hpk := mul_le_mul_of_nonneg_left (show (4 : ℝ) * k + 4 ≤ 6 * k by linarith) hlp
  nlinarith

theorem cor_scalar_size_limit (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ => Real.log (Fintype.card (B0126.Network.scalarNetwork p k).V) /
      (k * Real.log k)) atTop (𝓝 12) := by
  set T : ℕ → ℝ := fun k => 12 + 14 * (k : ℝ)⁻¹ + (4 + 4 * (k : ℝ)⁻¹) *
    (Real.log p / Real.log k) + Real.log 26244 / Real.log k * (k : ℝ)⁻¹ with hT
  have hlim : Tendsto T atTop (𝓝 12) := by
    have h := (((tendsto_const_nhds (x := (12 : ℝ))).add
      (B0126.LogRatio.tendsto_inv_natCast.const_mul 14)).add
      (((tendsto_const_nhds (x := (4 : ℝ))).add
        (B0126.LogRatio.tendsto_inv_natCast.const_mul 4)).mul
        (B0126.LogRatio.tendsto_const_div_log (Real.log p)))).add
      ((B0126.LogRatio.tendsto_const_div_log (Real.log 26244)).mul
        B0126.LogRatio.tendsto_inv_natCast)
    have e : (12 : ℝ) + 14 * 0 + (4 + 4 * 0) * 0 + 0 * 0 = 12 := by norm_num
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [le_div_iff₀ (mul_pos hk0 hl)]
    exact (log_card_scalarNetwork hk).1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hk0' : (k : ℝ) ≠ 0 := hk0.ne'
    have hl' : Real.log k ≠ 0 := hl.ne'
    rw [div_le_iff₀ (mul_pos hk0 hl)]
    refine (log_card_scalarNetwork hk).2.trans (le_of_eq ?_)
    simp only [hT]
    field_simp
    ring

end

end

end P0017Scalar
