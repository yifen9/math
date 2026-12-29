module

public import P0036Cayley.Corollaries

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open Real SimpleGraph
open scoped NNReal

theorem distortion_of_network_ball_chord (N : Network) [Nonempty N.S] {M : ℕ} (ι : N.V → Fin M)
    (hι : Function.Injective ι) {ℓ : ℝ} {m r : ℕ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π)
    (hG : N.underlyingGraph.Connected)
    (hcyc : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length)
    (hm : 2 * π ≤ ℓ * m)
    (hpath : ∀ i (q : N.underlyingGraph.Walk (N.src i) (N.snk i)), r ≤ q.length)
    (hr : π ≤ ℓ * r) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i)
    (hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsUnitConeBall N.underlyingGraph ℓ X ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          (Fintype.card N.S : ℝ) ≤ L * Real.sin (ℓ / 2) * Fintype.card N.E := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty N.S›
  have hdart : ∀ v, ∃ d : N.underlyingGraph.Dart, d.fst = v := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
      by_cases h : N.src i₀ = v
      · exact ⟨N.snk i₀, fun h' => hterm i₀ (h.trans h'.symm)⟩
      · exact ⟨N.src i₀, h⟩
    obtain ⟨q⟩ := hG.preconnected v u
    rcases q with _ | ⟨h, q⟩
    · exact absurd rfl hu
    · exact ⟨⟨(v, _), h⟩, rfl⟩
  have : Nonempty N.V := ⟨N.src i₀⟩
  obtain ⟨X, hX, hXc, y, hcat, hdim, hpieces, hball, hyd⟩ :=
    exists_cone_points_ball (w := fun _ _ => ℓ) hG (fun _ _ _ => ⟨hℓ0, rfl⟩)
      (fun v c hc => by
        rw [dartWalkLength_const]
        have h := hcyc v c hc
        have h' : (m : ℝ) ≤ c.length := by exact_mod_cast h
        nlinarith)
      (fun d => le_weightedDist_const hℓ0.le hG d.adj.ne) (fun _ => hℓπ) hdart
  have hy1 : ∀ u v, dist (y u 1) (y v 1) =
      √(2 - 2 * Real.cos (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))) := by
    intro u v
    rw [hyd u v 1 1 le_rfl le_rfl]
    congr 1
    push_cast
    ring
  have hlow : ∀ u v (a b : ℝ≥0), a ≤ 1 → b ≤ 1 → |(a : ℝ) - b| ≤ dist (y u a) (y v b) := by
    intro u v a b ha hb
    rw [hyd u v a b ha hb]
    apply Real.abs_le_sqrt
    have hcos := Real.cos_le_one (min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v))
    have hab : (0 : ℝ) ≤ a * b := mul_nonneg a.2 b.2
    nlinarith
  set v₀ := N.src i₀
  let ρ : Fin M → ℝ≥0 := fun i => ⟨1 / (((i : ℕ) : ℝ) + 2), by positivity⟩
  have hρ : ∀ i, (ρ i : ℝ) = 1 / (((i : ℕ) : ℝ) + 2) := fun _ => rfl
  have hρle : ∀ i, (ρ i : ℝ) ≤ 1 / 2 := by
    intro i
    rw [hρ]
    have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ1 : ∀ i, ρ i ≤ 1 := by
    intro i
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    linarith [hρle i]
  let x : Fin M → X := fun i => if h : ∃ v, ι v = i then y h.choose 1 else y v₀ (ρ i)
  have hxι : ∀ v, x (ι v) = y v 1 := by
    intro v
    have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
    show (if h : ∃ v', ι v' = ι v then y h.choose 1 else y v₀ (ρ (ι v))) = y v 1
    rw [dite_eq_left h, hι h.choose_spec]
  have hxn : ∀ i, (¬∃ v, ι v = i) → x i = y v₀ (ρ i) := fun i h => dite_eq_right h
  have hsess : ∀ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) = 2 := by
    intro i
    rw [hxι, hxι, hy1, min_eq_left (hr.trans (mul_le_weightedDist_const hℓ0.le hG (hpath i))),
      Real.cos_pi, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hedge : ∀ e, dist (x (ι (N.ends e).1)) (x (ι (N.ends e).2)) ≤ 2 * Real.sin (ℓ / 2) := by
    intro e
    rw [hxι, hxι, hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) (N.ends e).1 (N.ends e).2)
    have hθ0 : 0 ≤ θ := le_min pi_pos.le (weightedDist_nonneg (fun _ _ _ => ⟨hℓ0, rfl⟩) hG _ _)
    have hθℓ : θ ≤ ℓ := (min_le_right _ _).trans (weightedDist_le_of_adj
      (fun _ _ _ => ⟨hℓ0, rfl⟩) (N.adj_of_ends (hloop e)))
    have hcos : Real.cos ℓ ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hℓπ.le hθℓ
    have hsin : 0 ≤ Real.sin (ℓ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hid : (2 * Real.sin (ℓ / 2)) ^ 2 = 2 - 2 * Real.cos ℓ := by
      have h1 := Real.cos_two_mul (ℓ / 2)
      have h2 := Real.sin_sq_add_cos_sq (ℓ / 2)
      rw [show 2 * (ℓ / 2) = ℓ by ring] at h1
      linear_combination 4 * h2 + 2 * h1
    calc √(2 - 2 * Real.cos θ) ≤ √((2 * Real.sin (ℓ / 2)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sin (ℓ / 2) := Real.sqrt_sq (by linarith)
  have hvert : ∀ u v, u ≠ v → 0 < dist (y u 1) (y v 1) := by
    intro u v hne
    rw [hy1]
    set θ := min π (weightedDist N.underlyingGraph (fun _ _ => ℓ) u v)
    have hθ0 : 0 < θ := lt_min pi_pos (hℓ0.trans_le (le_weightedDist_const hℓ0.le hG hne))
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_left _ _) hθ0
    rw [Real.cos_zero] at hcos
    exact Real.sqrt_pos.mpr (by linarith)
  refine ⟨X, hX, hXc, x, hcat, hdim, hball, hpieces, fun i j hij => ?_, fun d hd L hL => ?_⟩
  · by_cases hi : ∃ v, ι v = i <;> by_cases hj : ∃ v, ι v = j
    · obtain ⟨v, rfl⟩ := hi
      obtain ⟨v', rfl⟩ := hj
      rw [hxι, hxι] at hij
      by_contra hne
      have h := hvert v v' fun h => hne (by rw [h])
      rw [hij, _root_.dist_self] at h
      exact lt_irrefl _ h
    · obtain ⟨v, rfl⟩ := hi
      rw [hxι, hxn j hj] at hij
      have h := hlow v v₀ 1 (ρ j) le_rfl (hρ1 j)
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle j
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · obtain ⟨v, rfl⟩ := hj
      rw [hxι, hxn i hi] at hij
      have h := hlow v₀ v (ρ i) 1 (hρ1 i) le_rfl
      rw [hij, _root_.dist_self, NNReal.coe_one] at h
      have := hρle i
      have h' := (abs_nonpos_iff.1 h)
      linarith
    · rw [hxn i hi, hxn j hj] at hij
      have h := hlow v₀ v₀ (ρ i) (ρ j) (hρ1 i) (hρ1 j)
      rw [hij, _root_.dist_self] at h
      have h' := sub_eq_zero.1 (abs_nonpos_iff.1 h)
      rw [hρ, hρ] at h'
      have h'' : ((i : ℕ) : ℝ) = (j : ℕ) := by
        have hi2 : (0 : ℝ) < ((i : ℕ) : ℝ) + 2 := by positivity
        have hj2 : (0 : ℝ) < ((j : ℕ) : ℝ) + 2 := by positivity
        field_simp at h'
        linarith
      exact Fin.ext (by exact_mod_cast h'')
  · have hQ := hcone d hd
    have hL0 : 0 ≤ L := by
      have h := hL _ _ (hι.ne (hterm i₀))
      rw [hsess] at h
      linarith [h.1, h.2]
    have h1 : 2 * (Fintype.card N.S : ℝ) = ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) := by
      rw [Finset.sum_congr rfl fun i _ => hsess i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    have h2 : ∑ i, dist (x (ι (N.src i))) (x (ι (N.snk i))) ≤
        ∑ i, d (ι (N.src i)) (ι (N.snk i)) :=
      Finset.sum_le_sum fun i _ => (hL _ _ (hι.ne (hterm i))).1
    have h3 : ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) ≤
        ∑ _e : N.E, L * (2 * Real.sin (ℓ / 2)) :=
      Finset.sum_le_sum fun e _ =>
        (hL _ _ (hι.ne (hloop e))).2.trans (mul_le_mul_of_nonneg_left (hedge e) hL0)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith

theorem distortion_of_network_ball_chord_level (N : Network) [Nonempty N.S] {M : ℕ}
    (ι : N.V → Fin M) (hι : Function.Injective ι) {ℓ : ℝ} {m r : ℕ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π)
    (hG : N.underlyingGraph.Connected)
    (hcyc : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length)
    (hm : 2 * π ≤ ℓ * m)
    (hpath : ∀ i (q : N.underlyingGraph.Walk (N.src i) (N.snk i)), r ≤ q.length)
    (hr : π ≤ ℓ * r) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i)
    (hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2))
    (hℓ : ℓ = 2 * π / m) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsUnitConeBall N.underlyingGraph ℓ X ∧
      IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
      ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
        (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
          (Fintype.card N.S : ℝ) / (Fintype.card N.E * Real.sin (π / m)) ≤ L := by
  obtain ⟨X, i1, i2, x, h1, h2, h3, h4, h5, h6⟩ := distortion_of_network_ball_chord N ι hι hℓ0
    hℓπ hG hcyc hm hpath hr hloop hterm hcone
  refine ⟨X, i1, i2, x, h1, h2, h3, h4, h5, fun d hd L hL => ?_⟩
  have hb := h6 d hd L hL
  have hS : (1 : ℝ) ≤ Fintype.card N.S := by exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [hℓ, h, Nat.cast_zero, div_zero] at hℓ0
      exact absurd hℓ0 (lt_irrefl 0)
    · exact_mod_cast h
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    exact Nat.one_le_cast.2 this
  have hℓ2 : ℓ / 2 = π / m := by
    rw [hℓ]
    ring
  have hsin0 : 0 ≤ Real.sin (π / m) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg pi_pos.le hm0.le) (div_le_self pi_pos.le hm1)
  have hE0 : (0 : ℝ) ≤ Fintype.card N.E := Nat.cast_nonneg _
  have e1 : L * Real.sin (ℓ / 2) * Fintype.card N.E =
      L * ((Fintype.card N.E : ℝ) * Real.sin (π / m)) := by
    rw [hℓ2]
    ring
  rw [e1] at hb
  have hD : 0 < (Fintype.card N.E : ℝ) * Real.sin (π / m) := by
    rcases (mul_nonneg hE0 hsin0).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hb
      linarith
  rw [div_le_iff₀ hD]
  linarith

theorem cor_family_level {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
      Fintype.card K = p ^ (2 * Nat.clog p 5) ∧
      ∀ m : ℕ, 3 ≤ m → ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧
        (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧ (∀ v, N.degree v ≤ (p ^ Nat.clog p 5) ^ 2) ∧
        0 < Fintype.card N.S ∧
        Fintype.card N.E ≤ (Fintype.card K * Fintype.card K + 1) * Fintype.card N.S ∧
        Fintype.card N.V ≤ 4 * Fintype.card K ^ (4 * m) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
          IsCycle N.augmentedEnds c v → m ≤ n + 1) ∧ N.CertifiesRate K 1 1 ∧
        N.fractionalFlowRate ≤
          min 1 (ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1))) ∧
        (∀ (K' : Type u) [Field K'] [CharZero K'], N.linearCertificateRate K' ≤
          min 1 (ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)))) ∧
        ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
          (x : Fin (Fintype.card N.V) → X),
          IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
          IsUnitConeBall N.underlyingGraph (2 * π / m) X ∧
          IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
          ∀ d ∈ strassenMetricCone.{u} (Fin (Fintype.card N.V)), ∀ L : ℝ,
            (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
              max 1 (1 / (((Fintype.card K : ℝ) ^ 2 + 1) * Real.sin (π / m))) ≤ L := by
  obtain ⟨K, iK, iKf, iKc, hcard, hfam⟩ := exists_component_family hp
  refine ⟨K, iK, iKf, iKc, hcard, fun m hm => ?_⟩
  obtain ⟨N, hsimple, hconn, hcap, hL, hdeg, hS, hE, hV, hcyc, hC⟩ := hfam m hm
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hS
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hL.2.2.1 i i
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hEr : (Fintype.card N.E : ℝ) ≤
      ((Fintype.card K : ℝ) ^ 2 + 1) * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤
        ((Fintype.card K * Fintype.card K + 1) * Fintype.card N.S : ℕ) := by exact_mod_cast hE
    push_cast at h
    rw [sq]
    exact h
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hcapsum : (∑ e, (N.cap e : ℝ)) = Fintype.card N.E := by
    simp [hcap]
  have hgir : ENNReal.ofReal ((∑ e, (N.cap e : ℝ)) / (((m : ℝ) - 1) * Fintype.card N.S)) ≤
      ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hcapsum, div_le_div_iff₀ (mul_pos hm1 hSr) hm1]
    nlinarith [mul_le_mul_of_nonneg_right hEr hm1.le]
  have hcg := cor_girth_capacity N ℚ m (by omega) hcyc hS
  have hflow : N.fractionalFlowRate ≤
      min 1 (ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1))) :=
    le_min ((B0128.fractionalFlowRate_le_linearCertificateRate N ℚ).trans
      (rate_le_one ℚ hL hcap i₀)) (hcg.1.trans hgir)
  have hrate : ∀ (K' : Type u) [Field K'] [CharZero K'], N.linearCertificateRate K' ≤
      min 1 (ENNReal.ofReal (((Fintype.card K : ℝ) ^ 2 + 1) / ((m : ℝ) - 1))) :=
    fun K' _ _ => le_min (rate_le_one K' hL hcap i₀)
      ((rate_le_girth_capacity N K' m (by omega) hcyc hS).trans hgir)
  let ι : N.V → Fin (Fintype.card N.V) := Fintype.equivFin N.V
  have hι : Function.Injective ι := (Fintype.equivFin N.V).injective
  have hℓ0 : 0 < 2 * π / m := div_pos (by positivity) hm0
  have hℓπ : 2 * π / m < π := by
    rw [div_lt_iff₀ hm0]
    nlinarith [pi_pos]
  have hcyc' : ∀ v (c : N.underlyingGraph.Walk v v), c.IsCycle → m ≤ c.length :=
    fun v c hc => B0082.Network.girth_le_length_of_isCycle N hcyc c hc
  have hmm : 2 * π ≤ 2 * π / m * m := (div_mul_cancel₀ _ hm0.ne').ge
  have hpath : ∀ i (w : N.underlyingGraph.Walk (N.src i) (N.snk i)), m - 1 ≤ w.length :=
    fun i w => by
      have := B0082.Network.girth_le_walk_length_add_one N hcyc i w
      omega
  have hr : π ≤ 2 * π / m * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [pi_pos]
  have hcone : ∀ d ∈ strassenMetricCone.{u} (Fin (Fintype.card N.V)),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite hC hcap
      hsimple.1 hterm hι hd
  have : Nonempty N.S := ⟨i₀⟩
  obtain ⟨X, i1, i2, x, h1, h2, h3, h4, h5, h6⟩ := distortion_of_network_ball_chord N ι hι hℓ0
    hℓπ hconn hcyc' hmm hpath hr hsimple.1 hterm hcone
  have hM2 : 2 ≤ Fintype.card N.V := Fintype.one_lt_card_iff.2 ⟨_, _, hterm i₀⟩
  refine ⟨N, hsimple, hconn, hcap, hL, hdeg, hS, hE, hV, hcyc, hC, hflow, hrate, X, i1, i2, x,
    h1, h2, h3, h4, h5, fun d hd L hL' => ?_⟩
  have hL1 : 1 ≤ L := one_le_of_two_sided hM2 h5 d L hL'
  have hb := h6 d hd L hL'
  have hsin : 0 < Real.sin (π / m) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos pi_pos hm0) (div_lt_self pi_pos (by linarith))
  rw [show 2 * π / m / 2 = π / m by ring] at hb
  refine max_le hL1 ?_
  have hq0 : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 + 1 := by positivity
  rw [div_le_iff₀ (mul_pos hq0 hsin)]
  have h7 : L * Real.sin (π / m) * Fintype.card N.E ≤
      L * Real.sin (π / m) * (((Fintype.card K : ℝ) ^ 2 + 1) * Fintype.card N.S) :=
    mul_le_mul_of_nonneg_left hEr (mul_nonneg (by linarith) hsin.le)
  nlinarith

end P0036Cayley
