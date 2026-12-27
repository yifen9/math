module

public import P0028.Theorems

@[expose] public section

namespace P0028

open B0039 B0039.Statements Filter Topology

noncomputable section

def KraftRealization (K : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (c : V → V → ℝ),
    (∀ x y, c x y = c y x) → (∀ x y, x ≠ y → 1 ≤ c x y) → (∀ x, 0 ≤ c x x) →
    (∀ x, ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1) →
    ∃ (X : HadamardSpace) (f : V → X), (∀ x y, x ≠ y → dist (f x) (f y) ^ 2 ≤ c x y) ∧
      ∀ x, ∑ y, (2 : ℝ) ^ (-K * dist (f x) (f y) ^ 2) ≤ (2 : ℝ) ^ K

theorem kraftRealization_of_comparison {C : ℝ} (hCpos : 0 < C)
    (hC : PairLawComparison C) : KraftRealization (4 * max C (1 / 4)) := by
  intro V _ _ _ c hsymm hone hdiag hkraft
  exact uniform_selection (lt_of_lt_of_le hCpos (le_max_left C (1 / 4)))
    (pairLawComparison_mono hC (le_max_left C (1 / 4))) c hsymm hone hdiag hkraft

section Sum

variable (W : ℕ → HadamardSpace) (o : ∀ j, W j)

def finSum (n : ℕ) : HadamardSpace :=
  prodSpace (fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => one_pos) fun i => W i.val

def finBase (n : ℕ) : finSum W n :=
  (⟨fun i => o i.val⟩ : WProd (fun _ : Fin (n + 1) => (1 : ℝ)) fun i => W i.val)

def finIns {n : ℕ} (a : Fin (n + 1)) (x : W a.val) : finSum W n :=
  (⟨Function.update (fun i => o i.val) a x⟩ :
    WProd (fun _ : Fin (n + 1) => (1 : ℝ)) fun i => W i.val)

theorem dist_finIns_sq {n : ℕ} (a : Fin (n + 1)) (x y : W a.val) :
    dist (finIns W o a x) (finIns W o a y) ^ 2 = dist x y ^ 2 := by
  refine (prodSpace_dist_sq (fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => one_pos)
    (fun i => W i.val) (finIns W o a x) (finIns W o a y)).trans ?_
  rw [Fintype.sum_eq_single a]
  · show 1 * dist (Function.update (fun i => o i.val) a x a)
      (Function.update (fun i => o i.val) a y a) ^ 2 = _
    rw [Function.update_self, Function.update_self, one_mul]
  · intro i hi
    show 1 * dist (Function.update (fun i => o i.val) a x i)
      (Function.update (fun i => o i.val) a y i) ^ 2 = 0
    rw [Function.update_of_ne hi, Function.update_of_ne hi, dist_self]
    simp

theorem dist_finIns_base_sq {n : ℕ} (a : Fin (n + 1)) (x : W a.val) :
    dist (finIns W o a x) (finBase W o n) ^ 2 = dist x (o a.val) ^ 2 := by
  refine (prodSpace_dist_sq (fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => one_pos)
    (fun i => W i.val) (finIns W o a x) (finBase W o n)).trans ?_
  rw [Fintype.sum_eq_single a]
  · show 1 * dist (Function.update (fun i => o i.val) a x a) (o a.val) ^ 2 = _
    rw [Function.update_self, one_mul]
  · intro i hi
    show 1 * dist (Function.update (fun i => o i.val) a x i) (o i.val) ^ 2 = 0
    rw [Function.update_of_ne hi, dist_self]
    simp

theorem dist_finIns {n : ℕ} (a : Fin (n + 1)) (x y : W a.val) :
    dist (finIns W o a x) (finIns W o a y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (dist_finIns_sq W o a x y)

theorem dist_finIns_base {n : ℕ} (a : Fin (n + 1)) (x : W a.val) :
    dist (finIns W o a x) (finBase W o n) = dist x (o a.val) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (dist_finIns_base_sq W o a x)

def seqIns (j : ℕ) (x : W j) (n : ℕ) : finSum W n :=
  if h : j < n + 1 then finIns W o ⟨j, h⟩ x else finBase W o n

theorem dist_seqIns_base_le (j : ℕ) (x : W j) (n : ℕ) :
    dist (seqIns W o j x n) (finBase W o n) ≤ dist x (o j) := by
  rw [seqIns]
  split_ifs with h
  · exact le_of_eq (dist_finIns_base W o ⟨j, h⟩ x)
  · rw [dist_self]
    exact dist_nonneg

def sumSpace : HadamardSpace := ultraSpace (finSum W) (finBase W o)

def sumIns (j : ℕ) (x : W j) : sumSpace W o :=
  ULim.mk (p := finBase W o) ⟨seqIns W o j x, ⟨dist x (o j), dist_seqIns_base_le W o j x⟩⟩

theorem dist_sumIns (j : ℕ) (x y : W j) :
    dist (sumIns W o j x) (sumIns W o j y) = dist x y := by
  have h1 : Tendsto (fun n => dist (seqIns W o j x n) (seqIns W o j y n)) (uf : Filter ℕ)
      (𝓝 (dist x y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_ge_atTop j).filter_mono uf_le_atTop] with n hn
    have h : j < n + 1 := by omega
    rw [seqIns, seqIns, dite_eq_left h, dite_eq_left h]
    exact (dist_finIns W o ⟨j, h⟩ x y).symm
  show dist (ULim.mk (p := finBase W o) ⟨seqIns W o j x, _⟩)
    (ULim.mk (p := finBase W o) ⟨seqIns W o j y, _⟩) = dist x y
  rw [ULim.dist_mk]
  exact BSeq.dist_eq_of_tendsto h1

end Sum

section Graph

variable {d : ℕ} (G : RegMultigraph d)

def graphCost (x y : G.V) : ℝ :=
  if x = y then 0 else if 0 < G.adj x y then Real.logb 2 (2 * d)
    else Real.logb 2 (2 * Fintype.card G.V)

theorem graphCost_symm (x y : G.V) : graphCost G x y = graphCost G y x := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [graphCost, graphCost, ite_eq_right hxy, ite_eq_right (Ne.symm hxy), G.symm x y]

theorem one_le_logb_two_mul {t : ℝ} (ht : 1 ≤ t) : 1 ≤ Real.logb 2 (2 * t) := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

theorem one_le_graphCost (hd : 0 < d) (x y : G.V) (hxy : x ≠ y) : 1 ≤ graphCost G x y := by
  rw [graphCost, ite_eq_right hxy]
  split_ifs
  · exact one_le_logb_two_mul (by exact_mod_cast hd)
  · exact one_le_logb_two_mul (by exact_mod_cast Fintype.card_pos)

theorem graphCost_self (x : G.V) : 0 ≤ graphCost G x x := by
  simp [graphCost]

theorem two_rpow_neg_logb {t : ℝ} (ht : 0 < t) : (2 : ℝ) ^ (-Real.logb 2 t) = t⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ht]

theorem graphCost_term_le (hd : 0 < d) (x y : G.V) (hxy : x ≠ y) :
    (2 : ℝ) ^ (-graphCost G x y) ≤
      (G.adj x y : ℝ) / (2 * d) + 1 / (2 * Fintype.card G.V) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < Fintype.card G.V := by exact_mod_cast Fintype.card_pos
  have h1 : 0 ≤ (G.adj x y : ℝ) / (2 * d) := by positivity
  have h2 : 0 ≤ 1 / (2 * (Fintype.card G.V : ℝ)) := by positivity
  rw [graphCost, ite_eq_right hxy]
  split_ifs with ha
  · rw [two_rpow_neg_logb (by linarith)]
    have ha' : (1 : ℝ) ≤ G.adj x y := by exact_mod_cast ha
    have h3 : (2 * (d : ℝ))⁻¹ ≤ (G.adj x y : ℝ) / (2 * d) := by
      rw [inv_eq_one_div]
      gcongr
    linarith
  · rw [two_rpow_neg_logb (by linarith), inv_eq_one_div]
    linarith

theorem graphCost_kraft (hd : 0 < d) (x : G.V) :
    ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-graphCost G x y) ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < Fintype.card G.V := by exact_mod_cast Fintype.card_pos
  calc ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-graphCost G x y)
      ≤ ∑ y ∈ Finset.univ.erase x,
          ((G.adj x y : ℝ) / (2 * d) + 1 / (2 * Fintype.card G.V)) :=
        Finset.sum_le_sum fun y hy => graphCost_term_le G hd x y (Finset.ne_of_mem_erase hy).symm
    _ ≤ ∑ y, ((G.adj x y : ℝ) / (2 * d) + 1 / (2 * Fintype.card G.V)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x _)
          fun _ _ _ => by positivity
    _ = 1 := by
        have hrow : ∑ y, (G.adj x y : ℝ) = d := by exact_mod_cast G.row_sum x
        have e1 : ∑ y, (G.adj x y : ℝ) / (2 * d) = 1 / 2 := by
          rw [← Finset.sum_div, hrow,
            div_eq_div_iff (by linarith : (0 : ℝ) < 2 * d).ne' (by norm_num)]
          ring
        have e2 : ∑ _y : G.V, 1 / (2 * (Fintype.card G.V : ℝ)) = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
            div_eq_div_iff (by linarith : (0 : ℝ) < 2 * Fintype.card G.V).ne' (by norm_num)]
          ring
        rw [Finset.sum_add_distrib, e1, e2]
        norm_num

end Graph

theorem mean_sq_dist_gt {V : Type} [Fintype V] [Nonempty V] {Y : Type} [MetricSpace Y]
    (g : V → Y) {K M : ℝ} (hK : 0 < K)
    (hrow : ∀ u, ∑ v, (2 : ℝ) ^ (-K * dist (g u) (g v) ^ 2) ≤ (2 : ℝ) ^ K)
    (hn : Real.log 2 * K * (1 + M) < Real.log (Fintype.card V)) (u : V) :
    (Fintype.card V : ℝ) * M < ∑ v, dist (g u) (g v) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  set L : ℝ := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  set s := ∑ v, dist (g u) (g v) ^ 2 with hsdef
  have hw : ∑ _v : V, 1 / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef]
    exact mul_one_div_cancel hn0.ne'
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : V => 1 / n)
    (p := fun v => L * (-K * dist (g u) (g v) ^ 2)) (fun _ _ => (one_div_pos.2 hn0).le)
    hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have e1 : ∀ v, 1 / n * (L * (-K * dist (g u) (g v) ^ 2)) =
      (-(L * K) / n) * dist (g u) (g v) ^ 2 := fun v => by ring
  simp only [e1, ← Finset.mul_sum, ← hsdef] at hJ
  have hr := hrow u
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hLdef] at hr
  have h2 : Real.exp (-(L * K) / n * s) ≤ 1 / n * Real.exp (L * K) := by
    refine hJ.trans ?_
    exact mul_le_mul_of_nonneg_left hr (one_div_pos.2 hn0).le
  have h3 : n * Real.exp (-(L * K) / n * s) ≤ Real.exp (L * K) := by
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    rwa [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at this
  have h4 := Real.log_le_log (mul_pos hn0 (Real.exp_pos _)) h3
  rw [Real.log_mul hn0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h4
  have h5 : -(L * K) / n * s = -(L * K) * (s / n) := by ring
  rw [h5] at h4
  have h6 : L * K * M < L * K * (s / n) := by nlinarith
  have h7 : M < s / n := lt_of_mul_lt_mul_left h6 (mul_pos hL hK).le
  rw [lt_div_iff₀ hn0] at h7
  linarith

theorem poincare_violation {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) {Y : Type}
    [MetricSpace Y] (g : G.V → Y) {K : ℝ} (hK : 0 < K) (γ : ℝ)
    (hedge : ∀ u v, u ≠ v → 0 < G.adj u v → dist (g u) (g v) ^ 2 ≤ Real.logb 2 (2 * d))
    (hrow : ∀ u, ∑ v, (2 : ℝ) ^ (-K * dist (g u) (g v) ^ 2) ≤ (2 : ℝ) ^ K)
    (hn : Real.log 2 * K * (1 + max 0 γ * Real.logb 2 (2 * d)) <
      Real.log (Fintype.card G.V)) :
    γ * (∑ u, ∑ v, (G.adj u v : ℝ) * dist (g u) (g v) ^ 2) /
        ((Fintype.card G.V : ℝ) * d) <
      (∑ u, ∑ v, dist (g u) (g v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card G.V : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set l := Real.logb 2 (2 * (d : ℝ)) with hldef
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  set M := max 0 γ * l with hMdef
  have hA : ∀ u, n * M < ∑ v, dist (g u) (g v) ^ 2 := fun u =>
    mean_sq_dist_gt g hK hrow hn u
  have hB : n * (n * M) < ∑ u, ∑ v, dist (g u) (g v) ^ 2 := by
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hA u
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef] at this
  have hL : M < (∑ u, ∑ v, dist (g u) (g v) ^ 2) / n ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hn0 2)]
    nlinarith
  set S := ∑ u, ∑ v, (G.adj u v : ℝ) * dist (g u) (g v) ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hS : S ≤ n * d * l := by
    have h1 : S ≤ ∑ u, ∑ v, (G.adj u v : ℝ) * l := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases huv : u = v
      · rw [huv, dist_self]
        have : (0 : ℝ) ≤ G.adj v v := by positivity
        nlinarith
      · rcases Nat.eq_zero_or_pos (G.adj u v) with h0 | hpos
        · rw [h0]
          simp
        · exact mul_le_mul_of_nonneg_left (hedge u v huv hpos) (by positivity)
    have h2 : ∀ u, ∑ v, (G.adj u v : ℝ) * l = d * l := fun u => by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast G.row_sum u
    rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hndef] at h1
    linarith
  have ht : S / (n * d) ≤ l := by
    rw [div_le_iff₀ (mul_pos hn0 hd')]
    linarith
  have ht0 : 0 ≤ S / (n * d) := div_nonneg hS0 (mul_pos hn0 hd').le
  have hR : γ * S / (n * d) ≤ M := by
    rw [mul_div_assoc]
    calc γ * (S / (n * d)) ≤ max 0 γ * (S / (n * d)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
      _ ≤ M := mul_le_mul_of_nonneg_left ht (le_max_left _ _)
  linarith

theorem noHadamardExpanders_of_kraftRealization {K : ℝ} (hK : 0 < K)
    (h : KraftRealization K) : NoHadamardExpanders := by
  intro d hd G hG
  have hc := fun k => h (G k).V (graphCost (G k)) (graphCost_symm (G k))
    (one_le_graphCost (G k) hd) (graphCost_self (G k)) (graphCost_kraft (G k) hd)
  choose X f hf1 hf2 using hc
  let o : ∀ k, X k := fun k => f k (Classical.arbitrary _)
  refine ⟨sumSpace X o, fun γ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt
    (Real.exp (Real.log 2 * K * (1 + max 0 γ * Real.logb 2 (2 * d))))
  obtain ⟨k, hk⟩ := (hG.eventually_ge_atTop N).exists
  refine ⟨k, fun hP => ?_⟩
  have h1 := hP (fun v => sumIns X o k (f k v))
  simp only [dist_sumIns] at h1
  have hcard : (0 : ℝ) < Fintype.card (G k).V := by exact_mod_cast Fintype.card_pos
  have hn : Real.log 2 * K * (1 + max 0 γ * Real.logb 2 (2 * d)) <
      Real.log (Fintype.card (G k).V) := by
    rw [Real.lt_log_iff_exp_lt hcard]
    exact lt_of_lt_of_le hN (by exact_mod_cast hk)
  have hedge : ∀ u v, u ≠ v → 0 < (G k).adj u v →
      dist (f k u) (f k v) ^ 2 ≤ Real.logb 2 (2 * d) := by
    intro u v huv ha
    have := hf1 k u v huv
    rwa [graphCost, ite_eq_right huv, ite_eq_left ha] at this
  exact not_le_of_gt (poincare_violation hd (G k) (f k) hK γ hedge (hf2 k) hn) h1

theorem cor_three_conditions :
    (NoHadamardExpanders ↔ ∃ C : ℝ, 0 < C ∧ PairLawComparison C) ∧
      (NoHadamardExpanders ↔ ∃ K : ℝ, 1 ≤ K ∧ KraftRealization K) := by
  have hback : ∀ C : ℝ, 0 < C → PairLawComparison C → NoHadamardExpanders :=
    fun C hCpos hC => noHadamardExpanders_of_kraftRealization
      (by have := le_max_right C (1 / 4); linarith) (kraftRealization_of_comparison hCpos hC)
  refine ⟨⟨exists_pairLawComparison, fun ⟨C, hCpos, hC⟩ => hback C hCpos hC⟩,
    ⟨fun hH => ?_, fun ⟨K, hK, hKr⟩ => noHadamardExpanders_of_kraftRealization
      (by linarith) hKr⟩⟩
  obtain ⟨C, hCpos, hC⟩ := exists_pairLawComparison hH
  exact ⟨4 * max C (1 / 4), by have := le_max_right C (1 / 4); linarith,
    kraftRealization_of_comparison hCpos hC⟩

section Star

def starLaw (n : ℕ) : Option (Fin n) × Option (Fin n) → ℝ :=
  fun p => if p.1 = none ∧ p.2 ≠ none then 1 / n else 0

def symStar (n : ℕ) : Option (Fin n) × Option (Fin n) → ℝ :=
  fun p => (starLaw n p + starLaw n p.swap) / 2

theorem starLaw_none_none (n : ℕ) : starLaw n (none, none) = 0 := by simp [starLaw]

theorem starLaw_none_some (n : ℕ) (j : Fin n) : starLaw n (none, some j) = 1 / n := by
  simp [starLaw]

theorem starLaw_some (n : ℕ) (i : Fin n) (y : Option (Fin n)) : starLaw n (some i, y) = 0 := by
  simp [starLaw]

theorem symStar_none_none (n : ℕ) : symStar n (none, none) = 0 := by
  unfold symStar
  rw [Prod.swap_prod_mk, starLaw_none_none]
  norm_num

theorem symStar_none_some (n : ℕ) (j : Fin n) : symStar n (none, some j) = 1 / (2 * n) := by
  unfold symStar
  rw [Prod.swap_prod_mk, starLaw_none_some, starLaw_some]
  ring

theorem symStar_some_none (n : ℕ) (i : Fin n) : symStar n (some i, none) = 1 / (2 * n) := by
  unfold symStar
  rw [Prod.swap_prod_mk, starLaw_none_some, starLaw_some]
  ring

theorem symStar_some_some (n : ℕ) (i j : Fin n) : symStar n (some i, some j) = 0 := by
  unfold symStar
  rw [Prod.swap_prod_mk, starLaw_some, starLaw_some]
  norm_num

theorem sum_starLaw_none {n : ℕ} (hn : 0 < n) : ∑ y, starLaw n (none, y) = 1 := by
  have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  rw [Fintype.sum_option, starLaw_none_none, zero_add]
  simp only [starLaw_none_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination hinv

theorem sum_starLaw_some (n : ℕ) (i : Fin n) : ∑ y, starLaw n (some i, y) = 0 := by
  simp only [starLaw_some, Finset.sum_const_zero]

theorem sum_symStar_none {n : ℕ} (hn : 0 < n) : ∑ y, symStar n (none, y) = 1 / 2 := by
  have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  rw [Fintype.sum_option, symStar_none_none, zero_add]
  simp only [symStar_none_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (1 / 2 : ℝ) * hinv

theorem sum_symStar_some (n : ℕ) (i : Fin n) : ∑ y, symStar n (some i, y) = 1 / (2 * n) := by
  rw [Fintype.sum_option, symStar_some_none]
  simp only [symStar_some_some]
  rw [Finset.sum_const_zero, add_zero]

theorem isLaw_starLaw {n : ℕ} (hn : 0 < n) : IsLaw (starLaw n) := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold starLaw
    split_ifs
    · positivity
    · exact le_rfl
  · rw [Fintype.sum_prod_type, Fintype.sum_option, sum_starLaw_none hn]
    simp only [sum_starLaw_some, Finset.sum_const_zero, add_zero]

theorem condEntropy_starLaw {n : ℕ} (hn : 0 < n) :
    condEntropy (starLaw n) = Real.log n / Real.log 2 := by
  have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')
  have hB : ∀ y, (if ∑ y', starLaw n (none, y') = 0 then 0 else
      (∑ y', starLaw n (none, y')) *
        Real.negMulLog (starLaw n (none, y) / ∑ y', starLaw n (none, y')) / Real.log 2) =
      Real.negMulLog (starLaw n (none, y)) / Real.log 2 := fun y => by
    rw [sum_starLaw_none hn, ite_eq_right one_ne_zero, one_mul, div_one]
  have hA : ∀ (i : Fin n) y, (if ∑ y', starLaw n (some i, y') = 0 then 0 else
      (∑ y', starLaw n (some i, y')) *
        Real.negMulLog (starLaw n (some i, y) / ∑ y', starLaw n (some i, y')) / Real.log 2) =
      0 := fun i y => by
    rw [sum_starLaw_some, ite_eq_left rfl]
  unfold condEntropy
  rw [Fintype.sum_option, Finset.sum_congr rfl fun y _ => hB y,
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => hA i y, add_zero,
    Fintype.sum_option, starLaw_none_none, Real.negMulLog_zero, zero_div, zero_add]
  simp only [starLaw_none_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog,
    one_div, Real.log_inv]
  linear_combination (Real.log n / Real.log 2) * hinv

theorem condEntropy_symm_starLaw {n : ℕ} (hn : 0 < n) :
    condEntropy (fun p => (starLaw n p + starLaw n p.swap) / 2) =
      Real.log n / Real.log 2 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'
  have hq0 : 1 / (2 * (n : ℝ)) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hn')
  show condEntropy (symStar n) = _
  have hB : ∀ y, (if ∑ y', symStar n (none, y') = 0 then 0 else
      (∑ y', symStar n (none, y')) *
        Real.negMulLog (symStar n (none, y) / ∑ y', symStar n (none, y')) / Real.log 2) =
      1 / 2 * Real.negMulLog (symStar n (none, y) / (1 / 2)) / Real.log 2 := fun y => by
    rw [sum_symStar_none hn, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hA : ∀ (i : Fin n) y, (if ∑ y', symStar n (some i, y') = 0 then 0 else
      (∑ y', symStar n (some i, y')) *
        Real.negMulLog (symStar n (some i, y) / ∑ y', symStar n (some i, y')) / Real.log 2) =
      0 := by
    intro i y
    rw [sum_symStar_some, ite_eq_right hq0]
    cases y with
    | none => rw [symStar_some_none, div_self hq0, Real.negMulLog_one, mul_zero, zero_div]
    | some j => rw [symStar_some_some, zero_div, Real.negMulLog_zero, mul_zero, zero_div]
  have e : 1 / (2 * (n : ℝ)) / (1 / 2) = (n : ℝ)⁻¹ := by ring
  unfold condEntropy
  rw [Fintype.sum_option, Finset.sum_congr rfl fun y _ => hB y,
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => hA i y, add_zero,
    Fintype.sum_option, symStar_none_none, zero_div, Real.negMulLog_zero, mul_zero, zero_div,
    zero_add]
  simp only [symStar_none_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e, Real.negMulLog,
    Real.log_inv]
  linear_combination (Real.log n / Real.log 2 / 2) * hinv

theorem one_le_of_pairLawComparison {C : ℝ} (hC : PairLawComparison C) : 1 ≤ C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / (1 - C))
  have hm' : 2 * C < (m : ℝ) * (1 - C) := by
    rwa [div_lt_iff₀ (by linarith)] at hm
  have hn : 0 < 2 ^ m := pow_pos two_pos m
  have h := hC (Option (Fin (2 ^ m))) (starLaw (2 ^ m)) (starLaw (2 ^ m)) 1 (isLaw_starLaw hn)
    (isLaw_starLaw hn) zero_le_one (fun X f => le_of_eq (one_mul _).symm)
  rw [condEntropy_starLaw hn, condEntropy_symm_starLaw hn] at h
  have hL : Real.log ((2 ^ m : ℕ) : ℝ) / Real.log 2 = m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_assoc,
      div_self (Real.log_pos one_lt_two).ne', mul_one]
  rw [hL] at h
  nlinarith

end Star

end

end P0028
