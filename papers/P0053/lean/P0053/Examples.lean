module

public import P0053.Profile

@[expose] public section

namespace P0053

open Finset Real B0167 B0167.Statements
open B0118 (IsWeight)

noncomputable section

variable {n : ℕ}

def completeGraphWeight (n : ℕ) (x y : Fin n) : ℝ := if x = y then 0 else (n : ℝ)⁻¹

def indicatorOn (U : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ U then 1 else 0

theorem indicatorOn_of_mem {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) :
    indicatorOn U x = 1 := ite_eq_left hx

theorem indicatorOn_of_notMem {U : Finset (Fin n)} {x : Fin n} (hx : x ∉ U) :
    indicatorOn U x = 0 := ite_eq_right hx

theorem completeGraphWeight_nonneg (x y : Fin n) : 0 ≤ completeGraphWeight n x y := by
  unfold completeGraphWeight
  split_ifs <;> positivity

theorem sum_eq_sum_of_support (U : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ x ∉ U, f x = 0) :
    ∑ x, f x = ∑ x ∈ U, f x :=
  (Finset.sum_subset (subset_univ U) fun x _ hx => hf x hx).symm

theorem sum_sub_sq_eq (g : Fin n → ℝ) :
    ∑ x, ∑ y, (g x - g y) ^ 2 = 2 * n * ∑ x, g x ^ 2 - 2 * (∑ x, g x) ^ 2 := by
  have hrow : ∀ x, ∑ y, (g x - g y) ^ 2 =
      n * g x ^ 2 + ∑ y, g y ^ 2 - 2 * g x * ∑ y, g y := by
    intro x
    rw [Finset.sum_congr rfl fun y _ =>
        (show (g x - g y) ^ 2 = g x ^ 2 + g y ^ 2 - 2 * g x * g y by ring),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem two_mul_sum_ite_lt (g : Fin n → ℝ) :
    2 * ∑ x, ∑ y, (if x < y then (g x - g y) ^ 2 else 0) = ∑ x, ∑ y, (g x - g y) ^ 2 := by
  have hpt : ∀ x y, (if x < y then (g x - g y) ^ 2 else 0) +
      (if y < x then (g y - g x) ^ 2 else 0) = (g x - g y) ^ 2 := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · rw [ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
    · subst h
      simp
    · rw [ite_eq_right (lt_asymm h), ite_eq_left h, zero_add]
      ring
  have hB : (∑ x, ∑ y, if y < x then (g y - g x) ^ 2 else 0) =
      ∑ x, ∑ y, if x < y then (g x - g y) ^ 2 else 0 := Finset.sum_comm
  rw [two_mul]
  nth_rewrite 2 [← hB]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => hpt x y

theorem edgeEnergy_complete (g : Fin n → ℝ) :
    edgeEnergy (completeGraphWeight n) g = (n : ℝ)⁻¹ * (n * ∑ x, g x ^ 2 - (∑ x, g x) ^ 2) := by
  have h1 : edgeEnergy (completeGraphWeight n) g =
      (n : ℝ)⁻¹ * ∑ x, ∑ y, (if x < y then (g x - g y) ^ 2 else 0) := by
    unfold edgeEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x < y
    · rw [ite_eq_left h, ite_eq_left h, completeGraphWeight, ite_eq_right (ne_of_lt h)]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have h2 := two_mul_sum_ite_lt g
  rw [sum_sub_sq_eq] at h2
  have h3 : (∑ x, ∑ y, (if x < y then (g x - g y) ^ 2 else 0)) =
      n * ∑ x, g x ^ 2 - (∑ x, g x) ^ 2 := by linarith
  rw [h1, h3]

theorem cor_complete_eigenvalue (n : ℕ) (U : Finset (Fin n)) (h1 : 1 ≤ U.card) (h2 : U.card < n) :
    dirichletEigenvalue (completeGraphWeight n) U = 1 - U.card / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < U.card := by exact_mod_cast (by omega : 0 < U.card)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  refine le_antisymm ?_ (le_dirichletEigenvalue hx₀ fun g hg hU => ?_)
  · have hS : ∑ x, indicatorOn U x = U.card := by
      rw [sum_eq_sum_of_support U _ fun x hx => indicatorOn_of_notMem hx,
        Finset.sum_congr rfl fun x hx => indicatorOn_of_mem hx, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hQ : ∑ x, indicatorOn U x ^ 2 = U.card := by
      have e : ∑ x, indicatorOn U x ^ 2 = ∑ x ∈ U, indicatorOn U x ^ 2 :=
        sum_eq_sum_of_support U (fun x => indicatorOn U x ^ 2) fun x hx => by
          simp [indicatorOn_of_notMem hx]
      rw [e, Finset.sum_congr rfl fun x hx =>
          (show indicatorOn U x ^ 2 = 1 by rw [indicatorOn_of_mem hx, one_pow]),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hne : indicatorOn U ≠ 0 := fun h => by
      have h0 := congrFun h x₀
      rw [indicatorOn_of_mem hx₀] at h0
      exact one_ne_zero h0
    have hle := dirichletEigenvalue_le (fun i j => completeGraphWeight_nonneg i j) hne
      fun x hx => indicatorOn_of_notMem hx
    rw [edgeEnergy_complete, hS, hQ] at hle
    have e : (n : ℝ)⁻¹ * (n * U.card - (U.card : ℝ) ^ 2) / U.card = 1 - U.card / n := by
      rw [div_eq_iff hk0.ne', mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
      ring
    rw [e] at hle
    exact hle
  · have hQpos := sum_sq_pos hg
    have e1 : ∑ x, g x = ∑ x ∈ U, g x := sum_eq_sum_of_support U g hU
    have e2 : ∑ x, g x ^ 2 = ∑ x ∈ U, g x ^ 2 :=
      sum_eq_sum_of_support U (fun x => g x ^ 2) fun x hx => by simp [hU x hx]
    have hCS : (∑ x, g x) ^ 2 ≤ U.card * ∑ x, g x ^ 2 := by
      rw [e1, e2]
      exact sq_sum_le_card_mul_sum_sq
    rw [edgeEnergy_complete, le_div_iff₀ hQpos]
    have e : (n : ℝ)⁻¹ * (n * ∑ x, g x ^ 2 - (∑ x, g x) ^ 2) =
        ∑ x, g x ^ 2 - (n : ℝ)⁻¹ * (∑ x, g x) ^ 2 := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
    have e' : (1 - (U.card : ℝ) / n) * ∑ x, g x ^ 2 =
        ∑ x, g x ^ 2 - (n : ℝ)⁻¹ * (U.card * ∑ x, g x ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_left hCS (inv_nonneg.2 hn0.le)
    rw [e, e']
    linarith

theorem cor_complete_profile (n m : ℕ) (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    log ((n : ℝ) / m) ≤ truncatedProfile (completeGraphWeight n) m ∧
      truncatedProfile (completeGraphWeight n) m ≤ 2 * log ((n : ℝ) / m) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmn' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hL : 0 ≤ log ((n : ℝ) / m) := Real.log_nonneg (by rw [le_div_iff₀ hm0]; linarith)
  constructor
  · obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
      (show m ≤ (univ : Finset (Fin n)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have h := le_truncatedProfile (completeGraphWeight n) m (U := U) (by omega) (by omega)
    rw [cor_complete_eigenvalue n U (by omega) (by omega), hU, max_self] at h
    refine le_trans ?_ h
    have hmn1 : (m : ℝ) / n < 1 := (div_lt_one hn0).2 (by linarith)
    have hmn2 : 0 ≤ (m : ℝ) / n := by positivity
    exact le_div_self hL (by linarith) (by linarith)
  · refine truncatedProfile_le _ m (by omega) fun U h1 h2 => ?_
    have h2' : 2 * (U.card : ℝ) ≤ n := by exact_mod_cast h2
    rw [cor_complete_eigenvalue n U h1 (by omega)]
    have hk : (U.card : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]
      linarith
    have hmax : (m : ℝ) ≤ max (m : ℝ) (U.card : ℝ) := le_max_left _ _
    have hmono : log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) ≤ log ((n : ℝ) / m) :=
      Real.log_le_log (div_pos hn0 (lt_of_lt_of_le hm0 hmax))
        (div_le_div_of_nonneg_left hn0.le hm0 hmax)
    have hpos : 0 < 1 - (U.card : ℝ) / n := by linarith
    rw [div_le_iff₀ hpos]
    have h3 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - (U.card : ℝ) / n by linarith)
      (by linarith : (0 : ℝ) ≤ 2 * log ((n : ℝ) / m))
    linarith

def pathWeight (n : ℕ) (x y : Fin n) : ℝ :=
  if (x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x then 1 else 0

def pathExt (g : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then g ⟨i, h⟩ else 0

theorem pathWeight_nonneg (x y : Fin n) : 0 ≤ pathWeight n x y := by
  unfold pathWeight
  split_ifs <;> norm_num

theorem pathWeight_next (x : Fin n) (h : (x : ℕ) + 1 < n) :
    pathWeight n x ⟨(x : ℕ) + 1, h⟩ = 1 := ite_eq_left (Or.inl rfl)

theorem isWeight_path : IsWeight (pathWeight n) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ?_, pathWeight_nonneg⟩
  · unfold pathWeight
    exact if_congr or_comm rfl rfl
  · unfold pathWeight
    rw [ite_eq_right (show ¬((i : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i) by omega)]

theorem isConnectedWeight_path (hn : 1 ≤ n) : IsConnectedWeight (pathWeight n) := by
  unfold IsConnectedWeight
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have key : ∀ k (hk : k < n), (SimpleGraph.fromRel fun i j => pathWeight n i j ≠ 0).Reachable
      ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.fromRel_adj]
      have hw1 : pathWeight n ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1 := ite_eq_left (Or.inl rfl)
      refine ⟨fun h => ?_, Or.inl fun h0 => one_ne_zero (hw1.symm.trans h0)⟩
      simp at h
  exact ⟨⟨0, by omega⟩, fun y => key y.val y.isLt⟩

theorem pathExt_val (g : Fin n → ℝ) (x : Fin n) : pathExt g x = g x := dite_eq_left x.isLt

theorem edgeEnergy_path (g : Fin n → ℝ) :
    edgeEnergy (pathWeight n) g = ∑ i ∈ range n,
      if i + 1 < n then (pathExt g i - pathExt g (i + 1)) ^ 2 else 0 := by
  unfold edgeEnergy
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if i + 1 < n then (pathExt g i - pathExt g (i + 1)) ^ 2 else 0) n]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = if (x : ℕ) + 1 < n then (pathExt g x - pathExt g ((x : ℕ) + 1)) ^ 2 else 0
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨(x : ℕ) + 1, hx⟩]
    · have hlt : x < ⟨(x : ℕ) + 1, hx⟩ := Fin.lt_def.2 (Nat.lt_succ_self _)
      rw [ite_eq_left hlt, pathWeight_next x hx, one_mul, pathExt_val, pathExt, dite_eq_left hx]
    · intro y _ hy
      by_cases hxy : x < y
      · have hv := Fin.lt_def.1 hxy
        have hne : (y : ℕ) ≠ (x : ℕ) + 1 := fun h => hy (Fin.ext h)
        rw [ite_eq_left hxy, pathWeight,
          ite_eq_right (show ¬((x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x) by omega), zero_mul]
      · rw [ite_eq_right hxy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun y _ => ite_eq_right fun hxy => hx ?_
    have hv := Fin.lt_def.1 hxy
    have hy := y.isLt
    omega

theorem sum_Ico_le_edgeEnergy_path (g : Fin n → ℝ) (a : ℕ) {b : ℕ} (hb : b < n) :
    ∑ i ∈ Ico a b, (pathExt g i - pathExt g (i + 1)) ^ 2 ≤ edgeEnergy (pathWeight n) g := by
  rw [edgeEnergy_path]
  calc ∑ i ∈ Ico a b, (pathExt g i - pathExt g (i + 1)) ^ 2
      = ∑ i ∈ Ico a b,
          (if i + 1 < n then (pathExt g i - pathExt g (i + 1)) ^ 2 else 0) :=
        Finset.sum_congr rfl fun i hi =>
          (ite_eq_left (show i + 1 < n by have := (Finset.mem_Ico.1 hi).2; omega)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hi).2; omega))
        fun i _ _ => by split_ifs <;> positivity

theorem sq_sub_le_mul_sum (G : ℕ → ℝ) (a d : ℕ) :
    (G a - G (a + d)) ^ 2 ≤ d * ∑ i ∈ Ico a (a + d), (G i - G (i + 1)) ^ 2 := by
  have htel : ∀ e, G a - G (a + e) = ∑ i ∈ Ico a (a + e), (G i - G (i + 1)) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [show a + (e + 1) = a + e + 1 by omega, Finset.sum_Ico_succ_top (by omega : a ≤ a + e),
        ← ih]
      ring
  rw [htel d]
  calc (∑ i ∈ Ico a (a + d), (G i - G (i + 1))) ^ 2
      ≤ (Ico a (a + d)).card * ∑ i ∈ Ico a (a + d), (G i - G (i + 1)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = d * ∑ i ∈ Ico a (a + d), (G i - G (i + 1)) ^ 2 := by
        rw [Nat.card_Ico, Nat.add_sub_cancel_left]

theorem sq_le_card_mul_edgeEnergy_path (g : Fin n → ℝ) {U : Finset (Fin n)}
    (hU : ∀ x ∉ U, g x = 0) {z : Fin n} (hz : z ∉ U) {x : Fin n} (hx : x ∈ U) :
    g x ^ 2 ≤ U.card * edgeEnergy (pathWeight n) g := by
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.map Fin.valEmbedding := ⟨_, rfl⟩
  have hVc : V.card = U.card := by rw [hV, Finset.card_map]
  have hmemV : ∀ j (hj : j < n), j ∈ V ↔ (⟨j, hj⟩ : Fin n) ∈ U := by
    intro j hj
    rw [hV, Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro h
      exact ⟨_, h, rfl⟩
  have hG0 : ∀ j, j ∉ V → pathExt g j = 0 := by
    intro j hj
    unfold pathExt
    by_cases h : j < n
    · rw [dite_eq_left h]
      exact hU _ fun hm => hj ((hmemV j h).2 hm)
    · rw [dite_eq_right h]
  have hxV : (x : ℕ) ∈ V := (hmemV _ x.isLt).2 hx
  have hzV : (z : ℕ) ∉ V := fun h => hz ((hmemV _ z.isLt).1 h)
  have hE0 := edgeEnergy_nonneg (fun i j => pathWeight_nonneg i j) g
  have hne : (x : ℕ) ≠ z := fun h => hz (Fin.ext h ▸ hx)
  have hnn : ∀ a b : ℕ, 0 ≤ ∑ i ∈ Ico a b, (pathExt g i - pathExt g (i + 1)) ^ 2 :=
    fun a b => Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (range n).filter fun j => (x : ℕ) < j ∧ j ∉ V :=
      ⟨_, rfl⟩
    have hzS : (z : ℕ) ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]
      exact ⟨z.isLt, hlt, hzV⟩
    have hSne : S.Nonempty := ⟨_, hzS⟩
    obtain ⟨r, hrdef⟩ : ∃ r, r = S.min' hSne := ⟨_, rfl⟩
    have hr : r < n ∧ (x : ℕ) < r ∧ r ∉ V := by
      have h := Finset.min'_mem S hSne
      rw [← hrdef, hS, Finset.mem_filter, Finset.mem_range] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    have hmin : ∀ j, (x : ℕ) < j → j < r → j ∈ V := by
      intro j h1 h2
      by_contra hj
      have hjS : j ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h1, hj⟩
      have h3 : S.min' hSne ≤ j := Finset.min'_le S j hjS
      omega
    have hsub : Ico (x : ℕ) r ⊆ V := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rcases eq_or_lt_of_le hj.1 with h | h
      · rw [← h]
        exact hxV
      · exact hmin j h hj.2
    have hcard : r - x ≤ U.card := by
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Ico, hVc] at h
    obtain ⟨d, hd⟩ : ∃ d, r = (x : ℕ) + d := ⟨r - x, by omega⟩
    have htel := sq_sub_le_mul_sum (pathExt g) x d
    rw [← hd, pathExt_val, hG0 r hr.2.2, sub_zero] at htel
    have hsum := sum_Ico_le_edgeEnergy_path g x hr.1
    have hdU : (d : ℝ) ≤ U.card := by exact_mod_cast (by omega : d ≤ U.card)
    exact htel.trans (mul_le_mul hdU hsum (hnn _ _) (Nat.cast_nonneg _))
  · obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (range x).filter fun j => j ∉ V := ⟨_, rfl⟩
    have hzS : (z : ℕ) ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hzV⟩
    have hSne : S.Nonempty := ⟨_, hzS⟩
    obtain ⟨l, hldef⟩ : ∃ l, l = S.max' hSne := ⟨_, rfl⟩
    have hl : l < x ∧ l ∉ V := by
      have h := Finset.max'_mem S hSne
      rw [← hldef, hS, Finset.mem_filter, Finset.mem_range] at h
      exact h
    have hmax : ∀ j, l < j → j < x → j ∈ V := by
      intro j h1 h2
      by_contra hj
      have hjS : j ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_range]
        exact ⟨h2, hj⟩
      have h3 : j ≤ S.max' hSne := Finset.le_max' S j hjS
      omega
    have hsub : Ioc l (x : ℕ) ⊆ V := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      rcases eq_or_lt_of_le hj.2 with h | h
      · rw [h]
        exact hxV
      · exact hmax j hj.1 h
    have hcard : (x : ℕ) - l ≤ U.card := by
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Ioc, hVc] at h
    obtain ⟨d, hd⟩ : ∃ d, (x : ℕ) = l + d := ⟨x - l, by omega⟩
    have htel := sq_sub_le_mul_sum (pathExt g) l d
    rw [← hd, pathExt_val, hG0 l hl.2, zero_sub, neg_sq] at htel
    have hsum := sum_Ico_le_edgeEnergy_path g l x.isLt
    have hdU : (d : ℝ) ≤ U.card := by exact_mod_cast (by omega : d ≤ U.card)
    exact htel.trans (mul_le_mul hdU hsum (hnn _ _) (Nat.cast_nonneg _))

theorem dirichletEigenvalue_path_ge {U : Finset (Fin n)} (h1 : 1 ≤ U.card)
    (h2 : 2 * U.card ≤ n) : 1 / (U.card : ℝ) ^ 2 ≤ dirichletEigenvalue (pathWeight n) U := by
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  refine le_dirichletEigenvalue hx₀ fun g hg hU => ?_
  have hQ := sum_sq_pos hg
  have hk : (0 : ℝ) < U.card := by exact_mod_cast (by omega : 0 < U.card)
  have e2 : ∑ x, g x ^ 2 = ∑ x ∈ U, g x ^ 2 :=
    sum_eq_sum_of_support U (fun x => g x ^ 2) fun x hx => by simp [hU x hx]
  have hsum : ∑ x, g x ^ 2 ≤ (U.card : ℝ) ^ 2 * edgeEnergy (pathWeight n) g := by
    rw [e2]
    calc ∑ x ∈ U, g x ^ 2 ≤ ∑ _x ∈ U, (U.card : ℝ) * edgeEnergy (pathWeight n) g :=
          Finset.sum_le_sum fun x hx => sq_le_card_mul_edgeEnergy_path g hU hz hx
      _ = (U.card : ℝ) ^ 2 * edgeEnergy (pathWeight n) g := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  rw [div_le_div_iff₀ (pow_pos hk 2) hQ, one_mul]
  linarith

theorem half_le_log_two : 1 / 2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one] at h
  linarith

theorem sq_mul_log_le (k N : ℝ) (hk : 1 ≤ k) (hkN : 2 * k ≤ N) :
    k ^ 2 * log (N / k) ≤ log 2 / 4 * N ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hL2 := half_le_log_two
  have ht : 0 < N / (2 * k) := div_pos (by linarith) (by linarith)
  have e : N / k = 2 * (N / (2 * k)) := by
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  have hlog : log (N / k) ≤ log 2 + (N / (2 * k) - 1) := by
    rw [e, Real.log_mul two_ne_zero ht.ne']
    linarith [Real.log_le_sub_one_of_pos ht]
  have e3 : k ^ 2 * (N / (2 * k)) = k * N / 2 := by
    calc k ^ 2 * (N / (2 * k)) = k * N / 2 * (k / k) := by ring
      _ = k * N / 2 := by rw [div_self hk0.ne', mul_one]
  have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg k)
  have hf2 : 0 ≤ log 2 * (N / 2 + k) - k := by
    have := mul_le_mul_of_nonneg_right hL2 (by linarith : (0 : ℝ) ≤ N / 2 + k)
    linarith
  have hprod := mul_nonneg (by linarith : (0 : ℝ) ≤ N / 2 - k) hf2
  linarith

theorem path_profile_le (hn : 2 ≤ n) : truncatedProfile (pathWeight n) 1 ≤ log 2 / 4 * n ^ 2 := by
  refine truncatedProfile_le _ 1 hn fun U h1 h2 => ?_
  have hk : (1 : ℝ) ≤ U.card := by exact_mod_cast h1
  have h2' : 2 * (U.card : ℝ) ≤ n := by exact_mod_cast h2
  have hk0 : (0 : ℝ) < U.card := by linarith
  have hlam := dirichletEigenvalue_path_ge h1 h2
  have hpos : 0 < dirichletEigenvalue (pathWeight n) U :=
    lt_of_lt_of_le (div_pos one_pos (pow_pos hk0 2)) hlam
  have hmax : max ((1 : ℕ) : ℝ) (U.card : ℝ) = U.card := by
    rw [Nat.cast_one]
    exact max_eq_right hk
  rw [hmax, div_le_iff₀ hpos]
  have hL : 0 ≤ log ((n : ℝ) / U.card) := Real.log_nonneg (by rw [le_div_iff₀ hk0]; linarith)
  have key := sq_mul_log_le (U.card : ℝ) n hk h2'
  have e : log ((n : ℝ) / U.card) * (U.card : ℝ) ^ 2 * (1 / (U.card : ℝ) ^ 2) =
      log ((n : ℝ) / U.card) := by
    rw [mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hk0.ne'), mul_one]
  have h3 := mul_le_mul_of_nonneg_left hlam (mul_nonneg hL (sq_nonneg (U.card : ℝ)))
  have h4 := mul_le_mul_of_nonneg_right key hpos.le
  linarith

theorem sum_sq_sub_ge (k : ℕ) : (k : ℝ) ^ 3 / 3 ≤ ∑ i ∈ range k, ((k : ℝ) - i) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ range k, (((k + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ i ∈ range k, ((k : ℝ) - i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
    rw [e]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    nlinarith [ih, hk]

theorem le_path_profile (hn : 2 ≤ n) : log 2 / 48 * n ^ 2 ≤ truncatedProfile (pathWeight n) 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = n / 2 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k ≤ n := by omega
  have h4k : n ≤ 4 * k := by omega
  have hkn : k < n := by omega
  have hrk : ∀ m ∈ range k, m < n := fun m hm => by
    have := Finset.mem_range.1 hm
    omega
  obtain ⟨U, hUdef⟩ : ∃ U : Finset (Fin n), U = (range k).attachFin hrk := ⟨_, rfl⟩
  have hUc : U.card = k := by rw [hUdef, Finset.card_attachFin, Finset.card_range]
  have hmemU : ∀ x : Fin n, x ∈ U ↔ (x : ℕ) < k := fun x => by
    rw [hUdef, Finset.mem_attachFin, Finset.mem_range]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun i => if i < k then (k : ℝ) - i else 0 := ⟨_, rfl⟩
  have hTlt : ∀ i, i < k → T i = k - i := fun i h => by
    rw [hT]
    exact ite_eq_left h
  have hTge : ∀ i, k ≤ i → T i = 0 := fun i h => by
    rw [hT]
    exact ite_eq_right (by omega)
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = fun x : Fin n => T x := ⟨_, rfl⟩
  have hgx : ∀ x : Fin n, g x = T x := fun x => by rw [hg]
  have hext : ∀ i, pathExt g i = T i := by
    intro i
    unfold pathExt
    by_cases h : i < n
    · rw [dite_eq_left h]
      exact hgx _
    · rw [dite_eq_right h, hTge i (by omega)]
  have hgU : ∀ x ∉ U, g x = 0 := fun x hx => by
    rw [hgx, hTge _ (not_lt.1 fun h => hx ((hmemU x).2 h))]
  have hg0 : g ≠ 0 := fun h => by
    have hv : g ⟨0, by omega⟩ = T 0 := hgx _
    rw [hTlt 0 (by omega), h, Nat.cast_zero, sub_zero] at hv
    have hk0 : (k : ℝ) = 0 := hv.symm
    have hk0' : k = 0 := by exact_mod_cast hk0
    omega
  have hE : edgeEnergy (pathWeight n) g = k := by
    rw [edgeEnergy_path]
    have hpt : ∀ i ∈ range n, (if i + 1 < n then (pathExt g i - pathExt g (i + 1)) ^ 2 else 0) =
        if i < k then (1 : ℝ) else 0 := by
      intro i _
      rw [hext, hext]
      by_cases hik : i < k
      · rw [ite_eq_left (show i + 1 < n by omega), ite_eq_left hik, hTlt i hik]
        by_cases h' : i + 1 < k
        · rw [hTlt (i + 1) h', Nat.cast_add, Nat.cast_one]
          ring
        · rw [hTge (i + 1) (by omega)]
          have hki : (k : ℝ) = i + 1 := by exact_mod_cast (show k = i + 1 by omega)
          rw [hki]
          ring
      · rw [ite_eq_right hik, hTge i (by omega), hTge (i + 1) (by omega)]
        simp
    have hs1 : ∑ i ∈ range k, (if i < k then (1 : ℝ) else 0) = k := by
      calc ∑ i ∈ range k, (if i < k then (1 : ℝ) else 0) = ∑ _i ∈ range k, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
        _ = k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hs2 : ∑ i ∈ Ico k n, (if i < k then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        ite_eq_right (show ¬i < k by have := (Finset.mem_Ico.1 hi).1; omega)
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_range_add_sum_Ico _ hkn.le, hs1, hs2, add_zero]
  have hQ : (k : ℝ) ^ 3 / 3 ≤ ∑ x, g x ^ 2 := by
    have e : ∑ x, g x ^ 2 = ∑ i ∈ range n, T i ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => T i ^ 2) n]
      exact Finset.sum_congr rfl fun x _ => by rw [hgx]
    have e1 : ∑ i ∈ range k, T i ^ 2 = ∑ i ∈ range k, ((k : ℝ) - i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hTlt i (Finset.mem_range.1 hi)]
    have e2 : ∑ i ∈ Ico k n, T i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hTge i (Finset.mem_Ico.1 hi).1]; ring
    rw [e, ← Finset.sum_range_add_sum_Ico _ hkn.le, e1, e2, add_zero]
    exact sum_sq_sub_ge k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hQpos : 0 < ∑ x, g x ^ 2 := sum_sq_pos hg0
  have hle := dirichletEigenvalue_le (fun i j => pathWeight_nonneg i j) hg0 hgU
  rw [hE, le_div_iff₀ hQpos] at hle
  have hlam := dirichletEigenvalue_path_ge (U := U) (by omega) (by omega)
  rw [hUc] at hlam
  have hpos : 0 < dirichletEigenvalue (pathWeight n) U :=
    lt_of_lt_of_le (div_pos one_pos (pow_pos hk0 2)) hlam
  have h3 := mul_le_mul_of_nonneg_left hQ hpos.le
  have h4 : dirichletEigenvalue (pathWeight n) U * (k : ℝ) ^ 2 ≤ 3 := by
    by_contra hc
    push Not at hc
    have h5 := mul_lt_mul_of_pos_left hc hk0
    nlinarith
  have hmain := le_truncatedProfile (pathWeight n) 1 (U := U) (by omega) (by omega)
  have hmax : max ((1 : ℕ) : ℝ) (k : ℝ) = k := by
    rw [Nat.cast_one]
    exact max_eq_right (by exact_mod_cast hk1)
  rw [hUc, hmax] at hmain
  refine le_trans ?_ hmain
  rw [le_div_iff₀ hpos]
  have hlog : log 2 ≤ log ((n : ℝ) / k) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hk0]; exact_mod_cast h2k)
  have hL0 : 0 ≤ log 2 := Real.log_nonneg one_le_two
  have hn4 : (n : ℝ) ≤ 4 * k := by exact_mod_cast h4k
  have hn16 : (n : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn4) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (sub_nonneg.2 hn4) (sub_nonneg.2 hn4)]
  have p1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn16 hL0) hpos.le
  have p2 := mul_le_mul_of_nonneg_left h4 hL0
  linarith

theorem cor_path_profile (n : ℕ) (hn : 2 ≤ n) :
    log 2 / 48 * n ^ 2 ≤ truncatedProfile (pathWeight n) 1 ∧
      truncatedProfile (pathWeight n) 1 ≤ log 2 / 4 * n ^ 2 :=
  ⟨le_path_profile hn, path_profile_le hn⟩

theorem cor_path_interchange (n : ℕ) (hn : 2 ≤ n) :
    (10 : ℝ) ^ (-21 : ℤ) * (4 / (142 * log 2 * n ^ 2)) ≤ interchangeConstant (pathWeight n) ∧
      interchangeConstant (pathWeight n) ≤ 48 / (log 2 * n ^ 2) := by
  have hw : IsWeight (pathWeight n) := isWeight_path
  have hc := isConnectedWeight_path (n := n) (by omega)
  obtain ⟨hB1, hB2⟩ := thm_interchange n hn (pathWeight n) hw hc
  obtain ⟨hW1, hW2⟩ := cor_walk_profile n hn (pathWeight n) hw hc
  obtain ⟨hR1, hR2⟩ := cor_path_profile n hn
  have hρ := oneParticleConstant_nonneg hn hw
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD : 0 < log 2 * (n : ℝ) ^ 2 := mul_pos hL (pow_pos hn0 2)
  constructor
  · have h1 : 4 / (142 * log 2 * n ^ 2) ≤ oneParticleConstant (pathWeight n) := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hL) (pow_pos hn0 2))]
      have := mul_le_mul_of_nonneg_right hR2 hρ
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 (zpow_pos (by norm_num) _).le) hB1
  · refine le_trans hB2 ?_
    rw [le_div_iff₀ hD]
    have := mul_le_mul_of_nonneg_right hR1 hρ
    linarith

end

end P0053
