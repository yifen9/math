module

public import P0024.Sharp

@[expose] public section

namespace P0024

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061

universe u

section Layers

variable {n : ℕ}

noncomputable def layerMean (f : Finset (Fin n) → ℝ) (m : ℕ) : ℝ :=
  (∑ S ∈ powersetCard m (univ : Finset (Fin n)), f S) / n.choose m

theorem sum_sigma_insert (ψ : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I),
        ψ (insert z.2 z.1) =
      ((m + 1 : ℕ) : ℝ) * ∑ I ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ψ I := by
  have e2 : ∑ z ∈ (powersetCard (m + 1) (univ : Finset (Fin n))).sigma (fun I => I), ψ z.1 =
      ((m + 1 : ℕ) : ℝ) * ∑ I ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ψ I := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    show ∑ _x ∈ I, ψ I = ((m + 1 : ℕ) : ℝ) * ψ I
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hI).2]
  rw [← e2]
  refine Finset.sum_nbij' (fun z => ⟨insert z.2 z.1, z.2⟩) (fun z => ⟨z.1.erase z.2, z.2⟩)
    ?_ ?_ ?_ ?_ fun z _ => rfl
  · rintro ⟨I, x⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.subset_univ] at hz ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hz.2, hz.1], Finset.mem_insert_self x I⟩
  · rintro ⟨I, x⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.subset_univ] at hz ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hz.2, hz.1, Nat.add_sub_cancel],
      Finset.notMem_erase x I⟩
  · rintro ⟨I, x⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
    simp only [Finset.erase_insert hz.2]
  · rintro ⟨I, x⟩ hz
    simp only [Finset.mem_sigma] at hz
    simp only [Finset.insert_erase hz.2]

theorem sum_sigma_fst (ψ : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I), ψ z.1 =
      ((n - m : ℕ) : ℝ) * ∑ I ∈ powersetCard m (univ : Finset (Fin n)), ψ I := by
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  show ∑ _x ∈ univ \ I, ψ I = ((n - m : ℕ) : ℝ) * ψ I
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hI).2]

theorem sum_sigma_gain_eq (f : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I),
        (f (insert z.2 z.1) - f z.1) =
      ((m + 1 : ℕ) : ℝ) * ∑ S ∈ powersetCard (m + 1) (univ : Finset (Fin n)), f S -
        ((n - m : ℕ) : ℝ) * ∑ S ∈ powersetCard m (univ : Finset (Fin n)), f S := by
  rw [Finset.sum_sub_distrib, sum_sigma_insert, sum_sigma_fst]

theorem sum_sigma_gain_succ_le {f : Finset (Fin n) → ℝ} (hf : Submodular f) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) *
        ∑ z ∈ (powersetCard (m + 1) (univ : Finset (Fin n))).sigma (fun I => univ \ I),
          (f (insert z.2 z.1) - f z.1) ≤
      (((n - m : ℕ) : ℝ) - 1) *
        ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I),
          (f (insert z.2 z.1) - f z.1) := by
  have e1 : ∑ z ∈ (powersetCard (m + 1) (univ : Finset (Fin n))).sigma (fun I => univ \ I),
      (f (insert z.2 z.1) - f z.1) = ∑ U ∈ powersetCard (m + 1) (univ : Finset (Fin n)),
        ∑ y ∈ univ \ U, (f (insert y U) - f U) := Finset.sum_sigma _ _ _
  rw [e1, ← sum_sigma_insert (fun U => ∑ y ∈ univ \ U, (f (insert y U) - f U)) m]
  have hu : ∀ (S : Finset (Fin n)) (y : Fin n), S ∪ {y} = insert y S := fun S y => by
    rw [Finset.union_comm, ← Finset.insert_eq]
  calc ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I),
        ∑ y ∈ univ \ insert z.2 z.1, (f (insert y (insert z.2 z.1)) - f (insert z.2 z.1))
      ≤ ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun I => univ \ I),
          ∑ y ∈ univ \ insert z.2 z.1, (f (insert y z.1) - f z.1) := by
        refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y hy => ?_
        have hy' : y ∉ insert z.2 z.1 := (Finset.mem_sdiff.mp hy).2
        have h := hf.diff_le (X := z.1) (X' := insert z.2 z.1) (Y := {y})
          (Finset.subset_insert _ _) (Finset.disjoint_singleton_left.mpr hy')
        rw [hu, hu] at h
        exact h
    _ = ∑ S ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ univ \ S,
          ∑ y ∈ (univ \ S).erase x, (f (insert y S) - f S) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sdiff_insert]
    _ = ∑ S ∈ powersetCard m (univ : Finset (Fin n)),
          (((n - m : ℕ) : ℝ) - 1) * ∑ y ∈ univ \ S, (f (insert y S) - f S) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have e : ∀ x ∈ univ \ S, ∑ y ∈ (univ \ S).erase x, (f (insert y S) - f S) =
            ∑ y ∈ univ \ S, (f (insert y S) - f S) - (f (insert x S) - f S) :=
          fun x hx => Finset.sum_erase_eq_sub hx
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
        ring
    _ = _ := by
        rw [Finset.sum_sigma, ← Finset.mul_sum]

theorem div_add_div_le_of_concave {L0 L1 L2 c0 c1 c2 t u k : ℝ} (hk : 0 ≤ k) (hu : 1 ≤ u)
    (ht : u + 1 = t) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hc01 : c1 * (k + 1) = c0 * t) (hc12 : c2 * (k + 1 + 1) = c1 * u)
    (key : (k + 1) * ((k + 1 + 1) * L2 - u * L1) ≤ (t - 1) * ((k + 1) * L1 - t * L0)) :
    L0 / c0 + L2 / c2 ≤ 2 * (L1 / c1) := by
  have htu : t - 1 = u := by linarith
  rw [htu] at key
  have hKey : 0 ≤ 2 * (k + 1) * u * L1 - u * t * L0 - (k + 1) * (k + 1 + 1) * L2 := by
    nlinarith [key]
  have hT : (2 * L1 * (c0 * c2) - (L0 * c2 + c0 * L2) * c1) * (t * (k + 1 + 1)) =
      c1 ^ 2 * (2 * (k + 1) * u * L1 - u * t * L0 - (k + 1) * (k + 1 + 1) * L2) := by
    linear_combination (-(2 * L1 * c1 * u - 2 * L1 * (c1 * u - c2 * (k + 1 + 1)) -
      L2 * c1 * (k + 1 + 1))) * hc01 + (-(-2 * L1 * c1 * (k + 1) + L0 * c1 * t)) * hc12
  have hpos : 0 < t * (k + 1 + 1) := mul_pos (by linarith) (by linarith)
  have h1 : 0 ≤ c1 ^ 2 * (2 * (k + 1) * u * L1 - u * t * L0 - (k + 1) * (k + 1 + 1) * L2) :=
    mul_nonneg (sq_nonneg _) hKey
  rw [← hT] at h1
  have hTpos : 0 ≤ 2 * L1 * (c0 * c2) - (L0 * c2 + c0 * L2) * c1 := by
    nlinarith [h1, hpos]
  rw [div_add_div _ _ hc0.ne' hc2.ne', mul_div_assoc', div_le_div_iff₀ (mul_pos hc0 hc2) hc1]
  nlinarith [hTpos]

theorem layerMean_concave {f : Finset (Fin n) → ℝ} (hf : Submodular f) {m : ℕ}
    (hm : m + 2 ≤ n) : layerMean f m + layerMean f (m + 2) ≤ 2 * layerMean f (m + 1) := by
  have key := sum_sigma_gain_succ_le hf m
  rw [sum_sigma_gain_eq f m, sum_sigma_gain_eq f (m + 1)] at key
  simp only [Nat.cast_add, Nat.cast_one] at key
  have hc01 : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = n.choose m * ((n - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n m
  have hc12 : (n.choose (m + 1 + 1) : ℝ) * ((m : ℝ) + 1 + 1) =
      n.choose (m + 1) * ((n - (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n (m + 1)
  have ht : ((n - (m + 1) : ℕ) : ℝ) + 1 = ((n - m : ℕ) : ℝ) := by
    norm_cast
    omega
  have hu : (1 : ℝ) ≤ ((n - (m + 1) : ℕ) : ℝ) := by
    norm_cast
    omega
  have hc0 : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℝ) < n.choose (m + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < n.choose (m + 1 + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold layerMean
  rw [show m + 2 = m + 1 + 1 from rfl]
  exact div_add_div_le_of_concave (Nat.cast_nonneg m) hu ht hc0 hc1 hc2 hc01 hc12 key

theorem exists_support_line {A : ℕ → ℝ}
    (hA : ∀ m, m + 2 ≤ n → A m + A (m + 2) ≤ 2 * A (m + 1)) {p : ℕ} (hp : p ≤ n) :
    ∃ δ : ℝ, ∀ m, m ≤ n → A m ≤ A p + ((m : ℝ) - p) * δ := by
  have hanti : ∀ i j, i ≤ j → j + 1 ≤ n → A (j + 1) - A j ≤ A (i + 1) - A i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      have h := hA j (by omega)
      rw [show j + 2 = j + 1 + 1 from rfl] at h
      have h' := ih (by omega)
      linarith
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℝ, (∀ j, p ≤ j → j + 1 ≤ n → A (j + 1) - A j ≤ δ) ∧
      (∀ j, j + 1 ≤ p → δ ≤ A (j + 1) - A j) := by
    rcases Nat.lt_or_ge p n with h | h
    · exact ⟨A (p + 1) - A p, fun j hj hjn => hanti p j hj hjn,
        fun j hj => hanti j p (by omega) (by omega)⟩
    · rcases Nat.eq_zero_or_pos p with h0 | h0
      · exact ⟨0, fun j hj hjn => by omega, fun j hj => by omega⟩
      · exact ⟨A (p - 1 + 1) - A (p - 1), fun j hj hjn => by omega,
          fun j hj => hanti j (p - 1) (by omega) (by omega)⟩
  refine ⟨δ, fun m hm => ?_⟩
  have hup : ∀ m, p ≤ m → m ≤ n → A m ≤ A p + ((m : ℝ) - p) * δ := by
    intro m hpm
    induction m, hpm using Nat.le_induction with
    | base => intro _; simp
    | succ m hpm ih =>
      intro hmn
      have h1 := ih (by omega)
      have h2 := hδ1 m hpm hmn
      push_cast
      linarith
  have hdown : ∀ k m, m + k = p → A m ≤ A p + ((m : ℝ) - p) * δ := by
    intro k
    induction k with
    | zero =>
      intro m hmk
      rw [Nat.add_zero] at hmk
      subst hmk
      simp
    | succ k ih =>
      intro m hmk
      have h1 := ih (m + 1) (by omega)
      have h2 := hδ2 m (by omega)
      push_cast at h1
      linarith
  rcases le_total p m with hpm | hpm
  · exact hup m hpm hm
  · exact hdown (p - m) m (by omega)

theorem bern_concave_le {A : ℕ → ℝ}
    (hA : ∀ m, m + 2 ≤ n → A m + A (m + 2) ≤ 2 * A (m + 1)) {p : ℕ} (hp : p ≤ n)
    (hn : 0 < n) : bern ((p : ℝ) / n) univ (fun S : Finset (Fin n) => A S.card) ≤ A p := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha0 : 0 ≤ (p : ℝ) / n := div_nonneg (Nat.cast_nonneg p) hnR.le
  have ha1 : (p : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hp
  obtain ⟨δ, hδ⟩ := exists_support_line hA hp
  have hpt : ∀ S ⊆ (univ : Finset (Fin n)), A S.card ≤ A p + ((S.card : ℝ) - p) * δ :=
    fun S _ => hδ S.card ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  refine (bern_mono ha0 ha1 hpt).trans_eq ?_
  rw [bern_add, bern_const, bern_mul_const, bern_sub, bern_card, bern_const, Finset.card_univ,
    Fintype.card_fin, div_mul_cancel₀ _ hnR.ne', sub_self, zero_mul, add_zero]

theorem bern_eq_bern_layerMean (a : ℝ) (f : Finset (Fin n) → ℝ) :
    bern a univ f = bern a univ (fun S : Finset (Fin n) => layerMean f S.card) := by
  rw [bern_eq_sum_powersetCard, bern_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ n := by
    rw [Finset.card_univ, Fintype.card_fin] at hr
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hc : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr').ne'
  have e : ∀ S ∈ powersetCard r (univ : Finset (Fin n)), layerMean f S.card = layerMean f r :=
    fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold layerMean
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hc]

theorem bern_le_layerMean {f : Finset (Fin n) → ℝ} (hf : Submodular f) {p : ℕ} (hp : p ≤ n)
    (hn : 0 < n) : bern ((p : ℝ) / n) univ f ≤ layerMean f p := by
  rw [bern_eq_bern_layerMean]
  exact bern_concave_le (A := layerMean f) (fun m hm => layerMean_concave hf hm) hp hn

end Layers

section Rank

variable {K : Type u} [Field K] {n : ℕ}

theorem submodular_div_const {α : Type*} [DecidableEq α] {g : Finset α → ℝ}
    (hg : Submodular g) {c : ℝ} (hc : 0 ≤ c) : Submodular (fun S => g S / c) := fun S T => by
  show g (S ∩ T) / c + g (S ∪ T) / c ≤ g S / c + g T / c
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (hg S T) hc

theorem bernoulliAvg_le_uniformAvg_of_submodular {φ : Finset (Fin n) → Finset (Fin n) → ℝ}
    (h1 : ∀ J, Submodular (fun I => φ I J)) (h2 : ∀ I, Submodular (fun J => φ I J)) {p q : ℕ}
    (hp : p ≤ n) (hq : q ≤ n) (hn : 0 < n) :
    bernoulliAvg ((p : ℝ) / n) ((q : ℝ) / n) φ ≤ uniformAvg p q φ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha0 : 0 ≤ (p : ℝ) / n := div_nonneg (Nat.cast_nonneg p) hnR.le
  have ha1 : (p : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hp
  have hs : Submodular (fun I => layerMean (fun J => φ I J) q) := by
    have h := submodular_sum (powersetCard q (univ : Finset (Fin n)))
      (φ := fun J I => φ I J) fun J _ => h1 J
    exact submodular_div_const (c := (n.choose q : ℝ)) h (Nat.cast_nonneg _)
  rw [bernoulliAvg_eq_bern]
  calc bern ((p : ℝ) / n) univ (fun I => bern ((q : ℝ) / n) univ (fun J => φ I J))
      ≤ bern ((p : ℝ) / n) univ (fun I => layerMean (fun J => φ I J) q) :=
        bern_mono ha0 ha1 fun I _ => bern_le_layerMean (h2 I) hq hn
    _ ≤ layerMean (fun I => layerMean (fun J => φ I J) q) p := bern_le_layerMean hs hp hn
    _ = uniformAvg p q φ := by
        unfold layerMean uniformAvg
        rw [← Finset.sum_div, div_div, mul_comm (n.choose q : ℝ)]

theorem subRank_eq_cfgRank_sub (B : Matrix (Fin n) (Fin n) K) (I J : Finset (Fin n)) :
    (subRank B I J : ℝ) = (cfgRank B Iᶜ J : ℝ) - Iᶜ.card := by
  rw [← subRank_add_card_compl, Nat.cast_add, add_sub_cancel_right]

theorem subRank_submodular_right (B : Matrix (Fin n) (Fin n) K) (I : Finset (Fin n)) :
    Submodular (fun J => (subRank B I J : ℝ)) := fun S T => by
  have h : (cfgRank B Iᶜ (S ∩ T) : ℝ) + cfgRank B Iᶜ (S ∪ T) ≤
      cfgRank B Iᶜ S + cfgRank B Iᶜ T := cfgRank_submodular_right B Iᶜ S T
  show (subRank B I (S ∩ T) : ℝ) + subRank B I (S ∪ T) ≤ subRank B I S + subRank B I T
  rw [subRank_eq_cfgRank_sub, subRank_eq_cfgRank_sub, subRank_eq_cfgRank_sub,
    subRank_eq_cfgRank_sub]
  linarith

theorem subRank_submodular_left (B : Matrix (Fin n) (Fin n) K) (J : Finset (Fin n)) :
    Submodular (fun I => (subRank B I J : ℝ)) := fun S T => by
  have h : (cfgRank B (Sᶜ ∩ Tᶜ) J : ℝ) + cfgRank B (Sᶜ ∪ Tᶜ) J ≤
      cfgRank B Sᶜ J + cfgRank B Tᶜ J := cfgRank_submodular_left B J Sᶜ Tᶜ
  have hc : ((Sᶜ ∪ Tᶜ).card : ℝ) + (Sᶜ ∩ Tᶜ).card = Sᶜ.card + Tᶜ.card := by
    exact_mod_cast Finset.card_union_add_card_inter Sᶜ Tᶜ
  show (subRank B (S ∩ T) J : ℝ) + subRank B (S ∪ T) J ≤ subRank B S J + subRank B T J
  rw [subRank_eq_cfgRank_sub, subRank_eq_cfgRank_sub, subRank_eq_cfgRank_sub,
    subRank_eq_cfgRank_sub, Finset.compl_inter, Finset.compl_union]
  linarith

theorem bernoulliAvg_le_uniformAvg (B : Matrix (Fin n) (Fin n) K) {p q : ℕ} (hp : p ≤ n)
    (hq : q ≤ n) (hn : 0 < n) :
    bernoulliAvg ((p : ℝ) / n) ((q : ℝ) / n) (fun I J => (subRank B I J : ℝ)) ≤
      uniformAvg p q (fun I J => (subRank B I J : ℝ)) :=
  bernoulliAvg_le_uniformAvg_of_submodular (subRank_submodular_left B)
    (subRank_submodular_right B) hp hq hn

theorem uniformAvg_abs_le_add_inv (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) {u : ℝ}
    (hu : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / n ≤ u)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    uniformAvg ⌊a * n⌋₊ ⌊b * n⌋₊ (fun I J => |(subRank B I J : ℝ) / n - min a b|) ≤
      u + 1 / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨p, hp⟩ : ∃ p, p = ⌊a * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⌊b * n⌋₊ := ⟨_, rfl⟩
  have hpn : p ≤ n := by
    rw [hp]
    exact Nat.floor_le_of_le (by nlinarith)
  have hqn : q ≤ n := by
    rw [hq]
    exact Nat.floor_le_of_le (by nlinarith)
  have hp1 : (p : ℝ) ≤ a * n := by
    rw [hp]
    exact Nat.floor_le (by positivity)
  have hp2 : a * n < p + 1 := by
    rw [hp]
    exact Nat.lt_floor_add_one _
  have hq1 : (q : ℝ) ≤ b * n := by
    rw [hq]
    exact Nat.floor_le (by positivity)
  have hq2 : b * n < q + 1 := by
    rw [hq]
    exact Nat.lt_floor_add_one _
  rw [← hp, ← hq]
  have hpt : ∀ I ∈ powersetCard p (univ : Finset (Fin n)),
      ∀ J ∈ powersetCard q (univ : Finset (Fin n)),
        |(subRank B I J : ℝ) / n - min a b| ≤
          min a b + (-1 / (n : ℝ)) * (subRank B I J : ℝ) := by
    intro I hI J hJ
    have hIc := (Finset.mem_powersetCard.mp hI).2
    have hJc := (Finset.mem_powersetCard.mp hJ).2
    have hr1 : (subRank B I J : ℝ) ≤ p := by
      rw [← hIc]
      exact_mod_cast subRank_le_card_left B I J
    have hr2 : (subRank B I J : ℝ) ≤ q := by
      rw [← hJc]
      exact_mod_cast subRank_le_card_right B I J
    have h1 : (subRank B I J : ℝ) / n ≤ a := by
      rw [div_le_iff₀ hnR]
      linarith
    have h2 : (subRank B I J : ℝ) / n ≤ b := by
      rw [div_le_iff₀ hnR]
      linarith
    have hz := le_min h1 h2
    rw [abs_of_nonpos (by linarith)]
    have e : (-1 / (n : ℝ)) * (subRank B I J : ℝ) = -((subRank B I J : ℝ) / n) := by ring
    linarith
  refine (uniformAvg_le_of_le hpt).trans ?_
  rw [uniformAvg_affine hpn hqn]
  have hle := bernoulliAvg_le_uniformAvg B hpn hqn hn
  have hpa0 : 0 ≤ (p : ℝ) / n := div_nonneg (Nat.cast_nonneg p) hnR.le
  have hpa1 : (p : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hpn
  have hqa0 : 0 ≤ (q : ℝ) / n := div_nonneg (Nat.cast_nonneg q) hnR.le
  have hqa1 : (q : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hqn
  have hu' := hu _ _ hpa0 hpa1 hqa0 hqa1
  have hpa : a - 1 / n ≤ (p : ℝ) / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR]
    linarith
  have hqa : b - 1 / n ≤ (q : ℝ) / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR]
    linarith
  have hmin : min a b - 1 / n ≤ min ((p : ℝ) / n) ((q : ℝ) / n) :=
    le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
  have hdiv := div_le_div_of_nonneg_right hle hnR.le
  have e : (-1 / (n : ℝ)) * uniformAvg p q (fun I J => (subRank B I J : ℝ)) =
      -(uniformAvg p q (fun I J => (subRank B I J : ℝ)) / n) := by ring
  linarith

end Rank

end P0024
