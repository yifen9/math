module

public import P0024Polar.Theorems
public import P0024Polar.Marginal

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139 Filter Topology

section Layer

variable {n : ℕ}

noncomputable def layerAvg (f : Finset (Fin n) → ℝ) (m : ℕ) : ℝ :=
  (∑ S ∈ powersetCard m univ, f S) / n.choose m

theorem sub_le_card_of_polymatroid {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    (S U : Finset (Fin n)) : f (S ∪ U) - f S ≤ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    have h1 : f (insert x (S ∪ U)) - f ((S ∪ U).erase x) ≤ 1 := hf.grad_le_one x (S ∪ U)
    have h2 : f ((S ∪ U).erase x) ≤ f (S ∪ U) := hf.monotone (erase_subset x _)
    rw [union_insert, card_insert_of_notMem hx]
    push_cast
    linarith

theorem sub_le_card_sub {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {S T : Finset (Fin n)} (hST : S ⊆ T) : f T - f S ≤ (T.card : ℝ) - S.card := by
  have h := sub_le_card_of_polymatroid hf S (T \ S)
  rw [union_sdiff_of_subset hST] at h
  have hc : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hST
  linarith

theorem layerAvg_le {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H) {r m : ℕ}
    (hrm : r ≤ m) (hm : m ≤ n) : layerAvg f r ≤ layerAvg f m := by
  have h := avg_powersetCard_antitone (φ := fun S => -f S)
    (fun _ _ hST => neg_le_neg (hf.monotone hST)) hrm hm
  simp only [sum_neg_distrib, neg_div] at h
  unfold layerAvg
  linarith

theorem layerAvg_card {m : ℕ} (hm : m ≤ n) :
    layerAvg (fun S : Finset (Fin n) => (S.card : ℝ)) m = m := by
  have hc : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hm).ne'
  have e : ∀ S ∈ powersetCard m (univ : Finset (Fin n)), (S.card : ℝ) = m :=
    fun S hS => by rw [(mem_powersetCard.1 hS).2]
  simp only [layerAvg]
  rw [sum_congr rfl e, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

theorem layerAvg_le_add {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H) {r m : ℕ}
    (hrm : r ≤ m) (hm : m ≤ n) : layerAvg f m ≤ layerAvg f r + ((m : ℝ) - r) := by
  have h := avg_powersetCard_antitone (φ := fun S => f S - S.card)
    (fun S T hST => by beta_reduce; linarith [sub_le_card_sub hf hST]) hrm hm
  have hm' := layerAvg_card (n := n) hm
  have hr' := layerAvg_card (n := n) (hrm.trans hm)
  simp only [layerAvg] at hm' hr'
  simp only [sum_sub_distrib, sub_div] at h
  unfold layerAvg
  linarith

theorem abs_layerAvg_sub_le {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H) {r m : ℕ}
    (hr : r ≤ n) (hm : m ≤ n) : |layerAvg f r - layerAvg f m| ≤ |(r : ℝ) - m| := by
  rcases le_total r m with h | h
  · have h1 := layerAvg_le hf h hm
    have h2 := layerAvg_le_add hf h hm
    have h3 : (r : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := layerAvg_le hf h hr
    have h2 := layerAvg_le_add hf h hr
    have h3 : (m : ℝ) ≤ r := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem bern_layerAvg (f : Finset (Fin n) → ℝ) (s : ℝ) :
    bern s univ f = bern s univ (fun S : Finset (Fin n) => layerAvg f S.card) := by
  rw [bern_eq_sum_powersetCard s (univ : Finset (Fin n)) f,
    bern_eq_sum_powersetCard s (univ : Finset (Fin n))
      (fun S : Finset (Fin n) => layerAvg f S.card)]
  refine sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := by
    rw [mem_range, card_univ, Fintype.card_fin] at hr
    omega
  have hc : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hrn).ne'
  have e : ∀ S ∈ powersetCard r (univ : Finset (Fin n)), layerAvg f S.card = layerAvg f r :=
    fun S hS => by rw [(mem_powersetCard.1 hS).2]
  rw [sum_congr rfl e, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    layerAvg, ← mul_div_assoc, mul_div_cancel_left₀ _ hc]

theorem abs_bern_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ψ : Finset (Fin n) → ℝ) :
    |bern s univ ψ| ≤ bern s univ (fun S : Finset (Fin n) => |ψ S|) := by
  have h1 := bern_mono hs0 hs1 (Ω := univ) (φ := fun S => -|ψ S|) (ψ := ψ)
    fun S _ => neg_abs_le (ψ S)
  have h2 := bern_mono hs0 hs1 (Ω := univ) (φ := ψ) (ψ := fun S => |ψ S|)
    fun S _ => le_abs_self (ψ S)
  rw [bern_neg] at h1
  exact abs_le.2 ⟨by linarith, h2⟩

theorem abs_layerAvg_sub_bern_le {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {m : ℕ} (hm : m ≤ n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    |layerAvg f m / n - bern ((m : ℝ) / n) univ f / n| ≤ c / 2 + 1 / (8 * n * c) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs0 : (0 : ℝ) ≤ (m : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnR.le
  have hs1 : (m : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast hm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiff : layerAvg f m - bern ((m : ℝ) / n) univ f =
      bern ((m : ℝ) / n) univ
        (fun S : Finset (Fin n) => layerAvg f m - layerAvg f S.card) := by
    rw [bern_sub, bern_const ((m : ℝ) / n) (univ : Finset (Fin n)) (layerAvg f m),
      ← bern_layerAvg f ((m : ℝ) / n)]
  have hle : bern ((m : ℝ) / n) univ
      (fun S : Finset (Fin n) => |layerAvg f m - layerAvg f S.card|) ≤
      bern ((m : ℝ) / n) univ (fun S : Finset (Fin n) => |(S.card : ℝ) - m|) := by
    refine bern_mono hs0 hs1 fun S _ => ?_
    have hS : S.card ≤ n := by simpa using card_le_univ S
    rw [abs_sub_comm]
    exact abs_layerAvg_sub_le hf hS hm
  have heq : bern ((m : ℝ) / n) univ (fun S : Finset (Fin n) => |(S.card : ℝ) - m|) / n =
      bern ((m : ℝ) / n) univ
        (fun S : Finset (Fin n) =>
          |(S.card : ℝ) / (univ : Finset (Fin n)).card - (m : ℝ) / n|) := by
    rw [← bern_div_const]
    refine bern_congr fun S _ => ?_
    rw [card_univ, Fintype.card_fin, ← sub_div, abs_div, abs_of_pos hnR]
  have hb := bern_abs_card_div_sub_le hs0 hs1 (univ_nonempty (α := Fin n)) hc
  rw [← heq, card_univ, Fintype.card_fin] at hb
  rw [← sub_div, abs_div, abs_of_pos hnR, hdiff]
  calc |bern ((m : ℝ) / n) univ
          (fun S : Finset (Fin n) => layerAvg f m - layerAvg f S.card)| / (n : ℝ) ≤
        bern ((m : ℝ) / n) univ
          (fun S : Finset (Fin n) => |layerAvg f m - layerAvg f S.card|) / n :=
        div_le_div_of_nonneg_right (abs_bern_le hs0 hs1 _) hnR.le
    _ ≤ bern ((m : ℝ) / n) univ (fun S : Finset (Fin n) => |(S.card : ℝ) - m|) / n :=
        div_le_div_of_nonneg_right hle hnR.le
    _ ≤ c / 2 + 1 / (8 * n * c) := hb

end Layer

section Entropy

noncomputable def layerEntropy (p : ℕ) [NeZero p] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    [DecidableEq 𝒴] (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k m : ℕ) : ℝ :=
  (∑ S ∈ powersetCard m (univ : Finset (Fin (d ^ k))),
    B0139.Statements.condEntropy p (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x))
      (fun ω => fun x : S => (B0061.Statements.kronPow A k *ᵥ fun y => (ω y).1) x)
      (fun ω => fun y => (ω y).2)) / ((d ^ k).choose m : ℝ)

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem layerEntropy_eq (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k m : ℕ) :
    layerEntropy p A μ k m = layerAvg (outputEntropy μ (B0061.Statements.kronPow A k)) m := by
  unfold layerEntropy layerAvg
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [show (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x)) = prodLaw fun _ => μ from rfl,
    condEntropy_eq_outputEntropy]

theorem meanOutputEntropy_eq_bern (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (k : ℕ) (s : ℝ) :
    B0139.Statements.meanOutputEntropy p A μ k s =
      bern s univ (outputEntropy μ (B0061.Statements.kronPow A k)) / (d : ℝ) ^ k := by
  unfold B0139.Statements.meanOutputEntropy bern
  rw [powerset_univ, card_univ, Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [show (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x)) = prodLaw fun _ => μ from rfl,
    condEntropy_eq_outputEntropy]
  rfl

theorem cor_layer_entropy (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hA : IsUnit A) (hmono : ¬ B0034.Statements.IsMonomial A)
    (hT : ∃ σ τ : Equiv.Perm (Fin d), (A.submatrix σ τ).BlockTriangular id)
    (hμ : B0139.Statements.IsProbability μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ m, m ≤ d ^ k →
      |layerEntropy p A μ k m / (d : ℝ) ^ k -
        min ((m : ℝ) / (d : ℝ) ^ k) (B0139.Statements.condEntropy p μ Prod.fst Prod.snd)| ≤
        ε := by
  have hμ' : IsLaw μ := hμ
  have hd2 := two_le_of_not_isMonomial hA hmono
  obtain ⟨k₁, hk₁⟩ := (thm_outputs p d A 𝒴 μ hA hmono hT hμ).1 (ε / 2) (by linarith)
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd2
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_ge_atTop (1 / ε ^ 2))
  refine ⟨max k₁ k₂, fun k hk m hm => ?_⟩
  have hN : ((d ^ k : ℕ) : ℝ) = (d : ℝ) ^ k := Nat.cast_pow d k
  have hNpos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (by linarith) k
  have hn : 0 < d ^ k := pow_pos (by omega) k
  have hf := isPolymatroid_outputEntropy hμ' (kronPow_isUnit hA k)
  have h1 := abs_layerAvg_sub_bern_le hf hm hn (show (0 : ℝ) < ε / 2 by linarith)
  rw [hN, ← meanOutputEntropy_eq_bern, ← layerEntropy_eq] at h1
  have hs0 : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hs1 : (m : ℝ) / (d : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hNpos, ← hN]
    exact_mod_cast hm
  have h2 := hk₁ k (le_of_max_le_left hk) _ hs0 hs1
  have hk2 : 1 / ε ^ 2 ≤ (d : ℝ) ^ k := hk₂ k (le_of_max_le_right hk)
  rw [div_le_iff₀ (pow_pos hε 2)] at hk2
  have h3 : 1 / (8 * (d : ℝ) ^ k * (ε / 2)) ≤ ε / 4 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hNpos) (by linarith))]
    nlinarith [hk2]
  calc _ ≤ |layerEntropy p A μ k m / (d : ℝ) ^ k -
        B0139.Statements.meanOutputEntropy p A μ k ((m : ℝ) / (d : ℝ) ^ k)| +
        |B0139.Statements.meanOutputEntropy p A μ k ((m : ℝ) / (d : ℝ) ^ k) -
          min ((m : ℝ) / (d : ℝ) ^ k) (B0139.Statements.condEntropy p μ Prod.fst Prod.snd)| :=
        abs_sub_le _ _ _
    _ ≤ ε := by linarith

end Entropy

section Concave

variable {n : ℕ}

theorem sum_insert_compl (g : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ F ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ Fᶜ, g (insert x F) =
      ((m + 1 : ℕ) : ℝ) * ∑ T ∈ powersetCard (m + 1) (univ : Finset (Fin n)), g T := by
  have e2 : ∑ z ∈ (powersetCard (m + 1) (univ : Finset (Fin n))).sigma (fun T => T), g z.1 =
      ((m + 1 : ℕ) : ℝ) * ∑ T ∈ powersetCard (m + 1) (univ : Finset (Fin n)), g T := by
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    show ∑ _x ∈ T, g T = ((m + 1 : ℕ) : ℝ) * g T
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hT).2]
  have e1 : ∑ F ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ Fᶜ, g (insert x F) =
      ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma (fun F => Fᶜ), g (insert z.2 z.1) :=
    (sum_sigma (powersetCard m (univ : Finset (Fin n))) (fun F => Fᶜ)
      (fun z => g (insert z.2 z.1))).symm
  rw [e1, ← e2]
  refine sum_nbij' (fun z => ⟨insert z.2 z.1, z.2⟩) (fun z => ⟨z.1.erase z.2, z.2⟩)
    ?_ ?_ ?_ ?_ fun z _ => rfl
  · rintro ⟨F, x⟩ hz
    simp only [mem_sigma, mem_powersetCard, mem_compl, subset_univ, true_and] at hz ⊢
    exact ⟨by rw [card_insert_of_notMem hz.2, hz.1], mem_insert_self x F⟩
  · rintro ⟨T, x⟩ hz
    simp only [mem_sigma, mem_powersetCard, mem_compl, subset_univ, true_and] at hz ⊢
    exact ⟨by rw [card_erase_of_mem hz.2, hz.1, Nat.add_sub_cancel], notMem_erase x T⟩
  · rintro ⟨F, x⟩ hz
    simp only [mem_sigma, mem_compl] at hz
    simp only [erase_insert hz.2]
  · rintro ⟨T, x⟩ hz
    simp only [mem_sigma] at hz
    simp only [insert_erase hz.2]

theorem gradSumCompl_eq (f : Finset (Fin n) → ℝ) (F : Finset (Fin n)) :
    gradSumCompl f F = ∑ x ∈ Fᶜ, f (insert x F) - (Fᶜ.card : ℝ) * f F := by
  unfold gradSumCompl grad
  have e : ∀ x ∈ Fᶜ, f (insert x F) - f (F.erase x) = f (insert x F) - f F :=
    fun x hx => by rw [erase_eq_of_notMem (mem_compl.1 hx)]
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul]

theorem sum_gradSumCompl (f : Finset (Fin n) → ℝ) {m : ℕ} (hm : m < n) :
    ∑ F ∈ powersetCard m (univ : Finset (Fin n)), gradSumCompl f F =
      ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) * (layerAvg f (m + 1) - layerAvg f m) := by
  have hc1 : (n.choose (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hm).ne'
  have hc0 : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hm.le).ne'
  have hN : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have hch : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * n.choose m := by
    exact_mod_cast hN
  have hcard : ∀ F ∈ powersetCard m (univ : Finset (Fin n)), (Fᶜ.card : ℝ) = ((n - m : ℕ) : ℝ) :=
    fun F hF => by rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hF).2]
  have e : ∀ F ∈ powersetCard m (univ : Finset (Fin n)), gradSumCompl f F =
      ∑ x ∈ Fᶜ, f (insert x F) - ((n - m : ℕ) : ℝ) * f F :=
    fun F hF => by rw [gradSumCompl_eq, hcard F hF]
  rw [sum_congr rfl e, sum_sub_distrib, sum_insert_compl, ← mul_sum]
  unfold layerAvg
  have e1 : ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) *
      ((∑ S ∈ powersetCard (m + 1) (univ : Finset (Fin n)), f S) / n.choose (m + 1)) =
      ((m + 1 : ℕ) : ℝ) * ∑ S ∈ powersetCard (m + 1) (univ : Finset (Fin n)), f S := by
    rw [← hch, mul_assoc, mul_div_assoc', mul_comm (n.choose (m + 1) : ℝ), mul_div_assoc,
      div_self hc1, mul_one]
  have e0 : ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) *
      ((∑ S ∈ powersetCard m (univ : Finset (Fin n)), f S) / n.choose m) =
      ((n - m : ℕ) : ℝ) * ∑ S ∈ powersetCard m (univ : Finset (Fin n)), f S := by
    rw [mul_assoc, mul_div_assoc', mul_comm (n.choose m : ℝ), mul_div_assoc, div_self hc0,
      mul_one]
  rw [mul_sub, e1, e0]

theorem sum_erase_grad_eq (f : Finset (Fin n) → ℝ) (m : ℕ) :
    ∑ F ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ∑ y ∈ F, ∑ x ∈ Fᶜ, grad f x (F.erase y) =
      ∑ G ∈ powersetCard m (univ : Finset (Fin n)), ∑ y ∈ Gᶜ, ∑ x ∈ Gᶜ.erase y, grad f x G := by
  have eL : ∑ F ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ∑ y ∈ F, ∑ x ∈ Fᶜ,
      grad f x (F.erase y) = ∑ z ∈ (powersetCard (m + 1) (univ : Finset (Fin n))).sigma
        (fun F => F.sigma (fun _ => Fᶜ)), grad f z.2.2 (z.1.erase z.2.1) := by
    simp only [sum_sigma]
  have eR : ∑ G ∈ powersetCard m (univ : Finset (Fin n)), ∑ y ∈ Gᶜ, ∑ x ∈ Gᶜ.erase y,
      grad f x G = ∑ z ∈ (powersetCard m (univ : Finset (Fin n))).sigma
        (fun G => Gᶜ.sigma (fun y => Gᶜ.erase y)), grad f z.2.2 z.1 := by
    simp only [sum_sigma]
  rw [eL, eR]
  refine sum_nbij' (fun z => ⟨z.1.erase z.2.1, ⟨z.2.1, z.2.2⟩⟩)
    (fun z => ⟨insert z.2.1 z.1, ⟨z.2.1, z.2.2⟩⟩) ?_ ?_ ?_ ?_ fun z _ => rfl
  · rintro ⟨F, y, x⟩ hz
    simp only [mem_sigma, mem_powersetCard, mem_compl] at hz ⊢
    obtain ⟨⟨_, hF⟩, hy, hx⟩ := hz
    refine ⟨⟨subset_univ _, by rw [card_erase_of_mem hy, hF, Nat.add_sub_cancel]⟩,
      notMem_erase y F, mem_erase.2 ⟨?_, mem_compl.2 fun h => hx (mem_of_mem_erase h)⟩⟩
    rintro rfl
    exact hx hy
  · rintro ⟨G, y, x⟩ hz
    simp only [mem_sigma, mem_powersetCard, mem_compl, mem_erase] at hz ⊢
    obtain ⟨⟨_, hG⟩, hy, hxy, hx⟩ := hz
    refine ⟨⟨subset_univ _, by rw [card_insert_of_notMem hy, hG]⟩, mem_insert_self y G, ?_⟩
    rw [mem_insert, not_or]
    exact ⟨hxy, hx⟩
  · rintro ⟨F, y, x⟩ hz
    simp only [mem_sigma] at hz
    simp only [insert_erase hz.2.1]
  · rintro ⟨G, y, x⟩ hz
    simp only [mem_sigma, mem_compl] at hz
    simp only [erase_insert hz.2.1]

theorem mul_sum_gradSumCompl_succ_le {f : Finset (Fin n) → ℝ} (hf : Submodular f) {m : ℕ}
    (hm : m + 1 ≤ n) :
    ((m + 1 : ℕ) : ℝ) * ∑ F ∈ powersetCard (m + 1) (univ : Finset (Fin n)), gradSumCompl f F ≤
      ((n - m - 1 : ℕ) : ℝ) * ∑ G ∈ powersetCard m (univ : Finset (Fin n)), gradSumCompl f G := by
  have hL : ((m + 1 : ℕ) : ℝ) * ∑ F ∈ powersetCard (m + 1) (univ : Finset (Fin n)),
      gradSumCompl f F ≤ ∑ F ∈ powersetCard (m + 1) (univ : Finset (Fin n)), ∑ y ∈ F,
        ∑ x ∈ Fᶜ, grad f x (F.erase y) := by
    rw [mul_sum]
    refine sum_le_sum fun F hF => ?_
    have hc : ((m + 1 : ℕ) : ℝ) = (F.card : ℝ) := by rw [(mem_powersetCard.mp hF).2]
    rw [hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y _ => ?_
    unfold gradSumCompl
    exact sum_le_sum fun x _ => hf.grad_antitone x (erase_subset y F)
  have hR : ((n - m - 1 : ℕ) : ℝ) * ∑ G ∈ powersetCard m (univ : Finset (Fin n)),
      gradSumCompl f G = ∑ G ∈ powersetCard m (univ : Finset (Fin n)), ∑ y ∈ Gᶜ,
        ∑ x ∈ Gᶜ.erase y, grad f x G := by
    rw [mul_sum]
    refine sum_congr rfl fun G hG => ?_
    have e : ∀ y ∈ Gᶜ, ∑ x ∈ Gᶜ.erase y, grad f x G = ∑ x ∈ Gᶜ, grad f x G - grad f y G :=
      fun y hy => sum_erase_eq_sub hy
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
      (mem_powersetCard.mp hG).2, Nat.cast_sub (show 1 ≤ n - m by omega), Nat.cast_one]
    unfold gradSumCompl
    ring
  rw [hR, ← sum_erase_grad_eq f m]
  exact hL

theorem layerAvg_concave {f : Finset (Fin n) → ℝ} (hf : Submodular f) {m : ℕ} (hm : m + 2 ≤ n) :
    layerAvg f (m + 2) - layerAvg f (m + 1) ≤ layerAvg f (m + 1) - layerAvg f m := by
  have h1 := sum_gradSumCompl f (m := m + 1) (by omega)
  have h0 := sum_gradSumCompl f (m := m) (by omega)
  have hk := mul_sum_gradSumCompl_succ_le hf (m := m) (by omega)
  rw [h1, h0] at hk
  have hN : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have hch : ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * n.choose m := by
    exact_mod_cast hN
  have hsub : n - (m + 1) = n - m - 1 := by omega
  rw [hsub] at hk
  have e1 : ((m + 1 : ℕ) : ℝ) * (((n - m - 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) *
      (layerAvg f (m + 1 + 1) - layerAvg f (m + 1))) =
      ((n - m - 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * n.choose m) *
        (layerAvg f (m + 1 + 1) - layerAvg f (m + 1)) := by
    rw [← hch]
    ring
  have e0 : ((n - m - 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * (n.choose m : ℝ) *
      (layerAvg f (m + 1) - layerAvg f m)) =
      ((n - m - 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * n.choose m) *
        (layerAvg f (m + 1) - layerAvg f m) := by
    ring
  rw [e1, e0] at hk
  have hpos : 0 < ((n - m - 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * n.choose m) :=
    mul_pos (Nat.cast_pos.2 (by omega))
      (mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (Nat.choose_pos (by omega))))
  exact le_of_mul_le_mul_left hk hpos

theorem layerAvg_diff_antitone {f : Finset (Fin n) → ℝ} (hf : Submodular f) {i j : ℕ}
    (hij : i ≤ j) (hj : j + 1 ≤ n) :
    layerAvg f (j + 1) - layerAvg f j ≤ layerAvg f (i + 1) - layerAvg f i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h : layerAvg f (j + 1 + 1) - layerAvg f (j + 1) ≤ layerAvg f (j + 1) - layerAvg f j :=
      layerAvg_concave hf (m := j) (by omega)
    have h' := ih (by omega)
    linarith

theorem layerAvg_le_line_below {f : Finset (Fin n) → ℝ} (hf : Submodular f) :
    ∀ t r : ℕ, r + t < n → layerAvg f r ≤ layerAvg f (r + t) +
      (layerAvg f (r + t + 1) - layerAvg f (r + t)) * ((r : ℝ) - ((r + t : ℕ) : ℝ)) := by
  intro t
  induction t with
  | zero => intro r _; simp
  | succ t ih =>
    intro r hr
    have h1 := ih (r + 1) (by omega)
    have e : r + 1 + t = r + (t + 1) := by omega
    rw [e] at h1
    have h2 := layerAvg_diff_antitone hf (i := r) (j := r + (t + 1)) (by omega) (by omega)
    push_cast at h1 ⊢
    linarith

theorem layerAvg_le_line {f : Finset (Fin n) → ℝ} (hf : Submodular f) {m r : ℕ} (hm : m < n)
    (hr : r ≤ n) :
    layerAvg f r ≤ layerAvg f m + (layerAvg f (m + 1) - layerAvg f m) * ((r : ℝ) - m) := by
  rcases le_total m r with h | _
  · induction r, h using Nat.le_induction with
    | base => simp
    | succ r hmr ih =>
      have h1 := ih (by omega)
      have h2 := layerAvg_diff_antitone hf hmr (show r + 1 ≤ n by omega)
      push_cast
      linarith
  · obtain ⟨t, rfl⟩ : ∃ t, m = r + t := ⟨m - r, by omega⟩
    exact layerAvg_le_line_below hf t r hm

theorem layerAvg_self (f : Finset (Fin n) → ℝ) : layerAvg f n = f univ := by
  have hP : powersetCard n (univ : Finset (Fin n)) = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  unfold layerAvg
  rw [hP, sum_singleton, Nat.choose_self, Nat.cast_one, div_one]

theorem bern_le_layerAvg {f : Finset (Fin n) → ℝ} (hf : Submodular f) {m : ℕ} (hm : m ≤ n) :
    bern ((m : ℝ) / n) univ f ≤ layerAvg f m := by
  rcases hm.lt_or_eq with hm | hmn
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn' : (n : ℝ) ≠ 0 := hn.ne'
    have hs0 : (0 : ℝ) ≤ (m : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn.le
    have hs1 : (m : ℝ) / n ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast hm.le
    rw [bern_layerAvg f ((m : ℝ) / n)]
    calc bern ((m : ℝ) / n) univ (fun S : Finset (Fin n) => layerAvg f S.card) ≤
          bern ((m : ℝ) / n) univ (fun S : Finset (Fin n) => layerAvg f m +
            (layerAvg f (m + 1) - layerAvg f m) * ((S.card : ℝ) - m)) :=
          bern_mono hs0 hs1 fun S _ =>
            layerAvg_le_line hf hm (by simpa using card_le_univ S)
      _ = layerAvg f m := by
        rw [bern_add, bern_const, bern_const_mul, bern_sub, bern_card, bern_const, card_univ,
          Fintype.card_fin]
        have hsn : (m : ℝ) / n * n = m := by field_simp
        rw [hsn, sub_self, mul_zero, add_zero]
  · rw [hmn]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [layerAvg, bern_zero]
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [div_self hn, bern_one, layerAvg_self, le_refl]

theorem layerAvg_mono {f g : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ g S) (m : ℕ) :
    layerAvg f m ≤ layerAvg g m :=
  div_le_div_of_nonneg_right (sum_le_sum fun S _ => h S) (Nat.cast_nonneg _)

theorem layerAvg_const {m : ℕ} (hm : m ≤ n) (c : ℝ) :
    layerAvg (fun _ : Finset (Fin n) => c) m = c := by
  have hc : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hm).ne'
  unfold layerAvg
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

end Concave

section Transfer

theorem layerAvg_le_card_min {n : ℕ} {f : Finset (Fin n) → ℝ} {H : ℝ} (hf : IsPolymatroid f H)
    {m : ℕ} (hm : m ≤ n) : layerAvg f m ≤ min (m : ℝ) ((n : ℝ) * H) := by
  refine le_min ?_ ?_
  · have h := layerAvg_mono (f := f) (g := fun S : Finset (Fin n) => (S.card : ℝ)) (fun S => by
      have h1 := sub_le_card_of_polymatroid hf ∅ S
      rw [empty_union, hf.empty_eq, sub_zero] at h1
      exact h1) m
    rwa [layerAvg_card hm] at h
  · have h := layerAvg_mono (f := f) (g := fun _ : Finset (Fin n) => (n : ℝ) * H) (fun S => by
      have h1 := hf.monotone (subset_univ S)
      rw [hf.univ_eq, Fintype.card_fin] at h1
      exact h1) m
    rwa [layerAvg_const hm] at h

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]

theorem cor_layer_entropy_exact (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (hd : 0 < d) (hA : IsUnit A) (hμ : B0139.Statements.IsProbability μ) (k : ℕ) {m : ℕ}
    (hm : m ≤ d ^ k) :
    B0139.Statements.meanOutputEntropy p A μ k ((m : ℝ) / (d : ℝ) ^ k) ≤
        layerEntropy p A μ k m / (d : ℝ) ^ k ∧
      layerEntropy p A μ k m / (d : ℝ) ^ k ≤
        min ((m : ℝ) / (d : ℝ) ^ k) (B0139.Statements.condEntropy p μ Prod.fst Prod.snd) := by
  have hμ' : IsLaw μ := hμ
  have hf := isPolymatroid_outputEntropy hμ' (kronPow_isUnit hA k)
  have hN : ((d ^ k : ℕ) : ℝ) = (d : ℝ) ^ k := Nat.cast_pow d k
  have hNpos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.2 hd) k
  rw [meanOutputEntropy_eq_bern, layerEntropy_eq, condEntropy_fst_snd]
  constructor
  · have h := bern_le_layerAvg hf.submodular hm
    rw [hN] at h
    exact div_le_div_of_nonneg_right h hNpos.le
  · have h := layerAvg_le_card_min hf hm
    rw [hN] at h
    refine le_min (div_le_div_of_nonneg_right (h.trans (min_le_left _ _)) hNpos.le) ?_
    rw [div_le_iff₀ hNpos]
    have h2 := h.trans (min_le_right _ _)
    linarith

end Transfer

end P0024Polar
