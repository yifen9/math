module

public import P0061.Theorems
public import B0175.Entropy.MarkerEntropy

@[expose] public section

namespace P0061

open B0080 B0175 MeasureTheory Filter Topology

theorem card_periodicPoints_le {Γ : Type*} [Group Γ] (L N : Subgroup Γ) [N.Normal] {B : Type*}
    [Finite B] (Z : Set (L → B)) [Finite (L ⧸ N.subgroupOf L)] :
    Nat.card (periodicPoints L N Z) ≤ Nat.card B ^ (N.subgroupOf L).index := by
  let F : periodicPoints L N Z → (L ⧸ N.subgroupOf L → B) := fun y q => y.1 q.out
  have hper : ∀ y ∈ periodicPoints L N Z, ∀ (l : L) (n : N.subgroupOf L), y (l * n) = y l := by
    intro y hy l n
    have hmem : ((l * (n : L) * l⁻¹ : L) : Γ) ∈ N := by
      have h := ‹N.Normal›.conj_mem _ (Subgroup.mem_subgroupOf.1 n.2) (l : Γ)
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h
    have h := hy.2 (l * n * l⁻¹) hmem l
    rwa [inv_mul_cancel_right] at h
  have hF : Function.Injective F := by
    intro y y' h
    apply Subtype.ext
    funext l
    have hl := congrFun h (QuotientGroup.mk l)
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf L) l
    simp only [F, hn] at hl
    rw [← hper y.1 y.2 l n, hl, hper y'.1 y'.2 l n]
  have h := Nat.card_le_card_of_injective F hF
  rw [Nat.card_fun] at h
  exact h

theorem log_card_periodicPoints_div_le {Γ : Type*} [Group Γ] (L N : Subgroup Γ) [N.Normal]
    {B : Type*} [Finite B] (Z : Set (L → B)) :
    Real.log (Nat.card (periodicPoints L N Z)) / ((N.subgroupOf L).index : ℝ) ≤
      Real.log (Nat.card B) := by
  rcases Nat.eq_zero_or_pos (N.subgroupOf L).index with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact Real.log_natCast_nonneg _
  · have : Finite (L ⧸ N.subgroupOf L) := Nat.finite_of_card_ne_zero hpos.ne'
    have hb : (Nat.card (periodicPoints L N Z) : ℝ) ≤
        (Nat.card B : ℝ) ^ (N.subgroupOf L).index := by
      exact_mod_cast card_periodicPoints_le L N Z
    rw [div_le_iff₀ (by exact_mod_cast hpos)]
    rcases Nat.eq_zero_or_pos (Nat.card (periodicPoints L N Z)) with hz | hz
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    · calc Real.log (Nat.card (periodicPoints L N Z))
          ≤ Real.log ((Nat.card B : ℝ) ^ (N.subgroupOf L).index) :=
            Real.log_le_log (by exact_mod_cast hz) hb
        _ = Real.log (Nat.card B) * (N.subgroupOf L).index := by
            rw [Real.log_pow, mul_comm]

theorem sum_classesBelow_le_one (p : ℕ) [Fact p.Prime] (J : ℕ) :
    ∑ κ ∈ classesBelow (p := p) J, 1 / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) ≤ 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hQ1 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.2 (pow_pos hp 2).ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  let g : ℕ → ℝ := fun m => 1 / ((p : ℝ) ^ 2) ^ (m + 1)
  have e : ∑ κ ∈ classesBelow (p := p) J, 1 / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) =
      ∑ x ∈ (Finset.range J ×ˢ Finset.range (p ^ 2)).filter
        (fun κ : ℕ × ℕ => 0 < κ.2 ∧ κ.2 < p ^ 2), g x.1 :=
    Finset.sum_subtype_eq_sum_filter (fun x : ℕ × ℕ => g x.1)
  have key : ∀ m : ℕ, (∑ l ∈ Finset.range (p ^ 2), if 0 < l ∧ l < p ^ 2 then g m else 0) =
      ((p : ℝ) ^ 2 - 1) * g m := by
    intro m
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have e' : (Finset.range (p ^ 2)).filter (fun l => 0 < l ∧ l < p ^ 2) =
        Finset.Ioo 0 (p ^ 2) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      omega
    rw [e', Nat.card_Ioo, Nat.sub_zero, Nat.cast_sub hQ1, Nat.cast_pow, Nat.cast_one]
  have geo : ∀ J : ℕ, ∑ m ∈ Finset.range J, ((p : ℝ) ^ 2 - 1) * g m =
      1 - 1 / ((p : ℝ) ^ 2) ^ J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g]
      field_simp
      ring
  rw [e, Finset.sum_filter, Finset.sum_product]
  dsimp only
  simp only [key, geo]
  exact sub_le_self _ (by positivity)

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)

include hL hψ hY in
theorem soficEntropy_markerSystem_eq_lim {W₀ : ∀ i κ, Finset (L i κ)}
    {P : ∀ i κ, AddSubgroup (W₀ i κ → Fin d → ZMod p)}
    (hYZ : ∀ i κ, (Y i κ : Set (L i κ → Fin d → ZMod p)) ⊆
      finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ))
    {σ c₀ : M} (hσ : ψ σ = Multiplicative.ofAdd 1) (hc₀ : ψ c₀ = 1)
    (c : ℕ → Subgroup Γ) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hord : Tendsto (fun j => ((c j).subgroupOf (Subgroup.zpowers (c₀ : Γ))).index) atTop
      atTop)
    (hψc : ∀ j (m : M), (m : Γ) ∈ c j → psiResidue (p := p) ψ j m = 0)
    [Infinite (Γ ⧸ M)] (hsepM : ∀ g ∉ M, ∀ᶠ j in atTop, g ∉ M ⊔ c j)
    (hsep : ∀ i κ, ∀ g ∉ L i κ, ∀ᶠ j in atTop, g ∉ L i κ ⊔ c j)
    (C : ℕ → ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
    (hCinv : ∀ j i κ, ∀ l₀ : L i κ, ∀ y ∈ C j i κ, (fun l => y (l₀ * l)) ∈ C j i κ)
    (hCper : ∀ j i κ, ∀ y ∈ C j i κ, ∀ m : L i κ, (m : Γ) ∈ c j → ∀ l, y (m * l) = y l)
    (hpat : ∀ i κ (F : Finset (L i κ)), ∀ᶠ j in atTop,
      (fun y : L i κ → Fin d → ZMod p => fun f : F => y f) '' (C j i κ : Set _) =
        (fun y : L i κ → Fin d → ZMod p => fun f : F => y f) '' (Y i κ : Set _))
    (hCfin : ∀ j i κ, Finite (C j i κ)) (γ : Λ → MarkerClass p → ℝ)
    (hlow : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (C j i κ)) /
      ((c j).subgroupOf (L i κ)).index) atTop (𝓝 (γ i κ)))
    (hup : ∀ i κ, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L i κ) (c j)
      (finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ)))) / ((c j).subgroupOf (L i κ)).index)
        atTop (𝓝 (γ i κ))) :
    (∀ i κ, 0 ≤ γ i κ ∧ γ i κ ≤ d * Real.log p) ∧
    Monotone (fun J => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
      γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) ∧
    (∀ J, ∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) ≤
      Fintype.card Λ * (d * Real.log p)) ∧
    ∃ s : ℝ, Tendsto (fun J => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
      γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) atTop (𝓝 s) ∧
      soficMeasureEntropy (markerMeasure ψ L Y hYc) c = s ∧
      soficTopologicalEntropy (markerSystem ψ L Y) c = s := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hB : Real.log (Nat.card (Fin d → ZMod p)) = d * Real.log p := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  have hγ : ∀ i κ, 0 ≤ γ i κ ∧ γ i κ ≤ d * Real.log p := by
    intro i κ
    refine ⟨ge_of_tendsto' (hlow i κ) fun j => ?_, le_of_tendsto' (hup i κ) fun j => ?_⟩
    · have : Finite (C j i κ) := hCfin j i κ
      have : Nonempty (C j i κ) := ⟨0⟩
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 Nat.card_pos)) (Nat.cast_nonneg _)
    · rw [← hB]
      exact log_card_periodicPoints_div_le (L i κ) (c j) _
  have hdlog : 0 ≤ (d : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hmono : Monotone (fun J => ∑ i, ∑ κ ∈ classesBelow (p := p) J,
      γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) := by
    intro J J' hJ
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro κ hκ
      rw [mem_classesBelow] at hκ ⊢
      omega
    · intro κ _ _
      exact div_nonneg (hγ i κ).1 (by positivity)
  have hbound : ∀ J, ∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) ≤
      Fintype.card Λ * (d * Real.log p) := by
    intro J
    have hi : ∀ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) ≤
        d * Real.log p := by
      intro i
      calc ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)
          ≤ ∑ κ ∈ classesBelow (p := p) J, d * Real.log p * (1 / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)) :=
            Finset.sum_le_sum fun κ _ => by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hγ i κ).2 (by positivity)
        _ = d * Real.log p * ∑ κ ∈ classesBelow (p := p) J, 1 / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ d * Real.log p * 1 := mul_le_mul_of_nonneg_left (sum_classesBelow_le_one p J) hdlog
        _ = d * Real.log p := mul_one _
    calc ∑ i, ∑ κ ∈ classesBelow (p := p) J, γ i κ / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1)
        ≤ ∑ _i : Λ, (d : ℝ) * Real.log p := Finset.sum_le_sum fun i _ => hi i
      _ = Fintype.card Λ * (d * Real.log p) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlim := tendsto_atTop_ciSup hmono ⟨Fintype.card Λ * (d * Real.log p), by
    rintro _ ⟨J, rfl⟩
    exact hbound J⟩
  obtain ⟨h1, h2⟩ := soficEntropy_markerSystem_eq ψ hL hψ hYc hY hYZ hσ hc₀ c hord hψc hsepM
    hsep C hCinv hCper hpat hCfin γ hlow hup _ hlim
  exact ⟨hγ, hmono, hbound, _, hlim, h1, h2⟩

end P0061
