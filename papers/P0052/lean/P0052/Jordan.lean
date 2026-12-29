module

public import P0052.Theorems

@[expose] public section

namespace P0052

open B0163 Module

variable {D : ℕ} (G : Subgroup (GL (Fin D) ℂ)) [Fintype G]

theorem norm_conj_mul_inv_sub_one_le (x b : G) :
    ‖groupCLM G (x * b * x⁻¹ * b⁻¹) - 1‖ ≤ 2 * ‖groupCLM G b - 1‖ := by
  have hx : groupCLM G x * groupCLM G x⁻¹ = 1 := by
    rw [← groupCLM_mul, mul_inv_cancel, groupCLM_one]
  have hb : groupCLM G b * groupCLM G b⁻¹ = 1 := by
    rw [← groupCLM_mul, mul_inv_cancel, groupCLM_one]
  have h1 : groupCLM G (x * b * x⁻¹ * b⁻¹) =
      groupCLM G x * groupCLM G b * groupCLM G (x⁻¹ * b⁻¹) := by
    rw [← groupCLM_mul, ← groupCLM_mul]
    congr 1
    group
  have h2 : groupCLM G (x⁻¹ * b⁻¹) = groupCLM G x⁻¹ * groupCLM G b⁻¹ := groupCLM_mul G _ _
  have e : groupCLM G (x * b * x⁻¹ * b⁻¹) - 1 =
      groupCLM G x * (groupCLM G b - 1) * groupCLM G (x⁻¹ * b⁻¹) -
        (groupCLM G b - 1) * groupCLM G b⁻¹ := by
    rw [h1, h2]
    calc groupCLM G x * groupCLM G b * (groupCLM G x⁻¹ * groupCLM G b⁻¹) - 1 =
        groupCLM G x * groupCLM G b * (groupCLM G x⁻¹ * groupCLM G b⁻¹) -
          groupCLM G b * groupCLM G b⁻¹ := by rw [hb]
      _ = groupCLM G x * (groupCLM G b - 1) * (groupCLM G x⁻¹ * groupCLM G b⁻¹) -
          (groupCLM G b - 1) * groupCLM G b⁻¹ +
            (groupCLM G x * groupCLM G x⁻¹ - 1) * groupCLM G b⁻¹ := by noncomm_ring
      _ = _ := by rw [hx, sub_self, zero_mul, add_zero]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul_groupCLM, norm_groupCLM_mul]
  linarith

theorem commutator_eq_one_of_half (a b : G) (hb : ‖groupCLM G b - 1‖ < 1 / 2)
    (h : a * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * a) : a * b * a⁻¹ * b⁻¹ = 1 := by
  apply eq_one_of_norm_pow_sub_one_lt G
  intro k
  rw [commutator_pow G a b h k]
  refine (norm_conj_mul_inv_sub_one_le G (a ^ k) b).trans_lt ?_
  linarith

theorem commute_of_norm_lt_half (a b : G) (ha : ‖groupCLM G a - 1‖ < 1 / 2)
    (hb : ‖groupCLM G b - 1‖ < 1 / 2) : a * b = b * a := by
  set q : ℝ := 2 * ‖groupCLM G a - 1‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith
  set B : ℕ → G := fun k => (fun x => a * x * a⁻¹ * x⁻¹)^[k] b with hB
  have hBsucc : ∀ k, B (k + 1) = a * B k * a⁻¹ * (B k)⁻¹ := fun k => by
    simp only [hB, Function.iterate_succ_apply']
  have hbound : ∀ k, ‖groupCLM G (B k) - 1‖ ≤ q ^ k * ‖groupCLM G b - 1‖ := by
    intro k
    induction k with
    | zero => simp [hB]
    | succ k ih =>
      rw [hBsucc]
      refine (norm_commutator_sub_one_le G a (B k)).trans ?_
      have h2 : 2 * (‖groupCLM G a - 1‖ * ‖groupCLM G (B k) - 1‖) =
          q * ‖groupCLM G (B k) - 1‖ := by rw [hq]; ring
      rw [h2]
      calc q * ‖groupCLM G (B k) - 1‖ ≤ q * (q ^ k * ‖groupCLM G b - 1‖) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * ‖groupCLM G b - 1‖ := by ring
  have hsmall : ∀ k, ‖groupCLM G (B k) - 1‖ < 1 / 2 := fun k => by
    refine (hbound k).trans_lt ?_
    have : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1.le
    nlinarith [norm_nonneg (groupCLM G b - 1)]
  have hpos : ∀ g : G, g ≠ 1 → 0 < ‖groupCLM G g - 1‖ := by
    intro g hg
    rw [norm_pos_iff, sub_ne_zero, ← groupCLM_one]
    exact fun h => hg (groupCLM_injective G h)
  have heventually : ∃ K, ∀ k ≥ K, B k = 1 := by
    by_cases hall : ∀ g : G, g = 1
    · exact ⟨0, fun k _ => hall _⟩
    simp only [not_forall] at hall
    obtain ⟨g0, hg0⟩ := hall
    set s := Finset.univ.filter (fun g : G => g ≠ 1) with hs
    have hsne : s.Nonempty := ⟨g0, by simp [hs, hg0]⟩
    set m0 := s.inf' hsne fun g => ‖groupCLM G g - 1‖ with hm0
    have hm0pos : 0 < m0 := by
      rw [hm0, Finset.lt_inf'_iff]
      intro g hg
      exact hpos g (Finset.mem_filter.1 hg).2
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hm0pos hq1
    refine ⟨K, fun k hk => ?_⟩
    by_contra hne
    have hle : m0 ≤ ‖groupCLM G (B k) - 1‖ := by
      rw [hm0]
      exact Finset.inf'_le (fun g : G => ‖groupCLM G g - 1‖)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (B k), hne⟩)
    have h1 := hbound k
    have h2 : q ^ k ≤ q ^ K := pow_le_pow_of_le_one hq0 hq1.le hk
    have h3 : ‖groupCLM G b - 1‖ ≤ 1 := by linarith
    have h4 := norm_nonneg (groupCLM G b - 1)
    have h5 : (0 : ℝ) ≤ q ^ k := by positivity
    nlinarith
  obtain ⟨K, hK⟩ := heventually
  have hstep : ∀ k, 1 ≤ k → B (k + 1) = 1 → B k = 1 := by
    intro k hk h1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hBsucc] at h1 ⊢
    apply commutator_eq_one_of_half G a (B j) (hsmall j)
    rw [← hBsucc]
    exact mul_comm_of_commutator_eq_one G h1
  have hdown : ∀ i ≤ K, B (K - i + 1) = 1 := by
    intro i
    induction i with
    | zero => intro _; exact hK _ (by omega)
    | succ i ih =>
      intro hi
      have := hstep (K - i) (by omega) (ih (by omega))
      rwa [show K - (i + 1) + 1 = K - i by omega]
  have hB1 : B 1 = 1 := by
    have := hdown K le_rfl
    rwa [Nat.sub_self, zero_add] at this
  rw [hBsucc 0] at hB1
  exact mul_comm_of_commutator_eq_one G hB1

theorem jordan_half :
    ∀ (D : ℕ) (G : Subgroup (GL (Fin D) ℂ)), Finite G →
      ∃ A : Subgroup G, A.Normal ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        A.index ≤ 5 ^ (2 * D ^ 2) := by
  intro D G hG
  have : Fintype G := Fintype.ofFinite G
  classical
  set S : Set G := {g | ‖groupCLM G g - 1‖ < 1 / 2} with hSdef
  have hconj : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S := by
    intro g s hs
    have hgg : groupCLM G g * groupCLM G g⁻¹ = 1 := by
      rw [← groupCLM_mul, mul_inv_cancel, groupCLM_one]
    have e : groupCLM G (g * s * g⁻¹) - 1 =
        groupCLM G g * (groupCLM G s - 1) * groupCLM G g⁻¹ := by
      rw [groupCLM_mul, groupCLM_mul, mul_sub, sub_mul, mul_one, hgg]
    show ‖groupCLM G (g * s * g⁻¹) - 1‖ < 1 / 2
    rw [e, norm_mul_groupCLM, norm_groupCLM_mul]
    exact hs
  have hnormal : (Subgroup.closure S).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      exact Subgroup.subset_closure (hconj g s hs)
    exact hle hn
  have hcomm : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
    have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      exact commute_of_norm_lt_half G y x hy hx
    have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S : Set G) := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      exact ((Subgroup.mem_centralizer_iff.1 (h1 hh)) s hs).symm
    intro x hx y hy
    exact (Subgroup.mem_centralizer_iff.1 (h2 hy)) x hx
  refine ⟨Subgroup.closure S, hnormal, hcomm, ?_⟩
  have : Fintype (G ⧸ Subgroup.closure S) := Fintype.ofFinite _
  let φ : G ⧸ Subgroup.closure S →
      (InvariantNormSpace G →L[ℂ] InvariantNormSpace G) :=
    fun q => groupCLM G q.out
  have hsep : ∀ q₁ q₂ : G ⧸ Subgroup.closure S, q₁ ≠ q₂ → (1 / 2 : ℝ) ≤ ‖φ q₁ - φ q₂‖ := by
    intro q₁ q₂ hne
    have hnot : q₁.out⁻¹ * q₂.out ∉ S := fun hmem => hne (by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact Subgroup.subset_closure hmem)
    have e : groupCLM G q₁.out - groupCLM G q₂.out =
        groupCLM G q₁.out * (1 - groupCLM G (q₁.out⁻¹ * q₂.out)) := by
      rw [mul_sub, mul_one, ← groupCLM_mul, mul_inv_cancel_left]
    have h1 : (1 / 2 : ℝ) ≤ ‖groupCLM G (q₁.out⁻¹ * q₂.out) - 1‖ := not_lt.1 hnot
    have h2 : ‖φ q₁ - φ q₂‖ = ‖groupCLM G (q₁.out⁻¹ * q₂.out) - 1‖ := by
      show ‖groupCLM G q₁.out - groupCLM G q₂.out‖ = _
      rw [e, norm_groupCLM_mul, norm_sub_rev]
    rw [h2]
    exact h1
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    by_contra hne
    have := hsep q₁ q₂ hne
    rw [h, sub_self, norm_zero] at this
    norm_num at this
  have hpack := card_le_of_separated_of_norm_le_complex (Finset.univ.image φ) zero_le_one
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (fun c hc => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
      exact norm_groupCLM_le G q.out)
    (fun c hc d hd hcd => by
      obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.1 hd
      exact hsep q₁ q₂ fun h => hcd (by rw [h]))
  rw [finrank_continuousLinearMap, Finset.card_image_of_injective _ hinj,
    Finset.card_univ] at hpack
  have h5 : (1 + 2 * 1 / (1 / 2) : ℝ) = 5 := by norm_num
  rw [h5] at hpack
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  exact_mod_cast hpack

end P0052
