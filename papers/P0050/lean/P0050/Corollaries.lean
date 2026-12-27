module

public import P0050.General
public import P0050.Dilution

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

theorem deficit_add_errors_eq {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    ingletonDeficit μ U V A B + condMutualInfo μ U A V + condMutualInfo μ U B V =
      condEntropy μ U V - condEntropy μ U (fun ω => (A ω, B ω)) - condMutualInfo μ A B U := by
  have p1 := entropy_pair_comm μ hμ.1 V A
  have p2 := entropy_pair_comm μ hμ.1 V B
  have p3 := entropy_triple_swap μ hμ.1 U V A
  have p4 := entropy_triple_swap μ hμ.1 U V B
  have p5 := entropy_pair_comm μ hμ.1 A U
  have p6 := entropy_pair_comm μ hμ.1 B U
  have p7 := entropy_triple_rotate μ hμ.1 A B U
  simp only [ingletonDeficit, mutualInfo, condMutualInfo, condEntropy]
  linarith

theorem cor_deficit_identity {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    ingletonDeficit μ U V A B + condMutualInfo μ U A V + condMutualInfo μ U B V =
        condEntropy μ U V - condEntropy μ U (fun ω => (A ω, B ω)) - condMutualInfo μ A B U ∧
      ingletonDeficit μ U V A B + condMutualInfo μ V A U + condMutualInfo μ V B U =
        condEntropy μ V U - condEntropy μ V (fun ω => (A ω, B ω)) - condMutualInfo μ A B V := by
  refine ⟨deficit_add_errors_eq hμ U V A B, ?_⟩
  rw [← ingletonDeficit_swap hμ.1 U V A B]
  exact deficit_add_errors_eq hμ V U A B

theorem cor_joint_density_eq {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    ∑ ω, μ ω * jointLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B -
        condMutualInfo μ V A U - condMutualInfo μ V B U -
        condEntropy μ (fun ω => (U ω, V ω)) (fun ω => (A ω, B ω)) := by
  rw [sum_mul_jointLogRatio_eq μ U V A B hμ]
  have h2 := (cor_deficit_identity hμ U V A B).2
  have q1 := entropy_triple_rotate μ hμ.1 A B V
  have q2 : entropy μ (fun ω => ((U ω, V ω), (A ω, B ω))) =
      entropy μ (fun ω => (U ω, V ω, A ω, B ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [condEntropy, condMutualInfo] at h2 ⊢
  linarith

theorem cor_posterior_density_eq {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] [Fintype S₃]
    [Fintype S₄] {μ : Ω → ℝ} (hμ : IsLaw μ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃)
    (B : Ω → S₄) :
    ∑ ω, μ ω * posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      ingletonDeficit μ U V A B + condMutualInfo μ U A V + condMutualInfo μ U B V +
        ∑ t : S₃ × S₄, law μ (fun ω => (A ω, B ω)) t *
          log (law μ (fun ω => (A ω, B ω)) t / condIndepLaw μ U A B t.1 t.2) := by
  have h1 : ∑ ω, μ ω * posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      ∑ ω, μ ω * log (law μ (fun ω => (A ω, U ω)) (A ω, U ω)) +
      ∑ ω, μ ω * log (law μ (fun ω => (B ω, U ω)) (B ω, U ω)) +
      ∑ ω, μ ω * log (law μ V (V ω)) - ∑ ω, μ ω * log (law μ U (U ω)) -
      ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω)) -
      ∑ ω, μ ω * log (law μ (fun ω => (U ω, V ω)) (U ω, V ω)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · have ha := law_pos hμ.1 (fun ω => (A ω, U ω)) hω
      have hb := law_pos hμ.1 (fun ω => (B ω, U ω)) hω
      have hv := law_pos hμ.1 V hω
      have hu := law_pos hμ.1 U hω
      have hq := condIndepLaw_pos μ U A B hμ.1 hω
      have huv := law_pos hμ.1 (fun ω => (U ω, V ω)) hω
      rw [posteriorLogRatio, log_div (mul_pos (mul_pos ha hb) hv).ne'
        (mul_pos (mul_pos hu hq) huv).ne', log_mul (mul_pos ha hb).ne' hv.ne',
        log_mul ha.ne' hb.ne', log_mul (mul_pos hu hq).ne' huv.ne', log_mul hu.ne' hq.ne']
      ring
  have hsplit : ∑ ω, μ ω * log (condIndepLaw μ U A B (A ω) (B ω)) =
      ∑ ω, μ ω * log (law μ (fun ω => (A ω, B ω)) (A ω, B ω)) -
        ∑ ω, μ ω * log (law μ (fun ω => (A ω, B ω)) (A ω, B ω) /
          condIndepLaw μ U A B (A ω) (B ω)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | hω
    · rw [← h0]
      ring
    · rw [← mul_sub, log_div (law_pos hμ.1 (fun ω => (A ω, B ω)) hω).ne'
        (condIndepLaw_pos μ U A B hμ.1 hω).ne', sub_sub_cancel]
  have hD : ∑ ω, μ ω * log (law μ (fun ω => (A ω, B ω)) (A ω, B ω) /
      condIndepLaw μ U A B (A ω) (B ω)) = ∑ t : S₃ × S₄, law μ (fun ω => (A ω, B ω)) t *
        log (law μ (fun ω => (A ω, B ω)) t / condIndepLaw μ U A B t.1 t.2) := by
    have e := sum_mul_comp hμ.1 (fun ω => (A ω, B ω))
      (fun t => log (law μ (fun ω => (A ω, B ω)) t / condIndepLaw μ U A B t.1 t.2))
    simp only at e
    rw [e]
    exact sum_subset (subset_univ _) fun t _ ht => by
      rw [law_eq_zero_of_notMem hμ.1 ht, zero_mul]
  have hAB := sum_mul_log_law hμ.1 (fun ω => (A ω, B ω))
  have hAU := sum_mul_log_law hμ.1 (fun ω => (A ω, U ω))
  have hBU := sum_mul_log_law hμ.1 (fun ω => (B ω, U ω))
  have hV := sum_mul_log_law hμ.1 V
  have hU := sum_mul_log_law hμ.1 U
  have hUV := sum_mul_log_law hμ.1 (fun ω => (U ω, V ω))
  have c1 := entropy_pair_comm μ hμ.1 A U
  have c2 := entropy_pair_comm μ hμ.1 B U
  have c3 := entropy_pair_comm μ hμ.1 A V
  have c4 := entropy_pair_comm μ hμ.1 B V
  have c5 := entropy_triple_swap μ hμ.1 U A V
  have c6 := entropy_triple_swap μ hμ.1 U B V
  rw [h1, hsplit, hD]
  simp only [ingletonDeficit, mutualInfo, condMutualInfo]
  linarith

theorem cor_posterior_pointwise {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) {ω : Ω}
    (hω : 0 < μ ω) :
    posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
        -log (law μ (fun ω => (U ω, V ω)) (U ω, V ω) / law μ U (U ω)) +
          log (law μ (fun ω => (A ω, U ω)) (A ω, U ω) / law μ U (U ω)) +
          log (law μ (fun ω => (B ω, U ω)) (B ω, U ω) / law μ U (U ω)) +
          log (law μ V (V ω)) - log (condIndepLaw μ U A B (A ω) (B ω)) ∧
      posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
        log (law μ (fun ω => (A ω, U ω)) (A ω, U ω) * law μ (fun ω => (B ω, U ω)) (B ω, U ω) /
          law μ U (U ω) / condIndepLaw μ U A B (A ω) (B ω) /
            (law μ (fun ω => (U ω, V ω)) (U ω, V ω) / law μ V (V ω))) := by
  have ha := law_pos hμ (fun ω => (A ω, U ω)) hω
  have hb := law_pos hμ (fun ω => (B ω, U ω)) hω
  have hv := law_pos hμ V hω
  have hu := law_pos hμ U hω
  have hq := condIndepLaw_pos μ U A B hμ hω
  have huv := law_pos hμ (fun ω => (U ω, V ω)) hω
  have e0 : posteriorLogRatio μ U V A B (U ω) (V ω) (A ω) (B ω) =
      log (law μ (fun ω => (A ω, U ω)) (A ω, U ω)) +
        log (law μ (fun ω => (B ω, U ω)) (B ω, U ω)) + log (law μ V (V ω)) -
        log (law μ U (U ω)) - log (condIndepLaw μ U A B (A ω) (B ω)) -
        log (law μ (fun ω => (U ω, V ω)) (U ω, V ω)) := by
    rw [posteriorLogRatio, log_div (mul_pos (mul_pos ha hb) hv).ne'
      (mul_pos (mul_pos hu hq) huv).ne', log_mul (mul_pos ha hb).ne' hv.ne',
      log_mul ha.ne' hb.ne', log_mul (mul_pos hu hq).ne' huv.ne', log_mul hu.ne' hq.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [e0, log_div huv.ne' hu.ne', log_div ha.ne' hu.ne', log_div hb.ne' hu.ne']
    ring
  · rw [e0, log_div (div_pos (div_pos (mul_pos ha hb) hu) hq).ne' (div_pos huv hv).ne',
      log_div (div_pos (mul_pos ha hb) hu).ne' hq.ne', log_div (mul_pos ha hb).ne' hu.ne',
      log_mul ha.ne' hb.ne', log_div huv.ne' hv.ne']
    ring

def padLaw {Ω W : Type} (μ : Ω → ℝ) (w : W → ℝ) : Ω × W → ℝ := fun q => μ q.1 * w q.2

theorem isLaw_pad {Ω W : Type} [Fintype Ω] [Fintype W] {μ : Ω → ℝ} {w : W → ℝ} (hμ : IsLaw μ)
    (hw : IsLaw w) : IsLaw (padLaw μ w) := by
  refine ⟨fun q => mul_nonneg (hμ.1 q.1) (hw.1 q.2), ?_⟩
  rw [Fintype.sum_prod_type]
  calc ∑ ω, ∑ t, padLaw μ w (ω, t) = ∑ ω, μ ω := sum_congr rfl fun ω _ => by
        show ∑ t, μ ω * w t = μ ω
        rw [← mul_sum, hw.2, mul_one]
    _ = 1 := hμ.2

theorem law_pad_pair {Ω W S : Type} [Fintype Ω] [Fintype W] (μ : Ω → ℝ) (w : W → ℝ)
    (F : Ω → S) (s : S) (t : W) :
    law (padLaw μ w) (fun q => (F q.1, q.2)) (s, t) = law μ F s * w t := by
  have e : law (padLaw μ w) (fun q => (F q.1, q.2)) (s, t) =
      ∑ q ∈ (univ.filter fun ω => F ω = s) ×ˢ ({t} : Finset W), padLaw μ w q := by
    unfold law
    congr 1
    ext ⟨ω, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
  rw [e, sum_product]
  simp only [sum_singleton]
  show ∑ ω ∈ univ.filter (fun ω => F ω = s), μ ω * w t = law μ F s * w t
  rw [← sum_mul]
  rfl

theorem law_id_eq {W : Type} [Fintype W] (w : W → ℝ) (t : W) : law w (fun t => t) t = w t := by
  rw [law_eq_sum_ite]
  calc ∑ x, w x * (if x = t then 1 else 0) = w t * (if t = t then 1 else 0) :=
        Fintype.sum_eq_single t fun x hx => by simp [hx]
    _ = w t := by simp

theorem entropy_pad {Ω W S : Type} [Fintype Ω] [Fintype W] {μ : Ω → ℝ} {w : W → ℝ}
    (hμ : IsLaw μ) (hw : IsLaw w) (F : Ω → S) :
    entropy (padLaw μ w) (fun q => (F q.1, q.2)) = entropy μ F + entropy w (fun t => t) := by
  rw [entropy_eq (isLaw_pad hμ hw).1, entropy_eq hμ.1, entropy_eq hw.1, Fintype.sum_prod_type]
  have key : ∀ ω t, padLaw μ w (ω, t) *
      -log (law (padLaw μ w) (fun q => (F q.1, q.2)) (F ω, t)) =
        w t * (μ ω * -log (law μ F (F ω))) + μ ω * (w t * -log (law w (fun t => t) t)) := by
    intro ω t
    rw [law_pad_pair, law_id_eq]
    show μ ω * w t * -log (law μ F (F ω) * w t) = _
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · rcases (hw.1 t).eq_or_lt with h' | h'
      · rw [← h']
        ring
      · rw [log_mul (law_pos hμ.1 F h).ne' h'.ne']
        ring
  calc ∑ ω, ∑ t, padLaw μ w (ω, t) *
        -log (law (padLaw μ w) (fun q => (F q.1, q.2)) (F ω, t)) =
        ∑ ω, ∑ t, (w t * (μ ω * -log (law μ F (F ω))) +
          μ ω * (w t * -log (law w (fun t => t) t))) :=
        sum_congr rfl fun ω _ => sum_congr rfl fun t _ => key ω t
    _ = ∑ ω, (μ ω * -log (law μ F (F ω)) +
          μ ω * ∑ t, w t * -log (law w (fun t => t) t)) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, hw.2, one_mul]
    _ = ∑ ω, μ ω * -log (law μ F (F ω)) + ∑ t, w t * -log (law w (fun t => t) t) := by
        rw [sum_add_distrib, ← sum_mul, hμ.2, one_mul]

theorem entropy_pad_congr {Ω W S T : Type} [Fintype Ω] [Fintype W] {μ : Ω → ℝ} {w : W → ℝ}
    (hμ : IsLaw μ) (hw : IsLaw w) {f : Ω × W → T} (F : Ω → S)
    (hf : ∀ q q', f q = f q' ↔ (F q.1, q.2) = (F q'.1, q'.2)) :
    entropy (padLaw μ w) f = entropy μ F + entropy w (fun t => t) := by
  rw [← entropy_pad hμ hw F]
  exact entropy_congr (isLaw_pad hμ hw).1 fun q q' _ _ => hf q q'

theorem cor_padding {Ω W S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype W] {μ : Ω → ℝ} {w : W → ℝ}
    (hμ : IsLaw μ) (hw : IsLaw w) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    IsLaw (padLaw μ w) ∧
      ingletonDeficit (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2))
        (fun q => (A q.1, q.2)) (fun q => (B q.1, q.2)) = ingletonDeficit μ U V A B ∧
      condMutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (A q.1, q.2))
        (fun q => (V q.1, q.2)) = condMutualInfo μ U A V ∧
      condMutualInfo (padLaw μ w) (fun q => (V q.1, q.2)) (fun q => (A q.1, q.2))
        (fun q => (U q.1, q.2)) = condMutualInfo μ V A U ∧
      condMutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (B q.1, q.2))
        (fun q => (V q.1, q.2)) = condMutualInfo μ U B V ∧
      condMutualInfo (padLaw μ w) (fun q => (V q.1, q.2)) (fun q => (B q.1, q.2))
        (fun q => (U q.1, q.2)) = condMutualInfo μ V B U ∧
      mutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2)) =
        mutualInfo μ U V + entropy w (fun t => t) := by
  have h1 : ∀ {S : Type} (F : Ω → S), entropy (padLaw μ w) (fun q => (F q.1, q.2)) =
      entropy μ F + entropy w (fun t => t) := fun F => entropy_pad hμ hw F
  have h2 : ∀ {S T : Type} (F : Ω → S) (G : Ω → T),
      entropy (padLaw μ w) (fun q => ((F q.1, q.2), (G q.1, q.2))) =
        entropy μ (fun ω => (F ω, G ω)) + entropy w (fun t => t) := fun F G =>
    entropy_pad_congr hμ hw (fun ω => (F ω, G ω)) fun q q' => by
      simp only [Prod.mk.injEq]
      tauto
  have h3 : ∀ {S T R : Type} (F : Ω → S) (G : Ω → T) (H : Ω → R),
      entropy (padLaw μ w) (fun q => ((F q.1, q.2), (G q.1, q.2), (H q.1, q.2))) =
        entropy μ (fun ω => (F ω, G ω, H ω)) + entropy w (fun t => t) := fun F G H =>
    entropy_pad_congr hμ hw (fun ω => (F ω, G ω, H ω)) fun q q' => by
      simp only [Prod.mk.injEq]
      tauto
  have mi : ∀ {S T : Type} (F : Ω → S) (G : Ω → T),
      mutualInfo (padLaw μ w) (fun q => (F q.1, q.2)) (fun q => (G q.1, q.2)) =
        mutualInfo μ F G + entropy w (fun t => t) := by
    intro S T F G
    simp only [mutualInfo]
    rw [h1 F, h1 G, h2 F G]
    ring
  have cmi : ∀ {S T R : Type} (F : Ω → S) (G : Ω → T) (H : Ω → R),
      condMutualInfo (padLaw μ w) (fun q => (F q.1, q.2)) (fun q => (G q.1, q.2))
        (fun q => (H q.1, q.2)) = condMutualInfo μ F G H := by
    intro S T R F G H
    simp only [condMutualInfo]
    rw [h2 F H, h2 G H, h1 H, h3 F G H]
    ring
  refine ⟨isLaw_pad hμ hw, ?_, cmi U A V, cmi V A U, cmi U B V, cmi V B U, mi U V⟩
  simp only [ingletonDeficit]
  rw [mi U V, mi A B, cmi U V A, cmi U V B]
  ring

theorem cor_padding_tests {Ω W S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype W] {μ : Ω → ℝ}
    {w : W → ℝ} (hμ : IsLaw μ) (hw : IsLaw w) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃)
    (B : Ω → S₄) (c ε : ℝ) :
    (0 < mutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2)) ∧
      condMutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (A q.1, q.2))
        (fun q => (V q.1, q.2)) ≤
          ε * mutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2)) ∧
      condMutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (B q.1, q.2))
        (fun q => (V q.1, q.2)) ≤
          ε * mutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2)) ∧
      c * ε * log (1 / ε) *
          mutualInfo (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2)) ≤
        ingletonDeficit (padLaw μ w) (fun q => (U q.1, q.2)) (fun q => (V q.1, q.2))
          (fun q => (A q.1, q.2)) (fun q => (B q.1, q.2))) ↔
    (0 < mutualInfo μ U V + entropy w (fun t => t) ∧
      condMutualInfo μ U A V ≤ ε * (mutualInfo μ U V + entropy w (fun t => t)) ∧
      condMutualInfo μ U B V ≤ ε * (mutualInfo μ U V + entropy w (fun t => t)) ∧
      c * ε * log (1 / ε) * (mutualInfo μ U V + entropy w (fun t => t)) ≤
        ingletonDeficit μ U V A B) := by
  obtain ⟨-, hΔ, he1, -, he3, -, hI⟩ := cor_padding hμ hw U V A B
  rw [hΔ, he1, he3, hI]

theorem cor_dilution_support {Ω S T : Type} [Fintype Ω] {μ : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    {K : ℝ} (hK : 1 ≤ K) (U : Ω → S) (V : Ω → T)
    (h : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K)
    (v' : Option T) :
    (((univ.filter fun o => flag V o = v' ∧ 0 < dilute p μ o).image (flag U)).card : ℝ) ≤ K := by
  cases v' with
  | none =>
    have hsub : (univ.filter fun o => flag V o = none ∧ 0 < dilute p μ o).image (flag U) ⊆
        {none} := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨o, ⟨h1, -⟩, rfl⟩ := hx
      cases o with
      | none => exact mem_singleton_self _
      | some ω => exact absurd h1 (Option.some_ne_none _)
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    have hc' : (((univ.filter fun o => flag V o = none ∧ 0 < dilute p μ o).image
        (flag U)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  | some v =>
    rw [card_support_flag hp U V v]
    exact h v

end

end P0050
