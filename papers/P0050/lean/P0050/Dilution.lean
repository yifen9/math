module

public import B0154

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

variable {Ω S T W : Type} [Fintype Ω]

def dilute (p : ℝ) (μ : Ω → ℝ) : Option Ω → ℝ
  | none => 1 - p
  | some ω => p * μ ω

abbrev flag (F : Ω → S) : Option Ω → Option S := fun o => o.map F

theorem isLaw_dilute {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLaw (dilute p μ) := by
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none =>
      show 0 ≤ 1 - p
      linarith
    | some ω =>
      show 0 ≤ p * μ ω
      exact mul_nonneg hp0 (hμ.1 ω)
  · rw [Fintype.sum_option]
    show 1 - p + ∑ ω, p * μ ω = 1
    rw [← mul_sum, hμ.2]
    ring

theorem law_flag_some (μ : Ω → ℝ) (p : ℝ) (F : Ω → S) (s : S) :
    law (dilute p μ) (flag F) (some s) = p * law μ F s := by
  have e : law (dilute p μ) (flag F) (some s) =
      ∑ o ∈ (univ.filter fun ω => F ω = s).map ⟨some, Option.some_injective Ω⟩,
        dilute p μ o := by
    unfold law
    congr 1
    ext o
    cases o <;> simp
  rw [e, sum_map]
  show ∑ ω ∈ univ.filter (fun ω => F ω = s), p * μ ω = p * law μ F s
  rw [← mul_sum]
  rfl

theorem law_flag_none (μ : Ω → ℝ) (p : ℝ) (F : Ω → S) :
    law (dilute p μ) (flag F) none = 1 - p := by
  have e : law (dilute p μ) (flag F) none = ∑ o ∈ ({none} : Finset (Option Ω)), dilute p μ o := by
    unfold law
    congr 1
    ext o
    cases o <;> simp
  rw [e, sum_singleton]
  rfl

theorem entropy_flag {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) :
    entropy (dilute p μ) (flag F) = p * entropy μ F + negMulLog p + negMulLog (1 - p) := by
  rw [entropy_eq (isLaw_dilute hμ hp0 hp1).1, entropy_eq hμ.1, Fintype.sum_option]
  have h0 : dilute p μ none * -log (law (dilute p μ) (flag F) (flag F none)) =
      negMulLog (1 - p) := by
    rw [show flag F (none : Option Ω) = none from rfl, law_flag_none]
    show (1 - p) * -log (1 - p) = negMulLog (1 - p)
    rw [negMulLog]
    ring
  have h1 : ∀ ω, dilute p μ (some ω) * -log (law (dilute p μ) (flag F) (flag F (some ω))) =
      p * (μ ω * -log (law μ F (F ω))) + μ ω * negMulLog p := by
    intro ω
    rw [show flag F (some ω) = some (F ω) from rfl, law_flag_some]
    show p * μ ω * -log (p * law μ F (F ω)) = _
    rcases hp0.eq_or_lt with h | h
    · rw [← h, negMulLog_zero]
      ring
    · rcases (hμ.1 ω).eq_or_lt with h' | h'
      · rw [← h']
        ring
      · rw [log_mul h.ne' (law_pos hμ.1 F h').ne', negMulLog]
        ring
  rw [h0, sum_congr rfl fun ω _ => h1 ω, sum_add_distrib, ← mul_sum, ← sum_mul, hμ.2]
  ring

theorem entropy_flag_congr {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Option Ω → T} (F : Ω → S) (hf : ∀ o o', f o = f o' ↔ flag F o = flag F o') :
    entropy (dilute p μ) f = p * entropy μ F + negMulLog p + negMulLog (1 - p) := by
  rw [entropy_congr (isLaw_dilute hμ hp0 hp1).1 fun o o' _ _ => hf o o', entropy_flag hμ hp0 hp1]

theorem entropy_flag_pair {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) (G : Ω → T) :
    entropy (dilute p μ) (fun o => (flag F o, flag G o)) =
      p * entropy μ (fun ω => (F ω, G ω)) + negMulLog p + negMulLog (1 - p) :=
  entropy_flag_congr hμ hp0 hp1 (fun ω => (F ω, G ω)) fun o o' => by
    rcases o with _ | ω <;> rcases o' with _ | ω' <;> simp

theorem entropy_flag_triple {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) (G : Ω → T) (H : Ω → W) :
    entropy (dilute p μ) (fun o => (flag F o, flag G o, flag H o)) =
      p * entropy μ (fun ω => (F ω, G ω, H ω)) + negMulLog p + negMulLog (1 - p) :=
  entropy_flag_congr hμ hp0 hp1 (fun ω => (F ω, G ω, H ω)) fun o o' => by
    rcases o with _ | ω <;> rcases o' with _ | ω' <;> simp

theorem mutualInfo_flag {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) (G : Ω → T) :
    mutualInfo (dilute p μ) (flag F) (flag G) =
      p * mutualInfo μ F G + negMulLog p + negMulLog (1 - p) := by
  unfold mutualInfo
  rw [entropy_flag hμ hp0 hp1 F, entropy_flag hμ hp0 hp1 G, entropy_flag_pair hμ hp0 hp1 F G]
  ring

theorem condMutualInfo_flag {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) (G : Ω → T) (H : Ω → W) :
    condMutualInfo (dilute p μ) (flag F) (flag G) (flag H) = p * condMutualInfo μ F G H := by
  unfold condMutualInfo
  rw [entropy_flag_pair hμ hp0 hp1 F H, entropy_flag_pair hμ hp0 hp1 G H,
    entropy_flag hμ hp0 hp1 H, entropy_flag_triple hμ hp0 hp1 F G H]
  ring

theorem condEntropy_flag {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Ω → S) (G : Ω → T) :
    condEntropy (dilute p μ) (flag F) (flag G) = p * condEntropy μ F G := by
  unfold condEntropy
  rw [entropy_flag_pair hμ hp0 hp1 F G, entropy_flag hμ hp0 hp1 G]
  ring

theorem card_support_flag {μ : Ω → ℝ} {p : ℝ} (hp : 0 < p) (U : Ω → S) (V : Ω → T) (v : T) :
    ((univ.filter fun o => flag V o = some v ∧ 0 < dilute p μ o).image (flag U)).card =
      ((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card := by
  have e : (univ.filter fun o => flag V o = some v ∧ 0 < dilute p μ o).image (flag U) =
      ((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).image some := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨o, ⟨h1, h2⟩, rfl⟩
      rcases o with _ | ω
      · exact absurd h1 (Option.some_ne_none v).symm
      · refine ⟨U ω, ⟨ω, ⟨Option.some_inj.1 h1, ?_⟩, rfl⟩, rfl⟩
        exact lt_of_mul_lt_mul_left (by rw [mul_zero]; exact h2) hp.le
    · rintro ⟨y, ⟨ω, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨some ω, ⟨?_, ?_⟩, rfl⟩
      · show some (V ω) = some v
        rw [h1]
      · show 0 < p * μ ω
        exact mul_pos hp h2
  rw [e, card_image_of_injective _ (Option.some_injective S)]

theorem cor_dilution {S₁ S₂ S₃ S₄ : Type} {μ : Ω → ℝ} (hμ : IsLaw μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    IsLaw (dilute p μ) ∧
      ingletonDeficit (dilute p μ) (flag U) (flag V) (flag A) (flag B) =
        p * ingletonDeficit μ U V A B ∧
      condMutualInfo (dilute p μ) (flag U) (flag A) (flag V) = p * condMutualInfo μ U A V ∧
      condMutualInfo (dilute p μ) (flag V) (flag A) (flag U) = p * condMutualInfo μ V A U ∧
      condMutualInfo (dilute p μ) (flag U) (flag B) (flag V) = p * condMutualInfo μ U B V ∧
      condMutualInfo (dilute p μ) (flag V) (flag B) (flag U) = p * condMutualInfo μ V B U ∧
      condEntropy (dilute p μ) (flag U) (flag V) = p * condEntropy μ U V ∧
      condEntropy (dilute p μ) (flag V) (flag U) = p * condEntropy μ V U ∧
      (0 < p → ∀ v, ((univ.filter fun o => flag V o = some v ∧ 0 < dilute p μ o).image
        (flag U)).card = ((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card) := by
  have hΔ : ingletonDeficit (dilute p μ) (flag U) (flag V) (flag A) (flag B) =
      p * ingletonDeficit μ U V A B := by
    unfold ingletonDeficit
    rw [mutualInfo_flag hμ hp0 hp1 U V, condMutualInfo_flag hμ hp0 hp1 U V A,
      condMutualInfo_flag hμ hp0 hp1 U V B, mutualInfo_flag hμ hp0 hp1 A B]
    ring
  exact ⟨isLaw_dilute hμ hp0 hp1, hΔ, condMutualInfo_flag hμ hp0 hp1 U A V,
    condMutualInfo_flag hμ hp0 hp1 V A U, condMutualInfo_flag hμ hp0 hp1 U B V,
    condMutualInfo_flag hμ hp0 hp1 V B U, condEntropy_flag hμ hp0 hp1 U V,
    condEntropy_flag hμ hp0 hp1 V U, fun hp v => card_support_flag hp U V v⟩

end

end P0050
