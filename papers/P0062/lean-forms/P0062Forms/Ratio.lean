module

public import P0062Forms.Theorems

public section

namespace P0062Forms

open B0177 B0177.RankProfile B0179 B0179.RankProfile

universe u

variable {N : ℕ}

theorem ratio_nonempty_isGLB {D : Set (Profile N)} {a b : Form N} {α : ℝ}
    (h : ExactRatio D a b α) :
    {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t}.Nonempty ∧
      IsGLB {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t} α := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, hb, -⟩ := h.2 1 one_pos
    exact ⟨_, t, ht, hb, rfl⟩
  · rintro x ⟨t, ht, hb, rfl⟩
    exact (le_div_iff₀ hb).mpr (h.1 t ht)
  · intro y hy
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨t, ht, hb, ha⟩ := h.2 ε hε
    have hm : evaluate a t / evaluate b t ∈
        {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t} := ⟨t, ht, hb, rfl⟩
    exact (hy hm).trans ((div_lt_iff₀ hb).mpr ha).le

theorem regular_nonneg {a b : Form N}
    (hg : ∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) :
    ∀ t ∈ regularProfiles.{u} N, 0 ≤ evaluate b t :=
  fun t ht => (hg t (regularProfiles_polymatroid ht)).2

theorem valid_iff_le {α : ℝ} {a b : Form N}
    (hg : ∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h)
    (he : ExactRatio (regularProfiles.{u} N) a b α) (p q : ℕ) :
    Valid (regularProfiles.{u} N) (difference a b (p, q)) ↔ (p : ℝ) ≤ q * α := by
  rw [valid_difference_iff he (regular_nonneg hg) (p, q)]
  exact show (p : ℝ) ≤ α * q ↔ (p : ℝ) ≤ q * α by rw [mul_comm α]

theorem cor_validity_iff {α : ℝ} {a b : Form N}
    (hg : ∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h)
    (he : ExactRatio (regularProfiles.{u} N) a b α) :
    ∀ D ∈ ({regularProfiles.{u} N, realizableProfiles.{u} N} : Set (Set (Profile N))),
      ∀ p q : ℕ, Valid D (difference a b (p, q)) ↔ (p : ℝ) ≤ q * α := by
  rintro D (rfl | rfl)
  · exact valid_iff_le hg he
  · rw [regularRankProfiles.{u} N]
    exact valid_iff_le hg he

theorem cor_ratio_inf {α : ℝ} {a b : Form N} (he : ExactRatio (regularProfiles.{u} N) a b α) :
    ∀ D ∈ ({regularProfiles.{u} N, realizableProfiles.{u} N} : Set (Set (Profile N))),
      {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t}.Nonempty ∧
        sInf {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t} = α := by
  have hr := ratio_nonempty_isGLB he
  rintro D (rfl | rfl)
  · exact ⟨hr.1, hr.2.csInf_eq hr.1⟩
  · rw [regularRankProfiles.{u} N]
    exact ⟨hr.1, hr.2.csInf_eq hr.1⟩

theorem cor_optimal_forms (α : ℝ) (hα : 0 ≤ α) (hs : UpperSemicomputable α) :
    ∃ (N : ℕ) (a b : Form N), (∀ h, IsPolymatroid h → 0 ≤ evaluate a h ∧ 0 ≤ evaluate b h) ∧
      ∀ D ∈ ({regularProfiles.{u} N, realizableProfiles.{u} N} : Set (Set (Profile N))),
        (∀ p q : ℕ, Valid D (difference a b (p, q)) ↔ (p : ℝ) ≤ q * α) ∧
        {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t}.Nonempty ∧
        sInf {x | ∃ t ∈ D, 0 < evaluate b t ∧ x = evaluate a t / evaluate b t} = α := by
  obtain ⟨N, a, b, hg, he, -⟩ := thm_optimal_ratio_exists.{u} α hα hs
  exact ⟨N, a, b, hg, fun D hD => ⟨cor_validity_iff hg he D hD, cor_ratio_inf he D hD⟩⟩

theorem eq_empty_of_ne_univ {S : Finset (Fin 1)} (h : S ≠ Finset.univ) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
  · exact hS
  · exact absurd (Finset.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi) h

theorem evaluate_arity_one (a : Form 1) {h : Profile 1} (h0 : h ∅ = 0) :
    evaluate a h = a Finset.univ * h Finset.univ := by
  rw [evaluate, Finset.sum_eq_single Finset.univ]
  · intro S _ hS
    rw [eq_empty_of_ne_univ hS, h0, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem rational_of_optimalRatioAt_one {α : ℝ} (h : OptimalRatioAt.{u} α 1) :
    ∃ p q : ℕ, 0 < q ∧ α = p / q := by
  obtain ⟨a, b, hg, he, -⟩ := h
  obtain ⟨t, ht, hbt, -⟩ := he.2 1 one_pos
  have hp := regularProfiles_polymatroid ht
  have hu : 0 ≤ t Finset.univ := by
    have h1 := hp.2.1 ∅ Finset.univ (Finset.empty_subset _)
    rwa [hp.1] at h1
  rw [evaluate_arity_one b hp.1] at hbt
  have htu : 0 < t Finset.univ := by
    rcases hu.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hbt
      exact absurd hbt (lt_irrefl 0)
  have hbu : (0 : ℝ) < b Finset.univ := by
    by_contra hn
    push Not at hn
    nlinarith
  have hau : (0 : ℝ) ≤ a Finset.univ := by
    have h1 := (hg t hp).1
    rw [evaluate_arity_one a hp.1] at h1
    by_contra hn
    push Not at hn
    nlinarith
  have hle : α * b Finset.univ ≤ a Finset.univ := by
    have h1 := he.1 t ht
    rw [evaluate_arity_one a hp.1, evaluate_arity_one b hp.1, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 htu
  have hge : (a Finset.univ : ℝ) ≤ α * b Finset.univ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs, hbs, has⟩ := he.2 (ε / b Finset.univ) (div_pos hε hbu)
    have hq := regularProfiles_polymatroid hs
    rw [evaluate_arity_one a hq.1, evaluate_arity_one b hq.1, ← mul_assoc] at has
    rw [evaluate_arity_one b hq.1] at hbs
    have hsu : 0 < s Finset.univ := by
      by_contra hn
      push Not at hn
      nlinarith
    have h2 := lt_of_mul_lt_mul_right has hsu.le
    rw [add_mul, div_mul_cancel₀ _ hbu.ne'] at h2
    exact h2.le
  have hα : α = a Finset.univ / b Finset.univ := by
    rw [eq_div_iff hbu.ne']
    exact le_antisymm hle hge
  have ha' : (0 : ℤ) ≤ a Finset.univ := by exact_mod_cast hau
  have hb' : (0 : ℤ) < b Finset.univ := by exact_mod_cast hbu
  have e1 : (((a Finset.univ).toNat : ℕ) : ℝ) = a Finset.univ := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha']
  have e2 : (((b Finset.univ).toNat : ℕ) : ℝ) = b Finset.univ := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hb'.le]
  refine ⟨(a Finset.univ).toNat, (b Finset.univ).toNat, by omega, ?_⟩
  rw [hα, e1, e2]

theorem cor_arity_one (α : ℝ) : OptimalRatioAt.{u} α 1 ↔ ∃ p q : ℕ, 0 < q ∧ α = p / q := by
  constructor
  · exact rational_of_optimalRatioAt_one
  · rintro ⟨p, q, hq, rfl⟩
    exact rational_optimalRatio p q hq

end P0062Forms
