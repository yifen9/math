module

public import B0154

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

def PaletteTests {Ω α β : Type} [Fintype Ω] {d : ℕ} (c ε τ : ℝ) (μ : Ω → ℝ) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → Fin d) (U : Ω → (Fin d → ZMod 2)) (P : α → Finset (Fin d))
    (Q : β → Finset (Fin d)) : Prop :=
  let V : Ω → (Fin d → ZMod 2) := fun ω => U ω + Pi.single (Z ω) 1
  let A := fun ω => (X ω, restrictParity (P (X ω)) (U ω))
  let B := fun ω => (Y ω, restrictParity (Q (Y ω)) (U ω))
  let M := mutualInfo μ U V + τ
  0 < M ∧ condMutualInfo μ U A V ≤ ε * M ∧ condMutualInfo μ U B V ≤ ε * M ∧
    c * ε * log (1 / ε) * M ≤ ingletonDeficit μ U V A B

def PaletteParityLawFour (c ε τ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (d : ℕ) (α β : Type) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Fin d) (U : Ω → (Fin d → ZMod 2)) (P : α → Finset (Fin d))
    (Q : β → Finset (Fin d)),
    let V : Ω → (Fin d → ZMod 2) := fun ω => U ω + Pi.single (Z ω) 1
    let A := fun ω => (X ω, restrictParity (P (X ω)) (U ω))
    let B := fun ω => (Y ω, restrictParity (Q (Y ω)) (U ω))
    let M := mutualInfo μ U V + τ
    IsLaw μ ∧ IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)) ∧
      (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) ∧ 0 < M ∧ ErrorTermsLE μ U V A B (ε * M) ∧
      c * ε * log (1 / ε) * M ≤ ingletonDeficit μ U V A B

theorem cor_four_errors (c ε τ : ℝ) : PaletteParityLaw c ε τ ↔ PaletteParityLawFour c ε τ := by
  constructor
  · rintro ⟨Ω, hΩ, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, hE1, hE3, hΔ⟩
    obtain ⟨-, he1, he2, he3, he4, -⟩ := paletteParityLaw_entropies hμ hU hPQ
    have h2 : condMutualInfo μ (addUnitVector U Z) (withParity X P U) U ≤
        ε * (mutualInfo μ U (addUnitVector U Z) + τ) := by
      rw [he2, ← he1]
      exact hE1
    have h4 : condMutualInfo μ (addUnitVector U Z) (withParity Y Q U) U ≤
        ε * (mutualInfo μ U (addUnitVector U Z) + τ) := by
      rw [he4, ← he3]
      exact hE3
    exact ⟨Ω, hΩ, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, ⟨hE1, h2, hE3, h4⟩, hΔ⟩
  · rintro ⟨Ω, hΩ, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, ⟨hE1, -, hE3, -⟩, hΔ⟩
    exact ⟨Ω, hΩ, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, hE1, hE3, hΔ⟩

def edgeLaw {N : ℕ} (E : Finset (Fin N × Fin N)) (d : ℕ) :
    {e // e ∈ E} × (Fin d → ZMod 2) → ℝ :=
  fun _ => 1 / ((E.card : ℝ) * 2 ^ d)

def edgeColour {N d : ℕ} (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ)
    (κ : {i // i ∈ E.image col} ≃ Fin d) (e : {e // e ∈ E}) : Fin d :=
  κ ⟨col e.1, mem_image_of_mem col e.2⟩

def leftPalette {N d : ℕ} (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ)
    (κ : {i // i ∈ E.image col} ≃ Fin d) (x : Fin N) : Finset (Fin d) :=
  univ.filter fun z => ∃ e ∈ E, e.1 = x ∧ col e = (κ.symm z).1

def rightPalette {N d : ℕ} (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ)
    (κ : {i // i ∈ E.image col} ≃ Fin d) (y : Fin N) : Finset (Fin d) :=
  univ.filter fun z => ∃ e ∈ E, e.2 = y ∧ col e = (κ.symm z).1

def EdgePaletteLaw (c ε τ : ℝ) : Prop :=
  ∃ (N : ℕ) (E : Finset (Fin N × Fin N)) (col : Fin N × Fin N → ℕ) (d : ℕ)
    (κ : {i // i ∈ E.image col} ≃ Fin d),
    IsInducedMatchingPartition E col ∧ E.Nonempty ∧
      PaletteTests c ε τ (edgeLaw E d) (fun ω => ω.1.1.1) (fun ω => ω.1.1.2)
        (fun ω => edgeColour E col κ ω.1) (fun ω => ω.2) (leftPalette E col κ)
        (rightPalette E col κ)

theorem cor_edge_law (c ε τ : ℝ) (h : EdgePaletteLaw c ε τ) : PaletteParityLaw c ε τ := by
  obtain ⟨N, E, col, d, κ, hE, hne, ht⟩ := h
  have hcard : 0 < Fintype.card {e // e ∈ E} := by
    rw [Fintype.card_coe]
    exact hne.card_pos
  have hμ : IsLaw (edgeLaw E d) := by
    have h := isLaw_uniform (Ω₀ := {e // e ∈ E}) (d := d) hcard
    rw [Fintype.card_coe] at h
    exact h
  have hU : IsUniformIndep (edgeLaw E d) (fun ω => ω.2)
      (fun ω => (ω.1.1.1, ω.1.1.2, edgeColour E col κ ω.1)) :=
    isUniformIndep_prod _ (fun e => (e.1.1, e.1.2, edgeColour E col κ e))
  have hPQ : ∀ ω : {e // e ∈ E} × (Fin d → ZMod 2), 0 < edgeLaw E d ω →
      leftPalette E col κ ω.1.1.1 ∩ rightPalette E col κ ω.1.1.2 =
        {edgeColour E col κ ω.1} := by
    rintro ⟨⟨⟨x, y⟩, hxy⟩, u⟩ _
    ext z
    simp only [leftPalette, rightPalette, edgeColour, mem_inter, mem_filter, mem_univ, true_and,
      mem_singleton]
    constructor
    · rintro ⟨⟨⟨x1, y1⟩, he1, hx1, hc1⟩, ⟨⟨x2, y2⟩, he2, hy2, hc2⟩⟩
      simp only at hx1 hy2 hc1 hc2
      subst hx1 hy2
      have hi := hE.2 x1 x2 y2 y1 hxy he1 he2 (hc1.trans hc2.symm)
      rw [eq_comm, ← Equiv.eq_symm_apply, Subtype.ext_iff]
      exact hi.trans hc1
    · rintro rfl
      refine ⟨⟨(x, y), hxy, rfl, ?_⟩, ⟨(x, y), hxy, rfl, ?_⟩⟩ <;> simp
  exact ⟨{e // e ∈ E} × (Fin d → ZMod 2), inferInstance, edgeLaw E d, d, Fin N, Fin N,
    fun ω => ω.1.1.1, fun ω => ω.1.1.2, fun ω => edgeColour E col κ ω.1, fun ω => ω.2,
    leftPalette E col κ, rightPalette E col κ, hμ, hU, hPQ, ht⟩

theorem cor_edge_all_scales (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, EdgePaletteLaw c ε τ) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 256)) (α * N) := by
  obtain ⟨ε₀, hε₀, hl⟩ := h
  refine (R0374 c hc).1 ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
  obtain ⟨τ, hτ, he⟩ := hl ε h1 h2
  exact ⟨τ, hτ, cor_edge_law c ε τ he⟩

theorem cor_edge_infinitely_many (c : ℝ) (hc : 0 < c)
    (h : ∀ ε₀ > 0, ∃ ε, 0 < ε ∧ ε < ε₀ ∧ ∃ τ ≥ 0, EdgePaletteLaw c ε τ) :
    ∃ α : ℝ, 0 < α ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
      RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 128)) (α * N) := by
  refine (R0374 c hc).2 fun ε₀ hε₀ => ?_
  obtain ⟨ε, h1, h2, τ, hτ, he⟩ := h ε₀ hε₀
  exact ⟨ε, h1, h2, τ, hτ, cor_edge_law c ε τ he⟩

theorem cor_obstruction (c : ℝ) (hc : 0 < c)
    (h : ∀ α : ℝ, 0 < α → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      ¬ RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 256)) (α * N)) :
    ∀ t > 0, ∃ ε, 0 < ε ∧ ε < t ∧ ∀ τ ≥ 0, ¬ PaletteParityLaw c ε τ := by
  intro t ht
  by_contra hcon
  have h' : ∀ ε, 0 < ε → ε < t → ∃ τ ≥ 0, PaletteParityLaw c ε τ := by
    intro ε h1 h2
    by_contra hn
    exact hcon ⟨ε, h1, h2, fun τ hτ hp => hn ⟨τ, hτ, hp⟩⟩
  obtain ⟨α, hα, N₀, hN⟩ := (R0374 c hc).1 ⟨t, ht, h'⟩
  obtain ⟨N, hN₀, hnot⟩ := h α hα N₀
  exact hnot (hN N hN₀)

theorem cor_padding_removal (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ) :
    ∃ α : ℝ, 0 < α ∧ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      PaletteParityLaw (c * exp (-8 / c) / 256 /
        (3 * (1 + 2 * (c * exp (-8 / c) / 256)) * log (2 / min α 1))) ε 0 := by
  obtain ⟨α, hα, N₀, hN⟩ := (R0374 c hc).1 h
  have hA := R0375
  obtain ⟨-, -, -, h4⟩ := hA
  exact ⟨α, hα, h4 α (c * exp (-8 / c) / 256) hα (by positivity)
    ⟨N₀, fun N hN' => ruzsaSzemerediGraphAvg_of_ruzsaSzemerediGraph (hN N hN')⟩⟩

def FrequentPaletteZero : Prop :=
  ∃ c > 0, ∀ t > 0, ∃ ε, 0 < ε ∧ ε < t ∧ PaletteParityLaw c ε 0

def FrequentPalette : Prop :=
  ∃ c > 0, ∀ t > 0, ∃ ε, 0 < ε ∧ ε < t ∧ ∃ τ ≥ 0, PaletteParityLaw c ε τ

def FrequentGraphs : Prop :=
  ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
    RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)

def FrequentGraphsAvg : Prop :=
  ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
    RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)

set_option maxHeartbeats 1000000 in
theorem cor_return_frequent {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hG : ∀ N₀ : ℕ, ∃ N ≥ N₀, RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)) :
    ∃ c > 0, c = δ / (2 * log (2 / min α 1) * (1 / 2 + δ)) ∧
      ∀ t₀ > 0, ∃ ε, 0 < ε ∧ ε < t₀ ∧ PaletteParityLaw c ε 0 := by
  set a := min α 1
  have ha0 : 0 < a := lt_min hα one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have haα : a ≤ α := min_le_left _ _
  set t := log (2 / a) with ht
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hta : log a = log 2 - t := by
    rw [ht, log_div two_ne_zero ha0.ne']
    ring
  have hloga : log a ≤ 0 := log_nonpos ha0.le ha1
  have ht2 : log 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set p := 1 / 2 + δ with hp
  have hp0 : 0 < p := by linarith
  set c := δ / (2 * t * p) with hc
  have hc0 : 0 < c := div_pos hδ (mul_pos (mul_pos two_pos ht0) hp0)
  refine ⟨c, hc0, rfl, fun t₀ ht₀ => ?_⟩
  have hq1 : 0 ≤ 2 * t / log 2 := (div_pos (mul_pos two_pos ht0) hl2).le
  have hq2 : 0 ≤ 2 * t / (t₀ * log 2) :=
    (div_pos (mul_pos two_pos ht0) (mul_pos ht₀ hl2)).le
  set D₀ : ℝ := 2 * (4 + 2 * t / log 2 + 2 * t / (t₀ * log 2)) + 2 with hD₀
  have hD₀pos : 0 < D₀ := by linarith
  set L : ℝ := max (3 * t / δ) (log D₀ / p) + 1 with hL
  obtain ⟨N, hN, hGN⟩ := hG ⌈exp L⌉₊
  have hNL : exp L ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos L) hNL
  have hlogN : L ≤ log N := by
    have := log_le_log (exp_pos L) hNL
    rwa [log_exp] at this
  have hlogN1 : 3 * t / δ ≤ log N := by
    have := le_max_left (3 * t / δ) (log D₀ / p)
    linarith
  have hlogN2 : log D₀ / p ≤ log N := by
    have := le_max_right (3 * t / δ) (log D₀ / p)
    linarith
  have hNp : D₀ ≤ (N : ℝ) ^ p := by
    rw [rpow_def_of_pos hNpos]
    calc D₀ = exp (log D₀) := (exp_log hD₀pos).symm
      _ ≤ exp (log N * p) := by
        refine exp_le_exp.2 ?_
        have := (div_le_iff₀ hp0).1 hlogN2
        linarith
  set d := ⌊(N : ℝ) ^ p⌋₊
  have hd1 : (N : ℝ) ^ p / 2 ≤ d := nat_floor_ge_half (by linarith)
  have hd2 : (d : ℝ) ≤ (N : ℝ) ^ p := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) p)
  have hdD : D₀ / 2 ≤ d := by linarith
  have hd4 : (4 : ℝ) ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hdl : 0 < (d : ℝ) * log 2 := mul_pos hdpos hl2
  have hda : 2 * t < d * log 2 := by
    have h1 : 2 * t / log 2 < d := by linarith
    have := (div_lt_iff₀ hl2).1 h1
    linarith
  have hdb : 2 * t < t₀ * (d * log 2) := by
    have h1 : 2 * t / (t₀ * log 2) < d := by linarith
    have := (div_lt_iff₀ (mul_pos ht₀ hl2)).1 h1
    linarith
  set ε := 2 * t / (d * log 2) with hε
  have hε0 : 0 < ε := div_pos (mul_pos two_pos ht0) hdl
  have hεt₀ : ε < t₀ := by
    rw [hε, div_lt_iff₀ hdl]
    linarith
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_iff₀ hdl]
    linarith
  have hεd : ε * (d * log 2) = 2 * t := by
    rw [hε]
    exact div_mul_cancel₀ _ hdl.ne'
  obtain ⟨E, col, hE, hk, hs⟩ := hGN
  have hdk : d ≤ (E.image col).card := by exact_mod_cast hd2.trans hk
  have hd0 : 0 < d := by exact_mod_cast hdpos
  obtain ⟨E', hE'part, hE'd, hE'big'⟩ := exists_partition_card_eq hE hdk hd0 hs
  have hE'big : a * N * d ≤ E'.card :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haα hNpos.le) hdpos.le)
      hE'big'
  have hE'pos : (0 : ℝ) < E'.card := lt_of_lt_of_le (mul_pos (mul_pos ha0 hNpos) hdpos) hE'big
  have hne' : E'.Nonempty := by
    rw [← card_pos]
    exact_mod_cast hE'pos
  refine ⟨ε, hε0, hεt₀, paletteParityLaw_of_graph hE'part hE'd hne' ?_⟩
  intro HX HY HZ hX hY hZ0 hZ
  have hη : log a + log N + log d ≤ log E'.card := by
    rw [← log_mul ha0.ne' hNpos.ne', ← log_mul (mul_pos ha0 hNpos).ne' hdpos.ne']
    exact log_le_log (mul_pos (mul_pos ha0 hNpos) hdpos) hE'big
  have hhalf := log_le_half_mul_log_two hd4
  have hM : d * log 2 / 2 ≤ d * log 2 - HZ := by linarith
  have hMle : d * log 2 - HZ ≤ d * log 2 := by linarith
  have hεM1 : t ≤ ε * (d * log 2 - HZ) := by
    have := mul_le_mul_of_nonneg_left hM hε0.le
    linarith
  have hεM2 : ε * (d * log 2 - HZ) ≤ 2 * t := by
    have := mul_le_mul_of_nonneg_left hMle hε0.le
    linarith
  have hlog1ε : log (1 / ε) ≤ log d := by
    refine log_le_log (one_div_pos.2 hε0) ?_
    rw [hε, one_div_div, div_le_iff₀ (mul_pos two_pos ht0)]
    nlinarith [mul_le_mul_of_nonneg_left ht2 hdpos.le, mul_pos hdpos ht0]
  have hlog1ε0 : 0 ≤ log (1 / ε) := log_nonneg ((one_le_div hε0).2 hε1)
  have hlogd : log d ≤ p * log N := by
    have := log_le_log hdpos hd2
    rwa [log_rpow hNpos] at this
  have hlogd' : p * log N - log 2 ≤ log d := by
    have := log_le_log (div_pos (rpow_pos_of_pos hNpos p) two_pos) hd1
    rwa [log_div (rpow_pos_of_pos hNpos p).ne' two_ne_zero, log_rpow hNpos] at this
  have h3 : 3 * t ≤ δ * log N := by
    have := (div_le_iff₀ hδ).1 hlogN1
    linarith
  have hpl : p * log N = log N / 2 + δ * log N := by
    rw [hp]
    ring
  have hcl : c * ε * log (1 / ε) * (d * log 2 - HZ) ≤ c * (p * log N) * (2 * t) := by
    have h1 : 0 ≤ c * log (1 / ε) := mul_nonneg hc0.le hlog1ε0
    calc c * ε * log (1 / ε) * (d * log 2 - HZ) =
          c * log (1 / ε) * (ε * (d * log 2 - HZ)) := by ring
      _ ≤ c * log (1 / ε) * (2 * t) := mul_le_mul_of_nonneg_left hεM2 h1
      _ ≤ c * (p * log N) * (2 * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul_of_nonneg_left (hlog1ε.trans hlogd) hc0.le
  have hcp : c * (p * log N) * (2 * t) = δ * log N := by
    calc c * (p * log N) * (2 * t) = δ / (2 * t * p) * (2 * t * p) * log N := by
          rw [hc]
          ring
      _ = δ * log N := by rw [div_mul_cancel₀ δ (mul_pos (mul_pos two_pos ht0) hp0).ne']
  have hMpos : 0 < (d : ℝ) * log 2 / 2 := half_pos hdl
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  linarith

theorem cor_subsequences : (FrequentPaletteZero ↔ FrequentPalette) ∧
    (FrequentPalette ↔ FrequentGraphs) ∧ (FrequentGraphs ↔ FrequentGraphsAvg) := by
  have h12 : FrequentPaletteZero → FrequentPalette := by
    rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun t ht => ?_⟩
    obtain ⟨ε, h1, h2, h3⟩ := h t ht
    exact ⟨ε, h1, h2, 0, le_rfl, h3⟩
  have h23 : FrequentPalette → FrequentGraphs := by
    rintro ⟨c, hc, h⟩
    obtain ⟨α, hα, hN⟩ := (R0374 c hc).2 h
    exact ⟨α, c * exp (-8 / c) / 128, hα, by positivity, hN⟩
  have h34 : FrequentGraphs → FrequentGraphsAvg := by
    rintro ⟨α, δ, hα, hδ, h⟩
    refine ⟨α, δ, hα, hδ, fun N₀ => ?_⟩
    obtain ⟨N, hN, hG⟩ := h N₀
    exact ⟨N, hN, ruzsaSzemerediGraphAvg_of_ruzsaSzemerediGraph hG⟩
  have h41 : FrequentGraphsAvg → FrequentPaletteZero := by
    rintro ⟨α, δ, hα, hδ, h⟩
    obtain ⟨c, hc, -, hl⟩ := cor_return_frequent hα hδ h
    exact ⟨c, hc, hl⟩
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩, ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

end

end P0050
