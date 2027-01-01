module

public import P0067.Theorems
public import B0187.Groups.RankMetric
public import B0187.Groups.UnitMetric
public import B0187.Groups.Quotient
public import B0187.Rank.Embedding
public import B0187.Rank.UniqueExtension

@[expose] public section

namespace P0067

open B0187 B0187.Statements Filter Topology
open B0062.Statements (HasPropertyT IsLinearSofic)

universe u v

theorem cor_kazhdan_linear_sofic (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hG : ∀ j, Countable (G j)) (d : ∀ j, G j → G j → ℝ)
    (hd : ∀ j, IsRankMetric k (G j) (d j)) :
    ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
      Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧ IsLinearSofic k S ∧
      IsRankMetric k S e ∧ (∀ j, Function.Injective (ι j)) ∧
      ∀ j g h, d j g h ≤ 25 / 8 * e (ι j g) (ι j h) ∧
        25 / 8 * e (ι j g) (ι j h) ≤ 5 / 4 * d j g h := by
  obtain ⟨S, _, e, ι, hinf, hs, hfg, hT, -, he, hι⟩ := (B0187.R0494.1 k G hG).1 d hd
  refine ⟨S, inferInstance, e, ι, hinf, hs, hfg, hT, isLinearSofic_of_isRankMetric he, he,
    fun j => (hι j).1, fun j g h => ?_⟩
  obtain ⟨h1, h2⟩ := (hι j).2 g h
  constructor <;> linarith

theorem cor_kazhdan_separated (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hG : ∀ j, Countable (G j)) (hs : ∀ j, IsLinearSofic k (G j)) :
    ∃ (d : ∀ j, G j → G j → ℝ) (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
      (∀ j, IsRankMetric k (G j) (d j)) ∧ (∀ j g, g ≠ 1 → 1 / 3 ≤ d j g 1) ∧
      Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧ IsLinearSofic k S ∧
      IsRankMetric k S e ∧ (∀ j, Function.Injective (ι j)) ∧
      (∀ j g, g ≠ 1 → 8 / 75 ≤ e (ι j g) 1) ∧
      ∀ j g h, d j g h ≤ 25 / 8 * e (ι j g) (ι j h) ∧
        25 / 8 * e (ι j g) (ι j h) ≤ 5 / 4 * d j g h := by
  obtain ⟨d, hd, S, _, e, ι, hinf, hsi, hfg, hT, -, he, hι⟩ := (B0187.R0494.1 k G hG).2 hs
  refine ⟨d, S, inferInstance, e, ι, fun j => (hd j).1, fun j => (hd j).2, hinf, hsi, hfg, hT,
    isLinearSofic_of_isRankMetric he, he, fun j => (hι j).1, fun j g hg => ?_,
    fun j g h => ?_⟩
  · have h1 := ((hι j).2 g 1).1
    rw [map_one] at h1
    have h2 := (hd j).2 g hg
    linarith
  · obtain ⟨h1, h2⟩ := (hι j).2 g h
    constructor <;> linarith

theorem cor_ratio_one : adjointLength (signFlip 5) / rankLength (signFlip 1) = 8 / 25 := by
  have h := (thm_conjugation_constants 1 one_pos).2
  rw [show (5 : ℕ) * 1 = 5 from rfl] at h
  rw [h]
  norm_num

theorem cor_ratio_limit :
    Tendsto (fun n : ℕ => adjointLength (signFlip (5 * n)) / rankLength (signFlip n)) atTop
      (𝓝 (2 / 5)) := by
  have h : Tendsto (fun n : ℕ => (10 - 2 / (n : ℝ)) / 25) atTop (𝓝 (2 / 5)) := by
    have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have h1 := (h0.const_sub (10 : ℝ)).div_const 25
    convert h1 using 2
    norm_num
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (thm_conjugation_constants n hn).2.symm

def unitDistance {D : Type v} [Ring D] (r : RankFunction D) (x y : Dˣ) : ℝ :=
  r 1 1 (Matrix.of fun _ _ => (x : D) - y)

theorem unitDistance_map {B D : Type v} [Ring B] [Ring D] (i : B →+* D) (r : RankFunction D)
    (x y : Bˣ) : unitDistance r (Units.map i.toMonoidHom x) (Units.map i.toMonoidHom y) =
      unitDistance (RankFunction.comap i r) x y := by
  simp only [unitDistance, RankFunction.comap]
  congr 1
  ext a b
  simp

theorem isRankMetric_unitDistance (k : Type v) [Field k] {D : Type v} [Ring D]
    {r : RankFunction D} (hf : r.IsFaithful) (hr : IsMatrixRealizable k r) :
    IsRankMetric k Dˣ (unitDistance r) := by
  obtain ⟨ω, n, F, hn, hF, hc⟩ := exists_ring_embedding hf hr
  have hm := isRankMetric_of_unit_hom hn (Units.map F.toMonoidHom)
    (Units.map_injective (f := F.toMonoidHom) hF)
  convert hm using 1
  funext x y
  rw [← hc]
  simp only [unitDistance, unitMetric, entryRank, RankFunction.comap]
  congr 1
  ext a b
  simp

theorem cor_unit_metrics (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hG : ∀ j, Countable (G j)) (d : ∀ j, G j → G j → ℝ)
    (hd : ∀ j, IsRankMetric k (G j) (d j)) :
    ∃ (D : Type v) (_ : Ring D) (r : RankFunction D) (B : Type v) (_ : Ring B) (i : B →+* D)
      (f : ∀ j, G j →* Dˣ) (b : Bˣ),
      IsRankMetric k Dˣ (unitDistance r) ∧
      IsRankMetric k Bˣ (unitDistance (RankFunction.comap i r)) ∧
      Function.Injective (Units.map i.toMonoidHom) ∧
      (∀ x y : Bˣ, unitDistance r (Units.map i.toMonoidHom x) (Units.map i.toMonoidHom y) =
        unitDistance (RankFunction.comap i r) x y) ∧
      (∀ j g h, unitDistance r (f j g) (f j h) = d j g h) ∧
      ∀ j, ∃ φ : G j →* Bˣ, (Units.map i.toMonoidHom).comp φ = f j ∧
        (∀ g h, unitDistance (RankFunction.comap i r) (φ g) (φ h) = d j g h) ∧
        (∀ g, ∃ a : Bˣ, φ g = a * b * a⁻¹ * b⁻¹) ∧
        ∀ φ' : G j →* Bˣ, (Units.map i.toMonoidHom).comp φ' = f j → φ' = φ := by
  obtain ⟨D, _, r, f, -, -, -, -, -, hfa, hre, B, _, i, b, hreg, hf⟩ :=
    (B0187.R0495 k G hG).1 d hd
  have hD := isRankMetric_unitDistance k hfa hre
  have hψ : Function.Injective (Units.map i.toMonoidHom) :=
    Units.map_injective (f := i.toMonoidHom) hreg.1
  have hB : IsRankMetric k Bˣ (unitDistance (RankFunction.comap i r)) := by
    have hm := isRankMetric_comap hD (Units.map i.toMonoidHom) hψ
    convert hm using 1
    funext x y
    exact (unitDistance_map i r x y).symm
  refine ⟨D, inferInstance, r, B, inferInstance, i, f, b, hD, hB, hψ, unitDistance_map i r,
    fun j => (hf j).2.1, fun j => ?_⟩
  choose a ha using (hf j).2.2
  let c : G j → Bˣ := fun g => a g * b * (a g)⁻¹ * b⁻¹
  have hc : ∀ g, Units.map i.toMonoidHom (c g) = f j g := ha
  let φ : G j →* Bˣ :=
    MonoidHom.mk' c fun g h =>
      hψ (by rw [map_mul (Units.map i.toMonoidHom) (c g) (c h), hc, hc, hc, map_mul])
  refine ⟨φ, MonoidHom.ext hc, fun g h => ?_, fun g => ⟨a g, rfl⟩, fun φ' h' =>
    MonoidHom.ext fun g => hψ ?_⟩
  · show unitDistance (RankFunction.comap i r) (c g) (c h) = d j g h
    rw [← unitDistance_map, hc, hc]
    exact (hf j).2.1 g h
  · show Units.map i.toMonoidHom (φ' g) = Units.map i.toMonoidHom (c g)
    rw [hc]
    exact DFunLike.congr_fun h' g

end P0067
