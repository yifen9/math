module

public import P0032.Theorems
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements Filter Topology

noncomputable section

universe u w

theorem nontrivial_of_isSylvester {S : Type*} [Ring S] {r : Mat S → ℝ} (hr : IsSylvester r) :
    Nontrivial S := by
  by_contra hS
  rw [not_nontrivial_iff_subsingleton] at hS
  obtain ⟨o, ho⟩ : ∃ o : Matrix (Fin (0 + 1)) (Fin (0 + 1)) S, o = 1 := ⟨_, rfl⟩
  have hr1 : r ⟨0, 0, o⟩ = 1 := by
    rw [ho]
    exact hr.1
  have h2 := hr.2.1 o o
  rw [hr1] at h2
  obtain ⟨c, -⟩ : ∃ c : Matrix (Fin (0 + 0 + 1 + 1)) (Fin (0 + 1)) S, c = 0 := ⟨_, rfl⟩
  obtain ⟨d, -⟩ : ∃ d : Matrix (Fin (0 + 1)) (Fin (0 + 0 + 1 + 1)) S, d = 0 := ⟨_, rfl⟩
  have key : ∀ X Y : Matrix (Fin (0 + 0 + 1 + 1)) (Fin (0 + 0 + 1 + 1)) S,
      (⟨0 + 0 + 1, 0 + 0 + 1, X⟩ : Mat S) = ⟨0 + 0 + 1, 0 + 0 + 1, Y⟩ := by
    intro X Y
    rw [Subsingleton.elim X Y]
  have hb : blockMat o 0 o = ⟨0 + 0 + 1, 0 + 0 + 1, c * o * d⟩ := by
    unfold blockMat
    exact key _ _
  have h3 := (hr.2.2.2 (c * o) d).1
  have h4 := (hr.2.2.2 c o).2
  rw [hr1] at h4
  rw [hb] at h2
  linarith

theorem cor_folner_finset {K : Type u} [Field K] {S : Type*} [Ring S] [Algebra K S]
    [Nontrivial S] (hS : ExhaustiveFolner K S) (F : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule K S, FiniteDimensional K W ∧ 0 < finrank K W ∧ (1 : S) ∈ W ∧
      (∀ a ∈ F, a ∈ W) ∧
      ∀ a ∈ F, (finrank K ↥(W ⊔ W.map (LinearMap.mulLeft K a)) : ℝ) ≤ (1 + ε) * finrank K W := by
  obtain ⟨W, hfd, hmono, h1, hex, hlim⟩ := hS
  have hmem : ∀ a ∈ F, ∀ᶠ n in atTop, a ∈ W n := fun a _ => by
    obtain ⟨n, hn⟩ := hex a
    exact eventually_atTop.mpr ⟨n, fun m hm => hmono hm hn⟩
  have hrat : ∀ a ∈ F, ∀ᶠ n in atTop,
      (finrank K ↥(W n ⊔ (W n).map (LinearMap.mulLeft K a)) : ℝ) / finrank K (W n) < 1 + ε :=
    fun a _ => (hlim a).eventually (gt_mem_nhds (by linarith))
  have hall : ∀ᶠ n in atTop, ∀ a ∈ F, a ∈ W n := (eventually_all_finset F).mpr hmem
  have hall' : ∀ᶠ n in atTop, ∀ a ∈ F,
      (finrank K ↥(W n ⊔ (W n).map (LinearMap.mulLeft K a)) : ℝ) / finrank K (W n) < 1 + ε :=
    (eventually_all_finset F).mpr hrat
  obtain ⟨n, hn1, hn2⟩ := (hall.and hall').exists
  have h1n : (1 : S) ∈ W n := hmono (Nat.zero_le n) h1
  have hpos : 0 < finrank K (W n) := by
    have := hfd n
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1, h1n⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  refine ⟨W n, hfd n, hpos, h1n, hn1, fun a ha => ?_⟩
  have h := hn2 a ha
  have hp : (0 : ℝ) < finrank K (W n) := by exact_mod_cast hpos
  rw [div_lt_iff₀ hp] at h
  exact h.le

theorem cor_counterexample_folner (K : Type u) [Field K] [Fintype K] :
    ∃ (S : RankAlgebra.{u} K) (ρ : (K × ↥(kronecker K 12)) →ₐ[K] S.carrier),
      ExhaustiveFolner K S.carrier ∧
      (∀ N : ℕ → FinMod.{u, u, w} K (K × ↥(kronecker K 12)),
        (∀ n, 0 < (N n).dim) → Hyperfinite (Set.range N) →
        ¬ ∀ A : Mat (K × ↥(kronecker K 12)),
          Tendsto (fun n => normRank (N n) A) atTop (𝓝 (S.rank (A.map ρ)))) ∧
      ∀ (F : Finset S.carrier) (ε : ℝ), 0 < ε →
        ∃ W : Submodule K S.carrier, FiniteDimensional K W ∧ 0 < finrank K W ∧
          (1 : S.carrier) ∈ W ∧ (∀ a ∈ F, a ∈ W) ∧
          ∀ a ∈ F, (finrank K ↥(W ⊔ W.map (LinearMap.mulLeft K a)) : ℝ) ≤
            (1 + ε) * finrank K W := by
  obtain ⟨S, ρ, hF, hN⟩ := thm_counterexample.{u, w} K
  have := nontrivial_of_isSylvester S.isSylvester
  exact ⟨S, ρ, hF, hN, fun F ε hε => cor_folner_finset hF F hε⟩

theorem cor_exists_metric (R : Type*) [Ring R] [Countable R] :
    ∃ d : MetricSpace (Syl R),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Syl R)) := by
  have : TopologicalSpace.MetrizableSpace (Syl R) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  exact ⟨TopologicalSpace.metrizableSpaceMetric (Syl R), rfl⟩

theorem cor_infinite_dist (K : Type u) [Field K] [Infinite K]
    (d : MetricSpace (Syl ↥(kronecker K 2)))
    (hd : d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M N : FinMod.{u, u, u} K ↥(kronecker K 2)) (x y : Syl ↥(kronecker K 2)),
      M.dim = 2 ∧ N.dim = 2 ∧ x.1 = normRank M ∧ y.1 = normRank N ∧
      @dist _ d.toDist x y < δ ∧ ¬ EpsClose (1 / 4) M N :=
  metric_fails d hd δ hδ

theorem cor_countable_metric (K : Type u) [Field K] [Infinite K] [Countable K] :
    ∃ d : MetricSpace (Syl ↥(kronecker K 2)),
      d.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ (M N : FinMod.{u, u, u} K ↥(kronecker K 2))
          (x y : Syl ↥(kronecker K 2)), M.dim = 2 ∧ N.dim = 2 ∧ x.1 = normRank M ∧
        y.1 = normRank N ∧ @dist _ d.toDist x y < δ ∧ ¬ EpsClose (1 / 4) M N := by
  obtain ⟨d, hd⟩ := cor_exists_metric ↥(kronecker K 2)
  exact ⟨d, hd, fun δ hδ => (thm_close.{u, u, u}.2 K).2.2 inferInstance d hd δ hδ⟩

theorem countable_of_separated {X : Type*} [t : TopologicalSpace X] (d : MetricSpace X)
    (hd : d.toUniformSpace.toTopologicalSpace = t) {C : Set X} (hC : IsCompact C) {α : Type*}
    (p : α → X) (hp : ∀ a, p a ∈ C) (V : α → Set X) (hV : ∀ a, IsOpen (V a))
    (hpV : ∀ a, p a ∈ V a) (hsep : ∀ a b, p b ∈ V a → b = a) : Countable α := by
  have hball : ∀ a, ∃ r : ℝ, 0 < r ∧ ∀ z, @dist X d.toDist (p a) z < r → z ∈ V a := by
    subst hd
    let _ := d
    intro a
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hV a) (p a) (hpV a)
    exact ⟨r, hr, fun z hz => hsub (by rw [Metric.mem_ball, dist_comm]; exact hz)⟩
  choose r hr hrV using hball
  by_contra hne
  have hcov : (Set.univ : Set α) = ⋃ n : ℕ, {a | 1 / ((n : ℝ) + 1) < r a} := by
    ext a
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_one_div_lt (hr a)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Set.Infinite {a | 1 / ((n : ℝ) + 1) < r a} := by
    by_contra hall
    simp only [not_exists, Set.not_infinite] at hall
    apply hne
    have hu : (Set.univ : Set α).Countable := by
      rw [hcov]
      exact Set.countable_iUnion fun n => (hall n).countable
    exact Set.countable_univ_iff.mp hu
  have : Infinite ↥{a | 1 / ((n : ℝ) + 1) < r a} := hn.to_subtype
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨a, b, hab, hdist⟩ := exists_close_pair d hd hC
    (fun a : ↥{a | 1 / ((n : ℝ) + 1) < r a} => p a) (fun a => hp a) hδ
  have ha : 1 / ((n : ℝ) + 1) < r a := a.2
  have h1 := hrV a (p b) (lt_trans hdist ha)
  exact hab (Subtype.ext (hsep _ _ h1).symm)

def testMat {K : Type u} [Field K] (x : K) : Mat ↥(kronecker K 2) := ⟨0, 0, of1 (kel 0 (-x) 0 1)⟩

theorem normRank_testMat_self {K : Type u} [Field K] (x : K) :
    normRank (kmod2 x) (testMat x) = 0 := by
  have h0 : matAct (K := K) (kmod2 x).carrier (of1 (kel 0 (-x) 0 1)) = 0 := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply]
    funext i
    rw [Pi.zero_apply, matAct_apply, Fin.sum_univ_one]
    show kel 0 (-x) 0 1 • v 0 = 0
    rw [kel_smul]
    have hx : -x + x * 1 = 0 := by ring
    simp only [zero_mul, hx, zero_add]
    funext i'
    fin_cases i' <;> rfl
  rw [normRank_eq]
  show (finrank K ↥(LinearMap.range (matAct (K := K) (kmod2 x).carrier
    (of1 (kel 0 (-x) 0 1)))) : ℝ) / _ = 0
  rw [h0, LinearMap.range_zero, finrank_bot, Nat.cast_zero, zero_div]

theorem normRank_testMat_ne {K : Type u} [Field K] {x y : K} (h : y ≠ x) :
    1 / 2 ≤ normRank (kmod2 y) (testMat x) := by
  have hne : LinearMap.range (matAct (K := K) (kmod2 y).carrier (of1 (kel 0 (-x) 0 1))) ≠ ⊥ := by
    intro hb
    let w : (kmod2 y).carrier := ![1, 0]
    let v0 : Fin (0 + 1) → (kmod2 y).carrier := fun _ => w
    have hv : matAct (K := K) (kmod2 y).carrier (of1 (kel 0 (-x) 0 1)) v0 = 0 := by
      have hm := LinearMap.mem_range_self (matAct (K := K) (kmod2 y).carrier
        (of1 (kel 0 (-x) 0 1))) v0
      rw [hb, Submodule.mem_bot] at hm
      exact hm
    have h1 : (kel 0 (-x) 0 1 • w : (kmod2 y).carrier) 1 = (0 : K) := by
      have h2 := congrFun (congrFun hv 0) 1
      rw [matAct_apply, Fin.sum_univ_one] at h2
      exact h2
    rw [kel_smul] at h1
    have h3 : (-x + y * 1) * 1 + 0 * 0 = (0 : K) := h1
    exact h (by linear_combination h3)
  have hpos : 0 < rankOn K (kmod2 y).carrier (testMat x).2.2 :=
    Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  have h1 : (1 : ℝ) ≤ (rankOn K (kmod2 y).carrier (testMat x).2.2 : ℝ) := by
    exact_mod_cast hpos
  rw [normRank_eq, kmod2_dim, le_div_iff₀ (by norm_num)]
  push_cast
  linarith

theorem no_compatible_metric (K : Type u) [Field K] [Uncountable K] :
    ¬ ∃ d : MetricSpace (Syl ↥(kronecker K 2)), d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))) := by
  rintro ⟨d, hd⟩
  let p : K → Syl ↥(kronecker K 2) := fun x =>
    ⟨normRank (kmod2 x), normRank_isSylvester _ (by rw [kmod2_dim]; norm_num)⟩
  have hc : Countable K := countable_of_separated d hd isCompact_sylBox p
    (fun x => normRank_mem_box (kmod2 x)) (fun x => {r | r.1 (testMat x) < 1 / 4})
    (fun x => isOpen_lt ((continuous_apply (testMat x)).comp continuous_subtype_val)
      continuous_const)
    (fun x => by
      show normRank (kmod2 x) (testMat x) < 1 / 4
      rw [normRank_testMat_self]
      norm_num)
    (fun x y hy => by
      by_contra hne
      have h1 := normRank_testMat_ne hne
      have h2 : normRank (kmod2 y) (testMat x) < 1 / 4 := hy
      linarith)
  exact not_countable hc

end

end P0032
