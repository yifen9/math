module

public import B0128

@[expose] public section

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped NNReal

theorem cor_unit_ball {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hG : G.Connected) (hw : ∀ u v, G.Adj u v → 0 < w u v ∧ w u v = w v u)
    (hC : ∀ v (c : G.Walk v v), c.IsCycle → 2 * Real.pi ≤ dartWalkLength w c)
    (hgeo : ∀ d : G.Dart, w d.fst d.snd ≤ weightedDist G w d.fst d.snd)
    (hπ : ∀ d : G.Dart, w d.fst d.snd < Real.pi) (hdart : ∀ v, ∃ d : G.Dart, d.fst = v) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : V → ℝ≥0 → X),
      IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
      IsFiniteUnionOfPlanarConvexSets X ∧
      (∃ f : {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} → X, Function.Surjective f ∧
        ∀ a b, dist (f a) (f b) = euclideanConeDist (metricGraphDist G w) a.1 b.1) ∧
      ∀ u v (r s : ℝ≥0), r ≤ 1 → s ≤ 1 → dist (x u r) (x v s) =
        √((r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s *
          Real.cos (min Real.pi (weightedDist G w u v))) :=
  exists_cone_points_ball hG hw hC hgeo hπ hdart

end P0036Cayley
