module

public import P0036Cayley.Orbit

@[expose] public section

universe u

namespace P0036Cayley

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network
open B0128

open scoped NNReal

abbrev ConeBall {V : Type} (G : SimpleGraph V) : Type :=
  {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}

section Left

variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ}

def leftHom (φ : FreeGroup (Fin (s + 1)) →* Q) (y : Q) :
    (translationNetwork φ).underlyingGraph →g (translationNetwork φ).underlyingGraph :=
  ⟨(fun a : Q => y * a : Q → Q), fun hab =>
    cayleyNetwork_adj_mul (fun i => φ (FreeGroup.of i.succ)) (φ (FreeGroup.of 0)) y hab⟩

theorem leftHom_injective (φ : FreeGroup (Fin (s + 1)) →* Q) (y : Q) :
    Function.Injective (leftHom φ y) := fun a b h =>
  mul_left_cancel (a := y) (b := (a : Q)) (c := (b : Q)) h

theorem mapDart_leftHom_eq_iff (φ : FreeGroup (Fin (s + 1)) →* Q) (y : Q)
    (d d' : (translationNetwork φ).underlyingGraph.Dart) :
    (leftHom φ y).mapDart d = (leftHom φ y).mapDart d' ↔ d = d' := by
  constructor
  · intro h
    have h1 : (leftHom φ y) d.fst = (leftHom φ y) d'.fst :=
      congrArg (fun e : (translationNetwork φ).underlyingGraph.Dart => e.fst) h
    have h2 : (leftHom φ y) d.snd = (leftHom φ y) d'.snd :=
      congrArg (fun e : (translationNetwork φ).underlyingGraph.Dart => e.snd) h
    exact SimpleGraph.Dart.ext _ _
      (Prod.ext (leftHom_injective φ y h1) (leftHom_injective φ y h2))
  · rintro rfl
    rfl

theorem mapDart_leftHom_eq_symm_iff (φ : FreeGroup (Fin (s + 1)) →* Q) (y : Q)
    (d d' : (translationNetwork φ).underlyingGraph.Dart) :
    (leftHom φ y).mapDart d = ((leftHom φ y).mapDart d').symm ↔ d = d'.symm :=
  mapDart_leftHom_eq_iff φ y d d'.symm

theorem metricGraphDist_leftHom (φ : FreeGroup (Fin (s + 1)) →* Q)
    (hG : (translationNetwork φ).underlyingGraph.Connected) {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Q)
    (p q : (translationNetwork φ).underlyingGraph.Dart × unitInterval) :
    metricGraphDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ)
        ((leftHom φ y).mapDart p.1, p.2) ((leftHom φ y).mapDart q.1, q.2) =
      metricGraphDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) p q := by
  have hD : ∀ u v, weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ)
      ((leftHom φ y) u) ((leftHom φ y) v) =
      weightedDist (translationNetwork φ).underlyingGraph (fun _ _ => ℓ) u v :=
    fun u v => weightedDist_translation_mul φ hG hℓ y u v
  have hfst : ∀ d : (translationNetwork φ).underlyingGraph.Dart,
      ((leftHom φ y).mapDart d).fst = (leftHom φ y) d.fst := fun _ => rfl
  have hsnd : ∀ d : (translationNetwork φ).underlyingGraph.Dart,
      ((leftHom φ y).mapDart d).snd = (leftHom φ y) d.snd := fun _ => rfl
  unfold metricGraphDist
  simp only [mapDart_leftHom_eq_iff, mapDart_leftHom_eq_symm_iff, hfst, hsnd, hD]

end Left

theorem cor_one_orbit_action (p : ℕ) (hp : p.Prime) :
    ∃ (Q : ℕ → Type) (_ : ∀ j, Group (Q j)) (_ : ∀ j, Fintype (Q j))
      (_ : ∀ j, DecidableEq (Q j)) (φ : ∀ j, FreeGroup (Fin (cayleyRank p + 1)) →* Q j),
      (∀ j, Function.Surjective (φ j)) ∧ (∀ j, ∃ e : ℕ, Fintype.card (Q j) = p ^ e) ∧
      ∀ j, ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Q j → X),
        IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
        IsFiniteUnionOfPlanarConvexSets X ∧
        IsUnitConeBall (translationNetwork (φ j)).underlyingGraph (2 * Real.pi / (j + 3)) X ∧
        Function.Injective x ∧ (∀ a g h : Q j, dist (x (a * g)) (x (a * h)) = dist (x g) (x h)) ∧
        (∃ act : Q j → X → X, (∀ a, Isometry (act a)) ∧ (∀ a g, act a (x g) = x (a * g)) ∧
          act 1 = id ∧ ∀ a b, act (a * b) = act a ∘ act b) ∧
        ∀ d ∈ strassenMetricCone.{u} (Q j), ∀ L : ℝ,
          (∀ g h, g ≠ h → dist (x g) (x h) ≤ d g h ∧ d g h ≤ L * dist (x g) (x h)) →
            Real.log (Fintype.card (Q j)) /
              (32 * Real.pi * cayleyRank p * Real.log (certificateFieldSize p)) ≤ L := by
  classical
  obtain ⟨Q, iG, iF, iD, φ, hsurj, hcard, -, -, hj⟩ := thm_cayley.{u} p hp
  refine ⟨Q, iG, iF, iD, φ, hsurj, hcard, fun j => ?_⟩
  obtain ⟨-, h3, hsimple, hconn, -, hcyc, hle, ⟨F, iFF, iFt, hF, hC⟩, -, -, -, -⟩ := hj j
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 2 * Real.pi / (j + 3) := ⟨_, rfl⟩
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact div_pos (by positivity) hj3
  have hℓπ : ℓ < Real.pi := by
    rw [hℓ, div_lt_iff₀ hj3]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [Real.pi_pos]
  have hℓj : ℓ * ((j : ℝ) + 3) = 2 * Real.pi := by
    rw [hℓ]
    exact div_mul_cancel₀ _ hj3.ne'
  have hterm : ∀ i, (translationNetwork (φ j)).src i ≠ (translationNetwork (φ j)).snk i := by
    intro i hi
    have := hcyc 0 (fun _ => .inr i) (fun _ => (translationNetwork (φ j)).src i)
      ⟨fun a b _ => Fin.ext (by omega), fun a b _ => Fin.ext (by omega), fun _ => Or.inl
        (show ((translationNetwork (φ j)).src i, (translationNetwork (φ j)).snk i) =
          ((translationNetwork (φ j)).src i, (translationNetwork (φ j)).src i) by rw [hi])⟩
    omega
  have hdart : ∀ v, ∃ d : (translationNetwork (φ j)).underlyingGraph.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w : Q j, w ≠ v :=
      ⟨(translationNetwork (φ j)).snk v, fun h => hterm v h.symm⟩
    obtain ⟨q⟩ := hconn.preconnected v w
    rcases q with _ | ⟨h, q⟩
    · exact absurd rfl hw
    · exact ⟨⟨(v, _), h⟩, rfl⟩
  let G := (translationNetwork (φ j)).underlyingGraph
  have hw : IsEdgeWeight G (fun _ _ => ℓ) := fun _ _ _ => ⟨hℓ0, rfl⟩
  have hcyc2 : ∀ v (c : G.Walk v v), c.IsCycle →
      2 * Real.pi ≤ dartWalkLength (fun _ _ => ℓ) c := by
    intro v c hc
    rw [dartWalkLength_const]
    have h := B0082.Network.girth_le_length_of_isCycle (translationNetwork (φ j)) hcyc c hc
    have h' : ((j + 3 : ℕ) : ℝ) ≤ c.length := by exact_mod_cast h
    push_cast at h'
    rw [← hℓj]
    exact mul_le_mul_of_nonneg_left h' hℓ0.le
  have hgeo : ∀ d : G.Dart, (fun _ _ => ℓ : (translationNetwork (φ j)).V → _ → ℝ) d.fst d.snd ≤
      weightedDist G (fun _ _ => ℓ) d.fst d.snd :=
    fun d => le_weightedDist_const hℓ0.le hconn d.adj.ne
  have hπ' : ∀ d : G.Dart,
      (fun _ _ => ℓ : (translationNetwork (φ j)).V → _ → ℝ) d.fst d.snd < Real.pi :=
    fun _ => hℓπ
  have h0 := metricGraphDist_self hw hconn
  have hs := metricGraphDist_comm hw hconn
  have ht := metricGraphDist_triangle hw hconn
  let _ : PseudoMetricSpace (ConeBall G) :=
    coneUnitBallPseudoMetric (metricGraphDist G (fun _ _ => ℓ)) h0 hs ht
  have hdist : ∀ a b : ConeBall G,
      dist a b = euclideanConeDist (metricGraphDist G (fun _ _ => ℓ)) a.1 b.1 := fun _ _ => rfl
  have hB : CompactSpace (ConeBall G) := compactSpace_coneUnitBall hw hconn hdist
  choose dart hdart' using hdart
  have : Nonempty G.Dart := ⟨dart (show (translationNetwork (φ j)).V from (1 : Q j))⟩
  obtain ⟨hpieces, hdim⟩ := planar_pieces hw hconn hgeo hπ' hdist
  have hcat := isCATZero_separationQuotient (isCATZero_coneUnitBall
    (metricGraphDist G (fun _ _ => ℓ)) h0 hs ht
      (euclidean_cone_cat_zero (translationNetwork (φ j)).V G _ hconn hw hcyc2))
  have hXc : CompactSpace (SeparationQuotient (ConeBall G)) := by
    refine ⟨?_⟩
    rw [← Set.image_univ_of_surjective SeparationQuotient.surjective_mk]
    exact isCompact_univ.image SeparationQuotient.continuous_mk
  have hball : IsUnitConeBall G ℓ (SeparationQuotient (ConeBall G)) :=
    ⟨SeparationQuotient.mk, SeparationQuotient.surjective_mk, fun a b => by
      rw [SeparationQuotient.dist_mk, hdist]⟩
  let y : (translationNetwork (φ j)).V → ℝ≥0 → SeparationQuotient (ConeBall G) :=
    fun v r => SeparationQuotient.mk ⟨(min r 1, (dart v, 0)), min_le_right _ _⟩
  have hyd : ∀ u v (r s : ℝ≥0), r ≤ 1 → s ≤ 1 → dist (y u r) (y v s) =
      √((r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s *
        Real.cos (min Real.pi (weightedDist G (fun _ _ => ℓ) u v))) := by
    intro u v r s hr hs'
    rw [SeparationQuotient.dist_mk, hdist]
    show √(((min r 1 : ℝ≥0) : ℝ) ^ 2 + ((min s 1 : ℝ≥0) : ℝ) ^ 2 -
      2 * ((min r 1 : ℝ≥0) : ℝ) * ((min s 1 : ℝ≥0) : ℝ) *
        Real.cos (min Real.pi (metricGraphDist G (fun _ _ => ℓ) (dart u, 0) (dart v, 0)))) = _
    rw [min_eq_left hr, min_eq_left hs', metricGraphDist_vertex hw hconn, hdart' u, hdart' v]
  let σ : Q j → ConeBall G → ConeBall G := fun a b =>
    ⟨(b.1.1, ((leftHom (φ j) a).mapDart b.1.2.1, b.1.2.2)), b.2⟩
  have hσ : ∀ (a : Q j) (b b' : ConeBall G), dist (σ a b) (σ a b') = dist b b' := by
    intro a b b'
    rw [hdist, hdist]
    have e : metricGraphDist G (fun _ _ => ℓ) ((leftHom (φ j) a).mapDart b.1.2.1, b.1.2.2)
        ((leftHom (φ j) a).mapDart b'.1.2.1, b'.1.2.2) =
        metricGraphDist G (fun _ _ => ℓ) b.1.2 b'.1.2 :=
      metricGraphDist_leftHom (φ j) hconn hℓ0 a b.1.2 b'.1.2
    simp only [σ, euclideanConeDist, e]
  let act : Q j → SeparationQuotient (ConeBall G) → SeparationQuotient (ConeBall G) := fun a =>
    SeparationQuotient.lift (fun b => SeparationQuotient.mk (σ a b)) fun b b' hbb' =>
      SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2
        (by rw [hσ]; exact Metric.inseparable_iff.1 hbb'))
  have hact : ∀ a : Q j, Isometry (act a) := by
    intro a
    refine Isometry.of_dist_eq fun p q => ?_
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨b', rfl⟩ := SeparationQuotient.surjective_mk q
    show dist (SeparationQuotient.mk (σ a b)) (SeparationQuotient.mk (σ a b')) =
      dist (SeparationQuotient.mk b) (SeparationQuotient.mk b')
    rw [SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, hσ]
  have hact1 : act 1 = id := by
    funext p
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk p
    show SeparationQuotient.mk (σ 1 b) = SeparationQuotient.mk b
    congr 1
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    exact SimpleGraph.Dart.ext _ _
      (Prod.ext (@one_mul (Q j) _ _) (@one_mul (Q j) _ _))
  have hactmul : ∀ a a' : Q j, act (a * a') = act a ∘ act a' := by
    intro a a'
    funext p
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk p
    show SeparationQuotient.mk (σ (a * a') b) = SeparationQuotient.mk (σ a (σ a' b))
    congr 1
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    exact SimpleGraph.Dart.ext _ _
      (Prod.ext (@mul_assoc (Q j) _ a a' _) (@mul_assoc (Q j) _ a a' _))
  have hactpt : ∀ a g : Q j, act a (y g 1) = y (a * g) 1 := by
    intro a g
    have e : metricGraphDist G (fun _ _ => ℓ) ((leftHom (φ j) a).mapDart (dart g), 0)
        (dart (a * g), 0) = 0 := by
      rw [metricGraphDist_vertex hw hconn]
      have e1 : ((leftHom (φ j) a).mapDart (dart g)).fst = a * g :=
        congrArg (fun z : Q j => a * z) (hdart' g)
      exact (congrArg₂ (weightedDist G (fun _ _ => ℓ)) e1 (hdart' (a * g))).trans
        (weightedDist_self hw hconn _)
    show SeparationQuotient.mk (σ a ⟨(min 1 1, (dart g, 0)), min_le_right _ _⟩) =
      SeparationQuotient.mk ⟨(min 1 1, (dart (a * g), 0)), min_le_right _ _⟩
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, hdist]
    show √(((min 1 1 : ℝ≥0) : ℝ) ^ 2 + ((min 1 1 : ℝ≥0) : ℝ) ^ 2 -
      2 * ((min 1 1 : ℝ≥0) : ℝ) * ((min 1 1 : ℝ≥0) : ℝ) *
        Real.cos (min Real.pi (metricGraphDist G (fun _ _ => ℓ)
          ((leftHom (φ j) a).mapDart (dart g), 0) (dart (a * g), 0)))) = 0
    rw [e, min_eq_right Real.pi_pos.le, Real.cos_zero, min_self, NNReal.coe_one]
    norm_num
  have hy1 : ∀ u v, dist (y u 1) (y v 1) = √(2 - 2 * Real.cos (min Real.pi
      (weightedDist (translationNetwork (φ j)).underlyingGraph (fun _ _ => ℓ) u v))) := by
    intro u v
    rw [hyd u v 1 1 le_rfl le_rfl]
    congr 1
    push_cast
    ring
  have hvert : ∀ u v, u ≠ v → 0 < dist (y u 1) (y v 1) := by
    intro u v hne
    rw [hy1]
    have hθ0 : 0 < min Real.pi
        (weightedDist (translationNetwork (φ j)).underlyingGraph (fun _ _ => ℓ) u v) :=
      lt_min Real.pi_pos (hℓ0.trans_le (le_weightedDist_const hℓ0.le hconn hne))
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_left _ _) hθ0
    rw [Real.cos_zero] at hcos
    exact Real.sqrt_pos.mpr (by linarith)
  have hsess : ∀ i, dist (y ((translationNetwork (φ j)).src i) 1)
      (y ((translationNetwork (φ j)).snk i) 1) = 2 := by
    intro i
    have hpath : ∀ q : (translationNetwork (φ j)).underlyingGraph.Walk
        ((translationNetwork (φ j)).src i) ((translationNetwork (φ j)).snk i), j + 2 ≤ q.length :=
      fun q => by
        have := B0082.Network.girth_le_walk_length_add_one (translationNetwork (φ j)) hcyc i q
        omega
    have hr : Real.pi ≤ ℓ * ((j + 2 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      nlinarith [Real.pi_pos, hℓj]
    rw [hy1, min_eq_left (hr.trans (mul_le_weightedDist_const hℓ0.le hconn hpath)),
      Real.cos_pi, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hedge : ∀ e, dist (y ((translationNetwork (φ j)).ends e).1 1)
      (y ((translationNetwork (φ j)).ends e).2 1) ≤ ℓ := by
    intro e
    rw [hy1]
    obtain ⟨u, v, huv⟩ : ∃ u v, (translationNetwork (φ j)).ends e = (u, v) := ⟨_, _, rfl⟩
    have hne : u ≠ v := by
      have := hsimple.1 e
      rw [huv] at this
      exact this
    have hadj : (translationNetwork (φ j)).underlyingGraph.Adj u v := by
      have := B0082.Network.adj_of_ends _ (hsimple.1 e)
      rw [huv] at this
      exact this
    rw [huv]
    show √(2 - 2 * Real.cos (min Real.pi
      (weightedDist (translationNetwork (φ j)).underlyingGraph (fun _ _ => ℓ) u v))) ≤ ℓ
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = min Real.pi
        (weightedDist (translationNetwork (φ j)).underlyingGraph (fun _ _ => ℓ) u v) := ⟨_, rfl⟩
    rw [← hθ]
    have hθ0 : 0 ≤ θ := by
      rw [hθ]
      exact le_min Real.pi_pos.le (weightedDist_nonneg (fun _ _ _ => ⟨hℓ0, rfl⟩) hconn _ _)
    have hθℓ : θ ≤ ℓ := by
      rw [hθ]
      exact (min_le_right _ _).trans (weightedDist_le_of_adj (fun _ _ _ => ⟨hℓ0, rfl⟩) hadj)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    calc √(2 - 2 * Real.cos θ) ≤ √(θ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = θ := Real.sqrt_sq hθ0
      _ ≤ ℓ := hθℓ
  subst hℓ
  refine ⟨SeparationQuotient (ConeBall G), inferInstance, hXc, fun g => y g 1, hcat, hdim,
    hpieces, hball, fun g h hgh => ?_, fun a g h => ?_, ⟨act, hact, hactpt, hact1, hactmul⟩,
    fun d hd L hL => ?_⟩
  · by_contra hne
    have := hvert g h hne
    rw [show y g 1 = y h 1 from hgh, _root_.dist_self] at this
    exact lt_irrefl _ this
  · show dist (y (a * g) 1) (y (a * h) 1) = dist (y g 1) (y h 1)
    have e1 := hy1 (a * g) (a * h)
    have e2 := hy1 g h
    have e3 := weightedDist_translation_mul (φ j) hconn hℓ0 a g h
    rw [e1, e2, e3]
  · have hL' : ∀ g h : Q j, g ≠ h → dist (y g 1) (y h 1) ≤ d g h ∧
        d g h ≤ L * dist (y g 1) (y h 1) := hL
    have hcone := B0128.Network.sum_le_sum_of_mem_strassenMetricCone_of_finite
      (N := translationNetwork (φ j)) (ι := id) hC (fun _ => rfl) hsimple.1 hterm
      Function.injective_id hd
    have hL0 : 0 ≤ L := by
      have h := hL' _ _ (hterm (show (translationNetwork (φ j)).S from (1 : Q j)))
      rw [hsess (show (translationNetwork (φ j)).S from (1 : Q j))] at h
      linarith [h.1, h.2]
    have h1 : 2 * (Fintype.card (Q j) : ℝ) ≤ ∑ i : Q j, d ((translationNetwork (φ j)).src i)
        ((translationNetwork (φ j)).snk i) := by
      calc 2 * (Fintype.card (Q j) : ℝ) = ∑ _i : Q j, (2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
            have := (hL' _ _ (hterm i)).1
            rw [hsess i] at this
            exact this
    have h2 : ∑ e : Q j × Fin (cayleyRank p), d ((translationNetwork (φ j)).ends e).1
        ((translationNetwork (φ j)).ends e).2 ≤
        ∑ _e : Q j × Fin (cayleyRank p), L * (2 * Real.pi / (j + 3)) :=
      Finset.sum_le_sum fun e _ =>
        (hL' _ _ (hsimple.1 e)).2.trans (mul_le_mul_of_nonneg_left (hedge e) hL0)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have hsum : 2 * (Fintype.card (Q j) : ℝ) ≤
        ((Fintype.card (Q j) * cayleyRank p : ℕ) : ℝ) * (L * (2 * Real.pi / (j + 3))) :=
      h1.trans ((show _ ≤ _ from hcone).trans h2)
    have hQ : (0 : ℝ) < Fintype.card (Q j) := by exact_mod_cast Fintype.card_pos
    push_cast at hsum
    have hkey : (j : ℝ) + 3 ≤ L * Real.pi * cayleyRank p := by
      have hj3' : (j : ℝ) + 3 ≠ 0 := hj3.ne'
      have e1 : (Fintype.card (Q j) : ℝ) * cayleyRank p * (L * (2 * Real.pi / (j + 3))) =
          2 * (Fintype.card (Q j) : ℝ) * (L * Real.pi * cayleyRank p / (j + 3)) := by
        field_simp
      rw [e1] at hsum
      have h4 := le_of_mul_le_mul_left (by linarith : 2 * (Fintype.card (Q j) : ℝ) * 1 ≤
        2 * (Fintype.card (Q j) : ℝ) * (L * Real.pi * cayleyRank p / (j + 3))) (by positivity)
      rwa [le_div_iff₀ hj3, one_mul] at h4
    have hq1 : 1 < certificateFieldSize p := by
      rw [← hF]
      exact Fintype.one_lt_card
    have hlq : 0 < Real.log (certificateFieldSize p) := Real.log_pos (by exact_mod_cast hq1)
    have hlog : Real.log (Fintype.card (Q j)) ≤ 32 * ((j : ℝ) + 3) *
        Real.log (certificateFieldSize p) := by
      have hle' : (Fintype.card (Q j) : ℝ) ≤ (certificateFieldSize p : ℝ) ^ (32 * (j + 3)) := by
        exact_mod_cast hle
      have := Real.log_le_log hQ hle'
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hs : (0 : ℝ) < cayleyRank p := by
      rcases Nat.eq_zero_or_pos (cayleyRank p) with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero] at hkey
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · exact_mod_cast h0
    rw [div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs) hlq)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (by linarith : (0 : ℝ) ≤ 32 *
      Real.log (certificateFieldSize p))]

end P0036Cayley
