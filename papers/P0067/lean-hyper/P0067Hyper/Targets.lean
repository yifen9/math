module

public import P0067Hyper.Theorems

@[expose] public section

namespace P0067Hyper

noncomputable section

open B0062.Statements (EL HasPropertyT IsSofic IsLinearSofic)
open B0187 (ProjectiveElementaryGroup)
open B0187.Statements B0190.Statements B0191.Statements

universe u w x

def IsNonhyperlinearWitness (k : Type w) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) (D : Type w) [Ring D] (r : RankFunction D) (f : ∀ j, G j →* Dˣ)
    (B : Type w) [Ring B] (i : B →+* D) (b : Bˣ) (S : Type) [Group S] (e : S → S → ℝ)
    (ι : ∀ j, G j →* S) : Prop :=
  Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
    r.IsUnique ∧ r.IsFaithful ∧ IsMatrixRealizable k r ∧ IsRegularSubring i r ∧
    HasSameCentre i ∧ IsDyadicMatrixCompletion i ∧ Nonempty (S ≃* ProjectiveElementaryGroup D) ∧
    Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
    (∃ t : Fin 5 → S, Subgroup.closure (Set.range t) = ⊤) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ π : EL 5 (FreeAlgebra ℤ (Fin m)) →* S, Function.Surjective π) ∧
    IsRankMetric k S e ∧ ¬ IsSofic S ∧ ¬ IsSofic Dˣ ∧ ¬ IsSofic Bˣ ∧
    ¬ IsHyperlinear S ∧ ¬ IsHyperlinear Dˣ ∧ ¬ IsHyperlinear Bˣ ∧
    IsLinearSofic k Dˣ ∧ IsLinearSofic k Bˣ ∧
    ∀ j, (∃ h : G j →* Bˣ, Function.Injective h ∧ (Units.map i.toMonoidHom).comp h = f j) ∧
      Function.Injective (f j) ∧
      (∀ g h, r 1 1 (Matrix.of fun _ _ => (f j g).val - (f j h).val) = d j g h) ∧
      (∀ g, ∃ a : Bˣ, Units.map i.toMonoidHom (a * b * a⁻¹ * b⁻¹) = f j g) ∧
      Function.Injective (ι j) ∧
      ∀ g h, 8 / 25 * d j g h ≤ e (ι j g) (ι j h) ∧ e (ι j g) (ι j h) ≤ 2 / 5 * d j g h

theorem hasNonhyperlinearEmbeddings_iff (k : Type w) [Field k] (G : ℕ → Type u)
    [∀ j, Group (G j)] (d : ∀ j, G j → G j → ℝ) :
    HasNonhyperlinearEmbeddings k G d ↔
      ∃ (D : Type w) (_ : Ring D) (r : RankFunction D) (f : ∀ j, G j →* Dˣ)
        (B : Type w) (_ : Ring B) (i : B →+* D) (b : Bˣ)
        (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
        IsNonhyperlinearWitness k G d D r f B i b S e ι :=
  Iff.rfl

def unitDistance {R : Type*} [Ring R] (r : RankFunction R) (x y : Rˣ) : ℝ :=
  r 1 1 (Matrix.of fun _ _ => x.val - y.val)

theorem isRankMetric_unit (k : Type w) [Field k] : IsRankMetric k Unit (fun _ _ => 0) := by
  refine ⟨fun g h hgh => absurd (Subsingleton.elim g h) hgh, pure 0, fun _ => 1, fun _ _ => 1,
    fun _ => Nat.one_pos, fun _ => rfl, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
  simpa using tendsto_const_nhds

theorem isRankMetric_unitDistance {k R : Type*} [Field k] [Ring R] {r : RankFunction R}
    (hf : r.IsFaithful) (hr : IsMatrixRealizable k r) : IsRankMetric k Rˣ (unitDistance r) := by
  obtain ⟨ω, n, F, hn, hF, hc⟩ := B0187.exists_ring_embedding hf hr
  have he : unitDistance r = B0187.unitMetric (Units.map F.toMonoidHom) := by
    funext x y
    rw [← hc]
    show B0187.quotientRank k n ω 1 1 ((Matrix.of fun _ _ => x.val - y.val).map F) =
      B0187.quotientRank k n ω 1 1 (Matrix.of fun _ _ =>
        (Units.map F.toMonoidHom x).val - (Units.map F.toMonoidHom y).val)
    congr 1
    ext a c
    simp
  rw [he]
  exact B0187.isRankMetric_of_unit_hom hn _ fun _ _ h => Units.ext (hF (congrArg Units.val h))

theorem eq_one_of_isHyperlinear {T U : Type*} [Group T] [Group U] [IsSimpleGroup T]
    (hT : ¬ IsHyperlinear T) (hU : IsHyperlinear U) (φ : T →* U) : φ = 1 := by
  rcases (MonoidHom.normal_ker φ).eq_bot_or_eq_top with h | h
  · exact absurd (B0191.isHyperlinear_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp h) hU) hT
  · ext s
    have hs : s ∈ φ.ker := by
      rw [h]
      exact Subgroup.mem_top s
    exact MonoidHom.mem_ker.mp hs

theorem cor_fiveGenerators {R : Type*} [Ring R] {T : Type*} [Group T] (g : Fin 2 → R)
    (hg : Subring.closure (Set.range g) = ⊤) (φ : T ≃* ProjectiveElementaryGroup R) :
    Subgroup.closure (Set.range fun a =>
      φ.symm (B0187.projectiveMap R (elementaryGenerators g a))) = ⊤ :=
  B0190.five_generators_explicit g hg (φ.symm.toMonoidHom.comp (B0187.projectiveMap R))
    (φ.symm.surjective.comp (QuotientGroup.mk'_surjective _))

section Witness

variable {k : Type w} [Field k] {G : ℕ → Type u} [∀ j, Group (G j)] {d : ∀ j, G j → G j → ℝ}
  {D : Type w} [Ring D] {r : RankFunction D} {f : ∀ j, G j →* Dˣ} {B : Type w} [Ring B]
  {i : B →+* D} {b : Bˣ} {S : Type} [Group S] {e : S → S → ℝ} {ι : ∀ j, G j →* S}

theorem cor_directlyFinite (h : IsNonhyperlinearWitness k G d D r f B i b S e ι) :
    (∀ x y : D, x * y = 1 → y * x = 1) ∧ ∀ x y : B, x * y = 1 → y * x = 1 := by
  obtain ⟨_, _, _, _, hu, hfa, _, hreg, _⟩ := h
  exact ⟨fun _ _ hxy => B0187.mul_eq_one_reverse hu.1 hfa hxy,
    fun _ _ hxy => B0187.mul_eq_one_reverse hreg.2.2.2.2.1.1
      (B0187.faithful_comap_of_injective hfa i hreg.1) hxy⟩

theorem cor_targetLinearSofic (h : IsNonhyperlinearWitness k G d D r f B i b S e ι) :
    IsLinearSofic k S ∧ IsRankMetric k S e ∧ ∀ j, Function.Injective (ι j) ∧
      ∀ g g', d j g g' ≤ 25 / 8 * e (ι j g) (ι j g') ∧
        25 / 8 * e (ι j g) (ι j g') ≤ 5 / 4 * d j g g' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hme, _, _, _, _, _, _, _, _, hj⟩ := h
  refine ⟨B0187.isLinearSofic_of_isRankMetric hme, hme, fun j => ⟨(hj j).2.2.2.2.1,
    fun g g' => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hj j).2.2.2.2.2 g g'
  constructor <;> linarith

theorem cor_targetSeparation (h : IsNonhyperlinearWitness k G d D r f B i b S e ι)
    (hs : ∀ j g, g ≠ 1 → 1 / 3 ≤ d j g 1) : ∀ j g, g ≠ 1 → 8 / 75 ≤ e (ι j g) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hj⟩ := h
  intro j g hg
  have h1 := ((hj j).2.2.2.2.2 g 1).1
  rw [map_one] at h1
  have h2 := hs j g hg
  linarith

theorem cor_hyperlinearTrivial (h : IsNonhyperlinearWitness k G d D r f B i b S e ι)
    {T : Type x} [Group T] (hT : IsHyperlinear T) (φ : S →* T) : φ = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnh, _⟩ := h
  exact eq_one_of_isHyperlinear hnh hT φ

theorem cor_fiveGeneratorsTarget (h : IsNonhyperlinearWitness k G d D r f B i b S e ι) :
    (∃ g : Fin 2 → D, Subring.closure (Set.range g) = ⊤) ∧
      Nonempty (S ≃* ProjectiveElementaryGroup D) ∧
      ∀ g : Fin 2 → D, Subring.closure (Set.range g) = ⊤ →
        ∀ φ : S ≃* ProjectiveElementaryGroup D, Subgroup.closure (Set.range fun a =>
          φ.symm (B0187.projectiveMap D (elementaryGenerators g a))) = ⊤ := by
  obtain ⟨_, _, _, hg, _, _, _, _, _, _, hiso, _⟩ := h
  exact ⟨hg, hiso, fun g hg φ => cor_fiveGenerators g hg φ⟩

theorem cor_unitMetrics (h : IsNonhyperlinearWitness k G d D r f B i b S e ι) :
    IsRankMetric k Dˣ (unitDistance r) ∧ IsRankMetric k Bˣ (unitDistance (r.comap i)) ∧
      (∀ x y : Bˣ, unitDistance (r.comap i) x y =
        unitDistance r (Units.map i.toMonoidHom x) (Units.map i.toMonoidHom y)) ∧
      ∀ j, (∀ g g', unitDistance r (f j g) (f j g') = d j g g') ∧
        ∃ l : G j →* Bˣ, (Units.map i.toMonoidHom).comp l = f j ∧ Function.Injective l ∧
          (∀ g g', unitDistance (r.comap i) (l g) (l g') = d j g g') ∧
          (∀ g, ∃ a : Bˣ, l g = a * b * a⁻¹ * b⁻¹) ∧
          ∀ l' : G j →* Bˣ, (Units.map i.toMonoidHom).comp l' = f j → l' = l := by
  obtain ⟨_, _, _, _, _, hfa, hre, hreg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hj⟩ := h
  have hφ : Function.Injective (Units.map i.toMonoidHom) :=
    fun _ _ he => Units.ext (hreg.1 (congrArg Units.val he))
  have hD := isRankMetric_unitDistance hfa hre
  have hiso : ∀ x y : Bˣ, unitDistance (r.comap i) x y =
      unitDistance r (Units.map i.toMonoidHom x) (Units.map i.toMonoidHom y) := by
    intro x y
    show r 1 1 ((Matrix.of fun _ _ => x.val - y.val).map i) = r 1 1 (Matrix.of fun _ _ =>
      (Units.map i.toMonoidHom x).val - (Units.map i.toMonoidHom y).val)
    congr 1
    ext a c
    simp
  have hfun : unitDistance (r.comap i) =
      fun x y => unitDistance r (Units.map i.toMonoidHom x) (Units.map i.toMonoidHom y) :=
    funext fun x => funext fun y => hiso x y
  have hB : IsRankMetric k Bˣ (unitDistance (r.comap i)) := by
    rw [hfun]
    exact B0187.isRankMetric_comap hD _ hφ
  refine ⟨hD, hB, hiso, fun j => ⟨(hj j).2.2.1, ?_⟩⟩
  obtain ⟨⟨l, hl, hc⟩, _, hdist, hcomm, _⟩ := hj j
  have hcg : ∀ g, Units.map i.toMonoidHom (l g) = f j g := fun g => DFunLike.congr_fun hc g
  refine ⟨l, hc, hl, fun g g' => ?_, fun g => ?_, fun l' hl' => ?_⟩
  · rw [hiso, hcg, hcg]
    exact hdist g g'
  · obtain ⟨a, ha⟩ := hcomm g
    exact ⟨a, hφ ((hcg g).trans ha.symm)⟩
  · have hl'g : ∀ g, Units.map i.toMonoidHom (l' g) = f j g :=
      fun g => DFunLike.congr_fun hl' g
    exact MonoidHom.ext fun g => hφ ((hl'g g).trans (hcg g).symm)

end Witness

theorem cor_separatedTarget (k : Type w) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hc : ∀ j, Countable (G j)) (hs : ∀ j, IsLinearSofic k (G j)) :
    ∃ d : ∀ j, G j → G j → ℝ,
      (∀ j, IsRankMetric k (G j) (d j) ∧ ∀ g, g ≠ 1 → 1 / 3 ≤ d j g 1) ∧
      ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
        Infinite S ∧ IsSimpleGroup S ∧ HasPropertyT S ∧ IsLinearSofic k S ∧
        IsRankMetric k S e ∧ ¬ IsSofic S ∧ ¬ IsHyperlinear S ∧
        ∀ j, Function.Injective (ι j) ∧ ∀ g, g ≠ 1 → 8 / 75 ≤ e (ι j g) 1 := by
  obtain ⟨d, hd, hP⟩ := (thm_nonhyperlinearTargets k G hc).2 hs
  obtain ⟨_, _, _, _, _, _, _, _, S, _, e, ι, hw⟩ := hP
  have h5 := cor_targetLinearSofic hw
  have h8 := cor_targetSeparation hw fun j => (hd j).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSi, hSs, _, hST, _, _, hme, hns, _, _, hnh, _⟩ := hw
  exact ⟨d, hd, S, inferInstance, e, ι, hSi, hSs, hST, h5.1, hme, hns, hnh,
    fun j => ⟨(h5.2.2 j).1, h8 j⟩⟩

theorem cor_trivialInputs (k : Type w) [Field k] :
    ∃ (S : Type) (_ : Group S) (D : Type w) (_ : Ring D) (B : Type w) (_ : Ring B)
      (i : B →+* D), Infinite S ∧ IsSimpleGroup S ∧ HasPropertyT S ∧
      (∃ t : Fin 5 → S, Subgroup.closure (Set.range t) = ⊤) ∧
      Nonempty (S ≃* ProjectiveElementaryGroup D) ∧ Function.Injective i ∧
      IsLinearSofic k S ∧ IsLinearSofic k Dˣ ∧ IsLinearSofic k Bˣ ∧
      ¬ IsSofic S ∧ ¬ IsSofic Dˣ ∧ ¬ IsSofic Bˣ ∧
      ¬ IsHyperlinear S ∧ ¬ IsHyperlinear Dˣ ∧ ¬ IsHyperlinear Bˣ := by
  obtain ⟨D, _, _, _, B, _, i, _, S, _, _, _, hw⟩ :=
    (thm_nonhyperlinearTargets.{0,w} k (fun _ => Unit) fun _ => (inferInstance : Countable Unit)).1
      (fun _ _ _ => 0) fun _ => isRankMetric_unit k
  obtain ⟨_, _, _, _, _, _, _, hreg, _, _, hiso, hSi, hSs, _, hST, ht, _, hme, hnsS, hnsD, hnsB,
    hnhS, hnhD, hnhB, hlD, hlB, _⟩ := hw
  exact ⟨S, inferInstance, D, inferInstance, B, inferInstance, i, hSi, hSs, hST, ht, hiso, hreg.1,
    B0187.isLinearSofic_of_isRankMetric hme, hlD, hlB, hnsS, hnsD, hnsB, hnhS, hnhD, hnhB⟩

theorem cor_linearSoficIff (k : Type w) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (hc : ∀ j, Countable (G j)) :
    ((∀ j, IsLinearSofic k (G j)) ↔ ∃ d : ∀ j, G j → G j → ℝ,
      (∀ j, IsRankMetric k (G j) (d j) ∧ ∀ g, g ≠ 1 → 1 / 3 ≤ d j g 1) ∧
        HasNonhyperlinearEmbeddings k G d) ∧
    ((∀ j, IsLinearSofic k (G j)) ↔ ∃ (L : Type) (_ : Group L) (ι : ∀ j, G j →* L),
      IsLinearSofic k L ∧ ∀ j, Function.Injective (ι j)) := by
  have hfwd := (thm_nonhyperlinearTargets k G hc).2
  refine ⟨⟨hfwd, ?_⟩, ⟨fun hs => ?_, ?_⟩⟩
  · rintro ⟨d, hd, _⟩ j
    exact B0187.isLinearSofic_of_isRankMetric (hd j).1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, S, _, _, ι, hw⟩ := hfwd hs
    obtain ⟨hl, _, hj⟩ := cor_targetLinearSofic hw
    exact ⟨S, inferInstance, ι, hl, fun j => (hj j).1⟩
  · rintro ⟨L, _, ι, hL, hι⟩ j
    exact B0190.isLinearSofic_of_injective (ι j) (hι j) hL

end

end P0067Hyper
