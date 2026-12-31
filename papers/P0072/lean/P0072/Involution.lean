module

public import P0072.Theorems
public import B0194.Rank.CenterDenominator
public import B0194.Rank.FiniteSupport

@[expose] public section

namespace P0072

open B0194 ContinuousLinearMap InvariantSubspace
open scoped InnerProductSpace InnerProduct Classical

noncomputable section

variable {G : Type*} [Group G]

def halfSum (R : Type*) [DivisionRing R] (g : G) : MonoidAlgebra R G :=
  MonoidAlgebra.single 1 2⁻¹ + MonoidAlgebra.single g 2⁻¹

def halfDifference (R : Type*) [DivisionRing R] (g : G) : MonoidAlgebra R G :=
  MonoidAlgebra.single 1 2⁻¹ + MonoidAlgebra.single g (-2⁻¹)

theorem pair_mul {R : Type*} [Semiring R] {g : G} (hg : g * g = 1) (a b c d : R) :
    (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b) *
        (MonoidAlgebra.single 1 c + MonoidAlgebra.single g d) =
      MonoidAlgebra.single 1 (a * c + b * d) + MonoidAlgebra.single g (a * d + b * c) := by
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one, hg,
    MonoidAlgebra.single_add]
  abel

theorem coeff_pair {R : Type*} [Semiring R] (g h : G) (a b : R) :
    (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff h =
      (if 1 = h then a else 0) + (if g = h then b else 0) := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]

theorem coeff_pair_one {R : Type*} [Semiring R] {g : G} (hg : g ≠ 1) (a b : R) :
    (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff 1 = a := by
  rw [coeff_pair]
  simp [hg]

theorem coeff_pair_self {R : Type*} [Semiring R] {g : G} (hg : g ≠ 1) (a b : R) :
    (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff g = b := by
  rw [coeff_pair]
  simp [Ne.symm hg]

theorem coeff_pair_other {R : Type*} [Semiring R] {g h : G} (h1 : h ≠ 1) (h2 : h ≠ g)
    (a b : R) : (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff h = 0 := by
  rw [coeff_pair]
  simp [Ne.symm h1, Ne.symm h2]

theorem pair_selfAdjoint {g : G} (hg1 : g ≠ 1) (hg : g * g = 1) {a b : ℂ} (ha : star a = a)
    (hb : star b = b) (h : G) :
    (MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff h⁻¹ =
      star ((MonoidAlgebra.single 1 a + MonoidAlgebra.single g b).coeff h) := by
  have hi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  by_cases h1 : h = 1
  · rw [h1, inv_one, coeff_pair_one hg1, ha]
  by_cases h2 : h = g
  · rw [h2, hi, coeff_pair_self hg1, hb]
  have h3 : h⁻¹ ≠ 1 := inv_ne_one.mpr h1
  have h4 : h⁻¹ ≠ g := fun e => h2 (by rw [← inv_inv h, e, hi])
  rw [coeff_pair_other h3 h4, coeff_pair_other h1 h2, star_zero]

theorem halfSum_mul_self {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) {g : G}
    (hg : g * g = 1) : halfSum R g * halfSum R g = halfSum R g := by
  unfold halfSum
  rw [pair_mul hg, ← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem halfDifference_mul_self {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) {g : G}
    (hg : g * g = 1) : halfDifference R g * halfDifference R g = halfDifference R g := by
  unfold halfDifference
  rw [pair_mul hg, neg_mul_neg, mul_neg, neg_mul, ← neg_add, ← two_mul, ← mul_assoc,
    mul_inv_cancel₀ h2, one_mul]

theorem halfSum_add_halfDifference {R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0) (g : G) :
    halfSum R g + halfDifference R g = 1 := by
  unfold halfSum halfDifference
  rw [MonoidAlgebra.one_def, add_add_add_comm, ← MonoidAlgebra.single_add,
    ← MonoidAlgebra.single_add, add_neg_cancel, MonoidAlgebra.single_zero, add_zero, ← two_mul,
    mul_inv_cancel₀ h2]

theorem two_ne_zero_subfield (k : Subfield ℂ) : (2 : k) ≠ 0 := by
  intro h
  have h' := congrArg k.subtype h
  rw [map_ofNat, map_zero] at h'
  exact two_ne_zero h'

theorem toComplex_halfSum (k : Subfield ℂ) (g : G) :
    toComplex k (halfSum k g) = halfSum ℂ g := by
  change MonoidAlgebra.mapRingHom G k.subtype (halfSum k g) = halfSum ℂ g
  unfold halfSum
  rw [map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_inv₀,
    map_ofNat]

theorem toComplex_halfDifference (k : Subfield ℂ) (g : G) :
    toComplex k (halfDifference k g) = halfDifference ℂ g := by
  change MonoidAlgebra.mapRingHom G k.subtype (halfDifference k g) = halfDifference ℂ g
  unfold halfDifference
  rw [map_add, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, map_neg,
    map_inv₀, map_ofNat]

theorem centerTrace_apply_central (v : L2 G) {c : G} (hc : ∀ x : G, x * c * x⁻¹ = c) :
    (centerTrace v : G → ℂ) c = (v : G → ℂ) c := by
  have h := sum_centerTrace {c} (fun x s hs => by
    rw [Finset.mem_singleton] at hs ⊢
    rw [hs, hc]) v
  simpa only [Finset.sum_singleton] using h

theorem centerRank_idempotent_apply (p : MonoidAlgebra ℂ G) (hp : p * p = p)
    (hs : ∀ g, p.coeff g⁻¹ = star (p.coeff g)) {c : G} (hc : ∀ x : G, x * c * x⁻¹ = c) :
    (centerRank (fun _ _ => p : Mat (MonoidAlgebra ℂ G) 1 1) : G → ℂ) c = p.coeff c := by
  let A : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => p
  let T := convolveCLM A
  let x : L2 (Fin 1 × G) := lp.single 2 (0, 1) (1 : ℂ)
  have he : T ∘L T = T := by
    have hh : A * A = A := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hp
    exact (convolveCLM_mul A A).symm.trans (congrArg convolveCLM hh)
  have ht : (T†) x = T x := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← inner_single_one_left (inst := inferInstance), adjoint_inner_right, ← inner_conj_symm]
    unfold x T
    rw [inner_single_one_left, apply_single_translate (convolveCLM_commutes A),
      convolveCLM_single_one, convolveCLM_single_one]
    change star (p.coeff g⁻¹) = p.coeff g
    rw [hs, star_star]
  have hid : (T†) (T x) = T x := by
    have h : (T†) ∘L (T†) = T† := by rw [← adjoint_comp, he]
    calc
      _ = (T†) ((T†) x) := congrArg _ ht.symm
      _ = (T†) x := DFunLike.congr_fun h x
      _ = _ := ht
  have hx : T.range.topologicalClosure.starProjection x = T x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    · have h : x - T x ∈ T.range.topologicalClosureᗮ := by
        rw [orthogonal_topologicalClosure]
        intro y hy
        obtain ⟨z, rfl⟩ := hy
        change ⟪T z, x - T x⟫_ℂ = 0
        rw [← adjoint_inner_right, map_sub, ht, hid, sub_self, inner_zero_right]
      exact fun _ hw => Submodule.inner_left_of_mem_orthogonal hw h
  change (centerRank A : G → ℂ) c = p.coeff c
  rw [centerRank, centerDimension, Fin.sum_univ_one, centerTrace_apply_central _ hc]
  have hh : (component 0 (T.range.topologicalClosure.starProjection x) : G → ℂ) c =
      p.coeff c := by
    rw [hx]
    exact convolveCLM_single_one A 0 0 c
  convert hh using 1
  unfold T x
  apply congrArg (fun z : L2 (Fin 1 × G) =>
    (component 0 ((convolveCLM A).range.topologicalClosure.starProjection z) : G → ℂ) c)
  congr!

theorem cor_central_involution (k : Subfield ℂ) {g : G} (hg1 : g ≠ 1) (hg2 : g * g = 1)
    (hc : ∀ x : G, x * g * x⁻¹ = g) :
    halfSum k g * halfSum k g = halfSum k g ∧
      halfDifference k g * halfDifference k g = halfDifference k g ∧
      halfSum k g + halfDifference k g = 1 ∧
      tau k (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1) = 2⁻¹ ∧
      tau k (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1) = 2⁻¹ ∧
      (centerRank (Matrix.map (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1)
        (toComplex k)) : G → ℂ) g = 2⁻¹ ∧
      (centerRank (Matrix.map (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1)
        (toComplex k)) : G → ℂ) g = -2⁻¹ ∧
      centerRank (Matrix.map (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1)
          (toComplex k)) ≠
        centerRank (Matrix.map (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1)
          (toComplex k)) := by
  have h2 := two_ne_zero_subfield k
  have hPm : Matrix.map (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1)
      (toComplex k) = fun _ _ => halfSum ℂ g := Matrix.ext fun _ _ => toComplex_halfSum k g
  have hNm : Matrix.map (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1)
      (toComplex k) = fun _ _ => halfDifference ℂ g :=
    Matrix.ext fun _ _ => toComplex_halfDifference k g
  have hsa : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  have hsb : star (-2⁻¹ : ℂ) = -2⁻¹ := by simp
  have hPi : halfSum ℂ g * halfSum ℂ g = halfSum ℂ g := halfSum_mul_self two_ne_zero hg2
  have hNi : halfDifference ℂ g * halfDifference ℂ g = halfDifference ℂ g :=
    halfDifference_mul_self two_ne_zero hg2
  have hPs : ∀ h, (halfSum ℂ g).coeff h⁻¹ = star ((halfSum ℂ g).coeff h) :=
    pair_selfAdjoint hg1 hg2 hsa hsa
  have hNs : ∀ h, (halfDifference ℂ g).coeff h⁻¹ = star ((halfDifference ℂ g).coeff h) :=
    pair_selfAdjoint hg1 hg2 hsa hsb
  have hPr : tau k (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1) = 2⁻¹ := by
    have h := vnRank_idempotent _ hPi hPs
    rw [show (halfSum ℂ g).coeff 1 = 2⁻¹ from coeff_pair_one hg1 _ _] at h
    change vnRank (Matrix.map (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1)
      (toComplex k)) = 2⁻¹
    rw [hPm]
    exact Complex.ofReal_injective (h.trans (by simp))
  have hNr : tau k (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1) = 2⁻¹ := by
    have h := vnRank_idempotent _ hNi hNs
    rw [show (halfDifference ℂ g).coeff 1 = 2⁻¹ from coeff_pair_one hg1 _ _] at h
    change vnRank (Matrix.map (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1)
      (toComplex k)) = 2⁻¹
    rw [hNm]
    exact Complex.ofReal_injective (h.trans (by simp))
  have hPc : (centerRank (Matrix.map (fun _ _ => halfSum k g : Mat (MonoidAlgebra k G) 1 1)
      (toComplex k)) : G → ℂ) g = 2⁻¹ := by
    rw [hPm, centerRank_idempotent_apply _ hPi hPs hc]
    exact coeff_pair_self hg1 _ _
  have hNc : (centerRank (Matrix.map
      (fun _ _ => halfDifference k g : Mat (MonoidAlgebra k G) 1 1) (toComplex k)) : G → ℂ) g =
        -2⁻¹ := by
    rw [hNm, centerRank_idempotent_apply _ hNi hNs hc]
    exact coeff_pair_self hg1 _ _
  refine ⟨halfSum_mul_self h2 hg2, halfDifference_mul_self h2 hg2,
    halfSum_add_halfDifference h2 g, hPr, hNr, hPc, hNc, fun he => ?_⟩
  have h := congrArg (fun v : L2 G => (v : G → ℂ) g) he
  simp only [hPc, hNc] at h
  norm_num at h

end

end P0072
