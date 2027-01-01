module

public import P0067.Algebras
public import B0187.Rank.Ultraproduct
public import B0187.Rank.Kronecker

@[expose] public section

namespace P0067

open B0187 B0187.Statements Filter Topology Matrix
open scoped Kronecker

universe u v

section Models

variable {k : Type v} [Field k]

def IsLinearSoficData (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → MatrixSequence k n) : Prop :=
  (∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i) ∧
    (∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) ∧
    (∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i) ∧
    IsNegligible ω (fun i => θ 1 i - 1) ∧ ∀ a, a ≠ 0 → ¬ IsNegligible ω (θ a)

def IsLinearSoficModel (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → MatrixSequence k n) : Prop :=
  (∀ i, 0 < n i) ∧ IsLinearSoficData k A ω n θ

def IsNonUnitalSoficData (k : Type v) [Field k] (A : Type u) [NonUnitalRing A] [Module k A]
    (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → MatrixSequence k n) : Prop :=
  (∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i) ∧
    (∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) ∧
    (∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i) ∧
    ∀ a, a ≠ 0 → ¬ IsNegligible ω (θ a)

def IsNonUnitalSoficModel (k : Type v) [Field k] (A : Type u) [NonUnitalRing A] [Module k A]
    (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (θ : A → MatrixSequence k n) : Prop :=
  (∀ i, 0 < n i) ∧ IsNonUnitalSoficData k A ω n θ

theorem isLinearSoficAlgebra_iff (A : Type u) [Ring A] [Algebra k A] :
    IsLinearSoficAlgebra k A ↔ ∃ ω n θ, IsLinearSoficModel k A ω n θ :=
  Iff.rfl

theorem isLinearSoficNonUnital_iff (A : Type u) [NonUnitalRing A] [Module k A] :
    IsLinearSoficNonUnital k A ↔ ∃ ω n θ, IsNonUnitalSoficModel k A ω n θ :=
  Iff.rfl

theorem isNegligible_congr_eventually {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {M N : MatrixSequence k n}
    (hM : IsNegligible ω M) (h : ∀ᶠ i in ω, M i = N i) : IsNegligible ω N := by
  refine Tendsto.congr' (h.mono fun i hi => ?_) hM
  show ((M i).rank : ℝ) / n i = ((N i).rank : ℝ) / n i
  rw [hi]

theorem isNegligible_map_iff {n n' : ℕ → ℕ} {ω : Ultrafilter ℕ}
    (g : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k → Matrix (Fin (n' i)) (Fin (n' i)) k)
    (hg : ∀ᶠ i in ω, ∀ M, ((g i M).rank : ℝ) / n' i = (M.rank : ℝ) / n i)
    (X : MatrixSequence k n) : IsNegligible ω (fun i => g i (X i)) ↔ IsNegligible ω X := by
  have h : expandedRank (fun i => g i (X i)) =ᶠ[ω] expandedRank X :=
    hg.mono fun i hi => hi (X i)
  exact ⟨fun h' => Tendsto.congr' h h', fun h' => Tendsto.congr' h.symm h'⟩

theorem isNonUnitalSoficData_map {A : Type u} [NonUnitalRing A] [Module k A] {n n' : ℕ → ℕ}
    {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n} (hθ : IsNonUnitalSoficData k A ω n θ)
    (g : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k →ₙₐ[k] Matrix (Fin (n' i)) (Fin (n' i)) k)
    (hg : ∀ᶠ i in ω, ∀ M, ((g i M).rank : ℝ) / n' i = (M.rank : ℝ) / n i) :
    IsNonUnitalSoficData k A ω n' fun a i => g i (θ a i) := by
  obtain ⟨hadd, hmul, hsmul, hnz⟩ := hθ
  have e := isNegligible_map_iff (fun i => ⇑(g i)) hg
  refine ⟨fun a b => ?_, fun a b => ?_, fun c a => ?_, fun a ha h => hnz a ha ((e _).1 h)⟩
  · exact ((e _).2 (hadd a b)).congr fun _ => by simp only [map_sub]
  · exact ((e _).2 (hmul a b)).congr fun _ => by simp only [map_sub, map_mul]
  · exact ((e _).2 (hsmul c a)).congr fun _ => by
      simp only [map_sub, NonUnitalAlgHom.map_smul, MonoidHom.id_apply]

theorem isLinearSoficData_map {A : Type u} [Ring A] [Algebra k A] {n n' : ℕ → ℕ}
    {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n} (hθ : IsLinearSoficData k A ω n θ)
    (g : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k →ₙₐ[k] Matrix (Fin (n' i)) (Fin (n' i)) k)
    (h1 : ∀ᶠ i in ω, g i 1 = 1)
    (hg : ∀ᶠ i in ω, ∀ M, ((g i M).rank : ℝ) / n' i = (M.rank : ℝ) / n i) :
    IsLinearSoficData k A ω n' fun a i => g i (θ a i) := by
  obtain ⟨hadd, hmul, hsmul, hone, hnz⟩ := hθ
  obtain ⟨hadd', hmul', hsmul', hnz'⟩ :=
    isNonUnitalSoficData_map (A := A) ⟨hadd, hmul, hsmul, hnz⟩ g hg
  refine ⟨hadd', hmul', hsmul', ?_, hnz'⟩
  refine isNegligible_congr_eventually ((isNegligible_map_iff (fun i => ⇑(g i)) hg _).2 hone) ?_
  filter_upwards [h1] with _ hi
  rw [map_sub, hi]

end Models

section Maps

variable {k : Type v} [Field k]

def equivHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) : Matrix ι ι k →ₙₐ[k] Matrix κ κ k where
  toFun M := M.submatrix e e
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' M N := (submatrix_mul_equiv M N e e e).symm

theorem equivHom_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) : equivHom (k := k) e 1 = 1 :=
  submatrix_one_equiv e

theorem rank_equivHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (M : Matrix ι ι k) : (equivHom e M).rank = M.rank :=
  rank_submatrix M e e

def kroneckerHom (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) :
    Matrix ι ι k →ₙₐ[k] Matrix (ι × Fin p) (ι × Fin p) k where
  toFun M := M ⊗ₖ (1 : Matrix (Fin p) (Fin p) k)
  map_smul' c M := smul_kronecker c M 1
  map_zero' := zero_kronecker 1
  map_add' M N := add_kronecker M N 1
  map_mul' M N := by
    show (M * N) ⊗ₖ (1 : Matrix (Fin p) (Fin p) k) = M ⊗ₖ 1 * N ⊗ₖ 1
    rw [← mul_kronecker_mul, Matrix.one_mul]

def amplify (k : Type v) [Field k] (m p : ℕ) :
    Matrix (Fin m) (Fin m) k →ₙₐ[k] Matrix (Fin (m * p)) (Fin (m * p)) k :=
  (equivHom finProdFinEquiv.symm).comp (kroneckerHom (Fin m) p)

theorem amplify_one (m p : ℕ) : amplify k m p 1 = 1 := by
  show ((1 : Matrix (Fin m) (Fin m) k) ⊗ₖ (1 : Matrix (Fin p) (Fin p) k)).submatrix _ _ = 1
  rw [one_kronecker_one, submatrix_one_equiv]

theorem rank_amplify {m p : ℕ} (hp : 0 < p) (M : Matrix (Fin m) (Fin m) k) :
    ((amplify k m p M).rank : ℝ) / ((m * p : ℕ) : ℝ) = (M.rank : ℝ) / m := by
  have h : (amplify k m p M).rank = M.rank * p := by
    show ((M ⊗ₖ (1 : Matrix (Fin p) (Fin p) k)).submatrix _ _).rank = _
    rw [rank_submatrix, B0187.rank_kronecker, rank_one, Fintype.card_fin]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [h]
  push_cast
  exact mul_div_mul_right _ _ hp'

end Maps

section Transfer

variable {k : Type v} [Field k]

def positiveSize (n : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 0 < n i then n i else 1

theorem positiveSize_pos (n : ℕ → ℕ) (i : ℕ) : 0 < positiveSize n i := by
  unfold positiveSize
  split <;> omega

def positiveHom (k : Type v) [Field k] (n : ℕ → ℕ) (i : ℕ) :
    Matrix (Fin (n i)) (Fin (n i)) k →ₙₐ[k]
      Matrix (Fin (positiveSize n i)) (Fin (positiveSize n i)) k :=
  if h : 0 < n i then equivHom (finCongr (show positiveSize n i = n i from ite_eq_left h)) else 0

theorem positiveHom_of_pos {n : ℕ → ℕ} {i : ℕ} (h : 0 < n i) :
    positiveHom k n i = equivHom (finCongr (show positiveSize n i = n i from ite_eq_left h)) :=
  dite_eq_left h

theorem positiveHom_one {n : ℕ → ℕ} {i : ℕ} (h : 0 < n i) : positiveHom k n i 1 = 1 := by
  rw [positiveHom_of_pos h]
  exact equivHom_one _

theorem rank_positiveHom {n : ℕ → ℕ} {i : ℕ} (h : 0 < n i)
    (M : Matrix (Fin (n i)) (Fin (n i)) k) :
    ((positiveHom k n i M).rank : ℝ) / (positiveSize n i : ℕ) = (M.rank : ℝ) / n i := by
  rw [positiveHom_of_pos h, rank_equivHom, show positiveSize n i = n i from ite_eq_left h]

theorem isLinearSoficModel_positive {A : Type u} [Ring A] [Algebra k A] {n : ℕ → ℕ}
    {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n} (hθ : IsLinearSoficData k A ω n θ)
    (hpos : ∀ᶠ i in ω, 0 < n i) :
    IsLinearSoficModel k A ω (positiveSize n) fun a i => positiveHom k n i (θ a i) :=
  ⟨positiveSize_pos n, isLinearSoficData_map hθ (positiveHom k n)
    (hpos.mono fun _ h => positiveHom_one h) (hpos.mono fun _ h M => rank_positiveHom h M)⟩

theorem isNonUnitalSoficModel_positive {A : Type u} [NonUnitalRing A] [Module k A]
    {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n}
    (hθ : IsNonUnitalSoficData k A ω n θ) (hpos : ∀ᶠ i in ω, 0 < n i) :
    IsNonUnitalSoficModel k A ω (positiveSize n) fun a i => positiveHom k n i (θ a i) :=
  ⟨positiveSize_pos n, isNonUnitalSoficData_map hθ (positiveHom k n)
    (hpos.mono fun _ h M => rank_positiveHom h M)⟩

theorem isLinearSoficModel_amplify {A : Type u} [Ring A] [Algebra k A] {n : ℕ → ℕ}
    {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n} (hθ : IsLinearSoficModel k A ω n θ) :
    IsLinearSoficModel k A ω (fun i => n i * (i + 1))
      fun a i => amplify k (n i) (i + 1) (θ a i) :=
  ⟨fun i => Nat.mul_pos (hθ.1 i) i.succ_pos, isLinearSoficData_map hθ.2
    (fun i => amplify k (n i) (i + 1)) (Eventually.of_forall fun _ => amplify_one _ _)
    (Eventually.of_forall fun i M => rank_amplify i.succ_pos M)⟩

theorem tendsto_amplify {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) :
    Tendsto (fun i => n i * (i + 1)) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) tendsto_id
  have := hn i
  show i ≤ n i * (i + 1)
  nlinarith

end Transfer

section Quotients

variable {k : Type v} [Field k]

theorem exists_injective_of_model {A : Type u} [Ring A] [Algebra k A] {n : ℕ → ℕ}
    {ω : Ultrafilter ℕ} {θ : A → MatrixSequence k n} (hθ : IsLinearSoficModel k A ω n θ) :
    ∃ f : A →ₐ[k] RankUltraproduct k n ω, Function.Injective f := by
  obtain ⟨-, hadd, hmul, hsmul, hone, hnz⟩ := hθ
  let g := modelRingHom ω θ hadd hmul hone
  have hg (c : k) : g (algebraMap k A c) = algebraMap k (RankUltraproduct k n ω) c := by
    have hc : projection k n ω (θ (c • 1) - c • θ 1) = 0 :=
      (projection_eq_zero_iff _).mpr (hsmul c 1)
    rw [map_sub, map_smul, sub_eq_zero] at hc
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact hc.trans (congrArg (c • ·) (map_one g))
  refine ⟨{ g with commutes' := hg }, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  by_contra hne
  exact hnz a hne ((projection_eq_zero_iff (θ a)).1 ha)

theorem isLinearSoficData_of_map {A : Type u} [Ring A] [Algebra k A] {n : ℕ → ℕ}
    {ω : Ultrafilter ℕ} (f : A →ₐ[k] RankUltraproduct k n ω) (hf : Function.Injective f) :
    IsLinearSoficData k A ω n fun a => representative (f a) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun c a => ?_, ?_, fun a ha h => ha ?_⟩
  · beta_reduce
    rw [map_add f]
    exact representative_add (f a) (f b)
  · beta_reduce
    rw [map_mul f]
    exact representative_mul (f a) (f b)
  · beta_reduce
    rw [map_smul f]
    exact representative_smul c (f a)
  · beta_reduce
    rw [map_one f]
    exact representative_one
  · refine hf ?_
    rw [map_zero, ← projection_representative (f a)]
    exact (projection_eq_zero_iff _).2 h

theorem isNonUnitalSoficData_of_map {A : Type u} [NonUnitalRing A] [Module k A] {n : ℕ → ℕ}
    {ω : Ultrafilter ℕ} (f : A →ₙₐ[k] RankUltraproduct k n ω) (hf : Function.Injective f) :
    IsNonUnitalSoficData k A ω n fun a => representative (f a) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun c a => ?_, fun a ha h => ha ?_⟩
  · beta_reduce
    rw [map_add f]
    exact representative_add (f a) (f b)
  · beta_reduce
    rw [map_mul f]
    exact representative_mul (f a) (f b)
  · beta_reduce
    rw [NonUnitalAlgHom.map_smul, MonoidHom.id_apply]
    exact representative_smul c (f a)
  · refine hf ?_
    rw [map_zero, ← projection_representative (f a)]
    exact (projection_eq_zero_iff _).2 h

theorem eq_zero_of_not_eventually {n : ℕ → ℕ} {ω : Ultrafilter ℕ}
    (h : ¬ ∀ᶠ i in ω, 0 < n i) (x : RankUltraproduct k n ω) : x = 0 := by
  rw [← projection_representative x, projection_eq_zero_iff]
  have h0 : ∀ᶠ i in ω, n i = 0 := (Ultrafilter.eventually_not.2 h).mono fun _ hi => by
    revert hi
    omega
  have he : expandedRank (representative x) =ᶠ[ω] fun _ => (0 : ℝ) := h0.mono fun i hi => by
    show ((representative x i).rank : ℝ) / n i = 0
    rw [show (n i : ℝ) = 0 by exact_mod_cast hi, div_zero]
  exact Tendsto.congr' he.symm tendsto_const_nhds

end Quotients

theorem cor_cinel_quotient_unital (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (hA : HasCountableDimension k A)
    (h : ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : A →ₐ[k] RankUltraproduct k n ω),
      Tendsto n atTop atTop ∧ Function.Injective f) :
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra k D) (g : A →ₐ[k] D), Function.Injective g ∧
      IsGeneratedAsAlgebra k 2 D ∧ ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ)
        (f : D →ₐ[k] RankUltraproduct k n ω), Tendsto n atTop atTop ∧ Function.Injective f := by
  obtain ⟨ω, n, f, hn, hf⟩ := h
  by_cases hpos : ∀ᶠ i in ω, 0 < n i
  · have hs : IsLinearSoficAlgebra k A :=
      (isLinearSoficAlgebra_iff A).2
        ⟨ω, _, _, isLinearSoficModel_positive (isLinearSoficData_of_map f hf) hpos⟩
    obtain ⟨D, _, _, g, hg, hgen, hD⟩ := cor_cinel_unital k A hA hs
    obtain ⟨ω', n', θ, hθ⟩ := (isLinearSoficAlgebra_iff D).1 hD
    obtain ⟨f', hf'⟩ := exists_injective_of_model (isLinearSoficModel_amplify hθ)
    exact ⟨D, inferInstance, inferInstance, g, hg, hgen, ω', _, f', tendsto_amplify hθ.1, hf'⟩
  · have hz : ∀ a, f a = 0 := fun a => eq_zero_of_not_eventually hpos (f a)
    have : Subsingleton A := ⟨fun a b => hf ((hz a).trans (hz b).symm)⟩
    exact ⟨A, inferInstance, inferInstance, AlgHom.id k A, fun _ _ h => h,
      ⟨fun _ => 0, eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩,
      ω, n, f, hn, hf⟩

theorem cor_cinel_quotient_nonunital (k : Type v) [Field k] (A : Type u) [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (hA : HasCountableDimension k A)
    (h : ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : A →ₙₐ[k] RankUltraproduct k n ω),
      Tendsto n atTop atTop ∧ Function.Injective f) :
    ∃ (D : Type (max u v)) (_ : Ring D) (_ : Algebra k D) (g : A →ₙₐ[k] D),
      Function.Injective g ∧ IsGeneratedAsAlgebra k 2 D ∧ ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ)
        (f : D →ₐ[k] RankUltraproduct k n ω), Tendsto n atTop atTop ∧ Function.Injective f := by
  obtain ⟨ω, n, f, -, hf⟩ := h
  have hs : IsLinearSoficNonUnital k A := by
    by_cases hpos : ∀ᶠ i in ω, 0 < n i
    · exact (isLinearSoficNonUnital_iff A).2
        ⟨ω, _, _, isNonUnitalSoficModel_positive (isNonUnitalSoficData_of_map f hf) hpos⟩
    · have hz : ∀ a : A, a = 0 := fun a =>
        hf ((eq_zero_of_not_eventually hpos (f a)).trans (map_zero f).symm)
      refine (isLinearSoficNonUnital_iff A).2 ⟨ω, fun _ => 1, fun _ _ => 0, fun _ => Nat.one_pos,
        fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun a ha => absurd (hz a) ha⟩ <;>
      exact isNegligible_zero.congr fun _ => by simp
  obtain ⟨D, _, _, g, hg, hgen, hD⟩ := cor_cinel_nonunital k A hA hs
  obtain ⟨ω', n', θ, hθ⟩ := (isLinearSoficAlgebra_iff D).1 hD
  obtain ⟨f', hf'⟩ := exists_injective_of_model (isLinearSoficModel_amplify hθ)
  exact ⟨D, inferInstance, inferInstance, g, hg, hgen, ω', _, f', tendsto_amplify hθ.1, hf'⟩

end P0067
