module

public import P0067Sharp.Theorems

@[expose] public section

namespace P0067Sharp

noncomputable section

open B0191 B0202.Statements Filter Topology

theorem hasImprovement_congr {ι ι' : Type} [Fintype ι] [Fintype ι'] {d : ℕ}
    {u : ι → UnitaryMatrix d} {v : ι' → UnitaryMatrix d} {κ α ε C : ℝ}
    (h : ∀ x, Spectral.commutatorEnergy (fun j => (u j).val) x =
      Spectral.commutatorEnergy (fun j => (v j).val) x)
    (hu : HasImprovement u κ α ε C) : HasImprovement v κ α ε C := by
  obtain ⟨r, hr, hr', hb, hh⟩ := hu
  refine ⟨r, hr, hr', hb, fun p hp hp' hrp => ?_⟩
  obtain ⟨f, hf, hf', h₁, h₂, h₃⟩ := hh p hp hp' hrp
  exact ⟨f, hf, hf', h₁, h₂.trans_eq (congrArg (fun t => C * t) (h p)),
    (h f).symm.trans_le h₃⟩

theorem uniformImprovement_of_hasImprovement {G : Type} {d : ℕ} (S : Finset G)
    (U : G → UnitaryMatrix d) {κ α ε η : ℝ}
    (h : HasImprovement (fun s : S => U s) κ α ε (2 + η)) :
    HasUniformImprovement S U κ α ε η := by
  obtain ⟨r, hr, hr', hb, hh⟩ := h
  refine ⟨r, hr, hr', hb, fun p hp hp' hrp => ?_⟩
  obtain ⟨f, hf, hf', h₁, h₂, h₃⟩ := hh p hp hp' hrp
  have e := fun x => B0191.commutatorEnergy_eq S U x
  have h₀ := B0191.commutatorEnergy_nonneg S U p
  refine ⟨f, hf, hf', h₁, ?_, (e f).trans_le h₃⟩
  have h₂' : κ * ‖matrixVector (f - p)‖ ^ 2 ≤
      (2 + η) * Spectral.commutatorEnergy (fun g : S => (U g).val) p := h₂
  rw [e p] at h₀ ⊢
  nlinarith

theorem cor_uniformImprovement {G : Type} [Group G] (S : Finset G) (hs : 1 ∈ S)
    (Q : SoficGroups.KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S) {α ε η : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F,
        ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
      HasUniformImprovement S U (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε η := by
  obtain ⟨F, δ, hδ, hF⟩ := thm_kazhdanImprovement G S ⟨1, hs⟩ Q hq α ε η hα hε hη
  exact ⟨F, δ, hδ, fun d hd U hU ht =>
    uniformImprovement_of_hasImprovement S U (hF d hd U hU ht)⟩

theorem cor_restrictedImprovement {G : Type} [Group G] (S : Finset G) (hs : 1 ∈ S)
    (Q : SoficGroups.KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F,
        ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
      HasProjectionImprovement S U (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε := by
  obtain ⟨F, δ, hδ, hF⟩ := cor_uniformImprovement S hs Q hq hα hε (by norm_num : (0 : ℝ) < 9)
  have hk := Q.positive
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  have hκ : 0 < Q.kazhdanConstant ^ 2 / (4 * S.card) := by positivity
  exact ⟨F, δ, hδ, fun d hd U hU ht => (hF d hd U hU ht).restrict hκ⟩

theorem cor_commonTest {G : Type} [Group G] (S : Finset G) (hs : 1 ∈ S)
    (Q : SoficGroups.KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)
    (W : ∀ d : ℕ, (G → UnitaryMatrix d) → Prop) {α ε η : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η)
    (hW : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F,
        ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) → W d U) :
    ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
      ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F,
        ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
      HasImprovement (fun s : S => U s) (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε (2 + η) ∧
        W d U := by
  classical
  obtain ⟨F₀, δ₀, hδ₀, h₀⟩ := hW
  obtain ⟨F₁, δ₁, hδ₁, h₁⟩ := thm_kazhdanImprovement G S ⟨1, hs⟩ Q hq α ε η hα hε hη
  refine ⟨F₀ ∪ F₁, min δ₀ δ₁, lt_min hδ₀ hδ₁, fun d hd U hU ht => ⟨?_, ?_⟩⟩
  · exact h₁ d hd U hU fun g hg k hk =>
      (ht g (Finset.mem_union_right _ hg) k (Finset.mem_union_right _ hk)).trans
        (min_le_right _ _)
  · exact h₀ d hd U hU fun g hg k hk =>
      (ht g (Finset.mem_union_left _ hg) k (Finset.mem_union_left _ hk)).trans
        (min_le_left _ _)

theorem cor_representationImprovement {G : Type} [Group G] {S : Finset G} {κ : ℝ}
    (hS : IsGapPair S κ) {d : ℕ} (hd : 0 < d) (U : G →* UnitaryMatrix d) {p : ComplexMatrix d}
    (hp : star p = p) (hp' : p * p = p) :
    ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧ (∀ g, (U g).val * f = f * (U g).val) ∧
      |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 ∧
      ‖matrixVector (f - p)‖ ^ 2 ≤
        2 * Spectral.commutatorEnergy (fun s : S => (U s).val) p / κ := by
  obtain ⟨f, hf, hf', hc, h₁, h₂⟩ := thm_representationImprovement G S κ hS d hd U p hp hp'
  refine ⟨f, hf, hf', hc, h₁, ?_⟩
  rw [le_div_iff₀ hS.2.1, mul_comm _ κ]
  exact h₂

theorem homomorphism_test {G : Type} [Group G] {d : ℕ} (U : G →* UnitaryMatrix d)
    (F : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ g ∈ F, ∀ h ∈ F, ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ := by
  intro g _ h _
  have e : (U (g * h)).val = (U g).val * (U h).val := congrArg Subtype.val (map_mul U g h)
  rw [e, sub_self, B0202.matrixVector_zero, norm_zero, zero_pow two_ne_zero]
  exact hδ.le

theorem cor_sharpCoefficient (c : ℝ) :
    ((∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
      ∀ α ε : ℝ, 0 < α → 0 < ε →
        ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
          ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
          (∀ g ∈ F, ∀ h ∈ F,
            ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
          HasImprovement (fun s : S => U s) κ α ε c) → 2 ≤ c) ∧
    ((∀ (G : Type) [Group G] (S : Finset G), S.Nonempty →
      ∀ Q : SoficGroups.KazhdanPair.{0,0} G, Q.generators ⊆ S →
      ∀ α ε : ℝ, 0 < α → 0 < ε →
        ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
          ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
          (∀ g ∈ F, ∀ h ∈ F,
            ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
          HasImprovement (fun s : S => U s) (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε c) →
      2 ≤ c) := by
  obtain ⟨Q, U, -, hK, -, hrest⟩ := thm_optimalConstant
  obtain ⟨hgap, -, -, -, -, -, -, -, -, hlast⟩ := hrest
  refine ⟨fun hC => hlast (1 / 4) c (by norm_num) fun α hα => ?_,
    fun hC => hlast (1 / 4) c (by norm_num) fun α hα => ?_⟩
  · obtain ⟨F, δ, hδ, hF⟩ :=
      hC (Multiplicative (ZMod 2)) Finset.univ (1 / 2) hgap α (1 / 4) hα (by norm_num)
    exact hF 2 two_pos U (map_one U) (homomorphism_test U F hδ)
  · obtain ⟨F, δ, hδ, hF⟩ := hC (Multiplicative (ZMod 2)) Finset.univ Finset.univ_nonempty Q
      (Finset.subset_univ _) α (1 / 4) hα (by norm_num)
    have hκ : Q.kazhdanConstant ^ 2 /
        (4 * ((Finset.univ : Finset (Multiplicative (ZMod 2))).card : ℝ)) = 1 / 2 := by
      rw [hK, Finset.card_univ, show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl]
      norm_num
    have h := hF 2 two_pos U (map_one U) (homomorphism_test U F hδ)
    rwa [hκ] at h

def diagPart (X : ComplexMatrix 2) : ComplexMatrix 2 := !![X 0 0, 0; 0, X 1 1]

def signTuple : Fin 2 → UnitaryMatrix 2 := ![1, B0202.signMatrix]

theorem sign_comm_diagPart (X : ComplexMatrix 2) :
    !![(1 : ℂ), 0; 0, -1] * diagPart X - diagPart X * !![(1 : ℂ), 0; 0, -1] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagPart]

theorem signTuple_comm (j : Fin 2) (X : ComplexMatrix 2) :
    (signTuple j).val * diagPart X - diagPart X * (signTuple j).val = 0 := by
  fin_cases j
  · simp [signTuple]
  · exact sign_comm_diagPart X

theorem dist_diagPart (X : ComplexMatrix 2) :
    ‖matrixVector (X - diagPart X)‖ ^ 2 =
      (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)) / 2 := by
  rw [matrixVector_sq_eq]
  simp [Spectral.hilbertSchmidtSq, diagPart, Fin.sum_univ_two]

theorem norm_diagPart_le {X : ComplexMatrix 2} (hX : Spectral.IsContraction X) :
    ‖matrixVector (diagPart X)‖ ≤ 1 := by
  have h1 := B0202.matrixVector_sq_le_one_of_isContraction two_pos hX
  have h2 : ‖matrixVector (diagPart X)‖ ^ 2 ≤ ‖matrixVector X‖ ^ 2 := by
    rw [matrixVector_sq_eq, matrixVector_sq_eq]
    simp [Spectral.hilbertSchmidtSq, diagPart, Fin.sum_univ_two]
    nlinarith [Complex.normSq_nonneg (X 0 1), Complex.normSq_nonneg (X 1 0)]
  nlinarith [norm_nonneg (matrixVector (diagPart X)), norm_nonneg (matrixVector X)]

theorem tupleEnergy (X : ComplexMatrix 2) :
    Spectral.commutatorEnergy (fun j => (signTuple j).val) X =
      (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)) / 4 := by
  unfold Spectral.commutatorEnergy
  rw [Fin.sum_univ_two]
  simp only [Fintype.card_fin]
  change (Spectral.hilbertSchmidtSq (1 * X - X * 1) + Spectral.hilbertSchmidtSq
    (!![(1 : ℂ), 0; 0, -1] * X - X * !![(1 : ℂ), 0; 0, -1])) / (4 * 2 * 2) = _
  simp only [Spectral.hilbertSchmidtSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
    one_mul, mul_one, sub_self]
  simp
  ring_nf
  simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofNat]
  ring

theorem cor_tupleCoefficient (c : ℝ)
    (hC : ∀ (ω : Ultrafilter ℕ) (h : ℕ), 0 < h → ∀ (d : ℕ → ℕ), (∀ n, 0 < d n) →
      ∀ (u : ∀ n, Fin h → UnitaryMatrix (d n)) (κ : ℝ), 0 < κ →
      (∀ X : ∀ n, ComplexMatrix (d n), (∀ n, Spectral.IsContraction (X n)) → ∀ ζ : ℝ, 0 < ζ →
        ∃ C : ∀ n, ComplexMatrix (d n), (∃ B : ℝ, ∀ n, ‖matrixVector (C n)‖ ≤ B) ∧
          (∀ j, Tendsto (fun n => ‖matrixVector ((u n j).val * C n - C n * (u n j).val)‖)
            (ω : Filter ℕ) (𝓝 0)) ∧
          ∀ᶠ n in (ω : Filter ℕ), ‖matrixVector (X n - C n)‖ ^ 2 ≤
            κ⁻¹ * Spectral.commutatorEnergy (fun j => (u n j).val) (X n) + ζ) →
      ∀ α ε : ℝ, 0 < α → 0 < ε →
        ∀ᶠ n in (ω : Filter ℕ), HasImprovement (u n) κ α ε c) :
    2 ≤ c := by
  obtain ⟨_, U, -, -, hU, hrest⟩ := thm_optimalConstant
  obtain ⟨-, -, -, -, -, -, -, -, -, hlast⟩ := hrest
  have hUs : ∀ g, U g = B0202.signRepresentation g := by
    intro g
    rcases B0202.cyclicTwo_cases g with rfl | rfl
    · rw [map_one, map_one]
    · rw [B0202.signRepresentation_generator]
      exact Subtype.ext hU
  have hE : ∀ X : ComplexMatrix 2, Spectral.commutatorEnergy (fun j => (signTuple j).val) X =
      Spectral.commutatorEnergy
        (fun s : (Finset.univ : Finset (Multiplicative (ZMod 2))) => (U s).val) X := by
    intro X
    have h1 : (fun s : (Finset.univ : Finset (Multiplicative (ZMod 2))) => (U s).val) =
        fun s : (Finset.univ : Finset (Multiplicative (ZMod 2))) =>
          (B0202.signRepresentation s).val := funext fun s => by rw [hUs]
    rw [h1, tupleEnergy, B0202.commutatorEnergy_sign]
  have hH : ∀ X : ℕ → ComplexMatrix 2, (∀ n, Spectral.IsContraction (X n)) →
      ∀ ζ : ℝ, 0 < ζ →
      ∃ C : ℕ → ComplexMatrix 2, (∃ B : ℝ, ∀ n, ‖matrixVector (C n)‖ ≤ B) ∧
        (∀ j, Tendsto (fun n =>
          ‖matrixVector ((signTuple j).val * C n - C n * (signTuple j).val)‖)
            (hyperfilter ℕ : Filter ℕ) (𝓝 0)) ∧
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖matrixVector (X n - C n)‖ ^ 2 ≤
          (1 / 2 : ℝ)⁻¹ * Spectral.commutatorEnergy (fun j => (signTuple j).val) (X n) + ζ := by
    intro X hX ζ hζ
    refine ⟨fun n => diagPart (X n), ⟨1, fun n => norm_diagPart_le (hX n)⟩,
      fun j => ?_, Eventually.of_forall fun n => ?_⟩
    · simp only [signTuple_comm, B0202.matrixVector_zero, norm_zero]
      exact tendsto_const_nhds
    · have h1 := dist_diagPart (X n)
      have h2 := tupleEnergy (X n)
      have h3 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rw [h3]
      linarith
  have key := hC (hyperfilter ℕ) 2 two_pos (fun _ => 2) (fun _ => two_pos) (fun _ => signTuple)
    (1 / 2) (by norm_num) hH
  refine hlast (1 / 4) c (by norm_num) fun α hα => ?_
  obtain ⟨_, hn⟩ := (key α (1 / 4) hα (by norm_num)).exists
  exact hasImprovement_congr hE hn

end

end P0067Sharp
