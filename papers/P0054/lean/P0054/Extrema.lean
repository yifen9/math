module

public import P0054.Uniform
public import P0054.Lines

@[expose] public section

namespace P0054

open B0165 Finset Real Filter Topology

noncomputable section

theorem cor_third_shape {Ω S₁ S₂ S₃ : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → S₁)
    (Y : Ω → S₂) (W : Ω → S₃) :
    shapeValue μ X Y W (1 / 3) (1 / 3) =
      entropy μ (fun ω => (X ω, Y ω, W ω)) + entropy μ W / 3 -
        2 / 3 * entropy μ (fun ω => (X ω, W ω)) - 2 / 3 * entropy μ (fun ω => (Y ω, W ω)) := by
  unfold shapeValue condEntropy condMutualInfo
  ring

section Special

variable {Ω S₁ S₂ : Type} [Fintype Ω] {μ : Ω → ℝ} (X : Ω → S₁) (Y : Ω → S₂)

theorem entropy_unit (hμ : IsLaw μ) : entropy μ (fun _ : Ω => ()) = 0 := by
  have h : ∀ ω, 0 < μ ω → law μ (fun _ : Ω => ()) () = 1 := fun _ _ => by
    unfold law
    simp [hμ.2]
  rw [entropy_eq_of_law_eq hμ _ 1 h, log_one, neg_zero]

theorem shapeValue_unit (hμ : IsLaw μ) (α β : ℝ) :
    shapeValue μ X Y (fun _ => ()) α β =
      α * entropy μ X + β * entropy μ Y - mutualInfo μ X Y := by
  have e1 : entropy μ (fun ω => (X ω, ())) = entropy μ X :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (Y ω, ())) = entropy μ Y :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e3 : entropy μ (fun ω => (X ω, Y ω, ())) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  simp only [shapeValue, condEntropy, condMutualInfo, mutualInfo, e1, e2, e3, entropy_unit hμ]
  ring

theorem shapeValue_snd (hμ : IsLaw μ) (α β : ℝ) :
    shapeValue μ X Y Y α β = α * condEntropy μ X Y := by
  have e1 : entropy μ (fun ω => (Y ω, Y ω)) = entropy μ Y :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (X ω, Y ω, Y ω)) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [shapeValue, condEntropy, condMutualInfo, e1, e2]
  ring

theorem shapeValue_fst (hμ : IsLaw μ) (α β : ℝ) :
    shapeValue μ X Y X α β = β * condEntropy μ Y X := by
  have e1 : entropy μ (fun ω => (X ω, X ω)) = entropy μ X :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (X ω, Y ω, X ω)) = entropy μ (fun ω => (Y ω, X ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [shapeValue, condEntropy, condMutualInfo, e1, e2]
  ring

theorem entanglement_unit (hμ : IsLaw μ) :
    condMutualInfo μ X Y (fun _ => ()) + condMutualInfo μ (fun _ => ()) X Y +
        condMutualInfo μ (fun _ => ()) Y X = mutualInfo μ X Y := by
  have e1 : entropy μ (fun ω => (X ω, ())) = entropy μ X :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e2 : entropy μ (fun ω => (Y ω, ())) = entropy μ Y :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e3 : entropy μ (fun ω => (X ω, Y ω, ())) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e4 : entropy μ (fun ω => ((), Y ω)) = entropy μ Y :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e5 : entropy μ (fun ω => ((), X ω)) = entropy μ X :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e6 : entropy μ (fun ω => ((), X ω, Y ω)) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  have e7 : entropy μ (fun ω => ((), Y ω, X ω)) = entropy μ (fun ω => (Y ω, X ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp
  simp only [condMutualInfo, mutualInfo, e1, e2, e3, e4, e5, e6, e7, entropy_unit hμ]
  ring

end Special

section Extensions

variable {L R : Type} [Fintype L] [Fintype R]

def shapeValues (E : L → R → Prop) (α β : ℝ) : Set ℝ :=
  {s | ∃ (Ω S : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (W : Ω → S),
    IsLaw μ ∧ IsUniformEdge E μ X Y ∧ shapeValue μ X Y W α β = s}

def entanglementValues (E : L → R → Prop) : Set ℝ :=
  {t | ∃ (Ω S : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (W : Ω → S),
    IsLaw μ ∧ IsUniformEdge E μ X Y ∧
      condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X = t}

def extensionShape (E : L → R → Prop) (α β : ℝ) : ℝ := sSup (shapeValues E α β)

def extensionEntanglement (E : L → R → Prop) : ℝ := sInf (entanglementValues E)

variable {E : L → R → Prop} {d₁ d₂ : ℕ} {Ω S : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L}
  {Y : Ω → R}

theorem mem_shapeValues (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) (W : Ω → S) (α β : ℝ) :
    shapeValue μ X Y W α β ∈ shapeValues E α β :=
  ⟨Ω, S, inferInstance, μ, X, Y, W, hμ, hE, rfl⟩

theorem mem_entanglementValues (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) (W : Ω → S) :
    condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X ∈
      entanglementValues E :=
  ⟨Ω, S, inferInstance, μ, X, Y, W, hμ, hE, rfl⟩

omit [Fintype L] [Fintype R] in
theorem shapeValue_le_entropies (hμ : IsLaw μ) (W : Ω → S) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    shapeValue μ X Y W α β ≤ α * entropy μ X + β * entropy μ Y := by
  have h1 := mutualInfo_nonneg hμ X W
  have h2 := mutualInfo_nonneg hμ Y W
  have h3 := condMutualInfo_nonneg hμ X Y W
  unfold mutualInfo at h1 h2
  have h4 : α * (entropy μ (fun ω => (X ω, W ω)) - entropy μ W) ≤ α * entropy μ X :=
    mul_le_mul_of_nonneg_left (by linarith) hα
  have h5 : β * (entropy μ (fun ω => (Y ω, W ω)) - entropy μ W) ≤ β * entropy μ Y :=
    mul_le_mul_of_nonneg_left (by linarith) hβ
  unfold shapeValue condEntropy
  linarith

theorem bddAbove_shapeValues (hb : IsBiregular E d₁ d₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    BddAbove (shapeValues E α β) := by
  refine ⟨α * log (Fintype.card L) + β * log (Fintype.card R), ?_⟩
  rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
  have h := shapeValue_le_entropies (X := X') (Y := Y') hμ' W' hα hβ
  rwa [hE'.entropy_fst hμ' hb, hE'.entropy_snd hμ' hb] at h

theorem bddBelow_entanglementValues : BddBelow (entanglementValues E) := by
  refine ⟨0, ?_⟩
  rintro t ⟨Ω', S', _, μ', X', Y', W', hμ', -, rfl⟩
  have h1 := condMutualInfo_nonneg hμ' X' Y' W'
  have h2 := condMutualInfo_nonneg hμ' W' X' Y'
  have h3 := condMutualInfo_nonneg hμ' W' Y' X'
  linarith

theorem le_extensionShape (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (W : Ω → S) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shapeValue μ X Y W α β ≤ extensionShape E α β :=
  le_csSup (bddAbove_shapeValues hb hα hβ) (mem_shapeValues hμ hE W α β)

theorem extensionEntanglement_le (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) (W : Ω → S) :
    extensionEntanglement E ≤
      condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X :=
  csInf_le bddBelow_entanglementValues (mem_entanglementValues hμ hE W)

theorem two_log_singularValue (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    2 * entropy μ (fun ω => (X ω, Y ω)) - entropy μ X - entropy μ Y =
      2 * log (singularValue E 0) := by
  obtain ⟨hm, hn, hd1, hd2, -⟩ := hE.pos_facts hb hμ
  have : Nonempty L := Fintype.card_pos_iff.1 (by exact_mod_cast hm)
  have hsq := singularValue_zero_sq hb
  rw [hE.entropy_pair hμ, hE.entropy_fst hμ hb, hE.entropy_snd hμ hb]
  have e1 : log (edgeCount E : ℝ) = log (Fintype.card L) + log d₁ := by
    rw [edgeCount_of_isBiregular hb, log_mul hm.ne' hd1.ne']
  have e2 : log (edgeCount E : ℝ) = log (Fintype.card R) + log d₂ := by
    rw [edgeCount_of_isBiregular' hb, log_mul hn.ne' hd2.ne']
  have e3 : 2 * log (singularValue E 0) = log d₁ + log d₂ := by
    rw [← log_mul hd1.ne' hd2.ne', ← hsq, log_pow]
    push_cast
    ring
  linarith

theorem entanglement_eq_shape (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (W : Ω → S) :
    condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X =
      2 * log (singularValue E 0) - 3 * shapeValue μ X Y W (1 / 3) (1 / 3) := by
  rw [entanglement_eq hμ W, cor_third_shape, ← two_log_singularValue hb hμ hE]
  ring

theorem mutualInfo_eq_of_uniform (hb : IsBiregular E d₁ d₂) {Ω' : Type} [Fintype Ω']
    {μ' : Ω' → ℝ} {X' : Ω' → L} {Y' : Ω' → R} (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    (hμ' : IsLaw μ') (hE' : IsUniformEdge E μ' X' Y') :
    mutualInfo μ' X' Y' = mutualInfo μ X Y := by
  rw [(cor_uniform_entropies hb hμ hE).2.2, (cor_uniform_entropies hb hμ' hE').2.2]

theorem cor_extension_shape_ge (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    minimalShape μ X Y α β ≤ extensionShape E α β := by
  have h1 := le_extensionShape hb hμ hE (fun _ => ()) hα hβ
  have h2 := le_extensionShape hb hμ hE Y hα hβ
  have h3 := le_extensionShape hb hμ hE X hα hβ
  rw [shapeValue_unit X Y hμ] at h1
  rw [shapeValue_snd X Y hμ] at h2
  rw [shapeValue_fst X Y hμ] at h3
  exact max_le h1 (max_le h2 h3)

theorem cor_extension_shape_third (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    extensionShape E (1 / 3) (1 / 3) ≤ log (shapeBound E d₂) := by
  refine csSup_le ⟨_, mem_shapeValues hμ hE (fun _ => ()) _ _⟩ ?_
  rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
  rw [cor_third_shape]
  exact third_shape_le hb hμ' (fun _ hω => hE'.edge hμ'.1 hω) W'

theorem cor_extension_entanglement_eq (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    extensionEntanglement E =
      2 * log (singularValue E 0) - 3 * extensionShape E (1 / 3) (1 / 3) := by
  have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  refine le_antisymm ?_ ?_
  · have : extensionShape E (1 / 3) (1 / 3) ≤
        (2 * log (singularValue E 0) - extensionEntanglement E) / 3 := by
      refine csSup_le ⟨_, mem_shapeValues hμ hE (fun _ => ()) _ _⟩ ?_
      rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
      have h := extensionEntanglement_le hμ' hE' W'
      rw [entanglement_eq_shape hb hμ' hE' W'] at h
      linarith
    linarith
  · refine le_csInf ⟨_, mem_entanglementValues hμ hE (fun _ => ())⟩ ?_
    rintro t ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
    rw [entanglement_eq_shape hb hμ' hE' W']
    have := le_extensionShape hb hμ' hE' W' h3 h3
    linarith

theorem cor_extension_entanglement_bounds (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) :
    -3 * log (exp (-mutualInfo μ X Y / 3) +
        (singularValue E 1 / singularValue E 0) ^ (2 / 3 : ℝ)) ≤ extensionEntanglement E ∧
    (0 < singularValue E 1 →
      min (mutualInfo μ X Y) (2 * log (singularValue E 0 / singularValue E 1)) - 3 * log 2 ≤
        extensionEntanglement E) := by
  refine ⟨?_, fun h1 => ?_⟩
  · refine le_csInf ⟨_, mem_entanglementValues hμ hE (fun _ => ())⟩ ?_
    rintro t ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
    rw [← mutualInfo_eq_of_uniform hb hμ hE hμ' hE']
    exact (R0411 E d₁ d₂ hb μ' X' Y' W' hμ' hE').1
  · refine le_csInf ⟨_, mem_entanglementValues hμ hE (fun _ => ())⟩ ?_
    rintro t ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
    rw [← mutualInfo_eq_of_uniform hb hμ hE hμ' hE']
    exact (R0411 E d₁ d₂ hb μ' X' Y' W' hμ' hE').2 h1

theorem cor_extension_entanglement_zero (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (h0 : singularValue E 1 = 0) :
    mutualInfo μ X Y = 0 ∧ extensionEntanglement E = 0 := by
  obtain ⟨-, -, hd1, -, -⟩ := hE.pos_facts hb hμ
  have hlow := cor_spectral_lower hb hμ hE
  rw [h0] at hlow
  have hM : (0 : ℝ) < max (d₁ : ℝ) d₂ := lt_of_lt_of_le hd1 (le_max_left _ _)
  have hc : 1 - exp (-mutualInfo μ X Y) ≤ 0 := by
    by_contra hc
    have := mul_pos (lt_of_not_ge hc) hM
    linarith
  have hI0 := mutualInfo_nonneg hμ X Y
  have hI : mutualInfo μ X Y = 0 := by
    by_contra hne
    have hpos : 0 < mutualInfo μ X Y := lt_of_le_of_ne hI0 (Ne.symm hne)
    have : exp (-mutualInfo μ X Y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  refine ⟨hI, le_antisymm ?_ ?_⟩
  · have h := extensionEntanglement_le hμ hE (fun _ => ())
    rw [entanglement_unit X Y hμ, hI] at h
    exact h
  · refine le_csInf ⟨_, mem_entanglementValues hμ hE (fun _ => ())⟩ ?_
    rintro t ⟨Ω', S', _, μ', X', Y', W', hμ', -, rfl⟩
    have h1 := condMutualInfo_nonneg hμ' X' Y' W'
    have h2 := condMutualInfo_nonneg hμ' W' X' Y'
    have h3 := condMutualInfo_nonneg hμ' W' Y' X'
    linarith

omit [Fintype L] [Fintype R] in
theorem lower_triangle_identity (hμ : IsLaw μ) (W : Ω → S) (α β : ℝ) :
    α * condEntropy μ X Y + β * condEntropy μ Y X - shapeValue μ X Y W α β =
      α * condMutualInfo μ W X Y + β * condMutualInfo μ W Y X +
        (1 - α - β) * condMutualInfo μ X Y W := by
  unfold shapeValue condEntropy condMutualInfo
  rw [entropy_pair_comm hμ.1 W Y, entropy_pair_comm hμ.1 W X, entropy_pair_comm hμ.1 Y X,
    entropy_triple_rotate hμ.1 X Y W, entropy_triple_swap hμ.1 X Y W]
  ring

omit [Fintype L] [Fintype R] in
theorem upper_triangle_identity (hμ : IsLaw μ) (W : Ω → S) (α β : ℝ) :
    α * entropy μ X + β * entropy μ Y - mutualInfo μ X Y - shapeValue μ X Y W α β =
      (1 - β) * condMutualInfo μ W X Y + (1 - α) * condMutualInfo μ W Y X +
        (α + β - 1) * mutualInfo μ W (fun ω => (X ω, Y ω)) := by
  unfold shapeValue condEntropy condMutualInfo mutualInfo
  rw [entropy_pair_comm hμ.1 W Y, entropy_pair_comm hμ.1 W X, entropy_pair_comm hμ.1 Y X,
    entropy_triple_rotate hμ.1 X Y W, entropy_triple_swap hμ.1 X Y W]
  ring

theorem cor_extension_shape_lower (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) :
    extensionShape E α β ≤ α * condEntropy μ X Y + β * condEntropy μ Y X := by
  refine csSup_le ⟨_, mem_shapeValues hμ hE (fun _ => ()) _ _⟩ ?_
  rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
  have h := lower_triangle_identity (X := X') (Y := Y') hμ' W' α β
  have h1 := mul_nonneg hα (condMutualInfo_nonneg hμ' W' X' Y')
  have h2 := mul_nonneg hβ (condMutualInfo_nonneg hμ' W' Y' X')
  have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - α - β) (condMutualInfo_nonneg hμ' X' Y' W')
  have e := cor_uniform_entropies hb hμ hE
  have e' := cor_uniform_entropies hb hμ' hE'
  rw [e.1, e.2.1]
  rw [e'.1, e'.2.1] at h
  linarith

theorem cor_extension_shape_upper (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) {α β : ℝ} (hα : α ≤ 1) (hβ : β ≤ 1) (hαβ : 1 ≤ α + β) :
    extensionShape E α β = α * entropy μ X + β * entropy μ Y - mutualInfo μ X Y := by
  have hα0 : 0 ≤ α := by linarith
  have hβ0 : 0 ≤ β := by linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, mem_shapeValues hμ hE (fun _ => ()) _ _⟩ ?_
    rintro s ⟨Ω', S', _, μ', X', Y', W', hμ', hE', rfl⟩
    have h := upper_triangle_identity (X := X') (Y := Y') hμ' W' α β
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) (condMutualInfo_nonneg hμ' W' X' Y')
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - α) (condMutualInfo_nonneg hμ' W' Y' X')
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ α + β - 1)
      (mutualInfo_nonneg hμ' W' (fun ω => (X' ω, Y' ω)))
    rw [hE'.entropy_fst hμ' hb, hE'.entropy_snd hμ' hb,
      mutualInfo_eq_of_uniform hb hμ hE hμ' hE'] at h
    rw [hE.entropy_fst hμ hb, hE.entropy_snd hμ hb]
    linarith
  · have h := le_extensionShape hb hμ hE (fun _ => ()) hα0 hβ0
    rwa [shapeValue_unit X Y hμ] at h

theorem cor_entanglement_log (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hE : IsUniformEdge E μ X Y) (hN : 3 ≤ edgeCount E) (hI : 0 < mutualInfo μ X Y) :
    (∀ W : Ω → S,
      min (mutualInfo μ X Y) (2 * log (singularValue E 0 / singularValue E 1)) -
          3 * log 2 / log (log 3) * log (entropy μ (fun ω => (X ω, Y ω))) ≤
        condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X) ∧
    min (mutualInfo μ X Y) (2 * log (singularValue E 0 / singularValue E 1)) -
        3 * log 2 / log (log 3) * log (entropy μ (fun ω => (X ω, Y ω))) ≤
      extensionEntanglement E := by
  have hs := (cor_unclipped hb hμ hE (fun _ => ()) (fun _ => ()) hI).1
  have h3 : (1 : ℝ) < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := exp_one_lt_d9
    linarith
  have hll : 0 < log (log 3) := log_pos h3
  have hN3 : (3 : ℝ) ≤ edgeCount E := by exact_mod_cast hN
  have hH : log (log 3) ≤ log (entropy μ (fun ω => (X ω, Y ω))) := by
    rw [hE.entropy_pair hμ]
    exact log_le_log (by linarith) (log_le_log (by norm_num) hN3)
  have hk : 3 * log 2 ≤ 3 * log 2 / log (log 3) * log (entropy μ (fun ω => (X ω, Y ω))) := by
    have hl2 : 0 ≤ 3 * log 2 / log (log 3) := div_nonneg (by positivity) hll.le
    calc 3 * log 2 = 3 * log 2 / log (log 3) * log (log 3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hl2
  refine ⟨fun W => ?_, ?_⟩
  · have := (R0411 E d₁ d₂ hb μ X Y W hμ hE).2 hs
    linarith
  · have := (cor_extension_entanglement_bounds hb hμ hE).2 hs
    linarith

end Extensions

theorem cor_line_region_extension {α β : ℝ} (hc : 0 < min (1 - α - 2 * β) (min β (α - β)))
    (C D : ℝ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : CharP K 2),
      4 ≤ Fintype.card K ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → K × K) (Y : Ω → LineHyperplane K),
        IsLaw μ ∧ IsUniformEdge lineIncidence μ X Y ∧
          minimalShape μ X Y α β + C * log (entropy μ (fun ω => (X ω, Y ω))) + D <
            extensionShape (lineIncidence (K := K)) α β := by
  have hβ : 0 < β := hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα : 0 < α - β := hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K, _, _, _, _, hQ, Ω, _, μ, X, Y, hμ, hE, h⟩ := cor_line_region hc C D
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hQ, Ω, inferInstance,
    μ, X, Y, hμ, hE, lt_of_lt_of_le h ?_⟩
  exact le_extensionShape isBiregular_lineIncidence hμ hE _ (by linarith) hβ.le

theorem cor_line_liminf {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
      Fintype.card K = 2 ^ r → ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → K × K)
        (Y : Ω → LineHyperplane K), IsLaw μ → IsUniformEdge lineIncidence μ X Y →
          1 / 20 - ε < (extensionShape (lineIncidence (K := K)) (2 / 5) (1 / 5) -
            minimalShape μ X Y (2 / 5) (1 / 5)) / entropy μ (fun ω => (X ω, Y ω)) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 tendsto_line_ratio ε hε
  refine ⟨max N 2, fun r hr K _ _ _ _ hcard Ω _ μ X Y hμ hE => ?_⟩
  have hr2 : 2 ≤ r := le_of_max_le_right hr
  have hQ : 4 ≤ Fintype.card K := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hr2
  have hd := hN r (le_of_max_le_left hr)
  rw [Real.dist_eq, abs_lt] at hd
  have hratio := cor_line_ratio hQ hμ hE
  have hq : (Fintype.card K : ℝ) = 2 ^ r := by
    rw [hcard]
    push_cast
    ring
  rw [hq] at hratio
  obtain ⟨-, hH, -⟩ := lineIncidence_shape hQ hμ hE
  have hq4 : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
  have hHpos : 0 < entropy μ (fun ω => (X ω, Y ω)) := by
    rw [hH]
    refine log_pos ?_
    have h16 : (16 : ℝ) ≤ (Fintype.card K : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hle := le_extensionShape isBiregular_lineIncidence hμ hE (fun ω => (Y ω).1)
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hmono : (shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) -
        minimalShape μ X Y (2 / 5) (1 / 5)) / entropy μ (fun ω => (X ω, Y ω)) ≤
      (extensionShape (lineIncidence (K := K)) (2 / 5) (1 / 5) -
        minimalShape μ X Y (2 / 5) (1 / 5)) / entropy μ (fun ω => (X ω, Y ω)) :=
    div_le_div_of_nonneg_right (by linarith) hHpos.le
  rw [hratio] at hmono
  linarith

end

end P0054
