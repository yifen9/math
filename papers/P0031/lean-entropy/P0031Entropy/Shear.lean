module

public import P0031Entropy.Theorems

@[expose] public section

namespace P0031

open Finset Real B0139 B0139.Statements

def shearMap (x : Fin 2 → Fin 2) : Fin 2 → Fin 2 := ![x 0 + x 1, x 1]

noncomputable def shearCoupling (ω : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) : ℝ :=
  if ω.2 = shearMap ω.1 then 1 / 4 else 0

theorem shearMap_shearMap (x : Fin 2 → Fin 2) : shearMap (shearMap x) = x := by
  have key : ∀ a b : Fin 2, a + b + b = a := by decide
  funext i
  fin_cases i
  · exact key (x 0) (x 1)
  · rfl

theorem eq_shearMap_iff (x y : Fin 2 → Fin 2) : y = shearMap x ↔ x = shearMap y := by
  constructor
  · rintro rfl
    exact (shearMap_shearMap x).symm
  · rintro rfl
    exact (shearMap_shearMap y).symm

theorem isUniformCoupling_shearCoupling : IsUniformCoupling 2 2 shearCoupling := by
  refine ⟨fun ω => ?_, fun x => ?_, fun y => ?_⟩
  · unfold shearCoupling
    split_ifs <;> norm_num
  · rw [sum_congr rfl fun y _ => (show shearCoupling (x, y) =
      if y = shearMap x then 1 / 4 else 0 from rfl), sum_ite_eq']
    norm_num
  · rw [sum_congr rfl fun x _ => (show shearCoupling (x, y) =
      if x = shearMap y then 1 / 4 else 0 from if_congr (eq_shearMap_iff x y) rfl rfl),
      sum_ite_eq']
    norm_num

theorem law_shear (b : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    law (uniformLaw 2) (fun x => (x, shearMap x)) b = shearCoupling b := by
  unfold law uniformLaw shearCoupling
  split_ifs with h
  · have e : (univ.filter fun x : Fin 2 → Fin 2 => (x, shearMap x) = b) = {b.1} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro rfl
        rfl
      · rintro rfl
        exact Prod.ext rfl h.symm
    rw [e, sum_singleton]
    norm_num
  · rw [filter_false_of_mem fun x _ hx => h (by rw [← hx]), sum_empty]

theorem entropyNats_shear {γ : Type} [Fintype γ] [DecidableEq γ]
    (φ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → γ) :
    entropyNats shearCoupling φ = entropyNats (uniformLaw 2) (fun x => φ (x, shearMap x)) :=
  (entropyNats_comp_eq (uniformLaw 2) (fun x => (x, shearMap x)) shearCoupling law_shear φ).symm

theorem entropyNats_uniform_id :
    entropyNats (uniformLaw 2) (id : (Fin 2 → Fin 2) → Fin 2 → Fin 2) = 2 * log 2 := by
  rw [entropyNats_uniformLaw]
  norm_num

theorem entropyNats_uniform_injective {β : Type} [Fintype β] [DecidableEq β]
    {φ : (Fin 2 → Fin 2) → β} (hφ : Function.Injective φ) :
    entropyNats (uniformLaw 2) φ = 2 * log 2 :=
  (entropyNats_congr (uniformLaw 2) (g := id) fun _ _ => hφ.eq_iff).trans entropyNats_uniform_id

theorem entropyNats_uniform_bits :
    entropyNats (uniformLaw 2) (fun x : Fin 2 → Fin 2 => x 0) = log 2 ∧
      entropyNats (uniformLaw 2) (fun x : Fin 2 → Fin 2 => x 1) = log 2 := by
  have hU := isLaw_uniformLaw 2
  have hpair : entropyNats (uniformLaw 2) (fun x : Fin 2 → Fin 2 => (x 0, x 1)) = 2 * log 2 :=
    entropyNats_uniform_injective fun x x' h => by
      obtain ⟨h0, h1⟩ := Prod.mk.inj h
      funext i
      fin_cases i
      · exact h0
      · exact h1
  have hle := entropyNats_pair_le hU (fun x : Fin 2 → Fin 2 => x 0) (fun x => x 1)
  have h0 := entropyNats_le_log_card hU (fun x : Fin 2 → Fin 2 => x 0)
  have h1 := entropyNats_le_log_card hU (fun x : Fin 2 → Fin 2 => x 1)
  rw [Fintype.card_fin] at h0 h1
  push_cast at h0 h1
  constructor <;> linarith

theorem setEntropy_shear (I J : Finset (Fin 2)) {β : Type} [Fintype β] [DecidableEq β]
    (φ : (Fin 2 → Fin 2) → β)
    (h : ∀ x x' : Fin 2 → Fin 2,
      ((∀ i ∈ I, x i = x' i) ∧ ∀ j ∈ J, shearMap x j = shearMap x' j) ↔ φ x = φ x') :
    setEntropy shearCoupling (coupledFamily 1) (I.disjSum J) =
      entropyNats (uniformLaw 2) φ := by
  unfold setEntropy
  rw [entropyNats_shear]
  refine entropyNats_congr _ fun x x' => ?_
  refine (restrict_eq_iff (fun y : Fin 2 → Fin 2 => coupledFamily 1 (y, shearMap y))
    (I.disjSum J) x x').trans ?_
  refine (restrict_coupledFamily_iff 1 I J (x, shearMap x) (x', shearMap x')).symm.trans ?_
  exact h x x'

theorem setEntropy_shear_one_one :
    setEntropy shearCoupling (coupledFamily 1) (({1} : Finset (Fin 2)).disjSum {1}) = log 2 := by
  refine (setEntropy_shear {1} {1} (fun x => x 1) fun x x' => ?_).trans entropyNats_uniform_bits.2
  constructor
  · rintro ⟨h0, -⟩
    exact h0 1 (mem_singleton_self 1)
  · intro h
    have h' : x 1 = x' 1 := h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [mem_singleton.mp hi]
      exact h'
    · rw [mem_singleton.mp hj]
      exact h'

theorem setEntropy_shear_of_eq {I J : Finset (Fin 2)}
    (h : ∀ x x' : Fin 2 → Fin 2,
      ((∀ i ∈ I, x i = x' i) ∧ ∀ j ∈ J, shearMap x j = shearMap x' j) → x = x') :
    setEntropy shearCoupling (coupledFamily 1) (I.disjSum J) = 2 * log 2 := by
  refine (setEntropy_shear I J (id : (Fin 2 → Fin 2) → Fin 2 → Fin 2) fun x x' =>
    ⟨h x x', fun hx => ?_⟩).trans entropyNats_uniform_id
  have hx' : x = x' := hx
  subst hx'
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem setEntropy_shear_zero_zero :
    setEntropy shearCoupling (coupledFamily 1) (({0} : Finset (Fin 2)).disjSum {0}) =
      2 * log 2 := by
  refine setEntropy_shear_of_eq fun x x' hxx => ?_
  obtain ⟨h0, h1⟩ := hxx
  have a0 : x 0 = x' 0 := h0 0 (mem_singleton_self 0)
  have a1 : x 0 + x 1 = x' 0 + x' 1 := h1 0 (mem_singleton_self 0)
  rw [a0] at a1
  funext i
  fin_cases i
  · exact a0
  · exact add_left_cancel a1

theorem setEntropy_shear_zero_one :
    setEntropy shearCoupling (coupledFamily 1) (({0} : Finset (Fin 2)).disjSum {1}) =
      2 * log 2 := by
  refine setEntropy_shear_of_eq fun x x' hxx => ?_
  obtain ⟨h0, h1⟩ := hxx
  have a0 : x 0 = x' 0 := h0 0 (mem_singleton_self 0)
  have a1 : x 1 = x' 1 := h1 1 (mem_singleton_self 1)
  funext i
  fin_cases i
  · exact a0
  · exact a1

theorem setEntropy_shear_univ_univ :
    setEntropy shearCoupling (coupledFamily 1) ((univ : Finset (Fin 2)).disjSum univ) =
      2 * log 2 :=
  setEntropy_shear_of_eq fun _ _ ⟨h0, _⟩ => funext fun i => h0 i (mem_univ i)

theorem variationOfInformation_shear (I J : Finset (Fin 2)) :
    variationOfInformation shearCoupling I J =
      (2 * setEntropy shearCoupling (coupledFamily 1) (I.disjSum J) -
        (I.card + J.card) * log 2) / log 2 := by
  have hU := isUniformCoupling_shearCoupling
  rw [variationOfInformation_eq]
  unfold setDist
  rw [disjSum_union_disjSum', union_empty, empty_union, setEntropy_left hU one_le_two 1,
    setEntropy_right hU one_le_two 1]
  push_cast
  ring

theorem card_mul_le_setEntropy_shear (I J : Finset (Fin 2)) :
    (I.card : ℝ) * log 2 ≤ setEntropy shearCoupling (coupledFamily 1) (I.disjSum J) ∧
      (J.card : ℝ) * log 2 ≤ setEntropy shearCoupling (coupledFamily 1) (I.disjSum J) := by
  have hU := isUniformCoupling_shearCoupling
  have hP := isLaw_of_isUniformCoupling hU one_le_two
  have h1 := setEntropy_mono (coupledFamily 1) hP.1
    (show I.disjSum ∅ ⊆ I.disjSum J from disjSum_mono subset_rfl (empty_subset _))
  have h2 := setEntropy_mono (coupledFamily 1) hP.1
    (show (∅ : Finset (Fin 2)).disjSum J ⊆ I.disjSum J from
      disjSum_mono (empty_subset _) subset_rfl)
  rw [setEntropy_left hU one_le_two 1] at h1
  rw [setEntropy_right hU one_le_two 1] at h2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

theorem variationOfInformation_shear_nonneg (I J : Finset (Fin 2)) :
    0 ≤ variationOfInformation shearCoupling I J := by
  have hl := log_pos one_lt_two
  obtain ⟨h1, h2⟩ := card_mul_le_setEntropy_shear I J
  rw [variationOfInformation_shear]
  exact div_nonneg (by linarith) hl.le

theorem finset_fin_two_cases (I : Finset (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = univ := by
  have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun i => ?_)))
    rcases hall i with rfl | rfl <;> assumption
  · refine Or.inr (Or.inl (ext fun i => ?_))
    rcases hall i with rfl | rfl <;> simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl (ext fun i => ?_)))
    rcases hall i with rfl | rfl <;> simp [h0, h1]
  · refine Or.inl (ext fun i => ?_)
    rcases hall i with rfl | rfl <;> simp [h0, h1]

theorem one_ne_zero_finset : ({1} : Finset (Fin 2)) ≠ {0} :=
  fun h => absurd (singleton_inj.mp h) (by decide)

theorem univ_ne_zero_finset : (univ : Finset (Fin 2)) ≠ {0} := fun h => by
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by
    rw [← h]
    exact mem_univ 1
  exact absurd (mem_singleton.mp h1) (by decide)

theorem inf_variationOfInformation_shear (I : Finset (Fin 2)) :
    univ.inf' univ_nonempty (fun J => variationOfInformation shearCoupling I J) =
      if I = {0} then 1 else 0 := by
  have hl := log_pos one_lt_two
  have hU := isUniformCoupling_shearCoupling
  have hP := isLaw_of_isUniformCoupling hU one_le_two
  have hinf : ∀ (J₀ : Finset (Fin 2)) (v : ℝ),
      (∀ J, v ≤ variationOfInformation shearCoupling I J) →
      variationOfInformation shearCoupling I J₀ = v →
      univ.inf' univ_nonempty (fun J => variationOfInformation shearCoupling I J) = v :=
    fun J₀ v hlow hJ₀ => le_antisymm ((inf'_le _ (mem_univ J₀)).trans_eq hJ₀)
      (le_inf' _ _ fun J _ => hlow J)
  rcases finset_fin_two_cases I with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (singleton_ne_empty 0).symm]
    refine hinf ∅ 0 (fun J => variationOfInformation_shear_nonneg _ J) ?_
    rw [variationOfInformation_shear, disjSum_empty_empty, setEntropy_empty _ hP]
    simp
  · rw [ite_eq_left rfl]
    refine hinf univ 1 (fun J => ?_) ?_
    · rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · rw [variationOfInformation_shear, setEntropy_left hU one_le_two 1, card_singleton,
          card_empty, le_div_iff₀ hl]
        push_cast
        linarith
      · have hsub : ({0} : Finset (Fin 2)).disjSum {j} ⊆ ({0} : Finset (Fin 2)).disjSum J :=
          disjSum_mono subset_rfl (singleton_subset_iff.mpr hj)
        have hm := setEntropy_mono (coupledFamily 1) hP.1 hsub
        have hj2 : setEntropy shearCoupling (coupledFamily 1)
            (({0} : Finset (Fin 2)).disjSum {j}) = 2 * log 2 := by
          fin_cases j
          · exact setEntropy_shear_zero_zero
          · exact setEntropy_shear_zero_one
        have hc : (J.card : ℝ) ≤ 2 := by
          have := card_le_univ J
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hcl := mul_le_mul_of_nonneg_right hc hl.le
        rw [variationOfInformation_shear, card_singleton, le_div_iff₀ hl]
        push_cast
        linarith
    · have hle := setEntropy_mono (coupledFamily 1) hP.1
        (show ({0} : Finset (Fin 2)).disjSum {0} ⊆ ({0} : Finset (Fin 2)).disjSum univ from
          disjSum_mono subset_rfl (subset_univ _))
      have hge := setEntropy_mono (coupledFamily 1) hP.1
        (show ({0} : Finset (Fin 2)).disjSum univ ⊆ (univ : Finset (Fin 2)).disjSum univ from
          disjSum_mono (subset_univ _) subset_rfl)
      rw [setEntropy_shear_zero_zero] at hle
      rw [setEntropy_shear_univ_univ] at hge
      rw [variationOfInformation_shear, le_antisymm hge hle, card_singleton, card_univ,
        Fintype.card_fin, div_eq_one_iff_eq hl.ne']
      push_cast
      ring
  · rw [ite_eq_right one_ne_zero_finset]
    refine hinf {1} 0 (fun J => variationOfInformation_shear_nonneg _ J) ?_
    rw [variationOfInformation_shear, setEntropy_shear_one_one, card_singleton]
    push_cast
    ring
  · rw [ite_eq_right univ_ne_zero_finset]
    refine hinf univ 0 (fun J => variationOfInformation_shear_nonneg _ J) ?_
    rw [variationOfInformation_shear, setEntropy_shear_univ_univ, card_univ, Fintype.card_fin]
    push_cast
    ring

theorem condEntropy_shear (S : Finset (Fin 2)) :
    condEntropy 2 shearCoupling (fun ω => fun i : S => ω.2 ((1 : Equiv.Perm (Fin 2)) i))
      (fun ω => fun i : S => ω.1 i) = if S = {0} then 1 else 0 := by
  have hl := log_pos one_lt_two
  have hU := isUniformCoupling_shearCoupling
  have hP := isLaw_of_isUniformCoupling hU one_le_two
  rw [condEntropy_eq_condEntropyExcess hU one_le_two 1 S]
  unfold condEntropyExcess blockEntropy
  rcases finset_fin_two_cases S with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (singleton_ne_empty 0).symm, disjSum_empty_empty, setEntropy_empty _ hP]
    simp
  · rw [ite_eq_left rfl, setEntropy_shear_zero_zero, card_singleton, div_eq_one_iff_eq hl.ne']
    push_cast
    ring
  · rw [ite_eq_right one_ne_zero_finset, setEntropy_shear_one_one, card_singleton]
    push_cast
    ring
  · rw [ite_eq_right univ_ne_zero_finset, setEntropy_shear_univ_univ, card_univ, Fintype.card_fin]
    push_cast
    ring

theorem entropy_shear_xor : entropy 2 shearCoupling (fun ω i => ω.1 i + ω.2 i) = 1 := by
  have hl := log_pos one_lt_two
  have key : ∀ a b : Fin 2, a + (a + b) = b := by decide
  rw [entropy_eq, entropyNats_shear, div_eq_one_iff_eq hl.ne']
  refine (entropyNats_congr (uniformLaw 2) (g := fun x : Fin 2 → Fin 2 => x 1)
    fun x x' => ?_).trans entropyNats_uniform_bits.2
  constructor
  · intro h
    have h0 : x 0 + (x 0 + x 1) = x' 0 + (x' 0 + x' 1) := congrFun h 0
    rw [key, key] at h0
    exact h0
  · intro h
    have h' : x 1 = x' 1 := h
    funext i
    fin_cases i
    · show x 0 + (x 0 + x 1) = x' 0 + (x' 0 + x' 1)
      rw [key, key]
      exact h'
    · show x 1 + x 1 = x' 1 + x' 1
      rw [h']

theorem shear_example :
    IsUniformCoupling 2 2 shearCoupling ∧
      meanMinVariationOfInformation shearCoupling = 1 / 4 ∧
      (∑ S : Finset (Fin 2), condEntropy 2 shearCoupling
        (fun ω => fun i : S => ω.2 ((1 : Equiv.Perm (Fin 2)) i))
        (fun ω => fun i : S => ω.1 i)) / 2 ^ 2 = 1 / 4 ∧
      entropy 2 shearCoupling (fun ω i => ω.1 i + ω.2 i) = 1 := by
  refine ⟨isUniformCoupling_shearCoupling, ?_, ?_, entropy_shear_xor⟩
  · unfold meanMinVariationOfInformation
    rw [sum_congr rfl fun I _ => inf_variationOfInformation_shear I, sum_ite_eq']
    norm_num
  · rw [sum_congr rfl fun S _ => condEntropy_shear S, sum_ite_eq']
    norm_num

end P0031
