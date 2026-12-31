module

public import P0064.Theorems
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

noncomputable section

namespace P0064

open B0184 B0184.Posterior Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem exists_restrict_deficit (hP : IsLaw P) (S : A × B → Prop) (b : ℝ)
    (hb : prob P S = b) (hb0 : 0 < b) (r : Extension (condLaw P S)) :
    ∃ q : Extension P, b * r.ingletonDeficit - 2 * binEntropy b ≤ q.ingletonDeficit := by
  let w := fun i => b * r.μ i
  let v := fun z => if S z then 0 else P z
  let X : r.Ω ⊕ (A × B) → A := Sum.elim r.X Prod.fst
  let Y : r.Ω ⊕ (A × B) → B := Sum.elim r.Y Prod.snd
  let t := fun n => Nat.pair 0 n
  let C := Sum.elim (fun i => t (r.C i)) (fun z : A × B => Nat.pair 1 (code z.1))
  let D := Sum.elim (fun i => t (r.D i)) (fun _ : A × B => Nat.pair 1 0)
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg hb0.le (r.isLaw.1 i)
  have hv : ∀ z, 0 ≤ v z := by
    intro z
    unfold v
    split
    · exact le_rfl
    · exact hP.1 _
  have hm : law (sumWeight w v) (fun i => (X i, Y i)) = P := by
    funext z
    rw [law_sumWeight]
    change law (fun i => b * r.μ i) (fun i => (r.X i, r.Y i)) z +
      law v (fun z => (z.1, z.2)) z = _
    rw [law_smul_weight, r.marginal, law_pair_self, condLaw, hb]
    unfold v
    split_ifs
    · field_simp
      ring
    · ring
  have hs : IsLaw (sumWeight w v) := by
    refine ⟨sumWeight_nonneg hw hv, ?_⟩
    rw [← law_sum _ (fun i => (X i, Y i)), hm, hP.2]
  let q : Extension P :=
    { Ω := r.Ω ⊕ (A × B)
      μ := sumWeight w v
      isLaw := hs
      X := X
      Y := Y
      C := C
      D := D
      marginal := hm }
  have hw' : ∑ i, w i = b := by unfold w; rw [← mul_sum, r.isLaw.2, mul_one]
  have hsum : ∑ i, w i + ∑ z, v z = 1 := (sum_sumWeight w v).symm.trans hs.2
  have hv' : ∑ z, v z = 1 - b := by linarith
  have ht : Function.Injective t := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  have hq : q.costT = b * r.costT - b * log b + mutualInfo v Prod.fst Prod.snd := by
    change costTOf (sumWeight w v) X Y C D = _
    unfold X Y C D
    rw [costTOf_sumWeight hw hv _ _ _ _ _ _ _ _ (fun _ _ => pair_tag_ne zero_ne_one)
      (fun _ _ => pair_tag_ne zero_ne_one),
      costTOf_comp_aux hw r.X r.Y r.C r.D ht ht,
      costTOf_copy_const hv Prod.fst Prod.snd (φ := fun x => Nat.pair 1 (code x))
        (fun _ _ h => code_injective (Nat.pair_eq_pair.mp h).2)]
    unfold w
    rw [costTOf_smul r.isLaw hb0.le, Extension.costT_eq]
  have h1 : ∀ i, 0 < w i → decide (S (r.X i, r.Y i)) = true := by
    intro i hi
    have hh := law_pos hw (fun i => (r.X i, r.Y i)) hi
    unfold w at hh
    rw [law_smul_weight, r.marginal, condLaw] at hh
    split_ifs at hh with e
    · exact decide_eq_true e
    · simp at hh
  have h2 : ∀ z, 0 < v z → decide (S z) = false := by
    intro z hz
    unfold v at hz
    split_ifs at hz with e
    · exact absurd hz (lt_irrefl _)
    · exact decide_eq_false e
  have hM := mutualInfo_sumWeight_ge hw hv hsum r.X Prod.fst r.Y Prod.snd
    (fun z => decide (S z)) h1 h2
  rw [hw', hv', ← binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hM
  have he : mutualInfo (sumWeight w v) X Y = M P := q.mutualInfo_source hP
  change mutualInfo w r.X r.Y + mutualInfo v Prod.fst Prod.snd - 2 * binEntropy b ≤
    mutualInfo (sumWeight w v) X Y at hM
  rw [he, show mutualInfo w r.X r.Y = _ from mutualInfo_smul r.isLaw hb0.le r.X r.Y] at hM
  have hd : q.ingletonDeficit = M P - q.costT := by
    rw [Extension.ingletonDeficit]
    exact congrArg (· - q.costT) he
  refine ⟨q, ?_⟩
  rw [hd, Extension.ingletonDeficit]
  linarith only [hM, hq]

theorem realize_card (hP : IsLaw P) {t : ℝ} {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → cells P → ℝ) (hw : IsLaw w) (hz : ∀ i, z i ∈ point P '' face P)
    (he : ∑ i, w i • z i = line P t) :
    ∃ r : Extension P, r.costE = 2 * entropy P id - hX P - hY P + t ∧
      r.cardC ≤ Fintype.card I := by
  change ∀ i, ∃ Q ∈ face P, point P Q = z i at hz
  choose Q hq hQ using hz
  have e : ∑ i, w i • point P (Q i) = line P t := by simp_rw [hQ]; exact he
  obtain ⟨hb, ho⟩ := recover_mean hP hw hq e
  let μ : I × A × B → ℝ := fun p => w p.1 * Q p.1 p.2
  have hμ : IsLaw μ := by
    refine ⟨fun i => mul_nonneg (hw.1 _) ((hq i.1).1.1 _), ?_⟩
    simp only [μ, Fintype.sum_prod_type, ← mul_sum]
    have hs : ∀ i, ∑ x, ∑ y, Q i (x, y) = 1 := fun i =>
      (Fintype.sum_prod_type (Q i)).symm.trans (hq i).1.2
    simp [hs, hw.2]
  have hm : law μ Prod.snd = P := by
    funext p
    rw [law_def, sum_filter, Fintype.sum_prod_type, ← hb p]
    exact sum_congr rfl fun _ _ => by simp [μ]
  let r := Extension.ofRecords P μ hμ (fun z => z.2.1) (fun z => z.2.2)
    Prod.fst (fun _ => ()) hm
  have hj : ∀ p i, law μ (fun z => (z.2, code z.1)) (p, code i) = w i * Q i p := by
    intro p i
    rw [law_def, sum_filter, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, code_inj]
    rw [Fintype.sum_eq_single i (fun j hj => by simp [hj])]
    simp [μ]
  refine ⟨r, ?_, ?_⟩
  · rw [cost_posterior r hP code code_injective (fun i _ => ⟨i.1, rfl⟩)
      w Q (fun i => (hq i).1) hj, ho]
  · refine (card_le_card (t := univ.image (code (α := I))) ?_).trans
      (card_image_le.trans card_univ.le)
    intro i hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
    exact mem_image_of_mem _ (mem_univ j.1)

theorem minimum_card (hP : IsLaw P) :
    ∃ r : Extension P, r.costE = E P ∧ r.cardC ≤ (cells P).card := by
  obtain ⟨t, ht, hm⟩ := exists_minimum hP
  obtain ⟨I, _, z, w, hzS, hi, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull ht
  have hcard : Fintype.card I ≤ (cells P).card := by
    have h1 := hi.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ (cells P).card :=
      (Submodule.finrank_le _).trans_eq
        ((Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_coe _))
    by_contra hlt
    have hc : Fintype.card I = Module.finrank ℝ (cells P → ℝ) + 1 := by
      rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_coe]
      omega
    have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 hc
    let b : AffineBasis I ℝ (cells P → ℝ) := ⟨z, hi, htop⟩
    have hx : line P t ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [AffineBasis.interior_convexHull, Set.mem_ofPred_eq]
      intro i
      have hl : line P t = univ.affineCombination ℝ b w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs]
        exact he.symm
      rw [hl, b.coord_apply_combination_of_mem (mem_univ i) hs]
      exact hw i
    have hcont : Continuous (line P) := by
      show Continuous fun (u : ℝ) (j : cells P) => P j.val + u
      exact continuous_pi fun j => continuous_const.add continuous_id
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont) t hx
    have hu : t - δ / 2 ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h' : line P (t - δ / 2) ∈ interior (convexHull ℝ (Set.range b)) := hball hu
    have h'' : line P (t - δ / 2) ∈ convexHull ℝ (Set.range z) := interior_subset h'
    have hmem : line P (t - δ / 2) ∈ hull P := convexHull_mono hzS h''
    linarith [hm _ hmem]
  obtain ⟨r, hr, hc⟩ := realize_card hP w z ⟨fun i => (hw i).le, hs⟩
    (fun i => hzS (Set.mem_range_self i)) he
  have := nonempty_extension hP
  refine ⟨r, le_antisymm (le_E fun q => ?_) (E_le r), hc.trans hcard⟩
  linarith [hm _ (line_mem hP q)]

end P0064
