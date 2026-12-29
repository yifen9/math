module

public import B0139.Polarization.Gain
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace P0024Polar

open Finset Real Matrix B0061 B0139

section Submodular

variable {α : Type*} [DecidableEq α]

theorem mul_le_bern_of_submodular {g : Finset α → ℝ} (hg : Submodular g) (hg0 : g ∅ = 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (U : Finset α) : s * g U ≤ bern s U g := by
  induction U using Finset.induction_on with
  | empty => rw [bern_empty, hg0, mul_zero]
  | insert u U hu ih =>
    have e : ∀ V : Finset α, V ∪ {u} = insert u V := fun V => by
      rw [Finset.union_comm, ← Finset.insert_eq]
    have h1 : ∀ Y ⊆ U, g Y + (g (insert u U) - g U) ≤ g (insert u Y) := fun Y hY => by
      have h := hg.diff_le hY (Finset.disjoint_singleton_left.mpr hu)
      rw [e, e] at h
      linarith
    have h2 : bern s U g + (g (insert u U) - g U) ≤ bern s U (fun Y => g (insert u Y)) := by
      rw [← bern_const s U (g (insert u U) - g U), ← bern_add]
      exact bern_mono hs0 hs1 h1
    rw [bern_insert hu]
    nlinarith [mul_le_mul_of_nonneg_left h2 hs0, ih]

theorem mul_one_sub_le_bern {q : Finset α → ℝ} (hq : Submodular q) (hq0 : ∀ S, 0 ≤ q S)
    (he : q ∅ = 0) {Ω : Finset α} (hΩ : q Ω = 0) {i : α} (hi : i ∈ Ω) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : s * (1 - s) * q {i} ≤ bern s Ω q := by
  obtain ⟨U, hU, rfl⟩ : ∃ U, i ∉ U ∧ insert i U = Ω :=
    ⟨Ω.erase i, notMem_erase i Ω, insert_erase hi⟩
  have hg : Submodular (fun S => q (insert i S) - q {i}) := by
    intro A B
    have h := hq (insert i A) (insert i B)
    rw [← insert_inter_distrib, ← insert_union_distrib] at h
    show q (insert i (A ∩ B)) - q {i} + (q (insert i (A ∪ B)) - q {i}) ≤
      q (insert i A) - q {i} + (q (insert i B) - q {i})
    linarith
  have hg0 : (fun S => q (insert i S) - q {i}) ∅ = 0 := by simp
  have h1 : s * q U ≤ bern s U q := mul_le_bern_of_submodular hq he hs0 hs1 U
  have h2 : s * (q (insert i U) - q {i}) ≤ bern s U (fun S => q (insert i S) - q {i}) :=
    mul_le_bern_of_submodular hg hg0 hs0 hs1 U
  rw [bern_sub, bern_const, hΩ] at h2
  rw [bern_insert hU]
  have hqU := hq0 U
  nlinarith [mul_le_mul_of_nonneg_left h2 hs0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1),
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) hqU]

end Submodular

section Rows

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem bern_rowsEntropy_sub_ge_mul {m : Fin d → ZMod p → ℝ} (hm : ∀ j, IsLaw (m j))
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) (l₀ : Fin d) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * (1 - s) * (entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) - lawEntropy (m l₀)) ≤
      bern s univ (rowsEntropy m A) - s * rowsEntropy m A univ := by
  let q : Finset (Fin d) → ℝ := fun B => rowsEntropy m A B - ∑ l ∈ B, lawEntropy (m l)
  have hq : Submodular q := by
    intro S T
    have h := setEntropy_union_add_inter (fun x : Fin d → ZMod p => fun i => (A *ᵥ x) i)
      (isLaw_prodLaw hm) S T
    have hs : ∑ l ∈ S ∪ T, lawEntropy (m l) + ∑ l ∈ S ∩ T, lawEntropy (m l) =
        ∑ l ∈ S, lawEntropy (m l) + ∑ l ∈ T, lawEntropy (m l) := sum_union_inter
    have hr : ∀ B, rowsEntropy m A B =
        setEntropy (prodLaw m) (fun x : Fin d → ZMod p => fun i => (A *ᵥ x) i) B := fun _ => rfl
    show rowsEntropy m A (S ∩ T) - ∑ l ∈ S ∩ T, lawEntropy (m l) +
        (rowsEntropy m A (S ∪ T) - ∑ l ∈ S ∪ T, lawEntropy (m l)) ≤
      rowsEntropy m A S - ∑ l ∈ S, lawEntropy (m l) +
        (rowsEntropy m A T - ∑ l ∈ T, lawEntropy (m l))
    simp only [hr]
    linarith
  have hq0 : ∀ B, 0 ≤ q B := fun B =>
    sub_nonneg.2 (sum_lawEntropy_le_rowsEntropy hm hlow hdiag B)
  have he : q ∅ = 0 := by
    show rowsEntropy m A ∅ - ∑ l ∈ (∅ : Finset (Fin d)), lawEntropy (m l) = 0
    rw [rowsEntropy_empty hm, sum_empty, sub_zero]
  have hΩ : q univ = 0 := by
    show rowsEntropy m A univ - ∑ l ∈ (univ : Finset (Fin d)), lawEntropy (m l) = 0
    rw [rowsEntropy_univ hm hA, sub_self]
  have hsing : q {l₀} = entropyNats (prodLaw m) (fun x => (A *ᵥ x) l₀) - lawEntropy (m l₀) := by
    show rowsEntropy m A {l₀} - ∑ l ∈ ({l₀} : Finset (Fin d)), lawEntropy (m l) = _
    rw [rowsEntropy_singleton, sum_singleton]
  have h := mul_one_sub_le_bern hq hq0 he hΩ (mem_univ l₀) hs0 hs1
  have e : (fun B : Finset (Fin d) => ∑ l ∈ B, lawEntropy (m l)) =
      fun B => ∑ l, lawEntropy (m l) * (if l ∈ B then 1 else 0) := funext fun B => by
    simp [mul_ite, mul_one, mul_zero, sum_ite_mem]
  have hb : bern s univ q = bern s univ (rowsEntropy m A) - s * rowsEntropy m A univ := by
    show bern s univ (fun B => rowsEntropy m A B - ∑ l ∈ B, lawEntropy (m l)) = _
    rw [bern_sub, e, bern_sum, rowsEntropy_univ hm hA]
    simp only [bern_const_mul, bern_mem (mem_univ _)]
    rw [← sum_mul, mul_comm]
  rw [hsing, hb] at h
  exact h

end Rows

section CondGain

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem cor_cond_gain {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) (hlow : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) {l₀ j₀ : Fin d} (hne : j₀ ≠ l₀) (hA0 : A l₀ j₀ ≠ 0)
    {Q : Matrix κ κ (ZMod p)} (hQ : IsUnit Q) {C : Matrix ι ι (ZMod p)} (e : Fin d × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : κ} {S : Finset κ} (hy : y ∉ S) :
    Real.log p ^ 2 / (64 * (p : ℝ) ^ 5) * (s * (1 - s)) *
        (grad (outputEntropy μ Q) y S ^ 2 * (1 - grad (outputEntropy μ Q) y S)) ≤
      defect (fun T => outputEntropy μ C (T.map e.toEmbedding)) s y (univ ×ˢ S) := by
  rw [defect_outputEntropy_eq hμ hA e hC s y S]
  set ρ := law (prodLaw fun _ : κ => μ) (outputPair Q y S)
  have hρ : IsLaw ρ := isLaw_law (isLaw_prodLaw fun _ => hμ) _
  have hL : 0 < Real.log p := log_prime_pos
  have hpoly := isPolymatroid_outputEntropy hμ hQ
  have hz0 : 0 ≤ grad (outputEntropy μ Q) y S := hpoly.grad_nonneg y S
  have hz1 : grad (outputEntropy μ Q) y S ≤ 1 := hpoly.grad_le_one y S
  have hσ : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.2 hs1)
  have hmg0 : ∀ e, 0 ≤ marginalLaw ρ e := fun e => sum_nonneg fun u _ => hρ.1 _
  have hmg1 : ∑ e, marginalLaw ρ e = 1 := by
    have h := Fintype.sum_prod_type_right ρ
    rw [hρ.2] at h
    exact h.symm
  have hcdLaw : ∀ e, 0 < marginalLaw ρ e → IsLaw (conditionalLaw ρ e) := fun e he =>
    ⟨fun u => div_nonneg (hρ.1 _) he.le, by
      unfold conditionalLaw
      rw [← sum_div]
      exact div_self he.ne'⟩
  have hcd1 : ∀ e u, conditionalLaw ρ e u ≤ 1 := by
    intro e u
    rcases (hmg0 e).eq_or_lt with h0 | h0
    · rw [conditionalLaw, ← h0, div_zero]
      exact zero_le_one
    · exact le_one_of_isLaw (hcdLaw e h0) u
  have hmax : ∀ e, ∃ a, ∀ u, conditionalLaw ρ e u ≤ conditionalLaw ρ e a := fun e => by
    obtain ⟨a, -, ha⟩ := exists_max_image univ (conditionalLaw ρ e) univ_nonempty
    exact ⟨a, fun u => ha u (mem_univ u)⟩
  choose a₀ ha₀ using hmax
  have hH : ∑ e, marginalLaw ρ e * lawEntropy (conditionalLaw ρ e) =
      Real.log p * grad (outputEntropy μ Q) y S := by
    have h1 := entropyNats_pair_sub_eq hρ.1 Prod.fst Prod.snd
    have h2 : entropyNats ρ (fun ω => (ω.1, ω.2)) = sideEntropy μ Q (insert y S) := by
      rw [sideEntropy_eq_outputPair]
      exact (entropyNats_comp_eq (prodLaw fun _ : κ => μ) (outputPair Q y S) ρ (fun _ => rfl)
        (fun ω => (ω.1, ω.2))).symm
    have h3 : entropyNats ρ Prod.snd = sideEntropy μ Q S := by
      rw [sideEntropy_eq_outputPair_snd μ Q y S]
      exact (entropyNats_comp_eq (prodLaw fun _ : κ => μ) (outputPair Q y S) ρ (fun _ => rfl)
        Prod.snd).symm
    have h4 : Real.log p * grad (outputEntropy μ Q) y S =
        sideEntropy μ Q (insert y S) - sideEntropy μ Q S := by
      have hgrad : grad (outputEntropy μ Q) y S =
          (sideEntropy μ Q (insert y S) - sideEntropy μ Q S) / Real.log p := by
        unfold grad outputEntropy
        rw [erase_eq_of_notMem hy]
        ring
      rw [hgrad, mul_comm, div_mul_cancel₀ _ hL.ne']
    have hlaw : ∀ a b, law ρ (fun ω => (ω.1, ω.2)) (a, b) = ρ (a, b) := fun a b => by
      unfold law
      rw [sum_filter]
      simp
    rw [h4, ← h2, ← h3, h1]
    refine sum_congr rfl fun b _ => ?_
    rw [law_snd_eq_marginalLaw]
    congr 1
    unfold lawEntropy conditionalLaw
    exact sum_congr rfl fun a _ => by rw [hlaw]
  have hsq : Real.log p * grad (outputEntropy μ Q) y S ≤
      2 * p * ∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e)) := by
    rw [← hH, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rcases (hmg0 e).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · calc marginalLaw ρ e * lawEntropy (conditionalLaw ρ e)
          ≤ marginalLaw ρ e * (2 * p * sqrt (1 - conditionalLaw ρ e (a₀ e))) :=
            mul_le_mul_of_nonneg_left (lawEntropy_le_sqrt (hcdLaw e h0) (a₀ e)) (hmg0 e)
        _ = 2 * p * (marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e))) := by ring
  have hcs : (∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e))) ^ 2 ≤
      ∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e)) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun e => sqrt (marginalLaw ρ e))
      (fun e => sqrt (marginalLaw ρ e) * sqrt (1 - conditionalLaw ρ e (a₀ e)))
    have e1 : ∀ e, sqrt (marginalLaw ρ e) * (sqrt (marginalLaw ρ e) *
        sqrt (1 - conditionalLaw ρ e (a₀ e))) =
        marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e)) := fun e => by
      rw [← mul_assoc, mul_self_sqrt (hmg0 e)]
    have e2 : ∀ e, sqrt (marginalLaw ρ e) ^ 2 = marginalLaw ρ e := fun e => sq_sqrt (hmg0 e)
    have e3 : ∀ e, (sqrt (marginalLaw ρ e) * sqrt (1 - conditionalLaw ρ e (a₀ e))) ^ 2 =
        marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e)) := fun e => by
      rw [mul_pow, sq_sqrt (hmg0 e), sq_sqrt (sub_nonneg.2 (hcd1 e (a₀ e)))]
    simp only [e1, e2, e3, hmg1, one_mul] at h
    exact h
  have hδ : ∀ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
      (∏ j, marginalLaw ρ (δ j)) * (s * (1 - s) *
        ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
          (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)) ≤
      (∏ j, marginalLaw ρ (δ j)) *
        (bern s univ (rowsEntropy (fun j => conditionalLaw ρ (δ j)) A) -
          s * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ) := by
    intro δ
    by_cases hpos : ∀ j, 0 < marginalLaw ρ (δ j)
    · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hmg0 _)
      have hm : ∀ j, IsLaw (conditionalLaw ρ (δ j)) := fun j => hcdLaw _ (hpos j)
      have hrow := entropyNats_row_sub_ge hm (hdiag l₀) hne hA0 (ha₀ (δ j₀)) (hcd1 _ _)
      have hbern := bern_rowsEntropy_sub_ge_mul hm hA hlow hdiag l₀ hs0 hs1
      calc s * (1 - s) * ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
            (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)
          = s * (1 - s) * ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
            (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀))) / (16 * (p : ℝ) ^ 3)) := by
            ring
        _ ≤ s * (1 - s) * (entropyNats (prodLaw fun j => conditionalLaw ρ (δ j))
            (fun x => (A *ᵥ x) l₀) - lawEntropy (conditionalLaw ρ (δ l₀))) :=
            mul_le_mul_of_nonneg_left hrow hσ
        _ ≤ _ := hbern
    · push Not at hpos
      obtain ⟨j, hj⟩ := hpos
      have hz : ∏ j, marginalLaw ρ (δ j) = 0 :=
        prod_eq_zero (mem_univ j) (le_antisymm hj (hmg0 _))
      rw [hz, zero_mul, zero_mul]
  have hsum := sum_le_sum fun δ (_ : δ ∈ univ) => hδ δ
  have hlin : ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)), (∏ j, marginalLaw ρ (δ j)) *
      (bern s univ (rowsEntropy (fun j => conditionalLaw ρ (δ j)) A) -
        s * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ) =
      bern s univ (fun B => ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
        (∏ j, marginalLaw ρ (δ j)) * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A B) -
      s * ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
        (∏ j, marginalLaw ρ (δ j)) * rowsEntropy (fun j => conditionalLaw ρ (δ j)) A univ := by
    rw [bern_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun δ _ => ?_
    rw [bern_const_mul]
    ring
  have hfac : ∑ δ : Fin d → ((↥S → ZMod p) × (κ → 𝒴)),
      (∏ j, marginalLaw ρ (δ j)) * (s * (1 - s) *
        ((1 - conditionalLaw ρ (δ j₀) (a₀ (δ j₀))) *
          (Real.log p - lawEntropy (conditionalLaw ρ (δ l₀)))) / (16 * (p : ℝ) ^ 3)) =
      s * (1 - s) / (16 * (p : ℝ) ^ 3) *
        ((∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e))) *
          ∑ e, marginalLaw ρ e * (Real.log p - lawEntropy (conditionalLaw ρ e))) := by
    rw [← sum_prod_mul_mul hmg1 hne (fun e => 1 - conditionalLaw ρ e (a₀ e))
      (fun e => Real.log p - lawEntropy (conditionalLaw ρ e)), mul_sum]
    refine sum_congr rfl fun δ _ => ?_
    ring
  have hL2 : Real.log p * (1 - grad (outputEntropy μ Q) y S) =
      ∑ e, marginalLaw ρ e * (Real.log p - lawEntropy (conditionalLaw ρ e)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmg1, hH]
    ring
  set X := ∑ e, marginalLaw ρ e * (1 - conditionalLaw ρ e (a₀ e))
  set T := ∑ e, marginalLaw ρ e * sqrt (1 - conditionalLaw ρ e (a₀ e))
  set z := grad (outputEntropy μ Q) y S
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0 : Real.log p * z / (2 * p) ≤ T := by
    rw [div_le_iff₀ (mul_pos two_pos hp0)]
    linarith
  have hzX : (Real.log p * z / (2 * p)) ^ 2 ≤ X := by
    have hT0' : 0 ≤ Real.log p * z / (2 * p) :=
      div_nonneg (mul_nonneg hL.le hz0) (mul_pos two_pos hp0).le
    exact le_trans (pow_le_pow_left₀ hT0' hT0 2) hcs
  rw [hlin, hfac, ← hL2] at hsum
  rw [le_div_iff₀ hL]
  have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz1
  calc Real.log p ^ 2 / (64 * (p : ℝ) ^ 5) * (s * (1 - s)) * (z ^ 2 * (1 - z)) * Real.log p
      = s * (1 - s) / (16 * (p : ℝ) ^ 3) * (1 - z) * Real.log p *
          (Real.log p * z / (2 * p)) ^ 2 := by
        ring
    _ ≤ s * (1 - s) / (16 * (p : ℝ) ^ 3) * (1 - z) * Real.log p * X :=
        mul_le_mul_of_nonneg_left hzX
          (mul_nonneg (mul_nonneg (div_nonneg hσ (by positivity)) h1z) hL.le)
    _ = s * (1 - s) / (16 * (p : ℝ) ^ 3) * (X * (Real.log p * (1 - z))) := by ring
    _ ≤ _ := hsum

end CondGain

section Pointwise

theorem log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  let f : ℝ → ℝ := fun y => y / 2 - y⁻¹ / 2 - Real.log y
  have hd : ∀ y : ℝ, y ≠ 0 → HasDerivAt f (1 / 2 - -(y ^ 2)⁻¹ / 2 - y⁻¹) y := fun y hy =>
    (((hasDerivAt_id' y).div_const 2).sub ((hasDerivAt_inv hy).div_const 2)).sub
      (hasDerivAt_log hy)
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (f' := fun y => 1 / 2 - -(y ^ 2)⁻¹ / 2 - y⁻¹) (fun y hy => ?_)
      (fun y hy => ?_) (fun y hy => ?_)
    · have hy1 : (1 : ℝ) ≤ y := hy
      exact (hd y (by linarith : (0 : ℝ) < y).ne').continuousAt.continuousWithinAt
    · rw [interior_Ici] at hy
      have hy1 : (1 : ℝ) < y := hy
      exact (hd y (by linarith : (0 : ℝ) < y).ne').hasDerivWithinAt
    · rw [interior_Ici] at hy
      have hy1 : (1 : ℝ) < y := hy
      rw [← inv_pow]
      nlinarith [sq_nonneg (1 - y⁻¹)]
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [f, inv_one, Real.log_one] at h
  linarith

theorem sq_one_sub_div_two_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) ^ 2 / 2 ≤ x - 1 - Real.log x := by
  let g : ℝ → ℝ := fun y => 2 * y - y * y / 2 - 3 / 2 - Real.log y
  have hd : ∀ y : ℝ, y ≠ 0 → HasDerivAt g (2 * 1 - (1 * y + y * 1) / 2 - y⁻¹) y := fun y hy =>
    ((((hasDerivAt_id' y).const_mul 2).sub
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).div_const 2)).sub_const (3 / 2)).sub
        (hasDerivAt_log hy)
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
      (f' := fun y => 2 * 1 - (1 * y + y * 1) / 2 - y⁻¹) (fun y hy => ?_)
      (fun y hy => ?_) (fun y hy => ?_)
    · exact (hd y hy.1.ne').continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hy
      exact (hd y hy.1.ne').hasDerivWithinAt
    · rw [interior_Ioc] at hy
      have hy0 : 0 < y := hy.1
      have hu : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
      nlinarith [sq_nonneg (y - 1), inv_pos.2 hy0]
  have h := hanti ⟨hx0, hx1⟩ ⟨one_pos, le_rfl⟩ hx1
  simp only [g, Real.log_one] at h
  nlinarith [h]

theorem sq_sub_div_two_le {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hqM : M = 0 → q = 0) : (q - M) ^ 2 / 2 ≤ q * log q - q * log M - q + M := by
  rcases hq0.eq_or_lt with hq | hq
  · rw [← hq]
    nlinarith
  rcases hM0.eq_or_lt with hM | hM
  · exact absurd (hqM hM.symm) hq.ne'
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = M / q := ⟨_, rfl⟩
  have hx : 0 < x := by
    rw [hx_def]
    exact div_pos hM hq
  have hMx : M = q * x := by rw [hx_def, mul_div_assoc', eq_div_iff hq.ne', mul_comm]
  have hqx : q * x ≤ 1 := by
    rw [← hMx]
    exact hM1
  rw [hMx, Real.log_mul hq.ne' hx.ne']
  rcases le_total x 1 with hx1 | hx1
  · have hL := sq_one_sub_div_two_le hx hx1
    have h1 := mul_le_mul_of_nonneg_left hL hq.le
    have h2 : q ^ 2 * (1 - x) ^ 2 ≤ q * (1 - x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [h1, h2]
  · have hL := log_le_half_sub_inv hx1
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    have hu : 0 < x⁻¹ := inv_pos.2 hx
    have hqu : q ≤ x⁻¹ := by
      have := mul_le_mul_of_nonneg_right hqx hu.le
      rwa [mul_assoc, hxu, mul_one, one_mul] at this
    have key : q ^ 2 * (x - 1) ^ 2 ≤ q * (x - 1) ^ 2 * x⁻¹ := by
      have := mul_le_mul_of_nonneg_left hqu (mul_nonneg hq.le (sq_nonneg (x - 1)))
      linarith
    have hid : q * ((x - 1) ^ 2 * x⁻¹) = q * (x - 2 + x⁻¹) := by
      congr 1
      linear_combination (x - 2) * hxu
    have h1 := mul_le_mul_of_nonneg_left hL hq.le
    nlinarith [h1, key, hid]

end Pointwise

section Mix

variable {G : Type*} [Fintype G]

theorem sum_pair_sq_le_two {w : G → ℝ} (hw : ∑ t, w t = 1) (a : G → ℝ) (c : ℝ) :
    ∑ t, ∑ t', w t * w t' * (a t - a t') ^ 2 ≤ 2 * ∑ t, w t * (a t - c) ^ 2 := by
  have e1 : ∑ t, ∑ t', w t * w t' * (a t - a t') ^ 2 =
      2 * ∑ t, w t * a t ^ 2 - 2 * (∑ t, w t * a t) ^ 2 := by
    have h : ∀ t t', w t * w t' * (a t - a t') ^ 2 =
        w t' * (w t * a t ^ 2) + w t * (w t' * a t' ^ 2) - 2 * ((w t * a t) * (w t' * a t')) :=
      fun t t' => by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw, one_mul]
    ring
  have e2 : ∑ t, w t * (a t - c) ^ 2 =
      ∑ t, w t * a t ^ 2 - 2 * c * ∑ t, w t * a t + c ^ 2 := by
    have h : ∀ t, w t * (a t - c) ^ 2 = w t * a t ^ 2 - 2 * c * (w t * a t) + c ^ 2 * w t :=
      fun t => by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_one]
  rw [e1, e2]
  nlinarith [sq_nonneg (∑ t, w t * a t - c)]

variable [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
theorem sum_sqDist_pair_le_two {m w : G → ℝ} (hw : IsLaw w) (M : G → ℝ) :
    ∑ t, ∑ t', w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') ≤
      2 * ∑ t, w t * sqDist (shiftLaw m t) M := by
  have hL : ∑ t, ∑ t', w t * w t' * sqDist (shiftLaw m t) (shiftLaw m t') =
      ∑ z, ∑ t, ∑ t', w t * w t' * (shiftLaw m t z - shiftLaw m t' z) ^ 2 := by
    unfold sqDist
    simp only [mul_sum]
    calc _ = ∑ t, ∑ z, ∑ t', w t * w t' * (shiftLaw m t z - shiftLaw m t' z) ^ 2 :=
          sum_congr rfl fun t _ => sum_comm
      _ = _ := sum_comm
  have hR : 2 * ∑ t, w t * sqDist (shiftLaw m t) M =
      ∑ z, 2 * ∑ t, w t * (shiftLaw m t z - M z) ^ 2 := by
    unfold sqDist
    simp only [mul_sum]
    exact sum_comm
  rw [hL, hR]
  exact sum_le_sum fun z _ => sum_pair_sq_le_two hw.2 (fun t => shiftLaw m t z) (M z)

omit [DecidableEq G] in
theorem sum_sqDist_le_half {m w : G → ℝ} (hm : IsLaw m) (hw : IsLaw w) :
    (∑ t, w t * sqDist (shiftLaw m t) (convLaw m w)) / 2 ≤
      lawEntropy (convLaw m w) - lawEntropy m := by
  set M := convLaw m w
  have hpt : ∀ t z, w t * (shiftLaw m t z - M z) ^ 2 / 2 ≤
      w t * (shiftLaw m t z * log (shiftLaw m t z) - shiftLaw m t z * log (M z) -
        shiftLaw m t z + M z) := by
    intro t z
    rcases (hw.1 t).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (sq_sub_div_two_le (hm.1 _) (le_one_of_isLaw hm _)
      (convLaw_nonneg hm hw z) (convLaw_le_one hm hw z) fun hM => ?_) (hw.1 t)
    have hle : w t * m (z - t) ≤ M z :=
      single_le_sum (f := fun t => w t * m (z - t)) (fun t _ => mul_nonneg (hw.1 t) (hm.1 _))
        (mem_univ t)
    rw [hM] at hle
    have := hm.1 (z - t)
    show m (z - t) = 0
    nlinarith
  have hsum := sum_le_sum fun t (_ : t ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => hpt t z
  have hL : ∑ t, ∑ z, w t * (shiftLaw m t z - M z) ^ 2 / 2 =
      (∑ t, w t * sqDist (shiftLaw m t) M) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [sqDist, mul_sum, sum_div]
  have hR : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
      shiftLaw m t z * log (M z) - shiftLaw m t z + M z) = lawEntropy M - lawEntropy m := by
    have e1 : ∀ t, ∑ z, shiftLaw m t z * log (shiftLaw m t z) = -lawEntropy m := by
      intro t
      rw [← lawEntropy_shift m t, lawEntropy, ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by unfold negMulLog; ring
    have e2 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) = -lawEntropy M := by
      rw [sum_comm, lawEntropy, ← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      have : ∑ t, w t * (shiftLaw m t z * log (M z)) = M z * log (M z) := by
        rw [show M z = ∑ t, w t * shiftLaw m t z from rfl, sum_mul]
        exact sum_congr rfl fun t _ => by ring
      rw [this]
      unfold negMulLog
      ring
    have e3 : ∀ t, ∑ z, shiftLaw m t z = 1 := fun t => (sum_shiftLaw m t).trans hm.2
    have e4 : ∑ z, M z = 1 := (isLaw_convLaw hm hw).2
    have e5 : ∑ t, ∑ z, w t * (shiftLaw m t z * log (shiftLaw m t z) -
        shiftLaw m t z * log (M z) - shiftLaw m t z + M z) =
        ∑ t, w t * (∑ z, shiftLaw m t z * log (shiftLaw m t z)) -
          ∑ t, ∑ z, w t * (shiftLaw m t z * log (M z)) -
          ∑ t, w t * (∑ z, shiftLaw m t z) + ∑ t, w t * ∑ z, M z := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
      ring
    rw [e5, e2]
    simp only [e1, e3, e4, mul_one]
    rw [← sum_mul, hw.2]
    ring
  rw [hL, hR] at hsum
  exact hsum

end Mix

end P0024Polar
