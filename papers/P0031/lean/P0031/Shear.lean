module

public import P0031.Minors

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements

def shear (K : Type*) [Field K] (t n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = i then 1 else
    if (i : ℕ) % 2 = 0 ∧ (i : ℕ) < 2 * t ∧ (j : ℕ) = i + 1 then 1 else 0

theorem isMonomial_one (K : Type*) [Field K] (n : ℕ) : IsMonomial (1 : Matrix (Fin n) (Fin n) K) :=
  isMonomial_of_perm 1 (fun _ => 1) (fun _ => one_ne_zero) 1 fun i j => by
    simp [Matrix.one_apply, eq_comm]

theorem rank_shear_sub_one_le (K : Type*) [Field K] (t n : ℕ) :
    (shear K t n - 1).rank ≤ t := by
  classical
  refine (rank_le_of_zero_rows _ ((univ : Finset (Fin n)).filter
    fun i : Fin n => (i : ℕ) % 2 = 0 ∧ (i : ℕ) < 2 * t) fun i hi j => ?_).trans ?_
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [Matrix.sub_apply, shear, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · rw [ite_eq_right hij, ite_eq_right (fun h => hi ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => hij h.symm), sub_zero]
  · refine (card_le_card_of_injOn (fun i : Fin n => (i : ℕ) / 2) ?_ ?_).trans
      (card_range t).le
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro i hi j hj h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      exact Fin.ext (by simp only at h; omega)

theorem shear_apply_row (K : Type*) [Field K] {t n : ℕ} (s : ℕ) (hs : s < t) (hsn : 2 * s < n)
    (c : Fin n) : shear K t n ⟨2 * s, hsn⟩ c =
      if (c : ℕ) = 2 * s ∨ (c : ℕ) = 2 * s + 1 then 1 else 0 := by
  simp only [shear, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem le_rank_shear_sub (K : Type*) [Field K] {t n : ℕ} (htn : 2 * t ≤ n)
    {P : Matrix (Fin n) (Fin n) K} (hP : IsMonomial P) : t ≤ (shear K t n - P).rank := by
  classical
  obtain ⟨π, w, -, hPw⟩ := exists_perm_of_isMonomial hP
  let r : Fin t → Fin n := fun s => ⟨2 * s, by omega⟩
  have hentry : ∀ (s : Fin t) (c : Fin n), (shear K t n - P) (r s) c =
      (if (c : ℕ) = 2 * s ∨ (c : ℕ) = 2 * s + 1 then 1 else 0) -
        (if c = π (r s) then w (r s) else 0) := by
    intro s c
    rw [Matrix.sub_apply, hPw]
    exact congrArg (· - _) (shear_apply_row K s s.2 (by omega) c)
  let f : Fin t → Fin n → K := fun s => (shear K t n - P) (r s)
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcol : ∀ c : Fin n, ∑ s, g s * (shear K t n - P) (r s) c = 0 := by
      intro c
      have h := congrFun hg c
      simpa [f, Finset.sum_apply] using h
    by_contra hne
    obtain ⟨s0, hs0⟩ := not_forall.1 hne
    have key : ∀ (s : Fin t) (b : ℕ), g s ≠ 0 → b < 2 →
        ∃ s' : Fin t, g s' ≠ 0 ∧ ((π (r s') : Fin n) : ℕ) = 2 * s + b := by
      intro s b hs hb
      obtain ⟨c, hc⟩ : ∃ c : Fin n, (c : ℕ) = 2 * s + b := ⟨⟨2 * s + b, by omega⟩, rfl⟩
      have h := hcol c
      simp only [hentry, mul_sub, sum_sub_distrib] at h
      have h1 : ∑ s', g s' * (if (c : ℕ) = 2 * s' ∨ (c : ℕ) = 2 * s' + 1 then (1 : K) else 0) =
          g s := by
        rw [sum_eq_single s]
        · rw [ite_eq_left (by omega), mul_one]
        · intro s' _ hs'
          rw [ite_eq_right (fun h' => hs' (Fin.ext (by omega))), mul_zero]
        · intro h'
          exact absurd (mem_univ s) h'
      by_contra hno
      have h2 : ∑ s', g s' * (if c = π (r s') then w (r s') else 0) = 0 := by
        refine sum_eq_zero fun s' _ => ?_
        by_cases hcs : c = π (r s')
        · by_cases hg0 : g s' = 0
          · rw [hg0, zero_mul]
          · exact absurd ⟨s', hg0, by rw [← hcs, hc]⟩ hno
        · rw [ite_eq_right hcs, mul_zero]
      rw [h1, h2, sub_zero] at h
      exact hs h
    have key' : ∀ p : Fin t × Fin 2, ∃ s' : Fin t,
        g p.1 ≠ 0 → g s' ≠ 0 ∧ ((π (r s') : Fin n) : ℕ) = 2 * p.1 + p.2 := by
      intro p
      by_cases hp : g p.1 = 0
      · exact ⟨s0, fun h => absurd hp h⟩
      · obtain ⟨s', hs'⟩ := key p.1 p.2 hp p.2.2
        exact ⟨s', fun _ => hs'⟩
    choose φ hφ using key'
    set Z := univ.filter fun s : Fin t => g s ≠ 0 with hZ
    have hcard := card_le_card_of_injOn φ (s := Z ×ˢ (univ : Finset (Fin 2))) (t := Z)
      (by
        intro p hp
        simp only [coe_product, Set.mem_prod, hZ, coe_filter, mem_univ, true_and,
          Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true] at hp ⊢
        exact (hφ p hp).1)
      (by
        intro p hp q hq hpq
        simp only [coe_product, Set.mem_prod, hZ, coe_filter, mem_univ, true_and,
          Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true] at hp hq
        have h1 := (hφ p hp).2
        have h2 := (hφ q hq).2
        rw [hpq] at h1
        have h3 := p.2.2
        have h4 := q.2.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    rw [card_product, card_univ, Fintype.card_fin] at hcard
    have hpos : 0 < Z.card := card_pos.2 ⟨s0, by simp [hZ, hs0]⟩
    omega
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  have h2 := Submodule.finrank_mono (Submodule.span_mono (R := K)
    (Set.range_comp_subset_range r (shear K t n - P).row))
  rw [← rank_eq_finrank_span_row] at h2
  have h3 : (shear K t n - P).row ∘ r = f := rfl
  rw [h3, h1] at h2
  exact h2

theorem cor_shear_rank_distance (K : Type*) [Field K] {t n : ℕ} (htn : 2 * t ≤ n) :
    (∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧ (shear K t n - P).rank = t) ∧
      ∀ P : Matrix (Fin n) (Fin n) K, IsMonomial P → t ≤ (shear K t n - P).rank :=
  ⟨⟨1, isMonomial_one K n, le_antisymm (rank_shear_sub_one_le K t n)
    (le_rank_shear_sub K htn (isMonomial_one K n))⟩, fun _ hP => le_rank_shear_sub K htn hP⟩

end P0031
