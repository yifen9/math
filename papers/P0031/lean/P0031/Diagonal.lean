module

public import P0031.Theorems

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements

variable {K : Type*} [Field K] {n k : ℕ}

theorem exists_diagonal_rank_sub_le_four (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A)
    (hcut : CutRankLE A k) :
    ∃ w : Fin n → K, (∀ i, w i ≠ 0) ∧ (A - Matrix.diagonal w).rank ≤ 4 * k := by
  classical
  obtain ⟨I₀, -, hI₀⟩ := exists_max_image univ (fun I : Finset (Fin n) =>
    (A.submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n)).rank) univ_nonempty
  obtain ⟨R, S, hRX, hSY, hRcard, hSR, hmin⟩ := exists_minor_ne_zero A I₀ I₀ᶜ
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (A.submatrix ((↑) : I₀ → Fin n) ((↑) : ↥I₀ᶜ → Fin n)).rank :=
    ⟨_, rfl⟩
  have hcut₀ : CutRankLE A k₀ := fun I => by
    rw [hk₀]
    exact hI₀ I (mem_univ I)
  have hk₀k : k₀ ≤ k := by
    rw [hk₀]
    exact hcut I₀
  have hR : R.card = k₀ := hRcard.trans hk₀.symm
  have hS : S.card = k₀ := hSR.trans hR
  obtain ⟨eR, heR⟩ : ∃ e : Fin k₀ → Fin n, e = R.orderEmbOfFin hR := ⟨_, rfl⟩
  obtain ⟨eS, heS⟩ : ∃ e : Fin k₀ → Fin n, e = S.orderEmbOfFin hS := ⟨_, rfl⟩
  have hmemR : ∀ a, eR a ∈ R := fun a => by
    rw [heR]
    exact R.orderEmbOfFin_mem hR a
  have hmemS : ∀ b, eS b ∈ S := fun b => by
    rw [heS]
    exact S.orderEmbOfFin_mem hS b
  have hsurjR : ∀ r ∈ R, ∃ a, eR a = r := fun r hr => by
    have h : r ∈ Set.range (R.orderEmbOfFin hR) := by
      rw [range_orderEmbOfFin]
      exact hr
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [heR]; exact ha⟩
  have hsurjS : ∀ s ∈ S, ∃ b, eS b = s := fun s hs => by
    have h : s ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [range_orderEmbOfFin]
      exact hs
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by rw [heS]; exact hb⟩
  have hG : IsUnit (A.submatrix eR eS).det := by
    rw [heR, heS, ← minor_eq_det A hR hS]
    exact isUnit_iff_ne_zero.mpr hmin
  have hRS : ∀ a b, eR a ≠ eS b := fun a b h => by
    have h1 := hRX (hmemR a)
    have h2 := hSY (hmemS b)
    rw [h] at h1
    exact mem_compl.mp h2 h1
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) K,
      B = A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id := ⟨_, rfl⟩
  have hBrow : ∀ i ∈ R, ∀ j, B i j = A i j := fun i hi j => by
    obtain ⟨a, rfl⟩ := hsurjR i hi
    rw [hB]
    exact schur_row_eq A eR eS hG a j
  have hBcol : ∀ i, ∀ j ∈ S, B i j = A i j := fun i j hj => by
    obtain ⟨b, rfl⟩ := hsurjS j hj
    rw [hB]
    exact schur_col_eq A eR eS hG i b
  have hBoff : ∀ i j, i ∉ R → i ∉ S → j ∉ R → i ≠ j → A i j = B i j :=
    fun i j _ hiS hjR hij => by
      rw [hB]
      exact schur_offDiag A hcut₀ eR eS hRS hG
        (fun b h => hiS (h ▸ hmemS b)) (fun a h => hjR (h ▸ hmemR a)) hij
  have hBrank : B.rank ≤ k₀ := by
    rw [hB]
    exact rank_schur_le A eR eS
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin n), Z = univ.filter fun i => i ∉ R ∧ i ∉ S ∧ A i i = B i i :=
    ⟨_, rfl⟩
  have hmemZ : ∀ i, i ∈ Z ↔ (i ∉ R ∧ i ∉ S ∧ A i i = B i i) := fun i => by
    rw [hZ, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hZcard : Z.card ≤ k₀ := by
    obtain ⟨Y₁, hY₁⟩ : ∃ M : Matrix (Fin n) (Fin n) K,
        ∀ i j, M i j = if i ∈ Z then (A - B) i j else 0 :=
      ⟨fun i j => if i ∈ Z then (A - B) i j else 0, fun _ _ => rfl⟩
    obtain ⟨Y₂, hY₂⟩ : ∃ M : Matrix (Fin n) (Fin n) K,
        ∀ i j, M i j = if i ∈ Z then 0 else (A - B) i j :=
      ⟨fun i j => if i ∈ Z then 0 else (A - B) i j, fun _ _ => rfl⟩
    have hY : A - B = Y₁ + Y₂ := by
      ext i j
      rw [Matrix.add_apply, hY₁, hY₂]
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, ite_eq_left hi, add_zero]
      · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
    have h1 : Y₁.rank ≤ R.card := rank_le_of_zero_cols Y₁ R fun j hj i => by
      rw [hY₁]
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, Matrix.sub_apply, sub_eq_zero]
        obtain ⟨hiR, hiS, hii⟩ := (hmemZ i).mp hi
        by_cases hjS : j ∈ S
        · exact (hBcol i j hjS).symm
        · by_cases hij : i = j
          · rw [← hij]
            exact hii
          · exact hBoff i j hiR hiS hj hij
      · rw [ite_eq_right hi]
    have h2 : Y₂.rank ≤ (Z ∪ R)ᶜ.card := rank_le_of_zero_rows Y₂ (Z ∪ R)ᶜ fun i hi j => by
      rw [hY₂]
      have hi' : i ∈ Z ∪ R := by
        by_contra h
        exact hi (mem_compl.mpr h)
      by_cases hiZ : i ∈ Z
      · rw [ite_eq_left hiZ]
      · rw [ite_eq_right hiZ]
        have hiR : i ∈ R := (mem_union.mp hi').resolve_left hiZ
        rw [Matrix.sub_apply, hBrow i hiR j, sub_self]
    have hZR : Z ∩ R = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun i hi => ((hmemZ i).mp hi).1)
    have h3 := card_union_add_card_inter Z R
    rw [hZR, card_empty, add_zero] at h3
    have h4 := card_compl_add_card (Z ∪ R)
    rw [Fintype.card_fin] at h4
    have h5 := rank_add_le Y₁ Y₂
    rw [← hY] at h5
    have h6 := rank_add_le B (A - B)
    have h7 : B + (A - B) = A := by abel
    rw [h7, Matrix.rank_of_isUnit A hA, Fintype.card_fin] at h6
    omega
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K,
      ∀ i, w i = if i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i then A i i - B i i else 1 :=
    ⟨fun i => if i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i then A i i - B i i else 1, fun _ => rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    rw [hw i]
    by_cases hc : i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i
    · rw [ite_eq_left hc]
      exact sub_ne_zero.mpr hc.2.2
    · rw [ite_eq_right hc]
      exact one_ne_zero
  have hsupp : ∀ i j, (A - B - Matrix.diagonal w) i j ≠ 0 → i ∈ S ∨ j ∈ R ∨ i ∈ Z := by
    intro i j hne
    by_contra hcon
    push Not at hcon
    obtain ⟨hiS, hjR, hiZ⟩ := hcon
    apply hne
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hiR : i ∈ R
    · have hij : i ≠ j := fun h => hjR (h ▸ hiR)
      rw [hBrow i hiR j, sub_self, zero_sub, ite_eq_right hij, neg_zero]
    · by_cases hjS : j ∈ S
      · have hij : i ≠ j := fun h => hiS (h ▸ hjS)
        rw [hBcol i j hjS, sub_self, zero_sub, ite_eq_right hij, neg_zero]
      · by_cases hij : i = j
        · subst hij
          have hiZ' : ¬ (A i i = B i i) := fun h => hiZ ((hmemZ i).mpr ⟨hiR, hiS, h⟩)
          rw [ite_eq_left rfl, hw, ite_eq_left ⟨hiR, hiS, hiZ'⟩]
          ring
        · rw [← hBoff i j hiR hiS hjR hij, sub_self, ite_eq_right hij, sub_zero]
  have hYrank := rank_le_of_support (A - B - Matrix.diagonal w) S R Z hsupp
  have hsplit : A - Matrix.diagonal w = B + (A - B - Matrix.diagonal w) := by abel
  refine ⟨w, hw0, ?_⟩
  rw [hsplit]
  have := rank_add_le B (A - B - Matrix.diagonal w)
  omega

end P0031
