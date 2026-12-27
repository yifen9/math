module

public import P0040.Theorems

@[expose] public section

namespace P0040

open B0122

theorem pairedSite_lower {L : ℕ} (x : ℤ) :
    pairedSite L (x, 45 * (L : ℤ)) = (x, 45 * (L : ℤ) - 1) := by
  have h : ¬ IsTopInner L (x, 45 * (L : ℤ)) := by
    rintro ⟨h1, -⟩
    have h2 : 45 * (L : ℤ) = 55 * L - 1 := h1
    omega
  unfold pairedSite
  simp [h]

theorem card_cutBonds {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (X : Finset Site) :
    (cutBonds L N X).card = ((Finset.Ico (50 * (L : ℤ)) (51 * L)).filter fun x =>
      ((x, 45 * (L : ℤ)) ∈ X ↔ (x, 45 * (L : ℤ) - 1) ∉ X)).card := by
  have hmem : ∀ y : Site, ∀ hy : y ∈ box L, ∀ i : Fin (2 * N),
      ((⟨y, hy⟩, i) : Qubit (2 * N) (box L)) ∈ cutBonds L N X ↔
        (i : ℕ) = 0 ∧ y.2 = 45 * (L : ℤ) ∧ y.1 ∈ (Finset.Ico (50 * (L : ℤ)) (51 * L)).filter
          fun x => ((x, 45 * (L : ℤ)) ∈ X ↔ (x, 45 * (L : ℤ) - 1) ∉ X) := by
    rintro ⟨y1, y2⟩ hy i
    simp only [cutBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi, ⟨htop, -⟩ | ⟨-, hb1, hb2⟩⟩, hlow, hcut⟩
      · have h1 : y2 = 55 * (L : ℤ) - 1 := htop
        have h2 : y2 = 45 * (L : ℤ) := hlow
        omega
      · have h2 : y2 = 45 * (L : ℤ) := hlow
        subst h2
        rw [pairedSite_lower] at hcut
        exact ⟨hi, rfl, ⟨hb1, hb2⟩, hcut⟩
    · rintro ⟨hi, h2, ⟨hb1, hb2⟩, hcut⟩
      subst h2
      refine ⟨⟨hi, Or.inr ⟨rfl, hb1, hb2⟩⟩, rfl, ?_⟩
      rw [pairedSite_lower]
      exact hcut
  refine Finset.card_bij (fun q _ => q.1.1.1) (fun q hq => ?_)
    (fun q₁ hq₁ q₂ hq₂ h => ?_) (fun x hx => ?_)
  · obtain ⟨⟨y, hy⟩, i⟩ := q
    exact ((hmem y hy i).mp hq).2.2
  · obtain ⟨⟨y, hy⟩, i⟩ := q₁
    obtain ⟨⟨y', hy'⟩, i'⟩ := q₂
    obtain ⟨hi, h2, -⟩ := (hmem y hy i).mp hq₁
    obtain ⟨hi', h2', -⟩ := (hmem y' hy' i').mp hq₂
    have hyy : y = y' := Prod.ext h (h2.trans h2'.symm)
    subst hyy
    have hii : i = i' := Fin.ext (hi.trans hi'.symm)
    subst hii
    rfl
  · have hx' := hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx'
    obtain ⟨⟨hx1, hx2⟩, -⟩ := hx'
    have hy : (x, 45 * (L : ℤ)) ∈ box L := by
      simp only [mem_box_iff]
      exact ⟨by omega, by omega, by omega, by omega⟩
    exact ⟨(⟨(x, 45 * (L : ℤ)), hy⟩, ⟨0, by omega⟩), (hmem _ hy _).mpr ⟨rfl, rfl, hx⟩, rfl⟩

theorem cor_reference_entropy {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) (X : Finset Site) :
    siteEntropy (referenceVector L N) X = ((Finset.Ico (50 * (L : ℤ)) (51 * L)).filter fun x =>
      ((x, 45 * (L : ℤ)) ∈ X ↔ (x, 45 * (L : ℤ) - 1) ∉ X)).card := by
  rw [siteEntropy_referenceVector, card_cutBonds hL hN X]

theorem cor_reference_defect {L N : ℕ} {B C D : Finset Site} (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hCD : Disjoint C D) {ℓ : ℝ} (hℓ : 2 ≤ ℓ)
    (hdist : ∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) :
    a1Defect (referenceVector L N) B C D = 0 := by
  have h := a1Defect_referenceVector_le (L := L) (N := N) hBC hBD hCD
  rw [filter_crossing_eq_empty hℓ hdist, Finset.card_empty, Nat.cast_zero, mul_zero] at h
  exact le_antisymm h (a1Defect_nonneg _ hBC hBD hCD)

end P0040
