module

public import P0045.Theorems

@[expose] public section

namespace P0045

open B0113 Finset

theorem center_anti {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool} {r : ℕ}
    {S T : Finset Ω} {z0 z1 : Word Ω} (hW : (univ \ (S ∪ T)).card ≤ 2 * r + 1)
    (hz0 : ∀ x, distOff S x z0 ≤ r → f x = false) (hz1 : ∀ x, distOff T x z1 ≤ r → f x = true)
    {p : Ω} (hpS : p ∉ S) (hpT : p ∉ T) : z1 p = !z0 p := by
  by_contra hne
  have hp : z0 p = z1 p := by
    revert hne
    cases z0 p <;> cases z1 p <;> simp
  have hpW : p ∈ univ \ (S ∪ T) := by simp [hpS, hpT]
  have hDW : ((univ \ (S ∪ T)).filter fun i => z0 i ≠ z1 i) ⊆ (univ \ (S ∪ T)).erase p :=
    fun i hi => by
      obtain ⟨hiW, hne'⟩ := mem_filter.1 hi
      exact mem_erase.2 ⟨fun e => hne' (by rw [e]; exact hp), hiW⟩
  have hD : ((univ \ (S ∪ T)).filter fun i => z0 i ≠ z1 i).card ≤ 2 * r := by
    have := card_le_card hDW
    rw [card_erase_of_mem hpW] at this
    omega
  obtain ⟨A, hAD, hA⟩ := exists_subset_card_eq
    (min_le_right r ((univ \ (S ∪ T)).filter fun i => z0 i ≠ z1 i).card)
  let x : Word Ω := fun i => if i ∈ A ∨ i ∈ S then z1 i else z0 i
  have f0 : f x = false := hz0 x (le_trans (distOff_le_card (T := A) fun i hi hne' => by
    by_contra hiA
    exact hne' (by simp [x, hiA, hi])) (by omega))
  have f1 : f x = true := hz1 x (le_trans
    (distOff_le_card (T := ((univ \ (S ∪ T)).filter fun i => z0 i ≠ z1 i) \ A)
      fun i hi hne' => by
        have hiA : i ∉ A := fun hiA => hne' (by simp [x, hiA])
        have hiS : i ∉ S := fun hiS => hne' (by simp [x, hiS])
        have hx : x i = z0 i := by simp [x, hiA, hiS]
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨by simp [hiS, hi], fun e => hne' (hx.trans e)⟩, hiA⟩)
    (by rw [card_sdiff_of_subset hAD]; omega))
  exact Bool.false_ne_true (f0.symm.trans f1)

theorem center_exchange {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool} {h r : ℕ}
    (hr : 1 ≤ r) (hΩ : Fintype.card Ω = 2 * h + 2 * r + 1) (hf : Robust f h r)
    {S S' : Finset Ω} (hS : S.card = h) (hS' : S'.card = h) (hU : (S ∪ S').card ≤ h + 1)
    {z z' : Word Ω} (hz : ∀ x, distOff S x z ≤ r → f x = false)
    (hz' : ∀ x, distOff S' x z' ≤ r → f x = false) {p : Ω} (hp : p ∉ S) (hp' : p ∉ S') :
    z p = z' p := by
  have hc : h ≤ (univ \ insert p (S ∪ S')).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hΩ]
    have := card_insert_le p (S ∪ S')
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hc
  obtain ⟨y, hy⟩ := hf T hTc.le true
  have hdisj : ∀ {A : Finset Ω}, A ⊆ S ∪ S' → A.card = h →
      (univ \ (A ∪ T)).card ≤ 2 * r + 1 := by
    intro A hA hAc
    have hd : Disjoint A T := disjoint_left.2 fun i hiA hiT => by
      have := hT hiT
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at this
      exact this.2 (hA hiA)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hΩ, card_union_of_disjoint hd, hAc, hTc]
    omega
  have hpT : p ∉ T := fun hpT => by
    have := hT hpT
    simp at this
  have e1 := center_anti (hdisj subset_union_left hS) hz hy hp hpT
  have e2 := center_anti (hdisj subset_union_right hS') hz' hy hp' hpT
  rw [e1] at e2
  revert e2
  cases z p <;> cases z' p <;> simp

theorem center_consistent {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool} {h r : ℕ}
    (hr : 1 ≤ r) (hΩ : Fintype.card Ω = 2 * h + 2 * r + 1) (hf : Robust f h r) (k : ℕ) :
    ∀ S S' : Finset Ω, S.card = h → S'.card = h → (S \ S').card ≤ k → ∀ z z' : Word Ω,
      (∀ x, distOff S x z ≤ r → f x = false) → (∀ x, distOff S' x z' ≤ r → f x = false) →
        ∀ p, p ∉ S → p ∉ S' → z p = z' p := by
  induction k with
  | zero =>
    intro S S' hS hS' hk z z' hz hz' p hp hp'
    have hsub : S ⊆ S' := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))
    refine center_exchange hr hΩ hf hS hS' ?_ hz hz' hp hp'
    rw [union_eq_right.2 hsub, hS']
    omega
  | succ k ih =>
    intro S S' hS hS' hk z z' hz hz' p hp hp'
    by_cases hsub : S ⊆ S'
    · refine center_exchange hr hΩ hf hS hS' ?_ hz hz' hp hp'
      rw [union_eq_right.2 hsub, hS']
      omega
    obtain ⟨a, haS, haS'⟩ := not_subset.1 hsub
    have hnot : ¬ S' ⊆ S := fun h' => hsub (eq_of_subset_of_card_le h' (by omega)).ge
    obtain ⟨c, hcS', hcS⟩ := not_subset.1 hnot
    have hS'' : (insert c (S.erase a)).card = h := by
      rw [card_insert_of_notMem (fun h' => hcS (mem_of_mem_erase h')), card_erase_of_mem haS]
      have : 0 < S.card := card_pos.2 ⟨a, haS⟩
      omega
    have hp'' : p ∉ insert c (S.erase a) := by
      intro h'
      rcases mem_insert.1 h' with e | h'
      · exact hp' (by rw [e]; exact hcS')
      · exact hp (mem_of_mem_erase h')
    obtain ⟨z'', hz''⟩ := hf _ hS''.le false
    have hU : (S ∪ insert c (S.erase a)).card ≤ h + 1 := by
      have hsub' : S ∪ insert c (S.erase a) ⊆ insert c S := by
        intro i hi
        rcases mem_union.1 hi with hi | hi
        · exact mem_insert_of_mem hi
        · rcases mem_insert.1 hi with e | hi
          · rw [e]
            exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_of_mem_erase hi)
      have h1 := card_le_card hsub'
      have h2 := card_insert_le c S
      omega
    have e1 : z p = z'' p := center_exchange hr hΩ hf hS hS'' hU hz hz'' hp hp''
    have hk' : (insert c (S.erase a) \ S').card ≤ k := by
      have hsub' : insert c (S.erase a) \ S' ⊆ (S \ S').erase a := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
        rcases mem_insert.1 hi1 with e | hi1
        · exact absurd (by rw [e]; exact hcS') hi2
        · obtain ⟨hia, hiS⟩ := mem_erase.1 hi1
          exact mem_erase.2 ⟨hia, mem_sdiff.2 ⟨hiS, hi2⟩⟩
      have h1 := card_le_card hsub'
      rw [card_erase_of_mem (mem_sdiff.2 ⟨haS, haS'⟩)] at h1
      omega
    exact e1.trans (ih _ S' hS'' hS' hk' z'' z' hz'' hz' p hp'' hp')

theorem distOff_add_distOff_not {Ω : Type} [Fintype Ω] [DecidableEq Ω] (x z : Word Ω) :
    distOff ∅ x z + distOff ∅ x (fun i => !z i) = Fintype.card Ω := by
  have e1 : distOff ∅ x z = (univ.filter fun i => x i ≠ z i).card := by simp [distOff]
  have e2 : distOff ∅ x (fun i => !z i) = (univ.filter fun i => ¬ (x i ≠ z i)).card := by
    unfold distOff
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    cases x i <;> cases z i <;> simp
  rw [e1, e2, ← card_univ]
  exact card_filter_add_card_filter_not _

theorem min_support_center {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool} {h r : ℕ}
    (hr : 1 ≤ r) (hΩ : Fintype.card Ω = 2 * h + 2 * r + 1) (hf : Robust f h r) :
    ∃ z : Word Ω, ∀ x, f x = decide (h + r < distOff ∅ x z) := by
  have hex : ∀ p : Ω, ∃ S : Finset Ω, S.card = h ∧ p ∉ S := by
    intro p
    have hc : h ≤ (univ.erase p).card := by
      rw [card_erase_of_mem (mem_univ p), card_univ, hΩ]
      omega
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hc
    exact ⟨S, hSc, fun hp => by simpa using hS hp⟩
  choose Sp hSp hpS using hex
  have hcen : ∀ S : Finset Ω, S.card = h → ∃ z : Word Ω, ∀ x, distOff S x z ≤ r → f x = false :=
    fun S hS => hf S hS.le false
  choose Z hZ using hcen
  let z : Word Ω := fun p => Z (Sp p) (hSp p) p
  have hagree : ∀ S : Finset Ω, S.card = h → ∀ w : Word Ω,
      (∀ x, distOff S x w ≤ r → f x = false) → ∀ p, p ∉ S → w p = z p :=
    fun S hS w hw p hp => center_consistent hr hΩ hf _ S (Sp p) hS (hSp p) le_rfl w _ hw
      (hZ _ (hSp p)) p hp (hpS p)
  have hanti : ∀ T : Finset Ω, T.card = h → ∀ y : Word Ω,
      (∀ x, distOff T x y ≤ r → f x = true) → ∀ p, p ∉ T → y p = !z p := by
    intro T hT y hy p hp
    have hc : h ≤ (univ \ insert p T).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hΩ]
      have := card_insert_le p T
      omega
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hc
    have hd : Disjoint S T := disjoint_left.2 fun i hiS hiT => by
      have := hS hiS
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at this
      exact this.2 hiT
    have hpS' : p ∉ S := fun hp' => by
      have := hS hp'
      simp at this
    have hW : (univ \ (S ∪ T)).card ≤ 2 * r + 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hΩ, card_union_of_disjoint hd, hSc, hT]
      omega
    rw [center_anti hW (hZ S hSc) hy hpS' hp, hagree S hSc (Z S hSc) (hZ S hSc) p hpS']
  have hsel : ∀ D : Finset Ω, D.card ≤ h + r → ∃ S : Finset Ω, S.card = h ∧ (D \ S).card ≤ r := by
    intro D hD
    rcases le_total h D.card with hle | hle
    · obtain ⟨S, hSD, hSc⟩ := exists_subset_card_eq hle
      exact ⟨S, hSc, by rw [card_sdiff_of_subset hSD]; omega⟩
    · obtain ⟨S, hDS, hSc⟩ := Finset.exists_superset_card_eq hle (by rw [hΩ]; omega)
      exact ⟨S, hSc, by rw [sdiff_eq_empty_iff_subset.2 hDS]; simp⟩
  refine ⟨z, fun x => ?_⟩
  have hsplit := distOff_add_distOff_not x z
  rw [hΩ] at hsplit
  by_cases hc : distOff ∅ x z ≤ h + r
  · rw [decide_eq_false (show ¬ (h + r < distOff ∅ x z) by omega)]
    have e1 : distOff ∅ x z = (univ.filter fun i => x i ≠ z i).card := by simp [distOff]
    obtain ⟨S, hSc, hDS⟩ := hsel (univ.filter fun i => x i ≠ z i) (by rw [← e1]; exact hc)
    apply hZ S hSc
    refine le_trans (distOff_le_card (T := (univ.filter fun i => x i ≠ z i) \ S)
      fun i hi hne => ?_) hDS
    rw [hagree S hSc (Z S hSc) (hZ S hSc) i hi] at hne
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hne⟩, hi⟩
  · rw [decide_eq_true (show h + r < distOff ∅ x z by omega)]
    have e2 : distOff ∅ x (fun i => !z i) = (univ.filter fun i => x i ≠ !z i).card := by
      simp [distOff]
    obtain ⟨T, hTc, hET⟩ := hsel (univ.filter fun i => x i ≠ !z i) (by rw [← e2]; omega)
    obtain ⟨y, hy⟩ := hf T hTc.le true
    apply hy
    refine le_trans (distOff_le_card (T := (univ.filter fun i => x i ≠ !z i) \ T)
      fun i hi hne => ?_) hET
    rw [hanti T hTc y hy i hi] at hne
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hne⟩, hi⟩

theorem min_support_tree {Ω : Type} [Fintype Ω] [DecidableEq Ω] {h r : ℕ} (hh : 1 ≤ h)
    (hr : 1 ≤ r) (t : DTree Ω) (hcost : ∀ x, t.cost x ≤ h + 2 * r + 1)
    (hrob : Robust t.eval h r) : 2 * h + 2 * r + 2 ≤ Fintype.card Ω := by
  have hge := card_le_of_dependsOn (dependsOn_univ t.eval) hrob
  rw [card_univ] at hge
  by_contra hlt
  have hΩ : Fintype.card Ω = 2 * h + 2 * r + 1 := by omega
  obtain ⟨z, hz⟩ := min_support_center hr hΩ hrob
  obtain ⟨x, -, hx⟩ := adversary (P := ∅) (p := z) (c0 := z) (c1 := fun i => !z i)
    (r := h + r) (f := t.eval)
    (fun x _ hd => by rw [hz x]; exact decide_eq_false (not_lt.2 hd))
    (fun x _ hd => by
      rw [hz x]
      have := distOff_add_distOff_not x z
      exact decide_eq_true (by omega))
    t (fun _ _ => rfl)
  have := hcost x
  omega

end P0045
