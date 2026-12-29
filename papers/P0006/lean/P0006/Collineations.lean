import P0006.Models

namespace P0006

open B0017.Statements B0017.Threshold Finset

def collineationWords : Fin 127 → ℕ :=
  ![
    7206003, 6768496, 7157620, 7003721, 3136672, 4668977, 5187809,
    7003722, 7206004, 7076297, 7206005, 7206007, 5260385, 6038635,
    6298051, 237093, 3064096, 4608497, 5151521, 5923723, 964577,
    3570835, 4089667, 4816293, 5224097, 7076298, 6279907, 273381,
    4186435, 4719525, 2262092, 2224294, 2415988, 2262089, 4738421,
    4738423, 446177, 1200235, 3830467, 5075493, 4835189, 4835191,
    7206006, 791781, 3927235, 5151524, 4459893, 2742694, 409889,
    1182091, 3812323, 5260388, 409890, 7187109, 6927693, 7038502,
    3909091, 5015013, 4496181, 2791078, 6830925, 6965926, 6447094,
    6692903, 6692896, 6447089, 6965921, 6830923, 2791073, 4496179,
    5015011, 3909093, 7038497, 6927691, 7187107, 409892, 5260386,
    3812325, 1182093, 409894, 2742689, 4459891, 5151522, 3927237,
    791779, 7206008, 4835193, 4835194, 5075491, 3830469, 1200237,
    446182, 4738425, 4738426, 2262094, 2415995, 2224289, 2262090,
    4719523, 4186437, 273379, 6279909, 7076300, 5224102, 4816291,
    4089669, 3570837, 964582, 5923725, 5151526, 4608502, 3064103,
    237091, 6298053, 6038637, 5260390, 7206009, 7206010, 7076302,
    7206011, 7003724, 5187814, 4668982, 3136679, 7003726, 7157627,
    6768503]

def tableCollineation (m : Fin 127) (i : Label) : Label :=
  ⟨collineationWords m / 9 / 7 ^ i.val % 7, Nat.mod_lt _ (by norm_num)⟩

def tableRow (m : Fin 127) : Fin 9 := ⟨collineationWords m % 9, Nat.mod_lt _ (by norm_num)⟩

theorem exists_collineation_tableKeep (keep : Label → Bool) (ht : keep ≠ fun _ => true) :
    ∃ (π : Equiv.Perm Label) (σ : Label → Label) (r : Fin 9),
      (∀ a, (line a).map π.toEmbedding = line (σ a)) ∧ keep = tableKeep r ∘ σ := by
  have check : ∀ m : Fin 127, Function.Bijective (tableCollineation m) ∧
      (∀ a, ∃ b, (line a).image (tableCollineation m) = line b) ∧
      ∀ a, mask m.castSucc a =
        decide ((line a).image (tableCollineation m) ∈ tableLines (tableRow m)) := by
    decide +kernel
  obtain ⟨m, rfl⟩ := exists_mask_eq keep ht
  obtain ⟨bij, onto, val⟩ := check m
  choose σ hσ using onto
  refine ⟨Equiv.ofBijective _ bij, σ, tableRow m, fun a => ?_, funext fun a => ?_⟩
  · rw [map_eq_image]
    exact hσ a
  · rw [Function.comp_apply, tableKeep, ← hσ a]
    exact val a

theorem accept_comp {π : Equiv.Perm Label} {σ : Label → Label}
    (h : ∀ a, (line a).map π.toEmbedding = line (σ a)) (keep : Label → Bool) {i j : Label}
    (ne : i ≠ j) (k : Label) : Accept (keep ∘ σ) i j k ↔ Accept keep (π i) (π j) (π k) := by
  have uniq : ∀ i j b : Label, i ≠ j → i ∈ line b → j ∈ line b → b = point i j := by
    decide +kernel
  obtain ⟨li, lj⟩ := on_line i j ne
  have hb : σ (point i j) = point (π i) (π j) :=
    uniq _ _ _ (π.injective.ne ne) (by rw [← h]; exact mem_map_of_mem π.toEmbedding li)
      (by rw [← h]; exact mem_map_of_mem π.toEmbedding lj)
  unfold Accept
  rw [← hb, ← h, mem_map_equiv, Equiv.symm_apply_apply, Function.comp_apply,
    Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]

theorem IsIntegerModel.comp {keep : Label → Bool} {v : Label → ℤ × ℤ × ℤ}
    (ok : IsIntegerModel keep v) {π : Equiv.Perm Label} {σ : Label → Label}
    (h : ∀ a, (line a).map π.toEmbedding = line (σ a)) :
    IsIntegerModel (keep ∘ σ) (v ∘ π) ∧
      (Set.range fun t : Label × Label × Label => intDet (v (π t.1)) (v (π t.2.1)) (v (π t.2.2))) =
        Set.range fun t : Label × Label × Label => intDet (v t.1) (v t.2.1) (v t.2.2) := by
  refine ⟨⟨fun i j ne k => ?_, ?_⟩, ?_⟩
  · rw [accept_comp h keep ne k]
    exact ok.1 (π i) (π j) (π.injective.ne ne) (π k)
  · intro p _ seven i j ne k
    rw [accept_comp h keep ne k]
    exact ok.2 p seven (π i) (π j) (π.injective.ne ne) (π k)
  · ext d
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(π t.1, π t.2.1, π t.2.2), rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(π.symm t.1, π.symm t.2.1, π.symm t.2.2), by simp⟩

theorem tableColumns_dvd : ∀ r : Fin 9, ∀ i j k : Label,
    intDet (tableColumns r i) (tableColumns r j) (tableColumns r k) ≠ 0 →
      intDet (tableColumns r i) (tableColumns r j) (tableColumns r k) ∣ 240 := by
  decide +kernel

theorem exists_tableColumns_model (keep : Label → Bool) (ht : keep ≠ fun _ => true) :
    ∃ (r : Fin 9) (π : Equiv.Perm Label), IsIntegerModel keep (tableColumns r ∘ π) ∧
      ∀ i j k, intDet (tableColumns r (π i)) (tableColumns r (π j)) (tableColumns r (π k)) ≠ 0 →
        intDet (tableColumns r (π i)) (tableColumns r (π j)) (tableColumns r (π k)) ∣ 240 := by
  obtain ⟨π, σ, r, h, rfl⟩ := exists_collineation_tableKeep keep ht
  exact ⟨r, π, ((tab_models r).comp h).1, fun i j k => tableColumns_dvd r _ _ _⟩

end P0006
