module

public import B0145.Verify

@[expose] public section

namespace P0006Four

open B0145.FourFactors

def dotV (n x : V) : Fin 2 :=
  n.1 * x.1 + n.2.1 * x.2.1 + n.2.2.1 * x.2.2.1 + n.2.2.2 * x.2.2.2

theorem dotV_add_left : ∀ n m x : V, dotV (n + m) x = dotV n x + dotV m x := by
  decide +kernel

theorem dotV_add_right : ∀ n x y : V, dotV n (x + y) = dotV n x + dotV n y := by
  decide +kernel

theorem dotV_zero_left (x : V) : dotV 0 x = 0 := by
  simp only [dotV, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

theorem dotV_zero_right (n : V) : dotV n 0 = 0 := by
  simp only [dotV, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]

theorem masks_strictMono : StrictMono fun j : Fin 50 => maskOf j := by
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem planes_ordered :
    StrictMono (fun j : Fin 50 => maskOf j) ∧
    (∀ j : Fin 50, Nat.card (sub j) = 4 ∨ Nat.card (sub j) = 8) ∧
    (∀ (j : Fin 50) (v : V), v ∈ sub j ↔ (maskOf j).testBit (code v) = true) ∧
    (∀ P : AddSubgroup V, Nat.card P = 4 ∨ Nat.card P = 8 → ∃! j : Fin 50, P = sub j) := by
  refine ⟨masks_strictMono, ?_, fun j v => mem_sub, fun P hP => ?_⟩
  · have h : ∀ j : Fin 50,
        (Finset.univ.filter fun v : V => (maskOf j).testBit (code v) = true).card = 4 ∨
        (Finset.univ.filter fun v : V => (maskOf j).testBit (code v) = true).card = 8 := by
      decide +kernel
    intro j
    rw [card_sub]
    exact h j
  · obtain ⟨j, hj⟩ := eq_sub_of_card P hP
    exact ⟨j, hj, fun j' hj' => sub_injective (hj'.symm.trans hj)⟩

theorem card_subgroups_of (q : ℕ → Prop) [DecidablePred q] (hq : ∀ k, q k → k = 4 ∨ k = 8) :
    Nat.card {P : AddSubgroup V // q (Nat.card P)} =
      (Finset.univ.filter fun j : Fin 50 =>
        q (Finset.univ.filter fun v : V => (maskOf j).testBit (code v) = true).card).card := by
  have e : Nat.card {j : Fin 50 // q (Nat.card (sub j))} =
      Nat.card {P : AddSubgroup V // q (Nat.card P)} := by
    refine Nat.card_eq_of_bijective (fun j => ⟨sub j.1, j.2⟩) ⟨fun a b h => ?_, fun P => ?_⟩
    · exact Subtype.ext (sub_injective (congrArg Subtype.val h))
    · obtain ⟨j, hj⟩ := eq_sub_of_card P.1 (hq _ P.2)
      refine ⟨⟨j, ?_⟩, Subtype.ext hj.symm⟩
      rw [← hj]
      exact P.2
  rw [← e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  exact Finset.filter_congr fun j _ => by rw [card_sub]

theorem card_order_eight : Nat.card {P : AddSubgroup V // Nat.card P = 8} = 15 := by
  rw [card_subgroups_of (· = 8) (fun _ h => Or.inr h)]
  decide +kernel

theorem card_order_four : Nat.card {P : AddSubgroup V // Nat.card P = 4} = 35 := by
  rw [card_subgroups_of (· = 4) (fun _ h => Or.inl h)]
  decide +kernel

theorem card_order_four_or_eight :
    Nat.card {P : AddSubgroup V // Nat.card P = 4 ∨ Nat.card P = 8} = 50 := by
  rw [card_subgroups_of (fun k => k = 4 ∨ k = 8) (fun _ h => h)]
  decide +kernel

theorem hyperplane_normals :
    (∀ v : V, v ∈ sub 7 ↔ dotV (0, 0, 0, 1) v = 0) ∧
    (∀ v : V, v ∈ sub 14 ↔ dotV (0, 0, 1, 0) v = 0) ∧
    (∀ v : V, v ∈ sub 24 ↔ dotV (0, 1, 0, 0) v = 0) ∧
    (∀ v : V, v ∈ sub 25 ↔ dotV (0, 1, 1, 1) v = 0) ∧
    (∀ v : V, v ∈ sub 31 ↔ dotV (1, 0, 0, 0) v = 0) ∧
    (∀ v : V, v ∈ sub 32 ↔ dotV (1, 0, 1, 1) v = 0) ∧
    (∀ v : V, v ∈ sub 34 ↔ dotV (1, 1, 0, 1) v = 0) := by
  simp only [mem_sub]
  decide +kernel

theorem fano_planes :
    (∀ v : V, v ∈ sub 27 ↔ v = 0 ∨ v = (1, 1, 1, 0) ∨ v = (1, 0, 0, 1) ∨
      v = ((1, 1, 1, 0) : V) + (1, 0, 0, 1)) ∧
    (∀ v : V, v ∈ sub 28 ↔ v = 0 ∨ v = (0, 0, 1, 0) ∨ v = (0, 1, 0, 1) ∨
      v = ((0, 0, 1, 0) : V) + (0, 1, 0, 1)) ∧
    (∀ v : V, v ∈ sub 30 ↔ v = 0 ∨ v = (0, 1, 0, 0) ∨ v = (0, 0, 1, 1) ∨
      v = ((0, 1, 0, 0) : V) + (0, 0, 1, 1)) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> rw [mem_sub] <;> revert v <;> decide +kernel

theorem digits_bijective : Function.Bijective fun y : W => (low y, high y) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p => lift p.1 + up p.2, fun y => ?_, fun p => ?_⟩
  · exact lift_low_add_up_high y
  · exact Prod.ext (low_lift_add_up p.1 p.2) (high_lift_add_up p.1 p.2)

theorem low_lift : ∀ v : V, low (lift v) = v := by decide

theorem proj_surjective (E : Type) [AddCommGroup E] :
    Function.Surjective (proj : W × E →+ V) :=
  fun v => ⟨(lift v, 0), low_lift v⟩

end P0006Four
