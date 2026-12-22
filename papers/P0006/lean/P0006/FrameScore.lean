import P0006.Scores

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset
open scoped Matrix

def frameScore {R : Type*} [CommRing R] (h : Subsets → R) : R :=
  3 * h {0} + 2 * h {1} + h {2} + h {5} + 2 * h {6} + 2 * h {0, 2} + h {1, 2} + h {2, 7} +
    2 * h {3, 4} + h {6, 7} + 3 * h {0, 1, 3} + h {0, 1, 7} + h {0, 2, 4} + 2 * h {0, 5, 6} +
    h {1, 2, 5} + h {1, 4, 6} + 2 * h {2, 3, 6} + h {0, 1, 2, 6} + h {0, 1, 2, 7} +
    2 * h {3, 4, 5, 7} - h {3} - h {7} - h {0, 1} - 2 * h {0, 5} - h {0, 6} - h {1, 4} -
    h {2, 3} - h {2, 6} - h {3, 7} - 5 * h {0, 1, 2} - h {0, 2, 6} - h {0, 2, 7} -
    h {0, 3, 4} - h {1, 2, 6} - h {3, 4, 5} - h {3, 4, 6} - h {0, 1, 3, 4} -
    h {0, 1, 2, 3, 6}

theorem frameScore_cast (r : Subsets → ℤ) :
    frameScore (fun s => (r s : ℝ)) = ((frameScore r : ℤ) : ℝ) := by
  unfold frameScore
  push_cast
  ring

theorem frameScore_add (f g : SetFunction) : frameScore (f + g) = frameScore f + frameScore g := by
  simp only [frameScore, Pi.add_apply]
  ring

theorem frameScore_coefficients :
    (univ.filter fun s : Subsets =>
      frameScore (fun t => if t = s then (1 : ℝ) else 0) ≠ 0).card = 38 := by
  have z : (univ.filter fun s : Subsets =>
      frameScore (fun t => if t = s then (1 : ℤ) else 0) ≠ 0).card = 38 := by
    decide +kernel
  rw [← z]
  congr 1
  exact filter_congr fun s _ => by rw [← Int.cast_ne_zero (α := ℝ), ← frameScore_cast]; simp

theorem frameScore_witness : frameScore witnessEntropy = -1 := by
  rw [show witnessEntropy = fun s => (Witness.bits s : ℝ) from funext Witness.witnessEntropy_eq,
    frameScore_cast, show frameScore Witness.bits = -1 by decide +kernel]
  norm_num

def binaryArrangement : Fin 2 → Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ![![0, !![1, 0; 0, 0], !![0, 1; 0, 0], !![1, 0; 0, 0], !![0, 1; 0, 0], !![1, 1; 0, 0],
      !![1, 1; 0, 0], 1],
    ![0, 0, !![1, 0; 0, 0], 0, !![1, 0; 0, 0], 0, 0, 0]]

def binaryKernels (k : Fin 2) (i : Fin 8) : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  LinearMap.ker (Matrix.toLin' (binaryArrangement k i))

def binaryRank (k : Fin 2) (s : Subsets) : ℤ :=
  2 - Nat.log2 (univ.filter fun x : Fin 2 → ZMod 2 => ∀ i ∈ s, binaryArrangement k i *ᵥ x = 0).card

theorem profile_binaryKernels (k : Fin 2) (s : Subsets) :
    profile 2 (fun i => (binaryKernels k i).toAddSubgroup) s = binaryRank k s := by
  have pow : ∀ k : Fin 2, ∀ s : Subsets, (univ.filter fun x : Fin 2 → ZMod 2 =>
      ∀ i ∈ s, binaryArrangement k i *ᵥ x = 0).card = 2 ^ Nat.log2 (univ.filter
        fun x : Fin 2 → ZMod 2 => ∀ i ∈ s, binaryArrangement k i *ᵥ x = 0).card := by
    decide +kernel
  have card : Nat.card ↥(s.inf fun i => (binaryKernels k i).toAddSubgroup) =
      (univ.filter fun x : Fin 2 → ZMod 2 => ∀ i ∈ s, binaryArrangement k i *ᵥ x = 0).card := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (filter_congr fun x _ => by
      rw [mem_meet]
      simp [binaryKernels, Matrix.toLin'_apply])
  have total : Nat.card (Fin 2 → ZMod 2) = 2 ^ 2 := by simp [Nat.card_eq_fintype_card]
  rw [profile, card, pow k s, total, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    binaryRank]
  push_cast
  rw [div_eq_iff log_two_pos.ne']
  ring

theorem dim_binaryKernels (k : Fin 2) (s : Subsets) :
    dim (s.sup fun i => (binaryKernels k i).dualAnnihilator) = binaryRank k s := by
  rw [← profile_binaryKernels, profile_two_eq, Nat.card_zmod, Nat.cast_ofNat,
    div_self log_two_pos.ne', one_mul]

theorem binaryArrangement_scores :
    setScore (fun s : Subsets => dim (s.sup fun i => (binaryKernels 0 i).dualAnnihilator)) = 0 ∧
    frameScore (fun s : Subsets => dim (s.sup fun i => (binaryKernels 0 i).dualAnnihilator)) = 1 ∧
    setScore (fun s : Subsets => dim (s.sup fun i => (binaryKernels 1 i).dualAnnihilator)) = -1 ∧
    frameScore (fun s : Subsets => dim (s.sup fun i => (binaryKernels 1 i).dualAnnihilator)) =
      0 := by
  simp only [dim_binaryKernels, setScore_cast, frameScore_cast]
  have v : setScore (binaryRank 0) = 0 ∧ frameScore (binaryRank 0) = 1 ∧
      setScore (binaryRank 1) = -1 ∧ frameScore (binaryRank 1) = 0 := by
    decide +kernel
  exact_mod_cast v

theorem exists_isAbelianProfile_scores (k : Fin 2) {a b : ℝ}
    (ha : setScore (fun s => dim (s.sup fun i => (binaryKernels k i).dualAnnihilator)) = a)
    (hb : frameScore (fun s => dim (s.sup fun i => (binaryKernels k i).dualAnnihilator)) = b) :
    ∃ r, IsAbelianProfile r ∧ setScore r = 1 + a ∧ frameScore r = -1 + b := by
  simp only [dim_binaryKernels] at ha hb
  have add (f g : SetFunction) : setScore (f + g) = setScore f + setScore g :=
    functional.map_add f g
  refine ⟨_, ⟨Cube × (Fin 2 → ZMod 2), inferInstance, inferInstance,
    fun i => (kernels i).prod (binaryKernels k i).toAddSubgroup, rfl⟩, ?_⟩
  simp only [profile_prod, profile_kernels,
    show profile 2 (fun i => (binaryKernels k i).toAddSubgroup) = fun s => (binaryRank k s : ℝ)
      from funext (profile_binaryKernels k), add, frameScore_add, Witness.separated.1,
    frameScore_witness, ha, hb, and_self]

theorem exists_setScore_eq_one_frameScore_eq_zero :
    ∃ r, IsAbelianProfile r ∧ setScore r = 1 ∧ frameScore r = 0 := by
  simpa using exists_isAbelianProfile_scores 0 binaryArrangement_scores.1
    binaryArrangement_scores.2.1

theorem exists_setScore_eq_zero_frameScore_eq_neg_one :
    ∃ r, IsAbelianProfile r ∧ setScore r = 0 ∧ frameScore r = -1 := by
  simpa using exists_isAbelianProfile_scores 1 binaryArrangement_scores.2.2.1
    binaryArrangement_scores.2.2.2

end P0006
