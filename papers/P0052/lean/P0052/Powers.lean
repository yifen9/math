module

public import P0052.Theorems

@[expose] public section

namespace P0052

open B0163.Statements Matrix

universe u

theorem cor_prefix (k : Type u) [Field k] (n d r s : ℕ) (f : ℕ → GL (Fin d) k)
    (hdef : ∀ a b : ℕ, a + b ≤ n →
      ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ r)
    (h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ s) :
    ∀ j ≤ n, ((f j : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * max r s := fun j hj =>
  thm_powers.1 k j d (max r s) f
    (fun a b hab => (hdef a b (hab.trans hj)).trans (le_max_left r s))
    (h1.trans (le_max_right r s))

theorem cor_prefix_pow (k : Type u) [Field k] (n d r s : ℕ) (U V : GL (Fin d) k)
    (hUV : ((U : Matrix (Fin d) (Fin d) k) - V).rank ≤ s)
    (hc : ∀ a b : ℕ, a + b ≤ n →
      (((U ^ a * V ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
        ((V ^ b * U ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ r) :
    ∀ j ≤ n, (((U ^ j : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
      ((V ^ j : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ 7510 * max r s :=
  fun j hj => thm_powers.2.1 k j d (max r s) U V (hUV.trans (le_max_right r s))
    fun a b hab => (hc a b (hab.trans hj)).trans (le_max_left r s)

theorem cor_int_tolerances (k : Type u) [Field k] (d r s : ℕ) (f : ℤ → GL (Fin d) k)
    (hdef : ∀ a b, ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ r)
    (h1 : ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ s) :
    (∀ j : ℤ, ((f j : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7512 * max r s) ∧
      ∀ j : ℕ, ((f j : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * max r s := by
  refine ⟨thm_powers.2.2 k d (max r s) f (fun a b => (hdef a b).trans (le_max_left r s))
    (h1.trans (le_max_right r s)), fun j => ?_⟩
  refine cor_prefix k j d r s (fun i => f i) (fun a b _ => ?_) ?_ j le_rfl
  · push_cast
    exact hdef a b
  · push_cast
    exact h1

theorem cor_prefix_closure {k : Type*} [Field k] {d : ℕ} (g : ℕ → GL (Fin d) k) (hg0 : g 0 = 1)
    {m h : ℕ} (hm : 16 ≤ m) (hmk : (m : k) ≠ 0)
    (hdef : ∀ a b, a + b ≤ m →
      ((g (a + b) : Matrix (Fin d) (Fin d) k) - g a * g b).rank ≤ h)
    (h1 : ((g 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h) :
    ∀ l ≤ m, ((g l : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7508 * h := by
  intro l hl
  have : NeZero (m : k) := ⟨hmk⟩
  set ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) m
  have hmL : (m : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).2 hmk
  set g' : ℕ → GL (Fin d) (AlgebraicClosure k) :=
    fun j => Units.map ι.mapMatrix.toMonoidHom (g j) with hg'
  have hrank : ∀ M : Matrix (Fin d) (Fin d) k, (M.map ι).rank = M.rank := B0163.rank_map_eq ι
  have hg'0 : g' 0 = 1 := by simp only [hg', hg0, map_one]
  have hg'def : ∀ a b, a + b ≤ m →
      ((g' (a + b) : Matrix (Fin d) (Fin d) (AlgebraicClosure k)) - g' a * g' b).rank ≤ h := by
    intro a b hab
    simp only [hg', B0163.units_map_val]
    rw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub ι), hrank]
    exact hdef a b hab
  have hone : ∀ M : Matrix (Fin d) (Fin d) k, M.map ι - 1 = (M - 1).map ι := fun M => by
    rw [Matrix.map_sub _ (map_sub ι), Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hg'1 : ((g' 1 : Matrix (Fin d) (Fin d) (AlgebraicClosure k)) - 1).rank ≤ h := by
    simp only [hg', B0163.units_map_val]
    rw [hone, hrank]
    exact h1
  have := B0163.rank_sub_one_le_of_primitiveRoot hm hmL hζ g' hg'0 hg'def hg'1 hl
  simp only [hg', B0163.units_map_val] at this
  rwa [hone, hrank] at this

end P0052
