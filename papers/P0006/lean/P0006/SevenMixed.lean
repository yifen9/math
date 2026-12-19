import P0006.Additions

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset Module

theorem sup_of_finrank {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {X Y : Submodule (ZMod 2) V}
    (h : finrank (ZMod 2) ↥(X ⊔ Y) = finrank (ZMod 2) X) : Y ≤ X := by
  rw [Submodule.eq_of_le_of_finrank_eq le_sup_left h.symm]
  exact le_sup_right

theorem inf_of_finrank {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {X Y : Submodule (ZMod 2) V}
    (h : finrank (ZMod 2) ↥(X ⊔ Y) = finrank (ZMod 2) X + finrank (ZMod 2) Y) :
    X ⊓ Y = ⊥ := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq X Y
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem fano_collapse {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (A B C D E F G : Submodule (ZMod 2) V) (hAB : A ⊓ B = ⊥) (hABC : (A ⊔ B) ⊓ C = ⊥)
    (hD : D ≤ A ⊔ B) (hE : E ≤ A ⊔ C) (hF : F ≤ B ⊔ C) (hGD : G ≤ C ⊔ D)
    (hGE : G ≤ B ⊔ E) (hFG : F ≤ A ⊔ G) : F ≤ D ⊔ E := by
  have two (x : V) : x + x = 0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have uniq (x y z : V) (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) (sum : x + y + z = 0) :
      x = 0 ∧ y = 0 ∧ z = 0 := by
    have z0 : z = 0 := by
      have mem : z ∈ (A ⊔ B) ⊓ C := ⟨by
        rw [show z = -(x + y) by rw [eq_neg_iff_add_eq_zero, add_comm, sum]]
        exact neg_mem (Submodule.add_mem_sup hx hy), hz⟩
      rw [hABC] at mem
      exact (Submodule.mem_bot _).mp mem
    subst z0
    have x0 : x = 0 := by
      have mem : x ∈ A ⊓ B := ⟨hx, by
        rw [show x = -y by rw [eq_neg_iff_add_eq_zero, ← add_zero (x + y), sum]]
        exact neg_mem hy⟩
      rw [hAB] at mem
      exact (Submodule.mem_bot _).mp mem
    subst x0
    exact ⟨rfl, by simpa using sum, rfl⟩
  intro f hf
  obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.mp (hFG hf)
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (hGD hg)
  obtain ⟨b, hb, e, he, hbe⟩ := Submodule.mem_sup.mp (hGE hg)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp (hD hd)
  obtain ⟨α', hα', γ, hγ, hαγ⟩ := Submodule.mem_sup.mp (hE he)
  obtain ⟨β', hβ', γ', hγ', hβγ⟩ := Submodule.mem_sup.mp (hF hf)
  subst hαβ hαγ hcd
  obtain ⟨u, -, w⟩ := uniq (α - α') (β - b) (c - γ) (sub_mem hα hα') (sub_mem hβ hb)
    (sub_mem hc hγ) (by
      rw [← neg_eq_zero, ← sub_eq_zero.mpr hbe]
      abel)
  obtain ⟨v, -, -⟩ := uniq (α + a) (β - β') (c - γ') (add_mem hα ha) (sub_mem hβ hβ')
    (sub_mem hc hγ') (by
      rw [← neg_eq_zero, ← sub_eq_zero.mpr hβγ]
      abel)
  have key : a + (c + (α + β)) = α + β + (α' + γ) := by
    rw [(sub_eq_zero.mp u).symm, (sub_eq_zero.mp w).symm,
      show a = -α by rw [eq_neg_iff_add_eq_zero, add_comm, v]]
    calc -α + (c + (α + β)) = -α + (c + (α + β)) + (α + α) := by rw [two, add_zero]
      _ = α + β + (α + c) := by abel
  rw [key]
  exact Submodule.add_mem_sup hd he

theorem seven_values (s : Finset (Fin 7)) :
    profile 2 (fun i : Fin 7 => kernels i.castSucc) s =
      (Witness.bits (s.map Fin.castSuccEmb) : ℝ) := by
  rw [← Witness.witnessEntropy_eq, ← profile_kernels]
  simp only [profile, Finset.inf_map]
  rfl

theorem prop_seven_mixed : ¬ IsProfile 2 (profile 2 fun i : Fin 7 => kernels i.castSucc) := by
  intro lin
  obtain ⟨V, addV, modV, finV, U, hU⟩ := dual_rank lin
  have rank (s : Finset (Fin 7)) (X : Submodule (ZMod 2) V) (hX : s.sup U = X) (k : ℕ)
      (hk : Witness.bits (s.map Fin.castSuccEmb) = k) : finrank (ZMod 2) ↥X = k := by
    subst hX
    have h := hU s
    rw [seven_values, hk, dim] at h
    exact_mod_cast h.symm
  have A := rank {0} (U 0) (by simp) 2 (by decide +kernel)
  have B := rank {1} (U 1) (by simp) 2 (by decide +kernel)
  have C := rank {2} (U 2) (by simp) 2 (by decide +kernel)
  have pair (i j : Fin 7)
      (hk : Witness.bits (({i, j} : Finset (Fin 7)).map Fin.castSuccEmb) = 4) :
      finrank (ZMod 2) ↥(U i ⊔ U j) = 4 :=
    rank {i, j} _ (by simp) 4 hk
  have triple (i j k : Fin 7) (r : ℕ)
      (hk : Witness.bits (({i, j, k} : Finset (Fin 7)).map Fin.castSuccEmb) = r) :
      finrank (ZMod 2) ↥(U i ⊔ U j ⊔ U k) = r :=
    rank {i, j, k} _ (by simp [sup_assoc]) r hk
  have AB := pair 0 1 (by decide +kernel)
  have hAB := inf_of_finrank (by rw [AB, A, B])
  have hABC := inf_of_finrank (by rw [triple 0 1 2 6 (by decide +kernel), AB, C])
  have hD := sup_of_finrank (by rw [triple 0 1 3 4 (by decide +kernel), AB])
  have hE := sup_of_finrank (by rw [triple 0 2 4 4 (by decide +kernel),
    pair 0 2 (by decide +kernel)])
  have hF := sup_of_finrank (by rw [triple 1 2 5 4 (by decide +kernel),
    pair 1 2 (by decide +kernel)])
  have hGD := sup_of_finrank (by rw [triple 2 3 6 4 (by decide +kernel),
    pair 2 3 (by decide +kernel)])
  have hGE := sup_of_finrank (by rw [triple 1 4 6 4 (by decide +kernel),
    pair 1 4 (by decide +kernel)])
  have hFG := sup_of_finrank (by rw [triple 0 6 5 4 (by decide +kernel),
    pair 0 6 (by decide +kernel)])
  have DEF := triple 3 4 5 5 (by decide +kernel)
  rw [sup_eq_left.mpr (fano_collapse _ _ _ _ _ _ _ hAB hABC hD hE hF hGD hGE hFG),
    pair 3 4 (by decide +kernel)] at DEF
  exact absurd DEF (by decide)

theorem prop_seven_mixed_prod (E : Type) [AddCommGroup E] [Finite E] :
    ¬ IsProfile 2
      (profile 2 fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) := by
  rw [show (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) =
    padded E (fun i : Fin 7 => kernels i.castSucc) from rfl, padded_profile]
  exact prop_seven_mixed

end P0006
