import P0006.Cones

namespace P0006

open B0017 B0017.Statements B0017.Threshold Finset Module

theorem le_of_finrank_sup_eq {K V : Type} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {X Y : Submodule K V}
    (h : finrank K ↥(X ⊔ Y) = finrank K X) : Y ≤ X := by
  rw [Submodule.eq_of_le_of_finrank_eq le_sup_left h.symm]
  exact le_sup_right

theorem inf_eq_bot_of_finrank_sup_eq {K V : Type} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {X Y : Submodule K V}
    (h : finrank K ↥(X ⊔ Y) = finrank K X + finrank K Y) : X ⊓ Y = ⊥ := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq X Y
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem le_sup_of_fano_incidences {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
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

theorem profile_kernels_castSucc (s : Finset (Fin 7)) :
    profile 2 (fun i : Fin 7 => kernels i.castSucc) s =
      (Witness.bits (s.map Fin.castSuccEmb) : ℝ) := by
  rw [← Witness.witnessEntropy_eq, ← profile_kernels]
  simp only [profile, Finset.inf_map]
  rfl

theorem profile_prod_top {I G E : Type} [AddCommGroup G] [Finite G] [AddCommGroup E] [Finite E]
    (H : I → AddSubgroup G) : profile 2 (fun i => (H i).prod (⊤ : AddSubgroup E)) = profile 2 H :=
  padded_profile E H

theorem seven_not_rank_two (E : Type) [AddCommGroup E] [Finite E] :
    ¬ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin 7 → Submodule (ZMod 2) V),
      ∀ s, profile 2 (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) s =
        dim (s.sup U) := by
  rw [profile_prod_top]
  rintro ⟨V, addV, modV, finV, U, hU⟩
  have rank (s : Finset (Fin 7)) (X : Submodule (ZMod 2) V) (hX : s.sup U = X) (k : ℕ)
      (hk : Witness.bits (s.map Fin.castSuccEmb) = k) : finrank (ZMod 2) ↥X = k := by
    subst hX
    have h := hU s
    rw [profile_kernels_castSucc, hk, dim] at h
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
  have hAB := inf_eq_bot_of_finrank_sup_eq (by rw [AB, A, B])
  have hABC := inf_eq_bot_of_finrank_sup_eq (by rw [triple 0 1 2 6 (by decide +kernel), AB, C])
  have hD := le_of_finrank_sup_eq (by rw [triple 0 1 3 4 (by decide +kernel), AB])
  have hE := le_of_finrank_sup_eq (by rw [triple 0 2 4 4 (by decide +kernel),
    pair 0 2 (by decide +kernel)])
  have hF := le_of_finrank_sup_eq (by rw [triple 1 2 5 4 (by decide +kernel),
    pair 1 2 (by decide +kernel)])
  have hGD := le_of_finrank_sup_eq (by rw [triple 2 3 6 4 (by decide +kernel),
    pair 2 3 (by decide +kernel)])
  have hGE := le_of_finrank_sup_eq (by rw [triple 1 4 6 4 (by decide +kernel),
    pair 1 4 (by decide +kernel)])
  have hFG := le_of_finrank_sup_eq (by rw [triple 0 6 5 4 (by decide +kernel),
    pair 0 6 (by decide +kernel)])
  have DEF := triple 3 4 5 5 (by decide +kernel)
  rw [sup_eq_left.mpr (le_sup_of_fano_incidences _ _ _ _ _ _ _ hAB hABC hD hE hF hGD hGE hFG),
    pair 3 4 (by decide +kernel)] at DEF
  exact absurd DEF (by decide)

theorem prop_seven_mixed_prod (E : Type) [AddCommGroup E] [Finite E] :
    ¬ IsProfile 2
      (profile 2 fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) :=
  fun lin => seven_not_rank_two E (exists_rank_of_isProfile lin)

theorem prop_seven_mixed : ¬ IsProfile 2 (profile 2 fun i : Fin 7 => kernels i.castSucc) := by
  have h := prop_seven_mixed_prod PUnit
  rwa [profile_prod_top] at h

theorem seven_two_characteristics (E : Type) [AddCommGroup E] [Finite E]
    (hE : ∀ t : E, t + t = 0) :
    (∃ f g, IsProfile 2 f ∧ IsProfile 7 g ∧
      profile 2 (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) = f + g) ∧
    ¬ IsProfile 2 (profile 2 fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) ∧
    ¬ IsFiniteFieldProfileOn (Fin 7)
      (profile 2 fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) := by
  refine ⟨(mixed_iff _).mp ((R0052 E hE).1 7 le_rfl _), prop_seven_mixed_prod E, ?_⟩
  rw [profile_prod_top]
  rintro ⟨K, V, _, _, _, _, _, _, U, eq⟩
  have val : profile 2 (fun i : Fin 7 => kernels i.castSucc) {0} = 2 := by
    rw [profile_kernels_castSucc,
      show Witness.bits (({0} : Finset (Fin 7)).map Fin.castSuccEmb) = 2 by decide +kernel]
    norm_num
  rw [eq, profile, inf_singleton, Nat.cast_ofNat] at val
  have pos1 : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have pos2 : (0 : ℝ) < Nat.card ↥(U 0) := by exact_mod_cast Nat.card_pos
  have card : Nat.card V = 4 * Nat.card ↥(U 0) := by
    rw [div_eq_iff log_two_pos.ne'] at val
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have quot : Real.log ((Nat.card V : ℝ) / Nat.card ↥(U 0)) = Real.log 4 := by
      rw [Real.log_div pos1.ne' pos2.ne', h4]
      exact val
    have same := Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos pos1 pos2))
      (Set.mem_Ioi.mpr (by norm_num)) quot
    rw [div_eq_iff pos2.ne'] at same
    exact_mod_cast same
  have hK : 1 < Nat.card K := Finite.one_lt_card
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥(U 0))] at card
  have pb : 0 < Nat.card K ^ finrank K ↥(U 0) := pow_pos (by omega) _
  have ab : finrank K ↥(U 0) < finrank K V := by
    by_contra h
    have := Nat.pow_le_pow_right (by omega : Nat.card K > 0) (not_lt.mp h)
    omega
  have four : Nat.card K ^ (finrank K V - finrank K ↥(U 0)) = 4 := by
    apply Nat.eq_of_mul_eq_mul_left pb
    rw [← pow_add, Nat.add_sub_of_le ab.le, card, mul_comm]
  have qdvd : Nat.card K ∣ 4 := by
    rw [← four]
    exact dvd_pow_self _ (by omega)
  obtain ⟨k, hk⟩ := qdvd
  have z4 : ((4 : ℕ) : K) = 0 := by rw [hk, Nat.cast_mul, natCard_cast_eq_zero, zero_mul]
  have z2 : (2 : K) = 0 := mul_self_eq_zero.mp (by rw [← z4]; norm_num)
  have two : ∀ x : V, 2 • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, z2, zero_smul]
  exact prop_seven_mixed (by rw [eq]; exact of_exponent _ two)

theorem six_sharp (E : Type) [AddCommGroup E] [Finite E] :
    ¬ BinaryRecoding (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) :=
  fun r => prop_seven_mixed_prod E (recoding_profile r)

end P0006
