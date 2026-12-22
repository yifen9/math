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

theorem eq_zero_and_eq_zero_of_add_add_eq_zero {K V : Type} [Ring K] [AddCommGroup V]
    [Module K V] {A B C : Submodule K V} (hAB : A ⊓ B = ⊥) (hABC : (A ⊔ B) ⊓ C = ⊥) {x y z : V}
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) (sum : x + y + z = 0) : x = 0 ∧ z = 0 := by
  have z0 : z = 0 := by
    have mem : z ∈ (A ⊔ B) ⊓ C := ⟨by
      rw [show z = -(x + y) by rw [eq_neg_iff_add_eq_zero, add_comm, sum]]
      exact neg_mem (Submodule.add_mem_sup hx hy), hz⟩
    rw [hABC] at mem
    exact (Submodule.mem_bot _).mp mem
  subst z0
  have mem : x ∈ A ⊓ B := ⟨hx, by
    rw [show x = -y by rw [eq_neg_iff_add_eq_zero, ← add_zero (x + y), sum]]
    exact neg_mem hy⟩
  rw [hAB] at mem
  exact ⟨(Submodule.mem_bot _).mp mem, rfl⟩

theorem le_sup_of_fano_incidences_of_two_eq_zero {K V : Type} [DivisionRing K]
    [AddCommGroup V] [Module K V] (h2 : (2 : K) = 0)
    (A B C D E F G : Submodule K V) (hAB : A ⊓ B = ⊥) (hABC : (A ⊔ B) ⊓ C = ⊥)
    (hD : D ≤ A ⊔ B) (hE : E ≤ A ⊔ C) (hF : F ≤ B ⊔ C) (hGD : G ≤ C ⊔ D)
    (hGE : G ≤ B ⊔ E) (hFG : F ≤ A ⊔ G) : F ≤ D ⊔ E := by
  have two (x : V) : x + x = 0 := by
    rw [← two_smul K x, h2, zero_smul]
  intro f hf
  obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.mp (hFG hf)
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (hGD hg)
  obtain ⟨b, hb, e, he, hbe⟩ := Submodule.mem_sup.mp (hGE hg)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp (hD hd)
  obtain ⟨α', hα', γ, hγ, hαγ⟩ := Submodule.mem_sup.mp (hE he)
  obtain ⟨β', hβ', γ', hγ', hβγ⟩ := Submodule.mem_sup.mp (hF hf)
  subst hαβ hαγ hcd
  obtain ⟨u, w⟩ := eq_zero_and_eq_zero_of_add_add_eq_zero hAB hABC (sub_mem hα hα')
    (sub_mem hβ hb) (sub_mem hc hγ) (by
      rw [← neg_eq_zero, ← sub_eq_zero.mpr hbe]
      abel)
  obtain ⟨v, -⟩ := eq_zero_and_eq_zero_of_add_add_eq_zero hAB hABC (add_mem hα ha)
    (sub_mem hβ hβ') (sub_mem hc hγ') (by
      rw [← neg_eq_zero, ← sub_eq_zero.mpr hβγ]
      abel)
  have key : a + (c + (α + β)) = α + β + (α' + γ) := by
    rw [(sub_eq_zero.mp u).symm, (sub_eq_zero.mp w).symm,
      show a = -α by rw [eq_neg_iff_add_eq_zero, add_comm, v]]
    calc -α + (c + (α + β)) = -α + (c + (α + β)) + (α + α) := by rw [two, add_zero]
      _ = α + β + (α + c) := by abel
  rw [key]
  exact Submodule.add_mem_sup hd he

theorem le_sup_of_nonfano_incidences {K V : Type} [DivisionRing K] [AddCommGroup V]
    [Module K V] (h2 : (2 : K) ≠ 0) (A B C D E F G : Submodule K V) (hAB : A ⊓ B = ⊥)
    (hABC : (A ⊔ B) ⊓ C = ⊥) (hAD : A ≤ B ⊔ D) (hAE : A ≤ C ⊔ E) (hG : (C ⊔ D) ⊓ (B ⊔ E) ≤ G)
    (hGF : G ≤ A ⊔ F) (hF : F ≤ B ⊔ C) : A ≤ D ⊔ E ⊔ F := by
  intro a ha
  obtain ⟨b, hb, d, hd, hbd⟩ := Submodule.mem_sup.mp (hAD ha)
  obtain ⟨c, hc, e, he, hce⟩ := Submodule.mem_sup.mp (hAE ha)
  have xeq : d - c = -b + e := sub_eq_zero.mp (by
    rw [show d - c - (-b + e) = b + d - (c + e) by abel, hbd, hce, sub_self])
  have hx : d - c ∈ G := hG ⟨by
    rw [sub_eq_neg_add]
    exact Submodule.add_mem_sup (neg_mem hc) hd, by
    rw [xeq]
    exact Submodule.add_mem_sup (neg_mem hb) he⟩
  obtain ⟨a', ha', f, hf, haf⟩ := Submodule.mem_sup.mp (hGF hx)
  obtain ⟨b', hb', c', hc', hbc⟩ := Submodule.mem_sup.mp (hF hf)
  have aa := sub_eq_zero.mp (eq_zero_and_eq_zero_of_add_add_eq_zero hAB hABC (sub_mem ha' ha)
    (add_mem hb' hb) (add_mem hc' hc) (by
      rw [show a' - a + (b' + b) + (c' + c) = a' + f - (d - c) + (b' + c' - f) - (a - (b + d)) by
        abel, haf, hbc, hbd]
      simp)).1
  have two_a : (2 : K) • a = d + e - f := by
    rw [two_smul, show f = d - c - a' by rw [← haf]; abel, aa]
    exact sub_eq_zero.mp (by rw [show a + a - (d + e - (d - c - a)) = a - (c + e) by abel, hce,
      sub_self])
  have mem : (2 : K) • a ∈ D ⊔ E ⊔ F := by
    rw [two_a]
    exact sub_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hd))
      (Submodule.mem_sup_left (Submodule.mem_sup_right he))) (Submodule.mem_sup_right hf)
  have h := Submodule.smul_mem _ (2 : K)⁻¹ mem
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h

theorem profile_kernels_castSucc (s : Finset (Fin 7)) :
    profile 2 (fun i : Fin 7 => kernels i.castSucc) s =
      (Witness.bits (s.map Fin.castSuccEmb) : ℝ) := by
  rw [← Witness.witnessEntropy_eq, ← profile_kernels]
  simp only [profile, Finset.inf_map]
  rfl

theorem profile_prod_top {I G E : Type} [AddCommGroup G] [Finite G] [AddCommGroup E] [Finite E]
    (H : I → AddSubgroup G) : profile 2 (fun i => (H i).prod (⊤ : AddSubgroup E)) = profile 2 H :=
  padded_profile E H

theorem seven_not_rank (E : Type) [AddCommGroup E] [Finite E] :
    ¬ IsRankFunctionOn (Fin 7)
      (profile 2 fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) := by
  rw [profile_prod_top]
  rintro ⟨K, V, _, _, _, _, U, hU⟩
  have rank (s : Finset (Fin 7)) (X : Submodule K V) (hX : s.sup U = X) (k : ℕ)
      (hk : Witness.bits (s.map Fin.castSuccEmb) = k) : finrank K ↥X = k := by
    subst hX
    have h : profile 2 (fun i : Fin 7 => kernels i.castSucc) s = dim (s.sup U) := congrFun hU s
    rw [profile_kernels_castSucc, hk, dim] at h
    exact_mod_cast h.symm
  have A := rank {0} (U 0) (by simp) 2 (by decide +kernel)
  have B := rank {1} (U 1) (by simp) 2 (by decide +kernel)
  have C := rank {2} (U 2) (by simp) 2 (by decide +kernel)
  have pair (i j : Fin 7)
      (hk : Witness.bits (({i, j} : Finset (Fin 7)).map Fin.castSuccEmb) = 4) :
      finrank K ↥(U i ⊔ U j) = 4 :=
    rank {i, j} _ (by simp) 4 hk
  have triple (i j k : Fin 7) (r : ℕ)
      (hk : Witness.bits (({i, j, k} : Finset (Fin 7)).map Fin.castSuccEmb) = r) :
      finrank K ↥(U i ⊔ U j ⊔ U k) = r :=
    rank {i, j, k} _ (by simp [sup_assoc]) r hk
  have AB := pair 0 1 (by decide +kernel)
  have ABC := triple 0 1 2 6 (by decide +kernel)
  have DEF := triple 3 4 5 5 (by decide +kernel)
  have hAB := inf_eq_bot_of_finrank_sup_eq (by rw [AB, A, B])
  have hABC := inf_eq_bot_of_finrank_sup_eq (by rw [ABC, AB, C])
  have hF := le_of_finrank_sup_eq (by rw [triple 1 2 5 4 (by decide +kernel),
    pair 1 2 (by decide +kernel)])
  have hGD := le_of_finrank_sup_eq (by rw [triple 2 3 6 4 (by decide +kernel),
    pair 2 3 (by decide +kernel)])
  have hGE := le_of_finrank_sup_eq (by rw [triple 1 4 6 4 (by decide +kernel),
    pair 1 4 (by decide +kernel)])
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  · have hD := le_of_finrank_sup_eq (by rw [triple 0 1 3 4 (by decide +kernel), AB])
    have hE := le_of_finrank_sup_eq (by rw [triple 0 2 4 4 (by decide +kernel),
      pair 0 2 (by decide +kernel)])
    have hFG := le_of_finrank_sup_eq (by rw [triple 0 6 5 4 (by decide +kernel),
      pair 0 6 (by decide +kernel)])
    rw [sup_eq_left.mpr (le_sup_of_fano_incidences_of_two_eq_zero h2 _ _ _ _ _ _ _ hAB hABC hD
      hE hF hGD hGE hFG), pair 3 4 (by decide +kernel)] at DEF
    exact absurd DEF (by decide)
  have hAD := le_of_finrank_sup_eq (by rw [triple 1 3 0 4 (by decide +kernel),
    pair 1 3 (by decide +kernel)])
  have hAE := le_of_finrank_sup_eq (by rw [triple 2 4 0 4 (by decide +kernel),
    pair 2 4 (by decide +kernel)])
  have hGF := le_of_finrank_sup_eq (by rw [triple 0 5 6 4 (by decide +kernel),
    pair 0 5 (by decide +kernel)])
  have hBD := le_of_finrank_sup_eq (by rw [triple 0 3 1 4 (by decide +kernel),
    pair 0 3 (by decide +kernel)])
  have hCE := le_of_finrank_sup_eq (by rw [triple 0 4 2 4 (by decide +kernel),
    pair 0 4 (by decide +kernel)])
  have BCDE := rank {2, 3, 1, 4} (U 2 ⊔ U 3 ⊔ (U 1 ⊔ U 4)) (by simp [sup_assoc]) 6
    (by decide +kernel)
  have G := rank {6} (U 6) (by simp) 2 (by decide +kernel)
  have meet := Submodule.finrank_sup_add_finrank_inf_eq (U 2 ⊔ U 3) (U 1 ⊔ U 4)
  rw [BCDE, pair 2 3 (by decide +kernel), pair 1 4 (by decide +kernel)] at meet
  have hG := (Submodule.eq_of_le_of_finrank_eq (le_inf hGD hGE) (by omega)).ge
  have hA := le_sup_of_nonfano_incidences h2 _ _ _ _ _ _ _ hAB hABC hAD hAE hG hGF hF
  have hD : U 3 ≤ U 3 ⊔ U 4 ⊔ U 5 := le_sup_left.trans le_sup_left
  have hE : U 4 ≤ U 3 ⊔ U 4 ⊔ U 5 := le_sup_right.trans le_sup_left
  have le := Submodule.finrank_mono (sup_le (sup_le hA (hBD.trans (sup_le hA hD)))
    (hCE.trans (sup_le hA hE)))
  rw [ABC, DEF] at le
  omega

theorem seven_not_rank_two (E : Type) [AddCommGroup E] [Finite E] :
    ¬ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V)
      (_ : FiniteDimensional (ZMod 2) V) (U : Fin 7 → Submodule (ZMod 2) V),
      ∀ s, profile 2 (fun i : Fin 7 => (kernels i.castSucc).prod (⊤ : AddSubgroup E)) s =
        dim (s.sup U) := by
  rintro ⟨V, _, modV, finV, U, hU⟩
  exact seven_not_rank E ⟨ZMod 2, V, inferInstance, _, modV, finV, U, funext hU⟩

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
    have quot : Real.log ((Nat.card V : ℝ) / Nat.card ↥(U 0)) = Real.log 4 := by
      rw [Real.log_div pos1.ne' pos2.ne', log_four_eq_two_mul_log_two]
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
