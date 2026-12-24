module

public import P0023.Theorems

@[expose] public section

namespace P0023

open B0074.Statements

universe u v w

section

variable {k : Type u} [Field k] {L : Type v} [AddCommGroup L] [Module k L]
  {M : Type w} [AddCommGroup M] [Module k M]

theorem cor_additive_approximation (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) :
    ∃ g : ℤ →+ (L →ₗ[k] M), ∀ j, (f j - g j).rank ≤ ((76 * r : ℕ) : Cardinal) :=
  ⟨zmultiplesHom (L →ₗ[k] M) (f 1), fun j => by
    rw [zmultiplesHom_apply]
    exact B0074.R0160 k L M r f hf j⟩

theorem cor_at_zero (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) : (f 0).rank ≤ r :=
  B0074.rank_at_zero_le hf

theorem cor_nonneg (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (N : ℕ) :
    (f N - (N : ℤ) • f 1).rank ≤ ((74 * r : ℕ) : Cardinal) := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0074.defect_sub_smul_eq]
    exact hf a b
  exact B0074.rank_natCast_le_74_mul h1 hd N

theorem cor_unit (r : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (N : ℕ) (hN2 : 2 ≤ N)
    (hNk : (N : k) ≠ 0) : (f N - (N : ℤ) • f 1).rank ≤ ((73 * r : ℕ) : Cardinal) := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [B0074.defect_sub_smul_eq]
    exact hf a b
  have hfin : (h N).rank < Cardinal.aleph0 :=
    (B0074.rank_natCast_le h1 hd N).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  obtain ⟨g, g1, gN, gd⟩ := B0074.exists_matrix_model h h1 hd N hn
  show (h N).rank ≤ _
  rw [hn]
  exact_mod_cast B0074.dim_le_of_periodic_model r hN2 hNk g g1 gN gd

theorem cor_rank_zero (f : ℤ → L →ₗ[k] M) :
    (∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ 0) ↔ ∀ j : ℤ, f j = j • f 1 := by
  have hz : ∀ g : L →ₗ[k] M, g.rank ≤ 0 ↔ g = 0 := fun g => by
    rw [nonpos_iff_eq_zero, LinearMap.rank, Submodule.rank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro hf j
    have hadd : ∀ a b : ℤ, f (a + b) = f a + f b := fun a b => by
      have e := (hz _).1 (hf a b)
      rw [sub_sub, sub_eq_zero] at e
      exact e
    simpa using map_zsmul (AddMonoidHom.mk' f hadd) j 1
  · intro hl a b
    exact (hz _).2 (by rw [hl (a + b), hl a, hl b, add_smul, sub_sub, sub_self])

theorem exists_matrix_model_interval {r : ℕ} (h : ℤ → L →ₗ[k] M) (h1 : h 1 = 0) (N : ℕ)
    (hd : ∀ a b : ℕ, a ≤ N → b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r) {n : ℕ}
    (hn : (h N).rank = n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) k, f 1 = 0 ∧ IsUnit (f N) ∧
      ∀ a b, a ≤ N → b ≤ N → (f (a + b) - f a - f b).rank ≤ r := by
  classical
  set R := LinearMap.range (h N) with hRdef
  have hR : Module.rank k R = n := hn
  have : Module.Finite k R := Module.finite_of_rank_eq_nat hR
  have hRn : Module.finrank k R = n := Module.finrank_eq_of_rank_eq hR
  obtain ⟨L', hL'⟩ := (LinearMap.ker (h N)).exists_isCompl
  obtain ⟨M', hM'⟩ := R.exists_isCompl
  let π : M →ₗ[k] R := R.projectionOnto M' hM'
  let φ : ℤ → L' →ₗ[k] R := fun a => π ∘ₗ h a ∘ₗ L'.subtype
  let e : L' ≃ₗ[k] R :=
    (Submodule.quotientEquivOfIsCompl _ _ hL').symm.trans (h N).quotKerEquivRange
  have he : ∀ x : L', φ N x = e x := by
    intro x
    have h2 : (e x : M) = h N x := by
      simp only [e, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
      rfl
    apply Subtype.ext
    rw [h2]
    show ((R.projectionOnto M' hM') (h N x) : M) = h N x
    rw [Submodule.projectionOnto_apply_of_mem_left hM' (LinearMap.mem_range_self _ _)]
  let bR : Module.Basis (Fin n) k R := Module.finBasisOfFinrankEq k R hRn
  let bL : Module.Basis (Fin n) k L' := bR.map e.symm
  refine ⟨fun a => LinearMap.toMatrix bL bR (φ a), ?_, ?_, ?_⟩
  · show LinearMap.toMatrix bL bR (φ ((1 : ℕ) : ℤ)) = 0
    have h0 : φ ((1 : ℕ) : ℤ) = 0 := by
      simp only [φ, Nat.cast_one, h1, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [h0, map_zero]
  · have hN1 : LinearMap.toMatrix bL bR (φ N) = 1 := by
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.map_apply, he, LinearEquiv.apply_symm_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    show IsUnit (LinearMap.toMatrix bL bR (φ N))
    rw [hN1]
    exact isUnit_one
  · intro a b ha hb
    show (LinearMap.toMatrix bL bR (φ ((a + b : ℕ) : ℤ)) - LinearMap.toMatrix bL bR (φ a) -
      LinearMap.toMatrix bL bR (φ b)).rank ≤ r
    rw [← map_sub, ← map_sub]
    have hφ : φ ((a + b : ℕ) : ℤ) - φ a - φ b = π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype := by
      simp only [φ, Nat.cast_add, LinearMap.comp_sub, LinearMap.sub_comp]
    rw [hφ, Matrix.rank_eq_finrank_range_toLin _ bR bL, Matrix.toLin_toMatrix]
    have hle : LinearMap.rank (π ∘ₗ (h (a + b) - h a - h b) ∘ₗ L'.subtype) ≤ r :=
      ((LinearMap.rank_comp_le_right _ π).trans (LinearMap.rank_comp_le_left _ _)).trans
        (hd a b ha hb)
    unfold LinearMap.rank at hle
    rw [← Module.finrank_eq_rank] at hle
    exact_mod_cast hle

theorem rank_le_interval {r : ℕ} {h : ℤ → L →ₗ[k] M} (h1 : h 1 = 0) {N : ℕ}
    (hd : ∀ a b : ℕ, a ≤ N → b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r) :
    ∀ j : ℕ, j ≤ N → (h j).rank ≤ (((j + 1) * r : ℕ) : Cardinal) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := hd 0 0 (Nat.zero_le N) (Nat.zero_le N)
    rw [Nat.cast_zero] at h0
    rw [Nat.cast_zero, Nat.zero_add, Nat.one_mul]
    have e : h 0 = -(h (0 + 0) - h 0 - h 0) := by
      rw [add_zero]
      abel
    rw [e, B0074.linearMap_rank_neg]
    exact h0
  | succ j ih =>
    intro hj
    have e : h ((j + 1 : ℕ) : ℤ) = h j + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, h1, Nat.cast_add, Nat.cast_one]
      abel
    calc (h ((j + 1 : ℕ) : ℤ)).rank
        = (h j + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ))).rank := by rw [← e]
      _ ≤ (h j).rank + (h ((j : ℤ) + ((1 : ℕ) : ℤ)) - h j - h ((1 : ℕ) : ℤ)).rank :=
          LinearMap.rank_add_le _ _
      _ ≤ (((j + 1) * r : ℕ) : Cardinal) + r :=
          add_le_add (ih (by omega)) (hd j 1 (by omega) (by omega))
      _ = (((j + 1 + 1) * r : ℕ) : Cardinal) := by
          push_cast
          ring

theorem cor_interval_nonneg (r N : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℕ, a ≤ N → b ≤ N → (f ((a : ℤ) + b) - f a - f b).rank ≤ r) :
    ∀ j : ℕ, j ≤ N → (f j - (j : ℤ) • f 1).rank ≤ ((74 * r : ℕ) : Cardinal) := by
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b : ℕ, a ≤ N → b ≤ N → (h ((a : ℤ) + b) - h a - h b).rank ≤ r :=
    fun a b ha hb => by
      show ((f ((a : ℤ) + b) - ((a : ℤ) + b) • f 1) - (f a - (a : ℤ) • f 1) -
        (f b - (b : ℤ) • f 1)).rank ≤ r
      rw [B0074.defect_sub_smul_eq]
      exact hf a b ha hb
  have step : ∀ i : ℕ, i + 1 ≤ N → (h ((i + 1 : ℕ) : ℤ)).rank ≤ (h i).rank + r := by
    intro i hi
    have e : h ((i + 1 : ℕ) : ℤ) = h i + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ)) := by
      rw [Nat.cast_one, h1, Nat.cast_add, Nat.cast_one]
      abel
    calc (h ((i + 1 : ℕ) : ℤ)).rank
        = (h i + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ))).rank := by rw [← e]
      _ ≤ (h i).rank + (h ((i : ℤ) + ((1 : ℕ) : ℤ)) - h i - h ((1 : ℕ) : ℤ)).rank :=
          LinearMap.rank_add_le _ _
      _ ≤ (h i).rank + r := add_le_add le_rfl (hd i 1 (by omega) (by omega))
  have h73 : ∀ i : ℕ, 1 ≤ i → i ≤ N → (i : k) ≠ 0 →
      (h i).rank ≤ ((73 * r : ℕ) : Cardinal) := by
    intro i hi1 hiN hik
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      rw [Nat.cast_one, h1, LinearMap.rank_zero]
      exact zero_le
    · have hd' : ∀ a b : ℕ, a ≤ i → b ≤ i → (h ((a : ℤ) + b) - h a - h b).rank ≤ r :=
        fun a b ha hb => hd a b (by omega) (by omega)
      have hfin : (h i).rank < Cardinal.aleph0 :=
        (rank_le_interval h1 hd' i le_rfl).trans_lt Cardinal.natCast_lt_aleph0
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      obtain ⟨g, g1, gN, gd⟩ := exists_matrix_model_interval h h1 i hd' hn
      rw [hn]
      exact_mod_cast B0074.dim_le_of_periodic_model r hi hik g g1 gN gd
  intro j hj
  show (h j).rank ≤ _
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 := rank_le_interval h1 hd 0 (Nat.zero_le N)
    rw [Nat.zero_add, Nat.one_mul] at h0
    exact h0.trans (by exact_mod_cast (by omega : r ≤ 74 * r))
  · by_cases hjk : (j : k) = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hik : (i : k) ≠ 0 := by
        intro hi0
        rw [Nat.cast_add, Nat.cast_one, hi0, zero_add] at hjk
        exact one_ne_zero hjk
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact (hik Nat.cast_zero).elim
        · exact hi
      calc (h ((i + 1 : ℕ) : ℤ)).rank ≤ (h i).rank + r := step i hj
        _ ≤ ((73 * r : ℕ) : Cardinal) + r := add_le_add (h73 i hi1 (by omega) hik) le_rfl
        _ = ((74 * r : ℕ) : Cardinal) := by
            push_cast
            ring
    · exact (h73 j (by omega) hj hjk).trans (by exact_mod_cast (by omega : 73 * r ≤ 74 * r))

theorem cor_interval (r N : ℕ) (f : ℤ → L →ₗ[k] M)
    (hf : ∀ a b : ℤ, |a| ≤ N → |b| ≤ N → (f (a + b) - f a - f b).rank ≤ r) :
    ∀ j : ℤ, |j| ≤ N → (f j - j • f 1).rank ≤ ((76 * r : ℕ) : Cardinal) := by
  have hpos := cor_interval_nonneg r N f fun a b ha hb =>
    hf a b (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
  have h0 : (f 0).rank ≤ r := by
    have e0 : f 0 = -(f (0 + 0) - f 0 - f 0) := by
      rw [add_zero]
      abel
    rw [e0, B0074.linearMap_rank_neg]
    exact hf 0 0 (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
  intro j hj
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have hn : n ≤ N := by
      have := (abs_le.1 hj).2
      omega
    exact (hpos n hn).trans (by exact_mod_cast (by omega : 74 * r ≤ 76 * r))
  · have hn : n ≤ N := by
      have := (abs_le.1 hj).1
      omega
    have e : f (-(n : ℤ)) - (-(n : ℤ)) • f 1 =
        f 0 - (f n - (n : ℤ) • f 1) - (f (-(n : ℤ) + n) - f (-(n : ℤ)) - f n) := by
      rw [neg_add_cancel, neg_smul]
      abel
    rw [e]
    calc _ ≤ (f 0 - (f n - (n : ℤ) • f 1)).rank +
          (f (-(n : ℤ) + n) - f (-(n : ℤ)) - f n).rank := B0074.linearMap_rank_sub_le _ _
      _ ≤ ((f 0).rank + (f n - (n : ℤ) • f 1).rank) + r :=
          add_le_add (B0074.linearMap_rank_sub_le _ _)
            (hf _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩))
      _ ≤ (r + ((74 * r : ℕ) : Cardinal)) + r := add_le_add (add_le_add h0 (hpos n hn)) le_rfl
      _ = ((76 * r : ℕ) : Cardinal) := by
          push_cast
          ring

end

theorem cor_matrix {k : Type u} [Field k] {p q : Type v} [Fintype p] [Fintype q]
    [DecidableEq q] (r : ℕ) (f : ℤ → Matrix p q k)
    (hf : ∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) (j : ℤ) :
    (f j - j • f 1).rank ≤ 76 * r := by
  have e : ∀ A : Matrix p q k, (Matrix.toLin' A).rank = (A.rank : Cardinal) := fun A => by
    rw [Matrix.toLin'_apply', Matrix.rank, LinearMap.rank, Module.finrank_eq_rank]
  have hg : ∀ a b : ℤ, (Matrix.toLin' (f (a + b)) - Matrix.toLin' (f a) -
      Matrix.toLin' (f b)).rank ≤ r := fun a b => by
    have e2 : Matrix.toLin' (f (a + b) - f a - f b) =
        Matrix.toLin' (f (a + b)) - Matrix.toLin' (f a) - Matrix.toLin' (f b) := by
      rw [map_sub, map_sub]
    rw [← e2, e]
    exact_mod_cast hf a b
  have h := B0074.R0160 k (q → k) (p → k) r (fun a => Matrix.toLin' (f a)) hg j
  have h' : (Matrix.toLin' (f j) - j • Matrix.toLin' (f 1)).rank ≤
      ((76 * r : ℕ) : Cardinal) := h
  have e2 : Matrix.toLin' (f j - j • f 1) = Matrix.toLin' (f j) - j • Matrix.toLin' (f 1) := by
    rw [map_sub, map_zsmul]
  rw [← e2, e] at h'
  exact_mod_cast h'

theorem cor_cyclic {K : Type u} [Field K] {N : ℕ} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {α β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : ZMod N → Matrix α β K) {ρ : ℕ} (hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ ρ)
    (c : ZMod N) : (F c).rank ≤ 37 * ρ := by
  let b : Fin (6 + 6) → ℤ := fun v => if v = 0 then (c.val : ℤ) else 0
  obtain ⟨D, _, _, _, X, hX⟩ := B0074.exists_prism_permutation_solution (m := N)
    ⟨B0074.k33Tail, B0074.k33Head, B0074.k33_isSimple, B0074.k33_triangleFree,
      B0074.k33_three_le_degree⟩ (fun _ => false) b
  rw [B0074.prismIncidence_false] at hX
  have hU := hX.centralizer_shift.map
    (B0074.monomialHom (K := K) hζ.pow_eq_one).toHomUnits
  have hl := B0074.prism_loopless (t := B0074.k33Tail) (h := B0074.k33Head)
    B0074.k33_isSimple.1
  have key := B0074.rank_sum_le_of_solution hζ F hF (prismTail B0074.k33Tail)
    (prismHead B0074.k33Head) hl B0074.k33_prism_head_surjective _ (fun v => (b v : ZMod N))
    hU.pow_x
    (fun v j l hj hl' => hU.comm v j l (B0074.incidence_ne_zero hl hj)
      (B0074.incidence_ne_zero hl hl'))
    (fun v => by
      rw [hU.row v, ← map_zpow, MonoidHom.coe_toHomUnits, B0074.monomialHom_apply,
        Subgroup.coe_zpow]
      change B0074.monomialMatrix ζ (B0074.shift D N ^ b v) = _
      rw [B0074.shift_zpow, B0074.monomialMatrix_shiftHom, toAdd_ofAdd])
  rw [B0074.k33_prism_sum_degree] at key
  have hb0 : ((b 0 : ℤ) : ZMod N) = c := by
    simp [b]
  have hsum : ∑ v, F (b v : ZMod N) = F c + (11 : K) • F 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e : ∀ v ∈ Finset.univ.erase (0 : Fin (6 + 6)), F (b v : ZMod N) = F 0 := fun v hv => by
      simp [b, Finset.ne_of_mem_erase hv]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, hb0]
    simp
  have h0 : (F 0).rank ≤ ρ := by
    have e0 : F 0 = -(F (0 + 0) - F 0 - F 0) := by
      rw [add_zero]
      abel
    rw [e0, B0074.rank_neg]
    exact hF 0 0
  have h2 : F c = ∑ v, F (b v : ZMod N) - (11 : K) • F 0 := by
    rw [hsum, add_sub_cancel_right]
  have h3 := (B0074.rank_sub_le (∑ v, F (b v : ZMod N)) ((11 : K) • F 0)).trans
    (add_le_add key ((B0074.rank_smul_le (11 : K) (F 0)).trans h0))
  rw [← h2] at h3
  omega

end P0023
