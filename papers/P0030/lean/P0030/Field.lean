module

public import P0030.Coefficient
public import B0074
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

namespace P0030

open B0074.Statements

noncomputable section

universe u v w w'

theorem rank_le_of_cyclic_zero {K : Type u} [Field K] {N : ℕ} [NeZero N] {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {α β : Type v} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (F : ZMod N → Matrix α β K) (hF0 : F 0 = 0) {ρ : ℕ}
    (hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ ρ) (c : ZMod N) : (F c).rank ≤ 36 * ρ := by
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
  have hsum : ∑ v, F (b v : ZMod N) = F c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e : ∀ v ∈ Finset.univ.erase (0 : Fin (6 + 6)), F (b v : ZMod N) = 0 := fun v hv => by
      simp [b, Finset.ne_of_mem_erase hv, hF0]
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero, add_zero, hb0]
  rw [hsum] at key
  omega

theorem rank_le_rank_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {α β : Type*}
    [Fintype α] [Fintype β] (A : Matrix α β K) : A.rank ≤ (A.map φ).rank := by
  classical
  obtain ⟨S, T, hST⟩ := B0074.exists_mul_mul_eq_one A
  have h : S.map φ * A.map φ * T.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hST, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h2 := Matrix.rank_one (n := Fin A.rank) (R := L)
  rw [← h, Fintype.card_fin] at h2
  rw [← h2]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem cor_cyclic_zero {K : Type u} [Field K] {N : ℕ} (hN : (N : K) ≠ 0)
    {α β : Type v} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : ZMod N → Matrix α β K) (hF0 : F 0 = 0) {ρ : ℕ}
    (hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ ρ) (c : ZMod N) : (F c).rank ≤ 36 * ρ := by
  have : NeZero N := ⟨fun h0 => hN (by rw [h0, Nat.cast_zero])⟩
  have : NeZero (N : K) := ⟨hN⟩
  let φ := algebraMap K (CyclotomicField N K)
  refine (rank_le_rank_map φ (F c)).trans
    (rank_le_of_cyclic_zero (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K))
      (fun a => (F a).map φ) (by rw [hF0, Matrix.map_zero _ (map_zero φ)]) (fun a c => ?_) c)
  have e : (F (a + c)).map φ - (F a).map φ - (F c).map φ = (F (a + c) - F a - F c).map φ := by
    ext i j
    simp
  rw [e]
  exact (B0074.rank_map_le φ _).trans (hF a c)

section

variable {G : Type u} [Group G] [Fintype G] {k : Type v} [Field k] {V : Type w}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {W : Type w'} [AddCommGroup W]
  [Module k W] [FiniteDimensional k W]

theorem uniform_of_field (hG : (Fintype.card G : k) ≠ 0) (s : ℕ) (B : G → V →ₗ[k] W)
    (hB1 : B 1 = 0)
    (hBd : ∀ g h, Module.finrank k (LinearMap.range (B (g * h) - B g - B h)) ≤ s) (h : G) :
    Module.finrank k (LinearMap.range (B h)) ≤ 36 * s := by
  classical
  have hmk : ((orderOf h : ℕ) : k) ≠ 0 := by
    obtain ⟨t, ht⟩ := orderOf_dvd_card (x := h)
    intro h0
    apply hG
    rw [ht, Nat.cast_mul, h0, zero_mul]
  have : NeZero (orderOf h) := ⟨(orderOf_pos h).ne'⟩
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  let M : ZMod (orderOf h) → Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k V)) k :=
    fun c => LinearMap.toMatrix bV bW (B (h ^ c.val))
  have hr : ∀ f : V →ₗ[k] W,
      (LinearMap.toMatrix bV bW f).rank = Module.finrank k (LinearMap.range f) := fun f => by
    rw [Matrix.rank_eq_finrank_range_toLin _ bW bV, Matrix.toLin_toMatrix]
  have hM0 : M 0 = 0 := by
    simp only [M, ZMod.val_zero, pow_zero, hB1, map_zero]
  have hMd : ∀ a c, (M (a + c) - M a - M c).rank ≤ s := by
    intro a c
    have e : h ^ (a + c).val = h ^ a.val * h ^ c.val := by
      rw [ZMod.val_add, pow_mod_orderOf, pow_add]
    simp only [M]
    rw [e, ← map_sub, ← map_sub, hr]
    exact hBd _ _
  have key := cor_cyclic_zero hmk M hM0 hMd 1
  have h1 : M 1 = LinearMap.toMatrix bV bW (B h) := by
    simp only [M]
    rw [ZMod.val_one_eq_one_mod, pow_mod_orderOf, pow_one]
  rw [h1, hr] at key
  exact key

theorem cor_mean_rank_219 (hG : (Fintype.card G : k) ≠ 0) (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      219 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) :=
  (mean_rank_le_of_uniform 36 F fun s B hB1 hBd => uniform_of_field hG s B hB1 hBd).trans_eq
    (by norm_num)

theorem cor_mean_rank_225 (hG : (Fintype.card G : k) ≠ 0) (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      225 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) :=
  (cor_mean_rank_219 hG F).trans (Nat.mul_le_mul_right _ (by norm_num))

end

end

end P0030
