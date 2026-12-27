module

public import P0032.Lists

@[expose] public section

namespace P0032

open Module B0037 B0037.Statements

noncomputable section

universe u

variable {K : Type u} [Field K]

theorem pow_dim (x : K) (k : ℕ) : ((kmod2 x).pow k).dim = 2 * k := by
  show finrank K (Fin k → Fin 2 → K) = 2 * k
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  exact Nat.mul_comm _ _

theorem kel_pow_smul (x : K) (k : ℕ) (v : ((kmod2 x).pow k).carrier) :
    kel (0 : K) 0 0 1 • v = x • (kel (0 : K) 1 0 0 • v) := by
  funext j
  show kel (0 : K) 0 0 1 • v j = x • (kel (0 : K) 1 0 0 • v j)
  rw [kel_smul, kel_smul]
  funext i
  change _ = x * (![0 * v j 0, (1 + x * 0) * v j 0 + 0 * v j 1] : Fin 2 → K) i
  fin_cases i <;> simp

theorem finrank_le_of_iso {x y : K} (hxy : x ≠ y) (k : ℕ)
    (P : Submodule ↥(kronecker K 2) ((kmod2 x).pow k).carrier)
    (Q : Submodule ↥(kronecker K 2) ((kmod2 y).pow k).carrier)
    (φ : P ≃ₗ[↥(kronecker K 2)] Q) : finrank K P ≤ k := by
  have hzero : ∀ p : P, ∀ j, (p : ((kmod2 x).pow k).carrier) j 0 = 0 := by
    intro p j
    have hb : φ (kel (0 : K) 1 0 0 • p) = 0 := by
      have h1 : φ (kel (0 : K) 0 0 1 • p) = x • φ (kel (0 : K) 1 0 0 • p) := by
        have h0 : kel (0 : K) 0 0 1 • p = x • (kel (0 : K) 1 0 0 • p) :=
          Subtype.ext (kel_pow_smul x k p)
        rw [h0]
        exact (φ.restrictScalars K).map_smul x _
      have h2 : φ (kel (0 : K) 0 0 1 • p) = y • φ (kel (0 : K) 1 0 0 • p) := by
        rw [φ.map_smul, φ.map_smul]
        exact Subtype.ext (kel_pow_smul y k (φ p))
      have h3 : (x - y) • φ (kel (0 : K) 1 0 0 • p) = 0 := by
        rw [sub_smul, ← h1, ← h2, sub_self]
      exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hxy)
    have hb' : kel (0 : K) 1 0 0 • p = 0 := φ.map_eq_zero_iff.mp hb
    have h4 : (kel (0 : K) 1 0 0 • ((p : ((kmod2 x).pow k).carrier) j) : (kmod2 x).carrier) = 0 :=
      congrArg (fun z : P => (z : ((kmod2 x).pow k).carrier) j) hb'
    rw [kel_smul] at h4
    have h5 : _ = (0 : K) := congrFun h4 1
    simpa using h5
  let g : P →ₗ[K] (Fin k → K) :=
    { toFun := fun z j => (z : ((kmod2 x).pow k).carrier) j 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := by
    intro z z' h
    apply Subtype.ext
    funext j i
    fin_cases i
    · exact (hzero z j).trans (hzero z' j).symm
    · exact congrFun h j
  calc finrank K P ≤ finrank K (Fin k → K) := LinearMap.finrank_le_finrank_of_injective hg
    _ = k := Module.finrank_fin_fun K

theorem pow_not_close {x y : K} (hxy : x ≠ y) {k : ℕ} (hk : 0 < k) :
    ¬ EpsClose (1 / 4) ((kmod2 x).pow k) ((kmod2 y).pow k) := by
  rintro ⟨P, Q, ⟨φ⟩, hP, -⟩
  have h1 := finrank_le_of_iso hxy k P Q φ
  rw [pow_dim] at hP
  have h2 : ((finrank K P : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hP
  linarith

theorem hyperfinite_pows :
    Hyperfinite (Set.range fun p : K × ℕ => (kmod2 p.1).pow p.2) := by
  intro η hη
  refine ⟨2, ?_⟩
  rintro _ ⟨⟨x, k⟩, rfl⟩
  let A : Fin 1 → FinMod.{u, u, u} K ↥(kronecker K 2) := fun _ => kmod2 x
  obtain ⟨s', P, hind, hP, hsum⟩ := blocks_of_injective A (fun _ : Fin k => (0 : Fin 1))
    ((kmod2 x).pow k) LinearMap.id Function.injective_id
  refine ⟨s', P, hind, fun i => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hP i
    exact hc.trans (kmod2_dim x).le
  · have h3 : finrank K ↥(LinearMap.range (LinearMap.id :
        (Fin k → (kmod2 x).carrier) →ₗ[↥(kronecker K 2)] (Fin k → (kmod2 x).carrier))) =
          2 * k := by
      rw [LinearMap.range_id, finrank_top_restrictScalars]
      exact pow_dim x k
    have h4 := le_trans h3.symm.le hsum
    show (1 - η) * (((kmod2 x).pow k).dim : ℝ) ≤ finrank K ↥(⨆ i, P i)
    rw [pow_dim]
    have h5 : ((2 * k : ℕ) : ℝ) ≤ finrank K ↥(⨆ i, P i) := by exact_mod_cast h4
    have h0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem exists_ne_normRank_eq [Infinite K] (t : ℕ) (T : Fin t → Mat ↥(kronecker K 2)) :
    ∃ x y : K, x ≠ y ∧ ∀ i, normRank (kmod2 x) (T i) = normRank (kmod2 y) (T i) := by
  let f : K → ∀ i : Fin t, Fin (((T i).1 + 1) * 2 + 1) := fun x i =>
    ⟨rankOn K (kmod2 x).carrier (T i).2.2, by
      have := rankOn_le_rows (K := K) (M := (kmod2 x).carrier) (T i).2.2
      rw [Fintype.card_fin, show finrank K (kmod2 x).carrier = 2 from kmod2_dim x] at this
      omega⟩
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨x, y, hxy, fun i => ?_⟩
  have h := congrArg Fin.val (congrFun hf i)
  have h' : rankOn K (kmod2 x).carrier (T i).2.2 = rankOn K (kmod2 y).carrier (T i).2.2 := h
  rw [normRank_eq, normRank_eq, kmod2_dim, kmod2_dim, h']

theorem cor_infinite_pow (K : Type u) [Field K] [Infinite K] :
    ∃ H : Set (FinMod.{u, u, u} K ↥(kronecker K 2)), Hyperfinite H ∧ ∀ k : ℕ, 0 < k →
      (∀ (t : ℕ) (T : Fin t → Mat ↥(kronecker K 2)), ∃ M ∈ H, ∃ N ∈ H,
        M.dim = 2 * k ∧ N.dim = 2 * k ∧ (∀ i, normRank M (T i) = normRank N (T i)) ∧
        ¬ EpsClose (1 / 4) M N) ∧
      ∀ d : MetricSpace (Syl ↥(kronecker K 2)),
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))) →
        ∀ δ : ℝ, 0 < δ → ∃ M ∈ H, ∃ N ∈ H, ∃ x y : Syl ↥(kronecker K 2),
          M.dim = 2 * k ∧ N.dim = 2 * k ∧ x.1 = normRank M ∧ y.1 = normRank N ∧
          @dist _ d.toDist x y < δ ∧ ¬ EpsClose (1 / 4) M N := by
  refine ⟨_, hyperfinite_pows, fun k hk => ⟨fun t T => ?_, fun d hd δ hδ => ?_⟩⟩
  · obtain ⟨x, y, hxy, heq⟩ := exists_ne_normRank_eq t T
    refine ⟨(kmod2 x).pow k, ⟨(x, k), rfl⟩, (kmod2 y).pow k, ⟨(y, k), rfl⟩, pow_dim x k,
      pow_dim y k, fun i => ?_, pow_not_close hxy hk⟩
    rw [normRank_pow (kmod2 x) hk, normRank_pow (kmod2 y) hk]
    exact heq i
  · let p : K → Syl ↥(kronecker K 2) := fun x =>
      ⟨normRank (kmod2 x), normRank_isSylvester _ (by rw [kmod2_dim]; norm_num)⟩
    obtain ⟨x, y, hxy, hd'⟩ := exists_close_pair d hd isCompact_sylBox p
      (fun x => normRank_mem_box (kmod2 x)) hδ
    exact ⟨(kmod2 x).pow k, ⟨(x, k), rfl⟩, (kmod2 y).pow k, ⟨(y, k), rfl⟩, p x, p y,
      pow_dim x k, pow_dim y k, (normRank_pow (kmod2 x) hk).symm,
      (normRank_pow (kmod2 y) hk).symm, hd', pow_not_close hxy hk⟩

theorem pow_not_close_lt {x y : K} (hxy : x ≠ y) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : ε < 1 / 2) : ¬ EpsClose ε ((kmod2 x).pow k) ((kmod2 y).pow k) := by
  rintro ⟨P, Q, ⟨φ⟩, hP, -⟩
  have h1 := finrank_le_of_iso hxy k P Q φ
  rw [pow_dim] at hP
  have h2 : ((finrank K P : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hP
  nlinarith

theorem cor_infinite_pow_lt (K : Type u) [Field K] [Infinite K] :
    ∃ H : Set (FinMod.{u, u, u} K ↥(kronecker K 2)), Hyperfinite H ∧ ∀ ε : ℝ, ε < 1 / 2 →
      ∀ k : ℕ, 0 < k →
      (∀ (t : ℕ) (T : Fin t → Mat ↥(kronecker K 2)), ∃ M ∈ H, ∃ N ∈ H,
        M.dim = 2 * k ∧ N.dim = 2 * k ∧ (∀ i, normRank M (T i) = normRank N (T i)) ∧
        ¬ EpsClose ε M N) ∧
      ∀ d : MetricSpace (Syl ↥(kronecker K 2)),
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))) →
        ∀ δ : ℝ, 0 < δ → ∃ M ∈ H, ∃ N ∈ H, ∃ x y : Syl ↥(kronecker K 2),
          M.dim = 2 * k ∧ N.dim = 2 * k ∧ x.1 = normRank M ∧ y.1 = normRank N ∧
          @dist _ d.toDist x y < δ ∧ ¬ EpsClose ε M N := by
  refine ⟨_, hyperfinite_pows, fun ε hε k hk => ⟨fun t T => ?_, fun d hd δ hδ => ?_⟩⟩
  · obtain ⟨x, y, hxy, heq⟩ := exists_ne_normRank_eq t T
    refine ⟨(kmod2 x).pow k, ⟨(x, k), rfl⟩, (kmod2 y).pow k, ⟨(y, k), rfl⟩, pow_dim x k,
      pow_dim y k, fun i => ?_, pow_not_close_lt hxy hk hε⟩
    rw [normRank_pow (kmod2 x) hk, normRank_pow (kmod2 y) hk]
    exact heq i
  · let p : K → Syl ↥(kronecker K 2) := fun x =>
      ⟨normRank (kmod2 x), normRank_isSylvester _ (by rw [kmod2_dim]; norm_num)⟩
    obtain ⟨x, y, hxy, hd'⟩ := exists_close_pair d hd isCompact_sylBox p
      (fun x => normRank_mem_box (kmod2 x)) hδ
    exact ⟨(kmod2 x).pow k, ⟨(x, k), rfl⟩, (kmod2 y).pow k, ⟨(y, k), rfl⟩, p x, p y,
      pow_dim x k, pow_dim y k, (normRank_pow (kmod2 x) hk).symm,
      (normRank_pow (kmod2 y) hk).symm, hd', pow_not_close_lt hxy hk hε⟩

def sinkSub (x : K) (k : ℕ) : Submodule ↥(kronecker K 2) ((kmod2 x).pow k).carrier where
  carrier := {v | ∀ j, v j 0 = 0}
  add_mem' {a b} ha hb j := by
    show a j 0 + b j 0 = 0
    rw [ha j, hb j, add_zero]
  zero_mem' _ := rfl
  smul_mem' A {v} hv j := by
    show (A • v j : (kmod2 x).carrier) 0 = 0
    rw [kmod2_smul]
    simp [kron2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv j]

theorem sink_smul_eq (x y : K) (A : ↥(kronecker K 2)) (v : (kmod2 x).carrier) (hv : v 0 = 0) :
    @Eq (Fin 2 → K) (A • v) (A • (id v : (kmod2 y).carrier)) := by
  rw [kmod2_smul, kmod2_smul]
  show (kron2Mat K x A).mulVec v = (kron2Mat K y A).mulVec v
  funext i
  fin_cases i <;> simp [kron2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]

def sinkEquiv (x y : K) (k : ℕ) : sinkSub x k ≃ₗ[↥(kronecker K 2)] sinkSub y k where
  toFun v := ⟨fun j => v.1 j, fun j => v.2 j⟩
  invFun v := ⟨fun j => v.1 j, fun j => v.2 j⟩
  map_add' a b := by
    apply Subtype.ext
    funext j i
    show a.1 j i + b.1 j i = a.1 j i + b.1 j i
    rfl
  map_smul' A v := by
    apply Subtype.ext
    funext j
    exact sink_smul_eq x y A (v.1 j) (v.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem le_finrank_sinkSub (x : K) (k : ℕ) : k ≤ finrank K (sinkSub x k) := by
  let g : sinkSub x k →ₗ[K] (Fin k → K) :=
    { toFun := fun v j => (v : ((kmod2 x).pow k).carrier) j 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Surjective g := fun c => ⟨⟨fun j => ![0, c j], fun _ => rfl⟩, rfl⟩
  have h1 := LinearMap.finrank_range_le g
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, Module.finrank_fin_fun] at h1
  exact h1

theorem pow_close_half (x y : K) (k : ℕ) :
    EpsClose (1 / 2) ((kmod2 x).pow k) ((kmod2 y).pow k) := by
  refine ⟨sinkSub x k, sinkSub y k, ⟨sinkEquiv x y k⟩, ?_, ?_⟩
  · rw [pow_dim]
    have h : (k : ℝ) ≤ finrank K (sinkSub x k) := by exact_mod_cast le_finrank_sinkSub x k
    push_cast
    linarith
  · rw [pow_dim]
    have h : (k : ℝ) ≤ finrank K (sinkSub y k) := by exact_mod_cast le_finrank_sinkSub y k
    push_cast
    linarith

end

end P0032
