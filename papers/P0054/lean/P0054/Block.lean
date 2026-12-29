module

public import B0165
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace P0054

open B0165 Finset Module LinearMap Real Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

def blockAdjacency (E : L → R → Prop) : Matrix (L ⊕ R) (L ⊕ R) ℝ :=
  Matrix.fromBlocks 0 (biadjacency E) (biadjacency E).transpose 0

omit [Fintype L] [Fintype R] in
theorem isHermitian_blockAdjacency (E : L → R → Prop) : (blockAdjacency E).IsHermitian :=
  Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
    (Matrix.conjTranspose_eq_transpose_of_trivial _) Matrix.isHermitian_zero

def blockEigenvalues (E : L → R → Prop) : Fin (Fintype.card (L ⊕ R)) → ℝ :=
  (isHermitian_blockAdjacency E).eigenvalues₀

theorem block_antitone (E : L → R → Prop) : Antitone (blockEigenvalues E) :=
  Matrix.IsHermitian.eigenvalues₀_antitone _

def joinMap (E : L → R → Prop) (s : ℝ) :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ (L ⊕ R) :=
  Matrix.toEuclideanLin (Matrix.fromRows 1 (s⁻¹ • (biadjacency E).transpose))

variable {E : L → R → Prop}

theorem block_apply_inl (v : EuclideanSpace ℝ (L ⊕ R)) (x : L) :
    Matrix.toEuclideanLin (blockAdjacency E) v (Sum.inl x) =
      ∑ y, biadjacency E x y * v (Sum.inr y) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockAdjacency, Fintype.sum_sum_type]

theorem block_apply_inr (v : EuclideanSpace ℝ (L ⊕ R)) (y : R) :
    Matrix.toEuclideanLin (blockAdjacency E) v (Sum.inr y) =
      ∑ x, biadjacency E x y * v (Sum.inl x) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockAdjacency, Fintype.sum_sum_type]

theorem adjoint_gramMap_apply (g : EuclideanSpace ℝ R) (x : L) :
    adjoint (gramMap E) g x = ∑ y, biadjacency E x y * g y := by
  show adjoint (Matrix.toEuclideanLin (biadjacency E).transpose) g x = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

omit [Fintype R] in
theorem joinMap_inl (s : ℝ) (f : EuclideanSpace ℝ L) (x : L) :
    joinMap E s f (Sum.inl x) = f x := by
  simp [joinMap, Matrix.toLpLin_apply]

omit [Fintype R] in
theorem joinMap_inr (s : ℝ) (f : EuclideanSpace ℝ L) (y : R) :
    joinMap E s f (Sum.inr y) = s⁻¹ * ∑ x, biadjacency E x y * f x := by
  simp [joinMap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_sum, mul_assoc]

omit [Fintype R] in
theorem joinMap_injective (s : ℝ) : Function.Injective (joinMap E s) := by
  intro f f' h
  ext x
  have := congrArg (fun v : EuclideanSpace ℝ (L ⊕ R) => v (Sum.inl x)) h
  simpa only [joinMap_inl] using this

theorem gram_apply (f : EuclideanSpace ℝ L) (x : L) :
    (adjoint (gramMap E) ∘ₗ gramMap E) f x =
      ∑ y, biadjacency E x y * ∑ x', biadjacency E x' y * f x' := by
  rw [LinearMap.comp_apply, adjoint_gramMap_apply]
  simp only [gramMap_apply]

theorem eigenspace_block_eq {s : ℝ} (hs : s ≠ 0) :
    Module.End.eigenspace (Matrix.toEuclideanLin (blockAdjacency E)) s =
      (Module.End.eigenspace (adjoint (gramMap E) ∘ₗ gramMap E) (s ^ 2)).map
        (joinMap E s) := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_map]
  constructor
  · intro hv
    have h1 : ∀ x, ∑ y, biadjacency E x y * v (Sum.inr y) = s * v (Sum.inl x) := fun x => by
      have := congrArg (fun w : EuclideanSpace ℝ (L ⊕ R) => w (Sum.inl x)) hv
      simp only [block_apply_inl, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have h2 : ∀ y, ∑ x, biadjacency E x y * v (Sum.inl x) = s * v (Sum.inr y) := fun y => by
      have := congrArg (fun w : EuclideanSpace ℝ (L ⊕ R) => w (Sum.inr y)) hv
      simp only [block_apply_inr, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    refine ⟨WithLp.toLp 2 (fun x => v (Sum.inl x)), ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext x
      rw [gram_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
      simp only [h2]
      have e : ∑ y, biadjacency E x y * (s * v (Sum.inr y)) =
          s * ∑ y, biadjacency E x y * v (Sum.inr y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      rw [e, h1]
      ring
    · ext k
      rcases k with x | y
      · rw [joinMap_inl, PiLp.toLp_apply]
      · rw [joinMap_inr]
        simp only
        rw [h2, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  · rintro ⟨f, hf, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hf
    have hf' : ∀ x, ∑ y, biadjacency E x y * ∑ x', biadjacency E x' y * f x' = s ^ 2 * f x :=
      fun x => by
        have := congrArg (fun w : EuclideanSpace ℝ L => w x) hf
        simp only [gram_apply, PiLp.smul_apply, smul_eq_mul] at this
        exact this
    ext k
    rcases k with x | y
    · rw [block_apply_inl, PiLp.smul_apply, smul_eq_mul, joinMap_inl]
      simp only [joinMap_inr]
      have e : ∑ y, biadjacency E x y * (s⁻¹ * ∑ x', biadjacency E x' y * f x') =
          s⁻¹ * ∑ y, biadjacency E x y * ∑ x', biadjacency E x' y * f x' := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      rw [e, hf' x, show s⁻¹ * (s ^ 2 * f x) = (s⁻¹ * s) * (s * f x) by ring,
        inv_mul_cancel₀ hs, one_mul]
    · rw [block_apply_inr, PiLp.smul_apply, smul_eq_mul, joinMap_inr]
      simp only [joinMap_inl]
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem finrank_eigenspace_block {s : ℝ} (hs : s ≠ 0) :
    finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (blockAdjacency E)) s) =
      finrank ℝ (Module.End.eigenspace (adjoint (gramMap E) ∘ₗ gramMap E) (s ^ 2)) := by
  rw [eigenspace_block_eq hs]
  exact ((Submodule.equivMapOfInjective _ (joinMap_injective s) _).finrank_eq).symm

section Count

variable {N : ℕ} {e : Fin N → ℝ} {s : ℝ}

theorem exists_of_card_pos (h : 0 < (univ.filter fun i => e i = s).card) : ∃ i, e i = s := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h
  exact ⟨i, by simpa using hi⟩

theorem card_pos_of_eq {i : Fin N} (h : e i = s) : 0 < (univ.filter fun i => e i = s).card :=
  Finset.card_pos.2 ⟨i, by simp [h]⟩

theorem two_le_card_of {i j : Fin N} (hij : i ≠ j) (hi : e i = s) (hj : e j = s) :
    2 ≤ (univ.filter fun i => e i = s).card := by
  have hsub : ({i, j} : Finset (Fin N)) ⊆ univ.filter fun i => e i = s := by
    intro k hk
    rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  have := card_le_card hsub
  rwa [card_pair hij] at this

theorem exists_pos_index (h : 2 ≤ (univ.filter fun i => e i = s).card) :
    ∃ i : Fin N, 1 ≤ (i : ℕ) ∧ e i = s := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
    (by omega : 1 < (univ.filter fun i => e i = s).card)
  rw [mem_filter] at ha hb
  by_cases ha0 : (a : ℕ) = 0
  · refine ⟨b, ?_, hb.2⟩
    by_contra hb0
    exact hab (Fin.ext (by omega))
  · exact ⟨a, by omega, ha.2⟩

theorem top_two_of_count {n : ℕ} {g : Fin n → ℝ} (he : Antitone e) (hg : Antitone g)
    (hg0 : ∀ j, 0 ≤ g j)
    (hcount : ∀ t : ℝ, t ≠ 0 →
      (univ.filter fun i => e i = t).card = (univ.filter fun j => g j = t ^ 2).card)
    (hn : 1 < n) (hN : 1 < N) (h1 : 0 < g ⟨1, hn⟩) :
    e ⟨0, by omega⟩ = √(g ⟨0, by omega⟩) ∧ e ⟨1, hN⟩ = √(g ⟨1, hn⟩) := by
  have hg01 : g ⟨1, hn⟩ ≤ g ⟨0, by omega⟩ := hg (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  have hF1 : ∀ i, e i ≤ √(g ⟨0, by omega⟩) := by
    intro i
    rcases le_or_gt (e i) 0 with h | h
    · exact h.trans (sqrt_nonneg _)
    · obtain ⟨j, hj⟩ := exists_of_card_pos (e := g) (s := e i ^ 2)
        (by rw [← hcount _ h.ne']; exact card_pos_of_eq (i := i) rfl)
      have hj0 : g j ≤ g ⟨0, by omega⟩ := hg (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
      calc e i = √(e i ^ 2) := (sqrt_sq h.le).symm
        _ = √(g j) := by rw [hj]
        _ ≤ √(g ⟨0, by omega⟩) := sqrt_le_sqrt hj0
  have hs0 : 0 < √(g ⟨0, by omega⟩) := sqrt_pos.2 (lt_of_lt_of_le h1 hg01)
  have he0 : e ⟨0, by omega⟩ = √(g ⟨0, by omega⟩) := by
    obtain ⟨i, hi⟩ := exists_of_card_pos (e := e) (s := √(g ⟨0, by omega⟩))
      (by rw [hcount _ hs0.ne', sq_sqrt (hg0 _)]; exact card_pos_of_eq (i := ⟨0, by omega⟩) rfl)
    refine le_antisymm (hF1 _) ?_
    rw [← hi]
    exact he (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  refine ⟨he0, ?_⟩
  rcases eq_or_lt_of_le hg01 with heq | hlt
  · have h2 : 2 ≤ (univ.filter fun i => e i = √(g ⟨0, by omega⟩)).card := by
      rw [hcount _ hs0.ne', sq_sqrt (hg0 _)]
      exact two_le_card_of (i := ⟨0, by omega⟩) (j := ⟨1, hn⟩)
        (fun h => by simp [Fin.ext_iff] at h) rfl heq
    obtain ⟨i, hi1, hi⟩ := exists_pos_index h2
    have hle : e i ≤ e ⟨1, hN⟩ := he (Fin.le_iff_val_le_val.2 hi1)
    rw [heq]
    exact le_antisymm (hF1 _) (hi ▸ hle)
  · have hs1 : 0 < √(g ⟨1, hn⟩) := sqrt_pos.2 h1
    have hlt' : √(g ⟨1, hn⟩) < √(g ⟨0, by omega⟩) := sqrt_lt_sqrt (hg0 _) hlt
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have he1 : 0 < e ⟨1, hN⟩ := hs1.trans hgt
      obtain ⟨j, hj⟩ := exists_of_card_pos (e := g) (s := e ⟨1, hN⟩ ^ 2)
        (by rw [← hcount _ he1.ne']; exact card_pos_of_eq (i := ⟨1, hN⟩) rfl)
      by_cases hj0 : (j : ℕ) = 0
      · have hjj : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hsq : e ⟨1, hN⟩ = √(g ⟨0, by omega⟩) := by
          rw [← hjj, hj, sqrt_sq he1.le]
        have h2 : 2 ≤ (univ.filter fun i => e i = √(g ⟨0, by omega⟩)).card :=
          two_le_card_of (i := ⟨0, by omega⟩) (j := ⟨1, hN⟩)
            (fun h => by simp [Fin.ext_iff] at h) he0 hsq
        rw [hcount _ hs0.ne', sq_sqrt (hg0 _)] at h2
        obtain ⟨j', hj'1, hj'⟩ := exists_pos_index h2
        have : g j' ≤ g ⟨1, hn⟩ := hg (Fin.le_iff_val_le_val.2 hj'1)
        linarith
      · have hle : g j ≤ g ⟨1, hn⟩ := hg (Fin.le_iff_val_le_val.2 (show 1 ≤ (j : ℕ) by omega))
        have : e ⟨1, hN⟩ ≤ √(g ⟨1, hn⟩) := by
          rw [← sqrt_sq he1.le, ← hj]
          exact sqrt_le_sqrt hle
        linarith
    · obtain ⟨i, hi⟩ := exists_of_card_pos (e := e) (s := √(g ⟨1, hn⟩))
        (by rw [hcount _ hs1.ne', sq_sqrt (hg0 _)]; exact card_pos_of_eq (i := ⟨1, hn⟩) rfl)
      have hi1 : 1 ≤ (i : ℕ) := by
        by_contra hi0
        have hii : i = ⟨0, by omega⟩ := Fin.ext (show (i : ℕ) = 0 by omega)
        rw [hii, he0] at hi
        linarith
      rw [← hi]
      exact he (Fin.le_iff_val_le_val.2 hi1)

end Count


theorem block_count {t : ℝ} (ht : t ≠ 0) :
    (univ.filter fun i => blockEigenvalues E i = t).card =
      (univ.filter fun j => (gramMap E).isSymmetric_adjoint_comp_self.eigenvalues
        finrank_euclidean j = t ^ 2).card := by
  unfold blockEigenvalues Matrix.IsHermitian.eigenvalues₀
  have c1 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_blockAdjacency E)).card_filter_eigenvalues_eq finrank_euclideanSpace t
  have c2 := (gramMap E).isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq
    finrank_euclidean (t ^ 2)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at c1 c2
  rw [c1, c2, finrank_eigenspace_block ht]

theorem cor_block_eigenvalues (hpos : 0 < singularValue E 1)
    (i : Fin (Fintype.card (L ⊕ R))) (hi : (i : ℕ) ≤ 1) :
    blockEigenvalues E i = singularValue E i := by
  have hn : 1 < Fintype.card L := by
    by_contra h
    have h0 := (gramMap E).singularValues_of_finrank_le
      (show finrank ℝ (EuclideanSpace ℝ L) ≤ 1 by rw [finrank_euclidean]; omega)
    rw [singularValue_eq, h0] at hpos
    exact lt_irrefl _ hpos
  have hN : 1 < Fintype.card (L ⊕ R) := by
    rw [Fintype.card_sum]
    omega
  have hsq := (gramMap E).sq_singularValues_of_lt finrank_euclidean hn
  rw [← singularValue_eq] at hsq
  have h1 : 0 < (gramMap E).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclidean
      ⟨1, hn⟩ := by
    rw [← hsq]
    positivity
  obtain ⟨he0, he1⟩ := top_two_of_count (block_antitone E)
    ((gramMap E).isSymmetric_adjoint_comp_self.eigenvalues_antitone finrank_euclidean)
    ((gramMap E).isPositive_adjoint_comp_self.nonneg_eigenvalues finrank_euclidean)
    (fun t ht => block_count ht) hn hN h1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with h | h
  · have hii : i = ⟨0, by omega⟩ := Fin.ext h
    rw [hii, he0]
    show _ = singularValue E 0
    rw [singularValue_eq, (gramMap E).singularValues_of_lt finrank_euclidean (by omega)]
  · have hii : i = ⟨1, hN⟩ := Fin.ext h
    rw [hii, he1]
    show _ = singularValue E 1
    rw [singularValue_eq, (gramMap E).singularValues_of_lt finrank_euclidean hn]


def singleEdge : Unit → Unit → Prop := fun _ _ => True

theorem cor_block_single_edge :
    blockEigenvalues singleEdge ⟨0, by simp⟩ = 1 ∧
    blockEigenvalues singleEdge ⟨1, by simp⟩ = -1 ∧
    singularValue singleEdge 0 = 1 ∧ singularValue singleEdge 1 = 0 := by
  have hb : IsBiregular singleEdge 1 1 :=
    ⟨fun x => by rw [Finset.filter_true_of_mem (p := singleEdge x) fun _ _ => trivial]; rfl,
      fun y => by
        rw [Finset.filter_true_of_mem (p := fun x => singleEdge x y) fun _ _ => trivial]; rfl⟩
  have h0 : 0 ≤ singularValue singleEdge 0 := (gramMap singleEdge).singularValues_nonneg 0
  have hσ0 : singularValue singleEdge 0 = 1 := by
    rw [← Real.sqrt_sq h0, singularValue_zero_sq hb]
    norm_num
  have hσ1 : singularValue singleEdge 1 = 0 :=
    (gramMap singleEdge).singularValues_of_finrank_le
      (by rw [finrank_euclidean, Fintype.card_unit])
  have hg := (gramMap singleEdge).sq_singularValues_of_lt finrank_euclidean
    (show 0 < Fintype.card Unit by rw [Fintype.card_unit]; omega)
  rw [← singularValue_eq, hσ0, one_pow] at hg
  have hpos := card_pos_of_eq hg.symm
  have hc1 := block_count (E := singleEdge) (t := 1) one_ne_zero
  have hc2 := block_count (E := singleEdge) (t := -1) (by norm_num)
  rw [one_pow] at hc1
  rw [neg_one_sq] at hc2
  obtain ⟨i₀, hi₀⟩ := exists_of_card_pos (hc1 ▸ hpos)
  obtain ⟨i₁, hi₁⟩ := exists_of_card_pos (hc2 ▸ hpos)
  have hanti := block_antitone singleEdge
  have hcard : Fintype.card (Unit ⊕ Unit) = 2 := by simp
  have hcases : ∀ i : Fin (Fintype.card (Unit ⊕ Unit)),
      i = ⟨0, by simp⟩ ∨ i = ⟨1, by simp⟩ := by
    intro i
    have hlt : (i : ℕ) < 2 := lt_of_lt_of_eq i.isLt hcard
    rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hle := hanti (show (⟨0, by simp⟩ : Fin (Fintype.card (Unit ⊕ Unit))) ≤ ⟨1, by simp⟩ from
    Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  refine ⟨?_, ?_, hσ0, hσ1⟩
  · rcases hcases i₀ with h | h
    · rw [← h]
      exact hi₀
    · rcases hcases i₁ with h' | h'
      · rw [h] at hi₀
        rw [h'] at hi₁
        have h3 := hle
        rw [hi₀, hi₁] at h3
        norm_num at h3
      · rw [h] at hi₀
        rw [h', hi₀] at hi₁
        norm_num at hi₁
  · rcases hcases i₁ with h | h
    · rcases hcases i₀ with h' | h'
      · rw [h] at hi₁
        rw [h', hi₁] at hi₀
        norm_num at hi₀
      · rw [h] at hi₁
        rw [h'] at hi₀
        have h3 := hle
        rw [hi₀, hi₁] at h3
        norm_num at h3
    · rw [← h]
      exact hi₁


end

end P0054
