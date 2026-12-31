module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements Matrix

def leftBlock {r : ℕ} (d : ℕ) (X : Fin r → ℂ) : Matrix (Fin d) (Fin d × Fin r) ℂ :=
  Matrix.of fun i p => if i = p.1 then X p.2 else 0

def rightBlock {r : ℕ} (d : ℕ) (Y : Fin r → ℂ) : Matrix (Fin d × Fin r) (Fin d) ℂ :=
  Matrix.of fun p k => if p.1 = k then Y p.2 else 0

theorem leftBlock_mul_rightBlock {r : ℕ} (d : ℕ) (X Y : Fin r → ℂ) :
    leftBlock d X * rightBlock d Y = (X ⬝ᵥ Y) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  by_cases h : i = k
  · subst h
    simp [leftBlock, rightBlock, dotProduct, ite_mul]
  · simp [leftBlock, rightBlock, h, ite_mul]

theorem fractional_le_of_blockFactorization {G : Graph} {t : ℕ} {κ : Type} [Fintype κ]
    (ht : 0 < t) (A : Fin G.n → Matrix (Fin t) κ ℂ) (B : Fin G.n → Matrix κ (Fin t) ℂ)
    (h : ∀ v, A v * B v = 1) (ho : ∀ v w, ¬ G.rel v w → A v * B w = 0) :
    fractionalHaemersBound ℂ G ≤ (Fintype.card κ : ℝ) / t := by
  let e := (Fintype.equivFin κ).symm
  exact fractionalHaemersBound_le_of_factorization (K := ℂ) ht
    (fun v => (A v).submatrix id e) (fun v => (B v).submatrix e id)
    (fun v => by rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id])
    (fun v w hvw => by rw [Matrix.submatrix_mul_equiv, ho v w hvw]; rfl)

def rowEffect {G H : Graph} {d : ℕ} (P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ)
    (x : Fin G.n) (y₀ : Fin H.n) (Q : Matrix (Fin d) (Fin d) ℂ) (v : Fin G.n) (y : Fin H.n) :
    Matrix (Fin d) (Fin d) ℂ :=
  if v = x then (if y = y₀ then Q else 0) else P v y

theorem card_le_sum_rank {ι : Type} [Fintype ι] {n : ℕ} (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∑ i, M i = 1) : n ≤ ∑ i, (M i).rank := by
  classical
  choose X Y hXY using fun i => exists_mul_eq_rank (M i)
  let A : Matrix (Fin n) (Σ i, Fin (M i).rank) ℂ := Matrix.of fun a p => X p.1 a p.2
  let B : Matrix (Σ i, Fin (M i).rank) (Fin n) ℂ := Matrix.of fun p b => Y p.1 p.2 b
  have hAB : A * B = 1 := by
    rw [← h]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (congrArg (fun N => N a b) (hXY i))
    rfl
  have hle := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [hAB, Matrix.rank_one, Fintype.card_fin, Fintype.card_sigma] at hle
  simpa using hle

theorem exists_split {n : ℕ} (P : Fin n → Matrix (Fin 6) (Fin 6) ℂ) (hs : ∑ y, P y = 1)
    (e : Fin 4 ↪ Fin n) (he : ∀ y, P y ≠ 0 ↔ y ∈ Set.range e)
    (hq : ∀ i, P (e i) * P (e i) = (3 / 4 : ℂ) • P (e i)) :
    ∃ (y₀ : Fin n) (s : ℕ) (R : Matrix (Fin 6) (Fin s) ℂ) (S : Matrix (Fin s) (Fin 6) ℂ),
      s ≤ 4 ∧ ((4 / 3 : ℂ) • P y₀) * ((4 / 3 : ℂ) • P y₀) = (4 / 3 : ℂ) • P y₀ ∧
      R * S = 1 - (4 / 3 : ℂ) • P y₀ := by
  have hsum : ∑ i, P (e i) = 1 := by
    rw [← hs]
    calc ∑ i, P (e i) = ∑ y ∈ Finset.univ.map e, P y := (Finset.sum_map _ _ _).symm
      _ = ∑ y, P y := by
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          by_contra hn
          obtain ⟨i, rfl⟩ := (he y).mp hn
          exact hy (Finset.mem_map_of_mem e (Finset.mem_univ i))
  have hcard : 6 ≤ ∑ i, (P (e i)).rank := card_le_sum_rank _ hsum
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ (P (e i)).rank := by
    by_contra hn
    push Not at hn
    have hle : ∑ i, (P (e i)).rank ≤ ∑ _i : Fin 4, 1 :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (hn i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hle
    omega
  let Q := (4 / 3 : ℂ) • P (e i)
  have hQQ : Q * Q = Q := by
    simp only [Q]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hq i, smul_smul]
    norm_num
  have hrank : Q.rank = (P (e i)).rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  have hsyl := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := Q) (B := 1 - Q)
    (by rw [mul_sub, mul_one, hQQ, sub_self])
  rw [Fintype.card_fin] at hsyl
  obtain ⟨R, S, hRS⟩ := exists_mul_eq_rank (1 - Q)
  exact ⟨e i, _, R, S, by omega, hQQ, hRS⟩

theorem fractionalHaemersBound_le_of_split {G H : Graph} {d r s : ℕ} (hd : 0 < d)
    (P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ) (hP : IsMeasurementFamily G H P)
    (x : Fin G.n) (hx : ∀ v, v ≠ x → ∀ y, IsIdempotentElem (P v y))
    (y₀ : Fin H.n) (c : ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q = c • P x y₀)
    (hQQ : Q * Q = Q) (R : Matrix (Fin d) (Fin s) ℂ) (S : Matrix (Fin s) (Fin d) ℂ)
    (hRS : R * S = 1 - Q) (X Y : Fin H.n → Fin r → ℂ) (h1 : ∀ y, X y ⬝ᵥ Y y = 1)
    (h0 : ∀ y z, ¬ H.rel y z → X y ⬝ᵥ Y z = 0) :
    fractionalHaemersBound ℂ G ≤ ((d * r + s : ℕ) : ℝ) / d := by
  classical
  let E := rowEffect P x y₀ Q
  let A : Fin G.n → Matrix (Fin d) ((Fin d × Fin r) ⊕ Fin s) ℂ := fun v =>
    Matrix.fromCols (∑ y, E v y * leftBlock d (X y)) (if v = x then R else 0)
  let B : Fin G.n → Matrix ((Fin d × Fin r) ⊕ Fin s) (Fin d) ℂ := fun v =>
    Matrix.fromRows (∑ z, rightBlock d (Y z) * E v z) (if v = x then S else 0)
  have hmul : ∀ v w, A v * B w = (∑ y, ∑ z, (X y ⬝ᵥ Y z) • (E v y * E w z)) +
      (if v = x then R else 0) * (if w = x then S else 0) := by
    intro v w
    simp only [A, B]
    rw [Matrix.fromCols_mul_fromRows, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (leftBlock d (X y)), leftBlock_mul_rightBlock,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hE : ∀ v y, ∃ α : ℂ, E v y = α • P v y := by
    intro v y
    simp only [E, rowEffect]
    split_ifs with hv hy
    · exact ⟨c, by rw [hQ, hv, hy]⟩
    · exact ⟨0, (zero_smul ℂ _).symm⟩
    · exact ⟨1, (one_smul ℂ _).symm⟩
  have hdiag : ∀ v, A v * B v = 1 := by
    intro v
    rw [hmul]
    by_cases hv : v = x
    · have hin : ∀ y, ∑ z, (X y ⬝ᵥ Y z) • (E v y * E v z) = if y = y₀ then Q else 0 := by
        intro y
        rw [Finset.sum_eq_single y₀]
        · by_cases hy : y = y₀
          · simp [E, rowEffect, hv, hy, h1, hQQ]
          · simp [E, rowEffect, hv, hy]
        · intro z _ hz
          simp [E, rowEffect, hv, hz]
        · intro hn
          exact absurd (Finset.mem_univ _) hn
      rw [Finset.sum_congr rfl fun y _ => hin y, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ite_eq_left hv, ite_eq_left hv, hRS]
      abel
    · have hin : ∀ y, ∑ z, (X y ⬝ᵥ Y z) • (E v y * E v z) = P v y := by
        intro y
        simp only [E, rowEffect, ite_eq_right hv,
          projection_measurement_mul (P v) (hP.2.1 v) (hP.1 v) (hx v hv) y]
        simp [h1, smul_ite, Finset.sum_ite_eq]
      rw [Finset.sum_congr rfl fun y _ => hin y, hP.2.1 v, ite_eq_right hv, Matrix.zero_mul,
        add_zero]
  have hoff : ∀ v w, ¬ G.rel v w → A v * B w = 0 := by
    intro v w hvw
    rw [hmul]
    have hne : v ≠ w := fun h => hvw (by rw [← h]; exact G.refl v)
    have hsum : ∑ y, ∑ z, (X y ⬝ᵥ Y z) • (E v y * E w z) = 0 := by
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : H.rel y z
      · obtain ⟨α, hα⟩ := hE v y
        obtain ⟨β, hβ⟩ := hE w z
        rw [hα, hβ, Matrix.smul_mul, Matrix.mul_smul, hP.2.2 v w y z hvw hyz, smul_zero,
          smul_zero, smul_zero]
      · rw [h0 y z hyz, zero_smul]
    have hRS0 : (if v = x then R else 0) * (if w = x then S else 0) = 0 := by
      by_cases hv : v = x
      · rw [ite_eq_right (show ¬ w = x from fun hw => hne (hv.trans hw.symm)), Matrix.mul_zero]
      · rw [ite_eq_right hv, Matrix.zero_mul]
    rw [hsum, hRS0, add_zero]
  have hb := fractional_le_of_blockFactorization hd A B hdiag hoff
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hb

theorem fractional_le_of_labelled {G H : Graph} {f : Fin H.n → Fin G.n}
    (h : HasLabelledMeasurement G H f) (U V : Fin H.n → Fin 5 → ℂ) (h1 : ∀ y, U y ⬝ᵥ V y = 1)
    (h0 : ∀ y z, ¬ H.rel y z → U y ⬝ᵥ V z = 0) :
    fractionalHaemersBound ℂ G ≤ 17 / 3 := by
  obtain ⟨P, x, hP, -, hproj, e, he, hq⟩ := h
  obtain ⟨y₀, s, R, S, hs4, hQQ, hRS⟩ := exists_split (P x) (hP.2.1 x) e he hq
  have hb := fractionalHaemersBound_le_of_split (by decide : 0 < 6) P hP x hproj y₀ (4 / 3)
    ((4 / 3 : ℂ) • P x y₀) rfl hQQ R S hRS U V h1 h0
  refine hb.trans ?_
  have hs : (s : ℝ) ≤ 4 := by exact_mod_cast hs4
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  push_cast
  linarith

end P0068

end
