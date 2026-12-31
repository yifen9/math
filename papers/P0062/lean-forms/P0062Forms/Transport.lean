module

public import P0062Forms.Theorems

public section

namespace P0062Forms

open B0177 B0179 B0179.PPFormula B0177.PPFormula Matrix

universe u

variable {R : Type u} [Ring R] {n k : ℕ} (r : SylvesterRank R)

theorem dim_le_sup_step (V W : PPFormula R (Fin n)) (J L : RM R n n) :
    V.dim r + W.dim r ≤ ((PPFormula.map J V).sup W).dim r +
      imageDim r V (1 - L * J) + (PPFormula.map L W).dim r := by
  have h₁ := dim_sup_add_dim_inf r (PPFormula.map J V) W
  have h₂ := dim_eq_kernel_add_map r J V
  have h₃ := dim_eq_kernel_add_map r J (V.inf (W.comap J))
  have h₄ : (graph J (V.inf (W.comap J))).zeroFiber.dim r = (graph J V).zeroFiber.dim r :=
    dim_eq_of_sol_eq r fun M _ _ => by
      ext x
      rw [mem_kernel_sol, mem_kernel_sol, mem_inf_sol, mem_comap_sol]
      constructor
      · rintro ⟨⟨hx, -⟩, h0⟩
        exact ⟨hx, h0⟩
      · rintro ⟨hx, h0⟩
        exact ⟨⟨hx, by rw [h0]; exact W.zero_mem_sol⟩, h0⟩
  have h₅ : (PPFormula.map J (V.inf (W.comap J))).dim r = ((PPFormula.map J V).inf W).dim r :=
    dim_eq_of_sol_eq r fun M _ _ => by
      ext z
      rw [mem_map_sol, mem_inf_sol, mem_map_sol]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_inf_sol, mem_comap_sol] at hx
        exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hw⟩
        exact ⟨x, (mem_inf_sol _ _ _).mpr ⟨hx, (mem_comap_sol _ _ _).mpr hw⟩, rfl⟩
  have h₆ : (V.inf (W.comap J)).dim r ≤ imageDim r V (1 - L * J) + (PPFormula.map L W).dim r := by
    rw [dim_eq_kernel_add_map r (L * J) (V.inf (W.comap J))]
    apply add_le_add
    · refine dim_le_of_implies r fun M _ _ x hx => ?_
      rw [mem_kernel_sol, mem_inf_sol] at hx
      rw [mem_map_sol]
      refine ⟨x, hx.1.1, ?_⟩
      rw [sub_smulVec, one_smulVec, hx.2, sub_zero]
    · refine dim_le_of_implies r fun M _ _ z hz => ?_
      rw [mem_map_sol] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      rw [mem_inf_sol, mem_comap_sol] at hx
      exact ⟨smulVec J x, hx.2, (mul_smulVec _ _ _).symm⟩
  linarith

theorem list_sum_le_length {σ : Type*} (l : List σ) (f : σ → ℝ) {δ : ℝ}
    (h : ∀ t ∈ l, f t ≤ δ) : (l.map f).sum ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h₁ := h t (by simp)
    have h₂ := ih fun x hx => h x (by simp [hx])
    linarith

theorem sum_dim_le_mapSum_ordered {σ : Type*} [DecidableEq σ] (V : σ → PPFormula R (Fin n))
    (J L : σ → RM R n n) {δ : ℝ} (hinv : ∀ s, imageDim r (V s) (1 - L s * J s) ≤ δ)
    (hoff : ∀ s t, s ≠ t → imageDim r (V t) (L s * J t) ≤ δ) (l : List σ) (hl : l.Nodup) :
    (l.map fun s => (V s).dim r).sum ≤ (mapSum V J l).dim r +
      ((l.length : ℝ) + l.length * (l.length - 1) / 2) * δ := by
  induction l with
  | nil => simp [mapSum, dim_bot]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have ih := ih hl.2
    simp only [List.map_cons, List.sum_cons, mapSum, List.length_cons]
    have h₁ := dim_le_sup_step r (V s) (mapSum V J l) (J s) (L s)
    have h₂ := dim_map_mapSum_le r V J (L s) l
    have h₃ := list_sum_le_length l (fun t => imageDim r (V t) (L s * J t))
      fun t ht => hoff s t fun h => hl.1 (h ▸ ht)
    have h₄ := hinv s
    push_cast
    linarith

theorem lem_transport_sharp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : σ → PPFormula R (Fin n)) (B J L : σ → RM R n n) (A U : RM R n n)
    (Y : Fin k → RM R n n) (a : Fin k → ℕ) {δ ε : ℝ}
    (hB : ∀ s, (V s).Implies (ker (1 - B s)))
    (hsupp : ∀ s, r.rank (J s - A * J s * B s) ≤ δ)
    (hinv : ∀ s, r.rank (B s - L s * J s) ≤ δ)
    (hoff : ∀ s t, s ≠ t → r.rank (L s * J t) ≤ δ)
    (htr : ∀ s i, imageDim r (V s) ((Y i - U ^ a i) * J s) ≤ ε) :
    ∑ s, (V s).dim r ≤ (layer A U Y a).dim r +
      ((2 * Fintype.card σ + Fintype.card σ * (Fintype.card σ - 1) / 2) * δ +
        Fintype.card σ * k * ε) := by
  obtain ⟨l, hl, hs, hlen⟩ : ∃ l : List σ, l.Nodup ∧
      (∀ f : σ → ℝ, (l.map f).sum = ∑ s, f s) ∧ l.length = Fintype.card σ :=
    ⟨_, Finset.nodup_toList _, fun f => Finset.sum_map_toList _ f,
      by rw [Finset.length_toList, Finset.card_univ]⟩
  have h₁ := sum_dim_le_mapSum_ordered r V J L
    (fun s => (imageDim_inverse_le r (V s) (B s) (J s) (L s) (hB s)).trans (hinv s))
    (fun s t hst => (imageDim_le_rank r (V t) _).trans (hoff s t hst)) l hl
  rw [hs, hlen] at h₁
  have h₂ := dim_le_inf_kerInf_add r (mapSum V J l) ((1 - A) :: List.ofFn fun i => Y i - U ^ a i)
  have h₃ : ((mapSum V J l).inf (kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i))).dim r ≤
      (kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i)).dim r :=
    dim_le_of_implies r (inf_implies_right _ _)
  have h₄ : (((1 - A) :: List.ofFn fun i => Y i - U ^ a i).map
      fun C => (PPFormula.map C (mapSum V J l)).dim r).sum ≤
      ∑ s, imageDim r (V s) ((1 - A) * J s) +
        ∑ i, ∑ s, imageDim r (V s) ((Y i - U ^ a i) * J s) := by
    have h₅ : ∀ C ∈ ((1 - A) :: List.ofFn fun i => Y i - U ^ a i),
        (PPFormula.map C (mapSum V J l)).dim r ≤ ∑ s, imageDim r (V s) (C * J s) :=
      fun C _ => by
        have := dim_map_mapSum_le r V J C l
        rwa [hs] at this
    refine (List.sum_le_sum h₅).trans (le_of_eq ?_)
    rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
    rfl
  have e₂ : ∑ s, imageDim r (V s) ((1 - A) * J s) ≤ Fintype.card σ * δ := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      (imageDim_support_le r (V s) A (B s) (J s) (hB s)).trans (hsupp s)
    rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
  have e₃ : ∑ i, ∑ s, imageDim r (V s) ((Y i - U ^ a i) * J s) ≤
      k * (Fintype.card σ * ε) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => htr s i
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hl' : layer A U Y a = kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i) := rfl
  rw [hl']
  linarith


theorem ker_pow_sharp (U Y : RM R n n) (P T Q L : RM R n n) (J₀ L₀ : Fin 4 → RM R n n)
    (J L' : Fin 2 → RM R n n) {δ : ℝ}
    (hl₀ : r.rank (1 - ∑ i, L₀ i * J₀ i) ≤ δ)
    (ht₀ : ∀ i, r.rank ((1 - P) * J₀ i) ≤ 2 * δ)
    (hu₀ : ∀ i, r.rank (U * J₀ i - J₀ i * U) ≤ δ)
    (hy₀ : ∀ i, r.rank ((Y - 1) * J₀ i) ≤ 3 * δ)
    (hp : r.rank (P - Q * P) ≤ δ) (hp' : r.rank (T - Q * T) ≤ δ)
    (hl : r.rank (Q - ∑ i, L' i * J i) ≤ δ)
    (ht : ∀ i, r.rank ((1 - T) * J i) ≤ 2 * δ)
    (hu : ∀ i, r.rank (U * J i - J i * U) ≤ δ)
    (hy : ∀ i, r.rank (Y * J i - J i * U * Y) ≤ δ)
    (hne : r.rank (T - L * (Y - 1) * T) ≤ δ)
    (h : ℕ) (hh : 0 < h) :
    (ker (U ^ h - 1)).dim r ≤ (4 * 2 ^ h * (4 * h + 9) - 12 * h - 11) * δ := by
  let f (i : ℕ) := (periodic U Y (if i = 0 then P else T) h i).dim r
  have h0 := dim_periodic_initial r U Y P J₀ L₀ h hl₀ ht₀ hu₀ hy₀
  have h1 : f h ≤ δ := by
    simpa [f, hh.ne'] using (dim_periodic_last r U Y T L h).trans hne
  have hs (i : ℕ) (hi : i < h) : f i ≤ 2 * f (i + 1) + (4 * h + 8) * δ := by
    have hq : r.rank ((if i = 0 then P else T) - Q * (if i = 0 then P else T)) ≤ δ := by
      split <;> assumption
    simpa only [f, Nat.succ_ne_zero, ↓reduceIte] using
      dim_periodic_step r U Y _ Q T J L' h i hi hq hl ht hu hy
  have he := recurrence_bound f h h1 hs
  simp only [f, ↓reduceIte] at he
  linarith

end P0062Forms

namespace P0062Forms

open B0177 B0179 B0179.PPFormula B0177.PPFormula B0179.Machine Matrix RingExpr

universe u

theorem lem_clock_sharp {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
    {v : Letter M.states M.counters → RM R n n} {δ : ℝ} (hres : ∀ e, M.residual r v e ≤ δ)
    (h : ℕ) (hh : 0 < h) (hδ : 0 ≤ δ) :
    (ker (v .generator ^ h - 1)).dim r ≤ (4 * 2 ^ h * (4 * h + 9) - 12 * h - 11) * δ := by
  have e₁ := hres .clockCover
  have e₂ := hres .clockZeroTest
  have e₃ := hres .clockZeroSub
  have e₄ := hres .clockPositiveSub
  have e₅ := hres .clockStepCover
  have e₆ := hres .clockPositiveTest
  simp only [Machine.residual, system, eval, eval_sumFin, eval_sub] at e₁ e₂ e₃ e₄ e₅ e₆
  refine ker_pow_sharp r (v .generator) (v .clockCounter) (v .clockZero)
    (v .clockPositive) (v .clockRegion) (v .clockTest) (fun l => v (.clockStart l))
    (fun l => v (.clockStartRetraction l)) (fun l => v (.clockStep l))
    (fun l => v (.clockStepRetraction l)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hh
  · exact e₁
  · intro l
    linarith [rank_clockStart_support hres l]
  · intro l
    have h' := hres (.clockStartCommute l)
    simp only [Machine.residual, system, commute, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h₁ := rank_clockStart_support hres l
    have h₂ : (v .clockCounter - 1) * v (.clockStart l) =
        (v .clockCounter - 1) * ((1 - v .clockZero) * v (.clockStart l)) +
          (v .clockCounter * v .clockZero - v .clockZero) * v (.clockStart l) := by
      noncomm_ring
    rw [h₂]
    have h₃ := r.rank_add_le ((v .clockCounter - 1) * ((1 - v .clockZero) *
      v (.clockStart l))) ((v .clockCounter * v .clockZero - v .clockZero) * v (.clockStart l))
    have h₄ := r.rank_mul_le_right (v .clockCounter - 1) ((1 - v .clockZero) * v (.clockStart l))
    have h₅ := r.rank_mul_le_left (v .clockCounter * v .clockZero - v .clockZero)
      (v (.clockStart l))
    rw [SylvesterRank.rank_sub_comm r] at e₂
    linarith
  · rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h' := hres (.clockStepSupport l)
    simp only [Machine.residual, system, eval] at h'
    rw [Matrix.sub_mul, Matrix.one_mul, SylvesterRank.rank_sub_comm r]
    linarith
  · intro l
    have h' := hres (.clockStepCommute l)
    simp only [Machine.residual, system, commute, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h' := hres (.clockStepShift l)
    simp only [Machine.residual, system, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]

end P0062Forms
