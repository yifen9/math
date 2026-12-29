module

public import P0036.Local

@[expose] public section

namespace P0036

open B0073 Matrix

theorem exists_eq_mul_of_rank_le {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
    (M : Matrix J J K) {m : ℕ} (h : M.rank ≤ m) :
    ∃ (B : Matrix J (Fin m) K) (A : Matrix (Fin m) J K), M = B * A := by
  have hW : Module.finrank K (LinearMap.range M.mulVecLin) ≤ m := h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin m → K) →ₗ[K] LinearMap.range M.mulVecLin,
      Function.Surjective ψ := by
    let b := Module.finBasis K (LinearMap.range M.mulVecLin)
    refine ⟨(Pi.basisFun K (Fin m)).constr K fun i =>
      if hi : i.val < Module.finrank K (LinearMap.range M.mulVecLin) then b ⟨i.val, hi⟩
      else 0, ?_⟩
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine LinearMap.mem_range.2 ⟨Pi.single (Fin.castLE hW i) 1, ?_⟩
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    simp
  obtain ⟨A', hA'⟩ := Module.projective_lifting_property ψ M.mulVecLin.rangeRestrict hψ
  refine ⟨LinearMap.toMatrix' ((LinearMap.range M.mulVecLin).subtype ∘ₗ ψ),
    LinearMap.toMatrix' A', ?_⟩
  rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, hA',
    LinearMap.subtype_comp_rangeRestrict, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

variable {N : B0082.Network} {K : Type*} [Field K] {k n : ℕ}

def incidenceSign (N : B0082.Network) (K : Type*) [Field K] (v : N.V) (e : N.E) : K :=
  (if (N.ends e).2 = v then 1 else 0) - (if (N.ends e).1 = v then 1 else 0)

theorem sum_incidenceSign (e : N.E) : ∑ v, incidenceSign N K v e = 0 := by
  simp [incidenceSign, Finset.sum_sub_distrib]

noncomputable def circulationCheck (B : ∀ e : N.E, Matrix (N.S × Fin k) (Fin (N.cap e * n)) K)
    (v : N.V) : (N.Coordinate k n → K) →ₗ[K] (N.S × Fin k → K) :=
  LinearMap.pi fun j =>
    (∑ e, ∑ i : Fin (N.cap e * n), (incidenceSign N K v e * B e j i) •
        (coord N K (.inl (mkSlot e i)))) -
      (if N.src j.1 = v then (1 : K) else 0) •
        coord N K (.inr (.inl j)) +
      (if N.snk j.1 = v then (1 : K) else 0) •
        coord N K (.inr (.inr j))

theorem circulationCheck_apply (B : ∀ e : N.E, Matrix (N.S × Fin k) (Fin (N.cap e * n)) K)
    (v : N.V) (w : N.Coordinate k n → K) (j : N.S × Fin k) :
    circulationCheck B v w j =
      ∑ e, ∑ i : Fin (N.cap e * n), incidenceSign N K v e * B e j i * w (.inl (mkSlot e i)) -
        (if N.src j.1 = v then (1 : K) else 0) * w (.inr (.inl j)) +
        (if N.snk j.1 = v then (1 : K) else 0) * w (.inr (.inr j)) := by
  simp only [circulationCheck, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, coord_apply,
    smul_eq_mul]

theorem rank_flowFamily_le (N : B0082.Network) (K : Type*) [Field K] {k n : ℕ}
    (Y X : Matrix (Fin (Fintype.card (N.Slot n))) (N.S × Fin k) K) (e : N.E) :
    (N.flowFamily Prod.fst (fun t => (N.slot n t).1) (Network.orientationSign K fun _ => true)
      Y X (.inl e)).rank ≤ N.cap e * n := by
  classical
  simp only [Network.flowFamily]
  rw [← Matrix.neg_mul, ← Matrix.neg_mul]
  refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
  rw [rank_diagonal, Fintype.card_subtype, ← N.card_slot_edge n e]
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  by_contra h
  simp [h] at ht

theorem sound_circulationCheck (B : ∀ e : N.E, Matrix (N.S × Fin k) (Fin (N.cap e * n)) K)
    (x : N.Slot n → K) (a c : N.S × Fin k → K)
    (h : ∀ v, circulationCheck B v (Sum.elim x (Sum.elim a c)) = 0) : c = a := by
  funext j
  have hsum : ∑ v, circulationCheck B v (Sum.elim x (Sum.elim a c)) j = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [h v]; rfl
  simp only [circulationCheck_apply, Sum.elim_inl, Sum.elim_inr] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have h0 : ∑ v, ∑ e, ∑ i : Fin (N.cap e * n),
      incidenceSign N K v e * B e j i * x (mkSlot e i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_incidenceSign, zero_mul, zero_mul]
  rw [h0] at hsum
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  linear_combination hsum

theorem complete_circulationCheck (M : N.E → Matrix (N.S × Fin k) (N.S × Fin k) K)
    (hc : IsCirculation N.augmentedEnds
      (Sum.elim M fun s => diagonal fun j : N.S × Fin k => if j.1 = s then (1 : K) else 0))
    (B : ∀ e : N.E, Matrix (N.S × Fin k) (Fin (N.cap e * n)) K)
    (A : ∀ e : N.E, Matrix (Fin (N.cap e * n)) (N.S × Fin k) K) (hAB : ∀ e, M e = B e * A e)
    (a : N.S × Fin k → K) (v : N.V) :
    circulationCheck B v
      (Sum.elim (slotFun fun e i => ∑ j', A e i j' * a j') (Sum.elim a a)) = 0 := by
  funext j
  rw [circulationCheck_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, slotFun_mkSlot]
  have he : ∀ e, ∑ i : Fin (N.cap e * n), incidenceSign N K v e * B e j i *
      (∑ j', A e i j' * a j') = ∑ j', incidenceSign N K v e * M e j j' * a j' := by
    intro e
    rw [hAB e]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl fun e _ => he e, Finset.sum_comm]
  have hdiv : ∀ j', ∑ e, incidenceSign N K v e * M e j j' =
      -(if j = j' then ((if N.snk j.1 = v then (1 : K) else 0) -
        (if N.src j.1 = v then 1 else 0)) else 0) := by
    intro j'
    have h1 := congrFun (congrFun (hc v) j) j'
    rw [B0082.Network.divergence_augmented] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.diagonal_apply, Matrix.zero_apply] at h1
    have h2 : ∑ s, ((if N.snk s = v then (1 : K) else 0) - (if N.src s = v then 1 else 0)) *
        (if j = j' then (if j.1 = s then (1 : K) else 0) else 0) =
        if j = j' then ((if N.snk j.1 = v then (1 : K) else 0) -
          (if N.src j.1 = v then 1 else 0)) else 0 := by
      by_cases hjj : j = j'
      · simp [hjj]
      · simp [hjj]
    rw [h2] at h1
    simp only [incidenceSign]
    linear_combination h1
  have h3 : ∑ j', ∑ e, incidenceSign N K v e * M e j j' * a j' =
      -(((if N.snk j.1 = v then (1 : K) else 0) - (if N.src j.1 = v then 1 else 0)) * a j) := by
    simp only [← Finset.sum_mul, hdiv, neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h3]
  ring

theorem local_circulationCheck (B : ∀ e : N.E, Matrix (N.S × Fin k) (Fin (N.cap e * n)) K)
    (v : N.V) (g w : N.Coordinate k n → K)
    (h : ∀ t : N.View k n v, g (N.viewIndex v t) = w (N.viewIndex v t)) :
    circulationCheck B v g = circulationCheck B v w := by
  funext j
  rw [circulationCheck_apply, circulationCheck_apply]
  have hx : ∀ e (i : Fin (N.cap e * n)),
      incidenceSign N K v e * B e j i * g (.inl (mkSlot e i)) =
      incidenceSign N K v e * B e j i * w (.inl (mkSlot e i)) := by
    intro e i
    by_cases he : (N.ends e).1 = v ∨ (N.ends e).2 = v
    · rw [slot_visible g w h (mkSlot e i) he]
    · have h1 : (N.ends e).1 ≠ v := fun h' => he (Or.inl h')
      have h2 : (N.ends e).2 ≠ v := fun h' => he (Or.inr h')
      simp [incidenceSign, h1, h2]
  have ha : (if N.src j.1 = v then (1 : K) else 0) * g (.inr (.inl j)) =
      (if N.src j.1 = v then (1 : K) else 0) * w (.inr (.inl j)) := by
    by_cases hj : N.src j.1 = v
    · rw [input_visible g w h j hj]
    · simp [hj]
  have hc : (if N.snk j.1 = v then (1 : K) else 0) * g (.inr (.inr j)) =
      (if N.snk j.1 = v then (1 : K) else 0) * w (.inr (.inr j)) := by
    by_cases hj : N.snk j.1 = v
    · rw [claim_visible g w h j hj]
    · simp [hj]
  rw [ha, hc, Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => hx e i]

theorem cor_certifiesRate_iff_circulation (N : B0082.Network) (K : Type*) [Field K] (k n : ℕ) :
    N.CertifiesRate K k n ↔ ∃ M : N.E → Matrix (N.S × Fin k) (N.S × Fin k) K,
      (∀ e, (M e).rank ≤ N.cap e * n) ∧
      IsCirculation N.augmentedEnds
        (Sum.elim M fun s => diagonal fun j : N.S × Fin k => if j.1 = s then (1 : K) else 0) := by
  constructor
  · rintro ⟨C⟩
    obtain ⟨Y, X, hc⟩ := C.exists_circulation
    refine ⟨fun e => N.flowFamily Prod.fst (fun t => (N.slot n t).1)
      (Network.orientationSign K fun _ => true) Y X (.inl e),
      fun e => rank_flowFamily_le N K Y X e, ?_⟩
    have hfun : (Sum.elim (fun e => N.flowFamily Prod.fst (fun t => (N.slot n t).1)
        (Network.orientationSign K fun _ => true) Y X (.inl e))
        fun s => diagonal fun j : N.S × Fin k => if j.1 = s then (1 : K) else 0) =
        N.flowFamily Prod.fst (fun t => (N.slot n t).1)
          (Network.orientationSign K fun _ => true) Y X := by
      funext a
      rcases a with e | s <;> rfl
    rw [hfun]
    exact hc
  · rintro ⟨M, hM, hc⟩
    choose B A hAB using fun e => exists_eq_mul_of_rank_le (M e) (hM e)
    exact certifiesRate_of_local (circulationCheck B) (local_circulationCheck B)
      (fun a => ⟨_, complete_circulationCheck M hc B A hAB a⟩)
      (sound_circulationCheck B)

end P0036
