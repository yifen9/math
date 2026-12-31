module

public import P0065.Theorems

@[expose] public section

noncomputable section

namespace P0065

open B0176 B0176.Series B0183 B0183.Series B0183.Series.FiniteAction LinearMap Module
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {X : Type w}

theorem tensorGenerator_prod_eq_zero (P Q : FiniteAction k X) (w : List X)
    (hw : P.length + Q.length ≤ w.length + 1) :
    (w.map (tensorGenerator P Q)).prod = 0 := by
  have he : ∀ l a b : List X, P.length + Q.length ≤ l.length + a.length + b.length + 1 →
      ∀ (v : P.V) (z : Q.V), (l.map (tensorGenerator P Q)).prod
        ((a.map P.generator).prod v ⊗ₜ[k] (b.map Q.generator).prod z) = 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro a b h v z
      simp only [List.length_nil] at h
      by_cases ha : P.length ≤ a.length
      · simp [P.nilpotent a ha]
      · simp [Q.nilpotent b (by omega)]
    | append_singleton l x ih =>
      intro a b h v z
      simp only [List.length_append, List.length_singleton] at h
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_apply_eq_comp, tensorGenerator_apply, map_add]
      have h₁ := ih (x :: a) b (by simp only [List.length_cons]; omega) v z
      have h₂ := ih a (x :: b) (by simp only [List.length_cons]; omega) v z
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h₁ h₂
      rw [h₁, h₂, add_zero]
  refine LinearMap.ext fun t => ?_
  induction t with
  | tmul v z => simpa using he w [] [] (by simpa) v z
  | add v z hv hz => rw [map_add, hv, hz, map_add]

theorem tensor_action_eq_zero [Fintype X] (P Q : FiniteAction k X) (f : B0176.Series k X)
    (hf : ∀ w : List X, w.length < P.length + Q.length - 1 → f.coeff w = 0) :
    (P.tensor Q).action f = 0 := by
  rw [(P.tensor Q).expansion ((P.tensor Q).length + P.length + Q.length) (by omega) f]
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨hl, -⟩ := mem_words.mp hv
  by_cases hn : n < P.length + Q.length - 1
  · rw [hf v (by omega), zero_smul]
  · have hg : v.map (P.tensor Q).generator = v.map (tensorGenerator P Q) :=
      List.map_congr_left fun x _ => generator_tensor P Q x
    have h0 : (v.map (P.tensor Q).generator).prod = 0 := by
      rw [hg]
      exact tensorGenerator_prod_eq_zero P Q v (by omega)
    rw [h0, smul_zero]

theorem finrank_range_pow_le {K : Type u} {V : Type w} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (N : Module.End K V) {L : ℕ} (hN : N ^ L = 0) (d : ℕ) :
    finrank K (LinearMap.range (N ^ d)) ≤ finrank K V - d := by
  have hker : ∀ i, min i (finrank K V) ≤ finrank K (LinearMap.ker (N ^ i)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hle : LinearMap.ker (N ^ i) ≤ LinearMap.ker (N ^ (i + 1)) := by
        rw [pow_succ']
        exact LinearMap.ker_le_ker_comp (N ^ i) N
      by_cases htop : LinearMap.ker (N ^ i) = ⊤
      · have ht : LinearMap.ker (N ^ (i + 1)) = ⊤ := top_le_iff.mp (by rw [← htop]; exact hle)
        rw [ht, finrank_top]
        omega
      · have hlt : LinearMap.ker (N ^ i) < LinearMap.ker (N ^ (i + 1)) := by
          refine lt_of_le_of_ne hle fun heq => htop ?_
          rw [Module.End.ker_pow_constant heq L, pow_add, hN, mul_zero, LinearMap.ker_zero]
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have h1 := (N ^ d).finrank_range_add_finrank_ker
  have h2 := hker d
  omega

theorem rank_single (P : FiniteAction k X) (f : B0176.Series k X) :
    P.rank (Matrix.of fun _ _ => f : Mat (B0176.Series k X) 1 1) =
      finrank k (LinearMap.range (P.action f)) := by
  let e : (Fin 1 → P.V) ≃ₗ[k] P.V := LinearEquiv.funUnique (Fin 1) k P.V
  have hB : operatorMatrixMap ((Matrix.of fun _ _ => f : Mat (B0176.Series k X) 1 1).map
      P.action) = e.symm.toLinearMap ∘ₗ P.action f ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun z => funext fun i => ?_
    rw [operatorMatrixMap_apply, Fin.fin_one_eq_zero i]
    simp [e]
  unfold FiniteAction.rank
  rw [hB, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

theorem rank_letter_pow_le (P : FiniteAction k X) (x : X) (d : ℕ) :
    P.rank (Matrix.of fun _ _ => letter x ^ d : Mat (B0176.Series k X) 1 1) ≤ P.dim - d := by
  rw [rank_single, _root_.map_pow]
  refine finrank_range_pow_le (P.action (letter x)) (L := P.length) ?_ d
  have h := P.nilpotent (List.replicate P.length x) (by simp)
  rw [List.map_replicate, List.prod_replicate] at h
  exact h

theorem eval_wordPolynomial_one (l : List X) :
    ∀ j, MvPolynomial.eval (fun _ => (1 : k)) (wordPolynomial k j l) = 1 := by
  induction l with
  | nil => intro j; simp [wordPolynomial]
  | cons y l ih => intro j; rw [wordPolynomial, _root_.map_mul, MvPolynomial.eval_X, ih, one_mul]

def shiftTest (k : Type u) [Field k] (x : X) (m : ℕ) (hm : 0 < m) : FiniteAction k X where
  V := Fin m → k
  nontrivial := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  action := shiftEvaluation m {x} (fun _ => (1 : k))
  scalar s z := by rw [shiftEvaluation_C]; rfl
  length := m
  vanish f hf := shiftEvaluation_eq_zero m {x} _ f fun w hw _ => hf w hw

theorem shiftTest_letter_pow (x : X) {m : ℕ} (hm : 0 < m) (d : ℕ) (z : Fin m → k)
    (i : Fin m) :
    (shiftTest k x m hm).action (letter x ^ d) z i =
      if h : i.val + d < m then z ⟨i.val + d, h⟩ else 0 := by
  have hl : shiftEvaluation (k := k) m {x} (fun _ => (1 : k)) (letter x) =
      weightedShift m (fun _ => (1 : k)) x := by
    change (shiftFamily m {x} (fun _ => (1 : k))).eval
      (mapRingHom (algebraMap k k) (letter x)) = _
    rw [show mapRingHom (algebraMap k k) (letter x : B0176.Series k X) = letter x from
      map_letter _ x, NilpotentFamily.eval_letter]
    exact ite_eq_left (Finset.mem_singleton_self x)
  have hp : shiftEvaluation (k := k) m {x} (fun _ => (1 : k)) (letter x ^ d) =
      ((List.replicate d x).map (weightedShift m (fun _ => (1 : k)))).prod := by
    rw [_root_.map_pow, hl, List.map_replicate, List.prod_replicate]
  change shiftEvaluation (k := k) m {x} (fun _ => (1 : k)) (letter x ^ d) z i = _
  rw [hp, prod_weightedShift]
  simp only [List.length_replicate, eval_wordPolynomial_one, one_mul]

theorem exists_rank_letter_pow (x : X) {m : ℕ} (hm : 0 < m) :
    ∃ P : FiniteAction k X, P.dim = m ∧ P.length = m ∧ ∀ d,
      P.rank (Matrix.of fun _ _ => letter x ^ d : Mat (B0176.Series k X) 1 1) = m - d := by
  have hdim : (shiftTest k x m hm).dim = m := Module.finrank_fin_fun k
  refine ⟨shiftTest k x m hm, hdim, rfl, fun d => le_antisymm ?_ ?_⟩
  · have h := rank_letter_pow_le (shiftTest k x m hm) x d
    rwa [hdim] at h
  · rw [rank_single]
    refine finrank_range_ge_of_shift ((shiftTest k x m hm).action (letter x ^ d))
      fun i hi z _ he => ?_
    have h2 := (shiftTest_letter_pow x hm d z ⟨i, by omega⟩).symm.trans he
    simpa [hi] using h2

theorem innerRank_letter_pow (x : X) (d : ℕ) :
    innerRank (Matrix.of fun _ _ => letter x ^ d : Mat (B0176.Series k X) 1 1) = 1 := by
  refine le_antisymm (innerRank_le_width _) (one_le_innerRank (i := 0) (j := 0) fun h => ?_)
  have hx : (letter x ^ d : B0176.Series k X) = ((List.replicate d x).map letter).prod := by
    rw [List.map_replicate, List.prod_replicate]
  have hc : (letter x ^ d : B0176.Series k X).coeff (List.replicate d x) = 1 := by
    rw [hx, coeff_prod_letter, ite_eq_left rfl]
  rw [Matrix.of_apply] at h
  rw [h, B0176.Series.coeff_zero] at hc
  exact zero_ne_one hc

theorem ratio_letter_pow_eq_zero (x : X) (m : ℕ) (P : FiniteAction k X) (hP : P.dim ≤ m) :
    P.ratio (Matrix.of fun _ _ => letter x ^ m : Mat (B0176.Series k X) 1 1) = 0 := by
  have h := rank_letter_pow_le P x m
  have h0 : P.rank (Matrix.of fun _ _ => letter x ^ m : Mat (B0176.Series k X) 1 1) = 0 := by
    omega
  rw [FiniteAction.ratio, h0, Nat.cast_zero, zero_div]

theorem no_uniform_test_dimension (x : X) (m : ℕ) :
    ∃ A : Mat (B0176.Series k X) 1 1, innerRank A = 1 ∧
      ∀ P : FiniteAction k X, P.dim ≤ m → P.ratio A = 0 :=
  ⟨_, innerRank_letter_pow x m, fun P hP => ratio_letter_pow_eq_zero x m P hP⟩

end P0065
