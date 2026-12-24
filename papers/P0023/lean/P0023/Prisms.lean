module

public import P0023.Theorems

@[expose] public section

namespace P0023

open B0074.Statements

def Separation {n k : ℕ} (t h : Fin k → Fin n) : Prop :=
  ∀ (σ : Fin (k + k + n) → Bool) (m : ℕ), 2 ≤ m → ∀ b : Fin (n + n) → ℤ,
    (¬ (m : ℤ) ∣ ∑ v, b v → ¬ ∃ x : Fin (k + k + n) → ZMod m,
        ∀ v, ∑ e, (prismIncidence t h σ v e : ZMod m) * x e = b v) ∧
      ∃ d, 0 < d ∧ ∃ X, UnitarySolution m (prismIncidence t h σ) b d X

theorem cor_obstruction {n k : ℕ} (t h : Fin k → Fin n) (m : ℕ) (b : Fin n → ℤ)
    (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ ∃ x : Fin k → ZMod m, ∀ v, ∑ e, (incidence t h v e : ZMod m) * x e = b v :=
  B0074.not_exists_solution_of_not_dvd t h b hb

theorem cor_prism_obstruction {n k : ℕ} (t h : Fin k → Fin n) (σ : Fin (k + k + n) → Bool)
    (m : ℕ) (b : Fin (n + n) → ℤ) (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ ∃ x : Fin (k + k + n) → ZMod m,
      ∀ v, ∑ e, (prismIncidence t h σ v e : ZMod m) * x e = b v := by
  unfold prismIncidence
  exact B0074.not_exists_solution_of_not_dvd _ _ b hb

theorem cor_prism_separation {n k : ℕ} (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) : Separation t h :=
  fun σ m hm b => ⟨cor_prism_obstruction t h σ m b, B0074.R0158 n k t h hs htf hdeg σ m hm b⟩

theorem cor_petersen_classical (σ : Fin (15 + 15 + 10) → Bool) (m : ℕ)
    (b : Fin (10 + 10) → ℤ) (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ ∃ x : Fin (15 + 15 + 10) → ZMod m,
      ∀ v, ∑ e, (prismIncidence petersenTail petersenHead σ v e : ZMod m) * x e = b v :=
  cor_prism_obstruction petersenTail petersenHead σ m b hb

theorem cor_petersen_operator (σ : Fin (15 + 15 + 10) → Bool) (m : ℕ) (hm : 2 ≤ m)
    (b : Fin (10 + 10) → ℤ) :
    ∃ d, 0 < d ∧ ∃ X, UnitarySolution m (prismIncidence petersenTail petersenHead σ) b d X :=
  (B0074.R0159 σ m hm b).2

theorem cor_group_solution {n k : ℕ} (t h : Fin k → Fin n) (hs : IsSimple t h)
    (htf : TriangleFree t h) (hdeg : ∀ v, 3 ≤ degree t h v) (σ : Fin (k + k + n) → Bool)
    (m : ℕ) (hm : 0 < m) (b : Fin (n + n) → ℤ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : Fin (k + k + n) → G) (J : G),
      B0074.IsGroupSolution m (prismIncidence t h σ) b x J ∧ (∀ g, Commute g J) ∧
        orderOf J = m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨D, _, _, hD, X, hX⟩ :=
    B0074.exists_prism_permutation_solution (m := m) ⟨t, h, hs, htf, hdeg⟩ σ b
  have hinj : Function.Injective (B0074.shiftHom D m) := fun a a' hae => by
    obtain ⟨d⟩ := hD
    have h2 := congrArg (fun π : Equiv.Perm (D × ZMod m) => (π (d, 0)).2) hae
    simpa [B0074.shiftHom_apply] using h2
  refine ⟨Subgroup.centralizer {B0074.shift D m}, inferInstance, inferInstance, _,
    ⟨B0074.shift D m, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩, hX.centralizer_shift,
    fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.2), ?_⟩
  rw [← orderOf_injective (Subgroup.centralizer {B0074.shift D m}).subtype
    Subtype.val_injective]
  show orderOf (B0074.shift D m) = m
  rw [B0074.shift, orderOf_injective _ hinj, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

theorem cor_classical_operator (m : ℕ) (hm : 0 < m) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (b : Fin r → ℤ) (hsol : ∃ x : Fin c → ZMod m, ∀ i, ∑ j, (A i j : ZMod m) * x j = b i) :
    ∃ d, 0 < d ∧ ∃ X, UnitarySolution m A b d X := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x, hx⟩ := hsol
  have hprod : ∀ (i : Fin r) (l : List (Fin c)),
      (l.map fun j => Multiplicative.ofAdd (x j) ^ A i j).prod =
        Multiplicative.ofAdd ((l.map fun j => (A i j : ZMod m) * x j).sum) := by
    intro i l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ofAdd_add,
        ← ofAdd_zsmul, zsmul_eq_mul]
  have hX : B0074.IsGroupSolution m A b
      (fun j => B0074.shiftHom Unit m (Multiplicative.ofAdd (x j))) (B0074.shift Unit m) :=
    { pow_x := fun j => by
        show B0074.shiftHom Unit m (Multiplicative.ofAdd (x j)) ^ m = 1
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero,
          map_one]
      comm_J := fun _ => (Commute.all _ _).map (B0074.shiftHom Unit m)
      comm := fun _ _ _ _ _ => (Commute.all _ _).map (B0074.shiftHom Unit m)
      row := fun i => by
        show ((List.finRange c).map fun j =>
          B0074.shiftHom Unit m (Multiplicative.ofAdd (x j)) ^ A i j).prod =
            B0074.shift Unit m ^ b i
        rw [B0074.map_list_prod_zpow (B0074.shiftHom Unit m) (fun j => Multiplicative.ofAdd (x j))
          (A i), hprod i, ← Fin.sum_univ_def, hx i, B0074.shift_zpow] }
  exact B0074.exists_unitarySolution hX

theorem cor_dimension_zero (m : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (X : Fin c → Matrix.unitaryGroup (Fin 0) ℂ) : UnitarySolution m A b 0 X := by
  unfold UnitarySolution
  exact ⟨fun _ => Subtype.ext (Matrix.ext fun i => i.elim0),
    fun _ _ _ _ _ => Subtype.ext (Matrix.ext fun i => i.elim0),
    fun _ => Matrix.ext fun i => i.elim0⟩

theorem cor_no_vertices {k : ℕ} (t h : Fin k → Fin 0) :
    IsSimple t h ∧ TriangleFree t h ∧ (∀ v, 3 ≤ degree t h v) ∧
      ∀ (σ : Fin (k + k + 0) → Bool) (m : ℕ) (b : Fin (0 + 0) → ℤ),
        UnitarySolution m (prismIncidence t h σ) b 1 fun _ => 1 := by
  refine ⟨?_, ?_, fun v => v.elim0, fun _ _ _ => ?_⟩
  · unfold IsSimple
    exact ⟨fun e => (t e).elim0, fun e _ _ => (t e).elim0⟩
  · unfold TriangleFree
    exact fun u => u.elim0
  · unfold UnitarySolution
    exact ⟨fun _ => one_pow _, fun _ _ _ _ _ => Commute.one_left _,
      fun i => absurd i.isLt (by omega)⟩

theorem cor_modulus_one {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ) :
    (∃ x : Fin c → ZMod 1, ∀ v, ∑ e, (A v e : ZMod 1) * x e = b v) ∧
      UnitarySolution 1 A b 1 fun _ => 1 := by
  refine ⟨⟨0, fun _ => Subsingleton.elim _ _⟩, ?_⟩
  unfold UnitarySolution
  refine ⟨fun _ => one_pow _, fun _ _ _ _ _ => Commute.one_left _, fun i => ?_⟩
  have he : Complex.exp (2 * Real.pi * Complex.I * (b i : ℂ) / ((1 : ℕ) : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨b i, by rw [Nat.cast_one, div_one]; ring⟩
  rw [he, one_smul]
  simp

end P0023
