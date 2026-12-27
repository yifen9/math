module

public import P0025.Theorems

@[expose] public section

namespace P0025

open B0060 B0060.Statements
open scoped ComplexOrder

universe u

inductive I3'Var
  | p
  | q
  | r
  | i (m : Fin 3)
  | a
  | b
  | y (m : Fin 3) (l : Fin 5)
  deriving Fintype

inductive I3'Con
  | one
  | sec
  | par (m : Fin 3) (l : Fin 5)
  deriving Fintype

def I3'.yIdx : Fin 5 → Fin 7 := ![0, 3, 4, 5, 6]

def I3'.parIdx : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]

def I3'.yMap (m : Fin 3) : Fin 7 → I3'Var :=
  ![.y m 0, .a, .b, .y m 1, .y m 2, .y m 3, .y m 4]

def I3'.proj : I3Var → I3'Var
  | .p => .p
  | .q => .q
  | .r => .r
  | .i m => .i m
  | .y m l => I3'.yMap m l

def I3'.embed : I3'Var → I3Var
  | .p => .p
  | .q => .q
  | .r => .r
  | .i m => .i m
  | .a => .y 0 1
  | .b => .y 0 2
  | .y m l => .y m (I3'.yIdx l)

def I3'.conMap : I3'Con → I3Con
  | .one => .one
  | .sec => .par 0 1
  | .par m l => .par m (I3'.parIdx l)

def I3' : ConstraintSystem where
  V := I3'Var
  D := fun _ => Bool
  Con := I3'Con
  arity := fun _ => 3
  scope := fun γ k => I3'.proj (I3.scope (I3'.conMap γ) k)
  allowed := fun γ => I3.allowed (I3'.conMap γ)

def i3'VarEquiv : I3'Var ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3 ⊕ Unit ⊕ Unit ⊕ (Fin 3 × Fin 5) where
  toFun
    | .p => .inl ()
    | .q => .inr (.inl ())
    | .r => .inr (.inr (.inl ()))
    | .i m => .inr (.inr (.inr (.inl m)))
    | .a => .inr (.inr (.inr (.inr (.inl ()))))
    | .b => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .y m l => .inr (.inr (.inr (.inr (.inr (.inr (m, l))))))
  invFun
    | .inl _ => .p
    | .inr (.inl _) => .q
    | .inr (.inr (.inl _)) => .r
    | .inr (.inr (.inr (.inl m))) => .i m
    | .inr (.inr (.inr (.inr (.inl _)))) => .a
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .b
    | .inr (.inr (.inr (.inr (.inr (.inr (m, l)))))) => .y m l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ | ⟨_, _⟩ <;> rfl

def i3'ConEquiv : I3'Con ≃ Unit ⊕ Unit ⊕ (Fin 3 × Fin 5) where
  toFun
    | .one => .inl ()
    | .sec => .inr (.inl ())
    | .par m l => .inr (.inr (m, l))
  invFun
    | .inl _ => .one
    | .inr (.inl _) => .sec
    | .inr (.inr (m, l)) => .par m l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨_, _⟩ <;> rfl

theorem card_I3'Var : Fintype.card I3'Var = 23 := by
  rw [Fintype.card_congr i3'VarEquiv]
  simp

theorem card_I3'Con : Fintype.card I3'Con = 17 := by
  rw [Fintype.card_congr i3'ConEquiv]
  simp

theorem I3'_embed_proj {S : Type*} {P : I3Var → Bool → S}
    (h1 : ∀ m c, P (.y m 1) c = P (.y 0 1) c) (h2 : ∀ m c, P (.y m 2) c = P (.y 0 2) c)
    (w : I3Var) (c : Bool) : P (I3'.embed (I3'.proj w)) c = P w c := by
  cases w with
  | p => rfl
  | q => rfl
  | r => rfl
  | i m => rfl
  | y m l =>
    fin_cases l
    · rfl
    · exact (h1 m c).symm
    · exact (h2 m c).symm
    · rfl
    · rfl
    · rfl
    · rfl

theorem isSolution_I3'_of {S : Type*} [Ring S] [StarRing S] {P : I3Var → Bool → S}
    (hP : IsSolution I₃ P) (h1 : ∀ m c, P (.y m 1) c = P (.y 0 1) c)
    (h2 : ∀ m c, P (.y m 2) c = P (.y 0 2) c) :
    IsSolution I3' (fun x c => P (I3'.embed x) c) := by
  have hE := I3'_embed_proj h1 h2
  refine ⟨fun x c => hP.1 _ c, fun x => hP.2.1 _, fun γ i j a b => ?_, fun γ t ht => ?_⟩
  · exact (congrArg₂ Commute (hE _ a) (hE _ b)).mpr (hP.2.2.1 (I3'.conMap γ) i j a b)
  · have hF : (fun k : Fin 3 => P (I3'.embed (I3'.proj (I3.scope (I3'.conMap γ) k))) (t k)) =
        fun k => P (I3.scope (I3'.conMap γ) k) (t k) := funext fun k => hE _ _
    exact (congrArg (fun F : Fin 3 → S => (List.ofFn F).prod = 0) hF).mpr
      (hP.2.2.2 (I3'.conMap γ) t ht)

theorem I3'_allowed_par_one (m : Fin 3) : I3.allowed (.par m 1) = I3.allowed (.par 0 1) := by
  fin_cases m <;> rfl

theorem I3'_scope_par_one (m : Fin 3) :
    (fun k => I3'.proj (I3.scope (.par m 1) k)) = fun k => I3'.proj (I3.scope (.par 0 1) k) := by
  funext k
  fin_cases k <;> simp [I3.scope, I3'.proj, I3'.yMap]

theorem I3'_conBack (γ : I3Con) : ∃ γ' : I3'Con,
    I3.allowed (I3'.conMap γ') = I3.allowed γ ∧
      (fun k => I3'.proj (I3.scope (I3'.conMap γ') k)) = fun k => I3'.proj (I3.scope γ k) := by
  rcases γ with _ | ⟨m, l⟩
  · exact ⟨.one, rfl, rfl⟩
  · fin_cases l
    · exact ⟨.par m 0, rfl, rfl⟩
    · exact ⟨.sec, (I3'_allowed_par_one m).symm, (I3'_scope_par_one m).symm⟩
    · exact ⟨.par m 1, rfl, rfl⟩
    · exact ⟨.par m 2, rfl, rfl⟩
    · exact ⟨.par m 3, rfl, rfl⟩
    · exact ⟨.par m 4, rfl, rfl⟩

theorem isSolution_I3_of_I3' {S : Type*} [Ring S] [StarRing S] {Q : I3'Var → Bool → S}
    (hQ : IsSolution I3' Q) : IsSolution I₃ (fun w c => Q (I3'.proj w) c) := by
  refine ⟨fun x c => hQ.1 _ c, fun x => hQ.2.1 _, fun γ i j a b => ?_, fun γ t ht => ?_⟩
  · obtain ⟨γ', -, hsc⟩ := I3'_conBack γ
    exact (congrArg₂ (fun x y => Commute (Q x a) (Q y b)) (congrFun hsc i) (congrFun hsc j)).mp
      (hQ.2.2.1 γ' i j a b)
  · obtain ⟨γ', hal, hsc⟩ := I3'_conBack γ
    have ht' : t ∉ I3'.allowed γ' := by
      intro hm
      have hm' : t ∈ I3.allowed (I3'.conMap γ') := hm
      rw [hal] at hm'
      exact ht hm'
    exact (congrArg (fun F : Fin 3 → I3'Var => (List.ofFn fun k => Q (F k) (t k)).prod = 0)
      hsc).mp (hQ.2.2.2 γ' t ht')

theorem I3'_no_tracial_solution (𝒜 : Type u) [CStarAlgebra 𝒜] (h𝒜 : traceModel 𝒜)
    (p : (x : I3'.V) → I3'.D x → 𝒜) : ¬ IsSolution I3' p := fun hp =>
  (thm_tracial_gadgets.{u}).2.2.1 𝒜 h𝒜 _ (isSolution_I3_of_I3' hp)

def isoHom {B K : Type*} [Ring B] [StarRing B] [Fintype K] [DecidableEq K] (v : K → B)
    (h1 : ∀ k l, star (v k) * v l = if k = l then 1 else 0)
    (h2 : ∑ k, v k * star (v k) = 1) : Matrix K K B →+* B where
  toFun M := ∑ k, ∑ l, v k * M k l * star (v l)
  map_one' := by simp [Matrix.one_apply, h2]
  map_mul' M N := by
    have key : ∀ k l m, ∑ l', v k * M k l * star (v l) * (v l' * N l' m * star (v m)) =
        v k * M k l * N l m * star (v m) := by
      intro k l m
      have h : ∀ l', v k * M k l * star (v l) * (v l' * N l' m * star (v m)) =
          if l = l' then v k * M k l * N l' m * star (v m) else 0 := by
        intro l'
        have e : v k * M k l * star (v l) * (v l' * N l' m * star (v m)) =
            v k * M k l * (star (v l) * v l') * N l' m * star (v m) := by noncomm_ring
        rw [e, h1]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun l' _ => h l', Finset.sum_ite_eq]
      simp
    show ∑ k, ∑ m, v k * (M * N) k m * star (v m) =
      (∑ k, ∑ l, v k * M k l * star (v l)) * ∑ l', ∑ m, v l' * N l' m * star (v m)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have lhs : ∑ m, v k * (M * N) k m * star (v m) =
        ∑ l, ∑ m, v k * M k l * N l m * star (v m) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [lhs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => (key k l m).symm
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem isoHom_star {B K : Type*} [Ring B] [StarRing B] [Fintype K] [DecidableEq K] (v : K → B)
    (h1 : ∀ k l, star (v k) * v l = if k = l then 1 else 0)
    (h2 : ∑ k, v k * star (v k) = 1) (M : Matrix K K B) :
    isoHom v h1 h2 (star M) = star (isoHom v h1 h2 M) := by
  show ∑ k, ∑ l, v k * (star M) k l * star (v l) = star (∑ k, ∑ l, v k * M k l * star (v l))
  simp only [star_sum, star_mul, star_star, Matrix.star_apply]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem mapMatrix_star {B B' n : Type*} [Ring B] [StarRing B] [Ring B'] [StarRing B'] [Fintype n]
    [DecidableEq n] (f : B →+* B') (hf : ∀ x, f (star x) = star (f x)) (M : Matrix n n B) :
    f.mapMatrix (star M) = star (f.mapMatrix M) := by
  ext i j
  simp [Matrix.star_apply, hf]

def triple {B : Type*} [Mul B] (s : Fin 2 → B) : Fin 3 → B := ![s 0, s 1 * s 0, s 1 * s 1]

theorem triple_rel {B : Type*} [Ring B] [StarRing B] {s : Fin 2 → B}
    (h1 : ∀ k l, star (s k) * s l = if k = l then 1 else 0) :
    ∀ k l, star (triple s k) * triple s l = if k = l then 1 else 0 := by
  have e00 : star (s 0) * s 0 = 1 := by simpa using h1 0 0
  have e01 : star (s 0) * s 1 = 0 := by simpa using h1 0 1
  have e10 : star (s 1) * s 0 = 0 := by simpa using h1 1 0
  have e11 : star (s 1) * s 1 = 1 := by simpa using h1 1 1
  have f01 : ∀ x, star (s 0) * (s 1 * x) = 0 := fun x => by rw [← mul_assoc, e01, zero_mul]
  have f11 : ∀ x, star (s 1) * (s 1 * x) = x := fun x => by rw [← mul_assoc, e11, one_mul]
  intro k l
  fin_cases k <;> fin_cases l <;>
    simp [triple, star_mul, mul_assoc, e00, e01, e10, e11, f01, f11]

theorem triple_sum {B : Type*} [Ring B] [StarRing B] {s : Fin 2 → B}
    (h2 : ∑ k, s k * star (s k) = 1) : ∑ k, triple s k * star (triple s k) = 1 := by
  rw [Fin.sum_univ_two] at h2
  rw [Fin.sum_univ_three]
  show s 0 * star (s 0) + s 1 * s 0 * star (s 1 * s 0) + s 1 * s 1 * star (s 1 * s 1) = 1
  rw [star_mul, star_mul]
  calc s 0 * star (s 0) + s 1 * s 0 * (star (s 0) * star (s 1)) +
        s 1 * s 1 * (star (s 1) * star (s 1)) =
        s 0 * star (s 0) + s 1 * (s 0 * star (s 0) + s 1 * star (s 1)) * star (s 1) := by
          noncomm_ring
    _ = 1 := by rw [h2, mul_one, h2]

theorem I3'_solution_of_cuntz {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {t₀ t₁ : B} (h₀₀ : t₀ * star t₀ = 1) (h₁₁ : t₁ * star t₁ = 1) (h₀₁ : t₀ * star t₁ = 0)
    (h₁₀ : t₁ * star t₀ = 0) (hs : star t₀ * t₀ + star t₁ * t₁ = 1) :
    ∃ p : (x : I3'.V) → I3'.D x → B, IsSolution I3' p := by
  let s : Fin 2 → B := ![star t₀, star t₁]
  have hs1 : ∀ k l, star (s k) * s l = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [s, h₀₀, h₁₁, h₀₁, h₁₀]
  have hs2 : ∑ k, s k * star (s k) = 1 := by
    rw [Fin.sum_univ_two]
    simpa [s] using hs
  let φ₃ := isoHom (triple s) (triple_rel hs1) (triple_sum hs2)
  let φ := (isoHom s hs1 hs2).comp φ₃.mapMatrix
  have hφ : ∀ x, φ (star x) = star (φ x) := fun x => by
    show isoHom s hs1 hs2 (φ₃.mapMatrix (star x)) = star (isoHom s hs1 hs2 (φ₃.mapMatrix x))
    rw [mapMatrix_star φ₃ (isoHom_star _ _ _), isoHom_star]
  have hsol := isSolution_map φ hφ (I3_solution_of_cuntz h₀₀ h₁₁ h₀₁ h₁₀ hs)
  have hy1 : ∀ m, I3reflection t₀ t₁ (.y m 1) = !![0, 1; 1, 0] := fun _ => rfl
  have hy2 : ∀ m, I3reflection t₀ t₁ (.y m 2) = !![0, I3refl; I3refl, 0] := fun _ => rfl
  exact ⟨_, isSolution_I3'_of hsol
    (fun m c => congrArg (fun Y => φ (halfProj Y c)) ((hy1 m).trans (hy1 0).symm))
    (fun m c => congrArg (fun Y => φ (halfProj Y c)) ((hy2 m).trans (hy2 0).symm))⟩

theorem I3'_solution_lp (J : Type*) (e : J ⊕ J ≃ J) :
    ∃ p : (x : I3'.V) → I3'.D x → (lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2),
      IsSolution I3' p :=
  I3'_solution_of_cuntz (cuntzT_mul_star e false) (cuntzT_mul_star e true)
    (cuntzT_mul_star_true e) (cuntzT_mul_star_false e) (cuntzT_sum e)

theorem I3'_solution_l2 : ∃ p : (x : I3'.V) → I3'.D x → (ℓ2 →L[ℂ] ℓ2), IsSolution I3' p :=
  I3'_solution_lp ℕ Equiv.natSumNatEquivNat

theorem I3'_solvable_cstar : SolvableIn cstarModel.{u} I3' := by
  let e : ULift.{u} ℕ ⊕ ULift.{u} ℕ ≃ ULift.{u} ℕ :=
    (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
      (Equiv.natSumNatEquivNat.trans Equiv.ulift.symm)
  obtain ⟨p, hp⟩ := I3'_solution_lp (ULift.{u} ℕ) e
  have := nontrivial_lp_ops (ULift.{u} ℕ)
  exact ⟨lp (fun _ : ULift.{u} ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ULift.{u} ℕ => ℂ) 2, inferInstance,
    by show Nontrivial _; infer_instance, p, hp⟩

theorem tracialGadgets_I3' (e : Statements.BI.Const I3' ≃ Fin (Nat.card (Statements.BI.Const I3')))
    (orac : Bool) :
    HasGadget faithfulTraceModel.{u} orac (Statements.BI.B I3' e) ∧
      ¬ HasGadget cstarModel.{u} orac (Statements.BI.B I3' e) ∧
      ¬ HasGadget traceModel.{u} orac (Statements.BI.B I3' e) := by
  have hft : ¬ SolvableIn faithfulTraceModel.{u} I3' := by
    rintro ⟨𝒜, _, h𝒜, p, hp⟩
    obtain ⟨τ, hτ, -⟩ := h𝒜.2
    exact I3'_no_tracial_solution 𝒜 ⟨τ, hτ⟩ p hp
  have h1 := BI.hasGadget_of_not_solvable .faithfulTrace hft e orac
  have h2 := BI.not_hasGadget_of_solvable .cstar I3'_solvable_cstar.{u} e orac
  exact ⟨h1, h2, fun h => h2 (trace_gadget_iff.1.1 h)⟩

end P0025
