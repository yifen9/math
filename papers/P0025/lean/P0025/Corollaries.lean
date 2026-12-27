module

public import P0025.Theorems

@[expose] public section

namespace P0025

open B0060 B0060.Statements
open scoped ComplexOrder

universe u

variable {σ : Signature}

def ClassicalAtPower (Q : Model.{u}) (orac : Bool) (A : Struct σ) (J : Type) [Fintype J]
    [DecidableEq J] : Prop :=
  ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 → ∀ p : (A.pow J).Dom → A.Dom → 𝒜,
    IsQHom orac (A.pow J) A p → IsClassical p

def TestPowerChar (Q : Model.{u}) (orac : Bool) (A : Struct σ) [DecidableEq A.Dom] : Prop :=
  (HasGadget Q orac A ↔ ClassicalAtPower Q orac A (A.Dom × A.Dom)) ∧
    (HasGadget Q orac A → ∀ (J : Type) [Fintype J] [DecidableEq J], ClassicalAtPower Q orac A J) ∧
    (HasGadget Q false A → HasGadget Q true A)

theorem testPowerChar_of_model (Q : Model.{u}) (hQ1 : Q PointAlg.{u})
    (hQ2 : ∀ (orac : Bool) (A : Struct σ), HasGadget Q orac A →
      ∀ (J : Type) [Fintype J] [DecidableEq J], ClassicalAtPower Q orac A J)
    (orac : Bool) (A : Struct σ) [DecidableEq A.Dom] : TestPowerChar Q orac A :=
  ⟨⟨fun h => hQ2 orac A h _, fun h => hasGadget_of_classical Q hQ1 h⟩, hQ2 orac A,
    fun h => hasGadget_of_classical Q hQ1 fun 𝒜 _ h𝒜 p hp =>
      hQ2 false A h _ 𝒜 h𝒜 p (hp.of_orac false)⟩

theorem cor_test_power_cstar (orac : Bool) (A : Struct σ) [DecidableEq A.Dom] :
    TestPowerChar cstarModel.{u} orac A :=
  testPowerChar_of_model _ pointAlg_mem.2.2.2
    (fun _ _ h J _ _ 𝒜 _ _ p hp => classical_of_hasGadget h J 𝒜 p hp) orac A

theorem cor_test_power_trace (orac : Bool) (A : Struct σ) [DecidableEq A.Dom] :
    TestPowerChar traceModel.{u} orac A :=
  testPowerChar_of_model _ pointAlg_mem.2.2.1
    (fun _ _ h J _ _ 𝒜 _ _ p hp => classical_of_hasGadget (cstar_of_trace_gadget h) J 𝒜 p hp)
    orac A

abbrev Enum (I : ConstraintSystem) : Type :=
  Statements.BI.Const I ≃ Fin (Nat.card (Statements.BI.Const I))

theorem hasGadget_iff_of_char {Q : Model.{u}} {I : ConstraintSystem} {e : Enum I}
    (h : GadgetCharFor Q I e) (orac : Bool) :
    HasGadget Q orac (Statements.BI.B I e) ↔ ¬ SolvableIn Q I := by
  cases orac
  · exact (not_iff_comm.mp h.2.2.1.symm).symm
  · exact (not_iff_comm.mp h.2.1.symm).symm

theorem cor_family (I : ConstraintSystem) (e : Enum I) (orac : Bool) :
    (HasGadget finDimModel.{u} orac (Statements.BI.B I e) ↔ ¬ SolvableIn finDimModel.{u} I) ∧
    (HasGadget faithfulTraceModel.{u} orac (Statements.BI.B I e) ↔
      ¬ SolvableIn faithfulTraceModel.{u} I) ∧
    (HasGadget traceModel.{u} orac (Statements.BI.B I e) ↔ ¬ SolvableIn cstarModel.{u} I) ∧
    (HasGadget cstarModel.{u} orac (Statements.BI.B I e) ↔ ¬ SolvableIn cstarModel.{u} I) :=
  have h := thm_gadget_char.{u} I e
  ⟨hasGadget_iff_of_char h.1 orac, hasGadget_iff_of_char h.2.1 orac,
    ((thm_tracial_gadgets.{u}).1 _ _ orac).1.trans (hasGadget_iff_of_char h.2.2 orac),
    hasGadget_iff_of_char h.2.2 orac⟩

theorem cor_family_indep (Q : Model.{u})
    (hQ : Q = finDimModel ∨ Q = faithfulTraceModel ∨ Q = traceModel ∨ Q = cstarModel)
    (I : ConstraintSystem) (e e' : Enum I) (orac orac' : Bool) :
    HasGadget Q orac (Statements.BI.B I e) ↔ HasGadget Q orac' (Statements.BI.B I e') := by
  rcases hQ with rfl | rfl | rfl | rfl
  · exact (cor_family I e orac).1.trans (cor_family I e' orac').1.symm
  · exact (cor_family I e orac).2.1.trans (cor_family I e' orac').2.1.symm
  · exact (cor_family I e orac).2.2.1.trans (cor_family I e' orac').2.2.1.symm
  · exact (cor_family I e orac).2.2.2.trans (cor_family I e' orac').2.2.2.symm

theorem cor_oracular_powers {Q : Model.{u}} {I : ConstraintSystem} {e : Enum I}
    (h : GadgetCharFor Q I e) (hI : ¬ SolvableIn Q I) (J : Type) [Fintype J] [DecidableEq J] :
    ClassicalAtPower Q true (Statements.BI.B I e) J :=
  fun 𝒜 _ h𝒜 p hp => h.2.2.2 hI J 𝒜 h𝒜 p (hp.of_orac false)

theorem cor_threshold (X A : Struct σ) (orac : Bool) (har : orac = false → ∀ R, σ.arity R ≤ 2) :
    (∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : X.Dom → A.Dom → 𝒜),
        IsQHom orac X A p → maxComm p ≠ 0 → c ≤ maxComm p := by
  constructor
  · intro hns
    obtain ⟨C, hC1, hC⟩ := ((thm_comm_gap.{u} σ X A orac har).2.1).mp hns
    refine ⟨1 / C, one_div_pos.mpr (by linarith), fun 𝒜 _ p hp hne => ?_⟩
    have h0 : 0 ≤ maxComm p := NNReal.coe_nonneg _
    have hpos : 0 < maxComm p := lt_of_le_of_ne h0 (Ne.symm hne)
    have hle := hC 𝒜 p hp
    have hCpos : 0 < C := by linarith
    rw [div_le_iff₀ hCpos]
    nlinarith
  · rintro ⟨c, hc, hb⟩ α β hα hβ hs
    have ht0 : 0 ≤ min (c / 2) (1 / 2) := le_min (by linarith) (by norm_num)
    obtain ⟨p, hp, hpt⟩ := family_of_splits (𝒟 := C(PUnit.{u + 1}, M₂)) hα hβ hs har
      constM₂.{u} (min (c / 2) (1 / 2)) ht0 (min_le_right _ _)
    have hpos : 0 < min (c / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hcb := hb _ p hp (by rw [hpt]; exact hpos.ne')
    rw [hpt] at hcb
    have hmin := min_le_left (c / 2) (1 / 2)
    linarith

theorem splits_iff_finset (orac : Bool) (X A : Struct σ) (α β : X.Dom → A.Dom) :
    Splits orac X A α β ↔ ∃ U : Finset X.Dom, (∃ x ∈ U, α x ≠ β x) ∧ (∃ y ∉ U, α y ≠ β y) ∧
      ∀ x ∈ U, ∀ y ∉ U, α x ≠ β x → α y ≠ β y →
        ¬ Joined orac X A α β x y ∧ ¬ Joined orac X A α β y x := by
  classical
  constructor
  · rintro ⟨U, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩, h⟩
    exact ⟨Finset.univ.filter (· ∈ U), ⟨x, by simpa using hx, hxa⟩, ⟨y, by simpa using hy, hya⟩,
      fun x hx y hy => h x (by simpa using hx) y (by simpa using hy)⟩
  · rintro ⟨U, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩, h⟩
    exact ⟨(U : Set X.Dom), ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩, fun x hx y hy => h x hx y hy⟩

def cor_split_decidable (orac : Bool) (X A : Struct σ) [DecidableEq X.Dom] [DecidableEq A.Dom]
    [∀ R, DecidablePred (· ∈ X.rel R)] [∀ R, DecidablePred (· ∈ A.rel R)] :
    Decidable (∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β) :=
  haveI : ∀ α β x y, Decidable (Joined orac X A α β x y) := fun _ _ _ _ => by
    unfold Statements.Joined
    infer_instance
  haveI : ∀ α, Decidable (IsHom X A α) := fun _ => by
    unfold IsHom
    infer_instance
  decidable_of_iff (∀ α β, IsHom X A α → IsHom X A β → ¬ ∃ U : Finset X.Dom,
      (∃ x ∈ U, α x ≠ β x) ∧ (∃ y ∉ U, α y ≠ β y) ∧ ∀ x ∈ U, ∀ y ∉ U, α x ≠ β x → α y ≠ β y →
        ¬ Joined orac X A α β x y ∧ ¬ Joined orac X A α β y x)
    (by simp only [splits_iff_finset])

def listStruct (σ : Signature) (n : ℕ) (rel : (R : σ.Sym) → List (Fin (σ.arity R) → Fin n)) :
    Struct σ where
  Dom := Fin n
  rel R := {t | t ∈ rel R}

def cor_split_decidable_lists (orac : Bool) (n m : ℕ)
    (rX : (R : σ.Sym) → List (Fin (σ.arity R) → Fin n))
    (rA : (R : σ.Sym) → List (Fin (σ.arity R) → Fin m)) :
    Decidable (∀ α β, IsHom (listStruct σ n rX) (listStruct σ m rA) α →
      IsHom (listStruct σ n rX) (listStruct σ m rA) β →
        ¬ Splits orac (listStruct σ n rX) (listStruct σ m rA) α β) :=
  letI : DecidableEq (listStruct σ n rX).Dom := inferInstanceAs (DecidableEq (Fin n))
  letI : DecidableEq (listStruct σ m rA).Dom := inferInstanceAs (DecidableEq (Fin m))
  letI : ∀ R, DecidablePred (· ∈ (listStruct σ n rX).rel R) :=
    fun R (t : Fin (σ.arity R) → Fin n) =>
      inferInstanceAs (Decidable (t ∈ rX R))
  letI : ∀ R, DecidablePred (· ∈ (listStruct σ m rA).rel R) :=
    fun R (t : Fin (σ.arity R) → Fin m) =>
      inferInstanceAs (Decidable (t ∈ rA R))
  cor_split_decidable orac _ _

def i3VarEquiv : I3Var ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 7) where
  toFun
    | .p => .inl ()
    | .q => .inr (.inl ())
    | .r => .inr (.inr (.inl ()))
    | .i m => .inr (.inr (.inr (.inl m)))
    | .y m l => .inr (.inr (.inr (.inr (m, l))))
  invFun
    | .inl _ => .p
    | .inr (.inl _) => .q
    | .inr (.inr (.inl _)) => .r
    | .inr (.inr (.inr (.inl m))) => .i m
    | .inr (.inr (.inr (.inr (m, l)))) => .y m l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | ⟨_, _⟩ <;> rfl

def i3ConEquiv : I3Con ≃ Unit ⊕ (Fin 3 × Fin 6) where
  toFun
    | .one => .inl ()
    | .par m l => .inr (m, l)
  invFun
    | .inl _ => .one
    | .inr (m, l) => .par m l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

theorem card_I3Var : Fintype.card I3Var = 27 := by
  rw [Fintype.card_congr i3VarEquiv]
  simp

theorem card_I3Con : Fintype.card I3Con = 19 := by
  rw [Fintype.card_congr i3ConEquiv]
  simp

theorem cor_size : Fintype.card I₃.V = 27 ∧ Fintype.card I₃.Con = 19 ∧
    (∀ γ, I₃.arity γ = 3) ∧ ∀ x, I₃.D x = Bool :=
  ⟨card_I3Var, card_I3Con, fun _ => rfl, fun _ => rfl⟩

theorem cor_solvable_trace_iff (I : ConstraintSystem) :
    SolvableIn traceModel.{u} I ↔ SolvableIn faithfulTraceModel.{u} I := by
  constructor
  · rintro ⟨𝒜, _, ⟨τ, hτ⟩, p, hp⟩
    let _ := CStarAlgebra.spectralOrder 𝒜
    let _ := CStarAlgebra.spectralOrderedRing 𝒜
    obtain ⟨f, hf⟩ := exists_posMap_of_tracialState τ hτ
    have hf1 : f 1 = 1 := by rw [hf]; exact hτ.1
    have htf : ∀ a b, f (a * b) = f (b * a) := fun a b => by rw [hf, hf]; exact hτ.2.2 a b
    exact ⟨copiesAlg f f, inferInstance,
      ⟨copiesAlg_nontrivial hf1 hf1, productState f f,
        productState_faithful_tracial hf1 hf1 htf htf⟩,
      _, isSolution_map (leftHom f f : 𝒜 →+* copiesAlg f f) (fun x => map_star (leftHom f f) x) hp⟩
  · rintro ⟨𝒜, _, ⟨-, τ, hτ, -⟩, p, hp⟩
    exact ⟨𝒜, inferInstance, ⟨τ, hτ⟩, p, hp⟩

theorem not_solvable_trace_I3 : ¬ SolvableIn traceModel.{u} I₃ := by
  rintro ⟨𝒜, _, h𝒜, p, hp⟩
  exact (thm_tracial_gadgets.{u}).2.2.1 𝒜 h𝒜 p hp

theorem cor_trace_char_fails (e : Enum I₃) : ¬ GadgetCharFor traceModel.{u} I₃ e := fun h =>
  not_solvable_trace_I3 (h.2.1.mpr ((thm_tracial_gadgets.{u}).2.2.2 e true).2.2)

theorem cor_trace_solvable_vs_gadget :
    (∀ I : ConstraintSystem, SolvableIn traceModel.{u} I ↔ SolvableIn faithfulTraceModel.{u} I) ∧
      ∀ e : Enum I₃, ¬ GadgetCharFor traceModel.{u} I₃ e :=
  ⟨cor_solvable_trace_iff, cor_trace_char_fails⟩

end P0025
