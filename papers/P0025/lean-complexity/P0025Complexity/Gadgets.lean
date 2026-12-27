module

public import P0025Complexity.Theorems

@[expose] public section

namespace P0025Complexity

open B0060 B0060.Statements B0127 B0127.Statements
open scoped ComplexOrder

universe u

def PowClassical (Q : Model.{u}) (orac : Bool) {σ : Signature} (A : Struct σ) (J : Type)
    [Fintype J] [DecidableEq J] : Prop :=
  ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 → ∀ p : (A.pow J).Dom → A.Dom → 𝒜,
    IsQHom orac (A.pow J) A p → IsClassical p

theorem powClassical_of_hasGadget {Q : Model.{u}}
    (hQ : Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
      Q = traceModel.{u} ∨ Q = cstarModel.{u})
    {σ : Signature} {A : Struct σ} {orac : Bool} (h : HasGadget Q orac A) (J : Type)
    [Fintype J] [DecidableEq J] : PowClassical Q orac A J := by
  intro 𝒟 _ h𝒟 p hp
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  · exact classical_of_hasGadget_finDim h J 𝒟 h𝒟 p hp
  · exact classical_of_hasGadget_qa h J 𝒟 h𝒟 p hp
  · exact classical_of_hasGadget_faithful h J 𝒟 h𝒟 p hp
  · exact classical_of_hasGadget (trace_gadget_iff.1.mp h) J 𝒟 p hp
  · exact classical_of_hasGadget h J 𝒟 p hp

theorem model_pointAlg {Q : Model.{u}}
    (hQ : Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
      Q = traceModel.{u} ∨ Q = cstarModel.{u}) : Q PointAlg.{u} := by
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  exacts [pointAlg_mem.1, qaModel_pointAlg, pointAlg_mem.2.1, pointAlg_mem.2.2.1,
    pointAlg_mem.2.2.2]

theorem cor_test_power (Q : Model.{u})
    (hQ : Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
      Q = traceModel.{u} ∨ Q = cstarModel.{u})
    {σ : Signature} (A : Struct σ) [DecidableEq A.Dom] (orac : Bool) :
    (HasGadget Q orac A ↔ PowClassical Q orac A (A.Dom × A.Dom)) ∧
      (HasGadget Q orac A → ∀ (J : Type) [Fintype J] [DecidableEq J],
        PowClassical Q orac A J) ∧
      (HasGadget Q false A → HasGadget Q true A) :=
  ⟨⟨fun h => powClassical_of_hasGadget hQ h _, hasGadget_of_classical Q (model_pointAlg hQ)⟩,
    fun h J _ _ => powClassical_of_hasGadget hQ h J,
    fun h => hasGadget_of_classical Q (model_pointAlg hQ) fun 𝒜 _ h𝒜 p hp =>
      powClassical_of_hasGadget hQ h _ 𝒜 h𝒜 p (hp.of_orac false)⟩

theorem hasGadget_mono {Q Q' : Model.{u}} (hQQ : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q' 𝒜 → Q 𝒜)
    (hQ' : Q' PointAlg.{u}) {σ : Signature} {A : Struct σ} [DecidableEq A.Dom] {orac : Bool}
    (h : PowClassical Q orac A (A.Dom × A.Dom)) : HasGadget Q' orac A :=
  hasGadget_of_classical Q' hQ' fun 𝒜 _ h𝒜 p hp => h 𝒜 (hQQ 𝒜 h𝒜) p hp

theorem cor_hierarchy :
    (∀ (orac : Bool) (σ : Signature) (A : Struct σ),
      (HasGadget cstarModel.{u} orac A ↔ HasGadget traceModel.{u} orac A) ∧
      (HasGadget cstarModel.{u} orac A → HasGadget faithfulTraceModel.{u} orac A) ∧
      (HasGadget faithfulTraceModel.{u} orac A → HasGadget qaModel.{u} orac A) ∧
      (HasGadget qaModel.{u} orac A → HasGadget finDimModel.{u} orac A)) ∧
    (∃ A : Struct BI.σ₀, ∀ orac : Bool, HasGadget faithfulTraceModel.{u} orac A ∧
      ¬ HasGadget traceModel.{u} orac A ∧ ¬ HasGadget cstarModel.{u} orac A) ∧
    (∃ A : Struct BI.σ₀, ∀ orac : Bool, HasGadget qaModel.{u} orac A ∧
      ¬ HasGadget faithfulTraceModel.{u} orac A) ∧
    ∃ A : Struct BI.σ₀, ∀ orac : Bool, HasGadget finDimModel.{u} orac A ∧
      ¬ HasGadget qaModel.{u} orac A := by
  refine ⟨fun orac σ A => ?_, ?_, ?_, ?_⟩
  · classical
    exact ⟨trace_gadget_iff.1.symm, trace_gadget_iff.2,
      fun h => hasGadget_mono (B0127.R0306.{u}).2.1 qaModel_pointAlg
        (powClassical_of_hasGadget (Or.inr (Or.inr (Or.inl rfl))) h _),
      fun h => hasGadget_mono (B0127.R0306.{u}).1 pointAlg_mem.1
        (powClassical_of_hasGadget (Or.inr (Or.inl rfl)) h _)⟩
  · refine ⟨BI.B I₃ (Finite.equivFin _), fun orac => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (tracialGadgetsStatement.{u}).2.2.2 (Finite.equivFin _) orac
    exact ⟨h1, h3, h2⟩
  · obtain ⟨I, -, -, h⟩ := (B0127.R0307.{u}).2
    exact ⟨BI.B I (Finite.equivFin _), fun orac => ⟨(h _ orac).1, (h _ orac).2.1⟩⟩
  · obtain ⟨I, -, -, h⟩ := (B0127.R0307.{u}).1
    exact ⟨BI.B I (Finite.equivFin _), fun orac => h _ orac⟩

theorem gadgetCharFor_of {Q : Model.{u}}
    (hQ : Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
      Q = cstarModel.{u})
    (I : ConstraintSystem) (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) :
    GadgetCharFor Q I e := by
  rcases hQ with rfl | rfl | rfl | rfl
  exacts [(BI.gadgetCharStatement.{u} I e).1, gadgetCharFor_qa I e,
    (BI.gadgetCharStatement.{u} I e).2.1, (BI.gadgetCharStatement.{u} I e).2.2]

theorem hasGadget_iff_not_solvable {Q : Model.{u}}
    (hQ : Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
      Q = cstarModel.{u})
    (I : ConstraintSystem) (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool) :
    HasGadget Q orac (BI.B I e) ↔ ¬ SolvableIn Q I :=
  iff_not_comm.mp (solvableIn_iff_not_hasGadget (gadgetCharFor_of hQ I e) orac)

theorem hasGadget_trace_iff (I : ConstraintSystem)
    (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool) :
    HasGadget traceModel.{u} orac (BI.B I e) ↔ ¬ SolvableIn cstarModel.{u} I :=
  trace_gadget_iff.1.trans (hasGadget_iff_not_solvable (Or.inr (Or.inr (Or.inr rfl))) I e orac)

theorem cor_framework (I : ConstraintSystem) (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) :
    (∀ Q : Model.{u}, (Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
        Q = cstarModel.{u}) →
      ∀ orac : Bool, HasGadget Q orac (BI.B I e) ↔ ¬ SolvableIn Q I) ∧
    (∀ orac : Bool, HasGadget traceModel.{u} orac (BI.B I e) ↔ ¬ SolvableIn cstarModel.{u} I) ∧
    (∀ Q : Model.{u}, (Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
        Q = traceModel.{u} ∨ Q = cstarModel.{u}) →
      ∀ (orac orac' : Bool) (e' : BI.Const I ≃ Fin (Nat.card (BI.Const I))),
        HasGadget Q orac (BI.B I e) ↔ HasGadget Q orac' (BI.B I e')) ∧
    ∀ Q : Model.{u}, (Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
        Q = cstarModel.{u}) → ¬ SolvableIn Q I →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 →
        ∀ p : ((BI.B I e).pow J).Dom → (BI.B I e).Dom → 𝒜,
          IsQHom true ((BI.B I e).pow J) (BI.B I e) p → IsClassical p := by
  refine ⟨fun Q hQ orac => hasGadget_iff_not_solvable hQ I e orac,
    fun orac => hasGadget_trace_iff I e orac, fun Q hQ orac orac' e' => ?_,
    fun Q hQ hns J _ _ 𝒜 _ h𝒜 p hp =>
      (gadgetCharFor_of hQ I e).2.2.2 hns J 𝒜 h𝒜 p (hp.of_orac false)⟩
  rcases hQ with rfl | rfl | rfl | rfl | rfl
  · exact (hasGadget_iff_not_solvable (Or.inl rfl) I e orac).trans
      (hasGadget_iff_not_solvable (Or.inl rfl) I e' orac').symm
  · exact (hasGadget_iff_not_solvable (Or.inr (Or.inl rfl)) I e orac).trans
      (hasGadget_iff_not_solvable (Or.inr (Or.inl rfl)) I e' orac').symm
  · exact (hasGadget_iff_not_solvable (Or.inr (Or.inr (Or.inl rfl))) I e orac).trans
      (hasGadget_iff_not_solvable (Or.inr (Or.inr (Or.inl rfl))) I e' orac').symm
  · exact (hasGadget_trace_iff I e orac).trans (hasGadget_trace_iff I e' orac').symm
  · exact (hasGadget_iff_not_solvable (Or.inr (Or.inr (Or.inr rfl))) I e orac).trans
      (hasGadget_iff_not_solvable (Or.inr (Or.inr (Or.inr rfl))) I e' orac').symm

theorem liftMatrix_injective (n : ℕ) : Function.Injective (liftMatrix.{u} n) := fun M N h =>
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).injective
    (show Matrix.reindexAlgEquiv ℂ ℂ (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)) M =
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)) N from h)

def MatGadget (orac : Bool) {σ : Signature} (A G : Struct σ) (x y : G.Dom) : Prop :=
  (∀ a b : A.Dom, ∃ n : ℕ, 0 < n ∧ ∃ p : G.Dom → A.Dom → Mat n,
      IsQHom orac G A p ∧ p x a = 1 ∧ p y b = 1) ∧
    ∀ n : ℕ, 0 < n → ∀ p : G.Dom → A.Dom → Mat n, IsQHom orac G A p →
      ∀ a b, Commute (p x a) (p y b)

theorem cor_matrices :
    (∀ I : ConstraintSystem, SolvableIn finDimModel.{u} I ↔
      ∃ n : ℕ, 0 < n ∧ ∃ p : (x : I.V) → I.D x → Mat n, IsSolution I p) ∧
    ∀ (orac : Bool) (σ : Signature) (A G : Struct σ) (x y : G.Dom),
      IsGadget finDimModel.{u} orac A G x y ↔ MatGadget orac A G x y := by
  refine ⟨fun I => ⟨?_, ?_⟩, fun orac σ A G x y => ⟨?_, ?_⟩⟩
  · rintro ⟨𝒜, _, h𝒜, p, hp⟩
    obtain ⟨n, hn, ρ, -⟩ := exists_injective_mat h𝒜
    exact ⟨n, hn, _, isSolution_map (ρ : 𝒜 →+* Mat n) (fun z => map_star ρ z) hp⟩
  · rintro ⟨n, hn, p, hp⟩
    exact ⟨_, inferInstance, finDimModel_liftMatrix.{u} hn, _,
      isSolution_map (liftMatrix.{u} n : _ →+* _) (fun z => map_star (liftMatrix.{u} n) z) hp⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ?_, fun n hn p hp a b => ?_⟩
    · obtain ⟨𝒜, _, h𝒜, p, hp, hx, hy⟩ := h1 a b
      obtain ⟨n, hn, ρ, -⟩ := exists_injective_mat h𝒜
      exact ⟨n, hn, fun g c => ρ (p g c), IsQHom.map ρ hp, by simp only [hx, map_one],
        by simp only [hy, map_one]⟩
    · have hc := h2 _ (finDimModel_liftMatrix.{u} hn) (fun g c => liftMatrix.{u} n (p g c))
        (IsQHom.map (liftMatrix.{u} n) hp) a b
      have h3 : p x a * p y b = p y b * p x a :=
        liftMatrix_injective.{u} n (by rw [map_mul, map_mul]; exact hc.eq)
      exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ?_, fun 𝒜 _ h𝒜 p hp a b => ?_⟩
    · obtain ⟨n, hn, p, hp, hx, hy⟩ := h1 a b
      exact ⟨_, inferInstance, finDimModel_liftMatrix.{u} hn, fun g c => liftMatrix.{u} n (p g c),
        IsQHom.map (liftMatrix.{u} n) hp, by simp only [hx, map_one], by simp only [hy, map_one]⟩
    · obtain ⟨n, hn, ρ, hρ⟩ := exists_injective_mat h𝒜
      have hc := h2 n hn (fun g c => ρ (p g c)) (IsQHom.map ρ hp) a b
      have h3 : p x a * p y b = p y b * p x a := hρ (by rw [map_mul, map_mul]; exact hc.eq)
      exact h3

end P0025Complexity
