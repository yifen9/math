module

public import P0025Complexity.Theorems

@[expose] public section

namespace P0025Complexity

open B0060 B0060.Statements B0127 B0127.Statements

universe u

def i3VarEquiv : I3Var ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin 3 ⊕ Fin 3 × Fin 7 where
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
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | m | ⟨m, l⟩ <;> rfl

def i3ConEquiv : I3Con ≃ Unit ⊕ Fin 3 × Fin 6 where
  toFun
    | .one => .inl ()
    | .par m l => .inr (m, l)
  invFun
    | .inl _ => .one
    | .inr (m, l) => .par m l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨m, l⟩ <;> rfl

def kVarEquiv : KVar ≃ KBase ⊕ Fin 11 × Fin 7 where
  toFun
    | .base v => .inl v
    | .aux κ l => .inr (κ, l)
  invFun
    | .inl v => .base v
    | .inr (κ, l) => .aux κ l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨κ, l⟩ <;> rfl

def kConEquiv : KCon ≃ Fin 4 ⊕ Fin 11 × Fin 6 where
  toFun
    | .lin l => .inl l
    | .conj κ r => .inr (κ, r)
  invFun
    | .inl l => .lin l
    | .inr (κ, r) => .conj κ r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with l | ⟨κ, r⟩ <;> rfl

theorem card_KBase : Fintype.card KBase = 19 := by decide

theorem card_I3Var : Fintype.card I₃.V = 27 :=
  (Fintype.card_congr i3VarEquiv).trans (by simp)

theorem card_I3Con : Fintype.card I₃.Con = 19 :=
  (Fintype.card_congr i3ConEquiv).trans (by simp)

theorem card_KVar : Fintype.card systemK.V = 96 :=
  (Fintype.card_congr kVarEquiv).trans (by simp [card_KBase])

theorem card_KCon : Fintype.card systemK.Con = 70 :=
  (Fintype.card_congr kConEquiv).trans (by simp)

theorem cor_sizes :
    Fintype.card I₃.V = 27 ∧ Fintype.card I₃.Con = 19 ∧ (∀ γ, I₃.arity γ = 3) ∧
      (∃ p : (x : I₃.V) → I₃.D x → CStarMatrix (Fin 6) (Fin 6) (ℓ2 →L[ℂ] ℓ2),
        IsSolution I₃ p) ∧
      (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], traceModel 𝒜 →
        ∀ p : (x : I₃.V) → I₃.D x → 𝒜, ¬ IsSolution I₃ p) ∧
      Fintype.card systemK.V = 96 ∧ Fintype.card systemK.Con = 70 ∧
      (∀ γ, systemK.arity γ = 3) ∧
      (∀ γ : systemK.Con, ∃ b : Bool, @id (Finset (Fin 3 → Bool)) (systemK.allowed γ) =
        Finset.univ.filter fun t => (t 0 ^^ t 1 ^^ t 2) = b) ∧
      SolvableIn qaModel.{u} systemK ∧ ¬ SolvableIn finDimModel.{u} systemK :=
  ⟨card_I3Var, card_I3Con, fun _ => rfl, (tracialGadgetsStatement.{u}).2.1,
    (tracialGadgetsStatement.{u}).2.2.1, card_KVar, card_KCon, fun _ => rfl,
    fun γ => ⟨KCon.parity γ, rfl⟩, solvable_qa_systemK, not_solvable_finDim_systemK⟩

section Elements

variable (I : ConstraintSystem)

def numVar : ℕ := Fintype.card I.V + Fintype.card I.Con + 2

def numVal : ℕ := ∑ x, Fintype.card (I.D x) + ∑ γ, (I.allowed γ).card + 4

def numPos : ℕ := ∑ γ, I.arity γ

def numTable : ℕ := numVar I + numPos I + 3

def numConst : ℕ := 3 + numVal I + numTable I

def numBase : ℕ := numVar I + 1 + numConst I

def varEquiv : BI.Var I ≃ I.V ⊕ I.Con ⊕ Bool where
  toFun
    | .var x => .inl x
    | .row γ => .inr (.inl γ)
    | .u => .inr (.inr false)
    | .v => .inr (.inr true)
  invFun
    | .inl x => .var x
    | .inr (.inl γ) => .row γ
    | .inr (.inr false) => .u
    | .inr (.inr true) => .v
  left_inv z := by cases z <;> rfl
  right_inv s := by rcases s with x | γ | ⟨⟩ | ⟨⟩ <;> rfl

def valEquiv : (Σ z : BI.Var I, z.Val) ≃
    (Σ x, I.D x) ⊕ (Σ γ, ↥(I.allowed γ)) ⊕ Bool ⊕ Bool where
  toFun
    | ⟨.var x, a⟩ => .inl ⟨x, a⟩
    | ⟨.row γ, t⟩ => .inr (.inl ⟨γ, t⟩)
    | ⟨.u, b⟩ => .inr (.inr (.inl b))
    | ⟨.v, b⟩ => .inr (.inr (.inr b))
  invFun
    | .inl ⟨x, a⟩ => ⟨.var x, a⟩
    | .inr (.inl ⟨γ, t⟩) => ⟨.row γ, t⟩
    | .inr (.inr (.inl b)) => ⟨.u, b⟩
    | .inr (.inr (.inr b)) => ⟨.v, b⟩
  left_inv s := by rcases s with ⟨_ | _ | _ | _, _⟩ <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> rfl

def tableEquiv : BI.Table I ≃ BI.Var I ⊕ (Σ γ, Fin (I.arity γ)) ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .E z => .inl z
    | .G γ i => .inr (.inl ⟨γ, i⟩)
    | .NOT => .inr (.inr (.inl ()))
    | .AND => .inr (.inr (.inr (.inl ())))
    | .M => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl z => .E z
    | .inr (.inl ⟨γ, i⟩) => .G γ i
    | .inr (.inr (.inl _)) => .NOT
    | .inr (.inr (.inr (.inl _))) => .AND
    | .inr (.inr (.inr (.inr _))) => .M
  left_inv T := by cases T <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

def constEquiv : BI.Const I ≃ Unit ⊕ Unit ⊕ Unit ⊕ (Σ z : BI.Var I, z.Val) ⊕ BI.Table I where
  toFun
    | .zero => .inl ()
    | .one => .inr (.inl ())
    | .col => .inr (.inr (.inl ()))
    | .val z a => .inr (.inr (.inr (.inl ⟨z, a⟩)))
    | .table T => .inr (.inr (.inr (.inr T)))
  invFun
    | .inl _ => .zero
    | .inr (.inl _) => .one
    | .inr (.inr (.inl _)) => .col
    | .inr (.inr (.inr (.inl ⟨z, a⟩))) => .val z a
    | .inr (.inr (.inr (.inr T))) => .table T
  left_inv κ := by cases κ <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨_, _⟩ | _ <;> rfl

def baseEquiv : BI.Base I ≃ BI.Var I ⊕ Unit ⊕ BI.Const I where
  toFun
    | .var z => .inl z
    | .s => .inr (.inl ())
    | .const κ => .inr (.inr κ)
  invFun
    | .inl z => .var z
    | .inr (.inl _) => .s
    | .inr (.inr κ) => .const κ
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with _ | ⟨⟩ | _ <;> rfl

def eltEquiv : BI.Elt I ≃ BI.Base I ⊕ Σ T : BI.Table I, ↥(T.tuples I) where
  toFun
    | .base o => .inl o
    | .row T t h => .inr ⟨T, ⟨t, h⟩⟩
  invFun
    | .inl o => .base o
    | .inr ⟨T, ⟨t, h⟩⟩ => .row T t h
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _, _⟩ <;> rfl

def tuplesEquiv : (Σ T : BI.Table I, ↥(T.tuples I)) ≃
    (Σ z : BI.Var I, ↥((BI.Table.E z).tuples I)) ⊕
      (Σ γ, Σ i : Fin (I.arity γ), ↥((BI.Table.G γ i).tuples I)) ⊕
      ↥((BI.Table.NOT : BI.Table I).tuples I) ⊕ ↥((BI.Table.AND : BI.Table I).tuples I) ⊕
      ↥((BI.Table.M : BI.Table I).tuples I) where
  toFun
    | ⟨.E z, t⟩ => .inl ⟨z, t⟩
    | ⟨.G γ i, t⟩ => .inr (.inl ⟨γ, i, t⟩)
    | ⟨.NOT, t⟩ => .inr (.inr (.inl t))
    | ⟨.AND, t⟩ => .inr (.inr (.inr (.inl t)))
    | ⟨.M, t⟩ => .inr (.inr (.inr (.inr t)))
  invFun
    | .inl ⟨z, t⟩ => ⟨.E z, t⟩
    | .inr (.inl ⟨γ, i, t⟩) => ⟨.G γ i, t⟩
    | .inr (.inr (.inl t)) => ⟨.NOT, t⟩
    | .inr (.inr (.inr (.inl t))) => ⟨.AND, t⟩
    | .inr (.inr (.inr (.inr t))) => ⟨.M, t⟩
  left_inv s := by rcases s with ⟨_ | _ | _ | _ | _, _⟩ <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _, _⟩ | _ | _ | _ <;> rfl

theorem card_var : Nat.card (BI.Var I) = numVar I := by
  rw [Nat.card_congr (varEquiv I), Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]
  unfold numVar
  omega

theorem card_valSigma : Nat.card (Σ z : BI.Var I, z.Val) = numVal I := by
  rw [Nat.card_congr (valEquiv I), Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_coe, Fintype.card_bool]
  unfold numVal
  omega

theorem card_table : Nat.card (BI.Table I) = numTable I := by
  rw [Nat.card_congr (tableEquiv I), Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    card_var]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]
  unfold numTable numPos
  omega

theorem card_const : Nat.card (BI.Const I) = numConst I := by
  rw [Nat.card_congr (constEquiv I), Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    card_valSigma, card_table]
  simp only [Nat.card_eq_fintype_card, Fintype.card_unit]
  unfold numConst
  omega

theorem card_base : Nat.card (BI.Base I) = numBase I := by
  rw [Nat.card_congr (baseEquiv I), Nat.card_sum, Nat.card_sum, card_var, card_const]
  simp only [Nat.card_eq_fintype_card, Fintype.card_unit]
  unfold numBase
  omega

theorem bit_injective : Function.Injective (BI.bit I) := by
  intro a b h
  cases a <;> cases b <;> simp_all [BI.bit]

theorem card_tuples_E (z : BI.Var I) :
    Nat.card ↥((BI.Table.E z).tuples I) = 1 + Nat.card z.Val := by
  have hinj : Function.Injective fun a : z.Val =>
      (![.const .col, .const (.val z a)] : Fin 2 → BI.Base I) := fun a b h => by
    simpa using congrFun h 1
  have hdisj : Disjoint ({![.s, .var z]} : Set (Fin 2 → BI.Base I))
      (Set.range fun a : z.Val => (![.const .col, .const (.val z a)] : Fin 2 → BI.Base I)) :=
    Set.disjoint_singleton_left.mpr (by rintro ⟨a, ha⟩; simpa using congrFun ha 0)
  rw [Nat.card_coe_set_eq]
  show (({![.s, .var z]} : Set (Fin 2 → BI.Base I)) ∪
    Set.range fun a : z.Val => (![.const .col, .const (.val z a)] : Fin 2 → BI.Base I)).ncard = _
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
    Set.ncard_range_of_injective hinj]

theorem card_tuples_G (γ : I.Con) (i : Fin (I.arity γ)) :
    Nat.card ↥((BI.Table.G γ i).tuples I) = 1 + (I.allowed γ).card := by
  have hinj : Function.Injective fun t : ↥(I.allowed γ) =>
      (![.const (.val (.row γ) t), .const (.val (.var (I.scope γ i)) (t.1 i))] :
        Fin 2 → BI.Base I) := fun a b h => by
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, BI.Base.const.injEq] at h0
    injection h0
  have hdisj : Disjoint ({![.var (.row γ), .var (.var (I.scope γ i))]} : Set (Fin 2 → BI.Base I))
      (Set.range fun t : ↥(I.allowed γ) =>
        (![.const (.val (.row γ) t), .const (.val (.var (I.scope γ i)) (t.1 i))] :
          Fin 2 → BI.Base I)) :=
    Set.disjoint_singleton_left.mpr (by rintro ⟨a, ha⟩; simpa using congrFun ha 0)
  rw [Nat.card_coe_set_eq]
  show (({![.var (.row γ), .var (.var (I.scope γ i))]} : Set (Fin 2 → BI.Base I)) ∪
    Set.range fun t : ↥(I.allowed γ) =>
      (![.const (.val (.row γ) t), .const (.val (.var (I.scope γ i)) (t.1 i))] :
        Fin 2 → BI.Base I)).ncard = _
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem card_tuples_NOT : Nat.card ↥((BI.Table.NOT : BI.Table I).tuples I) = 2 := by
  have hne : (![BI.bit I false, BI.bit I true] : Fin 2 → BI.Base I) ≠
      ![BI.bit I true, BI.bit I false] := fun h => by
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact Bool.false_ne_true (bit_injective I h0)
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_pair hne

theorem card_tuples_AND : Nat.card ↥((BI.Table.AND : BI.Table I).tuples I) = 4 := by
  have hinj : Function.Injective fun ab : Bool × Bool =>
      (![BI.bit I ab.1, BI.bit I ab.2, BI.bit I (ab.1 && ab.2)] : Fin 3 → BI.Base I) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [bit_injective I h0, bit_injective I h1]
  rw [Nat.card_coe_set_eq]
  show (Set.range fun ab : Bool × Bool =>
    (![BI.bit I ab.1, BI.bit I ab.2, BI.bit I (ab.1 && ab.2)] : Fin 3 → BI.Base I)).ncard = 4
  rw [Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_bool]

theorem card_tuples_M : Nat.card ↥((BI.Table.M : BI.Table I).tuples I) =
    2 * Nat.card (BI.Base I) := by
  have h1 : Function.Injective fun w : BI.Base I =>
      (![BI.bit I true, w, w] : Fin 3 → BI.Base I) := fun a b h => by
    simpa using congrFun h 1
  have h2 : Function.Injective fun w : BI.Base I =>
      (![BI.bit I false, w, BI.bit I false] : Fin 3 → BI.Base I) := fun a b h => by
    simpa using congrFun h 1
  have hd : Disjoint (Set.range fun w : BI.Base I =>
      (![BI.bit I true, w, w] : Fin 3 → BI.Base I))
      (Set.range fun w : BI.Base I =>
        (![BI.bit I false, w, BI.bit I false] : Fin 3 → BI.Base I)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h0 := congrFun hb 0
    simp only [Matrix.cons_val_zero] at h0
    exact Bool.false_ne_true (bit_injective I h0)
  rw [Nat.card_coe_set_eq]
  show ((Set.range fun w : BI.Base I => (![BI.bit I true, w, w] : Fin 3 → BI.Base I)) ∪
    Set.range fun w : BI.Base I =>
      (![BI.bit I false, w, BI.bit I false] : Fin 3 → BI.Base I)).ncard = _
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.ncard_range_of_injective h1,
    Set.ncard_range_of_injective h2, two_mul]

theorem card_elt : Fintype.card (BI.Elt I) = 3 * numBase I + numVar I + numVal I +
    ∑ γ, I.arity γ * (1 + (I.allowed γ).card) + 6 := by
  let _inst : Fintype (BI.Var I) := Fintype.ofEquiv _ (varEquiv I).symm
  have hE : Nat.card (Σ z : BI.Var I, ↥((BI.Table.E z).tuples I)) = numVar I + numVal I := by
    have hv : Nat.card (Σ z : BI.Var I, z.Val) = ∑ z : BI.Var I, Nat.card z.Val :=
      Nat.card_sigma
    rw [Nat.card_sigma]
    simp only [card_tuples_E]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_var, ← hv, card_valSigma]
  have hG : Nat.card (Σ γ, Σ i : Fin (I.arity γ), ↥((BI.Table.G γ i).tuples I)) =
      ∑ γ, I.arity γ * (1 + (I.allowed γ).card) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Nat.card_sigma]
    simp only [card_tuples_G]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (eltEquiv I), Nat.card_sum,
    Nat.card_congr (tuplesEquiv I), Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, hE,
    hG, card_tuples_NOT, card_tuples_AND, card_tuples_M, card_base]
  omega

end Elements

theorem card_parity (b : Bool) :
    (Finset.univ.filter fun t : Fin 3 → Bool => (t 0 ^^ t 1 ^^ t 2) = b).card = 4 := by
  cases b <;> decide

theorem card_elt_I3 : Fintype.card (BI.Elt I₃) = 1348 := by
  have hone : (I3.allowed .one).card = 3 := by decide
  have hR : ∑ γ : I₃.Con, (I₃.allowed γ).card = 75 := by
    refine (Fintype.sum_equiv i3ConEquiv (fun γ : I3Con => (I3.allowed γ).card)
      (Sum.elim (fun _ => 3) (fun _ => 4)) ?_).trans ?_
    · rintro (_ | ⟨m, l⟩)
      · exact hone
      · exact card_parity _
    · simp
  have hD : ∑ x : I₃.V, Fintype.card (I₃.D x) = 54 := by
    show ∑ _x : I₃.V, Fintype.card Bool = 54
    simp [card_I3Var]
  have hA : ∑ γ : I₃.Con, I₃.arity γ = 57 := by
    show ∑ _γ : I₃.Con, 3 = 57
    simp [card_I3Con]
  have hS : ∑ γ : I₃.Con, I₃.arity γ * (1 + (I₃.allowed γ).card) = 282 := by
    show ∑ γ : I₃.Con, 3 * (1 + (I₃.allowed γ).card) = 282
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hR]
    simp [card_I3Con]
  rw [card_elt]
  unfold numBase numConst numTable numVal numVar numPos
  rw [hS, hD, hR, hA, card_I3Var, card_I3Con]

theorem card_elt_K : Fintype.card (BI.Elt systemK) = 4787 := by
  have hR : ∑ γ : systemK.Con, (systemK.allowed γ).card = 280 := by
    calc ∑ γ : systemK.Con, (systemK.allowed γ).card = ∑ _γ : systemK.Con, 4 :=
          Finset.sum_congr rfl fun γ _ => card_parity (KCon.parity γ)
      _ = 280 := by simp [card_KCon]
  have hD : ∑ x : systemK.V, Fintype.card (systemK.D x) = 192 := by
    show ∑ _x : systemK.V, Fintype.card Bool = 192
    simp [card_KVar]
  have hA : ∑ γ : systemK.Con, systemK.arity γ = 210 := by
    show ∑ _γ : systemK.Con, 3 = 210
    simp [card_KCon]
  have hS : ∑ γ : systemK.Con, systemK.arity γ * (1 + (systemK.allowed γ).card) = 1050 := by
    show ∑ γ : systemK.Con, 3 * (1 + (systemK.allowed γ).card) = 1050
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hR]
    simp [card_KCon]
  rw [card_elt]
  unfold numBase numConst numTable numVal numVar numPos
  rw [hS, hD, hR, hA, card_KVar, card_KCon]

end P0025Complexity
