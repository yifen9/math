module

public import P0025Complexity.Theorems
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace P0025Complexity

open B0060 B0060.Statements B0127 B0127.Statements HaltingGameValue

universe u

def OnF (P : StructCode → Prop) (c : StructCode) : Prop := c.IsBinaryFive ∧ P c

theorem isBinaryFive_iff (c : StructCode) :
    c.IsBinaryFive ↔ c.rels.map Prod.fst = List.replicate 5 2 := by
  unfold StructCode.IsBinaryFive
  rw [List.eq_replicate_iff, List.length_map]
  exact ⟨fun h => ⟨h.1, fun b hb => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb; exact h.2 r hr⟩,
    fun h => ⟨h.1, fun r hr => h.2 _ (List.mem_map.2 ⟨r, hr, rfl⟩)⟩⟩

instance : DecidablePred StructCode.IsBinaryFive := fun c =>
  decidable_of_iff _ (isBinaryFive_iff c).symm

theorem computablePred_isBinaryFive : ComputablePred StructCode.IsBinaryFive := by
  refine ⟨inferInstance, ?_⟩
  refine (primrec_decide_eq (Primrec.list_map StructCode.primrec_rels
    (Primrec.fst.comp Primrec.snd).to₂) (Primrec.const (List.replicate 5 2))).to_comp.of_eq
    fun c => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact (isBinaryFive_iff c).symm

theorem arity_of_binaryFive {c : StructCode} (h : c.IsBinaryFive) : c.ArityAtMostTwo :=
  fun r hr => (h.2 r hr).le

theorem rePred_const (b : Prop) [Decidable b] : REPred fun _ : StructCode => b :=
  ComputablePred.to_re ⟨inferInstance, Computable.const (decide b)⟩

theorem assert_congr {p q : Prop} (h : p ↔ q) :
    (Part.assert p fun _ => Part.some ()) = Part.assert q fun _ => Part.some () := by
  obtain rfl := propext h
  rfl

theorem rePred_of_ite {F P P' R : StructCode → Prop} (hF : ComputablePred F) (hP : REPred P)
    (hP' : REPred P') (h : ∀ c, R c ↔ (F c ∧ P c) ∨ (¬ F c ∧ P' c)) : REPred R := by
  obtain ⟨_, hc⟩ := hF
  refine (Partrec.cond hc (hP : Partrec fun c => Part.assert (P c) fun _ => Part.some ())
    (hP' : Partrec fun c => Part.assert (P' c) fun _ => Part.some ())).of_eq fun c => ?_
  show cond (decide (F c)) (Part.assert (P c) fun _ => Part.some ())
    (Part.assert (P' c) fun _ => Part.some ()) = Part.assert (R c) fun _ => Part.some ()
  by_cases hFc : F c
  · rw [decide_eq_true hFc, Bool.cond_true]
    exact assert_congr (by rw [h c]; tauto)
  · rw [decide_eq_false hFc, Bool.cond_false]
    exact assert_congr (by rw [h c]; tauto)

theorem onF_rePred {P : StructCode → Prop} (hP : REPred P) : REPred (OnF P) :=
  rePred_of_ite computablePred_isBinaryFive hP (rePred_const False) fun c => by
    simp only [OnF]
    tauto

theorem onF_isCoRE {P : StructCode → Prop} (hP : IsCoRE P) : IsCoRE (OnF P) :=
  rePred_of_ite computablePred_isBinaryFive (hP : REPred fun c => ¬ P c) (rePred_const True)
    fun c => by
      simp only [OnF]
      tauto

theorem onF_isREHardOn {P : StructCode → Prop} (h : IsREHardOn StructCode.IsBinaryFive P) :
    IsREHardOn StructCode.IsBinaryFive (OnF P) := fun S hS =>
  (h S hS).imp fun _ ⟨hf, hn⟩ =>
    ⟨hf, fun n => ⟨(hn n).1, (hn n).2.trans ⟨fun hp => ⟨(hn n).1, hp⟩, And.right⟩⟩⟩

theorem onF_isCoREHardOn {P : StructCode → Prop} (h : IsCoREHardOn StructCode.IsBinaryFive P) :
    IsCoREHardOn StructCode.IsBinaryFive (OnF P) := fun S hS =>
  (h S hS).imp fun _ ⟨hf, hn⟩ =>
    ⟨hf, fun n => ⟨(hn n).1, (hn n).2.trans ⟨fun hp => ⟨(hn n).1, hp⟩, And.right⟩⟩⟩

theorem onF_not_rePred {P : StructCode → Prop} (h : IsCoREHardOn StructCode.IsBinaryFive P) :
    ¬ REPred (OnF P) := fun hr => not_isCoREHardOn_of_rePred hr _ (onF_isCoREHardOn h)

theorem onF_not_isCoRE {P : StructCode → Prop} (h : IsREHardOn StructCode.IsBinaryFive P) :
    ¬ IsCoRE (OnF P) := fun hc => not_isREHardOn_of_isCoRE hc _ (onF_isREHardOn h)

theorem not_computablePred_of_not_rePred {P : StructCode → Prop} (h : ¬ REPred P) :
    ¬ ComputablePred P := fun hc => h hc.to_re

theorem not_computablePred_of_not_isCoRE {P : StructCode → Prop} (h : ¬ IsCoRE P) :
    ¬ ComputablePred P := fun hc => h hc.not.to_re

theorem cor_binary_five (orac : Bool) :
    (IsCoRE (OnF (HasGadgetCode finDimModel.{u} orac)) ∧
      IsCoREHardOn StructCode.IsBinaryFive (OnF (HasGadgetCode finDimModel.{u} orac)) ∧
      ¬ REPred (OnF (HasGadgetCode finDimModel.{u} orac))) ∧
    (IsCoREHardOn StructCode.IsBinaryFive (OnF (HasGadgetCode qaModel.{u} orac)) ∧
      IsREHardOn StructCode.IsBinaryFive (OnF (HasGadgetCode qaModel.{u} orac)) ∧
      ¬ REPred (OnF (HasGadgetCode qaModel.{u} orac)) ∧
      ¬ IsCoRE (OnF (HasGadgetCode qaModel.{u} orac))) ∧
    (IsREHardOn StructCode.IsBinaryFive (OnF (HasGadgetCode faithfulTraceModel.{u} orac)) ∧
      ¬ IsCoRE (OnF (HasGadgetCode faithfulTraceModel.{u} orac))) ∧
    (∀ Q : Model.{u}, Q = traceModel.{u} ∨ Q = cstarModel.{u} →
      REPred (OnF (HasGadgetCode Q orac)) ∧
        IsREHardOn StructCode.IsBinaryFive (OnF (HasGadgetCode Q orac)) ∧
        ¬ IsCoRE (OnF (HasGadgetCode Q orac))) ∧
    ∀ Q : Model.{u}, (Q = finDimModel.{u} ∨ Q = qaModel.{u} ∨ Q = faithfulTraceModel.{u} ∨
        Q = traceModel.{u} ∨ Q = cstarModel.{u}) →
      ¬ ComputablePred (OnF (HasGadgetCode Q orac)) := by
  obtain ⟨h1, h2⟩ := B0127.R0308.{u}
  obtain ⟨⟨hq1, -, hq3, -⟩, ⟨-, hqa2, hqa3, -, -⟩, hrest⟩ := h1 orac
  have hre : ∀ Q : Model.{u}, Q = traceModel.{u} ∨ Q = cstarModel.{u} →
      REPred (OnF (HasGadgetCode Q orac)) := by
    intro Q hQ
    cases orac
    · exact rePred_of_ite computablePred_isBinaryFive (h2 Q hQ _ (Or.inr rfl)).1
        (rePred_const False) fun c => by
          have := @arity_of_binaryFive c
          simp only [OnF]
          tauto
    · exact onF_rePred (h2 Q hQ _ (Or.inl rfl)).1
  refine ⟨⟨onF_isCoRE hq1, onF_isCoREHardOn hq3, onF_not_rePred hq3⟩,
    ⟨onF_isCoREHardOn hqa2, onF_isREHardOn hqa3, onF_not_rePred hqa2, onF_not_isCoRE hqa3⟩,
    ⟨onF_isREHardOn (hrest _ (Or.inl rfl)).2.1, onF_not_isCoRE (hrest _ (Or.inl rfl)).2.1⟩,
    fun Q hQ => ⟨hre Q hQ, onF_isREHardOn (hrest Q (Or.inr hQ)).2.1,
      onF_not_isCoRE (hrest Q (Or.inr hQ)).2.1⟩, fun Q hQ => ?_⟩
  rcases hQ with rfl | rfl | hQ
  · exact not_computablePred_of_not_rePred (onF_not_rePred hq3)
  · exact not_computablePred_of_not_rePred (onF_not_rePred hqa2)
  · exact not_computablePred_of_not_isCoRE (onF_not_isCoRE (hrest Q hQ).2.1)

theorem cor_reduction_re (S : ℕ → Prop) (hS : REPred S) :
    ∃ f : ℕ → StructCode, Computable f ∧ ∀ n, (f n).IsBinaryFive ∧ ∀ orac : Bool,
      (S n ↔ HasGadgetCode qaModel.{u} orac (f n)) ∧
        (S n ↔ HasGadgetCode faithfulTraceModel.{u} orac (f n)) ∧
        (S n ↔ HasGadgetCode traceModel.{u} orac (f n)) ∧
        (S n ↔ HasGadgetCode cstarModel.{u} orac (f n)) := by
  obtain ⟨F, hF, hFn⟩ :=
    Groups.tripleReduction_of_machineFamily.{u} (Groups.machineFamily_of_rePred hS)
  refine ⟨fun n => GameData.structCode (Groups.xorGame (F n).1 (F n).2),
    (GameData.primrec_structCode.comp (Groups.primrec_xorGame.comp hF)).to_comp,
    fun n => ⟨GameData.structCode_isBinaryFive _, fun orac => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ :=
    Groups.hasGadgetCode_xorGame_iff (hFn n).1 (hFn n).2.1 (hFn n).2.2 orac
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

theorem cor_reduction_coRE (S : ℕ → Prop) (hS : IsCoRE S) :
    ∃ f : ℕ → StructCode, Computable f ∧ ∀ n, (f n).IsBinaryFive ∧ ∀ orac : Bool,
      (S n ↔ HasGadgetCode finDimModel.{u} orac (f n)) ∧
        (S n ↔ HasGadgetCode qaModel.{u} orac (f n)) := by
  obtain ⟨g, hg, hred⟩ := exists_halting_reduction
  have key : ∀ (orac : Bool) (Q : Model.{u}) (c : Nat.Partrec.Code),
      GadgetCharFor Q (GameData.system (g c)) (GameData.constEnum (g c)) →
      (HaltsOnEmptyInput c → SolvableIn Q (GameData.system (g c))) →
      (SolvableIn Q (GameData.system (g c)) → SolvableIn qaModel.{u} (GameData.system (g c))) →
      (HasGadgetCode Q orac (GameData.structCode (g c)) ↔ ¬ HaltsOnEmptyInput c) := by
    intro orac Q c R h1 h2
    have hsol : SolvableIn Q (GameData.system (g c)) ↔ HaltsOnEmptyInput c := by
      refine ⟨fun hs => ?_, h1⟩
      by_contra hc
      have h3 := three_quarters_le_syncValue (h2 hs)
      have h4 := MIPRE.syncValue_le_quantumValue (g c).syncGame
      have h5 : MIPRE.quantumValue (g c).syncGame.toGame ≤ 1 / 2 := (hred c).2 hc
      linarith
    rw [GameData.hasGadgetCode_structCode_iff, ← hsol, solvableIn_iff_not_hasGadget R orac,
      not_not]
  have hfin : ∀ c, HaltsOnEmptyInput c → SolvableIn finDimModel.{u} (GameData.system (g c)) :=
    fun c hc => by
      obtain ⟨T, hT⟩ := (hred c).1 hc
      exact solvableIn_finDimModel_of_value_eq_one T hT
  obtain ⟨c, hc⟩ := exists_code_of_isCoRE hS
  refine ⟨fun n => GameData.structCode (g (Nat.Partrec.Code.curry c n)),
    GameData.primrec_structCode.to_comp.comp (hg.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp),
    fun n => ⟨GameData.structCode_isBinaryFive _, fun orac => ⟨?_, ?_⟩⟩⟩
  · rw [key orac finDimModel.{u} _ (BI.gadgetCharStatement.{u} _ _).1 (hfin _)
      solvable_qa_of_finDim]
    exact (not_iff_comm.mp (hc n).symm).symm
  · rw [key orac qaModel.{u} _ (gadgetCharFor_qa _ _)
      (fun h => solvable_qa_of_finDim (hfin _ h)) fun h => h]
    exact (not_iff_comm.mp (hc n).symm).symm

end P0025Complexity
