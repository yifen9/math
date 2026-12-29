module

public import P0031Entropy.Coupling

@[expose] public section

namespace P0031

open Finset Real B0139 B0139.Statements

variable {n q : ℕ} {P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ}

noncomputable def insertTerm (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  2 * blockEntropy P σ (T.disjSum T) - blockEntropy P σ (T.disjSum (T.erase i)) -
    blockEntropy P σ ((T.erase i).disjSum T)

theorem coordinateTerm_eq_insertTerm (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S) : coordinateTerm P σ S i = insertTerm P σ (insert i S) i := by
  unfold coordinateTerm insertTerm
  rw [erase_insert hi]

theorem blockEntropy_submodular_left (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) (T S S' : Finset (Fin n)) :
    blockEntropy P σ (T.disjSum (S ∪ S')) + blockEntropy P σ (T.disjSum (S ∩ S')) ≤
      blockEntropy P σ (T.disjSum S) + blockEntropy P σ (T.disjSum S') := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_union_add_inter (coupledFamily σ) hP (T.disjSum S) (T.disjSum S')
  rw [disjSum_union_disjSum', disjSum_inter_disjSum', union_self, inter_self] at h
  exact h

theorem blockEntropy_submodular_right (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) (T S S' : Finset (Fin n)) :
    blockEntropy P σ ((S ∪ S').disjSum T) + blockEntropy P σ ((S ∩ S').disjSum T) ≤
      blockEntropy P σ (S.disjSum T) + blockEntropy P σ (S'.disjSum T) := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_union_add_inter (coupledFamily σ) hP (S.disjSum T) (S'.disjSum T)
  rw [disjSum_union_disjSum', disjSum_inter_disjSum', union_self, inter_self] at h
  exact h

theorem sum_erase_left_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ (T.disjSum (T.erase i))) ≤
      condEntropyExcess P σ T := by
  have h := sum_marginal_le
    (fun S => blockEntropy P σ (T.disjSum S) - blockEntropy P σ (T.disjSum ∅))
    (fun S S' => by
      linarith [blockEntropy_submodular_left hU hq σ T S S'])
    (sub_self _) T
  have e : ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ (T.disjSum (T.erase i))) =
      ∑ i ∈ T, ((blockEntropy P σ (T.disjSum T) - blockEntropy P σ (T.disjSum ∅)) -
        (blockEntropy P σ (T.disjSum (T.erase i)) - blockEntropy P σ (T.disjSum ∅))) :=
    sum_congr rfl fun i _ => by ring
  have hl : blockEntropy P σ (T.disjSum ∅) = T.card * log q := setEntropy_left hU hq σ T
  rw [e]
  unfold condEntropyExcess
  linarith

theorem sum_erase_right_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ ((T.erase i).disjSum T)) ≤
      condEntropyExcess P σ T := by
  have h := sum_marginal_le
    (fun S => blockEntropy P σ (S.disjSum T) - blockEntropy P σ ((∅ : Finset (Fin n)).disjSum T))
    (fun S S' => by
      linarith [blockEntropy_submodular_right hU hq σ T S S'])
    (sub_self _) T
  have e : ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ ((T.erase i).disjSum T)) =
      ∑ i ∈ T, ((blockEntropy P σ (T.disjSum T) -
        blockEntropy P σ ((∅ : Finset (Fin n)).disjSum T)) -
        (blockEntropy P σ ((T.erase i).disjSum T) -
          blockEntropy P σ ((∅ : Finset (Fin n)).disjSum T))) :=
    sum_congr rfl fun i _ => by ring
  have hl : blockEntropy P σ ((∅ : Finset (Fin n)).disjSum T) = T.card * log q :=
    setEntropy_right hU hq σ T
  rw [e]
  unfold condEntropyExcess
  linarith

theorem sum_insertTerm_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    ∑ i ∈ T, insertTerm P σ T i ≤ 2 * condEntropyExcess P σ T := by
  have h1 := sum_erase_left_le hU hq σ T
  have h2 := sum_erase_right_le hU hq σ T
  have e : ∑ i ∈ T, insertTerm P σ T i =
      ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ (T.disjSum (T.erase i))) +
        ∑ i ∈ T, (blockEntropy P σ (T.disjSum T) - blockEntropy P σ ((T.erase i).disjSum T)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      unfold insertTerm
      ring
  rw [e]
  linarith

theorem sum_coordinateTerm_le_two (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) :
    ∑ S, ∑ i ∈ Sᶜ, coordinateTerm P σ S i ≤ 2 * ∑ S, condEntropyExcess P σ S := by
  have key : ∑ S : Finset (Fin n), ∑ i ∈ S, ((if i ∈ S then insertTerm P σ S i else 0) -
      (if i ∈ S.erase i then insertTerm P σ (S.erase i) i else 0)) =
      ∑ S : Finset (Fin n), ∑ i ∈ Sᶜ,
        ((if i ∈ insert i S then insertTerm P σ (insert i S) i else 0) -
          (if i ∈ S then insertTerm P σ S i else 0)) :=
    sum_mem_eq_sum_notMem (fun S i => if i ∈ S then insertTerm P σ S i else 0)
  have eL : ∀ S : Finset (Fin n), ∑ i ∈ S, ((if i ∈ S then insertTerm P σ S i else 0) -
      (if i ∈ S.erase i then insertTerm P σ (S.erase i) i else 0)) =
        ∑ i ∈ S, insertTerm P σ S i :=
    fun S => sum_congr rfl fun i hi => by
      rw [ite_eq_left hi, ite_eq_right (notMem_erase i S), sub_zero]
  have eR : ∀ S : Finset (Fin n), ∑ i ∈ Sᶜ,
      ((if i ∈ insert i S then insertTerm P σ (insert i S) i else 0) -
        (if i ∈ S then insertTerm P σ S i else 0)) = ∑ i ∈ Sᶜ, coordinateTerm P σ S i :=
    fun S => sum_congr rfl fun i hi => by
      have hi' : i ∉ S := by simpa using hi
      rw [ite_eq_left (mem_insert_self i S), ite_eq_right hi', sub_zero,
        coordinateTerm_eq_insertTerm σ S i hi']
  rw [sum_congr rfl fun S _ => eL S, sum_congr rfl fun S _ => eR S] at key
  rw [← key, mul_sum]
  exact sum_le_sum fun T _ => sum_insertTerm_le hU hq σ T

theorem exists_table_law_eight (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)
    (σ : Equiv.Perm (Fin n)) :
    ∃ Q : (Fin n → Equiv.Perm (Fin q)) → ℝ, IsProbability Q ∧
      (∀ x y, 0 < P (x, y) → 0 < matchMass σ Q x y) ∧
      ∑ ω, P ω * -log (matchMass σ Q ω.1 ω.2) ≤ 8 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) := by
  have hP := isLaw_of_isUniformCoupling hU hq
  set F : Finset (Fin n) → ℝ := fun S =>
    ∑ ω, P ω * -log (matchMass σ (fullTableLaw P σ S) ω.1 ω.2)
  obtain ⟨S₀, -, hS₀⟩ := exists_min_image univ F univ_nonempty
  refine ⟨fullTableLaw P σ S₀, ⟨fullTableLaw_nonneg P σ hP.1 S₀, sum_fullTableLaw P σ hP S₀⟩,
    fun x y h0 => matchMass_fullTableLaw_pos P σ hP.1 S₀ x y h0, ?_⟩
  have hsum : ∑ S, F S ≤ 8 * ∑ S, condEntropyExcess P σ S := by
    have hb := sum_le_sum fun S (_ : S ∈ univ) => sum_neg_log_matchMass_le P σ hU hq S
    have hm := sum_mutualInformation_le hU hq σ
    have hl := sum_coordinateTerm_le_two hU hq σ
    have hc : ∑ S : Finset (Fin n), ∑ i ∈ S, coordinateTerm P σ Sᶜ i =
        ∑ S : Finset (Fin n), ∑ i ∈ Sᶜ, coordinateTerm P σ S i := by
      have := B0034.sum_compl_eq (fun S : Finset (Fin n) => ∑ i ∈ Sᶜ, coordinateTerm P σ S i)
      simp only [compl_compl] at this
      exact this
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hc] at hb
    linarith
  have hmin : (2 : ℝ) ^ n * F S₀ ≤ ∑ S, F S := by
    have := sum_le_sum fun S (_ : S ∈ univ) => hS₀ S (mem_univ S)
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  change F S₀ ≤ _
  rw [mul_div_assoc', le_div_iff₀ h2n]
  linarith

theorem cor_alignment_bound_eight (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (hq : 1 ≤ q) (hU : IsUniformCoupling q n P) (σ : Equiv.Perm (Fin n)) :
    ∃ Q, IsProbability Q ∧ (∀ x y, 0 < P (x, y) → 0 < matchMass σ Q x y) ∧
      alignmentLoss P σ Q ≤ 8 * ((∑ S : Finset (Fin n), condEntropy 2 P
        (fun ω => fun i : S => ω.2 (σ i)) (fun ω => fun i : S => ω.1 i)) / 2 ^ n) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hsum : (∑ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
      (fun ω => fun i : S => ω.1 i)) = (∑ S, condEntropyExcess P σ S) / log 2 := by
    rw [sum_div]
    exact sum_congr rfl fun S _ => condEntropy_eq_condEntropyExcess hU hq σ S
  obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law_eight hU hq σ
  refine ⟨Q, hQ, hpos, ?_⟩
  unfold alignmentLoss
  rw [sum_neg_logb_eq, hsum]
  have e : 8 * ((∑ S, condEntropyExcess P σ S) / log 2 / 2 ^ n) =
      8 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) / log 2 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right hb hl2.le

theorem entropy_xor_le_eight (n : ℕ) (P : (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ)
    (hU : IsUniformCoupling 2 n P) (σ : Equiv.Perm (Fin n)) :
    entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i)) ≤ 8 * ((∑ S : Finset (Fin n), condEntropy 2 P
      (fun ω => fun i : S => ω.2 (σ i)) (fun ω => fun i : S => ω.1 i)) / 2 ^ n) := by
  have hq : 1 ≤ 2 := one_le_two
  have hP := isLaw_of_isUniformCoupling hU hq
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hupper : entropyNats P (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) ≤
      8 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) := by
    obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law_eight hU hq σ
    set Q' : (Fin n → Fin 2) → ℝ := fun z =>
      ∑ τ ∈ univ.filter (fun τ : Fin n → Equiv.Perm (Fin 2) => ∀ i, τ i 0 = z i), Q τ
    have hQ' : ∀ ω : (Fin n → Fin 2) × (Fin n → Fin 2),
        matchMass σ Q ω.1 ω.2 = Q' (fun i => ω.1 i + ω.2 (σ i)) := by
      intro ω
      unfold matchMass
      simp only [Q']
      congr 1
      ext τ
      simp only [mem_filter, mem_univ, true_and]
      exact forall_congr' fun i => perm_fin_two_apply (τ i) (ω.1 i) (ω.2 (σ i))
    have hG := entropyNats_le_gibbs hP (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) Q'
      (fun z => sum_nonneg fun τ _ => hQ.1 τ)
      (by
        rw [← hQ.2, ← sum_fiberwise univ (fun τ : Fin n → Equiv.Perm (Fin 2) => fun i => τ i 0) Q]
        refine le_of_eq (sum_congr rfl fun z _ => ?_)
        simp only [Q']
        congr 1
        ext τ
        simp [funext_iff])
      (fun ω h0 => by
        rw [← hQ' ω]
        exact hpos ω.1 ω.2 h0)
    simp_rw [← hQ'] at hG
    linarith
  have hsum : (∑ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
      (fun ω => fun i : S => ω.1 i)) = (∑ S, condEntropyExcess P σ S) / log 2 := by
    rw [sum_div]
    exact sum_congr rfl fun S _ => condEntropy_eq_condEntropyExcess hU hq σ S
  rw [hsum, entropy_eq]
  have e : 8 * ((∑ S, condEntropyExcess P σ S) / log 2 / 2 ^ n) =
      8 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) / log 2 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right hupper hl2.le

theorem empty_alphabet_coupling (n : ℕ) (hn : 0 < n)
    (P : (Fin n → Fin 0) × (Fin n → Fin 0) → ℝ) :
    IsUniformCoupling 0 n P ∧ ¬ IsProbability P := by
  have hE : ∀ x : Fin n → Fin 0, False := fun x => (x ⟨0, hn⟩).elim0
  refine ⟨⟨fun ω => (hE ω.1).elim, fun x => (hE x).elim, fun y => (hE y).elim⟩, fun h => ?_⟩
  have : IsEmpty ((Fin n → Fin 0) × (Fin n → Fin 0)) := ⟨fun ω => hE ω.1⟩
  have h0 : ∑ a, P a = 0 := by
    rw [univ_eq_empty, sum_empty]
  linarith [h.2]

theorem entropyNats_insert_pair (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    entropyNats P (fun ω => ((fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.1 i)) =
      blockEntropy P σ ((insert i S).disjSum S) := by
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, restrict_eq_iff (coupledFamily σ) (S.disjSum S) ω ω',
    restrict_eq_iff (coupledFamily σ) ((insert i S).disjSum S) ω ω',
    ← restrict_coupledFamily_iff σ S S ω ω',
    ← restrict_coupledFamily_iff σ (insert i S) S ω ω', forall_mem_insert]
  tauto

theorem entropyNats_pair_insert (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    entropyNats P (fun ω => ((fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.2 (σ i))) =
      blockEntropy P σ (S.disjSum (insert i S)) := by
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, restrict_eq_iff (coupledFamily σ) (S.disjSum S) ω ω',
    restrict_eq_iff (coupledFamily σ) (S.disjSum (insert i S)) ω ω',
    ← restrict_coupledFamily_iff σ S S ω ω',
    ← restrict_coupledFamily_iff σ S (insert i S) ω ω',
    forall_mem_insert]
  tauto

theorem entropyNats_insert_insert_right (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (i : Fin n) :
    entropyNats P (fun ω => (ω.2 (σ i), (fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.1 i)) =
      blockEntropy P σ ((insert i S).disjSum (insert i S)) := by
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, Prod.mk.injEq, restrict_eq_iff (coupledFamily σ) (S.disjSum S) ω ω',
    restrict_eq_iff (coupledFamily σ) ((insert i S).disjSum (insert i S)) ω ω',
    ← restrict_coupledFamily_iff σ S S ω ω',
    ← restrict_coupledFamily_iff σ (insert i S) (insert i S) ω ω',
    forall_mem_insert,
    forall_mem_insert]
  tauto

theorem entropyNats_insert_insert_left (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (i : Fin n) :
    entropyNats P (fun ω => (ω.1 i, (fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.2 (σ i))) =
      blockEntropy P σ ((insert i S).disjSum (insert i S)) := by
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, Prod.mk.injEq, restrict_eq_iff (coupledFamily σ) (S.disjSum S) ω ω',
    restrict_eq_iff (coupledFamily σ) ((insert i S).disjSum (insert i S)) ω ω',
    ← restrict_coupledFamily_iff σ S S ω ω',
    ← restrict_coupledFamily_iff σ (insert i S) (insert i S) ω ω',
    forall_mem_insert,
    forall_mem_insert]
  tauto

theorem coordinateTerm_eq_condEntropy (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (i : Fin n) :
    coordinateTerm P σ S i / log 2 =
      condEntropy 2 P (fun ω => ω.2 (σ i))
          (fun ω => ((fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.1 i)) +
        condEntropy 2 P (fun ω => ω.1 i)
          (fun ω => ((fun a : ↥(S.disjSum S) => coupledFamily σ ω a), ω.2 (σ i))) := by
  rw [condEntropy_eq, condEntropy_eq, entropyNats_insert_insert_right,
    entropyNats_insert_pair, entropyNats_insert_insert_left, entropyNats_pair_insert]
  unfold coordinateTerm
  ring

end P0031
