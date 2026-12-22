import B0053.Verify
import P0003.Stabilisation

namespace P0003

open B0010 B0010.Statements

variable {n : ℕ}

theorem localHom_eq_b0053 (F : CNF n) (k : ℕ) : localHom F k = B0053.partialSolutions F k := rfl

theorem consistencyClosure_eq_b0053 (k : ℕ) (S : Family n) :
    consistencyClosure k S = B0053.consistencyClosure k S := rfl

theorem integerFilter_eq_b0053 (k : ℕ) (S : Family n) :
    integerFilter k S = B0053.integerFilter k S := rfl

theorem integerExtendable_iff_b0053 (k : ℕ) (S : Family n) (C : Finset (Fin n))
    (s : B0010.Statements.Partial C) :
    IntegerExtendable k S C s ↔ B0053.IntegerExtendable k S C s := Iff.rfl

theorem vanishes_iff_b0053 (S : Family n) : Vanishes S ↔ B0053.Vanishes S := Iff.rfl

theorem rounds_eq_b0053 (F : CNF n) (k : ℕ) : ∀ r, rounds F k r = B0053.rounds F k r
  | 0 => rfl
  | r + 1 => by
    rw [rounds_succ, rounds_eq_b0053 F k r]
    rfl

theorem operator_eq_b0053 (k : ℕ) : operator k = B0053.operator (n := n) k :=
  funext fun _ => funext fun _ => funext fun _ => propext (and_congr_right' and_comm)

theorem unsatisfiable_iff_b0053 (F : CNF n) : Unsatisfiable F ↔ B0053.Unsatisfiable F := Iff.rfl

theorem widthAtMost_iff_b0053 (F : CNF n) (d : ℕ) : WidthAtMost F d ↔ B0053.WidthAtMost F d :=
  Iff.rfl

theorem occurrencesAtMost_iff_b0053 (F : CNF n) (d : ℕ) :
    OccurrencesAtMost F d ↔ B0053.OccurrencesAtMost F d := Iff.rfl

theorem extend_eq_b0053 {m : ℕ} (F : CNF n) (G : CNF (n + m)) : extend F G = B0053.extend F G :=
  rfl

theorem boundedDefinitions_iff_b0053 (n m b : ℕ) (G : CNF (n + m)) :
    BoundedDefinitions n m b G ↔ B0053.BoundedDefinitions n m b G := Iff.rfl

theorem pullback_eq_b0053 {n' : ℕ} (e : Fin n ↪ Fin n') (S : Family n') :
    B0010.pullback e S = B0053.pullback e S := rfl

theorem forces_iff_b0053 (S : Family n) (x : Fin n) (b : Bool) :
    B0010.Forces S x b ↔ B0053.Forces S x b := Iff.rfl

theorem compatible_iff_b0053 (k : ℕ) (r : B0010.System n) :
    B0010.Compatible k r ↔ B0053.Compatible k r := Iff.rfl

theorem supported_iff_b0053 (S : Family n) (r : B0010.System n) :
    B0010.Supported S r ↔ B0053.Supported S r := Iff.rfl

theorem normalized_iff_b0053 (r : B0010.System n) : B0010.Normalized r ↔ B0053.Normalized r :=
  Iff.rfl

theorem moment_eq_b0053 (r : B0010.System n) (x : Fin n) : B0010.moment r x = B0053.moment r x :=
  rfl

def toCycleUnion {N : ℕ} (G : TwoCycle N) : B0053.CycleUnion N :=
  ⟨G.next₂, G.pos⟩

theorem robust_toCycleUnion_iff {N : ℕ} (G : TwoCycle N) (B : ℕ) :
    B0053.Robust (toCycleUnion G) B ↔ Robust G B := Iff.rfl

theorem exists_robust_cycleUnion {N : ℕ} (hN : 64 ≤ N) :
    ∃ G : B0053.CycleUnion N, B0053.Robust G (N / 100) := by
  obtain ⟨G, hG⟩ := B0010.exists_robust hN
  exact ⟨toCycleUnion G, (robust_toCycleUnion_iff G _).2 hG⟩

def RoundHierarchyWidthThree : Prop :=
  ∀ k t N : ℕ, 3 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n),
      Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      t * N ^ 2 ≤ F.length ∧ F.length ≤ 2 ^ 18 * (t * N ^ 2) ∧
      ¬ Vanishes (rounds F k (t - 1)) ∧ Vanishes (rounds F k t) ∧
      ¬ Vanishes ((operator k)^[t - 1] (localHom F k)) ∧
      Vanishes ((operator k)^[t] (localHom F k)) ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ Vanishes (rounds (extend F G) k (t - 1)) ∧
          ¬ Vanishes ((operator k)^[t - 1] (localHom (extend F G) k))) ∧
      ∀ (m : ℕ) (G : CNF (n + m)),
        Vanishes (rounds (extend F G) k t) ∧
          Vanishes ((operator k)^[t] (localHom (extend F G) k))

theorem roundHierarchyWidthThree_iff :
    RoundHierarchyWidthThree ↔ B0053.Statements.WidthThreeRoundHierarchy := by
  unfold RoundHierarchyWidthThree
  simp only [rounds_eq_b0053, operator_eq_b0053]
  exact Iff.rfl

theorem thm_hierarchy : RoundHierarchyWidthThree := roundHierarchyWidthThree_iff.2 B0053.R0114

theorem cor_hierarchy_conghaile : ∀ k t N : ℕ, 3 ≤ k → 1 ≤ t → 1200 * k ≤ N →
    ∃ (n : ℕ) (F : CNF n), Unsatisfiable F ∧ WidthAtMost F 3 ∧ OccurrencesAtMost F 5 ∧
      t * N ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * (t * N ^ 2) ∧
      ¬ Vanishes ((conghaileOperator k)^[t - 1] (localHoms (cnfInstance F) k)) ∧
      Vanishes ((conghaileOperator k)^[t] (localHoms (cnfInstance F) k)) ∧
      (∀ (m : ℕ) (G : CNF (n + m)), BoundedDefinitions n m (N / (1200 * k)) G →
        ¬ Vanishes ((conghaileOperator k)^[t - 1] (localHoms (cnfInstance (extend F G)) k))) ∧
      ∀ (m : ℕ) (G : CNF (n + m)),
        Vanishes ((conghaileOperator k)^[t] (localHoms (cnfInstance (extend F G)) k)) := by
  intro k t N hk ht hN
  obtain ⟨n, F, hu, hw, ho, h1, h2, -, -, -, -, hi0, hi1, hext, hall⟩ :=
    thm_hierarchy k t N hk ht hN
  refine ⟨n, F, hu, hw, ho, h1, h2, ?_, ?_, fun m G hG => ?_, fun m G => ?_⟩ <;>
    rw [localHoms_cnfInstance, conghaileOperator_iterate_eq]
  exacts [hi0, hi1, (hext m G hG).2, (hall m G).2]

theorem cor_linear_three (k : ℕ) (hk : 3 ≤ k) (t : ℕ) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (F : CNF n), Unsatisfiable F ∧ WidthAtMost F 3 ∧ RejectsInExactly F k t ∧
      ¬ Vanishes ((operator k)^[t - 1] (localHom F k)) ∧
      Vanishes ((operator k)^[t] (localHom F k)) ∧
      t * (1200 * k) ^ 2 ≤ n ∧ n ≤ 2 ^ 18 * 1200 ^ 2 * k ^ 2 * t ∧
      t ≤ ∑ j ∈ Finset.range k, n.choose j + 1 ∧
      ∑ j ∈ Finset.range k, n.choose j + 1 ≤ k * n ^ (k - 1) + 1 := by
  obtain ⟨n, F, hu, hw, -, h1, h2, -, -, hr0, hr1, hi0, hi1, -, -⟩ :=
    thm_hierarchy k t (1200 * k) hk ht le_rfl
  have he : RejectsInExactly F k t := ⟨hr0, hr1⟩
  have hn : 1 ≤ n := lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos (by omega) 2)) h1
  exact ⟨n, F, hu, hw, he, hi0, hi1, h1, h2.trans (le_of_eq (by ring)), rejectsInExactly_le he,
    Nat.add_le_add_right (P0003.sum_choose_le hn) 1⟩

theorem localHom_downwardClosed (F : CNF n) (k : ℕ) : DownwardClosed (localHom F k) :=
  fun _ _ h _ hs => ⟨(Finset.card_le_card h).trans hs.1,
    fun c hc hcU => hs.2 c hc fun l hl => h (hcU l hl)⟩

theorem iterate_downwardClosed (F : CNF n) (k : ℕ) :
    ∀ r, DownwardClosed ((operator k)^[r] (localHom F k))
  | 0 => localHom_downwardClosed F k
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact operator_downwardClosed fun U s h =>
      (show localHom F k U s from iterate_anti k _ (Nat.zero_le r) U s h).1

theorem prop_monotone_operator {n' : ℕ} (e : Fin n ↪ Fin n') (F : CNF n) (F' : CNF n')
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    (∀ k r, Subfamily (B0010.pullback e ((operator k)^[r] (localHom F' k)))
      ((operator k)^[r] (localHom F k))) ∧
    ∀ k r, Vanishes ((operator k)^[r] (localHom F k)) →
      Vanishes ((operator k)^[r] (localHom F' k)) := by
  have h : ∀ k r, Subfamily (B0010.pullback e ((operator k)^[r] (localHom F' k)))
      ((operator k)^[r] (localHom F k)) := fun k r => by
    simp only [operator_eq_b0053]
    exact B0053.pullback_operator_iterate e k hF r
  refine ⟨h, fun k r hr U s hs => ?_⟩
  have hsub : (∅ : Finset (Fin n)).map e ⊆ U := by simp
  exact hr ∅ _ (h k r ∅ _ ⟨_, iterate_downwardClosed F' k r _ _ hsub s hs, rfl⟩)

theorem ranges_of_hierarchy : RoundHierarchyRanges (2 ^ 22) := fun k t N hk ht hN => by
  obtain ⟨n, F, hu, hw, ho, h1, h2, h3, h4, hr0, hr1, -, -, hext, -⟩ :=
    thm_hierarchy k t N (by omega) ht hN
  exact ⟨n, F, hu, hw, ho, h1.trans (le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)),
    h2.trans (Nat.mul_le_mul (by norm_num) le_rfl),
    h3.trans (le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)),
    h4.trans (Nat.mul_le_mul (by norm_num) le_rfl), ⟨hr0, hr1⟩, fun m G hG => (hext m G hG).1⟩

end P0003
