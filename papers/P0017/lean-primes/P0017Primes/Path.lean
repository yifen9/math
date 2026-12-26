module

public import P0017Primes.Theorems

@[expose] public section

namespace P0017Primes

open B0073 B0079

universe u

abbrev pathNetwork (n : ℕ) : Network where
  V := Fin (n + 2)
  E := Fin (n + 1)
  S := Unit
  ends e := (⟨Fin.val e, by have := Fin.isLt e; omega⟩,
    ⟨Fin.val e + 1, by have := Fin.isLt e; omega⟩)
  cap _ := 1
  src _ := ⟨0, by omega⟩
  snk _ := ⟨n + 1, by omega⟩

def pathTransmission (K : Type*) [Field K] (n : ℕ) (e : Fin (n + 1)) :
    (pathNetwork n).Transmission K ((pathNetwork n).S × Fin 1) :=
  ⟨e, true, Pi.single ((), 0) 1⟩

def pathCode (K : Type*) [Field K] (n : ℕ) :
    List ((pathNetwork n).Transmission K ((pathNetwork n).S × Fin 1)) :=
  (List.finRange (n + 1)).map (pathTransmission K n)

def pathCycle (n : ℕ) (i : Fin (n + 1 + 1)) : (pathNetwork n).E ⊕ (pathNetwork n).S :=
  if h : Fin.val i < n + 1 then .inl ⟨Fin.val i, h⟩ else .inr ()

def pathVertex (n : ℕ) (i : Fin (n + 1 + 1)) : (pathNetwork n).V :=
  ⟨Fin.val i, Fin.isLt i⟩

theorem path_card_V (n : ℕ) : Fintype.card (pathNetwork n).V = n + 2 :=
  Fintype.card_fin (n + 2)

theorem path_card_E (n : ℕ) : Fintype.card (pathNetwork n).E = n + 1 :=
  Fintype.card_fin (n + 1)

theorem path_card_S (n : ℕ) : Fintype.card (pathNetwork n).S = 1 :=
  Fintype.card_unit

theorem path_isSimple (n : ℕ) : (pathNetwork n).IsSimple := by
  refine ⟨fun e h => ?_, fun e f h => ?_⟩
  · have h' : Fin.val e = Fin.val e + 1 := congrArg Fin.val h
    omega
  · rcases h with h | h
    · have h' : Fin.val e = Fin.val f := congrArg (fun p => Fin.val p.1) h
      exact Fin.ext h'
    · have h1 : Fin.val e = Fin.val f + 1 := congrArg (fun p => Fin.val p.1) h
      have h2 : Fin.val e + 1 = Fin.val f := congrArg (fun p => Fin.val p.2) h
      omega

theorem path_leaf_src (n : ℕ) : (pathNetwork n).IsLeaf ⟨0, by omega⟩ := by
  refine Finset.card_eq_one.mpr ⟨⟨0, by omega⟩, Finset.ext fun e => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h | h⟩
    · have h' : Fin.val e = 0 := congrArg Fin.val h
      exact Fin.ext h'
    · have h' : Fin.val e + 1 = 0 := congrArg Fin.val h
      omega
  · rintro rfl
    exact ⟨Finset.mem_univ _, Or.inl rfl⟩

theorem path_leaf_snk (n : ℕ) : (pathNetwork n).IsLeaf ⟨n + 1, by omega⟩ := by
  refine Finset.card_eq_one.mpr ⟨⟨n, by omega⟩, Finset.ext fun e => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h | h⟩
    · have h' : Fin.val e = n + 1 := congrArg Fin.val h
      have := Fin.isLt e
      omega
    · have h' : Fin.val e + 1 = n + 1 := congrArg Fin.val h
      exact Fin.ext (show Fin.val e = n by omega)
  · rintro rfl
    exact ⟨Finset.mem_univ _, Or.inr rfl⟩

theorem path_hasLeafTerminals (n : ℕ) : (pathNetwork n).HasLeafTerminals := by
  refine ⟨fun a b _ => ?_, fun a b _ => ?_, fun _ _ h => ?_,
    fun _ => ⟨path_leaf_src n, path_leaf_snk n⟩⟩
  · rcases a with ⟨⟩
    rcases b with ⟨⟩
    rfl
  · rcases a with ⟨⟩
    rcases b with ⟨⟩
    rfl
  · have h' : 0 = n + 1 := congrArg Fin.val h
    omega

theorem path_ends_ne (n : ℕ) (a : (pathNetwork n).E ⊕ (pathNetwork n).S) :
    ((pathNetwork n).augmentedEnds a).1 ≠ ((pathNetwork n).augmentedEnds a).2 := by
  rcases a with e | _
  · intro h
    have h' : Fin.val e = Fin.val e + 1 := congrArg Fin.val h
    omega
  · intro h
    have h' : 0 = n + 1 := congrArg Fin.val h
    omega

theorem mem_range_of_incident {V A : Type*} {ends : A → V × V} {k : ℕ}
    {c : Fin (k + 1 + 1) → A} {v : Fin (k + 1 + 1) → V} (hcv : B0073.IsCycle ends c v)
    {x : V} {a b : A} (hx : ∀ d, (ends d).1 = x ∨ (ends d).2 = x → d = a ∨ d = b)
    (ha : a ∈ Set.range c) (hax : (ends a).1 = x ∨ (ends a).2 = x) : b ∈ Set.range c := by
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨i, hi⟩ : ∃ i, v i = x := by
    rcases hcv.2.2 j with h | h <;> rw [h] at hax <;> rcases hax with hax | hax
    · exact ⟨j, hax⟩
    · exact ⟨j + 1, hax⟩
    · exact ⟨j + 1, hax⟩
    · exact ⟨j, hax⟩
  have h1 : (ends (c i)).1 = x ∨ (ends (c i)).2 = x := by
    rcases hcv.2.2 i with h | h <;> rw [h]
    · exact Or.inl hi
    · exact Or.inr hi
  have h2 : (ends (c (i - 1))).1 = x ∨ (ends (c (i - 1))).2 = x := by
    rcases hcv.2.2 (i - 1) with h | h <;> rw [h, sub_add_cancel]
    · exact Or.inr hi
    · exact Or.inl hi
  have hne : c i ≠ c (i - 1) := by
    intro h
    have h3 := hcv.1 h
    have h4 : (1 : Fin (k + 1 + 1)) = 0 := by
      calc (1 : Fin (k + 1 + 1)) = i - (i - 1) := (sub_sub_cancel i 1).symm
        _ = 0 := by rw [← h3, sub_self]
    have h5 := congrArg Fin.val h4
    simp at h5
  rcases hx _ h1 with h3 | h3 <;> rcases hx _ h2 with h4 | h4
  · exact absurd (h3.trans h4.symm) hne
  · exact ⟨i - 1, h4⟩
  · exact ⟨i, h3⟩
  · exact absurd (h3.trans h4.symm) hne

theorem path_incident_mid (n j : ℕ) (hj : j + 1 < n + 1)
    (d : (pathNetwork n).E ⊕ (pathNetwork n).S)
    (h : ((pathNetwork n).augmentedEnds d).1 = ⟨j + 1, by omega⟩ ∨
      ((pathNetwork n).augmentedEnds d).2 = ⟨j + 1, by omega⟩) :
    d = Sum.inl ⟨j, by omega⟩ ∨ d = Sum.inl ⟨j + 1, hj⟩ := by
  rcases d with e | _
  · rcases h with h | h
    · have h' : Fin.val e = j + 1 := congrArg Fin.val h
      exact Or.inr (congrArg Sum.inl (Fin.ext h'))
    · have h' : Fin.val e + 1 = j + 1 := congrArg Fin.val h
      exact Or.inl (congrArg Sum.inl (Fin.ext (show Fin.val e = j by omega)))
  · rcases h with h | h
    · have h' : 0 = j + 1 := congrArg Fin.val h
      omega
    · have h' : n + 1 = j + 1 := congrArg Fin.val h
      omega

theorem path_incident_last (n : ℕ) (d : (pathNetwork n).E ⊕ (pathNetwork n).S)
    (h : ((pathNetwork n).augmentedEnds d).1 = ⟨n + 1, by omega⟩ ∨
      ((pathNetwork n).augmentedEnds d).2 = ⟨n + 1, by omega⟩) :
    d = Sum.inl ⟨n, by omega⟩ ∨ d = Sum.inr () := by
  rcases d with e | ⟨⟩
  · rcases h with h | h
    · have h' : Fin.val e = n + 1 := congrArg Fin.val h
      have := Fin.isLt e
      omega
    · have h' : Fin.val e + 1 = n + 1 := congrArg Fin.val h
      exact Or.inl (congrArg Sum.inl (Fin.ext (show Fin.val e = n by omega)))
  · exact Or.inr rfl

theorem path_incident_zero (n : ℕ) (d : (pathNetwork n).E ⊕ (pathNetwork n).S)
    (h : ((pathNetwork n).augmentedEnds d).1 = ⟨0, by omega⟩ ∨
      ((pathNetwork n).augmentedEnds d).2 = ⟨0, by omega⟩) :
    d = Sum.inr () ∨ d = Sum.inl ⟨0, by omega⟩ := by
  rcases d with e | ⟨⟩
  · rcases h with h | h
    · have h' : Fin.val e = 0 := congrArg Fin.val h
      exact Or.inr (congrArg Sum.inl (Fin.ext h'))
    · have h' : Fin.val e + 1 = 0 := congrArg Fin.val h
      omega
  · exact Or.inl rfl

theorem path_le_of_isCycle (n m : ℕ) (c : Fin (m + 1) → (pathNetwork n).E ⊕ (pathNetwork n).S)
    (v : Fin (m + 1) → (pathNetwork n).V) (hcv : B0073.IsCycle (pathNetwork n).augmentedEnds c v) :
    n + 2 ≤ m + 1 := by
  obtain _ | k := m
  · exfalso
    have e : ∀ i j : Fin (0 + 1), v i = v j := fun i j =>
      congrArg v (Fin.ext (by have := Fin.isLt i; have := Fin.isLt j; omega))
    rcases hcv.2.2 0 with h | h
    · exact path_ends_ne n (c 0)
        ((congrArg Prod.fst h).trans ((e _ _).trans (congrArg Prod.snd h).symm))
    · exact path_ends_ne n (c 0)
        ((congrArg Prod.fst h).trans ((e _ _).trans (congrArg Prod.snd h).symm))
  · have hP1 : ∀ j (hj : j + 1 < n + 1),
        (Sum.inl ⟨j, by omega⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c →
          (Sum.inl ⟨j + 1, hj⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c :=
      fun j hj h => mem_range_of_incident hcv (path_incident_mid n j hj) h (Or.inr rfl)
    have hP2 : (Sum.inl ⟨n, by omega⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c →
        (Sum.inr () : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c :=
      fun h => mem_range_of_incident hcv (path_incident_last n) h (Or.inr rfl)
    have hP3 : (Sum.inr () : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c →
        (Sum.inl ⟨0, by omega⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c :=
      fun h => mem_range_of_incident hcv (path_incident_zero n) h (Or.inl rfl)
    have hup : ∀ j (hj : j < n + 1),
        (Sum.inl ⟨j, hj⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c →
          ∀ i (hi : i < n + 1), j ≤ i →
            (Sum.inl ⟨i, hi⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c := by
      intro j hj h i
      induction i with
      | zero =>
        intro hi hji
        obtain rfl : j = 0 := by omega
        exact h
      | succ i ih =>
        intro hi hji
        rcases Nat.eq_or_lt_of_le hji with hji | hji
        · subst hji
          exact h
        · exact hP1 i hi (ih (by omega) (by omega))
    have h0 : (Sum.inl ⟨0, by omega⟩ : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c := by
      rcases hc0 : c 0 with e | ⟨⟩
      · have he : (Sum.inl e : (pathNetwork n).E ⊕ (pathNetwork n).S) ∈ Set.range c := ⟨0, hc0⟩
        have := Fin.isLt e
        exact hP3 (hP2 (hup (Fin.val e) (Fin.isLt e) he n (by omega) (by omega)))
      · exact hP3 ⟨0, hc0⟩
    have hall : Function.Surjective c := by
      rintro (e | ⟨⟩)
      · exact hup 0 (by omega) h0 (Fin.val e) (Fin.isLt e) (Nat.zero_le _)
      · exact hP2 (hup 0 (by omega) h0 n (by omega) (Nat.zero_le _))
    have hcard := Fintype.card_le_of_surjective c hall
    rw [Fintype.card_sum, path_card_E, path_card_S, Fintype.card_fin] at hcard
    omega

theorem path_isCycle (n : ℕ) :
    B0073.IsCycle (pathNetwork n).augmentedEnds (pathCycle n) (pathVertex n) := by
  have hpos : ∀ (i : Fin (n + 1 + 1)) (hi : Fin.val i < n + 1),
      pathCycle n i = Sum.inl ⟨Fin.val i, hi⟩ := fun i hi => by
    rw [pathCycle, dite_eq_left_of_eq_true (eq_true hi)]
  have hneg : ∀ i : Fin (n + 1 + 1), ¬ Fin.val i < n + 1 → pathCycle n i = Sum.inr () :=
    fun i hi => by rw [pathCycle, dite_eq_right_of_eq_false (eq_false hi)]
  have key : ∀ i : Fin (n + 1 + 1),
      Sum.elim (fun e : (pathNetwork n).E => Fin.val e) (fun _ => n + 1) (pathCycle n i) =
        Fin.val i := by
    intro i
    by_cases hi : Fin.val i < n + 1
    · rw [hpos i hi, Sum.elim_inl]
    · rw [hneg i hi, Sum.elim_inr]
      have := Fin.isLt i
      show n + 1 = Fin.val i
      omega
  refine ⟨fun i j h => Fin.ext ?_, fun i j h => Fin.ext (congrArg Fin.val h), fun i => ?_⟩
  · rw [← key i, ← key j, h]
  · by_cases hi : Fin.val i < n + 1
    · have hs : Fin.val (i + 1 : Fin (n + 1 + 1)) = Fin.val i + 1 :=
        Fin.val_add_one_of_lt (show i < Fin.last (n + 1) from hi)
      left
      rw [hpos i hi]
      exact Prod.ext rfl (Fin.ext hs.symm)
    · have hc := hneg i hi
      have hl : i = Fin.last (n + 1) :=
        Fin.ext (by have := Fin.isLt i; show Fin.val i = n + 1; omega)
      subst hl
      have h0 : Fin.val (Fin.last (n + 1) + 1 : Fin (n + 1 + 1)) = 0 := by simp
      right
      rw [hc]
      exact Prod.ext (Fin.ext h0.symm) rfl

theorem pathCode_isLinearCode (K : Type*) [Field K] (n : ℕ) :
    (pathNetwork n).IsLinearCode Prod.fst (pathCode K n) := by
  refine B0079.Network.isLinearCode_of_validAfter ?_ fun j => ?_
  · refine B0079.Network.ValidAfter.map (C := List.finRange (n + 1)) (pathTransmission K n)
      fun A e B he => ?_
    obtain ⟨r, hr⟩ := e
    rcases r with _ | r
    · exact B0079.Network.single_mem_knowledge _ (((), 0) : (pathNetwork n).S × Fin 1)
    · have hmem : (⟨r, by omega⟩ : Fin (n + 1)) ∈ A :=
        B0079.Subdivision.mem_prefix_of_lt he (Fin.mk_lt_mk.2 (Nat.lt_succ_self r))
      exact B0079.Network.codingVector_mem_knowledge (N := pathNetwork n) (owner := Prod.fst)
        (l := [] ++ A.map (pathTransmission K n)) (t := pathTransmission K n ⟨r, by omega⟩)
        (List.mem_map.2 ⟨_, hmem, rfl⟩)
  · obtain ⟨⟨⟩, k⟩ := j
    rw [Subsingleton.elim k 0]
    exact B0079.Network.codingVector_mem_knowledge (N := pathNetwork n) (owner := Prod.fst)
      (l := pathCode K n) (t := pathTransmission K n (Fin.last n))
      (List.mem_map.2 ⟨Fin.last n, List.mem_finRange _, rfl⟩)

theorem pathCode_load (K : Type*) [Field K] (n : ℕ) (e : (pathNetwork n).E) :
    (pathNetwork n).load (pathCode K n) e = 1 := by
  have h1 : (pathNetwork n).load (pathCode K n) e =
      ((pathCode K n).map Network.Transmission.edge).count e := by
    simp only [Network.load, List.count, List.countP_map]
    congr 1
  have h2 : (pathCode K n).map Network.Transmission.edge = List.finRange (n + 1) := by
    unfold pathCode
    rw [List.map_map]
    exact List.map_id _
  rw [h1, h2]
  exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)

theorem path_filter_card (n : ℕ) (i : (pathNetwork n).S) :
    (Finset.univ.filter fun j : (pathNetwork n).S × Fin 1 => j.1 = i).card = 1 := by
  rcases i with ⟨⟩
  have hf : (Finset.univ.filter fun j : (pathNetwork n).S × Fin 1 => j.1 = ()) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => by
    rcases j with ⟨⟨⟩, _⟩
    rfl
  rw [hf, Finset.card_univ, Fintype.card_prod, path_card_S, Fintype.card_fin, mul_one]

theorem path_girth_eq (K : Type*) [Field K] (n : ℕ) :
    (n + 2 - 1) * Fintype.card ((pathNetwork n).S × Fin 1) =
      ∑ e, (pathNetwork n).load (pathCode K n) e := by
  have hs : ∑ e, (pathNetwork n).load (pathCode K n) e = n + 1 := by
    rw [Finset.sum_congr rfl fun e _ => pathCode_load K n e, Finset.sum_const, Finset.card_univ,
      path_card_E, smul_eq_mul, mul_one]
  have hc : Fintype.card ((pathNetwork n).S × Fin 1) = 1 := by
    rw [Fintype.card_prod, path_card_S, Fintype.card_fin, mul_one]
  rw [hs, hc, mul_one, show n + 2 - 1 = n + 1 by omega]

theorem path_cover (K : Type*) [Field K] (n : ℕ) (w : (pathNetwork n).E ⊕ (pathNetwork n).S → ℝ)
    (hw : ∀ a, w a = 1 / ((n + 2 : ℕ) : ℝ)) :
    (∀ (m : ℕ) (c : Fin (m + 1) → (pathNetwork n).E ⊕ (pathNetwork n).S)
      (v : Fin (m + 1) → (pathNetwork n).V),
        B0073.IsCycle (pathNetwork n).augmentedEnds c v → 1 ≤ ∑ k, w (c k)) ∧
      (Fintype.card ((pathNetwork n).S × Fin 1) : ℝ) =
        ∑ e, w (.inl e) * (pathNetwork n).load (pathCode K n) e +
          ∑ i, w (.inr i) *
            (Finset.univ.filter fun j : (pathNetwork n).S × Fin 1 => j.1 = i).card := by
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  refine ⟨fun m c v hcv => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun k _ => hw (c k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div, le_div_iff₀ hpos, one_mul]
    exact_mod_cast path_le_of_isCycle n m c v hcv
  · have h1 : ∀ e, w (.inl e) * ((pathNetwork n).load (pathCode K n) e : ℝ) =
        1 / ((n + 2 : ℕ) : ℝ) := fun e => by
      rw [hw, pathCode_load, Nat.cast_one, mul_one]
    have h2 : ∀ i, w (.inr i) *
        ((Finset.univ.filter fun j : (pathNetwork n).S × Fin 1 => j.1 = i).card : ℝ) =
          1 / ((n + 2 : ℕ) : ℝ) := fun i => by
      rw [hw, path_filter_card, Nat.cast_one, mul_one]
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, path_card_E,
      path_card_S, Fintype.card_prod, path_card_S, Fintype.card_fin, mul_one, nsmul_eq_mul,
      nsmul_eq_mul, ← add_mul, mul_one_div, eq_div_iff hpos.ne']
    push_cast
    ring

theorem cor_path_network (g : ℕ) (hg : 2 ≤ g) :
    ∃ N : Network, Fintype.card N.V = g ∧ Fintype.card N.E = g - 1 ∧ Fintype.card N.S = 1 ∧
      N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
        B0073.IsCycle N.augmentedEnds c v → g ≤ m + 1) ∧
      (∃ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
        B0073.IsCycle N.augmentedEnds c v ∧ m + 1 = g) ∧
      ∀ (K : Type u) [Field K], ∃ C : List (N.Transmission K (N.S × Fin 1)),
        N.IsLinearCode Prod.fst C ∧ (∀ e, N.load C e = 1) ∧
        (g - 1) * Fintype.card (N.S × Fin 1) = ∑ e, N.load C e ∧
        ∀ w : N.E ⊕ N.S → ℝ, (∀ a, w a = 1 / (g : ℝ)) →
          (∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
            B0073.IsCycle N.augmentedEnds c v → 1 ≤ ∑ k, w (c k)) ∧
          (Fintype.card (N.S × Fin 1) : ℝ) = ∑ e, w (.inl e) * N.load C e +
            ∑ i, w (.inr i) * (Finset.univ.filter fun j : N.S × Fin 1 => j.1 = i).card := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  exact ⟨pathNetwork n, path_card_V n, (path_card_E n).trans (by omega), path_card_S n,
    path_isSimple n, fun _ => rfl, path_hasLeafTerminals n, path_le_of_isCycle n,
    ⟨n + 1, pathCycle n, pathVertex n, path_isCycle n, rfl⟩, fun K _ => ⟨pathCode K n,
      pathCode_isLinearCode K n, pathCode_load K n, path_girth_eq K n, path_cover K n⟩⟩

end P0017Primes
