module

public import P0045.Theorems

@[expose] public section

namespace P0045

open B0113 Finset

theorem distOff_le_zero_iff {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
    {x z : Word Ω} : distOff S x z ≤ 0 ↔ ∀ i, i ∉ S → x i = z i := by
  unfold distOff
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ, forall_const, not_and, not_not]

theorem center_zero_iff {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Word Ω → Bool}
    {S : Finset Ω} {b : Bool} :
    (∃ z : Word Ω, ∀ x, distOff S x z ≤ 0 → f x = b) ↔
      ∃ z : Word Ω, ∀ j : S → Bool, f (override S j z) = b := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun j => hz _ (distOff_le_zero_iff.2 fun i hi => override_of_notMem _ _ hi)⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, fun x hx => ?_⟩
    rw [distOff_le_zero_iff] at hx
    have e : override S (fun i => x i) z = x := by
      funext i
      by_cases hi : i ∈ S
      · simp [override, hi]
      · rw [override_of_notMem _ _ hi, hx i hi]
    rw [← e]
    exact hz _

def CorrectsLocalizedErrors {n M : ℕ} (t l : ℕ)
    (φ : Fin M → Finset (Fin n) → Word (Fin n)) (ψ : Word (Fin n) → Fin M) : Prop :=
  ∀ (m : Fin M) (E : Finset (Fin n)), E.card ≤ l → ∀ e : Word (Fin n),
    (∀ i, i ∉ E → e i = false) → (univ.filter fun i => e i = true).card ≤ t →
      ψ (fun i => xor (φ m E i) (e i)) = m

theorem cor_localized_code {n h : ℕ} (ψ : Word (Fin n) → Fin 2) :
    (∃ φ, CorrectsLocalizedErrors h h φ ψ) ↔ Robust (fun x => decide (ψ x = 1)) h 0 := by
  have key : ∀ p q : Fin 2, decide (p = 1) = decide (q = 1) → p = q := by decide
  constructor
  · rintro ⟨φ, hφ⟩ S hS b
    refine ⟨φ (if b then 1 else 0) S, fun x hx => ?_⟩
    rw [distOff_le_zero_iff] at hx
    have hsub : ∀ i, i ∉ S → xor (x i) (φ (if b then 1 else 0) S i) = false := fun i hi => by
      rw [hx i hi, Bool.xor_self]
    have hw : (univ.filter fun i => xor (x i) (φ (if b then 1 else 0) S i) = true).card ≤ h := by
      refine le_trans (card_le_card fun i hi => ?_) hS
      simp only [mem_filter, mem_univ, true_and] at hi
      by_contra hiS
      rw [hsub i hiS] at hi
      exact Bool.false_ne_true hi
    have e := hφ (if b then 1 else 0) S hS _ hsub hw
    have ex : (fun i => xor (φ (if b then 1 else 0) S i)
        (xor (x i) (φ (if b then 1 else 0) S i))) = x := by
      funext i
      cases x i <;> cases φ (if b then 1 else 0) S i <;> rfl
    rw [ex] at e
    simp only [e]
    cases b <;> decide
  · intro hrob
    classical
    refine ⟨fun m E => if hE : E.card ≤ h then (hrob E hE (decide (m = 1))).choose
      else fun _ => false, ?_⟩
    intro m E hE e hsub _
    simp only [hE, ↓reduceDIte]
    apply key
    apply (hrob E hE (decide (m = 1))).choose_spec
    rw [distOff_le_zero_iff]
    intro i hi
    simp only [hsub i hi, Bool.xor_false]

def ZeroErrorDisperserNonOblivious {n : ℕ} (q : ℕ) (f : Word (Fin n) → Bool) : Prop :=
  ∀ Q : Finset (Fin n), Q.card ≤ q → ∀ g : Word (Fin n) → (Q → Bool),
    (∀ y y' : Word (Fin n), (∀ i, i ∉ Q → y i = y' i) → g y = g y') →
      ∀ b : Bool, ∃ y : Word (Fin n), f (override Q (g y) y) = b

theorem cor_disperser {n h : ℕ} (f : Word (Fin n) → Bool) :
    ZeroErrorDisperserNonOblivious h f ↔ Robust f h 0 := by
  constructor
  · intro hd S hS b
    by_contra hno
    rw [center_zero_iff] at hno
    push Not at hno
    classical
    let base : Word (Fin n) → Word (Fin n) := fun y i => if i ∈ S then false else y i
    have hg : ∀ y y' : Word (Fin n), (∀ i, i ∉ S → y i = y' i) →
        (hno (base y)).choose = (hno (base y')).choose := by
      intro y y' hyy
      have e : base y = base y' := by
        funext i
        by_cases hi : i ∈ S
        · simp [base, hi]
        · simp [base, hi, hyy i hi]
      rw [e]
    obtain ⟨y, hy⟩ := hd S hS (fun y => (hno (base y)).choose) hg b
    have e : override S (hno (base y)).choose y = override S (hno (base y)).choose (base y) := by
      funext i
      by_cases hi : i ∈ S
      · rw [override_of_mem _ _ hi, override_of_mem _ _ hi]
      · rw [override_of_notMem _ _ hi, override_of_notMem _ _ hi]
        simp [base, hi]
    have hy' : f (override S (hno (base y)).choose y) = b := hy
    rw [e] at hy'
    exact (hno (base y)).choose_spec hy'
  · intro hrob Q hQ g _ b
    obtain ⟨z, hz⟩ := center_zero_iff.1 (hrob Q hQ b)
    exact ⟨z, hz (g z)⟩

noncomputable def forcingProbability {n : ℕ} (f : Word (Fin n) → Bool) (S : Finset (Fin n))
    (b : Bool) : ℝ :=
  ((univ.filter fun x : Word (Fin n) => ∃ j : S → Bool, f (override S j x) = b).card : ℝ) / 2 ^ n

theorem center_iff_forcingProbability {n : ℕ} (f : Word (Fin n) → Bool) (S : Finset (Fin n))
    (b : Bool) :
    (∃ z : Word (Fin n), ∀ x, distOff S x z ≤ 0 → f x = b) ↔ forcingProbability f S (!b) < 1 := by
  rw [center_zero_iff, forcingProbability, div_lt_one (by positivity)]
  have hu : (univ : Finset (Word (Fin n))).card = 2 ^ n := by simp
  rw [show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by norm_num, Nat.cast_lt, ← hu]
  constructor
  · rintro ⟨z, hz⟩
    refine card_lt_card (filter_ssubset.2 ⟨z, mem_univ _, ?_⟩)
    rintro ⟨j, hj⟩
    rw [hz j] at hj
    cases b <;> simp at hj
  · intro hlt
    by_contra hne
    push Not at hne
    have hall : (univ.filter fun x : Word (Fin n) => ∃ j : S → Bool, f (override S j x) = !b) =
        univ := by
      refine filter_true_of_mem fun x _ => ?_
      obtain ⟨j, hj⟩ := hne x
      refine ⟨j, ?_⟩
      revert hj
      cases f (override S j x) <;> cases b <;> simp
    rw [hall] at hlt
    exact lt_irrefl _ hlt

theorem cor_forcing_probability {n h : ℕ} (f : Word (Fin n) → Bool) :
    Robust f h 0 ↔ ∀ S : Finset (Fin n), S.card ≤ h → ∀ b : Bool, forcingProbability f S (!b) < 1 :=
  forall_congr' fun S => forall_congr' fun _ => forall_congr' fun b =>
    center_iff_forcingProbability f S b

def IsStuckAtNoisyScheme {n m : ℕ} (s e : ℕ)
    (E : (S : Finset (Fin n)) → (S → Bool) → Word (Fin m) → Word (Fin n))
    (D : Word (Fin n) → Word (Fin m)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ s → ∀ (u : S → Bool) (z : Word (Fin m)),
    (∀ i : S, E S u z i = u i) ∧
      ∀ ξ : Word (Fin n), (univ.filter fun i => ξ i = true).card ≤ e →
        D (fun i => xor (E S u z i) (ξ i)) = z

theorem cor_stuck_at {n h r : ℕ} {f : Word (Fin n) → Bool} (hrob : Robust f h r) :
    ∃ E, IsStuckAtNoisyScheme (m := 1) h r E fun x _ => f x := by
  classical
  refine ⟨fun S u z => if hS : S.card ≤ h then override S u (hrob S hS (z 0)).choose
    else fun _ => false, ?_⟩
  intro S hS u z
  refine ⟨fun i => ?_, fun ξ hξ => ?_⟩
  · simp only [hS, ↓reduceDIte]
    exact override_of_mem _ _ i.2
  · funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    simp only [hS, ↓reduceDIte]
    apply (hrob S hS (z 0)).choose_spec
    refine le_trans (distOff_le_card (T := univ.filter fun i => ξ i = true)
      fun i hiS hne => ?_) hξ
    simp only [override_of_notMem _ _ hiS] at hne
    simp only [mem_filter, mem_univ, true_and]
    revert hne
    cases ξ i <;> simp

theorem parity_fill (S : Finset (Fin 2)) (hS : S.card ≤ 1) (u : S → Bool) (b : Bool) :
    ∃ x : Word (Fin 2), (∀ i : S, x i = u i) ∧ xor (x 0) (x 1) = b := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra hall
    push Not at hall
    rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at hS
    omega
  let w : Word (Fin 2) := fun i => if hi : i ∈ S then u ⟨i, hi⟩ else false
  have hw : ∀ i : S, w i = u i := fun i => by simp [w, i.2]
  by_cases hp : xor (w 0) (w 1) = b
  · exact ⟨w, hw, hp⟩
  · refine ⟨Function.update w j (!w j), fun i => ?_, ?_⟩
    · have hij : (i : Fin 2) ≠ j := fun e => hj (by rw [← e]; exact i.2)
      rw [Function.update_of_ne hij]
      exact hw i
    · have key : ∀ (k : Fin 2) (v : Word (Fin 2)), xor (Function.update v k (!v k) 0)
          (Function.update v k (!v k) 1) = !(xor (v 0) (v 1)) := by
        intro k v
        rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;>
          cases h0 : v 0 <;> cases h1 : v 1 <;> simp [h0, h1]
      rw [key]
      generalize xor (w 0) (w 1) = p at hp ⊢
      cases p <;> cases b <;> simp at hp ⊢

theorem cor_stuck_at_converse_fails :
    (∃ E, IsStuckAtNoisyScheme (n := 2) (m := 1) 1 0 E fun x _ => xor (x 0) (x 1)) ∧
      ¬Robust (fun x : Word (Fin 2) => xor (x 0) (x 1)) 1 0 := by
  classical
  refine ⟨⟨fun S u z => if hS : S.card ≤ 1 then (parity_fill S hS u (z 0)).choose
    else fun _ => false, ?_⟩, ?_⟩
  · intro S hS u z
    obtain ⟨hu, hp⟩ := (parity_fill S hS u (z 0)).choose_spec
    refine ⟨fun i => ?_, fun ξ hξ => ?_⟩
    · simp only [hS, ↓reduceDIte]
      exact hu i
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at hξ
      have hξ' : ∀ i, ξ i = false := fun i => by simpa using hξ (mem_univ i)
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [hS, ↓reduceDIte, hξ', Bool.xor_false]
      exact hp
  · intro hrob
    obtain ⟨z, hz⟩ := hrob {0} (by simp) true
    have e1 := hz (fun i => if i = 0 then false else z i)
      (distOff_le_zero_iff.2 fun i hi => by simp at hi; simp [hi])
    have e2 := hz (fun i => if i = 0 then true else z i)
      (distOff_le_zero_iff.2 fun i hi => by simp at hi; simp [hi])
    simp at e1 e2
    simp [e1] at e2

theorem ball_card_ge {n : ℕ} (S : Finset (Fin n)) (z : Word (Fin n)) (r : ℕ) :
    2 ^ S.card * ∑ i ∈ range (r + 1), (n - S.card).choose i ≤
      (univ.filter fun x : Word (Fin n) => distOff S x z ≤ r).card := by
  let D : Finset ((S → Bool) × (Σ _ : ℕ, Finset (Fin n))) :=
    (univ : Finset (S → Bool)) ×ˢ ((range (r + 1)).sigma fun i => powersetCard i Sᶜ)
  let F : (S → Bool) × (Σ _ : ℕ, Finset (Fin n)) → Word (Fin n) := fun p i =>
    if hi : i ∈ S then p.1 ⟨i, hi⟩ else if i ∈ p.2.2 then !z i else z i
  have hD : D.card = 2 ^ S.card * ∑ i ∈ range (r + 1), (n - S.card).choose i := by
    simp [D, card_compl]
  have hmem : ∀ (j : S → Bool) (k : ℕ) (P : Finset (Fin n)), (j, ⟨k, P⟩) ∈ D →
      k < r + 1 ∧ P ⊆ Sᶜ ∧ P.card = k := by
    intro j k P hp
    simpa only [D, mem_product, mem_univ, true_and, mem_sigma, mem_range,
      mem_powersetCard] using hp
  have hnot : ∀ (P : Finset (Fin n)) (i : Fin n), P ⊆ Sᶜ → i ∈ S → i ∉ P := by
    intro P i hP hi hiP
    exact (mem_compl.1 (hP hiP)) hi
  rw [← hD]
  refine card_le_card_of_injOn F ?_ ?_
  · rintro ⟨j, k, P⟩ hp
    obtain ⟨hk, -, hc⟩ := hmem j k P (mem_coe.1 hp)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    refine le_trans (distOff_le_card (T := P) fun i hi hne => ?_) (by omega)
    by_contra hiP
    exact hne (by simp [F, hi, hiP])
  · rintro ⟨j, k, P⟩ hp ⟨j', k', P'⟩ hp' heq
    obtain ⟨-, hP, hc⟩ := hmem j k P (mem_coe.1 hp)
    obtain ⟨-, hP', hc'⟩ := hmem j' k' P' (mem_coe.1 hp')
    have hj : j = j' := by
      funext i
      have := congrFun heq i
      simpa [F, i.2] using this
    have hPP : P = P' := by
      ext i
      by_cases hi : i ∈ S
      · simp [hnot P i hP hi, hnot P' i hP' hi]
      · have := congrFun heq i
        by_cases h1 : i ∈ P <;> by_cases h2 : i ∈ P' <;> simp [F, hi, h1, h2] at this ⊢
    subst hj hPP
    have hk : k = k' := by omega
    subst hk
    rfl

theorem forcingProbability_le {n h r : ℕ} {f : Word (Fin n) → Bool} (hf : Robust f h r)
    (S : Finset (Fin n)) (hS : S.card ≤ h) (b : Bool) :
    forcingProbability f S (!b) ≤
      1 - (∑ i ∈ Finset.range (r + 1), ((n - S.card).choose i : ℝ)) / 2 ^ (n - S.card) := by
  obtain ⟨z, hz⟩ := hf S hS b
  have hsub : (univ.filter fun x : Word (Fin n) => ∃ j : S → Bool, f (override S j x) = !b) ⊆
      univ.filter fun x => ¬ distOff S x z ≤ r := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    intro hd
    have := hz (override S j x) (le_trans (distOff_le_distOff fun i hi hne =>
      ⟨hi, by rwa [override_of_notMem _ _ hi] at hne⟩) hd)
    rw [this] at hj
    cases b <;> simp at hj
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Word (Fin n))))
    (fun x => distOff S x z ≤ r)
  have hu : (univ : Finset (Word (Fin n))).card = 2 ^ n := by simp
  have hball := ball_card_ge S z r
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hle := card_le_card hsub
  have key : (univ.filter fun x : Word (Fin n) => ∃ j : S → Bool, f (override S j x) = !b).card +
      2 ^ S.card * ∑ i ∈ range (r + 1), (n - S.card).choose i ≤ 2 ^ n := by
    omega
  rw [forcingProbability]
  have h2 : (2 : ℝ) ^ n = 2 ^ S.card * 2 ^ (n - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hSn]
  have hsum : (∑ i ∈ range (r + 1), ((n - S.card).choose i : ℝ)) / 2 ^ (n - S.card) =
      2 ^ S.card * (∑ i ∈ range (r + 1), ((n - S.card).choose i : ℝ)) / 2 ^ n := by
    rw [h2, mul_div_mul_left _ _ (by positivity)]
  rw [hsum, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
  exact_mod_cast key

end P0045
