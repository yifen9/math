module

public import P0064Covering.Tests
public import B0184.Rigidity.Erasure

@[expose] public section

noncomputable section

namespace P0064Covering

open B0184 B0185

open Finset Real Classical Equiv

def ind (p : Prop) : ℝ := if p then 1 else 0

def flipB (s a : Bool) : Bool := if s then !a else a

def cellOf (a b : Bool) : Bool × Bool := (a && b, !a && !b)

def baseVec (m k : ℕ) (u : Fin k) : Bool := decide (u.val < m)

def sideM (m : ℕ) : Bool → ℕ
  | true => m + 1
  | false => m

def mixW (t : ℝ) : Bool → ℝ
  | true => t
  | false => 1 - t

def sideVec {k : ℕ} (m : ℕ) (x : Bool × Perm (Fin k)) (i : Fin k) : Bool :=
  baseVec (sideM m x.1) k (x.2 i)

def sideW (k : ℕ) (t : ℝ) (x : Bool × Perm (Fin k)) : ℝ :=
  mixW t x.1 / (Fintype.card (Perm (Fin k)) : ℝ)

def signW (c : ℝ) (s : Bool × Bool) : ℝ := (1 + if s.1 = s.2 then c else -c) / 4

abbrev Sample (k : ℕ) := (Bool × Bool) × (Bool × Perm (Fin k)) × (Bool × Perm (Fin k))

def sampleW (k : ℕ) (t c : ℝ) (ω : Sample k) : ℝ :=
  signW c ω.1 * sideW k t ω.2.1 * sideW k t ω.2.2

def rowSign {k : ℕ} (m : ℕ) (ω : Sample k) (i : Fin k) : Bool :=
  flipB ω.1.1 (sideVec m ω.2.1 i)

def colSign {k : ℕ} (m : ℕ) (ω : Sample k) (j : Fin k) : Bool :=
  flipB ω.1.2 (sideVec m ω.2.2 j)

def sampleGrid {k : ℕ} (m : ℕ) (ω : Sample k) : Grid Bool Bool k :=
  fun i j => cellOf (rowSign m ω i) (colSign m ω j)

def boolCount (k m : ℕ) : Bool → ℝ
  | true => m
  | false => (k : ℝ) - m

def pairCount (k m : ℕ) (b b' : Bool) : ℝ :=
  boolCount k m b * boolCount k m b' - ind (b = b') * boolCount k m b

def pairLaw (k m : ℕ) (t : ℝ) (b b' : Bool) : ℝ :=
  ((1 - t) * pairCount k m b b' + t * pairCount k (m + 1) b b') / ((k : ℝ) * ((k : ℝ) - 1))

def pbVal (ρ : ℝ) (a a' : Bool) : ℝ :=
  ind (a = a') * ((1 - ρ) / 2) + ind (a ≠ a') * ((1 + ρ) / 2)

def sgnB : Bool → ℝ
  | true => 1
  | false => -1

def dsVal (a a' : Bool) : ℝ := ind (a = a') * sgnB a

def quadVal (ρ : ℝ) (a a' b b' : Bool) : ℝ :=
  (pbVal ρ a a' * pbVal ρ b b' + ρ * (dsVal a a' * dsVal b b')) / 4

theorem prob_eq_ind {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (s : Ω → Prop) :
    prob μ s = ∑ ω, μ ω * ind (s ω) := by
  rw [prob, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : s ω <;> simp [ind, h]

theorem exists_perm_pair {n : ℕ} {i i' a b : Fin n} (hi : i ≠ i') (hab : a ≠ b) :
    ∃ σ : Perm (Fin n), σ i = a ∧ σ i' = b := by
  obtain ⟨s, hs⟩ : ∃ s : Perm (Fin n), s = Equiv.swap i a := ⟨_, rfl⟩
  have hsi : s i = a := by rw [hs]; exact Equiv.swap_apply_left i a
  have hne : s i' ≠ a := fun h => hi (s.injective (hsi.trans h.symm))
  refine ⟨Equiv.swap (s i') b * s, ?_, ?_⟩
  · rw [Perm.mul_apply, hsi, Equiv.swap_apply_of_ne_of_ne hne.symm hab]
  · rw [Perm.mul_apply, Equiv.swap_apply_left]

theorem perm_pair_eq {k : ℕ} (f : Fin k → Fin k → ℝ) {i i' a b : Fin k} (hi : i ≠ i')
    (hab : a ≠ b) :
    ∑ p : Perm (Fin k), f (p a) (p b) = ∑ p : Perm (Fin k), f (p i) (p i') := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair hi hab
  rw [← h1, ← h2]
  simpa [Equiv.coe_mulRight, Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulRight σ) (fun p : Perm (Fin k) => f (p i) (p i'))

theorem ind_ne_count {k : ℕ} :
    ∑ a : Fin k, ∑ b : Fin k, ind (a ≠ b) = (k : ℝ) * ((k : ℝ) - 1) := by
  have hrow : ∀ a : Fin k, ∑ b : Fin k, ind (a ≠ b) = (k : ℝ) - 1 := by
    intro a
    have h : ∀ b : Fin k, ind (a ≠ b) = 1 - (if a = b then (1 : ℝ) else 0) := by
      intro b
      by_cases hab : a = b <;> simp [ind, hab]
    rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_sub_distrib]
    simp
  rw [Finset.sum_congr rfl fun a _ => hrow a]
  simp
  ring

theorem perm_pair_sum {k : ℕ} (v : Fin k → Bool) (f : Bool → Bool → ℝ) {i i' : Fin k}
    (hi : i ≠ i') :
    ((k : ℝ) * ((k : ℝ) - 1)) * ∑ p : Perm (Fin k), f (v (p i)) (v (p i')) =
      (Fintype.card (Perm (Fin k)) : ℝ) * ∑ u, ∑ u', ind (u ≠ u') * f (v u) (v u') := by
  have hC : ∀ a b : Fin k, ind (a ≠ b) * ∑ p : Perm (Fin k), f (v (p a)) (v (p b)) =
      ind (a ≠ b) * ∑ p : Perm (Fin k), f (v (p i)) (v (p i')) := by
    intro a b
    by_cases h : a = b
    · simp [ind, h]
    · rw [perm_pair_eq (fun x y => f (v x) (v y)) hi h]
  have h1 : ∑ a : Fin k, ∑ b : Fin k, ind (a ≠ b) * ∑ p : Perm (Fin k), f (v (p a)) (v (p b)) =
      ((k : ℝ) * ((k : ℝ) - 1)) * ∑ p : Perm (Fin k), f (v (p i)) (v (p i')) := by
    simp_rw [hC, ← Finset.sum_mul, ind_ne_count]
  have hπ : ∀ p : Perm (Fin k), ∑ a : Fin k, ∑ b : Fin k, ind (a ≠ b) * f (v (p a)) (v (p b)) =
      ∑ u, ∑ u', ind (u ≠ u') * f (v u) (v u') := by
    intro p
    have e : ∀ a b : Fin k, ind (a ≠ b) * f (v (p a)) (v (p b)) =
        ind (p a ≠ p b) * f (v (p a)) (v (p b)) := by
      intro a b
      rw [p.injective.ne_iff]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b]
    rw [Finset.sum_congr rfl fun a _ =>
      Equiv.sum_comp p (fun u' => ind (p a ≠ u') * f (v (p a)) (v u'))]
    exact Equiv.sum_comp p (fun u => ∑ u', ind (u ≠ u') * f (v u) (v u'))
  have h2 : ∑ a : Fin k, ∑ b : Fin k, ind (a ≠ b) * ∑ p : Perm (Fin k), f (v (p a)) (v (p b)) =
      (Fintype.card (Perm (Fin k)) : ℝ) * ∑ u, ∑ u', ind (u ≠ u') * f (v u) (v u') := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p _ => hπ p]
    simp [Finset.mul_sum]
  rw [← h1, h2]

theorem baseVec_true {k m : ℕ} (hm : m ≤ k) :
    ∑ u : Fin k, ind (baseVec m k u = true) = m := by
  have h : ∑ u : Fin k, ind (baseVec m k u = true) =
      ((univ.filter fun u : Fin k => (u : ℕ) < m).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : (u : ℕ) < m <;> simp [ind, baseVec, hu]
  rw [h, Fin.card_filter_val_lt, min_eq_right hm]

theorem baseVec_count {k m : ℕ} (hm : m ≤ k) (b : Bool) :
    ∑ u : Fin k, ind (baseVec m k u = b) = boolCount k m b := by
  have ht := baseVec_true hm
  cases b
  · have hsum : ∀ u : Fin k, ind (baseVec m k u = false) = 1 - ind (baseVec m k u = true) := by
      intro u
      cases baseVec m k u <;> simp [ind]
    rw [Finset.sum_congr rfl fun u _ => hsum u, Finset.sum_sub_distrib, ht]
    simp [boolCount]
  · rw [ht]
    rfl

theorem pair_count_ind {k m : ℕ} (hm : m ≤ k) (b b' : Bool) :
    ∑ u : Fin k, ∑ u' : Fin k,
      ind (u ≠ u') * ind (baseVec m k u = b) * ind (baseVec m k u' = b') =
        pairCount k m b b' := by
  have h : ∀ u u' : Fin k, ind (u ≠ u') * ind (baseVec m k u = b) * ind (baseVec m k u' = b') =
      ind (baseVec m k u = b) * ind (baseVec m k u' = b') -
        (if u = u' then ind (baseVec m k u = b) * ind (baseVec m k u' = b') else 0) := by
    intro u u'
    by_cases hu : u = u'
    · simp [ind, hu]
    · rw [ite_eq_right hu, sub_zero, show ind (u ≠ u') = 1 from ite_eq_left hu, one_mul]
  have hd : ∀ u : Fin k, ind (baseVec m k u = b) * ind (baseVec m k u = b') =
      ind (b = b') * ind (baseVec m k u = b) := by
    intro u
    cases baseVec m k u <;> cases b <;> cases b' <;> simp [ind]
  simp_rw [h, Finset.sum_sub_distrib, Fintype.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul,
    hd, ← Finset.mul_sum, baseVec_count hm]
  simp only [pairCount]

theorem pair_sum_count {k m : ℕ} (hm : m ≤ k) (f : Bool → Bool → ℝ) :
    ∑ u : Fin k, ∑ u' : Fin k, ind (u ≠ u') * f (baseVec m k u) (baseVec m k u') =
      ∑ b, ∑ b', f b b' * pairCount k m b b' := by
  have hexp : ∀ u u' : Fin k, ind (u ≠ u') * f (baseVec m k u) (baseVec m k u') =
      ∑ b, ∑ b', ind (u ≠ u') * ind (baseVec m k u = b) * ind (baseVec m k u' = b') * f b b' := by
    intro u u'
    generalize baseVec m k u = x
    generalize baseVec m k u' = y
    cases x <;> cases y <;> simp [ind]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => hexp u u']
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.sum_mul, pair_count_ind hm]
  ring

theorem side_pair {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t : ℝ) (f : Bool → Bool → ℝ)
    {i i' : Fin k} (hi : i ≠ i') :
    ∑ x : Bool × Perm (Fin k), sideW k t x * f (sideVec m x i) (sideVec m x i') =
      ∑ b, ∑ b', f b b' * pairLaw k m t b b' := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := by nlinarith
  have hN : (Fintype.card (Perm (Fin k)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hle : ∀ h : Bool, sideM m h ≤ k := by
    intro h
    cases h <;> simp [sideM] <;> omega
  have hπ : ∀ h : Bool, ∑ p : Perm (Fin k),
      f (baseVec (sideM m h) k (p i)) (baseVec (sideM m h) k (p i')) =
      (Fintype.card (Perm (Fin k)) : ℝ) *
        (∑ b, ∑ b', f b b' * pairCount k (sideM m h) b b') / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro h
    rw [eq_div_iff hK, ← pair_sum_count (hle h) f, mul_comm]
    exact perm_pair_sum _ f hi
  have hstep : ∀ h : Bool, ∑ p : Perm (Fin k), sideW k t (h, p) *
      f (sideVec m (h, p) i) (sideVec m (h, p) i') =
      mixW t h / (Fintype.card (Perm (Fin k)) : ℝ) * ∑ p : Perm (Fin k),
        f (baseVec (sideM m h) k (p i)) (baseVec (sideM m h) k (p i')) := by
    intro h
    rw [Finset.mul_sum]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun h _ => hstep h]
  simp only [hπ]
  simp only [Fintype.sum_bool, mixW, sideM, pairLaw]
  field_simp
  ring

theorem side_sign {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t : ℝ) {i i' : Fin k} (hi : i ≠ i')
    (s a a' : Bool) :
    ∑ x : Bool × Perm (Fin k), sideW k t x *
      ind (flipB s (sideVec m x i) = a ∧ flipB s (sideVec m x i') = a') =
        pairLaw k m t (flipB s a) (flipB s a') := by
  rw [side_pair hk hm t (fun u v => ind (flipB s u = a ∧ flipB s v = a')) hi]
  cases s <;> cases a <;> cases a' <;> simp [ind, flipB]

theorem sample_factor {k : ℕ} (t c : ℝ) (G H : Bool → Bool × Perm (Fin k) → ℝ) :
    ∑ ω : Sample k, sampleW k t c ω * (G ω.1.1 ω.2.1 * H ω.1.2 ω.2.2) =
      ∑ s : Bool × Bool, signW c s *
        ((∑ x, sideW k t x * G s.1 x) * (∑ y, sideW k t y * H s.2 y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [sampleW]
  ring

theorem four_point {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t c : ℝ) {i i' j j' : Fin k}
    (hi : i ≠ i') (hj : j ≠ j') (Φ : Bool → Bool → Bool → Bool → ℝ) :
    ∑ ω : Sample k, sampleW k t c ω *
      Φ (rowSign m ω i) (rowSign m ω i') (colSign m ω j) (colSign m ω j') =
      ∑ q : Bool × Bool × Bool × Bool, Φ q.1 q.2.1 q.2.2.1 q.2.2.2 *
        ∑ s : Bool × Bool, signW c s * (pairLaw k m t (flipB s.1 q.1) (flipB s.1 q.2.1) *
          pairLaw k m t (flipB s.2 q.2.2.1) (flipB s.2 q.2.2.2)) := by
  have hexp : ∀ α α' β β' : Bool, Φ α α' β β' =
      ∑ q : Bool × Bool × Bool × Bool, Φ q.1 q.2.1 q.2.2.1 q.2.2.2 *
        (ind (α = q.1 ∧ α' = q.2.1) * ind (β = q.2.2.1 ∧ β' = q.2.2.2)) := by
    intro α α' β β'
    cases α <;> cases α' <;> cases β <;> cases β' <;>
      simp [Fintype.sum_prod_type, ind]
  have h1 : ∀ ω : Sample k, sampleW k t c ω *
      Φ (rowSign m ω i) (rowSign m ω i') (colSign m ω j) (colSign m ω j') =
      ∑ q : Bool × Bool × Bool × Bool, Φ q.1 q.2.1 q.2.2.1 q.2.2.2 * (sampleW k t c ω *
        (ind (rowSign m ω i = q.1 ∧ rowSign m ω i' = q.2.1) *
          ind (colSign m ω j = q.2.2.1 ∧ colSign m ω j' = q.2.2.2))) := by
    intro ω
    rw [hexp (rowSign m ω i) (rowSign m ω i') (colSign m ω j) (colSign m ω j'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine (sample_factor t c
    (fun s x => ind (flipB s (sideVec m x i) = q.1 ∧ flipB s (sideVec m x i') = q.2.1))
    (fun s y => ind (flipB s (sideVec m y j) = q.2.2.1 ∧ flipB s (sideVec m y j') = q.2.2.2))).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  rw [side_sign hk hm t hi, side_sign hk hm t hj]

theorem quad_eq (p : Bool → Bool → ℝ) {ρ c d : ℝ} (h1 : p true false = (1 + ρ) / 4)
    (h2 : p false true = (1 + ρ) / 4)
    (h3 : p true true + p false false = 1 - 2 * ((1 + ρ) / 4))
    (h4 : p true true - p false false = d) (hc : c * d ^ 2 = ρ) (a a' b b' : Bool) :
    ∑ s : Bool × Bool, signW c s *
      (p (flipB s.1 a) (flipB s.1 a') * p (flipB s.2 b) (flipB s.2 b')) =
        quadVal ρ a a' b b' := by
  have hgen : ∑ s : Bool × Bool, signW c s *
      (p (flipB s.1 a) (flipB s.1 a') * p (flipB s.2 b) (flipB s.2 b')) =
      ((p a a' + p (!a) (!a')) * (p b b' + p (!b) (!b')) +
        c * ((p a a' - p (!a) (!a')) * (p b b' - p (!b) (!b')))) / 4 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, signW, flipB]
    norm_num
    ring
  have hP : ∀ x x' : Bool, p x x' + p (!x) (!x') = pbVal ρ x x' := by
    intro x x'
    cases x <;> cases x' <;> simp [pbVal, ind] <;> linarith
  have hD : ∀ x x' : Bool, p x x' - p (!x) (!x') = dsVal x x' * d := by
    intro x x'
    cases x <;> cases x' <;> simp [dsVal, ind, sgnB] <;> linarith
  rw [hgen, hP, hP, hD, hD, quadVal]
  linear_combination (dsVal a a' * dsVal b b' / 4) * hc

theorem pairCount_tf (k m : ℕ) : pairCount k m true false = m * ((k : ℝ) - m) := by
  simp [pairCount, boolCount, ind]

theorem pairCount_ft (k m : ℕ) : pairCount k m false true = ((k : ℝ) - m) * m := by
  simp [pairCount, boolCount, ind]

theorem pairCount_tt (k m : ℕ) : pairCount k m true true = m * m - m := by
  simp [pairCount, boolCount, ind]

theorem pairCount_ff (k m : ℕ) :
    pairCount k m false false = ((k : ℝ) - m) * ((k : ℝ) - m) - ((k : ℝ) - m) := by
  simp [pairCount, boolCount, ind]

theorem pair_relations {k m : ℕ} (hk : 2 ≤ k) {ρ t a V : ℝ} (ha : a = 2 * (m : ℝ) - k)
    (hV : V = (k : ℝ) - k * (k - 1) * ρ) (ht : 4 * (a + 1) * t = V - a ^ 2) :
    pairLaw k m t true false = (1 + ρ) / 4 ∧ pairLaw k m t false true = (1 + ρ) / 4 ∧
      pairLaw k m t true true + pairLaw k m t false false = 1 - 2 * ((1 + ρ) / 4) ∧
      pairLaw k m t true true - pairLaw k m t false false = (a + 2 * t) / k := by
  subst ha hV
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by intro h; linarith
  have hK1 : (k : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hK : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := mul_ne_zero hK0 hK1
  have e1 : pairLaw k m t true false = (1 + ρ) / 4 := by
    rw [pairLaw, div_eq_iff hK, pairCount_tf, pairCount_tf]
    push_cast
    linear_combination (-1 / 4) * ht
  have e2 : pairLaw k m t false true = (1 + ρ) / 4 := by
    rw [pairLaw, div_eq_iff hK, pairCount_ft, pairCount_ft]
    push_cast
    linear_combination (-1 / 4) * ht
  have e3 : pairLaw k m t true true + pairLaw k m t false false =
      1 - 2 * pairLaw k m t true false := by
    simp only [pairLaw, pairCount_tt, pairCount_ff, pairCount_tf]
    push_cast
    field_simp
    ring
  have e4 : pairLaw k m t true true - pairLaw k m t false false =
      (2 * (m : ℝ) - k + 2 * t) / k := by
    simp only [pairLaw, pairCount_tt, pairCount_ff]
    push_cast
    field_simp
    ring
  exact ⟨e1, e2, by rw [e3, e1], e4⟩

theorem exists_count {k : ℕ} (hk : 2 ≤ k) {V : ℝ} (hV1 : 5 / 3 ≤ V) (hVk : V < k) :
    ∃ m : ℕ, m + 1 ≤ k ∧ (k : ℝ) ≤ 2 * m ∧ (2 * (m : ℝ) - k) ^ 2 ≤ V ∧
      V < (2 * (m : ℝ) - k + 2) ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨m0, hm0a, hm0b⟩ : ∃ m0 : ℕ, k ≤ 2 * m0 ∧ 2 * m0 ≤ k + 1 :=
    ⟨(k + 1) / 2, by omega, by omega⟩
  have hm0a' : (k : ℝ) ≤ 2 * m0 := by exact_mod_cast hm0a
  have hm0b' : 2 * (m0 : ℝ) ≤ k + 1 := by exact_mod_cast hm0b
  have hex : ∃ n : ℕ, V < (2 * ((m0 + n : ℕ) : ℝ) - k + 2) ^ 2 := by
    refine ⟨k, ?_⟩
    have hX : 2 * (k : ℝ) + 2 ≤ 2 * ((m0 + k : ℕ) : ℝ) - k + 2 := by push_cast; linarith
    have hsq := mul_self_le_mul_self (by linarith) hX
    nlinarith
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, V < (2 * ((m0 + n : ℕ) : ℝ) - k + 2) ^ 2 ∧
      ∀ n' < n, ¬ V < (2 * ((m0 + n' : ℕ) : ℝ) - k + 2) ^ 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hlow : (2 * ((m0 + n : ℕ) : ℝ) - k) ^ 2 ≤ V := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      push_cast
      nlinarith
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h' := not_lt.mp (hmin n' (by omega))
      push_cast at h' ⊢
      nlinarith
  have hge : (k : ℝ) ≤ 2 * ((m0 + n : ℕ) : ℝ) := by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    linarith
  refine ⟨m0 + n, ?_, hge, hlow, hn⟩
  by_contra hc
  have hc' : (k : ℝ) ≤ ((m0 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ m0 + n)
  nlinarith

theorem cellOf_comm (a b : Bool) : cellOf a b = cellOf b a := by
  cases a <;> cases b <;> rfl

theorem cellOf_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (a b : Bool) :
    0 < erasure ((1 - ρ) / 2) (cellOf a b) := by
  cases a <;> cases b <;> simp [cellOf, erasure] <;> linarith

theorem line_point (α b1 b2 b3 b4 x y : Bool) :
    ind (cellOf α b1 = (x, y) ∧ cellOf α b2 = (x, y)) -
      2 * ind (cellOf α b1 = (x, y) ∧ (cellOf α b2).1 = x ∧ (cellOf α b3).2 = y) +
      ind ((cellOf α b1).1 = x ∧ (cellOf α b2).1 = x ∧ (cellOf α b3).2 = y ∧
        (cellOf α b4).2 = y) =
    ind (α = false ∧ x = false) * (ind (b1 = !y ∧ b2 = !y) - 2 * ind (b1 = !y ∧ b3 = !y) +
      ind (b3 = !y ∧ b4 = !y)) := by
  cases α <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases x <;> cases y <;>
    norm_num [cellOf, ind]

theorem line_point' (α b1 b2 b3 b4 x y : Bool) :
    ind (cellOf α b1 = (x, y) ∧ cellOf α b2 = (x, y)) -
      2 * ind (cellOf α b1 = (x, y) ∧ (cellOf α b2).1 = x ∧ (cellOf α b3).2 = y) +
      ind ((cellOf α b1).1 = x ∧ (cellOf α b2).1 = x ∧ (cellOf α b3).2 = y ∧
        (cellOf α b4).2 = y) =
    (ind (b1 = !y ∧ b2 = !y) - 2 * ind (b1 = !y ∧ b3 = !y) + ind (b3 = !y ∧ b4 = !y)) *
      ind (α = false ∧ x = false) := by
  rw [line_point, mul_comm]

theorem side_line_zero {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t : ℝ) (s β : Bool)
    {a b c d : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hcd : c ≠ d) :
    ∑ x : Bool × Perm (Fin k), sideW k t x *
      (ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x b) = β) -
        2 * ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x c) = β) +
        ind (flipB s (sideVec m x c) = β ∧ flipB s (sideVec m x d) = β)) = 0 := by
  have e1 := side_pair hk hm t (fun u v => ind (flipB s u = β ∧ flipB s v = β)) hab
  have e2 := side_pair hk hm t (fun u v => ind (flipB s u = β ∧ flipB s v = β)) hac
  have e3 := side_pair hk hm t (fun u v => ind (flipB s u = β ∧ flipB s v = β)) hcd
  have h : ∀ x : Bool × Perm (Fin k), sideW k t x *
      (ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x b) = β) -
        2 * ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x c) = β) +
        ind (flipB s (sideVec m x c) = β ∧ flipB s (sideVec m x d) = β)) =
      sideW k t x * ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x b) = β) -
        2 * (sideW k t x * ind (flipB s (sideVec m x a) = β ∧ flipB s (sideVec m x c) = β)) +
        sideW k t x * ind (flipB s (sideVec m x c) = β ∧ flipB s (sideVec m x d) = β) :=
    fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [e1, e2, e3]
  ring

theorem sideW_sum {k : ℕ} (t : ℝ) : ∑ x : Bool × Perm (Fin k), sideW k t x = 1 := by
  have hN : (Fintype.card (Perm (Fin k)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∀ x : ℝ, (Fintype.card (Perm (Fin k)) : ℝ) * (x / Fintype.card (Perm (Fin k))) = x :=
    fun x => by field_simp
  rw [Fintype.sum_prod_type]
  simp only [sideW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_bool, mixW, e]
  ring

theorem sample_isLaw {k : ℕ} {t c : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    IsLaw (sampleW k t c) := by
  have hN : (0 : ℝ) < Fintype.card (Perm (Fin k)) := by exact_mod_cast Fintype.card_pos
  have hside : ∀ x : Bool × Perm (Fin k), 0 ≤ sideW k t x := by
    rintro ⟨_ | _, _⟩
    · exact div_nonneg (by simp [mixW]; linarith) hN.le
    · exact div_nonneg (by simp [mixW]; linarith) hN.le
  have hsign : ∀ s : Bool × Bool, 0 ≤ signW c s := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [signW] <;> linarith
  refine ⟨fun ω => mul_nonneg (mul_nonneg (hsign _) (hside _)) (hside _), ?_⟩
  have h := sample_factor (k := k) t c (fun _ _ => 1) (fun _ _ => 1)
  simp only [mul_one, sideW_sum] at h
  rw [h]
  simp [Fintype.sum_prod_type, signW]
  ring

theorem row_core {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t c : ℝ) (i : Fin k) (x y : Bool)
    {a b e d : Fin k} (hab : a ≠ b) (hae : a ≠ e) (hed : e ≠ d) :
    (∑ ω : Sample k, sampleW k t c ω *
        ind (sampleGrid m ω i a = (x, y) ∧ sampleGrid m ω i b = (x, y))) -
      2 * (∑ ω : Sample k, sampleW k t c ω * ind (sampleGrid m ω i a = (x, y) ∧
        (sampleGrid m ω i b).1 = x ∧ (sampleGrid m ω i e).2 = y)) +
      (∑ ω : Sample k, sampleW k t c ω * ind ((sampleGrid m ω i a).1 = x ∧
        (sampleGrid m ω i b).1 = x ∧ (sampleGrid m ω i e).2 = y ∧
          (sampleGrid m ω i d).2 = y)) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ ω : Sample k, sampleW k t c ω *
        ind (sampleGrid m ω i a = (x, y) ∧ sampleGrid m ω i b = (x, y)) -
      2 * (sampleW k t c ω * ind (sampleGrid m ω i a = (x, y) ∧
        (sampleGrid m ω i b).1 = x ∧ (sampleGrid m ω i e).2 = y)) +
      sampleW k t c ω * ind ((sampleGrid m ω i a).1 = x ∧
        (sampleGrid m ω i b).1 = x ∧ (sampleGrid m ω i e).2 = y ∧
          (sampleGrid m ω i d).2 = y) =
      sampleW k t c ω * (ind (rowSign m ω i = false ∧ x = false) *
        (ind (colSign m ω a = !y ∧ colSign m ω b = !y) -
          2 * ind (colSign m ω a = !y ∧ colSign m ω e = !y) +
          ind (colSign m ω e = !y ∧ colSign m ω d = !y))) := by
    intro ω
    simp only [sampleGrid]
    rw [← line_point]
    ring
  rw [Finset.sum_congr rfl fun ω _ => hpt ω]
  refine (sample_factor t c (fun s u => ind (flipB s (sideVec m u i) = false ∧ x = false))
    (fun s v => ind (flipB s (sideVec m v a) = !y ∧ flipB s (sideVec m v b) = !y) -
      2 * ind (flipB s (sideVec m v a) = !y ∧ flipB s (sideVec m v e) = !y) +
      ind (flipB s (sideVec m v e) = !y ∧ flipB s (sideVec m v d) = !y))).trans ?_
  simp only [side_line_zero hk hm t _ _ hab hae hed, mul_zero, Finset.sum_const_zero]

theorem col_core {k m : ℕ} (hk : 2 ≤ k) (hm : m + 1 ≤ k) (t c : ℝ) (j : Fin k) (x y : Bool)
    {a b e d : Fin k} (hab : a ≠ b) (hae : a ≠ e) (hed : e ≠ d) :
    (∑ ω : Sample k, sampleW k t c ω *
        ind (sampleGrid m ω a j = (x, y) ∧ sampleGrid m ω b j = (x, y))) -
      2 * (∑ ω : Sample k, sampleW k t c ω * ind (sampleGrid m ω a j = (x, y) ∧
        (sampleGrid m ω b j).1 = x ∧ (sampleGrid m ω e j).2 = y)) +
      (∑ ω : Sample k, sampleW k t c ω * ind ((sampleGrid m ω a j).1 = x ∧
        (sampleGrid m ω b j).1 = x ∧ (sampleGrid m ω e j).2 = y ∧
          (sampleGrid m ω d j).2 = y)) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ ω : Sample k, sampleW k t c ω *
        ind (sampleGrid m ω a j = (x, y) ∧ sampleGrid m ω b j = (x, y)) -
      2 * (sampleW k t c ω * ind (sampleGrid m ω a j = (x, y) ∧
        (sampleGrid m ω b j).1 = x ∧ (sampleGrid m ω e j).2 = y)) +
      sampleW k t c ω * ind ((sampleGrid m ω a j).1 = x ∧
        (sampleGrid m ω b j).1 = x ∧ (sampleGrid m ω e j).2 = y ∧
          (sampleGrid m ω d j).2 = y) =
      sampleW k t c ω * ((ind (rowSign m ω a = !y ∧ rowSign m ω b = !y) -
          2 * ind (rowSign m ω a = !y ∧ rowSign m ω e = !y) +
          ind (rowSign m ω e = !y ∧ rowSign m ω d = !y)) *
        ind (colSign m ω j = false ∧ x = false)) := by
    intro ω
    simp only [sampleGrid]
    rw [cellOf_comm (rowSign m ω a), cellOf_comm (rowSign m ω b), cellOf_comm (rowSign m ω e),
      cellOf_comm (rowSign m ω d), ← line_point']
    ring
  rw [Finset.sum_congr rfl fun ω _ => hpt ω]
  refine (sample_factor t c
    (fun s u => ind (flipB s (sideVec m u a) = !y ∧ flipB s (sideVec m u b) = !y) -
      2 * ind (flipB s (sideVec m u a) = !y ∧ flipB s (sideVec m u e) = !y) +
      ind (flipB s (sideVec m u e) = !y ∧ flipB s (sideVec m u d) = !y))
    (fun s v => ind (flipB s (sideVec m v j) = false ∧ x = false))).trans ?_
  simp only [side_line_zero hk hm t _ _ hab hae hed, zero_mul, Finset.sum_const_zero, mul_zero]

theorem marg_val (ρ : ℝ) (z : Bool × Bool) :
    ∑ q : Bool × Bool × Bool × Bool, ind (cellOf q.1 q.2.2.1 = z) *
      quadVal ρ q.1 q.2.1 q.2.2.1 q.2.2.2 = erasure ((1 - ρ) / 2) z := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases z with ⟨_ | _, _ | _⟩ <;>
    norm_num [cellOf, ind, quadVal, pbVal, dsVal, sgnB, erasure] <;> ring

theorem pair_val (ρ : ℝ) (z z' : Bool × Bool) :
    ∑ q : Bool × Bool × Bool × Bool, ind (cellOf q.1 q.2.2.1 = z ∧ cellOf q.2.1 q.2.2.2 = z') *
      quadVal ρ q.1 q.2.1 q.2.2.1 q.2.2.2 = erasure ((1 - ρ) / 2) z * erasure ((1 - ρ) / 2) z' := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases z with ⟨_ | _, _ | _⟩ <;> rcases z' with ⟨_ | _, _ | _⟩ <;>
    norm_num [cellOf, ind, quadVal, pbVal, dsVal, sgnB, erasure] <;> ring

theorem prop_no_test_order {k : ℕ} (hk : 2 ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / (3 * k)) :
    LinearTestsFeasible (erasure ((1 - ρ) / 2)) k ∧ 0 < T (erasure ((1 - ρ) / 2)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : 3 * (k : ℝ) * ρ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * k)).mp h1
    linarith
  have hρ1 : ρ < 1 := by nlinarith
  refine ⟨?_, lt_of_le_of_ne (T_nonneg _)
    (Ne.symm (erasure_T_ne (by linarith) (by linarith)))⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (k : ℝ) - k * (k - 1) * ρ := ⟨_, rfl⟩
  have hV1 : 5 / 3 ≤ V := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 1) (by linarith : (0 : ℝ) ≤ 1 - 3 * k * ρ)]
  have hVk : V < k := by
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < k) (by linarith : (0 : ℝ) < k - 1)) h0]
  obtain ⟨m, hm, ha0, haV, hVb⟩ := exists_count hk hV1 hVk
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (m : ℝ) - k := ⟨_, rfl⟩
  rw [← ha] at haV hVb
  have ha0' : 0 ≤ a := by rw [ha]; linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (V - a ^ 2) / (4 * (a + 1)) := ⟨_, rfl⟩
  have ha1' : a + 1 ≠ 0 := by intro h; linarith
  have ht : 4 * (a + 1) * t = V - a ^ 2 := by
    rw [htdef]
    field_simp
  have t0 : 0 ≤ t := by rw [htdef]; exact div_nonneg (by linarith) (by linarith)
  have t1 : t ≤ 1 := by nlinarith
  have hE : (a + 2 * t) * (2 * a + 2) = V + a * (a + 2) := by linear_combination ht
  have hid : 6 * (V + a * (a + 2)) ^ 2 - (2 * a + 2) ^ 2 * (3 * V - 1) =
      6 * (V - 1) ^ 2 - 6 + 6 * (a * (a + 2)) ^ 2 + 4 * (a + 1) ^ 2 := by ring
  have hv : 4 / 9 ≤ (V - 1) ^ 2 := by nlinarith
  have ha1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  have key : (2 * a + 2) ^ 2 * (3 * V - 1) ≤ 6 * (V + a * (a + 2)) ^ 2 := by
    nlinarith [sq_nonneg (a * (a + 2))]
  have hpos : 0 < (2 * a + 2) ^ 2 := by positivity
  have hE2 : 3 * V - 1 ≤ 6 * (a + 2 * t) ^ 2 := by
    have h6 : (2 * a + 2) ^ 2 * (6 * (a + 2 * t) ^ 2) = 6 * (V + a * (a + 2)) ^ 2 := by
      rw [← hE]
      ring
    have h7 : (2 * a + 2) ^ 2 * (3 * V - 1) ≤ (2 * a + 2) ^ 2 * (6 * (a + 2 * t) ^ 2) := by
      rw [h6]
      exact key
    exact le_of_mul_le_mul_left h7 hpos
  have hcmp : (k : ℝ) ^ 2 * ρ ≤ (3 * V - 1) / 6 := by
    have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * k - 1)
      (by linarith : (0 : ℝ) ≤ 1 - 3 * k * ρ)
    nlinarith
  have hEpos : 0 < a + 2 * t := by
    have hsq : 0 < (a + 2 * t) ^ 2 := by linarith
    rcases (by linarith : 0 ≤ a + 2 * t).lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      norm_num at hsq
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (k : ℝ) ^ 2 * ρ / (a + 2 * t) ^ 2 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hcdef]; positivity
  have c1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    linarith
  have hK0 : (k : ℝ) ≠ 0 := by intro h; linarith
  have hE0 : a + 2 * t ≠ 0 := hEpos.ne'
  have hcd : c * ((a + 2 * t) / k) ^ 2 = ρ := by
    rw [hcdef]
    field_simp
  obtain ⟨e1, e2, e3, e4⟩ := pair_relations hk (m := m) ha hV ht
  have hq := quad_eq (pairLaw k m t) e1 e2 e3 e4 hcd
  have hμ : IsLaw (sampleW k t c) := sample_isLaw t0 t1 c0 c1
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  refine ⟨law (sampleW k t c) (sampleGrid m), isLaw_law hμ _, fun g hg => ?_,
    fun i j z => ?_, fun i j i' j' z z' hi hj => ?_, fun i => ?_, fun j => ?_⟩
  · rw [law_eq_sum_pos hμ.1] at hg
    obtain ⟨ω, hω, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg.ne'
    have hω' : ω ∈ univ.filter (fun ω => sampleGrid m ω = g ∧ 0 < sampleW k t c ω) := by
      convert hω
    obtain ⟨rfl, -⟩ := (Finset.mem_filter.mp hω').2
    exact fun i j => cellOf_pos h0 hρ1 _ _
  · obtain ⟨i', hi'⟩ := exists_ne i
    obtain ⟨j', hj'⟩ := exists_ne j
    rw [prob_law hμ, prob_eq_ind]
    refine (four_point hk hm t c hi'.symm hj'.symm (fun u _ v _ => ind (cellOf u v = z))).trans ?_
    simp only [hq]
    exact marg_val ρ z
  · rw [prob_law hμ, prob_eq_ind]
    refine (four_point hk hm t c hi hj
      (fun u u' v v' => ind (cellOf u v = z ∧ cellOf u' v' = z'))).trans ?_
    simp only [hq]
    exact pair_val ρ z z'
  · intro x y a b e d hab hae _ _ _ hed
    simp only [prob_law hμ, prob_eq_ind]
    exact row_core hk hm t c i x y hab hae hed
  · intro x y a b e d hab hae _ _ _ hed
    simp only [prob_law hμ, prob_eq_ind]
    exact col_core hk hm t c j x y hab hae hed

theorem cor_no_test_order :
    (∀ k : ℕ, 2 ≤ k → ∃ P : Table Bool Bool, IsLaw P ∧ 0 < T P ∧
      ∀ j : ℕ, j ≤ k → LinearTestsFeasible P j) ∧
    ¬ ∃ N : ℕ → ℕ, ∀ P : Table Bool Bool, IsLaw P → 0 < T P →
      ∃ j : ℕ, j ≤ N (cellCount P) ∧ ¬ LinearTestsFeasible P j := by
  have h1 : ∀ k : ℕ, 2 ≤ k → ∃ P : Table Bool Bool, IsLaw P ∧ 0 < T P ∧
      ∀ j : ℕ, j ≤ k → LinearTestsFeasible P j := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : (0 : ℝ) < 1 / (3 * k) := by positivity
    have hle : 1 / (3 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    obtain ⟨hf, hT⟩ := prop_no_test_order hk h0 le_rfl
    exact ⟨_, isLaw_erasure (by linarith) (by linarith), hT,
      fun j hj => cor_linear_tests_restrict hj hf⟩
  refine ⟨h1, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨P, hP, hT, hfeas⟩ := h1 (N 4 + 2) (by omega)
  obtain ⟨j, hj, hnot⟩ := hN P hP hT
  have hc : cellCount P = 4 := rfl
  rw [hc] at hj
  exact hnot (hfeas j (by omega))

end P0064Covering
