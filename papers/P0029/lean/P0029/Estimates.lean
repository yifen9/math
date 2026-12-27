module

public import B0029
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace P0029

open B0029.ResidueColoring

theorem sqrt_four_mul (m : ℕ) : Nat.sqrt (4 * m) = ⌊2 * √(m : ℝ)⌋₊ := by
  have h : √((4 * m : ℕ) : ℝ) = 2 * √(m : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h, Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem exists_rounding {d : ℕ} (two : 2 ≤ d) (r : ℕ) :
    ∃ k m : ℕ, 2 * k + 2 ≤ d ∧ m * (d * (k + 2)) ≤ d + (d + 1) * r ∧
      d * r ≤ d * (k * m) + 5 * r + 2 * d := by
  obtain ⟨k, m, h | ⟨rfl, rfl, h⟩⟩ := exists_params two r
  · exact ⟨k, m, h⟩
  · exact ⟨0, 0, by omega, by simp, by simpa using h⟩

theorem exists_params_sharp {d : ℕ} (two : 2 ≤ d) (r : ℕ) :
    ∃ k m : ℕ, 2 * k + 2 ≤ d ∧ m * (d * (k + 2)) ≤ d + (d + 1) * r ∧
      2 * d * (r - k * m) ≤ 10 * r + 3 * d := by
  have pos : 0 < d := by omega
  obtain ⟨c, b, hr, hb⟩ : ∃ c b, d * c + b = r ∧ b < d :=
    ⟨r / d, r % d, Nat.div_add_mod r d, Nat.mod_lt r pos⟩
  obtain ⟨e, he, low, high⟩ : ∃ e, e ≤ 1 ∧ e * d ≤ 2 * b ∧ 2 * b < d + e * d := by
    by_cases h : d ≤ 2 * b
    · exact ⟨1, le_rfl, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * c + 1 + e := ⟨_, rfl⟩
  have md : m * d = 2 * (d * c) + d + e * d := by rw [hm]; ring
  have big : 2 * r < m * d := by omega
  have mp : 0 < m := by omega
  have cover : d * c ≤ r := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = (r + 1 + c) / m := ⟨_, rfl⟩
  have fill : t * m ≤ r + 1 + c := by rw [ht]; exact Nat.div_mul_le_self ..
  have poor : r + 1 + c < (t + 1) * m := by
    rw [ht]
    exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have cap : 2 * t ≤ d + 2 := by
    apply Nat.le_of_mul_le_mul_right _ mp
    nlinarith
  by_cases low2 : t < 2
  · refine ⟨0, 0, by omega, by simp, ?_⟩
    rw [Nat.mul_zero, Nat.sub_zero]
    have two_m : (t + 1) * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
    have hle : r ≤ 3 * c + 2 * e := by omega
    have := Nat.mul_le_mul_left (2 * d) hle
    nlinarith [Nat.zero_le (d * c)]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    refine ⟨k, m, by omega, ?_, ?_⟩
    · have fit := Nat.mul_le_mul_left d fill
      nlinarith
    · have left : r + c + 2 ≤ k * m + 3 * m := by
        rw [show k + 2 + 1 = k + 3 by omega, Nat.add_mul] at poor
        omega
      have w : r - k * m ≤ 5 * c + 1 + 3 * e := by omega
      have := Nat.mul_le_mul_left (2 * d) w
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> nlinarith

noncomputable def twoBound (G : ExtraSchedule) (d m : ℕ) : ℕ :=
  sInf {t | ∃ a, 0 < a ∧
    t = max (d + G.extra a * m) (d - 1 + (m * (a + 2 * G.extra a - (d - 1)) + 1) / 2)}

theorem need_iff_max (G : ExtraSchedule) (d m q a : ℕ) :
    (q ≤ d + G.extra a * m ∨
        ∃ v, d - 1 + v ≤ a + 2 * G.extra a ∧ 2 * q ≤ v * m + 2 * (d - 1) + 1) ↔
      q ≤ max (d + G.extra a * m) (d - 1 + (m * (a + 2 * G.extra a - (d - 1)) + 1) / 2) := by
  rw [le_max_iff]
  constructor
  · rintro (h | ⟨v, hv, hq⟩)
    · exact .inl h
    · right
      have := Nat.mul_le_mul_right m (show v ≤ a + 2 * G.extra a - (d - 1) by omega)
      rw [Nat.mul_comm (a + 2 * G.extra a - (d - 1)) m] at this
      omega
  · rintro (h | h)
    · exact .inl h
    · by_cases fit : d - 1 ≤ a + 2 * G.extra a
      · right
        refine ⟨a + 2 * G.extra a - (d - 1), by omega, ?_⟩
        rw [Nat.mul_comm _ m]
        omega
      · left
        rw [show a + 2 * G.extra a - (d - 1) = 0 by omega, Nat.mul_zero] at h
        omega

theorem need_iff_le_twoBound (G : ExtraSchedule) (d m q : ℕ) :
    (∀ a, 0 < a → q ≤ d + G.extra a * m ∨
        ∃ v, d - 1 + v ≤ a + 2 * G.extra a ∧ 2 * q ≤ v * m + 2 * (d - 1) + 1) ↔
      q ≤ twoBound G d m := by
  constructor
  · intro h
    refine le_csInf ⟨_, 1, Nat.one_pos, rfl⟩ ?_
    rintro t ⟨a, ha, rfl⟩
    exact (need_iff_max G d m q a).mp (h a ha)
  · intro h a ha
    exact (need_iff_max G d m q a).mpr (h.trans (Nat.sInf_le ⟨a, ha, rfl⟩))

theorem le_card_interval_twoBound {G : ExtraSchedule} {n d m : ℕ} (P : Coloring G n d m)
    (large : 2 ≤ m) {X A : Finset ℕ} (h : P.Assigned X A) :
    twoBound G d m ≤ (P.interval X A).2.card :=
  P.le_card_interval_snd large h ((need_iff_le_twoBound G d m _).mpr le_rfl)

theorem hasPartition_twoBound {G : ExtraSchedule} {n d m : ℕ} (P : Coloring G n d m)
    (large : 2 ≤ m) : B0029.HasPartition n d (twoBound G d m) :=
  P.hasPartition fun _ _ h => le_card_interval_twoBound P large h

theorem baseExtra_schedule_iff {d p : ℕ} (pos : 1 ≤ d) :
    (∃ G : ExtraSchedule, G.modulus = p ∧ G.extra = baseExtra d) ↔ (d + 2) ^ 2 / 2 - 1 ≤ p := by
  constructor
  · rintro ⟨G, hm, he⟩
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' d
    · have h := G.extra_bound (a := 2 * i + 1) (by rw [he]; unfold baseExtra; omega)
      rw [he, hm] at h
      unfold baseExtra at h
      rw [show (2 * i + 1) / 2 = i by omega, show 2 * i - i = i by omega] at h
      have e1 : (2 * i + 2) ^ 2 = 2 * (2 * (i * i) + 4 * i + 2) := by ring
      have e2 : (2 * i + 1) * i = 2 * (i * i) + i := by ring
      rw [e1]
      omega
    · have h := G.extra_bound (a := 2 * i + 1) (by rw [he]; unfold baseExtra; omega)
      rw [he, hm] at h
      unfold baseExtra at h
      rw [show (2 * i + 1) / 2 = i by omega, show 2 * i + 1 - i = i + 1 by omega] at h
      have e1 : (2 * i + 1 + 2) ^ 2 = 2 * (2 * (i * i) + 6 * i + 4) + 1 := by ring
      have e2 : (2 * i + 1) * (i + 1) = 2 * (i * i) + 3 * i + 1 := by ring
      rw [e1]
      omega
  · intro h
    obtain ⟨N, hN⟩ : ∃ N, (d + 2) ^ 2 = N := ⟨_, rfl⟩
    rw [hN] at h
    have hp : N ≤ 2 * (p + 1) + 1 := by omega
    have nine : 9 ≤ N := by rw [← hN]; nlinarith
    refine ⟨⟨p, baseExtra d, by omega, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · intros
      unfold baseExtra
      omega
    · intros
      unfold baseExtra
      omega
    · intro a ha
      have le : a + 2 * baseExtra d a + 3 ≤ 2 * d + 4 := by
        unfold baseExtra at ha ⊢
        omega
      nlinarith [Nat.mul_le_mul le le, sq_nonneg ((a : ℤ) + 1 - 2 * (baseExtra d a + 1))]
    · intro a b lt hb tie
      have twice : a + 2 * baseExtra d a = 2 * d := by
        unfold baseExtra at hb tie ⊢
        omega
      have sq : (a + 2 * baseExtra d a + 4) * (a + 2 * baseExtra d a + 4) =
          (2 * d + 4) * (2 * d + 4) := by rw [twice]
      nlinarith [sq_nonneg ((a : ℤ) - 2 * (baseExtra d a + 2))]

theorem linearQ_baseModulus (d : ℕ) :
    linearQ (baseModulus d - 1) d = (baseModulus d - 1) / (d + 3) + (d - 1) / 2 := by
  have p : 0 < baseModulus d := by have := baseModulus_ge d; omega
  have zero : (baseModulus d - 1) / baseModulus d = 0 := Nat.div_eq_of_lt (by omega)
  have quot : (baseModulus d - 1) / (d + 3) = d / 2 := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' d
    · have e : baseModulus (2 * i) - 1 = i + (2 * i + 3) * i := by
        unfold baseModulus
        have : (2 * i + 1) * (2 * i + 3) = 2 * (i + (2 * i + 3) * i) + 3 := by ring
        omega
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    · have e : baseModulus (2 * i + 1) - 1 = (2 * i + 3) + (2 * i + 1 + 3) * i := by
        unfold baseModulus
        have : (2 * i + 1 + 1) * (2 * i + 1 + 3) = 2 * ((2 * i + 3) + (2 * i + 1 + 3) * i) + 2 := by
          ring
        omega
      rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      omega
  unfold linearQ
  rw [zero, quot]
  omega

theorem scaledExtra_parts {d k a : ℕ} (h : 0 < scaledExtra d k a) :
    ∃ e i, scaledExtra d k a = e ∧ e + i = k ∧ a + 1 ≤ d + 2 * i + 2 :=
  ⟨_, (a - d) / 2, rfl, by unfold scaledExtra at *; omega, by omega⟩

theorem scaledExtra_parts_of_eq {d k a b : ℕ} (lt : a < b) (hb : 0 < scaledExtra d k b)
    (tie : scaledExtra d k b = scaledExtra d k a) :
    ∃ e i, scaledExtra d k a = e ∧ e + i = k ∧ a ≤ d + 2 * i :=
  ⟨_, (a - d) / 2, rfl, by unfold scaledExtra at *; omega, by unfold scaledExtra at *; omega⟩

theorem scaled_schedule_pred {d k : ℕ} (size : 2 * k + 2 ≤ d) :
    ∃ G : ExtraSchedule, G.modulus = d * (k + 2) - 1 ∧ G.extra = scaledExtra d k := by
  have two : 2 ≤ d * (k + 2) := by nlinarith [Nat.zero_le (d * k)]
  refine ⟨⟨d * (k + 2) - 1, scaledExtra d k, by omega, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intros
    unfold scaledExtra
    omega
  · intros
    unfold scaledExtra
    omega
  · intro a ha
    obtain ⟨e, i, he, hk, up⟩ := scaledExtra_parts ha
    rw [he]
    subst hk
    have : a + e + a * e + 1 ≤ d * (e + i + 2) := by
      nlinarith [Nat.mul_le_mul_right (e + 1) up, Nat.mul_le_mul_left (i + 1) size,
        Nat.zero_le (i * i)]
    omega
  · intro a b lt hb tie
    obtain ⟨e, i, he, hk, up⟩ := scaledExtra_parts_of_eq lt hb tie
    rw [he]
    subst hk
    have : a * (e + 2) ≤ d * (e + i + 2) := by
      nlinarith [Nat.mul_le_mul_right (e + 2) up, Nat.mul_le_mul_left i size, Nat.le_mul_self i]
    omega

theorem scaled_schedule_odd {d k : ℕ} (size : 2 * k + 1 ≤ d) :
    ∃ G : ExtraSchedule, G.modulus = d * (k + 2) ∧ G.extra = scaledExtra d k := by
  refine ⟨⟨d * (k + 2), scaledExtra d k, Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_, ?_⟩,
    rfl, rfl⟩
  · intros
    unfold scaledExtra
    omega
  · intros
    unfold scaledExtra
    omega
  · intro a ha
    obtain ⟨e, i, he, hk, up⟩ := scaledExtra_parts ha
    rw [he]
    subst hk
    nlinarith [Nat.mul_le_mul_right (e + 1) up, Nat.mul_le_mul_left (i + 1) size,
      Nat.zero_le (i * i)]
  · intro a b lt hb tie
    obtain ⟨e, i, he, hk, up⟩ := scaledExtra_parts_of_eq lt hb tie
    rw [he]
    subst hk
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · nlinarith [Nat.mul_le_mul_right (e + 2) up]
    · nlinarith [Nat.mul_le_mul_right (e + 2) up, Nat.mul_le_mul_left i size,
        sq_nonneg ((i : ℤ) - 1)]

end P0029
