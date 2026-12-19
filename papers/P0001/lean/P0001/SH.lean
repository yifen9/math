import P0001.Statements

namespace P0001.SH
open B0013 B0013.Statements P0001.Statements Finset

def envelope (h : ℕ → ℕ) (e x : ℕ) : ℕ :=
  ((range (x + 1)).filter (· ^ e ≤ x)).sup h

theorem envelope_mono (h : ℕ → ℕ) (e : ℕ) : Monotone (envelope h e) := by
  intro x y hxy
  apply Finset.sup_mono
  intro k hk
  simp only [mem_filter, mem_range] at hk ⊢
  exact ⟨by omega, le_trans hk.2 hxy⟩

theorem le_envelope (h : ℕ → ℕ) {e : ℕ} (he : 1 ≤ e) (k : ℕ) : h k ≤ envelope h e (k ^ e) := by
  apply Finset.le_sup (f := h)
  simp only [mem_filter, mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_self_pow (by omega) k), le_rfl⟩

theorem envelope_power {r e : ℕ} {h : ℕ → ℕ} (hr : 0 < r) (o : PowerBound r h (· ^ e)) :
    PowerBound r (envelope h e) id := by
  obtain ⟨B, K, hK⟩ := o
  obtain ⟨H, hH⟩ : ∃ H, ∀ k < K, h k ≤ H :=
    ⟨∑ j ∈ range K, h j, fun k hk =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hk)⟩
  refine ⟨B + H ^ r, 1, fun x hx => ?_⟩
  show _ ≤ _ * x ^ (r - 1)
  unfold envelope
  apply Finset.sup_induction (p := fun v => v ^ r ≤ (B + H ^ r) * x ^ (r - 1))
  · show 0 ^ r ≤ _
    rw [Nat.zero_pow hr]
    exact Nat.zero_le _
  · intro a ha b hb
    rcases le_total a b with hab | hab
    · rw [sup_eq_right.2 hab]
      exact hb
    · rw [sup_eq_left.2 hab]
      exact ha
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    by_cases hkK : K ≤ k
    · calc h k ^ r ≤ B * (k ^ e) ^ (r - 1) := hK k hkK
        _ ≤ B * x ^ (r - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.2 _)
        _ ≤ (B + H ^ r) * x ^ (r - 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · calc h k ^ r ≤ H ^ r := Nat.pow_le_pow_left (hH k (by omega)) _
        _ ≤ H ^ r * x ^ (r - 1) := Nat.le_mul_of_pos_right _ (pow_pos hx _)
        _ ≤ (B + H ^ r) * x ^ (r - 1) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem power_scale {r : ℕ} {g : ℕ → ℕ} (o : PowerBound r g id) (A : ℕ) :
    PowerBound r (fun n => g (A * n)) id := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · refine ⟨g 0 ^ r, 1, fun n hn => ?_⟩
    show g (0 * n) ^ r ≤ g 0 ^ r * n ^ (r - 1)
    rw [Nat.zero_mul]
    exact Nat.le_mul_of_pos_right _ (pow_pos hn _)
  obtain ⟨B, K, hK⟩ := o
  refine ⟨B * A ^ (r - 1), K, fun n hn => ?_⟩
  calc g (A * n) ^ r ≤ B * (A * n) ^ (r - 1) :=
        hK (A * n) (le_trans hn (Nat.le_mul_of_pos_left n hA))
    _ = B * A ^ (r - 1) * n ^ (r - 1) := by rw [Nat.mul_pow, Nat.mul_assoc]

theorem count_word (p : Instance) : decodedCount (instanceWord p) = existential p := by
  have ex : ∃ q, instanceWord q = instanceWord p := ⟨p, rfl⟩
  unfold decodedCount
  rw [dite_eq_left ex]
  congr 1
  exact Bits.encode_injective (α := Raw.Packet) (by
    rw [Raw.encode_eq, Raw.encode_eq]
    exact ex.choose_spec)

theorem accepts_word {d : ℕ} {p : Instance} (hp : Legal d p) :
    Accepts d (instanceWord p) ↔ GameTrue p := by
  refine ⟨fun ⟨q, e, _, g⟩ => ?_, fun g => ⟨p, rfl, hp, g⟩⟩
  have : q = p := Bits.encode_injective (α := Raw.Packet) (by
    rw [Raw.encode_eq, Raw.encode_eq]
    exact e)
  subst this
  exact g

theorem four_block_sh : FourBlockSH := by
  rintro ⟨c, sh⟩ d hd r hr h o ⟨m, P, solver⟩
  have e1 : 1 ≤ 1 + (d - 1) * (d - 2) := Nat.le_add_right _ _
  have hyp := (B0013.R0044 d hd).2 c (envelope h (1 + (d - 1) * (d - 2)))
    (envelope_mono h _)
  obtain ⟨m', P', run⟩ := hyp ⟨m, P, fun p hp => by
    obtain ⟨b, halt, iff⟩ := solver (instanceWord p)
    refine ⟨b, SingleTape.weaken halt ?_, iff.trans (accepts_word hp)⟩
    rw [count_word]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (le_envelope h e1 _))⟩
  exact sh r hr (fun n => envelope h (1 + (d - 1) * (d - 2))
      ((2 * (7 * (d - 2) ^ 2 + 8 * (d - 2) + 5)) ^ (1 + (d - 1) * (d - 2)) * c * n))
    (power_scale (envelope_power hr o) _) ⟨m', P', run⟩

end P0001.SH
