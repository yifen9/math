import P0001.Statements

namespace P0001.ETH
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

theorem envelope_little {h : ℕ → ℕ} {e : ℕ} (o : LittleO h (· ^ e)) :
    LittleO (envelope h e) id := by
  intro ε hε
  obtain ⟨K, hK⟩ := o ε hε
  refine ⟨ε * ∑ k ∈ range K, h k, fun x hx => ?_⟩
  change ε * envelope h e x ≤ x
  unfold envelope
  apply Finset.sup_induction (p := fun v => ε * v ≤ x)
  · simp
  · intro a ha b hb
    rcases le_total a b with hab | hab
    · rw [sup_eq_right.2 hab]
      exact hb
    · rw [sup_eq_left.2 hab]
      exact ha
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    by_cases hkK : K ≤ k
    · exact le_trans (hK k hkK) hk.2
    · have : h k ≤ ∑ j ∈ range K, h j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
      exact le_trans (Nat.mul_le_mul_left ε this) hx

theorem little_scale {g : ℕ → ℕ} (o : LittleO g id) (B : ℕ) :
    LittleO (fun n => g (B * n)) id := by
  intro ε hε
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨ε * g 0, fun k hk => by simpa using hk⟩
  obtain ⟨K, hK⟩ := o (ε * B) (Nat.mul_pos hε hB)
  refine ⟨K, fun k hk => ?_⟩
  have big : K ≤ B * k := le_trans hk (by nlinarith)
  have := hK (B * k) big
  have : B * (ε * g (B * k)) ≤ B * k := by
    rw [← mul_assoc, mul_comm B ε]
    exact this
  exact Nat.le_of_mul_le_mul_left this hB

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

theorem four_block_eth : FourBlockETH := by
  rintro ⟨c, eth⟩ d hd h o ⟨m, P, solver⟩
  have e1 : 1 ≤ 1 + (d - 1) * (d - 2) := Nat.le_add_right _ _
  have hyp := (B0013.R0044 d hd).2 c (envelope h (1 + (d - 1) * (d - 2)))
    (envelope_mono h _)
  obtain ⟨m', P', run⟩ := hyp ⟨m, P, fun p hp => by
    obtain ⟨b, halt, iff⟩ := solver (instanceWord p)
    refine ⟨b, SingleTape.weaken halt ?_, iff.trans (accepts_word hp)⟩
    rw [count_word]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (le_envelope h e1 _))⟩
  exact eth (fun n => envelope h (1 + (d - 1) * (d - 2))
      ((2 * (7 * (d - 2) ^ 2 + 8 * (d - 2) + 5)) ^ (1 + (d - 1) * (d - 2)) * c * n))
    (little_scale (envelope_little o) _) ⟨m', P', run⟩

end P0001.ETH
