module

public import P0062Forms.Theorems

public section

namespace P0062Forms

open B0177 B0179 B0179.Circuit B0179.TermSystem B0179.RingExpr Matrix PPFormula RankProfile

universe u

theorem decoded_sum_sharp {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]
    (r : SylvesterRank U) {ι : Type*} {p₁ J₁ I₂ J₂ : Matrix ν ν U} {A₀ A₂ : ι → Matrix ν ν U}
    {β₂ η η' : ℝ} (hA₀ : ∀ a, p₁ * A₀ a = A₀ a) (h₂ : r.rankOn (p₁ - J₂ * I₂) ≤ β₂)
    (hl : ∀ a, r.rankOn (A₂ a - I₂ * A₀ a) ≤ η) {a b c : ι}
    (habc : r.rankOn (A₂ c - A₂ b - I₂ * A₀ a) ≤ η') :
    r.rankOn (J₁ * A₀ c - J₁ * A₀ a - J₁ * A₀ b) ≤ 2 * β₂ + 2 * η + η' := by
  have s₁ : r.rankOn (A₀ c - J₂ * I₂ * A₀ c) ≤ β₂ := by
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := 1) (R := A₀ c) ?_ h₂
    calc A₀ c - J₂ * I₂ * A₀ c = p₁ * A₀ c - J₂ * I₂ * A₀ c := by rw [hA₀ c]
      _ = 1 * (p₁ - J₂ * I₂) * A₀ c := by noncomm_ring
  have s₂ : r.rankOn (J₂ * I₂ * A₀ c - J₂ * A₂ c) ≤ η := by
    rw [SylvesterRank.rankOn_sub_comm r]
    exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hl c)
  have s₃ : r.rankOn (J₂ * A₂ c - (J₂ * A₂ b + J₂ * I₂ * A₀ a)) ≤ η' :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) habc
  have s₄ : r.rankOn (J₂ * A₂ b + J₂ * I₂ * A₀ a - J₂ * I₂ * (A₀ a + A₀ b)) ≤ η :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hl b)
  have s₅ : r.rankOn (J₂ * I₂ * (A₀ a + A₀ b) - (A₀ a + A₀ b)) ≤ β₂ := by
    rw [SylvesterRank.rankOn_sub_comm r]
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := 1) (R := A₀ a + A₀ b) ?_ h₂
    calc A₀ a + A₀ b - J₂ * I₂ * (A₀ a + A₀ b)
        = p₁ * A₀ a + p₁ * A₀ b - J₂ * I₂ * (A₀ a + A₀ b) := by rw [hA₀ a, hA₀ b]
      _ = 1 * (p₁ - J₂ * I₂) * (A₀ a + A₀ b) := by noncomm_ring
  have hc : r.rankOn (A₀ c - (A₀ a + A₀ b)) ≤ 2 * β₂ + 2 * η + η' := by
    linarith [SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * I₂ * A₀ c) (J₂ * A₂ c),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * A₂ c) (J₂ * A₂ b + J₂ * I₂ * A₀ a),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * A₂ b + J₂ * I₂ * A₀ a)
        (J₂ * I₂ * (A₀ a + A₀ b)),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * I₂ * (A₀ a + A₀ b)) (A₀ a + A₀ b)]
  exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₁) (R := 1) (by noncomm_ring) hc

theorem prop_decoding_sharp (C : Circuit) {U : Type u} [Ring U] (r : SylvesterRank U) {m : ℕ}
    (e : Fin C.size → RM U m m) (hU : IsVonNeumannRegular U) (he : ∀ i, e i * e i = e i) :
    ∃ (p : Matrix (Fin m) (Fin m) U) (x : Fin C.names → Matrix (Fin m) (Fin m) U),
      p * p = p ∧ x C.one = p ∧ (∀ a, p * x a = x a ∧ x a * p = x a) ∧
      (∀ g, r.rankOn (x (C.mulGate g).2.2 - x (C.mulGate g).2.1 * x (C.mulGate g).1) ≤
        284 * C.defectValue r e) ∧
      (∀ g, r.rankOn (x (C.addGate g).2.2 - x (C.addGate g).1 - x (C.addGate g).2.1) ≤
        284 * C.defectValue r e) ∧
      ∀ a, |evaluate (C.rankForm a) (profile r (n := fun _ => m) e) - r.rankOn (x a)| ≤
        284 * C.defectValue r e := by
  obtain ⟨d⟩ := C.nonempty_decoder r e hU he
  have hΔ : 0 ≤ C.defectValue r e := Decoder.defectValue_nonneg
  have hp := matrixRankPolymatroid U r C.size m (fun _ => m) e
  obtain ⟨-, -, -, hpr, hcl, hcr, -⟩ := defect_parts_le (C := C) hp
  obtain ⟨B₁, hB₁⟩ := IsVonNeumannRegular.inner_inverse hU (-d.T 0 C.one)
  obtain ⟨B₂, hB₂⟩ := IsVonNeumannRegular.inner_inverse hU (-d.T 1 C.one)
  obtain ⟨J₁, hJ₁⟩ : ∃ J, J = d.A 0 * B₁ * d.A 1 := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ J, J = d.A 1 * B₂ * d.A 2 := ⟨_, rfl⟩
  have g01 := d.graph_zero C.one
  have g11 := d.graph_one C.one
  have hI₁r : -d.T 0 C.one * d.A 0 = -d.T 0 C.one := by rw [Matrix.neg_mul, g01.right]
  have hI₁l : d.A 1 * -d.T 0 C.one = -d.T 0 C.one := by rw [Matrix.mul_neg, g01.left]
  have hI₂r : -d.T 1 C.one * d.A 1 = -d.T 1 C.one := by rw [Matrix.neg_mul, g11.right]
  have hI₂l : d.A 2 * -d.T 1 C.one = -d.T 1 C.one := by rw [Matrix.mul_neg, g11.left]
  have hIJI₁ : -d.T 0 C.one * J₁ * -d.T 0 C.one = -d.T 0 C.one := by
    rw [hJ₁, show -d.T 0 C.one * (d.A 0 * B₁ * d.A 1) * -d.T 0 C.one =
      (-d.T 0 C.one * d.A 0) * B₁ * (d.A 1 * -d.T 0 C.one) by noncomm_ring, hI₁r, hI₁l, hB₁]
  have hIJI₂ : -d.T 1 C.one * J₂ * -d.T 1 C.one = -d.T 1 C.one := by
    rw [hJ₂, show -d.T 1 C.one * (d.A 1 * B₂ * d.A 2) * -d.T 1 C.one =
      (-d.T 1 C.one * d.A 1) * B₂ * (d.A 2 * -d.T 1 C.one) by noncomm_ring, hI₂r, hI₂l, hB₂]
  have hA₀J₁ : d.A 0 * J₁ = J₁ := by
    simp only [hJ₁, ← Matrix.mul_assoc, d.idem 0]
  have hJ₁A₁ : J₁ * d.A 1 = J₁ := by simp only [hJ₁, Matrix.mul_assoc, d.idem 1]
  have hA₁J₂ : d.A 1 * J₂ = J₂ := by
    simp only [hJ₂, ← Matrix.mul_assoc, d.idem 1]
  have β₀e := SylvesterRank.rankOn_sub_inner_left r (d.idem 0) hI₁r hA₀J₁ hIJI₁
  have β₁e := SylvesterRank.rankOn_sub_inner_right r (d.idem 1) hI₁l hJ₁A₁ hIJI₁
  have β₂e := SylvesterRank.rankOn_sub_inner_left r (d.idem 1) hI₂r hA₁J₂ hIJI₂
  rw [SylvesterRank.rankOn_neg] at β₀e β₁e β₂e
  have s₀ := d.slope_rank_ge (s := 0) (t := 1) 0 rfl rfl g01
  have s₁ := d.slope_rank_ge (s := 1) (t := 2) 1 rfl rfl g11
  have ax₀ := d.rank_axis_zero
  have ax₁ := d.rank_axis_le 1
  have ax₁' := Decoder.axis_one_le (C := C) (r := r) (e := e)
  have β₀ : r.rankOn (d.A 0 - J₁ * -d.T 0 C.one) ≤ 9 * C.defectValue r e := by linarith
  have β₁ : r.rankOn (d.A 1 - -d.T 0 C.one * J₁) ≤ 11 * C.defectValue r e := by linarith
  have β₂ : r.rankOn (d.A 1 - J₂ * -d.T 1 C.one) ≤ 9 * C.defectValue r e := by linarith
  have hneg : ∀ X Y : Matrix (Fin m) (Fin m) U, r.rankOn (-X - -Y * -(d.T 0 C.one)) =
      r.rankOn (X + Y * d.T 0 C.one) := fun X Y => by
    rw [← SylvesterRank.rankOn_neg r (X + Y * d.T 0 C.one)]
    congr 1
    noncomm_ring
  have hl : ∀ a, r.rankOn (-d.T 2 a - -d.T 1 C.one * -d.T 0 a) ≤ 57 * C.defectValue r e := by
    intro a
    have h := d.product_le a C.one a
    have h' := hcl a
    rw [← Decoder.defectValue_eq] at h'
    rw [show -d.T 2 a - -d.T 1 C.one * -d.T 0 a = -(d.T 2 a + d.T 1 C.one * d.T 0 a) by
      noncomm_ring, SylvesterRank.rankOn_neg]
    linarith
  have hr : ∀ a, r.rankOn (-d.T 2 a - -d.T 1 a * -d.T 0 C.one) ≤ 57 * C.defectValue r e := by
    intro a
    have h := d.product_le C.one a a
    have h' := hcr a
    rw [← Decoder.defectValue_eq] at h'
    rw [hneg]
    linarith
  have hA₀ : ∀ a, d.A 1 * -d.T 0 a = -d.T 0 a := fun a => by
    rw [Matrix.mul_neg, (d.graph_zero a).left]
  have hA₁ : ∀ a, -d.T 1 a * d.A 1 = -d.T 1 a := fun a => by
    rw [Matrix.neg_mul, (d.graph_one a).right]
  obtain ⟨x, hx⟩ : ∃ x : Fin C.names → Matrix (Fin m) (Fin m) U,
      x = fun a => if a = C.one then d.A 0 else J₁ * -d.T 0 a := ⟨_, rfl⟩
  have hxa : ∀ a, a ≠ C.one → x a = J₁ * -d.T 0 a := fun a ha => by simp [hx, ha]
  have hx₁ : x C.one = d.A 0 := by simp [hx]
  have hxy : ∀ a, r.rankOn (x a - J₁ * -d.T 0 a) ≤ 9 * C.defectValue r e := fun a => by
    by_cases ha : a = C.one
    · rw [ha, hx₁]
      exact β₀
    · rw [hxa a ha, sub_self, r.rankOn_zero]
      linarith
  have hxl : ∀ a, d.A 0 * x a = x a := fun a => by
    by_cases ha : a = C.one
    · rw [ha, hx₁, d.idem 0]
    · rw [hxa a ha, ← Matrix.mul_assoc, hA₀J₁]
  have hxr : ∀ a, x a * d.A 0 = x a := fun a => by
    by_cases ha : a = C.one
    · rw [ha, hx₁, d.idem 0]
    · rw [hxa a ha, Matrix.mul_assoc, Matrix.neg_mul, (d.graph_zero a).right]
  refine ⟨d.A 0, x, d.idem 0, hx₁, fun a => ⟨hxl a, hxr a⟩, fun g => ?_,
    fun g => ?_, fun a => ?_⟩
  · obtain ⟨⟨a, b, c⟩, hg⟩ : ∃ t, C.mulGate g = t := ⟨_, rfl⟩
    simp only [hg]
    have hm := d.product_le a b c
    have hm' := hpr g
    simp only [hg] at hm'
    rw [← Decoder.defectValue_eq] at hm'
    have habc : r.rankOn (-d.T 2 c - -d.T 1 b * -d.T 0 a) ≤ 57 * C.defectValue r e := by
      rw [show -d.T 2 c - -d.T 1 b * -d.T 0 a = -(d.T 2 c + d.T 1 b * d.T 0 a) by
        noncomm_ring, SylvesterRank.rankOn_neg]
      linarith
    have hy := decoded_product r (A₀ := fun a => -d.T 0 a) (A₁ := fun a => -d.T 1 a)
      (A₂ := fun a => -d.T 2 a) hA₀ hA₁ β₁ β₂ hl hr habc
    have e₁ : x c - x b * x a = (J₁ * -d.T 0 c - J₁ * -d.T 0 b * (J₁ * -d.T 0 a)) +
        (x c - J₁ * -d.T 0 c) - ((x b - J₁ * -d.T 0 b) * x a) -
        (J₁ * -d.T 0 b * (x a - J₁ * -d.T 0 a)) := by noncomm_ring
    rw [e₁]
    have t₁ := r.rankOn_add_le (J₁ * -d.T 0 c - J₁ * -d.T 0 b * (J₁ * -d.T 0 a))
      (x c - J₁ * -d.T 0 c)
    have t₂ := SylvesterRank.rankOn_sub_le_add r
      ((J₁ * -d.T 0 c - J₁ * -d.T 0 b * (J₁ * -d.T 0 a)) +
      (x c - J₁ * -d.T 0 c)) 0 ((x b - J₁ * -d.T 0 b) * x a)
    have t₃ := SylvesterRank.rankOn_sub_le_add r
      ((J₁ * -d.T 0 c - J₁ * -d.T 0 b * (J₁ * -d.T 0 a)) +
      (x c - J₁ * -d.T 0 c) - ((x b - J₁ * -d.T 0 b) * x a)) 0
      (J₁ * -d.T 0 b * (x a - J₁ * -d.T 0 a))
    simp only [sub_zero, zero_sub, SylvesterRank.rankOn_neg] at t₂ t₃
    have t₄ := r.rankOn_mul_le_left (x b - J₁ * -d.T 0 b) (x a)
    have t₅ := r.rankOn_mul_le_right (J₁ * -d.T 0 b) (x a - J₁ * -d.T 0 a)
    linarith [hxy a, hxy b, hxy c]
  · obtain ⟨⟨a, b, c⟩, hg⟩ : ∃ t, C.addGate g = t := ⟨_, rfl⟩
    simp only [hg]
    have hs := d.addition_le g hg
    have habc : r.rankOn (-d.T 2 c - -d.T 2 b - -d.T 1 C.one * -d.T 0 a) ≤
        117 * C.defectValue r e := by
      rw [show -d.T 2 c - -d.T 2 b - -d.T 1 C.one * -d.T 0 a =
        -(d.T 2 c - d.T 2 b + d.T 1 C.one * d.T 0 a) by noncomm_ring, SylvesterRank.rankOn_neg]
      exact hs
    have hy := decoded_sum_sharp r (J₁ := J₁) (A₀ := fun a => -d.T 0 a) (A₂ := fun a => -d.T 2 a)
      hA₀ β₂ hl habc
    have e₁ : x c - x a - x b = (J₁ * -d.T 0 c - J₁ * -d.T 0 a - J₁ * -d.T 0 b) +
        (x c - J₁ * -d.T 0 c) - (x a - J₁ * -d.T 0 a) - (x b - J₁ * -d.T 0 b) := by
      noncomm_ring
    rw [e₁]
    have t₁ := r.rankOn_add_le (J₁ * -d.T 0 c - J₁ * -d.T 0 a - J₁ * -d.T 0 b)
      (x c - J₁ * -d.T 0 c)
    have t₂ := SylvesterRank.rankOn_sub_le_add r ((J₁ * -d.T 0 c - J₁ * -d.T 0 a - J₁ * -d.T 0 b) +
      (x c - J₁ * -d.T 0 c)) 0 (x a - J₁ * -d.T 0 a)
    have t₃ := SylvesterRank.rankOn_sub_le_add r ((J₁ * -d.T 0 c - J₁ * -d.T 0 a - J₁ * -d.T 0 b) +
      (x c - J₁ * -d.T 0 c) - (x a - J₁ * -d.T 0 a)) 0 (x b - J₁ * -d.T 0 b)
    simp only [sub_zero, zero_sub, SylvesterRank.rankOn_neg] at t₂ t₃
    linarith [hxy a, hxy b, hxy c]
  · have hev := C.evaluate_condForm_of r e (C.labelSpan_singleton e (C.graph 0 a))
      (C.labelSpan_singleton e (C.axis 0))
    rw [rankForm, hev]
    have hs := ((SolEq.refl (C.lab e (C.graph 0 a))).sup d.axis_zero).dim_eq r
    have hro := (d.graph_zero a).rankForm (d.idem 0) (d.idem 1) (d.orth 0 1 (by decide))
      (d.orth 1 0 (by decide))
    have hdr := decoded_rank r (p₁ := d.A 1) (I₁ := -d.T 0 C.one) (J₁ := J₁)
      (A₀ := fun a => -d.T 0 a) a (hA₀ a) β₁
    simp only [SylvesterRank.rankOn_neg] at hdr
    have u₁ := rankOn_le_add_sub r (x a) (J₁ * -d.T 0 a)
    have u₂ := rankOn_le_add_sub r (J₁ * -d.T 0 a) (x a)
    rw [SylvesterRank.rankOn_sub_comm r (J₁ * -d.T 0 a)] at u₂
    have := hxy a
    rw [abs_le]
    constructor <;> linarith

theorem cor_reevaluation_sharp {ι : Type} [DecidableEq ι] {k : ℕ}
    (E : Fin k → RingExpr ι × RingExpr ι) {U : Type u} [Ring U] (r : SylvesterRank U) {m : ℕ}
    (hU : IsVonNeumannRegular U) (e : Fin (circuit E).size → RM U m m)
    (he : ∀ i, e i * e i = e i) :
    ∃ (p : Matrix (Fin m) (Fin m) U) (v : ι → Matrix (Fin m) (Fin m) U),
      p * p = p ∧ (∀ i, p * v i = v i ∧ v i * p = v i) ∧
      (∀ j, r.rankOn (cornerEval p v (E j).2 - cornerEval p v (E j).1) ≤
        (cost (E j).1 + cost (E j).2 + 1) * (284 * (circuit E).defectValue r e)) ∧
      ∀ t ∈ support E, |evaluate ((circuit E).rankForm (name E t))
        (profile r (n := fun _ => m) e) - r.rankOn (cornerEval p v t)| ≤
          (cost t + 1) * (284 * (circuit E).defectValue r e) := by
  obtain ⟨p, x, hp, hx₁, hcorner, hmul, hadd, hread⟩ := prop_decoding_sharp (circuit E) r e hU he
  have hone : x (name E one) = p := hx₁
  have cl := cornerEval_close E r p x hone hmul hadd
  refine ⟨p, fun i => x (name E (var i)), hp, fun i => hcorner _, fun j => ?_, fun t ht => ?_⟩
  · have hm := hmul (Fin.natAdd (names E) j)
    rw [mulGate_natAdd] at hm
    simp only at hm
    rw [hone, (hcorner _).1] at hm
    have h₁ := cl _ (left_mem_support E j)
    have h₂ := cl _ (right_mem_support E j)
    have := rankOn_sub_le_three r
      (cornerEval p (fun i => x (name E (var i))) (E j).2 -
        cornerEval p (fun i => x (name E (var i))) (E j).1)
      (cornerEval p (fun i => x (name E (var i))) (E j).2 - x (name E (E j).2))
      (x (name E (E j).2) - x (name E (E j).1))
      (cornerEval p (fun i => x (name E (var i))) (E j).1 - x (name E (E j).1)) (by abel)
    linarith
  · have h₁ := cl t ht
    have h₂ := hread (name E t)
    have u₁ := Circuit.rankOn_le_add_sub r (cornerEval p (fun i => x (name E (var i))) t)
      (x (name E t))
    have u₂ := Circuit.rankOn_le_add_sub r (x (name E t))
      (cornerEval p (fun i => x (name E (var i))) t)
    rw [SylvesterRank.rankOn_sub_comm r (x (name E t))] at u₂
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith [h₂.1, h₂.2]

end P0062Forms
