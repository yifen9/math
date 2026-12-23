module

public import P0013.Corollaries

@[expose] public section

namespace P0013

open B0055 B0055.Statements Finset Function

theorem exists_dual_of_card_one {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    {B : Finset (Fin d)} (hB : B.card = 1) {f : (Fin d → V) → K} (hf : IsMultilinearOn B f) :
    ∃ (i : Fin d) (ℓ : Module.Dual K V), ∀ h, f h = ℓ (h i) := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hB
  exact ⟨i, hf.exists_dual_of_singleton⟩

theorem cor_small_orders_kernel {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (hd : d ≤ 3) (T : (Fin d → V) → K) (r : ℕ) (hT : PartitionRankLE T r) :
    ∃ (k : ℕ) (ℓ : Fin k → Module.Dual K V), k ≤ r ∧
      ∀ h : Fin d → V, (∀ j s, ℓ s (h j) = 0) → T h = 0 := by
  obtain ⟨A, a, b, hA, hsum⟩ := hT
  have hex : ∀ j, ∃ (i : Fin d) (ℓ : Module.Dual K V), ∀ h : Fin d → V, ℓ (h i) = 0 →
      a j (fun i => h i) * b j (fun i => h i) = 0 := by
    intro j
    have hc := card_compl (A j)
    have h1 := (hA j).1.card_pos
    have h2 := (hA j).2.card_pos
    simp only [Fintype.card_fin] at hc
    by_cases hA1 : (A j).card = 1
    · obtain ⟨i, ℓ, hℓ⟩ := exists_dual_of_card_one hA1 (IsMultilinearOn.of_multilinearMap _ (a j))
      exact ⟨i, ℓ, fun h hh => by rw [hℓ, hh, zero_mul]⟩
    · obtain ⟨i, ℓ, hℓ⟩ := exists_dual_of_card_one (B := (A j)ᶜ) (by omega)
        (IsMultilinearOn.of_multilinearMap _ (b j))
      exact ⟨i, ℓ, fun h hh => by rw [hℓ, hh, mul_zero]⟩
  choose io ψ hψ using hex
  exact ⟨r, ψ, le_rfl, fun h hh => by
    rw [hsum h]
    exact sum_eq_zero fun j _ => hψ j h (hh (io j) j)⟩

theorem cor_small_orders_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (hd : d ≤ 1) (T : (Fin d → V) → K) (r : ℕ) (hT : PartitionRankLE T r) (h : Fin d → V) :
    T h = 0 := by
  obtain ⟨A, a, b, hA, hsum⟩ := hT
  rw [hsum h]
  refine sum_eq_zero fun j _ => absurd (hA j) ?_
  rintro ⟨h1, h2⟩
  have hc := card_compl (A j)
  simp only [Fintype.card_fin] at hc
  have := h1.card_pos
  have := h2.card_pos
  omega

theorem cor_small_orders_forms {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (hd : d ≤ 3) (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ) (hT : PartitionRankLE (⇑T) r) :
    ∃ (m : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin 0 → ℕ)
      (S : (i : Fin 0) → (Fin (k i) → V) →ₘₗ[K] K),
      m ≤ r ∧ (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin 0 => range (d + 1),
          (0 : (Fin 0 → ℕ) → K) μ * symProd S μ h := by
  obtain ⟨m, ℓ, hm, hzero⟩ := cor_small_orders_kernel hd (⇑T) r hT
  refine ⟨m, ℓ, Fin.elim0, fun i => Fin.elim0 i, hm, fun i => Fin.elim0 i,
    fun _ _ i => Fin.elim0 i, fun h hh => ?_⟩
  rw [hzero h hh]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]

theorem cor_classical_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (T : (Fin d → V) →ₘₗ[K] K) : IsClassical 0 T ↔ ∀ h, T h = 0 := by
  constructor
  · intro hT h
    exact hT ∅ h card_empty (by simp)
  · intro hT A h _ _
    exact hT h

theorem cor_classical_of_lt {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d p : ℕ}
    (hdp : d < p) (T : (Fin d → V) →ₘₗ[K] K) : IsClassical p T := by
  intro A h hA _
  have := card_le_univ A
  rw [Fintype.card_fin] at this
  omega

theorem cor_classical_large_char {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {d : ℕ} (hK : ringChar K = 0 ∨ d < ringChar K) (T : (Fin d → V) →ₘₗ[K] K) {M : ℕ}
    {k : Fin M → ℕ} (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (hk : ∀ i, k i < d) :
    (ringChar K ≠ 0 → IsClassical (ringChar K) T) ∧
      (ringChar K ≠ 0 → ∀ i, IsClassical (ringChar K) (S i)) :=
  ⟨fun _ => cor_classical_of_lt (by omega) T,
    fun _ i => cor_classical_of_lt (by have := hk i; omega) (S i)⟩

theorem symProd_sum_filter {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d M : ℕ}
    {k : Fin M → ℕ} (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K)
    (h : Fin d → V) :
    ∑ μ ∈ Fintype.piFinset (fun _ : Fin M => range (d + 1)), c μ * symProd S μ h =
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin M => range (d + 1)).filter
        (fun μ => ∑ i, μ i * k i = d), c μ * symProd S μ h := by
  refine (sum_subset (filter_subset _ _) fun μ hμ hn => ?_).symm
  have hd : ∑ i, μ i * k i ≠ d := fun hd => hn (mem_filter.2 ⟨hμ, hd⟩)
  rw [symProd_eq, symmetrisedProduct_eq_zero (fun i => ⟨k i, ⇑(S i)⟩) μ hd h, mul_zero]

theorem card_filter_weight_le {d M : ℕ} {k : Fin M → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ((Fintype.piFinset fun _ : Fin M => range (d + 1)).filter
      (fun μ => ∑ i, μ i * k i = d)).card ≤ (M + 1) ^ (d / 2) := by
  have hsub : (Fintype.piFinset fun _ : Fin M => range (d + 1)).filter
      (fun μ => ∑ i, μ i * k i = d) ⊆ (Fintype.piFinset fun _ : Fin M => range (d + 1)).filter
      (fun μ => ∑ x, μ x ≤ d / 2) := by
    intro μ hμ
    obtain ⟨hμ1, hμ2⟩ := mem_filter.1 hμ
    refine mem_filter.2 ⟨hμ1, ?_⟩
    have h2 : ∑ i, 2 * μ i ≤ ∑ i, μ i * k i := sum_le_sum fun i _ => by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hk i)
    rw [← mul_sum] at h2
    omega
  have hB := card_filter_sum_le_pow (Λ := Fin M) (d / 2) (d + 1)
  simp only [Fintype.card_fin] at hB
  exact (card_le_card hsub).trans (by convert hB)

theorem cor_few_products : ∀ d : ℕ, ∃ C : ℕ,
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) → PartitionRankLE (⇑T) r →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      m ≤ C * (1 + r) ^ C ∧ M ≤ C * (1 + r) ^ C ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      (∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h) ∧
      ∃ s : Finset (Fin M → ℕ), s.card ≤ (M + 1) ^ (d / 2) ∧
        (M + 1) ^ (d / 2) ≤ (C * (1 + r) ^ C + 1) ^ (d / 2) ∧
        (∀ μ ∈ s, ∑ i, μ i * k i = d) ∧ (∀ μ, c μ ≠ 0 → μ ∈ s) ∧
        ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) → T h = ∑ μ ∈ s, c μ * symProd S μ h := by
  intro d
  obtain ⟨C, hC⟩ := thm_symmetric d
  refine ⟨C, fun K V _ _ _ T r hsym hT => ?_⟩
  obtain ⟨m, M, ℓ, k, S, c, hm, hM, hk, hcl, hsum⟩ := hC K V T r hsym hT
  let s := (Fintype.piFinset fun _ : Fin M => range (d + 1)).filter
    (fun μ => ∑ i, μ i * k i = d)
  let c' : (Fin M → ℕ) → K := fun μ => if μ ∈ s then c μ else 0
  have hs : ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) → T h = ∑ μ ∈ s, c' μ * symProd S μ h := by
    intro h hh
    rw [hsum h hh, symProd_sum_filter S c h]
    exact sum_congr rfl fun μ hμ => by rw [show c' μ = c μ from ite_eq_left hμ]
  refine ⟨m, M, ℓ, k, S, c', hm, hM, hk, hcl, fun h hh => ?_, s,
    card_filter_weight_le fun i => (hk i).1, Nat.pow_le_pow_left (by omega) _,
    fun μ hμ => (mem_filter.1 hμ).2,
    fun μ hμ => by_contra fun hn => hμ (ite_eq_right hn), hs⟩
  rw [hs h hh, symProd_sum_filter S c' h]

theorem cor_tidor_identity (p n r : ℕ) [Fact p.Prime] (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin (p + (r + 1)) → Fin n → ZMod p) → ZMod p)
    (hP : IsNonclassicalPoly (p + (r + 1)) P) (hT : ∀ h x, cubeDiff P h x = toCircle p (T h))
    (v y : Fin n → ZMod p) (w : Fin r → Fin n → ZMod p) :
    T (Fin.append (fun _ : Fin p => v) (Fin.cons y w)) =
      T (Fin.append (fun _ : Fin p => y) (Fin.cons v w)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hP' : IsNonclassicalPoly ((r + 1) + p) P := by
    rw [Nat.add_comm (r + 1) p]
    exact hP
  have key : ∀ u z : Fin n → ZMod p,
      cubeDiff (fun x => p • P x) (Fin.cons u (Fin.cons z w)) 0 =
        -toCircle p (T (Fin.append (fun _ : Fin p => u) (Fin.cons z w))) := fun u z => by
    rw [cubeDiff_nsmul_cons hP', hT]
  have hswap : (Fin.cons y (Fin.cons v w) : Fin (r + 2) → Fin n → ZMod p) ∘ Equiv.swap 0 1 =
      Fin.cons v (Fin.cons y w) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · rfl
    · rfl
    · rfl
  have e := key v y
  rw [← hswap, cubeDiff_comp_equiv, key] at e
  exact toCircle_injective (neg_injective e).symm

theorem cor_tidor_identity_front (p n r : ℕ) [Fact p.Prime] (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin (p + (r + 1)) → Fin n → ZMod p) → ZMod p)
    (hP : IsNonclassicalPoly (p + (r + 1)) P) (hT : ∀ h x, cubeDiff P h x = toCircle p (T h))
    (v y : Fin n → ZMod p) (w : Fin r → Fin n → ZMod p) :
    T (Fin.append (fun _ : Fin p => v) (Fin.cons y w)) =
      T (Fin.cons v (Fin.append (fun _ : Fin p => y) w) : Fin (p + r + 1) → Fin n → ZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [cor_tidor_identity p n r P T hP hT v y w]
  let σ := Fin.cycleRange (⟨p, by omega⟩ : Fin (p + (r + 1)))
  have hfg : ∀ j, Fin.append (fun _ : Fin p => y) (Fin.cons v w) j =
      (Fin.cons v (Fin.append (fun _ : Fin p => y) w) : Fin (p + r + 1) → Fin n → ZMod p)
        (σ j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · have e : σ (Fin.castAdd (r + 1) i) = (Fin.castAdd r i).succ :=
        Fin.ext (by rw [Fin.coe_cycleRange_of_lt (by simp [Fin.lt_def])]; simp)
      rw [Fin.append_left, e, Fin.cons_succ, Fin.append_left]
    · rw [Fin.append_right]
      refine Fin.cases ?_ (fun l => ?_) k
      · have e : σ (Fin.natAdd p 0) = (0 : Fin (p + r + 1)) :=
          Fin.ext (by rw [Fin.coe_cycleRange_of_le (by simp [Fin.le_def])]; simp [Fin.ext_iff])
        rw [Fin.cons_zero, e, Fin.cons_zero]
      · have e : (Fin.natAdd p l.succ : Fin (p + (r + 1))) = (Fin.natAdd p l).succ :=
          Fin.ext (by simp; omega)
        rw [Fin.cons_succ, Fin.cycleRange_of_gt (by simp [Fin.lt_def]), e, Fin.cons_succ,
          Fin.append_right]
  exact (congrArg T (funext hfg)).trans
    (isSymmetricOn_of_toCircle hT σ (fun _ h => absurd (mem_univ _) h) _)

theorem cor_singletons_one {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (W : Set V) {T : (Fin d → V) → K} (w : ℕ) {ι : Type} [Fintype ι]
    (t : ι → Term K V d) (ht : IsExpansion W T w t) :
    ∃ (L : Finset (Module.Dual K V)) (κ : Type) (_ : Fintype κ) (e : κ → ι),
      L.card + Fintype.card κ ≤ Fintype.card ι ∧
        IsExpansion {v | v ∈ W ∧ ∀ ℓ ∈ L, ℓ v = 0} T w (fun b => t (e b)) ∧
        ∀ b, ∀ B ∈ (t (e b)).P, 2 ≤ B.card := by
  classical
  obtain ⟨hval, hsum⟩ := ht
  have hex : ∀ a : ι, ∃ ℓ : Module.Dual K V, (∃ j : Fin d, {j} ∈ (t a).P) →
      ∃ i : Fin d, {i} ∈ (t a).P ∧ ∀ h, (t a).f {i} h = ℓ (h i) := by
    intro a
    by_cases hs : ∃ j : Fin d, {j} ∈ (t a).P
    · obtain ⟨i, hi⟩ := hs
      obtain ⟨ℓ, hℓ⟩ := ((hval a).1.form _ hi).exists_dual_of_singleton
      exact ⟨ℓ, fun _ => ⟨i, hi, hℓ⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ℓ hℓ using hex
  refine ⟨(univ.filter fun a => ∃ j : Fin d, {j} ∈ (t a).P).image ℓ,
    {a : ι // ∀ B ∈ (t a).P, 2 ≤ B.card}, inferInstance, Subtype.val, ?_,
    ⟨fun b => hval b.1, fun h hh => ?_⟩, fun b => b.2⟩
  · have h1 := card_image_le (s := univ.filter fun a => ∃ j : Fin d, {j} ∈ (t a).P) (f := ℓ)
    have h2 : Fintype.card {a : ι // ∀ B ∈ (t a).P, 2 ≤ B.card} ≤
        (univ.filter fun a => ¬∃ j : Fin d, {j} ∈ (t a).P).card := by
      rw [Fintype.card_subtype]
      refine card_le_card fun a ha => ?_
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rintro ⟨j, hj⟩
      have := ha _ hj
      simp at this
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun a => ∃ j : Fin d, {j} ∈ (t a).P)
    rw [card_univ] at h3
    omega
  · rw [hsum h fun i => (hh i).1]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => ∀ B ∈ (t a).P, 2 ≤ B.card)]
    rw [add_eq_left]
    refine sum_eq_zero fun a _ => ?_
    obtain ⟨B, hB, hBc⟩ : ∃ B ∈ (t a.1).P, B.card < 2 := by
      by_contra hn
      push Not at hn
      exact a.2 hn
    have hBne := (hval a.1).1.part.nonempty B hB
    obtain ⟨i, rfl⟩ : ∃ i, B = {i} := card_eq_one.1 (by have := hBne.card_pos; omega)
    obtain ⟨i', hi', hℓ'⟩ := hℓ a.1 ⟨i, hB⟩
    rw [Term.eval, prod_eq_zero hi', mul_zero]
    rw [hℓ' h]
    exact (hh i').2 _ (mem_image.2 ⟨a.1, mem_filter.2 ⟨mem_univ _, i, hB⟩, rfl⟩)

end P0013
