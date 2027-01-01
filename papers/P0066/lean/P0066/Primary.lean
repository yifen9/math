module

public import P0066.Theorems

@[expose] public section

namespace P0066

open B0182.Statements

theorem mem_primary {G : Type*} [AddCommGroup G] {p : ℕ} {g : G} :
    g ∈ primary G p ↔ ∃ n : ℕ, p ^ n • g = 0 :=
  Iff.rfl

theorem zero_mem_primary {G : Type*} [AddCommGroup G] (p : ℕ) : (0 : G) ∈ primary G p :=
  mem_primary.2 ⟨0, smul_zero _⟩

theorem nsmul_prod_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (x : A × B) :
    n • x = 0 ↔ n • x.1 = 0 ∧ n • x.2 = 0 :=
  Prod.ext_iff

theorem primary_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : ℕ) :
    primary (A × B) p = primary A p ×ˢ primary B p := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_primary.1 hx
    rw [nsmul_prod_eq_zero] at hn
    exact Set.mem_prod.2 ⟨mem_primary.2 ⟨n, hn.1⟩, mem_primary.2 ⟨n, hn.2⟩⟩
  · intro hx
    obtain ⟨n, ha⟩ := mem_primary.1 (Set.mem_prod.1 hx).1
    obtain ⟨r, hb⟩ := mem_primary.1 (Set.mem_prod.1 hx).2
    refine mem_primary.2 ⟨n + r, (nsmul_prod_eq_zero _ x).2 ⟨?_, ?_⟩⟩
    · rw [pow_add, mul_nsmul, ha, nsmul_zero]
    · rw [pow_add, mul_nsmul', hb, nsmul_zero]

theorem image_nsmul_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : ℕ) (s : Set A)
    (t : Set B) : (p • ·) '' (s ×ˢ t) = ((p • ·) '' s) ×ˢ ((p • ·) '' t) := by
  rw [Set.prod_image_image_eq]
  rfl

theorem primary_subsingleton {G : Type*} [AddCommGroup G] {m p : ℕ} (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hm : ∀ g : G, m • g = 0) : (primary G p).Subsingleton := by
  have key : ∀ g ∈ primary G p, g = 0 := by
    intro g hg
    obtain ⟨n, hn⟩ := mem_primary.1 hg
    have h1 : addOrderOf g ∣ p ^ n := addOrderOf_dvd_of_nsmul_eq_zero hn
    have h2 : addOrderOf g ∣ m := addOrderOf_dvd_of_nsmul_eq_zero (hm g)
    have hc : Nat.Coprime (p ^ n) m :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
    have h3 : addOrderOf g ∣ Nat.gcd (p ^ n) m := Nat.dvd_gcd h1 h2
    rw [hc.gcd_eq_one] at h3
    exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
  exact fun a ha b hb => (key a ha).trans (key b hb).symm

theorem primary_eq_univ {G : Type*} [AddCommGroup G] {p : ℕ} (hG : ∀ g : G, p • g = 0) :
    primary G p = Set.univ :=
  Set.eq_univ_of_forall fun g => mem_primary.2 ⟨1, by rw [pow_one]; exact hG g⟩

theorem image_nsmul_subsingleton {G : Type*} [AddCommGroup G] {p : ℕ}
    (hG : ∀ g : G, p • g = 0) (s : Set G) : ((p • ·) '' s).Subsingleton := by
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  change p • a = p • b
  rw [hG, hG]

theorem nsmul_eq_zero_of_module {m : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (g : M) : m • g = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

theorem natCard_le_one {α : Type*} {s : Set α} (hs : s.Subsingleton) : Nat.card s ≤ 1 := by
  have : Subsingleton s := (Set.subsingleton_coe s).2 hs
  exact Finite.card_le_one_iff_subsingleton.2 this

theorem natCard_set_le {α : Type*} [Fintype α] (s : Set α) : Nat.card s ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Finite.card_subtype_le (· ∈ s)

theorem natCard_image_le {α : Type*} [Fintype α] (f : α → α) (s : Set α) :
    Nat.card (f '' s) ≤ Fintype.card α :=
  (Finite.card_image_le f).trans (natCard_set_le s)

theorem natCard_prod_set {α β : Type*} (s : Set α) (t : Set β) :
    Nat.card (s ×ˢ t) = Nat.card s * Nat.card t := by
  rw [Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

theorem infinite_prod_iff {α β : Type*} {s : Set α} {t : Set β} (ht : t.Finite)
    (ht' : t.Nonempty) : (s ×ˢ t).Infinite ↔ s.Infinite := by
  rw [Set.infinite_prod]
  exact ⟨fun h => h.elim And.left fun h => (h.1 ht).elim, fun h => Or.inl ⟨h, ht'⟩⟩

theorem finite_prod_iff {α β : Type*} {s : Set α} {t : Set β} (ht : t.Finite)
    (ht' : t.Nonempty) : (s ×ˢ t).Finite ↔ s.Finite :=
  not_iff_not.mp (infinite_prod_iff ht ht')

theorem eq_zero_of_mem_primary_of_eq_nsmul_val {Γ : Type*} [AddCommGroup Γ] {m p : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0) {g y : Γ} (hg : g ∈ primary Γ p)
    (hy : g = p ^ m.factorization p • y) : g = 0 := by
  obtain ⟨n, hn⟩ := hg
  have h1 : (m / p ^ m.factorization p) • g = 0 := by
    rw [hy, ← mul_smul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, hmΓ]
  have hcop : Nat.Coprime (m / p ^ m.factorization p) (p ^ n) :=
    Nat.Coprime.pow_right n (Nat.coprime_ordCompl hp hm.ne').symm
  have hd : addOrderOf g ∣ Nat.gcd (m / p ^ m.factorization p) (p ^ n) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero hn)
  rw [hcop, Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.1 hd

theorem exists_injOn_primary_of_residues_val {Γ : Type*} [AddCommGroup Γ] {m p : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0) {T : Set Γ}
    (hrep : ∀ g : Γ, ∃ t ∈ T, ∃ y : Γ, g = t + p • y) :
    ∃ Φ : Γ → Fin (m.factorization p) → T, Set.InjOn Φ (primary Γ p) := by
  choose t ht y hy using hrep
  have hexp : ∀ (i : ℕ) (g : Γ),
      g = ∑ j ∈ Finset.range i, p ^ j • t (y^[j] g) + p ^ i • y^[i] g := by
    intro i
    induction i with
    | zero => intro g; simp
    | succ i ih =>
      intro g
      have h1 := hy (y^[i] g)
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc,
        ← smul_add, ← h1]
      exact ih g
  refine ⟨fun g j => ⟨t (y^[j] g), ht _⟩, fun g hg g' hg' hΦ => ?_⟩
  have hsum : ∑ j ∈ Finset.range (m.factorization p), p ^ j • t (y^[j] g) =
      ∑ j ∈ Finset.range (m.factorization p), p ^ j • t (y^[j] g') := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := congrArg Subtype.val (congrFun hΦ ⟨j, Finset.mem_range.1 hj⟩)
    simp only at this
    rw [this]
  have e : g - g' = p ^ m.factorization p •
      (y^[m.factorization p] g - y^[m.factorization p] g') := by
    conv_lhs => rw [hexp (m.factorization p) g, hexp (m.factorization p) g', hsum]
    rw [smul_sub]
    abel
  exact sub_eq_zero.1
    (eq_zero_of_mem_primary_of_eq_nsmul_val hp hm hmΓ (B0182.primary_sub_mem hg hg') e)

theorem card_primary_le_of_residues_val {Γ : Type*} [AddCommGroup Γ] {m p : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0) {T : Set Γ} (hT : T.Finite)
    (hrep : ∀ g : Γ, ∃ t ∈ T, ∃ y : Γ, g = t + p • y) :
    Nat.card (primary Γ p) ≤ Nat.card T ^ m.factorization p := by
  obtain ⟨Φ, hΦ⟩ := exists_injOn_primary_of_residues_val hp hm hmΓ hrep
  have _ : Finite T := hT.to_subtype
  calc Nat.card (primary Γ p) ≤ Nat.card (Fin (m.factorization p) → T) :=
        Nat.card_le_card_of_injective (fun g => Φ g.1) fun g g' h => Subtype.ext (hΦ g.2 g'.2 h)
    _ = Nat.card T ^ m.factorization p := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (m.factorization p)),
          Fintype.card_fin]

theorem exists_surjective_fun_zmod_prime_of_card_gt {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {m p N : ℕ} [hp : Fact p.Prime] (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0)
    (hcard : p ^ (m.factorization p * (N - 1)) < Nat.card (primary Γ p)) :
    ∃ ψ : Γ →+ (Fin N → ZMod p), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) p).range with hK
  have : Module (ZMod p) (Γ ⧸ K) := QuotientAddGroup.zmodModule (n := p) fun x => ⟨x, rfl⟩
  have : Finite (Γ ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
  have : Fintype (Γ ⧸ K) := Fintype.ofFinite _
  have hle : Nat.card (primary Γ p) ≤ Nat.card (Γ ⧸ K) ^ m.factorization p := by
    refine (card_primary_le_of_residues_val hp.out hm hmΓ (Set.finite_range _)
      (B0182.residues_of_quotient p)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← Set.image_univ]
    exact (Nat.card_image_le Set.finite_univ).trans (by rw [Nat.card_univ])
  have hNd : N ≤ Module.finrank (ZMod p) (Γ ⧸ K) := by
    by_contra hlt
    push Not at hlt
    have hV : Nat.card (Γ ⧸ K) = p ^ Module.finrank (ZMod p) (Γ ⧸ K) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h1 : Nat.card (Γ ⧸ K) ^ m.factorization p ≤ p ^ (m.factorization p * (N - 1)) := by
      rw [hV, ← pow_mul]
      refine Nat.pow_le_pow_right hp.out.pos ?_
      exact (Nat.mul_le_mul_right _ (by omega :
        Module.finrank (ZMod p) (Γ ⧸ K) ≤ N - 1)).trans (le_of_eq (Nat.mul_comm _ _))
    exact lt_irrefl _ (hcard.trans_le (hle.trans h1))
  let b := Module.finBasis (ZMod p) (Γ ⧸ K)
  refine ⟨((LinearMap.funLeft (ZMod p) (ZMod p) (Fin.castLE hNd)).comp
    b.equivFun.toLinearMap).toAddMonoidHom.comp (QuotientAddGroup.mk' K), ?_⟩
  exact ((LinearMap.funLeft_surjective_of_injective (R := ZMod p) (M := ZMod p) _
    (Fin.castLE_injective hNd)).comp
    b.equivFun.surjective).comp (QuotientAddGroup.mk'_surjective K)

theorem exists_surjective_fun_zmod_prime_sq_of_card_gt {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {m p N : ℕ} [hp : Fact p.Prime] (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0)
    (hv : 1 ≤ m.factorization p)
    (hcard : p ^ ((m.factorization p - 1) * (N - 1)) < Nat.card ((p • ·) '' primary Γ p)) :
    ∃ ψ : Γ →+ (Fin N → ZMod (p ^ 2)), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpm : p ∣ m := Nat.dvd_of_factorization_pos (by omega)
  have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.out.pos
  have hfac : (m / p).factorization p = m.factorization p - 1 := by
    rw [Nat.factorization_div hpm, Finsupp.tsub_apply, hp.out.factorization_self]
  set K := (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range with hK
  have : Finite (Γ ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
  set U := (nsmulAddMonoidHom (α := Γ ⧸ K) p).range with hU
  have : Module (ZMod p) U := AddCommGroup.zmodModule (B0182.nsmul_range_nsmul_eq_zero p)
  have : Fintype U := Fintype.ofFinite _
  have hNd : N ≤ Module.finrank (ZMod p) U := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := B0182.residues_of_nsmul_range (Γ := Γ) p
    have hmP : ∀ g : (nsmulAddMonoidHom (α := Γ) p).range, (m / p) • g = 0 := by
      intro g
      obtain ⟨y, hy⟩ := g.2
      apply Subtype.ext
      show (m / p) • (g : Γ) = 0
      rw [← hy]
      show (m / p) • p • y = 0
      rw [← mul_smul, Nat.div_mul_cancel hpm, hmΓ]
    have h1 := card_primary_le_of_residues_val hp.out hm' hmP (Set.finite_range r) hr
    rw [hfac] at h1
    have h2 : Nat.card (Set.range r) ≤ Nat.card U := by
      rw [← Set.image_univ]
      exact (Nat.card_image_le Set.finite_univ).trans (by rw [Nat.card_univ])
    have hfinP : (primary (nsmulAddMonoidHom (α := Γ) p).range p).Finite :=
      Set.toFinite _
    have h3 : Nat.card ((p • ·) '' primary Γ p) ≤
        Nat.card (primary (nsmulAddMonoidHom (α := Γ) p).range p) :=
      (Nat.card_mono (hfinP.image Subtype.val) (B0182.image_nsmul_primary_subset p)).trans
        (Nat.card_image_le hfinP)
    have hV : Nat.card U = p ^ Module.finrank (ZMod p) U := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h4 : Nat.card U ^ (m.factorization p - 1) ≤
        p ^ ((m.factorization p - 1) * (N - 1)) := by
      rw [hV, ← pow_mul]
      refine Nat.pow_le_pow_right hp.out.pos ?_
      exact (Nat.mul_le_mul_right _ (by omega :
        Module.finrank (ZMod p) U ≤ N - 1)).trans (le_of_eq (Nat.mul_comm _ _))
    have h5 := Nat.pow_le_pow_left h2 (m.factorization p - 1)
    exact lt_irrefl _ (hcard.trans_le (h3.trans (h1.trans (h5.trans h4))))
  let b := Module.finBasis (ZMod p) U
  have hx : ∀ n : Fin N, ∃ z : Γ,
      (QuotientAddGroup.mk (p • z) : Γ ⧸ K) = b (Fin.castLE hNd n) := by
    intro n
    obtain ⟨v, hv⟩ := (b (Fin.castLE hNd n)).2
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨z, (QuotientAddGroup.mk_nsmul _ z p).trans hv⟩
  choose x hx using hx
  obtain ⟨ψ, hψ⟩ := B0182.exists_surjective_finsupp_of_independent x
    (B0182.independent_of_quotient (fun n => (b (Fin.castLE hNd n) : Γ ⧸ K))
      (B0182.dvd_of_linearIndependent_subgroup
        (b.linearIndependent.comp _ (Fin.castLE_injective hNd)))
      x hx)
  let φ := Finsupp.linearEquivFunOnFinite (ZMod (p ^ 2)) (ZMod (p ^ 2)) (Fin N)
  exact ⟨φ.toLinearMap.toAddMonoidHom.comp ψ, φ.surjective.comp hψ⟩

end P0066
