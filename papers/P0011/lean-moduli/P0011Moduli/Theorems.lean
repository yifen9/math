module

public import B0064

@[expose] public section

namespace P0011Moduli

open B0040 B0064

theorem thm_every_modulus : B0064.Statements.ReductionEveryModulus := B0064.R0135

theorem thm_separating_every_modulus : B0064.Statements.SeparatingSystemsEveryModulus :=
  B0064.R0136

theorem cor_reduceLin_odd_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (P : FinPres)
    (w : Word P.n) : reduceLin p P w = linOf p (reduce p.minFac P w) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by have := hp.two_le; omega⟩
  have h1 : (n + 3) / (n + 3).minFac = 1 := by rw [hp.minFac_eq, Nat.div_self hp.pos]
  have h' : ¬ 2 ≤ (n + 3) / (n + 3).minFac := by rw [h1]; omega
  calc reduceLin (n + 3) P w = linOf (n + 3) (primeSystem (n + 3) P w) := by
        rw [reduceLin, dite_eq_right h']
    _ = linOf (n + 3) (reduce (n + 3) P w) := rfl
    _ = linOf (n + 3) (reduce (n + 3).minFac P w) := by rw [hp.minFac_eq]

theorem cor_J_ne_one (m : ℕ) (hm : 2 ≤ m) (P : FinPres) (w : Word P.n) :
    IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB ≠ 1 ↔ P.word w ≠ 1 := by
  obtain ⟨h1, h2, -⟩ := thm_every_modulus m hm P w
  refine ⟨fun hJ hw => hJ (h1 hw), fun hw hJ => ?_⟩
  have h := h2 hw
  rw [hJ, orderOf_one] at h
  omega

theorem cor_J_survives (m : ℕ) (hm : 2 ≤ m) (P : FinPres) (w : Word P.n) :
    NontrivialInFiniteQuotient
        (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) ↔
      NontrivialInFiniteQuotient (P.word w) := by
  obtain ⟨-, -, h3, -, h5, -⟩ := thm_every_modulus m hm P w
  refine ⟨fun hJ => ?_, fun hw => ?_⟩
  · by_contra hw
    obtain ⟨F, _, _, φ, hφ⟩ := hJ
    exact hφ (h5 hw F φ)
  · obtain ⟨F, i1, i2, φ, hφ⟩ := h3 hw
    refine ⟨F, i1, i2, φ, fun h => ?_⟩
    rw [h, orderOf_one] at hφ
    omega

theorem cor_J_unitary (m : ℕ) (hm : 2 ≤ m) (P : FinPres) (w : Word P.n) :
    (∃ (d : ℕ) (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →*
        Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) ≠ 1) ↔
      NontrivialInFiniteQuotient (P.word w) := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := thm_every_modulus m hm P w
  refine ⟨fun hJ => ?_, fun hw => ?_⟩
  · obtain ⟨d, φ, hφ⟩ := hJ
    by_contra hw
    exact hφ (h6 hw d φ)
  · obtain ⟨d, φ, hφ⟩ := h4 hw
    refine ⟨d, φ, fun h => ?_⟩
    rw [h, orderOf_one] at hφ
    omega

theorem lem_prefix_action {H : Type*} [Group H] {P : FinPres} {w : Word P.n}
    {L R : P.Letter → H} {x : P.Pref w → H} (h : PrefixAction L R x) :
    ∃ (O : Set H) (ψ : P.Grp →* Equiv.Perm O),
      ψ (P.word w) = 1 → x ⟨w, P.w_mem_prefixes w⟩ = x (P.nilPref w) :=
  h.exists_perm_hom

end P0011Moduli
