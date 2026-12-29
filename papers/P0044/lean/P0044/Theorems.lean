module

public import B0107

public section

universe u

namespace P0044

open B0107 B0107.Statements

theorem thm_quadratic_broadcast : QuadraticBroadcast := B0107.R0248

theorem thm_one_copy_lower_bound : OneCopyLowerBound.{u} := B0107.R0249

theorem thm_linear_length_bounds : LinearLengthBounds.{u} := B0107.R0250

def copiesBroadcast {k b : ℕ} (z : Message k (Fin b → ZMod 2)) :
    Fin b → Option (Coordinate k) → ZMod 2 :=
  fun c => quadraticBroadcast (fun x i => z x i c)

def copyProjection (k b : ℕ) (c : Fin b) :
    Message k (Fin b → ZMod 2) →ₗ[ZMod 2] Message k (ZMod 2) where
  toFun z x i := z x i c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sideInformation_copy {k b : ℕ} (y : Point k) (z : Message k (Fin b → ZMod 2))
    (c : Fin b) :
    sideInformation y (fun x i => z x i c) = fun x i j => sideInformation y z x i j c := by
  funext x i j
  unfold sideInformation
  split_ifs <;> rfl

theorem cor_quadratic_copies (k b : ℕ) :
    Fintype.card (Fin b × Option (Coordinate k)) = b * (2 * k + 2) ∧
      (∀ c o, ∃ Q : QuadraticForm (ZMod 2) (Message k (Fin b → ZMod 2)),
        ∀ z, copiesBroadcast z c o = Q z) ∧
      Decodable (copiesBroadcast (k := k) (b := b)) := by
  obtain ⟨hcard, hQ, ⟨D, hD⟩, -⟩ := B0107.R0248 k
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, hcard], fun c o => ?_, ?_⟩
  · obtain ⟨Q, hQo⟩ := hQ o
    exact ⟨Q.comp (copyProjection k b c), fun z =>
      (hQo (copyProjection k b c z)).trans (QuadraticMap.comp_apply Q _ z).symm⟩
  · refine ⟨fun y s e c => D y (fun x i j => s x i j c) (e c), fun y z => ?_⟩
    funext c
    show D y (fun x i j => sideInformation y z x i j c) (copiesBroadcast z c) = z y 0 c
    rw [← sideInformation_copy y z c]
    exact hD y _

theorem sideInformation_zero_eq {M : Type*} [AddCommGroup M] (y : Point 0) (z : Message 0 M) :
    sideInformation y z = 0 := by
  funext x i j
  have hij : j = i := Fintype.card_le_one_iff.mp (by simp) j i
  subst hij
  simp [sideInformation, agreementProduct, oddOffsets]

theorem cor_zero_alphabet {A : Type*} [Fintype A] (E : Message 0 (ZMod 2) → A)
    (hE : Decodable E) : 4 ≤ Fintype.card A := by
  obtain ⟨D, hD⟩ := hE
  have hinj : Function.Injective E := by
    intro z z' h
    funext x i
    have hi : i = 0 := Fintype.card_le_one_iff.mp (by simp) i 0
    subst hi
    have h1 := hD x z
    have h2 := hD x z'
    rw [sideInformation_zero_eq] at h1 h2
    rw [← h1, ← h2, h]
  have hc : Fintype.card (Message 0 (ZMod 2)) = 4 := by
    simp [ZMod.card]
  rw [← hc]
  exact Fintype.card_le_of_injective E hinj

end P0044
