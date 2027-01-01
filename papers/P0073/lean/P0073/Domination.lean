module

public import P0073.Homology
public import Mathlib.Algebra.Group.Subgroup.Finsupp

@[expose] public noncomputable section

namespace P0073

open B0194 B0194.Statements Filter Topology MonoidAlgebra

universe u

def divisionAugmentation (F Q : Type*) [DivisionRing F] [Group Q] : MonoidAlgebra F Q →+* F :=
  liftNCRingHom (RingHom.id F) (1 : Q →* F) fun _ _ => Commute.one_right _

theorem divisionAugmentation_single {F Q : Type*} [DivisionRing F] [Group Q] (g : Q) (a : F) :
    divisionAugmentation F Q (single g a) = a := by
  rw [divisionAugmentation, liftNCRingHom_single]
  simp

theorem divisionAugmentation_eq_sum {F Q : Type*} [DivisionRing F] [Group Q] [Fintype Q]
    (x : MonoidAlgebra F Q) : divisionAugmentation F Q x = ∑ g, x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, coeff_add]; simp [Finset.sum_add_distrib]
  | single g a => rw [divisionAugmentation_single, coeff_single]; simp

theorem divisionAugmentation_comp {F G Q : Type*} [DivisionRing F] [Group G] [Group Q]
    (π : G →* Q) :
    (divisionAugmentation F Q).comp (mapDomainRingHom F π) = divisionAugmentation F G := by
  apply MonoidAlgebra.ringHom_ext <;> intro <;>
    rw [RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single,
      divisionAugmentation_single, divisionAugmentation_single]

def twistHom {E F G : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    (θ : MonoidAlgebra E G →+* F) : G →* MonoidAlgebra F G where
  toFun g := single g (θ (single g 1))
  map_one' := by
    rw [← one_def, map_one]
    rfl
  map_mul' g h := by
    simp only [single_mul_single, ← map_mul, one_mul]

def untwist {E F G : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    (θ : MonoidAlgebra E G →+* F) : MonoidAlgebra E G →+* MonoidAlgebra F G :=
  liftNCRingHom ((singleOneRingHom (R := F) (M := G)).comp
    (θ.comp (singleOneRingHom (R := E) (M := G)))) (twistHom θ) fun x y => by
      change single 1 (θ (single 1 x)) * single y (θ (single y 1)) =
        single y (θ (single y 1)) * single 1 (θ (single 1 x))
      simp only [single_mul_single, one_mul, mul_one, ← map_mul]

theorem untwist_single {E F G : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    (θ : MonoidAlgebra E G →+* F) (g : G) (a : E) :
    untwist θ (single g a) = single g (θ (single g a)) := by
  rw [untwist, liftNCRingHom_single]
  change single 1 (θ (single 1 a)) * single g (θ (single g 1)) = _
  simp only [single_mul_single, one_mul, mul_one, ← map_mul]

theorem divisionAugmentation_untwist {E F G : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    (θ : MonoidAlgebra E G →+* F) : (divisionAugmentation F G).comp (untwist θ) = θ := by
  apply MonoidAlgebra.ringHom_ext <;> intro <;>
    rw [RingHom.comp_apply, untwist_single, divisionAugmentation_single]

theorem untwist_cyclicExpansion {E F G C : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    [Group C] (θ : MonoidAlgebra E G →+* F) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
    (b : Multiplicative ℤ →* C) (T : Finset H) {m n l s : ℕ} (A : H → Mat E m n)
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) :
    (cyclicExpansion χ b T A e f).map (untwist θ) =
      cyclicExpansion χ b T (fun g => (A g).map fun x => θ (single g.val x)) e f := by
  ext i j
  simp only [Matrix.map_apply, cyclicExpansion, map_sum, apply_ite (untwist θ), map_zero,
    untwist_single]

theorem untwist_subgroupSum {E F G : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    (θ : MonoidAlgebra E G →+* F) {H : Subgroup G} (T : Finset H) {m n : ℕ}
    (A : H → Mat E m n) :
    (subgroupSum T A).map (untwist θ) =
      subgroupSum T (fun g => (A g).map fun x => θ (single g.val x)) := by
  ext i j
  simp only [Matrix.map_apply, subgroupSum, map_sum, untwist_single]

theorem cyclicInvariant_untwist {E F G D : Type*} [DivisionRing E] [DivisionRing F] [Group G]
    [DivisionRing D] (θ : MonoidAlgebra E G →+* F) (ρ : SylvesterRank D)
    (ψ : MonoidAlgebra F G →+* D) {H : Subgroup G} {χ : H →* Multiplicative ℤ}
    (h : CyclicInvariant (ρ.comap ψ) χ) : CyclicInvariant (ρ.comap (ψ.comp (untwist θ))) χ := by
  intro C _ _ b T m n A l s e f
  have h1 := h C b T m n (fun g => (A g).map fun x => θ (single g.val x)) l s e f
  rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank] at h1 ⊢
  rw [RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_map, untwist_cyclicExpansion,
    untwist_subgroupSum]
  exact h1

theorem zsmul_eq_val_nsmul {V : Type*} [AddCommGroup V] (p : ℕ) [NeZero p] (w : V)
    (hw : p • w = 0) (z : ℤ) : z • w = (z : ZMod p).val • w := by
  have h1 : ((z : ZMod p).val : ℤ) = z % p := ZMod.val_intCast z
  have h2 : ((p : ℤ) * (z / p)) • w = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hw, zsmul_zero]
  rw [← natCast_zsmul, h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv z p]
  rw [add_zsmul, h2, add_zero]

theorem rowRank_augmentation_le {F Q : Type*} [DivisionRing F] [Group Q] [Fintype Q] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hQ : IsPGroup p Q) {m n : ℕ} (B : Mat (MonoidAlgebra F Q) m n) :
    (rowRank (B.map (divisionAugmentation F Q)) : ℝ) ≤ regularRank B := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ :=
    exists_linearIndependent' (K := F) (B.map (divisionAugmentation F Q))
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hr : rowRank (B.map (divisionAugmentation F Q)) = Fintype.card κ := by
    unfold rowRank
    rw [← hsp, finrank_span_eq_card hli]
  let v : κ × Q → Fin n × Q → F := fun i j => (B (a i.1) j.1).coeff (i.2 * j.2⁻¹)
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    obtain ⟨i0, hi0⟩ := not_forall.mp hne
    let act : Q → (κ × Q → F) → (κ × Q → F) := fun q w i => w (i.1, i.2 * q)
    let actHom : Q → (κ × Q → F) →+ (κ × Q → F) := fun q =>
      { toFun := act q, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let L : (κ × Q → F) →+ (Fin n × Q → F) :=
      { toFun := fun w => ∑ i, w i • v i
        map_zero' := by simp
        map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib] }
    have hK : ∀ q, ∀ w ∈ L.ker, act q w ∈ L.ker := by
      intro q w hw
      rw [AddMonoidHom.mem_ker] at hw ⊢
      change ∑ i, w i • v i = 0 at hw
      change ∑ i, act q w i • v i = 0
      funext j
      have h0 := congrFun hw (j.1, j.2 * q)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr (Equiv.mulRight q)) _ _ fun i => ?_
      change w (i.1, i.2 * q) * (B (a i.1) j.1).coeff (i.2 * j.2⁻¹) =
        w (i.1, i.2 * q) * (B (a i.1) j.1).coeff (i.2 * q * (j.2 * q)⁻¹)
      rw [show i.2 * q * (j.2 * q)⁻¹ = i.2 * j.2⁻¹ by group]
    let S := AddSubgroup.closure (Set.range fun q => act q c)
    have hcK : c ∈ L.ker := AddMonoidHom.mem_ker.mpr hc
    have hSK : S ≤ L.ker := (AddSubgroup.closure_le _).mpr (by
      rintro _ ⟨q, rfl⟩
      exact hK q c hcK)
    have hSinv : ∀ q, ∀ w ∈ S, act q w ∈ S := by
      intro q w hw
      have h1 : actHom q w ∈ S.map (actHom q) := AddSubgroup.mem_map_of_mem _ hw
      rw [AddMonoidHom.map_closure] at h1
      refine AddSubgroup.closure_mono ?_ h1
      rintro _ ⟨_, ⟨q', rfl⟩, rfl⟩
      exact ⟨q * q', funext fun i => by
        change c (i.1, i.2 * (q * q')) = c (i.1, i.2 * q * q')
        rw [mul_assoc]⟩
    have hp : ∀ w : κ × Q → F, p • w = 0 := fun w => by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, Pi.zero_apply]
    have hfin : (S : Set (κ × Q → F)).Finite := by
      refine (Set.finite_range fun f : Q → ZMod p => ∑ q, (f q).val • act q c).subset ?_
      intro w hw
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.mp hw
      exact ⟨fun q => (z q : ZMod p), Finset.sum_congr rfl fun q _ =>
        (zsmul_eq_val_nsmul p _ (hp _) (z q)).symm⟩
    have : Finite S := hfin.to_subtype
    have hcS : c ∈ S := AddSubgroup.subset_closure ⟨1, funext fun i => by
      change c (i.1, i.2 * 1) = c i
      rw [mul_one]⟩
    have hcard : p ∣ Nat.card S := by
      have h2 : 1 < Nat.card S := by
        rw [Finite.one_lt_card_iff_nontrivial]
        refine ⟨⟨⟨c, hcS⟩, 0, fun h => hi0 ?_⟩⟩
        exact congrArg (fun s : S => s.1 i0) h
      have hl := Nat.minFac_prime (ne_of_gt h2)
      have := Fact.mk hl
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (Nat.card S).minFac (Nat.minFac_dvd _)
      have hd : addOrderOf x ∣ p :=
        addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext (by simpa using hp x.1))
      rw [hx] at hd
      rw [← (Nat.prime_dvd_prime_iff_eq hl (Fact.out : p.Prime)).mp hd]
      exact Nat.minFac_dvd _
    let _ : MulAction Q S :=
      { smul := fun q s => ⟨act q s.1, hSinv q s.1 s.2⟩
        one_smul := fun s => Subtype.ext (funext fun i => by
          change s.1 (i.1, i.2 * 1) = s.1 i
          rw [mul_one])
        mul_smul := fun q q' s => Subtype.ext (funext fun i => by
          change s.1 (i.1, i.2 * (q * q')) = s.1 (i.1, i.2 * q * q')
          rw [mul_assoc]) }
    have h0 : (0 : S) ∈ MulAction.fixedPoints Q S := fun _ => Subtype.ext rfl
    obtain ⟨b, hb, hne0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hcard h0
    have hfix : ∀ k x, b.1 (k, x) = b.1 (k, 1) := fun k x => by
      have h := congrArg (fun s : S => s.1 (k, 1)) (MulAction.mem_fixedPoints.mp hb x)
      change b.1 (k, 1 * x) = b.1 (k, 1) at h
      rwa [one_mul] at h
    have hsum : ∑ k, b.1 (k, 1) • (B.map (divisionAugmentation F Q) ∘ a) k = 0 := by
      funext j
      have h := congrFun (AddMonoidHom.mem_ker.mp (hSK b.2)) (j, 1)
      change (∑ i, b.1 i • v i) (j, 1) = 0 at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_prod_type] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      change b.1 (k, 1) * divisionAugmentation F Q (B (a k) j) = _
      rw [divisionAugmentation_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change b.1 (k, 1) * (B (a k) j).coeff x = b.1 (k, x) * (B (a k) j).coeff (x * 1⁻¹)
      rw [hfix k x, inv_one, mul_one]
    have hd0 := Fintype.linearIndependent_iff.mp hli (fun k => b.1 (k, 1)) hsum
    apply hne0
    exact Subtype.ext (funext fun ⟨k, x⟩ => ((hfix k x).trans (hd0 k)).symm)
  have hle : Fintype.card κ * Fintype.card Q ≤ rowRank (regularArray B) := by
    rw [← Fintype.card_prod]
    unfold rowRank
    rw [← finrank_span_eq_card hv]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(a i.1, i.2), rfl⟩
  rw [regularRank_eq, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), hr]
  exact_mod_cast hle

theorem cor_p_group_domination {G E I : Type u} [Group G] [DivisionRing E] (p : ℕ)
    [Fact p.Prime] [CharP E p] (P : FiniteQuotientFamily G I) (l : Filter I) [l.NeBot]
    (h : P.Growing l) (hp : ∀ i, IsPGroup p (P.Q i)) (D : Type u) [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hφ : IsHughesFree E G D φ) (F : Type u) [DivisionRing F]
    (θ : MonoidAlgebra E G →+* F) {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    rowRank (A.map θ) ≤ rowRank (A.map φ) := by
  have : CharP F p :=
    charP_of_injective_ringHom (θ.comp (singleOneRingHom (R := E) (M := G))).injective p
  obtain ⟨hli, ⟨⟨D', _, φ', hφ'⟩, _⟩, hconv⟩ := thm_A G F I l P h
  have hlim := hconv D' φ' hφ' m n (A.map (untwist θ))
  have hle : (rowRank (A.map θ) : ℝ) ≤ rowRank ((A.map (untwist θ)).map φ') := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun i => ?_)
    have hθ : ∀ x, divisionAugmentation F (P.Q i)
        (MonoidAlgebra.mapDomain (P.π i) (untwist θ x)) = θ x := fun x => by
      have h1 := congrArg (fun f : MonoidAlgebra F G →+* F => f (untwist θ x))
        (divisionAugmentation_comp (F := F) (P.π i))
      have h2 := congrArg (fun f : MonoidAlgebra E G →+* F => f x) (divisionAugmentation_untwist θ)
      simp only [RingHom.comp_apply, mapDomainRingHom_apply] at h1 h2
      rw [h1, h2]
    have he : ((A.map (untwist θ)).map (MonoidAlgebra.mapDomain (P.π i))).map
        (divisionAugmentation F (P.Q i)) = A.map θ := Matrix.ext fun j k => hθ (A j k)
    have h3 := rowRank_augmentation_le p (hp i)
      ((A.map (untwist θ)).map (MonoidAlgebra.mapDomain (P.π i)))
    rwa [he] at h3
  have hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
        CyclicInvariant ((divisionRank D').comap (φ'.comp (untwist θ))) χ ∧
        CyclicInvariant ((divisionRank D).comap φ) χ := by
    intro H hH hg
    obtain ⟨χ, hχ⟩ := hli H hH hg
    exact ⟨χ, hχ, cyclicInvariant_untwist θ _ φ'
      (IsHughesFree.cyclicInvariant (φ := φ') (χ := χ) hφ' hg hχ),
      IsHughesFree.cyclicInvariant (φ := φ) (χ := χ) hφ hg hχ⟩
  have heq := rank_eq_of_common_cyclicInvariant (divisionRank D') (divisionRank D)
    (φ'.comp (untwist θ)) φ (divisionRank_faithful D') (divisionRank_isUnit D')
    (divisionRank_faithful D) (divisionRank_isUnit D) hc A
  rw [SylvesterRank.rank_eq_rowRank, SylvesterRank.rank_eq_rowRank] at heq
  have hm : (A.map (untwist θ)).map φ' = A.map (φ'.comp (untwist θ)) := by
    rw [Matrix.map_map]
    rfl
  rw [hm, heq] at hle
  exact_mod_cast hle

end P0073
