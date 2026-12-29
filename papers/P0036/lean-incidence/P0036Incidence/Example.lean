module

public import B0143.BravermanHe.Main
public import B0143.BravermanHe.Facts
public import B0073.BravermanHe.Facts
public import P0036Incidence.Cut
public import P0036Incidence.Flow
public import P0036Incidence.Restrict
public import P0036Incidence.Extend

@[expose] public section

universe u

namespace P0036Incidence

open B0073 B0073.BravermanHe B0143 B0143.BravermanHe Finset
open scoped ENNReal

theorem certificateEnds_eq_table (q : ℕ) :
    certificateEnds q =
      (vertex (incidenceTable.getD q (0, 0)).1, vertex (incidenceTable.getD q (0, 0)).2) := by
  unfold certificateEnds
  rw [incidences_eq]

def side : certificateNetwork.V → Bool :=
  fun v : Fin 182 => decide (v = 54)

theorem card_separated_side :
    (univ.filter fun i : certificateNetwork.S =>
      side (certificateNetwork.src i) ≠ side (certificateNetwork.snk i)).card = 5 := by
  show (univ.filter fun i : {q : Fin 910 // q.val ∈ sessionIncidences} =>
    decide ((certificateEnds i.1.val).1 = 54) ≠ decide ((certificateEnds i.1.val).2 = 54)).card = 5
  simp only [certificateEnds_eq_table]
  decide +kernel

theorem card_crossing_side :
    (univ.filter fun e : certificateNetwork.E =>
      side (certificateNetwork.ends e).1 ≠ side (certificateNetwork.ends e).2).card = 5 := by
  show (univ.filter fun e : {q : Fin 910 // q.val ∉ sessionIncidences} =>
    decide ((certificateEnds e.1.val).1 = 54) ≠ decide ((certificateEnds e.1.val).2 = 54)).card = 5
  simp only [certificateEnds_eq_table]
  decide +kernel

theorem certificate_cut (K : Type*) [Field K] {k n : ℕ}
    (h : certificateNetwork.CertifiesRate K k n) : 5 * k ≤ 5 * n := by
  have hb := cut_bound certificateNetwork side h.some
  have hs : ∑ e ∈ univ.filter (fun e : certificateNetwork.E =>
      side (certificateNetwork.ends e).1 ≠ side (certificateNetwork.ends e).2),
      certificateNetwork.cap e * n = 5 * n := by
    rw [Finset.sum_eq_card_nsmul (f := fun e => certificateNetwork.cap e * n) (b := 1 * n)
      fun _ _ => rfl,
      card_crossing_side, smul_eq_mul, one_mul]
  rw [card_separated_side, hs] at hb
  omega

theorem one_le_linearCertificateRate {N : B0082.Network} {K : Type*} [Field K] {m : ℕ}
    (hm : 0 < m) (h : N.CertifiesRate K m m) : 1 ≤ N.linearCertificateRate K := by
  unfold B0082.Network.linearCertificateRate
  refine le_iSup_of_le m (le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le h ?_)))
  exact (ENNReal.div_self (by exact_mod_cast hm.ne') (by simp)).ge

theorem certificateRate_le_one (K : Type*) [Field K] :
    certificateNetwork.linearCertificateRate K ≤ 1 := by
  unfold B0082.Network.linearCertificateRate
  refine iSup_le fun k => iSup_le fun n => iSup_le fun _ => iSup_le fun h => ?_
  have hkn : k ≤ n := by
    have := certificate_cut K h
    omega
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact_mod_cast hkn

theorem certifiesRate_zmod_three :
    certificateNetwork.CertifiesRate (ZMod 3) (1 * 2) (1 * 2) :=
  certifiesRate_restrict
    (Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 2) (GaloisField.finrank 3 (by norm_num)))
    certificate_certifiesRate

theorem sum_cap_certificate : ∑ e, (certificateNetwork.cap e : ℝ) = 744 := by
  rw [Finset.sum_eq_card_nsmul (f := fun e => (certificateNetwork.cap e : ℝ))
    (b := ((1 : ℕ) : ℝ)) fun _ _ => rfl,
    Finset.card_univ, card_certificate_edges, nsmul_eq_mul]
  norm_num

theorem flowRate_le : B0073.Network.fractionalFlowRate certificateNetwork ≤ 372 / 415 := by
  unfold B0073.Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun hf => ?_
  obtain ⟨f, hf⟩ := hf
  have h := flow_mul_card_le certificateNetwork (by norm_num : 2 ≤ 6)
    certificate_cycle_length_ge_six hf
  rw [card_certificate_sessions, sum_cap_certificate] at h
  have hr : r ≤ 372 / 415 := by
    push_cast at h
    linarith
  calc ENNReal.ofReal r ≤ ENNReal.ofReal (372 / 415) := ENNReal.ofReal_le_ofReal hr
    _ = 372 / 415 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp

theorem cor_example :
    B0073.Network.fractionalFlowRate certificateNetwork ≤ 372 / 415 ∧
      certificateNetwork.linearCertificateRate (GaloisField 3 2) = 1 ∧
      ∀ (K : Type u) [Field K] (k n : ℕ), certificateNetwork.CertifiesRate K k n → k ≤ n :=
  ⟨flowRate_le,
    le_antisymm (certificateRate_le_one _) (one_le_linearCertificateRate one_pos
      certificate_certifiesRate),
    fun K _ _ _ h => by
      have := certificate_cut K h
      omega⟩

theorem cor_char_three :
    ∀ (K : Type u) [Field K] [CharP K 3], certificateNetwork.linearCertificateRate K = 1 :=
  fun K _ _ => le_antisymm (certificateRate_le_one K)
    (one_le_linearCertificateRate (by norm_num : 0 < 1 * 2)
      (certifiesRate_extend (ZMod.castHom (dvd_refl 3) K) certifiesRate_zmod_three))

end P0036Incidence
