module

public import B0143

public section

universe u

namespace P0036Incidence

open B0143 B0143.BravermanHe

theorem thm_incidence : Statements.BravermanHeCertificateRate.{u} := B0143.R0351

theorem thm_incidence_scalar : certificateNetwork.CertifiesRate (GaloisField 3 2) 1 1 :=
  (B0143.R0351.{0}).1

theorem thm_incidence_char_zero : ∀ (K : Type u) [Field K] [CharZero K],
    certificateNetwork.linearCertificateRate K ≤ 372 / 415 :=
  thm_incidence.2

end P0036Incidence
