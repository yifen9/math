import P0007Decoder.Theorems

namespace P0007Decoder

open B0003 B0003.Statements

theorem cor_binary (n s m : ℕ) (F : CNF) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hs : (n - 1) * s.choose 2 < 2 ^ m) (hF : Exact3 n F) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (coord : K → Fin m → Bool)
      (elems : List K), Fintype.card K = 2 ^ m ∧
      (∀ O : Oracle, ((isolateRun n F (fieldTests n m elems coord)).run O []).2.length ≤
        4 ^ m * (256 * (n + m * (n + 1)) *
          gadgetSize (n + m * (n + 1)) (F.length + m * (4 * n + 8)) ^ 4)) ∧
      (∀ (O : Oracle) (y : Fin n → Bool),
        ((isolateRun n F (fieldTests n m elems coord)).run O []).1 = some y → Solution n F y) ∧
      (∀ O : Oracle, (∃ x, Solution n F x) →
        (Finset.univ.filter (fun x : Fin n → Bool => holds (ext x) F = true)).card ≤ s →
        (∀ e ∈ ((isolateRun n F (fieldTests n m elems coord)).run O []).2, Legal e) →
        ∃ y, ((isolateRun n F (fieldTests n m elems coord)).run O []).1 = some y) := by
  obtain ⟨K, _, _, _, coord, hK, hadd, hinj⟩ := BinaryField_holds m hm
  obtain ⟨h1, h2, h3⟩ := R0010 K n m s F Finset.univ.toList coord hn hF
    (fun a => Finset.mem_toList.2 (Finset.mem_univ a)) (Finset.nodup_toList _) hadd hinj
    (hK ▸ hs)
  refine ⟨K, inferInstance, inferInstance, inferInstance, coord, Finset.univ.toList, hK,
    fun O => ?_, h2, h3⟩
  have h4 : Fintype.card K ^ 2 = 4 ^ m := by rw [hK, ← pow_mul, mul_comm, pow_mul]; norm_num
  exact h4 ▸ h1 O

end P0007Decoder
