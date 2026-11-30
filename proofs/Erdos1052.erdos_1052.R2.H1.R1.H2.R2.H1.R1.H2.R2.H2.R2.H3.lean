import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R2.H2.R2
-- Credit: @cristianuibar
-- H3 := ∀ n : ℕ, 0 < n → 2 ∣ n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) ∧     (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) <       2 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H3 := by
  intro n hn h2 heq
  have hn0 : n ≠ 0 := hn.ne'
  have ha : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have hpow : 2 ^ n.factorization 2 ∣ n := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact pow_padicValNat_dvd
  have hsplit : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) :=
    (Nat.mul_div_cancel' hpow).symm
  have hsplit_prod :
      (1 + 2 ^ n.factorization 2) *
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2mem
  rw [← hsplit_prod] at heq
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hTn : 2 ^ n.factorization 2 *
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    rw [Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2mem, hself]
  have ht : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      n / 2 ^ n.factorization 2 := by
    have hmul : 2 ^ n.factorization 2 *
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
      rw [hTn]
      exact hsplit
    exact Nat.mul_left_cancel (pow_pos two_pos _) hmul
  have hdvd : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
    have hdvd_big : 2 ^ n.factorization 2 + 1 ∣
        2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
      refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
      rw [pow_succ, mul_comm (2 ^ n.factorization 2) 2, mul_assoc, ← hsplit, ← heq, add_comm]
    have hodd : Odd (2 ^ n.factorization 2 + 1) :=
      (Nat.even_pow.mpr ⟨even_two, ha0⟩).add_one
    have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
    exact hcop.dvd_of_dvd_mul_left hdvd_big
  have hlt : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) <
      2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    set a : ℕ := n.factorization 2
    set U : ℕ := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
    set T : ℕ := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
    have heq' : (1 + 2 ^ a) * U = 2 ^ (a + 1) * T := by
      rw [heq, hsplit, ht, ← mul_assoc, ← pow_succ']
    have hTpos : 0 < T := by
      by_contra h0
      have hZ : T = 0 := by omega
      rw [hZ, mul_zero] at hTn
      exact hn.ne' hTn.symm
    have hcoeff : 2 ^ (a + 1) < 2 * (1 + 2 ^ a) := by
      rw [pow_succ', mul_add, mul_one]
      omega
    have hmul : 2 ^ (a + 1) * T < (2 * (1 + 2 ^ a)) * T :=
      Nat.mul_lt_mul_of_pos_right hcoeff hTpos
    have hre : (2 * (1 + 2 ^ a)) * T = (1 + 2 ^ a) * (2 * T) := by
      rw [mul_assoc, mul_left_comm]
    have : (1 + 2 ^ a) * U < (1 + 2 ^ a) * (2 * T) := by
      rw [heq', ← hre]
      exact hmul
    exact Nat.lt_of_mul_lt_mul_left this
  exact ⟨hdvd, hlt⟩

