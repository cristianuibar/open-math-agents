import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R2
-- Credit: @cristianuibar
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 ∧ ∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 → r ∈ n.primeFactors.erase 2)

open OMA.R_Erdos1052_erdos_1052_R2

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hprod := prod_eq_two_mul h
  have hn0 : n ≠ 0 := h.2.ne'
  by_contra hnd
  have ha : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
  have hv : n.primeFactors.card ≤ (2 * n).factorization 2 := by
    rw [← hprod, Nat.factorization_prod_apply (fun _ _ => by positivity), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro p hp
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (by
        rintro rfl
        exact hnd (Nat.dvd_of_mem_primeFactors hp))).pow
    have htwo : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm]
      exact even_iff_two_dvd.mp (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hodd))
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).1 htwo
  have hfac : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, ha]
  have hcard : n.primeFactors.card ≤ 1 := by simpa [hfac] using hv
  rcases Nat.eq_zero_or_pos n.primeFactors.card with hempty | hpos
  · have : n.primeFactors = ∅ := Finset.card_eq_zero.mp hempty
    rw [this, Finset.prod_empty] at hprod
    omega
  · have hone : n.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    have hp' : p ∈ n.primeFactors := by simp [hp]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
    have he : 0 < n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).1 (Nat.dvd_of_mem_primeFactors hp')
    have hpow_eq : p ^ n.factorization p = n := by
      have hself := prod_primeFactors_pow_self hn0
      rw [hp, Finset.prod_singleton] at hself
      exact hself
    have hprod' : 1 + p ^ n.factorization p = 2 * n := by simpa [hp] using hprod
    have hlin : 1 + n = 2 * n := by rwa [hpow_eq] at hprod'
    have hn1 : n = 1 := by omega
    have hge : 2 ≤ n := by
      have : 2 ≤ p ^ n.factorization p := (Nat.Prime.two_le hpp).trans (Nat.le_pow he)
      rwa [hpow_eq] at this
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n hn
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).1 h2
  set a := n.factorization 2
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hdivProd : 1 + 2 ^ a ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hdiv2n : 1 + 2 ^ a ∣ 2 * n := by rwa [hprod] at hdivProd
  have heven : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hodd : Odd (1 + 2 ^ a) := by
    rw [add_comm]
    exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr heven)
  have hcop2 : Nat.Coprime (1 + 2 ^ a) 2 := hodd.coprime_two_right
  have hdivn : 1 + 2 ^ a ∣ n := hcop2.dvd_of_dvd_mul_left hdiv2n
  have hpow : 2 ^ a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).2 (le_rfl : a ≤ a)
  have hsplit : n = 2 ^ a * (n / 2 ^ a) := (Nat.mul_div_cancel' hpow).symm
  have hcopA : Nat.Coprime (1 + 2 ^ a) (2 ^ a) := by
    rw [Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  refine ⟨?_, ?_⟩
  · rw [hsplit] at hdivn
    exact hcopA.dvd_of_dvd_mul_left hdivn
  · intro r hr hrd
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hrd)
    have hrn : r ∣ n := dvd_trans hrd hdivn
    exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩
