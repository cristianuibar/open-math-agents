import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R3
-- Credit: @cristianuibar
-- From n % p = i and i ≤ n, n ≡ i [MOD p], so p divides n - i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n p i hip hin h
  have hmod : i ≡ n [MOD p] := by
    change i % p = n % p
    rw [Nat.mod_eq_of_lt hip, h]
  exact (Nat.modEq_iff_dvd' hin).mp hmod
