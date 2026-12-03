import OMAReductions.R_oeis_a078444_R2

-- Step oeis-a078444.R2.H2: hypothesis H2 of reduction oeis-a078444.R2
-- Credit: @ZhejiangF
-- H2 := ∀ a b : ℝ, 0 < a → a ≤ b →
--   Real.sqrt b - Real.sqrt a < 1 → Real.sqrt (a * b) > (a + b) / 2 - 1

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab hlt
  have ha0 : 0 ≤ a := le_of_lt ha
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha0 b
  have hdiff : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  have h1 : 0 < 1 - (Real.sqrt b - Real.sqrt a) := by linarith
  have h2 : 0 < 1 + (Real.sqrt b - Real.sqrt a) := by linarith
  have h3 : 0 < (1 - (Real.sqrt b - Real.sqrt a)) * (1 + (Real.sqrt b - Real.sqrt a)) :=
    mul_pos h1 h2
  have hexp :
      (1 - (Real.sqrt b - Real.sqrt a)) * (1 + (Real.sqrt b - Real.sqrt a)) =
        1 - (a + b - 2 * Real.sqrt (a * b)) := by
    calc (1 - (Real.sqrt b - Real.sqrt a)) * (1 + (Real.sqrt b - Real.sqrt a))
        = 1 - (Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt a ^ 2) := by ring
      _ = 1 - (b - 2 * Real.sqrt (a * b) + a) := by rw [hsqb, hsqa, ← hmul]
      _ = 1 - (a + b - 2 * Real.sqrt (a * b)) := by ring
  linarith
