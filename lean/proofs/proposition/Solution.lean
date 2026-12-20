import Target
import WeightFormula

open WeightSpan

theorem wishpool_solution : wishpool_target_prop := by
  intro d _ w hw
  let a := min w (d-w)
  let b := max w (d-w)
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have habd : a+b=d := by
    rcases le_total w (d - w) with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
      omega
    · simp only [a, b, min_eq_right h, max_eq_left h]
      omega
  change (Module.finrank ℂ (Submodule.span ℂ (Set.range (traceCoordinates d w))) : ℚ) =
    if a%2=0 then
      1 + (d:ℚ) * ((a/2:ℕ)-1:ℚ) * (a/2:ℕ) / 2 -
        2 * ((a/2:ℕ)-1:ℚ) * (a/2:ℕ) * (2*(a/2:ℕ)-1:ℚ) / 3 +
        (a/2:ℕ) * (d/2:ℕ) - 2 * ((a/2:ℕ):ℚ)^2 + (a/2:ℕ)
    else
      1 + (d:ℚ) * (a/2:ℕ) * ((a/2:ℕ)+1:ℚ) / 2 -
        2 * (a/2:ℕ) * ((a/2:ℕ)+1:ℚ) * (2*(a/2:ℕ)+1:ℚ) / 3
  rw [tensor_coordinate_dim, weightCoordinates_dim, weightCard_small d w hw]
  change ((1 + Nat.card (Exponents a b) : ℕ) : ℚ) = _
  rw [Nat.cast_add, Nat.cast_one]
  by_cases h : a%2=0
  · rw [ite_eq_left h]
    have ha : 2*(a/2)=a := by omega
    have h1 := exponents_card_even (a/2) b (ha.symm ▸ hab)
    rw [ha, habd] at h1
    linarith only [h1]
  · rw [ite_eq_right h]
    have ha : 2*(a/2)+1=a := by omega
    have h1 := exponents_card_odd (a/2) b (ha.symm ▸ hab)
    rw [ha, habd] at h1
    linarith only [h1]
