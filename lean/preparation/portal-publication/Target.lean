import Mathlib

open scoped Matrix

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d → ∀ w : ℕ, w ≤ d →
    let weightWords := { i : Fin d → Fin 2 // (List.ofFn i).count 0 = w }
    let traceCoordinates (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
        (i : weightWords) : ℂ :=
      ((List.ofFn fun k : Fin d => A (i.val k)).prod).trace
    let smallerWeight := min w (d - w)
    let v : ℚ := ((smallerWeight / 2 : ℕ) : ℚ)
    let halfLength : ℚ := ((d / 2 : ℕ) : ℚ)
    let length : ℚ := (d : ℚ)
    (Module.finrank ℂ (Submodule.span ℂ (Set.range traceCoordinates)) : ℚ) =
      if smallerWeight % 2 = 0 then
        1 + length * (v - 1) * v / 2 - 2 * (v - 1) * v * (2 * v - 1) / 3 +
          v * halfLength - 2 * v ^ 2 + v
      else
        1 + length * v * (v + 1) / 2 - 2 * v * (v + 1) * (2 * v + 1) / 3
