import TraceNormal
import GradedSpan

open scoped BigOperators Matrix

namespace WeightSpan

noncomputable def scaleFirst (z : ℂ) (p : parameters) : parameters :=
  fun i => if i = 0 then z • p i else p i

noncomputable def scaleOperator (z : ℂ) : Module.End ℂ (parameters → ℂ) where
  toFun f p := f (scaleFirst z p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem word_scale (z : ℂ) (p : parameters) (l : List (Fin 2)) :
    word l (scaleFirst z p) = z^(l.count 0) • word l p := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change scaleFirst z p i * word l (scaleFirst z p) =
      z ^ ((i :: l).count 0) • (p i * word l p)
    rw [ih]
    fin_cases i
    · simp [scaleFirst, pow_succ, smul_smul, mul_comm]
    · simp [scaleFirst]

theorem traceWord_scale (z : ℂ) (n : ℕ) (i : Fin n → Fin 2) (p : parameters) :
    traceWord 2 2 n (scaleFirst z p) i =
      z^((List.ofFn i).count 0) * traceWord 2 2 n p i := by
  change ((List.ofFn (scaleFirst z p ∘ i)).prod).trace =
    z^((List.ofFn i).count 0) * ((List.ofFn (p ∘ i)).prod).trace
  rw [← List.map_ofFn, ← List.map_ofFn]
  change (word (List.ofFn i) (scaleFirst z p)).trace =
    z^((List.ofFn i).count 0) * (word (List.ofFn i) p).trace
  rw [word_scale, Matrix.trace_smul, smul_eq_mul]

def leftDegree (e : Fin 5 → ℕ) : ℕ := e 0 + 2 * e 2 + e 4
def rightDegree (e : Fin 5 → ℕ) : ℕ := e 1 + 2 * e 3 + e 4

theorem degree_split (e : Fin 5 → ℕ) : degree e = leftDegree e + rightDegree e := by
  unfold degree leftDegree rightDegree
  omega

theorem invariant_scale (z : ℂ) (p : parameters) :
    invariants (scaleFirst z p) =
      ![z, 1, z^2, 1, z] * invariants p := by
  ext j
  fin_cases j <;>
    simp [invariants, scaleFirst, Matrix.trace_smul, smul_eq_mul]

theorem delta_scale (z : ℂ) (p : parameters) :
    delta (scaleFirst z p) = z^2 * delta p := by
  unfold delta
  rw [invariant_scale]
  change (z*invariants p 4)^2 - (z*invariants p 0)*(1*invariants p 1)*(z*invariants p 4) +
      (z*invariants p 0)^2*(1*invariants p 3) + (1*invariants p 1)^2*(z^2*invariants p 2) -
      4*(z^2*invariants p 2)*(1*invariants p 3) = _
  ring

theorem mon_scale (z : ℂ) (e : Fin 5 → ℕ) (p : parameters) :
    mon e (scaleFirst z p) = z^(leftDegree e) * mon e p := by
  unfold mon
  rw [invariant_scale]
  simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_five]
  change z^(e 0) * 1^(e 1) * (z^2)^(e 2) * 1^(e 3) * z^(e 4) = z^(leftDegree e)
  simp only [one_pow, mul_one, ← pow_mul, ← pow_add, leftDegree]

theorem ordered_scale (z : ℂ) {n : ℕ} (a : Fin (n+1)) (p : parameters) :
    ordered n a (scaleFirst z p) = z^a.val * ordered n a p := by
  simp [ordered, scaleFirst, smul_pow, Matrix.trace_smul, smul_eq_mul]

def indexWeight {n : ℕ} (j : normalIndex n) : ℕ :=
  match j with
  | .inl a => a.val
  | .inr e => leftDegree (fun k => (e.val k).val) + 2

theorem normalFamily_scale (z : ℂ) {n : ℕ} (j : normalIndex n) :
    scaleOperator z (normalFamily n j) = z^(indexWeight j) • normalFamily n j := by
  funext p
  cases j with
  | inl a => exact ordered_scale z a p
  | inr e =>
    change delta (scaleFirst z p) * mon _ (scaleFirst z p) =
      z^(leftDegree (fun k => (e.val k).val)+2) * (delta p * mon _ p)
    rw [delta_scale, mon_scale, pow_add]
    ring

end WeightSpan
