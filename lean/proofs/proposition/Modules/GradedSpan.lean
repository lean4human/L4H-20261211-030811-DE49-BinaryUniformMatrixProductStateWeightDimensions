import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

open scoped BigOperators

namespace WeightSpan

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype ι]

theorem mem_span_family_of_eigen (T : Module.End K M) (g : ι → M)
    (μ : ι → K) (lambda : K) (hg : ∀ i, T (g i) = μ i • g i) (x : M)
    (hx : x ∈ Submodule.span K (Set.range g)) (hex : T x = lambda • x) :
    x ∈ Submodule.span K (Set.range fun i : {i // μ i = lambda} => g i.val) := by
  classical
  let S := Submodule.span K (Set.range fun i : {i // μ i = lambda} => g i.val)
  let bad := Finset.univ.filter fun i => μ i ≠ lambda
  let p : Polynomial K :=
    ∏ i ∈ bad, (Polynomial.X - Polynomial.C (μ i))
  have hp : p.eval lambda ≠ 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff, sub_ne_zero]
    intro i hi
    exact Ne.symm ((Finset.mem_filter.mp hi).2)
  have hpe (i : ι) (hi : μ i ≠ lambda) : p.eval (μ i) = 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (sub_self _)
  let P := Polynomial.aeval T p
  have hpx : P x = p.eval lambda • x :=
    Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) hex
  have hpg (i : ι) : P (g i) = p.eval (μ i) • g i :=
    Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) (hg i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have hm : P x ∈ S := by
    rw [← hc, map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul, hpg]
    by_cases hi : μ i = lambda
    · exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
    · simp [hpe i hi]
  rw [hpx] at hm
  simpa [smul_smul, hp] using S.smul_mem (p.eval lambda)⁻¹ hm

end WeightSpan
