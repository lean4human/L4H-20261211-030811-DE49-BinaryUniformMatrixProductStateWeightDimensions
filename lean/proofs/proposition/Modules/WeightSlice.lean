/-
The finite duality argument in tensor_coordinate_dim adapts
UniformMPSTwoByTwoLinearSpan.lean, Copyright 2026 The Omega Institute,
Apache-2.0, at 5f1bb01d92f79c036c93b564d2a7931573620ef4.
-/
import WeightScaling

open scoped BigOperators Matrix

namespace WeightSpan

abbrev weightWords (n w : ℕ) := {i : Fin n → Fin 2 // (List.ofFn i).count 0 = w}
abbrev weightIndex (n w : ℕ) := {j : normalIndex n // indexWeight j = w}
abbrev traceCoordinates (n w : ℕ) (p : parameters) (i : weightWords n w) : ℂ :=
  traceWord 2 2 n p i.val

noncomputable def weightCoordinates (n w : ℕ) : Submodule ℂ (parameters → ℂ) :=
  Submodule.span ℂ (Set.range fun i : weightWords n w => fun p => traceCoordinates n w p i)

private lemma two_pow_injective : Function.Injective (fun n : ℕ => (2 : ℂ)^n) := by
  intro a b h
  change (2 : ℂ)^a = 2^b at h
  have ht : (2 : ℕ)^a = 2^b := by exact_mod_cast h
  exact pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide) ht

theorem weightCoordinates_normal (n w : ℕ) :
    weightCoordinates n w = Submodule.span ℂ
      (Set.range fun i : weightIndex n w => normalFamily n i.val) := by
  classical
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    let f := fun p => traceCoordinates n w p i
    have hmem : f ∈ Submodule.span ℂ (Set.range (normalFamily n)) := by
      rw [normal_span]
      exact Submodule.subset_span ⟨i.val, rfl⟩
    have he : scaleOperator 2 f = (2 : ℂ)^w • f := by
      funext p
      exact i.property ▸ traceWord_scale 2 n i.val p
    have h := mem_span_family_of_eigen (scaleOperator 2) (normalFamily n)
      (fun j => (2 : ℂ)^(indexWeight j)) ((2 : ℂ)^w) (normalFamily_scale 2) f hmem he
    refine (Submodule.span_mono ?_) h
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, two_pow_injective j.property⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    let f := normalFamily n i.val
    let g := fun j : Fin n → Fin 2 => fun p => traceWord 2 2 n p j
    have hmem : f ∈ Submodule.span ℂ (Set.range g) := by
      change f ∈ coordinates n
      rw [← normal_span]
      exact Submodule.subset_span ⟨i.val, rfl⟩
    have he : scaleOperator 2 f = (2 : ℂ)^w • f := by
      rw [← i.property]
      exact normalFamily_scale 2 i.val
    have hg (j : Fin n → Fin 2) :
        scaleOperator 2 (g j) = (2 : ℂ)^((List.ofFn j).count 0) • g j := by
      funext p
      exact traceWord_scale 2 n j p
    have h := mem_span_family_of_eigen (scaleOperator 2) g
      (fun j => (2 : ℂ)^((List.ofFn j).count 0)) ((2 : ℂ)^w) hg f hmem he
    refine (Submodule.span_mono ?_) h
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, two_pow_injective j.property⟩, rfl⟩

theorem weightCoordinates_dim (n w : ℕ) :
    Module.finrank ℂ (weightCoordinates n w) = Fintype.card (weightIndex n w) := by
  rw [weightCoordinates_normal]
  exact finrank_span_eq_card ((normal_independent n).comp
    (Subtype.val : weightIndex n w → normalIndex n) Subtype.val_injective)

theorem tensor_coordinate_dim (n w : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (traceCoordinates n w))) =
      Module.finrank ℂ (weightCoordinates n w) := by
  classical
  let V := weightWords n w → ℂ
  let s : Submodule ℂ V := Submodule.span ℂ (Set.range (traceCoordinates n w))
  let c := weightCoordinates n w
  let r : Module.Dual ℂ V →ₗ[ℂ] (parameters → ℂ) :=
    { toFun := fun f p => f (traceCoordinates n w p)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hrange : LinearMap.range r = c := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      have heq : r f = ∑ i : weightWords n w,
          f (Pi.single i 1) • (fun p => traceCoordinates n w p i) := by
        funext p
        have h := (Pi.basisFun ℂ (weightWords n w)).sum_repr (traceCoordinates n w p)
        simp only [Pi.basisFun_repr, Pi.basisFun_apply] at h
        change f (traceCoordinates n w p) = _
        rw [← h, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [heq]
      apply c.sum_mem
      intro i _
      exact c.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨LinearMap.proj i, rfl⟩
  have hker : LinearMap.ker r = s.dualAnnihilator := by
    ext f
    change (fun p => f (traceCoordinates n w p)) = 0 ↔ f ∈ s.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro hf x hx
      have hs : s ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p, rfl⟩
        exact congrFun hf p
      exact hs hx
    · intro hf
      funext p
      exact hf _ (Submodule.subset_span ⟨p, rfl⟩)
  have h1 := r.finrank_range_add_finrank_ker
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq s
  rw [hrange, hker, Subspace.dual_finrank_eq] at h1
  change Module.finrank ℂ s = Module.finrank ℂ c
  omega

end WeightSpan
