import WeightSlice

open scoped BigOperators
open Finset

namespace WeightSpan

abbrev ExtraWeight (n w : ℕ) := {e : extraIndex n // leftDegree (fun j => (e.val j).val) + 2 = w}

theorem card_weightIndex (n w : ℕ) (hw : w ≤ n) :
    Fintype.card (weightIndex n w) = 1 + Nat.card (ExtraWeight n w) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  have e := Equiv.subtypeSum (p := fun j : normalIndex n => indexWeight j = w)
  rw [Nat.card_congr e, Nat.card_sum]
  change Nat.card {i : Fin (n+1) // i.val = w} + Nat.card (ExtraWeight n w) = _
  have : Unique {i : Fin (n+1) // i.val = w} :=
    ⟨⟨⟨⟨w, by omega⟩, rfl⟩⟩, fun i => Subtype.ext (Fin.ext i.property)⟩
  simp

abbrev Exponents (a b : ℕ) :=
  {e : Fin 5 → ℕ // leftDegree e + 2 = a ∧ rightDegree e + 2 = b}

private lemma degree_bound (e : Fin 5 → ℕ) (j : Fin 5) : e j ≤ degree e := by
  fin_cases j
  · change e 0 ≤ e 0 + e 1 + 2*e 2 + 2*e 3 + 2*e 4; omega
  · change e 1 ≤ e 0 + e 1 + 2*e 2 + 2*e 3 + 2*e 4; omega
  · change e 2 ≤ e 0 + e 1 + 2*e 2 + 2*e 3 + 2*e 4; omega
  · change e 3 ≤ e 0 + e 1 + 2*e 2 + 2*e 3 + 2*e 4; omega
  · change e 4 ≤ e 0 + e 1 + 2*e 2 + 2*e 3 + 2*e 4; omega

def extraWeightEquiv (n w : ℕ) (hw : w ≤ n) :
    ExtraWeight n w ≃ Exponents w (n-w) where
  toFun e := ⟨fun j => (e.val.val j).val, e.property, by
    have h := e.val.property
    rw [degree_split] at h
    have he := e.property
    omega⟩
  invFun e :=
    let hdeg : degree e.val + 4 = n := by
      rw [degree_split]
      have h := e.property
      omega
    ⟨⟨(fun j => ⟨e.val j, by
      have h := degree_bound e.val j
      omega⟩), hdeg⟩, e.property.1⟩
  left_inv e := rfl
  right_inv e := rfl

def exponentChoices (a b : ℕ) :=
  Σ k : Fin (a-1), Fin ((a-2-k.val)/2+1) × Fin ((b-2-k.val)/2+1)

def exponentsEquiv {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Exponents a b ≃ exponentChoices a b where
  toFun e :=
    let h := e.property
    ⟨⟨e.val 4, by unfold leftDegree at h; omega⟩,
      ⟨e.val 2, by change e.val 2 < (a-2-e.val 4)/2+1; unfold leftDegree at h; omega⟩,
      ⟨e.val 3, by change e.val 3 < (b-2-e.val 4)/2+1; unfold rightDegree at h; omega⟩⟩
  invFun p := ⟨![a-2-p.1.val-2*p.2.1.val, b-2-p.1.val-2*p.2.2.val,
    p.2.1.val, p.2.2.val, p.1.val], by
    have hk := p.1.isLt
    have h2 := p.2.1.isLt
    have h3 := p.2.2.isLt
    change (a-2-p.1.val-2*p.2.1.val) + 2*p.2.1.val + p.1.val + 2 = a ∧
      (b-2-p.1.val-2*p.2.2.val) + 2*p.2.2.val + p.1.val + 2 = b
    omega⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    have h := e.property
    unfold leftDegree rightDegree at h
    fin_cases i
    · change a-2-e.val 4-2*e.val 2 = e.val 0
      omega
    · change b-2-e.val 4-2*e.val 3 = e.val 1
      omega
    · rfl
    · rfl
    · rfl
  right_inv p := by
    obtain ⟨k,i,j⟩ := p
    rfl

theorem exponents_card_a_le_b {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Nat.card (Exponents a b) =
      ∑ k ∈ range (a-1), ((a-2-k)/2+1)*((b-2-k)/2+1) := by
  classical
  rw [Nat.card_congr (exponentsEquiv ha hab)]
  unfold exponentChoices
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => ((a-2-k)/2+1)*((b-2-k)/2+1)) (a-1)

theorem exponents_card_small {a b : ℕ} (ha : a < 2) :
    Nat.card (Exponents a b) = 0 := by
  have : IsEmpty (Exponents a b) := ⟨fun e => by
    have he := e.property.1
    unfold leftDegree at he
    omega⟩
  simp

def swapExp (e : Fin 5 → ℕ) : Fin 5 → ℕ := ![e 1, e 0, e 3, e 2, e 4]

def exponentsSwap (a b : ℕ) : Exponents a b ≃ Exponents b a where
  toFun e := ⟨swapExp e.val, e.property.2, e.property.1⟩
  invFun e := ⟨swapExp e.val, e.property.2, e.property.1⟩
  left_inv e := by ext j; fin_cases j <;> rfl
  right_inv e := by ext j; fin_cases j <;> rfl

theorem weightCard_small (n w : ℕ) (hw : w ≤ n) :
    Fintype.card (weightIndex n w) = 1 + Nat.card (Exponents (min w (n-w)) (max w (n-w))) := by
  rw [card_weightIndex n w hw, Nat.card_congr (extraWeightEquiv n w hw)]
  rcases le_total w (n-w) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Nat.card_congr (exponentsSwap w (n-w))]

end WeightSpan
