import WeightCount

open Finset
open scoped BigOperators

namespace WeightSpan

def countProduct (a b k : ℕ) : ℕ :=
  ((a-2-k)/2+1)*((b-2-k)/2+1)

private theorem sum_shift_two {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ k ∈ range (m+2), f k) =
      f 0 + f 1 + ∑ k ∈ range m, f (k+2) := by
  rw [show m+2 = (m+1)+1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ']
  change (∑ k ∈ range m, f (k+2)) + f 1 + f 0 = _
  ac_rfl

private theorem countProduct_shift (a b k : ℕ) :
    countProduct (a+2) (b+2) (k+2) = countProduct a b k := by
  unfold countProduct
  rw [show (a+2)-2-(k+2) = a-2-k by omega, show (b+2)-2-(k+2) = b-2-k by omega]

theorem exponents_card_step {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Nat.card (Exponents (a+2) (b+2)) =
      countProduct (a+2) (b+2) 0 + countProduct (a+2) (b+2) 1 +
        Nat.card (Exponents a b) := by
  rw [exponents_card_a_le_b (by omega) (by omega), exponents_card_a_le_b ha hab]
  change (∑ k ∈ range (a+2-1), countProduct (a+2) (b+2) k) =
    _ + _ + ∑ k ∈ range (a-1), countProduct a b k
  rw [show a+2-1 = (a-1)+2 by omega, sum_shift_two]
  simp only [countProduct_shift]

theorem exponents_card_even (v b : ℕ) (hb : 2*v ≤ b) :
    (Nat.card (Exponents (2*v) b) : ℚ) =
      ((2*v+b : ℕ) : ℚ) * ((v:ℚ)-1) * v / 2 -
        2*((v:ℚ)-1)*v*(2*(v:ℚ)-1)/3 + (v:ℚ)*(((2*v+b)/2 : ℕ) : ℚ) -
        2*(v:ℚ)^2 + v := by
  induction v generalizing b with
  | zero => simp [exponents_card_small (by decide : 0 < 2)]
  | succ v ih =>
    cases v with
    | zero =>
      have h := exponents_card_a_le_b (a := 2) (b := b) (by decide) (by omega)
      simp at h
      have hh : (b-2)/2+1 = (2+b)/2-1 := by omega
      rw [h, hh, Nat.cast_sub (by omega : 1 ≤ (2+b)/2)]
      norm_num
      ring
    | succ v =>
      let a := 2*(v+1)
      let c := b-2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hab : a ≤ c := by dsimp [a,c]; omega
      have hb' : c+2 = b := by dsimp [c]; omega
      have h := exponents_card_step ha hab
      have hi := ih c hab
      have h0 : countProduct (a+2) (c+2) 0 = (v+2)*(c/2+1) := by
        dsimp [countProduct, a]
        congr 1
        omega
      have h1 : countProduct (a+2) (c+2) 1 = (v+1)*((c+1)/2) := by
        dsimp [countProduct, a]
        congr 1 <;> omega
      rw [h0, h1] at h
      have hsum : c/2 + (c+1)/2 = c := by omega
      have hhalf : (a+c)/2 = v+1+c/2 := by dsimp [a]; omega
      rw [hhalf] at hi
      change (Nat.card (Exponents (2*(v+1+1)) b) : ℚ) = _
      rw [show 2*(v+1+1) = a+2 by dsimp [a]; omega, ← hb', h]
      have hhalf'' : (a+2+(c+2))/2 = v+1+1+c/2+1 := by dsimp [a]; omega
      rw [hhalf'']
      push_cast at hi ⊢
      rw [hi]
      have hsumQ : (c/2 : ℕ) + ((c+1)/2 : ℕ) = c := hsum
      have hsumQ' : ((c/2 : ℕ) : ℚ) + (((c+1)/2 : ℕ) : ℚ) = (c:ℚ) := by exact_mod_cast hsumQ
      rw [show (((c+1)/2 : ℕ) : ℚ) = c - ((c/2 : ℕ):ℚ) by linarith]
      dsimp [a]
      push_cast
      ring

theorem exponents_card_odd (v b : ℕ) (hb : 2*v+1 ≤ b) :
    (Nat.card (Exponents (2*v+1) b) : ℚ) =
      ((2*v+1+b : ℕ) : ℚ) * v * (v+1) / 2 -
        2*(v:ℚ)*(v+1)*(2*(v:ℚ)+1)/3 := by
  induction v generalizing b with
  | zero => simp [exponents_card_small (by decide : 1 < 2)]
  | succ v ih =>
    cases v with
    | zero =>
      have h := exponents_card_a_le_b (a := 3) (b := b) (by decide) (by omega)
      rw [show 3-1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at h
      have he : (b-2)/2+1 + ((b-3)/2+1) = b-1 := by omega
      simp at h
      rw [show (b-2-1) = b-3 by omega, he] at h
      rw [h, Nat.cast_sub (by omega : 1 ≤ b)]
      push_cast
      ring
    | succ v =>
      let a := 2*(v+1)+1
      let c := b-2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hab : a ≤ c := by dsimp [a,c]; omega
      have hb' : c+2 = b := by dsimp [c]; omega
      have h := exponents_card_step ha hab
      have hi := ih c hab
      have h0 : countProduct (a+2) (c+2) 0 = (v+2)*(c/2+1) := by
        dsimp [countProduct, a]
        congr 1
        omega
      have h1 : countProduct (a+2) (c+2) 1 = (v+2)*((c+1)/2) := by
        dsimp [countProduct, a]
        congr 1 <;> omega
      rw [h0, h1] at h
      have hsum : c/2 + (c+1)/2 = c := by omega
      change (Nat.card (Exponents (2*(v+1+1)+1) b) : ℚ) = _
      rw [show 2*(v+1+1)+1 = a+2 by dsimp [a]; omega, ← hb', h]
      push_cast at hi ⊢
      rw [hi]
      have hsumQ : ((c/2 : ℕ) : ℚ) + (((c+1)/2 : ℕ) : ℚ) = (c:ℚ) := by exact_mod_cast hsum
      rw [show (((c+1)/2 : ℕ) : ℚ) = c - ((c/2 : ℕ):ℚ) by linarith]
      dsimp [a]
      push_cast
      ring

end WeightSpan
