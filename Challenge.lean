module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Multiplicative relaxation of OEIS A377157

Scott R. Shannon's sequence begins with 1, 2, 3. The exact rule picks the least
unused positive integer admissible after the two latest terms. Here a fixed real
factor `r` permits any admissible choice at most `r` times the least. The four
theorems below classify all infinite outputs by surjectivity and cardinality.
-/

@[expose] public section

namespace OMA.S_oeis_a377157

/-- The admissibility condition for a new term `x` after `u = a(n-1)` and `v = a(n-2)`. -/
def Ok (x u v : ℕ) : Prop :=
  (u.Prime → Nat.Coprime x u) ∧ (v.Prime → Nat.Coprime x v) ∧
    (¬ u.Prime → ¬ v.Prime → 1 < Nat.gcd x u ∧ 1 < Nat.gcd x v)

end OMA.S_oeis_a377157

namespace Robust377157
open OMA.S_oeis_a377157

/-- At the step choosing index `n + 2`, the new value must be positive, fresh,
and admissible after the values at `n + 1` and `n`. -/
def Available (b : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i < n + 2, b i ≠ x) ∧ Ok x (b (n + 1)) (b n)

namespace Binary

/-- A positive injective sequence with the original seeds and a real bound
on the ratio to the least fresh eligible value. Indices start at zero. -/
structure Valid (r : ℝ) (f : ℕ → ℕ) : Prop where
  seeds : f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3
  pos : ∀ i, 0 < f i
  inj : Function.Injective f
  rule : ∀ n ≥ 1, Ok (f (n+2)) (f (n+1)) (f n) ∧
    ∀ x, Available f n x → (f (n+2) : ℝ) ≤ r * x

variable {r : ℝ}

/-- Every infinite output enumerates the positive integers exactly once. -/
theorem all_permutations {f : ℕ → ℕ} (h : Valid r f) :
    Set.BijOn f Set.univ (Set.Ici 1) := by
  sorry

/-- An infinite output forces the factor to be at least one. -/
theorem lower_bound {f : ℕ → ℕ} (h : Valid r f) : 1 ≤ r := by
  sorry

/-- At factor one the exact greedy rule has a unique infinite output. -/
theorem exact_unique : ∃! f, Valid 1 f := by
  sorry

/-- Above one the family of outputs is equinumerous with all infinite bit streams. -/
theorem cardinality (hr : 1 < r) :
    Nonempty ((ℕ → Bool) ≃ {f : ℕ → ℕ // Valid r f}) := by
  sorry

end Binary
end Robust377157
