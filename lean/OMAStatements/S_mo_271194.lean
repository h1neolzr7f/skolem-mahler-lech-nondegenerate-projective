import Mathlib

open scoped BigOperators LinearAlgebra.Projectivization

namespace OMA.S_mo_271194

/-- The exponential form of the recurrence in MathOverflow 271194. -/
def recurrence {t : ℕ} (c r : Fin (t + 1) → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * r i ^ n

/-- The points with no vanishing nonempty proper subsum form a finite set.
The finite progression cover of the zero set is the
Skolem–Mahler–Lech premise stated in the question. A zero step encodes an
isolated zero. A positive divisor is allowed for every zero index. -/
theorem main :
    ∀ (t : ℕ) (c r : Fin (t + 1) → ℂ)
      (_hc : ∀ i, IsAlgebraic ℚ (c i)) (_hr : ∀ i, IsAlgebraic ℚ (r i))
      (j : Fin (t + 1)) (hj : r j ≠ 0)
      (s : Finset (ℕ × ℕ)),
      {n | recurrence c r n = 0} =
        ⋃ p ∈ (s : Set (ℕ × ℕ)), Set.range (fun k : ℕ => p.1 + p.2 * k) →
      Set.Finite {P : ℙ ℂ (Fin (t + 1) → ℂ) |
        ∃ n d : ℕ, 0 < d ∧ d ∣ n ∧ recurrence c r n = 0 ∧
          (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
            ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d ≠ 0) ∧
          P = Projectivization.mk ℂ (fun i => r i ^ (n / d))
            (fun h => (pow_ne_zero _ hj) (congrFun h j))} := by
  sorry

end OMA.S_mo_271194
