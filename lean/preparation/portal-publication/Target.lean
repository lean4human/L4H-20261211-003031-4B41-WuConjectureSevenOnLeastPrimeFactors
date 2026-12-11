import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, n % 29 ≠ 19 →
    Nat.minFac ((2 : ℕ) ^ ((2 : ℕ) ^ (300 * n + 68) + 2) + 3) = 2251
