import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∃ (f : ℤ → ℕ) (c : ℤ → Fin k),
      (∀ v : ℤ, 1 ≤ f v ∧ f v ≤ k - 1) ∧
      (∀ u v : ℤ, u ≠ v → f u = f v → (f u : ℤ) < |u - v|) ∧
      (∀ (v : ℤ) (i : Fin k), ∃ w : ℤ, c w = i ∧ |v - w| ≤ (f w : ℤ))
