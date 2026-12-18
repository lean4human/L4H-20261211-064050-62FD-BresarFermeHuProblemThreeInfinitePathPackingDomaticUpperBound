import Target
import Depth
import Packing
import Exceptions

open PathDomatic

theorem PathDomatic.assign (k : ℕ) (hk : 4 ≤ k) :
    ∃ f : ℤ → ℤ, (∀ x, 1 ≤ f x) ∧ (∀ x, f x ≤ (k : ℤ)-1) ∧
      (∀ x y, x ≠ y → f x = f y → f x < |x-y|) ∧ Deep f k := by
  rcases cases_k k hk with small | ⟨L,d,good,e⟩
  · exact exceptions k small
  refine ⟨radii L d, fun x => (bounds good x).1, ?_, packing good, deep_pattern good k e⟩
  intro x
  rw [e]
  exact (bounds good x).2.1

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨f, lo, hi, sep, depth⟩ := PathDomatic.assign k hk
  obtain ⟨c, covered⟩ := PathDomatic.partition (by omega) depth hi
  have cast (x : ℤ) : (↑(f x).toNat : ℤ) = f x := Int.toNat_of_nonneg (by have := lo x; omega)
  refine ⟨fun x => (f x).toNat, c, ?_, ?_, ?_⟩
  · intro x
    change 1 ≤ (f x).toNat ∧ (f x).toNat ≤ k - 1
    have lower := lo x
    have upper := hi x
    omega
  · intro x y ne eq
    change (f x).toNat = (f y).toNat at eq
    rw [cast]
    exact sep x y ne (by rw [← cast x, ← cast y, eq])
  · intro v i
    obtain ⟨x, col, hit⟩ := covered v i
    exact ⟨x, col, by rw [cast]; exact hit⟩
