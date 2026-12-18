import Pattern

namespace PathDomatic

private lemma short_multiple {L z : ℤ} (hd : L ∣ z) (ha : -L < z) (hb : z < L) :
    z = 0 := by
  by_cases hp : 0 < z
  · have := Int.le_of_dvd hp hd
    omega
  by_cases hn : z < 0
  · have := Int.le_of_dvd (show 0 < -z by omega) (dvd_neg.mpr hd)
    omega
  omega

private lemma base_class {L : ℤ} (ho : L % 2 = 1) (x : ℤ) :
    L ∣ x - 2 * f0 L x := by
  let a := (L + 1) / 2
  have ha : 2 * a = L + 1 := by unfold a; omega
  refine ⟨2 * (a * x / L) - x, ?_⟩
  change x - 2 * (a * x % L) = _
  linear_combination -x * ha - 2 * Int.emod_add_mul_ediv (a * x) L

-- Large radii occur at just one residue modulo the full period.
private def large_pos (L d r : ℤ) : ℤ :=
  if r = L + 2 then L else if r = L + 1 then (if d = 3 then 0 else L)
  else if d = 3 then 2 else 0

private def shape (L d x r : ℤ) : Prop :=
  if r < L then L ∣ x - 2 * r ∨ (2 * r + 1 < L ∧ L ∣ x - (r - 1))
  else r < 2 * L ∧ x % (2 * L) = large_pos L d r

private lemma packing_shape {L d : ℤ} (h : Good L d) (x : ℤ) :
    shape L d x (radii L d x) := by
  have hs := h.size
  have hl := h.lo
  have hu := h.hi
  have hd : L ∣ x - x % (2 * L) := by
    refine ⟨2 * (x / (2 * L)), ?_⟩
    linear_combination -Int.emod_add_mul_ediv x (2 * L)
  have h0 (he : x % (2 * L) = 0) : shape L d x 1 := by
    rw [shape, ite_eq_left (by omega)]
    exact Or.inr ⟨by omega, by simpa [he] using hd⟩
  rw [radii]
  split
  · rename_i he
    split
    · exact h0 he
    · split <;> unfold shape large_pos <;> split_ifs <;> omega
  · split
    · rename_i he
      split
      · rw [shape, ite_eq_left (by omega)]
        rw [he] at hd
        exact Or.inr ⟨by omega, by simpa using dvd_add hd (dvd_refl L)⟩
      · unfold shape large_pos
        split_ifs <;> omega
    · split
      · rename_i he
        have := h.one he.2
        rw [shape, ite_eq_left (by omega)]
        exact Or.inr ⟨by omega, by simpa [he.1] using hd⟩
      · split
        · unfold shape large_pos
          split_ifs <;> omega
        · split
          · rename_i he
            have := h.last he.2
            rw [shape, ite_eq_left (by omega)]
            exact Or.inr ⟨by omega, by simpa [he.1] using hd⟩
          · have hlt : f0 L x < L := Int.emod_lt_of_pos _ (by omega)
            rw [shape, ite_eq_left hlt]
            exact Or.inl (base_class h.odd x)

theorem packing {L d : ℤ} (h : Good L d) (x y : ℤ) (hne : x ≠ y)
    (he : radii L d x = radii L d y) : radii L d x < |x - y| := by
  have hx := packing_shape h x
  have hy := packing_shape h y
  rw [← he] at hy
  by_contra! hclose
  obtain ⟨lo, hi⟩ := abs_le.mp hclose
  unfold shape at hx hy
  split_ifs at hx hy with hlt
  · rcases hx with hx | ⟨hx', hx⟩ <;> rcases hy with hy | ⟨hy', hy⟩ <;>
      have := short_multiple (dvd_sub hx hy) (by omega) (by omega) <;> omega
  · have hmod := hx.2.trans hy.2.symm
    have hd : 2 * L ∣ x - y := by
      refine ⟨x / (2 * L) - y / (2 * L), ?_⟩
      linear_combination hmod - Int.emod_add_mul_ediv x (2 * L) +
        Int.emod_add_mul_ediv y (2 * L)
    have := short_multiple hd (by omega) (by omega)
    omega

end PathDomatic
