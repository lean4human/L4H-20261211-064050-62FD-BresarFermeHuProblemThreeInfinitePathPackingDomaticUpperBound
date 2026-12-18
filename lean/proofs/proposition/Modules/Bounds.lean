import Pattern

namespace PathDomatic

private lemma bounds_aux {L d : ℤ} (h : Good L d) (x : ℤ) :
    let t := x % (2 * L)
    let j := f0 L x
    0 ≤ j ∧ j < L ∧ (t = 2 * j ∨ t = 2 * j + L ∨ t + L = 2 * j) := by
  let t := x % (2 * L)
  have sz := h.size
  have odd := h.odd
  have lo : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have hi : t < 2 * L := Int.emod_lt_of_pos _ (by omega)
  have dvd : L ∣ x - t := by
    refine ⟨2 * (x / (2 * L)), ?_⟩
    have := Int.emod_add_mul_ediv x (2 * L)
    dsimp [t]
    rw [← mul_assoc, mul_comm L 2]
    omega
  change 0 ≤ f0 L x ∧ f0 L x < L ∧
    (t = 2 * f0 L x ∨ t = 2 * f0 L x + L ∨ t + L = 2 * f0 L x)
  by_cases parity : t % 2 = 0
  · rw [f0_eq L x (t / 2) odd (by omega) (by omega)
        (by rw [show 2 * (t / 2) = t by omega]; exact dvd)]
    omega
  by_cases lt : t < L
  · rw [f0_eq L x ((t + L) / 2) odd (by omega) (by omega) (by
      rw [show x - 2 * ((t + L) / 2) = x - t - L by omega]
      exact dvd_sub dvd (dvd_refl _))]
    omega
  · rw [f0_eq L x ((t - L) / 2) odd (by omega) (by omega) (by
      rw [show x - 2 * ((t - L) / 2) = x - t + L by omega]
      exact dvd_add dvd (dvd_refl _))]
    omega

theorem bounds {L d : ℤ} (h : Good L d) (x : ℤ) :
    1 ≤ radii L d x ∧ radii L d x ≤ L+d-1 ∧ f0 L x ≤ radii L d x := by
  obtain ⟨jlo,jhi,jt⟩ := bounds_aux h x
  have sz := h.size
  have odd := h.odd
  have dlo := h.lo
  have last := h.last
  have tlo : 0 ≤ x % (2 * L) := Int.emod_nonneg _ (by omega)
  have thi : x % (2 * L) < 2 * L := Int.emod_lt_of_pos _ (by omega)
  unfold radii
  dsimp only
  split_ifs <;> omega

theorem cases_k (k : ℕ) (hk : 4 ≤ k) :
    (k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 16 ∨ k = 22) ∨
      ∃ L d : ℤ, Good L d ∧ (k : ℤ) = L+d := by
  by_cases he : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 16 ∨ k = 22
  · exact Or.inl he
  right
  have mod6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
      k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases mod6 with h | h | h | h | h | h
  · refine ⟨k-1,1,?_,by omega⟩
    constructor <;> omega
  · refine ⟨k,0,?_,by omega⟩
    constructor <;> omega
  · refine ⟨k-1,1,?_,by omega⟩
    constructor <;> omega
  · refine ⟨k-2,2,?_,by omega⟩
    constructor <;> omega
  · refine ⟨k-3,3,?_,by omega⟩
    constructor <;> omega
  · refine ⟨k,0,?_,by omega⟩
    constructor <;> omega

end PathDomatic
