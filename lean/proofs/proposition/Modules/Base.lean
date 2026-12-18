import Cover

/-! Zixuan He's periodic base assignment for the two-way infinite path. -/
namespace PathDomatic

def f0 (L x : ℤ) : ℤ := ((L + 1) / 2 * x) % L

theorem f0_eq (L x j : ℤ) (h2 : L % 2 = 1) (hj : 0 ≤ j) (hjL : j < L)
    (hd : L ∣ x - 2 * j) : f0 L x = j := by
  obtain ⟨d, hd⟩ := hd
  have he : ((L + 1) / 2) * 2 = L + 1 := by omega
  have hx : (L + 1) / 2 * x = j + L * (j + (L + 1) / 2 * d) := by
    rw [show x = 2 * j + L * d by omega]
    linear_combination j * he
  rw [f0, hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj hjL]

private def band (v r d u : ℤ) : Finset ℤ :=
  (Finset.Ico ((r + d + 2) / 3) u).image fun j => v - r - d + 2 * j

private lemma band_card (v r d u : ℤ) :
    (band v r d u).card = (u - (r + d + 2) / 3).toNat := by
  rw [band, Finset.card_image_of_injective, Int.card_Ico]
  intro i j h
  dsimp only at h
  omega

private lemma band_hit {v r d u L : ℤ} (h2 : L % 2 = 1)
    (hu : u ≤ L) (hu' : u ≤ r + d + 1)
    (hdiv : L ∣ v - r - d) : ∀ x ∈ band v r d u, Hits (f0 L) v x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj
  rw [Hits, f0_eq L _ j h2 (by omega) (by omega) (by simpa using hdiv)]
  apply abs_le.mpr
  omega

private lemma band_count (r L : ℤ) (hr : 0 ≤ r) (hrL : r < L)
    (h3 : L % 3 ≠ 0) :
    (r + 1 - (r + 0 + 2) / 3).toNat + (L - (r + L + 2) / 3).toNat +
      (L - (r + 2 * L + 2) / 3).toNat = L.toNat := by
  have a : L % 3 = 1 ∨ L % 3 = 2 := by omega
  have b : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases a with ha | ha <;> rcases b with hb | hb | hb <;> omega

/-- The three ranges correspond to centres congruent to 2j modulo L
in the current period and its two preceding translates. -/
theorem base_hits (L : ℤ) (hL : 5 ≤ L) (h2 : L % 2 = 1) (h3 : L % 3 ≠ 0)
    (v : ℤ) : ∃ W : Finset ℤ, W.card = L.toNat ∧ ∀ x ∈ W, Hits (f0 L) v x := by
  let r := v % L
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrL : r < L := Int.emod_lt_of_pos _ (by omega)
  have hdiv : L ∣ v - r := by
    exact ⟨v / L, by have := Int.emod_add_mul_ediv v L; unfold r; omega⟩
  let A := band v r 0 (r+1)
  let B := band v r L L
  let C := band v r (2*L) L
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    omega
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro x ha hc
    obtain ⟨i, hia, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hjc, hj⟩ := Finset.mem_image.mp hc
    have := Finset.mem_Ico.mp hia
    have := Finset.mem_Ico.mp hjc
    omega
  have bc : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro x hb hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
    omega
  refine ⟨A ∪ B ∪ C, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
      Finset.card_union_of_disjoint ab]
    unfold A B C
    rw [band_card, band_card, band_card]
    exact band_count r L hr hrL h3
  · intro x hx
    rcases Finset.mem_union.mp hx with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · exact band_hit h2 (by omega) (by omega) (by simpa using hdiv) x ha
      · exact band_hit h2 le_rfl (by omega) (dvd_sub hdiv (dvd_refl L)) x hb
    · exact band_hit h2 le_rfl (by omega)
        (dvd_sub hdiv (dvd_mul_left L 2)) x hc

end PathDomatic
