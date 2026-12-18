import Pattern

namespace PathDomatic

def Gain (L d v x : ℤ) : Prop :=
  Hits (radii L d) v x ∧ ¬ Hits (f0 L) v x

variable {L d v n : ℤ}

theorem at_residue (_hL : 5 ≤ L) (hn : 2*L ∣ n) (i : ℤ)
    (hi : 0 ≤ i) (hlt : i < 2*L) : (n+i) % (2*L) = i := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hlt]

theorem base_at (h : Good L d) (hn : 2*L ∣ n) (j : ℤ) (hj : 0 ≤ j) (hjl : j < L) :
    f0 L (n + 2*j) = j := by
  apply f0_eq _ _ _ h.odd hj hjl
  rw [add_sub_cancel_right]
  exact dvd_trans (dvd_mul_left L 2) hn

theorem gain_anchor (h : Good L d) (hn : 2*L ∣ n)
    (hd : 1 ≤ d) (hv : |v-n| ≤ L) (hne : v ≠ n) : Gain L d v n := by
  have a := h.size
  have b := at_residue a hn 0 (by omega) (by omega)
  have e := base_at h hn 0 (by omega) (by omega)
  have pos : 0 < |v-n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  simp only [mul_zero, add_zero] at b e
  unfold Gain Hits radii
  simp only [b, e, ↓reduceIte]
  split_ifs <;> omega

theorem gain_middle (h : Good L d) (hn : 2*L ∣ n)
    (hd : 2 ≤ d) (hv : |v-(n+L)| ≤ L+d-1) (hne : v ≠ n+L) :
    Gain L d v (n+L) := by
  have a := h.size
  have b := at_residue a hn L (by omega) (by omega)
  have pos : 0 < |v-(n+L)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have e : f0 L (n+L) = 0 := by
    apply f0_eq _ _ _ h.odd (by omega) (by omega)
    rw [mul_zero, sub_zero]
    exact dvd_add (dvd_trans (dvd_mul_left L 2) hn) (dvd_refl L)
  unfold Gain Hits radii
  simp only [b, e, ↓reduceIte]
  split_ifs <;> omega

theorem gain_left (h : Good L d) (hn : 2*L ∣ n)
    (hd : 2 ≤ d) (hv : |v-(n-L)| ≤ L+d-1) (hne : v ≠ n-L) :
    Gain L d v (n-L) := by
  have hm : 2*L ∣ n-2*L := dvd_sub hn (dvd_refl _)
  rw [show n-L = n-2*L+L by omega] at *
  exact gain_middle h hm hd hv hne

theorem gain_two (h : Good L d) (hn : 2*L ∣ n) (hd : d = 1 ∨ d = 3)
    (hv : |v-(n+2)| ≤ if d = 1 then 3 else L) (hne : 1 < |v-(n+2)|) :
    Gain L d v (n+2) := by
  have a := h.size
  have b := at_residue a hn 2 (by omega) (by omega)
  have e : f0 L (n+2) = 1 := base_at h hn 1 (by omega) (by omega)
  rcases hd with rfl | rfl
  · simp [Gain, Hits, radii, b, e, show (2:ℤ) ≠ L by omega] at hv ⊢
    omega
  · simp [Gain, Hits, radii, b, e, show (2:ℤ) ≠ L by omega] at hv ⊢
    omega

theorem gain_eight (h : Good L 3) (hn : 2*L ∣ n) (hv : v = n+3) :
    Gain L 3 v (n+8) := by
  have a := h.last rfl
  have b := at_residue h.size hn 8 (by omega) (by omega)
  have e : f0 L (n+8) = 4 := base_at h hn 4 (by omega) (by omega)
  have distance : |v - (n+8)| = 5 := by rw [abs_of_nonpos (by omega)]; omega
  norm_num [Gain, Hits, radii, b, e, distance, show (8 : ℤ) ≠ L by omega]

end PathDomatic
