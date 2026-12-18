import Bounds
import Gains

namespace PathDomatic

variable {L d v n : ℤ}

def Extra (L d v : ℤ) : Prop :=
  ∃ S : Finset ℤ, S.card = d.toNat ∧ ∀ x ∈ S, Gain L d v x

theorem extra_three {x y z : ℤ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : Gain L 3 v x) (hy : Gain L 3 v y) (hz : Gain L 3 v z) :
    Extra L 3 v := by
  refine ⟨{x,y,z}, ?_, ?_⟩
  · simp [xy,xz,yz]
  · simp [hx,hy,hz]

theorem gain_pair (h : Good L d) (hn : 2*L ∣ n) (hd : 2 ≤ d)
    (hv : -L < v-n) (hv' : v-n ≤ L) :
    ∃ x y, x ≠ y ∧ Gain L d v x ∧ Gain L d v y ∧ L ∣ x ∧ L ∣ y := by
  have a := h.size
  have dn := dvd_trans (dvd_mul_left L 2) hn
  have dm := dvd_sub dn (dvd_refl L)
  have dp := dvd_add dn (dvd_refl L)
  by_cases he : v = n
  · exact ⟨n-L,n+L,by omega,
      gain_left h hn hd (abs_le.mpr (by omega)) (by omega),
      gain_middle h hn hd (abs_le.mpr (by omega)) (by omega),dm,dp⟩
  by_cases hi : v = n+L
  · exact ⟨n,n+2*L,by omega,gain_anchor h hn (by omega) (abs_le.mpr (by omega)) he,
      gain_anchor h (dvd_add hn (dvd_refl _)) (by omega) (abs_le.mpr (by omega))
        (by omega),dn,dvd_add dn (dvd_mul_left _ _)⟩
  have gn := gain_anchor h hn (by omega) (v := v) (abs_le.mpr (by omega)) he
  by_cases lt : v < n
  · exact ⟨n,n-L,by omega,gn,gain_left h hn hd (abs_le.mpr (by omega)) (by omega),dn,dm⟩
  exact ⟨n,n+L,by omega,gn,gain_middle h hn hd (abs_le.mpr (by omega)) hi,dn,dp⟩

theorem gain_triple (h : Good L 3) (hn : 2*L ∣ n)
    (hv : -L < v-n) (hv' : v-n ≤ L) : Extra L 3 v := by
  have a := h.last rfl
  by_cases near : v = n+1 ∨ v = n+2
  · exact extra_three (x := n) (y := n-L) (z := n+L) (by omega) (by omega) (by omega)
      (gain_anchor h hn (by decide) (abs_le.mpr (by omega)) (by omega))
      (gain_left h hn (by decide) (abs_le.mpr (by omega)) (by omega))
      (gain_middle h hn (by decide) (abs_le.mpr (by omega)) (by omega))
  obtain ⟨x,y,hxy,hx,hy,dx,dy⟩ := gain_pair h hn (by decide) hv hv'
  have aux (z : ℤ) (hz : Gain L 3 v z) (dz : ¬ L ∣ z) : Extra L 3 v :=
    extra_three (z := z) hxy (fun e => dz (e ▸ dx)) (fun e => dz (e ▸ dy)) hx hy hz
  have off (m i : ℤ) (hm : 2*L ∣ m) (hi : 0 < i) (hiL : i < L) : ¬ L ∣ m+i := by
    intro hd
    have di : L ∣ i := by
      simpa using dvd_sub hd (dvd_trans (dvd_mul_left L 2) hm)
    exact (not_le.mpr hiL) (Int.le_of_dvd hi di)
  by_cases eq : v = n+3
  · exact aux _ (gain_eight h hn eq) (off _ _ hn (by omega) (by omega))
  by_cases low : v-n < 2-L
  · have hn' := dvd_sub hn (dvd_refl (2*L))
    apply aux (n-2*L+2) _ (off _ _ hn' (by omega) (by omega))
    apply gain_two h hn' (Or.inr rfl)
    · rw [ite_eq_right (by decide)]
      exact abs_le.mpr (by omega)
    · exact lt_abs.mpr (by omega)
  apply aux (n+2) _ (off _ _ hn (by omega) (by omega))
  apply gain_two h hn (Or.inr rfl)
  · rw [ite_eq_right (by decide)]
    exact abs_le.mpr (by omega)
  · exact lt_abs.mpr (by omega)

theorem extra (h : Good L d) (v : ℤ) : Extra L d v := by
  have a := h.size
  let n := 2*L*((v+L-1)/(2*L))
  have hn : 2*L ∣ n := dvd_mul_right _ _
  have r := Int.emod_nonneg (v+L-1) (show 2*L ≠ 0 by omega)
  have s := Int.emod_lt_of_pos (v+L-1) (show 0 < 2*L by omega)
  have e := Int.emod_add_mul_ediv (v+L-1) (2*L)
  have hv : -L < v-n := by unfold n; omega
  have hv' : v-n ≤ L := by unfold n; omega
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
    have := h.lo
    have := h.hi
    omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨∅, rfl, by simp⟩
  · by_cases eq : v = n
    · refine ⟨{n+2}, rfl, ?_⟩
      simp only [Finset.mem_singleton, forall_eq]
      apply gain_two h hn (Or.inl rfl)
      · rw [ite_eq_left rfl]
        exact abs_le.mpr (by omega)
      · exact lt_abs.mpr (by omega)
    · refine ⟨{n}, rfl, ?_⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact gain_anchor h hn le_rfl (abs_le.mpr (by omega)) eq
  · obtain ⟨x,y,hxy,hx,hy,_,_⟩ := gain_pair h hn le_rfl hv hv'
    exact ⟨{x,y},by simp [hxy],by simp [hx,hy]⟩
  · exact gain_triple h hn hv hv'

theorem deep_pattern (h : Good L d) (k : ℕ) (hk : (k : ℤ) = L+d) :
    Deep (radii L d) k := by
  intro v
  obtain ⟨S,hs,cs⟩ := base_hits L h.size h.odd h.three v
  obtain ⟨T,ht,ct⟩ := extra h v
  have hd : Disjoint S T :=
    Finset.disjoint_left.mpr fun _ hx hy => (ct _ hy).2 (cs _ hx)
  refine ⟨S ∪ T, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hs, ht]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with hsx | htx
  · exact le_trans (cs x hsx) (bounds h x).2.2
  · exact (ct x htx).1

end PathDomatic
