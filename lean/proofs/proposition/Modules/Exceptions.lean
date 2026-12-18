import Cover

/-! Exceptional periodic words from Brešar, Ferme and Hu, Theorem 3.6
    (arXiv:2610.03477v1), and Zixuan He, Appendix B (doi:10.5281/zenodo.25066676).
    All inequalities for one period are evaluated by Lean's kernel. -/
namespace PathDomatic

private def radius (w : List ℕ) (x : ℤ) : ℤ :=
  (w[(x % (w.length : ℤ)).toNat]?.getD 0 : ℕ)

private def offsets (w : List ℕ) (k v : ℕ) : Finset ℕ :=
  (Finset.range (2*k-1)).filter fun i =>
    |(i : ℤ) + 1 - k| ≤ radius w (v + ((i : ℤ) + 1 - k))

private def checkAt (w : List ℕ) (k v : ℕ) : Bool :=
  decide (1 ≤ radius w v ∧ radius w v ≤ (k : ℤ) - 1) &&
  (List.range k).all (fun j => decide
    (radius w v < (j : ℤ) ∨ radius w v ≠ radius w ((v : ℤ) + j) ∨ j = 0)) &&
  decide (k ≤ (offsets w k v).card)

private def valid (w : List ℕ) (k : ℕ) : Bool :=
  decide (0 < w.length) && (List.range w.length).all (checkAt w k)

private lemma period_radius (w : List ℕ) (x a : ℤ) (hw : 0 < w.length) :
    radius w (x + a) = radius w (((x % (w.length : ℤ)).toNat : ℤ) + a) := by
  have pos : 0 < (w.length : ℤ) := by omega
  unfold radius
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x pos.ne'), Int.emod_add_emod]

private theorem certified {w : List ℕ} {k : ℕ} (ok : valid w k = true) :
    ∃ f : ℤ → ℤ, (∀ x, 1 ≤ f x) ∧ (∀ x, f x ≤ (k:ℤ)-1) ∧
      (∀ x y, x ≠ y → f x = f y → f x < |x-y|) ∧ Deep f k := by
  simp only [valid, checkAt, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at ok
  obtain ⟨hw,ok⟩ := ok
  let r (v : ℤ) := (v % (w.length : ℤ)).toNat
  have hr (v : ℤ) : r v < w.length := by
    have h := Int.emod_lt_of_pos v (show 0 < (w.length : ℤ) by omega)
    unfold r
    omega
  have eq (v : ℤ) : radius w v = radius w (r v) := by
    simpa [r] using period_radius w v 0 hw
  have sep (x y : ℤ) (lt : x < y) (h : radius w x = radius w y) :
      radius w x < y - x := by
    by_contra! hle
    obtain ⟨⟨⟨_,bd⟩,g⟩,_⟩ := ok (r x) (hr x)
    rw [eq x] at hle
    have t := g (y-x).toNat (by omega)
    have hy : radius w ((r x : ℤ) + (↑(y-x).toNat : ℤ)) = radius w y := by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ y - x)]
      change radius w (((x % (w.length : ℤ)).toNat : ℤ) + (y-x)) = _
      rw [← period_radius w x (y-x) hw, show x + (y - x) = y by omega]
    rw [hy] at t
    rw [eq x] at h
    omega
  refine ⟨radius w,fun x => ?_,fun x => ?_,?_,?_⟩
  · rw [eq x]
    exact (ok (r x) (hr x)).1.1.1
  · rw [eq x]
    exact (ok (r x) (hr x)).1.1.2
  · intro x y hn h
    rcases lt_or_gt_of_ne hn with l | l
    · rw [abs_of_neg (by omega : x-y < 0)]
      have := sep x y l h
      omega
    · rw [abs_of_pos (by omega : 0 < x-y),h]
      exact sep y x l h.symm
  · intro v
    let shift (i : ℕ) := v + ((i : ℤ) + 1 - k)
    refine ⟨(offsets w k (r v)).image shift,?_,?_⟩
    · have inj : Function.Injective shift := by
        intro x y h
        unfold shift at h
        omega
      rw [Finset.card_image_of_injective _ inj]
      exact (ok (r v) (hr v)).2
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have h := (Finset.mem_filter.mp hi).2
      unfold Hits shift
      rw [period_radius w v _ hw, show v - (v + ((i : ℤ) + 1 - k)) =
        -((i : ℤ) + 1 - k) by omega, abs_neg]
      exact h

private theorem word4 : valid [1,2,1,3] 4 = true := by decide +kernel

private theorem word6 : valid [5,1,2,4,1,3] 6 = true := by decide +kernel

private theorem word8 : valid [1,2,4,5,3,1,6,4,3,7,2,5,3,6] 8 = true := by decide +kernel

private theorem word10 : valid [4,6,3,8,7,4,2,5,3,6,9,4,7,3,5,1] 10 = true := by decide +kernel

private theorem word16 : valid [13,5,10,14,7,12,4,9,5,6,11,3,8,15,5,10,2,7,12,4,9,1,6,11,3,8] 16 = true := by decide +kernel

private theorem word22 : valid [19,3,6,9,12,15,18,7,5,8,11,14,17,21,4,7,10,13,16,20,3,6,9,12,15,18,2,5,8,11,14,17,1,4,7,10,13,16] 22 = true := by decide +kernel

theorem exceptions (k : ℕ)
    (hk : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 16 ∨ k = 22) :
    ∃ f : ℤ → ℤ, (∀ x, 1 ≤ f x) ∧ (∀ x, f x ≤ (k : ℤ)-1) ∧
      (∀ x y, x ≠ y → f x = f y → f x < |x-y|) ∧ Deep f k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact certified word4
  · exact certified word6
  · exact certified word8
  · exact certified word10
  · exact certified word16
  · exact certified word22

end PathDomatic
