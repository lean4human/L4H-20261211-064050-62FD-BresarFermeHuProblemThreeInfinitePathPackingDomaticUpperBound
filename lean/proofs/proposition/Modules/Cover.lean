import Mathlib

/-! Interval decomposition for the integer path, following Zixuan He,
    Theorem 2 and Lemma 1 of doi:10.5281/zenodo.25066676. -/
namespace PathDomatic

variable {k : ℕ} {f : ℤ → ℤ}

def Hits (f : ℤ → ℤ) (v x : ℤ) : Prop := |v - x| ≤ f x

def Deep (f : ℤ → ℤ) (k : ℕ) : Prop :=
  ∀ v, ∃ W : Finset ℤ, k ≤ W.card ∧ ∀ x ∈ W, Hits f v x

def Has (f : ℤ → ℤ) (c : ℤ → Option (Fin k)) (v : ℤ) (i : Fin k) : Prop :=
  ∃ x, c x = some i ∧ Hits f v x

-- All live assigned centres have different labels.
structure Sweep (f : ℤ → ℤ) (c : ℤ → Option (Fin k)) (v : ℤ) : Prop where
  start : ∀ i x, c x = some i → x - f x ≤ v
  uniq : ∀ t, v ≤ t → ∀ i x y, c x = some i → c y = some i →
    Hits f t x → Hits f t y → x = y

lemma fresh {c : ℤ → Option (Fin k)} {v : ℤ} (dep : Deep f k)
    (sc : Sweep f c v) (i : Fin k) (miss : ¬ Has f c v i) :
    ∃ x, c x = none ∧ Hits f v x := by
  classical
  obtain ⟨W,hW,hits⟩ := dep v
  by_contra! hn
  have assigned : ∀ x ∈ W, ∃ j, c x = some j := by
    intro x hx
    cases h : c x with
    | some j => exact ⟨j,rfl⟩
    | none => exact (hn x h (hits x hx)).elim
  let g := fun x => (c x).getD i
  have hg (x) (hx : x ∈ W) : c x = some (g x) := by
    obtain ⟨j,h⟩ := assigned x hx
    simp [g,h]
  have le := Finset.card_le_card_of_injOn (s := W)
    (t := Finset.univ.erase i) g (by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun eq => miss ⟨x,eq ▸ hg x hx,hits x hx⟩,
        Finset.mem_univ _⟩) (by
      intro x hx y hy hxy
      exact sc.uniq v le_rfl (g y) x y (by rw [← hxy]; exact hg x hx)
        (hg y hy) (hits x hx) (hits y hy))
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at le
  have := i.isLt
  omega

lemma fill {c : ℤ → Option (Fin k)} {v : ℤ} (dep : Deep f k)
    (sc : Sweep f c v) (A : Finset (Fin k)) :
    ∃ d : ℤ → Option (Fin k), Sweep f d v ∧
      (∀ x j, c x = some j → d x = some j) ∧ ∀ i ∈ A, Has f d v i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨c,sc,fun _ _ h => h,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨d,sd,sub,all⟩ := ih
    by_cases hi : Has f d v i
    · exact ⟨d,sd,sub,(Finset.forall_mem_insert i A (Has f d v)).mpr ⟨hi,all⟩⟩
    obtain ⟨z,hz,zv⟩ := fresh dep sd i hi
    let e := Function.update d z (some i)
    have ext (x j) (h : d x = some j) : e x = some j := by
      have ne : x ≠ z := by rintro rfl; simp_all
      simpa [e, ne] using h
    have ez : e z = some i := by simp [e]
    refine ⟨e,?_,fun x j h => ext x j (sub x j h),
      (Finset.forall_mem_insert i A (Has f e v)).mpr ⟨⟨z,ez,zv⟩,?_⟩⟩
    · constructor
      · intro j x hx
        by_cases ex : x = z
        · subst x; have := abs_le.mp zv; omega
        · exact sd.start j x (by simpa [e,ex] using hx)
      · intro t ht j x y hx hy xt yt
        have bad (w) (hw : d w = some i) (wt : Hits f t w) : False := by
          apply hi
          refine ⟨w,hw,?_⟩
          have := sd.start i w hw
          have hw' := abs_le.mp wt
          apply abs_le.mpr
          omega
        by_cases ex : x = z
        · subst x
          rw [ez] at hx
          cases hx
          by_cases ey : y = z
          · exact ey.symm
          · exact (bad y (by simpa [e,ey] using hy) yt).elim
        · by_cases ey : y = z
          · subst y
            rw [ez] at hy
            cases hy
            exact (bad x (by simpa [e,ex] using hx) xt).elim
          · exact sd.uniq t ht j x y (by simpa [e,ex] using hx)
              (by simpa [e,ey] using hy) xt yt
    · intro j hj
      obtain ⟨w,hw,hit⟩ := all j hj
      exact ⟨w,ext w j hw,hit⟩

lemma sweep_finite (dep : Deep f k) (S : Finset ℤ) :
    ∃ c : ℤ → Option (Fin k), (∀ v ∈ S, ∀ i, Has f c v i) ∧
      ∀ t, (∀ v ∈ S, v ≤ t) → Sweep f c t := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => none,by simp,fun _ _ => ⟨by simp,by simp⟩⟩
  | insert v S hv ih =>
    obtain ⟨c,hc,sc⟩ := ih
    obtain ⟨d,sd,sub,cover⟩ := fill dep (sc v fun w hw => (hv w hw).le) Finset.univ
    refine ⟨d,(Finset.forall_mem_insert v S (fun w => ∀ i, Has f d w i)).mpr
      ⟨fun i => cover i (Finset.mem_univ _),?_⟩,?_⟩
    · intro w hw i
      obtain ⟨x,hx,hit⟩ := hc w hw i
      exact ⟨x,sub x i hx,hit⟩
    · intro t ht
      have vt := ht v (Finset.mem_insert_self _ _)
      exact ⟨fun j x hx => (sd.start j x hx).trans vt,
        fun u hu => sd.uniq u (vt.trans hu)⟩

theorem partition (hk : 0 < k) (dep : Deep f k)
    (bd : ∀ x, f x ≤ (k:ℤ) - 1) :
    ∃ c : ℤ → Fin k, ∀ v i, ∃ x, c x = i ∧ Hits f v x := by
  classical
  let zero : Fin k := ⟨0,hk⟩
  let F := fun v : ℤ => {c : ℤ → Fin k | ∀ i, ∃ x, c x = i ∧ Hits f v x}
  have closed (v : ℤ) : IsClosed (F v) := by
    let W := (Finset.Icc (v - k : ℤ) (v + k)).filter fun x => Hits f v x
    have eq : F v = ⋂ i : Fin k, ⋃ x : ↥W, {c : ℤ → Fin k | c x = i} := by
      ext c
      simp only [F,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion]
      constructor
      · intro h i
        obtain ⟨x,hx,hit⟩ := h i
        refine ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,hit⟩⟩,hx⟩
        have := bd x
        have := abs_le.mp hit
        omega
      · intro h i
        obtain ⟨x,hx⟩ := h i
        exact ⟨x,hx,(Finset.mem_filter.mp x.property).2⟩
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iUnion_of_finite fun x =>
      isClosed_eq (continuous_apply _) continuous_const
  have finite (S : Finset ℤ) : (⋂ i ∈ S, F i).Nonempty := by
    obtain ⟨c,hc,_⟩ := sweep_finite dep S
    refine ⟨fun x => (c x).getD zero,Set.mem_iInter.mpr fun v =>
      Set.mem_iInter.mpr fun hv i => ?_⟩
    obtain ⟨x,hx,hit⟩ := hc v hv i
    exact ⟨x,by simp [hx],hit⟩
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty closed finite
  exact ⟨c,fun v => Set.mem_iInter.mp hc v⟩

end PathDomatic
