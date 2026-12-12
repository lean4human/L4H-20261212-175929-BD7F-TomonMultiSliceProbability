import TomonGeometry

open scoped BigOperators

namespace TomonProof

variable {m k : ℕ}

abbrev Layer (m k : ℕ) := Fin (m ^ k / m) → Fin m → Bool

def sliceKey (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k) (x : Fin (m ^ k)) :
    Fin (m ^ k / m) :=
  ⟨_, sliceNumber_lt seed hm hj (rankGood seed hm j hj.le) x⟩

def sliceIndex (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k) (x : Fin (m ^ k)) :
    Fin m :=
  ⟨_, index_lt seed hm (rankGood seed hm j hj.le) x⟩

private theorem slice_key_components (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    {x y : Fin (m ^ k)} (he : sliceKey seed hm hj x = sliceKey seed hm hj y) :
    blockAt m (j + 1) x = blockAt m (j + 1) y ∧
      TomonSlicePermutation m k seed j x = TomonSlicePermutation m k seed j y := by
  have hgood := (rankGood seed hm j hj.le).1
  have hp : 0 < m ^ j := pow_pos hm _
  have h := congrArg Fin.val he
  change blockAt m (j + 1) x * m ^ j + TomonSlicePermutation m k seed j x =
    blockAt m (j + 1) y * m ^ j + TomonSlicePermutation m k seed j y at h
  have hblock (z : Fin (m ^ k)) :
      (blockAt m (j + 1) z * m ^ j + TomonSlicePermutation m k seed j z) / m ^ j =
      blockAt m (j + 1) z := by
    rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hgood z), Nat.add_zero]
  have hb := congrArg (· / m ^ j) h
  rw [hblock x, hblock y] at hb
  exact ⟨hb, Nat.add_left_cancel (by simpa only [hb] using h)⟩

private theorem slice_index_lt (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    {x y : Fin (m ^ k)} (he : sliceKey seed hm hj x = sliceKey seed hm hj y) (hxy : x < y) :
    sliceIndex seed hm hj x < sliceIndex seed hm hj y :=
  let h := slice_key_components seed hm hj he
  index_lt_index seed hxy h.1 h.2

noncomputable def sliceSubset (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    (I : Finset (Fin (m ^ k))) (s : Fin (m ^ k / m)) : Finset (Fin m) :=
  (I.filter fun x => sliceKey seed hm hj x = s).image (sliceIndex seed hm hj)

theorem sum_subset_card (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    (I : Finset (Fin (m ^ k))) :
    ∑ s, (sliceSubset seed hm hj I s).card = I.card := by
  classical
  have hc (s : Fin (m ^ k / m)) :
      (sliceSubset seed hm hj I s).card = (I.filter fun x => sliceKey seed hm hj x = s).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hxs := (Finset.mem_filter.mp hx).2
    have hys := (Finset.mem_filter.mp hy).2
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact (ne_of_lt (slice_index_lt seed hm hj (hxs.trans hys.symm) hlt) he).elim
    · exact heq
    · exact (ne_of_gt (slice_index_lt seed hm hj (hys.trans hxs.symm) hgt) he).elim
  simp_rw [hc]
  exact (Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

def LayerGood (I : Finset (Fin (m ^ k))) (seed : TomonSample m k) (hm : 0 < m)
    {j : ℕ} (hj : j < k) (layer : Layer m k) : Prop :=
  ∀ s, TomonIsIndependent (TomonPermutationAdjacent (TomonNoiseRank (layer s)))
    (sliceSubset seed hm hj I s)

private theorem lt_of_sliceIndex_lt (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    {x y : Fin (m ^ k)} (he : sliceKey seed hm hj x = sliceKey seed hm hj y)
    (hidx : sliceIndex seed hm hj x < sliceIndex seed hm hj y) : x < y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exact ((lt_irrefl _) hidx).elim
  · exact ((not_lt_of_gt (slice_index_lt seed hm hj he.symm hgt)) hidx).elim

private theorem step_rank' (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    (x : Fin (m ^ k)) :
    TomonSlicePermutation m k seed (j + 1) x = m * TomonSlicePermutation m k seed j x +
      TomonNoiseRank (seed ⟨j, hj⟩ (sliceKey seed hm hj x)) (sliceIndex seed hm hj x) :=
  step_rank seed hm hj (rankGood seed hm j hj.le) x

private theorem same_slice_order (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    {x y : Fin (m ^ k)} (he : sliceKey seed hm hj x = sliceKey seed hm hj y) :
    TomonSlicePermutation m k seed (j + 1) x < TomonSlicePermutation m k seed (j + 1) y ↔
      TomonNoiseRank (seed ⟨j, hj⟩ (sliceKey seed hm hj x)) (sliceIndex seed hm hj x) <
      TomonNoiseRank (seed ⟨j, hj⟩ (sliceKey seed hm hj x)) (sliceIndex seed hm hj y) := by
  rw [step_rank' seed hm hj x, step_rank' seed hm hj y, ← he,
    (slice_key_components seed hm hj he).2, Nat.add_lt_add_iff_left]

private theorem global_cover_of_local (seed : TomonSample m k) (hm : 0 < m) {j : ℕ} (hj : j < k)
    {x y : Fin (m ^ k)} (he : sliceKey seed hm hj x = sliceKey seed hm hj y)
    (h : TomonPermutationCover (TomonNoiseRank (seed ⟨j, hj⟩ (sliceKey seed hm hj x)))
      (sliceIndex seed hm hj x) (sliceIndex seed hm hj y)) :
    TomonPermutationCover (TomonSlicePermutation m k seed k) x y := by
  obtain ⟨hb, hr⟩ := slice_key_components seed hm hj he
  let b := blockAt m (j + 1) x
  let t := TomonSlicePermutation m k seed j x
  have hx : InSlice seed (j + 1) b t x := ⟨rfl, by simp [t]⟩
  have hy : InSlice seed (j + 1) b t y := ⟨hb.symm, by simpa [t] using hr.symm⟩
  apply (sliceCover_iff seed hm (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k) hx hy).mpr
  refine ⟨lt_of_sliceIndex_lt seed hm hj he h.1, (same_slice_order seed hm hj he).mpr h.2.1, ?_⟩
  rintro a ha hxa hay ⟨h1, h2⟩
  have hax : sliceKey seed hm hj a = sliceKey seed hm hj x := by
    apply Fin.ext
    change blockAt m (j + 1) a * m ^ j + TomonSlicePermutation m k seed j a =
      blockAt m (j + 1) x * m ^ j + TomonSlicePermutation m k seed j x
    have ha' : TomonSlicePermutation m k seed j a = t := by simpa using ha.2
    rw [ha.1, ha']
  have h1' := (same_slice_order seed hm hj hax.symm).mp h1
  have h2' := (same_slice_order seed hm hj (hax.trans he)).mp h2
  rw [hax] at h2'
  exact h.2.2 _ (slice_index_lt seed hm hj hax.symm hxa)
    (slice_index_lt seed hm hj (hax.trans he) hay) ⟨h1', h2'⟩

theorem layerGood_of_global (I : Finset (Fin (m ^ k))) (seed : TomonSample m k) (hm : 0 < m)
    {j : ℕ} (hj : j < k)
    (h : TomonIsIndependent (TomonPermutationAdjacent (TomonSlicePermutation m k seed k)) I) :
    LayerGood I seed hm hj (seed ⟨j, hj⟩) := by
  classical
  intro s i hi l hl hadj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨hxI, hxs⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyI, hys⟩ := Finset.mem_filter.mp hy
  apply h x hxI y hyI
  rcases hadj with hadj | hadj
  · rw [← hxs] at hadj
    exact Or.inl (global_cover_of_local seed hm hj (hxs.trans hys.symm) hadj)
  · rw [← hys] at hadj
    exact Or.inr (global_cover_of_local seed hm hj (hys.trans hxs.symm) hadj)


theorem rank_congr {s₁ s₂ : TomonSample m k} {j : ℕ} (hj : j ≤ k)
    (h : ∀ i : Fin k, i.val < j → s₁ i = s₂ i) :
    TomonSlicePermutation m k s₁ j = TomonSlicePermutation m k s₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < k := hj
    have hr := ih hj'.le (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hl (p : j < k) : s₁ ⟨j, p⟩ = s₂ ⟨j, p⟩ := h _ (Nat.lt_succ_self j)
    funext x
    simp only [TomonSlicePermutation, hr, hl]

theorem layerGood_congr {I : Finset (Fin (m ^ k))} {s₁ s₂ : TomonSample m k} (hm : 0 < m)
    {j : ℕ} (hj : j < k) (layer : Layer m k)
    (hr : TomonSlicePermutation m k s₁ j = TomonSlicePermutation m k s₂ j) :
    LayerGood I s₁ hm hj layer ↔ LayerGood I s₂ hm hj layer := by
  classical
  have keyEq : sliceKey s₁ hm hj = sliceKey s₂ hm hj := by
    funext x
    apply Fin.ext
    simp only [sliceKey, hr]
  have indexEq : sliceIndex s₁ hm hj = sliceIndex s₂ hm hj := by
    funext x
    apply Fin.ext
    simp only [sliceIndex, indexAt, sliceAt, hr]
  simp only [LayerGood, sliceSubset, keyEq, indexEq]

end TomonProof
