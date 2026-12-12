import TomonBinary

def TomonSliceCover {n : ℕ} (rank : Fin n → ℕ) (inSlice : Fin n → Prop)
    (i j : Fin n) : Prop :=
  i < j ∧ rank i < rank j ∧
    ∀ a, inSlice a → i < a → a < j → ¬ (rank i < rank a ∧ rank a < rank j)

namespace TomonProof

variable {m : ℕ}

private theorem noiseRank_lt (label : Fin m → Bool) (i : Fin m) :
    TomonNoiseRank label i < m := by
  classical
  unfold TomonNoiseRank
  calc
    _ < (Finset.univ : Finset (Fin m)).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
        intro he
        have hi := Finset.mem_univ i
        rw [← he] at hi
        simp at hi⟩
    _ = m := by simp

private theorem noiseRank_injective (label : Fin m → Bool) :
    Function.Injective (TomonNoiseRank label) := by
  intro i j he
  by_contra hn
  have hb : before label i j ∨ before label j i := by
    rcases lt_or_gt_of_ne hn with hij | hij <;>
      cases hi : label i <;> cases hj : label j <;> simp_all [before]
  rcases hb with hb | hb
  · exact (ne_of_lt (rank_lt_of_before hb)) he
  · exact (ne_of_gt (rank_lt_of_before hb)) he

variable {k : ℕ} (seed : TomonSample m k)

def blockAt (m : ℕ) (level : ℕ) (x : Fin (m ^ k)) : ℕ :=
  x.val / m ^ level

def RankGood (j : ℕ) : Prop :=
  (∀ x, TomonSlicePermutation m k seed j x < m ^ j) ∧
    ∀ x y, blockAt m j x = blockAt m j y →
      TomonSlicePermutation m k seed j x = TomonSlicePermutation m k seed j y → x = y

def sliceAt (j : ℕ) (x : Fin (m ^ k)) : Finset (Fin (m ^ k)) :=
  Finset.univ.filter fun y =>
    blockAt m (j + 1) y = blockAt m (j + 1) x ∧
      TomonSlicePermutation m k seed j y = TomonSlicePermutation m k seed j x

private theorem block_div (x : Fin (m ^ k)) (j : ℕ) :
    blockAt m j x / m = blockAt m (j + 1) x := by
  simp [blockAt, Nat.div_div_eq_div_mul, pow_succ]

private theorem slice_card_le (hm : 0 < m) {j : ℕ} (good : RankGood seed j)
    (x : Fin (m ^ k)) : (sliceAt seed j x).card ≤ m := by
  classical
  have hf : Function.Injective (fun y : sliceAt seed j x =>
      (⟨blockAt m j y.val % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
    intro y z he
    apply Subtype.ext
    obtain ⟨hyb, hyr⟩ : _ ∧ _ := (Finset.mem_filter.mp y.property).2
    obtain ⟨hzb, hzr⟩ : _ ∧ _ := (Finset.mem_filter.mp z.property).2
    have hq : blockAt m j y.val / m = blockAt m j z.val / m := by
      rw [block_div, block_div, hyb, hzb]
    have he' := congrArg Fin.val he
    change blockAt m j y.val % m = blockAt m j z.val % m at he'
    apply good.2 _ _ _ (hyr.trans hzr.symm)
    calc
      blockAt m j y.val = blockAt m j y.val % m + m * (blockAt m j y.val / m) :=
        (Nat.mod_add_div _ _).symm
      _ = blockAt m j z.val % m + m * (blockAt m j z.val / m) := by rw [he', hq]
      _ = blockAt m j z.val := Nat.mod_add_div _ _
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hf

def indexAt (j : ℕ) (x : Fin (m ^ k)) : ℕ :=
  ((sliceAt seed j x).filter (· < x)).card

theorem index_lt (hm : 0 < m) {j : ℕ} (good : RankGood seed j)
    (x : Fin (m ^ k)) : indexAt seed j x < m := by
  classical
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (slice_card_le seed hm good x)
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hx : x ∈ sliceAt seed j x := by simp [sliceAt]
  rw [← he] at hx
  simp at hx

theorem index_lt_index {j : ℕ} {x y : Fin (m ^ k)}
    (hxy : x < y) (hb : blockAt m (j + 1) x = blockAt m (j + 1) y)
    (hr : TomonSlicePermutation m k seed j x = TomonSlicePermutation m k seed j y) :
    indexAt seed j x < indexAt seed j y := by
  classical
  have hs : sliceAt seed j x = sliceAt seed j y := by simp [sliceAt, hb, hr]
  unfold indexAt
  rw [hs]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    have h := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hxy⟩
  · intro he
    have hx : x ∈ sliceAt seed j y := by simp [sliceAt, hb, hr]
    have h : x ∈ (sliceAt seed j y).filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← he] at h
    exact (lt_irrefl x) (Finset.mem_filter.mp h).2


private theorem block_lt (hm : 0 < m) {j : ℕ} (hj : j ≤ k) (x : Fin (m ^ k)) :
    blockAt m j x < m ^ (k - j) := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hm _)).mpr
  rw [← pow_add, Nat.sub_add_cancel hj]
  exact x.isLt

theorem sliceNumber_lt (hm : 0 < m) {j : ℕ} (hj : j < k)
    (good : RankGood seed j) (x : Fin (m ^ k)) :
    blockAt m (j + 1) x * m ^ j + TomonSlicePermutation m k seed j x < m ^ k / m := by
  have hb := block_lt hm (j := j + 1) (by omega : j + 1 ≤ k) x
  have hbase : (blockAt m (j + 1) x + 1) * m ^ j ≤ m ^ (k - (j + 1)) * m ^ j :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
  have hpow : m ^ k = m ^ (k - 1) * m := by
    rw [← pow_succ]
    congr 1
    omega
  have hdiv : m ^ k / m = m ^ (k - 1) := by
    rw [hpow, Nat.mul_div_cancel _ hm]
  calc
    _ < (blockAt m (j + 1) x + 1) * m ^ j := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (good.1 x) _
    _ ≤ m ^ (k - (j + 1)) * m ^ j := hbase
    _ = m ^ k / m := by
      rw [hdiv, ← pow_add]
      congr 1
      omega

theorem step_rank (hm : 0 < m) {j : ℕ} (hj : j < k)
    (good : RankGood seed j) (x : Fin (m ^ k)) :
    TomonSlicePermutation m k seed (j + 1) x =
      m * TomonSlicePermutation m k seed j x +
        TomonNoiseRank (seed ⟨j, hj⟩
          ⟨_, sliceNumber_lt seed hm hj good x⟩) ⟨_, index_lt seed hm good x⟩ := by
  have hindex :
      ((Finset.univ : Finset (Fin (m ^ k))).filter fun a =>
        a < x ∧ a.val / m ^ (j + 1) = x.val / m ^ (j + 1) ∧
          TomonSlicePermutation m k seed j a = TomonSlicePermutation m k seed j x).card =
        indexAt seed j x := by
    congr 1
    ext a
    simp [sliceAt, blockAt, and_left_comm, and_comm]
  have hs := sliceNumber_lt seed hm hj good x
  simp only [blockAt] at hs
  simp only [TomonSlicePermutation, Id.run, pure, hindex,
    dite_eq_left hj, dite_eq_left hs, dite_eq_left (index_lt seed hm good x), blockAt]

private theorem step_div (hm : 0 < m) {j : ℕ} (hj : j < k)
    (good : RankGood seed j) (x : Fin (m ^ k)) :
    TomonSlicePermutation m k seed (j + 1) x / m = TomonSlicePermutation m k seed j x := by
  rw [step_rank seed hm hj good x, Nat.mul_add_div hm,
    Nat.div_eq_of_lt (noiseRank_lt _ _), Nat.add_zero]

theorem rankGood (hm : 0 < m) (j : ℕ) (hj : j ≤ k) : RankGood seed j := by
  induction j with
  | zero =>
    constructor
    · simp [TomonSlicePermutation]
    · intro x y h _
      apply Fin.ext
      simpa [blockAt] using h
  | succ j ih =>
    have hj' : j < k := hj
    have good := ih (Nat.le_of_lt hj')
    constructor
    · intro x
      rw [step_rank seed hm hj' good x, pow_succ']
      have hnoise := noiseRank_lt
        (seed ⟨j, hj'⟩ ⟨_, sliceNumber_lt seed hm hj' good x⟩)
        ⟨_, index_lt seed hm good x⟩
      refine (Nat.add_lt_add_left hnoise _).trans_le ?_
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (good.1 x))
    · intro x y hb he
      have hr : TomonSlicePermutation m k seed j x = TomonSlicePermutation m k seed j y := by
        rw [← step_div seed hm hj' good x, ← step_div seed hm hj' good y, he]
      rw [step_rank seed hm hj' good x, step_rank seed hm hj' good y] at he
      simp only [hb, hr] at he
      have hi := noiseRank_injective _ (Nat.add_left_cancel he)
      have hiv : indexAt seed j x = indexAt seed j y := congrArg Fin.val hi
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact (ne_of_lt (index_lt_index seed hlt hb hr) hiv).elim
      · exact heq
      · exact (ne_of_gt (index_lt_index seed hgt hb.symm hr.symm) hiv).elim


private theorem rank_lt_later (hm : 0 < m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k)
    {x y : Fin (m ^ k)} (h : TomonSlicePermutation m k seed i x <
      TomonSlicePermutation m k seed i y) :
    TomonSlicePermutation m k seed j x < TomonSlicePermutation m k seed j y := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hij ih =>
    have hj' : j < k := hj
    have hlt := ih (Nat.le_of_lt hj')
    have good := rankGood seed hm j (Nat.le_of_lt hj')
    apply lt_of_not_ge
    intro hge
    have hd := Nat.div_le_div_right (c := m) hge
    rw [step_div seed hm hj' good y, step_div seed hm hj' good x] at hd
    exact (not_le_of_gt hlt) hd

private theorem rank_lt_iff_final (hm : 0 < m) {j : ℕ} (hj : j ≤ k)
    {x y : Fin (m ^ k)} (hxy : x ≠ y) (hb : blockAt m j x = blockAt m j y) :
    TomonSlicePermutation m k seed k x < TomonSlicePermutation m k seed k y ↔
      TomonSlicePermutation m k seed j x < TomonSlicePermutation m k seed j y := by
  refine ⟨?_, rank_lt_later seed hm hj le_rfl⟩
  intro hl
  rcases lt_trichotomy (TomonSlicePermutation m k seed j x)
      (TomonSlicePermutation m k seed j y) with h | h | h
  · exact h
  · exact (hxy ((rankGood seed hm j hj).2 x y hb h)).elim
  · exact ((not_lt_of_gt (rank_lt_later seed hm hj le_rfl h)) hl).elim

private theorem rank_prev (hm : 0 < m) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k)
    (x : Fin (m ^ k)) :
    TomonSlicePermutation m k seed j x / m = TomonSlicePermutation m k seed (j - 1) x := by
  have h : j - 1 < k := by omega
  simpa only [Nat.sub_add_cancel hj₁] using
    step_div seed hm h (rankGood seed hm (j - 1) (Nat.le_of_lt h)) x

def InSlice (j block tag : ℕ) (x : Fin (m ^ k)) : Prop :=
  blockAt m j x = block ∧ TomonSlicePermutation m k seed (j - 1) x = tag

theorem sliceCover_iff (hm : 0 < m) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k)
    {block tag : ℕ} {x y : Fin (m ^ k)}
    (hx : InSlice seed j block tag x) (hy : InSlice seed j block tag y) :
    TomonPermutationCover (TomonSlicePermutation m k seed k) x y ↔
      TomonSliceCover (TomonSlicePermutation m k seed j) (InSlice seed j block tag) x y := by
  have edgeOrder (hxy : x < y) := rank_lt_iff_final seed hm hj₂ hxy.ne (hx.1.trans hy.1.symm)
  constructor
  · rintro ⟨hxy, hr, hgap⟩
    refine ⟨hxy, (edgeOrder hxy).mp hr, ?_⟩
    rintro a ha hxa hay ⟨h1, h2⟩
    exact hgap a hxa hay
      ⟨(rank_lt_iff_final seed hm hj₂ hxa.ne (hx.1.trans ha.1.symm)).mpr h1,
        (rank_lt_iff_final seed hm hj₂ hay.ne (ha.1.trans hy.1.symm)).mpr h2⟩
  · rintro ⟨hxy, hr, hgap⟩
    refine ⟨hxy, (edgeOrder hxy).mpr hr, ?_⟩
    rintro a hxa hay ⟨h1, h2⟩
    have hlow : blockAt m j x ≤ blockAt m j a := Nat.div_le_div_right hxa.le
    have hhigh : blockAt m j a ≤ blockAt m j y := Nat.div_le_div_right hay.le
    have hb : blockAt m j a = block := le_antisymm (hhigh.trans_eq hy.1) (hx.1.symm.trans_le hlow)
    have h1' := (rank_lt_iff_final seed hm hj₂ hxa.ne (hx.1.trans hb.symm)).mp h1
    have h2' := (rank_lt_iff_final seed hm hj₂ hay.ne (hb.trans hy.1.symm)).mp h2
    have hlow' := Nat.div_le_div_right (c := m) h1'.le
    have hhigh' := Nat.div_le_div_right (c := m) h2'.le
    rw [rank_prev seed hm hj₁ hj₂ x, rank_prev seed hm hj₁ hj₂ a, hx.2] at hlow'
    rw [rank_prev seed hm hj₁ hj₂ a, rank_prev seed hm hj₁ hj₂ y, hy.2] at hhigh'
    exact hgap a ⟨hb, le_antisymm hhigh' hlow'⟩ hxa hay ⟨h1', h2'⟩

end TomonProof
