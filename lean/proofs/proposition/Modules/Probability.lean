import Counting
import Layer

open scoped BigOperators

namespace TomonProof

variable {m k : ℕ}

private def extendPrefix {j : ℕ} (p : Fin j → Layer m k) : TomonSample m k :=
  fun i => if hi : i.val < j then p ⟨i.val, hi⟩ else fun _ _ => false

private def truncate (seed : TomonSample m k) {j : ℕ} (hj : j ≤ k) :
    Fin j → Layer m k := fun i => seed (Fin.castLE hj i)

private def LayerStep (I : Finset (Fin (m ^ k))) (hm : 0 < m)
    (j : ℕ) (p : Fin j → Layer m k) (layer : Layer m k) : Prop :=
  ∃ hj : j < k, LayerGood I (extendPrefix p) hm hj layer

private theorem prefixGood_of_global (I : Finset (Fin (m ^ k))) (hm : 0 < m)
    (seed : TomonSample m k)
    (h : TomonIsIndependent (TomonPermutationAdjacent (TomonSlicePermutation m k seed k)) I)
    (j : ℕ) (hj : j ≤ k) :
    PrefixGood (LayerStep I hm) j (truncate seed hj) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    have hj' : j < k := hj
    have hinit : prefixRestriction (truncate seed hj) = truncate seed hj'.le := rfl
    unfold PrefixGood
    rw [hinit]
    refine ⟨ih hj'.le, ⟨hj', ?_⟩⟩
    have hr : TomonSlicePermutation m k (extendPrefix (truncate seed hj'.le)) j =
        TomonSlicePermutation m k seed j := by
      apply rank_congr hj'.le
      intro i hi
      simp [extendPrefix, truncate, hi, Fin.castLE]
    exact (layerGood_congr hm hj' _ hr).mpr (layerGood_of_global I seed hm hj' h)

private theorem layer_card (I : Finset (Fin (m ^ k))) (hm : 0 < m)
    {j : ℕ} (hj : j < k) (seed : TomonSample m k) :
    Nat.card {layer : Layer m k // LayerGood I seed hm hj layer} =
      ∏ s, (((sliceSubset seed hm hj I s).card + 1) *
        2 ^ (m - (sliceSubset seed hm hj I s).card)) := by
  unfold LayerGood
  rw [all_card (fun s (label : Fin m → Bool) =>
    TomonIsIndependent (TomonPermutationAdjacent (TomonNoiseRank label))
      (sliceSubset seed hm hj I s))]
  exact Finset.prod_congr rfl (fun s _ => event_card _)

private theorem layer_size (m k : ℕ) :
    Fintype.card (Layer m k) = 2 ^ (m * (m ^ k / m)) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, pow_mul]

private theorem layer_card_bound (I : Finset (Fin (m ^ k))) (hm : 0 < m)
    {j : ℕ} (hj : j < k) (seed : TomonSample m k) :
    (Nat.card {layer : Layer m k // LayerGood I seed hm hj layer} : ℝ) ≤
      (Fintype.card (Layer m k) : ℝ) * ((2 : ℝ) ^ I.card)⁻¹ *
        ((I.card : ℝ) / (m ^ k / m : ℕ) + 1) ^ (m ^ k / m) := by
  classical
  let N := m ^ k / m
  let c (s : Fin N) := (sliceSubset seed hm hj I s).card
  have hN : 0 < N := Nat.div_pos (by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos hm _)) hm
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc (s : Fin N) : c s ≤ m := by
    simpa [c] using Finset.card_le_univ (sliceSubset seed hm hj I s)
  have hsum : ∑ s, c s = I.card := sum_subset_card seed hm hj I
  have hsumR : ∑ s, (c s : ℝ) = I.card := by exact_mod_cast hsum
  have htot : I.card ≤ m * N := by
    rw [← hsum]
    have h : (∑ s : Fin N, c s) ≤ ∑ _s : Fin N, m :=
      Finset.sum_le_sum (fun s _ => hc s)
    simpa [Nat.mul_comm] using h
  have hexp : ∑ s, (m - c s) = m * N - I.card := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun s _ => hc s), hsum]
    simp [Nat.mul_comm]
  have hpow : (2 : ℝ) ^ (m * N - I.card) =
      (Fintype.card (Layer m k) : ℝ) * ((2 : ℝ) ^ I.card)⁻¹ := by
    rw [layer_size]
    push_cast
    have he := congrArg (fun b : ℕ => (2 : ℝ) ^ b) (Nat.sub_add_cancel htot)
    rw [pow_add] at he
    rw [← he]
    field_simp
  have hmean := prod_add_one_le c
  rw [hsumR, Fintype.card_fin] at hmean
  rw [layer_card I hm hj seed]
  change ((∏ s, (c s + 1) * 2 ^ (m - c s) : ℕ) : ℝ) ≤ _
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hexp, hpow, mul_comm]
  exact mul_le_mul_of_nonneg_left hmean (by positivity)


theorem multiSlice : TomonMultiSliceProbability := by
  classical
  intro k hk _
  dsimp only
  generalize hm_def : (2 : ℕ) ^ (k / 2) = m
  intro I
  have hm : 0 < m := by
    subst m
    positivity
  let N := m ^ k / m
  let M : ℝ := (I.card : ℝ) / (N : ℝ) + 1
  let C : ℝ := Fintype.card (Layer m k)
  let B := C * ((2 : ℝ) ^ I.card)⁻¹ * M ^ N
  have hB : 0 ≤ B := by dsimp [B, C, M]; positivity
  have hcount := prefix_card_le (LayerStep I hm) hB (k := k) (by
    intro j hj p
    have he (l : Layer m k) : LayerStep I hm j p l ↔
        LayerGood I (extendPrefix p) hm hj l := by simp [LayerStep, hj]
    rw [Nat.card_congr ((Equiv.refl (Layer m k)).subtypeEquiv he)]
    exact layer_card_bound I hm hj (extendPrefix p))
  let event (seed : TomonSample m k) :=
    TomonIsIndependent (TomonPermutationAdjacent (TomonSlicePermutation m k seed k)) I
  have imp (seed : TomonSample m k) (h : event seed) :
      PrefixGood (LayerStep I hm) k seed := by
    have ht : truncate seed (le_rfl : k ≤ k) = seed := rfl
    simpa only [ht] using prefixGood_of_global I hm seed h k le_rfl
  have hle : Nat.card {seed // event seed} ≤
      Nat.card {seed : TomonSample m k // PrefixGood (LayerStep I hm) k seed} :=
    Nat.card_le_card_of_injective (fun x : {seed // event seed} =>
      (⟨x.val, imp x.val x.property⟩ : {seed : TomonSample m k // _}))
      (fun x y h => by
        apply Subtype.ext
        exact congrArg (fun z : {seed : TomonSample m k // PrefixGood (LayerStep I hm) k seed} =>
          z.val) h)
  change TomonUniformProbability event ≤ _
  unfold TomonUniformProbability
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  change (Nat.card {seed // event seed} : ℝ) / C ^ k ≤ _
  have hprob := div_le_div_of_nonneg_right
    ((Nat.cast_le.mpr hle).trans hcount) (by dsimp [C]; positivity : 0 ≤ C ^ k)
  refine hprob.trans_eq ?_
  have hC : C ≠ 0 := by
    dsimp [C]
    rw [layer_size, Nat.cast_pow]
    positivity
  have hd : N * m = m ^ k := Nat.div_mul_cancel (dvd_pow_self _ hk.ne')
  have hdR : (N : ℝ) * m = ((m ^ k : ℕ) : ℝ) := by exact_mod_cast hd
  have hratio : (I.card : ℝ) / (N : ℝ) =
      ((I.card * m : ℕ) : ℝ) / ((m ^ k : ℕ) : ℝ) := by
    push_cast
    rw [← show (N : ℝ) * m = (m : ℝ) ^ k by exact_mod_cast hdR]
    field_simp
  calc
    B ^ k / C ^ k = ((2 : ℝ) ^ (I.card * k))⁻¹ * M ^ (k * N) := by
      dsimp [B]
      rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm N k]
      field_simp
    _ = _ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp only [M, N, hratio]

end TomonProof
