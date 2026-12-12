import Target

namespace TomonProof

variable {m : ℕ}

def before (label : Fin m → Bool) (i j : Fin m) : Prop :=
  (label i = false ∧ label j = true) ∨ (label i = label j ∧ j < i)

theorem before_trans {label : Fin m → Bool} {i j k : Fin m}
    (hij : before label i j) (hjk : before label j k) : before label i k := by
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rcases hjk with ⟨hj', hk⟩ | ⟨hj', hk⟩
  · simp_all
  · exact Or.inl ⟨hi, hj' ▸ hj⟩
  · exact Or.inl ⟨hi.trans hj', hk⟩
  · exact Or.inr ⟨hi.trans hj', hk.trans hj⟩

theorem rank_lt_of_before {label : Fin m → Bool} {i j : Fin m}
    (h : before label i j) : TomonNoiseRank label i < TomonNoiseRank label j := by
  classical
  unfold TomonNoiseRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  let lower (i : Fin m) := (Finset.univ : Finset (Fin m)).filter fun a =>
    (label a = false ∧ label i = true) ∨ (label a = label i ∧ i < a)
  change lower i ⊆ lower j ∧ lower i ≠ lower j
  have hmem (i j : Fin m) : i ∈ lower j ↔ before label i j := by simp [lower, before]
  refine ⟨fun k hk => (hmem k j).mpr (before_trans ((hmem k i).mp hk) h), ?_⟩
  intro he
  have hh := (hmem i i).mp (he ▸ (hmem i j).mpr h)
  rcases hh with ⟨h0, h1⟩ | ⟨_, hh⟩
  · simp_all
  · exact (lt_irrefl _) hh

theorem rank_lt_iff {label : Fin m → Bool} {i j : Fin m} (hij : i < j) :
    TomonNoiseRank label i < TomonNoiseRank label j ↔ label i = false ∧ label j = true := by
  refine ⟨fun h => ?_, fun h => rank_lt_of_before (Or.inl h)⟩
  by_contra hn
  have hb : before label j i := by
    cases hi : label i <;> cases hj : label j <;> simp_all [before]
  exact (not_lt_of_gt (rank_lt_of_before hb)) h

theorem cover_iff {label : Fin m → Bool} {i j : Fin m} :
    TomonPermutationCover (TomonNoiseRank label) i j ↔
      i < j ∧ label i = false ∧ label j = true := by
  refine ⟨fun h => ⟨h.1, (rank_lt_iff h.1).mp h.2.1⟩, ?_⟩
  rintro ⟨hij, hi, hj⟩
  refine ⟨hij, (rank_lt_iff hij).mpr ⟨hi, hj⟩, ?_⟩
  rintro a hia haj ⟨hla, har⟩
  have ht := ((rank_lt_iff hia).mp hla).2
  have hf := ((rank_lt_iff haj).mp har).1
  simp_all

def decreasingOn (I : Finset (Fin m)) (label : Fin m → Bool) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → label j = true → label i = true

theorem independent_iff (I : Finset (Fin m)) (label : Fin m → Bool) :
    TomonIsIndependent (TomonPermutationAdjacent (TomonNoiseRank label)) I ↔
      decreasingOn I label := by
  constructor
  · intro h i hi j hj hij hjt
    cases hit : label i
    · exact (h i hi j hj (Or.inl (cover_iff.mpr ⟨hij, hit, hjt⟩))).elim
    · rfl
  · intro h i hi j hj hadj
    rcases hadj with hcover | hcover
    · obtain ⟨hlt, hif, hjt⟩ := cover_iff.mp hcover
      have hit := h i hi j hj hlt hjt
      simp_all
    · obtain ⟨hlt, hjf, hit⟩ := cover_iff.mp hcover
      have hjt := h j hj i hi hlt hit
      simp_all


private def prefixMask (n : ℕ) (k : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (i.val < k.val)

private def IsPrefix {n : ℕ} (mask : Fin n → Bool) : Prop :=
  ∀ i j, i < j → mask j = true → mask i = true

private noncomputable def prefixEquiv (n : ℕ) :
    Fin (n + 1) ≃ {mask : Fin n → Bool // IsPrefix mask} := by
  classical
  refine Equiv.ofBijective (fun k => ⟨prefixMask n k, ?_⟩) ⟨?_, ?_⟩
  · intro i j hij hj
    have hj' : j.val < k.val := of_decide_eq_true hj
    exact decide_eq_true (lt_trans hij hj')
  · intro k l h
    apply Fin.ext
    by_contra hne
    have distinguish (a b : Fin (n + 1)) (hab : a.val < b.val)
        (heq : prefixMask n a = prefixMask n b) : False := by
      let i : Fin n := ⟨a.val, by omega⟩
      have he := congrFun heq i
      simp [prefixMask, i, hab] at he
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact distinguish k l hlt (congrArg Subtype.val h)
    · exact distinguish l k hgt (congrArg Subtype.val h.symm)
  · rintro ⟨mask, hmask⟩
    let zeros := Finset.univ.filter fun i => mask i = false
    by_cases hn : zeros.Nonempty
    · let j := zeros.min' hn
      have hj : mask j = false := (Finset.mem_filter.mp (zeros.min'_mem hn)).2
      refine ⟨⟨j.val, by omega⟩, Subtype.ext (funext fun i => ?_)⟩
      change decide (i.val < j.val) = mask i
      by_cases hij : i < j
      · cases hi : mask i
        · have hjle := zeros.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact (not_le_of_gt hij hjle).elim
        · exact decide_eq_true hij
      · have hi : mask i = false := by
          cases he : mask i
          · rfl
          · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
            · have ht := hmask j i hji he
              simp_all
            · simp_all
        simpa [hi] using decide_eq_false hij
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, Subtype.ext (funext fun i => ?_)⟩
      change decide (i.val < n) = mask i
      cases hi : mask i
      · exact (hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
      · exact decide_eq_true i.isLt

private def SelectedPrefix {m : ℕ} (I : Finset (Fin m)) (mask : I → Bool) : Prop :=
  ∀ i j, i < j → mask j = true → mask i = true

private noncomputable def selectedPrefixEquiv {m : ℕ} (I : Finset (Fin m)) :
    {mask : I → Bool // SelectedPrefix I mask} ≃
      {mask : Fin I.card → Bool // IsPrefix mask} := by
  let e := I.orderIsoOfFin rfl
  refine (Equiv.arrowCongr e.symm.toEquiv (Equiv.refl Bool)).subtypeEquiv ?_
  intro mask
  change SelectedPrefix I mask ↔ IsPrefix (mask ∘ e)
  constructor
  · intro h i j hij
    exact h (e i) (e j) (e.strictMono hij)
  · intro h i j hij
    simpa using h (e.symm i) (e.symm j) (e.symm.strictMono hij)

private noncomputable def labelEquiv {m : ℕ} (I : Finset (Fin m)) :
    {label : Fin m → Bool // decreasingOn I label} ≃
      {mask : I → Bool // SelectedPrefix I mask} × ({i : Fin m // i ∉ I} → Bool) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Bool)
  refine (e.subtypeEquiv (p := decreasingOn I)
      (q := fun pair => SelectedPrefix I pair.1) ?_).trans
    Equiv.prodSubtypeFstEquivSubtypeProd
  intro label
  change decreasingOn I label ↔ SelectedPrefix I (fun i => label i.val)
  constructor
  · intro h i j hij
    exact h i i.property j j.property hij
  · intro h i hi j hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ hij



theorem event_card {m : ℕ} (I : Finset (Fin m)) :
    Nat.card {label : Fin m → Bool //
      TomonIsIndependent (TomonPermutationAdjacent (TomonNoiseRank label)) I} =
      (I.card + 1) * 2 ^ (m - I.card) := by
  classical
  let eventEquiv := (Equiv.refl (Fin m → Bool)).subtypeEquiv (independent_iff I)
  have hprefix :
      Fintype.card {mask : I → Bool // SelectedPrefix I mask} = I.card + 1 := by
    rw [Fintype.card_congr ((selectedPrefixEquiv I).trans (prefixEquiv I.card).symm),
      Fintype.card_fin]
  have hcompl : Fintype.card {i : Fin m // i ∉ I} = m - I.card := by
    rw [Fintype.card_subtype_compl (· ∈ I), Fintype.card_fin, Fintype.card_coe]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (eventEquiv.trans (labelEquiv I)), Fintype.card_prod,
    hprefix, Fintype.card_fun, Fintype.card_bool, hcompl]

end TomonProof
