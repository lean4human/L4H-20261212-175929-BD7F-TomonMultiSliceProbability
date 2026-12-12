import TomonGeometry

open scoped BigOperators

namespace TomonProof

private noncomputable def allEquiv {S T : Type} (P : S → T → Prop) :
    {f : S → T // ∀ s, P s (f s)} ≃ (∀ s, {t : T // P s t}) where
  toFun f s := ⟨f.val s, f.property s⟩
  invFun f := ⟨fun s => (f s).val, fun s => (f s).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem all_card {S T : Type} [Fintype S] [Finite T] (P : S → T → Prop) :
    Nat.card {f : S → T // ∀ s, P s (f s)} =
      ∏ s, Nat.card {t : T // P s t} := by
  rw [Nat.card_congr (allEquiv P), Nat.card_pi]

def prefixRestriction {T : Type} {j : ℕ} (f : Fin (j + 1) → T) : Fin j → T :=
  fun i => f i.castSucc

private theorem prefixRestriction_snoc {T : Type} {j : ℕ} (f : Fin j → T) (x : T) :
    prefixRestriction (Fin.snoc (α := fun _ => T) f x) = f :=
  @Fin.init_snoc j (fun _ => T) x f

def PrefixGood {T : Type} (step : ∀ j, (Fin j → T) → T → Prop) :
    (j : ℕ) → (Fin j → T) → Prop
  | 0, _ => True
  | j + 1, f => PrefixGood step j (prefixRestriction f) ∧ step j (prefixRestriction f) (f (Fin.last j))

private noncomputable def prefixStepEquiv {T : Type}
    (step : ∀ j, (Fin j → T) → T → Prop) (j : ℕ) :
    {f : Fin (j + 1) → T // PrefixGood step (j + 1) f} ≃
      Σ p : {f : Fin j → T // PrefixGood step j f}, {t : T // step j p.val t} where
  toFun f := ⟨⟨prefixRestriction f.val, f.property.1⟩, ⟨f.val (Fin.last j), f.property.2⟩⟩
  invFun p := ⟨Fin.snoc p.1.val p.2.val, by
    simpa [PrefixGood, prefixRestriction_snoc] using And.intro p.1.property p.2.property⟩
  left_inv f := Subtype.ext (Fin.snoc_init_self f.val)
  right_inv p := by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact @Fin.init_snoc j (fun _ => T) p.2.val p.1.val
    · exact @Fin.snoc_last j (fun _ => T) p.2.val p.1.val

theorem prefix_card_le {T : Type} [Finite T]
    (step : ∀ j, (Fin j → T) → T → Prop) {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ j < k, ∀ p, (Nat.card {t : T // step j p t} : ℝ) ≤ B) :
    (Nat.card {f : Fin k → T // PrefixGood step k f} : ℝ) ≤ B ^ k := by
  classical
  induction k with
  | zero =>
    have he : {f : Fin 0 → T // PrefixGood step 0 f} ≃ (Fin 0 → T) :=
      Equiv.subtypeUnivEquiv (fun _ => trivial)
    rw [Nat.card_congr he, Nat.card_fun, Nat.card_fin, pow_zero, pow_zero]
    norm_num
  | succ j ih =>
    let P := {f : Fin j → T // PrefixGood step j f}
    let : Fintype P := Fintype.ofFinite P
    rw [Nat.card_congr (prefixStepEquiv step j), Nat.card_sigma, Nat.cast_sum, pow_succ]
    calc
      _ ≤ ∑ _p : P, B := Finset.sum_le_sum (fun p _ => bound j (Nat.lt_succ_self j) p.val)
      _ = (Nat.card P : ℝ) * B := by simp [Nat.card_eq_fintype_card]
      _ ≤ B ^ j * B := mul_le_mul_of_nonneg_right
        (ih (fun i hi => bound i (Nat.lt_succ_of_lt hi))) hB

theorem prod_add_one_le {S : Type} [Fintype S] [Nonempty S] (c : S → ℕ) :
    (∏ s, ((c s : ℝ) + 1)) ≤
      ((∑ s, (c s : ℝ)) / Fintype.card S + 1) ^ Fintype.card S := by
  classical
  let N := Fintype.card S
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset S)
    (fun _ => (N : ℝ)⁻¹) (fun s => (c s : ℝ) + 1)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [N, hN]) (fun _ _ => by positivity)
  have hp := pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) h N
  have hmean : (∑ s : S, (N : ℝ)⁻¹ * ((c s : ℝ) + 1)) =
      (∑ s, (c s : ℝ)) / (N : ℝ) + 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (N : ℝ)⁻¹ * ((∑ s, (c s : ℝ)) + N) = _
    rw [mul_add, inv_mul_cancel₀ hN, div_eq_mul_inv, mul_comm ((N : ℝ)⁻¹)]
  have hprod : (∏ s : S, ((c s : ℝ) + 1)) ^ ((N : ℝ)⁻¹) =
      ∏ s : S, (((c s : ℝ) + 1) ^ ((N : ℝ)⁻¹)) :=
    (Real.finsetProd_rpow Finset.univ (fun s => (c s : ℝ) + 1) (fun _ _ => by positivity) _).symm
  rw [← hprod, hmean, ← Real.rpow_natCast _ N,
    ← Real.rpow_mul (Finset.prod_nonneg (fun _ _ => by positivity)),
    inv_mul_cancel₀ hN, Real.rpow_one] at hp
  exact hp

end TomonProof
