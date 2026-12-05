module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_00451.BKPComputation
public import Papers.arxiv_2506_00451.Equivalence

/-!
# BKP $n$-Point Equivalence, Wang--Yang Comparison, and Source Counterexamples

This module completes Section 4 (`\label{EFBKP}`) and Section 1 (`Theorem \ref{CNPFBKPi}`,
`Theorem \ref{EQ}`, and `\eqref{NPFBKP1i}`) of `Zhang_Type_B.tex`
(`arXiv:2506.00451v1`), proving:

1. **Odd-Exponent Averaging Operators $\mathcal{O}$ and $\tilde{\mathcal{O}}$**: sum-over-signs
   identities `avgO_eq_sum_signs`, `avgOTilde_eq_sum_signs`, `avgO_eq_avgOTilde_sub_negZero`, and
   `signEval_allNeg_avgOTilde`.
2. **Sign-Evaluation Compatibility**: commutation of `signEval K ε` with `invAddQuot`,
   `invAddDiffQuot`, `t0BKP`, `sBKP`, `fKernelLSeries`, `gKernelLSeries`, `altTailBKP`,
   `genSeriesBKP`, `hatABKP`, and `xiBKP`.
3. **Symmetry, Doubling, and BKP Equivalence**: `wyLHS_eq_neg_swap_first` (`\eqref{eqn:L=-L}`),
   `avgO_wySum_eq_two_mul_avgOTilde` (`\eqref{T1}`), `eq_st` (`\eqref{st}`), `eq_tO_O`
   (`\eqref{eqn:tO-O}`), the repaired `thm_EQ` (with `(∏ k : Fin n, zVar K n k)` as in
   `\eqref{original}` line 580), `thm_EQ_one_point`, bundled `thm_CNPFBKP`, and Wang--Yang's
   formula `thm_NPFBKP1` (`\eqref{NPFBKP1i}`).
4. **Refutations over $\mathbb{Q}$ (`README.md#formalization-notes`)**: compiling counterexamples to
   the un-multiplied
   statements of `Theorem \ref{EQ}` (lines 229--232 and 696--700) at $n = 1$ and $n = 2$ and to
   line 581 of `\eqref{original}` at $n = 1$ and $n = 2$.

## Main declarations

* `Papers.«arxiv-2506.00451».negZeroSign`, `Papers.«arxiv-2506.00451».allNegSign`,
  `Papers.«arxiv-2506.00451».avgO_eq_sum_signs`, `Papers.«arxiv-2506.00451».avgOTilde_eq_sum_signs`,
  `Papers.«arxiv-2506.00451».avgO_eq_avgOTilde_sub_negZero`: sign-averaging identities.
* `Papers.«arxiv-2506.00451».wySnTerm`, `Papers.«arxiv-2506.00451».kpSnTerm`,
  `Papers.«arxiv-2506.00451».wyCycleSum`, `Papers.«arxiv-2506.00451».kpDoubledCycleSum`,
  `Papers.«arxiv-2506.00451».wyLHS_eq_neg_swap_first`,
  `Papers.«arxiv-2506.00451».avgO_wySum_eq_two_mul_avgOTilde`,
  `Papers.«arxiv-2506.00451».eq_st`, `Papers.«arxiv-2506.00451».eq_tO_O`: Section 4 equivalence
  steps.
* `Papers.«arxiv-2506.00451».thm_EQ`, `Papers.«arxiv-2506.00451».thm_EQ_one_point`,
  `Papers.«arxiv-2506.00451».thm_CNPFBKP`, `Papers.«arxiv-2506.00451».thm_NPFBKP1`: repaired
  equivalence theorem, bundled `CNPFBKP`, and Wang--Yang BKP $n$-point formula.
* `Papers.«arxiv-2506.00451».thm_EQ_unmultiplied_counterexample_vacuum_two`,
  `Papers.«arxiv-2506.00451».thm_EQ_unmultiplied_counterexample_one`,
  `Papers.«arxiv-2506.00451».original_line581_counterexample_vacuum_two`,
  `Papers.«arxiv-2506.00451».original_line581_counterexample_one`: explicit counterexamples
  over `ℚ`.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Section 1
  (`Theorem \ref{CNPFBKPi}`, `\eqref{NPFBKP1i}`, `Theorem \ref{EQ}`, lines 169--235) and Section 4
  `\label{EFBKP}` (lines 569--702).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open HahnSeries Equiv

/-! ### Section 1: Odd-Mode Averaging Operators $\mathcal{O}$ and $\tilde{\mathcal{O}}$ -/

section AveragingO

/-- Sign assignment flipping only coordinate `0` (`k.1 = 0 ↦ -1`, others `↦ 1`). -/
def negZeroSign (n : ℕ) : Fin n → ℤˣ :=
  fun k ↦ if k.1 = 0 then -1 else 1

/-- Definitional unfolding of `negZeroSign`. -/
lemma negZeroSign_def (n : ℕ) : negZeroSign n = fun k : Fin n ↦ if k.1 = 0 then -1 else 1 := by
  rfl

/-- Sign assignment flipping every coordinate (`fun _ ↦ -1`). -/
def allNegSign (n : ℕ) : Fin n → ℤˣ :=
  fun _ ↦ -1

/-- Definitional unfolding of `allNegSign`. -/
lemma allNegSign_def (n : ℕ) : allNegSign n = fun _ : Fin n ↦ -1 := by rfl

private lemma univ_unitsInt : (Finset.univ : Finset ℤˣ) = {1, -1} := by
  ext u
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact Int.units_eq_one_or u

private lemma sum_unitsInt_zpow_succ (K : Type*) [CommRing K] (m : ℤ) :
    (∑ u : ℤˣ, ((unitsIntToUnits K u ^ (m + 1) : Kˣ) : K)) = if Odd m then (2 : K) else 0 := by
  have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
    ext
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, neg_one_sq]
  rw [univ_unitsInt, Finset.sum_pair (by decide), unitsIntToUnits_one, one_zpow, Units.val_one,
    unitsIntToUnits_neg, unitsIntToUnits_one]
  by_cases hm : Odd m
  · obtain ⟨r, rfl⟩ := hm
    have hpow : (-1 : Kˣ) ^ (2 * r + 1 + 1) = 1 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, zpow_mul, hsq, one_zpow]
    rw [ite_eq_left ⟨r, rfl⟩, hpow, Units.val_one, one_add_one_eq_two]
  · obtain ⟨r, rfl⟩ := Int.not_odd_iff_even.mp hm
    have hpow : (-1 : Kˣ) ^ (r + r + 1) = -1 := by
      rw [show r + r + 1 = 2 * r + 1 by omega, zpow_add, zpow_mul, hsq, one_zpow, one_mul,
        zpow_one]
    rw [ite_eq_right hm, hpow, Units.val_neg, Units.val_one, add_neg_cancel]

private lemma zpow_neg_one_cast_eq_ite (K : Type*) [CommRing K] (m : ℤ) :
    ((unitsIntToUnits K (-1) ^ m : Kˣ) : K) = if Even m then (1 : K) else -1 := by
  have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
    ext
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, neg_one_sq]
  rw [unitsIntToUnits_neg, unitsIntToUnits_one]
  by_cases hm : Even m
  · obtain ⟨r, rfl⟩ := hm
    have hpow : (-1 : Kˣ) ^ (r + r) = 1 := by rw [← two_mul, zpow_mul, hsq, one_zpow]
    rw [ite_eq_left ⟨r, rfl⟩, hpow, Units.val_one]
  · obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.mp hm
    have hpow : (-1 : Kˣ) ^ (2 * r + 1) = -1 := by
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    rw [ite_eq_right hm, hpow, Units.val_neg, Units.val_one]

/-- Sum-over-signs formula for the odd-mode averaging operator `avgO` (`Zhang_Type_B.tex` lines
586--590). -/
theorem avgO_eq_sum_signs (K : Type*) [CommRing K] (n : ℕ) (f : LSeries K n) :
    avgO K n f = ∑ ε : Fin n → ℤˣ, (∏ k : Fin n, ((ε k : ℤ) : K)) • signEval K ε f := by
  ext g
  rw [coeff_avgO, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_signEval, ← mul_assoc]
  rw [← Finset.sum_mul]
  have hprod : (∑ ε : Fin n → ℤˣ,
        (∏ k : Fin n, ((ε k : ℤ) : K)) *
          ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K)) =
      if ∀ k : Fin n, Odd (ofLex g k) then (2 ^ n : K) else 0 := by
    have hterm : ∀ ε : Fin n → ℤˣ,
        (∏ k : Fin n, ((ε k : ℤ) : K)) *
          ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K) =
          ∏ k : Fin n, ((unitsIntToUnits K (ε k) ^ (ofLex g k + 1) : Kˣ) : K) := by
      intro ε
      rw [Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zpow_add_one, Units.val_mul, coe_unitsIntToUnits, mul_comm]
    simp_rw [hterm]
    rw [← Fintype.prod_sum fun (k : Fin n) (u : ℤˣ) ↦
      ((unitsIntToUnits K u ^ (ofLex g k + 1) : Kˣ) : K)]
    simp_rw [sum_unitsInt_zpow_succ]
    by_cases hodd : ∀ k : Fin n, Odd (ofLex g k)
    · rw [ite_eq_left hodd]
      calc ∏ k : Fin n, (if Odd (ofLex g k) then (2 : K) else 0)
          = ∏ _k : Fin n, (2 : K) := Finset.prod_congr rfl fun k _ ↦ ite_eq_left (hodd k)
        _ = (2 ^ n : K) := by simp
    · rw [ite_eq_right hodd]
      push Not at hodd
      obtain ⟨k₀, hk₀⟩ := hodd
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Int.not_odd_iff_even.mpr hk₀))
  rw [hprod]
  split_ifs <;> simp

/-- Sum-over-signs formula for the partial odd-mode averaging operator `avgOTilde`
(`Zhang_Type_B.tex` lines 591--595). -/
theorem avgOTilde_eq_sum_signs (K : Type*) [CommRing K] (n : ℕ) [NeZero n] (f : LSeries K n) :
    avgOTilde K n f =
      ∑ ε ∈ (Finset.univ : Finset (Fin n → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
        (∏ k : Fin n, ((ε k : ℤ) : K)) • signEval K ε f := by
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  ext g
  rw [coeff_avgOTilde, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_signEval, ← mul_assoc]
  rw [← Finset.sum_mul, Finset.sum_filter]
  let e : (Fin (m + 1) → ℤˣ) ≃ ℤˣ × (Fin m → ℤˣ) :=
    { toFun := fun ε ↦ (ε 0, ε ∘ Fin.succ)
      invFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤˣ) p.1 p.2
      left_inv := fun ε ↦ funext (Fin.cases rfl fun _ ↦ rfl)
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  have hbij : (∑ ε : Fin (m + 1) → ℤˣ, if ε 0 = 1 then
        (∏ k : Fin (m + 1), ((ε k : ℤ) : K)) *
          ((∏ k : Fin (m + 1), unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K) else 0) =
      ∑ ε' : Fin m → ℤˣ,
        (∏ k : Fin (m + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k : ℤ) : K)) *
          ((∏ k : Fin (m + 1),
            unitsIntToUnits K (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k) ^ (ofLex g k) : Kˣ) : K) := by
    rw [Fintype.sum_equiv e _ (fun p ↦ if p.1 = 1 then
        (∏ k : Fin (m + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) p.1 p.2 k : ℤ) : K)) *
          ((∏ k : Fin (m + 1),
            unitsIntToUnits K (Fin.cons (α := fun _ ↦ ℤˣ) p.1 p.2 k) ^
              (ofLex g k) : Kˣ) : K) else 0)
      (fun ε ↦ by
        have hcons : Fin.cons (α := fun _ ↦ ℤˣ) (ε 0) (ε ∘ Fin.succ) = ε := e.left_inv ε
        simp only [e, Equiv.coe_fn_mk, hcons])]
    rw [Fintype.sum_prod_type, univ_unitsInt, Finset.sum_pair (by decide)]
    simp
  have hprod : (∑ ε' : Fin m → ℤˣ,
        (∏ k : Fin (m + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k : ℤ) : K)) *
          ((∏ k : Fin (m + 1),
            unitsIntToUnits K (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k) ^
              (ofLex g k) : Kˣ) : K)) =
      if ∀ k : Fin (m + 1), k.1 ≠ 0 → Odd (ofLex g k) then (2 ^ m : K) else 0 := by
    have hterm : ∀ ε' : Fin m → ℤˣ,
        (∏ k : Fin (m + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k : ℤ) : K)) *
          ((∏ k : Fin (m + 1),
            unitsIntToUnits K (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' k) ^ (ofLex g k) : Kˣ) : K) =
          ∏ k : Fin m, ((unitsIntToUnits K (ε' k) ^ (ofLex g k.succ + 1) : Kˣ) : K) := by
      intro ε'
      rw [Units.coe_prod, ← Finset.prod_mul_distrib, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Units.val_one, Int.cast_one, unitsIntToUnits_one,
        one_zpow, mul_one, one_mul]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zpow_add_one, Units.val_mul, coe_unitsIntToUnits, mul_comm]
    simp_rw [hterm]
    rw [← Fintype.prod_sum fun (k : Fin m) (u : ℤˣ) ↦
      ((unitsIntToUnits K u ^ (ofLex g k.succ + 1) : Kˣ) : K)]
    simp_rw [sum_unitsInt_zpow_succ]
    have hiff : (∀ k : Fin (m + 1), k.1 ≠ 0 → Odd (ofLex g k)) ↔
        ∀ k : Fin m, Odd (ofLex g k.succ) :=
      ⟨fun h k ↦ h k.succ (Fin.val_ne_of_ne (Fin.succ_ne_zero k)), fun h k hk ↦ by
        cases k using Fin.cases with
        | zero => exact absurd rfl hk
        | succ k' => exact h k'⟩
    by_cases hodd : ∀ k : Fin (m + 1), k.1 ≠ 0 → Odd (ofLex g k)
    · have hodd' := hiff.mp hodd
      rw [ite_eq_left hodd]
      calc ∏ k : Fin m, (if Odd (ofLex g k.succ) then (2 : K) else 0)
          = ∏ _k : Fin m, (2 : K) := Finset.prod_congr rfl fun k _ ↦ ite_eq_left (hodd' k)
        _ = (2 ^ m : K) := by simp
    · have hodd' : ¬ ∀ k : Fin m, Odd (ofLex g k.succ) := mt hiff.mpr hodd
      rw [ite_eq_right hodd]
      push Not at hodd'
      obtain ⟨k₀, hk₀⟩ := hodd'
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Int.not_odd_iff_even.mpr hk₀))
  rw [hbij, hprod, Nat.add_sub_cancel]
  split_ifs <;> simp

/-- Relating `avgO` and `avgOTilde` via the sign twist on coordinate `0`. -/
theorem avgO_eq_avgOTilde_sub_negZero (K : Type*) [CommRing K] (n : ℕ) [NeZero n]
    (f : LSeries K n) :
    avgO K n f = avgOTilde K n f - signEval K (negZeroSign n) (avgOTilde K n f) := by
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  ext g
  rw [HahnSeries.coeff_sub, coeff_avgO, coeff_signEval, coeff_avgOTilde]
  have hsw : ((∏ k : Fin (m + 1),
        unitsIntToUnits K (negZeroSign (m + 1) k) ^ (ofLex g k) : Kˣ) : K) =
      if Even (ofLex g 0) then (1 : K) else -1 := by
    rw [Fin.prod_univ_succ]
    have hrest : (∏ k : Fin m,
        unitsIntToUnits K (negZeroSign (m + 1) k.succ) ^ (ofLex g k.succ) : Kˣ) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      simp [negZeroSign]
    rw [hrest, mul_one]
    simp only [negZeroSign, Fin.val_zero, ↓reduceIte]
    exact zpow_neg_one_cast_eq_ite K (ofLex g 0)
  rw [hsw, Nat.add_sub_cancel]
  by_cases htail : ∀ k : Fin (m + 1), k.1 ≠ 0 → Odd (ofLex g k)
  · rw [ite_eq_left htail]
    by_cases hg0 : Odd (ofLex g 0)
    · have hall : ∀ k : Fin (m + 1), Odd (ofLex g k) := fun k ↦ by
        rcases eq_or_ne k.1 0 with hk0 | hk0
        · rw [show k = 0 from Fin.ext hk0]; exact hg0
        · exact htail k hk0
      have hnot_even : ¬ Even (ofLex g 0) := Int.not_even_iff_odd.mpr hg0
      rw [ite_eq_left hall, ite_eq_right hnot_even, pow_succ']
      ring
    · have hall : ¬ ∀ k : Fin (m + 1), Odd (ofLex g k) := fun h ↦ hg0 (h 0)
      have heven : Even (ofLex g 0) := Int.not_odd_iff_even.mp hg0
      rw [ite_eq_right hall, ite_eq_left heven]
      ring
  · have hall : ¬ ∀ k : Fin (m + 1), Odd (ofLex g k) := fun h ↦ htail fun k _ ↦ h k
    rw [ite_eq_right hall, ite_eq_right htail]
    ring

/-- On the image of `avgOTilde`, twisting all signs differs from twisting only coordinate `0` by
`(-1)^(n - 1)` (`Zhang_Type_B.tex` line 652). -/
theorem signEval_allNeg_avgOTilde (K : Type*) [CommRing K] (n : ℕ) [NeZero n]
    (f : LSeries K n) :
    signEval K (allNegSign n) (avgOTilde K n f) =
      (-1 : K) ^ (n - 1) • signEval K (negZeroSign n) (avgOTilde K n f) := by
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  ext g
  rw [coeff_signEval, HahnSeries.coeff_smul, smul_eq_mul, coeff_signEval, coeff_avgOTilde,
    Nat.add_sub_cancel]
  by_cases htail : ∀ k : Fin (m + 1), k.1 ≠ 0 → Odd (ofLex g k)
  · rw [ite_eq_left htail, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [allNegSign, negZeroSign, Fin.val_zero, ↓reduceIte, Units.val_mul, Units.coe_prod]
    have hrest_neg : (∏ k : Fin m,
        ((unitsIntToUnits K (-1) ^ (ofLex g k.succ) : Kˣ) : K)) = (-1 : K) ^ m := by
      calc ∏ k : Fin m, ((unitsIntToUnits K (-1) ^ (ofLex g k.succ) : Kˣ) : K)
          = ∏ _k : Fin m, (-1 : K) := Finset.prod_congr rfl fun k _ ↦ by
            rw [zpow_neg_one_cast_eq_ite, ite_eq_right
              (Int.not_even_iff_odd.mpr (htail k.succ (Fin.val_ne_of_ne (Fin.succ_ne_zero k))))]
        _ = (-1 : K) ^ m := by simp
    have hrest_one : (∏ k : Fin m,
        ((unitsIntToUnits K (if (k.succ : Fin (m + 1)).1 = 0 then -1 else 1) ^
          (ofLex g k.succ) : Kˣ) : K)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp
    rw [hrest_neg, hrest_one, mul_one]
    ring
  · rw [ite_eq_right htail]
    ring

/-- `avgOTilde` commutes with `signEval K ε`. -/
lemma avgOTilde_signEval (K : Type*) [CommRing K] (n : ℕ) (ε : Fin n → ℤˣ) (f : LSeries K n) :
    avgOTilde K n (signEval K ε f) = signEval K ε (avgOTilde K n f) := by
  ext g
  rw [coeff_avgOTilde, coeff_signEval, coeff_signEval, coeff_avgOTilde]
  split_ifs <;> ring

/-- `avgO` commutes with `signEval K ε`. -/
lemma avgO_signEval (K : Type*) [CommRing K] (n : ℕ) (ε : Fin n → ℤˣ) (f : LSeries K n) :
    avgO K n (signEval K ε f) = signEval K ε (avgO K n f) := by
  ext g
  rw [coeff_avgO, coeff_signEval, coeff_signEval, coeff_avgO]
  split_ifs <;> ring

end AveragingO

/-! ### Section 2: Sign-Evaluation Compatibility of BKP Kernels -/

section SignEvalKernels

private lemma signEval_hsum {K : Type*} [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    {α : Type*} (F G : SummableFamily (Lex (Fin n →₀ ℤ)) K α)
    (hFG : ∀ a, G a = signEval K ε (F a)) :
    signEval K ε F.hsum = G.hsum := by
  classical
  ext g
  rw [coeff_signEval, SummableFamily.coeff_hsum_eq_sum_of_subset (s := F)
    (t := (F.finite_co_support g).toFinset)
    (fun a ha ↦ (F.finite_co_support g).mem_toFinset.mpr ha),
    SummableFamily.coeff_hsum_eq_sum_of_subset (s := G) (t := (F.finite_co_support g).toFinset)
      fun a ha ↦ ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hFG a, coeff_signEval]
  · rw [Set.mem_ofPred_eq, hFG a, coeff_signEval] at ha
    exact (F.finite_co_support g).mem_toFinset.mpr (right_ne_zero_of_mul ha)

private lemma orderTop_signEval {K : Type*} [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (f : LSeries K n) :
    (signEval K ε f).orderTop = f.orderTop := by
  have hle : ∀ i : WithTop (Lex (Fin n →₀ ℤ)),
      i ≤ (signEval K ε f).orderTop ↔ i ≤ f.orderTop := fun i ↦ by
    simp only [HahnSeries.le_orderTop_iff_forall, coeff_signEval, Units.mul_right_eq_zero]
  exact le_antisymm ((hle _).mp le_rfl) ((hle _).mpr le_rfl)

private lemma signEval_posOrderUnivSeries {K : Type*} [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (c : ℕ → K) (x : LSeries K n) :
    signEval K ε (posOrderUnivSeries K c x) = posOrderUnivSeries K c (signEval K ε x) := by
  have hinv : (signEval K ε x)⁻¹ = signEval K ε x⁻¹ := by
    change ((signEval K ε).toRingHom x)⁻¹ = (signEval K ε).toRingHom x⁻¹
    rw [map_inv₀]
  have hord : (signEval K ε x)⁻¹.orderTop = x⁻¹.orderTop := by
    rw [hinv, orderTop_signEval]
  rw [posOrderUnivSeries_def, posOrderUnivSeries_def, hord]
  by_cases hx : 0 < x⁻¹.orderTop
  · rw [ite_eq_left hx, ite_eq_left hx, map_mul, hinv]
    congr 1
    refine signEval_hsum ε _ _ fun m ↦ ?_
    change c (m + 1) • (SummableFamily.powers (signEval K ε x⁻¹) m) =
      signEval K ε (c (m + 1) • (SummableFamily.powers x⁻¹ m))
    have hpos' : 0 < (signEval K ε x⁻¹).orderTop := by rwa [orderTop_signEval]
    rw [SummableFamily.powers_of_orderTop_pos hpos', SummableFamily.powers_of_orderTop_pos hx,
      map_smul, map_pow]
  · rw [ite_eq_right hx, ite_eq_right hx, map_zero]

private lemma signEval_posOrderBivSeries {K : Type*} [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (c : ℕ → ℕ → K) (x y : LSeries K n) :
    signEval K ε (posOrderBivSeries K c x y) =
      posOrderBivSeries K c (signEval K ε x) (signEval K ε y) := by
  have hinv_x : (signEval K ε x)⁻¹ = signEval K ε x⁻¹ := by
    change ((signEval K ε).toRingHom x)⁻¹ = (signEval K ε).toRingHom x⁻¹
    rw [map_inv₀]
  have hinv_y : (signEval K ε y)⁻¹ = signEval K ε y⁻¹ := by
    change ((signEval K ε).toRingHom y)⁻¹ = (signEval K ε).toRingHom y⁻¹
    rw [map_inv₀]
  have hord_x : (signEval K ε x)⁻¹.orderTop = x⁻¹.orderTop := by rw [hinv_x, orderTop_signEval]
  have hord_y : (signEval K ε y)⁻¹.orderTop = y⁻¹.orderTop := by rw [hinv_y, orderTop_signEval]
  rw [posOrderBivSeries_def, posOrderBivSeries_def, hord_x, hord_y]
  by_cases hx : 0 < x⁻¹.orderTop
  · by_cases hy : 0 < y⁻¹.orderTop
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hy, ite_eq_left hy, map_mul, map_mul,
        hinv_x, hinv_y]
      congr 1
      refine signEval_hsum ε _ _ fun ⟨a, b⟩ ↦ ?_
      change c (a + 1) (b + 1) •
          (SummableFamily.powers (signEval K ε x⁻¹) a *
            SummableFamily.powers (signEval K ε y⁻¹) b) =
        signEval K ε (c (a + 1) (b + 1) •
          (SummableFamily.powers x⁻¹ a * SummableFamily.powers y⁻¹ b))
      have hx' : 0 < (signEval K ε x⁻¹).orderTop := by rwa [orderTop_signEval]
      have hy' : 0 < (signEval K ε y⁻¹).orderTop := by rwa [orderTop_signEval]
      rw [SummableFamily.powers_of_orderTop_pos hx', SummableFamily.powers_of_orderTop_pos hy',
        SummableFamily.powers_of_orderTop_pos hx, SummableFamily.powers_of_orderTop_pos hy,
        map_smul, map_mul, map_pow, map_pow]
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right hy, ite_eq_right hy, map_zero]
  · rw [ite_eq_right hx, ite_eq_right hx, map_zero]

private lemma signEval_signEval_self {K : Type*} [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ)
    (x : LSeries K n) :
    signEval K ε (signEval K ε x) = x := by
  ext g
  rw [coeff_signEval, coeff_signEval, ← mul_assoc]
  have hsq : ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K) *
      ((∏ k : Fin n, unitsIntToUnits K (ε k) ^ (ofLex g k) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    have h1 : (∏ k : Fin n,
        unitsIntToUnits K (ε k) ^ (ofLex g k) * unitsIntToUnits K (ε k) ^ (ofLex g k)) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rcases Int.units_eq_one_or (ε k) with hk | hk
      · simp [hk]
      · rw [hk, ← zpow_add, ← two_mul, zpow_mul]
        have hsq' : (unitsIntToUnits K (-1) : Kˣ) ^ (2 : ℤ) = 1 := by
          ext; simp
        rw [hsq', one_zpow]
    rw [h1, Units.val_one]
  rw [hsq, one_mul]

private lemma signEval_injective {K : Type*} [CommRing K] {n : ℕ} (ε : Fin n → ℤˣ) :
    Function.Injective (signEval K ε) := fun x y h ↦ by
  have := congrArg (signEval K ε) h
  rwa [signEval_signEval_self, signEval_signEval_self] at this

/-- `signEval` commutes with `invAddQuot`. -/
lemma signEval_invAddQuot (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ) (x y : LSeries K n) :
    signEval K ε (invAddQuot K x y) = invAddQuot K (signEval K ε x) (signEval K ε y) := by
  classical
  have hzero : signEval K ε x + signEval K ε y = 0 ↔ x + y = 0 := by
    rw [← map_add, map_eq_zero_iff (signEval K ε) (signEval_injective ε)]
  rw [invAddQuot_def, invAddQuot_def]
  by_cases h : x + y = 0
  · rw [ite_eq_left h, ite_eq_left (hzero.mpr h), map_zero]
  · rw [ite_eq_right h, ite_eq_right (mt hzero.mp h)]
    change (signEval K ε).toRingHom (y / (x + y)) = _
    rw [map_div₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add]

/-- `signEval` commutes with `invAddDiffQuot`. -/
lemma signEval_invAddDiffQuot (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ) (y x : LSeries K n) :
    signEval K ε (invAddDiffQuot K y x) = invAddDiffQuot K (signEval K ε y) (signEval K ε x) := by
  rw [invAddDiffQuot_def, invAddDiffQuot_def, map_sub, signEval_invAddQuot, signEval_invAddQuot]

/-- Action of `signEval` on `t0BKP` evaluated at `u • zVar K n i`. -/
lemma signEval_t0BKP_smul_zVar (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i : Fin n) (u : Kˣ) :
    signEval K ε (t0BKP K aBKP ((u : K) • zVar K n i)) =
      t0BKP K aBKP (((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i) := by
  rw [t0BKP_def, t0BKP_def, signEval_posOrderUnivSeries, map_smul, signEval_zVar, smul_smul,
    Units.val_mul, coe_unitsIntToUnits]

/-- Action of `signEval` on `sBKP` evaluated at `(u • zVar K n i, v • zVar K n j)`. -/
lemma signEval_sBKP_smul_zVar (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (sBKP K aBKP ((u : K) • zVar K n i) ((v : K) • zVar K n j)) =
      sBKP K aBKP (((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i)
        (((v * unitsIntToUnits K (ε j) : Kˣ) : K) • zVar K n j) := by
  rw [sBKP_def, s0BKP_def, sBKP_def, s0BKP_def, neg_neg, neg_neg, signEval_posOrderBivSeries,
    map_smul, map_smul, signEval_zVar, signEval_zVar, smul_smul, smul_smul, Units.val_mul,
    Units.val_mul, coe_unitsIntToUnits, coe_unitsIntToUnits]

/-- Action of `signEval` on `fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)` at
`(-u • zVar K n i, v • zVar K n j)`. -/
lemma signEval_fKernelLSeries_zVar (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε
        (fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-((u : K) • zVar K n i))
          ((v : K) • zVar K n j)) =
      fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
        (-(((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i))
        (((v * unitsIntToUnits K (ε j) : Kˣ) : K) • zVar K n j) := by
  have hneg : -((u : K) • zVar K n i) = (((-u : Kˣ) : K) • zVar K n i) := by simp
  have hneg' : -(((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i) =
      ((((-u) * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i) := by
    simp [Units.val_mul, coe_unitsIntToUnits, neg_smul]
  rw [fKernelLSeries_eq, fKernelLSeries_eq, map_add, map_sub, map_add, map_mul, map_mul, map_mul,
    map_ofNat, signEval_invAddDiffQuot, map_neg, map_smul, map_smul, signEval_zVar, signEval_zVar,
    smul_smul, smul_smul, ← coe_unitsIntToUnits, ← coe_unitsIntToUnits, ← Units.val_mul,
    ← Units.val_mul, hneg, signEval_sBKP_smul_zVar, signEval_t0BKP_smul_zVar,
    signEval_t0BKP_smul_zVar, ← hneg']

/-- Action of `signEval` on `gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)` at
`(-u • zVar K n i, v • zVar K n j)`. -/
lemma signEval_gKernelLSeries_zVar (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε
        (gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-((u : K) • zVar K n i))
          ((v : K) • zVar K n j)) =
      gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
        (-(((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i))
        (((v * unitsIntToUnits K (ε j) : Kˣ) : K) • zVar K n j) := by
  have hneg : -((u : K) • zVar K n i) = (((-u : Kˣ) : K) • zVar K n i) := by simp
  have hneg' : -(((u * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i) =
      ((((-u) * unitsIntToUnits K (ε i) : Kˣ) : K) • zVar K n i) := by
    simp [Units.val_mul, coe_unitsIntToUnits, neg_smul]
  rw [gKernelLSeries_eq, gKernelLSeries_eq, map_sub, map_add, map_mul, map_mul, map_sub, map_one,
    map_ofNat, signEval_invAddQuot, map_neg, map_smul, map_smul, signEval_zVar, signEval_zVar,
    smul_smul, smul_smul, ← coe_unitsIntToUnits, ← coe_unitsIntToUnits, ← Units.val_mul,
    ← Units.val_mul, hneg, signEval_sBKP_smul_zVar, signEval_t0BKP_smul_zVar,
    signEval_t0BKP_smul_zVar, ← hneg']

private lemma signEval_genSeriesBKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (genSeriesBKP K aBKP i j u v) =
      genSeriesBKP K aBKP i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [genSeriesBKP_def, genSeriesBKP_def, signEval_bivNonnegSeries]
  have hi : (((u * unitsIntToUnits K (ε i))⁻¹ : Kˣ) : K) =
      ((u⁻¹ : Kˣ) : K) * ((ε i : ℤ) : K) := by
    rw [mul_inv, Units.val_mul, unitsIntToUnits_inv, coe_unitsIntToUnits]
  have hj : (((v * unitsIntToUnits K (ε j))⁻¹ : Kˣ) : K) =
      ((v⁻¹ : Kˣ) : K) * ((ε j : ℤ) : K) := by
    rw [mul_inv, Units.val_mul, unitsIntToUnits_inv, coe_unitsIntToUnits]
  rw [hi, hj]

private lemma signEval_altTailBKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (i j : Fin n) (u v : Kˣ) :
    signEval K ε (altTailBKP K i j u v) =
      altTailBKP K i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  classical
  by_cases hij : i < j
  · ext g
    rw [coeff_signEval, coeff_altTailBKP_of_lt K hij, coeff_altTailBKP_of_lt K hij]
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧
        toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ))) = g
    · rw [ite_eq_left hex, ite_eq_left hex]
      obtain ⟨k, _, rfl⟩ := hex
      set d : ℕ :=
        (ofLex (toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ)))) i).toNat
      have hd : d = k := by simp [d, hij.ne]
      have hsw : ((∏ r : Fin n, unitsIntToUnits K (ε r) ^
            (ofLex (toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ)))) r) : Kˣ) :
          K) = ((ε i : ℤ) : K) ^ k * ((ε j : ℤ) : K) ^ k := by
        have hprod : (∏ r : Fin n, unitsIntToUnits K (ε r) ^
              (ofLex (toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ)))) r)) =
            unitsIntToUnits K (ε i) ^ (k : ℤ) * unitsIntToUnits K (ε j) ^ (-(k : ℤ)) := by
          have h1 : (∏ r : Fin n, unitsIntToUnits K (ε r) ^ Finsupp.single i (k : ℤ) r) =
              unitsIntToUnits K (ε i) ^ (k : ℤ) := by
            rw [Finset.prod_eq_single i]
            · simp
            · intro r _ hri; simp [hri.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have h2 : (∏ r : Fin n, unitsIntToUnits K (ε r) ^ Finsupp.single j (-(k : ℤ)) r) =
              unitsIntToUnits K (ε j) ^ (-(k : ℤ)) := by
            rw [Finset.prod_eq_single j]
            · simp
            · intro r _ hrj; simp [hrj.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [← h1, ← h2, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          simp only [ofLex_toLex, Finsupp.add_apply, zpow_add]
        rw [hprod, Units.val_mul, zpow_neg, ← inv_zpow, unitsIntToUnits_inv, zpow_natCast,
          zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_unitsIntToUnits,
          coe_unitsIntToUnits]
      have hi_inv : (((u * unitsIntToUnits K (ε i))⁻¹ : Kˣ) : K) =
          ((u⁻¹ : Kˣ) : K) * ((ε i : ℤ) : K) := by
        rw [mul_inv, Units.val_mul, unitsIntToUnits_inv, coe_unitsIntToUnits]
      dsimp only
      rw [hsw, hd, hi_inv, Units.val_mul, coe_unitsIntToUnits, mul_pow, mul_pow]
      ring
    · rw [ite_eq_right hex, ite_eq_right hex, mul_zero]
  · rw [altTailBKP_eq_zero_of_not_lt K hij, altTailBKP_eq_zero_of_not_lt K hij, map_zero]

private lemma signEval_hatABKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (hatABKP K aBKP i j u v) =
      hatABKP K aBKP i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [hatABKP_def, hatABKP_def, map_sub, map_sub, map_smul, map_one, map_smul,
    signEval_genSeriesBKP, signEval_altTailBKP]

private lemma signEval_xiBKP (K : Type*) [Field K] {n : ℕ} (ε : Fin n → ℤˣ)
    (aBKP : ℕ → ℕ → K) (i j : Fin n) (u v : Kˣ) :
    signEval K ε (xiBKP K aBKP i j u v) =
      xiBKP K aBKP i j (u * unitsIntToUnits K (ε i)) (v * unitsIntToUnits K (ε j)) := by
  rw [xiBKP_def, xiBKP_def]
  split_ifs
  · exact signEval_hatABKP K ε aBKP i j u v
  · exact signEval_genSeriesBKP K ε aBKP i j u v
  · rw [map_neg, signEval_hatABKP K ε aBKP j i v u]

end SignEvalKernels

/-! ### Section 3: Section 4 Equivalence, `thm_EQ`, `thm_CNPFBKP`, and `thm_NPFBKP1` -/

section TheoremEQSection

/-- Individual $S_n'$ cycle term $l_\sigma(z_1, \ldots, z_n)$ in `Zhang_Type_B.tex` line 639. -/
def wySnTerm (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n]
    (σ : Perm (Fin n)) : LSeries K n :=
  ∏ i : Fin n,
    fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-zVar K n (σ i)) (zVar K n (σ (i + 1)))

/-- Definitional unfolding of `wySnTerm`. -/
lemma wySnTerm_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n]
    (σ : Perm (Fin n)) :
    wySnTerm K aBKP n σ =
      ∏ i : Fin n,
        fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-zVar K n (σ i))
          (zVar K n (σ (i + 1))) := by
  rfl

/-- Individual $S_n'$ cycle term with KP-embedding kernel $g$ in `Zhang_Type_B.tex` lines 628 and
671. -/
def kpSnTerm (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n]
    (σ : Perm (Fin n)) : LSeries K n :=
  ∏ i : Fin n,
    gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-zVar K n (σ i)) (zVar K n (σ (i + 1)))

/-- Definitional unfolding of `kpSnTerm`. -/
lemma kpSnTerm_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n]
    (σ : Perm (Fin n)) :
    kpSnTerm K aBKP n σ =
      ∏ i : Fin n,
        gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-zVar K n (σ i))
          (zVar K n (σ (i + 1))) := by
  rfl

/-- Wang--Yang $n$-cycle sum on the LHS of `Theorem \ref{EQ}` / RHS of `\eqref{NPFBKP1i}`
(`Zhang_Type_B.tex` lines 212, 230, 579, 697). -/
def wyCycleSum (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] : LSeries K n :=
  ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
    ∑ ε ∈ (Finset.univ : Finset (Fin n → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
      (-(∏ k : Fin n, ((ε k : ℤ) : K))) •
        ∏ i : Fin n,
          xiBKP K aBKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
            (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
            (-unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))

/-- Doubled KP $n$-cycle sum occurring on the RHS of `Theorem \ref{CNPFBKP}` (3) and `Theorem
\ref{EQ}` (`Zhang_Type_B.tex` lines 186, 231, 580, 698). -/
def kpDoubledCycleSum (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] : LSeries K n :=
  ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
    ∑ ε : Fin n → ℤˣ,
      ∏ i : Fin n,
        hatAKP K (affKPOfBKP K aBKP) ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
          (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
          (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))

private lemma cycleOfSnPrimeEquiv_symm_succ {n : ℕ} [NeZero n]
    (τ : {τ : Perm (Fin n) // IsFullCycle τ}) (i : Fin n) :
    ((cycleOfSnPrimeEquiv n).symm τ).1 (i + 1) = (τ.1 ^ (i.1 + 1)) 0 := by
  set σ := (cycleOfSnPrimeEquiv n).symm τ
  have hτ : τ.1 = σ.1 * finRotate n * σ.1⁻¹ := by
    have h := congrArg Subtype.val ((cycleOfSnPrimeEquiv n).apply_symm_apply τ)
    rw [cycleOfSnPrimeEquiv_apply] at h
    exact h.symm
  have hconj : ∀ m : ℕ, (σ.1 * finRotate n * σ.1⁻¹) ^ m = σ.1 * finRotate n ^ m * σ.1⁻¹ :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, pow_succ]; group
  have hrot : ∀ k : ℕ, (finRotate n ^ k) 0 = Fin.ofNat n k := fun k ↦ by
    induction k with
    | zero => exact Fin.ext (by simp)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, finRotate_apply]
      exact Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod])
  have hσ0 : σ.1⁻¹ 0 = 0 := mem_SnPrime_iff.mp ((SnPrime n).inv_mem σ.2)
  rw [hτ, hconj, Perm.mul_apply, Perm.mul_apply, hσ0, hrot]
  congr 1
  exact (Fin.ext (by simp [Fin.val_add])).symm

private lemma fKernelLSeries_sBKP_swap {K : Type*} [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (y x : LSeries K n) :
    fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) y x =
      -fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) x y := by
  rw [fKernelLSeries_eq, fKernelLSeries_eq, sBKP_swap K aBKP, invAddDiffQuot_def,
    invAddDiffQuot_def]
  ring

/-- Cycle-reversal symmetry `wySnTerm_rev` (`Zhang_Type_B.tex` line 641):
$l_\sigma(z_1, \ldots, z_n) = (-1)^n l_{\tilde{\sigma}}(-z_1, \ldots, -z_n)$ where
$\tilde{\sigma} = \sigma \circ (- \cdot) \in S_n'$. -/
theorem wySnTerm_rev (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n]
    (σ : Perm (Fin n)) :
    signEval K (allNegSign n) (wySnTerm K aBKP n (σ * Equiv.neg (Fin n))) =
      (-1 : K) ^ n • wySnTerm K aBKP n σ := by
  have hterm : ∀ i : Fin n,
      signEval K (allNegSign n)
          (fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
            (-zVar K n ((σ * Equiv.neg (Fin n)) i))
            (zVar K n ((σ * Equiv.neg (Fin n)) (i + 1)))) =
        -fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
          (-zVar K n (σ (-(i + 1)))) (zVar K n (σ (-(i + 1) + 1))) := by
    intro i
    have h1 : -zVar K n ((σ * Equiv.neg (Fin n)) i) = -(((1 : Kˣ) : K) • zVar K n (σ (-i))) := by
      simp [Perm.mul_apply]
    have h2 : zVar K n ((σ * Equiv.neg (Fin n)) (i + 1)) =
        ((1 : Kˣ) : K) • zVar K n (σ (-(i + 1))) := by
      simp [Perm.mul_apply]
    rw [h1, h2, signEval_fKernelLSeries_zVar]
    simp only [allNegSign, unitsIntToUnits_neg, unitsIntToUnits_one, one_mul, Units.val_neg,
      Units.val_one, neg_smul, one_smul, neg_neg]
    rw [fKernelLSeries_sBKP_swap,
      show -(i + 1) + 1 = -i by rw [neg_add, add_assoc, neg_add_cancel, add_zero]]
  rw [wySnTerm_def, wySnTerm_def]
  change (signEval K (allNegSign n)).toRingHom (∏ i : Fin n, _) = _
  rw [map_prod, AlgHom.toRingHom_eq_coe]
  simp_rw [RingHom.coe_coe, hterm]
  let revIdx : Fin n ≃ Fin n :=
    { toFun := fun i ↦ -(i + 1)
      invFun := fun j ↦ -(j + 1)
      left_inv := fun i ↦ by dsimp only; rw [neg_add, neg_neg, add_neg_cancel_right]
      right_inv := fun j ↦ by dsimp only; rw [neg_add, neg_neg, add_neg_cancel_right] }
  change (∏ i : Fin n, -fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
      (-zVar K n (σ (revIdx i))) (zVar K n (σ (revIdx i + 1)))) = _
  rw [Fintype.prod_equiv revIdx _ (fun j ↦
      -fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP) (-zVar K n (σ j))
        (zVar K n (σ (j + 1))))
    (fun _ ↦ rfl)]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    show (-1 : LSeries K n) ^ n = algebraMap K (LSeries K n) ((-1 : K) ^ n) by simp,
    ← Algebra.smul_def]

/-- Reflection symmetry `\eqref{eqn:L=-L}` (`Zhang_Type_B.tex` line 636): flipping the sign of
$z_0$ negates $L = \tilde{\mathcal{O}}(\sum_{\sigma \in S_n'} l_\sigma)$. -/
theorem wyLHS_eq_neg_swap_first (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] :
    signEval K (negZeroSign n) (avgOTilde K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ)) =
      -avgOTilde K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) := by
  have h1 : signEval K (allNegSign n) (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) =
      (-1 : K) ^ n • ∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ := by
    let revPerm : Perm (Fin n) → Perm (Fin n) := fun σ ↦ σ * Equiv.neg (Fin n)
    have hinv : ∀ σ ∈ snPrimeFinset n, revPerm (revPerm σ) = σ := fun σ _ ↦ by
      ext i; simp [revPerm, Perm.mul_apply]
    have hmem : ∀ σ ∈ snPrimeFinset n, revPerm σ ∈ snPrimeFinset n := fun σ hσ ↦ by
      rw [mem_snPrimeFinset_iff] at hσ ⊢
      simp [revPerm, Perm.mul_apply, hσ]
    have hsum : (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) =
        ∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n (revPerm σ) :=
      (Finset.sum_bij (fun σ _ ↦ revPerm σ) hmem
        (fun a ha b hb h ↦ by simpa [hinv a ha, hinv b hb] using congrArg revPerm h)
        (fun σ hσ ↦ ⟨revPerm σ, hmem σ hσ, hinv σ hσ⟩) (fun _ _ ↦ rfl)).symm
    conv_lhs => rw [hsum, map_sum]; dsimp only [revPerm]
    simp_rw [wySnTerm_rev, ← Finset.smul_sum]
  have h2 := congrArg (avgOTilde K n) h1
  rw [avgOTilde_signEval, map_smul] at h2
  rw [signEval_allNeg_avgOTilde] at h2
  have hmul := congrArg (fun x : LSeries K n ↦ (-1 : K) ^ (n - 1) • x) h2
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  rw [smul_smul, smul_smul, Nat.add_sub_cancel] at hmul
  have hsq : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
  have hneg : (-1 : K) ^ m * (-1 : K) ^ (m + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, hsq, one_mul]
  rw [hsq, one_smul, hneg, neg_one_smul] at hmul
  exact hmul

/-- Equivalence `\eqref{T1}` (`Zhang_Type_B.tex` lines 656--661):
$\mathcal{O}(\sum_\sigma l_\sigma) = 2\,\tilde{\mathcal{O}}(\sum_\sigma l_\sigma)$. -/
theorem avgO_wySum_eq_two_mul_avgOTilde (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ)
    [NeZero n] :
    avgO K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) =
      (2 : K) • avgOTilde K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) := by
  rw [avgO_eq_avgOTilde_sub_negZero, wyLHS_eq_neg_swap_first, sub_neg_eq_add, two_smul]

/-- Combinatorial identity `\eqref{st}` (`Zhang_Type_B.tex` lines 668--672):
$\mathcal{O}(\sum_{\sigma \in S_n'} \mathrm{wySnTerm}_\sigma) =
2^n \mathcal{O}(\sum_{\sigma \in S_n'} \mathrm{kpSnTerm}_\sigma)$. -/
theorem eq_st (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] :
    avgO K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) =
      (2 ^ n : K) • avgO K n (∑ σ ∈ snPrimeFinset n, kpSnTerm K aBKP n σ) := by
  rw [avgO_eq_sum_signs, avgO_eq_sum_signs, Finset.smul_sum]
  have hL : (∑ ε : Fin n → ℤˣ, (∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ)) =
      ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
            (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
            (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1))) := by
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ k : Fin n, ((ε k : ℤ) : K)) = ∏ i : Fin n, ((ε (σ i) : ℤ) : K) :=
      (Equiv.prod_comp σ fun k ↦ ((ε k : ℤ) : K)).symm
    rw [hprod, wySnTerm_def]
    change (∏ i : Fin n, ((ε (σ i) : ℤ) : K)) • ((signEval K ε).toRingHom (∏ i : Fin n, _)) = _
    rw [map_prod, AlgHom.toRingHom_eq_coe, Algebra.smul_def, map_prod]
    simp only [RingHom.coe_coe, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hneg1 : -zVar K n (σ i) = -(((1 : Kˣ) : K) • zVar K n (σ i)) := by simp
    have h1 : zVar K n (σ (i + 1)) = ((1 : Kˣ) : K) • zVar K n (σ (i + 1)) := by simp
    rw [hneg1, h1, signEval_fKernelLSeries_zVar]
    simp only [one_mul, coe_unitsIntToUnits, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    congr 1
    simp
  have hR_inner : (∑ ε : Fin n → ℤˣ, (∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (∑ σ ∈ snPrimeFinset n, kpSnTerm K aBKP n σ)) =
      ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
            (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
            (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1))) := by
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ k : Fin n, ((ε k : ℤ) : K)) = ∏ i : Fin n, ((ε (σ i) : ℤ) : K) :=
      (Equiv.prod_comp σ fun k ↦ ((ε k : ℤ) : K)).symm
    rw [hprod, kpSnTerm_def]
    change (∏ i : Fin n, ((ε (σ i) : ℤ) : K)) • ((signEval K ε).toRingHom (∏ i : Fin n, _)) = _
    rw [map_prod, AlgHom.toRingHom_eq_coe, Algebra.smul_def, map_prod]
    simp only [RingHom.coe_coe, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hneg1 : -zVar K n (σ i) = -(((1 : Kˣ) : K) • zVar K n (σ i)) := by simp
    have h1 : zVar K n (σ (i + 1)) = ((1 : Kˣ) : K) • zVar K n (σ (i + 1)) := by simp
    rw [hneg1, h1, signEval_gKernelLSeries_zVar]
    simp only [one_mul, coe_unitsIntToUnits, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    congr 1
    simp
  have hR : (∑ ε : Fin n → ℤˣ, (2 ^ n : K) • ((∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (∑ σ ∈ snPrimeFinset n, kpSnTerm K aBKP n σ))) =
      (2 : LSeries K n) ^ n * ∑ ε : Fin n → ℤˣ, ∑ σ ∈ snPrimeFinset n,
        ∏ i : Fin n, ((ε (σ i) : ℤ) : LSeries K n) *
          gKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
            (-(((ε (σ i) : ℤ) : K) • zVar K n (σ i)))
            (((ε (σ (i + 1)) : ℤ) : K) • zVar K n (σ (i + 1))) := by
    rw [← Finset.smul_sum, hR_inner, Algebra.smul_def, HahnSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.C_apply,
      show (2 ^ n : K) = ((2 ^ n : ℕ) : K) by norm_cast,
      HahnSeries.single_zero_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hL, hR]
  exact lemma_GEQ_bkp K n aBKP

/-- Equivalence `\eqref{eqn:tO-O}` (`Zhang_Type_B.tex` lines 625--629):
$\tilde{\mathcal{O}}(\sum_{\sigma \in S_n'} \mathrm{wySnTerm}_\sigma) =
2^{n-1} \mathcal{O}(\sum_{\sigma \in S_n'} \mathrm{kpSnTerm}_\sigma)$. -/
theorem eq_tO_O (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] :
    avgOTilde K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) =
      (2 ^ (n - 1) : K) • avgO K n (∑ σ ∈ snPrimeFinset n, kpSnTerm K aBKP n σ) := by
  have h2 := eq_st K aBKP n
  rw [avgO_wySum_eq_two_mul_avgOTilde] at h2
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  rw [Nat.add_sub_cancel]
  rw [pow_succ', ← smul_smul] at h2
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  calc avgOTilde K (m + 1) (∑ σ ∈ snPrimeFinset (m + 1), wySnTerm K aBKP (m + 1) σ)
      = (2⁻¹ : K) • ((2 : K) •
          avgOTilde K (m + 1) (∑ σ ∈ snPrimeFinset (m + 1), wySnTerm K aBKP (m + 1) σ)) := by
        rw [smul_smul, inv_mul_cancel₀ h20, one_smul]
    _ = (2⁻¹ : K) • ((2 : K) • ((2 ^ m : K) •
          avgO K (m + 1) (∑ σ ∈ snPrimeFinset (m + 1), kpSnTerm K aBKP (m + 1) σ))) := by
        rw [h2]
    _ = (2 ^ m : K) • avgO K (m + 1) (∑ σ ∈ snPrimeFinset (m + 1), kpSnTerm K aBKP (m + 1) σ) := by
        rw [smul_smul, inv_mul_cancel₀ h20, one_smul]

private lemma wyCycleSum_eq_avgOTilde (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) [NeZero n] :
    -((-4 : K) ^ n • wyCycleSum K aBKP n) =
      avgOTilde K n (∑ σ ∈ snPrimeFinset n, wySnTerm K aBKP n σ) := by
  classical
  rw [avgOTilde_eq_sum_signs, wyCycleSum,
    @sum_snPrimeFinset_eq_sum_SnPrime _ _ n _ (Subtype.fintype _)]
  have hsw : ∑ ε ∈ (Finset.univ : Finset (Fin n → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
        (∏ k : Fin n, ((ε k : ℤ) : K)) •
          signEval K ε (∑ σ : SnPrime n, wySnTerm K aBKP n σ.1) =
      ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
        ∑ ε ∈ (Finset.univ : Finset (Fin n → ℤˣ)).filter (fun ε ↦ ε 0 = 1),
          (∏ k : Fin n, ((ε k : ℤ) : K)) •
            signEval K ε (wySnTerm K aBKP n ((cycleOfSnPrimeEquiv n).symm τ).1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    exact (Fintype.sum_equiv (cycleOfSnPrimeEquiv n).symm
      (fun τ ↦ (∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (wySnTerm K aBKP n ((cycleOfSnPrimeEquiv n).symm τ).1))
      (fun σ ↦ (∏ k : Fin n, ((ε k : ℤ) : K)) • signEval K ε (wySnTerm K aBKP n σ.1))
      (fun _ ↦ rfl)).symm
  rw [hsw, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  set σ := ((cycleOfSnPrimeEquiv n).symm τ).1
  have hdiag : ∀ i : Fin n, σ i = σ (i + 1) →
      unitsIntToUnits K (ε (σ i)) = unitsIntToUnits K (ε (σ (i + 1))) := fun i hi ↦ by
    rw [hi]
  have hf : signEval K ε (wySnTerm K aBKP n σ) =
      (-4 : K) ^ n • ∏ i : Fin n,
        xiBKP K aBKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
          (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
          (-unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0))) := by
    rw [wySnTerm_def]
    change (signEval K ε).toRingHom (∏ i : Fin n, _) = _
    rw [map_prod, AlgHom.toRingHom_eq_coe]
    have hfac : ∀ i : Fin n,
        (signEval K ε) (fKernelLSeries K (sBKP K aBKP) (t0BKP K aBKP)
          (-zVar K n (σ i)) (zVar K n (σ (i + 1)))) =
        (-4 : K) • xiBKP K aBKP ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
          (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
          (-unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0))) := by
      intro i
      have hneg1 : -zVar K n (σ i) = -(((1 : Kˣ) : K) • zVar K n (σ i)) := by simp
      have h1 : zVar K n (σ (i + 1)) = ((1 : Kˣ) : K) • zVar K n (σ (i + 1)) := by simp
      rw [hneg1, h1, signEval_fKernelLSeries_zVar]
      simp only [one_mul, ← cycleOfSnPrimeEquiv_symm_apply τ i, ← cycleOfSnPrimeEquiv_symm_succ τ i]
      exact (neg_four_smul_xiBKP_eq_fKernelLSeries K aBKP hskew (hdiag i)).symm
    simp_rw [RingHom.coe_coe, hfac, Algebra.smul_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  rw [hf, smul_smul, ← neg_smul, smul_smul]
  congr 1
  ring

private lemma avgO_kpSnSum_eq_zVar_mul_kpDoubled (K : Type*) [Field K]
    (aBKP : ℕ → ℕ → K) (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) [NeZero n] :
    avgO K n (∑ σ ∈ snPrimeFinset n, kpSnTerm K aBKP n σ) =
      (∏ k : Fin n, zVar K n k) * kpDoubledCycleSum K aBKP n := by
  classical
  rw [avgO_eq_sum_signs, kpDoubledCycleSum,
    @sum_snPrimeFinset_eq_sum_SnPrime _ _ n _ (Subtype.fintype _), Finset.mul_sum]
  have hsw : ∑ ε : Fin n → ℤˣ, (∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (∑ σ : SnPrime n, kpSnTerm K aBKP n σ.1) =
      ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ}, ∑ ε : Fin n → ℤˣ,
        (∏ k : Fin n, ((ε k : ℤ) : K)) •
          signEval K ε (kpSnTerm K aBKP n ((cycleOfSnPrimeEquiv n).symm τ).1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    exact (Fintype.sum_equiv (cycleOfSnPrimeEquiv n).symm
      (fun τ ↦ (∏ k : Fin n, ((ε k : ℤ) : K)) •
        signEval K ε (kpSnTerm K aBKP n ((cycleOfSnPrimeEquiv n).symm τ).1))
      (fun σ ↦ (∏ k : Fin n, ((ε k : ℤ) : K)) • signEval K ε (kpSnTerm K aBKP n σ.1))
      (fun _ ↦ rfl)).symm
  rw [hsw]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  set σ := ((cycleOfSnPrimeEquiv n).symm τ).1
  let eShift : Fin n ≃ Fin n := ((Equiv.addRight (1 : Fin n)).trans σ).symm
  have hprod_eps : (∏ k : Fin n, ((ε k : ℤ) : K)) =
      ∏ i : Fin n, ((ε (σ (i + 1)) : ℤ) : K) :=
    (Fintype.prod_equiv eShift.symm (fun i ↦ ((ε (σ (i + 1)) : ℤ) : K))
      (fun k ↦ ((ε k : ℤ) : K)) (fun _ ↦ rfl)).symm
  have hprod_z : (∏ k : Fin n, zVar K n k) = ∏ i : Fin n, zVar K n (σ (i + 1)) :=
    (Fintype.prod_equiv eShift.symm (fun i ↦ zVar K n (σ (i + 1)))
      (fun k ↦ zVar K n k) (fun _ ↦ rfl)).symm
  rw [hprod_eps, hprod_z, kpSnTerm_def]
  change (∏ i : Fin n, ((ε (σ (i + 1)) : ℤ) : K)) •
      ((signEval K ε).toRingHom (∏ i : Fin n, _)) = _
  rw [map_prod, AlgHom.toRingHom_eq_coe, Algebra.smul_def, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hneg1 : -zVar K n (σ i) = -(((1 : Kˣ) : K) • zVar K n (σ i)) := by simp
  have h1 : zVar K n (σ (i + 1)) = ((1 : Kˣ) : K) • zVar K n (σ (i + 1)) := by simp
  have hdiag : σ i = σ (i + 1) →
      unitsIntToUnits K (ε (σ i)) = unitsIntToUnits K (ε (σ (i + 1))) := fun hi ↦ by rw [hi]
  rw [RingHom.coe_coe, hneg1, h1, signEval_gKernelLSeries_zVar, one_mul, one_mul,
    ← zVar_mul_hatAKP_eq_gKernelLSeries K aBKP hskew hdiag]
  have hsq : ((unitsIntToUnits K (ε (σ (i + 1))) : Kˣ) : K) *
      ((unitsIntToUnits K (ε (σ (i + 1))) : Kˣ) : K) = 1 := by
    rcases Int.units_eq_one_or (ε (σ (i + 1))) with h | h <;> simp [h]
  rw [← cycleOfSnPrimeEquiv_symm_apply τ i, ← cycleOfSnPrimeEquiv_symm_succ τ i,
    coe_unitsIntToUnits, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul, smul_mul_assoc, smul_smul,
    ← coe_unitsIntToUnits K (ε (σ (i + 1))), hsq, one_smul, Units.val_one, one_smul]

/-- Repaired **`Theorem \ref{EQ}`** (`Zhang_Type_B.tex` lines 226--234, `\eqref{original}` line
580, lines 693--701): multiplying the KP-doubled $n$-cycle sum by `∏ k : Fin n, zVar K n k`
yields equality with the Wang--Yang $n$-cycle sum for all $n \ge 1$. -/
theorem thm_EQ (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) [NeZero n] :
    wyCycleSum K aBKP n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        ((∏ k : Fin n, zVar K n k) * kpDoubledCycleSum K aBKP n) := by
  have h1 := wyCycleSum_eq_avgOTilde K aBKP hskew n
  have h2 := eq_tO_O K aBKP n
  have h3 := avgO_kpSnSum_eq_zVar_mul_kpDoubled K aBKP hskew n
  rw [h2, h3] at h1
  obtain ⟨m, rfl⟩ := show ∃ m, n = m + 1 from ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  rw [Nat.add_sub_cancel] at h1 ⊢
  have h4n : (-4 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have hmul := congrArg (fun x : LSeries K (m + 1) ↦ (-((-4 : K) ^ (m + 1)))⁻¹ • x) h1
  rw [← neg_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h4n), one_smul, smul_smul] at hmul
  have hcoeff : (-((-4 : K) ^ (m + 1)))⁻¹ * (2 ^ m : K) =
      (-1 : K) ^ m / (2 ^ (m + 1 + 1) : K) := by
    have h2ne : (2 : K) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hden : -((-4 : K) ^ (m + 1)) ≠ 0 := neg_ne_zero.mpr h4n
    have hpow4 : (-4 : K) ^ (m + 1) = (-1 : K) ^ (m + 1) * (4 : K) ^ (m + 1) := by
      rw [← mul_pow, neg_one_mul]
    have h4eq : (4 : K) ^ (m + 1) = (2 : K) ^ (2 * (m + 1)) := by
      rw [show (4 : K) = (2 : K) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1)]
    have hsq : (-1 : K) ^ m * (-1 : K) ^ (m + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow,
        one_mul]
    have h2pow : (2 : K) ^ m * (2 : K) ^ (m + 1 + 1) = (2 : K) ^ (2 * (m + 1)) := by
      rw [← pow_add]; congr 1; omega
    field_simp [hden, h2ne]
    rw [hpow4, h4eq]
    calc -((2 : K) ^ m * (2 : K) ^ (m + 1 + 1)) = -((2 : K) ^ (2 * (m + 1))) := by rw [h2pow]
      _ = ((-1 : K) ^ m * (-1 : K) ^ (m + 1)) * (2 : K) ^ (2 * (m + 1)) := by
        rw [hsq, neg_one_mul]
      _ = ((-1 : K) ^ (m + 1) * (2 : K) ^ (2 * (m + 1))) * (-1 : K) ^ m := by ring
  rwa [hcoeff] at hmul

/-- 1-point specialization of `thm_EQ` (`Zhang_Type_B.tex` lines 570--574). -/
theorem thm_EQ_one_point (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) :
    wyCycleSum K aBKP 1 = (4⁻¹ : K) • (zVar K 1 0 * kpDoubledCycleSum K aBKP 1) := by
  have h := thm_EQ K aBKP hskew 1
  simpa [show (2 : K) ^ 2 = 4 by norm_num] using h

/-- Bundled **`Theorem \ref{CNPFBKP}`** (`Zhang_Type_B.tex` lines 169--204 and 503--544):
combines part (1) (`thm_CNPFBKP_part1`), part (2) (`genSeriesBKP_eq_quarter_sub`), and part (3)
(`thm_CNPFBKP_part3`) for all $n \ge 1$. -/
theorem thm_CNPFBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) {m : ℕ} (i j : Fin m) (u v : Kˣ)
    (n : ℕ) [NeZero n] :
    (oddRestrict K (tauKP K (affKPOfBKP K aBKP)) = tauBKP K aBKP ^ 2 ∧
      genSeriesKP K (affKPOfBKP K aBKP) i j u v =
        (2 : K) •
          (genSeriesKP K (fun r s ↦ if s = 0 then (-1 : K) ^ (r + 1) * aBKP (r + 1) 0 else 0)
              i j u v +
            genSeriesKP K (fun r s ↦ if s = 0 then 0
                else (-1 : K) ^ (r + 1) * (aBKP (r + 1) s + aBKP (r + 1) 0 * aBKP 0 s))
              i j u v)) ∧
    genSeriesBKP K aBKP i j u v =
      (4⁻¹ : K) •
        ((v : K) • zVar K m j * genSeriesKP K (affKPOfBKP K aBKP) i j u (-v) -
          (u : K) • zVar K m i * genSeriesKP K (affKPOfBKP K aBKP) j i v (-u)) ∧
    nPointSeriesOdd K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) • kpDoubledCycleSum K aBKP n -
        if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0 :=
  ⟨thm_CNPFBKP_part1 K aBKP hskew i j u v, genSeriesBKP_eq_quarter_sub K aBKP hskew i j u v,
    thm_CNPFBKP_part3 K aBKP hskew n⟩

/-- Wang--Yang connected bosonic $n$-point function formula for BKP (`\eqref{NPFBKP1i}`,
`Zhang_Type_B.tex` line 212, citing Wang--Yang 2022 Theorem 4.1), deduced from
`thm_CNPFBKP_part3` and `thm_EQ`. -/
theorem thm_NPFBKP1 (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K)
    (hskew : ∀ m p, aBKP p m = -aBKP m p) (n : ℕ) [NeZero n] :
    nPointSeriesOddShift K (logTauBKP K aBKP) n =
      -(if h : n = 2 then h ▸ (zVar K 2 0 * zVar K 2 1 * bkpTwoPtCorrection K) else 0) +
        wyCycleSum K aBKP n := by
  have h3 := thm_CNPFBKP_part3 K aBKP hskew n
  have hmul := congrArg (fun f : LSeries K n ↦ (∏ k : Fin n, zVar K n k) * f) h3
  rw [← nPointSeriesOddShift_def, mul_sub, Algebra.mul_smul_comm] at hmul
  change nPointSeriesOddShift K (logTauBKP K aBKP) n =
      ((-1 : K) ^ (n - 1) / (2 ^ (n + 1) : K)) •
        ((∏ k : Fin n, zVar K n k) * kpDoubledCycleSum K aBKP n) -
      (∏ k : Fin n, zVar K n k) * (if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0) at hmul
  rw [← thm_EQ K aBKP hskew n] at hmul
  have h2 : (∏ k : Fin n, zVar K n k) * (if h : n = 2 then h ▸ bkpTwoPtCorrection K else 0) =
      if h : n = 2 then h ▸ (zVar K 2 0 * zVar K 2 1 * bkpTwoPtCorrection K) else 0 := by
    by_cases hn : n = 2
    · subst hn
      rw [dite_eq_left rfl, dite_eq_left rfl, Fin.prod_univ_two]
    · rw [dite_eq_right hn, dite_eq_right hn, mul_zero]
  rw [hmul, h2, sub_eq_neg_add, add_comm]

end TheoremEQSection

/-! ### Section 4: Compiling Counterexamples over `ℚ` (`README.md#formalization-notes`) -/

section Counterexamples

/-- Literal right-hand side printed in `\eqref{original}` line 581 of `Zhang_Type_B.tex`. -/
def originalLine581RHS (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (n : ℕ) [NeZero n] :
    LSeries K n :=
  (-(2 ^ (n + 1) : K)⁻¹) •
    ∑ τ : {τ : Perm (Fin n) // IsFullCycle τ},
      ∑ ε : Fin n → ℤˣ,
        ∏ i : Fin n,
          (((ε ((τ.1 ^ (i.1 + 1)) 0) : ℤ) : K) • zVar K n ((τ.1 ^ (i.1 + 1)) 0)) *
            hatAKP K (affKPOfBKP K aBKP) ((τ.1 ^ i.1) 0) ((τ.1 ^ (i.1 + 1)) 0)
              (unitsIntToUnits K (ε ((τ.1 ^ i.1) 0)))
              (unitsIntToUnits K (ε ((τ.1 ^ (i.1 + 1)) 0)))

private lemma snPrime_two_subsingleton : Subsingleton (SnPrime 2) :=
  ⟨fun a b ↦ Subtype.ext <| Equiv.ext fun x ↦ by
    fin_cases x
    · exact (mem_SnPrime_iff.mp a.2).trans (mem_SnPrime_iff.mp b.2).symm
    · have ha1 : a.1 1 = 1 := by
        have h : (a.1 1).1 = 0 ∨ (a.1 1).1 = 1 := by omega
        rcases h with h | h
        · exact absurd (a.1.injective ((Fin.ext h).trans (mem_SnPrime_iff.mp a.2).symm))
            (by decide)
        · exact Fin.ext h
      have hb1 : b.1 1 = 1 := by
        have h : (b.1 1).1 = 0 ∨ (b.1 1).1 = 1 := by omega
        rcases h with h | h
        · exact absurd (b.1.injective ((Fin.ext h).trans (mem_SnPrime_iff.mp b.2).symm))
            (by decide)
        · exact Fin.ext h
      exact ha1.trans hb1.symm⟩

private lemma fullCycle_two_subsingleton :
    Subsingleton {τ : Perm (Fin 2) // IsFullCycle τ} :=
  have := snPrime_two_subsingleton
  (cycleOfSnPrimeEquiv 2).symm.injective.subsingleton

private lemma fullCycle_one_subsingleton :
    Subsingleton {τ : Perm (Fin 1) // IsFullCycle τ} :=
  ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩

private lemma fin2_sign_sum {R : Type*} [AddCommMonoid R] (F : (Fin 2 → ℤˣ) → R) :
    (∑ ε : Fin 2 → ℤˣ, F ε) =
      F (fun _ ↦ 1) + F (fun i ↦ if i = 0 then 1 else -1) +
      F (fun i ↦ if i = 0 then -1 else 1) + F (fun _ ↦ -1) := by
  let e : (Fin 2 → ℤˣ) ≃ ℤˣ × ℤˣ :=
    { toFun := fun ε ↦ (ε 0, ε 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun ε ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e F (fun p ↦ F (fun i ↦ if i = 0 then p.1 else p.2))
    (fun ε ↦ by congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  simp only [univ_unitsInt, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  have h11 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℤˣ) else 1) = fun _ ↦ 1 := by ext i; simp
  have hm1 : (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤˣ) else -1) = fun _ ↦ -1 := by ext i; simp
  rw [h11, hm1]
  abel

private lemma affKPOfBKP_zero_table (K : Type*) [CommRing K] :
    affKPOfBKP K (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
  funext m p
  cases p <;> simp [affKPOfBKP_zero, affKPOfBKP_succ]

private lemma hatAKP_zero_of_ne (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (u v : Kˣ) :
    hatAKP K (fun _ _ ↦ 0) i j u v = ((u : K) • zVar K n i - (v : K) • zVar K n j)⁻¹ := by
  have hgen : genSeriesKP K (fun _ _ ↦ (0 : K)) i j u v = 0 := by
    ext g
    rw [coeff_genSeriesKP, HahnSeries.coeff_zero]
    split_ifs <;> simp
  rw [hatAKP_def, invSubExpansion_def, ite_eq_right hij, hgen, add_zero]

private lemma zVar2_sub_ne_zero (K : Type*) [Field K] : zVar K 2 0 - zVar K 2 1 ≠ 0 := by
  have h := smul_zVar_add_smul_zVar_ne_zero K (by decide : (0 : Fin 2) ≠ 1) 1 (-1)
  simpa [sub_eq_add_neg] using h

private lemma zVar2_add_ne_zero (K : Type*) [Field K] : zVar K 2 0 + zVar K 2 1 ≠ 0 := by
  have h := smul_zVar_add_smul_zVar_ne_zero K (by decide : (0 : Fin 2) ≠ 1) 1 1
  simpa using h

private lemma zVar2_pow_mul (a b : ℕ) :
    zVar ℚ 2 0 ^ a * zVar ℚ 2 1 ^ b =
      HahnSeries.single (toLex (Finsupp.single 0 (-(a : ℤ)) + Finsupp.single 1 (-(b : ℤ)))) 1 := by
  have hp : ∀ (k : Fin 2) (r : ℕ),
      zVar ℚ 2 k ^ r = HahnSeries.single (toLex (Finsupp.single k (-(r : ℤ)))) 1 := fun k r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, zVar_def, HahnSeries.single_mul_single, one_mul]
      refine congrArg (HahnSeries.single · 1) <| ofLex.injective <| Finsupp.ext fun j ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [hkj]
  rw [hp 0 a, hp 1 b, HahnSeries.single_mul_single, one_mul]
  rfl

private lemma lseries2_two_ne_zero : (2 : LSeries ℚ 2) ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LSeries ℚ 2 ↦ f.coeff 0) h0
  rw [show (2 : LSeries ℚ 2) = HahnSeries.single 0 (2 : ℚ) from
    (HahnSeries.single_zero_natCast 2).symm, HahnSeries.coeff_single_same,
    HahnSeries.coeff_zero] at hc
  norm_num at hc

private lemma lseries2_eight_ne_zero : (8 : LSeries ℚ 2) ≠ 0 := by
  rw [show (8 : LSeries ℚ 2) = (2 : LSeries ℚ 2) ^ 3 by norm_num]
  exact pow_ne_zero 3 lseries2_two_ne_zero

private lemma single_zero_one_eighth :
    (HahnSeries.single (0 : Lex (Fin 2 →₀ ℤ)) (1 / 8 : ℚ) : LSeries ℚ 2) =
      (1 / 8 : LSeries ℚ 2) := by
  have h : (HahnSeries.single (0 : Lex (Fin 2 →₀ ℤ)) (1 / 8 : ℚ) : LSeries ℚ 2) *
      (8 : LSeries ℚ 2) = 1 := by
    rw [show (8 : LSeries ℚ 2) = HahnSeries.single 0 (8 : ℚ) from
      (HahnSeries.single_zero_natCast 8).symm, HahnSeries.single_mul_single, zero_add]
    norm_num
  exact eq_div_of_mul_eq lseries2_eight_ne_zero (by simpa using h)

private lemma single_zero_neg_one_eighth :
    (HahnSeries.single (0 : Lex (Fin 2 →₀ ℤ)) (-1 / 8 : ℚ) : LSeries ℚ 2) =
      (-1 / 8 : LSeries ℚ 2) := by
  have h : (HahnSeries.single (0 : Lex (Fin 2 →₀ ℤ)) (-1 / 8 : ℚ) : LSeries ℚ 2) *
      (8 : LSeries ℚ 2) = -1 := by
    rw [show (8 : LSeries ℚ 2) = HahnSeries.single 0 (8 : ℚ) from
      (HahnSeries.single_zero_natCast 8).symm, HahnSeries.single_mul_single, zero_add]
    norm_num
  exact eq_div_of_mul_eq lseries2_eight_ne_zero (by simpa using h)

private lemma kpDoubledCycleSum_zero_two :
    ((-1 : ℚ) ^ (2 - 1) / (2 ^ (2 + 1) : ℚ)) • kpDoubledCycleSum ℚ (fun _ _ ↦ 0) 2 =
      bkpTwoPtCorrection ℚ := by
  let τ₀ : {τ : Perm (Fin 2) // IsFullCycle τ} := cycleOfSnPrimeEquiv 2 1
  have hτ0 : τ₀.1 = finRotate 2 := by rw [cycleOfSnPrimeEquiv_apply]; simp
  have h00 : (τ₀.1 ^ 0) 0 = 0 := rfl
  have h01 : (τ₀.1 ^ 1) 0 = 1 := by simp [hτ0]
  have h02 : (τ₀.1 ^ 2) 0 = 0 := by simp [hτ0, pow_two]
  have hsub := fullCycle_two_subsingleton
  rw [kpDoubledCycleSum, Fintype.sum_subsingleton _ τ₀, fin2_sign_sum, affKPOfBKP_zero_table]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, h00, h01, h02,
    hatAKP_zero_of_ne ℚ (by decide : (0 : Fin 2) ≠ 1),
    hatAKP_zero_of_ne ℚ (by decide : (1 : Fin 2) ≠ 0),
    show ((1 : Fin 2) = 0) ↔ False from iff_false_intro (by decide),
    ite_true, ite_false, unitsIntToUnits_one, unitsIntToUnits_neg, Units.val_one, Units.val_neg,
    one_smul, neg_smul]
  have hsub_ne := zVar2_sub_ne_zero ℚ
  have hadd_ne := zVar2_add_ne_zero ℚ
  have hsq_diff : zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero hadd_ne hsub_ne
  simp only [show ∀ a b : LSeries ℚ 2, -a - -b = -(a - b) by intro a b; abel,
    show ∀ a b : LSeries ℚ 2, a - -b = a + b by intro a b; abel,
    show ∀ a b : LSeries ℚ 2, -a - b = -(a + b) by intro a b; abel,
    show zVar ℚ 2 1 - zVar ℚ 2 0 = -(zVar ℚ 2 0 - zVar ℚ 2 1) by abel,
    inv_neg, neg_mul, mul_neg, neg_neg, add_comm (zVar ℚ 2 1) (zVar ℚ 2 0)]
  rw [bkpTwoPtCorrection_def, show (2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 =
      (2 : LSeries ℚ 2) * (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 from by rw [two_smul, two_mul],
    Algebra.smul_def, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.C_apply, show ((-1 : ℚ) ^ (2 - 1) / (2 ^ (2 + 1) : ℚ)) = (-1 / 8 : ℚ) by norm_num,
    single_zero_neg_one_eighth]
  field_simp [hsub_ne, hadd_ne, hsq_diff, lseries2_two_ne_zero, lseries2_eight_ne_zero]
  ring

/-- **Erratum Counterexample 1**: For $n = 2$ and $a^{BKP} = 0$ over $\mathbb{Q}$, the literal
statement of `Theorem \ref{EQ}` (`Zhang_Type_B.tex` lines 229--232 and 696--700, missing the
factor $z_1 z_2$) is false. -/
theorem thm_EQ_unmultiplied_counterexample_vacuum_two :
    wyCycleSum ℚ (fun _ _ ↦ 0) 2 ≠
      ((-1 : ℚ) ^ (2 - 1) / (2 ^ (2 + 1) : ℚ)) • kpDoubledCycleSum ℚ (fun _ _ ↦ 0) 2 := by
  intro heq
  have hrep := thm_EQ ℚ (fun _ _ ↦ 0) (fun _ _ ↦ by simp) 2
  rw [Fin.prod_univ_two, ← Algebra.mul_smul_comm, kpDoubledCycleSum_zero_two] at hrep
  rw [kpDoubledCycleSum_zero_two, hrep] at heq
  have hmul : (zVar ℚ 2 0 * zVar ℚ 2 1 - 1) * bkpTwoPtCorrection ℚ = 0 := by
    linear_combination heq
  have hne1 : zVar ℚ 2 0 * zVar ℚ 2 1 - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSeries ℚ 2 ↦ f.coeff 0) h0
    rw [HahnSeries.coeff_sub, ← pow_one (zVar ℚ 2 0), ← pow_one (zVar ℚ 2 1), zVar2_pow_mul 1 1,
      HahnSeries.coeff_single_of_ne (by
        intro h
        have hv := congrArg (fun x : Lex (Fin 2 →₀ ℤ) ↦ ofLex x 0) h
        simp at hv),
      show (1 : LSeries ℚ 2).coeff 0 = 1 from by simp [HahnSeries.coeff_one],
      HahnSeries.coeff_zero, zero_sub] at hc
    norm_num at hc
  have hne2 : bkpTwoPtCorrection ℚ ≠ 0 := by
    intro h0
    have hmul2 := congrArg (fun f : LSeries ℚ 2 ↦
      ((2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2) * f) h0
    have hsq_diff : zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (zVar2_add_ne_zero ℚ) (zVar2_sub_ne_zero ℚ)
    have hden : (2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 ≠ 0 :=
      smul_ne_zero two_ne_zero (pow_ne_zero 2 hsq_diff)
    rw [bkpTwoPtCorrection_def, mul_div_cancel₀ _ hden, mul_zero] at hmul2
    have h0' := zVar2_pow_mul 2 0
    have h1' := zVar2_pow_mul 0 2
    simp only [pow_zero, mul_one, one_mul, Nat.cast_zero, neg_zero, Finsupp.single_zero, add_zero,
      zero_add] at h0' h1'
    let g0 : Lex (Fin 2 →₀ ℤ) := toLex (Finsupp.single 0 (-(2 : ℕ) : ℤ))
    have hc := congrArg (fun f : LSeries ℚ 2 ↦ f.coeff g0) hmul2
    rw [HahnSeries.coeff_add, h0', h1', HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (by
        intro h
        have hv := congrArg (fun x : Lex (Fin 2 →₀ ℤ) ↦ ofLex x 0) h
        simp [g0] at hv),
      HahnSeries.coeff_zero, add_zero] at hc
    norm_num at hc
  exact absurd hmul (mul_ne_zero hne1 hne2)

/-- Skew-symmetric 1-point test coordinate table over `ℚ`. -/
def errataTestCoord : ℕ → ℕ → ℚ
  | 1, 0 => 1
  | 0, 1 => -1
  | _, _ => 0

lemma errataTestCoord_skew (m p : ℕ) : errataTestCoord p m = -errataTestCoord m p := by
  rcases m with _ | _ | m <;> rcases p with _ | _ | p <;> simp [errataTestCoord]

private lemma wyCycleSum_errataTestCoord_coeff_one :
    (wyCycleSum ℚ errataTestCoord 1).coeff (toLex (Finsupp.single 0 (1 : ℤ))) = -1 := by
  let τ₀ : {τ : Perm (Fin 1) // IsFullCycle τ} := cycleOfSnPrimeEquiv 1 1
  have hsub := fullCycle_one_subsingleton
  have hτ1 : τ₀.1 = 1 := Subsingleton.elim _ _
  have huniv_f : (Finset.univ : Finset (Fin 1 → ℤˣ)).filter (fun ε ↦ ε 0 = 1) =
      {fun _ ↦ 1} := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ by rw [h]⟩
  rw [wyCycleSum, Fintype.sum_subsingleton _ τ₀, huniv_f, Finset.sum_singleton,
    Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [hτ1, one_pow, Perm.one_apply, unitsIntToUnits_one, Units.val_one, Int.cast_one,
    xiBKP_def, lt_self_iff_false, ↓reduceIte, genSeriesBKP_def, inv_one, inv_neg, Units.val_neg,
    neg_one_smul, HahnSeries.coeff_neg, coeff_bivNonnegSeries]
  have hall_nonneg : ∀ k : Fin 1, 0 ≤ ofLex (toLex (Finsupp.single (0 : Fin 1) (1 : ℤ))) k :=
    fun k ↦ by rw [Subsingleton.elim k 0]; simp
  rw [ite_eq_left hall_nonneg]
  have htonat : (ofLex (toLex (Finsupp.single (0 : Fin 1) (1 : ℤ))) 0).toNat = 1 := by simp
  rw [htonat]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [coeffBKPSeries_def, errataTestCoord]

/-- **Erratum Counterexample 2**: For $n = 1$ and `errataTestCoord` over $\mathbb{Q}$, the literal
statement of `Theorem \ref{EQ}` (`Zhang_Type_B.tex` lines 229--232 and 696--700, missing the
factor $z_1$) is false. -/
theorem thm_EQ_unmultiplied_counterexample_one :
    wyCycleSum ℚ errataTestCoord 1 ≠
      ((-1 : ℚ) ^ (1 - 1) / (2 ^ (1 + 1) : ℚ)) • kpDoubledCycleSum ℚ errataTestCoord 1 := by
  intro heq
  have h1 := thm_EQ_one_point ℚ errataTestCoord errataTestCoord_skew
  have hR : ((-1 : ℚ) ^ (1 - 1) / (2 ^ (1 + 1) : ℚ)) • kpDoubledCycleSum ℚ errataTestCoord 1 =
      (4⁻¹ : ℚ) • kpDoubledCycleSum ℚ errataTestCoord 1 := by norm_num
  rw [hR] at heq
  rw [← Algebra.mul_smul_comm] at h1
  rw [← heq] at h1
  have hmul : (zVar ℚ 1 0 - 1) * wyCycleSum ℚ errataTestCoord 1 = 0 := by
    linear_combination -h1
  have hne_z : zVar ℚ 1 0 - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LSeries ℚ 1 ↦ f.coeff 0) h0
    rw [HahnSeries.coeff_sub, zVar_def, HahnSeries.coeff_single_of_ne (by
        intro h
        have hv := congrArg (fun x : Lex (Fin 1 →₀ ℤ) ↦ ofLex x 0) h
        simp at hv),
      show (1 : LSeries ℚ 1).coeff 0 = 1 from by simp [HahnSeries.coeff_one],
      HahnSeries.coeff_zero, zero_sub] at hc
    norm_num at hc
  have hwy0 : wyCycleSum ℚ errataTestCoord 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hne_z
  have hc := congrArg (fun f : LSeries ℚ 1 ↦ f.coeff (toLex (Finsupp.single 0 (1 : ℤ)))) hwy0
  rw [wyCycleSum_errataTestCoord_coeff_one, HahnSeries.coeff_zero] at hc
  norm_num at hc

/-- **Erratum Counterexample 3**: For $n = 2$ and $a^{BKP} = 0$ over $\mathbb{Q}$,
`\eqref{original}` line 581 of `Zhang_Type_B.tex` (which drops $(-1)^n$ and inserts
$\prod_{k=1}^n \epsilon_k$) is false. -/
theorem original_line581_counterexample_vacuum_two :
    originalLine581RHS ℚ (fun _ _ ↦ 0) 2 ≠ wyCycleSum ℚ (fun _ _ ↦ 0) 2 := by
  intro heq
  have hwy : wyCycleSum ℚ (fun _ _ ↦ 0) 2 = (zVar ℚ 2 0 * zVar ℚ 2 1) * bkpTwoPtCorrection ℚ := by
    rw [thm_EQ ℚ (fun _ _ ↦ 0) (fun _ _ ↦ by simp) 2, Fin.prod_univ_two, ← Algebra.mul_smul_comm,
      kpDoubledCycleSum_zero_two]
  let τ₀ : {τ : Perm (Fin 2) // IsFullCycle τ} := cycleOfSnPrimeEquiv 2 1
  have hτ0 : τ₀.1 = finRotate 2 := by rw [cycleOfSnPrimeEquiv_apply]; simp
  have h00 : (τ₀.1 ^ 0) 0 = 0 := rfl
  have h01 : (τ₀.1 ^ 1) 0 = 1 := by simp [hτ0]
  have h02 : (τ₀.1 ^ 2) 0 = 0 := by simp [hτ0, pow_two]
  have hsub := fullCycle_two_subsingleton
  have horig : originalLine581RHS ℚ (fun _ _ ↦ 0) 2 =
      (zVar ℚ 2 0 ^ 2 * zVar ℚ 2 1 ^ 2) / (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 := by
    rw [originalLine581RHS, Fintype.sum_subsingleton _ τ₀, fin2_sign_sum, affKPOfBKP_zero_table]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, h00, h01, h02,
      hatAKP_zero_of_ne ℚ (by decide : (0 : Fin 2) ≠ 1),
      hatAKP_zero_of_ne ℚ (by decide : (1 : Fin 2) ≠ 0),
      show ((1 : Fin 2) = 0) ↔ False from iff_false_intro (by decide),
      ite_true, ite_false, unitsIntToUnits_one, unitsIntToUnits_neg, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    have hsub_ne := zVar2_sub_ne_zero ℚ
    have hadd_ne := zVar2_add_ne_zero ℚ
    have hsq_diff : zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero hadd_ne hsub_ne
    simp only [show ∀ a b : LSeries ℚ 2, -a - -b = -(a - b) by intro a b; abel,
      show ∀ a b : LSeries ℚ 2, a - -b = a + b by intro a b; abel,
      show ∀ a b : LSeries ℚ 2, -a - b = -(a + b) by intro a b; abel,
      show zVar ℚ 2 1 - zVar ℚ 2 0 = -(zVar ℚ 2 0 - zVar ℚ 2 1) by abel,
      neg_mul, mul_neg, neg_neg, inv_neg, add_comm (zVar ℚ 2 1) (zVar ℚ 2 0)]
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, show ((2 ^ (2 + 1) : ℚ)⁻¹) = (1 / 8 : ℚ) by norm_num,
      single_zero_one_eighth]
    field_simp [hsub_ne, hadd_ne, hsq_diff, lseries2_eight_ne_zero]
    ring
  rw [horig, hwy] at heq
  have hsq_diff : zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero (zVar2_add_ne_zero ℚ) (zVar2_sub_ne_zero ℚ)
  have hden1 : (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsq_diff
  have hden2 : (2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 ≠ 0 :=
    smul_ne_zero two_ne_zero hden1
  have hmul := congrArg (fun f : LSeries ℚ 2 ↦
    ((2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2) * f) heq
  rw [bkpTwoPtCorrection_def, mul_left_comm _ (zVar ℚ 2 0 * zVar ℚ 2 1), mul_div_cancel₀ _ hden2,
    show (2 : ℚ) • (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 =
      (2 : LSeries ℚ 2) * (zVar ℚ 2 0 ^ 2 - zVar ℚ 2 1 ^ 2) ^ 2 from by rw [two_smul, two_mul],
    mul_assoc, mul_div_cancel₀ _ hden1] at hmul
  let g : Lex (Fin 2 →₀ ℤ) :=
    toLex (Finsupp.single 0 (-(3 : ℕ) : ℤ) + Finsupp.single 1 (-(1 : ℕ) : ℤ))
  have hc := congrArg (fun f : LSeries ℚ 2 ↦ f.coeff g) hmul
  have hlhs_eq : (2 : LSeries ℚ 2) * (zVar ℚ 2 0 ^ 2 * zVar ℚ 2 1 ^ 2) =
      HahnSeries.single (toLex (Finsupp.single 0 (-2 : ℤ) + Finsupp.single 1 (-2 : ℤ))) 2 := by
    rw [zVar2_pow_mul 2 2, show (2 : LSeries ℚ 2) = HahnSeries.single 0 (2 : ℚ) from
      (HahnSeries.single_zero_natCast 2).symm, HahnSeries.single_mul_single, zero_add]
    norm_num
  have hrhs_eq : zVar ℚ 2 0 * zVar ℚ 2 1 * (zVar ℚ 2 0 ^ 2 + zVar ℚ 2 1 ^ 2) =
      zVar ℚ 2 0 ^ 3 * zVar ℚ 2 1 ^ 1 + zVar ℚ 2 0 ^ 1 * zVar ℚ 2 1 ^ 3 := by ring
  rw [hlhs_eq, hrhs_eq, zVar2_pow_mul 3 1, zVar2_pow_mul 1 3, HahnSeries.coeff_add] at hc
  rw [HahnSeries.coeff_single_of_ne (by
      intro h
      have hv := congrArg (fun x : Lex (Fin 2 →₀ ℤ) ↦ ofLex x 0) h
      simp [g] at hv),
    HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by
      intro h
      have hv := congrArg (fun x : Lex (Fin 2 →₀ ℤ) ↦ ofLex x 0) h
      simp [g] at hv),
    add_zero] at hc
  norm_num at hc

/-- **Erratum Counterexample 4**: For $n = 1$ and `errataTestCoord` over $\mathbb{Q}$, the
$z_0^{-1}$ coefficient of `\eqref{original}` line 581 vanishes, contradicting
`(wyCycleSum ℚ errataTestCoord 1).coeff (toLex (Finsupp.single 0 1)) = -1`. -/
theorem original_line581_counterexample_one :
    originalLine581RHS ℚ errataTestCoord 1 ≠ wyCycleSum ℚ errataTestCoord 1 := by
  intro heq
  let τ₀ : {τ : Perm (Fin 1) // IsFullCycle τ} := cycleOfSnPrimeEquiv 1 1
  have hsub := fullCycle_one_subsingleton
  have hτ1 : τ₀.1 = 1 := Subsingleton.elim _ _
  have huniv_1 : (Finset.univ : Finset (Fin 1 → ℤˣ)) = {fun _ ↦ 1, fun _ ↦ -1} := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Int.units_eq_one_or (ε 0) with h | h
    · left; ext i; rw [Subsingleton.elim i 0, h]
    · right; ext i; rw [Subsingleton.elim i 0, h]
  have horig_coeff :
      (originalLine581RHS ℚ errataTestCoord 1).coeff (toLex (Finsupp.single 0 (1 : ℤ))) = 0 := by
    rw [originalLine581RHS, Fintype.sum_subsingleton _ τ₀, huniv_1,
      Finset.sum_pair (by intro h; exact absurd (congrFun h 0) (by decide))]
    simp only [Fin.prod_univ_one, hτ1, one_pow, Perm.one_apply, unitsIntToUnits_one,
      unitsIntToUnits_neg, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul, hatAKP_def, invSubExpansion_def, ↓reduceIte, zero_add, neg_mul]
    rw [HahnSeries.coeff_neg, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_add,
      HahnSeries.coeff_neg, zVar_def, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul]
    have hexp : toLex (Finsupp.single (0 : Fin 1) (1 : ℤ)) -
          toLex (Finsupp.single (0 : Fin 1) (-1 : ℤ)) =
        toLex (Finsupp.single (0 : Fin 1) (2 : ℤ)) := by
      refine ofLex.injective <| Finsupp.ext fun i ↦ ?_
      rw [Subsingleton.elim i 0]
      simp
    rw [hexp]
    have hgen_coeff :
        (genSeriesKP ℚ (affKPOfBKP ℚ errataTestCoord) (0 : Fin 1) 0 (-1) (-1)).coeff
            (toLex (Finsupp.single (0 : Fin 1) (2 : ℤ))) =
          (genSeriesKP ℚ (affKPOfBKP ℚ errataTestCoord) (0 : Fin 1) 0 1 1).coeff
            (toLex (Finsupp.single (0 : Fin 1) (2 : ℤ))) := by
      rw [coeff_genSeriesKP, coeff_genSeriesKP]
      have hall : ∀ k : Fin 1, 0 ≤ ofLex (toLex (Finsupp.single (0 : Fin 1) (2 : ℤ))) k :=
        fun k ↦ by rw [Subsingleton.elim k 0]; simp
      rw [ite_eq_left hall, ite_eq_left hall]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with heq'
      · have h0 := congrArg (fun x : Lex (Fin 1 →₀ ℤ) ↦ ofLex x 0) heq'
        simp only [ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
          Nat.cast_one] at h0
        have hm0 : m = 0 := by omega
        have hp0 : p = 0 := by omega
        subst hm0; subst hp0
        norm_num [inv_one, inv_neg]
      · rfl
    rw [hgen_coeff, one_mul, add_neg_cancel, mul_zero, neg_zero]
  have hc := congrArg (fun f : LSeries ℚ 1 ↦ f.coeff (toLex (Finsupp.single 0 (1 : ℤ)))) heq
  rw [horig_coeff, wyCycleSum_errataTestCoord_coeff_one] at hc
  norm_num at hc

end Counterexamples

end Papers.arxiv_2506_00451

end
