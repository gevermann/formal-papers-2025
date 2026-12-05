module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIIEigenvalues
public import Papers.arxiv_2504_09565.EdgeCoercivity

/-!
# Type-II Zero-Energy Edge States at $k = 0$ (`thm:ZeroEigenvalueExistenceII`)

Explicit canonical zero-energy states for $\delta_+ \delta_- < 0$, two-fold isolated zero
eigenvalue, and spectral exclusion of $0$ (invertibility) for $\delta_+ \delta_- > 0$ in Borui
Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized
Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 4, Subsection 4.2, `L1188–1275`).

## Main declarations

* `canonicalChiPosNeg`, `canonicalXiPosNeg`, `canonicalWAPosNeg`, `canonicalWBPosNeg`,
  `kerIISubA_eq_span_pos_neg`, `kerIISubB_eq_span_pos_neg`, `ker_hamII_zero_eq_span_pos_neg`,
  `kerIISubA_eq_span_neg_pos`, `kerIISubB_eq_span_neg_pos`: explicit zero-energy states.
* `thm_ZeroEigenvalueExistenceII_part1`, `thm_ZeroEigenvalueExistenceII_part2`: existence of a
  two-fold isolated zero eigenvalue for $\delta_+ \delta_- < 0$ and non-membership of $0$ in the
  spectrum / invertibility for $\delta_+ \delta_- > 0$ (`thm:ZeroEigenvalueExistenceII`).

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4, Subsection 4.2:
- `L1188–1275` (`\label{thm:ZeroEigenvalueExistenceII}`, `\label{eqn:TwoFoldII}`):
  `canonicalChiPosNeg`–`kerIISubB_eq_span_neg_pos`, `thm_ZeroEigenvalueExistenceII_part1`,
  `thm_ZeroEigenvalueExistenceII_part2`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Canonical zero states for $\delta_+ \delta_- < 0$ (`thm:ZeroEigenvalueExistenceII` i) -/

private lemma condAII_iterates {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) {χ : ℤ → Fin 3 → ℂ} (hcond : CondAII bPlus δPlus bMinus δMinus c 0 χ) :
    (∀ m : ℕ, χ (m : ℤ) = ((qMat bPlus δPlus 0)⁻¹) ^ m *ᵥ χ 0) ∧
    (∀ m : ℕ, χ (-2 - (m : ℤ)) = (qMat bMinus δMinus 0) ^ m *ᵥ χ (-2)) ∧
    (χ (-1) = qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ χ 0) ∧
    (χ (-2) = (qMatAM2 bPlus δPlus bMinus δMinus c 0 *
      qMatAM1 bPlus δPlus bMinus δMinus c 0) *ᵥ χ 0) := by
  rw [condAII_iff] at hcond; obtain ⟨hpos, hm1, hm2, hneg⟩ := hcond
  have hdetM : IsUnit (qMat bMinus δMinus 0).det := by
    simpa using isUnit_det_qMat hbM.ne' hbeM.ne' (k := 0) (by norm_num)
  have hdet1 : IsUnit (qMatAM1 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM1 hbeP.ne' hbP.ne' hbM.ne' hc.ne' (k := 0) (by norm_num)
  have hdet2 : IsUnit (qMatAM2 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM2 hbP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0) (by norm_num)
  have hs1 : χ (-1) = qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ χ 0 := by
    rw [hm1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet1, Matrix.one_mulVec]
  have hs2 : χ (-2) = qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ χ (-1) := by
    rw [hm2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet2, Matrix.one_mulVec]
  refine ⟨?_, ?_, hs1, by rw [hs2, hs1, Matrix.mulVec_mulVec]⟩
  · intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, hpos _ (Int.natCast_nonneg m), ih, pow_succ', Matrix.mulVec_mulVec]
  · intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hneg (-2 - ((m + 1 : ℕ) : ℤ)) (by omega)
      rw [show -2 - ((m + 1 : ℕ) : ℤ) + 1 = -2 - (m : ℤ) by omega] at hstep
      have hinv := congrArg (qMat bMinus δMinus 0 *ᵥ ·) hstep
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec] at hinv
      rw [← hinv, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma condBII_iterates {bPlus δPlus bMinus δMinus c : ℝ}
    (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    {ξ : ℤ → Fin 3 → ℂ} (hcond : CondBII bPlus δPlus bMinus δMinus c 0 ξ) :
    (∀ m : ℕ, ξ (1 + (m : ℤ)) = (qMat bPlus δPlus 0) ^ m *ᵥ ξ 1) ∧
    (∀ m : ℕ, ξ (-1 - (m : ℤ)) = ((qMat bMinus δMinus 0)⁻¹) ^ m *ᵥ ξ (-1)) ∧
    (ξ 1 = (qMatB0 bPlus δPlus bMinus δMinus c 0 *
      qMatBM1 bPlus δPlus bMinus δMinus c 0) *ᵥ ξ (-1)) := by
  rw [condBII_iff] at hcond; obtain ⟨hpos, h0, hm1, hneg⟩ := hcond
  have hdetM : IsUnit (qMat bMinus δMinus 0).det := by
    simpa using isUnit_det_qMat hbM.ne' hbeM.ne' (k := 0) (by norm_num)
  refine ⟨?_, ?_, by rw [h0, hm1, Matrix.mulVec_mulVec]⟩
  · intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 1 + ((m + 1 : ℕ) : ℤ) = (1 + (m : ℤ)) + 1 by omega, hpos _ (by omega), ih,
        pow_succ', Matrix.mulVec_mulVec]
  · intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hneg (-1 - ((m + 1 : ℕ) : ℤ)) (by omega)
      rw [show -1 - ((m + 1 : ℕ) : ℤ) + 1 = -1 - (m : ℤ) by omega] at hstep
      have hinv := congrArg ((qMat bMinus δMinus 0)⁻¹ *ᵥ ·) hstep
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec] at hinv
      rw [← hinv, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Canonical $A$-mode sequence $\chi_n$ for $\delta_+ > 0, \delta_- < 0$ with $\chi_0 = v_3$. -/
def canonicalChiPosNeg (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : Fin 3 → ℂ :=
  if 0 ≤ n then (((mu3II bPlus δPlus)⁻¹ ^ n.toNat : ℝ) : ℂ) • eigVec3II
  else if n = -1 then ((c / bMinus : ℝ) : ℂ) • eigVec3II
  else (((c * mu3II bMinus δMinus / bMinus *
    (mu3II bMinus δMinus) ^ (-2 - n).toNat : ℝ)) : ℂ) • eigVec3II

/-- For $n \ge 0$, `canonicalChiPosNeg` decays as $\mu_3(b_+, \delta_+)^{-n} v_3$. -/
theorem canonicalChiPosNeg_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c n =
      (((mu3II bPlus δPlus)⁻¹ ^ n.toNat : ℝ) : ℂ) • eigVec3II := by
  unfold canonicalChiPosNeg; exact ite_eq_left_iff.mpr fun h ↦ (h hn).elim

/-- Value of `canonicalChiPosNeg` at cell $n = 0$: `eigVec3II`. -/
theorem canonicalChiPosNeg_zero (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c 0 = eigVec3II := by
  rw [canonicalChiPosNeg_of_nonneg _ _ _ _ _ le_rfl]; simp

/-- Value of `canonicalChiPosNeg` at cell $n = -1$: $(c / b_-) v_3$. -/
theorem canonicalChiPosNeg_neg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c (-1) = ((c / bMinus : ℝ) : ℂ) • eigVec3II := by
  unfold canonicalChiPosNeg; simp

/-- For $n \le -2$, `canonicalChiPosNeg` decays as
$(c \mu_3(b_-, \delta_-) / b_-) \mu_3(b_-, \delta_-)^{-2-n} v_3$. -/
theorem canonicalChiPosNeg_of_le_neg_two (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ}
    (hn : n ≤ -2) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c n =
      (((c * mu3II bMinus δMinus / bMinus *
        (mu3II bMinus δMinus) ^ (-2 - n).toNat : ℝ)) : ℂ) • eigVec3II := by
  unfold canonicalChiPosNeg
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Value of `canonicalChiPosNeg` at cell $n = -2$: $(c \mu_3(b_-, \delta_-) / b_-) v_3$. -/
theorem canonicalChiPosNeg_neg_two (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalChiPosNeg bPlus δPlus bMinus δMinus c (-2) =
      ((c * mu3II bMinus δMinus / bMinus : ℝ) : ℂ) • eigVec3II := by
  rw [canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ le_rfl]; simp

/-- Auxiliary scalar $a = c^2 / (2 b_+ b_-)$ for `canonicalXiPosNeg`. -/
def canonicalXiA (bPlus bMinus c : ℝ) : ℝ := c ^ 2 / (2 * bPlus * bMinus)

/-- Entry $f_1$ of $\xi_{-1} = (f_1, f_1, f_2)^T$ in `canonicalXiPosNeg`. -/
def canonicalXiF1 (bPlus δPlus bMinus δMinus c : ℝ) : ℝ :=
  (mu3II bMinus δMinus * c / (2 * bMinus)) *
    (canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus)

/-- Entry $f_2 = f_1 + c / (2 b_-)$ of $\xi_{-1}$ in `canonicalXiPosNeg`. -/
def canonicalXiF2 (bPlus δPlus bMinus δMinus c : ℝ) : ℝ :=
  canonicalXiF1 bPlus δPlus bMinus δMinus c + c / (2 * bMinus)

/-- Coefficient $h_5$ of $v_1^-$ in $\xi_{-1} = h_5 v_1^- + h_6 v_2^-$. -/
def canonicalXiH5 (bPlus δPlus bMinus δMinus c : ℝ) : ℝ :=
  (canonicalXiF1 bPlus δPlus bMinus δMinus c -
      t2II bMinus δMinus * canonicalXiF2 bPlus δPlus bMinus δMinus c) /
    (t1II bMinus δMinus - t2II bMinus δMinus)

/-- Coefficient $h_6$ of $v_2^-$ in $\xi_{-1} = h_5 v_1^- + h_6 v_2^-$. -/
def canonicalXiH6 (bPlus δPlus bMinus δMinus c : ℝ) : ℝ :=
  (t1II bMinus δMinus * canonicalXiF2 bPlus δPlus bMinus δMinus c -
      canonicalXiF1 bPlus δPlus bMinus δMinus c) /
    (t1II bMinus δMinus - t2II bMinus δMinus)

/-- Unfolded definition of the auxiliary scalar `canonicalXiA`. -/
theorem canonicalXiA_def (bPlus bMinus c : ℝ) :
    canonicalXiA bPlus bMinus c = c ^ 2 / (2 * bPlus * bMinus) := by unfold canonicalXiA; rfl
/-- Unfolded definition of the interface entry `canonicalXiF1`. -/
theorem canonicalXiF1_def (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiF1 bPlus δPlus bMinus δMinus c = (mu3II bMinus δMinus * c / (2 * bMinus)) *
      (canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus) := by
  unfold canonicalXiF1; rfl
/-- Unfolded definition of the interface entry `canonicalXiF2`. -/
theorem canonicalXiF2_def (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiF2 bPlus δPlus bMinus δMinus c =
      canonicalXiF1 bPlus δPlus bMinus δMinus c + c / (2 * bMinus) := by unfold canonicalXiF2; rfl
/-- Unfolded definition of the eigenbasis coefficient `canonicalXiH5`. -/
theorem canonicalXiH5_def (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiH5 bPlus δPlus bMinus δMinus c =
      (canonicalXiF1 bPlus δPlus bMinus δMinus c -
          t2II bMinus δMinus * canonicalXiF2 bPlus δPlus bMinus δMinus c) /
        (t1II bMinus δMinus - t2II bMinus δMinus) := by unfold canonicalXiH5; rfl
/-- Unfolded definition of the eigenbasis coefficient `canonicalXiH6`. -/
theorem canonicalXiH6_def (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiH6 bPlus δPlus bMinus δMinus c =
      (t1II bMinus δMinus * canonicalXiF2 bPlus δPlus bMinus δMinus c -
          canonicalXiF1 bPlus δPlus bMinus δMinus c) /
        (t1II bMinus δMinus - t2II bMinus δMinus) := by unfold canonicalXiH6; rfl

/-- Canonical $B$-mode sequence $\xi_n$ for $\delta_+ > 0, \delta_- < 0$ with $\xi_1 = v_2^+$. -/
def canonicalXiPosNeg (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : Fin 3 → ℂ :=
  if 1 ≤ n then (((mu2II bPlus δPlus) ^ (n - 1).toNat : ℝ) : ℂ) • eigVec2II bPlus δPlus
  else if n = 0 then
    let a := canonicalXiA bPlus bMinus c
    ![(a : ℂ), (a : ℂ), ((a + t2II bPlus δPlus / mu3II bPlus δPlus : ℝ) : ℂ)]
  else
    (((canonicalXiH5 bPlus δPlus bMinus δMinus c *
        (mu1II bMinus δMinus)⁻¹ ^ (-1 - n).toNat : ℝ)) : ℂ) • eigVec1II bMinus δMinus +
    (((canonicalXiH6 bPlus δPlus bMinus δMinus c *
        (mu2II bMinus δMinus)⁻¹ ^ (-1 - n).toNat : ℝ)) : ℂ) • eigVec2II bMinus δMinus

/-- For $n \ge 1$, `canonicalXiPosNeg` decays as $\mu_2(b_+, \delta_+)^{n-1} v_2^+$. -/
theorem canonicalXiPosNeg_of_one_le (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 1 ≤ n) :
    canonicalXiPosNeg bPlus δPlus bMinus δMinus c n =
      (((mu2II bPlus δPlus) ^ (n - 1).toNat : ℝ) : ℂ) • eigVec2II bPlus δPlus := by
  unfold canonicalXiPosNeg; exact ite_eq_left_iff.mpr fun h ↦ (h hn).elim

/-- Value of `canonicalXiPosNeg` at cell $n = 1$: `eigVec2II bPlus δPlus`. -/
theorem canonicalXiPosNeg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiPosNeg bPlus δPlus bMinus δMinus c 1 = eigVec2II bPlus δPlus := by
  rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ le_rfl]; simp

/-- Value of `canonicalXiPosNeg` at cell $n = 0$. -/
theorem canonicalXiPosNeg_zero (bPlus δPlus bMinus δMinus c : ℝ) :
    canonicalXiPosNeg bPlus δPlus bMinus δMinus c 0 =
      ![(canonicalXiA bPlus bMinus c : ℂ), (canonicalXiA bPlus bMinus c : ℂ),
        ((canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus : ℝ) : ℂ)] := by
  unfold canonicalXiPosNeg; simp

/-- For $n \le -1$, `canonicalXiPosNeg` expands in $(v_1^-, v_2^-)$ with coefficients
`canonicalXiH5` and `canonicalXiH6` and inverse-eigenvalue powers. -/
theorem canonicalXiPosNeg_of_le_neg_one (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -1) :
    canonicalXiPosNeg bPlus δPlus bMinus δMinus c n =
      (((canonicalXiH5 bPlus δPlus bMinus δMinus c *
          (mu1II bMinus δMinus)⁻¹ ^ (-1 - n).toNat : ℝ)) : ℂ) • eigVec1II bMinus δMinus +
      (((canonicalXiH6 bPlus δPlus bMinus δMinus c *
          (mu2II bMinus δMinus)⁻¹ ^ (-1 - n).toNat : ℝ)) : ℂ) • eigVec2II bMinus δMinus := by
  unfold canonicalXiPosNeg
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Value of `canonicalXiPosNeg` at cell $n = -1$: $(f_1, f_1, f_2)^T$. -/
theorem canonicalXiPosNeg_neg_one {bPlus δPlus bMinus δMinus c : ℝ}
    (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus) (hδM : δMinus < 0) :
    canonicalXiPosNeg bPlus δPlus bMinus δMinus c (-1) =
      ![(canonicalXiF1 bPlus δPlus bMinus δMinus c : ℂ),
        (canonicalXiF1 bPlus δPlus bMinus δMinus c : ℂ),
        (canonicalXiF2 bPlus δPlus bMinus δMinus c : ℂ)] := by
  rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ le_rfl]
  have hd : t1II bMinus δMinus - t2II bMinus δMinus ≠ 0 :=
    sub_ne_zero.mpr (lem_PropMatEigII hbM hbeM hδM.ne).2.2.2.2.2.2.1.2.2.2.1.ne
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, eigVec1II_zero, eigVec1II_one, eigVec1II_two, eigVec2II_zero, eigVec2II_one,
      eigVec2II_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      canonicalXiH5_def, canonicalXiH6_def, sub_self, Int.toNat_zero, pow_zero, mul_one] <;>
    (norm_cast; field_simp [hd]; ring)

/-- Every cell vector of `canonicalChiPosNeg` satisfies `IsConjSymmVec3`. -/
theorem isConjSymmVec3_canonicalChiPosNeg (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    IsConjSymmVec3 (canonicalChiPosNeg bPlus δPlus bMinus δMinus c n) := by
  by_cases hn : 0 ≤ n
  · rw [canonicalChiPosNeg_of_nonneg _ _ _ _ _ hn]; simp
  · by_cases h1 : n = -1
    · subst h1; rw [canonicalChiPosNeg_neg_one]; simp
    · rw [canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ (by omega)]; simp

/-- Every cell vector of `canonicalXiPosNeg` satisfies `IsConjSymmVec3`. -/
theorem isConjSymmVec3_canonicalXiPosNeg (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    IsConjSymmVec3 (canonicalXiPosNeg bPlus δPlus bMinus δMinus c n) := by
  by_cases hn : 1 ≤ n
  · rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ hn]
    simpa using isConjSymmVec3_real_comb (b := bPlus) (ε := δPlus) 0
      ((mu2II bPlus δPlus) ^ (n - 1).toNat) 0
  · by_cases h0 : n = 0
    · subst h0; rw [canonicalXiPosNeg_zero]; simp
    · rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega)]
      simpa using isConjSymmVec3_real_comb (b := bMinus) (ε := δMinus)
        (canonicalXiH5 bPlus δPlus bMinus δMinus c * (mu1II bMinus δMinus)⁻¹ ^ (-1 - n).toNat)
        (canonicalXiH6 bPlus δPlus bMinus δMinus c * (mu2II bMinus δMinus)⁻¹ ^ (-1 - n).toNat) 0

private lemma summable_int_of_tails {f : ℤ → ℝ} (N : ℕ)
    (hpos : Summable (fun m : ℕ ↦ f (m : ℤ)))
    (hneg : Summable (fun m : ℕ ↦ f (-(N : ℤ) - (m : ℤ)))) : Summable f := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hpos, (summable_nat_add_iff N).mp (hneg.congr fun m ↦ by congr 1; omega)⟩

/-- $\ell^2$-summability of `canonicalChiPosNeg` when $\delta_+ > 0$ and $\delta_- < 0$. -/
theorem summable_canonicalChiPosNeg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    Summable (fun n : ℤ ↦ ‖canonicalChiPosNeg bPlus δPlus bMinus δMinus c n‖ ^ 2) := by
  have h3P := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.1.2 hδP
  have h3M := (lem_PropMatEigII hbM hbeM hδM.ne).2.2.2.1.1 hδM
  refine summable_int_of_tails 2 ?_ ?_
  · refine (summable_real_pow_smul_sq (c := 1) (r := (mu3II bPlus δPlus)⁻¹)
      (by rw [abs_inv, abs_of_pos (by linarith)]; exact inv_lt_one_of_one_lt₀ h3P)
      eigVec3II).congr fun m ↦ ?_
    rw [canonicalChiPosNeg_of_nonneg _ _ _ _ _ (Int.natCast_nonneg m), Int.toNat_natCast]
    simp
  · refine (summable_real_pow_smul_sq (c := (c * mu3II bMinus δMinus / bMinus : ℝ))
      (r := mu3II bMinus δMinus) (by rw [abs_of_pos h3M.1]; exact h3M.2) eigVec3II).congr
        fun m ↦ ?_
    rw [canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ (by omega),
      show (-2 - (-(2 : ℕ) - (m : ℤ))).toNat = m by omega]; push_cast; rfl

/-- $\ell^2$-summability of `canonicalXiPosNeg` when $\delta_+ > 0$ and $\delta_- < 0$. -/
theorem summable_canonicalXiPosNeg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    Summable (fun n : ℤ ↦ ‖canonicalXiPosNeg bPlus δPlus bMinus δMinus c n‖ ^ 2) := by
  have h2P := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.1.2 hδP
  have h1M := (lem_PropMatEigII hbM hbeM hδM.ne).2.1
  have h2M := (lem_PropMatEigII hbM hbeM hδM.ne).2.2.1.1 hδM
  refine summable_int_of_tails 1 ?_ ?_
  · rw [← summable_nat_add_iff 1]
    refine (summable_real_pow_smul_sq (c := 1) (r := mu2II bPlus δPlus)
      (by rw [abs_of_pos h2P.1]; exact h2P.2) (eigVec2II bPlus δPlus)).congr fun m ↦ ?_
    rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ (by omega),
      show (((m + 1 : ℕ) : ℤ) - 1).toNat = m by omega]; simp
  · have hs1 := summable_real_pow_smul_sq (c := (canonicalXiH5 bPlus δPlus bMinus δMinus c : ℝ))
      (r := (mu1II bMinus δMinus)⁻¹)
      (by rw [abs_inv, abs_of_neg (by linarith)]; exact inv_lt_one_of_one_lt₀ (by linarith))
      (eigVec1II bMinus δMinus)
    have hs2 := summable_real_pow_smul_sq (c := (canonicalXiH6 bPlus δPlus bMinus δMinus c : ℝ))
      (r := (mu2II bMinus δMinus)⁻¹)
      (by rw [abs_inv, abs_of_pos (by linarith)]; exact inv_lt_one_of_one_lt₀ h2M)
      (eigVec2II bMinus δMinus)
    refine ((hs1.add hs2).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega),
      show (-1 - (-(1 : ℕ) - (m : ℤ))).toNat = m by omega]
    push_cast
    set u := ((canonicalXiH5 bPlus δPlus bMinus δMinus c : ℂ) *
      ((mu1II bMinus δMinus : ℂ)⁻¹) ^ m) • eigVec1II bMinus δMinus
    set v := ((canonicalXiH6 bPlus δPlus bMinus δMinus c : ℂ) *
      ((mu2II bMinus δMinus : ℂ)⁻¹) ^ m) • eigVec2II bMinus δMinus
    nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v)]

/-- `canonicalChiPosNeg` satisfies the $A$-mode transfer recurrence `CondAII` at $k = 0$. -/
theorem condAII_canonicalChiPosNeg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    CondAII bPlus δPlus bMinus δMinus c 0 (canonicalChiPosNeg bPlus δPlus bMinus δMinus c) := by
  have hdet1 : IsUnit (qMatAM1 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM1 hbeP.ne' hbP.ne' hbM.ne' hc.ne' (k := 0) (by norm_num)
  have hdet2 : IsUnit (qMatAM2 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM2 hbP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0) (by norm_num)
  have hvi3P := (qMat_inv_eigs hbP hbeP hδP.ne').2.2
  have hvi3M := (qMat_inv_eigs hbM hbeM hδM.ne).2.2
  have h3Mne : (mu3II bMinus δMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mu3II_pos hbM hbeM).ne'
  have hAM1 : qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ eigVec3II =
      ((c / bMinus : ℝ) : ℂ) • eigVec3II := by
    have hm := qMatAM1_zero_mulVec bPlus δPlus bMinus δMinus c eigVec3II
    ext i; fin_cases i <;> simp [hm.1, hm.2.1, hm.2.2]
  have hAM2 : qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ eigVec3II =
      (mu3II bMinus δMinus : ℂ) • eigVec3II := by
    have hm := qMatAM2_zero_mulVec bPlus δPlus bMinus δMinus c eigVec3II
    ext i; fin_cases i <;> simp [hm.1, hm.2.1, hm.2.2, mu3II_def]
  rw [condAII_iff]
  refine ⟨fun n hn ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [canonicalChiPosNeg_of_nonneg _ _ _ _ _ (by omega),
      canonicalChiPosNeg_of_nonneg _ _ _ _ _ hn, Matrix.mulVec_smul, hvi3P, smul_smul,
      show (n + 1).toNat = n.toNat + 1 by omega, pow_succ']
    congr 1; push_cast; ring
  · rw [canonicalChiPosNeg_zero, canonicalChiPosNeg_neg_one, ← hAM1,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mulVec]
  · rw [canonicalChiPosNeg_neg_one, canonicalChiPosNeg_neg_two]
    have hmul : qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ (((c / bMinus : ℝ) : ℂ) • eigVec3II) =
        ((c * mu3II bMinus δMinus / bMinus : ℝ) : ℂ) • eigVec3II := by
      rw [Matrix.mulVec_smul, hAM2, smul_smul]; congr 1; push_cast; ring
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mulVec]
  · rw [canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ (by omega),
      canonicalChiPosNeg_of_le_neg_two _ _ _ _ _ (by omega), Matrix.mulVec_smul, hvi3M, smul_smul,
      show (-2 - n).toNat = (-2 - (n + 1)).toNat + 1 by omega, pow_succ']
    congr 1; push_cast; field_simp [h3Mne]

/-- `canonicalXiPosNeg` satisfies the $B$-mode transfer recurrence `CondBII` at $k = 0$. -/
theorem condBII_canonicalXiPosNeg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    CondBII bPlus δPlus bMinus δMinus c 0 (canonicalXiPosNeg bPlus δPlus bMinus δMinus c) := by
  have hv2P := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.2.2.2.2.2.1
  have hv1M := (lem_PropMatEigII hbM hbeM hδM.ne).2.2.2.2.2.2.2.1
  have hv2M := (lem_PropMatEigII hbM hbeM hδM.ne).2.2.2.2.2.2.2.2.1
  have h1Mne : (mu1II bMinus δMinus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [(lem_PropMatEigII hbM hbeM hδM.ne).2.1])
  have h2Mne : (mu2II bMinus δMinus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lem_PropMatEigII hbM hbeM hδM.ne).2.2.2.2.1.2.2.1.ne'
  have hbP' : (bPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbP.ne'
  have hbeP' : (bPlus : ℂ) + (δPlus : ℂ) ≠ 0 := by exact_mod_cast hbeP.ne'
  have hbM' : (bMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbM.ne'
  have hbeM' : (bMinus : ℂ) + (δMinus : ℂ) ≠ 0 := by exact_mod_cast hbeM.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [condBII_iff]
  refine ⟨fun n hn ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [canonicalXiPosNeg_of_one_le _ _ _ _ _ (by omega),
      canonicalXiPosNeg_of_one_le _ _ _ _ _ hn, Matrix.mulVec_smul, hv2P, smul_smul,
      show (n + 1 - 1).toNat = (n - 1).toNat + 1 by omega, pow_succ']
    congr 1; push_cast; ring
  · rw [canonicalXiPosNeg_one, canonicalXiPosNeg_zero]
    have hm := qMatB0_zero_mulVec bPlus δPlus bMinus δMinus c
      ![(canonicalXiA bPlus bMinus c : ℂ), (canonicalXiA bPlus bMinus c : ℂ),
        ((canonicalXiA bPlus bMinus c + t2II bPlus δPlus / mu3II bPlus δPlus : ℝ) : ℂ)]
    ext i; fin_cases i
    · rw [Fin.zero_eta, hm.1]
      simp only [eigVec2II_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_zero, canonicalXiA_def, mu3II_def]
      push_cast; field_simp [hbP', hbeP', hbM', hc']; ring
    · rw [Fin.mk_one, hm.2.1]
      simp only [eigVec2II_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, canonicalXiA_def, mu3II_def]
      push_cast; field_simp [hbP', hbeP', hbM', hc']; ring
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hm.2.2]
      simp only [eigVec2II_two, Matrix.cons_val_zero, Matrix.cons_val_one, canonicalXiA_def]
      push_cast; field_simp [hbP', hbM', hc']; ring
  · rw [canonicalXiPosNeg_zero, canonicalXiPosNeg_neg_one hbM hbeM hδM]
    have hm := qMatBM1_zero_mulVec bPlus δPlus bMinus δMinus c
      ![(canonicalXiF1 bPlus δPlus bMinus δMinus c : ℂ),
        (canonicalXiF1 bPlus δPlus bMinus δMinus c : ℂ),
        (canonicalXiF2 bPlus δPlus bMinus δMinus c : ℂ)]
    ext i; fin_cases i
    · rw [Fin.zero_eta, hm.1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, canonicalXiF2_def, canonicalXiA_def]
      push_cast; field_simp [hbP', hbM', hc']; ring
    · rw [Fin.mk_one, hm.2.1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, canonicalXiF2_def, canonicalXiA_def]
      push_cast; field_simp [hbP', hbM', hc']; ring
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hm.2.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, canonicalXiF1_def, canonicalXiA_def, mu3II_def]
      push_cast; field_simp [hbP', hbeP', hbM', hbeM', hc']; ring
  · rw [canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega),
      canonicalXiPosNeg_of_le_neg_one _ _ _ _ _ (by omega), Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hv1M, hv2M, smul_smul, smul_smul,
      show (-1 - n).toNat = (-1 - (n + 1)).toNat + 1 by omega, pow_succ', pow_succ']
    congr 1 <;> (congr 1; push_cast; field_simp [h1Mne, h2Mne])

/-- Canonical nonzero $A$-mode zero-energy state `wA` for $\delta_+ > 0, \delta_- < 0$. -/
def canonicalWAPosNeg (bPlus δPlus bMinus δMinus c : ℝ)
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) : EdgeState :=
  reconstructAII 0 (canonicalChiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalChiPosNeg hbP hbeP hbM hbeM hδP hδM)

/-- Canonical nonzero $B$-mode zero-energy state `wB` for $\delta_+ > 0, \delta_- < 0$. -/
def canonicalWBPosNeg (bPlus δPlus bMinus δMinus c : ℝ)
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) : EdgeState :=
  reconstructBII 0 (canonicalXiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalXiPosNeg hbP hbeP hbM hbeM hδP hδM)

/-- Coordinatewise formula for the canonical $A$-mode state `canonicalWAPosNeg`. -/
theorem canonicalWAPosNeg_apply {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) (n : ℤ) :
    let w := canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM
    let χ := canonicalChiPosNeg bPlus δPlus bMinus δMinus c n
    w n 0 = 0 ∧ w n 1 = 0 ∧ w n 2 = 0 ∧
      w n 3 = χ 0 - χ 2 ∧ w n 4 = χ 2 ∧ w n 5 = star (χ 0 - χ 2) := by
  unfold canonicalWAPosNeg
  simpa using reconstructAII_apply 0 (canonicalChiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalChiPosNeg hbP hbeP hbM hbeM hδP hδM) n

/-- Coordinatewise formula for the canonical $B$-mode state `canonicalWBPosNeg`. -/
theorem canonicalWBPosNeg_apply {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) (n : ℤ) :
    let w := canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM
    let ξ := canonicalXiPosNeg bPlus δPlus bMinus δMinus c n
    w n 0 = ξ 0 - ξ 2 ∧ w n 1 = ξ 2 ∧ w n 2 = star (ξ 0 - ξ 2) ∧
      w n 3 = 0 ∧ w n 4 = 0 ∧ w n 5 = 0 := by
  unfold canonicalWBPosNeg
  simpa using reconstructBII_apply 0 (canonicalXiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalXiPosNeg hbP hbeP hbM hbeM hδP hδM) n

/-- Nonvanishing of the canonical $A$-mode state `canonicalWAPosNeg`. -/
theorem canonicalWAPosNeg_ne_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM ≠ 0 := by
  intro h0
  have h3 := (canonicalWAPosNeg_apply (c := c) hbP hbeP hbM hbeM hδP hδM 0).2.2.2.1
  rw [h0, canonicalChiPosNeg_zero] at h3
  have : (0 : ℂ) = Complex.I := by simpa using h3
  exact Complex.I_ne_zero this.symm

/-- Nonvanishing of the canonical $B$-mode state `canonicalWBPosNeg`. -/
theorem canonicalWBPosNeg_ne_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM ≠ 0 := by
  intro h0
  have h1 := (canonicalWBPosNeg_apply (c := c) hbP hbeP hbM hbeM hδP hδM 1).2.1
  rw [h0, canonicalXiPosNeg_one] at h1; simp at h1

/-- `canonicalWAPosNeg` belongs to the $A$-sublattice zero kernel `kerIISubA` at $k = 0$. -/
theorem canonicalWAPosNeg_mem_kerIISubA {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM ∈
      kerIISubA bPlus δPlus bMinus δMinus c 0 := by
  unfold canonicalWAPosNeg
  simpa using (reconstructAII_mem_kerIISubA_iff hbP.ne' hbeP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0)
    (by norm_num) (isConjSymmVec3_canonicalChiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalChiPosNeg hbP hbeP hbM hbeM hδP hδM)).mpr
      (condAII_canonicalChiPosNeg hbP hbeP hbM hbeM hc hδP hδM)

/-- `canonicalWBPosNeg` belongs to the $B$-sublattice zero kernel `kerIISubB` at $k = 0$. -/
theorem canonicalWBPosNeg_mem_kerIISubB {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM ∈
      kerIISubB bPlus δPlus bMinus δMinus c 0 := by
  unfold canonicalWBPosNeg
  simpa using (reconstructBII_mem_kerIISubB_iff hbP.ne' hbeP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0)
    (isConjSymmVec3_canonicalXiPosNeg bPlus δPlus bMinus δMinus c)
    (summable_canonicalXiPosNeg hbP hbeP hbM hbeM hδP hδM)).mpr
      (condBII_canonicalXiPosNeg hbP hbeP hbM hbeM hc hδP hδM)

private lemma eq_smul_reconstructAII_of_chiSeq_eq {bPlus δPlus bMinus δMinus c : ℝ}
    {w : EdgeState} (hw : w ∈ kerIISubA bPlus δPlus bMinus δMinus c 0)
    (hfix : typeIITimeRev 0 w = w) {χ₀ : ℤ → Fin 3 → ℂ} (hl2 : Summable fun n ↦ ‖χ₀ n‖ ^ 2)
    {r : ℝ} (hχ : ∀ n : ℤ, chiSeq (vReduceII 0 w) n = (r : ℂ) • χ₀ n) :
    w = (r : ℂ) • reconstructAII 0 χ₀ hl2 := by
  have hsupp := ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hw).2
  have hvs := (typeIITimeRev_eq_self_iff_vReduceII_A 0 w hsupp).mp hfix
  ext n j
  have ha := reconstructAII_apply 0 χ₀ hl2 n
  have h0 : w n 3 + w n 4 = (r : ℂ) * χ₀ n 0 := by
    simpa [vReduceII_apply] using congrArg (fun v : Fin 3 → ℂ ↦ v 0) (hχ n)
  have h2 : w n 4 = (r : ℂ) * χ₀ n 2 := by
    simpa [vReduceII_apply] using congrArg (fun v : Fin 3 → ℂ ↦ v 2) (hχ n)
  have h3 : w n 3 = (r : ℂ) * (χ₀ n 0 - χ₀ n 2) := by linear_combination h0 - h2
  have hv5 : w n 5 = star (w n 3) := by simpa [vReduceII_apply] using (hvs n).1
  change w n j = (r : ℂ) * reconstructAII 0 χ₀ hl2 n j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp [(hsupp n).1, ha.1]
  · simp [(hsupp n).2.1, ha.2.1]
  · simp [(hsupp n).2.2, ha.2.2.1]
  · simpa [ha.2.2.2.1] using h3
  · simpa [ha.2.2.2.2.1] using h2
  · rw [hv5, h3, ha.2.2.2.2.2]; simp

private lemma eq_smul_reconstructBII_of_xiSeq_eq {bPlus δPlus bMinus δMinus c : ℝ}
    {w : EdgeState} (hw : w ∈ kerIISubB bPlus δPlus bMinus δMinus c 0)
    (hfix : typeIITimeRev 0 w = w) {ξ₀ : ℤ → Fin 3 → ℂ} (hl2 : Summable fun n ↦ ‖ξ₀ n‖ ^ 2)
    {r : ℝ} (hξ : ∀ n : ℤ, xiSeq (vReduceII 0 w) n = (r : ℂ) • ξ₀ n) :
    w = (r : ℂ) • reconstructBII 0 ξ₀ hl2 := by
  have hsupp := ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hw).2
  have hvs := (typeIITimeRev_eq_self_iff_vReduceII_B 0 w hsupp).mp hfix
  ext n j
  have ha := reconstructBII_apply 0 ξ₀ hl2 n
  have h0 : w n 0 + w n 1 = (r : ℂ) * ξ₀ n 0 := by
    simpa [vReduceII_apply] using congrArg (fun v : Fin 3 → ℂ ↦ v 0) (hξ n)
  have h2 : w n 1 = (r : ℂ) * ξ₀ n 2 := by
    simpa [vReduceII_apply] using congrArg (fun v : Fin 3 → ℂ ↦ v 2) (hξ n)
  have h0' : w n 0 = (r : ℂ) * (ξ₀ n 0 - ξ₀ n 2) := by linear_combination h0 - h2
  have hv2 : w n 2 = star (w n 0) := by simpa [vReduceII_apply] using (hvs n).1
  change w n j = (r : ℂ) * reconstructBII 0 ξ₀ hl2 n j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ha.1] using h0'
  · simpa [ha.2.1] using h2
  · rw [hv2, h0', ha.2.2.1]; simp
  · simp [(hsupp n).1, ha.2.2.2.1]
  · simp [(hsupp n).2.1, ha.2.2.2.2.1]
  · simp [(hsupp n).2.2, ha.2.2.2.2.2]

private lemma mem_span_of_fixed_eq_smul {S : Submodule ℂ EdgeState} {w₀ : EdgeState}
    (hR : ∀ w ∈ S, typeIITimeRev 0 w ∈ S)
    (hfix_span : ∀ w ∈ S, typeIITimeRev 0 w = w → ∃ r : ℝ, w = (r : ℂ) • w₀)
    {w : EdgeState} (hw : w ∈ S) : w ∈ Submodule.span ℂ {w₀} := by
  have hRw := hR w hw
  have hw1 : typeIITimeRev 0 (w + typeIITimeRev 0 w) = w + typeIITimeRev 0 w := by
    rw [typeIITimeRev_add, typeIITimeRev_involutive, add_comm]
  have hw2 : typeIITimeRev 0 (Complex.I • (w - typeIITimeRev 0 w)) =
      Complex.I • (w - typeIITimeRev 0 w) := by
    rw [typeIITimeRev_smul, typeIITimeRev_sub, typeIITimeRev_involutive]
    simp [neg_smul, ← smul_neg, neg_sub]
  obtain ⟨r1, hr1⟩ := hfix_span _ (S.add_mem hw hRw) hw1
  obtain ⟨r2, hr2⟩ := hfix_span _ (S.smul_mem Complex.I (S.sub_mem hw hRw)) hw2
  rw [Submodule.mem_span_singleton]
  refine ⟨((r1 : ℂ) - Complex.I * (r2 : ℂ)) / 2, ?_⟩
  have hcomb : (w + typeIITimeRev 0 w) - Complex.I • (Complex.I • (w - typeIITimeRev 0 w)) =
      (2 : ℂ) • w := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]; module
  rw [hr1, hr2, smul_smul, ← sub_smul] at hcomb
  have := congrArg (((2 : ℂ)⁻¹) • ·) hcomb
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at this
  simpa [div_eq_inv_mul] using this

private lemma condAII_fixed_setup {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) {u : EdgeState} (hu : u ∈ kerIISubA bPlus δPlus bMinus δMinus c 0)
    (hfix : typeIITimeRev 0 u = u) :
    let χ := chiSeq (vReduceII 0 u)
    (∀ n : ℤ, IsConjSymmVec3 (χ n)) ∧
    Summable (fun m : ℕ ↦ ‖((qMat bPlus δPlus 0)⁻¹) ^ m *ᵥ χ 0‖ ^ 2) ∧
    Summable (fun m : ℕ ↦ ‖(qMat bMinus δMinus 0) ^ m *ᵥ χ (-2)‖ ^ 2) ∧
    (∀ m : ℕ, χ (m : ℤ) = ((qMat bPlus δPlus 0)⁻¹) ^ m *ᵥ χ 0) ∧
    (∀ m : ℕ, χ (-2 - (m : ℤ)) = (qMat bMinus δMinus 0) ^ m *ᵥ χ (-2)) ∧
    (χ (-1) = qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ χ 0) ∧
    (χ (-2) = (qMatAM2 bPlus δPlus bMinus δMinus c 0 *
      qMatAM1 bPlus δPlus bMinus δMinus c 0) *ᵥ χ 0) := by
  obtain ⟨hsymm, hl2, hcond⟩ := mem_kerIISubA_fixed_to_condAII hbP.ne' hbeP.ne' hbM.ne' hbeM.ne'
    hc.ne' (k := 0) (by norm_num) (by simpa using hu) hfix
  obtain ⟨hitP, hitM, hm1, hm2⟩ := condAII_iterates hbP hbeP hbM hbeM hc (by simpa using hcond)
  have hl2P : Summable (fun m : ℕ ↦ ‖((qMat bPlus δPlus 0)⁻¹) ^ m *ᵥ
      chiSeq (vReduceII 0 u) 0‖ ^ 2) :=
    (hl2.comp_injective Nat.cast_injective).congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [hitP m]
  have hl2M : Summable (fun m : ℕ ↦ ‖(qMat bMinus δMinus 0) ^ m *ᵥ
      chiSeq (vReduceII 0 u) (-2)‖ ^ 2) :=
    (hl2.comp_injective (fun a b h ↦ by dsimp at h; omega :
      Function.Injective fun m : ℕ ↦ -2 - (m : ℤ))).congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [hitM m]
  exact ⟨hsymm, hl2P, hl2M, hitP, hitM, hm1, hm2⟩

private lemma kerIISubA_fixed_eq_zero_of_anchors {bPlus δPlus bMinus δMinus c : ℝ}
    {u : EdgeState} (hu : u ∈ kerIISubA bPlus δPlus bMinus δMinus c 0)
    (hfix : typeIITimeRev 0 u = u)
    (hitP : ∀ m : ℕ, chiSeq (vReduceII 0 u) (m : ℤ) =
      ((qMat bPlus δPlus 0)⁻¹) ^ m *ᵥ chiSeq (vReduceII 0 u) 0)
    (hitM : ∀ m : ℕ, chiSeq (vReduceII 0 u) (-2 - (m : ℤ)) =
      (qMat bMinus δMinus 0) ^ m *ᵥ chiSeq (vReduceII 0 u) (-2))
    (hm1 : chiSeq (vReduceII 0 u) (-1) =
      qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ chiSeq (vReduceII 0 u) 0)
    (h0 : chiSeq (vReduceII 0 u) 0 = 0) (hm2 : chiSeq (vReduceII 0 u) (-2) = 0) : u = 0 := by
  have hχ : ∀ n : ℤ, chiSeq (vReduceII 0 u) n = 0 := fun n ↦ by
    by_cases hn : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn; rw [hitP m, h0, Matrix.mulVec_zero]
    · by_cases h1 : n = -1
      · subst h1; rw [hm1, h0, Matrix.mulVec_zero]
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -2 - n by omega)
        rw [show n = -2 - (m : ℤ) by omega, hitM m, hm2, Matrix.mulVec_zero]
  simpa using eq_smul_reconstructAII_of_chiSeq_eq (χ₀ := fun _ ↦ 0) (r := 0) hu hfix
    (by simp) (fun n ↦ by simp [hχ n])

/-- For $\delta_+ > 0, \delta_- < 0$, `kerIISubA` is $1$-dimensional and spanned by
`canonicalWAPosNeg`. -/
theorem kerIISubA_eq_span_pos_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    kerIISubA bPlus δPlus bMinus δMinus c 0 =
      Submodule.span ℂ {canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM}
        := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (canonicalWAPosNeg_mem_kerIISubA hbP hbeP hbM hbeM hc hδP hδM))
  intro w hw
  refine mem_span_of_fixed_eq_smul
    (fun u hu ↦ by simpa using typeIITimeRev_mem_kerIISubA bPlus δPlus bMinus δMinus c 0 hu)
    (fun u hu hfix ↦ ?_) hw
  obtain ⟨hsymm, hl2P, hl2M, hitP, hitM, hm1, hm2⟩ :=
    condAII_fixed_setup hbP hbeP hbM hbeM hc hu hfix
  set χ := chiSeq (vReduceII 0 u)
  obtain ⟨c1, c2, hχ0⟩ := (summable_qMat_inv_pow_mulVec_iff_pos hbP hbeP hδP (χ 0)).mp hl2P
  obtain ⟨c3, hχm2⟩ := (summable_qMat_pow_mulVec_iff_neg hbM hbeM hδM (χ (-2))).mp hl2M
  have hreal0 := (eigVecII_basis_expansion hbP hbeP hδP.ne' (χ 0)).2.2 (hsymm 0)
  obtain ⟨_, _, hc2_eq⟩ := (eigVecII_basis_expansion hbP hbeP hδP.ne' (χ 0)).2.1 c1 0 c2
    (by simpa using hχ0)
  have hc2_re : c2 = (c2.re : ℂ) := Complex.ext rfl (by simp [hc2_eq ▸ hreal0.2.2])
  have hrow2 := congrArg (fun v : Fin 3 → ℂ ↦ v 2) hm2
  rw [qMatAM2_mul_qMatAM1_zero hbP.ne' hbeP.ne' hbM.ne' hc.ne', hχ0, hχm2] at hrow2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec1II_one, eigVec1II_two, eigVec3II_zero,
    eigVec3II_one, eigVec3II_two, mul_zero, mul_one, add_zero] at hrow2
  have hfac : 2 * ((bPlus : ℂ) / (c : ℂ)) * c1 * (1 - (t1II bPlus δPlus : ℂ)) = 0 := by
    linear_combination -hrow2
  have ht1_ne : (1 - (t1II bPlus δPlus : ℂ)) ≠ 0 := by
    have := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.2.2.2.1.1
    exact_mod_cast (show (1 : ℝ) - t1II bPlus δPlus ≠ 0 by linarith)
  have hcoeff : 2 * ((bPlus : ℂ) / (c : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero (Complex.ofReal_ne_zero.mpr hbP.ne')
      (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hc1_0 : c1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right ht1_ne)).resolve_left hcoeff
  have hχ0' : χ 0 = (c2.re : ℂ) • eigVec3II := by
    rw [hχ0, hc1_0, zero_smul, zero_add]; exact congrArg (· • eigVec3II) hc2_re
  have hcan := condAII_iterates hbP hbeP hbM hbeM hc
    (condAII_canonicalChiPosNeg hbP hbeP hbM hbeM hc hδP hδM)
  refine ⟨c2.re, eq_smul_reconstructAII_of_chiSeq_eq hu hfix
    (summable_canonicalChiPosNeg hbP hbeP hbM hbeM hδP hδM) fun n ↦ ?_⟩
  change χ n = _
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hitP m, hχ0', Matrix.mulVec_smul, ← canonicalChiPosNeg_zero bPlus δPlus bMinus δMinus c,
      ← hcan.1 m]
  · by_cases h1 : n = -1
    · subst h1
      rw [hm1, hχ0', Matrix.mulVec_smul, ← canonicalChiPosNeg_zero bPlus δPlus bMinus δMinus c,
        ← hcan.2.2.1]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -2 - n by omega)
      rw [show n = -2 - (m : ℤ) by omega, hitM m, hm2, hχ0', Matrix.mulVec_smul,
        Matrix.mulVec_smul, ← canonicalChiPosNeg_zero bPlus δPlus bMinus δMinus c, ← hcan.2.2.2,
        ← hcan.2.1 m]

/-- For $\delta_+ > 0, \delta_- < 0$, `kerIISubB` is $1$-dimensional and spanned by
`canonicalWBPosNeg`. -/
theorem kerIISubB_eq_span_pos_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    kerIISubB bPlus δPlus bMinus δMinus c 0 =
      Submodule.span ℂ {canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM}
        := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (canonicalWBPosNeg_mem_kerIISubB hbP hbeP hbM hbeM hc hδP hδM))
  intro w hw
  refine mem_span_of_fixed_eq_smul
    (fun u hu ↦ by simpa using typeIITimeRev_mem_kerIISubB bPlus δPlus bMinus δMinus c 0 hu)
    (fun u hu hfix ↦ ?_) hw
  obtain ⟨hsymm, hl2, hcond⟩ := mem_kerIISubB_fixed_to_condBII hbP.ne' hbeP.ne' hbM.ne' hbeM.ne'
    hc.ne' (k := 0) (by simpa using hu) hfix
  set ξ := xiSeq (vReduceII 0 u)
  obtain ⟨hitP, hitM, _⟩ := condBII_iterates hbM hbeM (by simpa using hcond)
  have hl2P : Summable (fun m : ℕ ↦ ‖(qMat bPlus δPlus 0) ^ m *ᵥ ξ 1‖ ^ 2) :=
    (hl2.comp_injective (fun a b h ↦ by dsimp at h; omega :
      Function.Injective fun m : ℕ ↦ 1 + (m : ℤ))).congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [hitP m]
  obtain ⟨c4, hξ1⟩ := (summable_qMat_pow_mulVec_iff_pos hbP hbeP hδP (ξ 1)).mp hl2P
  have hreal1 := (eigVecII_basis_expansion hbP hbeP hδP.ne' (ξ 1)).2.2 (hsymm 1)
  obtain ⟨_, hc4_eq, _⟩ := (eigVecII_basis_expansion hbP hbeP hδP.ne' (ξ 1)).2.1 0 c4 0
    (by simpa using hξ1)
  have hc4_re : c4 = (c4.re : ℂ) := Complex.ext rfl (by simp [hc4_eq ▸ hreal1.2.1])
  have hξ1' : ξ 1 = (c4.re : ℂ) • eigVec2II bPlus δPlus := by
    rw [hξ1]; exact congrArg (· • eigVec2II bPlus δPlus) hc4_re
  have hdet0 : IsUnit (qMatB0 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatB0 hbP.ne' hbeP.ne' hbM.ne' hc.ne' (k := 0) (by norm_num)
  have hdetm1 : IsUnit (qMatBM1 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatBM1 hbP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0) (by norm_num)
  have hcan := condBII_canonicalXiPosNeg hbP hbeP hbM hbeM hc hδP hδM
  have hcan_it := condBII_iterates hbM hbeM hcan
  rw [condBII_iff] at hcond hcan
  have hξ0 : ξ 0 = (c4.re : ℂ) • canonicalXiPosNeg bPlus δPlus bMinus δMinus c 0 := by
    have h1 := hcond.2.1; have h2 := hcan.2.1
    rw [Complex.ofReal_zero] at h1
    rw [hξ1', ← canonicalXiPosNeg_one bPlus δPlus bMinus δMinus c, h2, ← Matrix.mulVec_smul] at h1
    have := congrArg ((qMatB0 bPlus δPlus bMinus δMinus c 0)⁻¹ *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0] using this.symm
  have hξm1 : ξ (-1) = (c4.re : ℂ) • canonicalXiPosNeg bPlus δPlus bMinus δMinus c (-1) := by
    have h1 := hcond.2.2.1; have h2 := hcan.2.2.1
    rw [Complex.ofReal_zero] at h1
    rw [hξ0, h2, ← Matrix.mulVec_smul] at h1
    have := congrArg ((qMatBM1 bPlus δPlus bMinus δMinus c 0)⁻¹ *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetm1] using this.symm
  refine ⟨c4.re, eq_smul_reconstructBII_of_xiSeq_eq hu hfix
    (summable_canonicalXiPosNeg hbP hbeP hbM hbeM hδP hδM) fun n ↦ ?_⟩
  change ξ n = _
  by_cases hn : 1 ≤ n
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 by omega)
    rw [show n = 1 + (m : ℤ) by omega, hitP m, hξ1', Matrix.mulVec_smul,
      ← canonicalXiPosNeg_one bPlus δPlus bMinus δMinus c, ← hcan_it.1 m]
  · by_cases h0 : n = 0
    · subst h0; exact hξ0
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - n by omega)
      rw [show n = -1 - (m : ℤ) by omega, hitM m, hξm1, Matrix.mulVec_smul, ← hcan_it.2.1 m]

/-- Explicit $2$-dimensional span characterization of $\ker \widehat{H}_{\mathrm{II}}(0)$ for
$\delta_+ > 0, \delta_- < 0$. -/
theorem ker_hamII_zero_eq_span_pos_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : δMinus < 0) :
    LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap =
      Submodule.span ℂ
        {canonicalWAPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM,
         canonicalWBPosNeg bPlus δPlus bMinus δMinus c hbP hbeP hbM hbeM hδP hδM} := by
  rw [ker_hamII_eq_sup, kerIISubA_eq_span_pos_neg hbP hbeP hbM hbeM hc hδP hδM,
    kerIISubB_eq_span_pos_neg hbP hbeP hbM hbeM hc hδP hδM, ← Submodule.span_union,
    Set.singleton_union]

private lemma finrank_sup_span_eq_two {A B : Submodule ℂ EdgeState} {u v : EdgeState}
    (hdisj : Disjoint A B) (hA : A = Submodule.span ℂ {u}) (hB : B = Submodule.span ℂ {v})
    (hu : u ≠ 0) (hv : v ≠ 0) : Module.finrank ℂ (A ⊔ B : Submodule ℂ EdgeState) = 2 := by
  have : FiniteDimensional ℂ A := by rw [hA]; exact FiniteDimensional.span_of_finite _ (by simp)
  have : FiniteDimensional ℂ B := by rw [hB]; exact FiniteDimensional.span_of_finite _ (by simp)
  have hfinA : Module.finrank ℂ A = 1 := by rw [hA]; exact finrank_span_singleton hu
  have hfinB : Module.finrank ℂ B = 1 := by rw [hB]; exact finrank_span_singleton hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hfinA, hfinB] at hsum
  exact hsum

/-- For $\delta_+ < 0, \delta_- > 0$, `kerIISubA` is $1$-dimensional and spanned by
`unitaryFlipII (canonicalWBPosNeg ...)`. -/
theorem kerIISubA_eq_span_neg_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : δPlus < 0) (hδM : 0 < δMinus) :
    kerIISubA bPlus δPlus bMinus δMinus c 0 =
      Submodule.span ℂ
        {unitaryFlipII (canonicalWBPosNeg bMinus δMinus bPlus δPlus c hbM hbeM hbP hbeP hδM hδP)}
          := by
  ext w
  rw [← unitaryFlipII_involutive w, unitaryFlipII_mem_kerIISubA_iff, neg_zero,
    kerIISubB_eq_span_pos_neg hbM hbeM hbP hbeP hc hδM hδP, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [← map_smul, ha, unitaryFlipII_involutive]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, unitaryFlipII.injective ?_⟩
    rw [map_smul, ha, unitaryFlipII_involutive]

/-- For $\delta_+ < 0, \delta_- > 0$, `kerIISubB` is $1$-dimensional and spanned by
`unitaryFlipII (canonicalWAPosNeg ...)`. -/
theorem kerIISubB_eq_span_neg_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : δPlus < 0) (hδM : 0 < δMinus) :
    kerIISubB bPlus δPlus bMinus δMinus c 0 =
      Submodule.span ℂ
        {unitaryFlipII (canonicalWAPosNeg bMinus δMinus bPlus δPlus c hbM hbeM hbP hbeP hδM hδP)}
          := by
  ext w
  rw [← unitaryFlipII_involutive w, unitaryFlipII_mem_kerIISubB_iff, neg_zero,
    kerIISubA_eq_span_pos_neg hbM hbeM hbP hbeP hc hδM hδP, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [← map_smul, ha, unitaryFlipII_involutive]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, unitaryFlipII.injective ?_⟩
    rw [map_smul, ha, unitaryFlipII_involutive]

/-- **Theorem `thm:ZeroEigenvalueExistenceII`, Part (i):** when $\delta_+ \delta_- < 0$,
$\widehat{H}_{\mathrm{II}}(0)$ admits a two-fold isolated zero eigenvalue. -/
theorem thm_ZeroEigenvalueExistenceII_part1 {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hprod : δPlus * δMinus < 0) :
    Module.finrank ℂ (LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2 ∧
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamII bPlus δPlus bMinus δMinus c 0) = {0} := by
  have hδP_ne : δPlus ≠ 0 := left_ne_zero_of_mul hprod.ne
  have hδM_ne : δMinus ≠ 0 := right_ne_zero_of_mul hprod.ne
  have hfin : Module.finrank ℂ
      (LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2 := by
    rw [ker_hamII_eq_sup]
    rcases lt_or_gt_of_ne hδP_ne with hδP | hδP
    · have hδM : 0 < δMinus := by nlinarith
      exact finrank_sup_span_eq_two (disjoint_kerIISubA_kerIISubB _ _ _ _ _ _)
        (kerIISubA_eq_span_neg_pos hbP hbeP hbM hbeM hc hδP hδM)
        (kerIISubB_eq_span_neg_pos hbP hbeP hbM hbeM hc hδP hδM)
        (fun h ↦ canonicalWBPosNeg_ne_zero hbM hbeM hbP hbeP hδM hδP
          (unitaryFlipII.injective (by simpa using h)))
        (fun h ↦ canonicalWAPosNeg_ne_zero hbM hbeM hbP hbeP hδM hδP
          (unitaryFlipII.injective (by simpa using h)))
    · have hδM : δMinus < 0 := by nlinarith
      exact finrank_sup_span_eq_two (disjoint_kerIISubA_kerIISubB _ _ _ _ _ _)
        (kerIISubA_eq_span_pos_neg hbP hbeP hbM hbeM hc hδP hδM)
        (kerIISubB_eq_span_pos_neg hbP hbeP hbM hbeM hc hδP hδM)
        (canonicalWAPosNeg_ne_zero hbP hbeP hbM hbeM hδP hδM)
        (canonicalWBPosNeg_ne_zero hbP hbeP hbM hbeM hδP hδM)
  have hne : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfin; norm_num at hfin
  exact ⟨hfin, exists_pos_ball_inter_spectrum_eq_zero_hamII_zero bPlus δPlus bMinus δMinus c
    hbP.le hbeP.le hbM.le hbeM.le hδP_ne hδM_ne hne⟩

/-! ### 4. Zero not in $\sigma(\widehat{H}_{\mathrm{II}}(0))$ when $\delta_+ \delta_- > 0$ -/

private lemma kerIISubA_eq_bot_neg_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : δPlus < 0) (hδM : δMinus < 0) :
    kerIISubA bPlus δPlus bMinus δMinus c 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw; by_contra hne
  obtain ⟨u, hu, hune, hfix, _⟩ :=
    (exists_fixed_typeIITimeRev_of_mem_kerII bPlus δPlus bMinus δMinus c 0).1 w (by simpa using hw)
      hne
  obtain ⟨hsymm, hl2P, hl2M, hitP, hitM, hm1, hm2⟩ :=
    condAII_fixed_setup hbP hbeP hbM hbeM hc (by simpa using hu) hfix
  set χ := chiSeq (vReduceII 0 u)
  obtain ⟨c1, c2, hχ0⟩ := (summable_qMat_inv_pow_mulVec_iff_neg hbP hbeP hδP (χ 0)).mp hl2P
  obtain ⟨c3, hχm2⟩ := (summable_qMat_pow_mulVec_iff_neg hbM hbeM hδM (χ (-2))).mp hl2M
  have hreal0 := (eigVecII_basis_expansion hbP hbeP hδP.ne (χ 0)).2.2 (hsymm 0)
  obtain ⟨hc1_eq, hc2_eq, _⟩ := (eigVecII_basis_expansion hbP hbeP hδP.ne (χ 0)).2.1 c1 c2 0
    (by simpa using hχ0)
  have hreal2 := (eigVecII_basis_expansion hbM hbeM hδM.ne (χ (-2))).2.2 (hsymm (-2))
  obtain ⟨_, _, hc3_eq⟩ := (eigVecII_basis_expansion hbM hbeM hδM.ne (χ (-2))).2.1 0 0 c3
    (by simpa using hχm2)
  have hc1_r : c1 = (c1.re : ℂ) := Complex.ext rfl (by simp [hc1_eq ▸ hreal0.1])
  have hc2_r : c2 = (c2.re : ℂ) := Complex.ext rfl (by simp [hc2_eq ▸ hreal0.2.1])
  have hc3_r : c3 = (c3.re : ℂ) := Complex.ext rfl (by simp [hc3_eq ▸ hreal2.2.2])
  have hrow0 := congrArg (fun v : Fin 3 → ℂ ↦ v 0) hm2
  rw [qMatAM2_mul_qMatAM1_zero hbP.ne' hbeP.ne' hbM.ne' hc.ne', hχ0, hχm2,
    hc1_r, hc2_r, hc3_r] at hrow0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec1II_one, eigVec1II_two, eigVec2II_zero,
    eigVec2II_one, eigVec2II_two, eigVec3II_zero, mul_one] at hrow0
  set R : ℝ := (c * mu3II bMinus δMinus / bMinus +
      mu3II bMinus δMinus * bPlus / (c * mu3II bPlus δPlus)) *
      (c1.re * t1II bPlus δPlus + c2.re * t2II bPlus δPlus) +
      mu3II bMinus δMinus * bPlus / (c * mu3II bPlus δPlus) *
      (c1.re * t1II bPlus δPlus + c2.re * t2II bPlus δPlus) +
      -c * mu3II bMinus δMinus / bMinus * (c1.re + c2.re)
  have hR_eq : ((c : ℂ) * (mu3II bMinus δMinus : ℂ) / (bMinus : ℂ) +
      (mu3II bMinus δMinus : ℂ) * (bPlus : ℂ) / ((c : ℂ) * (mu3II bPlus δPlus : ℂ))) *
      ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * (t2II bPlus δPlus : ℂ)) +
      (mu3II bMinus δMinus : ℂ) * (bPlus : ℂ) / ((c : ℂ) * (mu3II bPlus δPlus : ℂ)) *
      ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * (t2II bPlus δPlus : ℂ)) +
      -(c : ℂ) * (mu3II bMinus δMinus : ℂ) / (bMinus : ℂ) * ((c1.re : ℂ) + (c2.re : ℂ)) =
      (R : ℂ) := by simp only [R]; push_cast; rfl
  rw [hR_eq] at hrow0
  have hc3_0 : c3.re = 0 := by
    have him := congrArg Complex.im hrow0
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
  have hχm2_0 : χ (-2) = 0 := by rw [hχm2, hc3_r, hc3_0]; simp
  have hdet1 : IsUnit (qMatAM1 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM1 hbeP.ne' hbP.ne' hbM.ne' hc.ne' (k := 0) (by norm_num)
  have hdet2 : IsUnit (qMatAM2 bPlus δPlus bMinus δMinus c 0).det := by
    simpa using isUnit_det_qMatAM2 hbP.ne' hbM.ne' hbeM.ne' hc.ne' (k := 0) (by norm_num)
  have hχ0_0 : χ 0 = 0 := by
    have h1 : qMatAM2 bPlus δPlus bMinus δMinus c 0 *ᵥ
        (qMatAM1 bPlus δPlus bMinus δMinus c 0 *ᵥ χ 0) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hm2, hχm2_0]
    have h2 := congrArg ((qMatAM2 bPlus δPlus bMinus δMinus c 0)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    have h3 := congrArg ((qMatAM1 bPlus δPlus bMinus δMinus c 0)⁻¹ *ᵥ ·) h2
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
  exact hune (kerIISubA_fixed_eq_zero_of_anchors (by simpa using hu) hfix hitP hitM hm1 hχ0_0
    hχm2_0)

private lemma kerIISubA_eq_bot_pos_pos {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hδP : 0 < δPlus) (hδM : 0 < δMinus) :
    kerIISubA bPlus δPlus bMinus δMinus c 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw; by_contra hne
  obtain ⟨u, hu, hune, hfix, _⟩ :=
    (exists_fixed_typeIITimeRev_of_mem_kerII bPlus δPlus bMinus δMinus c 0).1 w (by simpa using hw)
      hne
  obtain ⟨hsymm, hl2P, hl2M, hitP, hitM, hm1, hm2⟩ :=
    condAII_fixed_setup hbP hbeP hbM hbeM hc (by simpa using hu) hfix
  set χ := chiSeq (vReduceII 0 u)
  obtain ⟨c1, c2, hχ0⟩ := (summable_qMat_inv_pow_mulVec_iff_pos hbP hbeP hδP (χ 0)).mp hl2P
  obtain ⟨c3, hχm2⟩ := (summable_qMat_pow_mulVec_iff_pos hbM hbeM hδM (χ (-2))).mp hl2M
  have hreal0 := (eigVecII_basis_expansion hbP hbeP hδP.ne' (χ 0)).2.2 (hsymm 0)
  obtain ⟨hc1_eq, _, hc2_eq⟩ := (eigVecII_basis_expansion hbP hbeP hδP.ne' (χ 0)).2.1 c1 0 c2
    (by simpa using hχ0)
  have hreal2 := (eigVecII_basis_expansion hbM hbeM hδM.ne' (χ (-2))).2.2 (hsymm (-2))
  obtain ⟨_, hc3_eq, _⟩ := (eigVecII_basis_expansion hbM hbeM hδM.ne' (χ (-2))).2.1 0 c3 0
    (by simpa using hχm2)
  have hc1_r : c1 = (c1.re : ℂ) := Complex.ext rfl (by simp [hc1_eq ▸ hreal0.1])
  have hc2_r : c2 = (c2.re : ℂ) := Complex.ext rfl (by simp [hc2_eq ▸ hreal0.2.2])
  have hc3_r : c3 = (c3.re : ℂ) := Complex.ext rfl (by simp [hc3_eq ▸ hreal2.2.1])
  have hrow0 := congrArg (fun v : Fin 3 → ℂ ↦ v 0) hm2
  have hrow2 := congrArg (fun v : Fin 3 → ℂ ↦ v 2) hm2
  rw [qMatAM2_mul_qMatAM1_zero hbP.ne' hbeP.ne' hbM.ne' hc.ne', hχ0, hχm2,
    hc1_r, hc2_r, hc3_r] at hrow0 hrow2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, eigVec1II_zero, eigVec1II_one, eigVec1II_two, eigVec2II_zero,
    eigVec2II_two, eigVec3II_zero, eigVec3II_one, eigVec3II_two, mul_one, mul_zero,
    add_zero] at hrow0 hrow2
  set A0 : ℝ := (c * mu3II bMinus δMinus / bMinus * (t1II bPlus δPlus - 1) +
    2 * mu3II bMinus δMinus * bPlus / (c * mu3II bPlus δPlus) * t1II bPlus δPlus) * c1.re
  set B0 : ℝ := c * mu3II bMinus δMinus / bMinus * c2.re
  have hsim0 : ((c : ℂ) * (mu3II bMinus δMinus : ℂ) / (bMinus : ℂ) +
      (mu3II bMinus δMinus : ℂ) * (bPlus : ℂ) / ((c : ℂ) * (mu3II bPlus δPlus : ℂ))) *
      ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * Complex.I) +
      (mu3II bMinus δMinus : ℂ) * (bPlus : ℂ) / ((c : ℂ) * (mu3II bPlus δPlus : ℂ)) *
      ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * -Complex.I) +
      -(c : ℂ) * (mu3II bMinus δMinus : ℂ) / (bMinus : ℂ) * (c1.re : ℂ) =
      (A0 : ℂ) + (B0 : ℂ) * Complex.I := by simp only [A0, B0]; push_cast; ring
  rw [hsim0] at hrow0
  have hc2_0 : c2.re = 0 := by
    have him := congrArg Complex.im hrow0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_left
      (div_ne_zero (mul_ne_zero hc.ne' (mu3II_pos hbM hbeM).ne') hbM.ne')
  have hrow0_re : c3.re * t2II bMinus δMinus = A0 := by
    have hre := congrArg Complex.re hrow0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
    exact hre
  have hrow2_re : c3.re = 2 * (bPlus / c) * (1 - t1II bPlus δPlus) * c1.re := by
    have hsim2 : -(bPlus : ℂ) / (c : ℂ) *
        ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * Complex.I) +
        -(bPlus : ℂ) / (c : ℂ) *
        ((c1.re : ℂ) * (t1II bPlus δPlus : ℂ) + (c2.re : ℂ) * -Complex.I) +
        2 * (bPlus : ℂ) / (c : ℂ) * (c1.re : ℂ) =
        ((2 * (bPlus / c) * (1 - t1II bPlus δPlus) * c1.re : ℝ) : ℂ) := by push_cast; ring
    rw [hsim2] at hrow2; exact_mod_cast hrow2
  have ht1P : t1II bPlus δPlus < -1 := (lem_PropMatEigII hbP hbeP hδP.ne').2.2.2.2.2.2.1.2.1 hδP
  have ht2M : 0 < t2II bMinus δMinus :=
    (lem_PropMatEigII hbM hbeM hδM.ne').2.2.2.2.2.2.1.2.2.1.1
  have h3P := mu3II_pos hbP hbeP; have h3M := mu3II_pos hbM hbeM
  have hc1_0 : c1.re = 0 := by
    by_contra hc1_ne
    have hA_neg : c * mu3II bMinus δMinus / bMinus * (t1II bPlus δPlus - 1) +
        2 * mu3II bMinus δMinus * bPlus / (c * mu3II bPlus δPlus) * t1II bPlus δPlus < 0 := by
      linarith [mul_neg_of_pos_of_neg (show 0 < c * mu3II bMinus δMinus / bMinus by positivity)
          (show t1II bPlus δPlus - 1 < 0 by linarith),
        mul_neg_of_pos_of_neg (show 0 < 2 * mu3II bMinus δMinus * bPlus / (c * mu3II bPlus δPlus)
          by positivity) (show t1II bPlus δPlus < 0 by linarith)]
    have hB_pos : 0 < 2 * (bPlus / c) * (1 - t1II bPlus δPlus) * t2II bMinus δMinus := by
      have : 0 < 1 - t1II bPlus δPlus := by linarith
      positivity
    rw [hrow2_re] at hrow0_re
    rcases lt_or_gt_of_ne hc1_ne with hlt | hgt <;> nlinarith
  have hχ0_0 : χ 0 = 0 := by rw [hχ0, hc1_r, hc2_r, hc1_0, hc2_0]; simp
  have hχm2_0 : χ (-2) = 0 := by rw [hχm2, hc3_r, hrow2_re, hc1_0]; simp
  exact hune (kerIISubA_fixed_eq_zero_of_anchors (by simpa using hu) hfix hitP hitM hm1 hχ0_0
    hχm2_0)

/-- **Theorem `thm:ZeroEigenvalueExistenceII`, Part (ii):** when $\delta_+ \delta_- > 0$, zero
does not belong to the spectrum of $\widehat{H}_{\mathrm{II}}(0)$ (equivalently,
$\widehat{H}_{\mathrm{II}}(0)$ is invertible and has trivial kernel). -/
theorem thm_ZeroEigenvalueExistenceII_part2 {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbeP : 0 < bPlus + δPlus) (hbM : 0 < bMinus) (hbeM : 0 < bMinus + δMinus)
    (hc : 0 < c) (hprod : 0 < δPlus * δMinus) :
    (0 : ℂ) ∉ spectrum ℂ (hamII bPlus δPlus bMinus δMinus c 0) ∧
    IsUnit (hamII bPlus δPlus bMinus δMinus c 0) ∧
    LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap = ⊥ := by
  have hδP_ne : δPlus ≠ 0 := left_ne_zero_of_mul hprod.ne'
  have hδM_ne : δMinus ≠ 0 := right_ne_zero_of_mul hprod.ne'
  have hkerA : kerIISubA bPlus δPlus bMinus δMinus c 0 = ⊥ ∧
      kerIISubA bMinus δMinus bPlus δPlus c 0 = ⊥ := by
    rcases lt_or_gt_of_ne hδP_ne with hδP | hδP
    · have hδM : δMinus < 0 := by nlinarith
      exact ⟨kerIISubA_eq_bot_neg_neg hbP hbeP hbM hbeM hc hδP hδM,
        kerIISubA_eq_bot_neg_neg hbM hbeM hbP hbeP hc hδM hδP⟩
    · have hδM : 0 < δMinus := by nlinarith
      exact ⟨kerIISubA_eq_bot_pos_pos hbP hbeP hbM hbeM hc hδP hδM,
        kerIISubA_eq_bot_pos_pos hbM hbeM hbP hbeP hc hδM hδP⟩
  have hkerB : kerIISubB bPlus δPlus bMinus δMinus c 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hmem : unitaryFlipII w ∈ kerIISubA bMinus δMinus bPlus δPlus c 0 :=
      (unitaryFlipII_mem_kerIISubA_iff bMinus δMinus bPlus δPlus c 0 w).mpr (by rwa [neg_zero])
    rw [hkerA.2, Submodule.mem_bot] at hmem
    exact unitaryFlipII.injective (by simpa using hmem)
  have hker : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap = ⊥ := by
    rw [ker_hamII_eq_sup, hkerA.1, hkerB, bot_sup_eq]
  have hunit : IsUnit (hamII bPlus δPlus bMinus δMinus c 0) :=
    isUnit_hamII_zero_of_ker_eq_bot bPlus δPlus bMinus δMinus c
      hbP.le hbeP.le hbM.le hbeM.le hδP_ne hδM_ne hker
  exact ⟨(spectrum.zero_notMem_iff ℂ).mpr hunit, hunit, hker⟩

end Papers.arxiv_2504_09565

end
