module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_22375.BoucheronComparison
public import «Papers».arxiv_2509_22375.VariationalSymmetry

/-!
# Improved Tail Coefficients and Parameter-Regime Analysis

This module formalizes the improved upper- and lower-tail concentration coefficients
$\delta(a, M)_+$ and $\delta(a, M)_-$, the positive root $\lambda^*$ of the sub-Gamma denominator
polynomial $D_{a - 1/3}(\lambda)$, the Condition 1 and Condition 2 parameter-regime verifications,
and the Remark 2 and Remark 6 threshold formulas from Sections 3 and 4.3–4.4 of Crowley and
Esnaola (`arXiv:2509.22375`):

1. **Improved tail coefficients (`deltaPlus`, `deltaMinus`)**: piecewise definitions of
   $\delta(a, M)_+$ and $\delta(a, M)_-$ from equation (`eq:deltas`), together with nonnegativity,
   domination by $a$, and branch-characterization lemmas.
2. **Positive root of $D_{a - 1/3}$ (`lamStarPos`)**: exact root
   $\lambda^* = \frac{2 + 2\sqrt{3a}}{M(a - 1/3)}$, its strict domination of $2 / (M(a - 1/3))$,
   and strict positivity of $D_{a - 1/3}(\lambda)$ on $[0, \lambda^*)$.
3. **Condition 1 and Condition 2 parameter regimes**: verification of
   $M \gamma \lambda \neq 2$, $D_\gamma(\lambda) > 0$, $\psi(-\lambda M) \leq \rho_\gamma(\lambda)$,
   and optimizer containment for $\gamma \in \{0, a - 1/3\}$ in the upper tail and $\gamma = 0$ in
   the lower tail.
4. **Remark 2 and Remark 6 threshold formulas (`tDeltaUpper`, `tNumericalUpper`)**: explicit
   deviation thresholds for $0 < M \leq 1/2$ and for numerical interval solutions
   $I = (0, \tilde{\lambda})$.

## Main declarations

* `Papers.«arxiv-2509.22375».deltaPlus`, `deltaPlus_def`, `deltaPlus_apply`, `deltaPlus_nonneg`,
  `deltaPlus_le`, `deltaPlus_eq_zero_of_le_third`, `deltaPlus_eq_sub_third_of_le_one`,
  `deltaPlus_eq_sub_third_of_one_lt`, `deltaPlus_eq_self_of_not_sub_third`: improved upper-tail
  coefficient $\delta(a, M)_+$ and its regime characterizations.
* `Papers.«arxiv-2509.22375».deltaMinus`, `deltaMinus_def`, `deltaMinus_apply`,
  `deltaMinus_nonneg`, `deltaMinus_le`, `deltaMinus_eq_zero_of_third_le`,
  `deltaMinus_eq_self_of_lt_third`: improved lower-tail coefficient $\delta(a, M)_-$ and its
  regime characterizations.
* `Papers.«arxiv-2509.22375».lamStarPos`, `lamStarPos_def`, `lamStarPos_apply`, `lamStarPos_pos`,
  `two_div_lt_lamStarPos`, `denomParam_sub_third_pos_of_mem_Ico`: positive root of
  $D_{a - 1/3}(\lambda)$ and positivity on $[0, \lambda^*)$.
* `Papers.«arxiv-2509.22375».cond1_deltaPlus_zero`, `cond1_deltaPlus_sub_third`,
  `cond1_deltaPlus_self`, `cond2_deltaPlus_sub_third`, `cond1_deltaMinus_zero`,
  `cond2_deltaMinus_zero`: Condition 1 and Condition 2 verifications.
* `Papers.«arxiv-2509.22375».tDeltaUpper`, `tDeltaUpper_def`, `tDeltaUpper_apply`,
  `tDeltaUpper_nonneg`, `cond2_of_le_tDeltaUpper`: Remark 2 threshold formula and Condition 2 bound.
* `Papers.«arxiv-2509.22375».tNumericalUpper`, `tNumericalUpper_def`, `tNumericalUpper_apply`,
  `lamStarUpper_lt_of_le_tNumericalUpper`, `lamStarUpper_lt_of_nonpos`: Remark 6 threshold formula
  and optimizer bound.

## Source correspondence

* `Draft.tex`:
  - Section 3, Theorem 4 (`\label{theorem:M_improved}`, eq. `\label{eq:deltas}`, lines 148–160):
    `deltaPlus`, `deltaMinus`.
  - Section 3, Remark 2 (`\label{remark:t_delta}`, lines 174–180) and Section 4.4 proof (lines
    579–581): `tDeltaUpper`, `tDeltaUpper_nonneg`, `cond2_of_le_tDeltaUpper`.
  - Section 4.3 (`Examination of satisfaction of Condition 1`, lines 469–546): `lamStarPos`,
    `denomParam_sub_third_pos_of_mem_Ico`, `cond1_deltaPlus_zero`, `cond1_deltaPlus_sub_third`,
    `cond1_deltaMinus_zero`.
  - Section 4.4 (`Examination of satisfaction of Condition 2`, lines 547–578):
    `cond2_deltaPlus_sub_third`, `cond2_deltaMinus_zero`.
  - Section 4.4, Remark 6 (`\label{remark:improvement_upper_tail}`, lines 583–601):
    `tNumericalUpper`, `lamStarUpper_lt_of_le_tNumericalUpper`, `lamStarUpper_lt_of_nonpos`.
-/

public section

namespace Papers.arxiv_2509_22375

open Set

/-! ### 1. Improved Tail Coefficients `deltaPlus` and `deltaMinus` -/

section ImprovedCoefficients

/-- Improved upper-tail coefficient $\delta(a, M)_+$ from equation (`eq:deltas`) of Crowley and
Esnaola. -/
@[expose] noncomputable def deltaPlus (a M : ℝ) : ℝ :=
  if a ≤ 1 / 3 then 0
  else if 1 / 2 < M ∧ M ≤ 1 then a - 1 / 3
  else if 1 < M ∧ a < M / (3 * (M - 1)) then a - 1 / 3
  else a

/-- Definitional unfolding of `deltaPlus`. -/
theorem deltaPlus_def :
    deltaPlus = fun a M ↦
      if a ≤ 1 / 3 then 0
      else if 1 / 2 < M ∧ M ≤ 1 then a - 1 / 3
      else if 1 < M ∧ a < M / (3 * (M - 1)) then a - 1 / 3
      else a :=
  rfl

/-- Pointwise evaluation of `deltaPlus`. -/
@[simp, grind =]
theorem deltaPlus_apply (a M : ℝ) :
    deltaPlus a M =
      if a ≤ 1 / 3 then 0
      else if 1 / 2 < M ∧ M ≤ 1 then a - 1 / 3
      else if 1 < M ∧ a < M / (3 * (M - 1)) then a - 1 / 3
      else a :=
  rfl

/-- Nonnegativity of `deltaPlus a M` for all real `a` and `M`. -/
theorem deltaPlus_nonneg (a M : ℝ) : 0 ≤ deltaPlus a M := by
  simp only [deltaPlus_apply]
  split_ifs <;> linarith

/-- Upper bound `deltaPlus a M ≤ a` whenever `0 ≤ a`. -/
theorem deltaPlus_le {a : ℝ} (ha : 0 ≤ a) (M : ℝ) : deltaPlus a M ≤ a := by
  simp only [deltaPlus_apply]
  split_ifs <;> linarith

/-- Regime `a ≤ 1 / 3`: `deltaPlus a M = 0`. -/
theorem deltaPlus_eq_zero_of_le_third {a : ℝ} (ha : a ≤ 1 / 3) (M : ℝ) :
    deltaPlus a M = 0 := by
  rw [deltaPlus_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- Regime `1 / 3 < a` and `1 / 2 < M ≤ 1`: `deltaPlus a M = a - 1 / 3`. -/
theorem deltaPlus_eq_sub_third_of_le_one {a M : ℝ}
    (ha : 1 / 3 < a) (hM1 : 1 / 2 < M) (hM2 : M ≤ 1) :
    deltaPlus a M = a - 1 / 3 := by
  rw [deltaPlus_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hM1, hM2⟩ h]

/-- Regime `1 < M` and `1 / 3 < a < M / (3 * (M - 1))`: `deltaPlus a M = a - 1 / 3`. -/
theorem deltaPlus_eq_sub_third_of_one_lt {a M : ℝ}
    (ha1 : 1 / 3 < a) (hM : 1 < M) (ha2 : a < M / (3 * (M - 1))) :
    deltaPlus a M = a - 1 / 3 := by
  rw [deltaPlus_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha1),
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hM),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hM, ha2⟩ h]

/-- Complementary regime where `deltaPlus a M = a`. -/
theorem deltaPlus_eq_self_of_not_sub_third {a M : ℝ}
    (ha : 1 / 3 < a) (h1 : ¬ (1 / 2 < M ∧ M ≤ 1)) (h2 : ¬ (1 < M ∧ a < M / (3 * (M - 1)))) :
    deltaPlus a M = a := by
  rw [deltaPlus_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha),
    ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]

/-- Improved lower-tail coefficient $\delta(a, M)_-$ from equation (`eq:deltas`) of Crowley and
Esnaola. -/
@[expose] noncomputable def deltaMinus (a _M : ℝ) : ℝ :=
  if 1 / 3 ≤ a then 0 else a

/-- Definitional unfolding of `deltaMinus`. -/
theorem deltaMinus_def :
    deltaMinus = fun a _M ↦ if 1 / 3 ≤ a then 0 else a :=
  rfl

/-- Pointwise evaluation of `deltaMinus`. -/
@[simp, grind =]
theorem deltaMinus_apply (a M : ℝ) :
    deltaMinus a M = if 1 / 3 ≤ a then 0 else a :=
  rfl

/-- Nonnegativity of `deltaMinus a M` whenever `0 ≤ a`. -/
theorem deltaMinus_nonneg {a : ℝ} (ha : 0 ≤ a) (M : ℝ) : 0 ≤ deltaMinus a M := by
  rw [deltaMinus_apply]
  split_ifs <;> linarith

/-- Upper bound `deltaMinus a M ≤ a` for all real `a` and `M`. -/
theorem deltaMinus_le (a M : ℝ) : deltaMinus a M ≤ a := by
  rw [deltaMinus_apply]
  split_ifs <;> linarith

/-- Regime `1 / 3 ≤ a`: `deltaMinus a M = 0`. -/
theorem deltaMinus_eq_zero_of_third_le {a : ℝ} (ha : 1 / 3 ≤ a) (M : ℝ) :
    deltaMinus a M = 0 := by
  rw [deltaMinus_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- Regime `a < 1 / 3`: `deltaMinus a M = a`. -/
theorem deltaMinus_eq_self_of_lt_third {a : ℝ} (ha : a < 1 / 3) (M : ℝ) :
    deltaMinus a M = a := by
  rw [deltaMinus_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha)]

end ImprovedCoefficients

/-! ### 2. Positive Root of $D_{a - 1/3}$ and Positivity on $[0, \lambda^*)$ -/

section PositiveRoot

/-- Positive root $\lambda^* = \frac{2 + 2\sqrt{3a}}{M(a - 1/3)}$ of the quadratic denominator
polynomial $D_{a - 1/3}(\lambda)$. -/
@[expose] noncomputable def lamStarPos (M a : ℝ) : ℝ :=
  (2 + 2 * Real.sqrt (3 * a)) / (M * (a - 1 / 3))

/-- Definitional unfolding of `lamStarPos`. -/
theorem lamStarPos_def :
    lamStarPos = fun M a ↦ (2 + 2 * Real.sqrt (3 * a)) / (M * (a - 1 / 3)) :=
  rfl

/-- Pointwise evaluation of `lamStarPos`. -/
@[simp, grind =]
theorem lamStarPos_apply (M a : ℝ) :
    lamStarPos M a = (2 + 2 * Real.sqrt (3 * a)) / (M * (a - 1 / 3)) :=
  rfl

private lemma denomParam_sub_third_factor (M a lam : ℝ) (ha : 0 ≤ 3 * a) :
    3 * (a - 1 / 3) * denomParam M a (a - 1 / 3) lam =
      (2 + 2 * Real.sqrt (3 * a) - M * (a - 1 / 3) * lam) *
        (2 * Real.sqrt (3 * a) - 2 + M * (a - 1 / 3) * lam) := by
  have hsq : Real.sqrt (3 * a) ^ 2 = 3 * a := Real.sq_sqrt ha
  simp only [denomParam_apply]
  linear_combination -4 * hsq

/-- Strict positivity of `lamStarPos M a` for `0 < M` and `1 / 3 < a`. -/
theorem lamStarPos_pos {M a : ℝ} (hM : 0 < M) (ha : 1 / 3 < a) :
    0 < lamStarPos M a := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have hsqrt : 0 ≤ Real.sqrt (3 * a) := Real.sqrt_nonneg _
  rw [lamStarPos_apply]
  positivity

/-- Strict domination `2 / (M * (a - 1 / 3)) < lamStarPos M a` for `0 < M` and `1 / 3 < a`. -/
theorem two_div_lt_lamStarPos {M a : ℝ} (hM : 0 < M) (ha : 1 / 3 < a) :
    2 / (M * (a - 1 / 3)) < lamStarPos M a := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have h3a : 0 < 3 * a := by linarith
  have hsqrt : 0 < Real.sqrt (3 * a) := Real.sqrt_pos.mpr h3a
  rw [lamStarPos_apply]
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hM ha')

/-- Strict positivity of `denomParam M a (a - 1 / 3) lam` for `lam ∈ [0, lamStarPos M a)`. -/
theorem denomParam_sub_third_pos_of_mem_Ico {M a lam : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hlam : lam ∈ Ico 0 (lamStarPos M a)) :
    0 < denomParam M a (a - 1 / 3) lam := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have hMa : 0 < M * (a - 1 / 3) := mul_pos hM ha'
  have hsqrt : 1 < Real.sqrt (3 * a) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hlt : M * (a - 1 / 3) * lam < 2 + 2 * Real.sqrt (3 * a) := by
    have h1 := (lt_div_iff₀ hMa).mp hlam.2
    linarith
  have hf1 : 0 < 2 + 2 * Real.sqrt (3 * a) - M * (a - 1 / 3) * lam := by linarith
  have hf2 : 0 < 2 * Real.sqrt (3 * a) - 2 + M * (a - 1 / 3) * lam := by
    have hprod : 0 ≤ M * (a - 1 / 3) * lam := mul_nonneg hMa.le hlam.1
    linarith
  have hprod_pos :
      0 < 3 * (a - 1 / 3) * denomParam M a (a - 1 / 3) lam := by
    rw [denomParam_sub_third_factor M a lam (by linarith)]
    exact mul_pos hf1 hf2
  exact pos_of_mul_pos_right hprod_pos (by linarith)

end PositiveRoot

/-! ### 3. Condition 1 and Condition 2 Parameter-Regime Verifications -/

section Conditions

/-- Condition 1 for the upper tail with $\gamma = 0$ in the regime $0 \leq a \leq 1/3$. -/
theorem cond1_deltaPlus_zero {M a lam : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 3) (hM : 0 < M) (hlam : 0 ≤ lam) :
    M * 0 * lam ≠ 2 ∧ 0 < denomParam M a 0 lam ∧ psi (-lam * M) ≤ rhoParam M a 0 lam := by
  have hden : denomParam M a 0 lam = 4 * (1 + lam * M * a) := by
    simp only [denomParam_apply]; ring
  have hden_pos : 0 < denomParam M a 0 lam := by
    rw [hden]; positivity
  have hpsi : psi (-lam * M) ≤ (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) := by
    have h := psi_neg_le_sq_div_two_mul_one_add_third (x := lam * M)
      (by linarith [mul_nonneg hlam hM.le])
    simpa [neg_mul] using h
  have hrho_eq :
      rhoParam M a 0 lam = (lam * M) ^ 2 / (2 * (1 + lam * M * a)) := by
    simp only [rhoParam_apply, hden]
    field_simp; ring
  have hden_le : 2 * (1 + lam * M * a) ≤ 2 * (1 + (lam * M) / 3) := by
    have hmul : lam * M * a ≤ (lam * M) / 3 := by
      have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hlam hM.le)
      linarith
    linarith
  have hdiv_le :
      (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) ≤ (lam * M) ^ 2 / (2 * (1 + lam * M * a)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  refine ⟨by norm_num, hden_pos, ?_⟩
  rw [hrho_eq]
  exact hpsi.trans hdiv_le

/-- Positivity of $D_{a - 1/3}(\lambda)$ and rational domination of $\psi(-\lambda M)$ for
$a > 1/3$ and $0 \leq \lambda < \lambda^*$. -/
theorem cond1_deltaPlus_sub_third_of_lt_lamStarPos {M a lam : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hlam0 : 0 ≤ lam) (hlam1 : lam < lamStarPos M a) :
    0 < denomParam M a (a - 1 / 3) lam ∧
      psi (-lam * M) ≤ rhoParam M a (a - 1 / 3) lam := by
  have hden_pos : 0 < denomParam M a (a - 1 / 3) lam :=
    denomParam_sub_third_pos_of_mem_Ico hM ha ⟨hlam0, hlam1⟩
  have hpsi : psi (-lam * M) ≤ (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) := by
    have h := psi_neg_le_sq_div_two_mul_one_add_third (x := lam * M)
      (by linarith [mul_nonneg hlam0 hM.le])
    simpa [neg_mul] using h
  have hdom_eq :
      (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) =
        2 * M ^ 2 * lam ^ 2 / (4 * (1 + (lam * M) / 3)) := by
    field_simp; ring
  have hden_le : denomParam M a (a - 1 / 3) lam ≤ 4 * (1 + (lam * M) / 3) := by
    have ha' : 0 ≤ a - 1 / 3 := by linarith
    have hquad : 0 ≤ M ^ 2 * (a - 1 / 3) * lam ^ 2 / 3 := by positivity
    have hexp :
        4 * (1 + (lam * M) / 3) - denomParam M a (a - 1 / 3) lam =
          M ^ 2 * (a - 1 / 3) * lam ^ 2 / 3 := by
      simp only [denomParam_apply]; ring
    linarith
  have hrho_ge :
      2 * M ^ 2 * lam ^ 2 / (4 * (1 + (lam * M) / 3)) ≤ rhoParam M a (a - 1 / 3) lam := by
    simp only [rhoParam_apply]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  exact ⟨hden_pos, hpsi.trans (hdom_eq ▸ hrho_ge)⟩

/-- Condition 1 for the upper tail with $\gamma = a - 1/3$ for $a > 1/3$ and
$0 \leq \lambda < \min(\lambda^*, 2 / (M(a - 1/3)))$. -/
theorem cond1_deltaPlus_sub_third {M a lam : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < min (lamStarPos M a) (2 / (M * (a - 1 / 3)))) :
    M * (a - 1 / 3) * lam ≠ 2 ∧
      0 < denomParam M a (a - 1 / 3) lam ∧
      psi (-lam * M) ≤ rhoParam M a (a - 1 / 3) lam := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have hlt_star : lam < lamStarPos M a := lt_of_lt_of_le hlam1 (min_le_left _ _)
  have hlt_two : lam < 2 / (M * (a - 1 / 3)) := lt_of_lt_of_le hlam1 (min_le_right _ _)
  have hne : M * (a - 1 / 3) * lam ≠ 2 := by
    have hprod := (lt_div_iff₀ (mul_pos hM ha')).mp hlt_two
    linarith
  obtain ⟨hden_pos, hrho⟩ := cond1_deltaPlus_sub_third_of_lt_lamStarPos hM ha hlam0 hlt_star
  exact ⟨hne, hden_pos, hrho⟩

/-- Condition 2 for the upper tail with $\gamma = a - 1/3$: the optimal tilt lies strictly inside
$(0, \min(\lambda^*, 2 / (M(a - 1/3))))$ for all $M > 0$, $a > 1/3$, $v > 0$, and $t > 0$. -/
theorem cond2_deltaPlus_sub_third {M a v t : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hv : 0 < v) (ht : 0 < t) :
    0 < lamStarUpper M (a - 1 / 3) v t ∧
      lamStarUpper M (a - 1 / 3) v t < min (lamStarPos M a) (2 / (M * (a - 1 / 3))) := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have hpos : 0 < lamStarUpper M (a - 1 / 3) v t :=
    lamStarUpper_pos hM ha'.le hv ht
  have hlt1 : lamStarUpper M (a - 1 / 3) v t < 2 / (M * (a - 1 / 3)) := by
    simpa [mul_comm] using lamStarUpper_lt hM ha' hv ht.le
  have hlt2 : lamStarUpper M (a - 1 / 3) v t < lamStarPos M a :=
    hlt1.trans (two_div_lt_lamStarPos hM ha)
  exact ⟨hpos, lt_min hlt2 hlt1⟩

/-- Condition 1 for the upper tail with $\gamma = a$ in the fallback regime $a > 0$ and
$0 \leq \lambda < 2 / (a M)$. -/
theorem cond1_deltaPlus_self {M a lam : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hlam0 : 0 ≤ lam) (hlam1 : lam < 2 / (a * M)) :
    M * a * lam ≠ 2 ∧ 0 < denomParam M a a lam ∧ psi (-lam * M) ≤ rhoParam M a a lam := by
  have hne : M * a * lam ≠ 2 := by
    have hprod := (lt_div_iff₀ (mul_pos ha hM)).mp hlam1
    linarith
  have hden : denomParam M a a lam = 4 := by
    simp only [denomParam_apply]; ring
  have hrho : rhoParam M a a lam = (lam * M) ^ 2 / 2 := by
    simp only [rhoParam_apply, hden]; field_simp; ring
  have hpsi : psi (-lam * M) ≤ (lam * M) ^ 2 / 2 := by
    have h := psi_neg_le_half_sq (mul_nonneg hlam0 hM.le)
    simpa [neg_mul] using h
  refine ⟨hne, by linarith, ?_⟩
  rw [hrho]
  exact hpsi

/-- Condition 1 for the lower tail with $\gamma = 0$ in the regime $a \geq 1/3$ and
$-1 / (a M) < \lambda \leq 0$. -/
theorem cond1_deltaMinus_zero {M a lam : ℝ}
    (ha : 1 / 3 ≤ a) (hM : 0 < M) (hlam0 : -1 / (a * M) < lam) (hlam1 : lam ≤ 0) :
    M * 0 * lam ≠ 2 ∧ 0 < denomParam M a 0 lam ∧ psi (-lam * M) ≤ rhoParam M a 0 lam := by
  have ha_pos : 0 < a := by linarith
  have haM_pos : 0 < a * M := mul_pos ha_pos hM
  have h1_lt : -1 < lam * (a * M) := by
    have h := (div_lt_iff₀ haM_pos).mp hlam0
    linarith
  have hden : denomParam M a 0 lam = 4 * (1 + lam * M * a) := by
    simp only [denomParam_apply]; ring
  have hden_pos : 0 < denomParam M a 0 lam := by
    rw [hden]; linarith
  have hlamM_gt : -3 < lam * M := by
    have h1 : -1 < (lam * M) * a := by linarith
    have h2 : (lam * M) * a ≤ (lam * M) * (1 / 3) :=
      mul_le_mul_of_nonpos_left ha (mul_nonpos_of_nonpos_of_nonneg hlam1 hM.le)
    linarith
  have hpsi : psi (-lam * M) ≤ (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) := by
    have h := psi_neg_le_sq_div_two_mul_one_add_third hlamM_gt
    simpa [neg_mul] using h
  have hrho_eq :
      rhoParam M a 0 lam = (lam * M) ^ 2 / (2 * (1 + lam * M * a)) := by
    simp only [rhoParam_apply, hden]
    field_simp; ring
  have hden_le : 2 * (1 + lam * M * a) ≤ 2 * (1 + (lam * M) / 3) := by
    have hmul : lam * M * a ≤ (lam * M) / 3 := by
      have := mul_le_mul_of_nonpos_left ha (mul_nonpos_of_nonpos_of_nonneg hlam1 hM.le)
      linarith
    linarith
  have hdiv_le :
      (lam * M) ^ 2 / (2 * (1 + (lam * M) / 3)) ≤ (lam * M) ^ 2 / (2 * (1 + lam * M * a)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden_le
  refine ⟨by norm_num, hden_pos, ?_⟩
  rw [hrho_eq]
  exact hpsi.trans hdiv_le

/-- Condition 2 for the lower tail with $\gamma = 0$: for $a \geq 1/3$, $M > 0$, $b \geq 0$, and
$0 < t \leq \mathbb{E}[Z]$, the optimal tilt satisfies
$-1 / (a M) \leq \lambda^*_-(M, 0, a \mathbb{E}[Z] + b, t) < 0$. -/
theorem cond2_deltaMinus_zero {M a b ez t : ℝ}
    (ha : 1 / 3 ≤ a) (hM : 0 < M) (hb : 0 ≤ b) (ht0 : 0 < t) (ht1 : t ≤ ez) :
    -1 / (a * M) ≤ lamStarLower M 0 (a * ez + b) t ∧ lamStarLower M 0 (a * ez + b) t < 0 := by
  have ha_pos : 0 < a := by linarith
  have hez_pos : 0 < ez := ht0.trans_le ht1
  have hv_pos : 0 < a * ez + b := by positivity
  rw [lamStarLower_zero_gamma]
  refine ⟨?_, div_neg_of_neg_of_pos (neg_lt_zero.mpr ht0) (mul_pos hv_pos hM)⟩
  rw [div_le_div_iff₀ (mul_pos ha_pos hM) (mul_pos hv_pos hM)]
  have hta : t * a ≤ a * ez + b := by nlinarith
  nlinarith

end Conditions

/-! ### 4. Remark 2 and Remark 6 Upper-Tail Threshold Formulas -/

section Thresholds

/-- Remark 2 upper-tail deviation threshold for $0 < M \leq 1/2$ and $a > 1/3$. -/
@[expose] noncomputable def tDeltaUpper (M a v : ℝ) : ℝ :=
  (v / (a - 1 / 3)) *
    (((Real.sqrt (a ^ 2 * M * (1 - M + 2 * M / (3 * a) - 1 / (3 * a))) + a * (M - 1)) /
      (M * (a - 1 / 3) - a)) ^ (-(2 : ℝ)) - 1)

/-- Definitional unfolding of `tDeltaUpper`. -/
theorem tDeltaUpper_def :
    tDeltaUpper = fun M a v ↦
      (v / (a - 1 / 3)) *
        (((Real.sqrt (a ^ 2 * M * (1 - M + 2 * M / (3 * a) - 1 / (3 * a))) + a * (M - 1)) /
          (M * (a - 1 / 3) - a)) ^ (-(2 : ℝ)) - 1) :=
  rfl

/-- Pointwise evaluation of `tDeltaUpper`. -/
@[simp, grind =]
theorem tDeltaUpper_apply (M a v : ℝ) :
    tDeltaUpper M a v =
      (v / (a - 1 / 3)) *
        (((Real.sqrt (a ^ 2 * M * (1 - M + 2 * M / (3 * a) - 1 / (3 * a))) + a * (M - 1)) /
          (M * (a - 1 / 3) - a)) ^ (-(2 : ℝ)) - 1) :=
  rfl

/-- Nonnegativity of `tDeltaUpper M a v` for `0 < M < 1 / 2`, `1 / 3 < a`, and `0 ≤ v`. -/
theorem tDeltaUpper_nonneg {M a v : ℝ}
    (hM1 : 0 < M) (hM2 : M < 1 / 2) (ha : 1 / 3 < a) (hv : 0 ≤ v) :
    0 ≤ tDeltaUpper M a v := by
  have ha_pos : 0 < a := by linarith
  have ha' : 0 < a - 1 / 3 := by linarith
  set R : ℝ := a ^ 2 * M * (1 - M + 2 * M / (3 * a) - 1 / (3 * a))
  have hR_eq : R = a * M * (a * (1 - M) + (2 * M - 1) / 3) := by
    dsimp only [R]; field_simp; ring
  have hR_pos : 0 < R := by
    rw [hR_eq]
    have hinner : 0 < a * (1 - M) + (2 * M - 1) / 3 := by nlinarith
    exact mul_pos (mul_pos ha_pos hM1) hinner
  have hden_neg : M * (a - 1 / 3) - a < 0 := by nlinarith
  have hdiff_id :
      R - (a * (M - 1)) ^ 2 = a * (1 - 2 * M) * (M * (a - 1 / 3) - a) := by
    dsimp only [R]; field_simp; ring
  have hR_lt : R < (a * (M - 1)) ^ 2 := by
    have hneg : a * (1 - 2 * M) * (M * (a - 1 / 3) - a) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ha_pos (by linarith)) hden_neg
    linarith
  have hsqrt_lt : Real.sqrt R < -(a * (M - 1)) := by
    rw [Real.sqrt_lt' (by nlinarith)]
    calc R < (a * (M - 1)) ^ 2 := hR_lt
      _ = (-(a * (M - 1))) ^ 2 := by ring
  set q : ℝ := (Real.sqrt R + a * (M - 1)) / (M * (a - 1 / 3) - a)
  have hq_pos : 0 < q := div_pos_of_neg_of_neg (by linarith) hden_neg
  have hq_lt_one : q < 1 := by
    rw [div_lt_one_of_neg hden_neg]
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    linarith
  have hq_sq_lt : q ^ 2 < 1 := by nlinarith
  have hq_rpow : q ^ (-(2 : ℝ)) = (q ^ 2)⁻¹ := by
    rw [Real.rpow_neg hq_pos.le (2 : ℝ)]
    norm_num
  have hfactor : 0 ≤ q ^ (-(2 : ℝ)) - 1 := by
    rw [hq_rpow]
    linarith [(one_lt_inv₀ (sq_pos_of_pos hq_pos)).mpr hq_sq_lt]
  rw [tDeltaUpper_apply]
  exact mul_nonneg (div_nonneg hv ha'.le) hfactor

/-- Remark 6 upper-tail deviation threshold for a numerical solution interval
$I = (0, \tilde{\lambda})$. -/
@[expose] noncomputable def tNumericalUpper (M a v lamTilde : ℝ) : ℝ :=
  (v / (a - 1 / 3)) * (1 / (1 - (lamTilde / 2) * (a - 1 / 3) * M) ^ 2 - 1)

/-- Definitional unfolding of `tNumericalUpper`. -/
theorem tNumericalUpper_def :
    tNumericalUpper = fun M a v lamTilde ↦
      (v / (a - 1 / 3)) * (1 / (1 - (lamTilde / 2) * (a - 1 / 3) * M) ^ 2 - 1) :=
  rfl

/-- Pointwise evaluation of `tNumericalUpper`. -/
@[simp, grind =]
theorem tNumericalUpper_apply (M a v lamTilde : ℝ) :
    tNumericalUpper M a v lamTilde =
      (v / (a - 1 / 3)) * (1 / (1 - (lamTilde / 2) * (a - 1 / 3) * M) ^ 2 - 1) :=
  rfl

/-- Remark 6 optimizer bound in the regime `0 < 1 - (lamTilde / 2) * (a - 1 / 3) * M` when
`t < tNumericalUpper M a v lamTilde`. -/
theorem lamStarUpper_lt_of_le_tNumericalUpper {M a v t lamTilde : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hv : 0 < v) (ht : 0 < t)
    (hone : 0 < 1 - (lamTilde / 2) * (a - 1 / 3) * M)
    (ht_lt : t < tNumericalUpper M a v lamTilde) :
    lamStarUpper M (a - 1 / 3) v t < lamTilde := by
  have ha' : 0 < a - 1 / 3 := by linarith
  set c : ℝ := 1 - (lamTilde / 2) * (a - 1 / 3) * M
  have h1 : (a - 1 / 3) * t / v < 1 / c ^ 2 - 1 := by
    rw [tNumericalUpper_apply] at ht_lt
    have hdiv : t / (v / (a - 1 / 3)) < 1 / c ^ 2 - 1 := by
      rw [div_lt_iff₀ (div_pos hv ha')]
      linarith
    calc (a - 1 / 3) * t / v = t / (v / (a - 1 / 3)) := by field_simp
      _ < 1 / c ^ 2 - 1 := hdiv
  have h2 : 1 + (a - 1 / 3) * t / v < (c⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div]
    linarith
  have hsqrt : Real.sqrt (1 + (a - 1 / 3) * t / v) < c⁻¹ := by
    rw [Real.sqrt_lt' (inv_pos.mpr hone)]
    exact h2
  have hinv : c < (Real.sqrt (1 + (a - 1 / 3) * t / v))⁻¹ := by
    have h := (inv_lt_inv₀ (inv_pos.mpr hone) (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt
    rwa [inv_inv] at h
  have hdiff : 1 - (Real.sqrt (1 + (a - 1 / 3) * t / v))⁻¹ < (lamTilde / 2) * (a - 1 / 3) * M := by
    dsimp only [c] at hinv
    linarith
  have hrpow :
      (1 + (a - 1 / 3) * t / v) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (1 + (a - 1 / 3) * t / v))⁻¹ := by
    rw [Real.rpow_neg (by positivity) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  have ha'_ne : a - 1 / 3 ≠ 0 := ha'.ne'
  have h3a_ne : a * 3 - 1 ≠ 0 := by linarith
  rw [lamStarUpper_of_ne_zero ha'_ne, hrpow]
  calc (2 / ((a - 1 / 3) * M)) * (1 - (Real.sqrt (1 + (a - 1 / 3) * t / v))⁻¹)
      < (2 / ((a - 1 / 3) * M)) * ((lamTilde / 2) * (a - 1 / 3) * M) :=
        mul_lt_mul_of_pos_left hdiff (by positivity)
    _ = lamTilde := by field_simp [h3a_ne, hM.ne']

/-- Remark 6 optimizer bound in the regime `1 - (lamTilde / 2) * (a - 1 / 3) * M ≤ 0`, where
`lamStarUpper M (a - 1 / 3) v t < lamTilde` holds for all `0 ≤ t`. -/
theorem lamStarUpper_lt_of_nonpos {M a v t lamTilde : ℝ}
    (hM : 0 < M) (ha : 1 / 3 < a) (hv : 0 < v) (ht : 0 ≤ t)
    (hnonpos : 1 - (lamTilde / 2) * (a - 1 / 3) * M ≤ 0) :
    lamStarUpper M (a - 1 / 3) v t < lamTilde := by
  have ha' : 0 < a - 1 / 3 := by linarith
  have hlt : lamStarUpper M (a - 1 / 3) v t < 2 / ((a - 1 / 3) * M) :=
    lamStarUpper_lt hM ha' hv ht
  have hle : 2 / ((a - 1 / 3) * M) ≤ lamTilde := by
    rw [div_le_iff₀ (mul_pos ha' hM)]
    linarith
  exact hlt.trans_le hle

end Thresholds

end Papers.arxiv_2509_22375
