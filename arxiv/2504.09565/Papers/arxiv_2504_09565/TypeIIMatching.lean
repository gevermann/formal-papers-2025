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

public import Papers.arxiv_2504_09565.TypeIIReduction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.Norm

/-!
# Type-II Interface Transfer-Matrix Matching (`thm:ZeroEigenvalueII`)

Auxiliary $3$-vector sequences $\chi_n, \xi_n$, conjugate-symmetry predicate `IsConjSymmVec3`,
transfer recurrences `eqn:CondAII` and `eqn:CondBII`, state reconstruction, and Theorem
`thm:ZeroEigenvalueII` in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models
for Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 4, Subsection 4.1, `L1067–1152`).

## Main declarations

* `Papers.«arxiv-2504.09565».chiSeq`, `Papers.«arxiv-2504.09565».xiSeq`,
  `Papers.«arxiv-2504.09565».IsConjSymmVec3`: $3$-vector reductions and conjugate symmetry.
* `Papers.«arxiv-2504.09565».CondAII`, `Papers.«arxiv-2504.09565».CondBII`,
  `Papers.«arxiv-2504.09565».condAII_iff_forall_qMatA`,
  `Papers.«arxiv-2504.09565».condBII_iff_forall_qMatB`: transfer recurrences and uniform
  cell-by-cell characterizations.
* `Papers.«arxiv-2504.09565».reconstructAII`, `Papers.«arxiv-2504.09565».reconstructBII`,
  `Papers.«arxiv-2504.09565».thm_ZeroEigenvalueII_A`,
  `Papers.«arxiv-2504.09565».thm_ZeroEigenvalueII_B`: characterization `thm:ZeroEigenvalueII`.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4
(`\label{sec:TypeII}`):
- `L1067–1152`: `chiSeq`, `xiSeq`, `CondAII`, `CondBII`, `reconstructAII`, `reconstructBII`,
  `thm_ZeroEigenvalueII_A`, `thm_ZeroEigenvalueII_B` (`\label{thm:ZeroEigenvalueII}`,
  `\label{eqn:CondAII}`, `\label{eqn:CondBII}`).

## Formalization notes

Theorem `thm:ZeroEigenvalueII` (`L1105–1152`) claims the inverse transfer recurrence
`eqn:CondAII` for all $k \in [-\pi, \pi)$, whereas $Q(b, \varepsilon, -\pi)$ is singular
(`not_isUnit_qMat_neg_pi` in `TypeIIReduction.lean`); `thm_ZeroEigenvalueII_A` requires
$\cos(k/2) \ne 0$ (covering $k \in (-\pi, \pi)$).
-/

public section

noncomputable section

open Complex Matrix
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Local $\ell^2$, exponential, and hopping-nonvanishing helpers -/

private lemma lp_summable_norm_sq (w : EdgeState) : Summable (fun n ↦ ‖w n‖ ^ 2) := by
  simpa using (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma memℓp_edge_of_norm_sq_summable {f : ℤ → SiteVec}
    (hf : Summable (fun n ↦ ‖f n‖ ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

private lemma norm_cexp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  simp

private lemma norm_cexp_I_mul_int_half (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) / 2)‖ = 1 := by
  have h : Complex.I * (n : ℂ) * (x : ℂ) / 2 = Complex.I * (((n : ℝ) * x / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h]
  exact norm_cexp_I_mul_real ((n : ℝ) * x / 2)

private lemma cexp_half_mul_neg_half (k : ℂ) :
    Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 := by
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

private lemma bII_ne_zero {bPlus bMinus : ℝ} (hbP : bPlus ≠ 0) (hbM : bMinus ≠ 0) (n : ℤ) :
    (bII bPlus bMinus n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, bII_def]
  split_ifs <;> assumption

private lemma cII_ne_zero {bPlus δPlus bMinus δMinus c : ℝ} (hbeP : bPlus + δPlus ≠ 0)
    (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    (cII bPlus δPlus bMinus δMinus c n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, cII_def, aII_def]
  split_ifs <;> assumption

private lemma dII_ne_zero {bPlus δPlus bMinus δMinus c : ℝ} (hbeP : bPlus + δPlus ≠ 0)
    (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) (n : ℤ) :
    (dII bPlus δPlus bMinus δMinus c n : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, dII_def]
  split_ifs <;> assumption

/-! ### 2. Auxiliary $3$-vector sequences and transfer recurrences -/

/-- Auxiliary $A$-mode $3$-vector $\chi_n = (v_{4,n} + v_{5,n}, \overline{v_{4,n}} + v_{5,n},
v_{5,n})^T$. -/
def chiSeq (v : ℤ → Fin 6 → ℂ) (n : ℤ) : Fin 3 → ℂ
  | 0 => v n 3 + v n 4
  | 1 => star (v n 3) + v n 4
  | 2 => v n 4

/-- Entry `0` of `chiSeq v n` is `v n 3 + v n 4`. -/
@[simp] theorem chiSeq_zero (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    chiSeq v n 0 = v n 3 + v n 4 := by
  unfold chiSeq; rfl

/-- Entry `1` of `chiSeq v n` is `star (v n 3) + v n 4`. -/
@[simp] theorem chiSeq_one (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    chiSeq v n 1 = star (v n 3) + v n 4 := by
  unfold chiSeq; rfl

/-- Entry `2` of `chiSeq v n` is `v n 4`. -/
@[simp] theorem chiSeq_two (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    chiSeq v n 2 = v n 4 := by
  unfold chiSeq; rfl

/-- Auxiliary $B$-mode $3$-vector $\xi_n = (v_{1,n} + v_{2,n}, \overline{v_{1,n}} + v_{2,n},
v_{2,n})^T$. -/
def xiSeq (v : ℤ → Fin 6 → ℂ) (n : ℤ) : Fin 3 → ℂ
  | 0 => v n 0 + v n 1
  | 1 => star (v n 0) + v n 1
  | 2 => v n 1

/-- Entry `0` of `xiSeq v n` is `v n 0 + v n 1`. -/
@[simp] theorem xiSeq_zero (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    xiSeq v n 0 = v n 0 + v n 1 := by
  unfold xiSeq; rfl

/-- Entry `1` of `xiSeq v n` is `star (v n 0) + v n 1`. -/
@[simp] theorem xiSeq_one (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    xiSeq v n 1 = star (v n 0) + v n 1 := by
  unfold xiSeq; rfl

/-- Entry `2` of `xiSeq v n` is `v n 1`. -/
@[simp] theorem xiSeq_two (v : ℤ → Fin 6 → ℂ) (n : ℤ) :
    xiSeq v n 2 = v n 1 := by
  unfold xiSeq; rfl

/-- Conjugate-symmetry condition $(z_1 = \overline{z_0} \land \mathrm{Im}\, z_2 = 0)$ ensuring
reconstruction of $v_{4,n} \in \mathbb{C}$ and $v_{5,n} \in \mathbb{R}$. -/
def IsConjSymmVec3 (z : Fin 3 → ℂ) : Prop :=
  z 1 = star (z 0) ∧ (z 2).im = 0

/-- Unfolded characterization of `IsConjSymmVec3`: $z_1 = \overline{z_0}$ and
$\mathrm{Im}\, z_2 = 0$. -/
@[simp]
theorem isConjSymmVec3_iff (z : Fin 3 → ℂ) :
    IsConjSymmVec3 z ↔ z 1 = star (z 0) ∧ (z 2).im = 0 := by
  unfold IsConjSymmVec3; rfl

/-- The auxiliary vector `chiSeq v n` satisfies `IsConjSymmVec3` when $(v_{4,n})$ is real. -/
theorem isConjSymmVec3_chiSeq {v : ℤ → Fin 6 → ℂ} (n : ℤ) (him : (v n 4).im = 0) :
    IsConjSymmVec3 (chiSeq v n) := by
  simp [Complex.conj_eq_iff_im.mpr him, him]

/-- The auxiliary vector `xiSeq v n` satisfies `IsConjSymmVec3` when $(v_{1,n})$ is real. -/
theorem isConjSymmVec3_xiSeq {v : ℤ → Fin 6 → ℂ} (n : ℤ) (him : (v n 1).im = 0) :
    IsConjSymmVec3 (xiSeq v n) := by
  simp [Complex.conj_eq_iff_im.mpr him, him]

/-- Transfer recurrence `eqn:CondAII` for $\chi$. -/
def CondAII (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (χ : ℤ → Fin 3 → ℂ) : Prop :=
  (∀ n : ℤ, 0 ≤ n → χ (n + 1) = (qMat bPlus δPlus k)⁻¹ *ᵥ χ n) ∧
  (χ 0 = (qMatAM1 bPlus δPlus bMinus δMinus c k)⁻¹ *ᵥ χ (-1)) ∧
  (χ (-1) = (qMatAM2 bPlus δPlus bMinus δMinus c k)⁻¹ *ᵥ χ (-2)) ∧
  (∀ n : ℤ, n ≤ -3 → χ (n + 1) = (qMat bMinus δMinus k)⁻¹ *ᵥ χ n)

/-- Transfer recurrence `eqn:CondBII` for $\xi$. -/
def CondBII (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (ξ : ℤ → Fin 3 → ℂ) : Prop :=
  (∀ n : ℤ, 1 ≤ n → ξ (n + 1) = qMat bPlus δPlus k *ᵥ ξ n) ∧
  (ξ 1 = qMatB0 bPlus δPlus bMinus δMinus c k *ᵥ ξ 0) ∧
  (ξ 0 = qMatBM1 bPlus δPlus bMinus δMinus c k *ᵥ ξ (-1)) ∧
  (∀ n : ℤ, n ≤ -2 → ξ (n + 1) = qMat bMinus δMinus k *ᵥ ξ n)

/-- Unfolded characterization of the $A$-mode transfer recurrence `CondAII`. -/
theorem condAII_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (χ : ℤ → Fin 3 → ℂ) :
    CondAII bPlus δPlus bMinus δMinus c k χ ↔
      (∀ n : ℤ, 0 ≤ n → χ (n + 1) = (qMat bPlus δPlus k)⁻¹ *ᵥ χ n) ∧
      (χ 0 = (qMatAM1 bPlus δPlus bMinus δMinus c k)⁻¹ *ᵥ χ (-1)) ∧
      (χ (-1) = (qMatAM2 bPlus δPlus bMinus δMinus c k)⁻¹ *ᵥ χ (-2)) ∧
      (∀ n : ℤ, n ≤ -3 → χ (n + 1) = (qMat bMinus δMinus k)⁻¹ *ᵥ χ n) := by
  unfold CondAII; rfl

/-- Unfolded characterization of the $B$-mode transfer recurrence `CondBII`. -/
theorem condBII_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (ξ : ℤ → Fin 3 → ℂ) :
    CondBII bPlus δPlus bMinus δMinus c k ξ ↔
      (∀ n : ℤ, 1 ≤ n → ξ (n + 1) = qMat bPlus δPlus k *ᵥ ξ n) ∧
      (ξ 1 = qMatB0 bPlus δPlus bMinus δMinus c k *ᵥ ξ 0) ∧
      (ξ 0 = qMatBM1 bPlus δPlus bMinus δMinus c k *ᵥ ξ (-1)) ∧
      (∀ n : ℤ, n ≤ -2 → ξ (n + 1) = qMat bMinus δMinus k *ᵥ ξ n) := by
  unfold CondBII; rfl

private lemma mulVec_eq_iff_eq_inv_mulVec {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det)
    (x y : Fin 3 → ℂ) : x = M *ᵥ y ↔ y = M⁻¹ *ᵥ x := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Equivalence between the piecewise inverse recurrence `CondAII` and the uniform forward
relation $\chi_n = Q_{A,n}(k) \chi_{n+1}$ when $\cos(k / 2) \ne 0$. -/
theorem condAII_iff_forall_qMatA {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) (χ : ℤ → Fin 3 → ℂ) :
    CondAII bPlus δPlus bMinus δMinus c (k : ℂ) χ ↔
      ∀ n : ℤ, χ n = qMatA bPlus δPlus bMinus δMinus c n (k : ℂ) *ᵥ χ (n + 1) := by
  rw [condAII_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ n
    by_cases hn0 : 0 ≤ n
    · rw [qMatA_of_nonneg _ _ _ _ _ hn0, mulVec_eq_iff_eq_inv_mulVec
        (isUnit_det_qMat hbP hbeP hcos)]
      exact h1 n hn0
    · by_cases hn1 : n = -1
      · subst hn1; rw [qMatA_neg_one, mulVec_eq_iff_eq_inv_mulVec
          (isUnit_det_qMatAM1 hbeP hbP hbM hc hcos)]
        simpa using h2
      · by_cases hn2 : n = -2
        · subst hn2; rw [qMatA_neg_two, mulVec_eq_iff_eq_inv_mulVec
            (isUnit_det_qMatAM2 hbP hbM hbeM hc hcos)]
          simpa using h3
        · have hn3 : n ≤ -3 := by omega
          rw [qMatA_of_le_neg_three _ _ _ _ _ hn3, mulVec_eq_iff_eq_inv_mulVec
            (isUnit_det_qMat hbM hbeM hcos)]
          exact h4 n hn3
  · intro h
    refine ⟨fun n hn ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · rw [← mulVec_eq_iff_eq_inv_mulVec (isUnit_det_qMat hbP hbeP hcos),
        ← qMatA_of_nonneg bPlus δPlus bMinus δMinus c hn]
      exact h n
    · rw [← mulVec_eq_iff_eq_inv_mulVec (isUnit_det_qMatAM1 hbeP hbP hbM hc hcos),
        ← qMatA_neg_one]
      simpa using h (-1)
    · rw [← mulVec_eq_iff_eq_inv_mulVec (isUnit_det_qMatAM2 hbP hbM hbeM hc hcos),
        ← qMatA_neg_two]
      simpa using h (-2)
    · rw [← mulVec_eq_iff_eq_inv_mulVec (isUnit_det_qMat hbM hbeM hcos),
        ← qMatA_of_le_neg_three bPlus δPlus bMinus δMinus c hn]
      exact h n

/-- Equivalence between the piecewise transfer recurrence `CondBII` and the uniform relation
$\xi_{n+1} = Q_{B,n}(k) \xi_n$. -/
theorem condBII_iff_forall_qMatB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (ξ : ℤ → Fin 3 → ℂ) :
    CondBII bPlus δPlus bMinus δMinus c k ξ ↔
      ∀ n : ℤ, ξ (n + 1) = qMatB bPlus δPlus bMinus δMinus c n k *ᵥ ξ n := by
  rw [condBII_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ n
    by_cases hn1 : 1 ≤ n
    · rw [qMatB_of_one_le _ _ _ _ _ hn1]; exact h1 n hn1
    · by_cases hn0 : n = 0
      · subst hn0; rw [qMatB_zero]; simpa using h2
      · by_cases hnm1 : n = -1
        · subst hnm1; rw [qMatB_neg_one]; simpa using h3
        · have hnm2 : n ≤ -2 := by omega
          rw [qMatB_of_le_neg_two _ _ _ _ _ hnm2]; exact h4 n hnm2
  · intro h
    refine ⟨fun n hn ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · rw [← qMatB_of_one_le bPlus δPlus bMinus δMinus c hn]; exact h n
    · rw [← qMatB_zero]; simpa using h 0
    · rw [← qMatB_neg_one]; simpa using h (-1)
    · rw [← qMatB_of_le_neg_two bPlus δPlus bMinus δMinus c hn]; exact h n

/-! ### 3. Equivalence with reduced zero-energy equations -/

private lemma solvesZeroIIEdgeRA_iff_qMatA {bPlus δPlus bMinus δMinus c : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (k : ℂ) {v : ℤ → Fin 6 → ℂ} :
    SolvesZeroIIEdgeRA bPlus δPlus bMinus δMinus c k v ↔
      ∀ n : ℤ, chiSeq v n = qMatA bPlus δPlus bMinus δMinus c n k *ᵥ chiSeq v (n + 1) := by
  rw [solvesZeroIIEdgeRA_iff]
  have hbne := bII_ne_zero hbP hbM
  have hcne := cII_ne_zero hbeP hbeM hc
  have hdne := dII_ne_zero hbeP hbeM hc
  constructor
  · intro hsol n
    have h0 := (hsol n).1
    have h2 := (hsol n).2.2
    have h1 := (hsol (n + 2)).2.1
    have h0n1 := (hsol (n + 1)).1
    have h2n1 := (hsol (n + 1)).2.2
    have hm := qMatA_mulVec_apply bPlus δPlus bMinus δMinus c n k (chiSeq v (n + 1))
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [chiSeq_zero, hm.1]
      simp only [chiSeq_one, chiSeq_two]
      have h0' : (bII bPlus bMinus n : ℂ) * (v n 3 + v n 4) =
          -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v (n + 1) 3) := by linear_combination -h0
      have := congrArg (· / (bII bPlus bMinus n : ℂ)) h0'
      rw [mul_div_cancel_left₀ _ (hbne n)] at this
      rw [this]; field_simp [hbne n]; ring
    · rw [chiSeq_one, hm.2.1]
      simp only [chiSeq_zero, chiSeq_two]
      have h2' : (bII bPlus bMinus n : ℂ) * (star (v n 3) + v n 4) =
          -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k / 2) *
            v (n + 1) 3 := by linear_combination -h2
      have := congrArg (· / (bII bPlus bMinus n : ℂ)) h2'
      rw [mul_div_cancel_left₀ _ (hbne n)] at this
      rw [this]; field_simp [hbne n]; ring
    · rw [chiSeq_two, hm.2.2]
      simp only [chiSeq_zero, chiSeq_one]
      simp only [show n + 1 + 1 = n + 2 by omega] at h0n1 h2n1
      simp only [show n + 2 - 2 = n by omega] at h1
      have ha : (bII bPlus bMinus (n + 1) : ℂ) * (v (n + 1) 3 + v (n + 1) 4) =
          -(cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v (n + 2) 3) := by linear_combination -h0n1
      have hb : (bII bPlus bMinus (n + 1) : ℂ) * (star (v (n + 1) 3) + v (n + 1) 4) =
          -(cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * Complex.exp (Complex.I * k / 2) *
            v (n + 2) 3 := by linear_combination -h2n1
      have h1' : (dII bPlus δPlus bMinus δMinus c n : ℂ) * v n 4 =
          -(bII bPlus bMinus (n + 2) : ℂ) * (v (n + 2) 3 + star (v (n + 2) 3)) := by
        linear_combination -h1
      have h1e : Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 :=
        cexp_half_mul_neg_half k
      have hmul : (cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c n : ℂ) * v n 4 =
          (bII bPlus bMinus (n + 2) : ℂ) * (bII bPlus bMinus (n + 1) : ℂ) *
            (Complex.exp (Complex.I * k / 2) * (v (n + 1) 3 + v (n + 1) 4) +
              Complex.exp (-Complex.I * k / 2) * (star (v (n + 1) 3) + v (n + 1) 4)) := by
        linear_combination (cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * h1' -
          (bII bPlus bMinus (n + 2) : ℂ) * Complex.exp (Complex.I * k / 2) * ha -
          (bII bPlus bMinus (n + 2) : ℂ) * Complex.exp (-Complex.I * k / 2) * hb +
          (cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) * (bII bPlus bMinus (n + 2) : ℂ) *
            (v (n + 2) 3 + star (v (n + 2) 3)) * h1e
      have hdiv := congrArg (· / ((cII bPlus δPlus bMinus δMinus c (n + 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c n : ℂ))) hmul
      rw [mul_div_cancel_left₀ _ (mul_ne_zero (hcne (n + 1)) (hdne n))] at hdiv
      rw [hdiv]; ring
  · intro hrec n
    have hnm2 := hrec (n - 2)
    have hm (m : ℤ) := qMatA_mulVec_apply bPlus δPlus bMinus δMinus c m k (chiSeq v (m + 1))
    have hneg : -(Complex.I * k / 2) = -Complex.I * k / 2 := by ring
    have row0 (m : ℤ) : -(bII bPlus bMinus m : ℂ) * v m 3 - (bII bPlus bMinus m : ℂ) * v m 4 -
        (cII bPlus δPlus bMinus δMinus c m : ℂ) * Complex.exp (-Complex.I * k / 2) *
          star (v (m + 1) 3) = 0 := by
      have eq0 := congrArg (fun x : Fin 3 → ℂ ↦ x 0) (hrec m)
      rw [(hm m).1] at eq0
      simp only [chiSeq_zero, chiSeq_one, chiSeq_two] at eq0
      have hmul := congrArg (· * (bII bPlus bMinus m : ℂ)) eq0
      field_simp [hbne m] at hmul
      rw [hneg] at hmul
      linear_combination -hmul
    have row2 (m : ℤ) : -(cII bPlus δPlus bMinus δMinus c m : ℂ) *
        Complex.exp (Complex.I * k / 2) * v (m + 1) 3 -
        (bII bPlus bMinus m : ℂ) * v m 4 - (bII bPlus bMinus m : ℂ) * star (v m 3) = 0 := by
      have eq1 := congrArg (fun x : Fin 3 → ℂ ↦ x 1) (hrec m)
      rw [(hm m).2.1] at eq1
      simp only [chiSeq_zero, chiSeq_one, chiSeq_two] at eq1
      have hmul := congrArg (· * (bII bPlus bMinus m : ℂ)) eq1
      field_simp [hbne m] at hmul
      linear_combination -hmul
    refine ⟨row0 n, ?_, row2 n⟩
    have eq2 := congrArg (fun x : Fin 3 → ℂ ↦ x 2) hnm2
    rw [(hm (n - 2)).2.2] at eq2
    simp only [chiSeq_two, chiSeq_zero, chiSeq_one, show n - 2 + 1 = n - 1 by omega,
      show n - 2 + 2 = n by omega] at eq2
    have h0nm1 := row0 (n - 1)
    have h2nm1 := row2 (n - 1)
    simp only [show n - 1 + 1 = n by omega] at h0nm1 h2nm1
    have ha : (bII bPlus bMinus (n - 1) : ℂ) * (v (n - 1) 3 + v (n - 1) 4) =
        -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
          star (v n 3) := by linear_combination -h0nm1
    have hb : (bII bPlus bMinus (n - 1) : ℂ) * (star (v (n - 1) 3) + v (n - 1) 4) =
        -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (Complex.I * k / 2) *
          v n 3 := by linear_combination -h2nm1
    have hmul := congrArg (· * ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ))) eq2
    field_simp [hcne (n - 1), hdne (n - 2)] at hmul
    rw [hneg] at hmul
    have h1 : Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 :=
      cexp_half_mul_neg_half k
    have hmul2 : (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * v (n - 2) 4 =
        -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ) *
          (v n 3 + star (v n 3)) := by
      linear_combination hmul +
        (bII bPlus bMinus n : ℂ) * Complex.exp (Complex.I * k / 2) * ha +
        (bII bPlus bMinus n : ℂ) * Complex.exp (-Complex.I * k / 2) * hb -
        (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ) *
          (v n 3 + star (v n 3)) * h1
    have hcancel := mul_left_cancel₀ (hcne (n - 1)) (by linear_combination hmul2 :
      (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        ((dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * v (n - 2) 4) =
      (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        (-(bII bPlus bMinus n : ℂ) * (v n 3 + star (v n 3))))
    linear_combination -hcancel

private lemma solvesZeroIIEdgeRB_iff_qMatB {bPlus δPlus bMinus δMinus c : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (k : ℂ) {v : ℤ → Fin 6 → ℂ} :
    SolvesZeroIIEdgeRB bPlus δPlus bMinus δMinus c k v ↔
      ∀ n : ℤ, xiSeq v (n + 1) = qMatB bPlus δPlus bMinus δMinus c n k *ᵥ xiSeq v n := by
  rw [solvesZeroIIEdgeRB_iff]
  have hbne := bII_ne_zero hbP hbM
  have hcne := cII_ne_zero hbeP hbeM hc
  have hdne := dII_ne_zero hbeP hbeM hc
  constructor
  · intro hsol n
    have h0 := (hsol (n + 1)).1
    have h2 := (hsol (n + 1)).2.2
    have h1 := (hsol (n - 1)).2.1
    have h0n := (hsol n).1
    have h2n := (hsol n).2.2
    simp only [show n + 1 - 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h0 h2 h1
    have hm := qMatB_mulVec_apply bPlus δPlus bMinus δMinus c n k (xiSeq v n)
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [xiSeq_zero, hm.1]
      simp only [xiSeq_one, xiSeq_two]
      have h0' : (bII bPlus bMinus (n + 1) : ℂ) * (v (n + 1) 0 + v (n + 1) 1) =
          -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v n 0) := by linear_combination -h0
      have := congrArg (· / (bII bPlus bMinus (n + 1) : ℂ)) h0'
      rw [mul_div_cancel_left₀ _ (hbne (n + 1))] at this
      rw [this]; field_simp [hbne (n + 1)]; ring
    · rw [xiSeq_one, hm.2.1]
      simp only [xiSeq_zero, xiSeq_two]
      have h2' : (bII bPlus bMinus (n + 1) : ℂ) * (star (v (n + 1) 0) + v (n + 1) 1) =
          -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k / 2) *
            v n 0 := by linear_combination -h2
      have := congrArg (· / (bII bPlus bMinus (n + 1) : ℂ)) h2'
      rw [mul_div_cancel_left₀ _ (hbne (n + 1))] at this
      rw [this]; field_simp [hbne (n + 1)]; ring
    · rw [xiSeq_two, hm.2.2]
      simp only [xiSeq_zero, xiSeq_one]
      have ha : (bII bPlus bMinus n : ℂ) * (v n 0 + v n 1) =
          -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
            star (v (n - 1) 0) := by linear_combination -h0n
      have hb : (bII bPlus bMinus n : ℂ) * (star (v n 0) + v n 1) =
          -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * Complex.exp (Complex.I * k / 2) *
            v (n - 1) 0 := by linear_combination -h2n
      have h1' : (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * v (n + 1) 1 =
          -(bII bPlus bMinus (n - 1) : ℂ) * (v (n - 1) 0 + star (v (n - 1) 0)) := by
        linear_combination -h1
      have h1e : Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 :=
        cexp_half_mul_neg_half k
      have hmul : (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * v (n + 1) 1 =
          (bII bPlus bMinus (n - 1) : ℂ) * (bII bPlus bMinus n : ℂ) *
            (Complex.exp (Complex.I * k / 2) * (v n 0 + v n 1) +
              Complex.exp (-Complex.I * k / 2) * (star (v n 0) + v n 1)) := by
        linear_combination (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * h1' -
          (bII bPlus bMinus (n - 1) : ℂ) * Complex.exp (Complex.I * k / 2) * ha -
          (bII bPlus bMinus (n - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) * hb +
          (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * (bII bPlus bMinus (n - 1) : ℂ) *
            (v (n - 1) 0 + star (v (n - 1) 0)) * h1e
      have hdiv := congrArg (· / ((cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          (dII bPlus δPlus bMinus δMinus c (n - 1) : ℂ))) hmul
      rw [mul_div_cancel_left₀ _ (mul_ne_zero (hcne (n - 1)) (hdne (n - 1)))] at hdiv
      rw [hdiv]; ring
  · intro hrec n
    have hm (m : ℤ) := qMatB_mulVec_apply bPlus δPlus bMinus δMinus c m k (xiSeq v m)
    have hneg : -(Complex.I * k / 2) = -Complex.I * k / 2 := by ring
    have row0 (m : ℤ) : -(bII bPlus bMinus m : ℂ) * v m 0 - (bII bPlus bMinus m : ℂ) * v m 1 -
        (cII bPlus δPlus bMinus δMinus c (m - 1) : ℂ) * Complex.exp (-Complex.I * k / 2) *
          star (v (m - 1) 0) = 0 := by
      have eq0 := congrArg (fun x : Fin 3 → ℂ ↦ x 0) (hrec (m - 1))
      rw [(hm (m - 1)).1] at eq0
      simp only [xiSeq_zero, xiSeq_one, xiSeq_two, show m - 1 + 1 = m by omega] at eq0
      have hmul := congrArg (· * (bII bPlus bMinus m : ℂ)) eq0
      field_simp [hbne m] at hmul
      rw [hneg] at hmul
      linear_combination -hmul
    have row2 (m : ℤ) : -(cII bPlus δPlus bMinus δMinus c (m - 1) : ℂ) *
        Complex.exp (Complex.I * k / 2) * v (m - 1) 0 -
        (bII bPlus bMinus m : ℂ) * v m 1 - (bII bPlus bMinus m : ℂ) * star (v m 0) = 0 := by
      have eq1 := congrArg (fun x : Fin 3 → ℂ ↦ x 1) (hrec (m - 1))
      rw [(hm (m - 1)).2.1] at eq1
      simp only [xiSeq_zero, xiSeq_one, xiSeq_two, show m - 1 + 1 = m by omega] at eq1
      have hmul := congrArg (· * (bII bPlus bMinus m : ℂ)) eq1
      field_simp [hbne m] at hmul
      linear_combination -hmul
    refine ⟨row0 n, ?_, row2 n⟩
    have eq2 := congrArg (fun x : Fin 3 → ℂ ↦ x 2) (hrec (n + 1))
    rw [(hm (n + 1)).2.2] at eq2
    simp only [xiSeq_two, xiSeq_zero, xiSeq_one, show n + 1 + 1 = n + 2 by omega,
      show n + 1 - 1 = n by omega] at eq2
    have h0np1 := row0 (n + 1)
    have h2np1 := row2 (n + 1)
    simp only [show n + 1 - 1 = n by omega] at h0np1 h2np1
    have ha : (bII bPlus bMinus (n + 1) : ℂ) * (v (n + 1) 0 + v (n + 1) 1) =
        -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k / 2) *
          star (v n 0) := by linear_combination -h0np1
    have hb : (bII bPlus bMinus (n + 1) : ℂ) * (star (v (n + 1) 0) + v (n + 1) 1) =
        -(cII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k / 2) *
          v n 0 := by linear_combination -h2np1
    have hmul := congrArg (· * ((cII bPlus δPlus bMinus δMinus c n : ℂ) *
        (dII bPlus δPlus bMinus δMinus c n : ℂ))) eq2
    field_simp [hcne n, hdne n] at hmul
    rw [hneg] at hmul
    have h1 : Complex.exp (Complex.I * k / 2) * Complex.exp (-Complex.I * k / 2) = 1 :=
      cexp_half_mul_neg_half k
    have hmul2 : (cII bPlus δPlus bMinus δMinus c n : ℂ) *
        (dII bPlus δPlus bMinus δMinus c n : ℂ) * v (n + 2) 1 =
        -(cII bPlus δPlus bMinus δMinus c n : ℂ) * (bII bPlus bMinus n : ℂ) *
          (v n 0 + star (v n 0)) := by
      linear_combination hmul +
        (bII bPlus bMinus n : ℂ) * Complex.exp (Complex.I * k / 2) * ha +
        (bII bPlus bMinus n : ℂ) * Complex.exp (-Complex.I * k / 2) * hb -
        (cII bPlus δPlus bMinus δMinus c n : ℂ) * (bII bPlus bMinus n : ℂ) *
          (v n 0 + star (v n 0)) * h1
    have hcancel := mul_left_cancel₀ (hcne n) (by linear_combination hmul2 :
      (cII bPlus δPlus bMinus δMinus c n : ℂ) *
        ((dII bPlus δPlus bMinus δMinus c n : ℂ) * v (n + 2) 1) =
      (cII bPlus δPlus bMinus δMinus c n : ℂ) *
        (-(bII bPlus bMinus n : ℂ) * (v n 0 + star (v n 0))))
    linear_combination -hcancel

/-! ### 4. State reconstruction and Theorem `thm:ZeroEigenvalueII` -/

private def reconstructASite (k : ℝ) (χ : ℤ → Fin 3 → ℂ) (n : ℤ) : SiteVec :=
  let e := Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)
  WithLp.toLp 2 fun
    | (0 : Fin 6) => 0
    | 1 => 0
    | 2 => 0
    | 3 => e * (χ n 0 - χ n 2)
    | 4 => e * χ n 2
    | 5 => e * star (χ n 0 - χ n 2)

private def reconstructBSite (k : ℝ) (ξ : ℤ → Fin 3 → ℂ) (n : ℤ) : SiteVec :=
  let e := Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)
  WithLp.toLp 2 fun
    | (0 : Fin 6) => e * (ξ n 0 - ξ n 2)
    | 1 => e * ξ n 2
    | 2 => e * star (ξ n 0 - ξ n 2)
    | 3 => 0
    | 4 => 0
    | 5 => 0

private lemma norm_sq_reconstructASite (k : ℝ) (χ : ℤ → Fin 3 → ℂ) (n : ℤ) :
    ‖reconstructASite k χ n‖ ^ 2 ≤ 9 * ‖χ n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  have he : ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)‖ = 1 :=
    norm_cexp_I_mul_int_half n k
  have h0 : ‖reconstructASite k χ n 0‖ = 0 := by simp [reconstructASite]
  have h1 : ‖reconstructASite k χ n 1‖ = 0 := by simp [reconstructASite]
  have h2 : ‖reconstructASite k χ n 2‖ = 0 := by simp [reconstructASite]
  have h3 : ‖reconstructASite k χ n 3‖ ≤ 2 * ‖χ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * (χ n 0 - χ n 2)‖ ≤ _
    rw [norm_mul, he, one_mul]
    calc ‖χ n 0 - χ n 2‖ ≤ ‖χ n 0‖ + ‖χ n 2‖ := norm_sub_le _ _
      _ ≤ ‖χ n‖ + ‖χ n‖ := add_le_add (norm_le_pi_norm (χ n) 0) (norm_le_pi_norm (χ n) 2)
      _ = 2 * ‖χ n‖ := by ring
  have h4 : ‖reconstructASite k χ n 4‖ ≤ ‖χ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * χ n 2‖ ≤ _
    rw [norm_mul, he, one_mul]
    exact norm_le_pi_norm (χ n) 2
  have h5 : ‖reconstructASite k χ n 5‖ ≤ 2 * ‖χ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * star (χ n 0 - χ n 2)‖ ≤ _
    rw [norm_mul, he, one_mul, norm_star]
    calc ‖χ n 0 - χ n 2‖ ≤ ‖χ n 0‖ + ‖χ n 2‖ := norm_sub_le _ _
      _ ≤ ‖χ n‖ + ‖χ n‖ := add_le_add (norm_le_pi_norm (χ n) 0) (norm_le_pi_norm (χ n) 2)
      _ = 2 * ‖χ n‖ := by ring
  rw [h0, h1, h2]
  have hp3 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hp4 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hp5 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  linarith

private lemma norm_sq_reconstructBSite (k : ℝ) (ξ : ℤ → Fin 3 → ℂ) (n : ℤ) :
    ‖reconstructBSite k ξ n‖ ^ 2 ≤ 9 * ‖ξ n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  have he : ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2)‖ = 1 :=
    norm_cexp_I_mul_int_half n k
  have h3 : ‖reconstructBSite k ξ n 3‖ = 0 := by simp [reconstructBSite]
  have h4 : ‖reconstructBSite k ξ n 4‖ = 0 := by simp [reconstructBSite]
  have h5 : ‖reconstructBSite k ξ n 5‖ = 0 := by simp [reconstructBSite]
  have h0 : ‖reconstructBSite k ξ n 0‖ ≤ 2 * ‖ξ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * (ξ n 0 - ξ n 2)‖ ≤ _
    rw [norm_mul, he, one_mul]
    calc ‖ξ n 0 - ξ n 2‖ ≤ ‖ξ n 0‖ + ‖ξ n 2‖ := norm_sub_le _ _
      _ ≤ ‖ξ n‖ + ‖ξ n‖ := add_le_add (norm_le_pi_norm (ξ n) 0) (norm_le_pi_norm (ξ n) 2)
      _ = 2 * ‖ξ n‖ := by ring
  have h1 : ‖reconstructBSite k ξ n 1‖ ≤ ‖ξ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * ξ n 2‖ ≤ _
    rw [norm_mul, he, one_mul]
    exact norm_le_pi_norm (ξ n) 2
  have h2 : ‖reconstructBSite k ξ n 2‖ ≤ 2 * ‖ξ n‖ := by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * star (ξ n 0 - ξ n 2)‖ ≤ _
    rw [norm_mul, he, one_mul, norm_star]
    calc ‖ξ n 0 - ξ n 2‖ ≤ ‖ξ n 0‖ + ‖ξ n 2‖ := norm_sub_le _ _
      _ ≤ ‖ξ n‖ + ‖ξ n‖ := add_le_add (norm_le_pi_norm (ξ n) 0) (norm_le_pi_norm (ξ n) 2)
      _ = 2 * ‖ξ n‖ := by ring
  rw [h3, h4, h5]
  have hp0 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hp1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-- Reconstruct an $\widehat{R}(k)$-invariant $A$-mode `EdgeState` from $\chi : \mathbb{Z} \to
\mathbb{C}^3$ satisfying `IsConjSymmVec3` and $\ell^2$-summability. -/
def reconstructAII (k : ℝ) (χ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2) :
    EdgeState :=
  ⟨fun n ↦ reconstructASite k χ n, memℓp_edge_of_norm_sq_summable <|
    (hl2.mul_left 9).of_nonneg_of_le (fun _ ↦ by positivity) (norm_sq_reconstructASite k χ)⟩

/-- Reconstruct an $\widehat{R}(k)$-invariant $B$-mode `EdgeState` from $\xi : \mathbb{Z} \to
\mathbb{C}^3$ satisfying `IsConjSymmVec3` and $\ell^2$-summability. -/
def reconstructBII (k : ℝ) (ξ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2) :
    EdgeState :=
  ⟨fun n ↦ reconstructBSite k ξ n, memℓp_edge_of_norm_sq_summable <|
    (hl2.mul_left 9).of_nonneg_of_le (fun _ ↦ by positivity) (norm_sq_reconstructBSite k ξ)⟩

/-- Coordinatewise formula for the reconstructed $A$-mode state `reconstructAII`. -/
theorem reconstructAII_apply (k : ℝ) (χ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2)
    (n : ℤ) :
    (reconstructAII k χ hl2 n 0 = 0) ∧ (reconstructAII k χ hl2 n 1 = 0) ∧
    (reconstructAII k χ hl2 n 2 = 0) ∧
    (reconstructAII k χ hl2 n 3 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * (χ n 0 - χ n 2)) ∧
    (reconstructAII k χ hl2 n 4 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * χ n 2) ∧
    (reconstructAII k χ hl2 n 5 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * star (χ n 0 - χ n 2)) := by
  unfold reconstructAII reconstructASite
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Coordinatewise formula for the reconstructed $B$-mode state `reconstructBII`. -/
theorem reconstructBII_apply (k : ℝ) (ξ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2)
    (n : ℤ) :
    (reconstructBII k ξ hl2 n 0 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * (ξ n 0 - ξ n 2)) ∧
    (reconstructBII k ξ hl2 n 1 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * ξ n 2) ∧
    (reconstructBII k ξ hl2 n 2 =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) * star (ξ n 0 - ξ n 2)) ∧
    (reconstructBII k ξ hl2 n 3 = 0) ∧ (reconstructBII k ξ hl2 n 4 = 0) ∧
    (reconstructBII k ξ hl2 n 5 = 0) := by
  unfold reconstructBII reconstructBSite
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Phase reduction `vReduceII` recovers the $A$-sublattice amplitudes from `reconstructAII`. -/
theorem vReduceII_reconstructAII (k : ℝ) (χ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2)
    (n : ℤ) :
    (vReduceII k (reconstructAII k χ hl2) n 3 = χ n 0 - χ n 2) ∧
    (vReduceII k (reconstructAII k χ hl2) n 4 = χ n 2) ∧
    (vReduceII k (reconstructAII k χ hl2) n 5 = star (χ n 0 - χ n 2)) := by
  have ha := reconstructAII_apply k χ hl2 n
  have hexp : Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) *
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [vReduceII_apply, ha.2.2.2.1, ← mul_assoc, hexp, one_mul]
  · rw [vReduceII_apply, ha.2.2.2.2.1, ← mul_assoc, hexp, one_mul]
  · rw [vReduceII_apply, ha.2.2.2.2.2, ← mul_assoc, hexp, one_mul]

/-- Phase reduction `vReduceII` recovers the $B$-sublattice amplitudes from `reconstructBII`. -/
theorem vReduceII_reconstructBII (k : ℝ) (ξ : ℤ → Fin 3 → ℂ) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2)
    (n : ℤ) :
    (vReduceII k (reconstructBII k ξ hl2) n 0 = ξ n 0 - ξ n 2) ∧
    (vReduceII k (reconstructBII k ξ hl2) n 1 = ξ n 2) ∧
    (vReduceII k (reconstructBII k ξ hl2) n 2 = star (ξ n 0 - ξ n 2)) := by
  have ha := reconstructBII_apply k ξ hl2 n
  have hexp : Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2) *
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [vReduceII_apply, ha.1, ← mul_assoc, hexp, one_mul]
  · rw [vReduceII_apply, ha.2.1, ← mul_assoc, hexp, one_mul]
  · rw [vReduceII_apply, ha.2.2.1, ← mul_assoc, hexp, one_mul]

/-- When each $\chi_n$ satisfies `IsConjSymmVec3`, `reconstructAII` is
$\widehat{R}(k)$-invariant. -/
theorem typeIITimeRev_reconstructAII (k : ℝ) {χ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (χ n)) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2) :
    typeIITimeRev k (reconstructAII k χ hl2) = reconstructAII k χ hl2 := by
  rw [typeIITimeRev_eq_self_iff_vReduceII_A]
  · intro n
    have hv := vReduceII_reconstructAII k χ hl2 n
    exact ⟨by rw [hv.2.2, hv.1], by rw [hv.2.1]; exact (hsymm n).2⟩
  · intro n
    have ha := reconstructAII_apply k χ hl2 n
    exact ⟨ha.1, ha.2.1, ha.2.2.1⟩

/-- When each $\xi_n$ satisfies `IsConjSymmVec3`, `reconstructBII` is
$\widehat{R}(k)$-invariant. -/
theorem typeIITimeRev_reconstructBII (k : ℝ) {ξ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (ξ n)) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2) :
    typeIITimeRev k (reconstructBII k ξ hl2) = reconstructBII k ξ hl2 := by
  rw [typeIITimeRev_eq_self_iff_vReduceII_B]
  · intro n
    have hv := vReduceII_reconstructBII k ξ hl2 n
    exact ⟨by rw [hv.2.2, hv.1], by rw [hv.2.1]; exact (hsymm n).2⟩
  · intro n
    have ha := reconstructBII_apply k ξ hl2 n
    exact ⟨ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩

/-- Left-inverse property: `chiSeq ∘ vReduceII k` recovers $\chi$ from `reconstructAII` under
`IsConjSymmVec3`. -/
theorem chiSeq_vReduceII_reconstructAII (k : ℝ) {χ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (χ n)) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2) :
    chiSeq (vReduceII k (reconstructAII k χ hl2)) = χ := by
  ext n i
  have hv := vReduceII_reconstructAII k χ hl2 n
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [chiSeq_zero, hv.1, hv.2.1]; ring
  · rw [chiSeq_one, hv.1, hv.2.1, star_sub, (hsymm n).1, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (hsymm n).2]
    ring
  · rw [chiSeq_two, hv.2.1]

/-- Left-inverse property: `xiSeq ∘ vReduceII k` recovers $\xi$ from `reconstructBII` under
`IsConjSymmVec3`. -/
theorem xiSeq_vReduceII_reconstructBII (k : ℝ) {ξ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (ξ n)) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2) :
    xiSeq (vReduceII k (reconstructBII k ξ hl2)) = ξ := by
  ext n i
  have hv := vReduceII_reconstructBII k ξ hl2 n
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [xiSeq_zero, hv.1, hv.2.1]; ring
  · rw [xiSeq_one, hv.1, hv.2.1, star_sub, (hsymm n).1, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (hsymm n).2]
    ring
  · rw [xiSeq_two, hv.2.1]

private lemma summable_chiSeq_of_edge (k : ℝ) (w : EdgeState) :
    Summable fun n ↦ ‖chiSeq (vReduceII k w) n‖ ^ 2 := by
  refine ((lp_summable_norm_sq w).mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) ?_
  intro n
  have hn : ‖chiSeq (vReduceII k w) n‖ ≤ 2 * ‖w n‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hv : ∀ j : Fin 6, ‖vReduceII k w n j‖ ≤ ‖w n‖ := fun j ↦ by
      rw [vReduceII_apply, norm_mul, show ‖Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2)‖ =
        1 by simpa using norm_cexp_I_mul_int_half (-n) k, one_mul]
      exact PiLp.norm_apply_le (w n) j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [chiSeq_zero]
      linarith [norm_add_le (vReduceII k w n 3) (vReduceII k w n 4), hv 3, hv 4]
    · rw [chiSeq_one]
      have hns : ‖star (vReduceII k w n 3)‖ ≤ ‖w n‖ := by simpa using hv 3
      linarith [norm_add_le (star (vReduceII k w n 3)) (vReduceII k w n 4), hns, hv 4]
    · rw [chiSeq_two]
      linarith [hv 4, norm_nonneg (w n)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  linarith

private lemma summable_xiSeq_of_edge (k : ℝ) (w : EdgeState) :
    Summable fun n ↦ ‖xiSeq (vReduceII k w) n‖ ^ 2 := by
  refine ((lp_summable_norm_sq w).mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) ?_
  intro n
  have hn : ‖xiSeq (vReduceII k w) n‖ ≤ 2 * ‖w n‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hv : ∀ j : Fin 6, ‖vReduceII k w n j‖ ≤ ‖w n‖ := fun j ↦ by
      rw [vReduceII_apply, norm_mul, show ‖Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ) / 2)‖ =
        1 by simpa using norm_cexp_I_mul_int_half (-n) k, one_mul]
      exact PiLp.norm_apply_le (w n) j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [xiSeq_zero]
      linarith [norm_add_le (vReduceII k w n 0) (vReduceII k w n 1), hv 0, hv 1]
    · rw [xiSeq_one]
      have hns : ‖star (vReduceII k w n 0)‖ ≤ ‖w n‖ := by simpa using hv 0
      linarith [norm_add_le (star (vReduceII k w n 0)) (vReduceII k w n 1), hns, hv 1]
    · rw [xiSeq_two]
      linarith [hv 1, norm_nonneg (w n)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  linarith

private lemma reconstructAII_ne_zero_iff (k : ℝ) {χ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (χ n)) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2) :
    reconstructAII k χ hl2 ≠ 0 ↔ χ ≠ 0 := by
  constructor
  · intro hw h0
    subst h0
    apply hw
    ext n j
    have ha := reconstructAII_apply k 0 hl2 n
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha]
  · intro hχ h0
    apply hχ
    rw [← chiSeq_vReduceII_reconstructAII k hsymm hl2, h0]
    ext n i
    fin_cases i <;> simp [vReduceII_apply]

private lemma reconstructBII_ne_zero_iff (k : ℝ) {ξ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (ξ n)) (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2) :
    reconstructBII k ξ hl2 ≠ 0 ↔ ξ ≠ 0 := by
  constructor
  · intro hw h0
    subst h0
    apply hw
    ext n j
    have ha := reconstructBII_apply k 0 hl2 n
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha]
  · intro hξ h0
    apply hξ
    rw [← xiSeq_vReduceII_reconstructBII k hsymm hl2, h0]
    ext n i
    fin_cases i <;> simp [vReduceII_apply]

/-- `reconstructAII k χ` belongs to `kerIISubA` iff $\chi$ satisfies `CondAII`. -/
theorem reconstructAII_mem_kerIISubA_iff {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) {χ : ℤ → Fin 3 → ℂ}
    (hsymm : ∀ n : ℤ, IsConjSymmVec3 (χ n)) (hl2 : Summable fun n ↦ ‖χ n‖ ^ 2) :
    reconstructAII k χ hl2 ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ) ↔
      CondAII bPlus δPlus bMinus δMinus c (k : ℂ) χ := by
  let w := reconstructAII k χ hl2
  have hfix := typeIITimeRev_reconstructAII k hsymm hl2
  have hsupp : ∀ n : ℤ, w n 0 = 0 ∧ w n 1 = 0 ∧ w n 2 = 0 := fun n ↦
    let ha := reconstructAII_apply k χ hl2 n
    ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have hB : SolvesZeroIIEdgeRB bPlus δPlus bMinus δMinus c (k : ℂ) (vReduceII k w) := by
    rw [solvesZeroIIEdgeRB_iff]
    intro n
    have h0 := (hsupp n).1; have h1 := (hsupp n).2.1
    have h0m := (hsupp (n - 1)).1; have h1p := (hsupp (n + 2)).2.1
    simp [vReduceII_apply, h0, h1, h0m, h1p]
  have hker : hamII bPlus δPlus bMinus δMinus c (k : ℂ) w = 0 ↔
      w ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap := Iff.rfl
  rw [mem_kerIISubA_iff, and_iff_left hsupp, hker,
    mem_ker_hamII_iff_solvesZeroIIEdgeR bPlus δPlus bMinus δMinus c k hfix,
    solvesZeroIIEdgeR_iff, and_iff_left hB,
    solvesZeroIIEdgeRA_iff_qMatA hbP hbeP hbM hbeM hc (k : ℂ),
    chiSeq_vReduceII_reconstructAII k hsymm hl2,
    condAII_iff_forall_qMatA hbP hbeP hbM hbeM hc hcos χ]

/-- `reconstructBII k ξ` belongs to `kerIISubB` iff $\xi$ satisfies `CondBII`. -/
theorem reconstructBII_mem_kerIISubB_iff {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    {ξ : ℤ → Fin 3 → ℂ} (hsymm : ∀ n : ℤ, IsConjSymmVec3 (ξ n))
    (hl2 : Summable fun n ↦ ‖ξ n‖ ^ 2) :
    reconstructBII k ξ hl2 ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ) ↔
      CondBII bPlus δPlus bMinus δMinus c (k : ℂ) ξ := by
  let w := reconstructBII k ξ hl2
  have hfix := typeIITimeRev_reconstructBII k hsymm hl2
  have hsupp : ∀ n : ℤ, w n 3 = 0 ∧ w n 4 = 0 ∧ w n 5 = 0 := fun n ↦
    let ha := reconstructBII_apply k ξ hl2 n
    ⟨ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩
  have hA : SolvesZeroIIEdgeRA bPlus δPlus bMinus δMinus c (k : ℂ) (vReduceII k w) := by
    rw [solvesZeroIIEdgeRA_iff]
    intro n
    have h3 := (hsupp n).1; have h4 := (hsupp n).2.1
    have h3p := (hsupp (n + 1)).1; have h4m := (hsupp (n - 2)).2.1
    simp [vReduceII_apply, h3, h4, h3p, h4m]
  have hker : hamII bPlus δPlus bMinus δMinus c (k : ℂ) w = 0 ↔
      w ∈ LinearMap.ker (hamII bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap := Iff.rfl
  rw [mem_kerIISubB_iff, and_iff_left hsupp, hker,
    mem_ker_hamII_iff_solvesZeroIIEdgeR bPlus δPlus bMinus δMinus c k hfix,
    solvesZeroIIEdgeR_iff, and_iff_right hA,
    solvesZeroIIEdgeRB_iff_qMatB hbP hbeP hbM hbeM hc (k : ℂ),
    xiSeq_vReduceII_reconstructBII k hsymm hl2,
    condBII_iff_forall_qMatB]

/-- An $\widehat{R}(k)$-invariant state in `kerIISubA` produces an $\ell^2$
conjugate-symmetric solution `chiSeq (vReduceII k w)` of `CondAII`. -/
theorem mem_kerIISubA_fixed_to_condAII {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) {w : EdgeState}
    (hw : w ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ)) (hfix : typeIITimeRev k w = w) :
    (∀ n : ℤ, IsConjSymmVec3 (chiSeq (vReduceII k w) n)) ∧
      Summable (fun n ↦ ‖chiSeq (vReduceII k w) n‖ ^ 2) ∧
      CondAII bPlus δPlus bMinus δMinus c (k : ℂ) (chiSeq (vReduceII k w)) := by
  rw [mem_kerIISubA_iff] at hw
  have hvs := (typeIITimeRev_eq_self_iff_vReduceII_A k w hw.2).mp hfix
  have hsol := ((solvesZeroIIEdgeR_iff _ _ _ _ _ _ _).mp
    ((mem_ker_hamII_iff_solvesZeroIIEdgeR bPlus δPlus bMinus δMinus c k hfix).mp hw.1)).1
  refine ⟨fun n ↦ isConjSymmVec3_chiSeq n (hvs n).2, summable_chiSeq_of_edge k w, ?_⟩
  rw [condAII_iff_forall_qMatA hbP hbeP hbM hbeM hc hcos,
    ← solvesZeroIIEdgeRA_iff_qMatA hbP hbeP hbM hbeM hc (k : ℂ)]
  exact hsol

/-- An $\widehat{R}(k)$-invariant state in `kerIISubB` produces an $\ell^2$
conjugate-symmetric solution `xiSeq (vReduceII k w)` of `CondBII`. -/
theorem mem_kerIISubB_fixed_to_condBII {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    {w : EdgeState} (hw : w ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ))
    (hfix : typeIITimeRev k w = w) :
    (∀ n : ℤ, IsConjSymmVec3 (xiSeq (vReduceII k w) n)) ∧
      Summable (fun n ↦ ‖xiSeq (vReduceII k w) n‖ ^ 2) ∧
      CondBII bPlus δPlus bMinus δMinus c (k : ℂ) (xiSeq (vReduceII k w)) := by
  rw [mem_kerIISubB_iff] at hw
  have hvs := (typeIITimeRev_eq_self_iff_vReduceII_B k w hw.2).mp hfix
  have hsol := ((solvesZeroIIEdgeR_iff _ _ _ _ _ _ _).mp
    ((mem_ker_hamII_iff_solvesZeroIIEdgeR bPlus δPlus bMinus δMinus c k hfix).mp hw.1)).2
  refine ⟨fun n ↦ isConjSymmVec3_xiSeq n (hvs n).2, summable_xiSeq_of_edge k w, ?_⟩
  rw [condBII_iff_forall_qMatB, ← solvesZeroIIEdgeRB_iff_qMatB hbP hbeP hbM hbeM hc (k : ℂ)]
  exact hsol

/-- **Theorem `thm:ZeroEigenvalueII` ($A$-mode):** existence of a nonzero $A$-mode zero-energy
edge state at $\cos(k/2) \ne 0$ (e.g. $k \in (-\pi, \pi)$) is equivalent to existence of a nonzero
$\ell^2$ conjugate-symmetric solution $\chi$ of `eqn:CondAII`. -/
theorem thm_ZeroEigenvalueII_A {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0)
    (hcos : Real.cos (k / 2) ≠ 0) :
    (∃ χ : ℤ → Fin 3 → ℂ, χ ≠ 0 ∧ (∀ n : ℤ, IsConjSymmVec3 (χ n)) ∧
      Summable (fun n ↦ ‖χ n‖ ^ 2) ∧ CondAII bPlus δPlus bMinus δMinus c (k : ℂ) χ) ↔
    (∃ w ∈ kerIISubA bPlus δPlus bMinus δMinus c (k : ℂ), w ≠ 0) := by
  constructor
  · rintro ⟨χ, hne, hsymm, hl2, hcond⟩
    refine ⟨reconstructAII k χ hl2, ?_, (reconstructAII_ne_zero_iff k hsymm hl2).mpr hne⟩
    exact (reconstructAII_mem_kerIISubA_iff hbP hbeP hbM hbeM hc hcos hsymm hl2).mpr hcond
  · rintro ⟨w, hw, hne⟩
    obtain ⟨w₀, hw₀, hne₀, hfix₀, _⟩ :=
      (exists_fixed_typeIITimeRev_of_mem_kerII bPlus δPlus bMinus δMinus c k).1 w hw hne
    obtain ⟨hsymm, hl2, hcond⟩ :=
      mem_kerIISubA_fixed_to_condAII hbP hbeP hbM hbeM hc hcos hw₀ hfix₀
    have hχne : chiSeq (vReduceII k w₀) ≠ 0 := by
      intro h0
      apply hne₀
      ext n j
      have hsupp := ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hw₀).2 n
      have hvs := ((typeIITimeRev_eq_self_iff_vReduceII_A k w₀
        (fun m ↦ ((mem_kerIISubA_iff _ _ _ _ _ _ _).mp hw₀).2 m)).mp hfix₀) n
      have hχ0 := congrFun (congrFun h0 n)
      have hv4 : vReduceII k w₀ n 4 = 0 := by
        have h2 := hχ0 2; rw [chiSeq_two] at h2; exact h2
      have hv3 : vReduceII k w₀ n 3 = 0 := by
        have h0' := hχ0 0; rw [chiSeq_zero, hv4, add_zero] at h0'; exact h0'
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsupp.1
      · exact hsupp.2.1
      · exact hsupp.2.2
      · rw [eq_exp_mul_vReduceII k w₀ n 3, hv3, mul_zero]; rfl
      · rw [eq_exp_mul_vReduceII k w₀ n 4, hv4, mul_zero]; rfl
      · rw [eq_exp_mul_vReduceII k w₀ n 5, hvs.1, hv3, star_zero, mul_zero]; rfl
    exact ⟨chiSeq (vReduceII k w₀), hχne, hsymm, hl2, hcond⟩

/-- **Theorem `thm:ZeroEigenvalueII` ($B$-mode):** existence of a nonzero $B$-mode zero-energy
edge state is equivalent to existence of a nonzero $\ell^2$ conjugate-symmetric solution $\xi$ of
`eqn:CondBII`. -/
theorem thm_ZeroEigenvalueII_B {bPlus δPlus bMinus δMinus c k : ℝ} (hbP : bPlus ≠ 0)
    (hbeP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbeM : bMinus + δMinus ≠ 0) (hc : c ≠ 0) :
    (∃ ξ : ℤ → Fin 3 → ℂ, ξ ≠ 0 ∧ (∀ n : ℤ, IsConjSymmVec3 (ξ n)) ∧
      Summable (fun n ↦ ‖ξ n‖ ^ 2) ∧ CondBII bPlus δPlus bMinus δMinus c (k : ℂ) ξ) ↔
    (∃ w ∈ kerIISubB bPlus δPlus bMinus δMinus c (k : ℂ), w ≠ 0) := by
  constructor
  · rintro ⟨ξ, hne, hsymm, hl2, hcond⟩
    refine ⟨reconstructBII k ξ hl2, ?_, (reconstructBII_ne_zero_iff k hsymm hl2).mpr hne⟩
    exact (reconstructBII_mem_kerIISubB_iff hbP hbeP hbM hbeM hc hsymm hl2).mpr hcond
  · rintro ⟨w, hw, hne⟩
    obtain ⟨w₀, hw₀, hne₀, hfix₀, _⟩ :=
      (exists_fixed_typeIITimeRev_of_mem_kerII bPlus δPlus bMinus δMinus c k).2 w hw hne
    obtain ⟨hsymm, hl2, hcond⟩ :=
      mem_kerIISubB_fixed_to_condBII hbP hbeP hbM hbeM hc hw₀ hfix₀
    have hξne : xiSeq (vReduceII k w₀) ≠ 0 := by
      intro h0
      apply hne₀
      ext n j
      have hsupp := ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hw₀).2 n
      have hvs := ((typeIITimeRev_eq_self_iff_vReduceII_B k w₀
        (fun m ↦ ((mem_kerIISubB_iff _ _ _ _ _ _ _).mp hw₀).2 m)).mp hfix₀) n
      have hξ0 := congrFun (congrFun h0 n)
      have hv1 : vReduceII k w₀ n 1 = 0 := by
        have h2 := hξ0 2; rw [xiSeq_two] at h2; exact h2
      have hv0 : vReduceII k w₀ n 0 = 0 := by
        have h0' := hξ0 0; rw [xiSeq_zero, hv1, add_zero] at h0'; exact h0'
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eq_exp_mul_vReduceII k w₀ n 0, hv0, mul_zero]; rfl
      · rw [eq_exp_mul_vReduceII k w₀ n 1, hv1, mul_zero]; rfl
      · rw [eq_exp_mul_vReduceII k w₀ n 2, hvs.1, hv0, star_zero, mul_zero]; rfl
      · exact hsupp.1
      · exact hsupp.2.1
      · exact hsupp.2.2
    exact ⟨xiSeq (vReduceII k w₀), hξne, hsymm, hl2, hcond⟩

end Papers.arxiv_2504_09565

end
