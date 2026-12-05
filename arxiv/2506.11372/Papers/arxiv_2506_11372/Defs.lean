module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Core Definitions for $\ell_1^2 - \eta \ell_2^2$ Sparse Regularization

Shared definitions and foundational API for the formalization of Long Li and Liang Ding,
"$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery" (`arXiv:2506.11372`).

## Main declarations

* `stdBasis`: standard orthonormal basis vector $e_i \in \ell_2(\mathbb{N}, \mathbb{R})$.
* `l1Norm`: extended $\ell_1$-norm $\|x\|_{\ell_1} \in [0, \infty]$ on
  $\ell_2(\mathbb{N}, \mathbb{R})$.
* `regEta`, `regAlphaBeta`: nonconvex penalty functionals
  $\mathcal{R}_\eta(x) = \|x\|_{\ell_1}^2 - \eta \|x\|_{\ell_2}^2$ and
  $\mathcal{R}_{\alpha,\beta}(x) = \alpha \|x\|_{\ell_1}^2 - \beta \|x\|_{\ell_2}^2$.
* `tikhonovObj`, `IsTikhonovMinimizer`: Tikhonov objective $\mathcal{J}_{\alpha,\beta}^\delta$
  and its minimizers.
* `IsRegMinimumSolution`: $\mathcal{R}_\eta$-minimum solution $x^\dagger$ to $Ax = y$.
* `supportSet`, `IsSparse`, `l0Norm`, `IsSSparse`, `exists_min_abs_on_support`:
  sparsity, support set $\mathcal{I}(x^\dagger)$, $\ell_0$-count, and positive support floor.
* `SatisfiesSourceCondition`: range source condition $e_i \in \mathcal{R}(A^*)$ for
  $i \in \mathcal{I}(x^\dagger)$.
* `erealL1Sq`, `erealAlphaL1Sq`, `smoothObj`, `smoothGrad`, `surrogateObj`,
  `l1BallL2`, `l1BallFin`: extended-real squared $\ell_1$-norm, smooth data-fidelity minus
  quadratic part, its gradient, surrogate functional $\mathcal{S}_{\beta,\gamma}$, and
  $\ell_1$-balls in $\ell_2$ and $\mathbb{R}^n$.

## Source correspondence

Compiled source `l12-l22.tex` (`arXiv:2506.11372`):
* Eq. `\eqref{equ1.4}`, `\eqref{equ1.5}`, `\eqref{equ2.1}`: `regEta`, `regAlphaBeta`,
  `tikhonovObj`, `IsTikhonovMinimizer`.
* Definition `\label{def2.1}`: `IsRegMinimumSolution`.
* Definitions `\label{def2.2}`, `\label{def2.3}` and Remark `\label{rem2.4}`:
  `supportSet`, `IsSparse`, `l0Norm`, `IsSSparse`, `exists_min_abs_on_support`.
* Assumption 3.6: `SatisfiesSourceCondition`.
* Eq. `\eqref{equ4.7}`, `\eqref{equ5.2}`, `\eqref{equ5.5}`:
  `erealL1Sq`, `erealAlphaL1Sq`, `smoothObj`, `smoothGrad`, `surrogateObj`,
  `l1BallL2`, `l1BallFin`.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Standard basis and extended $\ell_1$-norm on $\ell_2(\mathbb{N}, \mathbb{R})$ -/

/-- The $i$-th standard orthonormal basis vector $e_i \in \ell_2(\mathbb{N}, \mathbb{R})$. -/
def stdBasis (i : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 i (1 : ℝ)

/-- Definitional expansion of `stdBasis`. -/
theorem stdBasis_def (i : ℕ) : stdBasis i = lp.single 2 i (1 : ℝ) := by rfl

@[simp]
theorem stdBasis_apply (i j : ℕ) : stdBasis i j = if j = i then 1 else 0 := by
  classical
  rw [stdBasis_def, lp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

@[simp]
theorem norm_stdBasis (i : ℕ) : ‖stdBasis i‖ = 1 := by
  rw [stdBasis_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

@[simp]
theorem enorm_stdBasis (i : ℕ) : ‖stdBasis i‖ₑ = 1 := by
  rw [← ofReal_norm, norm_stdBasis, ENNReal.ofReal_one]

@[simp]
theorem inner_stdBasis_left (i : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪stdBasis i, x⟫ = x i := by
  rw [stdBasis_def, lp.inner_single_left]
  simp

@[simp]
theorem inner_stdBasis_right (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    ⟪x, stdBasis i⟫ = x i := by
  rw [stdBasis_def, lp.inner_single_right]
  simp

theorem stdBasis_ne_zero (i : ℕ) : stdBasis i ≠ 0 := by
  intro h
  have h1 := norm_stdBasis i
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Extended $\ell_1$-norm $\|x\|_{\ell_1} = \sum_{i \in \mathbb{N}} |x_i| \in [0, \infty]$
for $x \in \ell_2(\mathbb{N}, \mathbb{R})$. -/
def l1Norm (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ≥0∞ :=
  ∑' i : ℕ, ‖x i‖ₑ

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l1Norm x = ∑' i : ℕ, ‖x i‖ₑ := by rfl

@[simp]
theorem l1Norm_zero : l1Norm 0 = 0 := by
  simp [l1Norm_def]

@[simp]
theorem l1Norm_neg (x : lp (fun _ : ℕ ↦ ℝ) 2) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

theorem l1Norm_smul (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l1Norm (c • x) = ‖c‖ₑ * l1Norm x := by
  simp only [l1Norm_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eNorm_mul,
    ENNReal.tsum_mul_left]

theorem l1Norm_add_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, lp.coeFn_add, Pi.add_apply]
  calc ∑' i : ℕ, ‖x i + y i‖ₑ
      ≤ ∑' i : ℕ, (‖x i‖ₑ + ‖y i‖ₑ) := tsum_le_tsum (fun i ↦ eNorm_add_le _ _)
    _ = (∑' i : ℕ, ‖x i‖ₑ) + ∑' i : ℕ, ‖y i‖ₑ := tsum_add

theorem l1Norm_sub_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add_le x (-y)).trans_eq (by rw [l1Norm_neg])

theorem enorm_apply_le_l1Norm (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    ‖x i‖ₑ ≤ l1Norm x := by
  rw [l1Norm_def]
  exact le_tsum (fun j ↦ ‖x j‖ₑ) i

theorem l1Norm_ne_top_iff_summable (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l1Norm x ≠ ⊤ ↔ Summable fun i : ℕ ↦ |x i| := by
  rw [l1Norm_def]
  have h : (fun i : ℕ ↦ ‖x i‖ₑ) = fun i : ℕ ↦ ENNReal.ofReal |x i| := by
    ext i; rw [← ofReal_norm, Real.norm_eq_abs]
  rw [h]
  constructor
  · intro hne
    refine summable_of_sum_le (c := (∑' i : ℕ, ENNReal.ofReal |x i|).toReal)
      (fun i ↦ abs_nonneg (x i)) fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ i ∈ s, |x i|) ≤ ∑' i : ℕ, ENNReal.ofReal |x i| := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)]
      exact sum_le_tsum s
    have h2 := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))] at h2
  · intro hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ abs_nonneg (x i)) hsum]
    exact ENNReal.ofReal_ne_top

theorem toReal_l1Norm_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (l1Norm x).toReal = ∑' i : ℕ, |x i| := by
  by_cases hsum : Summable fun i : ℕ ↦ |x i|
  · have h : l1Norm x = ENNReal.ofReal (∑' i : ℕ, |x i|) := by
      rw [l1Norm_def, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ abs_nonneg (x i)) hsum]
      exact tsum_congr fun i ↦ by rw [← ofReal_norm, Real.norm_eq_abs]
    rw [h, ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ abs_nonneg (x i))]
  · have htop : l1Norm x = ⊤ := not_ne_iff.mp (mt (l1Norm_ne_top_iff_summable x).mp hsum)
    rw [htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hsum]

theorem enorm_le_l1Norm (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖x‖ₑ ≤ l1Norm x := by
  by_cases h : l1Norm x = ⊤
  · rw [h]; exact le_top
  · have hsum : Summable fun i : ℕ ↦ ‖x i‖ := by
      simpa [Real.norm_eq_abs] using (l1Norm_ne_top_iff_summable x).mp h
    have hle : ‖x‖ ≤ ∑' i : ℕ, ‖x i‖ := lp.norm_le_tsum_norm x hsum
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (∑' i : ℕ, ‖x i‖) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (l1Norm x).toReal := by
          congr 1; rw [toReal_l1Norm_eq_tsum]; simp only [Real.norm_eq_abs]
      _ = l1Norm x := ENNReal.ofReal_toReal h

theorem norm_le_toReal_l1Norm {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    ‖x‖ ≤ (l1Norm x).toReal := by
  have h := ENNReal.toReal_mono hx (enorm_le_l1Norm x)
  rwa [toReal_eNorm] at h

theorem abs_apply_le_toReal_l1Norm {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) (i : ℕ) :
    |x i| ≤ (l1Norm x).toReal := by
  have h := ENNReal.toReal_mono hx (enorm_apply_le_l1Norm x i)
  rwa [toReal_eNorm, Real.norm_eq_abs] at h

@[simp]
theorem l1Norm_eq_zero_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) : l1Norm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, l1Norm_zero]⟩
  ext i
  have hi : ‖x i‖ₑ = 0 := le_antisymm (h ▸ enorm_apply_le_l1Norm x i) (bot_le)
  simpa using hi

@[simp]
theorem l1Norm_stdBasis (i : ℕ) : l1Norm (stdBasis i) = 1 := by
  classical
  rw [l1Norm_def]
  have h : (fun j : ℕ ↦ ‖stdBasis i j‖ₑ) = fun j ↦ if j = i then (1 : ℝ≥0∞) else 0 := by
    ext j
    rw [stdBasis_apply]
    split_ifs <;> simp
  rw [h, tsum_ite_eq]

theorem l1Norm_single (i : ℕ) (a : ℝ) : l1Norm (lp.single 2 i a) = ‖a‖ₑ := by
  have h : lp.single 2 i a = a • stdBasis i := by
    ext j; classical
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply, lp.single_apply]
    split_ifs with hji
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [h, l1Norm_smul, l1Norm_stdBasis, mul_one]

theorem l1Norm_eq_add_sub_single (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    l1Norm x = ‖x i‖ₑ + l1Norm (x - x i • stdBasis i) := by
  rw [l1Norm_def, l1Norm_def]
  have hsplit := tsum_eq_add_tsum_ite (f := fun j : ℕ ↦ ‖x j‖ₑ) i
  rw [hsplit]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
  split_ifs with hji
  · subst hji; simp
  · simp

theorem norm_sq_eq_sq_add_sub_single (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    ‖x‖ ^ 2 = (x i) ^ 2 + ‖x - x i • stdBasis i‖ ^ 2 := by
  have h := norm_sub_sq_real x (x i • stdBasis i)
  rw [real_inner_smul_right, inner_stdBasis_right, norm_smul, norm_stdBasis, mul_one,
    Real.norm_eq_abs, sq_abs] at h
  linarith

theorem hasSum_sq_norm (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun i : ℕ ↦ (x i) ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) x x
  simpa only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, sq] using h

theorem summable_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun i : ℕ ↦ (x i) ^ 2 :=
  (hasSum_sq_norm x).summable

theorem tsum_sq_eq_norm_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∑' i : ℕ, (x i) ^ 2 = ‖x‖ ^ 2 :=
  (hasSum_sq_norm x).tsum_eq

/-! ### Regularization functionals $\mathcal{R}_\eta$, $\mathcal{R}_{\alpha,\beta}$ and
Tikhonov objective $\mathcal{J}_{\alpha,\beta}^\delta$ -/

/-- The normalized nonconvex regularization penalty
$\mathcal{R}_\eta(x) = \|x\|_{\ell_1}^2 - \eta \|x\|_{\ell_2}^2 \in [0, \infty]$. -/
def regEta (η : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ≥0∞ :=
  (l1Norm x) ^ 2 - ENNReal.ofReal η * ‖x‖ₑ ^ 2

/-- Definitional expansion of `regEta`. -/
theorem regEta_def (η : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regEta η x = (l1Norm x) ^ 2 - ENNReal.ofReal η * ‖x‖ₑ ^ 2 := by rfl

@[simp]
theorem regEta_zero (η : ℝ) : regEta η 0 = 0 := by
  simp [regEta_def]

@[simp]
theorem regEta_neg (η : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : regEta η (-x) = regEta η x := by
  simp [regEta_def]

/-- The two-parameter nonconvex regularization penalty
$\mathcal{R}_{\alpha,\beta}(x) = \alpha \|x\|_{\ell_1}^2 - \beta \|x\|_{\ell_2}^2$. -/
def regAlphaBeta (α β : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ≥0∞ :=
  ENNReal.ofReal α * (l1Norm x) ^ 2 - ENNReal.ofReal β * ‖x‖ₑ ^ 2

/-- Definitional expansion of `regAlphaBeta`. -/
theorem regAlphaBeta_def (α β : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regAlphaBeta α β x = ENNReal.ofReal α * (l1Norm x) ^ 2 - ENNReal.ofReal β * ‖x‖ₑ ^ 2 := by
  rfl

@[simp]
theorem regAlphaBeta_zero (α β : ℝ) : regAlphaBeta α β 0 = 0 := by
  simp [regAlphaBeta_def]

@[simp]
theorem regAlphaBeta_neg (α β : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regAlphaBeta α β (-x) = regAlphaBeta α β x := by
  simp [regAlphaBeta_def]

theorem regAlphaBeta_eq_mul_regEta {α : ℝ} (hα : 0 < α) (β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regAlphaBeta α β x = ENNReal.ofReal α * regEta (β / α) x := by
  rw [regAlphaBeta_def, regEta_def, ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  congr 1
  rw [← mul_assoc, ← ENNReal.ofReal_mul hα.le, mul_div_cancel₀ _ hα.ne']

theorem regEta_ne_top_iff (η : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regEta η x ≠ ⊤ ↔ l1Norm x ≠ ⊤ := by
  rw [regEta_def]
  have hfin : ENNReal.ofReal η * ‖x‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
  constructor
  · intro h htop
    rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.top_sub hfin] at h
    exact h rfl
  · intro h
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top h) tsub_le_self

theorem regAlphaBeta_ne_top_iff {α : ℝ} (hα : 0 < α) (β : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regAlphaBeta α β x ≠ ⊤ ↔ l1Norm x ≠ ⊤ := by
  rw [regAlphaBeta_def]
  have hfin : ENNReal.ofReal β * ‖x‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
  constructor
  · intro h htop
    rw [htop, ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne', ENNReal.top_sub hfin] at h
    exact h rfl
  · intro h
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top h)) tsub_le_self

theorem toReal_regEta {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    (regEta η x).toReal = (l1Norm x).toReal ^ 2 - η * ‖x‖ ^ 2 := by
  have hle : ENNReal.ofReal η * ‖x‖ₑ ^ 2 ≤ (l1Norm x) ^ 2 := by
    calc ENNReal.ofReal η * ‖x‖ₑ ^ 2
        ≤ 1 * (l1Norm x) ^ 2 := by
          gcongr
          · exact ENNReal.ofReal_le_one.mpr hη1
          · exact enorm_le_l1Norm x
      _ = (l1Norm x) ^ 2 := one_mul _
  rw [regEta_def, ENNReal.toReal_sub_of_le hle (ENNReal.pow_ne_top hx),
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0,
    ENNReal.toReal_pow, toReal_eNorm]

theorem toReal_regAlphaBeta {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    (regAlphaBeta α β x).toReal = α * (l1Norm x).toReal ^ 2 - β * ‖x‖ ^ 2 := by
  have hα : 0 ≤ α := hβ.trans hβα
  have hle : ENNReal.ofReal β * ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal α * (l1Norm x) ^ 2 := by
    gcongr
    exact enorm_le_l1Norm x
  rw [regAlphaBeta_def, ENNReal.toReal_sub_of_le hle
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hx)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα,
    ENNReal.toReal_ofReal hβ, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm]

theorem one_sub_mul_norm_sq_le_regEta {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ENNReal.ofReal (1 - η) * ‖x‖ₑ ^ 2 ≤ regEta η x := by
  by_cases hx : l1Norm x = ⊤
  · rw [regEta_def, hx, ENNReal.top_pow two_ne_zero,
      ENNReal.top_sub (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top))]
    exact le_top
  · have h1 : (1 - η) * ‖x‖ ^ 2 ≤ (l1Norm x).toReal ^ 2 - η * ‖x‖ ^ 2 := by
      have hnorm : ‖x‖ ^ 2 ≤ (l1Norm x).toReal ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (norm_le_toReal_l1Norm hx) 2
      nlinarith
    have hreg : regEta η x = ENNReal.ofReal ((l1Norm x).toReal ^ 2 - η * ‖x‖ ^ 2) := by
      rw [← toReal_regEta hη0 hη1 hx, ENNReal.ofReal_toReal ((regEta_ne_top_iff η x).mpr hx)]
    rw [hreg, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hη1)]
    exact ENNReal.ofReal_le_ofReal h1

theorem sub_mul_l1Norm_sq_le_regAlphaBeta {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ENNReal.ofReal (α - β) * (l1Norm x) ^ 2 ≤ regAlphaBeta α β x := by
  by_cases hx : l1Norm x = ⊤
  · by_cases hlt : β < α
    · rw [regAlphaBeta_def, hx, ENNReal.top_pow two_ne_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_lt hβ hlt)).ne',
        ENNReal.top_sub (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.pow_ne_top eNorm_ne_top))]
      exact le_top
    · have heq : α = β := le_antisymm (not_lt.mp hlt) hβα
      rw [heq, sub_self, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
  · have h1 : (α - β) * (l1Norm x).toReal ^ 2 ≤ α * (l1Norm x).toReal ^ 2 - β * ‖x‖ ^ 2 := by
      have hnorm : ‖x‖ ^ 2 ≤ (l1Norm x).toReal ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) (norm_le_toReal_l1Norm hx) 2
      nlinarith
    have hreg : regAlphaBeta α β x = ENNReal.ofReal (α * (l1Norm x).toReal ^ 2 - β * ‖x‖ ^ 2) := by
      rw [← toReal_regAlphaBeta hβ hβα hx, ENNReal.ofReal_toReal]
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hx)) tsub_le_self
    have hlhs : ENNReal.ofReal (α - β) * (l1Norm x) ^ 2 =
        ENNReal.ofReal ((α - β) * (l1Norm x).toReal ^ 2) := by
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hβα), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx]
    rw [hlhs, hreg]
    exact ENNReal.ofReal_le_ofReal h1

section TikhonovDefs

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The regularized Tikhonov objective functional
$\mathcal{J}_{\alpha,\beta}^\delta(x) = \frac{1}{q} \|Ax - y^\delta\|_Y^q +
  \mathcal{R}_{\alpha,\beta}(x) \in [0, \infty]$. -/
def tikhonovObj (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q α β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / q * ‖A x - y‖ ^ q) + regAlphaBeta α β x

/-- Definitional expansion of `tikhonovObj`. -/
theorem tikhonovObj_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q α β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tikhonovObj A y q α β x =
      ENNReal.ofReal (1 / q * ‖A x - y‖ ^ q) + regAlphaBeta α β x := by rfl

@[simp]
theorem tikhonovObj_zero (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q α β : ℝ) :
    tikhonovObj A y q α β 0 = ENNReal.ofReal (1 / q * ‖y‖ ^ q) := by
  simp [tikhonovObj_def]

theorem tikhonovObj_ne_top_iff (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q : ℝ)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tikhonovObj A y q α β x ≠ ⊤ ↔ l1Norm x ≠ ⊤ := by
  rw [tikhonovObj_def, ENNReal.add_ne_top]
  simp [ENNReal.ofReal_ne_top, regAlphaBeta_ne_top_iff hα]

/-- Predicate asserting that $x \in \ell_2$ is a global minimizer of
$\mathcal{J}_{\alpha,\beta}^\delta$. -/
def IsTikhonovMinimizer (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q α β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, tikhonovObj A y q α β x ≤ tikhonovObj A y q α β z

/-- Definitional expansion of `IsTikhonovMinimizer`. -/
theorem isTikhonovMinimizer_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (q α β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsTikhonovMinimizer A y q α β x =
      ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, tikhonovObj A y q α β x ≤ tikhonovObj A y q α β z := by rfl

@[simp]
theorem isTikhonovMinimizer_iff {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {q α β : ℝ}
    {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    IsTikhonovMinimizer A y q α β x ↔
      ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, tikhonovObj A y q α β x ≤ tikhonovObj A y q α β z := by
  rfl

theorem IsTikhonovMinimizer.l1Norm_ne_top {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y}
    {q α β : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) 2} (hα : 0 < α)
    (hmin : IsTikhonovMinimizer A y q α β x) : l1Norm x ≠ ⊤ := by
  have h0 : tikhonovObj A y q α β x ≤ tikhonovObj A y q α β 0 := hmin 0
  rw [tikhonovObj_zero] at h0
  exact (tikhonovObj_ne_top_iff A y q hα β x).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)

/-- An $\mathcal{R}_\eta$-minimum solution $x^\dagger \in \ell_2$ to the linear equation
$Ax = y$. -/
def IsRegMinimumSolution (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (η : ℝ)
    (xDag : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  A xDag = y ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, A x = y → regEta η xDag ≤ regEta η x

/-- Definitional expansion of `IsRegMinimumSolution`. -/
theorem isRegMinimumSolution_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (η : ℝ)
    (xDag : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsRegMinimumSolution A y η xDag =
      (A xDag = y ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, A x = y → regEta η xDag ≤ regEta η x) := by rfl

@[simp]
theorem isRegMinimumSolution_iff {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2} :
    IsRegMinimumSolution A y η xDag ↔
      A xDag = y ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, A x = y → regEta η xDag ≤ regEta η x := by
  rfl

end TikhonovDefs

/-! ### Sparsity, support sets, and source condition -/

/-- Support index set $\mathcal{I}(x) = \mathrm{supp}(x) = \{i \in \mathbb{N} \mid x_i \neq 0\}$. -/
def supportSet (x : lp (fun _ : ℕ ↦ ℝ) 2) : Set ℕ :=
  Function.support fun i ↦ x i

/-- Definitional expansion of `supportSet`. -/
theorem supportSet_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    supportSet x = Function.support fun i ↦ x i := by rfl

@[simp]
theorem mem_supportSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} {i : ℕ} :
    i ∈ supportSet x ↔ x i ≠ 0 := by rfl

@[simp]
theorem supportSet_zero : supportSet 0 = ∅ := by
  ext i; simp

theorem supportSet_nonempty_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (supportSet x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h0
    rw [h0] at hi
    exact hi rfl
  · intro hne
    by_contra hempty
    apply hne
    ext i
    by_contra hxi
    exact hempty ⟨i, hxi⟩

/-- A vector $x \in \ell_2$ is sparse if its support is finite. -/
def IsSparse (x : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  (supportSet x).Finite

/-- Definitional expansion of `IsSparse`. -/
theorem isSparse_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsSparse x = (supportSet x).Finite := by rfl

@[simp]
theorem isSparse_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    IsSparse x ↔ (supportSet x).Finite := by rfl

theorem isSparse_zero : IsSparse 0 := by
  simp [isSparse_iff]

theorem IsSparse.l1Norm_ne_top {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : IsSparse x) :
    l1Norm x ≠ ⊤ := by
  rw [l1Norm_ne_top_iff_summable]
  refine summable_of_ne_finset_zero (s := hx.toFinset) fun i hi ↦ ?_
  have hnot : i ∉ supportSet x := fun h ↦ hi (hx.mem_toFinset.mpr h)
  rw [mem_supportSet_iff, not_not] at hnot
  simp [hnot]

/-- The $\ell_0$-count $\|x\|_{\ell_0} = |\mathrm{supp}(x)|$. -/
def l0Norm (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ :=
  (supportSet x).ncard

/-- Definitional expansion of `l0Norm`. -/
theorem l0Norm_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : l0Norm x = (supportSet x).ncard := by rfl

/-- Predicate asserting that $x \in \ell_2$ is $s$-sparse. -/
def IsSSparse (s : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  IsSparse x ∧ l0Norm x = s

/-- Definitional expansion of `IsSSparse`. -/
theorem isSSparse_def (s : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsSSparse s x = (IsSparse x ∧ l0Norm x = s) := by rfl

@[simp]
theorem isSSparse_iff {s : ℕ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    IsSSparse s x ↔ IsSparse x ∧ l0Norm x = s := by rfl

/-- Every nonzero sparse vector $x^\dagger \in \ell_2$ attains a positive minimum
entry magnitude $m = \min_{i \in \mathcal{I}(x^\dagger)} |x_i^\dagger| > 0$. -/
theorem exists_min_abs_on_support {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (hsparse : IsSparse xDag) (hne : xDag ≠ 0) :
    ∃ m > 0, (∀ i ∈ supportSet xDag, m ≤ |xDag i|) ∧ ∃ i ∈ supportSet xDag, |xDag i| = m := by
  have hneS : hsparse.toFinset.Nonempty := by
    obtain ⟨i, hi⟩ := (supportSet_nonempty_iff xDag).mpr hne
    exact ⟨i, hsparse.mem_toFinset.mpr hi⟩
  obtain ⟨i₀, hi₀, hmin⟩ := hsparse.toFinset.exists_min_image (fun i ↦ |xDag i|) hneS
  have hi₀_supp : i₀ ∈ supportSet xDag := hsparse.mem_toFinset.mp hi₀
  refine ⟨|xDag i₀|, abs_pos.mpr hi₀_supp, fun i hi ↦ hmin i (hsparse.mem_toFinset.mpr hi),
    ⟨i₀, hi₀_supp, rfl⟩⟩

/-- The range source condition: $x^\dagger \neq 0$ is a sparse $\mathcal{R}_\eta$-minimum
solution to $Ax = y$ such that $e_i \in \mathcal{R}(A^*)$ for every
$i \in \mathcal{I}(x^\dagger)$. -/
def SatisfiesSourceCondition {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (η : ℝ)
    (xDag : lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  xDag ≠ 0 ∧ IsSparse xDag ∧ IsRegMinimumSolution A y η xDag ∧
    ∀ i ∈ supportSet xDag, ∃ ω : Y, A.adjoint ω = stdBasis i

/-- Definitional expansion of `SatisfiesSourceCondition`. -/
theorem satisfiesSourceCondition_def {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (η : ℝ)
    (xDag : lp (fun _ : ℕ ↦ ℝ) 2) :
    SatisfiesSourceCondition A y η xDag =
      (xDag ≠ 0 ∧ IsSparse xDag ∧ IsRegMinimumSolution A y η xDag ∧
        ∀ i ∈ supportSet xDag, ∃ ω : Y, A.adjoint ω = stdBasis i) := by rfl

@[simp]
theorem satisfiesSourceCondition_iff {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y} {y : Y} {η : ℝ}
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2} :
    SatisfiesSourceCondition A y η xDag ↔
      xDag ≠ 0 ∧ IsSparse xDag ∧ IsRegMinimumSolution A y η xDag ∧
        ∀ i ∈ supportSet xDag, ∃ ω : Y, A.adjoint ω = stdBasis i := by rfl

/-! ### Split objectives, surrogate functional, and $\ell_1$-balls (Sections 4 and 5) -/

/-- Extended-real squared $\ell_1$-norm $\|x\|_{\ell_1}^2 \in [0, \infty]$ valued in `EReal`. -/
def erealL1Sq (x : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  (((l1Norm x) ^ 2 : ℝ≥0∞) : EReal)

/-- Definitional expansion of `erealL1Sq`. -/
theorem erealL1Sq_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erealL1Sq x = (((l1Norm x) ^ 2 : ℝ≥0∞) : EReal) := by rfl

@[simp]
theorem erealL1Sq_zero : erealL1Sq 0 = 0 := by
  simp [erealL1Sq_def]

theorem erealL1Sq_ne_bot (x : lp (fun _ : ℕ ↦ ℝ) 2) : erealL1Sq x ≠ ⊥ := by
  rw [erealL1Sq_def]; exact EReal.coe_ennreal_ne_bot _

theorem erealL1Sq_ne_top_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erealL1Sq x ≠ ⊤ ↔ l1Norm x ≠ ⊤ := by
  rw [erealL1Sq_def, ne_eq, EReal.coe_ennreal_eq_top_iff, ENNReal.pow_eq_top_iff]
  simp

theorem toReal_erealL1Sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (erealL1Sq x).toReal = (l1Norm x).toReal ^ 2 := by
  rw [erealL1Sq_def, EReal.toReal_coe_ennreal, ENNReal.toReal_pow]

/-- Extended-real scaled squared $\ell_1$-norm $\alpha \|x\|_{\ell_1}^2$ valued in `EReal`. -/
def erealAlphaL1Sq (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : EReal :=
  ((ENNReal.ofReal α * (l1Norm x) ^ 2 : ℝ≥0∞) : EReal)

/-- Definitional expansion of `erealAlphaL1Sq`. -/
theorem erealAlphaL1Sq_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erealAlphaL1Sq α x = ((ENNReal.ofReal α * (l1Norm x) ^ 2 : ℝ≥0∞) : EReal) := by rfl

@[simp]
theorem erealAlphaL1Sq_zero (α : ℝ) : erealAlphaL1Sq α 0 = 0 := by
  simp [erealAlphaL1Sq_def]

theorem erealAlphaL1Sq_ne_bot (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erealAlphaL1Sq α x ≠ ⊥ := by
  rw [erealAlphaL1Sq_def]; exact EReal.coe_ennreal_ne_bot _

theorem erealAlphaL1Sq_ne_top_iff {α : ℝ} (hα : 0 < α) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    erealAlphaL1Sq α x ≠ ⊤ ↔ l1Norm x ≠ ⊤ := by
  rw [erealAlphaL1Sq_def, ne_eq, EReal.coe_ennreal_eq_top_iff, ENNReal.mul_eq_top]
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  simp [h0, ENNReal.ofReal_ne_top, ENNReal.pow_eq_top_iff]

theorem toReal_erealAlphaL1Sq {α : ℝ} (hα : 0 ≤ α) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (erealAlphaL1Sq α x).toReal = α * (l1Norm x).toReal ^ 2 := by
  rw [erealAlphaL1Sq_def, EReal.toReal_coe_ennreal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα, ENNReal.toReal_pow]

section HilbertObjectives

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Smooth quadratic-fidelity minus quadratic-norm part of the $q = 2$ objective:
$f(x) = \mathcal{D}_\beta^\delta(x) = \frac{1}{2}\|Ax - y^\delta\|_Y^2 - \beta \|x\|_X^2$. -/
def smoothObj (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 - β * ‖x‖ ^ 2

/-- Definitional expansion of `smoothObj`. -/
theorem smoothObj_def (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (x : X) :
    smoothObj A y β x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 - β * ‖x‖ ^ 2 := by rfl

/-- Surrogate functional
$\mathcal{S}_{\beta,\gamma}(\omega, x) = \frac{1}{2}\|A\omega - y^\delta\|_Y^2 - \beta\|\omega\|_X^2
  + \frac{\gamma}{2}\|x - \omega\|_X^2 - \frac{1}{2}\|Ax - A\omega\|_Y^2$. -/
def surrogateObj (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) (ω x : X) : ℝ :=
  smoothObj A y β ω + (γ / 2) * ‖x - ω‖ ^ 2 - (1 / 2 : ℝ) * ‖A x - A ω‖ ^ 2

/-- Definitional expansion of `surrogateObj`. -/
theorem surrogateObj_def (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) (ω x : X) :
    surrogateObj A y β γ ω x =
      smoothObj A y β ω + (γ / 2) * ‖x - ω‖ ^ 2 - (1 / 2 : ℝ) * ‖A x - A ω‖ ^ 2 := by rfl

@[simp]
theorem surrogateObj_self (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) (x : X) :
    surrogateObj A y β γ x x = smoothObj A y β x := by
  simp [surrogateObj_def]

section CompleteHilbert

variable [CompleteSpace X] [CompleteSpace Y]

/-- Gradient of `smoothObj`: $\nabla f(x) = A^*(Ax - y^\delta) - 2\beta x$. -/
def smoothGrad (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (x : X) : X :=
  A.adjoint (A x - y) - (2 * β) • x

/-- Definitional expansion of `smoothGrad`. -/
theorem smoothGrad_def (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (x : X) :
    smoothGrad A y β x = A.adjoint (A x - y) - (2 * β) • x := by rfl

end CompleteHilbert

end HilbertObjectives

/-- Closed $\ell_1$-ball
$B_R = \{x \in \ell_2(\mathbb{N}, \mathbb{R}) \mid \|x\|_{\ell_1} \le R\}$. -/
def l1BallL2 (R : ℝ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | l1Norm x ≤ ENNReal.ofReal R}

/-- Definitional expansion of `l1BallL2`. -/
theorem l1BallL2_def (R : ℝ) :
    l1BallL2 R = {x | l1Norm x ≤ ENNReal.ofReal R} := by rfl

@[simp]
theorem mem_l1BallL2_iff {R : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l1BallL2 R ↔ l1Norm x ≤ ENNReal.ofReal R := by rfl

theorem zero_mem_l1BallL2 (R : ℝ) : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ l1BallL2 R := by
  simp [mem_l1BallL2_iff]

/-- Closed $\ell_1$-ball $B_R = \{x \in \mathbb{R}^n \mid \|x\|_{\ell_1} \le R\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
def l1BallFin (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, |x i| ≤ R}

/-- Definitional expansion of `l1BallFin`. -/
theorem l1BallFin_def (n : ℕ) (R : ℝ) :
    l1BallFin n R = {x | ∑ i : Fin n, |x i| ≤ R} := by rfl

@[simp]
theorem mem_l1BallFin_iff {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ l1BallFin n R ↔ ∑ i : Fin n, |x i| ≤ R := by rfl

theorem zero_mem_l1BallFin {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ l1BallFin n R := by
  simpa [mem_l1BallFin_iff] using hR

end Papers.arxiv_2506_11372
