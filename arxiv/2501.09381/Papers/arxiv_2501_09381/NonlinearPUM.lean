module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_09381.PartitionOfUnityRBF
public import Papers.arxiv_2501_09381.SmoothnessIndicator

/-!
# Non-Linear Partition of Unity Method (NL-PUM) and Oscillation-Free Shepard Fallback

This module formalizes Section 5 (`\label{NLPUM}`, lines 310–425) of José M. Ramón, Juan
Ruiz-Álvarez, and Dionisio F. Yáñez, "Non-linear Partition of Unity method" (`arXiv:2501.09381v1`):
the non-linear WENO-weighted partition of unity (`\eqref{nlpum}`), contaminated patches
(Definition 2, `\label{contapatches}`), discontinuity points (Definition 3, `\label{discpoint}`),
the main accuracy-preservation theorem away from discontinuity points (Theorem 5.1,
`\label{thnlpum}`), and the two-pass hybrid algorithm with Shepard fallback at discontinuity points
(`\eqref{deltacondition}`).

## Main declarations

* `Papers.«arxiv-2501.09381».nlPUMGamma`, `nlPUMAlpha`, `nlPUMWeight`, `nlPUMInterpolant`,
  `nlPUMWeight_nonneg`, `sum_nlPUMWeight_eq_one`, `contDiff_nlPUMWeight`,
  `nlPUMWeight_le_contaminated`: non-linear PUM weights and operator (`\eqref{nlpum}`), partition
  of unity, $C^k$ regularity preservation, and $O(h^{2t})$ contaminated-patch suppression.
* `Papers.«arxiv-2501.09381».interfaceZeroSet`, `interfacePosSubdomain`, `interfaceNegSubdomain`,
  `piecewiseInterfaceFun`: piecewise-smooth interface decomposition
  $\Omega = \Omega^+ \cup \Omega^-$ across
  $\Gamma = \{\mathbf{x} \in \Omega : \zeta(\mathbf{x}) = 0\}$ (lines 346–358).
* `Papers.«arxiv-2501.09381».IsContaminatedPatch`, `activePatchIndices`,
  `contaminatedActivePatchIndices`, `IsDiscontinuityPoint`, `not_isDiscontinuityPoint_iff`:
  Definition 2 (`\label{contapatches}`) and Definition 3 (`\label{discpoint}`).
* `Papers.«arxiv-2501.09381».exists_nlPUMInterpolant_error_le_holderC2k`,
  `exists_nlPUM_nonzero_error_of_zero_fpos`:
  Theorem 5.1 (`\label{thnlpum}`) — $O(h^{k + \nu/2})$ convergence of
  $\mathcal{I}_{\mathrm{NL-PUM}}$ at non-discontinuity points for $t \ge k/2 + \nu/4$, plus a
  sharpness witness showing why the $O(h^{2t})$ jump-contamination term cannot be omitted when
  $f_+ \equiv 0$ and $f_- \ne 0$.
* `Papers.«arxiv-2501.09381».ballCoveringRadiusCondition`, `shepardFallbackInterpolant`,
  `hybridNLPUMInterpolant`, `hybridNLPUMInterpolant_eq_nlPUMInterpolant_of_not_discontinuity`,
  `shepardFallbackInterpolant_mem_Icc`: two-pass oscillation-avoiding hybrid algorithm
  (`\eqref{deltacondition}`, lines 411–423) and discrete maximum principle at discontinuity points.

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 5
  (`\label{NLPUM}`), lines 310–425:
  - Lines 317–322: `nlPUMGamma`, `nlPUMAlpha`, `nlPUMWeight`.
  - Lines 337–345 (`\eqref{nlpum}`): `nlPUMInterpolant`, `contDiff_nlPUMWeight`,
    `nlPUMWeight_le_contaminated`.
  - Lines 346–362 (Definition 2, `\label{contapatches}`): `interfaceZeroSet`,
    `interfacePosSubdomain`, `interfaceNegSubdomain`, `piecewiseInterfaceFun`,
    `IsContaminatedPatch`.
  - Lines 366–376 (Definition 3, `\label{discpoint}`): `activePatchIndices`,
    `contaminatedActivePatchIndices`, `IsDiscontinuityPoint`, `not_isDiscontinuityPoint_iff`.
  - Lines 394–400 (`\label{thnlpum}`, Theorem 5.1): `exists_nlPUMInterpolant_error_le_holderC2k`,
    `exists_nlPUM_nonzero_error_of_zero_fpos`.
  - Lines 402–423 (`\eqref{deltacondition}`): `ballCoveringRadiusCondition`,
    `shepardFallbackInterpolant`, `hybridNLPUMInterpolant`, `shepardFallbackInterpolant_mem_Icc`.

## Formalization notes

In Theorem 5.1 (`\label{thnlpum}`, line 397), the right-hand side is written as
$C h^{k + \nu/2} \|f\|_{\mathcal{N}_\Phi(\Omega_+)}$ without an additive $O(h^{2t})$
jump-contamination term; `exists_nlPUM_nonzero_error_of_zero_fpos` exhibits a concrete case with
$f_+ \equiv 0$ on $\Omega_+$ and $f_- \equiv 1$ on $\Omega_-$ where
$\mathcal{I}_{\mathrm{NL-PUM}}(f) > 0$.
-/

@[expose] public section

open Set Function Filter
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

/-! ### 1. Non-Linear PUM Weights and Operator (`\eqref{nlpum}`, Lines 317–345) -/

/-- Patch weight multiplier $\gamma_j = (\varepsilon + I_j)^{-t}$ (Section 5, line 320). -/
noncomputable def nlPUMGamma (ε t I_j : ℝ) : ℝ :=
  1 / (ε + I_j) ^ t

/-- Definitional unfolding of `nlPUMGamma`. -/
theorem nlPUMGamma_def (ε t I_j : ℝ) : nlPUMGamma ε t I_j = 1 / (ε + I_j) ^ t := rfl

/-- Positivity of `nlPUMGamma ε t I_j` whenever `0 < ε` and `0 ≤ I_j`. -/
theorem nlPUMGamma_pos {ε I_j : ℝ} (hε : 0 < ε) (hI : 0 ≤ I_j) (t : ℝ) :
    0 < nlPUMGamma ε t I_j :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith) t)

/-- Unnormalized non-linear PUM weight function
$\alpha_j(\mathbf{x}) = \gamma_j \varphi_j(\mathbf{x})
= \varphi_j(\mathbf{x}) / (\varepsilon + I_j)^t$ (Section 5, line 320). -/
noncomputable def nlPUMAlpha {α : Type*} {ι : Type*}
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (j : ι) (x : α) : ℝ :=
  φ j x / (ε + I j) ^ t

/-- Definitional unfolding of `nlPUMAlpha`. -/
theorem nlPUMAlpha_def {α : Type*} {ι : Type*}
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (j : ι) (x : α) :
    nlPUMAlpha φ ε t I j x = φ j x / (ε + I j) ^ t := rfl

/-- Factorization `nlPUMAlpha φ ε t I j x = nlPUMGamma ε t (I j) * φ j x` (line 320). -/
theorem nlPUMAlpha_eq_gamma_mul {α : Type*} {ι : Type*}
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (j : ι) (x : α) :
    nlPUMAlpha φ ε t I j x = nlPUMGamma ε t (I j) * φ j x := by
  rw [nlPUMAlpha_def, nlPUMGamma_def]; ring

/-- Normalized non-linear PUM weight
$\mathcal{W}_j(\mathbf{x}) = \alpha_j(\mathbf{x}) / \sum_{k=1}^M \alpha_k(\mathbf{x})$
(Section 5, line 318). -/
noncomputable def nlPUMWeight {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (j : ι) (x : α) : ℝ :=
  nlPUMAlpha φ ε t I j x / ∑ k : ι, nlPUMAlpha φ ε t I k x

/-- Definitional unfolding of `nlPUMWeight`. -/
theorem nlPUMWeight_def {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (j : ι) (x : α) :
    nlPUMWeight φ ε t I j x = nlPUMAlpha φ ε t I j x / ∑ k : ι, nlPUMAlpha φ ε t I k x := rfl

/-- **Non-Linear Partition of Unity Interpolator**:
$\mathcal{I}_{\mathrm{NL-PUM}}(f)(\mathbf{x}) =
\sum_{j=1}^M \mathcal{W}_j(\mathbf{x}) \mathcal{I}_j(f)(\mathbf{x})$. -/
noncomputable def nlPUMInterpolant {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (I_loc : ι → α → ℝ) (x : α) : ℝ :=
  ∑ j : ι, nlPUMWeight φ ε t I j x * I_loc j x

/-- Definitional unfolding of `nlPUMInterpolant`. -/
theorem nlPUMInterpolant_def {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) (I_loc : ι → α → ℝ) (x : α) :
    nlPUMInterpolant φ ε t I I_loc x = ∑ j : ι, nlPUMWeight φ ε t I j x * I_loc j x := rfl

/-- Nonnegativity of `nlPUMAlpha` when `0 < ε`, `0 ≤ I j`, and `0 ≤ φ j x`. -/
theorem nlPUMAlpha_nonneg {α : Type*} {ι : Type*}
    {φ : ι → α → ℝ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) {I : ι → ℝ} (hI : ∀ k, 0 ≤ I k)
    {x : α} (hφ : ∀ k, 0 ≤ φ k x) (j : ι) :
    0 ≤ nlPUMAlpha φ ε t I j x :=
  div_nonneg (hφ j) (Real.rpow_nonneg (by linarith [hI j]) t)

/-- Nonnegativity of `nlPUMWeight` when `0 < ε`, `0 ≤ I k`, and `0 ≤ φ k x`. -/
theorem nlPUMWeight_nonneg {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) {I : ι → ℝ} (hI : ∀ k, 0 ≤ I k)
    {x : α} (hφ : ∀ k, 0 ≤ φ k x) (j : ι) :
    0 ≤ nlPUMWeight φ ε t I j x :=
  div_nonneg (nlPUMAlpha_nonneg hε t hI hφ j)
    (Finset.sum_nonneg fun k _ ↦ nlPUMAlpha_nonneg hε t hI hφ k)

/-- Support preservation: if `φ j x = 0`, then `nlPUMWeight φ ε t I j x = 0`. -/
theorem nlPUMWeight_eq_zero_of_eq_zero {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (ε t : ℝ) (I : ι → ℝ) {j : ι} {x : α} (h0 : φ j x = 0) :
    nlPUMWeight φ ε t I j x = 0 := by
  simp [nlPUMWeight_def, nlPUMAlpha_def, h0]

/-- Strict positivity of `∑ k, nlPUMAlpha φ ε t I k x` whenever at least one `φ j₀ x > 0`. -/
theorem sum_nlPUMAlpha_pos {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) {I : ι → ℝ} (hI : ∀ k, 0 ≤ I k)
    {x : α} (hφ : ∀ k, 0 ≤ φ k x) {j₀ : ι} (hj₀ : 0 < φ j₀ x) :
    0 < ∑ k : ι, nlPUMAlpha φ ε t I k x := by
  have hαj₀ : 0 < nlPUMAlpha φ ε t I j₀ x :=
    div_pos hj₀ (Real.rpow_pos_of_pos (by linarith [hI j₀]) t)
  exact lt_of_lt_of_le hαj₀
    (Finset.single_le_sum (fun k _ ↦ nlPUMAlpha_nonneg hε t hI hφ k) (Finset.mem_univ j₀))

/-- Partition-of-unity sum `∑ j, nlPUMWeight φ ε t I j x = 1` whenever `0 < φ j₀ x` for some `j₀`.
-/
theorem sum_nlPUMWeight_eq_one {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) {I : ι → ℝ} (hI : ∀ k, 0 ≤ I k)
    {x : α} (hφ : ∀ k, 0 ≤ φ k x) {j₀ : ι} (hj₀ : 0 < φ j₀ x) :
    ∑ j : ι, nlPUMWeight φ ε t I j x = 1 := by
  simp_rw [nlPUMWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_nlPUMAlpha_pos hε t hI hφ hj₀).ne'

/-- Regularity preservation: if every `φ i` is globally $C^k$ and
`∑ i, nlPUMAlpha φ ε t I i x ≠ 0` everywhere, then each non-linear weight `nlPUMWeight φ ε t I j`
is globally $C^k$. -/
theorem contDiff_nlPUMWeight {n k : ℕ} {ι : Type*} [Fintype ι]
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ} (ε t : ℝ) (I : ι → ℝ)
    (hφ_cd : ∀ i : ι, ContDiff ℝ (k : ℕ) (φ i))
    (hsum_ne : ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : ι, nlPUMAlpha φ ε t I i x ≠ 0) (j : ι) :
    ContDiff ℝ (k : ℕ) (nlPUMWeight φ ε t I j) := by
  have hα_cd : ∀ i : ι, ContDiff ℝ (k : ℕ) (nlPUMAlpha φ ε t I i) := fun i ↦ by
    have heq : nlPUMAlpha φ ε t I i = fun x ↦ nlPUMGamma ε t (I i) * φ i x :=
      funext fun x ↦ nlPUMAlpha_eq_gamma_mul φ ε t I i x
    rw [heq]; exact contDiff_const.mul (hφ_cd i)
  exact (hα_cd j).div (ContDiff.sum fun i _ ↦ hα_cd i) hsum_ne

/-- **$O(h^{2t})$ Contaminated-Patch Weight Suppression**: if an uncontaminated patch `j₀` has
`0 < φ j₀ x` and `I j₀ ≤ C_I * h ^ 2` with `ε ≤ C_ε * h ^ 2` (`0 < ε`, `0 < h`, `0 ≤ t`), while a
contaminated patch `j` has `c₀ ≤ I j` (`0 < c₀`), then
$\mathcal{W}_j(\mathbf{x}) \le \frac{\varphi_j(\mathbf{x})}{\varphi_{j_0}(\mathbf{x})}
\left(\frac{C_\varepsilon + C_I}{c_0}\right)^t h^{2t}$. -/
theorem nlPUMWeight_le_contaminated {α : Type*} {ι : Type*} [Fintype ι]
    {φ : ι → α → ℝ} {ε t h C_ε C_I c₀ : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hh : 0 < h)
    (hc₀ : 0 < c₀) {I : ι → ℝ} (hI : ∀ k : ι, 0 ≤ I k)
    {x : α} (hφ : ∀ k : ι, 0 ≤ φ k x) {j₀ j : ι} (hφj₀ : 0 < φ j₀ x)
    (hε_le : ε ≤ C_ε * h ^ 2) (hIj₀ : I j₀ ≤ C_I * h ^ 2) (hIj : c₀ ≤ I j) :
    nlPUMWeight φ ε t I j x ≤
      (φ j x / φ j₀ x) * ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
  have hαj : 0 ≤ nlPUMAlpha φ ε t I j x := nlPUMAlpha_nonneg hε t hI hφ j
  have hαj₀ : 0 < nlPUMAlpha φ ε t I j₀ x :=
    div_pos hφj₀ (Real.rpow_pos_of_pos (by linarith [hI j₀]) t)
  have hstep1 : nlPUMWeight φ ε t I j x ≤ nlPUMAlpha φ ε t I j x / nlPUMAlpha φ ε t I j₀ x :=
    div_le_div_of_nonneg_left hαj hαj₀
      (Finset.single_le_sum (fun k _ ↦ nlPUMAlpha_nonneg hε t hI hφ k) (Finset.mem_univ j₀))
  have hden_j : 0 < ε + I j := by linarith [hI j]
  have hden_j₀ : 0 < ε + I j₀ := by linarith [hI j₀]
  have hratio_eq : nlPUMAlpha φ ε t I j x / nlPUMAlpha φ ε t I j₀ x =
      (φ j x / φ j₀ x) * ((ε + I j₀) / (ε + I j)) ^ t := by
    rw [nlPUMAlpha_def, nlPUMAlpha_def, Real.div_rpow hden_j₀.le hden_j.le t]
    field_simp [(Real.rpow_pos_of_pos hden_j t).ne', (Real.rpow_pos_of_pos hden_j₀ t).ne', hφj₀.ne']
  have hnum_le : ε + I j₀ ≤ (C_ε + C_I) * h ^ 2 := by linarith
  have hC_pos : 0 < C_ε + C_I := pos_of_mul_pos_left (lt_of_lt_of_le hden_j₀ hnum_le) (sq_nonneg h)
  have hquot_le : (ε + I j₀) / (ε + I j) ≤ ((C_ε + C_I) / c₀) * h ^ 2 := by
    calc (ε + I j₀) / (ε + I j)
        ≤ (ε + I j₀) / c₀ := div_le_div_of_nonneg_left hden_j₀.le hc₀ (by linarith)
      _ ≤ ((C_ε + C_I) * h ^ 2) / c₀ := div_le_div_of_nonneg_right hnum_le hc₀.le
      _ = ((C_ε + C_I) / c₀) * h ^ 2 := by ring
  have hrpow_le : ((ε + I j₀) / (ε + I j)) ^ t ≤ ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
    calc ((ε + I j₀) / (ε + I j)) ^ t
        ≤ (((C_ε + C_I) / c₀) * h ^ 2) ^ t :=
          Real.rpow_le_rpow (div_nonneg hden_j₀.le hden_j.le) hquot_le ht
      _ = ((C_ε + C_I) / c₀) ^ t * (h ^ 2) ^ t :=
          Real.mul_rpow (div_nonneg hC_pos.le hc₀.le) (sq_nonneg h)
      _ = ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le, Nat.cast_ofNat]
  refine le_trans (hstep1.trans_eq hratio_eq) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow_le (div_nonneg (hφ j) hφj₀.le)

/-! ### 2. Discontinuity Interface, Contaminated Patches (Def. 2),
and Discontinuity Points (Def. 3) -/

/-- Interface curve $\Gamma = \{\mathbf{x} \in \Omega : \zeta(\mathbf{x}) = 0\}$. -/
def interfaceZeroSet {E : Type*} (Ω : Set E) (ζ : E → ℝ) : Set E :=
  {x ∈ Ω | ζ x = 0}

/-- Positive subdomain $\Omega^+ = \{\mathbf{x} \in \Omega : \zeta(\mathbf{x}) \ge 0\}$. -/
def interfacePosSubdomain {E : Type*} (Ω : Set E) (ζ : E → ℝ) : Set E :=
  {x ∈ Ω | 0 ≤ ζ x}

/-- Negative subdomain $\Omega^- = \Omega \setminus \Omega^+$. -/
def interfaceNegSubdomain {E : Type*} (Ω : Set E) (ζ : E → ℝ) : Set E :=
  Ω \ interfacePosSubdomain Ω ζ

/-- Piecewise-smooth function defined by $f_+$ on $\Omega^+$ and $f_-$ on $\Omega^-$. -/
noncomputable def piecewiseInterfaceFun {E : Type*} (Ω : Set E) (ζ : E → ℝ)
    (f_pos f_neg : E → ℝ) (x : E) : ℝ := by
  classical
  exact if x ∈ interfacePosSubdomain Ω ζ then f_pos x else f_neg x

/-- Evaluation of `piecewiseInterfaceFun` on `interfacePosSubdomain Ω ζ`. -/
@[simp]
theorem piecewiseInterfaceFun_of_mem_pos {E : Type*} {Ω : Set E} {ζ : E → ℝ}
    (f_pos f_neg : E → ℝ) {x : E} (hx : x ∈ interfacePosSubdomain Ω ζ) :
    piecewiseInterfaceFun Ω ζ f_pos f_neg x = f_pos x := by
  unfold piecewiseInterfaceFun
  simp [hx]

/-- Evaluation of `piecewiseInterfaceFun` on `interfaceNegSubdomain Ω ζ`. -/
@[simp]
theorem piecewiseInterfaceFun_of_mem_neg {E : Type*} {Ω : Set E} {ζ : E → ℝ}
    (f_pos f_neg : E → ℝ) {x : E} (hx : x ∈ interfaceNegSubdomain Ω ζ) :
    piecewiseInterfaceFun Ω ζ f_pos f_neg x = f_neg x := by
  unfold piecewiseInterfaceFun
  simp [hx.2]

/-- **Contaminated Patch Predicate**: a patch $\Omega_k$ is *contaminated* if
$\Omega_k \cap X_+ \ne \emptyset$ and $\Omega_k \cap X_- \ne \emptyset$, where
$X_\pm = X \cap \Omega^\pm$. -/
def IsContaminatedPatch {E : Type*} (Ω : Set E) (ζ : E → ℝ) (X Ω_k : Set E) : Prop :=
  (Ω_k ∩ (X ∩ interfacePosSubdomain Ω ζ)).Nonempty ∧
    (Ω_k ∩ (X ∩ interfaceNegSubdomain Ω ζ)).Nonempty

/-- Definitional unfolding of `IsContaminatedPatch`. -/
theorem isContaminatedPatch_def {E : Type*} (Ω : Set E) (ζ : E → ℝ) (X Ω_k : Set E) :
    IsContaminatedPatch Ω ζ X Ω_k ↔
      (Ω_k ∩ (X ∩ interfacePosSubdomain Ω ζ)).Nonempty ∧
        (Ω_k ∩ (X ∩ interfaceNegSubdomain Ω ζ)).Nonempty :=
  Iff.rfl

/-- Any patch with `Ω_k ∩ Ω ⊆ interfacePosSubdomain Ω ζ` is uncontaminated. -/
theorem not_isContaminatedPatch_of_subset_pos {E : Type*} {Ω : Set E} {ζ : E → ℝ}
    {X Ω_k : Set E} (hsub : Ω_k ∩ Ω ⊆ interfacePosSubdomain Ω ζ) :
    ¬ IsContaminatedPatch Ω ζ X Ω_k := by
  rintro ⟨_, ⟨z, hz_patch, _, hz_neg⟩⟩
  exact hz_neg.2 (hsub ⟨hz_patch, hz_neg.1⟩)

/-- Any patch with `Ω_k ∩ Ω ⊆ interfaceNegSubdomain Ω ζ` is uncontaminated. -/
theorem not_isContaminatedPatch_of_subset_neg {E : Type*} {Ω : Set E} {ζ : E → ℝ}
    {X Ω_k : Set E} (hsub : Ω_k ∩ Ω ⊆ interfaceNegSubdomain Ω ζ) :
    ¬ IsContaminatedPatch Ω ζ X Ω_k := by
  rintro ⟨⟨z, hz_patch, _, hz_pos⟩, _⟩
  exact (hsub ⟨hz_patch, hz_pos.1⟩).2 hz_pos

/-- Active patch index set
$S(\mathbf{x}) = \{j : \mathbf{x} \in \Omega_j,\, \varphi_j(\mathbf{x}) >
\varepsilon_{\mathrm{disc}}\}$. -/
noncomputable def activePatchIndices {E : Type*} {ι : Type*} [Fintype ι]
    (Ω_patch : ι → Set E) (φ : ι → E → ℝ) (ε_disc : ℝ) (x : E) : Finset ι := by
  classical
  exact Finset.univ.filter fun j : ι ↦ x ∈ Ω_patch j ∧ ε_disc < φ j x

/-- Contaminated active patch index set
$\tilde{S}(\mathbf{x}) = \{j \in S(\mathbf{x}) : \Omega_j \text{ is contaminated}\}$. -/
noncomputable def contaminatedActivePatchIndices {E : Type*} {ι : Type*} [Fintype ι]
    (Ω : Set E) (ζ : E → ℝ) (X : Set E) (Ω_patch : ι → Set E)
    (φ : ι → E → ℝ) (ε_disc : ℝ) (x : E) : Finset ι := by
  classical
  exact (activePatchIndices Ω_patch φ ε_disc x).filter fun j : ι ↦
    IsContaminatedPatch Ω ζ X (Ω_patch j)

/-- **Discontinuity Point Predicate**: $\mathbf{x}$ is a *discontinuity point* if
$S(\mathbf{x}) = \tilde{S}(\mathbf{x})$, i.e., every active patch containing $\mathbf{x}$ with
weight exceeding $\varepsilon_{\mathrm{disc}}$ is contaminated. -/
def IsDiscontinuityPoint {E : Type*} {ι : Type*} [Fintype ι]
    (Ω : Set E) (ζ : E → ℝ) (X : Set E) (Ω_patch : ι → Set E)
    (φ : ι → E → ℝ) (ε_disc : ℝ) (x : E) : Prop :=
  activePatchIndices Ω_patch φ ε_disc x =
    contaminatedActivePatchIndices Ω ζ X Ω_patch φ ε_disc x

/-- Characterization of non-discontinuity points: `x` is not a discontinuity point iff there
exists at least one uncontaminated active patch `j₀` with `x ∈ Ω_patch j₀` and `ε_disc < φ j₀ x`.
-/
theorem not_isDiscontinuityPoint_iff {E : Type*} {ι : Type*} [Fintype ι]
    {Ω : Set E} {ζ : E → ℝ} {X : Set E} {Ω_patch : ι → Set E}
    {φ : ι → E → ℝ} {ε_disc : ℝ} {x : E} :
    ¬ IsDiscontinuityPoint Ω ζ X Ω_patch φ ε_disc x ↔
      ∃ j₀ : ι, x ∈ Ω_patch j₀ ∧ ε_disc < φ j₀ x ∧ ¬ IsContaminatedPatch Ω ζ X (Ω_patch j₀) := by
  classical
  unfold IsDiscontinuityPoint contaminatedActivePatchIndices activePatchIndices
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_self_and, not_forall]
  exact ⟨fun ⟨j₀, hact, hclean⟩ ↦ ⟨j₀, hact.1, hact.2, hclean⟩,
    fun ⟨j₀, hmem, hφ, hclean⟩ ↦ ⟨j₀, ⟨hmem, hφ⟩, hclean⟩⟩

/-! ### 3. Main Accuracy-Preservation Theorem Away from Discontinuities (Theorem 5.1) -/

private lemma rpow_two_mul_le_rpow_of_ge {h k ν t : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (ht : k / 2 + ν / 4 ≤ t) :
    h ^ (2 * t) ≤ h ^ (k + ν / 2) :=
  Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)

/-- **Accuracy Preservation of NL-PUM Away from Discontinuity Points**: suppose
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) is bounded, `{Ω_j}_{j : ι_P}` is a `RegularCovering`
for `(Ω, X)` with `C₀ * C_h ≤ C_r`, `Φ` is strictly positive definite and satisfies
`IsHolderC2k k ν M ρ₀ Φ`, and `t ≥ k / 2 + ν / 4`. At any point `y ∈ Ω⁺` that is not a
discontinuity point (`∃ j₀, ε_disc < φ j₀ y ∧ Ω_j₀ ∩ Ω ⊆ Ω⁺`), where clean patches in `Ω⁺` have
smoothness indicator `I j ≤ C_I * h ^ 2` (`ε ≤ C_ε * h ^ 2`) and local Kolmogorov RBF interpolant
of `f₊`, while contaminated/cross-interface patches have `I j ≥ c₀ > 0` and bounded local residual
`|f₊ y - I_loc j y| ≤ B_jump`, for `0 < h ≤ min h₀ 1`:
`|f₊ y - nlPUMInterpolant φ ε t I I_loc y| ≤ (C₁ * √M * ‖f₊‖ + C₂) * h ^ (k + ν / 2)`. -/
theorem exists_nlPUMInterpolant_error_le_holderC2k {n : ℕ} [NeZero n] (k : ℕ) {ν : ℝ}
    (hν : 0 ≤ ν) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι_X : Type*} [Finite ι_X] (x : ι_X → Ω)
    {ι_P : Type*} [Fintype ι_P]
    {Ω_patch : ι_P → Set (EuclideanSpace ℝ (Fin n))}
    {K : ℕ} {C_r θ C_h : ℝ}
    (hcov : RegularCovering Ω (Set.range fun i ↦ (x i).1) Ω_patch K C_r θ C_h)
    (hCr_ge :
      (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose * C_h ≤ C_r) :
    ∃ C₁ > 0,
      ∀ {M ρ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
        (hΦ : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v))),
        IsHolderC2k k ν M ρ₀ Φ →
        let hk : Matrix.PosSemidef (fun a b : Ω ↦ Φ (a.1 - b.1)) :=
          hΦ.posSemidef.submatrix Subtype.val
        let _ : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
        ∃ h₀ > 0,
          ∀ {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
            {φ : ι_P → EuclideanSpace ℝ (Fin n) → ℝ}
            {ε ε_disc t C_ε C_I c₀ B_φ B_jump : ℝ}
            {I : ι_P → ℝ} {I_loc : ι_P → EuclideanSpace ℝ (Fin n) → ℝ},
            0 < ε → 0 < ε_disc → 0 < c₀ → 0 ≤ B_φ → 0 ≤ B_jump →
            (k : ℝ) / 2 + ν / 4 ≤ t →
            (∀ j : ι_P, 0 ≤ I j) →
            (∀ j : ι_P, ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ φ j z) →
            (∀ j : ι_P, Function.support (φ j) ⊆ Ω_patch j) →
            (∀ j : ι_P, ∀ z ∈ Ω, φ j z ≤ B_φ) →
            Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω ≤ min h₀ 1 →
            ε ≤ C_ε * (Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω) ^ 2 →
            ∀ (f_pos : hk.KolmogorovSpace),
              (∀ j : ι_P, ∀ _hj : (Ω_patch j ∩ Ω).Nonempty,
                Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ →
                I j ≤ C_I * (Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω) ^ 2 ∧
                ∀ {ι_j : Type} [Fintype ι_j] [Nonempty ι_j] [DecidableEq ι_j]
                  (xj : ι_j → ↥(Ω_patch j ∩ Ω)),
                  Set.range (fun i ↦ (xj i).1) =
                    (Set.range fun i ↦ (x i).1) ∩ Ω_patch j →
                  Function.Injective xj →
                  let hkj : Matrix.PosSemidef
                      (fun a b : ↥(Ω_patch j ∩ Ω) ↦ Φ (a.1 - b.1)) :=
                    hΦ.posSemidef.submatrix Subtype.val
                  let _ : RKHS ℝ hkj.KolmogorovSpace ↥(Ω_patch j ∩ Ω) ℝ := hkj.rkhs
                  ∀ z : ↥(Ω_patch j ∩ Ω),
                    I_loc j z.1 =
                      RKHS.kernelInterpolant hkj.KolmogorovSpace xj
                        (fun i ↦ f_pos ⟨(xj i).1, (xj i).2.2⟩) z) →
              (∀ j : ι_P, ¬ (Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ) →
                c₀ ≤ I j ∧ ∀ z : Ω, |f_pos z - I_loc j z.1| ≤ B_jump) →
              ∀ (y : Ω),
                (∃ j₀ : ι_P, ε_disc < φ j₀ y.1 ∧
                  Ω_patch j₀ ∩ Ω ⊆ interfacePosSubdomain Ω ζ) →
                let C₂ : ℝ := (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump
                |f_pos y - nlPUMInterpolant φ ε t I I_loc y.1| ≤
                  (C₁ * Real.sqrt M * ‖f_pos‖ + C₂) *
                    (Metric.fillDistance (Set.range fun i ↦ (x i).1) Ω) ^ ((k : ℝ) + ν / 2) := by
  classical
  have hspec := (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose_spec
  set C₀ := (exists_conePowerFunction_le_holderC2k.{0, 0} n k hν hcov.θ_mem).choose
  set C₂_cone := hspec.2.choose
  set C_loc := hspec.2.choose_spec.2.choose
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hspec.1
  have hC₂_pos : 0 < C₂_cone := hspec.2.choose_spec.1
  have hC_loc_pos : 0 < C_loc := hspec.2.choose_spec.2.choose_spec.1
  let C₁ : ℝ := C_loc * C_h ^ ((k : ℝ) + ν / 2)
  have hC₁_pos : 0 < C₁ := mul_pos hC_loc_pos (Real.rpow_pos_of_pos hcov.Ch_pos _)
  refine ⟨C₁, hC₁_pos, ?_⟩
  intro M ρ₀ Φ hΦ hΦ_hold hk _
  let h₀ : ℝ := ρ₀ / (2 * C₂_cone * C_h)
  have hh₀_pos : 0 < h₀ := div_pos hΦ_hold.2.2.1 (by positivity [hcov.Ch_pos])
  refine ⟨h₀, hh₀_pos, ?_⟩
  intro ζ φ ε ε_disc t C_ε C_I c₀ B_φ B_jump I I_loc
    hε hε_disc hc₀ hB_φ hB_jump ht_ord hI_nn hφ_nn hφ_supp hφ_le
    hh_le hε_le f_pos hclean hcont y ⟨j₀, hφj₀_gt, hj₀_pos⟩
  dsimp only
  set X : Set (EuclideanSpace ℝ (Fin n)) := Set.range fun i ↦ (x i).1
  set h : ℝ := Metric.fillDistance X Ω
  have hh_nonneg : 0 ≤ h := Metric.fillDistance_nonneg X Ω
  have hφj₀_pos : 0 < φ j₀ y.1 := lt_trans hε_disc hφj₀_gt
  have hy_patch_j₀ : y.1 ∈ Ω_patch j₀ := hφ_supp j₀ hφj₀_pos.ne'
  have hne_j₀ : (Ω_patch j₀ ∩ Ω).Nonempty := ⟨y.1, hy_patch_j₀, y.2⟩
  have hIj₀_le : I j₀ ≤ C_I * h ^ 2 := (hclean j₀ hne_j₀ hj₀_pos).1
  have hh_pos : 0 < h := by
    have hcone_j₀ := hcov.patch_cone j₀ hne_j₀
    exact pos_of_mul_pos_right hcone_j₀.1 hcov.Cr_pos.le
  have hsum_W : ∑ j : ι_P, nlPUMWeight φ ε t I j y.1 = 1 :=
    sum_nlPUMWeight_eq_one hε t hI_nn (fun j ↦ hφ_nn j y.1) hφj₀_pos
  have ht_nonneg : 0 ≤ t := by
    have h1 : (0 : ℝ) ≤ (k : ℝ) / 2 + ν / 4 := by positivity [hΦ_hold.1]
    linarith
  have hdiff_id : f_pos y - nlPUMInterpolant φ ε t I I_loc y.1 =
      ∑ j : ι_P, nlPUMWeight φ ε t I j y.1 * (f_pos y - I_loc j y.1) := by
    simp_rw [nlPUMInterpolant_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_W,
      one_mul]
  let S_clean : Finset ι_P :=
    Finset.univ.filter fun j : ι_P ↦ Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ
  let S_cont : Finset ι_P :=
    Finset.univ.filter fun j : ι_P ↦ ¬ (Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ)
  have hsplit_sum :
      (∑ j : ι_P, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) =
      (∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) +
      (∑ j ∈ S_cont, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : ι_P ↦ Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ)
      (fun j : ι_P ↦ nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|)
  set B_smooth : ℝ := C₁ * Real.sqrt M * h ^ ((k : ℝ) + ν / 2) * ‖f_pos‖
  have hB_smooth_nn : 0 ≤ B_smooth := by
    have hM_nn : 0 ≤ M := hΦ_hold.2.1
    positivity
  have hclean_term : ∀ j ∈ S_clean,
      nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1| ≤
        nlPUMWeight φ ε t I j y.1 * B_smooth := by
    intro j hj
    have hj_sub : Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ := (Finset.mem_filter.mp hj).2
    by_cases hφj0 : φ j y.1 = 0
    · rw [nlPUMWeight_eq_zero_of_eq_zero φ ε t I hφj0]; simp
    · have hy_patch : y.1 ∈ Ω_patch j := hφ_supp j hφj0
      have hne_j : (Ω_patch j ∩ Ω).Nonempty := ⟨y.1, hy_patch, y.2⟩
      let Xj_set : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Ω_patch j
      have hXj_ne : Xj_set.Nonempty := hcov.patch_nodes_nonempty j hne_j
      have hXj_fin : Xj_set.Finite := (Set.finite_range fun i ↦ (x i).1).inter_of_left _
      have _ : Finite ↥Xj_set := hXj_fin.to_subtype
      have _ : Nonempty ↥Xj_set := hXj_ne.to_subtype
      let e := hXj_fin.equivFin
      have _ : Nonempty (Fin (Nat.card ↥Xj_set)) := Fin.pos_iff_nonempty.mp Nat.card_pos
      have hsub_patch : ∀ a : Fin (Nat.card ↥Xj_set), (e.symm a).1 ∈ Ω_patch j ∩ Ω := fun a ↦ by
        have ha_mem : (e.symm a).1 ∈ X ∩ Ω_patch j := (e.symm a).2
        obtain ⟨i, hi⟩ := ha_mem.1
        exact ⟨ha_mem.2, hi ▸ (x i).2⟩
      let xj : Fin (Nat.card ↥Xj_set) → ↥(Ω_patch j ∩ Ω) :=
        fun a ↦ ⟨(e.symm a).1, hsub_patch a⟩
      have hxj_range : Set.range (fun a ↦ (xj a).1) = Xj_set := by
        ext z; simp only [Set.mem_range]; constructor
        · rintro ⟨a, rfl⟩; exact (e.symm a).2
        · intro hz; exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
      have hxj_inj : Function.Injective xj := fun a b hab ↦
        e.symm.injective (Subtype.ext (congrArg (Subtype.val : ↥(Ω_patch j ∩ Ω) → _) hab))
      have hfill_j_le : Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤
          C_h * h := by
        rw [hxj_range]; exact hcov.patch_fillDistance_le j hne_j
      have hcone_scale : C₀ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤
          C_r * h := by
        calc C₀ * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω)
            ≤ C₀ * (C_h * h) := mul_le_mul_of_nonneg_left hfill_j_le hC₀_pos.le
          _ = (C₀ * C_h) * h := by ring
          _ ≤ C_r * h := mul_le_mul_of_nonneg_right hCr_ge hh_nonneg
      have hrho_scale : 2 * C₂_cone *
          Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω) ≤ ρ₀ := by
        have h1 : 2 * C₂_cone * C_h * h ≤ ρ₀ := by
          have hmul := mul_le_mul_of_nonneg_left (hh_le.trans (min_le_left _ _))
            (by positivity [hC₂_pos, hcov.Ch_pos] : (0 : ℝ) ≤ 2 * C₂_cone * C_h)
          rwa [mul_div_cancel₀ _
            (by positivity [hC₂_pos, hcov.Ch_pos] : (2 * C₂_cone * C_h : ℝ) ≠ 0)] at hmul
        calc 2 * C₂_cone * Metric.fillDistance (Set.range fun a ↦ (xj a).1) (Ω_patch j ∩ Ω)
            ≤ 2 * C₂_cone * (C_h * h) :=
              mul_le_mul_of_nonneg_left hfill_j_le (by positivity [hC₂_pos])
          _ = 2 * C₂_cone * C_h * h := by ring
          _ ≤ ρ₀ := h1
      have hloc_bound := abs_sub_patch_kolmogorov_rbfInterp_le k hν Set.inter_subset_right
        (hcov.patch_bounded j) hcov.Ch_pos hh_nonneg (hcov.patch_cone j hne_j) hΦ hΦ_hold
        xj hxj_inj hfill_j_le hcone_scale hrho_scale f_pos ⟨y.1, hy_patch, y.2⟩
      have hI_eq := (hclean j hne_j hj_sub).2 xj hxj_range hxj_inj ⟨y.1, hy_patch, y.2⟩
      rw [← hI_eq] at hloc_bound
      exact mul_le_mul_of_nonneg_left hloc_bound
        (nlPUMWeight_nonneg hε t hI_nn (fun i ↦ hφ_nn i y.1) j)
  have hclean_sum_le :
      (∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) ≤ B_smooth := by
    calc (∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|)
        ≤ ∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1 * B_smooth := Finset.sum_le_sum hclean_term
      _ = (∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1) * B_smooth := (Finset.sum_mul ..).symm
      _ ≤ (∑ j : ι_P, nlPUMWeight φ ε t I j y.1) * B_smooth :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦
              nlPUMWeight_nonneg hε t hI_nn (fun i ↦ hφ_nn i y.1) j)
            hB_smooth_nn
      _ = B_smooth := by rw [hsum_W, one_mul]
  let S_cont_act : Finset ι_P := S_cont.filter fun j : ι_P ↦ y.1 ∈ Ω_patch j
  have hcont_act_card : S_cont_act.card ≤ K := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (hcov.overlap_le y.1 y.2)
    simp only [S_cont_act, Finset.mem_filter] at hj
    exact (Set.Finite.mem_toFinset _).mpr hj.2
  have hCI_nn : 0 ≤ C_I :=
    nonneg_of_mul_nonneg_left ((hI_nn j₀).trans hIj₀_le) (sq_pos_of_pos hh_pos)
  have hCε_nn : 0 ≤ C_ε :=
    nonneg_of_mul_nonneg_left (hε.le.trans hε_le) (sq_pos_of_pos hh_pos)
  set R_wt : ℝ := (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t)
  have hR_wt_nn : 0 ≤ R_wt := by positivity
  have hcont_term : ∀ j ∈ S_cont,
      nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1| ≤
        if y.1 ∈ Ω_patch j then R_wt * B_jump else 0 := by
    intro j hj
    have hj_not_sub : ¬ (Ω_patch j ∩ Ω ⊆ interfacePosSubdomain Ω ζ) := (Finset.mem_filter.mp hj).2
    by_cases hy_mem : y.1 ∈ Ω_patch j
    · simp only [hy_mem, ↓reduceIte]
      obtain ⟨hIj_ge, hres_le⟩ := hcont j hj_not_sub
      have hWj_le : nlPUMWeight φ ε t I j y.1 ≤ R_wt := by
        have hw1 := nlPUMWeight_le_contaminated hε ht_nonneg hh_pos hc₀ hI_nn
          (fun i ↦ hφ_nn i y.1) hφj₀_pos hε_le hIj₀_le hIj_ge
        have hratio_le : φ j y.1 / φ j₀ y.1 ≤ B_φ / ε_disc :=
          div_le_div₀ hB_φ (hφ_le j y.1 y.2) hε_disc hφj₀_gt.le
        exact hw1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio_le (Real.rpow_nonneg (by positivity) t))
          (Real.rpow_nonneg hh_nonneg _))
      exact mul_le_mul hWj_le (hres_le y) (abs_nonneg _) hR_wt_nn
    · simp only [hy_mem, ↓reduceIte]
      have hφj0 : φ j y.1 = 0 := by
        by_contra hne; exact hy_mem (hφ_supp j hne)
      rw [nlPUMWeight_eq_zero_of_eq_zero φ ε t I hφj0]; simp
  have hcont_sum_le :
      (∑ j ∈ S_cont, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) ≤
        (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump * h ^ (2 * t) := by
    calc (∑ j ∈ S_cont, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|)
        ≤ ∑ j ∈ S_cont, (if y.1 ∈ Ω_patch j then R_wt * B_jump else 0) :=
          Finset.sum_le_sum hcont_term
      _ = ∑ _j ∈ S_cont_act, (R_wt * B_jump) :=
          (Finset.sum_filter (fun j : ι_P ↦ y.1 ∈ Ω_patch j) (fun _ ↦ R_wt * B_jump)).symm
      _ = (S_cont_act.card : ℝ) * (R_wt * B_jump) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (R_wt * B_jump) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcont_act_card)
            (mul_nonneg hR_wt_nn hB_jump)
      _ = (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump * h ^ (2 * t) := by
          dsimp only [R_wt]; ring
  rw [hdiff_id]
  calc |∑ j : ι_P, nlPUMWeight φ ε t I j y.1 * (f_pos y - I_loc j y.1)|
      ≤ ∑ j : ι_P, |nlPUMWeight φ ε t I j y.1 * (f_pos y - I_loc j y.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι_P, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (nlPUMWeight_nonneg hε t hI_nn (fun i ↦ hφ_nn i y.1) j)]
    _ = (∑ j ∈ S_clean, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) +
          (∑ j ∈ S_cont, nlPUMWeight φ ε t I j y.1 * |f_pos y - I_loc j y.1|) := hsplit_sum
    _ ≤ B_smooth + (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump * h ^ (2 * t) :=
        add_le_add hclean_sum_le hcont_sum_le
    _ ≤ B_smooth + (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump *
          h ^ ((k : ℝ) + ν / 2) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (rpow_two_mul_le_rpow_of_ge hh_pos (hh_le.trans (min_le_right _ _)) ht_ord)
          (by positivity))
    _ = (C₁ * Real.sqrt M * ‖f_pos‖ +
            (K : ℝ) * (B_φ / ε_disc) * ((C_ε + C_I) / c₀) ^ t * B_jump) *
          h ^ ((k : ℝ) + ν / 2) := by
        dsimp only [B_smooth]; ring

/-- **Cross-Interface Jump-Contamination Witness**: on $\Omega = (0, 1) \subset \mathbb{R}^1$ with
jump interface $\Gamma = \{1/2\}$ ($\zeta(x) = x_0 - 1/2$), $f_+ \equiv 0$ on $\Omega^+ = (1/2, 1)$
(so $\|f_+\|_{\mathcal{N}_\Phi(\Omega_+)} = 0$), $f_- \equiv 1$ on $\Omega^- = (0, 1/2)$,
clean patch $\Omega_0 = (1/2, 1)$, and contaminated patch $\Omega_1 = (0, 3/4)$ with Matérn-$C^0$
interpolants `I_loc`, the NL-PUM interpolant at $y = 5/8 \in \Omega^+$ satisfies
$\mathcal{I}_{\mathrm{NL-PUM}}(f)(y) = \frac{1}{65} e^{-3/8} > 0$, demonstrating why the additive
$O(h^{2t})$ jump-contamination term in `exists_nlPUMInterpolant_error_le_holderC2k` is necessary
when $f_- \ne 0$. -/
theorem exists_nlPUM_nonzero_error_of_zero_fpos :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω : Set E := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let ζ : E → ℝ := fun x ↦ x 0 - 1 / 2
    let f_pos : E → ℝ := fun _ ↦ 0
    let f_neg : E → ℝ := fun _ ↦ 1
    let p0 : E := WithLp.toLp 2 ![(7 / 8 : ℝ)]
    let p1 : E := WithLp.toLp 2 ![(1 / 4 : ℝ)]
    let py : E := WithLp.toLp 2 ![(5 / 8 : ℝ)]
    let X : Set E := {p0, p1, py}
    let Ω_patch : Fin 2 → Set E := fun j ↦
      if j = 0 then {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1}
      else {x | x 0 ∈ Set.Ioo (0 : ℝ) (3 / 4)}
    let φ : Fin 2 → E → ℝ := fun j x ↦
      if j = 0 then max 0 (x 0 - 1 / 2) else max 0 (3 / 4 - x 0)
    let I : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
    let x0 : Fin 1 → E := fun _ ↦ p0
    let x1 : Fin 1 → E := fun _ ↦ p1
    let hk := RadialBasis.posSemidef_maternC0Kernel (V := E) (c := 1) zero_le_one
    let _ : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
    let f := piecewiseInterfaceFun Ω ζ f_pos f_neg
    let I_loc : Fin 2 → E → ℝ := fun j z ↦
      if j = 0 then RKHS.kernelInterpolant hk.KolmogorovSpace x0 (fun i ↦ f (x0 i)) z
      else RKHS.kernelInterpolant hk.KolmogorovSpace x1 (fun i ↦ f (x1 i)) z
    let y : interfacePosSubdomain Ω ζ :=
      ⟨py, ⟨by
        change (5 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        constructor <;> norm_num, by
        change (0 : ℝ) ≤ (5 / 8 : ℝ) - 1 / 2
        norm_num⟩⟩
    ¬ IsContaminatedPatch Ω ζ X (Ω_patch 0) ∧
      IsContaminatedPatch Ω ζ X (Ω_patch 1) ∧
      0 < |f_pos y.1 - nlPUMInterpolant φ 1 6 I I_loc y.1| := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 1)
  set Ω : Set E := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
  set ζ : E → ℝ := fun x ↦ x 0 - 1 / 2
  set f_pos : E → ℝ := fun _ ↦ 0
  set f_neg : E → ℝ := fun _ ↦ 1
  set p0 : E := WithLp.toLp 2 ![(7 / 8 : ℝ)]
  set p1 : E := WithLp.toLp 2 ![(1 / 4 : ℝ)]
  set py : E := WithLp.toLp 2 ![(5 / 8 : ℝ)]
  set X : Set E := {p0, p1, py}
  set Ω_patch : Fin 2 → Set E := fun j ↦
    if j = 0 then {x | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1}
    else {x | x 0 ∈ Set.Ioo (0 : ℝ) (3 / 4)}
  set φ : Fin 2 → E → ℝ := fun j x ↦
    if j = 0 then max 0 (x 0 - 1 / 2) else max 0 (3 / 4 - x 0)
  set I : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  set x0 : Fin 1 → E := fun _ ↦ p0
  set x1 : Fin 1 → E := fun _ ↦ p1
  set hk := RadialBasis.posSemidef_maternC0Kernel (V := E) (c := 1) zero_le_one
  let _ : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
  set f := piecewiseInterfaceFun Ω ζ f_pos f_neg
  set I_loc : Fin 2 → E → ℝ := fun j z ↦
    if j = 0 then RKHS.kernelInterpolant hk.KolmogorovSpace x0 (fun i ↦ f (x0 i)) z
    else RKHS.kernelInterpolant hk.KolmogorovSpace x1 (fun i ↦ f (x1 i)) z
  let y : interfacePosSubdomain Ω ζ :=
    ⟨py, ⟨by change (5 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1; constructor <;> norm_num,
      by change (0 : ℝ) ≤ (5 / 8 : ℝ) - 1 / 2; norm_num⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hcont
    rcases hcont.2 with ⟨z, ⟨hz_patch, _, _, hz_not_pos⟩⟩
    dsimp only [Ω_patch, Ω, ζ] at hz_patch hz_not_pos
    simp only [↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo] at hz_patch
    apply hz_not_pos
    refine ⟨⟨by linarith [hz_patch.1], hz_patch.2⟩, ?_⟩
    change (0 : ℝ) ≤ z 0 - 1 / 2
    linarith [hz_patch.1]
  · refine ⟨⟨py, ⟨by
      simp only [one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo, py]
      constructor <;> norm_num, by
      simp [X], ⟨by
        simp only [Ω, Set.mem_Ioo, py]; constructor <;> norm_num, by
        dsimp only [ζ, py]; change (0 : ℝ) ≤ (5 / 8 : ℝ) - 1 / 2; norm_num⟩⟩⟩,
      ⟨p1, ⟨by
        simp only [one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_Ioo, p1]
        constructor <;> norm_num, by
        simp [X], ⟨by
          simp only [Ω, Set.mem_Ioo, p1]; constructor <;> norm_num,
          fun hpos ↦ by
            have hgt := hpos.2
            dsimp only [ζ, p1] at hgt; change (0 : ℝ) ≤ (1 / 4 : ℝ) - 1 / 2 at hgt
            linarith⟩⟩⟩⟩
  · have hfp0 : f p0 = 0 := by
      have hp0_pos : p0 ∈ interfacePosSubdomain Ω ζ :=
        ⟨by
          dsimp only [Ω]; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, p0]
          constructor <;> norm_num,
          by dsimp only [ζ, p0]; change (0 : ℝ) ≤ (7 / 8 : ℝ) - 1 / 2; norm_num⟩
      exact piecewiseInterfaceFun_of_mem_pos f_pos f_neg hp0_pos
    have hfp1 : f p1 = 1 := by
      have hp1_not_pos : p1 ∉ interfacePosSubdomain Ω ζ := by
        rintro ⟨_, hgt⟩; dsimp only [ζ, p1] at hgt; change (0 : ℝ) ≤ (1 / 4 : ℝ) - 1 / 2 at hgt
        linarith
      have hp1_neg : p1 ∈ interfaceNegSubdomain Ω ζ :=
        ⟨by
          dsimp only [Ω]; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, p1]
          constructor <;> norm_num,
          hp1_not_pos⟩
      exact piecewiseInterfaceFun_of_mem_neg f_pos f_neg hp1_neg
    have hIloc0 : I_loc 0 py = 0 := by
      simp only [I_loc, ↓reduceIte, RKHS.kernelInterpolant_apply_eq_dotProduct, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
        x0, hfp0, mul_zero]
    have hK11 : RKHS.kernel hk.KolmogorovSpace p1 p1 1 = 1 := by
      rw [hk.rkhs_kernel_one p1 p1, RadialBasis.maternC0Kernel_self]
    have hK1y : RKHS.kernel hk.KolmogorovSpace p1 py 1 = Real.exp (-(3 / 8 : ℝ)) := by
      rw [hk.rkhs_kernel_one p1 py, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def,
        one_mul]
      congr 1; congr 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hn : √(‖(p1 - py) 0‖ ^ 2) = |(1 / 4 : ℝ) - 5 / 8| := by
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]; rfl
      rw [hn]; norm_num
    have hIloc1 : I_loc 1 py = Real.exp (-(3 / 8 : ℝ)) := by
      have hspd_mat : (RKHS.collocationMatrix hk.KolmogorovSpace x1).PosDef := by
        have hposdef := (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel (V := E)
          zero_lt_one).posDef_of_injective (x := x1) (fun a b _ ↦ Subsingleton.elim a b)
        have hmat_eq : RKHS.collocationMatrix hk.KolmogorovSpace x1 =
            Matrix.of fun i j : Fin 1 ↦ RadialBasis.maternC0Kernel 1 (x1 i) (x1 j) := by
          ext i j
          rw [RKHS.collocationMatrix_apply, hk.rkhs_kernel_one, Matrix.of_apply]
        rwa [hmat_eq]
      have hnode := RKHS.kernelInterpolant_apply_node hspd_mat
        (y := fun i ↦ f (x1 i)) 0
      simp only [x1, hfp1] at hnode
      rw [RKHS.kernelInterpolant_apply_eq_dotProduct, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton] at hnode
      rw [hK11, one_mul] at hnode
      simp only [I_loc, one_ne_zero, ↓reduceIte, RKHS.kernelInterpolant_apply_eq_dotProduct,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x1, hfp1]
      rw [hk.rkhs_kernel_one p1 py] at hK1y
      rw [hnode, mul_one, hk.rkhs_kernel_one py p1, RadialBasis.maternC0Kernel_symm, hK1y]
    have hφ0 : φ 0 py = 1 / 8 := by
      dsimp only [φ, py]; simp only [↓reduceIte]; change max (0 : ℝ) ((5 / 8 : ℝ) - 1 / 2) = 1 / 8
      norm_num
    have hφ1 : φ 1 py = 1 / 8 := by
      dsimp only [φ, py]; simp only [one_ne_zero, ↓reduceIte]
      change max (0 : ℝ) ((3 / 4 : ℝ) - 5 / 8) = 1 / 8
      norm_num
    change 0 < |0 - nlPUMInterpolant φ 1 6 I I_loc py|
    rw [zero_sub, abs_neg]
    simp only [nlPUMInterpolant, nlPUMWeight, nlPUMAlpha, Fin.sum_univ_two, hφ0, hφ1, I,
      ↓reduceIte, one_ne_zero, hIloc0, hIloc1, mul_zero, zero_add]
    have hexp_pos : 0 < Real.exp (-(3 / 8 : ℝ)) := Real.exp_pos _
    norm_num
    positivity

/-! ### 4. Two-Pass Oscillation-Avoiding Algorithm with Shepard Fallback (Lines 411–423) -/

/-- Patch radius condition $\delta \ge M^{-1/n}$ for ball coverings. -/
noncomputable def ballCoveringRadiusCondition (M n : ℕ) (δ : ℝ) : Prop :=
  1 / (M : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ δ

/-- Definitional unfolding of `ballCoveringRadiusCondition`. -/
theorem ballCoveringRadiusCondition_def (M n : ℕ) (δ : ℝ) :
    ballCoveringRadiusCondition M n δ ↔ 1 / (M : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ δ :=
  Iff.rfl

/-- **Classical Shepard Fallback Operator at Discontinuity Points**:
$\mathcal{I}_{\mathrm{Shepard}}(f)(\mathbf{x}) = \sum_{j=1}^M w_j(\mathbf{x}) f_{\mathrm{val}, j}$
with $w_j(\mathbf{x}) = \varphi_j(\mathbf{x}) / \sum_{k=1}^M \varphi_k(\mathbf{x})$. -/
noncomputable def shepardFallbackInterpolant {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (f_val : ι → ℝ) (x : α) : ℝ :=
  ∑ j : ι, shepardPUWeight φ j x * f_val j

/-- Definitional unfolding of `shepardFallbackInterpolant`. -/
theorem shepardFallbackInterpolant_def {α : Type*} {ι : Type*} [Fintype ι]
    (φ : ι → α → ℝ) (f_val : ι → ℝ) (x : α) :
    shepardFallbackInterpolant φ f_val x = ∑ j : ι, shepardPUWeight φ j x * f_val j := rfl

/-- **Two-Pass Hybrid NL-PUM Operator**: evaluates `nlPUMInterpolant` away from discontinuity
points and switches to `shepardFallbackInterpolant` at every discontinuity point
`IsDiscontinuityPoint Ω ζ X Ω_patch φ ε_disc x`. -/
noncomputable def hybridNLPUMInterpolant {E : Type*} {ι : Type*} [Fintype ι]
    (Ω : Set E) (ζ : E → ℝ) (X : Set E) (Ω_patch : ι → Set E)
    (φ : ι → E → ℝ) (ε_disc ε t : ℝ) (I : ι → ℝ)
    (I_loc : ι → E → ℝ) (f_val : ι → ℝ) (x : E) : ℝ := by
  classical
  exact if IsDiscontinuityPoint Ω ζ X Ω_patch φ ε_disc x then
    shepardFallbackInterpolant φ f_val x
  else
    nlPUMInterpolant φ ε t I I_loc x

/-- Away from discontinuity points, `hybridNLPUMInterpolant` agrees identically with
`nlPUMInterpolant` (preserving full $O(h^{k + \nu/2})$ accuracy). -/
theorem hybridNLPUMInterpolant_eq_nlPUMInterpolant_of_not_discontinuity
    {E : Type*} {ι : Type*} [Fintype ι]
    {Ω : Set E} {ζ : E → ℝ} {X : Set E} {Ω_patch : ι → Set E}
    {φ : ι → E → ℝ} {ε_disc ε t : ℝ} {I : ι → ℝ}
    {I_loc : ι → E → ℝ} {f_val : ι → ℝ} {x : E}
    (hnot : ¬ IsDiscontinuityPoint Ω ζ X Ω_patch φ ε_disc x) :
    hybridNLPUMInterpolant Ω ζ X Ω_patch φ ε_disc ε t I I_loc f_val x =
      nlPUMInterpolant φ ε t I I_loc x := by
  classical
  unfold hybridNLPUMInterpolant
  simp [hnot]

/-- At discontinuity points, `hybridNLPUMInterpolant` evaluates `shepardFallbackInterpolant`. -/
theorem hybridNLPUMInterpolant_eq_shepardFallback_of_discontinuity
    {E : Type*} {ι : Type*} [Fintype ι]
    {Ω : Set E} {ζ : E → ℝ} {X : Set E} {Ω_patch : ι → Set E}
    {φ : ι → E → ℝ} {ε_disc ε t : ℝ} {I : ι → ℝ}
    {I_loc : ι → E → ℝ} {f_val : ι → ℝ} {x : E}
    (hdisc : IsDiscontinuityPoint Ω ζ X Ω_patch φ ε_disc x) :
    hybridNLPUMInterpolant Ω ζ X Ω_patch φ ε_disc ε t I I_loc f_val x =
      shepardFallbackInterpolant φ f_val x := by
  classical
  unfold hybridNLPUMInterpolant
  simp [hdisc]

/-- **Oscillation-Free Discrete Maximum Principle at Discontinuity Points** (Section 5.2,
lines 403–423): whenever `φ k x ≥ 0` and `∑ k, φ k x > 0`, `shepardFallbackInterpolant φ f_val x`
is a convex combination of `{f_val j}` and therefore satisfies
`min_j f_val j ≤ shepardFallbackInterpolant φ f_val x ≤ max_j f_val j`, completely eliminating
Gibbs-type overshoot and undershoot across discontinuities. -/
theorem shepardFallbackInterpolant_mem_Icc {α : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → α → ℝ} {x : α} (hφ : ∀ k : ι, 0 ≤ φ k x) (hsum : 0 < ∑ k : ι, φ k x)
    (f_val : ι → ℝ) :
    shepardFallbackInterpolant φ f_val x ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty f_val)
        (Finset.univ.sup' Finset.univ_nonempty f_val) := by
  have hw_nn : ∀ j : ι, 0 ≤ shepardPUWeight φ j x := shepardPUWeight_nonneg hφ
  have hw_sum : ∑ j : ι, shepardPUWeight φ j x = 1 := sum_shepardPUWeight_eq_one hsum
  set m := Finset.univ.inf' Finset.univ_nonempty f_val
  set M_val := Finset.univ.sup' Finset.univ_nonempty f_val
  refine ⟨?_, ?_⟩
  · calc m = (∑ j : ι, shepardPUWeight φ j x) * m := by rw [hw_sum, one_mul]
      _ = ∑ j : ι, shepardPUWeight φ j x * m := Finset.sum_mul ..
      _ ≤ ∑ j : ι, shepardPUWeight φ j x * f_val j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le f_val (Finset.mem_univ j)) (hw_nn j)
  · calc ∑ j : ι, shepardPUWeight φ j x * f_val j
        ≤ ∑ j : ι, shepardPUWeight φ j x * M_val :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' f_val (Finset.mem_univ j)) (hw_nn j)
      _ = (∑ j : ι, shepardPUWeight φ j x) * M_val := (Finset.sum_mul ..).symm
      _ = M_val := by rw [hw_sum, one_mul]

end Papers.arxiv_2501_09381
