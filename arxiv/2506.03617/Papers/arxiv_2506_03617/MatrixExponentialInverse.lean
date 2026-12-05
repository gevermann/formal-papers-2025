module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.ComplexMatrixInverse
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Exponential Inverse Representations and Spectral Clustering of MatExPre

This module formalizes Sections 3.1 and 3.2 of Shubin Fu, Qing Huo Liu, Qiwei Zhan,
Eric T. Chung, and Changqing Ye, *"MatExPre: A matrix exponential preconditioner for the
high-frequency Helmholtz equation"* (`arXiv:2506.03617`).

Building on `NumericalAnalysis.phiSeries` and
`PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.ComplexMatrixInverse`, we
establish:

1. **Entire $\psi_l$ functions**: scalar evaluation, division recurrence away from $0$, entirety
   (`Differentiable` and `AnalyticOnNhd` on `Set.univ`), and uniqueness of continuous solutions to
   the $\psi_l$ recurrence.
2. **Matrix exponential integrals and exact inverse formulas**: single-integral and double-integral
   identities in terms of $\psi_1(\mathrm{i} t A)$ and $\psi_2(\mathrm{i} h A)$ (in both
   norm-instance-free matrix-vector form and Banach-space matrix Bochner-integral form), exact
   resolvent-free matrix inverse identities, and Neumann-series convergence in the entrywise
   matrix topology for diagonalizable matrices whose eigenvalues have positive imaginary part.
3. **The MatExPre preconditioner $P_N$ and spectral disk bound**: exact commutation with $A$,
   the algebraic telescoping identity $P_N A = I - \exp(\mathrm{i} (N + 1) t A)$, eigenvector
   preservation, exact characteristic-root and spectral mapping for arbitrary complex square
   matrices (proved via Schur unitary triangularization without assuming diagonalizability),
   existence of the minimal eigenvalue imaginary part $\lambda^*$, and clustering of all
   eigenvalues of $P_N A$ inside the closed disk centered at $1$ of radius
   $\exp(-(N + 1) t \lambda^*)$ whenever every eigenvalue $\lambda$ of $A$ satisfies
   $\mathrm{Im}(\lambda) \ge \lambda^*$.
4. **Non-degenerate intended-domain verification**: a concrete non-normal $2 \times 2$ complex
   matrix modeling a non-self-adjoint discretized Helmholtz operator that jointly satisfies the
   exact inverse identities, Neumann-series expansion, and strict spectral disk contraction.

## Main declarations

- `Papers.arxiv_2506_03617.psi_zero`, `Papers.arxiv_2506_03617.psi_apply_zero`,
  `Papers.arxiv_2506_03617.psi_succ_eq_div`, `Papers.arxiv_2506_03617.mul_psi_succ`,
  `Papers.arxiv_2506_03617.differentiable_psi`, `Papers.arxiv_2506_03617.analyticOnNhd_psi`,
  `Papers.arxiv_2506_03617.psi_unique`: scalar $\psi_l$ recurrence, entirety, and uniqueness.
- `Papers.arxiv_2506_03617.intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one`,
  `Papers.arxiv_2506_03617.intervalIntegral_exp_I_mul_eq_smul_phiSeries_one`,
  `Papers.arxiv_2506_03617.intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp`,
  `Papers.arxiv_2506_03617.mul_phiSeries_one_eq_I_smul_one_sub_exp`,
  `Papers.arxiv_2506_03617.neg_I_smul_phiSeries_one_mul_eq_one_sub_exp`,
  `Papers.arxiv_2506_03617.inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one`,
  `Papers.arxiv_2506_03617.inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral`:
  single-integral $\psi_1$ representation and exact matrix inverse identities.
- `Papers.arxiv_2506_03617.isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos`,
  `Papers.arxiv_2506_03617.isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos`,
  `Papers.arxiv_2506_03617.hasSum_phiSeries_zero_pow_inv_one_sub_exp`,
  `Papers.arxiv_2506_03617.hasSum_exp_I_nsmul_inv_one_sub_exp`,
  `Papers.arxiv_2506_03617.tsum_exp_I_nsmul_eq_inv_one_sub_exp`,
  `Papers.arxiv_2506_03617.inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one`:
  Neumann-series expansion of $(I - \exp(\mathrm{i} t A))^{-1}$ and $A^{-1}$ for diagonalizable
  matrices with positive eigenvalue imaginary parts.
- `Papers.arxiv_2506_03617.double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two`,
  `Papers.arxiv_2506_03617.double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two`,
  `double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one`,
  `Papers.arxiv_2506_03617.mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one`,
  `Papers.arxiv_2506_03617.inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two`:
  double-integral $\psi_2$ representation and exact $\psi_2$ matrix inverse formulas.
- `Papers.arxiv_2506_03617.matExPre`, `Papers.arxiv_2506_03617.commute_matExPre`,
  `Papers.arxiv_2506_03617.matExPre_mul`, `Papers.arxiv_2506_03617.mul_matExPre`,
  `Papers.arxiv_2506_03617.matExPre_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2506_03617.matExPre_mul_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2506_03617.roots_charpoly_matExPre_mul`,
  `Papers.arxiv_2506_03617.spectrum_matExPre_mul`,
  `Papers.arxiv_2506_03617.hasEigenvalue_matExPre_mul_iff`,
  `Papers.arxiv_2506_03617.exists_eigenvalue_im_min`,
  `Papers.arxiv_2506_03617.hasEigenvalue_matExPre_mul_mem_closedBall`,
  `Papers.arxiv_2506_03617.hasEigenvalue_matExPre_mul_mem_closedBall_of_pos`,
  `Papers.arxiv_2506_03617.spectrum_matExPre_mul_subset_closedBall`,
  `Papers.arxiv_2506_03617.spectrum_matExPre_mul_subset_closedBall_of_pos`,
  `Papers.arxiv_2506_03617.hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one`,
  `Papers.arxiv_2506_03617.isUnit_matExPre_of_im_ge_pos`: MatExPre preconditioner $P_N$,
  exact spectral mapping on arbitrary complex matrices, and closed-disk eigenvalue clustering.
- `Papers.arxiv_2506_03617.nonNormalHelmholtzWitness`,
  `Papers.arxiv_2506_03617.not_isStarNormal_nonNormalHelmholtzWitness`,
  `Papers.arxiv_2506_03617.hasEigenvalue_nonNormalHelmholtzWitness_iff`,
  `Papers.arxiv_2506_03617.nonNormalHelmholtzWitness_joint_verification`: non-normal $2 \times 2$
  intended-domain witness and joint non-vacuity verification.

## Source correspondence

- `\label{def:psi}` (Section 3.1): `psi_zero`, `psi_apply_zero`, `psi_succ_eq_div`,
  `mul_psi_succ`, `differentiable_psi`, `analyticOnNhd_psi`, `psi_unique`.
- `\label{eq:magic-inverse}` and $\psi_1$/$\psi_2$ integral formulas (Section 3.1):
  `intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one`,
  `intervalIntegral_exp_I_mul_eq_smul_phiSeries_one`,
  `intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp`,
  `mul_phiSeries_one_eq_I_smul_one_sub_exp`,
  `neg_I_smul_phiSeries_one_mul_eq_one_sub_exp`,
  `inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one`,
  `inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral`,
  `double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two`,
  `double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two`,
  `double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one`,
  `mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one`,
  `inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two`.
- `\label{eq:inverse-1}` (Section 3.1): `isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos`,
  `isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos`,
  `hasSum_phiSeries_zero_pow_inv_one_sub_exp`, `hasSum_exp_I_nsmul_inv_one_sub_exp`,
  `tsum_exp_I_nsmul_eq_inv_one_sub_exp`,
  `inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one`.
- `\label{thm:radius}` and preconditioner $P_N$ (Section 3.2): `matExPre`, `commute_matExPre`,
  `matExPre_mul`, `mul_matExPre`, `tendsto_matExPre_inv_of_diagonalizable_im_pos`,
  `matExPre_mulVec_of_mulVec_eq_smul`, `matExPre_mul_mulVec_of_mulVec_eq_smul`,
  `sum_exp_I_mul_one_sub_exp_eq`, `roots_charpoly_matExPre_mul`, `spectrum_matExPre_mul`,
  `hasEigenvalue_matExPre_mul_iff`, `exists_eigenvalue_im_min`,
  `hasEigenvalue_matExPre_mul_mem_closedBall`,
  `hasEigenvalue_matExPre_mul_mem_closedBall_of_pos`,
  `spectrum_matExPre_mul_subset_closedBall`,
  `spectrum_matExPre_mul_subset_closedBall_of_pos`,
  `hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one`, `isUnit_matExPre_of_im_ge_pos`.

## Formalization notes

None.
-/

public section

open MeasureTheory Filter Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2506_03617

/-! ### Section 3.1: Entire $\psi_l$ Functions -/

section EntirePsi

/-- At index $0$, the scalar $\psi_0$ function agrees with the complex exponential:
$\psi_0(z) = \exp(z)$. -/
theorem psi_zero (z : ℂ) : NumericalAnalysis.phiSeries 0 z = Complex.exp z := by
  rw [NumericalAnalysis.phiSeries_zero, Complex.exp_eq_exp_ℂ]

/-- At $z = 0$, the scalar $\psi_l$ function takes the value $1 / l!$. -/
theorem psi_apply_zero (l : ℕ) :
    NumericalAnalysis.phiSeries l (0 : ℂ) = 1 / (l.factorial : ℂ) := by
  rw [NumericalAnalysis.phiSeries_apply_zero_field, one_div]

/-- For every nonzero $z \in \mathbb{C}$, the scalar $\psi_l$ family satisfies the division
recurrence $\psi_{l+1}(z) = (\psi_l(z) - 1 / l!) / z$. -/
theorem psi_succ_eq_div (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    NumericalAnalysis.phiSeries (l + 1) z =
      (NumericalAnalysis.phiSeries l z - 1 / (l.factorial : ℂ)) / z := by
  rw [NumericalAnalysis.phiSeries_succ_eq_div l hz, one_div]

/-- Singularity-free polynomial-multiplied recurrence valid for all $z \in \mathbb{C}$:
$z \psi_{l+1}(z) = \psi_l(z) - 1 / l!$. -/
theorem mul_psi_succ (l : ℕ) (z : ℂ) :
    z * NumericalAnalysis.phiSeries (l + 1) z =
      NumericalAnalysis.phiSeries l z - 1 / (l.factorial : ℂ) := by
  have h := NumericalAnalysis.mul_phiSeries_succ l z
  rw [← Algebra.algebraMap_eq_smul_one, map_inv₀, map_natCast, ← one_div] at h
  exact h

private lemma continuousAt_psi_zero (l : ℕ) :
    ContinuousAt (fun z : ℂ ↦ NumericalAnalysis.phiSeries l z) 0 := by
  have hsum_bound : Summable (fun k : ℕ ↦ ((k + l).factorial : ℝ)⁻¹) := by
    refine (NumericalAnalysis.norm_summable_phiSeries_term l (1 : ℂ)).congr fun k ↦ ?_
    rw [one_pow, norm_smul, norm_one, mul_one, norm_inv, ← Rat.norm_cast_real,
      Rat.cast_natCast, Real.norm_natCast]
  have hcont : ContinuousOn (fun z : ℂ ↦
      ∑' k : ℕ, (((k + l).factorial : ℂ)⁻¹) * z ^ k) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum
      (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn) hsum_bound
      fun k z hz ↦ ?_
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_le_one₀ (norm_nonneg z) hz)
  have heq : (fun z : ℂ ↦ NumericalAnalysis.phiSeries l z) =
      fun z : ℂ ↦ ∑' k : ℕ, (((k + l).factorial : ℂ)⁻¹) * z ^ k := by
    ext z
    rw [NumericalAnalysis.phiSeries_eq_tsum ℂ]
    simp only [smul_eq_mul]
  rw [heq]
  exact hcont.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)

/-- Every function $\psi_l : \mathbb{C} \to \mathbb{C}$ in the recurrence hierarchy is complex
differentiable everywhere on $\mathbb{C}$ (entire). -/
theorem differentiable_psi (l : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ NumericalAnalysis.phiSeries l z) := by
  induction l with
  | zero =>
    have heq : (fun z : ℂ ↦ NumericalAnalysis.phiSeries 0 z) = Complex.exp :=
      funext psi_zero
    rw [heq]
    exact Complex.differentiable_exp
  | succ l ih =>
    have hpunct : ∀ z : ℂ, z ≠ 0 →
        DifferentiableAt ℂ (fun w : ℂ ↦ NumericalAnalysis.phiSeries (l + 1) w) z := by
      intro z hz
      have hdiv : DifferentiableAt ℂ
          (fun w : ℂ ↦ (NumericalAnalysis.phiSeries l w - 1 / (l.factorial : ℂ)) / w) z :=
        ((ih z).sub (differentiableAt_const _)).div differentiableAt_id hz
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact psi_succ_eq_div l hw
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        ?_ (continuousAt_psi_zero (l + 1))).differentiableAt
      exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall hpunct)
    · exact hpunct z hz

/-- Every function $\psi_l : \mathbb{C} \to \mathbb{C}$ is complex analytic on neighborhoods across
all of $\mathbb{C}$. -/
theorem analyticOnNhd_psi (l : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ NumericalAnalysis.phiSeries l z) Set.univ :=
  fun z _ ↦ (differentiable_psi l).analyticAt z

/-- Any family $f : \mathbb{N} \to \mathbb{C} \to \mathbb{C}$ of continuous functions satisfying
$f_0 = \exp$ and $f_{l+1}(z) = (f_l(z) - 1 / l!) / z$ for all $z \ne 0$ coincides identically
with `NumericalAnalysis.phiSeries`. -/
theorem psi_unique {f : ℕ → ℂ → ℂ} (hf_cont : ∀ l, Continuous (f l))
    (hf0 : f 0 = Complex.exp)
    (hrec : ∀ l z, z ≠ 0 → f (l + 1) z = (f l z - 1 / (l.factorial : ℂ)) / z) :
    f = fun l z ↦ NumericalAnalysis.phiSeries l z := by
  funext l
  induction l with
  | zero =>
    funext z
    rw [hf0, psi_zero]
  | succ l ih =>
    have haway : ∀ z : ℂ, z ≠ 0 → f (l + 1) z = NumericalAnalysis.phiSeries (l + 1) z := by
      intro z hz
      rw [hrec l z hz, ih, psi_succ_eq_div l hz]
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · have hseq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hne : ∀ n : ℕ, ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := fun n ↦ by
        exact_mod_cast one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)
      have h1 : Tendsto (fun n : ℕ ↦ f (l + 1) ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
          atTop (𝓝 (f (l + 1) 0)) :=
        ((hf_cont (l + 1)).tendsto 0).comp hseq
      have h2 : Tendsto (fun n : ℕ ↦
          NumericalAnalysis.phiSeries (l + 1) ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
          atTop (𝓝 (NumericalAnalysis.phiSeries (l + 1) 0)) :=
        (((differentiable_psi (l + 1)).continuous).tendsto 0).comp hseq
      have heq_seq : (fun n : ℕ ↦ f (l + 1) ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) =
          fun n : ℕ ↦ NumericalAnalysis.phiSeries (l + 1) ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) :=
        funext fun n ↦ haway _ (hne n)
      rw [heq_seq] at h1
      exact tendsto_nhds_unique h1 h2
    · exact haway z hz

end EntirePsi

/-! ### Section 3.1: Matrix Exponential Integrals and Exact Inverse Identities -/

section MatrixInverseFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Norm-instance-free matrix-vector single-integral identity: for any $A \in M_\iota(\mathbb{C})$,
$t \in \mathbb{R}$, and $v \in \mathbb{C}^\iota$,
$\int_0^t \exp(\mathrm{i} \tau A) v\,d\tau = (t \psi_1(\mathrm{i} t A)) v$. -/
theorem intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one
    (A : Matrix ι ι ℂ) (t : ℝ) (v : ι → ℂ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v =
      ((t : ℂ) • NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) *ᵥ v :=
  @NumericalAnalysis.intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one ι _ _ A t v

/-- Singularity-free algebraic $\psi_1$ relation valid for all $A \in M_\iota(\mathbb{C})$ and
$t \in \mathbb{R}$: $A (t \psi_1(\mathrm{i} t A)) = \mathrm{i} (I - \exp(\mathrm{i} t A))$. -/
theorem mul_phiSeries_one_eq_I_smul_one_sub_exp (A : Matrix ι ι ℂ) (t : ℝ) :
    A * ((t : ℂ) • NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) =
      Complex.I • (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) :=
  @NumericalAnalysis.mul_phiSeries_one_eq_I_smul_one_sub_exp ι _ _ A t

/-- Right-multiplied algebraic $\psi_1$ identity valid for all $A \in M_\iota(\mathbb{C})$ and
$t \in \mathbb{R}$: $((-\mathrm{i} t) \psi_1(\mathrm{i} t A)) A = I - \exp(\mathrm{i} t A)$. -/
theorem neg_I_smul_phiSeries_one_mul_eq_one_sub_exp (A : Matrix ι ι ℂ) (t : ℝ) :
    ((-Complex.I * (t : ℂ)) •
        NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) * A =
      1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A) :=
  @NumericalAnalysis.neg_I_smul_phiSeries_one_mul_eq_one_sub_exp ι _ _ A t

/-- Exact $\psi_1$ matrix inverse identity: when $A$ and $I - \exp(\mathrm{i} t A)$ are invertible,
$A^{-1} = -\mathrm{i} t (I - \exp(\mathrm{i} t A))^{-1} \psi_1(\mathrm{i} t A)$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one {A : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A) (hExp : IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) :
    A⁻¹ = (-Complex.I * (t : ℂ)) •
      ((1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ *
        NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) :=
  @NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one ι _ _ A t hA hExp

/-! #### Neumann-Series Inverse Formula for Diagonalizable Positive-Imaginary-Spectrum Matrices -/

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible and $\mathrm{Im}(d_i) > 0$ for all $i$,
then $A$ is invertible. -/
theorem isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) : IsUnit A :=
  @NumericalAnalysis.isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos ι _ _ A V d hV hAdiag hd

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$,
and $t > 0$, then $I - \exp(\mathrm{i} t A)$ is invertible. -/
theorem isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    {t : ℝ} (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) :=
  @NumericalAnalysis.isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos
    ι _ _ A V d t hV hAdiag hd ht

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$,
and $t > 0$, the Neumann series $\sum_{n=0}^\infty \psi_0(\mathrm{i} t A)^n$ converges in the
standard entrywise topology on $M_\iota(\mathbb{C})$ to $(I - \exp(\mathrm{i} t A))^{-1}$. -/
theorem hasSum_phiSeries_zero_pow_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n)
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ :=
  @NumericalAnalysis.hasSum_phiSeries_zero_pow_inv_one_sub_exp ι _ _ A V d t hV hAdiag hd ht

/-- Exponential-multiple form of the Neumann-series identity: under the hypotheses of
`hasSum_phiSeries_zero_pow_inv_one_sub_exp`,
$\sum_{n=0}^\infty \exp(\mathrm{i} n t A) = (I - \exp(\mathrm{i} t A))^{-1}$. -/
theorem hasSum_exp_I_nsmul_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ NormedSpace.exp ((Complex.I * (((n : ℕ) : ℂ) * (t : ℂ))) • A))
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ :=
  @NumericalAnalysis.hasSum_exp_I_nsmul_inv_one_sub_exp ι _ _ A V d t hV hAdiag hd ht

/-- Infinite-sum identity
$\sum_{n=0}^\infty \exp(\mathrm{i} n t A) = (I - \exp(\mathrm{i} t A))^{-1}$ in the entrywise
topology on $M_\iota(\mathbb{C})$. -/
theorem tsum_exp_I_nsmul_eq_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    (∑' n : ℕ, NormedSpace.exp ((Complex.I * (((n : ℕ) : ℂ) * (t : ℂ))) • A)) =
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ :=
  @NumericalAnalysis.tsum_exp_I_nsmul_eq_inv_one_sub_exp ι _ _ A V d t hV hAdiag hd ht

/-- Neumann-series matrix inverse formula in terms of $\psi_0$ and $\psi_1$: if
$A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$, and
$t > 0$, then
$A^{-1} = -\mathrm{i} t \left(\sum_{n=0}^\infty \psi_0(\mathrm{i} t A)^n\right)
\psi_1(\mathrm{i} t A)$. -/
theorem inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one
    {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    A⁻¹ = (-Complex.I * (t : ℂ)) •
      ((∑' n : ℕ, (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *
        NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) :=
  @NumericalAnalysis.inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one
    ι _ _ A V d t hV hAdiag hd ht

/-! #### Double-Integral Representation and $\psi_2$ Matrix Inverse Formula -/

/-- Norm-instance-free matrix-vector double-integral identity: for any $A \in M_\iota(\mathbb{C})$,
$h \ne 0$, and $v \in \mathbb{C}^\iota$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A) v\,d\tau\,ds =
(h \psi_2(\mathrm{i} h A)) v$. -/
theorem double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two
    (A : Matrix ι ι ℂ) {h : ℝ} (hh : h ≠ 0) (v : ι → ℂ) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v) =
      ((h : ℂ) • NumericalAnalysis.phiSeries 2 ((Complex.I * (h : ℂ)) • A)) *ᵥ v :=
  @NumericalAnalysis.double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two
    ι _ _ A h hh v

/-- Singularity-free algebraic $\psi_2$ relation valid for all $A \in M_\iota(\mathbb{C})$ and
$h \in \mathbb{R}$: $A (h \psi_2(\mathrm{i} h A)) = \mathrm{i} (I - \psi_1(\mathrm{i} h A))$. -/
theorem mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one (A : Matrix ι ι ℂ) (h : ℝ) :
    A * ((h : ℂ) • NumericalAnalysis.phiSeries 2 ((Complex.I * (h : ℂ)) • A)) =
      Complex.I • (1 - NumericalAnalysis.phiSeries 1 ((Complex.I * (h : ℂ)) • A)) :=
  @NumericalAnalysis.mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one ι _ _ A h

/-- Exact $\psi_2$ matrix inverse formula: when $A$ and $I - \psi_1(\mathrm{i} h A)$ are
invertible, $A^{-1} = -\mathrm{i} h (I - \psi_1(\mathrm{i} h A))^{-1} \psi_2(\mathrm{i} h A)$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two
    {A : Matrix ι ι ℂ} {h : ℝ} (hA : IsUnit A)
    (hPsi : IsUnit (1 - NumericalAnalysis.phiSeries 1 ((Complex.I * (h : ℂ)) • A))) :
    A⁻¹ = (-Complex.I * (h : ℂ)) •
      ((1 - NumericalAnalysis.phiSeries 1 ((Complex.I * (h : ℂ)) • A))⁻¹ *
        NumericalAnalysis.phiSeries 2 ((Complex.I * (h : ℂ)) • A)) :=
  @NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two
    ι _ _ A h hA hPsi

end MatrixInverseFormulas

/-! #### Matrix-Valued Bochner Integral Identities -/

section MatrixBochnerIntegrals

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-valued Bochner single-integral identity:
$\int_0^t \exp(\mathrm{i} \tau A)\,d\tau = t \psi_1(\mathrm{i} t A)$. -/
theorem intervalIntegral_exp_I_mul_eq_smul_phiSeries_one (A : Matrix ι ι ℂ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) =
      (t : ℂ) • NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A) :=
  @NumericalAnalysis.intervalIntegral_exp_I_mul_eq_smul_phiSeries_one ι _ _ A t

/-- Resolvent-explicit matrix-valued Bochner single-integral identity: when $A$ is invertible,
$\int_0^t \exp(\mathrm{i} \tau A)\,d\tau = \mathrm{i} A^{-1} (I - \exp(\mathrm{i} t A))$. -/
theorem intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) =
      Complex.I • (A⁻¹ * (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) :=
  @NumericalAnalysis.intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp ι _ _ A hA t

/-- Matrix-valued integral form of the exact exponential inverse identity: when $A$ and
$I - \exp(\mathrm{i} t A)$ are invertible,
$A^{-1} = -\mathrm{i} (I - \exp(\mathrm{i} t A))^{-1} \int_0^t \exp(\mathrm{i} \tau A)\,d\tau$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral {A : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A) (hExp : IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) :
    A⁻¹ = (-Complex.I) •
      ((1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ *
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) :=
  @NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral ι _ _ A t hA hExp

/-- Matrix-valued Bochner double-integral identity: for $h \ne 0$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A)\,d\tau\,ds = h \psi_2(\mathrm{i} h A)$. -/
theorem double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two
    (A : Matrix ι ι ℂ) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) =
      (h : ℂ) • NumericalAnalysis.phiSeries 2 ((Complex.I * (h : ℂ)) • A) :=
  @NumericalAnalysis.double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two ι _ _ A h hh

/-- Resolvent-explicit matrix-valued Bochner double-integral identity: when $A$ is invertible and
$h \ne 0$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A)\,d\tau\,ds =
\mathrm{i} A^{-1} (I - \psi_1(\mathrm{i} h A))$. -/
theorem double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) =
      Complex.I • (A⁻¹ * (1 - NumericalAnalysis.phiSeries 1 ((Complex.I * (h : ℂ)) • A))) :=
  @NumericalAnalysis.double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one
    ι _ _ A hA h hh

end MatrixBochnerIntegrals

/-! ### Section 3.2: MatExPre Preconditioner $P_N$ and Spectral Clustering -/

section MatExPre

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The truncated matrix-exponential preconditioner
$P_N = -\mathrm{i} t \left(\sum_{n=0}^N \psi_0(\mathrm{i} t A)^n\right) \psi_1(\mathrm{i} t A)$
approximating $A^{-1}$ using $N + 1$ Neumann terms. -/
@[expose] noncomputable def matExPre (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) : Matrix ι ι ℂ :=
  (-Complex.I * (t : ℂ)) •
    ((∑ n ∈ Finset.range (N + 1),
        (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *
      NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A))

/-- Definitional expansion of `matExPre`. -/
theorem matExPre_def (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    matExPre A t N =
      (-Complex.I * (t : ℂ)) •
        ((∑ n ∈ Finset.range (N + 1),
            (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *
          NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) :=
  rfl

/-- At step size $t = 0$, the preconditioner `matExPre A 0 N` vanishes. -/
@[simp, grind =]
theorem matExPre_zero_step (A : Matrix ι ι ℂ) (N : ℕ) : matExPre A 0 N = 0 := by
  simp [matExPre]

/-- The preconditioner $P_N$ commutes with $A$ for all $A \in M_\iota(\mathbb{C})$,
$t \in \mathbb{R}$, and $N \in \mathbb{N}$. -/
theorem commute_matExPre (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    Commute (matExPre A t N) A := by
  rw [matExPre_def]
  have hcomm_smul : Commute ((Complex.I * (t : ℂ)) • A) A :=
    (Commute.refl A).smul_left _
  have hcomm0 : Commute (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) A :=
    NumericalAnalysis.matrix_commute_phiSeries 0 hcomm_smul
  have hcomm1 : Commute (NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A)) A :=
    NumericalAnalysis.matrix_commute_phiSeries 1 hcomm_smul
  have hsum : Commute (∑ n ∈ Finset.range (N + 1),
      (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) A := by
    rw [commute_iff_eq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (hcomm0.pow_left n).eq
  exact (hsum.mul_left hcomm1).smul_left _

/-- Exact telescoping identity for the right-preconditioned matrix:
$P_N A = I - \exp(\mathrm{i} (N + 1) t A)$, valid for every complex square matrix $A$ without
invertibility or diagonalizability hypotheses. -/
theorem matExPre_mul (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    matExPre A t N * A =
      1 - NormedSpace.exp ((Complex.I * (((N + 1 : ℕ) : ℂ) * (t : ℂ))) • A) := by
  rw [matExPre_def, Algebra.smul_mul_assoc, Matrix.mul_assoc, ← Algebra.mul_smul_comm,
    ← Algebra.smul_mul_assoc (r := -Complex.I * (t : ℂ)),
    neg_I_smul_phiSeries_one_mul_eq_one_sub_exp, ← NumericalAnalysis.matrix_phiSeries_zero]
  rw [geom_sum_mul_neg, NumericalAnalysis.matrix_phiSeries_zero, ← Matrix.exp_nsmul]
  congr 2
  ext r c
  simp [nsmul_eq_mul]
  ring

/-- Left-preconditioned telescoping identity:
$A P_N = I - \exp(\mathrm{i} (N + 1) t A)$. -/
theorem mul_matExPre (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    A * matExPre A t N =
      1 - NormedSpace.exp ((Complex.I * (((N + 1 : ℕ) : ℂ) * (t : ℂ))) • A) :=
  (commute_matExPre A t N).symm.eq.trans (matExPre_mul A t N)

/-- Under the diagonalizable positive-imaginary-spectrum hypotheses of the Neumann inverse formula,
the truncated preconditioners $P_N$ converge entrywise to $A^{-1}$ as $N \to \infty$. -/
theorem tendsto_matExPre_inv_of_diagonalizable_im_pos {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ matExPre A t N) atTop (𝓝 A⁻¹) := by
  have hsum := hasSum_phiSeries_zero_pow_inv_one_sub_exp hV hAdiag hd ht
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n)
      atTop (𝓝 (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hA := isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos hV hAdiag hd
  have hExp := isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos hV hAdiag hd ht
  rw [inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one hA hExp]
  have hcont : Continuous (fun M : Matrix ι ι ℂ ↦
      (-Complex.I * (t : ℂ)) •
        (M * NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • A))) :=
    (continuous_id.matrix_mul continuous_const).const_smul (-Complex.I * (t : ℂ))
  exact (hcont.tendsto _).comp hpartial

private lemma phiSeries_smul_mulVec_of_mulVec_eq_smul {A : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℂ}
    (hv : A *ᵥ v = lam • v) (j : ℕ) (c : ℂ) :
    NumericalAnalysis.phiSeries j (c • A) *ᵥ v = NumericalAnalysis.phiSeries j (c * lam) • v := by
  have hpow : ∀ k : ℕ, ((c • A) ^ k) *ᵥ v = ((c * lam) ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']
      congr 1; ring
  have hmat := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum j (c • A) v
  have hscal : HasSum (fun k : ℕ ↦ ((((k + j).factorial : ℚ)⁻¹) • (c * lam) ^ k) • v)
      (NumericalAnalysis.phiSeries j (c * lam) • v) := by
    let smulHom : ℂ →+ (ι → ℂ) :=
      { toFun := fun z ↦ z • v
        map_zero' := zero_smul ℂ v
        map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ v }
    have hcont : Continuous smulHom := continuous_id.smul continuous_const
    exact (NumericalAnalysis.hasSum_phiSeries j (c * lam)).map smulHom hcont
  have hmat' : HasSum (fun k : ℕ ↦ ((((k + j).factorial : ℚ)⁻¹) • (c * lam) ^ k) • v)
      (NumericalAnalysis.phiSeries j (c • A) *ᵥ v) := by
    refine hmat.congr_fun fun k ↦ ?_
    rw [hpow k, smul_assoc]
  exact hmat'.unique hscal

/-- Eigenvector preservation for $P_N$: every eigenvector $v$ of $A$ with $A v = \lambda v$ is an
eigenvector of $P_N$ with eigenvalue
$-\mathrm{i} t \left(\sum_{n=0}^N \psi_0(\mathrm{i} t \lambda)^n\right)
\psi_1(\mathrm{i} t \lambda)$. -/
theorem matExPre_mulVec_of_mulVec_eq_smul {A : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℂ}
    (hv : A *ᵥ v = lam • v) (t : ℝ) (N : ℕ) :
    matExPre A t N *ᵥ v =
      ((-Complex.I * (t : ℂ)) *
        (∑ n ∈ Finset.range (N + 1),
          (NumericalAnalysis.phiSeries 0 (Complex.I * (t : ℂ) * lam)) ^ n) *
        NumericalAnalysis.phiSeries 1 (Complex.I * (t : ℂ) * lam)) • v := by
  have hpow0 : ∀ n : ℕ,
      ((NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *ᵥ v =
        ((NumericalAnalysis.phiSeries 0 (Complex.I * (t : ℂ) * lam)) ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        phiSeries_smul_mulVec_of_mulVec_eq_smul hv 0 (Complex.I * (t : ℂ)), smul_smul, pow_succ']
      congr 1; ring
  rw [matExPre_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    phiSeries_smul_mulVec_of_mulVec_eq_smul hv 1 (Complex.I * (t : ℂ)),
    Matrix.mulVec_smul, Matrix.sum_mulVec]
  have hsum : (∑ n ∈ Finset.range (N + 1),
        ((NumericalAnalysis.phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *ᵥ v) =
      (∑ n ∈ Finset.range (N + 1),
        (NumericalAnalysis.phiSeries 0 (Complex.I * (t : ℂ) * lam)) ^ n) • v := by
    simp_rw [hpow0, Finset.sum_smul]
  rw [hsum, smul_smul, smul_smul]
  congr 1; ring

/-- Scalar geometric telescoping identity for the eigenvalue multiplier of $P_N A$:
$\left(\sum_{n=0}^N \exp(\mathrm{i} n t \lambda)\right)(1 - \exp(\mathrm{i} t \lambda)) =
1 - \exp(\mathrm{i} (N + 1) t \lambda)$. -/
theorem sum_exp_I_mul_one_sub_exp_eq (t : ℝ) (N : ℕ) (lam : ℂ) :
    (∑ n ∈ Finset.range (N + 1),
        Complex.exp (Complex.I * ((n : ℕ) : ℂ) * (t : ℂ) * lam)) *
      (1 - Complex.exp (Complex.I * (t : ℂ) * lam)) =
    1 - Complex.exp (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam) := by
  have hterm : ∀ n : ℕ, Complex.exp (Complex.I * ((n : ℕ) : ℂ) * (t : ℂ) * lam) =
      (Complex.exp (Complex.I * (t : ℂ) * lam)) ^ n := fun n ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  exact geom_sum_mul_neg _ (N + 1)

/-- Eigenvector action of the preconditioned operator $P_N A$: if $A v = \lambda v$, then
$(P_N A) v = (1 - \exp(\mathrm{i} (N + 1) t \lambda)) v$. -/
theorem matExPre_mul_mulVec_of_mulVec_eq_smul {A : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℂ}
    (hv : A *ᵥ v = lam • v) (t : ℝ) (N : ℕ) :
    (matExPre A t N * A) *ᵥ v =
      (1 - Complex.exp (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam)) • v := by
  rw [matExPre_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← NumericalAnalysis.matrix_phiSeries_zero, phiSeries_smul_mulVec_of_mulVec_eq_smul hv 0,
    psi_zero, sub_smul, one_smul, ← mul_assoc Complex.I]

/-! #### Exact Spectral Mapping and Closed-Disk Clustering via Schur Triangularization -/

private lemma reindex_pow_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) (k : ℕ) (i j : n) :
    ((Matrix.reindex e e M) ^ k) i j = (M ^ k) (e.symm i) (e.symm j) := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i (e l)]
    simp [e.symm_apply_apply]

private lemma exp_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℂ) :
    Matrix.reindex e e (NormedSpace.exp M) = NormedSpace.exp (Matrix.reindex e e M) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq M (Matrix.reindex e e M) (e.symm i) (e.symm j)
    i j fun k ↦ (reindex_pow_apply e M k i j).symm

/-- Exact characteristic-root mapping for $P_N A$ (counted with algebraic multiplicity) valid for
every complex square matrix $A \in M_\iota(\mathbb{C})$ without diagonalizability assumptions:
the characteristic roots of $P_N A$ are obtained by applying
$\lambda \mapsto 1 - \exp(\mathrm{i} (N + 1) t \lambda)$ to the characteristic roots of $A$. -/
theorem roots_charpoly_matExPre_mul (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    (matExPre A t N * A).charpoly.roots =
      A.charpoly.roots.map
        (fun lam : ℂ ↦ 1 - Complex.exp (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam)) := by
  let c : ℂ := Complex.I * (((N + 1 : ℕ) : ℂ) * (t : ℂ))
  rw [matExPre_mul]
  change (1 - NormedSpace.exp (c • A)).charpoly.roots = _
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Matrix.reindex e e A
  have hreind : Matrix.reindex e e ((1 : Matrix ι ι ℂ) - NormedSpace.exp (c • A)) =
      1 - NormedSpace.exp (c • A') := by
    have hsmul : Matrix.reindex e e (c • A) = c • A' := by ext i j; simp [A']
    have hsub : Matrix.reindex e e ((1 : Matrix ι ι ℂ) - NormedSpace.exp (c • A)) =
        1 - Matrix.reindex e e (NormedSpace.exp (c • A)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, e.symm.injective.eq_iff]
    rw [hsub, exp_reindex, hsmul]
  rw [← Matrix.charpoly_reindex e (1 - NormedSpace.exp (c • A)), hreind,
    ← Matrix.charpoly_reindex e A]
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A'
  let T := star U * A' * U
  have hU_left : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, hU_right⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU_left
  have hconj_exp : star U * (1 - NormedSpace.exp (c • A')) * U =
      1 - NormedSpace.exp (c • T) := by
    have hcT : U⁻¹ * (c • A') * U = c • T := by
      rw [hU_inv]; simp only [T, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hexp := Matrix.exp_conj' U (c • A') hU_unit
    rw [hcT, hU_inv] at hexp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_left, hexp]
  have hT_smul : (c • T).IsUpperTriangular := fun i j hji ↦ by
    change c * (star U * A' * U) i j = 0
    rw [hT hji, mul_zero]
  have hT_exp : (1 - NormedSpace.exp (c • T)).IsUpperTriangular :=
    Matrix.blockTriangular_one.sub hT_smul.exp
  have hT_conj_tri : (star U * (1 - NormedSpace.exp (c • A')) * U).IsUpperTriangular := by
    rwa [hconj_exp]
  rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT_conj_tri,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [hconj_exp, Matrix.sub_apply, Matrix.one_apply_eq, hT_smul.exp_apply_diag,
    Matrix.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  dsimp only [Function.comp_apply, T, c]
  ring_nf

/-- Exact spectral mapping theorem for the preconditioned operator $P_N A$ over $\mathbb{C}$,
valid for every complex square matrix $A \in M_\iota(\mathbb{C})$. -/
theorem spectrum_matExPre_mul (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) :
    spectrum ℂ (matExPre A t N * A) =
      (fun lam : ℂ ↦ 1 - Complex.exp (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam)) ''
        spectrum ℂ A := by
  ext μ
  rw [Set.mem_image, Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, roots_charpoly_matExPre_mul,
    Multiset.mem_map]
  refine ⟨fun ⟨lam, hlam, hμ⟩ ↦ ⟨lam, ?_, hμ⟩, fun ⟨lam, hlam, hμ⟩ ↦ ⟨lam, ?_, hμ⟩⟩
  · rwa [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  · rwa [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Eigenvalue characterization for $P_N A$: a scalar $\mu \in \mathbb{C}$ is an eigenvalue of
$P_N A$ if and only if $\mu = 1 - \exp(\mathrm{i} (N + 1) t \lambda)$ for some eigenvalue
$\lambda$ of $A$. -/
theorem hasEigenvalue_matExPre_mul_iff (A : Matrix ι ι ℂ) (t : ℝ) (N : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (matExPre A t N * A)) μ ↔
      ∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam ∧
        μ = 1 - Complex.exp (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam) := by
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    spectrum_matExPre_mul, Set.mem_image, eq_comm (a := μ)]

/-- Every nonempty complex square matrix $A \in M_\iota(\mathbb{C})$ possesses an eigenvalue
$\lambda_0$ attaining the minimum imaginary part $\lambda^* = \min_{\lambda} \mathrm{Im}(\lambda)$
across all eigenvalues of $A$. -/
theorem exists_eigenvalue_im_min [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ lamStar : ℝ,
      (∃ lam₀ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam₀ ∧ lam₀.im = lamStar) ∧
      ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lamStar ≤ lam.im := by
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = Fintype.card ι := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
  have hpos : 0 < A.charpoly.roots.card := hcard ▸ Fintype.card_pos
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  let S : Finset ℂ := A.charpoly.roots.toFinset
  have hS : S.Nonempty := ⟨z, Multiset.mem_toFinset.mpr hz⟩
  obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ := S.exists_min_image Complex.im hS
  have hmem_iff : ∀ w : ℂ, w ∈ S ↔ Module.End.HasEigenvalue (Matrix.toLin' A) w := fun w ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin',
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact ⟨lam₀.im, ⟨lam₀, (hmem_iff lam₀).mp hlam₀_mem, rfl⟩,
    fun lam hlam ↦ hlam₀_min lam ((hmem_iff lam).mpr hlam)⟩

/-- Closed-disk clustering of eigenvalues of $P_N A$: for any $A \in M_\iota(\mathbb{C})$, step
size $t \ge 0$, truncation order $N \in \mathbb{N}$, and real lower bound $\lambda^*$ such that
$\mathrm{Im}(\lambda) \ge \lambda^*$ for every eigenvalue $\lambda$ of $A$, every eigenvalue $\mu$
of $P_N A$ lies in the closed disk centered at $1$ of radius $\exp(-(N + 1) t \lambda^*)$. -/
theorem hasEigenvalue_matExPre_mul_mem_closedBall {A : Matrix ι ι ℂ} {t lamStar : ℝ} (N : ℕ)
    (ht : 0 ≤ t)
    (hA : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lamStar ≤ lam.im)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (matExPre A t N * A)) μ) :
    μ ∈ Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar)) := by
  obtain ⟨lam, hlam, rfl⟩ := (hasEigenvalue_matExPre_mul_iff A t N μ).mp hμ
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp]
  have hre : (Complex.I * ((N + 1 : ℕ) : ℂ) * (t : ℂ) * lam).re =
      -((N + 1 : ℕ) : ℝ) * t * lam.im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hre, Real.exp_le_exp]
  have hNt : 0 ≤ ((N + 1 : ℕ) : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
  nlinarith [hA lam hlam]

/-- Spectrum inclusion form of the closed-disk clustering bound for $P_N A$: when $t \ge 0$ and
every $\lambda \in \mathrm{spectrum}_{\mathbb{C}}(A)$ satisfies
$\mathrm{Im}(\lambda) \ge \lambda^*$, $\mathrm{spectrum}_{\mathbb{C}}(P_N A)$ is contained in the
closed disk centered at $1$ of radius $\exp(-(N + 1) t \lambda^*)$. -/
theorem spectrum_matExPre_mul_subset_closedBall {A : Matrix ι ι ℂ} {t lamStar : ℝ} (N : ℕ)
    (ht : 0 ≤ t) (hA : ∀ lam ∈ spectrum ℂ A, lamStar ≤ lam.im) :
    spectrum ℂ (matExPre A t N * A) ⊆
      Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar)) := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  refine hasEigenvalue_matExPre_mul_mem_closedBall N ht (fun lam hlam ↦ ?_) hμ
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at hlam
  exact hA lam hlam

/-- Strict-contraction form of the eigenvalue clustering bound: when $t > 0$ and every eigenvalue
$\lambda$ of $A$ satisfies $\mathrm{Im}(\lambda) \ge \lambda^* > 0$, every eigenvalue of $P_N A$
lies in the closed disk centered at $1$ of radius $\exp(-(N + 1) t \lambda^*) < 1$. -/
theorem hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one {A : Matrix ι ι ℂ} {t lamStar : ℝ}
    (N : ℕ) (ht : 0 < t) (hlamStar : 0 < lamStar)
    (hA : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lamStar ≤ lam.im)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (matExPre A t N * A)) μ) :
    μ ∈ Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar)) ∧
      Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar) < 1 := by
  refine ⟨hasEigenvalue_matExPre_mul_mem_closedBall N ht.le hA hμ, ?_⟩
  rw [Real.exp_lt_one_iff]
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  nlinarith [mul_pos (mul_pos hNpos ht) hlamStar]

/-- Closed-disk eigenvalue clustering of $P_N A$: when $t > 0$ and every
eigenvalue $\lambda$ of $A$ satisfies $\mathrm{Im}(\lambda) \ge \lambda^* > 0$, every eigenvalue
$\mu$ of $P_N A$ lies in the closed disk centered at $1$ of radius
$\exp(-(N + 1) t \lambda^*)$. -/
theorem hasEigenvalue_matExPre_mul_mem_closedBall_of_pos {A : Matrix ι ι ℂ} {t lamStar : ℝ}
    (N : ℕ) (ht : 0 < t) (hlamStar : 0 < lamStar)
    (hA : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lamStar ≤ lam.im)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (matExPre A t N * A)) μ) :
    μ ∈ Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar)) :=
  (hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one N ht hlamStar hA hμ).1

/-- Spectrum inclusion form of `\label{thm:radius}`: when $t > 0$ and every
$\lambda \in \mathrm{spectrum}_{\mathbb{C}}(A)$ satisfies
$\mathrm{Im}(\lambda) \ge \lambda^* > 0$, $\mathrm{spectrum}_{\mathbb{C}}(P_N A)$ is contained in
the closed disk centered at $1$ of radius $\exp(-(N + 1) t \lambda^*)$. -/
theorem spectrum_matExPre_mul_subset_closedBall_of_pos {A : Matrix ι ι ℂ} {t lamStar : ℝ}
    (N : ℕ) (ht : 0 < t) (hlamStar : 0 < lamStar)
    (hA : ∀ lam ∈ spectrum ℂ A, lamStar ≤ lam.im) :
    spectrum ℂ (matExPre A t N * A) ⊆
      Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t * lamStar)) := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  exact hasEigenvalue_matExPre_mul_mem_closedBall_of_pos N ht hlamStar
    (fun lam hlam ↦ hA lam (by
      rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at hlam))
    hμ

/-- When $t > 0$ and every eigenvalue $\lambda$ of $A$ satisfies
$\mathrm{Im}(\lambda) \ge \lambda^* > 0$, both the preconditioned operator $P_N A$ and the
preconditioner $P_N$ itself are invertible for every truncation order $N \in \mathbb{N}$. -/
theorem isUnit_matExPre_of_im_ge_pos {A : Matrix ι ι ℂ} {t lamStar : ℝ} (N : ℕ)
    (ht : 0 < t) (hlamStar : 0 < lamStar)
    (hA : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lamStar ≤ lam.im) :
    IsUnit (matExPre A t N * A) ∧ IsUnit (matExPre A t N) := by
  have hPA : IsUnit (matExPre A t N * A) := by
    by_contra hnot
    have h0_spec : (0 : ℂ) ∈ spectrum ℂ (matExPre A t N * A) := by
      rw [spectrum.mem_iff, map_zero, zero_sub]
      exact fun hneg ↦ hnot (by simpa using hneg.neg)
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h0_spec
    obtain ⟨hmem, hlt⟩ :=
      hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one N ht hlamStar hA h0_spec
    rw [Metric.mem_closedBall, dist_zero_left, norm_one] at hmem
    linarith
  refine ⟨hPA, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det] at hPA ⊢
  rw [Matrix.det_mul] at hPA
  exact isUnit_of_mul_isUnit_left hPA

end MatExPre

/-! ### Non-Degenerate Intended-Domain Witness ($2 \times 2$ Non-Normal Complex Matrix) -/

section Witness

/-- Concrete non-normal $2 \times 2$ complex matrix
$\begin{pmatrix} 1 + \mathrm{i} & 1 \\ 0 & 2 + 2\mathrm{i} \end{pmatrix}$ whose eigenvalues
$1 + \mathrm{i}$ and $2 + 2\mathrm{i}$ have strictly positive imaginary parts
($\mathrm{Im}(\lambda) \ge 1 > 0$), modeling a non-self-adjoint discretized Helmholtz matrix. -/
@[expose] def nonNormalHelmholtzWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 + Complex.I, 1], ![0, 2 + 2 * Complex.I]]

/-- Definitional expansion of `nonNormalHelmholtzWitness`. -/
theorem nonNormalHelmholtzWitness_def :
    nonNormalHelmholtzWitness = Matrix.of ![![1 + Complex.I, 1], ![0, 2 + 2 * Complex.I]] :=
  rfl

/-- `nonNormalHelmholtzWitness` is genuinely non-normal
($A^{\mathrm{H}} A \ne A A^{\mathrm{H}}$). -/
theorem not_isStarNormal_nonNormalHelmholtzWitness :
    ¬ IsStarNormal nonNormalHelmholtzWitness := by
  intro h
  have hcomm : nonNormalHelmholtzWitnessᴴ * nonNormalHelmholtzWitness =
      nonNormalHelmholtzWitness * nonNormalHelmholtzWitnessᴴ := star_comm_self' _
  have h00 := congrArg Complex.re (congrFun (congrFun hcomm 0) 0)
  simp [nonNormalHelmholtzWitness, Matrix.mul_apply, Fin.sum_univ_two] at h00

private lemma isUpperTriangular_nonNormalHelmholtzWitness :
    nonNormalHelmholtzWitness.IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j
  · exact absurd hji (lt_irrefl 0)
  · exact absurd hji (by decide)
  · rfl
  · exact absurd hji (lt_irrefl 1)

/-- The eigenvalues of `nonNormalHelmholtzWitness` are precisely $1 + \mathrm{i}$ and
$2 + 2\mathrm{i}$. -/
theorem hasEigenvalue_nonNormalHelmholtzWitness_iff (lam : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' nonNormalHelmholtzWitness) lam ↔
      lam = 1 + Complex.I ∨ lam = 2 + 2 * Complex.I := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_of_isUpperTriangular _ isUpperTriangular_nonNormalHelmholtzWitness,
    Fin.prod_univ_two]
  simp [Polynomial.IsRoot, sub_eq_zero, nonNormalHelmholtzWitness]

/-- Joint non-vacuity and intended-domain verification on `nonNormalHelmholtzWitness`:
it is a non-normal $2 \times 2$ complex matrix that is diagonalizable with positive-imaginary-part
eigenvalues ($\mathrm{Im}(\lambda) \ge 1 > 0$), and for every $t > 0$ and $N \in \mathbb{N}$ it
simultaneously satisfies the exact $\psi_1$ inverse identity, the Neumann-series inverse expansion,
and strict closed-disk eigenvalue clustering of `matExPre` around $1$ with radius
$\exp(-(N + 1) t) < 1$. -/
theorem nonNormalHelmholtzWitness_joint_verification {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ¬ IsStarNormal nonNormalHelmholtzWitness ∧
    IsUnit nonNormalHelmholtzWitness ∧
    nonNormalHelmholtzWitness⁻¹ = (-Complex.I * (t : ℂ)) •
      ((1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • nonNormalHelmholtzWitness))⁻¹ *
        NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • nonNormalHelmholtzWitness)) ∧
    nonNormalHelmholtzWitness⁻¹ = (-Complex.I * (t : ℂ)) •
      ((∑' n : ℕ,
          (NumericalAnalysis.phiSeries 0
            ((Complex.I * (t : ℂ)) • nonNormalHelmholtzWitness)) ^ n) *
        NumericalAnalysis.phiSeries 1 ((Complex.I * (t : ℂ)) • nonNormalHelmholtzWitness)) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' (matExPre nonNormalHelmholtzWitness t N * nonNormalHelmholtzWitness)) μ →
      μ ∈ Metric.closedBall (1 : ℂ) (Real.exp (-((N + 1 : ℕ) : ℝ) * t)) ∧
        Real.exp (-((N + 1 : ℕ) : ℝ) * t) < 1) := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1 + Complex.I]]
  let Vinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1, -(1 + Complex.I)⁻¹], ![0, (1 + Complex.I)⁻¹]]
  let d : Fin 2 → ℂ := ![1 + Complex.I, 2 + 2 * Complex.I]
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hVVinv : V * Vinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1I_ne]
  have hV : IsUnit V := isUnit_iff_exists_inv.mpr ⟨Vinv, hVVinv⟩
  have hVinv_eq : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hVVinv
  have hAdiag : nonNormalHelmholtzWitness = V * Matrix.diagonal d * V⁻¹ := by
    have hAV : nonNormalHelmholtzWitness * V = V * Matrix.diagonal d := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [nonNormalHelmholtzWitness, V, d, Matrix.mul_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
          zero_ne_one, ↓reduceIte] <;> ring
    rw [hVinv_eq, ← hAV, Matrix.mul_assoc, hVVinv, Matrix.mul_one]
  have hd : ∀ i : Fin 2, 0 < (d i).im := by
    intro i; fin_cases i <;> simp [d]
  have hA := isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos hV hAdiag hd
  have hExp := isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos hV hAdiag hd ht
  have heig_im : ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' nonNormalHelmholtzWitness) lam → 1 ≤ lam.im := by
    intro lam hlam
    rcases (hasEigenvalue_nonNormalHelmholtzWitness_iff lam).mp hlam with rfl | rfl <;> norm_num
  refine ⟨not_isStarNormal_nonNormalHelmholtzWitness, hA,
    inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one hA hExp,
    inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one hV hAdiag hd ht,
    fun μ hμ ↦ ?_⟩
  simpa only [mul_one] using
    hasEigenvalue_matExPre_mul_mem_closedBall_and_lt_one N ht one_pos heig_im hμ

end Witness

end Papers.arxiv_2506_03617
