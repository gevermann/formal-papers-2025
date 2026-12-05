module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.AnalyticLaplace
public import PaperLib.Combinatorics.Analytic.Multivariate.HolomorphicLaplace
public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.DaffodilUniqueness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import PaperLib.Combinatorics.Analytic.Multivariate.RankPeriodicity
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.BoundarySaddle
public import Papers.arxiv_2505_06028.Defs
public import Papers.arxiv_2505_06028.SaddlePointExistence

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Multivariate Laplace Preliminaries, Rank, and Periodicity (`arXiv:2505.06028`)

Formalization of Appendix A (multivariate Laplace method variants and phase-normalization
analysis) and Appendix A.1 of Emma Caizergues,
François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *Probability of a
Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
(`arXiv:2505.06028v1`).

## Main declarations

- `not_isEquivalent_laplace_of_phi_zero_ne_zero`, `isEquivalent_laplace_of_analyticAt`,
  `isEquivalent_laplace_of_analyticAt_shift`, `isEquivalent_laplace_of_analyticAt_at_point`,
  `isEquivalent_laplace_of_re_posDef`, `integral_mul_cexp_neg_nat_eq_shift`,
  `isEquivalent_laplace_of_re_posDef_shift`, `isEquivalent_laplace_of_re_posDef_at_point`:
  phase-normalization counterexample and analytic
  and $C^3$ multivariate Laplace asymptotic equivalences.
- `integer_kernel_basis`, `not_monomial_of_hasFullRank`, `laurentWeightedScale`,
  `laurentWeightedScale_eq_C_T_mul_iff`, `exists_laurentWeightedScale_of_supportRank`,
  `rank_characterization_iff`, `supportRank_eq_iff`, `skipIdx`, `dropCoord`, `elimCoord`,
  `coeff_eq_elimCoord_of_weighted_homog`: integer kernel basis,
  full-rank non-monomial property, Laurent weighted-scaling
  characterization, and variable elimination.
- `strictConvexOn_cumulantGF_appendix`, `univariate_isQPeriodic_iff`,
  `multivariate_isQPeriodic_iff_bivariate`, `multivariate_isQPeriodic_coe_mvPolynomial_iff`,
  `hasFullRank_and_isAperiodic_of_zero_and_basis_mem_support`,
  `multivariate_daffodil_bound_and_uniqueness`, `periodicElimCoord`,
  `coeff_eq_periodicElimCoord`, `unique_max_on_torus_iff_unique_max_on_torus`: cumulant strict
  convexity, periodicity equivalences, basis support criterion, multivariate Daffodil lemma,
  periodic coefficient reduction, and two-torus transfer.

## Source correspondence

- `arxiv.tex`:
  - Appendix A (`\label{th:multivariate_laplace_method}`, lines 1670–1717).
  - Appendix A.1 (`\label{sec_appendix-Elie-preliminaries}`, lines 1795–2440).

## Formalization notes

- In Appendix A (Theorem `\label{th:multivariate_laplace_method}`, lines 1670–1695 of
  `arXiv:2505.06028v1`), the displayed asymptotic formula omits the normalization hypothesis
  $\phi(\bm{0}) = 0$, which is subsequently noted at lines 1701–1709 via multiplication by
  $e^{-n \phi(\bm{0})}$; `not_isEquivalent_laplace_of_phi_zero_ne_zero` records a concrete
  one-dimensional counterexample when $\phi(0) = i \neq 0$.
-/
public section

namespace Papers.arxiv_2505_06028

open MeasureTheory Filter Asymptotics MvPowerSeries
open scoped Topology

/-! ### 1. Appendix A: Multivariate Laplace Phase Normalization and $C^3$ Variants -/

/-- Counterexample showing that Theorem `\label{th:multivariate_laplace_method}` (`arxiv.tex`,
lines 1670–1695) requires $\phi(\bm{0}) = 0$: on $C = [-1, 1]^1 \subseteq \mathbb{R}^1$ with
$A \equiv 1$, $\phi(x) = i + \frac{1}{2} x_0^2$, and $H = [1]$, all stated hypotheses hold while
$\phi(0) = i \neq 0$ causes the unshifted asymptotic equivalence to fail. -/
theorem not_isEquivalent_laplace_of_phi_zero_ne_zero :
    let C : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
    let A : (Fin 1 → ℝ) → ℂ := fun _ ↦ 1
    let φ : (Fin 1 → ℝ) → ℂ := fun x ↦ Complex.I + (1 / 2 : ℂ) * (x 0 : ℂ) ^ 2
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    IsCompact C ∧ C ∈ 𝓝 (0 : Fin 1 → ℝ) ∧ (∀ x ∈ C, x ≠ 0 → 0 < (φ x).re) ∧
      fderiv ℝ φ 0 = 0 ∧
      (∀ j k : Fin 1,
        H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1)) ∧
      H.det = 1 ∧ A 0 ≠ 0 ∧ φ 0 ≠ 0 ∧
      ¬ Asymptotics.IsEquivalent atTop
          (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
          (fun n : ℕ ↦ (((2 * Real.pi / (n : ℝ)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            A 0 / (H.det ^ (1 / 2 : ℂ))) := by
  intro C A φ H
  obtain ⟨hpos, hdf0, hφ0_ne, hdiv⟩ := Matrix.not_convergent_laplace_nonzero_phase_dim_one
  have hC_nhds : C ∈ 𝓝 (0 : Fin 1 → ℝ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun x hx i _ ↦ by
      have hi : |x i| < 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt (by simpa using hx)
      exact ⟨by linarith [(abs_lt.mp hi).1], (abs_lt.mp hi).2.le⟩
  have hH_entry : ∀ j k : Fin 1,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1) := fun j k ↦ by
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    let L : (Fin 1 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    have hfd : ∀ x : Fin 1 → ℝ, HasFDerivAt φ ((x 0 : ℂ) • L) x := fun x ↦ by
      have hsq : HasFDerivAt (fun y : Fin 1 → ℝ ↦ (y 0 : ℂ) ^ 2) ((2 * (x 0 : ℂ)) • L) x := by
        simp_rw [sq]; refine (HasFDerivAt.mul (𝕜 := ℝ) L.hasFDerivAt L.hasFDerivAt).congr_fderiv ?_
        ext v; simp [L, ContinuousLinearMap.proj_apply]; ring
      refine ((hsq.const_smul (1 / 2 : ℂ)).const_add Complex.I).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hlin : (fun x : Fin 1 → ℝ ↦ fderiv ℝ φ x (Pi.single 0 1)) = L := by
      ext x; rw [(hfd x).fderiv]; simp [L, ContinuousLinearMap.proj_apply]
    rw [hlin, L.fderiv]; simp [H, L, ContinuousLinearMap.proj_apply]
  refine ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, hC_nhds, hpos, hdf0, hH_entry,
    Matrix.det_one, one_ne_zero, hφ0_ne, fun heq ↦ hdiv ⟨((Real.sqrt (2 * Real.pi) : ℝ) : ℂ), ?_⟩⟩
  have hrhs_ne : ∀ᶠ n : ℕ in atTop,
      (((2 * Real.pi / (n : ℝ)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * A 0 / (H.det ^ (1 / 2 : ℂ)) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      simp only [A, H, Matrix.det_one, Complex.one_cpow, div_one, mul_one]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
        (div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr hn)) _).ne'
  have hmul := ((Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne).mp heq).const_mul
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  rw [mul_one] at hmul
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow : (2 * Real.pi / (n : ℝ)) ^ ((1 : ℝ) / 2) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (mul_pos zero_lt_two Real.pi_pos).le]
  simp only [Pi.div_apply, A, H, Matrix.det_one, Complex.one_cpow, div_one, mul_one, one_mul, hrpow,
    Complex.ofReal_div]
  have hs_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
  have hsn_ne : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  rw [show (∫ x in C, Complex.exp (-(n : ℂ) * φ x)) =
      ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
        Complex.exp (-((n : ℂ) * (Complex.I * 2 + (x 0 : ℂ) ^ 2)) / 2) from
    integral_congr_ae (Eventually.of_forall fun x ↦ congr_arg Complex.exp (by simp only [φ]; ring))]
  field_simp [hs_ne, hsn_ne]

/-- Positive-definite real-part $C^3$ multivariate Laplace asymptotic equivalence (`arxiv.tex`,
Theorem `\label{th:multivariate_laplace_method}`, lines 1670–1695, with $\phi(\bm{0}) = 0$). -/
theorem isEquivalent_laplace_of_re_posDef {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ_cd : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_posDef : (H.map Complex.re).PosDef) (hA0 : A 0 ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ Matrix.complexGaussianIntegral H * A 0 /
        (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) := by
  have hlim := Matrix.tendsto_laplace_of_contDiffAt_three_re_posDef hC_compact hC_nhds hA_cont
    hφ_cont hφ_cd hφ0 hdf0 hφ_pos hH_entry hH_posDef
  have hdiff0 := (hφ_cd.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hB : ∀ a b : Fin d, fderiv ℝ (fderiv ℝ φ) 0 (Pi.single a 1) (Pi.single b 1) = H a b :=
    fun a b ↦ by
      rw [hH_entry a b]
      exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single b 1)).hasFDerivAt.comp 0
        hdiff0.hasFDerivAt).fderiv.symm ▸ rfl
  have hH_symm : H.IsSymm := Matrix.ext fun j k ↦ by
    rw [Matrix.transpose_apply, ← hB k j, ← hB j k]
    exact hφ_cd.isSymmSndFDerivAt (by simp; norm_num) _ _
  have hG_ne : Matrix.complexGaussianIntegral H * A 0 ≠ 0 :=
    mul_ne_zero (Matrix.complexGaussianIntegral_ne_zero_of_re_posDef hH_symm hH_posDef).1 hA0
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq := hlim.div_const (Matrix.complexGaussianIntegral H * A 0)
  rw [div_self hG_ne] at hq
  refine hq.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_ne : (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  simp only [Pi.div_apply]; field_simp [hG_ne, hn_ne]

/-- Exponential factoring identity for $\phi(\bm{0}) \neq 0$ (`arxiv.tex`, lines 1704–1708). -/
theorem integral_mul_cexp_neg_nat_eq_shift {d : ℕ} (C : Set (Fin d → ℝ))
    (A φ : (Fin d → ℝ) → ℂ) (n : ℕ) :
    (∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x)) =
      Complex.exp (-(n : ℂ) * φ 0) *
        ∫ x in C, A x * Complex.exp (-(n : ℂ) * (φ x - φ 0)) := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [← mul_left_comm, ← Complex.exp_add]; congr 2; ring)

/-- Shifted multivariate Laplace asymptotic equivalence when $\phi(\bm{0}) \neq 0$
(`arxiv.tex`, lines 1701–1709). -/
theorem isEquivalent_laplace_of_re_posDef_shift {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ_cd : ContDiffAt ℝ 3 φ 0) (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → (φ 0).re < (φ x).re) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_posDef : (H.map Complex.re).PosDef) (hA0 : A 0 ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ 0) *
        (Matrix.complexGaussianIntegral H * A 0 /
          (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ))) := by
  have hψ_fd : ∀ x : Fin d → ℝ, fderiv ℝ (φ - fun _ ↦ φ 0) x = fderiv ℝ φ x :=
    fun _ ↦ fderiv_sub_const (φ 0)
  have hψ_eq := isEquivalent_laplace_of_re_posDef hC_compact hC_nhds hA_cont
    (hφ_cont.sub continuousOn_const) (hφ_cd.sub contDiffAt_const) (sub_self (φ 0))
    (by rw [hψ_fd, hdf0]) (fun x hx hne ↦ by simpa using sub_pos.mpr (hφ_pos x hx hne))
    (fun j k ↦ by simpa [hψ_fd] using hH_entry j k) hH_posDef hA0
  exact ((Asymptotics.IsEquivalent.refl (l := atTop)
    (u := fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ 0))).mul hψ_eq).congr_left
      (Eventually.of_forall fun n ↦ (integral_mul_cexp_neg_nat_eq_shift C A φ n).symm)

/-- Translated critical-point multivariate Laplace asymptotic equivalence around $\bm{x}_0 \in C$
(`arxiv.tex`, lines 1711–1716). -/
theorem isEquivalent_laplace_of_re_posDef_at_point {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) {x₀ : Fin d → ℝ} (hC_nhds : C ∈ 𝓝 x₀)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ_cd : ContDiffAt ℝ 3 φ x₀) (hdf0 : fderiv ℝ φ x₀ = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ x₀ → (φ x₀).re < (φ x).re) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) x₀ (Pi.single j 1))
    (hH_posDef : (H.map Complex.re).PosDef) (hA0 : A x₀ ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ x₀) *
        (Matrix.complexGaussianIntegral H * A x₀ /
          (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ))) := by
  let A' : (Fin d → ℝ) → ℂ := fun y ↦ A (y + x₀)
  let φ' : (Fin d → ℝ) → ℂ := fun y ↦ φ (y + x₀)
  have hadd_cont : Continuous (fun y : Fin d → ℝ ↦ y + x₀) := continuous_id.add continuous_const
  have hφ'_fd : ∀ y : Fin d → ℝ, fderiv ℝ φ' y = fderiv ℝ φ (y + x₀) :=
    fun _ ↦ fderiv_comp_add_right x₀
  have hH' : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun y ↦ fderiv ℝ φ' y (Pi.single k 1)) 0 (Pi.single j 1) := fun j k ↦ by
    have hfun : (fun y ↦ fderiv ℝ φ' y (Pi.single k 1)) =
        fun y ↦ fderiv ℝ φ (y + x₀) (Pi.single k 1) := by ext y; simp [hφ'_fd]
    rw [hfun, fderiv_comp_add_right (f := fun x ↦ fderiv ℝ φ x (Pi.single k 1)) x₀, zero_add]
    exact hH_entry j k
  have heq := isEquivalent_laplace_of_re_posDef_shift
    ((Homeomorph.addRight x₀).isCompact_preimage.mpr hC_compact)
    (hadd_cont.continuousAt.preimage_mem_nhds (by simpa using hC_nhds))
    (hA_cont.comp hadd_cont.continuousOn fun _ hy ↦ hy)
    (hφ_cont.comp hadd_cont.continuousOn fun _ hy ↦ hy)
    ((by simpa using hφ_cd : ContDiffAt ℝ 3 φ ((0 : Fin d → ℝ) + x₀)).comp 0
      (contDiff_id.add contDiff_const).contDiffAt)
    (show fderiv ℝ φ' 0 = 0 by rw [hφ'_fd, zero_add, hdf0])
    (fun y hy hne ↦ by simpa using hφ_pos (y + x₀) hy fun h ↦ hne (by simpa using h))
    hH' hH_posDef (by simpa using hA0)
  exact (heq.congr_left (Eventually.of_forall fun n ↦
    (measurePreserving_add_right volume x₀).setIntegral_preimage_emb
      (Homeomorph.addRight x₀).measurableEmbedding
      (fun x ↦ A x * Complex.exp (-(n : ℂ) * φ x)) C)).congr_right
    (Eventually.of_forall fun n ↦ by simp)

/-- Analytic multivariate Laplace asymptotic equivalence at $\bm{0}$ (`arxiv.tex`, Theorem
`\label{th:multivariate_laplace_method}`, lines 1670–1695, with $\phi(\bm{0}) = 0$), requiring
only $\det H \neq 0$ (without assuming $\mathrm{Re}\,H$ is positive definite). -/
theorem isEquivalent_laplace_of_analyticAt {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A 0) (hφ_an : AnalyticAt ℝ φ 0)
    (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_det : H.det ≠ 0) (hA0 : A 0 ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ (((2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        A 0 / H.principalEigSqrtProd) := by
  have hlim := Matrix.tendsto_laplace_of_analyticAt hC_compact hC_nhds hA_cont hφ_cont
    hA_an hφ_an hφ0 hdf0 hφ_pos hH_entry hH_det
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have h2pi_c_ne : ((2 * Real.pi : ℝ) : ℂ) ^ ((d : ℝ) / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'))
  have h2pi_c_eq : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
  have hE_ne : H.principalEigSqrtProd ≠ 0 := Matrix.principalEigSqrtProd_ne_zero hH_det
  let L : ℂ := (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) * A 0 / H.principalEigSqrtProd
  have hL_ne : L ≠ 0 := div_ne_zero (mul_ne_zero (h2pi_c_eq ▸ h2pi_c_ne) hA0) hE_ne
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq := hlim.div_const L
  rw [div_self hL_ne] at hq
  refine hq.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_rpow : (((2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) / (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Real.div_rpow h2pi_pos.le hn_pos.le, Complex.ofReal_div,
      Complex.ofReal_cpow h2pi_pos.le, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, h2pi_c_eq]
  have hn_c_ne : (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne'
  simp only [Pi.div_apply, L]; rw [hdiv_rpow]
  have h2pi_c_ne' : (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) ≠ 0 := h2pi_c_eq ▸ h2pi_c_ne
  field_simp [h2pi_c_ne', hA0, hE_ne, hn_c_ne]

/-- Shifted-phase analytic multivariate Laplace asymptotic equivalence when $\phi(\bm{0}) \neq 0$
(`arxiv.tex`, lines 1701–1709), requiring only $\det H \neq 0$. -/
theorem isEquivalent_laplace_of_analyticAt_shift {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A 0) (hφ_an : AnalyticAt ℝ φ 0)
    (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → (φ 0).re < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_det : H.det ≠ 0) (hA0 : A 0 ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ 0) *
        ((((2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          A 0 / H.principalEigSqrtProd)) := by
  have hψ_fd : ∀ x : Fin d → ℝ, fderiv ℝ (φ - fun _ ↦ φ 0) x = fderiv ℝ φ x :=
    fun _ ↦ fderiv_sub_const (φ 0)
  have hψ_eq := isEquivalent_laplace_of_analyticAt hC_compact hC_nhds hA_cont
    (hφ_cont.sub continuousOn_const) hA_an (hφ_an.sub analyticAt_const) (sub_self (φ 0))
    (by rw [hψ_fd, hdf0]) (fun x hx hne ↦ by simpa using sub_pos.mpr (hφ_pos x hx hne))
    (fun j k ↦ by simpa [hψ_fd] using hH_entry j k) hH_det hA0
  exact ((Asymptotics.IsEquivalent.refl (l := atTop)
    (u := fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ 0))).mul hψ_eq).congr_left
      (Eventually.of_forall fun n ↦ (integral_mul_cexp_neg_nat_eq_shift C A φ n).symm)

/-- Translated interior critical-point analytic multivariate Laplace asymptotic equivalence around
$\bm{x}_0 \in C$ (`arxiv.tex`, lines 1711–1716), requiring only $\det H \neq 0$. -/
theorem isEquivalent_laplace_of_analyticAt_at_point {d : ℕ} {x₀ : Fin d → ℝ}
    {C : Set (Fin d → ℝ)} (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 x₀)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hA_an : AnalyticAt ℝ A x₀) (hφ_an : AnalyticAt ℝ φ x₀)
    (hdf0 : fderiv ℝ φ x₀ = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ x₀ → (φ x₀).re < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) x₀ (Pi.single j 1))
    (hH_det : H.det ≠ 0) (hA0 : A x₀ ≠ 0) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * φ x₀) *
        ((((2 * Real.pi / (n : ℝ)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          A x₀ / H.principalEigSqrtProd)) := by
  let A' : (Fin d → ℝ) → ℂ := fun y ↦ A (y + x₀)
  let φ' : (Fin d → ℝ) → ℂ := fun y ↦ φ (y + x₀)
  have hadd_cont : Continuous (fun y : Fin d → ℝ ↦ y + x₀) := continuous_id.add continuous_const
  have hadd_an : AnalyticAt ℝ (fun y : Fin d → ℝ ↦ y + x₀) 0 := analyticAt_id.add analyticAt_const
  have hφ'_fd : ∀ y : Fin d → ℝ, fderiv ℝ φ' y = fderiv ℝ φ (y + x₀) :=
    fun _ ↦ fderiv_comp_add_right x₀
  have hH' : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun y ↦ fderiv ℝ φ' y (Pi.single k 1)) 0 (Pi.single j 1) := fun j k ↦ by
    have hfun : (fun y ↦ fderiv ℝ φ' y (Pi.single k 1)) =
        fun y ↦ fderiv ℝ φ (y + x₀) (Pi.single k 1) := by ext y; simp [hφ'_fd]
    rw [hfun, fderiv_comp_add_right (f := fun x ↦ fderiv ℝ φ x (Pi.single k 1)) x₀, zero_add]
    exact hH_entry j k
  have heq := isEquivalent_laplace_of_analyticAt_shift
    ((Homeomorph.addRight x₀).isCompact_preimage.mpr hC_compact)
    (hadd_cont.continuousAt.preimage_mem_nhds (by simpa using hC_nhds))
    (hA_cont.comp hadd_cont.continuousOn fun _ hy ↦ hy)
    (hφ_cont.comp hadd_cont.continuousOn fun _ hy ↦ hy)
    (hA_an.comp_of_eq hadd_an (by simp))
    (hφ_an.comp_of_eq hadd_an (by simp))
    (show fderiv ℝ φ' 0 = 0 by rw [hφ'_fd, zero_add, hdf0])
    (fun y hy hne ↦ by simpa using hφ_pos (y + x₀) hy fun h ↦ hne (by simpa using h))
    hH' hH_det (by simpa using hA0)
  exact (heq.congr_left (Eventually.of_forall fun n ↦
    (measurePreserving_add_right volume x₀).setIntegral_preimage_emb
      (Homeomorph.addRight x₀).measurableEmbedding
      (fun x ↦ A x * Complex.exp (-(n : ℂ) * φ x)) C)).congr_right
    (Eventually.of_forall fun n ↦ by simp)

/-! ### 2. Appendix A.1: Rank, Periodicity, and Multivariate Daffodil Lemma -/

/-- Any integer matrix kernel has a basis of integer vectors (`arxiv.tex`,
Lemma `\label{th:smithnormalform}`, lines 1795–1799). -/
theorem integer_kernel_basis {m d r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
    (hr : Module.finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = r) :
    ∃ p : Fin r → (Fin d → ℤ),
      LinearIndependent ℝ (fun (i : Fin r) (j : Fin d) ↦ (p i j : ℝ)) ∧
        ∀ i : Fin r, M.mulVec (p i) = 0 :=
  Matrix.exists_int_basis_ker_of_int M hr

/-- A full-rank formal power series in $d \ge 1$ variables cannot be a single monomial
(`arxiv.tex`, lines 1849–1851). -/
theorem not_monomial_of_hasFullRank {d : ℕ} {R : Type*} [Semiring R] (hd : 0 < d)
    {B : MvPowerSeries (Fin d) R} (hrank : B.HasFullRank) (n : Fin d →₀ ℕ) (c : R) :
    B ≠ MvPowerSeries.monomial n c := by
  rintro rfl
  refine not_hasFullRank_of_subsingleton_coeffSupport hd (B := MvPowerSeries.monomial n c)
    (fun m₁ hm₁ m₂ hm₂ ↦ ?_) hrank
  classical
  rw [mem_coeffSupport_iff, MvPowerSeries.coeff_monomial] at hm₁ hm₂
  split_ifs at hm₁ with h1 <;> split_ifs at hm₂ with h2
  · exact h1.trans h2.symm
  all_goals simp_all

/-- Integer-vector Laurent weighted variable scaling $B(\bm{z} y^{\bm{p}})$ for $\bm{p} \in
\mathbb{Z}^d$, valued in `MvPowerSeries (Fin d) (LaurentPolynomial R)`. -/
noncomputable def laurentWeightedScale {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℤ) (B : MvPowerSeries (Fin d) R) :
    MvPowerSeries (Fin d) (LaurentPolynomial R) :=
  fun n ↦ LaurentPolynomial.C (MvPowerSeries.coeff n B) *
    LaurentPolynomial.T (∑ j : Fin d, (n j : ℤ) * p j)

/-- Unfolding definition of `laurentWeightedScale`. -/
theorem laurentWeightedScale_def {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℤ) (B : MvPowerSeries (Fin d) R) :
    laurentWeightedScale p B = fun n ↦
      LaurentPolynomial.C (MvPowerSeries.coeff n B) *
        LaurentPolynomial.T (∑ j : Fin d, (n j : ℤ) * p j) := by rfl

@[simp, grind =]
theorem coeff_laurentWeightedScale {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℤ) (B : MvPowerSeries (Fin d) R) (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n (laurentWeightedScale p B) =
      LaurentPolynomial.C (MvPowerSeries.coeff n B) *
        LaurentPolynomial.T (∑ j : Fin d, (n j : ℤ) * p j) := by rfl

/-- Homogeneity equivalence $B(\bm{z} y^{\bm{p}}) = y^r B(\bm{z})$ on `B.coeffSupport`. -/
theorem laurentWeightedScale_eq_C_T_mul_iff {d : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) (p : Fin d → ℤ) (r : ℤ) :
    laurentWeightedScale p B =
        MvPowerSeries.C (LaurentPolynomial.T r) * MvPowerSeries.map LaurentPolynomial.C B ↔
      ∀ n ∈ B.coeffSupport, ∑ j : Fin d, (n j : ℤ) * p j = r := by
  rw [MvPowerSeries.ext_iff]; refine forall_congr' fun n ↦ ?_
  rw [coeff_laurentWeightedScale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map,
    LaurentPolynomial.T_mul, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, mem_coeffSupport_iff]
  refine ⟨fun h hn ↦ ?_, fun h ↦ ?_⟩
  · let s : ℤ := ∑ j : Fin d, (n j : ℤ) * p j
    have hcoeff : (AddMonoidAlgebra.single s (MvPowerSeries.coeff n B)).coeff s =
        (AddMonoidAlgebra.single r (MvPowerSeries.coeff n B)).coeff s :=
      congr_arg (fun f : LaurentPolynomial R ↦ f.coeff s) h
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at hcoeff
    split_ifs at hcoeff with hEq
    · exact hEq.symm
    · exact (hn hcoeff).elim
  · by_cases hn : MvPowerSeries.coeff n B = 0
    · simp [hn]
    · rw [h hn]

/-- Existence of $d - k$ linearly independent integer quasi-homogeneity relations for a power
series of support rank $k$ (`arxiv.tex`, Lemma `\label{th:rank_characterization}`, forward
direction). -/
theorem exists_laurentWeightedScale_of_supportRank {d k : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} (hk : B.supportRank = k) :
    ∃ (p : Fin (d - k) → (Fin d → ℤ)) (r : Fin (d - k) → ℤ),
      LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
        ∀ i : Fin (d - k),
          laurentWeightedScale (p i) B =
            MvPowerSeries.C (LaurentPolynomial.T (r i)) *
              MvPowerSeries.map LaurentPolynomial.C B := by
  obtain ⟨p, r, hp_li, hp_eq⟩ := MvPowerSeries.exists_int_orthogonal_of_supportRank hk
  exact ⟨p, r, hp_li, fun i ↦ (laurentWeightedScale_eq_C_T_mul_iff B (p i) (r i)).mpr (hp_eq i)⟩

/-- Laurent weighted-scaling characterization of support rank upper bounds (`arxiv.tex`,
Lemma `\label{th:rank_characterization}`, lines 1855–1921). -/
theorem rank_characterization_iff {d k : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) :
    B.supportRank ≤ k ↔
      ∃ (p : Fin (d - k) → (Fin d → ℤ)) (r : Fin (d - k) → ℤ),
        LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
          ∀ i : Fin (d - k),
            laurentWeightedScale (p i) B =
              MvPowerSeries.C (LaurentPolynomial.T (r i)) *
                MvPowerSeries.map LaurentPolynomial.C B := by
  constructor
  · intro hk
    by_cases hkd : k ≤ d
    · obtain ⟨p, r, hp_li, hp_eq⟩ := exists_laurentWeightedScale_of_supportRank (B := B) rfl
      let emb : Fin (d - k) ↪ Fin (d - B.supportRank) :=
        (Fin.castLEOrderEmb (by omega : d - k ≤ d - B.supportRank)).toEmbedding
      exact ⟨p ∘ emb, r ∘ emb, hp_li.comp emb emb.injective, fun i ↦ hp_eq (emb i)⟩
    · have hdk : d - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hemp : IsEmpty (Fin (d - k)) := hdk ▸ Fin.isEmpty
      exact ⟨fun i ↦ Fin.elim0 (hdk ▸ i), fun i ↦ Fin.elim0 (hdk ▸ i),
        linearIndependent_empty_type, fun i ↦ Fin.elim0 (hdk ▸ i)⟩
  · rintro ⟨p, r, hp_li, hp_eq⟩
    have hle := MvPowerSeries.supportRank_le_of_int_orthogonal hp_li
      fun i ↦ (laurentWeightedScale_eq_C_T_mul_iff B (p i) (r i)).mp (hp_eq i)
    have hdk : B.supportRank ≤ d := B.supportRank_le; omega

/-- Exact rank characterization `B.supportRank = k` via maximal linearly independent families of
Laurent weighted-scaling symmetries (`arxiv.tex`, Lemma `\label{th:rank_characterization}`). -/
theorem supportRank_eq_iff {d k : ℕ} {R : Type*} [Semiring R] (B : MvPowerSeries (Fin d) R) :
    B.supportRank = k ↔
      k ≤ d ∧
        (∃ (p : Fin (d - k) → (Fin d → ℤ)) (r : Fin (d - k) → ℤ),
          LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
            ∀ i : Fin (d - k),
              laurentWeightedScale (p i) B =
                MvPowerSeries.C (LaurentPolynomial.T (r i)) *
                  MvPowerSeries.map LaurentPolynomial.C B) ∧
        ∀ m : ℕ,
          (∃ (p : Fin m → (Fin d → ℤ)) (r : Fin m → ℤ),
            LinearIndependent ℝ (fun (i : Fin m) (j : Fin d) ↦ (p i j : ℝ)) ∧
              ∀ i : Fin m,
                laurentWeightedScale (p i) B =
                  MvPowerSeries.C (LaurentPolynomial.T (r i)) *
                    MvPowerSeries.map LaurentPolynomial.C B) →
          m ≤ d - k := by
  constructor
  · rintro rfl
    refine ⟨B.supportRank_le, exists_laurentWeightedScale_of_supportRank rfl, ?_⟩
    rintro m ⟨p, r, hp_li, hp_eq⟩
    have hle := MvPowerSeries.supportRank_le_of_int_orthogonal hp_li
      fun i ↦ (laurentWeightedScale_eq_C_T_mul_iff B (p i) (r i)).mp (hp_eq i)
    have hm : m ≤ d := by simpa using hp_li.fintype_card_le_finrank
    omega
  · rintro ⟨hkd, hex, hmax⟩
    have hle := (rank_characterization_iff B).mpr hex
    have hm := hmax (d - B.supportRank) (exists_laurentWeightedScale_of_supportRank rfl)
    have hbd := B.supportRank_le; omega

/-- Coordinate-skipping embedding `Fin (d - 1) → Fin d` omitting index `j`. -/
def skipIdx {d : ℕ} (j : Fin d) (i : Fin (d - 1)) : Fin d :=
  if i.1 < j.1 then ⟨i.1, Nat.lt_trans i.isLt (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
    j.isLt) Nat.one_pos)⟩ else ⟨i.1 + 1, by have := i.isLt; have := j.isLt; omega⟩

/-- Unfolding definition of `skipIdx`. -/
theorem skipIdx_def {d : ℕ} (j : Fin d) (i : Fin (d - 1)) :
    skipIdx j i = if i.1 < j.1 then ⟨i.1, Nat.lt_trans i.isLt (Nat.sub_lt (Nat.lt_of_le_of_lt
      (Nat.zero_le _) j.isLt) Nat.one_pos)⟩
      else ⟨i.1 + 1, by have := i.isLt; have := j.isLt; omega⟩ := by rfl

@[simp]
theorem skipIdx_ne {d : ℕ} (j : Fin d) (i : Fin (d - 1)) : skipIdx j i ≠ j := by
  rw [skipIdx_def]
  split_ifs with h <;> intro heq <;> have hv := congr_arg Fin.val heq <;> dsimp at hv <;> omega

private theorem skipIdx_injective {d : ℕ} (j : Fin d) : Function.Injective (skipIdx j) := by
  intro i₁ i₂ h; rw [skipIdx_def, skipIdx_def] at h
  split_ifs at h with h1 h2 h2 <;> have hv := congr_arg Fin.val h <;> dsimp at hv <;> ext <;> omega

/-- Projection dropping coordinate `j` from a multi-index `n : Fin d →₀ ℕ`. -/
noncomputable def dropCoord {d : ℕ} (j : Fin d) (n : Fin d →₀ ℕ) : Fin (d - 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ n (skipIdx j i)

/-- Unfolding definition of `dropCoord`. -/
theorem dropCoord_def {d : ℕ} (j : Fin d) (n : Fin d →₀ ℕ) :
    dropCoord j n = Finsupp.equivFunOnFinite.symm fun i ↦ n (skipIdx j i) := by rfl

@[simp, grind =]
theorem dropCoord_apply {d : ℕ} (j : Fin d) (n : Fin d →₀ ℕ) (i : Fin (d - 1)) :
    dropCoord j n i = n (skipIdx j i) := by rfl

/-- Multi-index obtained by inserting `k` at coordinate `j` and `u` at the remaining
coordinates. -/
noncomputable def insertCoord {d : ℕ} (j : Fin d) (k : ℕ)
    (u : Fin (d - 1) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l ↦
    if hlj : l = j then k
    else if hlt : l.1 < j.1 then u ⟨l.1, by have := j.isLt; omega⟩
    else u ⟨l.1 - 1, by
      have hne : l.1 ≠ j.1 := fun h ↦ hlj (Fin.ext h)
      have := l.isLt; have := j.isLt; omega⟩

/-- Unfolding definition of `insertCoord`. -/
theorem insertCoord_def {d : ℕ} (j : Fin d) (k : ℕ) (u : Fin (d - 1) →₀ ℕ) :
    insertCoord j k u = Finsupp.equivFunOnFinite.symm fun l ↦
      if hlj : l = j then k
      else if hlt : l.1 < j.1 then u ⟨l.1, by have := j.isLt; omega⟩
      else u ⟨l.1 - 1, by
        have hne : l.1 ≠ j.1 := fun h ↦ hlj (Fin.ext h)
        have := l.isLt; have := j.isLt; omega⟩ := by rfl

@[simp, grind =]
theorem insertCoord_self {d : ℕ} (j : Fin d) (k : ℕ) (u : Fin (d - 1) →₀ ℕ) :
    insertCoord j k u j = k := by simp [insertCoord]

@[simp, grind =]
theorem insertCoord_skipIdx {d : ℕ} (j : Fin d) (k : ℕ) (u : Fin (d - 1) →₀ ℕ)
    (i : Fin (d - 1)) : insertCoord j k u (skipIdx j i) = u i := by
  simp only [insertCoord, Finsupp.equivFunOnFinite_symm_apply_apply, skipIdx_ne, ↓reduceDIte]
  dsimp only [skipIdx]
  by_cases h1 : i.1 < j.1
  · simp only [h1, ↓reduceIte, ↓reduceDIte]
  · have h2 : ¬ ((⟨i.1 + 1, by have := i.isLt; have := j.isLt; omega⟩ : Fin d).1 < j.1) := by
      dsimp; omega
    simp only [h1, ↓reduceIte, h2, ↓reduceDIte]; congr 1

@[simp]
theorem insertCoord_dropCoord {d : ℕ} (j : Fin d) (n : Fin d →₀ ℕ) :
    insertCoord j (n j) (dropCoord j n) = n := by
  ext l; simp only [insertCoord, Finsupp.equivFunOnFinite_symm_apply_apply, dropCoord_apply,
    skipIdx_def]
  by_cases hlj : l = j
  · simp [hlj]
  · simp only [hlj, ↓reduceDIte]; have hlj_val : l.1 ≠ j.1 := fun h ↦ hlj (Fin.ext h)
    by_cases h1 : l.1 < j.1
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
    · have h2 : ¬ (l.1 - 1 < j.1) := by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; congr 1; ext; dsimp; omega

private theorem sum_erase_eq_sum_skipIdx {d : ℕ} {M : Type*} [AddCommMonoid M]
    (j : Fin d) (f : Fin d → M) :
    (∑ l ∈ Finset.univ.erase j, f l) = ∑ i : Fin (d - 1), f (skipIdx j i) := by
  symm; refine Finset.sum_bij (fun i _ ↦ skipIdx j i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨skipIdx_ne j i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ skipIdx_injective j h) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  have hne_val : l.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  have hj := j.isLt; have hl := l.isLt
  by_cases hlt : l.1 < j.1
  · exact ⟨⟨l.1, by omega⟩, Finset.mem_univ _, by rw [skipIdx_def, ite_eq_left hlt]⟩
  · exact ⟨⟨l.1 - 1, by omega⟩, Finset.mem_univ _, by
      rw [skipIdx_def, ite_eq_right fun h ↦ by dsimp at h; omega]; ext; dsimp; omega⟩

/-- Variable elimination $B(z_1, \dots, z_{j-1}, 1, z_{j+1}, \dots, z_d)$ setting $z_j = 1$
(`arxiv.tex`, lines 1951–1956). -/
noncomputable def elimCoord {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (B : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin (d - 1)) R :=
  fun u ↦ ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertCoord j k u) B

/-- Unfolding definition of `elimCoord`. -/
theorem elimCoord_def {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (B : MvPowerSeries (Fin d) R) :
    elimCoord j B = fun u ↦ ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertCoord j k u) B := by rfl

@[simp, grind =]
theorem coeff_elimCoord {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (B : MvPowerSeries (Fin d) R) (u : Fin (d - 1) →₀ ℕ) :
    MvPowerSeries.coeff u (elimCoord j B) =
      ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertCoord j k u) B := by rfl

/-- Variable-elimination coefficient formula for a power series satisfying a nontrivial integer
quasi-homogeneity relation $B(\bm{z} y^{\bm{p}}) = y^r B(\bm{z})$ with $p_j \neq 0$
(`arxiv.tex`, lines 1945–1956). -/
theorem coeff_eq_elimCoord_of_weighted_homog {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin d → ℤ} {r : ℤ} {j : Fin d}
    (hpj : p j ≠ 0)
    (hscale : laurentWeightedScale p B =
      MvPowerSeries.C (LaurentPolynomial.T r) * MvPowerSeries.map LaurentPolynomial.C B)
    (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n B =
      if ∑ l : Fin d, (n l : ℤ) * p l = r then
        MvPowerSeries.coeff (dropCoord j n) (elimCoord j B)
      else 0 := by
  have hsupp := (laurentWeightedScale_eq_C_T_mul_iff B p r).mp hscale
  split_ifs with hsum
  · rw [coeff_elimCoord, finsum_eq_single _ (n j) (fun k hkne ↦ by_contra fun hcoeff ↦ ?_),
      insertCoord_dropCoord]
    have hk_sum := hsupp _ (mem_coeffSupport_iff.mpr hcoeff)
    have hsplit1 : (∑ l : Fin d, (insertCoord j k (dropCoord j n) l : ℤ) * p l) =
        (k : ℤ) * p j + ∑ i : Fin (d - 1), (n (skipIdx j i) : ℤ) * p (skipIdx j i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), insertCoord_self,
        sum_erase_eq_sum_skipIdx]
      exact congr_arg ((k : ℤ) * p j + ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [insertCoord_skipIdx, dropCoord_apply])
    have hsplit2 : (∑ l : Fin d, (n l : ℤ) * p l) =
        (n j : ℤ) * p j + ∑ i : Fin (d - 1), (n (skipIdx j i) : ℤ) * p (skipIdx j i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sum_erase_eq_sum_skipIdx]
    have hmul : (k : ℤ) * p j = (n j : ℤ) * p j := by
      have hk' : (∑ l : Fin d, (insertCoord j k (dropCoord j n) l : ℤ) * p l) = r := by
        simpa [mul_comm] using hk_sum
      linarith
    exact hkne (Int.ofNat_inj.mp (mul_right_cancel₀ hpj hmul))
  · exact MvPowerSeries.coeff_eq_zero_of_sum_ne (fun m hm ↦ by simpa [mul_comm] using hsupp m hm)
      (by simpa [mul_comm] using hsum)

/-- Strict convexity of the cumulant generating function on `B.logConvDomain` (`arxiv.tex`,
Lemma `\label{th_convexity-cumulant-gf}`, lines 1964–1978). -/
theorem strictConvexOn_cumulantGF_appendix {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hrank : B.HasFullRank) :
    StrictConvexOn ℝ B.logConvDomain B.cumulantGF :=
  MvPowerSeries.strictConvexOn_cumulantGF_of_hasFullRank hrank

/-- Formal substitution characterization of univariate $q$-periodicity (`arxiv.tex`,
Definition `\label{def:periodicity_univariate}`, lines 2076–2095). -/
theorem univariate_isQPeriodic_iff {R : Type*} [CommRing R] {B : PowerSeries R}
    {q : ℕ} (hq : 1 ≤ q) :
    B.IsQPeriodic q ↔
      ∃ (r : ℕ) (C : PowerSeries R), B = PowerSeries.X ^ r * C.subst (PowerSeries.X ^ q) :=
  PowerSeries.isQPeriodic_iff_exists_pow_mul hq

/-- Bivariate scaling characterization of multivariate $q$-periodicity (`arxiv.tex`,
Definition `\label{def:periodicity}`, lines 2102–2129). -/
theorem multivariate_isQPeriodic_iff_bivariate {d : ℕ} {R : Type*} [CommSemiring R]
    {B : MvPowerSeries (Fin d) R} (q : ℕ) :
    B.IsQPeriodic q ↔
      ∃ (p : Fin d → ℕ) (r : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R),
        (∃ j : Fin d, ¬ (q ∣ p j)) ∧
          B.weightedScale p =
            (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Fin d ⊕ Unit) R) ^ r *
              E.scaleAuxPow q :=
  MvPowerSeries.isQPeriodic_iff_bivariate q

/-- Univariate polynomial specialization characterization of multivariate $q$-periodicity
(`arxiv.tex`, Definition `\label{def:periodicity}`, lines 2105–2109). -/
theorem multivariate_isQPeriodic_coe_mvPolynomial_iff {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (q : ℕ) :
    (P : MvPowerSeries (Fin d) ℝ).IsQPeriodic q ↔
      ∃ p : Fin d → ℕ, (∃ j : Fin d, ¬ (q ∣ p j)) ∧
        ((MvPolynomial.aeval (fun j ↦ (Polynomial.X : Polynomial ℝ) ^ (p j)) P : Polynomial ℝ) :
          PowerSeries ℝ).IsQPeriodic q :=
  MvPowerSeries.isQPeriodic_coe_mvPolynomial_iff q

/-- Sufficient coordinate-basis support criterion for full rank and aperiodicity (`arxiv.tex`,
Proposition `\label{th_full_rank_aperiodic}`, lines 2137–2144). -/
theorem hasFullRank_and_isAperiodic_of_zero_and_basis_mem_support {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R}
    (h0 : (0 : Fin d →₀ ℕ) ∈ B.coeffSupport)
    (he : ∀ j : Fin d, Finsupp.single j 1 ∈ B.coeffSupport) :
    B.HasFullRank ∧ B.IsAperiodic :=
  ⟨MvPowerSeries.hasFullRank_of_zero_and_single_mem_coeffSupport h0 he,
    MvPowerSeries.isAperiodic_of_zero_and_single_mem_coeffSupport h0 he⟩

/-- Multivariate Daffodil lemma (`arxiv.tex`, Lemma `\label{th:multivariate_daffodil}`,
lines 2177–2195). -/
theorem multivariate_daffodil_bound_and_uniqueness {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ) :
    (∀ z ∈ Complex.closedPolydisc ζ, ‖B.evalComplex z‖ ≤ B.evalReal ζ) ∧
      (B.HasFullRank →
        ((∀ z ∈ Complex.closedPolydisc ζ, ‖B.evalComplex z‖ = B.evalReal ζ →
            z = fun j ↦ (ζ j : ℂ)) ↔ B.IsAperiodic)) :=
  ⟨fun _ hz ↦ MvPowerSeries.norm_evalComplex_le_of_mem_closedPolydisc (fun j ↦ (hζ j).le) hconv hz,
    fun hrank ↦ MvPowerSeries.unique_max_on_closedPolydisc_iff_isAperiodic hrank hζ hconv⟩

/-- Auxiliary multi-index insertion into `(Fin d ⊕ Unit) →₀ ℕ` at coordinate `j`. -/
noncomputable def insertAuxCoord {d : ℕ} (j : Fin d) (k : ℕ)
    (m : (Fin (d - 1) ⊕ Unit) →₀ ℕ) : (Fin d ⊕ Unit) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (insertCoord j k (Finsupp.equivFunOnFinite.symm fun i ↦ m (Sum.inl i)))
      (fun _ ↦ m (Sum.inr ())))

/-- Unfolding definition of `insertAuxCoord`. -/
theorem insertAuxCoord_def {d : ℕ} (j : Fin d) (k : ℕ)
    (m : (Fin (d - 1) ⊕ Unit) →₀ ℕ) :
    insertAuxCoord j k m = Finsupp.equivFunOnFinite.symm
      (Sum.elim (insertCoord j k (Finsupp.equivFunOnFinite.symm fun i ↦ m (Sum.inl i)))
        (fun _ ↦ m (Sum.inr ()))) := by rfl

/-- Variable elimination $D(\bm{z}_{\setminus j}, y) = E(z_1, \dots, 1, \dots, z_d, y)$ for a
bivariate periodicity factor $E$ (`arxiv.tex`, lines 2409–2413). -/
noncomputable def periodicElimCoord {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (E : MvPowerSeries (Fin d ⊕ Unit) R) : MvPowerSeries (Fin (d - 1) ⊕ Unit) R :=
  fun m ↦ ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertAuxCoord j k m) E

/-- Unfolding definition of `periodicElimCoord`. -/
theorem periodicElimCoord_def {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (E : MvPowerSeries (Fin d ⊕ Unit) R) :
    periodicElimCoord j E =
      fun m ↦ ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertAuxCoord j k m) E := by rfl

@[simp, grind =]
theorem coeff_periodicElimCoord {d : ℕ} {R : Type*} [Semiring R]
    (j : Fin d) (E : MvPowerSeries (Fin d ⊕ Unit) R) (m : (Fin (d - 1) ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff m (periodicElimCoord j E) =
      ∑ᶠ k : ℕ, MvPowerSeries.coeff (insertAuxCoord j k m) E := by rfl

private lemma coeff_X_inr_pow_mul_scaleAuxPow {d : ℕ} {R : Type*} [CommSemiring R]
    (r q : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R) (m : (Fin d ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff m
        ((MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Fin d ⊕ Unit) R) ^ r *
          E.scaleAuxPow q) =
      if r ≤ m (Sum.inr ()) ∧ q ∣ (m (Sum.inr ()) - r) then
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun l ↦ m (Sum.inl l)) (fun _ ↦ (m (Sum.inr ()) - r) / q))) E
      else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : r ≤ m (Sum.inr ())
  · let m' : (Fin d ⊕ Unit) →₀ ℕ := m - Finsupp.single (Sum.inr ()) r
    rw [Finset.sum_eq_single (Finsupp.single (Sum.inr ()) r, m')]
    · rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul, coeff_scaleAuxPow,
        show m' (Sum.inr ()) = m (Sum.inr ()) - r by simp [m']]
      split_ifs with h1 h2 h2
      · congr 2; ext (l | ⟨⟩) <;> simp [m', Finsupp.single_eq_of_ne]
      · exact (h2 ⟨hle, h1⟩).elim
      · exact (h1 h2.2).elim
      · rfl
    · intro b hb hne; rw [MvPowerSeries.coeff_X_pow]; split_ifs with hb1
      · exfalso; refine hne (Prod.ext hb1 ?_); have hsum := Finset.mem_antidiagonal.mp hb
        dsimp only [m']; rw [← hsum, hb1, add_tsub_cancel_left]
      · exact zero_mul _
    · intro hmem; refine (hmem (Finset.mem_antidiagonal.mpr ?_)).elim
      ext (l | ⟨⟩) <;> simp [m', Nat.add_sub_of_le hle]
  · rw [ite_eq_right fun h ↦ hle h.1]
    refine Finset.sum_eq_zero fun b hb ↦ ?_; rw [MvPowerSeries.coeff_X_pow]; split_ifs with hb1
    · exfalso; have hsum := congr_arg (fun f : (Fin d ⊕ Unit) →₀ ℕ ↦ f (Sum.inr ()))
        (Finset.mem_antidiagonal.mp hb)
      simp only [Finsupp.add_apply, hb1, Finsupp.single_eq_same] at hsum; omega
    · exact zero_mul _

/-- Periodic coefficient reduction from $B(\bm{z} y^{\bm{p}}) = y^r E(\bm{z}, y^q)$ when
$p_j \neq 0$ and $q \ge 1$ (`arxiv.tex`, lines 2366–2426). -/
theorem coeff_eq_periodicElimCoord {d : ℕ} {R : Type*} [CommSemiring R]
    {B : MvPowerSeries (Fin d) R} {E : MvPowerSeries (Fin d ⊕ Unit) R}
    {p : Fin d → ℕ} {r q : ℕ} (hq : 1 ≤ q) {j : Fin d} (hpj : p j ≠ 0)
    (hscale : B.weightedScale p =
      (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Fin d ⊕ Unit) R) ^ r * E.scaleAuxPow q)
    (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n B =
      if ∑ l : Fin d, p l * n l < r ∨ ¬ (q ∣ (∑ l : Fin d, p l * n l - r)) then 0
      else
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun i ↦ dropCoord j n i)
              (fun _ ↦ (∑ l : Fin d, p l * n l - r) / q)))
          (periodicElimCoord j E) := by
  let S : ℕ := ∑ l : Fin d, p l * n l
  have hcoeff_at : ∀ (u : Fin d →₀ ℕ) (s : ℕ),
      (if s = ∑ l : Fin d, p l * u l then MvPowerSeries.coeff u B else 0) =
        if r ≤ s ∧ q ∣ (s - r) then
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun l ↦ u l) (fun _ ↦ (s - r) / q))) E
        else 0 := fun u s ↦ by
    let m : (Fin d ⊕ Unit) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun l ↦ u l) (fun _ ↦ s))
    have hm := congr_arg (MvPowerSeries.coeff m) hscale
    rw [coeff_weightedScale, coeff_X_inr_pow_mul_scaleAuxPow] at hm; simpa [m] using hm
  split_ifs with hbad
  · have hm := hcoeff_at n S; rw [ite_eq_left rfl] at hm
    have hneg : ¬ (r ≤ S ∧ q ∣ (S - r)) := fun ⟨hle, hdvd⟩ ↦
      hbad.elim (not_lt_of_ge hle) (fun hndvd ↦ hndvd hdvd)
    rwa [ite_eq_right hneg] at hm
  · rw [not_or, not_lt, not_not] at hbad; rcases hbad with ⟨hle, hdvd⟩
    let t : ℕ := (S - r) / q
    have hSt : r + q * t = S := by dsimp only [t]; rw [Nat.mul_div_cancel' hdvd]; omega
    have hq0 : q ≠ 0 := by omega
    have hm_cond : r ≤ r + q * t ∧ q ∣ (r + q * t - r) := ⟨by omega, ⟨t, by omega⟩⟩
    have hm_div : (r + q * t - r) / q = t := by
      rw [add_tsub_cancel_left, Nat.mul_div_right _ (Nat.pos_of_ne_zero hq0)]
    have hm_n := hcoeff_at n (r + q * t)
    rw [ite_eq_left hSt, ite_eq_left hm_cond, hm_div] at hm_n
    rw [hm_n, coeff_periodicElimCoord,
      finsum_eq_single _ (n j) (fun k hkne ↦ by_contra fun hcoeff ↦ ?_)]
    · congr 2; ext (l | ⟨⟩)
      · change _ = insertCoord j (n j) (dropCoord j n) l; rw [insertCoord_dropCoord]; rfl
      · simp [insertAuxCoord, t, S]
    · let u : Fin d →₀ ℕ := insertCoord j k (dropCoord j n)
      have hm_u := hcoeff_at u (r + q * t); rw [ite_eq_left hm_cond, hm_div] at hm_u
      have hu_eq : (Finsupp.equivFunOnFinite.symm (Sum.elim (fun l ↦ u l) (fun _ ↦ t)) :
          (Fin d ⊕ Unit) →₀ ℕ) = insertAuxCoord j k (Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun i ↦ dropCoord j n i) (fun _ ↦ t))) := by
        ext (l | ⟨⟩) <;> simp [u, insertAuxCoord, dropCoord]
      rw [hu_eq] at hm_u; split_ifs at hm_u with hsum_u
      · have hsplit1 : (∑ l : Fin d, p l * u l) =
            p j * k + ∑ i : Fin (d - 1), p (skipIdx j i) * n (skipIdx j i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sum_erase_eq_sum_skipIdx]
          simp only [u, insertCoord_self]
          exact congr_arg (p j * k + ·) (Finset.sum_congr rfl fun i _ ↦ by
            rw [insertCoord_skipIdx, dropCoord_apply])
        have hsplit2 : S = p j * n j +
            ∑ i : Fin (d - 1), p (skipIdx j i) * n (skipIdx j i) := by
          dsimp only [S]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sum_erase_eq_sum_skipIdx]
        exact hkne (mul_left_cancel₀ hpj (by omega : p j * k = p j * n j))
      · exact hcoeff hm_u.symm

/-- Two-torus transfer of unique maximum modulus (`arxiv.tex`, Corollary, lines 2433–2440). -/
theorem unique_max_on_torus_iff_unique_max_on_torus {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {ζ₁ ζ₂ : Fin d → ℝ} (hζ₁ : ∀ j, 0 < ζ₁ j) (hζ₂ : ∀ j, 0 < ζ₂ j)
    (hconv₁ : B.OnClosedPolydisc ζ₁) (hconv₂ : B.OnClosedPolydisc ζ₂) :
    (∀ z ∈ Complex.polydiscTorus ζ₁, ‖B.evalComplex z‖ = B.evalReal ζ₁ →
        z = fun j ↦ (ζ₁ j : ℂ)) ↔
      (∀ z ∈ Complex.polydiscTorus ζ₂, ‖B.evalComplex z‖ = B.evalReal ζ₂ →
        z = fun j ↦ (ζ₂ j : ℂ)) :=
  MvPowerSeries.unique_max_on_polydiscTorus_iff hζ₁ hζ₂ hconv₁ hconv₂

end Papers.arxiv_2505_06028

end
