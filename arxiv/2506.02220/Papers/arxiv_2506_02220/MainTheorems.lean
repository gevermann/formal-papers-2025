module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.GramDistribution
public import Papers.arxiv_2506_02220.LaplaceAsymptotics
public import Papers.arxiv_2506_02220.OrthogonalQR
public import Papers.arxiv_2506_02220.RegularizedSDP

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Main Asymptotic Theorems for the Spherically Lifted Spin Model

This module establishes the three main theorems of Tang, Khoo, and Ying (`arXiv:2506.02220`) on
the finite-temperature $n$-vector spherical spin model in the over-parameterized limit
$n \to \infty$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together
with a non-degenerate intended-domain witness:

- **Theorem 2** (`freeEnergy_asymptotic`): normalized free energy asymptotic
  $Q_n(\beta) = n q^\star_\beta + O(1)$.
- **Theorem 3** (`tendsto_prob_gram_sub_gwMaximizer_frobenius`,
  `tendsto_correlationMatrix_atTop`, `characterization_of_correlation_function`): Frobenius-norm
  concentration of the Gram matrix $X^\top X$ around the regularized SDP maximizer $S^\star_\beta$
  at rate $O(n^{-1/2 + b})$, convergence of the correlation matrix $\xi \to S^\star_\beta$, and the
  zero-temperature limit $\lim_{\beta \to \infty} \mathrm{tr}(A S^\star_\beta) = q_{\mathrm{GW}}$.
- **Theorem 1** (`indepFun_gramSchmidt_boltzmannMeasure`, `map_gramSchmidtQ_boltzmannMeasure`,
  `tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius`, `rightCholesky_gwMaximizer_spec`):
  Gram-Schmidt QR independence, uniform Stiefel distribution of $Q$, Frobenius concentration of $R$
  around the unique right Cholesky factor $R^\star$ of $S^\star_\beta$ at rate $O(n^{-1/2 + b})$,
  and characterization of $R^\star$.

## Main declarations

- `freeEnergy_asymptotic`: Theorem 2 (`Q_n(β) = n * q★_β + O(1)`).
- `tendsto_prob_gram_sub_gwMaximizer_frobenius`: Frobenius concentration of `Xᵀ * X` around
  `gwMaximizer β A`.
- `tendsto_correlationMatrix_atTop`: convergence of `correlationMatrix n k β A` to
  `gwMaximizer β A`.
- `characterization_of_correlation_function`: combined statement of Theorem 3.
- `indepFun_gramSchmidt_boltzmannMeasure`: independence of `gramSchmidtQ` and `gramSchmidtR` under
  `boltzmannMeasure` for `k + 1 ≤ n`.
- `map_gramSchmidtQ_boltzmannMeasure`: pushforward of `boltzmannMeasure` under `gramSchmidtQ` equals
  `uniformStiefelMeasure n k` for `k + 1 ≤ n`.
- `tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius`: Frobenius concentration of `gramSchmidtR`
  around `rightCholesky (gwMaximizer β A)`.
- `rightCholesky_gwMaximizer_spec`: uniqueness characterization of
  `rightCholesky (gwMaximizer β A)`.
- `exists_nondegenerate_model_witness`: joint non-vacuity and non-degeneracy witness at `n = 3`,
  `k = 2`, `β = 1`.

## Source correspondence

- `main.tex` (`\label{thm: characterization of free energy}`,
  lines 94-106 and 345-386): `freeEnergy_asymptotic`.
- `main.tex`
  (`\label{thm: characterization of correlation function}`, lines 113-125 and 388-426):
  `tendsto_prob_gram_sub_gwMaximizer_frobenius`, `tendsto_correlationMatrix_atTop`,
  `characterization_of_correlation_function`.
- `main.tex` (`\label{thm: characterization of spherical model}`,
  lines 77-89 and 542-575): `indepFun_gramSchmidt_boltzmannMeasure`,
  `map_gramSchmidtQ_boltzmannMeasure`, `tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius`,
  `rightCholesky_gwMaximizer_spec`.

## Formalization notes

None (Theorems 1, 2, and 3 hold as stated; the local curvature hypothesis needed for the
intermediate Laplace step of Proposition 3.2 is supplied via
`gwRegularizedObj_strictLower_quadratic_bounds` as documented in `LaplaceAsymptotics.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Continuous Surrogate for the Regularized SDP on `strictLowerSupport k` -/

/-- Correlation matrix `(TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)`. -/
private def corrOf (k : ℕ) (L : TauCeti.strictLowerTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)

private theorem continuous_corrOf (k : ℕ) : Continuous (corrOf k) :=
  continuous_subtype_val.comp (TauCeti.correlationMatrix k).continuous

private theorem corrOf_injective (k : ℕ) : Function.Injective (corrOf k) :=
  Subtype.val_injective.comp (TauCeti.correlationMatrix_injective k)

private theorem corrOf_strictLowerMaximizer {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    corrOf k (strictLowerMaximizer β A) = gwMaximizer β A :=
  coe_correlationMatrix_strictLowerMaximizer β A

/-- Explicit uniform upper bound on `|β * tr(A * S(L))|` for `L ∈ strictLowerSupport k`. -/
private def traceBound {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  |β| * ∑ i : Fin k, ∑ j : Fin k, |A i j|

private theorem traceBound_nonneg {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ traceBound β A := by
  dsimp [traceBound]
  positivity

private theorem abs_beta_trace_le_traceBound {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {L : TauCeti.strictLowerTriangle k → ℝ} (hL : L ∈ strictLowerSupport k) :
    |β * (A * corrOf k L).trace| ≤ traceBound β A := by
  have hmem : corrOf k L ∈ Matrix.elliptope k :=
    coe_correlationMatrix_mem_elliptope (mem_strictLowerSupport_iff.mp hL)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc
    |(A * corrOf k L).trace|
      = |∑ i : Fin k, ∑ j : Fin k, A i j * corrOf k L j i| := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ ≤ ∑ i : Fin k, |∑ j : Fin k, A i j * corrOf k L j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, |A i j * corrOf k L j i| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, |A i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hij := Matrix.abs_apply_le_one_of_mem_elliptope hmem j i
        exact (mul_le_mul_of_nonneg_left hij (abs_nonneg _)).trans_eq (mul_one _)

private theorem beta_trace_le_traceBound {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {L : TauCeti.strictLowerTriangle k → ℝ} (hL : L ∈ strictLowerSupport k) :
    β * (A * corrOf k L).trace ≤ traceBound β A :=
  (le_abs_self _).trans (abs_beta_trace_le_traceBound β A hL)

/-- Cutoff determinant threshold `c₀ ∈ (0, det(S★))` pushing the truncated objective at least `1`
below `gwOptimalValue β A` whenever `det(S(L)) < c₀`. -/
private def surrogateC0 {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  min ((gwMaximizer β A).det / 2)
    (Real.exp (2 * (gwOptimalValue β A - 1 - traceBound β A)))

private theorem surrogateC0_pos {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    0 < surrogateC0 β A := by
  dsimp [surrogateC0]
  exact lt_min (half_pos (gwMaximizer_posDef β A).det_pos) (Real.exp_pos _)

private theorem surrogateC0_lt_det_gwMaximizer {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    surrogateC0 β A < (gwMaximizer β A).det := by
  have hdet := (gwMaximizer_posDef β A).det_pos
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdet)

private theorem half_log_surrogateC0_add_traceBound_le {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (1 / 2 : ℝ) * Real.log (surrogateC0 β A) + traceBound β A ≤ gwOptimalValue β A - 1 := by
  have hle : surrogateC0 β A ≤ Real.exp (2 * (gwOptimalValue β A - 1 - traceBound β A)) :=
    min_le_right _ _
  have hlog : Real.log (surrogateC0 β A) ≤ 2 * (gwOptimalValue β A - 1 - traceBound β A) := by
    simpa [Real.log_exp] using Real.log_le_log (surrogateC0_pos β A) hle
  linarith

/-- Globally continuous surrogate `f̃` agreeing with `gwRegularizedObj β A (S(L))` whenever
`surrogateC0 β A ≤ det(S(L))`. -/
private def surrogateF {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : ℝ :=
  β * (A * corrOf k L).trace +
    (1 / 2 : ℝ) * Real.log (max (surrogateC0 β A) (corrOf k L).det)

/-- Globally continuous and strictly positive prefactor `g_β(L) = exp((k + 1) β tr(S(L) A))`. -/
private def surrogateG {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : ℝ :=
  Real.exp (((k : ℝ) + 1) * β * (corrOf k L * A).trace)

private theorem continuous_surrogateF {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (surrogateF β A) := by
  have hcorr := continuous_corrOf k
  have htr : Continuous fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      β * (A * corrOf k L).trace :=
    continuous_const.mul ((continuous_const.matrix_mul hcorr).matrix_trace)
  have hmax : Continuous fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      max (surrogateC0 β A) (corrOf k L).det :=
    continuous_const.max hcorr.matrix_det
  have hne : ∀ L, max (surrogateC0 β A) (corrOf k L).det ≠ 0 := fun L ↦
    (lt_of_lt_of_le (surrogateC0_pos β A) (le_max_left _ _)).ne'
  exact htr.add (continuous_const.mul (hmax.log hne))

private theorem continuous_surrogateG {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (surrogateG β A) := by
  have hcorr := continuous_corrOf k
  have htr : Continuous fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      ((k : ℝ) + 1) * β * (corrOf k L * A).trace :=
    continuous_const.mul ((hcorr.matrix_mul continuous_const).matrix_trace)
  exact Real.continuous_exp.comp htr

private theorem surrogateG_nonneg {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : 0 ≤ surrogateG β A L :=
  (Real.exp_pos _).le

private theorem surrogateG_pos {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : 0 < surrogateG β A L :=
  Real.exp_pos _

private theorem surrogateG_le_exp_bound {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {L : TauCeti.strictLowerTriangle k → ℝ} (hL : L ∈ strictLowerSupport k) :
    surrogateG β A L ≤ Real.exp (((k : ℝ) + 1) * traceBound β A) := by
  dsimp [surrogateG]
  refine Real.exp_le_exp.mpr ?_
  rw [Matrix.trace_mul_comm (corrOf k L) A, mul_assoc]
  exact mul_le_mul_of_nonneg_left (beta_trace_le_traceBound β A hL) (by positivity)

private theorem surrogateF_strictLowerMaximizer {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    surrogateF β A (strictLowerMaximizer β A) = gwOptimalValue β A := by
  have hlt := surrogateC0_lt_det_gwMaximizer β A
  dsimp [surrogateF]
  rw [corrOf_strictLowerMaximizer, max_eq_right hlt.le, ← gwRegularizedObj_def,
    gwRegularizedObj_gwMaximizer_eq]

private theorem surrogateF_lt_of_ne {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {L : TauCeti.strictLowerTriangle k → ℝ} (hL : L ∈ strictLowerSupport k)
    (hne : L ≠ strictLowerMaximizer β A) :
    surrogateF β A L < surrogateF β A (strictLowerMaximizer β A) := by
  rw [surrogateF_strictLowerMaximizer]
  by_cases hdet : surrogateC0 β A ≤ (corrOf k L).det
  · have hpos_det : 0 < (corrOf k L).det := lt_of_lt_of_le (surrogateC0_pos β A) hdet
    have hpsd : (corrOf k L).PosSemidef := mem_strictLowerSupport_iff.mp hL
    have hpd : (corrOf k L).PosDef := hpsd.posDef_iff_det_ne_zero.mpr hpos_det.ne'
    have hmem : corrOf k L ∈ Matrix.elliptope k := coe_correlationMatrix_mem_elliptope hpsd
    have hSne : corrOf k L ≠ gwMaximizer β A := by
      intro heq
      apply hne
      apply corrOf_injective k
      rwa [corrOf_strictLowerMaximizer]
    have hlt := gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer β A hmem hpd hSne
    rw [gwRegularizedObj_gwMaximizer_eq] at hlt
    simpa [surrogateF, max_eq_right hdet, gwRegularizedObj_def] using hlt
  · push Not at hdet
    have h1 : β * (A * corrOf k L).trace ≤ traceBound β A := beta_trace_le_traceBound β A hL
    have h2 := half_log_surrogateC0_add_traceBound_le β A
    dsimp [surrogateF]
    rw [max_eq_left hdet.le]
    linarith

private theorem surrogateF_quadratic_bounds {k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
      Metric.ball (strictLowerMaximizer β A) δ ⊆ strictLowerSupport k ∧
      ∀ L ∈ Metric.ball (strictLowerMaximizer β A) δ,
        surrogateF β A (strictLowerMaximizer β A) - M * ‖L - strictLowerMaximizer β A‖ ^ 2 ≤
          surrogateF β A L ∧
        surrogateF β A L ≤
          surrogateF β A (strictLowerMaximizer β A) -
            m * ‖L - strictLowerMaximizer β A‖ ^ 2 := by
  let LStar := strictLowerMaximizer β A
  obtain ⟨m, M, δ₁, hm, hM, hδ₁, hball₁, hquad₁⟩ :=
    gwRegularizedObj_strictLower_quadratic_bounds β A
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (strictLowerMaximizer_mem_interior_strictLowerSupport β A))
  have hdet_open : IsOpen {L : TauCeti.strictLowerTriangle k → ℝ |
      surrogateC0 β A < (corrOf k L).det} :=
    isOpen_lt continuous_const (continuous_corrOf k).matrix_det
  have hLStar_det : LStar ∈ {L : TauCeti.strictLowerTriangle k → ℝ |
      surrogateC0 β A < (corrOf k L).det} := by
    change surrogateC0 β A < (corrOf k LStar).det
    rw [corrOf_strictLowerMaximizer]
    exact surrogateC0_lt_det_gwMaximizer β A
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hdet_open.mem_nhds hLStar_det)
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  refine ⟨m, M, δ, hm, hM, hδ,
    Subset.trans (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) hball₂,
    fun L hL ↦ ?_⟩
  have hL₁ : L ∈ Metric.ball LStar δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hL
  have hL₃ : surrogateC0 β A < (corrOf k L).det :=
    hball₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hL)
  have hF_eq : surrogateF β A L = gwRegularizedObj β A (corrOf k L) := by
    simp [surrogateF, max_eq_right hL₃.le, gwRegularizedObj_def]
  have hq := hquad₁ L hL₁
  change gwRegularizedObj β A (gwMaximizer β A) - M * ‖L - LStar‖ ^ 2 ≤
      gwRegularizedObj β A (corrOf k L) ∧
    gwRegularizedObj β A (corrOf k L) ≤
      gwRegularizedObj β A (gwMaximizer β A) - m * ‖L - LStar‖ ^ 2 at hq
  rw [surrogateF_strictLowerMaximizer, ← gwRegularizedObj_gwMaximizer_eq β A, hF_eq]
  exact hq

/-- Unnormalized Wishart-Boltzmann integrand without constant prefactors. -/
private def unnormIntegrand (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : ℝ :=
  Real.exp (β * (n : ℝ) * (corrOf k L * A).trace) *
    (corrOf k L).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2)

private theorem strictLowerDensity_eq_const_mul_unnormIntegrand (n k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (L : TauCeti.strictLowerTriangle k → ℝ) :
    strictLowerDensity n k β A L =
      ((2 : ℝ) ^ k * wishartNormConst n k) * unnormIntegrand n k β A L := by
  rw [strictLowerDensity_def, unnormIntegrand, corrOf]
  ring

private theorem continuous_unnormIntegrand {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (unnormIntegrand n k β A) := by
  have hexp_nn : 0 ≤ ((n : ℝ) - (k : ℝ) - 1) / 2 := by
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  have hcorr := continuous_corrOf k
  have hdet : Continuous fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      (corrOf k L).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) :=
    hcorr.matrix_det.rpow_const fun _ ↦ Or.inr hexp_nn
  have htr : Continuous fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      Real.exp (β * (n : ℝ) * (corrOf k L * A).trace) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((hcorr.matrix_mul continuous_const).matrix_trace))
  exact htr.mul hdet

private theorem unnormIntegrand_nonneg {n k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {L : TauCeti.strictLowerTriangle k → ℝ} (hL : L ∈ strictLowerSupport k) :
    0 ≤ unnormIntegrand n k β A L := by
  have hdet : 0 ≤ (corrOf k L).det := (mem_strictLowerSupport_iff.mp hL).det_nonneg
  dsimp [unnormIntegrand]
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hdet _)

private theorem unnormIntegrand_eq_surrogate_of_le_det {n k : ℕ} (hk : k + 2 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {L : TauCeti.strictLowerTriangle k → ℝ}
    (hdet : surrogateC0 β A ≤ (corrOf k L).det) :
    unnormIntegrand n k β A L =
      Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L := by
  let m : ℕ := n - k - 1
  have hn_eq : (n : ℝ) = (m : ℝ) + ((k : ℝ) + 1) := by
    have : n = m + (k + 1) := by omega
    exact_mod_cast this
  have hexp_eq : ((n : ℝ) - (k : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
    rw [hn_eq]
    ring
  have hdet_pos : 0 < (corrOf k L).det := lt_of_lt_of_le (surrogateC0_pos β A) hdet
  have hrpow : (corrOf k L).det ^ ((m : ℝ) / 2) =
      Real.exp ((m : ℝ) * ((1 / 2 : ℝ) * Real.log (max (surrogateC0 β A) (corrOf k L).det))) := by
    rw [max_eq_right hdet, Real.rpow_def_of_pos hdet_pos]
    congr 1
    ring
  dsimp [unnormIntegrand, surrogateF, surrogateG]
  rw [hexp_eq, hrpow, hn_eq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Matrix.trace_mul_comm (corrOf k L) A]
  ring

private theorem unnormIntegrand_le_tail_of_det_lt {n k : ℕ} (hk : k + 2 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {L : TauCeti.strictLowerTriangle k → ℝ}
    (hL : L ∈ strictLowerSupport k) (hdet : (corrOf k L).det < surrogateC0 β A) :
    unnormIntegrand n k β A L ≤
      Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1)) := by
  let m : ℕ := n - k - 1
  have hn_eq : (n : ℝ) = (m : ℝ) + ((k : ℝ) + 1) := by
    have : n = m + (k + 1) := by omega
    exact_mod_cast this
  have hexp_eq : ((n : ℝ) - (k : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
    rw [hn_eq]
    ring
  have hdet_nn : 0 ≤ (corrOf k L).det := (mem_strictLowerSupport_iff.mp hL).det_nonneg
  have hrpow_le : (corrOf k L).det ^ ((m : ℝ) / 2) ≤
      Real.exp ((m : ℝ) * ((1 / 2 : ℝ) * Real.log (surrogateC0 β A))) := by
    have h1 := Real.rpow_le_rpow hdet_nn hdet.le (by positivity : 0 ≤ (m : ℝ) / 2)
    rw [Real.rpow_def_of_pos (surrogateC0_pos β A)] at h1
    refine h1.trans_eq ?_
    congr 1
    ring
  have htr_le : Real.exp (β * (n : ℝ) * (corrOf k L * A).trace) ≤
      Real.exp (((k : ℝ) + 1) * traceBound β A) * Real.exp ((m : ℝ) * traceBound β A) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Matrix.trace_mul_comm (corrOf k L) A, hn_eq]
    have hb := beta_trace_le_traceBound β A hL
    have h1 : (m : ℝ) * (β * (A * corrOf k L).trace) ≤ (m : ℝ) * traceBound β A :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)
    have h2 : ((k : ℝ) + 1) * (β * (A * corrOf k L).trace) ≤ ((k : ℝ) + 1) * traceBound β A :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    linarith
  have hcomb : Real.exp (β * (n : ℝ) * (corrOf k L * A).trace) *
      (corrOf k L).det ^ ((m : ℝ) / 2) ≤
      Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp ((m : ℝ) * (traceBound β A + (1 / 2 : ℝ) * Real.log (surrogateC0 β A))) := by
    calc
      Real.exp (β * (n : ℝ) * (corrOf k L * A).trace) * (corrOf k L).det ^ ((m : ℝ) / 2)
        ≤ (Real.exp (((k : ℝ) + 1) * traceBound β A) * Real.exp ((m : ℝ) * traceBound β A)) *
            Real.exp ((m : ℝ) * ((1 / 2 : ℝ) * Real.log (surrogateC0 β A))) :=
          mul_le_mul htr_le hrpow_le (Real.rpow_nonneg hdet_nn _) (by positivity)
      _ = Real.exp (((k : ℝ) + 1) * traceBound β A) *
            Real.exp ((m : ℝ) * (traceBound β A + (1 / 2 : ℝ) * Real.log (surrogateC0 β A))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hlog := half_log_surrogateC0_add_traceBound_le β A
  have hexp_mon : Real.exp ((m : ℝ) * (traceBound β A + (1 / 2 : ℝ) * Real.log (surrogateC0 β A))) ≤
      Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
  dsimp [unnormIntegrand]
  rw [hexp_eq]
  exact hcomb.trans (mul_le_mul_of_nonneg_left hexp_mon (Real.exp_pos _).le)

private theorem surrogate_le_tail_of_det_lt {n k : ℕ} (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {L : TauCeti.strictLowerTriangle k → ℝ}
    (hL : L ∈ strictLowerSupport k) (hdet : (corrOf k L).det < surrogateC0 β A) :
    Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L ≤
      Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1)) := by
  let m : ℕ := n - k - 1
  have hF_le : surrogateF β A L ≤ gwOptimalValue β A - 1 := by
    dsimp [surrogateF]
    rw [max_eq_left hdet.le]
    linarith [beta_trace_le_traceBound β A hL, half_log_surrogateC0_add_traceBound_le β A]
  have h1 : Real.exp ((m : ℝ) * surrogateF β A L) ≤
      Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF_le (Nat.cast_nonneg m))
  have h2 : surrogateG β A L ≤ Real.exp (((k : ℝ) + 1) * traceBound β A) :=
    surrogateG_le_exp_bound β A hL
  calc
    Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L
      ≤ Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) *
          Real.exp (((k : ℝ) + 1) * traceBound β A) :=
        mul_le_mul h1 h2 (surrogateG_nonneg β A L) (Real.exp_pos _).le
    _ = Real.exp (((k : ℝ) + 1) * traceBound β A) *
          Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) := mul_comm _ _

/-- Error bound between the exact unnormalized integral over `strictLowerSupport k` and the
continuous Laplace surrogate integral at index `m = n - k - 1`. -/
private theorem abs_integral_unnormIntegrand_sub_surrogate_le {n k : ℕ} (hk : k + 2 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    |(∫ L in strictLowerSupport k, unnormIntegrand n k β A L) -
        (∫ L in strictLowerSupport k,
          Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L)| ≤
      (volume (strictLowerSupport k)).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1)) := by
  set P := strictLowerSupport k
  let U : Set (TauCeti.strictLowerTriangle k → ℝ) :=
    {L | surrogateC0 β A ≤ (corrOf k L).det}
  have hP_comp := isCompact_strictLowerSupport k
  have hP_meas := measurableSet_strictLowerSupport k
  have hU_closed : IsClosed U := isClosed_le continuous_const (continuous_corrOf k).matrix_det
  have hU_meas : MeasurableSet U := hU_closed.measurableSet
  have hInt_exact : IntegrableOn (unnormIntegrand n k β A) P :=
    (continuous_unnormIntegrand (by omega) β A).continuousOn.integrableOn_compact hP_comp
  have hInt_surr : IntegrableOn
      (fun L ↦ Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) P :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_surrogateF β A))).mul
      (continuous_surrogateG β A)).continuousOn.integrableOn_compact hP_comp
  have hdisj : Disjoint (P ∩ U) (P \ U) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : P = (P ∩ U) ∪ (P \ U) := (Set.inter_union_sdiff P U).symm
  have hsplit1 : ∫ L in P, unnormIntegrand n k β A L =
      (∫ L in P ∩ U, unnormIntegrand n k β A L) + (∫ L in P \ U, unnormIntegrand n k β A L) := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj (hP_meas.diff hU_meas)
      (hInt_exact.mono_set Set.inter_subset_left) (hInt_exact.mono_set Set.sdiff_subset)
  have hsplit2 : ∫ L in P, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
        surrogateG β A L =
      (∫ L in P ∩ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
        surrogateG β A L) +
      (∫ L in P \ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
        surrogateG β A L) := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj (hP_meas.diff hU_meas)
      (hInt_surr.mono_set Set.inter_subset_left) (hInt_surr.mono_set Set.sdiff_subset)
  have heq_good : ∫ L in P ∩ U, unnormIntegrand n k β A L =
      ∫ L in P ∩ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
        surrogateG β A L :=
    setIntegral_congr_fun (hP_meas.inter hU_meas) fun L hL ↦
      unnormIntegrand_eq_surrogate_of_le_det hk β A hL.2
  let M : ℝ := Real.exp (((k : ℝ) + 1) * traceBound β A) *
    Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hI1_nn : 0 ≤ ∫ L in P \ U, unnormIntegrand n k β A L :=
    setIntegral_nonneg (hP_meas.diff hU_meas) fun L hL ↦ unnormIntegrand_nonneg β A hL.1
  have hI2_nn : 0 ≤ ∫ L in P \ U,
      Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L :=
    setIntegral_nonneg (hP_meas.diff hU_meas) fun L _ ↦
      mul_nonneg (Real.exp_pos _).le (surrogateG_nonneg β A L)
  have hvol_diff : (volume (P \ U)).toReal ≤ (volume P).toReal :=
    ENNReal.toReal_mono hP_comp.measure_lt_top.ne (measure_mono Set.sdiff_subset)
  have hI1_le : ∫ L in P \ U, unnormIntegrand n k β A L ≤ (volume P).toReal * M := by
    have h1 := setIntegral_mono_on (hInt_exact.mono_set Set.sdiff_subset)
      (integrableOn_const (hs := ne_top_of_le_ne_top hP_comp.measure_lt_top.ne
        (measure_mono Set.sdiff_subset)))
      (hP_meas.diff hU_meas) fun L hL ↦
        unnormIntegrand_le_tail_of_det_lt hk β A hL.1 (lt_of_not_ge hL.2)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hvol_diff hM_nn)
  have hI2_le : ∫ L in P \ U,
      Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L ≤
      (volume P).toReal * M := by
    have h1 := setIntegral_mono_on (hInt_surr.mono_set Set.sdiff_subset)
      (integrableOn_const (hs := ne_top_of_le_ne_top hP_comp.measure_lt_top.ne
        (measure_mono Set.sdiff_subset)))
      (hP_meas.diff hU_meas) fun L hL ↦
        surrogate_le_tail_of_det_lt β A hL.1 (lt_of_not_ge hL.2)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hvol_diff hM_nn)
  rw [hsplit1, hsplit2, heq_good]
  have hsub :
      ((∫ L in P ∩ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) +
          (∫ L in P \ U, unnormIntegrand n k β A L)) -
        ((∫ L in P ∩ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) +
          (∫ L in P \ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
            surrogateG β A L)) =
      (∫ L in P \ U, unnormIntegrand n k β A L) -
        (∫ L in P \ U, Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) *
          surrogateG β A L) := by
    ring
  rw [hsub, abs_le]
  refine ⟨by linarith, by linarith⟩

/-- Applying `laplace_log_integral_asymptotic` to the continuous surrogate
`(surrogateF, surrogateG)`. -/
private theorem surrogate_log_integral_asymptotic (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      |Real.log (∫ L in strictLowerSupport k,
          Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L) -
        ((m : ℝ) * gwOptimalValue β A -
          ((Fintype.card (TauCeti.strictLowerTriangle k) : ℝ) / 2) * Real.log (m : ℝ))| ≤ C := by
  simpa only [surrogateF_strictLowerMaximizer] using
    laplace_log_integral_asymptotic (isCompact_strictLowerSupport k)
      (strictLowerMaximizer_mem_interior_strictLowerSupport β A)
      (continuous_surrogateF β A)
      (fun L hL hne ↦ surrogateF_lt_of_ne β A hL hne)
      (surrogateF_quadratic_bounds β A)
      (continuous_surrogateG β A)
      (fun L _ ↦ surrogateG_nonneg β A L)
      (surrogateG_pos β A (strictLowerMaximizer β A))

private theorem surrogate_integral_pos (m k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    0 < ∫ L in strictLowerSupport k,
      Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L := by
  have hint : IntegrableOn
      (fun L ↦ Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L)
      (strictLowerSupport k) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_surrogateF β A))).mul
      (continuous_surrogateG β A)).continuousOn.integrableOn_compact
        (isCompact_strictLowerSupport k)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun L ↦ mul_nonneg (Real.exp_pos _).le (surrogateG_nonneg β A L))
    hint]
  have hsupp : Function.support
      (fun L ↦ Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L) ∩
      strictLowerSupport k = strictLowerSupport k := by
    ext L
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mul_pos (Real.exp_pos _) (surrogateG_pos β A L)).ne', h⟩⟩
  rw [hsupp]
  exact (isOpen_interior.measure_pos volume
    ⟨strictLowerMaximizer β A, strictLowerMaximizer_mem_interior_strictLowerSupport β A⟩).trans_le
    (measure_mono interior_subset)

/-- The boundary truncation error divided by the surrogate integral converges to `0` as
`m → ∞`. -/
private theorem tendsto_surrogate_tail_ratio_zero (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Tendsto (fun m : ℕ ↦
      ((volume (strictLowerSupport k)).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp ((m : ℝ) * (gwOptimalValue β A - 1))) /
      (∫ L in strictLowerSupport k,
        Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L))
      atTop (nhds 0) := by
  obtain ⟨C, _, M₀, hC⟩ := surrogate_log_integral_asymptotic k β A
  let d : ℕ := Fintype.card (TauCeti.strictLowerTriangle k)
  let K : ℝ := (volume (strictLowerSupport k)).toReal *
    Real.exp (((k : ℝ) + 1) * traceBound β A) * Real.exp C
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hdecay : Tendsto (fun m : ℕ ↦
      K * Real.exp (((d : ℝ) / 2) * Real.log (m : ℝ) - (m : ℝ))) atTop (nhds 0) := by
    suffices h : Tendsto (fun m : ℕ ↦ ((d : ℝ) / 2) * Real.log (m : ℝ) - (m : ℝ))
        atTop atBot by
      simpa using Tendsto.const_mul K (Real.tendsto_exp_atBot.comp h)
    have hlog_o : Tendsto (fun m : ℕ ↦ ((d : ℝ) / 2) * Real.log (m : ℝ) / (m : ℝ))
        atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun m : ℕ ↦ ((d : ℝ) / 2) * (Real.log (m : ℝ) / (m : ℝ)))
          atTop (nhds 0) := by
        simpa using h1.const_mul ((d : ℝ) / 2)
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m _
      simp [mul_div_assoc]
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (hlog_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hhalf_atBot : Tendsto (fun m : ℕ ↦ -((m : ℝ) / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine tendsto_atBot_mono' atTop ?_ hhalf_atBot
    filter_upwards [Filter.eventually_ge_atTop (max 1 M₁)] with m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hmM₁ : M₁ ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := (div_lt_iff₀ hm_pos).mp (hM₁ m hmM₁)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
  · filter_upwards with m
    exact div_nonneg (by positivity) (surrogate_integral_pos m k β A).le
  · filter_upwards [Filter.eventually_ge_atTop (max 1 M₀)] with m hm
    have hmM₀ : M₀ ≤ m := le_trans (le_max_right _ _) hm
    have hlog_low := (abs_le.mp (hC m hmM₀)).1
    let L_m : ℝ := (m : ℝ) * gwOptimalValue β A - ((d : ℝ) / 2) * Real.log (m : ℝ)
    change -C ≤ _ - L_m at hlog_low
    have hI_low : Real.exp (-C) * Real.exp L_m ≤ ∫ L in strictLowerSupport k,
        Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L := by
      have hexp := Real.exp_le_exp.mpr (by linarith : -C + L_m ≤
        Real.log (∫ L in strictLowerSupport k,
          Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L))
      rwa [Real.exp_add, Real.exp_log (surrogate_integral_pos m k β A)] at hexp
    have hI_pos : 0 < Real.exp (-C) * Real.exp L_m := by positivity
    have hdiv :
        ((volume (strictLowerSupport k)).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
            Real.exp ((m : ℝ) * (gwOptimalValue β A - 1))) /
          (∫ L in strictLowerSupport k,
            Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L) ≤
        ((volume (strictLowerSupport k)).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
            Real.exp ((m : ℝ) * (gwOptimalValue β A - 1))) /
          (Real.exp (-C) * Real.exp L_m) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hI_pos hI_low) (by positivity)
    refine hdiv.trans_eq ?_
    have hexp_sub : Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) /
        (Real.exp (-C) * Real.exp L_m) =
        Real.exp C * Real.exp (((d : ℝ) / 2) * Real.log (m : ℝ) - (m : ℝ)) := by
      dsimp [L_m]
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_neg,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [mul_div_assoc, hexp_sub]
    dsimp [K]; ring

/-! ### Theorem 2: Asymptotic Characterization of the Free Energy -/

private theorem unnormIntegrand_log_asymptotic (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C > 0, ∃ N₀ : ℕ, k + 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      0 < (∫ L in strictLowerSupport k, unnormIntegrand n k β A L) ∧
      |Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k β A L) -
        (((n - k - 1 : ℕ) : ℝ) * gwOptimalValue β A -
          ((Fintype.card (TauCeti.strictLowerTriangle k) : ℝ) / 2) *
            Real.log ((n - k - 1 : ℕ) : ℝ))| ≤ C := by
  obtain ⟨C_s, hC_s_pos, M₀, hC_s⟩ := surrogate_log_integral_asymptotic k β A
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_surrogate_tail_ratio_zero k β A).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M : ℕ := max M₀ M₁
  refine ⟨C_s + Real.log 2, by positivity, M + (k + 2), by omega, fun n hn ↦ ?_⟩
  have hk2 : k + 2 ≤ n := by omega
  let m : ℕ := n - k - 1
  have hm_ge : M ≤ m := by omega
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hmM₁ : M₁ ≤ m := le_trans (le_max_right _ _) hm_ge
  let I_ex := ∫ L in strictLowerSupport k, unnormIntegrand n k β A L
  let I_su := ∫ L in strictLowerSupport k,
    Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L
  have hI_su_pos : 0 < I_su := surrogate_integral_pos m k β A
  have herr_ratio := hM₁ m hmM₁
  have herr_le : (volume (strictLowerSupport k)).toReal *
      Real.exp (((k : ℝ) + 1) * traceBound β A) *
      Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) ≤ (1 / 2 : ℝ) * I_su :=
    ((div_lt_iff₀ hI_su_pos).mp herr_ratio).le
  have hdiff := abs_integral_unnormIntegrand_sub_surrogate_le hk2 β A
  change |I_ex - I_su| ≤ (volume (strictLowerSupport k)).toReal *
      Real.exp (((k : ℝ) + 1) * traceBound β A) *
      Real.exp ((m : ℝ) * (gwOptimalValue β A - 1)) at hdiff
  have hdiff_half : |I_ex - I_su| ≤ (1 / 2 : ℝ) * I_su :=
    le_trans hdiff herr_le
  have hI_ex_low : (1 / 2 : ℝ) * I_su ≤ I_ex := by linarith [(abs_le.mp hdiff_half).1]
  have hI_ex_high : I_ex ≤ 2 * I_su := by linarith [(abs_le.mp hdiff_half).2]
  have hI_ex_pos : 0 < I_ex :=
    lt_of_lt_of_le (mul_pos (by norm_num) hI_su_pos) hI_ex_low
  have hlog_low : Real.log (1 / 2 : ℝ) + Real.log I_su ≤ Real.log I_ex := by
    have h1 := Real.log_le_log (mul_pos (by norm_num) hI_su_pos) hI_ex_low
    rwa [Real.log_mul (by norm_num) hI_su_pos.ne'] at h1
  have hlog_high : Real.log I_ex ≤ Real.log 2 + Real.log I_su := by
    have h1 := Real.log_le_log hI_ex_pos hI_ex_high
    rwa [Real.log_mul (by norm_num) hI_su_pos.ne'] at h1
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_diff : |Real.log I_ex - Real.log I_su| ≤ Real.log 2 := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsurr := hC_s m hmM₀
  refine ⟨hI_ex_pos, ?_⟩
  have htri :
      |Real.log I_ex - (((m : ℝ) * gwOptimalValue β A) -
          ((Fintype.card (TauCeti.strictLowerTriangle k) : ℝ) / 2) * Real.log (m : ℝ))| ≤
        |Real.log I_ex - Real.log I_su| +
        |Real.log I_su - (((m : ℝ) * gwOptimalValue β A) -
          ((Fintype.card (TauCeti.strictLowerTriangle k) : ℝ) / 2) * Real.log (m : ℝ))| :=
    abs_sub_le _ _ _
  linarith

/-- **Theorem 2 (`thm: characterization of free energy`)**: the normalized free energy
`normalizedFreeEnergy n k β A` satisfies `Qₙ(β) = n q⋆_β + O(1)` as `n → ∞`. -/
theorem freeEnergy_asymptotic (k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |normalizedFreeEnergy n k β A - (n : ℝ) * gwOptimalValue β A| ≤ C := by
  rcases k with _ | _ | k'
  · refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    have hn0 : NeZero n := ⟨by omega⟩
    have hopt : gwOptimalValue β A = 0 := by
      rw [← gwRegularizedObj_gwMaximizer_eq β A, Subsingleton.elim (gwMaximizer β A) 1,
        gwRegularizedObj_def]
      simp
    have hwt : ∀ X : Matrix (Fin n) (Fin 0) ℝ, boltzmannWeight n 0 β A X = 1 := fun X ↦ by
      rw [boltzmannWeight_def, Subsingleton.elim (A * (Xᵀ * X)) 0]
      simp
    rw [normalizedFreeEnergy_eq_log_integral]
    simp_rw [hwt]
    simp [hopt]
  · refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    have hn0 : NeZero n := ⟨by omega⟩
    have hmax1 : gwMaximizer β A = 1 := by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      exact ((Matrix.mem_elliptope_iff.mp (gwMaximizer_mem_elliptope β A)).2 0).trans
        (Matrix.one_apply_eq 0).symm
    have hopt : gwOptimalValue β A = β * A 0 0 := by
      rw [← gwRegularizedObj_gwMaximizer_eq β A, hmax1, gwRegularizedObj_def, Matrix.mul_one,
        Matrix.det_one, Real.log_one]
      simp [Matrix.trace]
    have hae_diag : ∀ᵐ X ∂uniformSpinProdMeasure n 1, ∀ i : Fin 1, (Xᵀ * X) i i = 1 := by
      have h := ae_transpose_mul_self_diag_boltzmannMeasure (n := n) (k := 1) 0 A
      rwa [boltzmannMeasure_zero] at h
    have hae_wt : ∀ᵐ X ∂uniformSpinProdMeasure n 1,
        boltzmannWeight n 1 β A X = Real.exp (β * (n : ℝ) * A 0 0) := by
      filter_upwards [hae_diag] with X hX
      have hgram1 : Xᵀ * X = 1 := by
        ext i j
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hX 0]
        simp
      rw [boltzmannWeight_def, hgram1, Matrix.mul_one]
      simp [Matrix.trace]
    have hFE : normalizedFreeEnergy n 1 β A = (n : ℝ) * gwOptimalValue β A := by
      rw [normalizedFreeEnergy_eq_log_integral, integral_congr_ae hae_wt, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, Real.log_exp, hopt]
      ring
    rw [hFE, sub_self, abs_zero]
    exact zero_le_one
  · let k : ℕ := k' + 2
    obtain ⟨C₁, hC₁, N₁, hN₁k, h1⟩ := unnormIntegrand_log_asymptotic k β A
    obtain ⟨C₀, hC₀, N₀, hN₀k, h0⟩ := unnormIntegrand_log_asymptotic k 0 A
    let C : ℝ := C₁ + C₀ + ((k : ℝ) + 1) * |gwOptimalValue β A|
    refine ⟨C, by positivity, max N₁ N₀, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
    have hk2 : k + 2 ≤ n := le_trans hN₁k hn₁
    have hk1 : k + 1 ≤ n := by omega
    have hkn : k ≤ n := by omega
    obtain ⟨hIβ_pos, hIβ_bound⟩ := h1 n hn₁
    obtain ⟨hI0_pos, hI0_bound⟩ := h0 n hn₀
    have hc_pos : 0 < (2 : ℝ) ^ k * wishartNormConst n k :=
      mul_pos (by positivity) (wishartNormConst_pos hkn)
    have hZβ : partitionFunction n k β A = ((2 : ℝ) ^ k * wishartNormConst n k) *
        ∫ L in strictLowerSupport k, unnormIntegrand n k β A L := by
      rw [partitionFunction_eq_integral_strictLowerDensity hk1 β A, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_strictLowerSupport k) fun L _ ↦ ?_
      exact strictLowerDensity_eq_const_mul_unnormIntegrand n k β A L
    have hZ0 : partitionFunction n k 0 A = ((2 : ℝ) ^ k * wishartNormConst n k) *
        ∫ L in strictLowerSupport k, unnormIntegrand n k 0 A L := by
      rw [partitionFunction_eq_integral_strictLowerDensity hk1 0 A, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_strictLowerSupport k) fun L _ ↦ ?_
      exact strictLowerDensity_eq_const_mul_unnormIntegrand n k 0 A L
    have hFE : normalizedFreeEnergy n k β A =
        Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k β A L) -
        Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k 0 A L) := by
      rw [normalizedFreeEnergy_def, hZβ, hZ0, mul_div_mul_left _ _ hc_pos.ne',
        Real.log_div hIβ_pos.ne' hI0_pos.ne']
    let m : ℕ := n - k - 1
    let d : ℕ := Fintype.card (TauCeti.strictLowerTriangle k)
    have hn_eq : (n : ℝ) = (m : ℝ) + ((k : ℝ) + 1) := by
      have : n = m + (k + 1) := by omega
      exact_mod_cast this
    rw [gwOptimalValue_zero_eq_zero, mul_zero, zero_sub, sub_neg_eq_add] at hI0_bound
    have hsub_eq :
        normalizedFreeEnergy n k β A - (n : ℝ) * gwOptimalValue β A =
        (Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k β A L) -
          ((m : ℝ) * gwOptimalValue β A - ((d : ℝ) / 2) * Real.log (m : ℝ))) -
        (Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k 0 A L) +
          ((d : ℝ) / 2) * Real.log (m : ℝ)) -
        ((k : ℝ) + 1) * gwOptimalValue β A := by
      rw [hFE, hn_eq]
      ring
    rw [hsub_eq]
    have h12 : |Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k β A L) -
          ((m : ℝ) * gwOptimalValue β A - ((d : ℝ) / 2) * Real.log (m : ℝ)) -
          (Real.log (∫ L in strictLowerSupport k, unnormIntegrand n k 0 A L) +
            ((d : ℝ) / 2) * Real.log (m : ℝ))| ≤ C₁ + C₀ := by
      exact (abs_sub _ _).trans (add_le_add hIβ_bound hI0_bound)
    have h3 : |((k : ℝ) + 1) * gwOptimalValue β A| =
        ((k : ℝ) + 1) * |gwOptimalValue β A| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (abs_sub _ _).trans (add_le_add h12 h3.le)

/-! ### Theorem 3: Concentration and Convergence of the Correlation Matrix -/

section FrobeniusNorms

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_corrOf_sub_le {k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) :
    ‖corrOf k L - gwMaximizer β A‖ ≤ (k : ℝ) * ‖L - strictLowerMaximizer β A‖ := by
  let LStar := strictLowerMaximizer β A
  rw [← corrOf_strictLowerMaximizer β A]
  have hentry : ∀ i j : Fin k, ‖(corrOf k L - corrOf k LStar) i j‖ ≤ ‖L - LStar‖ := by
    intro i j
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    rcases lt_trichotomy i j with hij | rfl | hji
    · dsimp [corrOf]
      rw [TauCeti.coe_correlationMatrix_apply_of_lt L hij,
        TauCeti.coe_correlationMatrix_apply_of_lt LStar hij]
      exact norm_le_pi_norm (L - LStar) ⟨(j, i), hij⟩
    · dsimp [corrOf]
      rw [TauCeti.coe_correlationMatrix_apply_self, TauCeti.coe_correlationMatrix_apply_self,
        sub_self, abs_zero]
      exact norm_nonneg _
    · dsimp [corrOf]
      rw [TauCeti.coe_correlationMatrix_apply_of_gt L hji,
        TauCeti.coe_correlationMatrix_apply_of_gt LStar hji]
      exact norm_le_pi_norm (L - LStar) ⟨(i, j), hji⟩
  have hsq : ∑ i : Fin k, ∑ j : Fin k, ‖(corrOf k L - corrOf k LStar) i j‖ ^ (2 : ℝ) ≤
      ((k : ℝ) * ‖L - LStar‖) ^ (2 : ℝ) := by
    calc
      ∑ i : Fin k, ∑ j : Fin k, ‖(corrOf k L - corrOf k LStar) i j‖ ^ (2 : ℝ)
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖L - LStar‖ ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.rpow_two, Real.rpow_two]
          exact pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (k : ℝ) ^ (2 : ℝ) * ‖L - LStar‖ ^ (2 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.rpow_two]
          ring
      _ = ((k : ℝ) * ‖L - LStar‖) ^ (2 : ℝ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg k) (norm_nonneg _)]
  have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ‖(corrOf k L - corrOf k LStar) i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrpow := Real.rpow_le_rpow hsum_nn hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← Matrix.frobenius_norm_def, ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) * ‖L - LStar‖),
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow

private theorem prob_one_of_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    μ.real s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp hs
  have hle : μ Set.univ ≤ μ s :=
    (measure_mono (by simp : Set.univ ⊆ s ∪ sᶜ)).trans
      ((measure_union_le s sᶜ).trans_eq (by rw [hcompl, add_zero]))
  have hu : μ Set.univ = 1 := measure_univ
  have hμs : μ s = 1 := le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq hu) (hu ▸ hle)
  rw [Measure.real_def, hμs, ENNReal.toReal_one]

/-- **Theorem 3 (Frobenius concentration, `\label{eqn: concentration with rate WTS}`)**: for any
`b ∈ (0, 1/2)`, the probability under `boltzmannMeasure n k β A` that `‖Xᵀ * X - S⋆_β‖_F <
n^{-1/2 + b}` tends to `1` as `n → ∞`. -/
theorem tendsto_prob_gram_sub_gwMaximizer_frobenius (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (boltzmannMeasure n k β A).real
      {X : Matrix (Fin n) (Fin k) ℝ |
        ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + b)})
      atTop (nhds 1) := by
  rcases k with _ | _ | k'
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    symm
    refine prob_one_of_ae (boltzmannMeasure n 0 β A) (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Set.mem_ofPred_eq, Subsingleton.elim (Xᵀ * X - gwMaximizer β A) 0, norm_zero]
    exact Real.rpow_pos_of_pos hn_pos _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmax1 : gwMaximizer β A = 1 := by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      exact ((Matrix.mem_elliptope_iff.mp (gwMaximizer_mem_elliptope β A)).2 0).trans
        (Matrix.one_apply_eq 0).symm
    symm
    refine prob_one_of_ae (boltzmannMeasure n 1 β A) ?_
    filter_upwards [ae_transpose_mul_self_diag_boltzmannMeasure (n := n) (k := 1) β A] with X hX
    have hgram1 : Xᵀ * X = 1 := by
      ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hX 0]
      simp
    rw [hgram1, hmax1, sub_self, norm_zero]
    exact Real.rpow_pos_of_pos hn_pos _
  · let k : ℕ := k' + 2
    let P := strictLowerSupport k
    let LStar := strictLowerMaximizer β A
    let SStar := gwMaximizer β A
    let b' : ℝ := b / 2
    have hb' : b' ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨by dsimp [b']; linarith [hb.1], by dsimp [b']; linarith [hb.2]⟩
    have hconc := laplace_concentration (isCompact_strictLowerSupport k)
      (strictLowerMaximizer_mem_interior_strictLowerSupport β A)
      (continuous_surrogateF β A)
      (fun L hL hne ↦ surrogateF_lt_of_ne β A hL hne)
      (surrogateF_quadratic_bounds β A)
      (continuous_surrogateG β A)
      (fun L _ ↦ surrogateG_nonneg β A L)
      (surrogateG_pos β A LStar) hb'
    have hshift_top : Tendsto (fun n : ℕ ↦ n - k - 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      exact ⟨M + (k + 1), fun n hn ↦ by omega⟩
    have hconc_n := hconc.comp hshift_top
    have htail_n := (tendsto_surrogate_tail_ratio_zero k β A).comp hshift_top
    have hlow_lim : Tendsto (fun n : ℕ ↦
        ((∫ L in P ∩ Metric.ball LStar (((n - k - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + b')),
            Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) /
          (∫ L in P,
            Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L)) /
        (1 +
          ((volume P).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
            Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1))) /
          (∫ L in P,
            Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L)))
        atTop (nhds 1) := by
      have hden := (tendsto_const_nhds (x := (1 : ℝ))).add htail_n
      have hdiv : Tendsto (fun n : ℕ ↦
          ((∫ L in P ∩ Metric.ball LStar (((n - k - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + b')),
              Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) /
            (∫ L in P,
              Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L)) /
          (1 +
            ((volume P).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
              Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1))) /
            (∫ L in P,
              Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L)))
          atTop (nhds (1 / (1 + 0))) :=
        hconc_n.div hden (by norm_num)
      simpa using hdiv
    have hdet_open : IsOpen {L : TauCeti.strictLowerTriangle k → ℝ |
        surrogateC0 β A < (corrOf k L).det} :=
      isOpen_lt continuous_const (continuous_corrOf k).matrix_det
    have hLStar_det : LStar ∈ {L : TauCeti.strictLowerTriangle k → ℝ |
        surrogateC0 β A < (corrOf k L).det} := by
      change surrogateC0 β A < (corrOf k LStar).det
      rw [corrOf_strictLowerMaximizer]
      exact surrogateC0_lt_det_gwMaximizer β A
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hdet_open.mem_nhds hLStar_det)
    have hr_tendsto : Tendsto (fun n : ℕ ↦ ((n - k - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + b'))
        atTop (nhds 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith [hb'.2] : 0 < (1 / 2 : ℝ) - b')).comp
        tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ) + b')) atTop (nhds 0) := by
        refine h1.congr fun m ↦ ?_
        dsimp only [Function.comp_apply]
        congr 1
        ring
      exact h2.comp hshift_top
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hr_tendsto.eventually (gt_mem_nhds hδ₃))
    have hpow_b : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (b / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith [hb.1] : 0 < b / 2)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (hpow_b.eventually_gt_atTop ((k : ℝ) * (2 : ℝ) ^ (1 / 2 - b')))
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
      (htail_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let N₀ : ℕ := max (2 * (k + 1)) (max N₁ (max N₂ N₃))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hn_2k : 2 * (k + 1) ≤ n := le_trans (le_max_left _ _) hn
      have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hnN₂ : N₂ ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      have hnN₃ : N₃ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
      have hk1 : k + 1 ≤ n := by omega
      have hk2 : k + 2 ≤ n := by omega
      have hkn : k ≤ n := by omega
      have hn0 : NeZero n := ⟨by omega⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let m : ℕ := n - k - 1
      have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have hnat : n ≤ 2 * m := by omega
        have hcast : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
        linarith
      let r_m : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ) + b')
      let ε_n : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) + b)
      let E_n : Set (Matrix (Fin k) (Fin k) ℝ) := {S | ‖S - SStar‖ < ε_n}
      have hE_open : IsOpen E_n :=
        isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
      have hE_meas : MeasurableSet E_n := hE_open.measurableSet
      have hgram_meas : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
        (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
      have hcorr_meas : Measurable (corrOf k) := (continuous_corrOf k).measurable
      have hP_comp := isCompact_strictLowerSupport k
      have hP_meas := measurableSet_strictLowerSupport k
      have hdens_cont : Continuous (strictLowerDensity n k β A) := by
        have hfun : strictLowerDensity n k β A =
            fun L ↦ ((2 : ℝ) ^ k * wishartNormConst n k) * unnormIntegrand n k β A L := by
          funext L
          exact strictLowerDensity_eq_const_mul_unnormIntegrand n k β A L
        rw [hfun]
        exact continuous_const.mul (continuous_unnormIntegrand hk1 β A)
      have hdens_nn : ∀ L ∈ P, 0 ≤ strictLowerDensity n k β A L := fun L hL ↦ by
        rw [strictLowerDensity_eq_const_mul_unnormIntegrand]
        exact mul_nonneg (mul_nonneg (by positivity) (wishartNormConst_pos hkn).le)
          (unnormIntegrand_nonneg β A hL)
      have hprob_eq :
          (boltzmannMeasure n k β A).real
            {X : Matrix (Fin n) (Fin k) ℝ | ‖Xᵀ * X - SStar‖ < ε_n} =
          (∫ L in P ∩ (corrOf k ⁻¹' E_n), unnormIntegrand n k β A L) /
            (∫ L in P, unnormIntegrand n k β A L) := by
        change (boltzmannMeasure n k β A).real
            ((fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) ⁻¹' E_n) = _
        have hcorr_eq :
            (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
              (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) = corrOf k := rfl
        rw [Measure.real_def, ← Measure.map_apply hgram_meas hE_meas,
          boltzmannMeasure_map_gram hk1 β A, hcorr_eq, Measure.map_apply hcorr_meas hE_meas,
          smul_apply, smul_eq_mul, withDensity_apply _ (hcorr_meas hE_meas),
          Measure.restrict_restrict (hcorr_meas hE_meas), Set.inter_comm (corrOf k ⁻¹' E_n) P]
        have hZ_pos : 0 < partitionFunction n k β A := partitionFunction_pos n k β A
        have hInt_sub : IntegrableOn (strictLowerDensity n k β A) (P ∩ (corrOf k ⁻¹' E_n)) :=
          (hdens_cont.continuousOn.integrableOn_compact hP_comp).mono_set Set.inter_subset_left
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le,
          ← ofReal_integral_eq_lintegral_ofReal hInt_sub
            ((ae_restrict_mem (hP_meas.inter (hcorr_meas hE_meas))).mono
              fun L hL ↦ hdens_nn L hL.1),
          ← div_eq_inv_mul, partitionFunction_eq_integral_strictLowerDensity hk1 β A]
        have hc_pos : 0 < (2 : ℝ) ^ k * wishartNormConst n k :=
          mul_pos (by positivity) (wishartNormConst_pos hkn)
        have hnum : ∫ L in P ∩ (corrOf k ⁻¹' E_n), strictLowerDensity n k β A L =
            ((2 : ℝ) ^ k * wishartNormConst n k) *
              ∫ L in P ∩ (corrOf k ⁻¹' E_n), unnormIntegrand n k β A L := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (hP_meas.inter (hcorr_meas hE_meas)) fun L _ ↦ ?_
          exact strictLowerDensity_eq_const_mul_unnormIntegrand n k β A L
        have hden : ∫ L in P, strictLowerDensity n k β A L =
            ((2 : ℝ) ^ k * wishartNormConst n k) *
              ∫ L in P, unnormIntegrand n k β A L := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hP_meas fun L _ ↦ ?_
          exact strictLowerDensity_eq_const_mul_unnormIntegrand n k β A L
        have hnum_nn : 0 ≤ ∫ L in P ∩ (corrOf k ⁻¹' E_n), strictLowerDensity n k β A L :=
          setIntegral_nonneg (hP_meas.inter (hcorr_meas hE_meas)) fun L hL ↦ hdens_nn L hL.1
        rw [ENNReal.toReal_ofReal hnum_nn, hnum, hden, mul_div_mul_left _ _ hc_pos.ne']
      have hr_lt_δ : r_m < δ₃ := hN₁ n hnN₁
      have hsub_ball : P ∩ Metric.ball LStar r_m ⊆ P ∩ (corrOf k ⁻¹' E_n) := by
        intro L ⟨hLP, hLball⟩
        refine ⟨hLP, ?_⟩
        change ‖corrOf k L - SStar‖ < ε_n
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hdist : ‖L - LStar‖ < r_m := by simpa [dist_eq_norm] using hLball
        have hnorm1 : ‖corrOf k L - SStar‖ < (k : ℝ) * r_m :=
          (frobenius_norm_corrOf_sub_le β A L).trans_lt (mul_lt_mul_of_pos_left hdist hk_pos)
        have hr_le : r_m ≤ (2 : ℝ) ^ (1 / 2 - b') * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') := by
          have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hn_pos two_pos) hm_ge_half
            (by dsimp [b']; linarith [hb.2] : -(1 / 2 : ℝ) + b' ≤ 0)
          rw [Real.div_rpow hn_pos.le zero_le_two] at h1
          calc
            r_m = (m : ℝ) ^ (-(1 / 2 : ℝ) + b') := rfl
            _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) + b') / (2 : ℝ) ^ (-(1 / 2 : ℝ) + b') := h1
            _ = (2 : ℝ) ^ (1 / 2 - b') * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') := by
              rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
                show -(-(1 / 2 : ℝ) + b') = 1 / 2 - b' by ring, mul_comm]
        have hmul_pow : (n : ℝ) ^ (b / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') = ε_n := by
          dsimp [ε_n, b']
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        have hpow_lt := hN₂ n hnN₂
        have hn_rpow_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ) + b') := Real.rpow_pos_of_pos hn_pos _
        calc
          ‖corrOf k L - SStar‖ < (k : ℝ) * r_m := hnorm1
          _ ≤ (k : ℝ) * ((2 : ℝ) ^ (1 / 2 - b') * (n : ℝ) ^ (-(1 / 2 : ℝ) + b')) :=
              mul_le_mul_of_nonneg_left hr_le hk_pos.le
          _ = ((k : ℝ) * (2 : ℝ) ^ (1 / 2 - b')) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') := by ring
          _ < (n : ℝ) ^ (b / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') :=
              mul_lt_mul_of_pos_right hpow_lt hn_rpow_pos
          _ = ε_n := hmul_pow
      have hInt_exact : IntegrableOn (unnormIntegrand n k β A) P :=
        (continuous_unnormIntegrand hk1 β A).continuousOn.integrableOn_compact hP_comp
      have hnum_ge :
          ∫ L in P ∩ Metric.ball LStar r_m,
              Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L ≤
            ∫ L in P ∩ (corrOf k ⁻¹' E_n), unnormIntegrand n k β A L := by
        have hmono := setIntegral_mono_set
          (hInt_exact.mono_set Set.inter_subset_left)
          ((ae_restrict_mem (hP_meas.inter (hcorr_meas hE_meas))).mono fun L hL ↦
            unnormIntegrand_nonneg β A hL.1)
          (Filter.Eventually.of_forall fun _ hL ↦ hsub_ball hL)
        refine le_trans (le_of_eq ?_) hmono
        refine setIntegral_congr_fun (hP_meas.inter measurableSet_ball) fun L hL ↦ ?_
        have hdet : surrogateC0 β A < (corrOf k L).det :=
          hball₃ (Metric.ball_subset_ball hr_lt_δ.le hL.2)
        exact (unnormIntegrand_eq_surrogate_of_le_det hk2 β A hdet.le).symm
      let I_su := ∫ L in P, Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L
      let E_err : ℝ := (volume P).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
        Real.exp ((m : ℝ) * (gwOptimalValue β A - 1))
      have hI_su_pos : 0 < I_su := surrogate_integral_pos m k β A
      have hden_le : ∫ L in P, unnormIntegrand n k β A L ≤ I_su + E_err := by
        have hdiff := (abs_le.mp (abs_integral_unnormIntegrand_sub_surrogate_le hk2 β A)).2
        change (∫ L in P, unnormIntegrand n k β A L) - I_su ≤ E_err at hdiff
        linarith
      have hden_pos : 0 < ∫ L in P, unnormIntegrand n k β A L := by
        have h1 : E_err ≤ (1 / 2 : ℝ) * I_su := ((div_lt_iff₀ hI_su_pos).mp (hN₃ n hnN₃)).le
        have h2 := (abs_le.mp (abs_integral_unnormIntegrand_sub_surrogate_le hk2 β A)).1
        change -E_err ≤ (∫ L in P, unnormIntegrand n k β A L) - I_su at h2
        linarith
      have hnum_su_nn : 0 ≤ ∫ L in P ∩ Metric.ball LStar r_m,
          Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L :=
        setIntegral_nonneg (hP_meas.inter measurableSet_ball) fun L _ ↦
          mul_nonneg (Real.exp_pos _).le (surrogateG_nonneg β A L)
      have hI_su_plus_pos : 0 < I_su + E_err := by positivity
      have hcomb :
          (∫ L in P ∩ Metric.ball LStar r_m,
              Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L) / (I_su + E_err) ≤
            (boltzmannMeasure n k β A).real
              {X : Matrix (Fin n) (Fin k) ℝ | ‖Xᵀ * X - SStar‖ < ε_n} := by
        rw [hprob_eq]
        exact div_le_div₀ (hnum_su_nn.trans hnum_ge) hnum_ge hden_pos hden_le
      refine le_trans (le_of_eq ?_) hcomb
      have hnum_eq :
          (∫ L in P ∩ Metric.ball LStar (((n - k - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + b')),
            Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) =
          ∫ L in P ∩ Metric.ball LStar r_m,
            Real.exp ((m : ℝ) * surrogateF β A L) * surrogateG β A L := rfl
      have hden_eq :
          (∫ L in P,
            Real.exp (((n - k - 1 : ℕ) : ℝ) * surrogateF β A L) * surrogateG β A L) = I_su := rfl
      have herr_eq :
          (volume P).toReal * Real.exp (((k : ℝ) + 1) * traceBound β A) *
            Real.exp (((n - k - 1 : ℕ) : ℝ) * (gwOptimalValue β A - 1)) = E_err := rfl
      rw [hnum_eq, hden_eq, herr_eq]
      have hI_su_ne : I_su ≠ 0 := hI_su_pos.ne'
      have hadd_ne : I_su + E_err ≠ 0 := hI_su_plus_pos.ne'
      field_simp [hI_su_ne, hadd_ne]
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : NeZero n := ⟨by omega⟩
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])

private theorem tendsto_correlationMatrix_atTop_aux (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    Tendsto (fun n : ℕ ↦ correlationMatrix n k β A i j) atTop (nhds (gwMaximizer β A i j)) := by
  have hb : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hconc := tendsto_prob_gram_sub_gwMaximizer_frobenius k β A hb
  have hbound : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (1 - (boltzmannMeasure n k β A).real
        {X : Matrix (Fin n) (Fin k) ℝ |
          ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))}))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (1 - (boltzmannMeasure n k β A).real
        {X : Matrix (Fin n) (Fin k) ℝ |
          ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))}))
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hconc).const_mul 2
    simpa using h1.add h2
  let lo : ℕ → ℝ := fun n ↦ gwMaximizer β A i j -
    ((n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (1 - (boltzmannMeasure n k β A).real
      {X : Matrix (Fin n) (Fin k) ℝ |
        ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))}))
  let hi : ℕ → ℝ := fun n ↦ gwMaximizer β A i j +
    ((n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (1 - (boltzmannMeasure n k β A).real
      {X : Matrix (Fin n) (Fin k) ℝ |
        ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))}))
  have hlo : Tendsto lo atTop (nhds (gwMaximizer β A i j)) := by
    simpa [lo] using (tendsto_const_nhds (x := gwMaximizer β A i j)).sub hbound
  have hhi : Tendsto hi atTop (nhds (gwMaximizer β A i j)) := by
    simpa [hi] using (tendsto_const_nhds (x := gwMaximizer β A i j)).add hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : NeZero n := ⟨by omega⟩
    let E_n : Set (Matrix (Fin n) (Fin k) ℝ) :=
      {X : Matrix (Fin n) (Fin k) ℝ |
        ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ))}
    have hE_open : IsOpen E_n :=
      isOpen_lt (continuous_norm.comp
        ((continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const))
        continuous_const
    have hE_meas : MeasurableSet E_n := hE_open.measurableSet
    have hint_diff : Integrable
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Xᵀ * X) i j - gwMaximizer β A i j)
        (boltzmannMeasure n k β A) :=
      (integrable_comp_gram_boltzmannMeasure β A (continuous_id.matrix_elem i j)).sub
        (integrable_const _)
    have hint_rhs : Integrable
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦
          (n : ℝ) ^ (-(1 / 4 : ℝ)) + E_nᶜ.indicator (fun _ ↦ (2 : ℝ)) X)
        (boltzmannMeasure n k β A) :=
      (integrable_const _).add
        ((integrable_const (2 : ℝ)).indicator hE_meas.compl)
    have hae_le : ∀ᵐ X ∂boltzmannMeasure n k β A,
        |(Xᵀ * X) i j - gwMaximizer β A i j| ≤
          (n : ℝ) ^ (-(1 / 4 : ℝ)) + E_nᶜ.indicator (fun _ ↦ (2 : ℝ)) X := by
      filter_upwards [ae_transpose_mul_self_diag_boltzmannMeasure (n := n) (k := k) β A] with X hX
      by_cases hXE : X ∈ E_n
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hXE), add_zero]
        have hnorm : |(Xᵀ * X) i j - gwMaximizer β A i j| ≤ ‖Xᵀ * X - gwMaximizer β A‖ := by
          simpa [Real.norm_eq_abs] using
            Matrix.norm_apply_le_frobenius_norm (Xᵀ * X - gwMaximizer β A) i j
        have hlt : ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have heq : -(1 / 2 : ℝ) + (1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
          change ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 4 : ℝ)) at hXE
          rwa [heq] at hXE
        exact hnorm.trans hlt.le
      · rw [Set.indicator_of_mem hXE]
        have hmem_X : Xᵀ * X ∈ Matrix.elliptope k := by
          refine Matrix.mem_elliptope_iff.mpr ⟨?_, Matrix.isStandardized_iff.mpr hX⟩
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Matrix.posSemidef_conjTranspose_mul_self X
        have h1 : |(Xᵀ * X) i j| ≤ 1 := Matrix.abs_apply_le_one_of_mem_elliptope hmem_X i j
        have h2 : |gwMaximizer β A i j| ≤ 1 :=
          Matrix.abs_apply_le_one_of_mem_elliptope (gwMaximizer_mem_elliptope β A) i j
        have h3 : |(Xᵀ * X) i j - gwMaximizer β A i j| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_nonneg (Nat.cast_nonneg n) _
        linarith
    have hint_ij : Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Xᵀ * X) i j)
        (boltzmannMeasure n k β A) :=
      integrable_comp_gram_boltzmannMeasure (φ := fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i j)
        β A (continuous_id.matrix_elem i j)
    have hdiff_eq : correlationMatrix n k β A i j - gwMaximizer β A i j =
        ∫ X, ((Xᵀ * X) i j - gwMaximizer β A i j) ∂boltzmannMeasure n k β A := by
      rw [correlationMatrix_apply, integral_sub hint_ij (integrable_const _)]
      simp
    have h_abs : |correlationMatrix n k β A i j - gwMaximizer β A i j| ≤
        (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (1 - (boltzmannMeasure n k β A).real E_n) := by
      calc
        |correlationMatrix n k β A i j - gwMaximizer β A i j|
          ≤ ∫ X, |(Xᵀ * X) i j - gwMaximizer β A i j| ∂boltzmannMeasure n k β A := by
            rw [hdiff_eq]
            exact abs_integral_le_integral_abs
        _ ≤ ∫ X, ((n : ℝ) ^ (-(1 / 4 : ℝ)) + E_nᶜ.indicator (fun _ ↦ (2 : ℝ)) X)
              ∂boltzmannMeasure n k β A :=
            integral_mono_ae hint_diff.abs hint_rhs hae_le
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (boltzmannMeasure n k β A).real E_nᶜ := by
            rw [integral_add (integrable_const _)
                  ((integrable_const (2 : ℝ)).indicator hE_meas.compl),
              integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
              integral_indicator hE_meas.compl, MeasureTheory.setIntegral_const, smul_eq_mul,
              mul_comm]
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * (1 - (boltzmannMeasure n k β A).real E_n) := by
            rw [measureReal_compl hE_meas, Measure.real_def, measure_univ, ENNReal.toReal_one]
    have habs_le := abs_le.mp h_abs
    dsimp only [E_n] at habs_le
    dsimp only [lo, hi]
    linarith [habs_le.1, habs_le.2]

end FrobeniusNorms

/-- **Theorem 3 (Convergence of correlation matrix)**: the correlation matrix
`correlationMatrix n k β A` converges entrywise (and in the product topology on `k × k` matrices)
to the unique regularized SDP maximizer `gwMaximizer β A` as `n → ∞`. -/
theorem tendsto_correlationMatrix_atTop (k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Tendsto (fun n : ℕ ↦ correlationMatrix n k β A) atTop (nhds (gwMaximizer β A)) := by
  change Tendsto (fun (n : ℕ) (i j : Fin k) ↦ correlationMatrix n k β A i j)
    atTop (nhds fun i j ↦ gwMaximizer β A i j)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact tendsto_correlationMatrix_atTop_aux k β A i j

section MainStatements

open scoped Matrix.Norms.Frobenius

/-- **Theorem 3 (`thm: characterization of correlation function`)**: combined statement covering
Frobenius-norm concentration of `Xᵀ * X` around `gwMaximizer β A`, convergence of
`correlationMatrix n k β A` to `gwMaximizer β A`, and the zero-temperature limit
`tr(A * gwMaximizer β A) → gwMaxCutValue A`. -/
theorem characterization_of_correlation_function (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (∀ b ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n : ℕ ↦ (boltzmannMeasure n k β A).real
        {X : Matrix (Fin n) (Fin k) ℝ |
          ‖Xᵀ * X - gwMaximizer β A‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + b)})
        atTop (nhds 1)) ∧
    Tendsto (fun n : ℕ ↦ correlationMatrix n k β A) atTop (nhds (gwMaximizer β A)) ∧
    Tendsto (fun β' : ℝ ↦ (A * gwMaximizer β' A).trace) atTop (nhds (gwMaxCutValue A)) :=
  ⟨fun _ hb ↦ tendsto_prob_gram_sub_gwMaximizer_frobenius k β A hb,
   tendsto_correlationMatrix_atTop k β A,
   tendsto_trace_mul_gwMaximizer_atTop A⟩

/-! ### Theorem 1: Characterization of the Spherical Model via Gram-Schmidt QR -/

/-- **Theorem 1 (part (i))**: in the over-parameterized regime `k + 1 ≤ n`, the Gram-Schmidt factors
`gramSchmidtQ` and `gramSchmidtR` are statistically independent under `boltzmannMeasure n k β A`. -/
theorem indepFun_gramSchmidt_boltzmannMeasure {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    ProbabilityTheory.IndepFun gramSchmidtQ gramSchmidtR (boltzmannMeasure n k β A) := by
  have hn : NeZero n := ⟨by omega⟩
  exact indepFun_gramSchmidt_of_orthogonal_invariant (Nat.le_of_succ_le hk)
    (boltzmannMeasure n k β A) (map_orthogonal_mul_boltzmannMeasure n k β A)
    (ae_transpose_mul_self_posDef_boltzmannMeasure hk β A)

/-- **Theorem 1 (part (ii))**: in the over-parameterized regime `k + 1 ≤ n`, the pushforward law of
`gramSchmidtQ` under `boltzmannMeasure n k β A` is `uniformStiefelMeasure n k`. -/
theorem map_gramSchmidtQ_boltzmannMeasure {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (boltzmannMeasure n k β A).map gramSchmidtQ = uniformStiefelMeasure n k := by
  have hn : NeZero n := ⟨by omega⟩
  exact map_gramSchmidtQ_of_orthogonal_invariant (Nat.le_of_succ_le hk)
    (boltzmannMeasure n k β A) (map_orthogonal_mul_boltzmannMeasure n k β A)
    (ae_transpose_mul_self_posDef_boltzmannMeasure hk β A)

/-- **Theorem 1 (part (iii), `\label{eqn: main for R}`)**: for any `b ∈ (0, 1/2)`, the probability
under `boltzmannMeasure n k β A` that `‖gramSchmidtR X - rightCholesky (gwMaximizer β A)‖_F <
n^{-1/2 + b}` tends to `1` as `n → ∞`. -/
theorem tendsto_prob_gramSchmidtR_sub_rightCholesky_frobenius (k : ℕ) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (boltzmannMeasure n k β A).real
      {X : Matrix (Fin n) (Fin k) ℝ |
        ‖gramSchmidtR X - rightCholesky (gwMaximizer β A)‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + b)})
      atTop (nhds 1) := by
  let SStar := gwMaximizer β A
  let RStar := rightCholesky SStar
  obtain ⟨C, hC_pos, δ, hδ_pos, hlip⟩ := rightCholesky_local_lipschitz (gwMaximizer_posDef β A)
  let b' : ℝ := b / 2
  have hb' : b' ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by dsimp [b']; linarith [hb.1], by dsimp [b']; linarith [hb.2]⟩
  have hconc := tendsto_prob_gram_sub_gwMaximizer_frobenius k β A hb'
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ) + b')) atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith [hb'.2] : 0 < (1 / 2 : ℝ) - b')).comp
      tendsto_natCast_atTop_atTop
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hr_tendsto.eventually (gt_mem_nhds hδ_pos))
  have hpow_b : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (b / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hb.1] : 0 < b / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hpow_b.eventually_gt_atTop C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn0 : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub :
        {X : Matrix (Fin n) (Fin k) ℝ |
          ‖Xᵀ * X - SStar‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + b')} ⊆
        {X : Matrix (Fin n) (Fin k) ℝ |
          ‖gramSchmidtR X - RStar‖ < (n : ℝ) ^ (-(1 / 2 : ℝ) + b)} := by
      intro X hX
      rw [Set.mem_ofPred_eq] at hX ⊢
      have hsymm : (Xᵀ * X).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hlt_δ : ‖Xᵀ * X - SStar‖ < δ := hX.trans (hN₁ n hnN₁)
      have hbound := (hlip (Xᵀ * X) hsymm hlt_δ).2
      have hmul_pow : (n : ℝ) ^ (b / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') =
          (n : ℝ) ^ (-(1 / 2 : ℝ) + b) := by
        dsimp [b']
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      rw [gramSchmidtR_def]
      calc
        ‖rightCholesky (Xᵀ * X) - RStar‖ ≤ C * ‖Xᵀ * X - SStar‖ := hbound
        _ < C * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') := mul_lt_mul_of_pos_left hX hC_pos
        _ < (n : ℝ) ^ (b / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ) + b') :=
            mul_lt_mul_of_pos_right (hN₂ n hnN₂) (Real.rpow_pos_of_pos hn_pos _)
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + b) := hmul_pow
    exact measureReal_mono hsub
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real_def])

/-- **Theorem 1 (part (iv))**: `R⋆ = rightCholesky (gwMaximizer β A)` is the unique upper-triangular
factor in `upperTriangularPosDiagSet k` satisfying `(R⋆)ᵀ * R⋆ = gwMaximizer β A`. -/
theorem rightCholesky_gwMaximizer_spec (k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    rightCholesky (gwMaximizer β A) ∈ upperTriangularPosDiagSet k ∧
      (rightCholesky (gwMaximizer β A))ᵀ * rightCholesky (gwMaximizer β A) = gwMaximizer β A ∧
      ∀ R ∈ upperTriangularPosDiagSet k, Rᵀ * R = gwMaximizer β A →
        R = rightCholesky (gwMaximizer β A) :=
  ⟨rightCholesky_mem_upperTriangularPosDiagSet (gwMaximizer_posDef β A),
   transpose_rightCholesky_mul_rightCholesky (gwMaximizer_posDef β A),
   fun _ hR hRR ↦ rightCholesky_unique (gwMaximizer_posDef β A) hR hRR⟩

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Joint non-vacuity and non-degeneracy check at `n = 3`, `k = 2`, `β = 1`, and symmetric nonzero
interaction matrix `A = [[0, 1], [1, 0]]`, verifying all standing assumptions and showing that
`gwMaximizer 1 A ≠ 1`. -/
theorem exists_nondegenerate_model_witness :
    let n : ℕ := 3
    let k : ℕ := 2
    let β : ℝ := 1
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j : Fin k ↦ if i = j then 0 else 1
    A.IsSymm ∧ A ≠ 0 ∧ k + 1 ≤ n ∧
      IsProbabilityMeasure (boltzmannMeasure n k β A) ∧
      gwMaximizer β A ∈ Matrix.elliptope k ∧
      (gwMaximizer β A).PosDef ∧
      gwMaximizer β A ≠ (1 : Matrix (Fin k) (Fin k) ℝ) ∧
      ProbabilityTheory.IndepFun gramSchmidtQ gramSchmidtR (boltzmannMeasure n k β A) ∧
      (boltzmannMeasure n k β A).map gramSchmidtQ = uniformStiefelMeasure n k ∧
      rightCholesky (gwMaximizer β A) ∈ upperTriangularPosDiagSet k ∧
      (rightCholesky (gwMaximizer β A))ᵀ * rightCholesky (gwMaximizer β A) =
        gwMaximizer β A := by
  intro n k β A
  have hSymm : A.IsSymm := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  have hAne0 : A ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 (0 : Fin 2)) (1 : Fin 2)
    simp [A] at h01
  have hk1 : k + 1 ≤ n := by decide
  have hProb : IsProbabilityMeasure (boltzmannMeasure n k β A) := inferInstance
  have hMem : gwMaximizer β A ∈ Matrix.elliptope k := gwMaximizer_mem_elliptope β A
  have hPD : (gwMaximizer β A).PosDef := gwMaximizer_posDef β A
  have hNeOne : gwMaximizer β A ≠ (1 : Matrix (Fin k) (Fin k) ℝ) := by
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else (1 / 2 : ℝ)
    have hS₀_symm : S₀.IsSymm := by
      ext i j
      simp only [S₀, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h1 h2 <;> simp_all [eq_comm]
    have hS₀_pd : S₀.PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨Matrix.isHermitian_iff_isSymm.mpr hS₀_symm, fun x hx ↦ ?_⟩
      have hquad : star x ⬝ᵥ S₀ *ᵥ x =
          (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * (x 1) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₀, Matrix.of_apply]
        norm_num; ring
      rw [hquad]
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := fun h0' ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0', h1])
        simp [h1, sq_pos_of_ne_zero h0]
      · linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (sq_pos_of_ne_zero h1),
          sq_nonneg (x 0 + x 1 / 2)]
    have hS₀_mem : S₀ ∈ Matrix.elliptope k :=
      Matrix.mem_elliptope_iff.mpr ⟨hS₀_pd.posSemidef, Matrix.isStandardized_iff.mpr fun i ↦ by
        fin_cases i <;> simp [S₀]⟩
    have hS₀_det : S₀.det = 3 / 4 := by simp [S₀, Matrix.det_fin_two]; norm_num
    have hS₀_tr : (A * S₀).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, S₀, Matrix.of_apply]
      dsimp only [k]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    have h1_obj : gwRegularizedObj β A (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
      dsimp only [k]
      simp only [gwRegularizedObj_def, Matrix.mul_one, Matrix.det_one, Real.log_one, mul_zero,
        add_zero, Matrix.trace, Matrix.diag, Fin.sum_univ_two, A, Matrix.of_apply]
      norm_num
    have hexp1 : Real.exp (-1 : ℝ) < 3 / 4 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_lt_one_div_of_lt two_pos h2
      linarith
    have hlog34 : (-1 : ℝ) < Real.log (3 / 4 : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos (-1)) hexp1
      rwa [Real.log_exp] at h
    have hS₀_gt : 0 < gwRegularizedObj β A S₀ := by
      rw [gwRegularizedObj_def, hS₀_tr, hS₀_det]; dsimp [β]; linarith
    intro heq
    have hle : gwRegularizedObj β A S₀ ≤ gwRegularizedObj β A (gwMaximizer β A) := by
      by_cases hEq' : S₀ = gwMaximizer β A
      · simp [hEq']
      · exact (gwRegularizedObj_lt_gwRegularizedObj_gwMaximizer β A hS₀_mem hS₀_pd hEq').le
    rw [heq, h1_obj] at hle
    linarith
  have hIndep := indepFun_gramSchmidt_boltzmannMeasure hk1 β A
  have hMap := map_gramSchmidtQ_boltzmannMeasure hk1 β A
  have hChol := rightCholesky_gwMaximizer_spec k β A
  exact ⟨hSymm, hAne0, hk1, hProb, hMem, hPD, hNeOne, hIndep, hMap, hChol.1, hChol.2.1⟩

end MainStatements

end Papers.arxiv_2506_02220

end
