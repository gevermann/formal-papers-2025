module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Rishindra Melanathuru,
   "Decoherence from universal tomographic measurements", arXiv:2511.07369 (v1),
   https://arxiv.org/abs/2511.07369v1, DOI: https://doi.org/10.1103/19m2-bq8x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_07369.DiscreteTomography

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous-Time Isotropic Lindblad Unravelling (`arXiv:2511.07369v1`)

This module establishes the continuous-time Lindblad dynamics of Brody and Melanathuru
(`arXiv:2511.07369v1`, lines 316–396):

1. **Isotropic $\mathfrak{su}(N)$ Lindblad generator reduction (`eq:17`, `eq:18`)**: using the
   $\mathfrak{su}(N)$ completeness and Casimir identities, $\mathcal{L}(\hat{X}) = 2\gamma
   \bigl(\mathrm{tr}(\hat{X})\mathds{1} - N\hat{X}\bigr)$, which reduces on unit-trace operators
   to $2\gamma(\mathds{1} - N\hat{X})$.
2. **State-trajectory ODE solution, uniqueness, and discrete interpolation (`eq:23`)**: the
   trajectory $\hat{\rho}(t) = \frac{1}{N}\mathds{1} + e^{-2\gamma N t}\bigl(\hat{\rho}(0) -
   \frac{1}{N}\mathds{1}\bigr)$ is the unique differentiable solution to
   $\frac{\mathrm{d}\hat{\rho}}{\mathrm{d}t} = \mathcal{L}(\hat{\rho})$ with unit initial trace,
   preserves density matrices for $t \ge 0$, contracts all Bloch coordinates at rate $2\gamma N$,
   converges to $\frac{1}{N}\mathds{1}$ as $t \to \infty$, and interpolates the discrete iterates
   $\hat{\rho}^{(k)}$ at $t_k = \frac{\ln(N + 1)}{2\gamma N}k$.
3. **Quasiprobability Lindblad dynamics (`eq:27`)**: Hilbert–Schmidt self-adjointness of
   $\mathcal{L}$, action $\mathcal{L}(\hat{w}^{(\sigma)}) = 2\gamma(\mathds{1} -
   N\hat{w}^{(\sigma)})$, scalar ODE $\dot{W}_t^{(\sigma)}(\psi) = 2\gamma(1 -
   N W_t^{(\sigma)}(\psi))$, explicit solution $W_t^{(\sigma)}(\psi) = \frac{1}{N} +
   (W_0^{(\sigma)}(\psi) - \frac{1}{N})e^{-2\gamma N t}$, and convergence to $\frac{1}{N}$.

## Source correspondence

Corresponds to `Tomography_5_Nov.tex` (`arXiv:2511.07369v1`):
* Lines 321–340: `lindbladGenerator_eq`,
  `lindbladGenerator_of_trace_eq_one`, `trace_lindbladGenerator`.
* Lines 341–358: `hasDerivAt_lindbladEvolution`,
  `eq_lindbladEvolution_of_hasDerivAt`, `IsDensityMatrix.lindbladEvolution`,
  `blochCoord_lindbladEvolution`, `tendsto_lindbladEvolution`,
  `lindbladEvolution_interpolationTime`.
* Lines 359–396: `trace_lindbladGenerator_mul`, `lindbladGenerator_swKernel`,
  `hasDerivAt_swTimeEvolution`, `swTimeEvolution_eq`, `tendsto_swTimeEvolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07369

open Filter MeasureTheory TauCeti Topology
open scoped Matrix Matrix.Norms.L2Operator MeasureTheory TauCeti.ComplexProjectiveSpace

/-! ### 1. Reduction and Self-Adjointness of the Isotropic $\mathfrak{su}(N)$ Lindblad Generator -/

/-- **General reduction of the isotropic $\mathfrak{su}(N)$ Lindblad generator** (`eq:17`): for any
matrix `X`, $\mathcal{L}(\hat{X}) = 2\gamma\bigl(\mathrm{tr}(\hat{X})\mathds{1} - N\hat{X}\bigr)$
with $N = n + 1$. -/
theorem lindbladGenerator_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    lindbladGenerator γ T X =
      (2 * γ) • (X.trace • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - (n + 1 : ℝ) • X) := by
  rw [lindbladGenerator_def, Finset.sum_sub_distrib]
  have h1 := Matrix.sum_mul_mul_eq_of_isSUNGeneratorFamily hT X
  have hcas := Matrix.sum_sq_eq_of_isSUNGeneratorFamily hT
  simp only [Fintype.card_fin] at h1 hcas
  have h2 : ∑ i : ι, (2⁻¹ : ℝ) • (T i ^ 2 * X + X * T i ^ 2) =
      (2⁻¹ : ℝ) • ((∑ i : ι, T i ^ 2) * X + X * (∑ i : ι, T i ^ 2)) := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Matrix.sum_mul, Matrix.mul_sum]
  rw [h1, h2, hcas]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

/-- **Reduced Lindblad equation form on unit-trace operators** (`eq:18`): when `X.trace = 1`,
$\mathcal{L}(\hat{X}) = 2\gamma(\mathds{1} - N\hat{X})$. -/
theorem lindbladGenerator_of_trace_eq_one {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : X.trace = 1) :
    lindbladGenerator γ T X =
      (2 * γ) • ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - (n + 1 : ℝ) • X) := by
  rw [lindbladGenerator_eq hT, htr, one_smul]

/-- Expresses `lindbladGenerator` on unit-trace operators as uniform relaxation toward
`maximallyMixedState n`:
$\mathcal{L}(\hat{X}) = -2\gamma N\bigl(\hat{X} - \frac{1}{N}\mathds{1}\bigr)$. -/
theorem lindbladGenerator_eq_neg_sub_maximallyMixedState {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : X.trace = 1) :
    lindbladGenerator γ T X =
      (-2 * γ * (n + 1 : ℝ)) • (X - maximallyMixedState n) := by
  rw [lindbladGenerator_of_trace_eq_one hT γ htr, maximallyMixedState_def]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp [hn1]
  ring

/-- Every Lindblad generator output `lindbladGenerator γ T X` is traceless. -/
@[simp]
theorem trace_lindbladGenerator {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ)
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (lindbladGenerator γ T X).trace = 0 := by
  rw [lindbladGenerator_def, Matrix.trace_smul, Matrix.trace_sum]
  have hzero : ∀ i : ι,
      (T i * X * T i - (2⁻¹ : ℝ) • (T i ^ 2 * X + X * T i ^ 2)).trace = 0 := fun i ↦ by
    have h1 : (T i * X * T i).trace = (T i ^ 2 * X).trace := by
      rw [Matrix.trace_mul_comm (T i * X) (T i), ← Matrix.mul_assoc, sq]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, h1,
      Matrix.trace_mul_comm X (T i ^ 2), Complex.real_smul]
    push_cast
    ring
  rw [Finset.sum_eq_zero fun i _ ↦ hzero i, smul_zero]

/-- **Hilbert–Schmidt trace self-adjointness of `lindbladGenerator`**: for all matrices `X` and `Y`,
$\mathrm{tr}\bigl(\mathcal{L}(\hat{X})\,\hat{Y}\bigr) =
\mathrm{tr}\bigl(\hat{X}\,\mathcal{L}(\hat{Y})\bigr)$. -/
theorem trace_lindbladGenerator_mul {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ)
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (lindbladGenerator γ T X * Y).trace = (X * lindbladGenerator γ T Y).trace := by
  rw [lindbladGenerator_def, lindbladGenerator_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  have h1 : (T i * X * T i * Y).trace = (X * (T i * Y * T i)).trace := by
    calc (T i * X * T i * Y).trace = ((T i * X) * (T i * Y)).trace := by simp [Matrix.mul_assoc]
      _ = ((T i * Y) * (T i * X)).trace := Matrix.trace_mul_comm _ _
      _ = ((T i * Y * T i) * X).trace := by simp [Matrix.mul_assoc]
      _ = (X * (T i * Y * T i)).trace := Matrix.trace_mul_comm _ _
  have h2 : (T i ^ 2 * X * Y).trace = (X * (Y * T i ^ 2)).trace := by
    calc (T i ^ 2 * X * Y).trace = (T i ^ 2 * (X * Y)).trace := by simp [Matrix.mul_assoc]
      _ = ((X * Y) * T i ^ 2).trace := Matrix.trace_mul_comm _ _
      _ = (X * (Y * T i ^ 2)).trace := by simp [Matrix.mul_assoc]
  have h3 : (X * T i ^ 2 * Y).trace = (X * (T i ^ 2 * Y)).trace := by
    simp [Matrix.mul_assoc]
  rw [h1, h2, h3, add_comm (X * (Y * T i ^ 2)).trace]

/-! ### 2. Continuous-Time Trajectory, Uniqueness, and Discrete Interpolation -/

/-- `lindbladEvolution` preserves unit trace at all times `t : ℝ`. -/
theorem trace_lindbladEvolution {n : ℕ} (γ : ℝ)
    {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ₀.trace = 1) (t : ℝ) :
    (lindbladEvolution n γ ρ₀ t).trace = 1 := by
  rw [lindbladEvolution_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    trace_maximallyMixedState, htr, sub_self, smul_zero, add_zero]

private lemma hasDerivAt_exp_rate (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
  rw [mul_one] at hlin
  have hcomp := (Real.hasDerivAt_exp (c * t)).comp t hlin
  rw [mul_comm] at hcomp
  exact hcomp

/-- **Lindblad ODE solution** (`eq:23`): when `ρ₀.trace = 1`, the curve
`t ↦ lindbladEvolution n γ ρ₀ t` satisfies
$\frac{\mathrm{d}\hat{\rho}}{\mathrm{d}t} = \mathcal{L}(\hat{\rho}(t))$ for all `t : ℝ`. -/
theorem hasDerivAt_lindbladEvolution {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ₀.trace = 1) (t : ℝ) :
    HasDerivAt (lindbladEvolution n γ ρ₀)
      (lindbladGenerator γ T (lindbladEvolution n γ ρ₀ t)) t := by
  have htr_t := trace_lindbladEvolution γ htr t
  rw [lindbladGenerator_eq_neg_sub_maximallyMixedState hT γ htr_t]
  have hsub : lindbladEvolution n γ ρ₀ t - maximallyMixedState n =
      Real.exp (-2 * γ * (n + 1 : ℝ) * t) • (ρ₀ - maximallyMixedState n) := by
    rw [lindbladEvolution_def]
    abel
  rw [hsub, smul_smul]
  have hfun : lindbladEvolution n γ ρ₀ =
      fun s ↦ maximallyMixedState n +
        Real.exp (-2 * γ * (n + 1 : ℝ) * s) • (ρ₀ - maximallyMixedState n) :=
    funext (lindbladEvolution_def n γ ρ₀)
  rw [hfun]
  have hexp := hasDerivAt_exp_rate (-2 * γ * (n + 1 : ℝ)) t
  have hsmul := hexp.smul_const (ρ₀ - maximallyMixedState n)
  have hconst := (hasDerivAt_const t (maximallyMixedState n)).add hsmul
  rw [zero_add] at hconst
  exact hconst

private def matrixTraceRealCLM (m : Type*) [Fintype m] : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }

/-- **Uniqueness of the Lindblad ODE trajectory**: any curve
`ρ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` with `(ρ 0).trace = 1` satisfying
`HasDerivAt ρ (lindbladGenerator γ T (ρ t)) t` for all `t : ℝ` coincides with
`lindbladEvolution n γ (ρ 0)`. -/
theorem eq_lindbladEvolution_of_hasDerivAt {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) {ρ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr0 : (ρ 0).trace = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt ρ (lindbladGenerator γ T (ρ t)) t) (t : ℝ) :
    ρ t = lindbladEvolution n γ (ρ 0) t := by
  have htr_all : ∀ s : ℝ, (ρ s).trace = 1 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ (ρ u).trace) 0 s := fun s ↦ by
      have hc := (matrixTraceRealCLM (Fin (n + 1))).hasFDerivAt.comp_hasDerivAt s (hderiv s)
      have hval : matrixTraceRealCLM (Fin (n + 1)) (lindbladGenerator γ T (ρ s)) = 0 :=
        trace_lindbladGenerator γ T (ρ s)
      rw [hval] at hc
      exact hc
    intro s
    have hdiff : Differentiable ℝ (fun u ↦ (ρ u).trace) := fun u ↦ (hd u).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdiff (fun u ↦ (hd u).deriv) s 0
    exact hconst.trans htr0
  let c : ℝ := 2 * γ * (n + 1 : ℝ)
  let G : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun s ↦ Real.exp (c * s) • (ρ s - maximallyMixedState n)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := fun s ↦ by
    have hexp := hasDerivAt_exp_rate c s
    have hsub : HasDerivAt (fun u ↦ ρ u - maximallyMixedState n)
        ((-c) • (ρ s - maximallyMixedState n)) s := by
      have h1 := (hderiv s).sub (hasDerivAt_const s (maximallyMixedState n))
      rw [sub_zero, lindbladGenerator_eq_neg_sub_maximallyMixedState hT γ (htr_all s)] at h1
      have hc_eq : -2 * γ * (n + 1 : ℝ) = -c := by dsimp [c]; ring
      rw [hc_eq] at h1
      exact h1
    have hprod := hexp.smul hsub
    have hcancel : Real.exp (c * s) • (-c) • (ρ s - maximallyMixedState n) +
        (c * Real.exp (c * s)) • (ρ s - maximallyMixedState n) = 0 := by
      rw [smul_smul, ← add_smul]
      have h0 : Real.exp (c * s) * -c + c * Real.exp (c * s) = 0 := by ring
      rw [h0, zero_smul]
    rw [hcancel] at hprod
    exact hprod
  have hG_diff : Differentiable ℝ G := fun s ↦ (hG_deriv s).differentiableAt
  have hG_eq : G t = G 0 := is_const_of_deriv_eq_zero hG_diff (fun s ↦ (hG_deriv s).deriv) t 0
  have hG0 : G 0 = ρ 0 - maximallyMixedState n := by simp [G]
  rw [hG0] at hG_eq
  have hscale := congrArg (fun M ↦ Real.exp (-c * t) • M) hG_eq
  dsimp only [G] at hscale
  rw [smul_smul, ← Real.exp_add] at hscale
  have h0 : -c * t + c * t = 0 := by ring
  rw [h0, Real.exp_zero, one_smul] at hscale
  rw [lindbladEvolution_def, show -2 * γ * (n + 1 : ℝ) * t = -c * t by ring, ← hscale]
  abel

/-- For `0 ≤ γ`, `0 ≤ t`, and an initial density matrix `ρ₀`, `lindbladEvolution n γ ρ₀ t` is a
valid density matrix. -/
theorem IsDensityMatrix.lindbladEvolution {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {t : ℝ} (ht : 0 ≤ t) :
    (Papers.arxiv_2511_07369.lindbladEvolution n γ ρ₀ t).IsDensityMatrix := by
  let a : ℝ := Real.exp (-2 * γ * (n + 1 : ℝ) * t)
  have ha_nonneg : 0 ≤ a := Real.exp_nonneg _
  have ha_le_one : a ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ 2 * γ * (n + 1 : ℝ) * t := by positivity
    linarith
  have hconv : Papers.arxiv_2511_07369.lindbladEvolution n γ ρ₀ t =
      (1 - a) • maximallyMixedState n + a • ρ₀ := by
    rw [lindbladEvolution_def, sub_smul, one_smul, smul_sub]
    dsimp only [a]
    abel
  rw [hconv]
  exact Matrix.convex_setOf_isDensityMatrix (isDensityMatrix_maximallyMixedState n) hρ₀
    (sub_nonneg.mpr ha_le_one) ha_nonneg (by ring)

/-- Uniform exponential decay of all Bloch coordinates at rate $2\gamma N$:
$r_a(\hat{\rho}(t)) = e^{-2\gamma N t}\,r_a(\hat{\rho}(0))$. -/
theorem blochCoord_lindbladEvolution {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ : ℝ) (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) (a : ι) :
    blochCoord T (lindbladEvolution n γ ρ₀ t) a =
      Real.exp (-2 * γ * (n + 1 : ℝ) * t) * blochCoord T ρ₀ a := by
  rw [blochCoord_apply, lindbladEvolution_def, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub]
  have hm : (maximallyMixedState n * T a).trace = 0 := by
    simp [maximallyMixedState_def, hT.trace_eq_zero a]
  rw [hm, zero_add, sub_zero, Complex.real_smul, Complex.re_ofReal_mul, ← blochCoord_apply]

/-- Long-time convergence of the Lindblad trajectory: for `0 < γ`,
$\hat{\rho}(t) \to \frac{1}{N}\mathds{1}$ as $t \to \infty$. -/
theorem tendsto_lindbladEvolution {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Tendsto (lindbladEvolution n γ ρ₀) atTop (nhds (maximallyMixedState n)) := by
  have hrate : 0 < 2 * γ * (n + 1 : ℝ) := by positivity
  have h1 : Tendsto (fun t : ℝ ↦ -2 * γ * (n + 1 : ℝ) * t) atTop atBot := by
    have h := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
    convert h using 1
    ext t
    dsimp only [id]
    ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * (n + 1 : ℝ) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  have hfun : lindbladEvolution n γ ρ₀ =
      fun t ↦ maximallyMixedState n +
        Real.exp (-2 * γ * (n + 1 : ℝ) * t) • (ρ₀ - maximallyMixedState n) :=
    funext (lindbladEvolution_def n γ ρ₀)
  rw [hfun]
  have hsmul := hexp.smul_const (ρ₀ - maximallyMixedState n)
  have hadd := (tendsto_const_nhds (x := maximallyMixedState n)).add hsmul
  rw [zero_smul, add_zero] at hadd
  exact hadd

/-- **Exact discrete-to-continuous interpolation**: for `0 < γ`, `k : ℕ`, and unit-trace `ρ₀`,
evaluating the Lindblad trajectory at $t_k = \frac{\ln(N + 1)}{2\gamma N}\,k$ yields the $k$-th
discrete tomographic iterate $\hat{\rho}^{(k)}$. -/
theorem lindbladEvolution_interpolationTime {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ₀.trace = 1) :
    lindbladEvolution n γ ρ₀ (interpolationTime n γ k) = tomographicIter n k ρ₀ := by
  rw [lindbladEvolution_def, tomographicIter_of_trace_eq_one k htr, interpolationTime_def]
  have hden : 2 * γ * (n + 1 : ℝ) ≠ 0 := by positivity
  have hexp_arg : -2 * γ * (n + 1 : ℝ) *
      (Real.log (n + 2 : ℝ) / (2 * γ * (n + 1 : ℝ)) * (k : ℝ)) =
      -(k : ℝ) * Real.log (n + 2 : ℝ) := by
    field_simp [hden]
  have hexp_val : Real.exp (-(k : ℝ) * Real.log (n + 2 : ℝ)) = (((n + 2 : ℝ) ^ k)⁻¹) := by
    have hpos : (0 : ℝ) < n + 2 := by positivity
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]
  rw [hexp_arg, hexp_val, smul_sub, sub_smul, one_smul]
  abel

/-! ### 3. Quasiprobability Lindblad Equation and Solution -/

/-- Action of `lindbladGenerator` on the Stratonovich–Weyl kernel:
$\mathcal{L}\bigl(\hat{w}^{(\sigma)}(\psi)\bigr) =
2\gamma\bigl(\mathds{1} - N\hat{w}^{(\sigma)}(\psi)\bigr)$. -/
theorem lindbladGenerator_swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    lindbladGenerator γ T (swKernel T σ ψ) =
      (2 * γ) • ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - (n + 1 : ℝ) • swKernel T σ ψ) :=
  lindbladGenerator_of_trace_eq_one hT γ (trace_swKernel hT σ ψ)

/-- **Closed-form quasiprobability evolution** (`eq:27`): for any initial operator `ρ₀`,
$W_t^{(\sigma)}(\psi) = \frac{1}{N} +
\bigl(W_0^{(\sigma)}(\psi) - \frac{1}{N}\bigr)e^{-2\gamma N t}$. -/
theorem swTimeEvolution_eq {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ σ : ℝ) {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (t : ℝ) (ψ : ComplexProjectiveSpace n) :
    swTimeEvolution T γ σ ρ₀ t ψ =
      (n + 1 : ℝ)⁻¹ +
        (swQuasiprobability T σ ρ₀ ψ - (n + 1 : ℝ)⁻¹) *
          Real.exp (-2 * γ * (n + 1 : ℝ) * t) := by
  rw [swTimeEvolution_def, swQuasiprobability_apply, lindbladEvolution_def, Matrix.add_mul,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub]
  have hm : (maximallyMixedState n * swKernel T σ ψ).trace = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [maximallyMixedState_def, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      trace_swKernel hT σ ψ, Complex.real_smul, mul_one]
  rw [hm, Complex.real_smul, RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, ← RCLike.re_eq_complex_re,
    ← swQuasiprobability_apply, mul_comm]

/-- **Quasiprobability Lindblad differential equation**: via generator self-adjointness and
$\mathcal{L}(\hat{w}^{(\sigma)}) = 2\gamma(\mathds{1} - N\hat{w}^{(\sigma)})$, for unit-trace `ρ₀`
the distribution $W_t^{(\sigma)}(\psi)$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} W_t^{(\sigma)}(\psi) =
2\gamma\bigl(1 - N W_t^{(\sigma)}(\psi)\bigr)$. -/
theorem hasDerivAt_swTimeEvolution {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ σ : ℝ) {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : ρ₀.trace = 1)
    (t : ℝ) (ψ : ComplexProjectiveSpace n) :
    HasDerivAt (fun s ↦ swTimeEvolution T γ σ ρ₀ s ψ)
      (2 * γ * (1 - (n + 1 : ℝ) * swTimeEvolution T γ σ ρ₀ t ψ)) t := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((matrixTraceRealCLM (Fin (n + 1))).comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M * swKernel T σ ψ
          map_add' := fun M N ↦ Matrix.add_mul M N _
          map_smul' := fun r M ↦ by
            ext i j
            simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }))
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lindbladEvolution hT γ htr t)
  have hrhs : L (lindbladGenerator γ T (lindbladEvolution n γ ρ₀ t)) =
      2 * γ * (1 - (n + 1 : ℝ) * swTimeEvolution T γ σ ρ₀ t ψ) := by
    change (lindbladGenerator γ T (lindbladEvolution n γ ρ₀ t) * swKernel T σ ψ).trace.re = _
    rw [trace_lindbladGenerator_mul, lindbladGenerator_swKernel hT γ σ ψ, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sub,
      trace_lindbladEvolution γ htr t, Matrix.trace_smul, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, ← swQuasiprobability_apply, ← swTimeEvolution_def]
  rw [hrhs] at hcomp
  conv =>
    enter [1, s]
    rw [swTimeEvolution_def, swQuasiprobability_apply, RCLike.re_eq_complex_re]
  exact hcomp

/-- Long-time convergence of $W_t^{(\sigma)}(\psi)$ to the uniform value $\frac{1}{N}$: for
`0 < γ`, $W_t^{(\sigma)}(\psi) \to \frac{1}{N}$ as $t \to \infty$. -/
theorem tendsto_swTimeEvolution {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ψ : ComplexProjectiveSpace n) :
    Tendsto (fun t : ℝ ↦ swTimeEvolution T γ σ ρ₀ t ψ) atTop (nhds ((n + 1 : ℝ)⁻¹)) := by
  have hfun : (fun t : ℝ ↦ swTimeEvolution T γ σ ρ₀ t ψ) =
      fun t : ℝ ↦ (n + 1 : ℝ)⁻¹ +
        (swQuasiprobability T σ ρ₀ ψ - (n + 1 : ℝ)⁻¹) *
          Real.exp (-2 * γ * (n + 1 : ℝ) * t) :=
    funext fun t ↦ swTimeEvolution_eq hT γ σ t ψ
  rw [hfun]
  have hrate : 0 < 2 * γ * (n + 1 : ℝ) := by positivity
  have h1 : Tendsto (fun t : ℝ ↦ -2 * γ * (n + 1 : ℝ) * t) atTop atBot := by
    have h := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id
    convert h using 1
    ext t
    dsimp only [id]
    ring
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * (n + 1 : ℝ) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h1
  have hmul := hexp.const_mul (swQuasiprobability T σ ρ₀ ψ - (n + 1 : ℝ)⁻¹)
  have hadd := (tendsto_const_nhds (x := (n + 1 : ℝ)⁻¹)).add hmul
  rw [mul_zero, add_zero] at hadd
  exact hadd

end Papers.arxiv_2511_07369
