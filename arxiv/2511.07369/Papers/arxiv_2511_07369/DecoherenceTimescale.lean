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

public import Papers.arxiv_2511_07369.LindbladDynamics

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Decoherence Timescale, Extremal Negativity, and Effective Order Shift (`arXiv:2511.07369v1`)

This module establishes the classicality timescale, extremal quasiprobability negativity, large-$N$
scaling, and effective-order representation of Brody and Melanathuru
(`arXiv:2511.07369v1`, lines 398–505):

1. **Husimi Bloch expansion (`eq:30`) and sharp state-space minimum (`eq:32`)**: Bloch formula for
   $Q(\psi)$, universal lower bound $W_0^{(\sigma)}(\psi) \ge W_{\min}^{(\sigma)} =
   \frac{1 - (N + 1)^{(\sigma + 1)/2}}{N}$, sharpness on every pure state in dimension $N \ge 2$ via
   orthogonal projective rays, and sign characterization across $\sigma = -1$ (Figure 1(a)).
2. **Physical time-to-classicality $t^*(\sigma)$ (`eq:tstar`)**: universal positivity
   $W_t^{(\sigma)}(\psi) \ge 0$ for all
   $t \ge t^*(\sigma) = \frac{(\sigma + 1)\ln(N + 1)}{4N\gamma}$ and exact minimality / iff
   characterization across all quantum states for $N \ge 2$.
3. **Dimensional monotonicity and $N^{-1}\ln N$ asymptotic decay**: strict decrease of
   $t^*(\sigma)$ in Hilbert-space dimension $N = n + 1$ for $\sigma > -1$, asymptotic equivalence
   $t^*(\sigma) / (N^{-1}\ln N) \to \frac{\sigma + 1}{4\gamma}$ as $N \to \infty$, and convergence
   $t^*(\sigma) \to 0$.
4. **Effective order-parameter shift (`eq:33`) and phase boundary (Figure 1(b))**: exact identity
   $W_t^{(\sigma)}(\psi) = W_0^{(\sigma_{\mathrm{eff}}(t))}(\psi)$ with
   $\sigma_{\mathrm{eff}}(t) = \sigma - \frac{4\gamma N t}{\ln(N + 1)}$, consistency with the
   discrete shift $\sigma - 2k$ at $t_k$, and phase-boundary equivalence
   $\sigma_{\mathrm{eff}}(t) \le -1 \iff t \ge t^*(\sigma)$.

## Source correspondence

Corresponds to `Tomography_5_Nov.tex` (`arXiv:2511.07369v1`):
* Lines 419–444 & 464–466:
  `husimiQ_bloch_expansion`, `swMinValue_le_swQuasiprobability`,
  `exists_swQuasiprobability_pureState_eq_swMinValue`, `swMinValue_neg_one`,
  `swMinValue_nonneg_iff`, `swMinValue_neg_iff`.
* Lines 398–409 & 445–456: `decoherenceTimescale_nonneg`,
  `swTimeEvolution_lower_bound`, `swTimeEvolution_nonneg_of_ge_decoherenceTimescale`,
  `exists_swTimeEvolution_pureState_neg_of_lt`, `forall_swTimeEvolution_nonneg_iff`.
* Lines 48–51, 79–84, 448–453 & 502–505: `decoherenceTimescale_strictAnti`,
  `decoherenceTimescale_antitone`, `tendsto_decoherenceTimescale_div_inv_mul_log`,
  `tendsto_decoherenceTimescale_zero`.
* Lines 467–490:
  `swTimeEvolution_eq_swQuasiprobability_effectiveOrder`, `effectiveOrder_interpolationTime`,
  `effectiveOrder_decoherenceTimescale`, `effectiveOrder_le_neg_one_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07369

open Filter MeasureTheory TauCeti Topology
open scoped Matrix Matrix.Norms.L2Operator MeasureTheory TauCeti.ComplexProjectiveSpace

/-! ### 1. Husimi Bloch Expansion and Sharp State-Space Minimum (`eq:30`, `eq:32`) -/

/-- **Bloch expansion of the Husimi function** (`eq:30`): for Hermitian unit-trace `ρ`,
$Q(\psi) = \frac{1}{N} + \frac{1}{2}\sum_a r_a\,\langle\psi|\hat{\lambda}_a|\psi\rangle$. -/
theorem husimiQ_bloch_expansion {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (ψ : ComplexProjectiveSpace n) :
    husimiQ ρ ψ =
      (n + 1 : ℝ)⁻¹ + (2⁻¹ : ℝ) * ∑ a : ι, blochCoord T ρ a * husimiQ (T a) ψ := by
  have h := swQuasiprobability_bloch_expansion hT (-1) hρ htr ψ
  rw [swQuasiprobability_neg_one hT] at h
  have hexp : ((-1 : ℝ) + 1) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, mul_one] at h
  exact h

/-- **Universal state-space lower bound** (`eq:32`): for every dimension $N = n + 1$, every order
`σ : ℝ`, every density matrix `ρ`, and every pure-state ray `ψ`,
$W_0^{(\sigma)}(\psi) \ge W_{\min}^{(\sigma)} = \frac{1 - (N + 1)^{(\sigma + 1)/2}}{N}$. -/
theorem swMinValue_le_swQuasiprobability {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (σ : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsDensityMatrix)
    (ψ : ComplexProjectiveSpace n) :
    swMinValue n σ ≤ swQuasiprobability T σ ρ ψ := by
  rw [swQuasiprobability_eq_husimiQ hT σ hρ.re_trace ψ, swMinValue_def]
  have hQ : 0 ≤ husimiQ ρ ψ := husimiQ_nonneg hρ.posSemidef ψ
  have hrpow_pos : 0 < (n + 2 : ℝ) ^ ((σ + 1) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmin : (1 - (n + 2 : ℝ) ^ ((σ + 1) / 2)) / (n + 1 : ℝ) =
      (n + 1 : ℝ)⁻¹ + ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * (0 - (n + 1 : ℝ)⁻¹) := by
    field_simp [hn1]
    ring
  rw [hmin]
  nlinarith

/-- **Sharpness of $W_{\min}^{(\sigma)}$ on pure states** (`eq:32`): in every nontrivial dimension
$N = n + 1 \ge 2$ (`0 < n`), for every pure state $|\phi\rangle\langle\phi|$ there exists an
orthogonal ray `ψ` at which $Q(\psi) = 0$ and $W_0^{(\sigma)}(\psi) = W_{\min}^{(\sigma)}$. -/
theorem exists_swQuasiprobability_pureState_eq_swMinValue {n : ℕ} (hn : 0 < n) {ι : Type*}
    [Fintype ι] {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hT : Matrix.IsSUNGeneratorFamily T) (σ : ℝ) (ϕ : ComplexProjectiveSpace n) :
    ∃ ψ : ComplexProjectiveSpace n,
      husimiQ (ComplexProjectiveSpace.pureStateMatrix ϕ) ψ = 0 ∧
        swQuasiprobability T σ (ComplexProjectiveSpace.pureStateMatrix ϕ) ψ =
          swMinValue n σ := by
  obtain ⟨ψ, hψ⟩ := (ComplexProjectiveSpace.exists_isOrthogonal_iff ϕ).mpr hn
  have hρ := ComplexProjectiveSpace.isDensityMatrix_pureStateMatrix ϕ
  have hQ0 : husimiQ (ComplexProjectiveSpace.pureStateMatrix ϕ) ψ = 0 := by
    rw [husimiQ_apply]
    exact ComplexProjectiveSpace.re_trace_pureStateMatrix_mul_eq_zero_iff.mpr hψ
  refine ⟨ψ, hQ0, ?_⟩
  rw [swQuasiprobability_eq_husimiQ hT σ hρ.re_trace ψ, hQ0, swMinValue_def]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- At the Husimi order `σ = -1`, $W_{\min}^{(-1)} = 0$. -/
@[simp]
theorem swMinValue_neg_one (n : ℕ) : swMinValue n (-1) = 0 := by
  rw [swMinValue_def]
  norm_num

/-- Sign threshold of $W_{\min}^{(\sigma)}$ (Figure 1(a)): $W_{\min}^{(\sigma)} \ge 0$ if and only
if $\sigma \le -1$. -/
theorem swMinValue_nonneg_iff (n : ℕ) (σ : ℝ) :
    0 ≤ swMinValue n σ ↔ σ ≤ -1 := by
  rw [swMinValue_def, div_nonneg_iff]
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnot : ¬ ((n + 1 : ℝ) ≤ 0) := not_le.mpr hn1
  simp only [hn1.le, and_true, hnot, and_false, or_false, sub_nonneg]
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hlog : 0 < Real.log (n + 2 : ℝ) := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos hn2, Real.exp_le_one_iff, mul_nonpos_iff]
  have hlog_not : ¬ (Real.log (n + 2 : ℝ) ≤ 0) := not_le.mpr hlog
  simp only [hlog.le, true_and, hlog_not, false_and, or_false]
  constructor <;> intro h <;> linarith

/-- Negativity characterization of $W_{\min}^{(\sigma)}$ (Figure 1(a)):
$W_{\min}^{(\sigma)} < 0 \iff -1 < \sigma$. -/
theorem swMinValue_neg_iff (n : ℕ) (σ : ℝ) :
    swMinValue n σ < 0 ↔ -1 < σ := by
  rw [← not_le, swMinValue_nonneg_iff, not_le]

/-! ### 2. Physical Time-to-Classicality $t^*(\sigma)$ (`eq:tstar`) -/

/-- For `0 < γ` and `-1 ≤ σ`, the decoherence timescale `decoherenceTimescale n γ σ` is
nonnegative. -/
theorem decoherenceTimescale_nonneg (n : ℕ) {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : -1 ≤ σ) :
    0 ≤ decoherenceTimescale n γ σ := by
  rw [decoherenceTimescale_def]
  have hlog : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (by linarith)
  have hnum : 0 ≤ (σ + 1) * Real.log (n + 2 : ℝ) := mul_nonneg (by linarith) hlog
  have hden : 0 < 4 * (n + 1 : ℝ) * γ := by positivity
  exact div_nonneg hnum hden.le

/-- At the Husimi order `σ = -1`, `decoherenceTimescale n γ (-1) = 0`. -/
@[simp]
theorem decoherenceTimescale_neg_one (n : ℕ) (γ : ℝ) :
    decoherenceTimescale n γ (-1) = 0 := by
  simp [decoherenceTimescale_def]

/-- Universal lower bound on `swTimeEvolution` (`eq:27` combined with `eq:32`): for every initial
density matrix `ρ₀`, every `t : ℝ`, and every `ψ`,
$W_t^{(\sigma)}(\psi) \ge \frac{1 - (N + 1)^{(\sigma + 1)/2} e^{-2\gamma N t}}{N}$. -/
theorem swTimeEvolution_lower_bound {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ σ : ℝ) {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (t : ℝ) (ψ : ComplexProjectiveSpace n) :
    (1 - ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t)) / (n + 1 : ℝ) ≤
      swTimeEvolution T γ σ ρ₀ t ψ := by
  rw [swTimeEvolution_eq hT γ σ t ψ]
  have hmin := swMinValue_le_swQuasiprobability hT σ hρ₀ ψ
  have hexp_pos : 0 < Real.exp (-2 * γ * (n + 1 : ℝ) * t) := Real.exp_pos _
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hident : (1 - ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t)) /
      (n + 1 : ℝ) =
      (n + 1 : ℝ)⁻¹ + (swMinValue n σ - (n + 1 : ℝ)⁻¹) *
        Real.exp (-2 * γ * (n + 1 : ℝ) * t) := by
    rw [swMinValue_def]
    field_simp [hn1]
    ring
  rw [hident]
  nlinarith

private lemma rpow_mul_exp_le_one_iff (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ t : ℝ) :
    ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t) ≤ 1 ↔
      decoherenceTimescale n γ σ ≤ t := by
  have hn2_pos : (0 : ℝ) < n + 2 := by positivity
  have hrpow : (n + 2 : ℝ) ^ ((σ + 1) / 2) =
      Real.exp (Real.log (n + 2 : ℝ) * ((σ + 1) / 2)) :=
    Real.rpow_def_of_pos hn2_pos _
  rw [hrpow, ← Real.exp_add, Real.exp_le_one_iff, decoherenceTimescale_def]
  have hden : 0 < 4 * (n + 1 : ℝ) * γ := by positivity
  rw [div_le_iff₀ hden]
  have hlhs : Real.log (n + 2 : ℝ) * ((σ + 1) / 2) + -2 * γ * (n + 1 : ℝ) * t =
      ((σ + 1) * Real.log (n + 2 : ℝ) - t * (4 * (n + 1 : ℝ) * γ)) / 2 := by ring
  rw [hlhs]
  constructor <;> intro h <;> linarith

/-- **Guaranteed positivity after $t^*(\sigma)$** (`eq:tstar`): for `0 < γ` and every
`t ≥ decoherenceTimescale n γ σ`, $W_t^{(\sigma)}(\psi) \ge 0$ holds for every initial density
matrix `ρ₀` and every ray `ψ`. -/
theorem swTimeEvolution_nonneg_of_ge_decoherenceTimescale {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) {t : ℝ} (ht : decoherenceTimescale n γ σ ≤ t)
    {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    (ψ : ComplexProjectiveSpace n) :
    0 ≤ swTimeEvolution T γ σ ρ₀ t ψ := by
  refine le_trans ?_ (swTimeEvolution_lower_bound hT γ σ hρ₀ t ψ)
  have hle := (rpow_mul_exp_le_one_iff n hγ σ t).mpr ht
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

/-- **Strict negativity prior to $t^*(\sigma)$**: in every nontrivial dimension $N = n + 1 \ge 2$
(`0 < n`), for `0 < γ` and any `t < decoherenceTimescale n γ σ`, every pure state
`pureStateMatrix ϕ` exhibits strict negativity $W_t^{(\sigma)}(\psi) < 0$ along an orthogonal ray
`ψ`. -/
theorem exists_swTimeEvolution_pureState_neg_of_lt {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) {t : ℝ} (ht : t < decoherenceTimescale n γ σ)
    (ϕ : ComplexProjectiveSpace n) :
    ∃ ψ : ComplexProjectiveSpace n,
      swTimeEvolution T γ σ (ComplexProjectiveSpace.pureStateMatrix ϕ) t ψ < 0 := by
  obtain ⟨ψ, _, hWmin⟩ := exists_swQuasiprobability_pureState_eq_swMinValue hn hT σ ϕ
  refine ⟨ψ, ?_⟩
  rw [swTimeEvolution_eq hT γ σ t ψ, hWmin]
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hident : (n + 1 : ℝ)⁻¹ + (swMinValue n σ - (n + 1 : ℝ)⁻¹) *
      Real.exp (-2 * γ * (n + 1 : ℝ) * t) =
      (1 - ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t)) /
        (n + 1 : ℝ) := by
    rw [swMinValue_def]
    field_simp [hn1_pos.ne']
    ring
  rw [hident]
  refine div_neg_of_neg_of_pos ?_ hn1_pos
  have hgt : 1 < ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t) := by
    by_contra hle
    push Not at hle
    exact (not_le.mpr ht) ((rpow_mul_exp_le_one_iff n hγ σ t).mp hle)
  linarith

/-- **Exact characterization and sharpness of $t^*(\sigma)$** (`eq:tstar`): in every nontrivial
dimension $N = n + 1 \ge 2$ (`0 < n`) with `0 < γ`, $W_t^{(\sigma)}(\psi) \ge 0$ holds for all
initial density matrices `ρ₀` and all rays `ψ` if and only if $t \ge t^*(\sigma)$. -/
theorem forall_swTimeEvolution_nonneg_iff {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    {γ : ℝ} (hγ : 0 < γ) (σ t : ℝ) :
    (∀ ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ρ₀.IsDensityMatrix →
      ∀ ψ : ComplexProjectiveSpace n, 0 ≤ swTimeEvolution T γ σ ρ₀ t ψ) ↔
      decoherenceTimescale n γ σ ≤ t := by
  refine ⟨fun hall ↦ ?_,
    fun ht ρ₀ hρ₀ ψ ↦ swTimeEvolution_nonneg_of_ge_decoherenceTimescale hT hγ σ ht hρ₀ ψ⟩
  by_contra hlt
  push Not at hlt
  let ϕ := ComplexProjectiveSpace.basePoint n
  obtain ⟨ψ, hneg⟩ := exists_swTimeEvolution_pureState_neg_of_lt hn hT hγ σ hlt ϕ
  have hnn := hall (ComplexProjectiveSpace.pureStateMatrix ϕ)
    (ComplexProjectiveSpace.isDensityMatrix_pureStateMatrix ϕ) ψ
  linarith

/-! ### 3. Dimensional Monotonicity and Large-$N$ Scaling of $t^*(\sigma)$ -/

private lemma log_succ_div_strictAnti :
    StrictAnti (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  let x : ℝ := (n : ℝ) + 1
  have hx_pos : 0 < x := by positivity
  have hx1_pos : 0 < x + 1 := by positivity
  have hx2_pos : 0 < x + 2 := by positivity
  have h1 : x * (Real.log (x + 2) - Real.log (x + 1)) < x / (x + 1) := by
    have hdiv : Real.log ((x + 2) / (x + 1)) < (x + 2) / (x + 1) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hx2_pos hx1_pos) (by
        intro heq
        have := (div_eq_one_iff_eq hx1_pos.ne').mp heq
        linarith)
    rw [Real.log_div hx2_pos.ne' hx1_pos.ne'] at hdiv
    have hsub : (x + 2) / (x + 1) - 1 = 1 / (x + 1) := by
      field_simp [hx1_pos.ne']
      ring
    rw [hsub] at hdiv
    have hmul := mul_lt_mul_of_pos_left hdiv hx_pos
    rw [mul_one_div] at hmul
    exact hmul
  have h2 : x / (x + 1) < Real.log (x + 1) := by
    have hinv : Real.log ((x + 1)⁻¹) < (x + 1)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr hx1_pos) (by
        intro heq
        have h1' : x + 1 = 1 := inv_eq_one.mp heq
        have hx_ge : (1 : ℝ) ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
        linarith)
    rw [Real.log_inv] at hinv
    have hsub : (x + 1)⁻¹ - 1 = -(x / (x + 1)) := by
      field_simp [hx1_pos.ne']
      ring
    rw [hsub] at hinv
    linarith
  have h3 : x * Real.log (x + 2) < (x + 1) * Real.log (x + 1) := by
    have hlt := h1.trans h2
    have hexp1 : x * (Real.log (x + 2) - Real.log (x + 1)) =
        x * Real.log (x + 2) - x * Real.log (x + 1) := mul_sub _ _ _
    have hexp2 : (x + 1) * Real.log (x + 1) = x * Real.log (x + 1) + Real.log (x + 1) :=
      add_one_mul _ _
    linarith
  have hgoal : Real.log (x + 2) / (x + 1) < Real.log (x + 1) / x := by
    rw [div_lt_div_iff₀ hx1_pos hx_pos, mul_comm (Real.log (x + 2)) x,
      mul_comm (Real.log (x + 1)) (x + 1)]
    exact h3
  push_cast
  have ha : (n : ℝ) + 1 + 2 = x + 2 := rfl
  have hb : (n : ℝ) + 1 + 1 = x + 1 := rfl
  have hc : (n : ℝ) + 2 = x + 1 := by dsimp only [x]; ring
  rw [ha, hb, hc]
  exact hgoal

/-- **Strict dimensional decrease of the decoherence timescale**: for `0 < γ` and `-1 < σ`,
`n ↦ decoherenceTimescale n γ σ` is strictly decreasing in Hilbert-space dimension $N = n + 1$, so
larger quantum systems decohere strictly faster. -/
theorem decoherenceTimescale_strictAnti {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : -1 < σ) :
    StrictAnti (fun n : ℕ ↦ decoherenceTimescale n γ σ) := by
  intro a b hab
  dsimp only
  have hc : 0 < (σ + 1) / (4 * γ) := div_pos (by linarith) (by positivity)
  have hrew : ∀ n : ℕ, decoherenceTimescale n γ σ =
      ((σ + 1) / (4 * γ)) * (Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) := fun n ↦ by
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [decoherenceTimescale_def]
    field_simp [hγ.ne', hn1_ne]
  rw [hrew b, hrew a]
  exact mul_lt_mul_of_pos_left (log_succ_div_strictAnti hab) hc

/-- Monotonicity of `decoherenceTimescale` for `0 < γ` and `-1 ≤ σ`. -/
theorem decoherenceTimescale_antitone {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : -1 ≤ σ) :
    Antitone (fun n : ℕ ↦ decoherenceTimescale n γ σ) := by
  rcases eq_or_lt_of_le hσ with h | hlt
  · intro a b _
    simp [← h]
  · exact (decoherenceTimescale_strictAnti hγ hlt).antitone

private lemma tendsto_log_add_two_div_log_add_one :
    Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / Real.log (n + 1 : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * Real.log 2)⁻¹) atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.log 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (Real.log_pos one_lt_two)
    exact tendsto_inv_atTop_zero.comp hlin
  have h2 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℝ) * Real.log 2)⁻¹) atTop (nhds 1) := by
    simpa using h1.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hlog_pos : 0 < Real.log (n + 1 : ℝ) := Real.log_pos (by linarith)
    have hmono : Real.log (n + 1 : ℝ) ≤ Real.log (n + 2 : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    exact (one_le_div hlog_pos).mpr hmono
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hlog_ge : Real.log 2 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_pos : 0 < Real.log (n + 1 : ℝ) := lt_of_lt_of_le hlog2_pos hlog_ge
    have hsplit : Real.log (n + 2 : ℝ) =
        Real.log (n + 1 : ℝ) + Real.log (1 + (n + 1 : ℝ)⁻¹) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn1_ne]
      ring
    have hbound : Real.log (1 + (n + 1 : ℝ)⁻¹) ≤ (n + 1 : ℝ)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (n + 1 : ℝ)⁻¹)
      linarith
    rw [hsplit, add_div, div_self hlog_pos.ne']
    have hstep : Real.log (1 + (n + 1 : ℝ)⁻¹) / Real.log (n + 1 : ℝ) ≤
        ((n + 1 : ℝ) * Real.log 2)⁻¹ := by
      calc Real.log (1 + (n + 1 : ℝ)⁻¹) / Real.log (n + 1 : ℝ)
          ≤ (n + 1 : ℝ)⁻¹ / Real.log (n + 1 : ℝ) :=
            div_le_div_of_nonneg_right hbound hlog_pos.le
        _ = ((n + 1 : ℝ) * Real.log (n + 1 : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]
        _ ≤ ((n + 1 : ℝ) * Real.log 2)⁻¹ :=
            inv_anti₀ (mul_pos (by positivity) hlog2_pos)
              (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
    linarith

/-- **Asymptotic $N^{-1}\ln N$ scaling of $t^*(\sigma)$**: for `γ ≠ 0` and any `σ : ℝ`, with
$N = n + 1$,
$\lim_{n \to \infty} \frac{t^*(\sigma)}{N^{-1}\ln N} = \frac{\sigma + 1}{4\gamma}$. -/
theorem tendsto_decoherenceTimescale_div_inv_mul_log {γ : ℝ} (hγ : γ ≠ 0) (σ : ℝ) :
    Tendsto
      (fun n : ℕ ↦ decoherenceTimescale n γ σ / (((n + 1 : ℝ)⁻¹) * Real.log (n + 1 : ℝ)))
      atTop (nhds ((σ + 1) / (4 * γ))) := by
  have hcongr : (fun n : ℕ ↦
      decoherenceTimescale n γ σ / (((n + 1 : ℝ)⁻¹) * Real.log (n + 1 : ℝ))) =ᶠ[atTop]
      fun n : ℕ ↦ ((σ + 1) / (4 * γ)) * (Real.log (n + 2 : ℝ) / Real.log (n + 1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hlog_ne : Real.log (n + 1 : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [decoherenceTimescale_def]
    field_simp [hγ, hn1_ne, hlog_ne]
  rw [tendsto_congr' hcongr]
  simpa using tendsto_log_add_two_div_log_add_one.const_mul ((σ + 1) / (4 * γ))

/-- **Vanishing classicality timescale in the macroscopic limit**: for any `γ σ : ℝ`,
$\lim_{n \to \infty} t^*(\sigma) = 0$. -/
theorem tendsto_decoherenceTimescale_zero (γ σ : ℝ) :
    Tendsto (fun n : ℕ ↦ decoherenceTimescale n γ σ) atTop (nhds 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
    have hupper : Tendsto (fun n : ℕ ↦ 4 * (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hupper ?_ ?_
    · filter_upwards with n
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    · filter_upwards with n
      have hn1_pos : (0 : ℝ) < n + 1 := by positivity
      have hn2_pos : (0 : ℝ) < n + 2 := by positivity
      have hsq_pos : 0 < Real.sqrt (n + 2 : ℝ) := Real.sqrt_pos.mpr hn2_pos
      have hlog_le : Real.log (n + 2 : ℝ) ≤ 2 * Real.sqrt (n + 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hsq_pos
        have h2 : Real.log (Real.sqrt (n + 2 : ℝ)) = Real.log (n + 2 : ℝ) / 2 :=
          Real.log_sqrt hn2_pos.le
        linarith
      have hsq_bound : Real.sqrt (n + 2 : ℝ) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
        have h2 : (2 : ℝ) * Real.sqrt (n + 1 : ℝ) = Real.sqrt (4 * (n + 1 : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [h2]
        exact Real.sqrt_le_sqrt (by linarith)
      have h4 : Real.log (n + 2 : ℝ) ≤ 4 * Real.sqrt (n + 1 : ℝ) := by linarith
      calc Real.log (n + 2 : ℝ) / (n + 1 : ℝ)
          ≤ (4 * Real.sqrt (n + 1 : ℝ)) / (n + 1 : ℝ) :=
            div_le_div_of_nonneg_right h4 hn1_pos.le
        _ = 4 * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
            have hs_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
            rw [div_eq_iff hn1_pos.ne']
            calc 4 * Real.sqrt (n + 1 : ℝ)
                = 4 * ((Real.sqrt (n + 1 : ℝ))⁻¹ *
                    (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ))) := by
                  rw [inv_mul_cancel_left₀ hs_ne]
              _ = 4 * (Real.sqrt (n + 1 : ℝ))⁻¹ * (n + 1 : ℝ) := by
                  rw [Real.mul_self_sqrt hn1_pos.le, mul_assoc]
  have hrew : (fun n : ℕ ↦ decoherenceTimescale n γ σ) =
      fun n : ℕ ↦ ((σ + 1) / (4 * γ)) * (Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) := by
    ext n
    by_cases hγ : γ = 0
    · simp [decoherenceTimescale_def, hγ]
    · have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [decoherenceTimescale_def]
      field_simp [hγ, hn1_ne]
  rw [hrew]
  simpa using hratio.const_mul ((σ + 1) / (4 * γ))

/-! ### 4. Effective Order-Parameter Shift (`eq:33`) and Phase-Diagram Boundary -/

/-- **Linear shift of the effective order parameter** (`eq:33`): under the continuous-time Lindblad
dynamics, $W_t^{(\sigma)}(\psi) = W_0^{(\sigma_{\mathrm{eff}}(t))}(\psi)$ with
$\sigma_{\mathrm{eff}}(t) = \sigma - \frac{4\gamma N t}{\ln(N + 1)}$. -/
theorem swTimeEvolution_eq_swQuasiprobability_effectiveOrder {n : ℕ} {ι : Type*} [Fintype ι]
    {T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : Matrix.IsSUNGeneratorFamily T)
    (γ σ t : ℝ) {ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (htr : RCLike.re ρ₀.trace = 1)
    (ψ : ComplexProjectiveSpace n) :
    swTimeEvolution T γ σ ρ₀ t ψ =
      swQuasiprobability T (effectiveOrder n γ σ t) ρ₀ ψ := by
  rw [swTimeEvolution_eq hT γ σ t ψ, swQuasiprobability_eq_husimiQ hT σ htr ψ,
    swQuasiprobability_eq_husimiQ hT (effectiveOrder n γ σ t) htr ψ]
  have hadd_sub :
      (n + 1 : ℝ)⁻¹ + ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * (husimiQ ρ₀ ψ - (n + 1 : ℝ)⁻¹) -
        (n + 1 : ℝ)⁻¹ =
      ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * (husimiQ ρ₀ ψ - (n + 1 : ℝ)⁻¹) := by
    ring
  rw [hadd_sub]
  have hn2_pos : (0 : ℝ) < n + 2 := by positivity
  have hlog_ne : Real.log (n + 2 : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hrpow_exp : ((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t) =
      (n + 2 : ℝ) ^ ((effectiveOrder n γ σ t + 1) / 2) := by
    rw [Real.rpow_def_of_pos hn2_pos ((σ + 1) / 2),
      Real.rpow_def_of_pos hn2_pos ((effectiveOrder n γ σ t + 1) / 2), ← Real.exp_add]
    congr 1
    rw [effectiveOrder_def]
    field_simp [hlog_ne]
    ring
  calc (n + 1 : ℝ)⁻¹ +
        (((n + 2 : ℝ) ^ ((σ + 1) / 2)) * (husimiQ ρ₀ ψ - (n + 1 : ℝ)⁻¹)) *
          Real.exp (-2 * γ * (n + 1 : ℝ) * t)
      = (n + 1 : ℝ)⁻¹ +
          (((n + 2 : ℝ) ^ ((σ + 1) / 2)) * Real.exp (-2 * γ * (n + 1 : ℝ) * t)) *
            (husimiQ ρ₀ ψ - (n + 1 : ℝ)⁻¹) := by ring
    _ = (n + 1 : ℝ)⁻¹ +
          ((n + 2 : ℝ) ^ ((effectiveOrder n γ σ t + 1) / 2)) *
            (husimiQ ρ₀ ψ - (n + 1 : ℝ)⁻¹) := by rw [hrpow_exp]

/-- At the discrete interpolation times $t_k = \frac{\ln(N + 1)}{2\gamma N}\,k$, the effective
order equals $\sigma - 2k$, matching the discrete shift (`eq:14`). -/
theorem effectiveOrder_interpolationTime (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (k : ℕ) :
    effectiveOrder n γ σ (interpolationTime n γ k) = σ - 2 * (k : ℝ) := by
  rw [effectiveOrder_def, interpolationTime_def]
  have hlog_ne : Real.log (n + 2 : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hγ.ne', hlog_ne, hn1_ne]
  ring

/-- At the classicality timescale $t = t^*(\sigma)$, the effective order reaches the Husimi value
$\sigma_{\mathrm{eff}}(t^*(\sigma)) = -1$. -/
theorem effectiveOrder_decoherenceTimescale (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    effectiveOrder n γ σ (decoherenceTimescale n γ σ) = -1 := by
  rw [effectiveOrder_def, decoherenceTimescale_def]
  have hlog_ne : Real.log (n + 2 : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hγ.ne', hlog_ne, hn1_ne]
  ring

/-- Phase-diagram classicality boundary (Figure 1(b)): for `0 < γ`,
$\sigma_{\mathrm{eff}}(t) \le -1 \iff t \ge t^*(\sigma)$. -/
theorem effectiveOrder_le_neg_one_iff (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (σ t : ℝ) :
    effectiveOrder n γ σ t ≤ -1 ↔ decoherenceTimescale n γ σ ≤ t := by
  rw [effectiveOrder_def, decoherenceTimescale_def]
  have hlog_pos : 0 < Real.log (n + 2 : ℝ) := Real.log_pos (by linarith)
  have hden_pos : 0 < 4 * (n + 1 : ℝ) * γ := by positivity
  rw [sub_le_comm, le_div_iff₀ hlog_pos, div_le_iff₀ hden_pos]
  have heq : (σ - -1) * Real.log (n + 2 : ℝ) = (σ + 1) * Real.log (n + 2 : ℝ) := by ring
  have heq2 : 4 * γ * (n + 1 : ℝ) * t = t * (4 * (n + 1 : ℝ) * γ) := by ring
  rw [heq, heq2]

end Papers.arxiv_2511_07369
