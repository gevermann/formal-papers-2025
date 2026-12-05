module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Lloyd N. Trefethen,
   "Quadrature formulas from rational approximations", arXiv:2507.14971,
   https://arxiv.org/abs/2507.14971, DOI: https://doi.org/10.1093/imanum/draf138. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.CauchyTransform
public import PaperLib.NumericalAnalysis.Quadrature.Dunford
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2507_14971.CauchyQuadrature
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Hankel Contours, Zolotarev Sign, Circle Trapezoidal Rule, and Matrix Functions
  (`arXiv:2507.14971`, Sections 7–10)

This module formalizes Sections 7, 8, 9, and 10 (lines 688–1158) of Horning and Trefethen,
*Quadrature formulas from rational approximations* (`arXiv:2507.14971`):

1. **Section 7 (Hankel contours for inverse Laplace transforms, lines 688–818)**: Cauchy integral
   identity `(2\pi i)^{-1} \oint_\Gamma e^z / (z - s)\,dz = e^s` for the entire exponential weight
   `w(z) = e^z`, two-contour and exterior-decay rational quadrature error bounds along Hankel
   cycles with a concrete non-vacuity witness for `f(z) = -e/(1 + z)`, and sectorial decay outside
   a left-half-plane wedge.
2. **Section 8 (AAA approximation of sign functions, lines 819–907)**: affine rescaling
   `(r(s) + 1) / 2` converting a two-branch Zolotarev sign approximant (`≈ ±1` on disjoint
   contours) into an indicator approximant (`≈ 0, 1`) with halved uniform tolerance
   `\varepsilon / 2`.
3. **Section 9 (Trapezoidal rule on a circle, lines 908–1040)**: exactness of the `n`-point
   periodic trapezoidal rule `\sum_{k=0}^{n-1} (z_k / n) f(z_k)` at `n`-th roots of unity for all
   Laurent monomials `z^m` (`-n \le m \le n - 2`), the two-circle annular error bound on
   `r^{-1} S \cup r S` with a concrete witness on `{0}ᶜ`, and analyticity plus unit normalized
   integral of the strip variant integrand `f(z) = -\sqrt{(z - 1)/(z + 1)}`.
4. **Section 10 (Functions of matrices via Cauchy integrals, lines 1041–1158)**: shifted linear
   system reduction `Q_n(A; f) b = \sum_{k=0}^{n-1} c_k f(z_k) x_k` for `(z_k I - A) x_k = b`,
   Hermitian spectral-interval resolvent bound `\|(z I - A)^{-1}\|_2 \le \delta^{-1}`, Euclidean
   vector error bounds for `f(A) b`, analyticity and unit integral of
   `f(z) = (16/7)\sqrt{(z - 1/8)/(z - 1)}`, and rectangular spectral enclosure for non-symmetric
   matrices.

## Main declarations

* `Papers.arxiv_2507_14971.cauchyTransform_exp_interior_eq_exp`,
  `Papers.arxiv_2507_14971.hankel_rational_quadrature_error_bound`,
  `Papers.arxiv_2507_14971.hankel_rational_quadrature_error_bound_of_tendsto_zero`,
  `Papers.arxiv_2507_14971.hankel_rational_quadrature_witness_testIntegrand`,
  `Papers.arxiv_2507_14971.IsSectorialDecay`,
  `Papers.arxiv_2507_14971.IsSectorialDecay.differentiableOn`,
  `Papers.arxiv_2507_14971.IsSectorialDecay.norm_le`,
  `Papers.arxiv_2507_14971.isOpen_sectorialComplement`,
  `Papers.arxiv_2507_14971.isSectorialDecay_inv_one_add`,
  `Papers.arxiv_2507_14971.IsSectorialDecay.tendsto_zero_sectorCompl`,
  `Papers.arxiv_2507_14971.IsSectorialDecay.arc_hankel_rational_quadrature_error_bound`,
  `Papers.arxiv_2507_14971.isSectorialDecay_arc_witness`: Section 7
  Hankel contour identities, error bounds, concrete witnesses, and sectorial decay bounds.
* `Papers.arxiv_2507_14971.zolotarevSignToIndicator`,
  `Papers.arxiv_2507_14971.zolotarevSignToIndicator_bounds`: Section 8 Zolotarev sign-to-indicator
  rescaling.
* `Papers.arxiv_2507_14971.rootsOfUnityNode`,
  `Papers.arxiv_2507_14971.trapezoidalCircleWeight`,
  `Papers.arxiv_2507_14971.trapezoidal_rule_unitCircle_exact_zpow`,
  `Papers.arxiv_2507_14971.annular_unitCircle_rational_quadrature_bound`,
  `Papers.arxiv_2507_14971.annular_unitCircle_witness_inv`,
  `Papers.arxiv_2507_14971.stripTestIntegrand`,
  `Papers.arxiv_2507_14971.differentiableOn_stripTestIntegrand`,
  `Papers.arxiv_2507_14971.stripTestIntegrand_circleIntegral_eq_one`: Section 9 periodic
  trapezoidal exactness, two-circle rational error bound and witness, and strip test integrand.
* `Papers.arxiv_2507_14971.matrix_dunford_shifted_solves_eq`,
  `Papers.arxiv_2507_14971.spd_matrix_dunford_quadrature_vector_bound`,
  `Papers.arxiv_2507_14971.matrixTestIntegrand`,
  `Papers.arxiv_2507_14971.differentiableOn_matrixTestIntegrand`,
  `Papers.arxiv_2507_14971.matrixTestIntegrand_circleIntegral_eq_one`,
  `Papers.arxiv_2507_14971.rectangular_spectrum_dunford_quadrature_bound`: Section 10 matrix
  functional calculus quadrature bounds and test integrand.

## Source correspondence

* `p.tex`, Sections 7–10 (lines 688–1158).

## Formalization notes

See `Papers/arxiv_2507_14971/Errata.lean` and `Papers/arxiv_2507_14971/README.md`
(`## Formalization Notes`) for the `(2\pi i)^{-1}` normalization and clockwise orientation in
`\eqref{hankel}`, the sign of the unit-circle Cauchy transform in `\eqref{cauchyjump}`, and the
unit-circle integral of `-2\sqrt{z^2 - 1/4}`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour Quadrature
open scoped BigOperators ComplexOrder Interval Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2507_14971

/-! ### 1. Section 7: Hankel contours for inverse Laplace transforms -/

/-- Because `z ↦ \exp(z)` is entire, for any null-homologous cycle `\Gamma` winding once around
`s ∉ \mathrm{tr}(\Gamma)`, the normalized Cauchy integral
`(2\pi i)^{-1} \oint_\Gamma e^z/(z - s)\,dz` evaluates to `e^s` (Section 7, lines 715–716). -/
theorem cauchyTransform_exp_interior_eq_exp {Γ : Cycle} {s : ℂ} (hs : s ∉ Cycle.trace Γ)
    (hwind : Cycle.windingNumber s Γ = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun z : ℂ ↦ Complex.exp z / (z - s)) Γ =
      Complex.exp s := by
  have hcif := Cycle.cauchyIntegralFormula_nullHomologous isOpen_univ
    Complex.differentiable_exp.differentiableOn (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ Γ) hs
  rw [hcif, hwind, mul_one, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

private theorem hankel_trace_sub_subset_union (Γ_in Γ_out : Cycle) :
    Cycle.trace (Γ_out - Γ_in) ⊆ Cycle.trace Γ_in ∪ Cycle.trace Γ_out := by
  rw [sub_eq_add_neg]
  exact (Cycle.trace_add_subset Γ_out (-Γ_in)).trans (by rw [Cycle.trace_neg, Set.union_comm])

private theorem hankel_isIn_sub {U : Set ℂ} {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn U)
    (h_out : Γ_out.IsIn U) : (Γ_out - Γ_in).IsIn U := by
  rw [sub_eq_add_neg]
  exact h_out.add (Cycle.isIn_neg_iff.mpr h_in)

private theorem hankel_continuousOn_simplePoleRat {n : ℕ} {S : Set ℂ} (C₀ : ℂ)
    {poles res : Fin n → ℂ} (hp : ∀ k : Fin n, poles k ∉ S) :
    ContinuousOn (simplePoleRat C₀ poles res) S := by
  classical
  have hsum : ContinuousOn (fun s ↦ ∑ k : Fin n, res k / (s - poles k)) S := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k T hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
        sub_ne_zero.mpr fun h : s = poles k ↦ hp k (h ▸ hs)).add ih
  exact (continuousOn_const.add hsum).congr fun s _ ↦ (simplePoleRat_def C₀ poles res s).symm

private theorem hankel_norm_inv_two_pi_I :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private theorem hankel_rational_quadrature_remainder {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U) {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) -
      quadratureSum f poles res =
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (Cycle.integral (fun s ↦ f s * (Complex.exp s - simplePoleRat C₀ poles res s)) Γ_in +
        Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ_out) := by
  have hp_sub : ∀ k : Fin n, poles k ∉ Cycle.trace (Γ_out - Γ_in) := fun k hk ↦
    (hankel_trace_sub_subset_union Γ_in Γ_out hk).elim (hp_in k) (hp_out k)
  have hf_in : ContinuousOn f (Cycle.trace Γ_in) :=
    hf.continuousOn.mono (Cycle.isIn_iff.mp h_in)
  have hr_in : ContinuousOn (simplePoleRat C₀ poles res) (Cycle.trace Γ_in) :=
    hankel_continuousOn_simplePoleRat C₀ hp_in
  have hexp_in : ContinuousOn Complex.exp (Cycle.trace Γ_in) :=
    Complex.continuous_exp.continuousOn
  have hcomm_in : Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) =
      -Cycle.integral (fun s ↦ f s * Complex.exp s) Γ_in := by
    rw [map_neg]
    congr 1
    exact Cycle.integral_congr fun s _ ↦ mul_comm _ _
  have hsub_in : Cycle.integral (fun s ↦ f s * Complex.exp s) Γ_in -
      Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ_in =
      Cycle.integral (fun s ↦ f s * (Complex.exp s - simplePoleRat C₀ poles res s)) Γ_in := by
    rw [← Cycle.integral_sub (f := fun s ↦ f s * Complex.exp s)
      (g := fun s ↦ f s * simplePoleRat C₀ poles res s)
      (hf_in.mul hexp_in) (hf_in.mul hr_in)]
    exact Cycle.integral_congr fun s _ ↦ (mul_sub (f s) _ _).symm
  rw [hcomm_in,
    ← inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum hU hf
      (hankel_isIn_sub h_in h_out) hnull hp_sub hwp (C₀ := C₀),
    map_sub, ← hsub_in]
  ring

/-- Two-contour rational quadrature error bound for a normalized Hankel contour integral
`I = (2\pi i)^{-1} \oint_{-\Gamma_{\mathrm{in}}} e^s f(s)\,ds` where `\Gamma_{\mathrm{in}}`
encloses the singularities of `f`, `\Gamma_{\mathrm{out}}` encloses both `\Gamma_{\mathrm{in}}`
and the poles of `r_n`, and `\Gamma_{\mathrm{out}} - \Gamma_{\mathrm{in}}` is null-homologous in
`U` (Section 7, lines 713–724). -/
theorem hankel_rational_quadrature_error_bound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U) {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1)
    {ε_in M_in ε_out M_out : ℝ}
    (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖Complex.exp s - simplePoleRat C₀ poles res s‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖simplePoleRat C₀ poles res s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s‖ ≤ M_out) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) -
        quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * M_in + ε_out * cycleLength Γ_out * M_out) := by
  rw [hankel_rational_quadrature_remainder hU hf h_in h_out hnull hp_in hp_out hwp (C₀ := C₀),
    norm_mul, norm_neg, hankel_norm_inv_two_pi_I]
  have hbd_in :
      ‖Cycle.integral (fun s ↦ f s * (Complex.exp s - simplePoleRat C₀ poles res s)) Γ_in‖ ≤
        ε_in * cycleLength Γ_in * M_in := by
    refine (norm_cycleIntegral_le_cycleLength_mul (M := M_in * ε_in) fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM_in s hs) (hε_in s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hM_in s hs))).trans_eq (by ring)
  have hbd_out :
      ‖Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ_out‖ ≤
        ε_out * cycleLength Γ_out * M_out := by
    refine (norm_cycleIntegral_le_cycleLength_mul (M := M_out * ε_out) fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM_out s hs) (hε_out s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hM_out s hs))).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbd_in hbd_out))
    (by positivity)

/-- Single-contour exterior-decay corollary for Hankel rational quadrature: when `f` is analytic
on an exterior neighborhood `U` of `\infty` and `f(z) \to 0` as `|z| \to \infty`, pushing the
outer contour `|s| = R` to infinity eliminates the outer-contour contribution (Section 7,
lines 719–723). -/
theorem hankel_rational_quadrature_error_bound_of_tendsto_zero {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU_ext : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∈ U)
    (hf_zero : Filter.Tendsto f (Bornology.cobounded ℂ) (nhds 0))
    {Γ_in : Cycle} (h_in : Γ_in.IsIn U)
    (hwind_sing : ∀ w ∉ U, Cycle.windingNumber w Γ_in = 1)
    {n : ℕ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hwp_in : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ_in = 0)
    {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ_in, ‖Complex.exp s - simplePoleRat 0 poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ M) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) -
        quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ_in * M := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hU_ext
  set S_res : ℝ := ∑ k : Fin n, ‖res k‖
  have hS_nonneg : 0 ≤ S_res := Finset.sum_nonneg fun k _ ↦ norm_nonneg (res k)
  have hS_pos : 0 < S_res + 1 := by linarith
  set η : ℝ := δ / (2 * (S_res + 1))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hev := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp
    (hf_zero.eventually (Metric.closedBall_mem_nhds 0 hη))
  obtain ⟨R₁, _, hR₁⟩ := hev
  set P : ℝ := ∑ k : Fin n, ‖poles k‖
  have hP_ge : ∀ k : Fin n, ‖poles k‖ ≤ P := fun k ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (poles j)) (Finset.mem_univ k)
  set R : ℝ := max (max (max R₀ R₁) (2 * P)) 1 + 1
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ max (max (max R₀ R₁) (2 * P)) 1 := le_max_right _ _
    linarith
  have hR₀_lt : R₀ < R := by
    have h1 : R₀ ≤ max (max (max R₀ R₁) (2 * P)) 1 :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hR₁_lt : R₁ < R := by
    have h1 : R₁ ≤ max (max (max R₀ R₁) (2 * P)) 1 :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have h2P_lt : 2 * P < R := by
    have h1 : 2 * P ≤ max (max (max R₀ R₁) (2 * P)) 1 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have h_out : (circleCycle 0 R).IsIn U := by
    rw [Cycle.isIn_iff]
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hs
    exact hR₀ s (hs ▸ hR₀_lt.le)
  have hnull : (circleCycle 0 R - Γ_in).IsNullHomologous U := by
    rw [Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_lt : ‖w‖ < R := by
      by_contra hge
      push Not at hge
      exact hwU (hR₀ w (hR₀_lt.le.trans hge))
    rw [map_sub,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa [dist_zero_right] using hw_lt),
      hwind_sing w hwU, sub_self]
  have hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace (circleCycle 0 R) := by
    intro k hk
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hk
    have hle := hP_ge k
    have hP_nn : 0 ≤ P := (norm_nonneg (poles k)).trans hle
    linarith
  have hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (circleCycle 0 R - Γ_in) = 1 := by
    intro k
    have hle := hP_ge k
    have hP_nn : 0 ≤ P := (norm_nonneg (poles k)).trans hle
    have hlt : dist (poles k) 0 < R := by
      rw [dist_zero_right]
      linarith
    rw [map_sub, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt, hwp_in k, sub_zero]
  rw [hankel_rational_quadrature_remainder hU hf h_in h_out hnull hp_in hp_out hwp (C₀ := 0),
    norm_mul, norm_neg, hankel_norm_inv_two_pi_I]
  have hbd_in :
      ‖Cycle.integral (fun s ↦ f s * (Complex.exp s - simplePoleRat 0 poles res s)) Γ_in‖ ≤
        ε * cycleLength Γ_in * M := by
    refine (norm_cycleIntegral_le_cycleLength_mul (M := M * ε) fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM s hs) (hε s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hM s hs))).trans_eq (by ring)
  have hpt_out : ∀ s ∈ sphere (0 : ℂ) R,
      ‖f s * simplePoleRat 0 poles res s‖ ≤ η * (2 * S_res / R) := by
    intro s hs
    rw [mem_sphere_zero_iff_norm] at hs
    have hfs : ‖f s‖ ≤ η := by
      have hmem : s ∈ (closedBall (0 : ℂ) R₁)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith
      have hcb := hR₁ hmem
      simpa [mem_closedBall_zero_iff] using hcb
    have hrs : ‖simplePoleRat 0 poles res s‖ ≤ 2 * S_res / R := by
      rw [simplePoleRat_def, zero_add]
      calc ‖∑ k : Fin n, res k / (s - poles k)‖
          ≤ ∑ k : Fin n, ‖res k / (s - poles k)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin n, ‖res k‖ / (R / 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_div]
            have hlb : R / 2 ≤ ‖s - poles k‖ := by
              have hk := hP_ge k
              linarith [norm_sub_norm_le s (poles k)]
            exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hlb
        _ = S_res / (R / 2) := by rw [← Finset.sum_div]
        _ = 2 * S_res / R := by field_simp [hR_pos.ne']
    rw [norm_mul]
    exact mul_le_mul hfs hrs (norm_nonneg _) hη.le
  have hbd_out :
      ‖Cycle.integral (fun s ↦ f s * simplePoleRat 0 poles res s) (circleCycle 0 R)‖ ≤
        2 * Real.pi * R * (η * (2 * S_res / R)) := by
    rw [Cycle.integral_circleCycle]
    exact circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hpt_out
  have hstep := mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hbd_in hbd_out))
    (show (0 : ℝ) ≤ (2 * Real.pi)⁻¹ by positivity)
  have htail : (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (η * (2 * S_res / R))) ≤ δ := by
    have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (η * (2 * S_res / R))) =
        δ * (S_res / (S_res + 1)) := by
      dsimp [η]
      field_simp [Real.pi_ne_zero, hR_pos.ne', hS_pos.ne']
    rw [hsimp]
    have hfrac : S_res / (S_res + 1) ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
    nlinarith
  have hsplit : (2 * Real.pi)⁻¹ *
        (ε * cycleLength Γ_in * M + 2 * Real.pi * R * (η * (2 * S_res / R))) =
      (ε / (2 * Real.pi)) * cycleLength Γ_in * M +
        (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (η * (2 * S_res / R))) := by
    ring
  linarith

/-- Concrete non-vacuity witness for the Section 7 Hankel test integrand
`f(z) = -e / (1 + z)` on `U = {-1}ᶜ` with rectangular inner cycle
`\Gamma_{\mathrm{in}} = \partial([-2, 1] \times [-1, 1])`, pole `z_0 = 2`, and residue
`c_0 = -3 e^{-1}`: the normalized Hankel integral equals `1 ≠ 0`, `\Gamma_{\mathrm{in}}` is not
null-homologous in `U`, and `hankel_rational_quadrature_error_bound_of_tendsto_zero` applies. -/
theorem hankel_rational_quadrature_witness_testIntegrand :
    let Γ_in : Cycle := (Complex.rectPolygon (-2 - Complex.I) (1 + Complex.I)).contourCycle
    let f : ℂ → ℂ := fun z ↦ -Complex.exp 1 / (1 + z)
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) = 1 ∧
      ¬ Γ_in.IsNullHomologous ({(-1 : ℂ)}ᶜ) ∧
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) -
          quadratureSum f ![2] ![-3 * Complex.exp (-1)]‖ ≤
        ((Real.exp 1 + 3 * Real.exp (-1)) / (2 * Real.pi)) *
          cycleLength Γ_in * Real.exp 1 := by
  intro Γ_in f
  have htrace : Cycle.trace Γ_in = frontier (Complex.Rectangle (-2 - Complex.I) (1 + Complex.I)) :=
    by rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have hm1_ioo : (-1 : ℂ) ∈
      Set.Ioo (-2 - Complex.I).re (1 + Complex.I).re ×ℂ
        Set.Ioo (-2 - Complex.I).im (1 + Complex.I).im := by
    simp only [Complex.mem_reProdIm, Set.mem_Ioo, sub_re, add_re, neg_re,
      one_re, I_re, sub_im, add_im, neg_im, one_im, I_im,
      show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
    norm_num
  have hm1_not_trace : (-1 : ℂ) ∉ Cycle.trace Γ_in := by
    rw [htrace]
    have hmem_int : (-1 : ℂ) ∈ interior (Complex.Rectangle (-2 - Complex.I) (1 + Complex.I)) := by
      rw [Complex.interior_rectangle (by norm_num) (by norm_num)]
      exact hm1_ioo
    exact disjoint_left.1 disjoint_interior_frontier hmem_int
  have hwind_m1 : Cycle.windingNumber (-1 : ℂ) Γ_in = 1 := by
    dsimp [Γ_in]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_one hm1_ioo
  have hint_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) = 1 := by
    have hcongr : Cycle.integral (fun s ↦ Complex.exp s * f s) (-Γ_in) =
        Complex.exp 1 * Cycle.integral (fun s ↦ Complex.exp s / (s - (-1 : ℂ))) Γ_in := by
      rw [map_neg]
      have hsmul := Cycle.integral_smul (-Complex.exp 1)
        (fun s : ℂ ↦ Complex.exp s / (s - (-1 : ℂ))) Γ_in
      simp only [smul_eq_mul] at hsmul
      have hpt : Cycle.integral (fun s ↦ Complex.exp s * f s) Γ_in =
          Cycle.integral (fun s ↦ (-Complex.exp 1) * (Complex.exp s / (s - (-1 : ℂ)))) Γ_in := by
        refine Cycle.integral_congr fun s _ ↦ ?_
        dsimp [f]
        have h1 : s - (-1 : ℂ) = 1 + s := by ring
        rw [h1]
        ring
      rw [hpt, hsmul]
      ring
    rw [hcongr, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Complex.exp 1),
      mul_assoc, cauchyTransform_exp_interior_eq_exp hm1_not_trace hwind_m1,
      ← Complex.exp_add]
    norm_num
  have hnot_null : ¬ Γ_in.IsNullHomologous ({(-1 : ℂ)}ᶜ) := by
    intro hnull
    rw [Cycle.isNullHomologous_iff] at hnull
    have h0 := hnull (-1 : ℂ) (by simp)
    rw [hwind_m1] at h0
    exact one_ne_zero h0
  have hf_diff : DifferentiableOn ℂ f ({(-1 : ℂ)}ᶜ) := by
    intro z hz
    have h1z : 1 + z ≠ 0 := by
      intro h0
      apply hz
      rw [Set.mem_singleton_iff]
      linear_combination h0
    exact (differentiableAt_const (-Complex.exp 1)).div
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id) h1z |>.differentiableWithinAt
  have hU_ext : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∈ ({(-1 : ℂ)}ᶜ : Set ℂ) := by
    refine ⟨2, fun z hz hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    norm_num at hz
  have hf_zero : Filter.Tendsto f (Bornology.cobounded ℂ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [dist_zero_right]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (Filter.eventually_gt_atTop (1 + Real.exp 1 / ε))] with z hz
    have h1z : Real.exp 1 / ε < ‖1 + z‖ := by
      have htri : ‖z‖ - ‖(-1 : ℂ)‖ ≤ ‖z - (-1 : ℂ)‖ := norm_sub_norm_le z (-1)
      have heq : z - (-1 : ℂ) = 1 + z := by ring
      rw [heq, norm_neg, norm_one] at htri
      linarith
    have h1z_pos : 0 < ‖1 + z‖ := lt_trans (div_pos (Real.exp_pos 1) hε) h1z
    dsimp [f]
    rw [norm_div, norm_neg, Complex.norm_exp, one_re, div_lt_iff₀ h1z_pos]
    have h2 : Real.exp 1 < ‖1 + z‖ * ε := by
      have := (div_lt_iff₀ hε).mp h1z
      linarith
    linarith
  have h_in : Γ_in.IsIn ({(-1 : ℂ)}ᶜ) := by
    rw [Cycle.isIn_iff]
    intro s hs hmem
    rw [Set.mem_singleton_iff] at hmem
    exact hm1_not_trace (hmem ▸ hs)
  have hwind_sing : ∀ w ∉ ({(-1 : ℂ)}ᶜ : Set ℂ), Cycle.windingNumber w Γ_in = 1 := by
    intro w hw
    have hw1 : w = -1 := by simpa using hw
    exact hw1 ▸ hwind_m1
  have h2_not_rect : (2 : ℂ) ∉ Complex.Rectangle (-2 - Complex.I) (1 + Complex.I) := by
    intro hmem
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by norm_num : (-2 - Complex.I).re ≤ (1 + Complex.I).re)] at hmem
    have hre := hmem.1.2
    simp only [add_re, one_re, I_re, show (2 : ℂ).re = 2 by norm_num] at hre
    norm_num at hre
  have hp_in : ∀ k : Fin 1, (![(2 : ℂ)] k) ∉ Cycle.trace Γ_in := by
    intro k hk
    fin_cases k
    rw [htrace] at hk
    exact h2_not_rect ((Complex.isClosed_rectangle _ _).frontier_subset hk)
  have hwp_in : ∀ k : Fin 1, Cycle.windingNumber (![(2 : ℂ)] k) Γ_in = 0 := by
    intro k
    fin_cases k
    dsimp [Γ_in]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_zero h2_not_rect
  have hrect_coords : ∀ s ∈ Cycle.trace Γ_in,
      (-2 ≤ s.re ∧ s.re ≤ 1) ∧ (-1 ≤ s.im ∧ s.im ≤ 1) ∧
        (s.re = -2 ∨ s.re = 1 ∨ s.im = -1 ∨ s.im = 1) := by
    intro s hs
    rw [htrace, Complex.frontier_rectangle] at hs
    have hre1 : (-2 - Complex.I).re = -2 := by norm_num
    have hre2 : (1 + Complex.I).re = 1 := by norm_num
    have him1 : (-2 - Complex.I).im = -1 := by norm_num
    have him2 : (1 + Complex.I).im = 1 := by norm_num
    rw [hre1, hre2, him1, him2,
      Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 1),
      Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with ⟨hre, h | h⟩ | ⟨h | h, him⟩
    · exact ⟨hre, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hre, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨⟨by linarith, by linarith⟩, him, Or.inl h⟩
    · exact ⟨⟨by linarith, by linarith⟩, him, Or.inr (Or.inl h)⟩
  have hε : ∀ s ∈ Cycle.trace Γ_in,
      ‖Complex.exp s - simplePoleRat 0 ![2] ![-3 * Complex.exp (-1)] s‖ ≤
        Real.exp 1 + 3 * Real.exp (-1) := by
    intro s hs
    obtain ⟨⟨_, hre_le⟩, _, _⟩ := hrect_coords s hs
    have hexp_le : ‖Complex.exp s‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre_le
    have hden_ge : 1 ≤ ‖s - 2‖ := by
      have hre_sub : 1 ≤ |(s - 2).re| := by
        simp only [sub_re, show (2 : ℂ).re = 2 by norm_num]
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact hre_sub.trans (Complex.abs_re_le_norm (s - 2))
    have hrat_le : ‖simplePoleRat 0 ![2] ![-3 * Complex.exp (-1)] s‖ ≤ 3 * Real.exp (-1) := by
      rw [simplePoleRat_fin_one, zero_add]
      simp only [Matrix.cons_val_zero, norm_div, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_exp, neg_re, one_re]
      exact div_le_self (by positivity) hden_ge
    exact (norm_sub_le _ _).trans (add_le_add hexp_le hrat_le)
  have hM : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ Real.exp 1 := by
    intro s hs
    obtain ⟨_, _, hbdry⟩ := hrect_coords s hs
    have h1s : 1 ≤ ‖1 + s‖ := by
      rcases hbdry with h1 | h2 | h3 | h4
      · have : 1 ≤ |(1 + s).re| := by simp [h1]; norm_num
        exact this.trans (Complex.abs_re_le_norm _)
      · have : 1 ≤ |(1 + s).re| := by simp [h2]; norm_num
        exact this.trans (Complex.abs_re_le_norm _)
      · have : 1 ≤ |(1 + s).im| := by simp [h3]
        exact this.trans (Complex.abs_im_le_norm _)
      · have : 1 ≤ |(1 + s).im| := by simp [h4]
        exact this.trans (Complex.abs_im_le_norm _)
    dsimp [f]
    rw [norm_div, norm_neg, Complex.norm_exp, one_re]
    exact div_le_self (Real.exp_pos 1).le h1s
  exact ⟨hint_eq, hnot_null,
    hankel_rational_quadrature_error_bound_of_tendsto_zero isOpen_compl_singleton hf_diff hU_ext
      hf_zero h_in hwind_sing hp_in hwp_in hε hM⟩

/-- Sectorial analyticity and algebraic decay outside a closed wedge
`{z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ θ₀}` in the left half-plane (Section 7, lines 800–803). -/
def IsSectorialDecay (f : ℂ → ℂ) (θ₀ C α : ℝ) : Prop :=
  let sectorCompl : Set ℂ := {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|}
  DifferentiableOn ℂ f sectorCompl ∧
    ∀ z ∈ sectorCompl, ‖f z‖ ≤ C * Real.rpow (1 + ‖z‖) (-α)

/-- Holomorphicity component of `IsSectorialDecay`. -/
theorem IsSectorialDecay.differentiableOn {f : ℂ → ℂ} {θ₀ C α : ℝ}
    (hf : IsSectorialDecay f θ₀ C α) :
    DifferentiableOn ℂ f {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|} :=
  hf.1

/-- Algebraic decay bound component of `IsSectorialDecay`. -/
theorem IsSectorialDecay.norm_le {f : ℂ → ℂ} {θ₀ C α : ℝ}
    (hf : IsSectorialDecay f θ₀ C α) {z : ℂ} (hz0 : z ≠ 0) (hzθ : θ₀ < |Complex.arg (-z)|) :
    ‖f z‖ ≤ C * Real.rpow (1 + ‖z‖) (-α) :=
  hf.2 z ⟨hz0, hzθ⟩

private theorem mem_sectorialComplement_iff {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ Real.pi) {z : ℂ} :
    (z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|) ↔ z ≠ 0 ∧ (-z).re < ‖z‖ * Real.cos θ₀ := by
  refine and_congr_right fun hz ↦ ?_
  have hcos : Real.cos |Complex.arg (-z)| = (-z).re / ‖z‖ := by
    rw [Real.cos_abs, Complex.cos_arg (neg_ne_zero.mpr hz), norm_neg]
  rw [← Real.strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ ⟨hθ₀, hθ₁⟩, hcos,
    div_lt_iff₀ (norm_pos_iff.mpr hz), mul_comm]

/-- For `0 ≤ θ₀ ≤ π`, the exterior sector `{z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|}` outside the
closed left-half-plane wedge is open. -/
theorem isOpen_sectorialComplement {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ Real.pi) :
    IsOpen {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|} := by
  have heq : {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|} =
      {z : ℂ | z ≠ 0} ∩ {z : ℂ | (-z).re < ‖z‖ * Real.cos θ₀} := by
    ext z; exact mem_sectorialComplement_iff hθ₀ hθ₁
  rw [heq]
  exact isOpen_ne.inter
    (isOpen_lt (Complex.continuous_re.comp continuous_neg) (continuous_norm.mul continuous_const))

/-- Unconditional non-degenerate witness for `IsSectorialDecay` at opening angle `\theta_0 = \pi/3`:
`f(z) = (1 + z)^{-1}` is holomorphic outside the closed left-half-plane wedge of half-angle `\pi/3`
and satisfies `‖(1 + z)⁻¹‖ ≤ 2 (1 + ‖z‖)^{-1}` there. -/
theorem isSectorialDecay_inv_one_add :
    IsSectorialDecay (fun z : ℂ ↦ (1 + z)⁻¹) (Real.pi / 3) 2 1 := by
  have hge : ∀ z ∈ {z : ℂ | z ≠ 0 ∧ Real.pi / 3 < |Complex.arg (-z)|},
      (1 + ‖z‖) / 2 ≤ ‖1 + z‖ := by
    intro z hz
    have hre : (-z).re < ‖z‖ * (1 / 2) := by
      have h := ((mem_sectorialComplement_iff (by positivity) (by linarith [Real.pi_pos])).mp hz).2
      rwa [Real.cos_pi_div_three] at h
    have hsq : ((1 + ‖z‖) / 2) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
      have hns : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [add_re, one_re, add_im, one_im, zero_add]
        ring
      have hzre : -(‖z‖ / 2) < z.re := by
        have : (-z).re = -z.re := neg_re z
        linarith
      nlinarith [sq_nonneg (1 - ‖z‖)]
    nlinarith [norm_nonneg (1 + z), norm_nonneg z]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hne : 1 + z ≠ 0 := norm_pos_iff.mp (by linarith [hge z hz, norm_nonneg z])
    exact ((differentiableAt_id.const_add (1 : ℂ)).inv hne).differentiableWithinAt
  · have hpos : 0 < (1 + ‖z‖) / 2 := by linarith [norm_nonneg z]
    rw [norm_inv, show Real.rpow (1 + ‖z‖) (-1) = (1 + ‖z‖)⁻¹ from Real.rpow_neg_one _]
    exact (inv_anti₀ hpos (hge z hz)).trans_eq (by field_simp)

/-- Every function satisfying `IsSectorialDecay` with positive exponent `\alpha > 0` tends to `0`
along `Bornology.cobounded ℂ` restricted to the exterior sector. -/
theorem IsSectorialDecay.tendsto_zero_sectorCompl {f : ℂ → ℂ} {θ₀ C α : ℝ}
    (hf : IsSectorialDecay f θ₀ C α) (hα : 0 < α) :
    Filter.Tendsto f
      (Bornology.cobounded ℂ ⊓ Filter.principal {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|})
      (nhds 0) := by
  refine squeeze_zero_norm'
    (Filter.Eventually.filter_mono inf_le_right
      (Filter.eventually_principal.mpr fun z hz ↦ hf.2 z hz)) ?_
  have h1 : Filter.Tendsto (fun z : ℂ ↦ (1 + ‖z‖) ^ (-α)) (Bornology.cobounded ℂ) (nhds 0) :=
    (tendsto_rpow_neg_atTop hα).comp
      (Filter.tendsto_atTop_add_const_left _ 1 tendsto_norm_cobounded_atTop)
  simpa [mul_zero] using (h1.const_mul C).mono_left inf_le_left

/-- Finite-arc Hankel rational quadrature error bound for `IsSectorialDecay` functions. -/
theorem IsSectorialDecay.arc_hankel_rational_quadrature_error_bound {f : ℂ → ℂ} {θ₀ C α : ℝ}
    (hf : IsSectorialDecay f θ₀ C α) (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ Real.pi) (hC : 0 ≤ C)
    (hα : 0 ≤ α) {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ Complex.exp (γ t) * deriv γ t) MeasureTheory.volume a b)
    {Γ : Cycle} (hΓV : Γ.IsIn {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|})
    (hnull : Γ.IsNullHomologous {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|})
    (hγ_sub : ∀ t ∈ Set.uIcc a b,
      γ t ∈ {z : ℂ | z ≠ 0 ∧ θ₀ < |Complex.arg (-z)|} \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1) {n : ℕ} {C₀ : ℂ}
    {poles res : Fin n → ℂ} (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε R : ℝ} (hR : 0 ≤ R)
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformArc γ a b Complex.exp s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hsR : ∀ s ∈ Cycle.trace Γ, R ≤ ‖s‖) :
    ‖arcWeightedIntegral γ a b Complex.exp f - quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * (C * Real.rpow (1 + R) (-α)) :=
  rational_quadrature_uniform_error_bound hγ hw (isOpen_sectorialComplement hθ₀ hθ₁) hf.1
    hΓV hnull hγ_sub hγ_wind hpoles hwind hε fun s hs ↦ (hf.norm_le
    (Cycle.isIn_iff.mp hΓV hs).1 (Cycle.isIn_iff.mp hΓV hs).2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hsR s hs]) (by linarith)) hC)

/-- Non-degenerate witness for `IsSectorialDecay.arc_hankel_rational_quadrature_error_bound` on
`f(z) = (1 + z)⁻¹`, `γ(t) = t` over `[1, 2]`, and `Γ = circleCycle (3 / 2) 1`. -/
theorem isSectorialDecay_arc_witness :
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ)
    let f : ℂ → ℂ := fun z ↦ (1 + z)⁻¹
    let Γ : Cycle := circleCycle ((3 / 2 : ℝ) : ℂ) 1
    arcWeightedIntegral γ 1 2 Complex.exp f ≠ 0 ∧
      ‖arcWeightedIntegral γ 1 2 Complex.exp f - quadratureSum f ![((3 / 2 : ℝ) : ℂ)] ![1]‖ ≤
        ((2 * Real.exp 2 + 1) / (2 * Real.pi)) * cycleLength Γ *
          (2 * Real.rpow (1 + (1 / 2 : ℝ)) (-(1 : ℝ))) := by
  intro γ f Γ; let c : ℂ := ((3 / 2 : ℝ) : ℂ)
  have hderiv t : deriv ((↑) : ℝ → ℂ) t = 1 := by simpa using (hasDerivAt_id' t).ofReal_comp.deriv
  have hre {z} (hz : z ∈ closedBall c 1) : (1 / 2 : ℝ) ≤ z.re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hz))).1
    simp [c] at h; linarith
  have hball : closedBall c 1 ⊆ {z : ℂ | z ≠ 0 ∧ Real.pi / 3 < |Complex.arg (-z)|} := fun z hz ↦
    (mem_sectorialComplement_iff (by positivity) (by linarith [Real.pi_pos])).mpr
      ⟨fun h ↦ by linarith [hre hz, h ▸ zero_re],
        by rw [Real.cos_pi_div_three, neg_re]; linarith [hre hz, norm_nonneg z]⟩
  have htr : Cycle.trace Γ = sphere c 1 := by rw [Cycle.trace_circleCycle, abs_one]
  have hγd {t} (ht : t ∈ Set.uIcc (1 : ℝ) 2) : dist (t : ℂ) c ≤ 1 / 2 := by
    rw [Set.uIcc_of_le (by norm_num)] at ht; rw [dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, isSectorialDecay_inv_one_add.arc_hankel_rational_quadrature_error_bound (C₀ := 0)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num)
    Complex.continuous_ofReal.continuousOn (by simp_rw [hderiv, mul_one]; exact
      (Complex.continuous_exp.comp Complex.continuous_ofReal).intervalIntegrable 1 2)
    (Cycle.isIn_iff.mpr fun _ hs ↦ hball (sphere_subset_closedBall (htr ▸ hs)))
    (Cycle.isNullHomologous_iff.mpr fun _ hw ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
      zero_le_one (not_le.mp fun h ↦ hw (hball h)))
    (fun _ ht ↦ ⟨hball ((hγd ht).trans (by norm_num)),
      fun h ↦ by linarith [hγd ht, mem_sphere.mp (htr ▸ h)]⟩)
    (fun _ ht ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt ((hγd ht).trans_lt (by norm_num)))
    (fun k hk ↦ by fin_cases k; simp [htr, c] at hk)
    (fun k ↦ by fin_cases k; exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp))
    (by norm_num) (fun s hs ↦ ?_) (fun s hs ↦ (hre (sphere_subset_closedBall (htr ▸ hs))).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm s)))⟩
  · rw [arcWeightedIntegral_def, intervalIntegral.integral_congr (g := fun t : ℝ ↦
        (((1 + t)⁻¹ * Real.exp t : ℝ) : ℂ)) fun t _ ↦ by simp [γ, f, hderiv t, Complex.ofReal_exp],
      intervalIntegral.integral_ofReal]
    refine Complex.ofReal_ne_zero.mpr (intervalIntegral.integral_pos (by norm_num) ?_
      (fun t ht ↦ mul_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (Real.exp_nonneg t))
      ⟨1, by simp, by positivity⟩).ne'
    exact ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
      ne_of_gt (by dsimp; linarith [ht.1])).mul Real.continuous_exp.continuousOn
  · rw [htr, mem_sphere, dist_eq_norm] at hs; rw [cauchyTransformArc_def]
    refine (norm_sub_le _ _).trans (add_le_add ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.exp 2) fun t ht ↦ ?_).trans_eq (by norm_num)) (by
      simp only [simplePoleRat_fin_one, zero_add, Matrix.cons_val_zero, norm_div, norm_one]
      rw [hs, div_one]))
    have ht' := Set.uIoc_subset_uIcc ht
    have htri := norm_add_le (s - (t : ℂ)) ((t : ℂ) - c); rw [sub_add_sub_cancel, hs] at htri
    rw [hderiv t, mul_one, norm_div, Complex.norm_exp, Complex.ofReal_re]
    exact (div_le_div₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr ((Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)).symm ▸ ht').2)
      (half_pos zero_lt_one) (by linarith [hγd ht', dist_eq_norm (t : ℂ) c])).trans_eq (by ring)

/-! ### 2. Section 8: Zolotarev sign functions on disjoint contours -/

/-- Affine rescaling `r_{\mathrm{ind}}(s) = (r_{\mathrm{sign}}(s) + 1) / 2` converting a rational
sign approximant (`≈ -1` on `\Gamma_-`, `≈ +1` on `\Gamma_+`) into a rational indicator
approximant (`≈ 0` on `\Gamma_-`, `≈ 1` on `\Gamma_+`) (Section 8, lines 842–906). -/
def zolotarevSignToIndicator (r : ℂ → ℂ) (s : ℂ) : ℂ :=
  (r s + 1) / 2

/-- If `r` approximates `-1` within `\varepsilon` on `\Gamma_-` and `+1` within `\varepsilon` on
`\Gamma_+`, then `zolotarevSignToIndicator r` approximates `0` within `\varepsilon / 2` on
`\Gamma_-` and `1` within `\varepsilon / 2` on `\Gamma_+`. -/
theorem zolotarevSignToIndicator_bounds {r : ℂ → ℂ} {S_neg S_pos : Set ℂ} {ε : ℝ}
    (hneg : ∀ s ∈ S_neg, ‖r s + 1‖ ≤ ε) (hpos : ∀ s ∈ S_pos, ‖r s - 1‖ ≤ ε) :
    (∀ s ∈ S_neg, ‖zolotarevSignToIndicator r s‖ ≤ ε / 2) ∧
      (∀ s ∈ S_pos, ‖zolotarevSignToIndicator r s - 1‖ ≤ ε / 2) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp [zolotarevSignToIndicator]
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (hneg s hs) (by norm_num)
  · have hrew : zolotarevSignToIndicator r s - 1 = (r s - 1) / 2 := by
      dsimp [zolotarevSignToIndicator]; ring
    rw [hrew, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (hpos s hs) (by norm_num)

/-! ### 3. Section 9: Trapezoidal rule on a circle and annular rational quadrature -/

/-- The `k`-th `n`-th root of unity `z_k = \exp(2\pi i k / n)` on the unit circle
(Section 9, line 923). -/
def rootsOfUnityNode (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- The `k`-th trapezoidal rule weight `c_k = z_k / n` on the unit circle
(eq. `\eqref{circint}`). -/
def trapezoidalCircleWeight (n : ℕ) (k : Fin n) : ℂ :=
  rootsOfUnityNode n k / (n : ℂ)

/-- **Exactness of the `n`-point unit-circle trapezoidal rule for Laurent monomials**
(Section 9, eq. `\eqref{circint}`, lines 916–930): for `n ≥ 1` and every integer `m` with
`-n ≤ m ≤ n - 2` (so `-(n - 1) ≤ m + 1 ≤ n - 1`),
`\sum_{k=0}^{n-1} \frac{z_k}{n} z_k^m = \frac{1}{2\pi i} \oint_{|z|=1} z^m\,dz`. -/
theorem trapezoidal_rule_unitCircle_exact_zpow {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ (n : ℤ) - 2) :
    quadratureSum (fun z : ℂ ↦ z ^ m) (rootsOfUnityNode n) (trapezoidalCircleWeight n) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, (1 : ℝ)), z ^ m := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : Fin n,
      trapezoidalCircleWeight n k * (rootsOfUnityNode n k) ^ m =
        (n : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ))) ^ (k : ℕ) := by
    intro k
    dsimp [trapezoidalCircleWeight, rootsOfUnityNode]
    rw [div_eq_mul_inv, mul_comm _ (n : ℂ)⁻¹, mul_assoc, ← zpow_one_add₀ (Complex.exp_ne_zero _),
      ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp [hn_ne]; ring
  rw [quadratureSum_def]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hm1 : m = -1
  · subst hm1
    have hsum_one : ∑ k : Fin n,
        (Complex.exp (2 * Real.pi * Complex.I * (((-1 : ℤ) + 1 : ℤ) : ℂ) / (n : ℂ))) ^ (k : ℕ) =
          (n : ℂ) := by
      simp
    have hint_inv : (∮ z in C(0, (1 : ℝ)), z ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I := by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
    rw [hsum_one, inv_mul_cancel₀ hn_ne, hint_inv, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ))
    have hω_pow : ω ^ n = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (n : ℂ)) =
          ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (m + 1)
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hq_eq : ((m + 1 : ℤ) : ℂ) = (q : ℂ) * (n : ℂ) := by
        have hmul := congrArg (fun z : ℂ ↦ z * (n : ℂ) / (2 * Real.pi * Complex.I)) hq
        field_simp [hn_ne, Complex.two_pi_I_ne_zero] at hmul ⊢
        linear_combination hmul
      have hq_int : m + 1 = q * (n : ℤ) := by exact_mod_cast hq_eq
      have hq_zero : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with hneg | hpos
        · have hqm1 : q ≤ -1 := by omega
          have hqn : q * (n : ℤ) ≤ -(n : ℤ) := by
            simpa using mul_le_mul_of_nonneg_right hqm1 (Nat.cast_nonneg n)
          have h1 : -(n : ℤ) + 1 ≤ m + 1 := by linarith only [hm_lo]
          have h2 : m + 1 ≤ -(n : ℤ) := hq_int.trans_le hqn
          linarith only [h1, h2]
        · have hq1 : (1 : ℤ) ≤ q := by omega
          have hqn : (n : ℤ) ≤ q * (n : ℤ) := by
            simpa using mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg n)
          have h1 : m + 1 ≤ (n : ℤ) - 1 := by linarith only [hm_hi]
          have h2 : (n : ℤ) ≤ m + 1 := hqn.trans_eq hq_int.symm
          linarith only [h1, h2]
      rw [hq_zero, zero_mul] at hq_int
      omega
    have hgeom : (∑ k : Fin n, ω ^ (k : ℕ)) * (ω - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, hω_pow, sub_self]
    have hsum_zero : ∑ k : Fin n, ω ^ (k : ℕ) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    have hint_zero : (∮ z in C(0, (1 : ℝ)), z ^ m) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne (n := m) hm1 (0 : ℂ) (0 : ℂ) 1
    rw [hsum_zero, mul_zero, hint_zero, mul_zero]

/-- **Two-circle annular rational quadrature error bound** for normalized unit-circle integrals
`(2\pi i)^{-1} \oint_{|z|=1} f(z)\,dz` when `f` is holomorphic on an open set `U` containing the
closed annulus `{z : ℂ | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}` (`r > 1`) and all poles of `r_n` lie in the open
annulus `{z : ℂ | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}` (Section 9, eqs. `\eqref{cauchyjump}`–`\eqref{circint}`).
-/
theorem annular_unitCircle_rational_quadrature_bound {r : ℝ} (hr : 1 < r) {U : Set ℂ}
    (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU_ann : ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r → z ∈ U)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, r⁻¹ < ‖poles k‖ ∧ ‖poles k‖ < r)
    {ε_in M_in ε_out M_out : ℝ}
    (hε_in : ∀ s ∈ Cycle.trace (circleCycle 0 r⁻¹),
      ‖cauchyTransformCycle (circleCycle 0 1)
        (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s - simplePoleRat C₀ poles res s‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace (circleCycle 0 r⁻¹), ‖f s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace (circleCycle 0 r),
      ‖cauchyTransformCycle (circleCycle 0 1)
        (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s - simplePoleRat C₀ poles res s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace (circleCycle 0 r), ‖f s‖ ≤ M_out) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral f (circleCycle 0 1) -
        quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength (circleCycle 0 r⁻¹) * M_in +
          ε_out * cycleLength (circleCycle 0 r) * M_out) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hrinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have h_in : (circleCycle 0 r⁻¹).IsIn U := by
    rw [Cycle.isIn_iff]
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hrinv_pos] at hs
    exact hU_ann s hs.ge (hs ▸ hrinv_lt.le.trans hr.le)
  have h_out : (circleCycle 0 r).IsIn U := by
    rw [Cycle.isIn_iff]
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hs
    exact hU_ann s (hs ▸ hrinv_lt.le.trans hr.le) hs.le
  have hnull : (circleCycle 0 r - circleCycle 0 r⁻¹).IsNullHomologous U := by
    rw [Cycle.isNullHomologous_iff]
    intro w hwU
    have hout : ‖w‖ < r⁻¹ ∨ r < ‖w‖ := by
      by_contra hnot
      push Not at hnot
      exact hwU (hU_ann w hnot.1 hnot.2)
    rw [map_sub]
    rcases hout with hlt | hgt
    · rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by rw [dist_zero_right]; exact hlt.trans (hrinv_lt.trans hr)),
          Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by simpa [dist_zero_right] using hlt),
          sub_self]
    · rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr_pos.le
            (by simpa [dist_zero_right] using hgt),
          Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hrinv_pos.le
            (by rw [dist_zero_right]; exact (hrinv_lt.trans hr).trans hgt),
          sub_self]
  have hdisj : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      z ∉ Cycle.trace (circleCycle 0 r⁻¹) ∧ z ∉ Cycle.trace (circleCycle 0 r) := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hz
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hrinv_pos] at h1
      linarith
    · rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at h2
      linarith
  have hwind : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      Cycle.windingNumber z (circleCycle 0 r⁻¹) = 0 ∧
        Cycle.windingNumber z (circleCycle 0 r) = 1 := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hz
    refine ⟨Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hrinv_pos.le
        (by simpa [dist_zero_right, hz] using hrinv_lt),
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right, hz] using hr)⟩
  have hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace (circleCycle 0 r⁻¹) := by
    intro k hk
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hrinv_pos] at hk
    linarith [(hpoles k).1]
  have hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace (circleCycle 0 r) := by
    intro k hk
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hk
    linarith [(hpoles k).2]
  have hwp : ∀ k : Fin n,
      Cycle.windingNumber (poles k) (circleCycle 0 r - circleCycle 0 r⁻¹) = 1 := by
    intro k
    rw [map_sub,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right] using (hpoles k).2),
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hrinv_pos.le
        (by simpa [dist_zero_right] using (hpoles k).1),
      sub_zero]
  have hbd := closed_contour_rational_quadrature_bound hU hf continuousOn_const h_in h_out
    hnull hdisj hwind hp_in hp_out hwp hε_in hM_in hε_out hM_out
  have hcomm : Cycle.integral (fun z ↦ f z * (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
      (circleCycle 0 1) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral f (circleCycle 0 1) := by
    have hsmul := Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹ f (circleCycle 0 1)
    simp only [smul_eq_mul] at hsmul
    rw [← hsmul]
    exact Cycle.integral_congr fun z _ ↦ mul_comm _ _
  rwa [hcomm] at hbd

/-- Concrete non-vacuity witness for `annular_unitCircle_rational_quadrature_bound` on `r = 2`,
`U = {0}ᶜ`, and `f(z) = z⁻¹` (singular at `0`, so the outer circle is not null-homologous in `U`):
the normalized unit-circle integral equals `1`, and `annular_unitCircle_rational_quadrature_bound`
applies with `poles = ![1]`, `res = ![1]`, `C₀ = 0`, `ε_in = 3`, `M_in = 2`, `ε_out = 1`, and
`M_out = 2⁻¹`. -/
theorem annular_unitCircle_witness_inv :
    ¬ (circleCycle 0 2).IsNullHomologous ({(0 : ℂ)}ᶜ) ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral (fun z : ℂ ↦ z⁻¹) (circleCycle 0 1) = 1 ∧
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            Cycle.integral (fun z : ℂ ↦ z⁻¹) (circleCycle 0 1) -
          quadratureSum (fun z : ℂ ↦ z⁻¹) ![1] ![1]‖ ≤
        (2 * Real.pi)⁻¹ *
          (3 * cycleLength (circleCycle 0 (2 : ℝ)⁻¹) * 2 +
            1 * cycleLength (circleCycle 0 2) * (2 : ℝ)⁻¹) := by
  have hnot_null : ¬ (circleCycle 0 2).IsNullHomologous ({(0 : ℂ)}ᶜ) :=
    closed_contour_annular_witness.2.2.1
  have hint : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Cycle.integral (fun z : ℂ ↦ z⁻¹) (circleCycle 0 1) = 1 := by
    rw [Cycle.integral_circleCycle]
    have h1 : (∮ z in C(0, (1 : ℝ)), z⁻¹) = 2 * Real.pi * Complex.I := by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
    rw [h1, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  have hU_ann : ∀ z : ℂ, (2 : ℝ)⁻¹ ≤ ‖z‖ → ‖z‖ ≤ 2 → z ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := by
    intro z hlo _ h0
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hlo
    norm_num at hlo
  have hpoles : ∀ k : Fin 1, (2 : ℝ)⁻¹ < ‖(![(1 : ℂ)] k)‖ ∧ ‖(![(1 : ℂ)] k)‖ < 2 := by
    intro k
    fin_cases k
    norm_num
  have hε_in : ∀ s ∈ Cycle.trace (circleCycle 0 (2 : ℝ)⁻¹),
      ‖cauchyTransformCycle (circleCycle 0 1)
        (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s - simplePoleRat 0 ![1] ![1] s‖ ≤ 3 := by
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hs
    have hs_not1 : s ∉ Cycle.trace (circleCycle 0 1) := by
      intro hmem
      rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hmem
      linarith
    rw [cauchyTransformCycle_inv_two_pi_I_eq_neg_windingNumber _ hs_not1,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by rw [dist_zero_right, hs]; norm_num),
      simplePoleRat_fin_one, zero_add]
    simp only [Matrix.cons_val_zero]
    have hden : (2 : ℝ)⁻¹ ≤ ‖s - 1‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖s‖ ≤ ‖(1 : ℂ) - s‖ := norm_sub_norm_le 1 s
      rw [norm_sub_rev, norm_one, hs] at htri
      linarith
    have hrat : ‖(1 : ℂ) / (s - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one]
      have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 2⁻¹) hden
      linarith [show (1 : ℝ) / (2 : ℝ)⁻¹ = 2 by norm_num]
    calc ‖(-1 : ℂ) - 1 / (s - 1)‖ ≤ ‖(-1 : ℂ)‖ + ‖(1 : ℂ) / (s - 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := by rw [norm_neg, norm_one]; linarith
      _ = 3 := by norm_num
  have hM_in : ∀ s ∈ Cycle.trace (circleCycle 0 (2 : ℝ)⁻¹), ‖s⁻¹‖ ≤ 2 := by
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hs
    rw [norm_inv, hs]
    norm_num
  have hε_out : ∀ s ∈ Cycle.trace (circleCycle 0 2),
      ‖cauchyTransformCycle (circleCycle 0 1)
        (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s - simplePoleRat 0 ![1] ![1] s‖ ≤ 1 := by
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    have hs_not1 : s ∉ Cycle.trace (circleCycle 0 1) := by
      intro hmem
      rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hmem
      linarith
    rw [cauchyTransformCycle_inv_two_pi_I_eq_neg_windingNumber _ hs_not1,
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
        (by rw [dist_zero_right, hs]; norm_num),
      simplePoleRat_fin_one, zero_add]
    simp only [neg_zero, zero_sub, norm_neg, Matrix.cons_val_zero, norm_div, norm_one]
    have hden : (1 : ℝ) ≤ ‖s - 1‖ := by
      have htri : ‖s‖ - ‖(1 : ℂ)‖ ≤ ‖s - 1‖ := norm_sub_norm_le s 1
      rw [norm_one, hs] at htri
      linarith
    exact div_le_self zero_le_one hden
  have hM_out : ∀ s ∈ Cycle.trace (circleCycle 0 2), ‖s⁻¹‖ ≤ (2 : ℝ)⁻¹ := by
    intro s hs
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    rw [norm_inv, hs]
  exact ⟨hnot_null, hint,
    annular_unitCircle_rational_quadrature_bound (by norm_num : (1 : ℝ) < 2)
      isOpen_compl_singleton differentiableOn_inv hU_ann hpoles hε_in hM_in hε_out hM_out⟩

/-- Section 9 strip variant test integrand `f(z) = -\sqrt{(z - 1)/(z + 1)}` (line 1037). -/
def stripTestIntegrand (z : ℂ) : ℂ := -Complex.sqrt ((z - 1) / (z + 1))

private lemma inv_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.inv_re, Complex.inv_im, neg_div, ne_eq, neg_eq_zero, div_eq_zero_iff,
    hns.ne', or_false]
  rcases hz with hre | him
  · exact Or.inl (div_pos hre hns)
  · exact Or.inr him

private lemma cayley_quot_mem_slitPlane {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc a b) :
    (z - (a : ℂ)) / (z - (b : ℂ)) ∈ Complex.slitPlane := by
  have hzb : z - (b : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
    hz ⟨b, Set.right_mem_Icc.mpr hab.le, h.symm⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set q : ℂ := (z - (a : ℂ)) / (z - (b : ℂ))
  have hq_real : (q.re : ℂ) = q := Complex.ext rfl him.symm
  have hzq : z - (a : ℂ) = q * (z - (b : ℂ)) := (div_eq_iff hzb).mp rfl
  have h1q_pos : 0 < 1 - q.re := by linarith
  have h1q_ne : (1 - (q.re : ℂ)) ≠ 0 := by exact_mod_cast h1q_pos.ne'
  have hz_eq : z = ((((a : ℝ) - q.re * b) / (1 - q.re) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h1q_ne
    have hcalc : (1 - (q.re : ℂ)) * z = (a : ℂ) - (q.re : ℂ) * (b : ℂ) := by
      rw [hq_real]; linear_combination hzq
    calc (1 - (q.re : ℂ)) * z = (a : ℂ) - (q.re : ℂ) * (b : ℂ) := hcalc
      _ = (1 - (q.re : ℂ)) * ((((a : ℝ) - q.re * b) / (1 - q.re) : ℝ) : ℂ) := by
          push_cast; field_simp [h1q_ne]
  refine hz ⟨((a : ℝ) - q.re * b) / (1 - q.re), ⟨?_, ?_⟩, hz_eq.symm⟩
  · rw [le_div_iff₀ h1q_pos]; nlinarith
  · rw [div_le_iff₀ h1q_pos]; nlinarith

private lemma cayley_quot_mem_slitPlane_ne {a b : ℝ} (hab : a ≠ b) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.uIcc a b) :
    (z - (a : ℂ)) / (z - (b : ℂ)) ∈ Complex.slitPlane := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [Set.uIcc_of_le hlt.le] at hz
    exact cayley_quot_mem_slitPlane hlt hz
  · rw [Set.uIcc_of_ge hgt.le] at hz
    have h := cayley_quot_mem_slitPlane hgt hz
    have hinv := inv_mem_slitPlane h
    rwa [inv_div] at hinv

/-- `stripTestIntegrand` is holomorphic on `ℂ \ [-1, 1]` (in particular on the strip
`-1 ≤ \mathrm{Im}\,z ≤ 1` minus `[-1, 1]`, lines 1016–1037). -/
theorem differentiableOn_stripTestIntegrand :
    DifferentiableOn ℂ stripTestIntegrand ((((↑) : ℝ → ℂ) '' Set.Icc (-1 : ℝ) 1)ᶜ) := by
  intro z hz
  have hzm1 : z + 1 ≠ 0 := fun h ↦ hz ⟨-1, ⟨by norm_num, by norm_num⟩, by
    calc ((-1 : ℝ) : ℂ) = -(1 : ℂ) := by norm_num
      _ = z - (z + 1) := by ring
      _ = z := by rw [h, sub_zero]⟩
  have hslit : (z - 1) / (z + 1) ∈ Complex.slitPlane := by
    have h := cayley_quot_mem_slitPlane (by norm_num : (-1 : ℝ) < 1) hz
    have hrew : (z - ((-1 : ℝ) : ℂ)) / (z - ((1 : ℝ) : ℂ)) = (z + 1) / (z - 1) := by
      push_cast; ring
    have hinv := inv_mem_slitPlane (hrew ▸ h)
    rwa [inv_div] at hinv
  have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) / (w + 1)) z :=
    ((differentiableAt_id.sub_const 1).div (differentiableAt_id.add_const 1) hzm1)
  exact (hquot.cpow_const (c := (2⁻¹ : ℂ)) hslit).neg.differentiableWithinAt

private lemma circleIntegral_cayley_sqrt_eq_one {a b : ℝ} (hab : a ≠ b) {R : ℝ}
    (hR_gt : max |a| |b| < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, R), ((2 / ((b - a : ℝ) : ℂ)) * Complex.sqrt ((z - (a : ℂ)) / (z - (b : ℂ)))) =
      1 := by
  set c : ℂ := 2 / ((b - a : ℝ) : ℂ)
  have hba_ne_r : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba_ne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hba_ne_r
  set g : ℂ → ℂ := fun z ↦ c * Complex.sqrt ((z - (a : ℂ)) / (z - (b : ℂ)))
  have hg_diff : DifferentiableOn ℂ g ((((↑) : ℝ → ℂ) '' Set.uIcc a b)ᶜ) := by
    intro z hz
    have hzb : z - (b : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hz ⟨b, Set.right_mem_uIcc, h.symm⟩
    have hq := ((differentiableAt_id.sub_const (a : ℂ)).div
      (differentiableAt_id.sub_const (b : ℂ)) hzb)
    exact ((hq.cpow_const (c := (2⁻¹ : ℂ)) (cayley_quot_mem_slitPlane_ne hab hz)).const_mul
      c).differentiableWithinAt
  have hmem_uIcc_le : ∀ t ∈ Set.uIcc a b, |t| ≤ max |a| |b| := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases abs_cases t with ⟨ha1, _⟩ | ⟨ha1, _⟩
      · exact (ha1 ▸ h2).trans ((le_abs_self b).trans (le_max_right _ _))
      · exact (ha1 ▸ neg_le_neg h1).trans ((neg_le_abs a).trans (le_max_left _ _))
    · rcases abs_cases t with ⟨ha1, _⟩ | ⟨ha1, _⟩
      · exact (ha1 ▸ h2).trans ((le_abs_self a).trans (le_max_left _ _))
      · exact (ha1 ▸ neg_le_neg h1).trans ((neg_le_abs b).trans (le_max_right _ _))
  let M₀ : ℝ := 2 * (|a| + |b|) + 2
  have hM₀_gt : max |a| |b| < M₀ := by
    dsimp [M₀]
    have hmax : max |a| |b| ≤ |a| + |b| :=
      max_le (le_add_of_nonneg_right (abs_nonneg b)) (le_add_of_nonneg_left (abs_nonneg a))
    linarith [abs_nonneg a, abs_nonneg b]
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [abs_nonneg a, abs_nonneg b]
  have hR_pos : 0 < R := lt_of_le_of_lt (le_trans (abs_nonneg a) (le_max_left _ _)) hR_gt
  have hcircle_eq : ∀ R' : ℝ, M₀ ≤ R' →
      (∮ z in C(0, R'), g z) = ∮ z in C(0, R), g z := by
    intro R' hR'
    let U : Set ℂ := (((↑) : ℝ → ℂ) '' Set.uIcc a b)ᶜ
    have hU : IsOpen U := (isCompact_uIcc.image Complex.continuous_ofReal).isClosed.isOpen_compl
    have hsub_u : ∀ {ρ : ℝ}, max |a| |b| < ρ → (circleCycle 0 ρ).IsIn U := by
      intro ρ hρ
      rw [Cycle.isIn_iff, Cycle.trace_circleCycle]
      rintro z hz ⟨t, ht, rfl⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_le_of_lt (le_trans (abs_nonneg a) (le_max_left _ _)) hρ)] at hz
      linarith [hmem_uIcc_le t ht]
    have hIn : (circleCycle 0 R' - circleCycle 0 R).IsIn U := by
      rw [sub_eq_add_neg]
      exact (hsub_u (lt_of_lt_of_le hM₀_gt hR')).add (Cycle.isIn_neg_iff.mpr (hsub_u hR_gt))
    have hNull : (circleCycle 0 R' - circleCycle 0 R).IsNullHomologous U := by
      rw [Cycle.isNullHomologous_iff]
      intro w hwU
      obtain ⟨t, ht, rfl⟩ := not_not.mp hwU
      have htab : dist ((t : ℂ)) 0 ≤ max |a| |b| := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact hmem_uIcc_le t ht
      rw [map_sub, sub_eq_zero,
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (htab.trans_lt (lt_of_lt_of_le hM₀_gt hR')),
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (htab.trans_lt hR_gt)]
    have hzero := Cycle.homologyCauchyTheorem hU hIn hg_diff hNull
    rw [map_sub, sub_eq_zero, Cycle.integral_circleCycle, Cycle.integral_circleCycle] at hzero
    exact hzero
  have hnorm_zero :
      ‖(∮ z in C(0, R), g z) - 2 * (Real.pi : ℂ) * Complex.I‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let K : ℝ := 4 * Real.pi * (|a| + 5 * |b|)
    let R' : ℝ := max M₀ (K / ε + 1)
    have hR'_M₀ : M₀ ≤ R' := le_max_left _ _
    have hR'_pos : 0 < R' := hM₀_pos.trans_le hR'_M₀
    have hlaur : (∮ z in C(0, R'), (c + z⁻¹)) = 2 * (Real.pi : ℂ) * Complex.I := by
      have hi1 : CircleIntegrable (fun _ : ℂ ↦ c) 0 R' := continuousOn_const.circleIntegrable'
      have hi2 : CircleIntegrable (fun z : ℂ ↦ z⁻¹) 0 R' := by
        refine ContinuousOn.circleIntegrable hR'_pos.le ?_
        refine continuousOn_id.inv₀ fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        exact norm_pos_iff.mp (hz ▸ hR'_pos)
      have hz1 : (∮ _z in C(0, R'), c) = 0 := by
        have h0 := circleIntegral.integral_sub_zpow_of_ne (n := 0) (by decide) (0 : ℂ) (0 : ℂ) R'
        simp only [zpow_zero] at h0
        rw [← mul_one c, circleIntegral.integral_const_mul, h0, mul_zero]
      have hz2 : (∮ z in C(0, R'), z⁻¹) = 2 * Real.pi * Complex.I := by
        simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR'_pos.ne'
      rw [circleIntegral.integral_add hi1 hi2, hz1, zero_add, hz2]
    have hsub_int : (∮ z in C(0, R), g z) - 2 * (Real.pi : ℂ) * Complex.I =
        ∮ z in C(0, R'), (g z - (c + z⁻¹)) := by
      rw [← hcircle_eq R' hR'_M₀, ← hlaur]
      have hcb1 : CircleIntegrable g 0 R' := by
        refine ContinuousOn.circleIntegrable hR'_pos.le (hg_diff.continuousOn.mono fun z hz ↦ ?_)
        rintro ⟨t, ht, rfl⟩
        rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] at hz
        linarith [hmem_uIcc_le t ht, lt_of_lt_of_le hM₀_gt hR'_M₀]
      have hcb2 : CircleIntegrable (fun z : ℂ ↦ c + z⁻¹) 0 R' := by
        refine CircleIntegrable.add continuousOn_const.circleIntegrable' ?_
        refine ContinuousOn.circleIntegrable hR'_pos.le ?_
        refine continuousOn_id.inv₀ fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        exact norm_pos_iff.mp (hz ▸ hR'_pos)
      exact (circleIntegral.integral_sub hcb1 hcb2).symm
    have hpt : ∀ z ∈ sphere (0 : ℂ) R',
        ‖g z - (c + z⁻¹)‖ ≤ (2 * (|a| + 5 * |b|)) / R' ^ 2 := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ hR'_pos)
      have hzb_lb : R' / 2 ≤ ‖z - (b : ℂ)‖ := by
        have hb_norm : ‖(b : ℂ)‖ ≤ R' / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          dsimp [M₀] at hR'_M₀
          linarith [abs_nonneg a]
        linarith [norm_sub_norm_le z (b : ℂ)]
      have hzb_ne : z - (b : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      let u : ℂ := Complex.sqrt ((z - (a : ℂ)) / (z - (b : ℂ)))
      have hu2 : u ^ 2 = (z - (a : ℂ)) / (z - (b : ℂ)) := Complex.sq_sqrt _
      have hu_re : 1 ≤ (u + 1).re := by
        have hu0 : 0 ≤ u.re := Complex.sqrt_re_nonneg _
        simp only [add_re, one_re]; linarith
      have hu_norm : 1 ≤ ‖u + 1‖ :=
        hu_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (u + 1)))
      have hu1_ne : u + 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hu_norm)
      have hid1 : (g z - (c + z⁻¹)) * (z * (z - (b : ℂ)) * (u + 1)) =
          2 * z - (u + 1) * (z - (b : ℂ)) := by
        have hstep : (g z - (c + z⁻¹)) * (z * (z - (b : ℂ)) * (u + 1)) =
            (2 * z * (u ^ 2 - 1) - (u + 1) * ((b - a : ℝ) : ℂ)) * (z - (b : ℂ)) /
              ((b - a : ℝ) : ℂ) := by
          dsimp [g, c]; field_simp [hz_ne, hzb_ne, hu1_ne, hba_ne]; ring
        rw [hstep, hu2]
        have hu2_sub : ((z - (a : ℂ)) / (z - (b : ℂ)) - 1) * (z - (b : ℂ)) =
            ((b - a : ℝ) : ℂ) := by
          push_cast; field_simp [hzb_ne]; ring
        calc (2 * z * ((z - (a : ℂ)) / (z - (b : ℂ)) - 1) - (u + 1) * ((b - a : ℝ) : ℂ)) *
              (z - (b : ℂ)) / ((b - a : ℝ) : ℂ)
            = (2 * z * (((z - (a : ℂ)) / (z - (b : ℂ)) - 1) * (z - (b : ℂ))) -
                (u + 1) * (z - (b : ℂ)) * ((b - a : ℝ) : ℂ)) / ((b - a : ℝ) : ℂ) := by ring
          _ = ((2 * z - (u + 1) * (z - (b : ℂ))) * ((b - a : ℝ) : ℂ)) /
                ((b - a : ℝ) : ℂ) := by rw [hu2_sub]; ring
          _ = 2 * z - (u + 1) * (z - (b : ℂ)) := mul_div_cancel_right₀ _ hba_ne
      have hid2 : (g z - (c + z⁻¹)) * (z * (z - (b : ℂ)) * (u + 1) ^ 2) =
          ((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u := by
        calc (g z - (c + z⁻¹)) * (z * (z - (b : ℂ)) * (u + 1) ^ 2)
            = ((g z - (c + z⁻¹)) * (z * (z - (b : ℂ)) * (u + 1))) * (u + 1) := by ring
          _ = (2 * z - (u + 1) * (z - (b : ℂ))) * (u + 1) := by rw [hid1]
          _ = 2 * z + 2 * z * u - (z - (b : ℂ)) - 2 * u * (z - (b : ℂ)) -
                u ^ 2 * (z - (b : ℂ)) := by ring
          _ = 2 * z + 2 * z * u - (z - (b : ℂ)) - 2 * u * (z - (b : ℂ)) -
                (z - (a : ℂ)) := by
              rw [hu2, div_mul_cancel₀ _ hzb_ne]
          _ = ((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u := by ring
      have hden_ne : z * (z - (b : ℂ)) * (u + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hz_ne hzb_ne) (pow_ne_zero 2 hu1_ne)
      have hdiv_eq : g z - (c + z⁻¹) =
          (((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u) / (z * (z - (b : ℂ)) * (u + 1) ^ 2) :=
        eq_div_of_mul_eq hden_ne hid2
      have hu_norm_le : ‖u‖ ≤ 2 := by
        have hu_sq_le : ‖u‖ ^ 2 ≤ 2 ^ 2 := by
          rw [← norm_pow, hu2, norm_div]
          have hza_le : ‖z - (a : ℂ)‖ ≤ 2 * R' := by
            have ha_norm : ‖(a : ℂ)‖ ≤ R' := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              dsimp [M₀] at hR'_M₀
              linarith [abs_nonneg b]
            calc ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
              _ ≤ 2 * R' := by linarith
          calc ‖z - (a : ℂ)‖ / ‖z - (b : ℂ)‖ ≤ (2 * R') / (R' / 2) := by gcongr
            _ = 4 := by field_simp [hR'_pos.ne']; ring
            _ = 2 ^ 2 := by norm_num
        nlinarith [norm_nonneg u]
      have hnum_le : ‖((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u‖ ≤ |a| + 5 * |b| := by
        calc ‖((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u‖
            ≤ ‖(a : ℂ) + (b : ℂ)‖ + ‖2 * (b : ℂ) * u‖ := norm_add_le _ _
          _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ)‖ + ‖2 * (b : ℂ) * u‖ :=
              add_le_add_left (norm_add_le _ _) _
          _ = |a| + |b| + 2 * |b| * ‖u‖ := by
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |a| + |b| + 2 * |b| * 2 := by gcongr
          _ = |a| + 5 * |b| := by ring
      have hden_lb : R' ^ 2 / 2 ≤ ‖z * (z - (b : ℂ)) * (u + 1) ^ 2‖ := by
        rw [norm_mul, norm_mul, norm_pow, hz]
        have hu_sq : (1 : ℝ) ≤ ‖u + 1‖ ^ 2 := by nlinarith
        have h1 : R' * (R' / 2) * 1 ≤ R' * ‖z - (b : ℂ)‖ * ‖u + 1‖ ^ 2 := by
          have : R' * (R' / 2) ≤ R' * ‖z - (b : ℂ)‖ := by gcongr
          nlinarith
        linarith [show R' * (R' / 2) * 1 = R' ^ 2 / 2 by ring]
      rw [hdiv_eq, norm_div]
      calc ‖((a : ℂ) + (b : ℂ)) + 2 * (b : ℂ) * u‖ / ‖z * (z - (b : ℂ)) * (u + 1) ^ 2‖
          ≤ (|a| + 5 * |b|) / (R' ^ 2 / 2) := by gcongr
        _ = (2 * (|a| + 5 * |b|)) / R' ^ 2 := by field_simp [hR'_pos.ne']
    have hbound : ‖∮ z in C(0, R'), (g z - (c + z⁻¹))‖ ≤
        2 * Real.pi * R' * ((2 * (|a| + 5 * |b|)) / R' ^ 2) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le hpt
    have hcalc : 2 * Real.pi * R' * ((2 * (|a| + 5 * |b|)) / R' ^ 2) = K / R' := by
      dsimp [K]; field_simp [hR'_pos.ne']; ring
    have hlt_eps : K / R' ≤ ε := by
      have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity [abs_nonneg a, abs_nonneg b]
      have hK_le : K / ε < R' := lt_of_lt_of_le (by simp) (le_max_right _ _)
      rw [div_le_iff₀ hR'_pos]
      have h1 : K < R' * ε := (div_lt_iff₀ hε).mp hK_le
      linarith
    rw [hsub_int]
    exact hbound.trans (hcalc ▸ hlt_eps)
  have hint : (∮ z in C(0, R), g z) = 2 * (Real.pi : ℂ) * Complex.I :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  rw [hint, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- Normalized contour integral `(2\pi i)^{-1} \oint_{|z|=R} -\sqrt{(z - 1)/(z + 1)}\,dz = 1`
for every `R > 1` (Section 9, line 1037). -/
theorem stripTestIntegrand_circleIntegral_eq_one {R : ℝ} (hR : 1 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, R), stripTestIntegrand z = 1 := by
  have h := circleIntegral_cayley_sqrt_eq_one (by norm_num : (1 : ℝ) ≠ -1) (R := R)
    (by simpa using hR)
  have hcongr : (fun z : ℂ ↦
      (2 / (((-1 : ℝ) - (1 : ℝ) : ℝ) : ℂ)) *
        Complex.sqrt ((z - ((1 : ℝ) : ℂ)) / (z - ((-1 : ℝ) : ℂ)))) =
      stripTestIntegrand := by
    funext z
    dsimp [stripTestIntegrand]
    have hc : (2 / (((-1 : ℝ) - (1 : ℝ) : ℝ) : ℂ)) = -1 := by norm_num
    have harg : (z - 1) / (z - ((-1 : ℝ) : ℂ)) = (z - 1) / (z + 1) := by
      push_cast; ring
    rw [harg, hc, neg_one_mul]
  rwa [hcongr] at h

/-! ### 4. Section 10: Functions of matrices via Cauchy integrals -/

/-- Reduction of `dunfordSimplePoleApprox A f poles res *ᵥ b` to `n` shifted linear solves
`(z_k I - A) x_k = b` (Section 10, lines 1050–1053). -/
theorem matrix_dunford_shifted_solves_eq {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    {A : Matrix d d ℂ} (f : ℂ → ℂ) {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ spectrum ℂ A) {b : d → ℂ} {x : Fin n → d → ℂ}
    (hx : ∀ k : Fin n, (poles k • (1 : Matrix d d ℂ) - A).mulVec (x k) = b) :
    (dunfordSimplePoleApprox A f poles res).mulVec b =
      ∑ k : Fin n, (res k * f (poles k)) • x k :=
  dunfordSimplePoleApprox_mulVec_eq_sum_of_sub_mulVec f hpoles hx

/-- Euclidean `\ell^2` vector error bound for rational Dunford approximation of `f(A) b` when
`A` is Hermitian with eigenvalues in `[m, M]` (Section 10, lines 1045–1072). -/
theorem spd_matrix_dunford_quadrature_vector_bound {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) {m M : ℝ}
    (heig : ∀ i : d, hA.eigenvalues i ∈ Set.Icc m M) {U : Set ℂ} (hU : IsOpen U)
    (hIcc_U : ((↑) : ℝ → ℂ) '' Set.Icc m M ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn (U \ (((↑) : ℝ → ℂ) '' Set.Icc m M)))
    (h_out : Γ_out.IsIn (U \ (((↑) : ℝ → ℂ) '' Set.Icc m M)))
    (hn_in : Γ_in.IsNullHomologous U) (hn_out : Γ_out.IsNullHomologous U)
    (hw_in : ∀ x ∈ Set.Icc m M, Cycle.windingNumber (x : ℂ) Γ_in = 1)
    (hw_out : ∀ x ∈ Set.Icc m M, Cycle.windingNumber (x : ℂ) Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ} (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1) {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ Cycle.trace Γ_in ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε_in F_in δ_in ε_out F_out δ_out : ℝ} (hδ_in : 0 < δ_in) (hδ_out : 0 < δ_out)
    (hε_in : ∀ s ∈ Cycle.trace Γ_in, ‖r s + 1‖ ≤ ε_in)
    (hF_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ F_in)
    (hdist_in : ∀ s ∈ Cycle.trace Γ_in, ∀ x ∈ Set.Icc m M, δ_in ≤ ‖s - (x : ℂ)‖)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε_out)
    (hF_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s‖ ≤ F_out)
    (hdist_out : ∀ s ∈ Cycle.trace Γ_out, ∀ x ∈ Set.Icc m M, δ_out ≤ ‖s - (x : ℂ)‖)
    (b : EuclideanSpace ℂ d) :
    ‖(EuclideanSpace.equiv d ℂ).symm ((holomorphicCalculus A
        (holomorphicGerms.ofFun f
          ((hf.analyticOnNhd hU).mono
            ((spectrum_subset_image_Icc_of_isHermitian hA heig).trans hIcc_U))) -
          dunfordSimplePoleApprox A f poles res).mulVec b)‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * (F_in * δ_in⁻¹) +
          ε_out * cycleLength Γ_out * (F_out * δ_out⁻¹)) * ‖b‖ := by
  have hspec := spectrum_subset_image_Icc_of_isHermitian hA heig
  have h_in' : Γ_in.IsIn (U \ spectrum ℂ A) := by
    rw [Cycle.isIn_iff] at h_in ⊢
    exact fun s hs ↦ ⟨(h_in hs).1, fun hz ↦ (h_in hs).2 (hspec hz)⟩
  have h_out' : Γ_out.IsIn (U \ spectrum ℂ A) := by
    rw [Cycle.isIn_iff] at h_out ⊢
    exact fun s hs ↦ ⟨(h_out hs).1, fun hz ↦ (h_out hs).2 (hspec hz)⟩
  have hw_in' : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_in = 1 := by
    rintro z hz; obtain ⟨x, hx, rfl⟩ := hspec hz; exact hw_in x hx
  have hw_out' : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_out = 1 := by
    rintro z hz; obtain ⟨x, hx, rfl⟩ := hspec hz; exact hw_out x hx
  exact norm_euclidean_holomorphicCalculus_sub_dunfordSimplePoleApprox_mulVec_le A hU
    (hspec.trans hIcc_U) hf h_in' h_out' hn_in hn_out hw_in' hw_out' hp_in hp_out hwp hr
    hε_in
    (fun s hs ↦ by
      rw [norm_smul]
      exact mul_le_mul (hF_in s hs)
        (norm_resolvent_le_of_isHermitian_Icc hA heig hδ_in (hdist_in s hs))
        (norm_nonneg _) ((norm_nonneg _).trans (hF_in s hs)))
    hε_out
    (fun s hs ↦ by
      rw [norm_smul]
      exact mul_le_mul (hF_out s hs)
        (norm_resolvent_le_of_isHermitian_Icc hA heig hδ_out (hdist_out s hs))
        (norm_nonneg _) ((norm_nonneg _).trans (hF_out s hs)))
    b

/-- Section 10 test integrand `f(z) = (16 / 7) \sqrt{(z - 1/8)/(z - 1)}` (line 1097). -/
def matrixTestIntegrand (z : ℂ) : ℂ :=
  (16 / 7 : ℂ) * Complex.sqrt ((z - 1 / 8) / (z - 1))

/-- `matrixTestIntegrand` is holomorphic on `ℂ \ [1/8, 1]`. -/
theorem differentiableOn_matrixTestIntegrand :
    DifferentiableOn ℂ matrixTestIntegrand ((((↑) : ℝ → ℂ) '' Set.Icc (1 / 8 : ℝ) 1)ᶜ) := by
  intro z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨1, ⟨by norm_num, by norm_num⟩, h.symm⟩
  have hslit : (z - 1 / 8) / (z - 1) ∈ Complex.slitPlane := by
    simpa using cayley_quot_mem_slitPlane (by norm_num : (1 / 8 : ℝ) < 1) hz
  have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1 / 8) / (w - 1)) z :=
    ((differentiableAt_id.sub_const (1 / 8 : ℂ)).div (differentiableAt_id.sub_const 1) hz1)
  exact ((hquot.cpow_const (c := (2⁻¹ : ℂ)) hslit).const_mul (16 / 7 : ℂ)).differentiableWithinAt

/-- Normalized contour integral `(2\pi i)^{-1} \oint_{|z|=R} (16/7)\sqrt{(z - 1/8)/(z - 1)}\,dz = 1`
for every `R > 1` (Section 10, lines 1096–1097). -/
theorem matrixTestIntegrand_circleIntegral_eq_one {R : ℝ} (hR : 1 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, R), matrixTestIntegrand z = 1 := by
  have h := circleIntegral_cayley_sqrt_eq_one (by norm_num : (1 / 8 : ℝ) ≠ 1) (R := R)
    (by
      have hmax : max |(1 / 8 : ℝ)| |(1 : ℝ)| = 1 := by norm_num
      linarith)
  have hcongr : (fun z : ℂ ↦
      (2 / (((1 : ℝ) - (1 / 8 : ℝ) : ℝ) : ℂ)) *
        Complex.sqrt ((z - ((1 / 8 : ℝ) : ℂ)) / (z - ((1 : ℝ) : ℂ)))) =
      matrixTestIntegrand := by
    funext z
    dsimp [matrixTestIntegrand]
    have hc : (2 / (((1 : ℝ) - (1 / 8 : ℝ) : ℝ) : ℂ)) = 16 / 7 := by norm_num
    have harg : (z - ((1 / 8 : ℝ) : ℂ)) / (z - 1) = (z - 1 / 8) / (z - 1) := by
      push_cast; ring
    rw [harg, hc]
  rwa [hcongr] at h

/-- Section 10 variant for a non-symmetric matrix `A : Matrix d d ℂ` whose spectrum lies inside an
open rectangle `Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im` enclosed by a rectangular inner
spectral contour `(Complex.rectPolygon z₀ w₀).contourCycle` paired with an outer contour `Γ_out`
in `U \ spectrum ℂ A`. -/
theorem rectangular_spectrum_dunford_quadrature_bound {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} {z₀ w₀ : ℂ}
    (hspec_rect : spectrum ℂ A ⊆ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im)
    {U : Set ℂ} (hU : IsOpen U) (hrect_U : Complex.Rectangle z₀ w₀ ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ_out : Cycle}
    (h_out : Γ_out.IsIn (U \ spectrum ℂ A)) (hn_out : Γ_out.IsNullHomologous U)
    (hw_out : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ frontier (Complex.Rectangle z₀ w₀))
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n,
      Cycle.windingNumber (poles k)
        (Γ_out - (Complex.rectPolygon z₀ w₀).contourCycle) = 1)
    {r : ℂ → ℂ} {C₀ : ℂ}
    (hr : ∀ s ∈ frontier (Complex.Rectangle z₀ w₀) ∪ Cycle.trace Γ_out,
      r s = C₀ + ∑ k : Fin n, res k / (s - poles k))
    {ε_in M_in ε_out M_out : ℝ}
    (hε_in : ∀ s ∈ frontier (Complex.Rectangle z₀ w₀), ‖r s + 1‖ ≤ ε_in)
    (hM_in : ∀ s ∈ frontier (Complex.Rectangle z₀ w₀), ‖f s • resolvent A s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out, ‖r s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s • resolvent A s‖ ≤ M_out)
    (b : EuclideanSpace ℂ d) :
    ‖(EuclideanSpace.equiv d ℂ).symm ((holomorphicCalculus A
        (holomorphicGerms.ofFun f
          ((hf.analyticOnNhd hU).mono
            (hspec_rect.trans (Set.Subset.trans (fun _ hs ↦ interior_subset
              ((Complex.interior_rectangle (hs.1.1.trans hs.1.2).le
                (hs.2.1.trans hs.2.2).le).symm ▸ hs)) hrect_U)))) -
          dunfordSimplePoleApprox A f poles res).mulVec b)‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength (Complex.rectPolygon z₀ w₀).contourCycle * M_in +
          ε_out * cycleLength Γ_out * M_out) * ‖b‖ := by
  let Γ_in : Cycle := (Complex.rectPolygon z₀ w₀).contourCycle
  have htrace_in : Cycle.trace Γ_in = frontier (Complex.Rectangle z₀ w₀) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have h_in : Γ_in.IsIn (U \ spectrum ℂ A) := by
    rw [Cycle.isIn_iff, htrace_in]
    intro s hs
    refine ⟨hrect_U ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs), fun hzσ ↦ ?_⟩
    have hmem := hspec_rect hzσ
    rw [← Complex.interior_rectangle (hmem.1.1.trans hmem.1.2).le
      (hmem.2.1.trans hmem.2.2).le] at hmem
    exact disjoint_left.1 disjoint_interior_frontier hmem hs
  have hn_in : Γ_in.IsNullHomologous U := by
    rw [Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_not_rect : w ∉ Complex.Rectangle z₀ w₀ := fun h ↦ hwU (hrect_U h)
    dsimp [Γ_in]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_zero hw_not_rect
  have hw_in : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ_in = 1 := by
    intro z hz
    dsimp [Γ_in]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_one (hspec_rect hz)
  have hspec_U : spectrum ℂ A ⊆ U :=
    hspec_rect.trans (Set.Subset.trans (fun _ hs ↦ interior_subset
      ((Complex.interior_rectangle (hs.1.1.trans hs.1.2).le
        (hs.2.1.trans hs.2.2).le).symm ▸ hs)) hrect_U)
  exact norm_euclidean_holomorphicCalculus_sub_dunfordSimplePoleApprox_mulVec_le A hU hspec_U hf
    h_in h_out hn_in hn_out hw_in hw_out (by rwa [htrace_in]) hp_out hwp
    (by rwa [htrace_in]) (by rwa [htrace_in]) (by rwa [htrace_in]) hε_out hM_out b

end Papers.arxiv_2507_14971

end
