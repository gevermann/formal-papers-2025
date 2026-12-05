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

/-!
# Mathematics of the Rational Approximation–Quadrature Connection (`arXiv:2507.14971`, Section 2)

This module formalizes Section 2 (`\label{math}`, lines 131–228) of Horning and Trefethen,
*Quadrature formulas from rational approximations* (`arXiv:2507.14971`), connecting weighted
integrals along arcs and closed contours with simple-pole rational approximations of the Cauchy
(Stieltjes) transform of the weight function.

## Main declarations

* `Papers.arxiv_2507_14971.cauchyTransform_holomorphic_off_arc`,
  `Papers.arxiv_2507_14971.cauchyTransform_holomorphic_off_interval`,
  `Papers.arxiv_2507_14971.cauchyTransform_tendsto_zero`: analyticity of the Cauchy transform
  `\eqref{cauchytrans}` off the integration arc or interval and vanishing at infinity.
* `Papers.arxiv_2507_14971.dual_contour_representation_arc`,
  `Papers.arxiv_2507_14971.dual_contour_representation_interval`: Fubini–Cauchy dual contour
  representation `\eqref{twoint1}`–`\eqref{twoint2}` converting a weighted arc or interval integral
  `\eqref{defn}` into a contour integral over an enclosing cycle `\Gamma`.
* `Papers.arxiv_2507_14971.rational_contour_integral_eq_quadrature_sum`,
  `Papers.arxiv_2507_14971.quadrature_approximation_error_identity`: residue calculus reduction
  `\eqref{approx}`–`\eqref{approx2}` of a degree-`n` simple-pole rational approximant to a finite
  quadrature rule and exact remainder formula.
* `Papers.arxiv_2507_14971.rational_quadrature_uniform_error_bound`,
  `Papers.arxiv_2507_14971.rational_quadrature_interval_error_bound`,
  `Papers.arxiv_2507_14971.rational_quadrature_l1_error_bound_left`,
  `Papers.arxiv_2507_14971.rational_quadrature_l1_error_bound_right`: uniform error bound
  `\eqref{bound}` under `\eqref{approxeps}` and its two `L^1` contour norm refinements.
* `Papers.arxiv_2507_14971.closed_contour_two_cycle_representation`,
  `Papers.arxiv_2507_14971.closed_contour_rational_quadrature_bound`,
  `Papers.arxiv_2507_14971.closed_contour_annular_witness`: two-contour annular representation,
  error bound for closed integration contours, and concrete annular non-vacuity witness on `{0}ᶜ`.

## Source correspondence

* `p.tex`, Section 2 (`\label{math}`, lines 131–228):
  * Eq. `\eqref{defn}` (lines 150–153): `Quadrature.arcWeightedIntegral`,
    `Quadrature.intervalWeightedIntegral`.
  * Eq. `\eqref{cauchytrans}` (lines 170–175): `Quadrature.cauchyTransformArc`,
    `Papers.arxiv_2507_14971.cauchyTransform_holomorphic_off_arc`,
    `Papers.arxiv_2507_14971.cauchyTransform_tendsto_zero`.
  * Eqs. `\eqref{twoint1}`, `\eqref{twoint}`, `\eqref{twoint2}` (lines 157–182):
    `Papers.arxiv_2507_14971.dual_contour_representation_arc`,
    `Papers.arxiv_2507_14971.dual_contour_representation_interval`.
  * Eqs. `\eqref{approx}`, `\eqref{approx2}` (lines 190–205):
    `Papers.arxiv_2507_14971.rational_contour_integral_eq_quadrature_sum`,
    `Papers.arxiv_2507_14971.quadrature_approximation_error_identity`.
  * Eqs. `\eqref{approxeps}`, `\eqref{bound}` and `L^1` remarks (lines 207–221):
    `Papers.arxiv_2507_14971.rational_quadrature_uniform_error_bound`,
    `Papers.arxiv_2507_14971.rational_quadrature_interval_error_bound`,
    `Papers.arxiv_2507_14971.rational_quadrature_l1_error_bound_left`,
    `Papers.arxiv_2507_14971.rational_quadrature_l1_error_bound_right`.
  * Closed contour extension (lines 223–227):
    `Papers.arxiv_2507_14971.closed_contour_two_cycle_representation`,
    `Papers.arxiv_2507_14971.closed_contour_rational_quadrature_bound`,
    `Papers.arxiv_2507_14971.closed_contour_annular_witness`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour Quadrature
open scoped BigOperators Interval Real

namespace Papers.arxiv_2507_14971

/-! ### 1. Cauchy transform analyticity and dual contour representations -/

/-- Analyticity of the Cauchy transform `\mathcal{C}(s) = \int_\gamma \frac{w(z)\,dz}{s - z}` off
the trace of `\gamma` (eq. `\eqref{cauchytrans}`). -/
theorem cauchyTransform_holomorphic_off_arc {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b) :
    DifferentiableOn ℂ (cauchyTransformArc γ a b w) (γ '' Set.uIcc a b)ᶜ :=
  differentiableOn_cauchyTransformArc hγ hw

/-- Analyticity of the Cauchy transform `\int_a^b \frac{w(t)}{s - t}\,dt` off `[a, b]`. -/
theorem cauchyTransform_holomorphic_off_interval {a b : ℝ} {w : ℝ → ℂ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    DifferentiableOn ℂ (cauchyTransformInterval a b w) ((((↑) : ℝ → ℂ) '' Set.uIcc a b)ᶜ) :=
  differentiableOn_cauchyTransformInterval hw

/-- Vanishing of the Cauchy transform at `\infty` along `Bornology.cobounded ℂ`. -/
theorem cauchyTransform_tendsto_zero {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b) :
    Filter.Tendsto (cauchyTransformArc γ a b w) (Bornology.cobounded ℂ) (nhds 0) :=
  tendsto_cauchyTransformArc_cobounded hγ hw

/-- Dual contour integral representation `I = (2\pi i)^{-1} \int_\Gamma f(s)\,\mathcal{C}(s)\,ds`
for a weighted arc integral (eqs. `\eqref{defn}`, `\eqref{twoint1}`, `\eqref{twoint2}`). -/
theorem dual_contour_representation_arc {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1) :
    arcWeightedIntegral γ a b w f =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformArc γ a b w s) Γ :=
  arcWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral hγ hw hU hf hΓU hnull hγ_sub hγ_wind

/-- Dual contour integral representation on a real interval `[a, b]` (`a ≤ b`). -/
theorem dual_contour_representation_interval {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℂ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc a b, Cycle.windingNumber (t : ℂ) Γ = 1) :
    intervalWeightedIntegral a b w (fun t : ℝ ↦ f (t : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformInterval a b w s) Γ :=
  intervalWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral hab hw hU hf hΓU hnull
    hIcc_sub hIcc_wind

/-! ### 2. Residue reduction to quadrature sums and error bounds -/

/-- Residue calculus evaluation `I_n = (2\pi i)^{-1} \int_\Gamma f(s)\,r_n(s)\,ds =
\sum_{k=1}^n c_k f(z_k)` for a degree-`n` simple-pole rational function whose poles are enclosed by
`\Gamma` (eqs. `\eqref{approx}`, `\eqref{approx2}`). -/
theorem rational_contour_integral_eq_quadrature_sum {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U) {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ =
      quadratureSum f poles res :=
  inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum hU hf hΓU hnull hpoles hwind

/-- Exact contour remainder `I - I_n = (2\pi i)^{-1} \int_\Gamma f(s)(\mathcal{C}(s) - r_n(s))\,ds`
for rational quadrature along an arc `\gamma`. -/
theorem quadrature_approximation_error_identity {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) :
    arcWeightedIntegral γ a b w f - quadratureSum f poles res =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * (cauchyTransformArc γ a b w s -
          simplePoleRat C₀ poles res s)) Γ :=
  arcWeightedIntegral_sub_quadratureSum_eq hγ hw hU hf hΓU hnull hγ_sub hγ_wind hpoles hwind

/-- Uniform contour quadrature error bound
`|I - I_n| ≤ \frac{\varepsilon}{2\pi} |\Gamma| \|f\|_\Gamma`
under `\|\mathcal{C} - r_n\|_\Gamma ≤ \varepsilon` (eqs. `\eqref{approxeps}`, `\eqref{bound}`). -/
theorem rational_quadrature_uniform_error_bound {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M :=
  norm_arcWeightedIntegral_sub_quadratureSum_le hγ hw hU hf hΓU hnull hγ_sub hγ_wind
    hpoles hwind hε hM

/-- Uniform contour quadrature error bound specialized to a real interval `[a, b]` (`a ≤ b`). -/
theorem rational_quadrature_interval_error_bound {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℂ}
    (hw : IntervalIntegrable w MeasureTheory.volume a b) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {Γ : Cycle} (hΓU : Γ.IsIn U)
    (hnull : Γ.IsNullHomologous U)
    (hIcc_sub : ∀ t ∈ Set.Icc a b, (t : ℂ) ∈ U \ Cycle.trace Γ)
    (hIcc_wind : ∀ t ∈ Set.Icc a b, Cycle.windingNumber (t : ℂ) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε M : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformInterval a b w s - simplePoleRat C₀ poles res s‖ ≤ ε)
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖intervalWeightedIntegral a b w (fun t : ℝ ↦ f (t : ℂ)) - quadratureSum f poles res‖ ≤
      (ε / (2 * Real.pi)) * cycleLength Γ * M :=
  norm_intervalWeightedIntegral_sub_quadratureSum_le hab hw hU hf hΓU hnull hIcc_sub hIcc_wind
    hpoles hwind hε hM

/-- Left-`L^1` contour error bound replacing `\varepsilon |\Gamma|` in eq. `\eqref{bound}` by the
contour `L^1` norm of `\mathcal{C} - r_n` (lines 218–221). -/
theorem rational_quadrature_l1_error_bound_left {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {M : ℝ}
    (hM : ∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        cycleL1Norm (fun s ↦ cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s) Γ * M :=
  norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_left hγ hw hU hf hΓU hnull hγ_sub
    hγ_wind hpoles hwind hM

/-- Right-`L^1` contour error bound replacing `|\Gamma| \|f\|_\Gamma` in eq. `\eqref{bound}` by
the contour `L^1` norm of `f` (lines 218–221). -/
theorem rational_quadrature_l1_error_bound_right {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ → ℂ}
    (hγ : ContinuousOn γ (Set.uIcc a b))
    (hw : IntervalIntegrable (fun t ↦ w (γ t) * deriv γ t) MeasureTheory.volume a b)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {Γ : Cycle} (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U)
    (hγ_sub : ∀ t ∈ Set.uIcc a b, γ t ∈ U \ Cycle.trace Γ)
    (hγ_wind : ∀ t ∈ Set.uIcc a b, Cycle.windingNumber (γ t) Γ = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hpoles : ∀ k : Fin n, poles k ∉ Cycle.trace Γ)
    (hwind : ∀ k : Fin n, Cycle.windingNumber (poles k) Γ = 1) {ε : ℝ}
    (hε : ∀ s ∈ Cycle.trace Γ,
      ‖cauchyTransformArc γ a b w s - simplePoleRat C₀ poles res s‖ ≤ ε) :
    ‖arcWeightedIntegral γ a b w f - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ * ε * cycleL1Norm f Γ :=
  norm_arcWeightedIntegral_sub_quadratureSum_le_cycleL1_right hγ hw hU hf hΓU hnull hγ_sub
    hγ_wind hpoles hwind hε

/-! ### 3. Closed integration contours enclosed by two Jordan contours -/

private theorem trace_sub_subset_union (Γ_in Γ_out : Cycle) :
    Cycle.trace (Γ_out - Γ_in) ⊆ Cycle.trace Γ_in ∪ Cycle.trace Γ_out := by
  rw [sub_eq_add_neg]
  exact (Cycle.trace_add_subset Γ_out (-Γ_in)).trans (by rw [Cycle.trace_neg, Set.union_comm])

private theorem isIn_sub {U : Set ℂ} {Γ_in Γ_out : Cycle} (h_in : Γ_in.IsIn U)
    (h_out : Γ_out.IsIn U) : (Γ_out - Γ_in).IsIn U := by
  rw [sub_eq_add_neg]
  exact h_out.add (Cycle.isIn_neg_iff.mpr h_in)

private theorem continuousOn_cauchyTransformCycle {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {S : Set ℂ}
    (hdisj : ∀ s ∈ S, s ∉ Cycle.trace γ) : ContinuousOn (cauchyTransformCycle γ w) S := by
  have hdiff : DifferentiableOn ℂ (cauchyTransformCycle γ w) (Cycle.trace γ)ᶜ := by
    intro s hs
    have hsum_eq : cauchyTransformCycle γ w = fun s' ↦ ∑ η ∈ FreeAbelianGroup.support γ,
        (FreeAbelianGroup.coeff η γ : ℂ) * cauchyTransformArc η η.a η.b w s' := by
      funext s'
      rw [cauchyTransformCycle_def, Cycle.integral_eq_sum_support]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [cauchyTransformArc_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul]; ring
    rw [hsum_eq]
    refine (DifferentiableAt.fun_sum fun η hη ↦ ?_).differentiableWithinAt
    have hsη : s ∉ η '' Set.uIcc η.a η.b := fun hmem ↦
      hs (Cycle.mem_trace_iff.mpr ⟨η, hη, hmem⟩)
    have hwη : IntervalIntegrable (fun t ↦ w (η t) * deriv η t) MeasureTheory.volume η.a η.b := by
      simpa only [smul_eq_mul, mul_comm] using Cycle.intervalIntegrable_of_mem_support hw hη
    exact (hasDerivAt_cauchyTransformArc η.continuousOn hwη hsη).differentiableAt.const_mul _
  exact hdiff.continuousOn.mono fun s hs ↦ hdisj s hs

private theorem continuousOn_simplePoleRat {n : ℕ} {S : Set ℂ} (C₀ : ℂ) {poles res : Fin n → ℂ}
    (hp : ∀ k : Fin n, poles k ∉ S) : ContinuousOn (simplePoleRat C₀ poles res) S := by
  classical
  have hsum : ContinuousOn (fun s ↦ ∑ k : Fin n, res k / (s - poles k)) S := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k T hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
        sub_ne_zero.mpr fun h : s = poles k ↦ hp k (h ▸ hs)).add ih
  exact (continuousOn_const.add hsum).congr fun s _ ↦ (simplePoleRat_def C₀ poles res s).symm

private theorem norm_inv_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- Dual two-contour representation for a closed contour cycle `\gamma` enclosed by an inner cycle
`\Gamma_{\mathrm{in}}` and an outer cycle `\Gamma_{\mathrm{out}}` whose difference
`\Gamma_{\mathrm{out}} - \Gamma_{\mathrm{in}}` is null-homologous in `U`. -/
theorem closed_contour_two_cycle_representation {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U)
    (hdisj : ∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ_in ∧ z ∉ Cycle.trace Γ_out)
    (hwind : ∀ z ∈ Cycle.trace γ,
      Cycle.windingNumber z Γ_in = 0 ∧ Cycle.windingNumber z Γ_out = 1) :
    Cycle.integral (fun z ↦ f z * w z) γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) (Γ_out - Γ_in) := by
  let Γ := Γ_out - Γ_in
  have hΓU : Γ.IsIn U := isIn_sub h_in h_out
  have hF_cont : ContinuousOn (Function.uncurry fun s z : ℂ ↦ f s * (w z / (s - z)))
      (Cycle.trace Γ ×ˢ Cycle.trace γ) := by
    have hf_prod : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1) (Cycle.trace Γ ×ˢ Cycle.trace γ) :=
      (hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)).comp continuousOn_fst fun _ hp ↦ hp.1
    have hw_prod : ContinuousOn (fun p : ℂ × ℂ ↦ w p.2) (Cycle.trace Γ ×ˢ Cycle.trace γ) :=
      hw.comp continuousOn_snd fun _ hp ↦ hp.2
    have hne : ∀ p ∈ Cycle.trace Γ ×ˢ Cycle.trace γ, p.1 - p.2 ≠ 0 := fun p hp h0 ↦ by
      have hsub := trace_sub_subset_union Γ_in Γ_out hp.1
      rw [sub_eq_zero.mp h0] at hsub
      exact hsub.elim (hdisj p.2 hp.2).1 (hdisj p.2 hp.2).2
    exact hf_prod.mul (hw_prod.div (continuousOn_fst.sub continuousOn_snd) hne)
  have hswap := Cycle.integral_integral_swap hF_cont
  have hcongr_lhs : Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) Γ =
      Cycle.integral (fun s ↦ Cycle.integral (fun z ↦ f s * (w z / (s - z))) γ) Γ := by
    refine Cycle.integral_congr fun s _ ↦ ?_
    have hsmul := Cycle.integral_smul (f s) (fun z ↦ w z / (s - z)) γ
    simp only [smul_eq_mul] at hsmul
    rw [cauchyTransformCycle_def, hsmul]
  have hsmul_out := Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I) (fun z ↦ f z * w z) γ
  simp only [smul_eq_mul] at hsmul_out
  rw [hcongr_lhs, hswap]
  have h_inner : Cycle.integral (fun z ↦ Cycle.integral (fun s ↦ f s * (w z / (s - z))) Γ) γ =
      (2 * (Real.pi : ℂ) * Complex.I) * Cycle.integral (fun z ↦ f z * w z) γ := by
    rw [← hsmul_out]
    refine Cycle.integral_congr fun z hz ↦ ?_
    have hcongr_in : Cycle.integral (fun s ↦ f s * (w z / (s - z))) Γ =
        w z * Cycle.integral (fun s ↦ f s / (s - z)) Γ := by
      have hsmul := Cycle.integral_smul (w z) (fun s ↦ f s / (s - z)) Γ
      simp only [smul_eq_mul] at hsmul
      rw [← hsmul]
      exact Cycle.integral_congr fun s _ ↦ by ring
    have hz_not_mem : z ∉ Cycle.trace Γ := fun hmem ↦
      (trace_sub_subset_union Γ_in Γ_out hmem).elim (hdisj z hz).1 (hdisj z hz).2
    have hcif := Cycle.cauchyIntegralFormula_nullHomologous hU hf hΓU hnull hz_not_mem
    have hwind_z : Cycle.windingNumber z Γ = 1 := by
      rw [map_sub, (hwind z hz).2, (hwind z hz).1, sub_zero]
    rw [hcongr_in, hcif, hwind_z, mul_one]
    ring
  rw [h_inner]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [hne]

/-- Rational quadrature error bound for a closed contour cycle `\gamma` enclosed by two contours
`\Gamma_{\mathrm{in}}` and `\Gamma_{\mathrm{out}}` with
`\Gamma_{\mathrm{out}} - \Gamma_{\mathrm{in}}` null-homologous in `U`. -/
theorem closed_contour_rational_quadrature_bound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {γ : Cycle} {w : ℂ → ℂ}
    (hw : ContinuousOn w (Cycle.trace γ)) {Γ_in Γ_out : Cycle}
    (h_in : Γ_in.IsIn U) (h_out : Γ_out.IsIn U)
    (hnull : (Γ_out - Γ_in).IsNullHomologous U)
    (hdisj : ∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ_in ∧ z ∉ Cycle.trace Γ_out)
    (hwind : ∀ z ∈ Cycle.trace γ,
      Cycle.windingNumber z Γ_in = 0 ∧ Cycle.windingNumber z Γ_out = 1)
    {n : ℕ} {C₀ : ℂ} {poles res : Fin n → ℂ}
    (hp_in : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_in)
    (hp_out : ∀ k : Fin n, poles k ∉ Cycle.trace Γ_out)
    (hwp : ∀ k : Fin n, Cycle.windingNumber (poles k) (Γ_out - Γ_in) = 1)
    {ε_in M_in ε_out M_out : ℝ}
    (hε_in : ∀ s ∈ Cycle.trace Γ_in,
      ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε_in)
    (hM_in : ∀ s ∈ Cycle.trace Γ_in, ‖f s‖ ≤ M_in)
    (hε_out : ∀ s ∈ Cycle.trace Γ_out,
      ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε_out)
    (hM_out : ∀ s ∈ Cycle.trace Γ_out, ‖f s‖ ≤ M_out) :
    ‖Cycle.integral (fun z ↦ f z * w z) γ - quadratureSum f poles res‖ ≤
      (2 * Real.pi)⁻¹ *
        (ε_in * cycleLength Γ_in * M_in + ε_out * cycleLength Γ_out * M_out) := by
  have hp_sub : ∀ k : Fin n, poles k ∉ Cycle.trace (Γ_out - Γ_in) := fun k hk ↦
    (trace_sub_subset_union Γ_in Γ_out hk).elim (hp_in k) (hp_out k)
  have hsub_eq : ∀ {Γ : Cycle}, Γ.IsIn U → (∀ z ∈ Cycle.trace γ, z ∉ Cycle.trace Γ) →
      (∀ k : Fin n, poles k ∉ Cycle.trace Γ) →
      Cycle.integral (fun s ↦ f s * cauchyTransformCycle γ w s) Γ -
        Cycle.integral (fun s ↦ f s * simplePoleRat C₀ poles res s) Γ =
      Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
        simplePoleRat C₀ poles res s)) Γ := by
    intro Γ hΓU hγΓ hpΓ
    have hfΓ : ContinuousOn f (Cycle.trace Γ) := hf.continuousOn.mono (Cycle.isIn_iff.mp hΓU)
    have hcΓ : ContinuousOn (cauchyTransformCycle γ w) (Cycle.trace Γ) :=
      continuousOn_cauchyTransformCycle hw fun s hs hmem ↦ hγΓ s hmem hs
    have hrΓ : ContinuousOn (simplePoleRat C₀ poles res) (Cycle.trace Γ) :=
      continuousOn_simplePoleRat C₀ hpΓ
    rw [← Cycle.integral_sub (f := fun s ↦ f s * cauchyTransformCycle γ w s)
      (g := fun s ↦ f s * simplePoleRat C₀ poles res s) (hfΓ.mul hcΓ) (hfΓ.mul hrΓ)]
    exact Cycle.integral_congr fun s _ ↦ (mul_sub (f s) _ _).symm
  have hrem : Cycle.integral (fun z ↦ f z * w z) γ - quadratureSum f poles res =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
            simplePoleRat C₀ poles res s)) Γ_out -
          Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
            simplePoleRat C₀ poles res s)) Γ_in) := by
    rw [closed_contour_two_cycle_representation hU hf hw h_in h_out hnull hdisj hwind,
      ← inv_two_pi_I_mul_cycleIntegral_simplePoleRat_eq_quadratureSum hU hf
        (isIn_sub h_in h_out) hnull hp_sub hwp (C₀ := C₀),
      ← mul_sub]
    congr 1
    rw [map_sub, map_sub, sub_sub_sub_comm,
      hsub_eq h_out (fun z hz ↦ (hdisj z hz).2) hp_out,
      hsub_eq h_in (fun z hz ↦ (hdisj z hz).1) hp_in]
  rw [hrem, norm_mul, norm_inv_two_pi_I]
  have hbd : ∀ {Γ : Cycle} {ε M : ℝ},
      (∀ s ∈ Cycle.trace Γ,
        ‖cauchyTransformCycle γ w s - simplePoleRat C₀ poles res s‖ ≤ ε) →
      (∀ s ∈ Cycle.trace Γ, ‖f s‖ ≤ M) →
      ‖Cycle.integral (fun s ↦ f s * (cauchyTransformCycle γ w s -
        simplePoleRat C₀ poles res s)) Γ‖ ≤ ε * cycleLength Γ * M := by
    intro Γ ε M hε hM
    refine (norm_cycleIntegral_le_cycleLength_mul (M := M * ε) fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul (hM s hs) (hε s hs) (norm_nonneg _)
        ((norm_nonneg _).trans (hM s hs))).trans_eq (by ring)
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [add_comm (ε_in * cycleLength Γ_in * M_in)]
  exact add_le_add (hbd hε_out hM_out) (hbd hε_in hM_in)

/-- Concrete non-degenerate annular non-vacuity witness on `U = {0}ᶜ` with `f(z) = z⁻¹`,
`\gamma = C(0, 1)`, constant weight `w(z) = (2\pi i)^{-1}`, `\Gamma_{\mathrm{in}} = C(0, 1/2)`,
and `\Gamma_{\mathrm{out}} = C(0, 2)`: the outer circle is not null-homologous in `{0}ᶜ`, the
annular difference `\Gamma_{\mathrm{out}} - \Gamma_{\mathrm{in}}` is null-homologous in `{0}ᶜ`,
and both sides of `closed_contour_two_cycle_representation` equal `1`. -/
theorem closed_contour_annular_witness :
    Cycle.integral (fun z : ℂ ↦ z⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (circleCycle 0 1) = 1 ∧
      (circleCycle 0 2 - circleCycle 0 (1 / 2)).IsNullHomologous ({0}ᶜ : Set ℂ) ∧
      ¬ (circleCycle 0 2).IsNullHomologous ({0}ᶜ : Set ℂ) ∧
      Cycle.integral (fun z : ℂ ↦ z⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (circleCycle 0 1) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Cycle.integral
            (fun s : ℂ ↦
              s⁻¹ * cauchyTransformCycle (circleCycle 0 1)
                (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s)
            (circleCycle 0 2 - circleCycle 0 (1 / 2)) ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral
          (fun s : ℂ ↦
            s⁻¹ * cauchyTransformCycle (circleCycle 0 1)
              (fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) s)
          (circleCycle 0 2 - circleCycle 0 (1 / 2)) = 1 := by
  have h0_not_mem : (0 : ℂ) ∉ Cycle.trace (circleCycle 0 1) := by
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero, norm_zero]
    norm_num
  have h1 : Cycle.integral (fun z : ℂ ↦ z⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
      (circleCycle 0 1) = 1 := by
    have hw1 : Cycle.windingNumber (0 : ℂ) (circleCycle 0 1) = 1 :=
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)
    rw [Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle 0 1) h0_not_mem] at hw1
    have hsmul := Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      (fun z : ℂ ↦ (z - 0)⁻¹) (circleCycle 0 1)
    simp only [smul_eq_mul] at hsmul
    have hcongr : Cycle.integral (fun z : ℂ ↦ z⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
        (circleCycle 0 1) =
        Cycle.integral (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (z - 0)⁻¹)
          (circleCycle 0 1) :=
      Cycle.integral_congr fun z _ ↦ by rw [sub_zero, mul_comm]
    rw [hcongr, hsmul]
    exact hw1
  have h2 : (circleCycle 0 2 - circleCycle 0 (1 / 2)).IsNullHomologous ({0}ᶜ : Set ℂ) := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz
    have hz0 : z = 0 := by simpa using hz
    subst hz0
    rw [map_sub, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num),
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num), sub_self]
  have h3 : ¬ (circleCycle 0 2).IsNullHomologous ({0}ᶜ : Set ℂ) := by
    intro hnull
    rw [Cycle.isNullHomologous_iff] at hnull
    have h0 := hnull 0 (by simp)
    rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)] at h0
    exact one_ne_zero h0
  have h_in : (circleCycle 0 (1 / 2)).IsIn ({0}ᶜ : Set ℂ) := by
    rw [Cycle.isIn_iff]
    intro z hz h0
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero] at hz
    have hz0 : z = 0 := by simpa using h0
    rw [hz0, norm_zero] at hz
    norm_num at hz
  have h_out : (circleCycle 0 2).IsIn ({0}ᶜ : Set ℂ) := by
    rw [Cycle.isIn_iff]
    intro z hz h0
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero] at hz
    have hz0 : z = 0 := by simpa using h0
    rw [hz0, norm_zero] at hz
    norm_num at hz
  have hdisj : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      z ∉ Cycle.trace (circleCycle 0 (1 / 2)) ∧ z ∉ Cycle.trace (circleCycle 0 2) := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hz
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmem
      linarith
    · rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmem
      linarith
  have hwind : ∀ z ∈ Cycle.trace (circleCycle 0 1),
      Cycle.windingNumber z (circleCycle 0 (1 / 2)) = 0 ∧
        Cycle.windingNumber z (circleCycle 0 2) = 1 := by
    intro z hz
    rw [Cycle.trace_circleCycle, mem_sphere_iff_norm, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1)] at hz
    have hdist : dist z 0 = 1 := by simpa [dist_zero_right] using hz
    exact ⟨Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num) (by linarith),
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by linarith)⟩
  have h4 := closed_contour_two_cycle_representation (U := ({0}ᶜ : Set ℂ))
    isOpen_compl_singleton differentiableOn_inv
    (γ := circleCycle 0 1) (w := fun _ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹)
    continuousOn_const h_in h_out h2 hdisj hwind
  exact ⟨h1, h2, h3, h4, h4.symm.trans h1⟩

end Papers.arxiv_2507_14971

end

