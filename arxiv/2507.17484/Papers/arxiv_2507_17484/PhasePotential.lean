module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Negative Entropy and General Variational Phase-Diagram Helpers

This module provides the shared scalar variational infrastructure under standard Lean axioms for
the phase diagrams and analyticity theory of exponential random graph models in
`arXiv:2507.17484v1`:

1. **Binary negative entropy**: `binaryNegEntropy` and its exact relation to `Real.binEntropy`,
   boundary/midpoint evaluations, symmetry, strict convexity, first and second derivatives on
   `(0, 1)`, and real-analyticity on `(0, 1)`.
2. **General one-dimensional variational helpers**: boundary exclusion for maximizers of
   `P u - (1 / 2) * binaryNegEntropy u`, logistic inversion, general stationarity and curvature
   criteria (`genObj`, `genPsi`, `genW`), subcritical/critical strict concavity and uniqueness, the
   unimodal supercritical coexistence theorem, parametric stability of unique nondegenerate
   maximizers, closed-graph continuity, and the shear-form analytic implicit function theorem.
3. **Scalar variational objectives**: `scalarObj`, `variationalFreeEnergy`, `scalarObj3p`, and
   `variationalFreeEnergy3p`, with interiority and logistic fixed-point equations for maximizers.

## Main declarations

- `Papers.arxiv_2507_17484.binaryNegEntropy`, `Papers.arxiv_2507_17484.scalarObj`,
  `Papers.arxiv_2507_17484.variationalFreeEnergy`, `Papers.arxiv_2507_17484.scalarObj3p`,
  `Papers.arxiv_2507_17484.variationalFreeEnergy3p`
- `Papers.arxiv_2507_17484.analyticAt_section_of_shear`,
  `Papers.arxiv_2507_17484.existsUnique_coexistence_of_unimodal`,
  `Papers.arxiv_2507_17484.eventually_uniq_nondegen_and_continuousAt`,
  `Papers.arxiv_2507_17484.continuousWithinAt_of_isClosed_graph`

## Source correspondence

- Equations `\eqref{free_energy}` and `\eqref{FixPointEq}` -> `variationalFreeEnergy`,
  `isFixedPoint_of_isMaxOn_scalarObj`
- Equations `\eqref{free_energybis}` and `\eqref{ustar_ext}` -> `variationalFreeEnergy3p`,
  `isFixedPoint_of_isMaxOn_scalarObj3p`
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2507_17484

/-! ### 1. Binary Negative Entropy -/

/-- Binary negative entropy `I(u) = u log u + (1 - u) log (1 - u)`. -/
def binaryNegEntropy (u : ℝ) : ℝ :=
  u * Real.log u + (1 - u) * Real.log (1 - u)

/-- Definitional unfolding of `binaryNegEntropy`. -/
theorem binaryNegEntropy_def (u : ℝ) :
    binaryNegEntropy u = u * Real.log u + (1 - u) * Real.log (1 - u) := by
  rfl

/-- `binaryNegEntropy` agrees everywhere with `-Real.binEntropy`. -/
theorem binaryNegEntropy_eq_neg_binEntropy (u : ℝ) :
    binaryNegEntropy u = -Real.binEntropy u := by
  rw [binaryNegEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- At `u = 0`, `binaryNegEntropy 0 = 0`. -/
@[simp, grind =]
theorem binaryNegEntropy_zero : binaryNegEntropy 0 = 0 := by
  simp [binaryNegEntropy]

/-- At `u = 1`, `binaryNegEntropy 1 = 0`. -/
@[simp, grind =]
theorem binaryNegEntropy_one : binaryNegEntropy 1 = 0 := by
  simp [binaryNegEntropy]

/-- At `u = 2⁻¹`, `binaryNegEntropy 2⁻¹ = -log 2`. -/
@[simp, grind =]
theorem binaryNegEntropy_two_inv : binaryNegEntropy (2⁻¹) = -Real.log 2 := by
  rw [binaryNegEntropy_eq_neg_binEntropy, Real.binEntropy_two_inv]

/-- At `u = 1 / 2`, `binaryNegEntropy (1 / 2) = -log 2`. -/
theorem binaryNegEntropy_half : binaryNegEntropy (1 / 2) = -Real.log 2 := by
  rw [one_div, binaryNegEntropy_two_inv]

/-- Symmetry `I(1 - u) = I(u)`. -/
@[simp, grind =]
theorem binaryNegEntropy_one_sub (u : ℝ) :
    binaryNegEntropy (1 - u) = binaryNegEntropy u := by
  rw [binaryNegEntropy_eq_neg_binEntropy, Real.binEntropy_one_sub,
    ← binaryNegEntropy_eq_neg_binEntropy]

/-- `binaryNegEntropy` is nonpositive on `[0, 1]`. -/
theorem binaryNegEntropy_nonpos {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    binaryNegEntropy u ≤ 0 := by
  rw [binaryNegEntropy_eq_neg_binEntropy]
  linarith [Real.binEntropy_nonneg hu.1 hu.2]

/-- `binaryNegEntropy` is bounded below by `-log 2` everywhere. -/
theorem neg_log_two_le_binaryNegEntropy (u : ℝ) :
    -Real.log 2 ≤ binaryNegEntropy u := by
  rw [binaryNegEntropy_eq_neg_binEntropy]
  linarith [Real.binEntropy_le_log_two (p := u)]

/-- Global continuity of `binaryNegEntropy`. -/
@[fun_prop]
theorem continuous_binaryNegEntropy : Continuous binaryNegEntropy := by
  have h : binaryNegEntropy = fun u ↦ -Real.binEntropy u :=
    funext binaryNegEntropy_eq_neg_binEntropy
  rw [h]
  exact Real.binEntropy_continuous.neg

/-- Continuity of `binaryNegEntropy` on `[0, 1]`. -/
theorem continuousOn_binaryNegEntropy : ContinuousOn binaryNegEntropy (Set.Icc 0 1) :=
  continuous_binaryNegEntropy.continuousOn

/-- Strict convexity of `binaryNegEntropy` on `[0, 1]`. -/
theorem strictConvexOn_binaryNegEntropy : StrictConvexOn ℝ (Set.Icc 0 1) binaryNegEntropy := by
  have h : binaryNegEntropy = -Real.binEntropy := funext binaryNegEntropy_eq_neg_binEntropy
  rw [h]
  exact Real.strictConcave_binEntropy.neg

/-- First derivative of `binaryNegEntropy` on `(0, 1)`: `I'(u) = log (u / (1 - u))`. -/
theorem hasDerivAt_binaryNegEntropy {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt binaryNegEntropy (Real.log (u / (1 - u))) u := by
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : u ≠ 1 := hu.2.ne
  have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have h : binaryNegEntropy = fun x ↦ -Real.binEntropy x :=
    funext binaryNegEntropy_eq_neg_binEntropy
  rw [h, Real.log_div hu0 h1u]
  convert (Real.hasDerivAt_binEntropy hu0 hu1).neg using 1
  ring

/-- `deriv binaryNegEntropy u = log (u / (1 - u))` for `u ∈ (0, 1)`. -/
theorem deriv_binaryNegEntropy {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv binaryNegEntropy u = Real.log (u / (1 - u)) :=
  (hasDerivAt_binaryNegEntropy hu).deriv

/-- Derivative of the logit function `u ↦ log (u / (1 - u))` on `(0, 1)`. -/
theorem hasDerivAt_logit {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ Real.log (x / (1 - x))) (1 / (u * (1 - u))) u := by
  have hu0 : u ≠ 0 := hu.1.ne'
  have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have h_eq : (fun x ↦ Real.log (x / (1 - x))) =ᶠ[𝓝 u]
      (fun x ↦ Real.log x - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact Real.log_div hx.1.ne' (sub_pos.2 hx.2).ne'
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have h2 := hsub.log h1u
  convert h1.sub h2 using 1
  field_simp
  ring

/-- Second derivative of `binaryNegEntropy` on `(0, 1)`: `I''(u) = 1 / (u * (1 - u))`. -/
theorem deriv_deriv_binaryNegEntropy {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (deriv binaryNegEntropy) u = 1 / (u * (1 - u)) := by
  have h_eq : deriv binaryNegEntropy =ᶠ[𝓝 u] (fun x ↦ Real.log (x / (1 - x))) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact deriv_binaryNegEntropy hx
  exact (h_eq.deriv_eq).trans (hasDerivAt_logit hu).deriv

/-- Real-analyticity of `binaryNegEntropy` at every point of `(0, 1)`. -/
theorem analyticAt_binaryNegEntropy {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    AnalyticAt ℝ binaryNegEntropy u := by
  have h1u : 0 < 1 - u := sub_pos.2 hu.2
  unfold binaryNegEntropy
  exact (analyticAt_id.mul (analyticAt_id.log hu.1)).add
    ((analyticAt_const.sub analyticAt_id).mul ((analyticAt_const.sub analyticAt_id).log h1u))

/-! ### 2. General One-Dimensional Variational and Implicit-Function Helpers -/

/-- A function `P u - (1 / 2) * binaryNegEntropy u` with `P` differentiable at `0` cannot attain a
maximum on `[0, b]` (for `0 < b ≤ 1`) at `u = 0`. -/
private theorem not_isMaxOn_zero_sub_half_entropy {P : ℝ → ℝ} {b : ℝ}
    (hP : DifferentiableAt ℝ P 0) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ¬ IsMaxOn (fun u ↦ P u - (1 / 2) * binaryNegEntropy u) (Set.Icc 0 b) 0 := by
  intro hmax
  have hderiv := hP.hasDerivAt.tendsto_slope_zero_right
  have hslope : ∀ᶠ u in 𝓝[>] (0 : ℝ), deriv P 0 - 1 < u⁻¹ • (P (0 + u) - P 0) :=
    hderiv.eventually (Ioi_mem_nhds (sub_lt_self (deriv P 0) zero_lt_one))
  have hlog : ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.log u < 2 * (deriv P 0 - 1) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb0
  obtain ⟨u, ⟨hu0, hub⟩, hsl, hlg⟩ := (hmem.and (hslope.and hlog)).exists
  rw [zero_add, smul_eq_mul, lt_inv_mul_iff₀ hu0] at hsl
  have hu1 : u < 1 := hub.trans_le hb1
  have h1u_pos : 0 < 1 - u := sub_pos.2 hu1
  have h1u_log : Real.log (1 - u) < 0 := Real.log_neg h1u_pos (by linarith)
  have hle : P u - (1 / 2) * binaryNegEntropy u ≤ P 0 - (1 / 2) * binaryNegEntropy 0 :=
    hmax ⟨hu0.le, hub.le⟩
  rw [binaryNegEntropy_zero, mul_zero, sub_zero, binaryNegEntropy_def] at hle
  have h1u_prod : (1 - u) * Real.log (1 - u) < 0 := mul_neg_of_pos_of_neg h1u_pos h1u_log
  have hu_prod : u * Real.log u < 2 * (deriv P 0 - 1) * u := by nlinarith
  linarith

/-- Symmetrically, `P u - (1 / 2) * binaryNegEntropy u` with `P` differentiable at `1` cannot
attain a maximum on `[a, 1]` (for `0 ≤ a < 1`) at `u = 1`. -/
private theorem not_isMaxOn_one_sub_half_entropy {P : ℝ → ℝ} {a : ℝ}
    (hP : DifferentiableAt ℝ P 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ¬ IsMaxOn (fun u ↦ P u - (1 / 2) * binaryNegEntropy u) (Set.Icc a 1) 1 := by
  intro hmax
  have hsub : DifferentiableAt ℝ (fun v : ℝ ↦ 1 - v) 0 :=
    (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
  have hP0 : DifferentiableAt ℝ P ((fun v : ℝ ↦ 1 - v) 0) := by simpa using hP
  have hQ : DifferentiableAt ℝ (fun v ↦ P (1 - v)) 0 := hP0.comp 0 hsub
  refine not_isMaxOn_zero_sub_half_entropy hQ (sub_pos.2 ha1) (by linarith) ?_
  intro v hv
  have hv_mem : 1 - v ∈ Set.Icc a 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  simpa [binaryNegEntropy_one_sub] using hmax hv_mem

/-- Logistic inversion identity: on `(0, 1)`, `log (u / (1 - u)) = x` iff
`exp x / (1 + exp x) = u`. -/
theorem logit_eq_iff {u x : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Real.log (u / (1 - u)) = x ↔ Real.exp x / (1 + Real.exp x) = u := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.2 hu.2
  have hdiv : 0 < u / (1 - u) := div_pos hu0 h1u
  have hexp1 : 0 < 1 + Real.exp x := by positivity
  constructor
  · intro h
    have hexp : u / (1 - u) = Real.exp x := by
      rw [← h, Real.exp_log hdiv]
    rw [div_eq_iff h1u.ne'] at hexp
    rw [div_eq_iff hexp1.ne']
    linarith
  · intro h
    rw [div_eq_iff hexp1.ne'] at h
    have hexp : u / (1 - u) = Real.exp x := by
      rw [div_eq_iff h1u.ne']
      linarith
    rw [hexp, Real.log_exp]

/-- Any maximizer of `P u - (1 / 2) * binaryNegEntropy u` on `[0, 1]` lies in `(0, 1)`, attains the
supremum, and satisfies `log (u / (1 - u)) = 2 * deriv P u`. -/
theorem mem_Ioo_and_logit_of_isMaxOn {P : ℝ → ℝ} (hP : Differentiable ℝ P) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (fun x ↦ P x - (1 / 2) * binaryNegEntropy x) (Set.Icc 0 1) u) :
    u ∈ Set.Ioo 0 1 ∧
      P u - (1 / 2) * binaryNegEntropy u =
        sSup ((fun x ↦ P x - (1 / 2) * binaryNegEntropy x) '' Set.Icc 0 1) ∧
      Real.log (u / (1 - u)) = 2 * deriv P u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact not_isMaxOn_zero_sub_half_entropy (hP 0) zero_lt_one le_rfl hmax
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact not_isMaxOn_one_sub_half_entropy (hP 1) le_rfl zero_lt_one hmax
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  have hcont : ContinuousOn (fun x ↦ P x - (1 / 2) * binaryNegEntropy x) (Set.Icc 0 1) :=
    hP.continuous.continuousOn.sub (continuousOn_const.mul continuousOn_binaryNegEntropy)
  have hsup : P u - (1 / 2) * binaryNegEntropy u =
      sSup ((fun x ↦ P x - (1 / 2) * binaryNegEntropy x) '' Set.Icc 0 1) := by
    apply le_antisymm
    · exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove (mem_image_of_mem _ hu)
    · exact csSup_le (Nonempty.image _ ⟨u, hu⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
  have hd : HasDerivAt (fun x ↦ P x - (1 / 2) * binaryNegEntropy x)
      (deriv P u - (1 / 2) * Real.log (u / (1 - u))) u :=
    (hP u).hasDerivAt.sub ((hasDerivAt_binaryNegEntropy hu_ioo).const_mul (1 / 2))
  have hloc : IsLocalMax (fun x ↦ P x - (1 / 2) * binaryNegEntropy x) u :=
    hmax.isLocalMax (Icc_mem_nhds hu_ioo.1 hu_ioo.2)
  have hzero : deriv P u - (1 / 2) * Real.log (u / (1 - u)) = 0 := hloc.hasDerivAt_eq_zero hd
  exact ⟨hu_ioo, hsup, by linarith⟩

/-- Shear-form analytic implicit function theorem on `E × ℝ`: for `(x, u) ↦ (x, Ψ (x, u))` with
invertible vertical derivative `s ≠ 0`, any continuous section `v : E × ℝ → ℝ` satisfying
`v (x₀, Ψ (x₀, u₀)) = u₀` and `Ψ (p.1, v p) = p.2` near `(x₀, Ψ (x₀, u₀))` is `AnalyticAt ℝ`. -/
theorem analyticAt_section_of_shear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ψ : E × ℝ → ℝ} {x₀ : E} {u₀ s : ℝ} {L : E →L[ℝ] ℝ}
    (hΨ_an : AnalyticAt ℝ Ψ (x₀, u₀))
    (hΨ_fd : HasFDerivAt Ψ (L.coprod (s • ContinuousLinearMap.id ℝ ℝ)) (x₀, u₀))
    (hs : s ≠ 0) {v : E × ℝ → ℝ} (hv0 : v (x₀, Ψ (x₀, u₀)) = u₀)
    (hv_cont : ContinuousAt v (x₀, Ψ (x₀, u₀)))
    (hv_eq : ∀ᶠ p in 𝓝 (x₀, Ψ (x₀, u₀)), Ψ (p.1, v p) = p.2) :
    AnalyticAt ℝ v (x₀, Ψ (x₀, u₀)) := by
  let Φ : E × ℝ → E × ℝ := fun z ↦ (z.1, Ψ z)
  let A : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod (L.coprod (s • ContinuousLinearMap.id ℝ ℝ))
  let B : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      (s⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ - L.comp (ContinuousLinearMap.fst ℝ E ℝ)))
  have hAB : Function.LeftInverse B A := by
    intro ⟨dx, du⟩
    ext
    · rfl
    · simp [A, B, hs]
  have hBA : Function.RightInverse B A := by
    intro ⟨dx, dy⟩
    ext
    · rfl
    · change L dx + s * (s⁻¹ * (dy - L dx)) = dy
      calc L dx + s * (s⁻¹ * (dy - L dx))
          = L dx + s * s⁻¹ * (dy - L dx) := by ring
        _ = dy := by rw [mul_inv_cancel₀ hs]; ring
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.equivOfInverse A B hAB hBA
  have hΦ_an : AnalyticAt ℝ Φ (x₀, u₀) :=
    ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt (x₀, u₀)).prod hΨ_an
  have hΦ_fd : HasFDerivAt Φ (e : (E × ℝ) →L[ℝ] (E × ℝ)) (x₀, u₀) := by
    change HasFDerivAt Φ A (x₀, u₀)
    exact (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hΨ_fd
  have hΦ_strict : HasStrictFDerivAt Φ (e : (E × ℝ) →L[ℝ] (E × ℝ)) (x₀, u₀) := by
    rcases hΦ_an with ⟨p_ser, hp_ser⟩
    have h1 := hp_ser.hasStrictFDerivAt
    rwa [h1.hasFDerivAt.unique hΦ_fd] at h1
  let R := hΦ_strict.toOpenPartialHomeomorph Φ
  have hmem_src : (x₀, u₀) ∈ R.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hsymm_an : AnalyticAt ℝ R.symm (x₀, Ψ (x₀, u₀)) :=
    R.analyticAt_symm' hmem_src
      (by simpa [R, hΦ_strict.toOpenPartialHomeomorph_coe] using hΦ_an)
      (by simpa [R, hΦ_strict.toOpenPartialHomeomorph_coe] using hΦ_fd.fderiv)
  have hv_an_model : AnalyticAt ℝ (fun p : E × ℝ ↦ (R.symm p).2) (x₀, Ψ (x₀, u₀)) :=
    ((ContinuousLinearMap.snd ℝ E ℝ).analyticAt (R.symm (x₀, Ψ (x₀, u₀)))).comp hsymm_an
  refine hv_an_model.congr ?_
  have hsec_cont : ContinuousAt (fun p : E × ℝ ↦ (p.1, v p)) (x₀, Ψ (x₀, u₀)) :=
    continuousAt_fst.prodMk hv_cont
  have hsec_src : ∀ᶠ p in 𝓝 (x₀, Ψ (x₀, u₀)), (p.1, v p) ∈ R.source := by
    refine hsec_cont.eventually (R.open_source.mem_nhds ?_)
    simpa [hv0] using hmem_src
  filter_upwards [hsec_src, hv_eq] with p hp_src hp_eq
  have hRp : R (p.1, v p) = p := by
    rw [hΦ_strict.toOpenPartialHomeomorph_coe]
    exact Prod.ext rfl hp_eq
  have hleft := R.left_inv hp_src
  rw [hRp] at hleft
  exact congrArg Prod.snd hleft

/-- Strict monotonicity on `[a, b]` when the derivative is strictly positive on `(a, b)` away from
at most one point `x₀`. -/
theorem strictMonoOn_Icc_of_deriv_pos_off_pt {f : ℝ → ℝ} {a b : ℝ} (x₀ : ℝ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, x ≠ x₀ → 0 < deriv f x) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : ∀ u v, a ≤ u → v ≤ b → u < v → (∀ t ∈ Set.Ioo u v, t ≠ x₀) → f u < f v := by
    intro u v hau hvb huv hne
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      (hf.mono (Icc_subset_Icc hau hvb)) ?_ (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv
    intro t ht
    rw [interior_Icc] at ht
    exact hd t ⟨hau.trans_lt ht.1, ht.2.trans_le hvb⟩ (hne t ht)
  rcases le_or_gt y x₀ with hy0 | h0y
  · exact hsub x y hx.1 hy.2 hxy (fun t ht ↦ (ht.2.trans_le hy0).ne)
  · rcases le_or_gt x₀ x with h0x | hx0
    · exact hsub x y hx.1 hy.2 hxy (fun t ht ↦ (h0x.trans_lt ht.1).ne')
    · exact (hsub x x₀ hx.1 (h0y.le.trans hy.2) hx0 (fun t ht ↦ ht.2.ne)).trans
        (hsub x₀ y (hx.1.trans hx0.le) hy.2 h0y (fun t ht ↦ ht.1.ne'))

/-- Strict antitonicity on `[a, b]` when the derivative is strictly negative on `(a, b)` away from
at most one point `x₀`. -/
theorem strictAntiOn_Icc_of_deriv_neg_off_pt {f : ℝ → ℝ} {a b : ℝ} (x₀ : ℝ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, x ≠ x₀ → deriv f x < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  have hmono : StrictMonoOn (-f) (Set.Icc a b) := by
    refine strictMonoOn_Icc_of_deriv_pos_off_pt x₀ hf.neg (fun x hx hne ↦ ?_)
    have hd_f : deriv (-f) x = -deriv f x := deriv.neg
    rw [hd_f]
    linarith [hd x hx hne]
  intro x hx y hy hxy
  exact neg_lt_neg_iff.1 (hmono hx hy hxy)

/-- Strict monotonicity on `(a, b)` from strict positivity of the derivative away from `x₀`. -/
theorem strictMonoOn_Ioo_of_deriv_pos_off_pt {f : ℝ → ℝ} {a b : ℝ} (x₀ : ℝ)
    (hf : ContinuousOn f (Set.Ioo a b))
    (hd : ∀ x ∈ Set.Ioo a b, x ≠ x₀ → 0 < deriv f x) :
    StrictMonoOn f (Set.Ioo a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Ioo a b := fun t ht ↦ ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  exact strictMonoOn_Icc_of_deriv_pos_off_pt x₀ (hf.mono hsub)
    (fun t ht hne ↦ hd t (hsub (Ioo_subset_Icc_self ht)) hne)
    (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy

/-- General one-parameter scalar potential `(1 / 2) * (g u + c * u - binaryNegEntropy u)`. -/
def genObj (g : ℝ → ℝ) (c u : ℝ) : ℝ :=
  (1 / 2) * (g u + c * u - binaryNegEntropy u)

theorem genObj_def (g : ℝ → ℝ) (c u : ℝ) :
    genObj g c u = (1 / 2) * (g u + c * u - binaryNegEntropy u) := by rfl

/-- Stationarity gap `log (u / (1 - u)) - g' u`. -/
def genPsi (g' : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log (u / (1 - u)) - g' u

theorem genPsi_def (g' : ℝ → ℝ) (u : ℝ) :
    genPsi g' u = Real.log (u / (1 - u)) - g' u := by rfl

/-- Normalized curvature function `u * (1 - u) * g'' u`. -/
def genW (g'' : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * (1 - u) * g'' u

theorem genW_def (g'' : ℝ → ℝ) (u : ℝ) :
    genW g'' u = u * (1 - u) * g'' u := by rfl

theorem hasDerivAt_genObj {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (c : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (genObj g c) ((1 / 2) * (c - genPsi g' u)) u := by
  have h1 : HasDerivAt (fun x ↦ g x + c * x - binaryNegEntropy x)
      (g' u + c * 1 - Real.log (u / (1 - u))) u :=
    ((hg u).add ((hasDerivAt_id u).const_mul c)).sub (hasDerivAt_binaryNegEntropy hu)
  have h_eq : genObj g c = fun x ↦ (1 / 2) * (g x + c * x - binaryNegEntropy x) := rfl
  rw [h_eq]
  convert h1.const_mul (1 / 2) using 1
  unfold genPsi; ring

theorem hasDerivAt_genPsi {g' g'' : ℝ → ℝ} (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (genPsi g') ((1 - genW g'' u) / (u * (1 - u))) u := by
  unfold genPsi genW
  have hu0 : u ≠ 0 := hu.1.ne'
  have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  convert (hasDerivAt_logit hu).sub (hg' u) using 1
  field_simp

theorem continuousOn_genPsi {g' : ℝ → ℝ} (hg' : Continuous g') :
    ContinuousOn (genPsi g') (Set.Ioo 0 1) := by
  intro u hu
  unfold genPsi
  have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have hdiv : u / (1 - u) ≠ 0 := div_ne_zero hu.1.ne' h1u
  exact (((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1u).log hdiv).sub
    hg'.continuousAt).continuousWithinAt

theorem mem_Ioo_and_genPsi_eq_of_isMaxOn {g g' : ℝ → ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) {c u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (genObj g c) (Set.Icc 0 1) u) :
    u ∈ Set.Ioo 0 1 ∧ genPsi g' u = c := by
  let P : ℝ → ℝ := fun x ↦ (1 / 2) * (g x + c * x)
  have hP_deriv : ∀ x, HasDerivAt P ((1 / 2) * (g' x + c)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ g y + c * y) (g' x + c * 1) x :=
      (hg x).add ((hasDerivAt_id x).const_mul c)
    change HasDerivAt (fun y ↦ (1 / 2) * (g y + c * y)) ((1 / 2) * (g' x + c)) x
    convert h1.const_mul (1 / 2) using 1
    ring
  have hP_diff : Differentiable ℝ P := fun x ↦ (hP_deriv x).differentiableAt
  have h_eq : genObj g c = fun x ↦ P x - (1 / 2) * binaryNegEntropy x := by
    ext x; unfold genObj P; ring
  rw [h_eq] at hmax
  obtain ⟨hu_ioo, _, hlog⟩ := mem_Ioo_and_logit_of_isMaxOn hP_diff hu hmax
  rw [(hP_deriv u).deriv] at hlog
  exact ⟨hu_ioo, by unfold genPsi; linarith⟩

/-- Subcritical and critical uniqueness: when `genW g'' u < 1` away from at most one point `u₀`,
`genObj g c` is strictly concave on `[0, 1]` and has a unique global maximizer. -/
theorem strictConcaveOn_and_uniq_of_genW_lt_one_off_pt {g g' g'' : ℝ → ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    (u₀ : ℝ) (hW : ∀ u ∈ Set.Ioo 0 1, u ≠ u₀ → genW g'' u < 1) (c : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (genObj g c) ∧
      ∀ u₁ ∈ Set.Icc 0 1, ∀ u₂ ∈ Set.Icc 0 1,
        IsMaxOn (genObj g c) (Set.Icc 0 1) u₁ → IsMaxOn (genObj g c) (Set.Icc 0 1) u₂ →
        u₁ = u₂ := by
  have hg'_cont : Continuous g' := (Differentiable.continuous fun x ↦ (hg' x).differentiableAt)
  have hg_cont : Continuous g := (Differentiable.continuous fun x ↦ (hg x).differentiableAt)
  have hpsi_mono : StrictMonoOn (genPsi g') (Set.Ioo 0 1) := by
    refine strictMonoOn_Ioo_of_deriv_pos_off_pt u₀ (continuousOn_genPsi hg'_cont)
      (fun u hu hne ↦ ?_)
    rw [(hasDerivAt_genPsi hg' hu).deriv]
    exact div_pos (sub_pos.2 (hW u hu hne)) (mul_pos hu.1 (sub_pos.2 hu.2))
  have hderiv_anti : StrictAntiOn (deriv (genObj g c)) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_genObj hg c hx).deriv, (hasDerivAt_genObj hg c hy).deriv]
    linarith [hpsi_mono hx hy hxy]
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) (genObj g c) := by
    refine hderiv_anti.strictConcaveOn_of_deriv (convex_Icc 0 1) ?_
    unfold genObj
    exact continuousOn_const.mul ((hg_cont.continuousOn.add
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_binaryNegEntropy)
  refine ⟨hconc, fun u₁ hu₁ u₂ hu₂ hm₁ hm₂ ↦ ?_⟩
  obtain ⟨hu₁_ioo, hpsi₁⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu₁ hm₁
  obtain ⟨hu₂_ioo, hpsi₂⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu₂ hm₂
  exact hpsi_mono.injOn hu₁_ioo hu₂_ioo (hpsi₁.trans hpsi₂.symm)

/-- Supercritical coexistence theorem for unimodal `genW`: if `genW g''` strictly increases on
`[0, u_m]` from `0` to `genW g'' u_m > 1` and strictly decreases on `[u_m, 1]` to `0`, then there
exist `0 < u₁ < u_m < u₂ < 1` and a unique `c* ∈ (genPsi g' u₂, genPsi g' u₁)` such that:
- at `c = c*`, `genObj g c*` has global maximizers in `(0, u₁)` and in `(u₂, 1)`;
- for `c < c*`, every global maximizer of `genObj g c` on `[0, 1]` is unique and lies in `(0, u₁)`;
- for `c > c*`, every global maximizer of `genObj g c` on `[0, 1]` is unique and lies in `(u₂, 1)`.
-/
theorem existsUnique_coexistence_of_unimodal {g g' g'' : ℝ → ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    (_hg''_cont : Continuous g'') {u_m : ℝ} (hum : u_m ∈ Set.Ioo 0 1)
    (hWm : 1 < genW g'' u_m)
    (hW_mono : StrictMonoOn (genW g'') (Set.Icc 0 u_m))
    (hW_anti : StrictAntiOn (genW g'') (Set.Icc u_m 1)) :
    ∃ u₁ ∈ Set.Ioo 0 u_m, ∃ u₂ ∈ Set.Ioo u_m 1,
      genW g'' u₁ = 1 ∧ genW g'' u₂ = 1 ∧
      ∃ cStar ∈ Set.Ioo (genPsi g' u₂) (genPsi g' u₁),
        (∃ uL ∈ Set.Ioo 0 u₁, ∃ uR ∈ Set.Ioo u₂ 1,
          IsMaxOn (genObj g cStar) (Set.Icc 0 1) uL ∧
          IsMaxOn (genObj g cStar) (Set.Icc 0 1) uR) ∧
        (∀ c < cStar, ∀ u ∈ Set.Icc 0 1, IsMaxOn (genObj g c) (Set.Icc 0 1) u →
          u ∈ Set.Ioo 0 u₁ ∧
          ∀ v ∈ Set.Icc 0 1, IsMaxOn (genObj g c) (Set.Icc 0 1) v → v = u) ∧
        (∀ c > cStar, ∀ u ∈ Set.Icc 0 1, IsMaxOn (genObj g c) (Set.Icc 0 1) u →
          u ∈ Set.Ioo u₂ 1 ∧
          ∀ v ∈ Set.Icc 0 1, IsMaxOn (genObj g c) (Set.Icc 0 1) v → v = u) := by
  have hg'_cont : Continuous g' := Differentiable.continuous fun x ↦ (hg' x).differentiableAt
  have hg_cont : Continuous g := Differentiable.continuous fun x ↦ (hg x).differentiableAt
  have hW_cont : Continuous (genW g'') := by unfold genW; fun_prop
  have hW0 : genW g'' 0 = 0 := by simp [genW]
  have hW1 : genW g'' 1 = 0 := by simp [genW]
  have h1_mem_L : (1 : ℝ) ∈ Set.Icc (genW g'' 0) (genW g'' u_m) := ⟨by linarith, hWm.le⟩
  obtain ⟨u₁, hu₁_icc, hu₁_eq⟩ :=
    intermediate_value_Icc hum.1.le hW_cont.continuousOn h1_mem_L
  have hu₁ : u₁ ∈ Set.Ioo 0 u_m :=
    ⟨lt_of_le_of_ne hu₁_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hu₁_icc.2 (by rintro rfl; linarith)⟩
  have h1_mem_R : (1 : ℝ) ∈ Set.Icc (genW g'' 1) (genW g'' u_m) := ⟨by linarith, hWm.le⟩
  obtain ⟨u₂, hu₂_icc, hu₂_eq⟩ :=
    intermediate_value_Icc' hum.2.le hW_cont.continuousOn h1_mem_R
  have hu₂ : u₂ ∈ Set.Ioo u_m 1 :=
    ⟨lt_of_le_of_ne hu₂_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hu₂_icc.2 (by rintro rfl; linarith)⟩
  have hu₁_ioo : u₁ ∈ Set.Ioo 0 1 := ⟨hu₁.1, hu₁.2.trans hum.2⟩
  have hu₂_ioo : u₂ ∈ Set.Ioo 0 1 := ⟨hum.1.trans hu₂.1, hu₂.2⟩
  have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
  have hW_lt_L : ∀ u ∈ Set.Ioo 0 u₁, genW g'' u < 1 := fun u hu ↦
    hu₁_eq ▸ hW_mono ⟨hu.1.le, (hu.2.trans hu₁.2).le⟩ hu₁_icc hu.2
  have hW_gt_M : ∀ u ∈ Set.Ioo u₁ u₂, 1 < genW g'' u := by
    intro u hu
    rcases le_or_gt u u_m with hum_le | hum_gt
    · exact hu₁_eq ▸ hW_mono hu₁_icc ⟨(hu₁.1.trans hu.1).le, hum_le⟩ hu.1
    · exact hu₂_eq ▸ hW_anti ⟨hum_gt.le, (hu.2.trans hu₂.2).le⟩ hu₂_icc hu.2
  have hW_lt_R : ∀ u ∈ Set.Ioo u₂ 1, genW g'' u < 1 := fun u hu ↦
    hu₂_eq ▸ hW_anti hu₂_icc ⟨(hu₂.1.trans hu.1).le, hu.2.le⟩ hu.1
  have hpsi_cont : ContinuousOn (genPsi g') (Set.Ioo 0 1) := continuousOn_genPsi hg'_cont
  have hpsi_mono_L : StrictMonoOn (genPsi g') (Set.Ioc 0 u₁) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ Set.Ioo 0 1 :=
      fun t ht ↦ ⟨hx.1.trans_le ht.1, (ht.2.trans hy.2).trans_lt hu₁_ioo.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) (hpsi_cont.mono hsub) ?_
      (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
    intro t ht
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Set.Ioo 0 1 := hsub (Ioo_subset_Icc_self ht)
    rw [(hasDerivAt_genPsi hg' ht_ioo).deriv]
    exact div_pos (sub_pos.2 (hW_lt_L t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩))
      (mul_pos ht_ioo.1 (sub_pos.2 ht_ioo.2))
  have hpsi_anti_M : StrictAntiOn (genPsi g') (Set.Icc u₁ u₂) := by
    have hsub : Set.Icc u₁ u₂ ⊆ Set.Ioo 0 1 :=
      fun t ht ↦ ⟨hu₁_ioo.1.trans_le ht.1, ht.2.trans_lt hu₂_ioo.2⟩
    refine strictAntiOn_Icc_of_deriv_neg_off_pt u_m (hpsi_cont.mono hsub) (fun t ht _ ↦ ?_)
    have ht_ioo : t ∈ Set.Ioo 0 1 := hsub (Ioo_subset_Icc_self ht)
    rw [(hasDerivAt_genPsi hg' ht_ioo).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.2 (hW_gt_M t ht))
      (mul_pos ht_ioo.1 (sub_pos.2 ht_ioo.2))
  have hpsi_mono_R : StrictMonoOn (genPsi g') (Set.Ico u₂ 1) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ Set.Ioo 0 1 :=
      fun t ht ↦ ⟨hu₂_ioo.1.trans_le (hx.1.trans ht.1), ht.2.trans_lt hy.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) (hpsi_cont.mono hsub) ?_
      (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
    intro t ht
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Set.Ioo 0 1 := hsub (Ioo_subset_Icc_self ht)
    rw [(hasDerivAt_genPsi hg' ht_ioo).deriv]
    exact div_pos (sub_pos.2 (hW_lt_R t ⟨hx.1.trans_lt ht.1, ht.2.trans hy.2⟩))
      (mul_pos ht_ioo.1 (sub_pos.2 ht_ioo.2))
  have hc_lt : genPsi g' u₂ < genPsi g' u₁ :=
    hpsi_anti_M (left_mem_Icc.2 hu₁₂.le) (right_mem_Icc.2 hu₁₂.le) hu₁₂
  have hJ_cont : ∀ c, ContinuousOn (genObj g c) (Set.Icc 0 1) := fun c ↦ by
    unfold genObj
    exact continuousOn_const.mul ((hg_cont.continuousOn.add
      (continuousOn_const.mul continuousOn_id)).sub continuousOn_binaryNegEntropy)
  have h_le_cmin : ∀ c ≤ genPsi g' u₂, ∀ u ∈ Set.Icc 0 1,
      IsMaxOn (genObj g c) (Set.Icc 0 1) u → u ∈ Set.Ioo 0 u₁ := by
    intro c hc u hu hmax
    obtain ⟨hu_ioo, hpsi_u⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu hmax
    refine ⟨hu_ioo.1, ?_⟩
    by_contra! hu₁_le
    rcases eq_or_lt_of_le hu₁_le with rfl | hu₁_lt
    · linarith
    · rcases lt_or_ge u u₂ with hu_lt₂ | hu₂_le
      · have hgt : genPsi g' u₂ < genPsi g' u :=
          hpsi_anti_M ⟨hu₁_lt.le, hu_lt₂.le⟩ (right_mem_Icc.2 hu₁₂.le) hu_lt₂
        linarith
      · rcases eq_or_lt_of_le hu₂_le with heq2 | hu₂_lt
        · have hanti : StrictAntiOn (genObj g c) (Set.Icc u₁ 1) := by
            refine strictAntiOn_Icc_of_deriv_neg_off_pt u₂ ((hJ_cont c).mono
              (Icc_subset_Icc hu₁_ioo.1.le le_rfl)) (fun t ht hne ↦ ?_)
            have ht_ioo : t ∈ Set.Ioo 0 1 := ⟨hu₁_ioo.1.trans ht.1, ht.2⟩
            rw [(hasDerivAt_genObj hg c ht_ioo).deriv]
            have hpsi_eq2 : genPsi g' u₂ = c := heq2.symm ▸ hpsi_u
            rcases lt_or_gt_of_ne hne with ht_lt | ht_gt
            · have : genPsi g' u₂ < genPsi g' t :=
                hpsi_anti_M ⟨ht.1.le, ht_lt.le⟩ (right_mem_Icc.2 hu₁₂.le) ht_lt
              linarith
            · have : genPsi g' u₂ < genPsi g' t :=
                hpsi_mono_R ⟨le_rfl, hu₂_ioo.2⟩ ⟨ht_gt.le, ht.2⟩ ht_gt
              linarith
          have hlt_val : genObj g c u₂ < genObj g c u₁ :=
            hanti (left_mem_Icc.2 hu₁_ioo.2.le) ⟨hu₁₂.le, hu₂_ioo.2.le⟩ hu₁₂
          have hmax_val : genObj g c u₁ ≤ genObj g c u := hmax ⟨hu₁_ioo.1.le, hu₁_ioo.2.le⟩
          rw [← heq2] at hmax_val
          linarith
        · have hgt : genPsi g' u₂ < genPsi g' u :=
            hpsi_mono_R ⟨le_rfl, hu₂_ioo.2⟩ ⟨hu₂_lt.le, hu_ioo.2⟩ hu₂_lt
          linarith
  have h_ge_cmax : ∀ c ≥ genPsi g' u₁, ∀ u ∈ Set.Icc 0 1,
      IsMaxOn (genObj g c) (Set.Icc 0 1) u → u ∈ Set.Ioo u₂ 1 := by
    intro c hc u hu hmax
    obtain ⟨hu_ioo, hpsi_u⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu hmax
    refine ⟨?_, hu_ioo.2⟩
    by_contra! hu_le₂
    rcases eq_or_lt_of_le hu_le₂ with rfl | hu_lt₂
    · linarith
    · rcases lt_or_ge u₁ u with hu_gt₁ | hu_le₁
      · have hlt : genPsi g' u < genPsi g' u₁ :=
          hpsi_anti_M (left_mem_Icc.2 hu₁₂.le) ⟨hu_gt₁.le, hu_lt₂.le⟩ hu_gt₁
        linarith
      · rcases eq_or_lt_of_le hu_le₁ with heq1 | hu_lt₁
        · have hmono : StrictMonoOn (genObj g c) (Set.Icc 0 u₂) := by
            refine strictMonoOn_Icc_of_deriv_pos_off_pt u₁ ((hJ_cont c).mono
              (Icc_subset_Icc le_rfl hu₂_ioo.2.le)) (fun t ht hne ↦ ?_)
            have ht_ioo : t ∈ Set.Ioo 0 1 := ⟨ht.1, ht.2.trans hu₂_ioo.2⟩
            rw [(hasDerivAt_genObj hg c ht_ioo).deriv]
            have hpsi_eq1 : genPsi g' u₁ = c := heq1 ▸ hpsi_u
            rcases lt_or_gt_of_ne hne with ht_lt | ht_gt
            · have : genPsi g' t < genPsi g' u₁ :=
                hpsi_mono_L ⟨ht.1, ht_lt.le⟩ ⟨hu₁_ioo.1, le_rfl⟩ ht_lt
              linarith
            · have : genPsi g' t < genPsi g' u₁ :=
                hpsi_anti_M (left_mem_Icc.2 hu₁₂.le) ⟨ht_gt.le, ht.2.le⟩ ht_gt
              linarith
          have hlt_val : genObj g c u₁ < genObj g c u₂ :=
            hmono ⟨hu₁_ioo.1.le, hu₁₂.le⟩ (right_mem_Icc.2 hu₂_ioo.1.le) hu₁₂
          have hmax_val : genObj g c u₂ ≤ genObj g c u := hmax ⟨hu₂_ioo.1.le, hu₂_ioo.2.le⟩
          rw [heq1] at hmax_val
          linarith
        · have hlt : genPsi g' u < genPsi g' u₁ :=
            hpsi_mono_L ⟨hu_ioo.1, hu_lt₁.le⟩ ⟨hu₁_ioo.1, le_rfl⟩ hu_lt₁
          linarith
  have h_mid_not_max : ∀ c ∈ Set.Ioo (genPsi g' u₂) (genPsi g' u₁),
      ∀ u ∈ Set.Icc u₁ u₂, ¬ IsMaxOn (genObj g c) (Set.Icc 0 1) u := by
    intro c hc u hu hmax
    have hu01 : u ∈ Set.Icc 0 1 := ⟨hu₁_ioo.1.le.trans hu.1, hu.2.trans hu₂_ioo.2.le⟩
    obtain ⟨_, hpsi_u⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu01 hmax
    have hu_lt₂ : u < u₂ := lt_of_le_of_ne hu.2 (by rintro rfl; linarith [hc.1])
    have hu_gt₁ : u₁ < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith [hc.2])
    have hmono : StrictMonoOn (genObj g c) (Set.Icc u u₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u u₂)
        ((hJ_cont c).mono (Icc_subset_Icc hu01.1 hu₂_ioo.2.le)) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_ioo : t ∈ Set.Ioo 0 1 := ⟨hu01.1.trans_lt ht.1, ht.2.trans hu₂_ioo.2⟩
      rw [(hasDerivAt_genObj hg c ht_ioo).deriv]
      have : genPsi g' t < genPsi g' u :=
        hpsi_anti_M ⟨hu_gt₁.le, hu_lt₂.le⟩ ⟨(hu_gt₁.trans ht.1).le, ht.2.le⟩ ht.1
      linarith
    have hlt_val : genObj g c u < genObj g c u₂ :=
      hmono (left_mem_Icc.2 hu_lt₂.le) (right_mem_Icc.2 hu_lt₂.le) hu_lt₂
    have hmax_val : genObj g c u₂ ≤ genObj g c u := hmax ⟨hu₂_ioo.1.le, hu₂_ioo.2.le⟩
    linarith
  let ML : ℝ → ℝ := fun c ↦ sSup (genObj g c '' Set.Icc 0 u₁)
  let MR : ℝ → ℝ := fun c ↦ sSup (genObj g c '' Set.Icc u₂ 1)
  let Δ : ℝ → ℝ := fun c ↦ MR c - ML c
  have hex_ML : ∀ c, ∃ u ∈ Set.Icc 0 u₁,
      IsMaxOn (genObj g c) (Set.Icc 0 u₁) u ∧ genObj g c u = ML c := by
    intro c
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hu₁_ioo.1.le)
      ((hJ_cont c).mono (Icc_subset_Icc le_rfl hu₁_ioo.2.le))
    have hsup : genObj g c u = ML c := le_antisymm
      (le_csSup (isCompact_Icc.image_of_continuousOn
        ((hJ_cont c).mono (Icc_subset_Icc le_rfl hu₁_ioo.2.le))).bddAbove (mem_image_of_mem _ hu))
      (csSup_le (Nonempty.image _ ⟨u, hu⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    exact ⟨u, hu, hmax, hsup⟩
  have hex_MR : ∀ c, ∃ u ∈ Set.Icc u₂ 1,
      IsMaxOn (genObj g c) (Set.Icc u₂ 1) u ∧ genObj g c u = MR c := by
    intro c
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hu₂_ioo.2.le)
      ((hJ_cont c).mono (Icc_subset_Icc hu₂_ioo.1.le le_rfl))
    have hsup : genObj g c u = MR c := le_antisymm
      (le_csSup (isCompact_Icc.image_of_continuousOn
        ((hJ_cont c).mono (Icc_subset_Icc hu₂_ioo.1.le le_rfl))).bddAbove (mem_image_of_mem _ hu))
      (csSup_le (Nonempty.image _ ⟨u, hu⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    exact ⟨u, hu, hmax, hsup⟩
  have hΔ_bounds : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ →
      (u₂ - u₁) / 2 * (c₂ - c₁) ≤ Δ c₂ - Δ c₁ ∧ Δ c₂ - Δ c₁ ≤ (1 / 2) * (c₂ - c₁) := by
    intro c₁ c₂ hc12
    obtain ⟨vL₁, hvL₁, hmL₁, heqL₁⟩ := hex_ML c₁
    obtain ⟨vL₂, hvL₂, hmL₂, heqL₂⟩ := hex_ML c₂
    obtain ⟨vR₁, hvR₁, hmR₁, heqR₁⟩ := hex_MR c₁
    obtain ⟨vR₂, hvR₂, hmR₂, heqR₂⟩ := hex_MR c₂
    have hdiff : ∀ c d u, genObj g d u - genObj g c u = (d - c) / 2 * u := by
      intro c d u; unfold genObj; ring
    have hR_lo : MR c₁ + (c₂ - c₁) / 2 * vR₁ ≤ MR c₂ := by
      have hv : genObj g c₂ vR₁ ≤ genObj g c₂ vR₂ := hmR₂ hvR₁
      have hd := hdiff c₁ c₂ vR₁
      linarith
    have hR_hi : MR c₂ ≤ MR c₁ + (c₂ - c₁) / 2 * vR₂ := by
      have hv : genObj g c₁ vR₂ ≤ genObj g c₁ vR₁ := hmR₁ hvR₂
      have hd := hdiff c₁ c₂ vR₂
      linarith
    have hL_hi : ML c₂ ≤ ML c₁ + (c₂ - c₁) / 2 * vL₂ := by
      have hv : genObj g c₁ vL₂ ≤ genObj g c₁ vL₁ := hmL₁ hvL₂
      have hd := hdiff c₁ c₂ vL₂
      linarith
    have hL_lo : ML c₁ + (c₂ - c₁) / 2 * vL₁ ≤ ML c₂ := by
      have hv : genObj g c₂ vL₁ ≤ genObj g c₂ vL₂ := hmL₂ hvL₁
      have hd := hdiff c₁ c₂ vL₁
      linarith
    have h_lo_prod : (u₂ - u₁) / 2 * (c₂ - c₁) ≤ (c₂ - c₁) / 2 * (vR₁ - vL₂) := by
      nlinarith [hvR₁.1, hvL₂.2]
    have h_hi_prod : (c₂ - c₁) / 2 * (vR₂ - vL₁) ≤ (1 / 2) * (c₂ - c₁) := by
      nlinarith [hvR₂.2, hvL₁.1]
    exact ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith⟩
  have hΔ_mono : StrictMono Δ := by
    intro c₁ c₂ hc12
    have := (hΔ_bounds hc12.le).1
    nlinarith [hu₁₂]
  have hΔ_cont : Continuous Δ := by
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε, hε, fun d hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases le_total c d with hcd | hdc
    · have hb := hΔ_bounds hcd
      rw [abs_lt] at hd ⊢
      constructor <;> nlinarith [hu₁_ioo.1, hu₂_ioo.2, hu₁₂]
    · have hb := hΔ_bounds hdc
      rw [abs_lt] at hd ⊢
      constructor <;> nlinarith [hu₁_ioo.1, hu₂_ioo.2, hu₁₂]
  have hΔ_cmin : Δ (genPsi g' u₂) < 0 := by
    obtain ⟨uM, huM, hmaxM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hJ_cont (genPsi g' u₂))
    have huM_L : uM ∈ Set.Ioo 0 u₁ := h_le_cmin (genPsi g' u₂) le_rfl uM huM hmaxM
    obtain ⟨vR, hvR, _, heqR⟩ := hex_MR (genPsi g' u₂)
    obtain ⟨vL, _, hmL, heqL⟩ := hex_ML (genPsi g' u₂)
    have hML_ge : genObj g (genPsi g' u₂) uM ≤ ML (genPsi g' u₂) :=
      heqL ▸ hmL ⟨huM_L.1.le, huM_L.2.le⟩
    have hvR01 : vR ∈ Set.Icc 0 1 := ⟨hu₂_ioo.1.le.trans hvR.1, hvR.2⟩
    have hlt_R : genObj g (genPsi g' u₂) vR < genObj g (genPsi g' u₂) uM := by
      refine lt_of_le_of_ne (hmaxM hvR01) (fun heq ↦ ?_)
      have hmR_all : IsMaxOn (genObj g (genPsi g' u₂)) (Set.Icc 0 1) vR :=
        fun x hx ↦ heq.symm ▸ hmaxM hx
      have := (h_le_cmin (genPsi g' u₂) le_rfl vR hvR01 hmR_all).2
      linarith [hvR.1, hu₁₂]
    dsimp [Δ]
    linarith
  have hΔ_cmax : 0 < Δ (genPsi g' u₁) := by
    obtain ⟨uM, huM, hmaxM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hJ_cont (genPsi g' u₁))
    have huM_R : uM ∈ Set.Ioo u₂ 1 := h_ge_cmax (genPsi g' u₁) le_rfl uM huM hmaxM
    obtain ⟨vL, hvL, _, heqL⟩ := hex_ML (genPsi g' u₁)
    obtain ⟨vR, _, hmR, heqR⟩ := hex_MR (genPsi g' u₁)
    have hMR_ge : genObj g (genPsi g' u₁) uM ≤ MR (genPsi g' u₁) :=
      heqR ▸ hmR ⟨huM_R.1.le, huM_R.2.le⟩
    have hvL01 : vL ∈ Set.Icc 0 1 := ⟨hvL.1, hvL.2.trans hu₁_ioo.2.le⟩
    have hlt_L : genObj g (genPsi g' u₁) vL < genObj g (genPsi g' u₁) uM := by
      refine lt_of_le_of_ne (hmaxM hvL01) (fun heq ↦ ?_)
      have hmL_all : IsMaxOn (genObj g (genPsi g' u₁)) (Set.Icc 0 1) vL :=
        fun x hx ↦ heq.symm ▸ hmaxM hx
      have := (h_ge_cmax (genPsi g' u₁) le_rfl vL hvL01 hmL_all).1
      linarith [hvL.2, hu₁₂]
    dsimp [Δ]
    linarith
  obtain ⟨cStar, hcStar_icc, hcStar_eq⟩ := intermediate_value_Icc hc_lt.le hΔ_cont.continuousOn
    ⟨hΔ_cmin.le, hΔ_cmax.le⟩
  have hcStar : cStar ∈ Set.Ioo (genPsi g' u₂) (genPsi g' u₁) :=
    ⟨lt_of_le_of_ne hcStar_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hcStar_icc.2 (by rintro rfl; linarith)⟩
  have hmax_split : ∀ c ∈ Set.Ioo (genPsi g' u₂) (genPsi g' u₁),
      ∀ u ∈ Set.Icc 0 1, IsMaxOn (genObj g c) (Set.Icc 0 1) u →
      u ∈ Set.Ioo 0 u₁ ∪ Set.Ioo u₂ 1 := by
    intro c hc u hu hmax
    obtain ⟨hu_ioo, _⟩ := mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu hmax
    rcases lt_or_ge u u₁ with hlt₁ | hge₁
    · exact Or.inl ⟨hu_ioo.1, hlt₁⟩
    · rcases lt_or_ge u₂ u with hgt₂ | hle₂
      · exact Or.inr ⟨hgt₂, hu_ioo.2⟩
      · exact False.elim (h_mid_not_max c hc u ⟨hge₁, hle₂⟩ hmax)
  refine ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hu₂_eq, cStar, hcStar, ?_, ?_, ?_⟩
  · obtain ⟨uM, huM, hmaxM⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) (hJ_cont cStar)
    obtain ⟨uL, huL, _, heqL⟩ := hex_ML cStar
    obtain ⟨uR, huR, _, heqR⟩ := hex_MR cStar
    have hM_eq : MR cStar = ML cStar := sub_eq_zero.1 hcStar_eq
    have huM_val : genObj g cStar uM ≤ ML cStar := by
      rcases hmax_split cStar hcStar uM huM hmaxM with hL | hR
      · exact le_csSup (isCompact_Icc.image_of_continuousOn
          ((hJ_cont cStar).mono (Icc_subset_Icc le_rfl hu₁_ioo.2.le))).bddAbove
          (mem_image_of_mem _ ⟨hL.1.le, hL.2.le⟩)
      · rw [← hM_eq]
        exact le_csSup (isCompact_Icc.image_of_continuousOn
          ((hJ_cont cStar).mono (Icc_subset_Icc hu₂_ioo.1.le le_rfl))).bddAbove
          (mem_image_of_mem _ ⟨hR.1.le, hR.2.le⟩)
    have huL_max : IsMaxOn (genObj g cStar) (Set.Icc 0 1) uL :=
      fun x hx ↦ (hmaxM hx).trans (huM_val.trans heqL.symm.le)
    have huR_max : IsMaxOn (genObj g cStar) (Set.Icc 0 1) uR :=
      fun x hx ↦ (hmaxM hx).trans (huM_val.trans (hM_eq.symm.trans heqR.symm).le)
    have huL01 : uL ∈ Set.Icc 0 1 := ⟨huL.1, huL.2.trans hu₁_ioo.2.le⟩
    have huR01 : uR ∈ Set.Icc 0 1 := ⟨hu₂_ioo.1.le.trans huR.1, huR.2⟩
    have huL_ioo : uL ∈ Set.Ioo 0 u₁ := by
      rcases hmax_split cStar hcStar uL huL01 huL_max with hL | hR
      · exact hL
      · exfalso; linarith [huL.2, hR.1, hu₁₂]
    have huR_ioo : uR ∈ Set.Ioo u₂ 1 := by
      rcases hmax_split cStar hcStar uR huR01 huR_max with hL | hR
      · exfalso; linarith [huR.1, hL.2, hu₁₂]
      · exact hR
    exact ⟨uL, huL_ioo, uR, huR_ioo, huL_max, huR_max⟩
  · intro c hc u hu hmax
    have hu_L : u ∈ Set.Ioo 0 u₁ := by
      rcases le_or_gt c (genPsi g' u₂) with hle | hgt
      · exact h_le_cmin c hle u hu hmax
      · rcases hmax_split c ⟨hgt, hc.trans hcStar.2⟩ u hu hmax with hL | hR
        · exact hL
        · exfalso
          have hΔ_neg : Δ c < 0 := hcStar_eq ▸ hΔ_mono hc
          obtain ⟨vL, hvL, _, heqL⟩ := hex_ML c
          obtain ⟨_, _, hmR, heqR⟩ := hex_MR c
          have hle_MR : genObj g c u ≤ MR c := heqR ▸ hmR ⟨hR.1.le, hR.2.le⟩
          have hvL01 : vL ∈ Set.Icc 0 1 := ⟨hvL.1, hvL.2.trans hu₁_ioo.2.le⟩
          have hge_ML : ML c ≤ genObj g c u := heqL ▸ hmax hvL01
          dsimp [Δ] at hΔ_neg
          linarith
    refine ⟨hu_L, fun v hv hmv ↦ ?_⟩
    have hv_L : v ∈ Set.Ioo 0 u₁ := by
      rcases le_or_gt c (genPsi g' u₂) with hle | hgt
      · exact h_le_cmin c hle v hv hmv
      · rcases hmax_split c ⟨hgt, hc.trans hcStar.2⟩ v hv hmv with hL | hR
        · exact hL
        · exfalso
          have hΔ_neg : Δ c < 0 := hcStar_eq ▸ hΔ_mono hc
          obtain ⟨vL, hvL, _, heqL⟩ := hex_ML c
          obtain ⟨_, _, hmR, heqR⟩ := hex_MR c
          have hle_MR : genObj g c v ≤ MR c := heqR ▸ hmR ⟨hR.1.le, hR.2.le⟩
          have hvL01 : vL ∈ Set.Icc 0 1 := ⟨hvL.1, hvL.2.trans hu₁_ioo.2.le⟩
          have hge_ML : ML c ≤ genObj g c v := heqL ▸ hmv hvL01
          dsimp [Δ] at hΔ_neg
          linarith
    have hpsi_u := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu hmax).2
    have hpsi_v := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg hv hmv).2
    exact hpsi_mono_L.injOn ⟨hv_L.1, hv_L.2.le⟩ ⟨hu_L.1, hu_L.2.le⟩ (hpsi_v.trans hpsi_u.symm)
  · intro c hc u hu hmax
    have hu_R : u ∈ Set.Ioo u₂ 1 := by
      rcases le_or_gt (genPsi g' u₁) c with hge | hlt
      · exact h_ge_cmax c hge u hu hmax
      · rcases hmax_split c ⟨hcStar.1.trans hc, hlt⟩ u hu hmax with hL | hR
        · exfalso
          have hΔ_pos : 0 < Δ c := hcStar_eq ▸ hΔ_mono hc
          obtain ⟨_, _, hmL, heqL⟩ := hex_ML c
          obtain ⟨vR, hvR, _, heqR⟩ := hex_MR c
          have hle_ML : genObj g c u ≤ ML c := heqL ▸ hmL ⟨hL.1.le, hL.2.le⟩
          have hvR01 : vR ∈ Set.Icc 0 1 := ⟨hu₂_ioo.1.le.trans hvR.1, hvR.2⟩
          have hge_MR : MR c ≤ genObj g c u := heqR ▸ hmax hvR01
          dsimp [Δ] at hΔ_pos
          linarith
        · exact hR
    refine ⟨hu_R, fun v hv hmv ↦ ?_⟩
    have hv_R : v ∈ Set.Ioo u₂ 1 := by
      rcases le_or_gt (genPsi g' u₁) c with hge | hlt
      · exact h_ge_cmax c hge v hv hmv
      · rcases hmax_split c ⟨hcStar.1.trans hc, hlt⟩ v hv hmv with hL | hR
        · exfalso
          have hΔ_pos : 0 < Δ c := hcStar_eq ▸ hΔ_mono hc
          obtain ⟨_, _, hmL, heqL⟩ := hex_ML c
          obtain ⟨vR, hvR, _, heqR⟩ := hex_MR c
          have hle_ML : genObj g c v ≤ ML c := heqL ▸ hmL ⟨hL.1.le, hL.2.le⟩
          have hvR01 : vR ∈ Set.Icc 0 1 := ⟨hu₂_ioo.1.le.trans hvR.1, hvR.2⟩
          have hge_MR : MR c ≤ genObj g c v := heqR ▸ hmv hvR01
          dsimp [Δ] at hΔ_pos
          linarith
        · exact hR
    have hpsi_u := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg hu hmax).2
    have hpsi_v := (mem_Ioo_and_genPsi_eq_of_isMaxOn hg hv hmv).2
    exact hpsi_mono_R.injOn ⟨hv_R.1.le, hv_R.2⟩ ⟨hu_R.1.le, hu_R.2⟩ (hpsi_v.trans hpsi_u.symm)

/-- Parametric stability of a unique nondegenerate global maximizer on `[0, 1]`. -/
theorem eventually_uniq_nondegen_and_continuousAt {E : Type} [PseudoMetricSpace E]
    {P P₁ P₂ : E → ℝ → ℝ} (x₀ : E)
    (hP₁ : ∀ x u, HasDerivAt (P x) (P₁ x u) u)
    (hP₂ : ∀ x u, HasDerivAt (P₁ x) (P₂ x u) u)
    (hP₂_cont : Continuous fun z : E × ℝ ↦ P₂ z.1 z.2)
    {C : ℝ} (hC : 0 < C)
    (hLip : ∀ x, ∀ u ∈ Set.Icc (0 : ℝ) 1, |P x u - P x₀ u| ≤ C * dist x x₀)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 1)
    (huniq₀ : ∀ u ∈ Set.Icc 0 1,
      IsMaxOn (fun t ↦ P x₀ t - (1 / 2) * binaryNegEntropy t) (Set.Icc 0 1) u → u = u₀)
    (hnd₀ : u₀ * (1 - u₀) * (2 * P₂ x₀ u₀) < 1)
    {uSel : E → ℝ} (huSel_mem : ∀ x, uSel x ∈ Set.Icc 0 1)
    (huSel_max : ∀ x, IsMaxOn (fun t ↦ P x t - (1 / 2) * binaryNegEntropy t)
      (Set.Icc 0 1) (uSel x)) :
    uSel x₀ = u₀ ∧ ContinuousAt uSel x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        (∀ u ∈ Set.Icc 0 1,
          IsMaxOn (fun t ↦ P x t - (1 / 2) * binaryNegEntropy t) (Set.Icc 0 1) u → u = uSel x) ∧
        uSel x ∈ Set.Ioo 0 1 ∧ uSel x * (1 - uSel x) * (2 * P₂ x (uSel x)) < 1 := by
  let F : E → ℝ → ℝ := fun x u ↦ P x u - (1 / 2) * binaryNegEntropy u
  have huSel₀ : uSel x₀ = u₀ := huniq₀ (uSel x₀) (huSel_mem x₀) (huSel_max x₀)
  have hu₀_max : IsMaxOn (F x₀) (Set.Icc 0 1) u₀ := huSel₀ ▸ huSel_max x₀
  have h_loc : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      ∀ u ∈ Set.Icc 0 1, IsMaxOn (F x) (Set.Icc 0 1) u → |u - u₀| < ε := by
    intro ε hε
    let K : Set ℝ := Set.Icc 0 1 \ Set.Ioo (u₀ - ε) (u₀ + ε)
    have hK_comp : IsCompact K := isCompact_Icc.diff isOpen_Ioo
    by_cases hK_ne : K.Nonempty
    · have hF₀_cont : ContinuousOn (F x₀) K := by
        refine ((Differentiable.continuous fun t ↦ (hP₁ x₀ t).differentiableAt).continuousOn.sub
          (continuousOn_const.mul continuousOn_binaryNegEntropy)).mono Set.sdiff_subset
      obtain ⟨uK, huK, hmK⟩ := hK_comp.exists_isMaxOn hK_ne hF₀_cont
      have hlt_K : F x₀ uK < F x₀ u₀ := by
        refine lt_of_le_of_ne (hu₀_max huK.1) (fun heq ↦ ?_)
        have hm_all : IsMaxOn (F x₀) (Set.Icc 0 1) uK := fun t ht ↦ heq.symm ▸ hu₀_max ht
        have := huniq₀ uK huK.1 hm_all
        subst this
        exact huK.2 ⟨by linarith, by linarith⟩
      let η : ℝ := (F x₀ u₀ - F x₀ uK) / 3
      have hη : 0 < η := by dsimp [η]; linarith
      filter_upwards [Metric.ball_mem_nhds x₀ (div_pos hη hC)] with x hx u hu hmu
      rw [Metric.mem_ball] at hx
      have hdx : C * dist x x₀ < η := by rwa [lt_div_iff₀' hC] at hx
      by_contra! hge
      have huK_mem : u ∈ K := ⟨hu, fun h_in ↦ by
        have habs : |u - u₀| < ε := abs_sub_lt_iff.2 ⟨by linarith [h_in.2], by linarith [h_in.1]⟩
        linarith⟩
      have h1 : F x u - F x₀ u ≤ C * dist x x₀ := by
        have := hLip x u hu
        dsimp [F]; linarith [le_abs_self (P x u - P x₀ u)]
      have h2 : -(C * dist x x₀) ≤ F x u₀ - F x₀ u₀ := by
        have := hLip x u₀ ⟨hu₀.1.le, hu₀.2.le⟩
        dsimp [F]; linarith [neg_abs_le (P x u₀ - P x₀ u₀)]
      have h3 : F x₀ u ≤ F x₀ uK := hmK huK_mem
      have h4 : F x u₀ ≤ F x u := hmu ⟨hu₀.1.le, hu₀.2.le⟩
      dsimp [η] at hdx
      linarith
    · rw [not_nonempty_iff_eq_empty] at hK_ne
      filter_upwards with x u hu _
      have hu_in : u ∈ Set.Ioo (u₀ - ε) (u₀ + ε) := by
        by_contra hnot
        have : u ∈ K := ⟨hu, hnot⟩
        simp [hK_ne] at this
      exact abs_sub_lt_iff.2 ⟨by linarith [hu_in.2], by linarith [hu_in.1]⟩
  have huSel_cont : ContinuousAt uSel x₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h_loc ε hε)
    refine ⟨r, hr, fun {y} hdist ↦ ?_⟩
    rw [Real.dist_eq, huSel₀]
    exact hball hdist (uSel y) (huSel_mem y) (huSel_max y)
  have hcurv_cont : Continuous fun z : E × ℝ ↦ z.2 * (1 - z.2) * (2 * P₂ z.1 z.2) := by
    have h1 : Continuous fun z : E × ℝ ↦ z.2 * (1 - z.2) :=
      continuous_snd.mul (continuous_const.sub continuous_snd)
    exact h1.mul (continuous_const.mul hP₂_cont)
  have hcurv_open : IsOpen {z : E × ℝ | z.2 * (1 - z.2) * (2 * P₂ z.1 z.2) < 1} :=
    isOpen_lt hcurv_cont continuous_const
  obtain ⟨U, V, hU_open, hV_open, hx₀U, hu₀V, hUV_sub⟩ :=
    isOpen_prod_iff.1 hcurv_open x₀ u₀ hnd₀
  obtain ⟨δ₁, hδ₁, hball_V⟩ := Metric.isOpen_iff.1 hV_open u₀ hu₀V
  let δ : ℝ := min (δ₁ / 2) (min (u₀ / 2) ((1 - u₀) / 2))
  have hδ : 0 < δ := by
    refine lt_min (half_pos hδ₁) (lt_min (half_pos hu₀.1) (half_pos (sub_pos.2 hu₀.2)))
  have hIcc_ioo : Set.Icc (u₀ - δ) (u₀ + δ) ⊆ Set.Ioo 0 1 := by
    intro t ht
    have h1 : δ ≤ u₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_V : Set.Icc (u₀ - δ) (u₀ + δ) ⊆ V := by
    intro t ht
    apply hball_V
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
    rw [abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨huSel₀, huSel_cont, ?_⟩
  filter_upwards [hU_open.mem_nhds hx₀U, h_loc δ hδ] with x hxU hx_loc
  have hconc_x : StrictConcaveOn ℝ (Set.Icc (u₀ - δ) (u₀ + δ)) (F x) := by
    have h_eq : ∀ t, F x t = genObj (fun s ↦ 2 * P x s) 0 t := by
      intro t; dsimp [F, genObj]; ring
    have hg1 : ∀ t, HasDerivAt (fun s ↦ 2 * P x s) (2 * P₁ x t) t :=
      fun t ↦ (hP₁ x t).const_mul 2
    have hg2 : ∀ t, HasDerivAt (fun s ↦ 2 * P₁ x s) (2 * P₂ x t) t :=
      fun t ↦ (hP₂ x t).const_mul 2
    have hanti : StrictAntiOn (deriv (F x)) (interior (Set.Icc (u₀ - δ) (u₀ + δ))) := by
      rw [interior_Icc]
      intro a ha b hb hab
      have hpsi_mono : StrictMonoOn (genPsi (fun s ↦ 2 * P₁ x s)) (Set.Ioo (u₀ - δ) (u₀ + δ)) := by
        refine strictMonoOn_Ioo_of_deriv_pos_off_pt u₀
          ((continuousOn_genPsi (Differentiable.continuous fun s ↦ (hg2 s).differentiableAt)).mono
            (Ioo_subset_Icc_self.trans hIcc_ioo)) (fun t ht _ ↦ ?_)
        have ht_ioo : t ∈ Set.Ioo 0 1 := hIcc_ioo (Ioo_subset_Icc_self ht)
        rw [(hasDerivAt_genPsi hg2 ht_ioo).deriv]
        have ht_nd : t * (1 - t) * (2 * P₂ x t) < 1 :=
          hUV_sub (show (x, t) ∈ U ×ˢ V from ⟨hxU, hIcc_V (Ioo_subset_Icc_self ht)⟩)
        exact div_pos (sub_pos.2 ht_nd) (mul_pos ht_ioo.1 (sub_pos.2 ht_ioo.2))
      have ha_ioo : a ∈ Set.Ioo 0 1 := hIcc_ioo (Ioo_subset_Icc_self ha)
      have hb_ioo : b ∈ Set.Ioo 0 1 := hIcc_ioo (Ioo_subset_Icc_self hb)
      have h_eq' : F x = genObj (fun s ↦ 2 * P x s) 0 := funext h_eq
      rw [h_eq', (hasDerivAt_genObj hg1 0 ha_ioo).deriv, (hasDerivAt_genObj hg1 0 hb_ioo).deriv]
      linarith [hpsi_mono ha hb hab]
    have hF_cont : ContinuousOn (F x) (Set.Icc (u₀ - δ) (u₀ + δ)) :=
      (Differentiable.continuous fun t ↦ (hP₁ x t).differentiableAt).continuousOn.sub
        (continuousOn_const.mul (continuous_binaryNegEntropy.continuousOn))
    exact hanti.strictConcaveOn_of_deriv (convex_Icc _ _) hF_cont
  have huSel_in : uSel x ∈ Set.Icc (u₀ - δ) (u₀ + δ) := by
    have habs := abs_lt.1 (hx_loc (uSel x) (huSel_mem x) (huSel_max x))
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun u hu hmu ↦ ?_, hIcc_ioo huSel_in,
    hUV_sub (show (x, uSel x) ∈ U ×ˢ V from ⟨hxU, hIcc_V huSel_in⟩)⟩
  have hu_in : u ∈ Set.Icc (u₀ - δ) (u₀ + δ) := by
    have habs := abs_lt.1 (hx_loc u hu hmu)
    exact ⟨by linarith, by linarith⟩
  by_contra hne
  let m : ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • uSel x
  have hm_01 : m ∈ Set.Icc 0 1 :=
    (convex_Icc 0 1) hu (huSel_mem x) (by positivity) (by positivity) (by norm_num)
  have hstrict : (1 / 2 : ℝ) • F x u + (1 / 2 : ℝ) • F x (uSel x) < F x m := by
    simpa [m] using hconc_x.2 hu_in huSel_in hne (by positivity : (0 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : F x m ≤ F x u := hmu hm_01
  have hle2 : F x (uSel x) = F x u :=
    le_antisymm (hmu (huSel_mem x)) (huSel_max x hu)
  rw [hle2] at hstrict
  have : (1 / 2 : ℝ) • F x u + (1 / 2 : ℝ) • F x u = F x u := by simp [smul_eq_mul]; ring
  linarith

/-- Closed-graph continuity criterion. -/
theorem continuousWithinAt_of_isClosed_graph {X : Type} [TopologicalSpace X]
    {D : Set X} {S : Set (X × ℝ)} (hS : IsClosed S) {f : X → ℝ}
    (hgraph : ∀ x ∈ D, ∀ y, (x, y) ∈ S ↔ y = f x)
    {x₀ : X} (hx₀ : x₀ ∈ D) {M : ℝ} (hM : ∀ᶠ x in 𝓝[D] x₀, f x ∈ Set.Icc (-M) M) :
    ContinuousWithinAt f D x₀ := by
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hM (fun y _ hcl ↦ ?_)
  suffices (x₀, y) ∈ S from (hgraph x₀ hx₀ y).1 this
  rw [← hS.closure_eq, mem_closure_iff_nhds]
  intro W hW
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨U, hU, V, hV, hUV⟩ := hW
  rw [MapClusterPt, clusterPt_iff_nonempty] at hcl
  have hne : (V ∩ f '' (U ∩ D)).Nonempty := by
    have hUD : U ∩ D ∈ 𝓝[D] x₀ := Set.inter_comm D U ▸ inter_mem_nhdsWithin D hU
    obtain ⟨z, hzV, hzIm⟩ := hcl hV (Filter.image_mem_map hUD)
    exact ⟨z, hzV, hzIm⟩
  obtain ⟨z, hzV, x, hxUD, rfl⟩ := hne
  exact ⟨(x, f x), hUV ⟨hxUD.1, hzV⟩, (hgraph x hxUD.2 (f x)).2 rfl⟩

/-! ### 3. Two-Parameter and Three-Parameter Scalar Objectives -/

/-- Scalar objective for the two-parameter edge--triangle model:
`(α / 6) * u ^ 3 + (h / 2) * u - (1 / 2) * binaryNegEntropy u`. -/
def scalarObj (α h u : ℝ) : ℝ :=
  (α / 6) * u ^ 3 + (h / 2) * u - (1 / 2) * binaryNegEntropy u

/-- Definitional unfolding of `scalarObj`. -/
theorem scalarObj_def (α h u : ℝ) :
    scalarObj α h u = (α / 6) * u ^ 3 + (h / 2) * u - (1 / 2) * binaryNegEntropy u := by
  rfl

/-- Scalar variational free energy `sup_{u ∈ [0, 1]} scalarObj α h u`. -/
def variationalFreeEnergy (α h : ℝ) : ℝ :=
  sSup (scalarObj α h '' Set.Icc 0 1)

/-- Definitional unfolding of `variationalFreeEnergy`. -/
theorem variationalFreeEnergy_def (α h : ℝ) :
    variationalFreeEnergy α h = sSup (scalarObj α h '' Set.Icc 0 1) := by
  rfl

/-- Every global maximizer of `scalarObj α h` on `[0, 1]` lies in the open interval `(0, 1)`. -/
theorem mem_Ioo_of_isMaxOn_scalarObj {α h u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (scalarObj α h) (Set.Icc 0 1) u) :
    u ∈ Set.Ioo 0 1 := by
  have hP : Differentiable ℝ (fun x : ℝ ↦ (α / 6) * x ^ 3 + (h / 2) * x) := by fun_prop
  exact (mem_Ioo_and_logit_of_isMaxOn hP hu hmax).1

/-- Every maximizer of `scalarObj α h` on `[0, 1]` satisfies the logistic fixed-point equation
`exp (α * u ^ 2 + h) / (1 + exp (α * u ^ 2 + h)) = u`. -/
theorem isFixedPoint_of_isMaxOn_scalarObj {α h u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (scalarObj α h) (Set.Icc 0 1) u) :
    Real.exp (α * u ^ 2 + h) / (1 + Real.exp (α * u ^ 2 + h)) = u := by
  let P : ℝ → ℝ := fun x ↦ (α / 6) * x ^ 3 + (h / 2) * x
  have hP : Differentiable ℝ P := by unfold P; fun_prop
  obtain ⟨hu_ioo, _, hlog⟩ := mem_Ioo_and_logit_of_isMaxOn hP hu hmax
  have hdP : deriv P u = (α / 2) * u ^ 2 + h / 2 := by
    have hd : HasDerivAt P ((α / 6) * (3 * u ^ 2) + (h / 2) * 1) u := by
      unfold P
      exact (((hasDerivAt_pow 3 u).const_mul (α / 6)).add ((hasDerivAt_id u).const_mul (h / 2)))
    rw [hd.deriv]
    ring
  rw [hdP] at hlog
  exact (logit_eq_iff hu_ioo).1 (by linarith)

/-- Existence of a maximizer of `scalarObj α h` in `(0, 1)` for every `(α, h)`. -/
theorem exists_isMaxOn_scalarObj (α h : ℝ) :
    ∃ u ∈ Set.Ioo 0 1, IsMaxOn (scalarObj α h) (Set.Icc 0 1) u ∧
      scalarObj α h u = variationalFreeEnergy α h := by
  have hcont : ContinuousOn (scalarObj α h) (Set.Icc 0 1) := by
    unfold scalarObj
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  have hP : Differentiable ℝ (fun x : ℝ ↦ (α / 6) * x ^ 3 + (h / 2) * x) := by fun_prop
  obtain ⟨hu_ioo, hsup, _⟩ := mem_Ioo_and_logit_of_isMaxOn hP hu hmax
  exact ⟨u, hu_ioo, hmax, hsup⟩

/-- Scalar objective for the three-parameter exponential random graph model:
`β₃ * u ^ q + β₂ * u ^ p + β₁ * u - (1 / 2) * binaryNegEntropy u`. -/
def scalarObj3p (p q : ℕ) (β₁ β₂ β₃ u : ℝ) : ℝ :=
  β₃ * u ^ q + β₂ * u ^ p + β₁ * u - (1 / 2) * binaryNegEntropy u

/-- Definitional unfolding of `scalarObj3p`. -/
theorem scalarObj3p_def (p q : ℕ) (β₁ β₂ β₃ u : ℝ) :
    scalarObj3p p q β₁ β₂ β₃ u =
      β₃ * u ^ q + β₂ * u ^ p + β₁ * u - (1 / 2) * binaryNegEntropy u := by
  rfl

/-- Three-parameter scalar variational free energy
`sup_{u ∈ [0, 1]} scalarObj3p p q β₁ β₂ β₃ u`. -/
def variationalFreeEnergy3p (p q : ℕ) (β₁ β₂ β₃ : ℝ) : ℝ :=
  sSup (scalarObj3p p q β₁ β₂ β₃ '' Set.Icc 0 1)

/-- Definitional unfolding of `variationalFreeEnergy3p`. -/
theorem variationalFreeEnergy3p_def (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    variationalFreeEnergy3p p q β₁ β₂ β₃ = sSup (scalarObj3p p q β₁ β₂ β₃ '' Set.Icc 0 1) := by
  rfl

/-- Every maximizer of `scalarObj3p p q β₁ β₂ β₃` on `[0, 1]` lies in `(0, 1)`. -/
theorem mem_Ioo_of_isMaxOn_scalarObj3p {p q : ℕ} {β₁ β₂ β₃ u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) u) :
    u ∈ Set.Ioo 0 1 := by
  have hP : Differentiable ℝ (fun x : ℝ ↦ β₃ * x ^ q + β₂ * x ^ p + β₁ * x) := by fun_prop
  exact (mem_Ioo_and_logit_of_isMaxOn hP hu hmax).1

/-- Every maximizer of `scalarObj3p p q β₁ β₂ β₃` on `[0, 1]` (with `1 ≤ p` and `1 ≤ q`) satisfies
the three-parameter logistic fixed-point equation. -/
theorem isFixedPoint_of_isMaxOn_scalarObj3p {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {β₁ β₂ β₃ u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hmax : IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) u) :
    u = Real.exp (2 * β₃ * q * u ^ (q - 1) + 2 * β₂ * p * u ^ (p - 1) + 2 * β₁) /
      (1 + Real.exp (2 * β₃ * q * u ^ (q - 1) + 2 * β₂ * p * u ^ (p - 1) + 2 * β₁)) := by
  have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq
  let P : ℝ → ℝ := fun x ↦ β₃ * x ^ q + β₂ * x ^ p + β₁ * x
  have hP : Differentiable ℝ P := by unfold P; fun_prop
  obtain ⟨hu_ioo, _, hlog⟩ := mem_Ioo_and_logit_of_isMaxOn hP hu hmax
  have hd_q : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * u ^ (q - 1)) u := by
    rw [← hq_eq]
    simpa [hq_eq] using hasDerivAt_pow (q - 1 + 1) u
  have hd_p : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u := by
    rw [← hp_eq]
    simpa [hp_eq] using hasDerivAt_pow (p - 1 + 1) u
  have hdP : deriv P u = β₃ * (q * u ^ (q - 1)) + β₂ * (p * u ^ (p - 1)) + β₁ * 1 := by
    have hd : HasDerivAt P (β₃ * (q * u ^ (q - 1)) + β₂ * (p * u ^ (p - 1)) + β₁ * 1) u := by
      unfold P
      exact ((hd_q.const_mul β₃).add (hd_p.const_mul β₂)).add ((hasDerivAt_id u).const_mul β₁)
    exact hd.deriv
  rw [hdP] at hlog
  exact ((logit_eq_iff hu_ioo).1 (by linarith)).symm

/-- Existence of a maximizer of `scalarObj3p p q β₁ β₂ β₃` in `(0, 1)`. -/
theorem exists_isMaxOn_scalarObj3p (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    ∃ u ∈ Set.Ioo 0 1, IsMaxOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) u ∧
      scalarObj3p p q β₁ β₂ β₃ u = variationalFreeEnergy3p p q β₁ β₂ β₃ := by
  have hcont : ContinuousOn (scalarObj3p p q β₁ β₂ β₃) (Set.Icc 0 1) := by
    unfold scalarObj3p
    fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  have hP : Differentiable ℝ (fun x : ℝ ↦ β₃ * x ^ q + β₂ * x ^ p + β₁ * x) := by fun_prop
  obtain ⟨hu_ioo, hsup, _⟩ := mem_Ioo_and_logit_of_isMaxOn hP hu hmax
  exact ⟨u, hu_ioo, hmax, hsup⟩

/-- At `p = 3` and `β₃ = 0`, `scalarObj3p 3 q (h / 2) (α / 6) 0` reduces to `scalarObj α h`. -/
@[simp, grind =]
theorem scalarObj3p_zero_right (q : ℕ) (α h u : ℝ) :
    scalarObj3p 3 q (h / 2) (α / 6) 0 u = scalarObj α h u := by
  simp [scalarObj3p, scalarObj]

/-- At `p = 3` and `β₃ = 0`, `variationalFreeEnergy3p 3 q (h / 2) (α / 6) 0` equals
`variationalFreeEnergy α h`. -/
@[simp, grind =]
theorem variationalFreeEnergy3p_zero_right (q : ℕ) (α h : ℝ) :
    variationalFreeEnergy3p 3 q (h / 2) (α / 6) 0 = variationalFreeEnergy α h := by
  simp [variationalFreeEnergy3p, variationalFreeEnergy]

end Papers.arxiv_2507_17484
end
