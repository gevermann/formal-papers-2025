module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Hyperbolic.Parametrization
public import Papers.arxiv_2510_00544.Spherical.Parametrization
public import Papers.arxiv_2510_00544.Hyperbolic.MaximumPrinciple
public import Papers.arxiv_2510_00544.Spherical.MaximumPrinciple
public import Papers.arxiv_2510_00544.EnergyMinimization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Errata Counterexamples and Non-Vacuity Witnesses

Compiling counterexamples for verified mathematical discrepancies in `arXiv:2510.00544`
(`stationary-curves-s2h2-submission.tex`) and explicit
intended-domain non-vacuity witnesses for the main classification, parametrization, and maximum
principle theorems, formalized under standard Lean axioms.

## Main declarations

### Part 1: Errata counterexamples
- `errata_hypNormal_sign_discrepancy`: Section 2.1 sign discrepancy between `\eqref{nn}` (outward
  unit normal `hypNormal`) and `\eqref{k1}` / `⟨n, ξ⟩_{-1}` (which use `hypInwardNormal`).
- `errata_hypAdmissibleDomain_lt_neg_one_eq_counterexample`: Section 2.4 Case 3 (`α < -1`,
  `c = f(u₀)`) counterexample showing `hypAdmissibleDomain (-2) (hypParamFunc (-2) u₀) ≠
  Set.Ioi u₀ \ {u₀}`.
- `errata_hypRadialODE_sign_counterexample`: Section 2.4 Remark counterexample showing the printed
  `α - u coth u` factor fails on a unit-speed stationary circle while `α + u coth u` holds.
- `errata_sphAdmissibleDomain_gt_neg_one_closed_counterexample`: Section 3.4 Case 2 (`α > -1`)
  counterexample showing the closed interval `[u₁, u₂]` contains endpoints outside
  `sphAdmissibleDomain 1 c`.
- `errata_sphAdmissibleDomain_gt_neg_one_eq_max_counterexample`: Section 3.4 Case 2 (`α > -1`)
  counterexample showing `sphAdmissibleDomain 1 (sphParamFunc 1 ubar) = ∅`.
- `errata_hypCircle_prose_alpha_counterexample`: Section 2.2 Example 2 prose typo counterexample
  showing the circle of radius `1` is not `(1 * cosh 1)`-stationary.
- `errata_horocycle_curvature_sign_counterexample`: Section 2.2 Proposition `p-tau-h` item (3)
  counterexample exhibiting a unit-speed horocycle (`δ = 0`, `τ = -1`) with signed curvature `-1`
  rather than `+1`.
- `errata_sphCurvature_denom_power_counterexample`: Section 3.1 Eq. `\eqref{k2}` counterexample
  showing `⟨γ'', n⟩ / |γ'|^3 ≠ sphCurvature γ` on a non-unit-speed curve.
- `errata_th1_proof_param_counterexample`: Section 2.5 proof of Theorem `th1`(2) counterexample
  showing `Ψ(a₁ - t, v₀)` on `[a₁, 0]` (`a₁ < 0`) sends `a₁` to `hypNorthPole` and is discontinuous
  at `0`.
- `errata_t12_proof_sign_counterexample`: Section 3.3 proof of Theorem `t12` counterexample showing
  the printed intermediate inequality `α ≥ r₁ cot r₁` fails for the parallel circle `r₁ = π / 4`.

### Part 2: Intended-domain non-vacuity witnesses
- `exists_nonConstCurv_hypStationary_witness`: Picard–Lindelöf ODE construction of an explicit
  unit-speed `1`-stationary curve in `HypPlane` with strictly increasing radial coordinate and
  non-constant geodesic curvature, satisfying all hypotheses of `hyp_stationary_param_integrals`
  and `hyp_stationary_param_inverse`.
- `exists_nonConstCurv_sphStationary_witness`: Picard–Lindelöf ODE construction of an explicit
  unit-speed `1`-stationary curve in `Sphere2` with strictly increasing radial coordinate and
  non-constant geodesic curvature, satisfying all hypotheses of `sph_stationary_param_integrals`
  and `sph_stationary_param_inverse`.
- `exists_closed_hypStationary_witness`: centered hyperbolic circle satisfying all hypotheses of
  `hyperbolic_closed_stationary_eq_circle`.
- `exists_hypStationary_unbounded_of_proper_witness`: non-radial `0`-stationary geodesic on `ℝ`
  satisfying all hypotheses of `hyperbolic_stationary_unbounded_of_proper`.
- `exists_closed_sphStationary_upper_witness`, `exists_closed_sphStationary_lower_witness`:
  centered spherical parallel circles in `upperHemisphere` and `lowerHemisphere` satisfying all
  hypotheses of the spherical closed-curve and lower-bound maximum-principle theorems.

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`):
- Part 1 witnesses every mathematical discrepancy recorded in `Papers/arxiv_2510_00544/README.md`
  (`## Formalization Notes`).
- Part 2 exhibits non-degenerate intended-domain witnesses for Theorems `t29`, `t36`, `t1`, `t12`,
  the unboundedness corollary for `α ≥ -1`, and the spherical hemisphere closed-curve theorems.
-/

public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Part 1: Compiling Counterexamples for Verified Source Discrepancies -/

/-- Normal sign discrepancy along the regular `C^2` centered circle `γ(t) = hypPsi 1 t` in
`HypPlane`: `hypNormal γ 0` matches the outward coordinate vector `(!₂[cosh 1, 0, sinh 1] =
hypRayTangent (γ 0))` and yields `⟨hypNormal γ 0, ξ⟩_{-1} = 1 ≠ -1` and
`hypOutwardCurvature γ 0 = -coth 1 ≠ coth 1`, whereas `hypInwardNormal γ 0 = -hypNormal γ 0`
yields `⟨n_inward, ξ⟩_{-1} = -1` and `hypCurvature γ 0 = coth 1`. -/
theorem errata_hypNormal_sign_discrepancy :
    let γ : ℝ → HypPlane := fun t ↦ hypPsi 1 t
    (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
      (∀ t : ℝ, 0 < hypSpeed γ t) ∧
      lorentzCoordEquiv (hypNormal γ 0) = !₂[Real.cosh 1, 0, Real.sinh 1] ∧
      hypNormal γ 0 = hypRayTangent (γ 0) ∧
      TauCeti.lorentzForm (hypNormal γ 0) (hypRayTangent (γ 0)) = 1 ∧
      -(deriv (fun s : ℝ ↦ s) 0 * Real.sinh 1) / hypSpeed γ 0 = -1 ∧
      TauCeti.lorentzForm (hypNormal γ 0) (hypRayTangent (γ 0)) ≠
        -(deriv (fun s : ℝ ↦ s) 0 * Real.sinh 1) / hypSpeed γ 0 ∧
      hypOutwardCurvature γ 0 = -Real.coth 1 ∧
      hypOutwardCurvature γ 0 ≠ Real.coth 1 ∧
      hypInwardNormal γ 0 = -hypNormal γ 0 ∧
      TauCeti.lorentzForm (hypInwardNormal γ 0) (hypRayTangent (γ 0)) = -1 ∧
      hypCurvature γ 0 = Real.coth 1 := by
  intro γ
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr h1
  have hch : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hcoth_pos : 0 < Real.coth 1 := by
    rw [Real.coth_def]; exact div_pos hch hsh
  have hγ_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t := fun t ↦ by
    have hcomp : ContDiff ℝ ⊤ (fun s : ℝ ↦ hypPsiVec 1 s) :=
      contDiff_hypPsiVec.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ hypPsiVec 1 s) t :=
      (hcomp.of_le le_top).contDiffAt
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ val_hypPsi 1 s)
  have hsp : ∀ t : ℝ, hypSpeed γ t = Real.sinh 1 := fun t ↦ by
    rw [hypSpeed_hypPsi (u := fun _ ↦ (1 : ℝ)) (v := fun s ↦ s)
      (differentiableAt_const 1) differentiableAt_id]
    simp [Real.sqrt_sq hsh.le]
  have hcoord : lorentzCoordEquiv (hypNormal γ 0) = !₂[Real.cosh 1, 0, Real.sinh 1] := by
    rw [lorentzCoordEquiv_hypNormal (u := fun _ ↦ (1 : ℝ)) (v := fun s ↦ s)
      (differentiableAt_const 1) differentiableAt_id, hsp 0]
    ext i; fin_cases i <;> simp [hsh.ne']
    field_simp [hsh.ne']
  have hray : hypNormal γ 0 = hypRayTangent (γ 0) := by
    apply lorentzCoordEquiv.injective
    rw [hcoord, lorentzCoordEquiv_hypRayTangent_hypPsi h1 0]
    ext i; fin_cases i <;> simp
  have hinner_out : TauCeti.lorentzForm (hypNormal γ 0) (hypRayTangent (γ 0)) = 1 := by
    rw [lorentzForm_hypNormal_hypRayTangent (u := fun _ ↦ (1 : ℝ)) (v := fun s ↦ s)
      h1 (differentiableAt_const 1) differentiableAt_id, hsp 0]
    simp [hsh.ne']
  have hprinted : -(deriv (fun s : ℝ ↦ s) 0 * Real.sinh 1) / hypSpeed γ 0 = -1 := by
    rw [hsp 0]; simp [hsh.ne']
  have hcirc := hypCircle_centered_northPole_stationary_iff (-1 * Real.coth 1) h1
  have hcurv_in : hypCurvature γ 0 = Real.coth 1 := hcirc.1 0
  have hinner_in : TauCeti.lorentzForm (hypInwardNormal γ 0) (hypRayTangent (γ 0)) = -1 :=
    hcirc.2.1 0
  have hcurv_out : hypOutwardCurvature γ 0 = -Real.coth 1 := by
    rw [hypOutwardCurvature_eq_neg, hcurv_in]
  refine ⟨hγ_c2, fun t ↦ by rw [hsp t]; exact hsh, hcoord, hray, hinner_out, hprinted, ?_,
    hcurv_out, ?_, hypInwardNormal_def γ 0, hinner_in, hcurv_in⟩
  · rw [hinner_out, hprinted]; norm_num
  · rw [hcurv_out]; linarith

/-- Counterexample for the hyperbolic admissible domain at `α < -1` and `c = hypParamFunc α u₀`:
for `α = -2`, the unique critical point `u₀ > 0` yields `c = hypParamFunc (-2) u₀ > 0` with
`u₀ / 2 ∈ hypAdmissibleDomain (-2) c` while `u₀ / 2 ∉ Set.Ioi u₀ \ {u₀}`, refuting equality with
`(u₀, ∞) \ {u₀}`. -/
theorem errata_hypAdmissibleDomain_lt_neg_one_eq_counterexample :
    ∃ u₀ : ℝ, 0 < u₀ ∧ (-2 : ℝ) * Real.sinh u₀ + u₀ * Real.cosh u₀ = 0 ∧
      let c := hypParamFunc (-2) u₀
      0 < c ∧
      u₀ / 2 ∈ hypAdmissibleDomain (-2) c ∧
      u₀ / 2 ∉ Set.Ioi u₀ \ {u₀} ∧
      hypAdmissibleDomain (-2) c ≠ Set.Ioi u₀ \ {u₀} := by
  obtain ⟨u₀, ⟨hu₀_mem, hcrit, -, -, -⟩, -⟩ :=
    existsUnique_critPt_hypParamFunc_of_lt_neg_one (α := -2) (by norm_num)
  have hu₀_pos : 0 < u₀ := hu₀_mem
  have hc_pos : 0 < hypParamFunc (-2) u₀ := by
    rw [hypParamFunc_def]
    exact mul_pos (Real.rpow_pos_of_pos hu₀_pos (-2)) (Real.sinh_pos_iff.mpr hu₀_pos)
  have hdom := hypAdmissibleDomain_of_lt_neg_one_eq (α := -2) (c := hypParamFunc (-2) u₀)
    hu₀_pos hcrit rfl
  have hmem : u₀ / 2 ∈ hypAdmissibleDomain (-2) (hypParamFunc (-2) u₀) := by
    rw [hdom, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨half_pos hu₀_pos, by linarith⟩
  have hnotmem : u₀ / 2 ∉ Set.Ioi u₀ \ {u₀} := by
    intro h; have h1 : u₀ < u₀ / 2 := h.1; linarith
  refine ⟨u₀, hu₀_pos, hcrit, hc_pos, hmem, hnotmem, fun heq ↦ hnotmem (heq ▸ hmem)⟩

/-- Counterexample for the sign in the reduced hyperbolic radial ODE: along the unit-speed
stationary centered circle `u(t) = 1`, `v(t) = t / sinh 1` with `α = -coth 1`, the conserved first
integral is `c₀ = sinh 1 > 0`, `u''(0) = 0`, and the expression with `α + u coth u` vanishes,
whereas the expression with `α - u coth u` evaluates to `-2 coth 1 < 0` (`≠ 0`). -/
theorem errata_hypRadialODE_sign_counterexample :
    let α : ℝ := -1 * Real.coth 1
    let u : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun t ↦ t / Real.sinh 1
    let c₀ : ℝ := Real.sinh 1
    α ≠ 0 ∧
      0 < c₀ ∧
      (∀ t : ℝ, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1) ∧
      IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) Set.univ ∧
      (∀ t : ℝ, hypFirstIntegral α u v t = c₀) ∧
      deriv (deriv u) 0 = 0 ∧
      c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) * (α + u 0 * Real.coth (u 0)) = 0 ∧
      c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) * (α - u 0 * Real.coth (u 0)) =
        -2 * Real.coth 1 ∧
      c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) * (α - u 0 * Real.coth (u 0)) < 0 ∧
      c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) * (α - u 0 * Real.coth (u 0)) ≠ 0 := by
  intro α u v c₀
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr h1
  have hch : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hcoth : 0 < Real.coth 1 := by rw [Real.coth_def]; exact div_pos hch hsh
  have hα_ne : α ≠ 0 := by dsimp only [α]; linarith
  have hu_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 u t := fun _ ↦ contDiffAt_const
  have hv_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 v t := fun t ↦
    (contDiff_id.div_const (Real.sinh 1)).contDiffAt (x := t)
  have hdv : ∀ t : ℝ, deriv v t = (Real.sinh 1)⁻¹ := fun t ↦ by
    have h : HasDerivAt v (1 / Real.sinh 1) t := (hasDerivAt_id t).div_const (Real.sinh 1)
    simpa [one_div] using h.deriv
  have hsp : ∀ t : ℝ, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1 := fun t ↦ by
    rw [hypSpeed_hypPsi (hu_c2 t |>.differentiableAt (by decide))
      (hv_c2 t |>.differentiableAt (by decide)), hdv t]
    simp [u]
  have hγ_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) t :=
    fun t ↦ ((contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      ((hu_c2 t).prodMk (hv_c2 t))).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        val_hypPsi (u s) (v s))
  have hcurv : ∀ t : ℝ, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = Real.coth 1 := fun t ↦ by
    have hd2v : deriv (deriv v) t = 0 := by
      rw [show deriv v = fun _ ↦ (Real.sinh 1)⁻¹ from funext hdv, deriv_const]
    rw [hypCurvature_eq_coord_of_contDiffAt (hu_c2 t) (hv_c2 t), hsp t, hdv t, hd2v]
    simp only [u, deriv_const', mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_pow,
      div_one]
    rw [Real.coth_def]; field_simp [hsh.ne']; ring
  have hstat : IsHyperbolicStationary α (fun s ↦ hypPsi (u s) (v s)) Set.univ := by
    rw [isHyperbolicStationary_iff_curvature convex_univ (a₀ := 0) (b₀ := 1) zero_lt_one
      (subset_univ _) (fun t _ ↦ hypPsi_eq_northPole_iff.not.mpr one_ne_zero)
      (fun t _ ↦ hγ_c2 t) (fun t _ ↦ by rw [hsp t]; exact zero_lt_one)]
    intro t _
    rw [hypCurvature_eq_stationary_iff_coord (u := u) (v := v) h1
      ((hu_c2 t).differentiableAt (by decide)) ((hv_c2 t).differentiableAt (by decide)),
      hcurv t, hsp t, hdv t]
    dsimp only [α, u]
    field_simp [hsh.ne']
  have hfi : ∀ t : ℝ, hypFirstIntegral α u v t = c₀ := fun t ↦ by
    rw [hypFirstIntegral_def, hdv t]
    dsimp only [u, c₀]
    rw [Real.one_rpow, one_mul]
    field_simp [hsh.ne']
  have hd2u : deriv (deriv u) 0 = 0 := by
    simp [u]
  have hfac : c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) = 1 := by
    dsimp only [u, c₀]
    rw [Real.one_rpow, one_mul, div_self (pow_ne_zero 2 hsh.ne')]
  have hrep : c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) *
      (α + u 0 * Real.coth (u 0)) = 0 := by
    rw [hfac, one_mul]; dsimp only [α, u]; ring
  have hprint : c₀ ^ 2 / (u 0 ^ (2 * α + 1) * Real.sinh (u 0) ^ 2) *
      (α - u 0 * Real.coth (u 0)) = -2 * Real.coth 1 := by
    rw [hfac, one_mul]; dsimp only [α, u]; ring
  exact ⟨hα_ne, hsh, hsp, hstat, hfi, hd2u, hrep, hprint, by rw [hprint]; linarith,
    by rw [hprint]; linarith⟩

/-- Counterexample showing the spherical admissible domain for `α > -1` and
`0 < c < sphParamFunc α ubar` is open rather than closed: for `α = 1` and
`c = sphParamFunc 1 ubar / 2`, the lower root `u₁ ∈ (0, ubar)` lies in `Set.Icc u₁ u₂` yet
`u₁ ∉ sphAdmissibleDomain 1 c` and the parametrization radicand vanishes at `u₁`, refuting
`sphAdmissibleDomain 1 c = Set.Icc u₁ u₂`. -/
theorem errata_sphAdmissibleDomain_gt_neg_one_closed_counterexample :
    ∃ ubar u₁ u₂ : ℝ, ubar ∈ Set.Ioo 0 Real.pi ∧
      (1 : ℝ) * Real.sin ubar + ubar * Real.cos ubar = 0 ∧
      let c := sphParamFunc 1 ubar / 2
      0 < c ∧ c < sphParamFunc 1 ubar ∧
      u₁ ∈ Set.Ioo 0 ubar ∧ u₂ ∈ Set.Ioo ubar Real.pi ∧
      sphParamFunc 1 u₁ = c ∧ sphParamFunc 1 u₂ = c ∧
      u₁ ∈ Set.Icc u₁ u₂ ∧
      u₁ ∉ sphAdmissibleDomain 1 c ∧
      u₁ ^ (2 * (1 : ℝ)) * Real.sin u₁ ^ 2 - c ^ 2 = 0 ∧
      sphAdmissibleDomain 1 c ≠ Set.Icc u₁ u₂ := by
  obtain ⟨ubar, ⟨hubar, hcrit, -, -, -⟩, -⟩ :=
    existsUnique_critPt_sphParamFunc_of_gt_neg_one (α := 1) (by norm_num)
  have hf_pos : 0 < sphParamFunc 1 ubar := by
    rw [sphParamFunc_def]
    exact mul_pos (Real.rpow_pos_of_pos hubar.1 1) (Real.sin_pos_of_mem_Ioo hubar)
  set c : ℝ := sphParamFunc 1 ubar / 2
  have hc_pos : 0 < c := half_pos hf_pos
  have hc_lt : c < sphParamFunc 1 ubar := half_lt_self hf_pos
  obtain ⟨⟨u₁, ⟨hu₁_in, hfu₁⟩, -⟩, ⟨u₂, ⟨hu₂_in, hfu₂⟩, -⟩, hdom⟩ :=
    sphAdmissibleDomain_of_gt_neg_one_lt hubar hcrit hc_pos hc_lt
  have hu₁_le_u₂ : u₁ ≤ u₂ := (hu₁_in.2.trans hu₂_in.1).le
  have hmem_Icc : u₁ ∈ Set.Icc u₁ u₂ := ⟨le_rfl, hu₁_le_u₂⟩
  have hnotmem : u₁ ∉ sphAdmissibleDomain 1 c := by
    rw [mem_sphAdmissibleDomain, hfu₁]; intro h; exact lt_irrefl _ h.2
  have hrad_zero : u₁ ^ (2 * (1 : ℝ)) * Real.sin u₁ ^ 2 - c ^ 2 = 0 := by
    have hf1 : u₁ * Real.sin u₁ = c := by
      simpa [sphParamFunc_def, Real.rpow_one] using hfu₁
    rw [mul_one, Real.rpow_two, ← mul_pow, hf1, sub_self]
  exact ⟨ubar, u₁, u₂, hubar, hcrit, hc_pos, hc_lt, hu₁_in, hu₂_in, hfu₁, hfu₂, hmem_Icc,
    hnotmem, hrad_zero, fun heq ↦ hnotmem (heq ▸ hmem_Icc)⟩

/-- Counterexample showing the spherical admissible domain for `α > -1` is empty at the maximum
value `c = sphParamFunc α ubar`: for `α = 1`, we have `0 < c ≤ sphParamFunc 1 ubar` yet
`sphAdmissibleDomain 1 c = ∅`. -/
theorem errata_sphAdmissibleDomain_gt_neg_one_eq_max_counterexample :
    ∃ ubar : ℝ, ubar ∈ Set.Ioo 0 Real.pi ∧
      (1 : ℝ) * Real.sin ubar + ubar * Real.cos ubar = 0 ∧
      let c := sphParamFunc 1 ubar
      0 < c ∧ c ≤ sphParamFunc 1 ubar ∧ sphAdmissibleDomain 1 c = ∅ := by
  obtain ⟨ubar, ⟨hubar, hcrit, -, -, -⟩, -⟩ :=
    existsUnique_critPt_sphParamFunc_of_gt_neg_one (α := 1) (by norm_num)
  have hc_pos : 0 < sphParamFunc 1 ubar := by
    rw [sphParamFunc_def]
    exact mul_pos (Real.rpow_pos_of_pos hubar.1 1) (Real.sin_pos_of_mem_Ioo hubar)
  exact ⟨ubar, hubar, hcrit, hc_pos, le_rfl,
    sphAdmissibleDomain_of_gt_neg_one_ge hubar hcrit le_rfl⟩

/-- Counterexample showing a centered hyperbolic circle of radius `1` is not `(1 * cosh 1)`-
stationary, since `1 * cosh 1 ≠ -1 * coth 1`. -/
theorem errata_hypCircle_prose_alpha_counterexample :
    (1 : ℝ) * Real.cosh 1 ≠ -1 * Real.coth 1 ∧
      ¬ IsHyperbolicStationary (1 * Real.cosh 1) (fun t ↦ hypPsi 1 t) Set.univ := by
  have hch : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hcoth : 0 < Real.coth 1 := by rw [Real.coth_def]; exact div_pos hch hsh
  have hne : (1 : ℝ) * Real.cosh 1 ≠ -1 * Real.coth 1 := by linarith
  refine ⟨hne, ?_⟩
  rw [(hypCircle_centered_northPole_stationary_iff (1 * Real.cosh 1) zero_lt_one).2.2]
  exact hne

/-- Counterexample showing Proposition `p-tau-h` item (3) horocycles (`δ = 0`, `τ ≠ 0`) can have
signed curvature `-1` rather than `+1`: the explicit unit-speed horocycle
`γ(t) = (1 + t^2 / 2, (t^2 / 2, t))` lies in `hypConstCurvSet (1, (1, 0)) (-1)` with null normal
parameter `⟨a, a⟩_{-1} = 0` and `τ = -1 ≠ 0`, matches `hypConstCurvNormal a (-1)` at `t = 0`, and
has `hypCurvature γ 0 = -1 ≠ 1`. -/
theorem errata_horocycle_curvature_sign_counterexample :
    ∃ (a : LorentzSpace) (τ : ℝ) (γ : ℝ → HypPlane),
      TauCeti.lorentzForm a a = 0 ∧ τ ≠ 0 ∧
      (∀ t : ℝ, γ t ∈ hypConstCurvSet a τ) ∧
      (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
      (∀ t : ℝ, hypSpeed γ t = 1) ∧
      hypInwardNormal γ 0 = hypConstCurvNormal a τ (γ 0) ∧
      τ / Real.sqrt (τ ^ 2 + TauCeti.lorentzForm a a) = -1 ∧
      hypCurvature γ 0 = -1 ∧ hypCurvature γ 0 ≠ 1 := by
  let a : LorentzSpace := (1, !₂[1, 0])
  have ha_null : TauCeti.lorentzForm a a = 0 := by
    rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [a]
  let vec : ℝ → LorentzSpace := fun t ↦ (1 + t ^ 2 / 2, !₂[t ^ 2 / 2, t])
  have hmem : ∀ t : ℝ, vec t ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := fun t ↦ by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    refine ⟨by positivity, ?_⟩
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  let γ : ℝ → HypPlane := fun t ↦ TauCeti.HyperboloidSpace.ofHyperboloid ⟨vec t, hmem t⟩
  have hγ_val : (fun s ↦ (γ s).toHyperboloid.1) = vec := rfl
  let e₀ : LorentzSpace := (1, (0 : EuclideanSpace ℝ (Fin 2)))
  let e₁ : LorentzSpace := (0, !₂[1, 0])
  let e₂ : LorentzSpace := (0, !₂[0, 1])
  have hvec_decomp : vec = fun t ↦ (1 + t ^ 2 / 2) • e₀ + (t ^ 2 / 2) • e₁ + t • e₂ := by
    funext t; refine Prod.ext (by simp [vec, e₀, e₁, e₂]) ?_
    ext i; fin_cases i <;> simp [vec, e₀, e₁, e₂]
  have hγ_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t := fun t ↦ by
    rw [hγ_val, hvec_decomp]; fun_prop
  have hderiv : ∀ t : ℝ, deriv vec t = (t, !₂[t, 1]) := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2 / 2) • e₀ + (s ^ 2 / 2) • e₁ + s • e₂)
        (t • e₀ + t • e₁ + (1 : ℝ) • e₂) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
      exact (((hsq.const_add 1).smul_const e₀).add (hsq.smul_const e₁)).add
        ((hasDerivAt_id t).smul_const e₂)
    rw [hvec_decomp, hd.deriv]
    refine Prod.ext (by simp [e₀, e₁, e₂]) ?_
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hsp : ∀ t : ℝ, hypSpeed γ t = 1 := fun t ↦ by
    rw [hypSpeed_def, hγ_val, hderiv t, TauCeti.lorentzForm_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    rw [show t * t + 1 * 1 - t * t = 1 by ring, Real.sqrt_one]
  have hC : ∀ t : ℝ, γ t ∈ hypConstCurvSet a (-1) := fun t ↦ by
    rw [mem_hypConstCurvSet, show (γ t).toHyperboloid.1 = vec t from rfl,
      TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [vec, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hn_eq : hypInwardNormal γ 0 = hypConstCurvNormal a (-1) (γ 0) := by
    rw [hypInwardNormal_def, hypNormal_def, hsp 0, inv_one, one_smul, hγ_val, hderiv 0,
      hypConstCurvNormal_def, ha_null, add_zero, neg_sq, one_pow, Real.sqrt_one, div_one,
      show (γ 0).toHyperboloid.1 = vec 0 from rfl, TauCeti.Hyperboloid.lorentzCross_def]
    refine Prod.ext (by simp [vec, a]) ?_
    ext i; fin_cases i <;> simp [vec, a]
  have hpos : (0 : ℝ) < (-1 : ℝ) ^ 2 + TauCeti.lorentzForm a a := by rw [ha_null]; norm_num
  have hcurv := (hypCurvature_of_mem_hypConstCurvSet (hγ_c2 0) (by rw [hsp 0]; exact zero_lt_one)
    (Filter.Eventually.of_forall hC) hpos).2.2 hn_eq
  have hval_k : (-1 : ℝ) / Real.sqrt ((-1 : ℝ) ^ 2 + TauCeti.lorentzForm a a) = -1 := by
    rw [ha_null]; norm_num
  rw [hval_k] at hcurv
  exact ⟨a, -1, γ, ha_null, by norm_num, hC, hγ_c2, hsp, hn_eq, hval_k, hcurv, by linarith⟩

/-- Counterexample showing the spherical curvature denominator exponent in Eq. `\eqref{k2}` is `2`
rather than `3`: along `γ(t) = sphPsi (π / 4) (2 * t)`, `sphSpeed γ 0 = √2 ≠ 1` and
`sphCurvature γ 0 = -1`, whereas `⟪γ''(0), sphNormal γ 0⟫ / sphSpeed γ 0 ^ 3 = -1 / √2 ≠ -1`. -/
theorem errata_sphCurvature_denom_power_counterexample :
    let γ : ℝ → Sphere2 := fun t ↦ sphPsi (Real.pi / 4) (2 * t)
    sphSpeed γ 0 = Real.sqrt 2 ∧
      sphCurvature γ 0 = -1 ∧
      ⟪deriv (deriv (fun s ↦ (γ s).val.1)) 0, sphNormal γ 0⟫ / sphSpeed γ 0 ^ 3 ≠
        sphCurvature γ 0 := by
  intro γ
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hu : ContDiffAt ℝ 2 (fun _ : ℝ ↦ Real.pi / 4) 0 := contDiffAt_const
  have hv : ContDiffAt ℝ 2 (fun s : ℝ ↦ 2 * s) 0 := contDiffAt_const.mul contDiffAt_id
  have hsp : sphSpeed γ 0 = Real.sqrt 2 := by
    rw [sphSpeed_sphPsi (u := fun _ ↦ Real.pi / 4) (v := fun s ↦ 2 * s) (fun _ ↦ rfl)
      (differentiableAt_const _) (differentiableAt_id.const_mul 2)]
    simp only [deriv_const', zero_pow two_ne_zero, zero_add, hsin,
      show deriv (fun s : ℝ ↦ 2 * s) 0 = 2 by simp]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hcurv : sphCurvature γ 0 = -1 := by
    rw [sphCurvature_sphPsi_contDiff (u := fun _ ↦ Real.pi / 4) (v := fun s ↦ 2 * s)
      (fun _ ↦ rfl) hu hv, hsp]
    have hd2 : deriv (fun s : ℝ ↦ 2 * s) 0 = 2 := by simp
    simp only [deriv_const', zero_pow two_ne_zero, mul_zero, zero_add, hd2, hsin, hcos,
      show deriv (deriv (fun s : ℝ ↦ 2 * s)) 0 = 0 by simp]
    have h1 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt zero_le_two]
    rw [h1, div_pow, Real.sq_sqrt zero_le_two]
    field_simp [hsq2_pos.ne']
    norm_num
  have hne : ⟪deriv (deriv (fun s ↦ (γ s).val.1)) 0, sphNormal γ 0⟫ / sphSpeed γ 0 ^ 3 ≠
      sphCurvature γ 0 := by
    have hrel : ⟪deriv (deriv (fun s ↦ (γ s).val.1)) 0, sphNormal γ 0⟫ / sphSpeed γ 0 ^ 3 =
        sphCurvature γ 0 / sphSpeed γ 0 := by
      rw [sphCurvature_def, div_div, ← pow_succ]
    rw [hrel, hcurv, hsp]
    intro h
    have hmul := (div_eq_iff hsq2_pos.ne').mp h
    have hsq : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨hsp, hcurv, hne⟩

/-- Counterexample showing the printed geodesic parametrization `t ↦ hypPsi (a₁ - t) v₀` on
`[a₁, 0]` (`a₁ < 0`) in the proof of Theorem `th1`(2) sends `t = a₁` to `hypNorthPole` instead of
`hypPsi (-a₁) v₀` and does not match `hypPsi 0 (v₀ + π)` at `t = 0`. -/
theorem errata_th1_proof_param_counterexample :
    let a₁ : ℝ := -1
    a₁ < 0 ∧
      hypPsi (a₁ - a₁) 0 = hypNorthPole ∧
      hypPsi (a₁ - a₁) 0 ≠ hypPsi (-a₁) 0 ∧
      hypPsi (a₁ - 0) 0 ≠ hypPsi 0 (0 + Real.pi) := by
  refine ⟨by norm_num, by simp, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hd := congrArg (fun p : HypPlane ↦ dist p hypNorthPole) h
    simp [dist_hypPsi_northPole zero_le_one] at hd
  · have hd := congrArg (fun p : HypPlane ↦ dist p hypNorthPole) h
    simp [dist_hypPsi_northPole_eq_abs] at hd

/-- Counterexample showing the printed intermediate inequality `α ≥ r₁ cot r₁` in the proof of
Theorem `t12` fails on the parallel circle of radius `r₁ = π / 4 ∈ (0, π / 2)` with
`α = -(π / 4) * cot (π / 4) = -π / 4`, which satisfies all hypotheses of Theorem `t12` and the
repaired bound `-r₁ * cot r₁ ≤ α` (with `-1 < α`). -/
theorem errata_t12_proof_sign_counterexample :
    let r₁ : ℝ := Real.pi / 4
    let α : ℝ := -r₁ * Real.cot r₁
    r₁ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      IsSphericalStationary α (fun t ↦ sphPsi r₁ t) Set.univ ∧
      ¬ (r₁ * Real.cot r₁ ≤ α) ∧
      -r₁ * Real.cot r₁ ≤ α ∧ -1 < α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  refine ⟨⟨by linarith, by linarith⟩,
    (sphCircle_centered_northPole_stationary_iff _ hr).mpr rfl, ?_, le_rfl,
    neg_mul_cot_gt_neg_one hr⟩
  simp [hcot]; linarith

/-! ### Part 2: Non-Vacuity Intended-Domain Witnesses -/

private lemma contDiffAt_one_of_hasDerivAt_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, ContinuousAt g t) :
    ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 f t := by
  have h0 : ContDiffOn ℝ 0 (deriv f) (Set.Ioo a b) :=
    (contDiffOn_zero.mpr fun t ht ↦ (hg t ht).continuousWithinAt).congr fun t ht ↦ (hf t ht).deriv
  have h1 : ContDiffOn ℝ 1 f (Set.Ioo a b) :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞ω)) isOpen_Ioo).mpr
      ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt, by simp, h0⟩
  exact fun t ht ↦ h1.contDiffAt (isOpen_Ioo.mem_nhds ht)

private lemma contDiffAt_two_of_hasDerivAt_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 g t) :
    ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 2 f t := by
  have hg_on : ContDiffOn ℝ 1 g (Set.Ioo a b) := fun t ht ↦ (hg t ht).contDiffWithinAt
  have h1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hg_on.congr fun t ht ↦ (hf t ht).deriv
  have h2 : ContDiffOn ℝ 2 f (Set.Ioo a b) :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞ω)) isOpen_Ioo).mpr
      ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt, by simp, h1⟩
  exact fun t ht ↦ h2.contDiffAt (isOpen_Ioo.mem_nhds ht)

/-! #### 2.1 Non-constant-curvature hyperbolic stationary curve witness -/

private noncomputable def hypWitnessField (c : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1.2, c ^ 2 / (p.1.1 ^ 3 * Real.sinh p.1.1 ^ 2) * (1 + Real.mulCoth p.1.1)),
    c / (p.1.1 * Real.sinh p.1.1 ^ 2))

private lemma contDiffAt_hypWitnessField (c : ℝ) {p : (ℝ × ℝ) × ℝ} (hu : 0 < p.1.1) :
    ContDiffAt ℝ 1 (hypWitnessField c) p := by
  have h1 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1) p :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ x.1.2) p :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have hsh2 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ Real.sinh x.1.1 ^ 2) p :=
    ((Real.contDiff_sinh.comp (contDiff_fst.comp contDiff_fst)).contDiffAt).pow 2
  have hden1_ne : p.1.1 ^ 3 * Real.sinh p.1.1 ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hu.ne') (pow_ne_zero 2 (Real.sinh_pos_iff.mpr hu).ne')
  have hden2_ne : p.1.1 * Real.sinh p.1.1 ^ 2 ≠ 0 :=
    mul_ne_zero hu.ne' (pow_ne_zero 2 (Real.sinh_pos_iff.mpr hu).ne')
  have hmc : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ 1 + Real.mulCoth x.1.1) p :=
    contDiffAt_const.add
      ((Real.contDiff_mulCoth (m := 1)).comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hq : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦
      c ^ 2 / (x.1.1 ^ 3 * Real.sinh x.1.1 ^ 2) * (1 + Real.mulCoth x.1.1)) p :=
    (contDiffAt_const.div ((h1.pow 3).mul hsh2) hden1_ne).mul hmc
  have hv : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ c / (x.1.1 * Real.sinh x.1.1 ^ 2)) p :=
    contDiffAt_const.div (h1.mul hsh2) hden2_ne
  exact (h2.prodMk hq).prodMk hv

/-- Non-vacuity witness for `hyp_stationary_param_integrals` and `hyp_stationary_param_inverse`:
for `α = 1`, there exist `ε > 0` and `C^2` functions `u, v : ℝ → ℝ` on `I = (-ε, ε)` yielding a
unit-speed `1`-stationary curve `t ↦ hypPsi (u t) (v t)` in `HypPlane` with `u > 0`, `u' ≠ 0`
everywhere on `I`, and non-constant geodesic curvature on `I`. -/
theorem exists_nonConstCurv_hypStationary_witness :
    ∃ (ε : ℝ) (u v : ℝ → ℝ), 0 < ε ∧
      let I : Set ℝ := Set.Ioo (-ε) ε
      (∀ t ∈ I, ContDiffAt ℝ 2 u t) ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 v t) ∧
      (∀ t ∈ I, 0 < u t) ∧
      (∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1) ∧
      IsHyperbolicStationary 1 (fun s ↦ hypPsi (u s) (v s)) I ∧
      (¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀) ∧
      (∀ t ∈ I, deriv u t ≠ 0) := by
  let c : ℝ := Real.sinh 1 / 2
  have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hc_pos : 0 < c := half_pos hsh1
  let q₀ : ℝ := Real.sqrt (3 / 4)
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr (by norm_num)
  have hq₀_sq : q₀ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  let x₀ : (ℝ × ℝ) × ℝ := ((1, q₀), 0)
  have hF_c1 : ContDiffAt ℝ 1 (hypWitnessField c) x₀ :=
    contDiffAt_hypWitnessField c (p := x₀) zero_lt_one
  obtain ⟨δ, hδ, a, r, L, K, hr_pos, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF_c1
  obtain ⟨X, hX0, hX_ode⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr_pos.le)
  have hX_deriv_Ioo : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt X (hypWitnessField c (X t)) t := by
    intro t ht
    have hsub : Set.Ioo (-δ) δ ⊆ Set.Icc (0 - δ) (0 + δ) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : Set.Icc (0 - δ) (0 + δ) ∈ 𝓝 t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub
    exact (hX_ode t (hsub ht)).hasDerivAt hmem
  let u : ℝ → ℝ := fun t ↦ (X t).1.1
  let q : ℝ → ℝ := fun t ↦ (X t).1.2
  let v : ℝ → ℝ := fun t ↦ (X t).2
  have hX_cont0 : ContinuousAt X 0 := (hX_deriv_Ioo 0 ⟨by linarith, hδ⟩).continuousAt
  have hu_cont0 : ContinuousAt u 0 :=
    (continuous_fst.comp continuous_fst).continuousAt.comp hX_cont0
  have hq_cont0 : ContinuousAt q 0 :=
    (continuous_snd.comp continuous_fst).continuousAt.comp hX_cont0
  have hu0 : u 0 = 1 := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) hX0
  have hq0 : q 0 = q₀ := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) hX0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < u t ∧ q₀ / 2 < q t :=
    (hu_cont0.eventually (Ioi_mem_nhds (by rw [hu0]; norm_num))).and
      (hq_cont0.eventually (Ioi_mem_nhds (by rw [hq0]; linarith)))
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp hev
  let ε : ℝ := min δ ρ
  have hε_pos : 0 < ε := lt_min hδ hρ_pos
  let I : Set ℝ := Set.Ioo (-ε) ε
  have hI_sub_δ : I ⊆ Set.Ioo (-δ) δ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left δ ρ], by linarith [ht.2, min_le_left δ ρ]⟩
  have hI_sub_ρ : ∀ t ∈ I, t ∈ Metric.ball (0 : ℝ) ρ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right δ ρ], by linarith [ht.2, min_le_right δ ρ]⟩
  have hu_pos : ∀ t ∈ I, 0 < u t := fun t ht ↦
    lt_trans (by norm_num) (hρ_ball (hI_sub_ρ t ht)).1
  have hq_pos : ∀ t ∈ I, 0 < q t := fun t ht ↦
    lt_trans (half_pos hq₀_pos) (hρ_ball (hI_sub_ρ t ht)).2
  have hu_has : ∀ t ∈ I, HasDerivAt u (q t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hX_deriv_Ioo t (hI_sub_δ ht))
  have hq_has : ∀ t ∈ I, HasDerivAt q
      (c ^ 2 / (u t ^ 3 * Real.sinh (u t) ^ 2) * (1 + u t * Real.coth (u t))) t := fun t ht ↦ by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hX_deriv_Ioo t (hI_sub_δ ht))
    exact h.congr_deriv (by
      change c ^ 2 / (u t ^ 3 * Real.sinh (u t) ^ 2) * (1 + Real.mulCoth (u t)) = _
      rw [Real.mulCoth_of_ne_zero (hu_pos t ht).ne'])
  have hv_has : ∀ t ∈ I, HasDerivAt v (c / (u t * Real.sinh (u t) ^ 2)) t := fun t ht ↦ by
    have h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t
      (hX_deriv_Ioo t (hI_sub_δ ht))
    exact h.congr_deriv rfl
  have hdu_eq : ∀ t ∈ I, deriv u t = q t := fun t ht ↦ (hu_has t ht).deriv
  have hdv_eq : ∀ t ∈ I, deriv v t = c / (u t * Real.sinh (u t) ^ 2) := fun t ht ↦
    (hv_has t ht).deriv
  have hd2u_eq : ∀ t ∈ I, deriv (deriv u) t =
      c ^ 2 / (u t ^ 3 * Real.sinh (u t) ^ 2) * (1 + u t * Real.coth (u t)) := fun t ht ↦ by
    have hev_du : deriv u =ᶠ[𝓝 t] q :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hdu_eq
    rw [hev_du.deriv_eq, (hq_has t ht).deriv]
  have hu_c1 : ∀ t ∈ I, ContDiffAt ℝ 1 u t :=
    contDiffAt_one_of_hasDerivAt_Ioo hu_has fun t ht ↦ (hq_has t ht).continuousAt
  have hq_c1 : ∀ t ∈ I, ContDiffAt ℝ 1 q t := by
    refine contDiffAt_one_of_hasDerivAt_Ioo
      (g := fun s ↦ c ^ 2 / (u s ^ 3 * Real.sinh (u s) ^ 2) * (1 + Real.mulCoth (u s)))
      (fun t ht ↦ (hq_has t ht).congr_deriv (by rw [Real.mulCoth_of_ne_zero (hu_pos t ht).ne']))
      fun t ht ↦ ?_
    have hden : u t ^ 3 * Real.sinh (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (hu_pos t ht).ne')
        (pow_ne_zero 2 (Real.sinh_pos_iff.mpr (hu_pos t ht)).ne')
    have hF2 : ContinuousAt (fun x : ℝ ↦
        c ^ 2 / (x ^ 3 * Real.sinh x ^ 2) * (1 + Real.mulCoth x)) (u t) :=
      (continuousAt_const.div ((continuousAt_id.pow 3).mul
        (Real.continuous_sinh.continuousAt.pow 2)) hden).mul
        (continuousAt_const.add Real.continuous_mulCoth.continuousAt)
    exact hF2.comp (hu_has t ht).continuousAt
  have hu_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 u t := contDiffAt_two_of_hasDerivAt_Ioo hu_has hq_c1
  have hv_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 v t := by
    refine contDiffAt_two_of_hasDerivAt_Ioo hv_has fun t ht ↦ ?_
    have hden : u t * Real.sinh (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (hu_pos t ht).ne' (pow_ne_zero 2 (Real.sinh_pos_iff.mpr (hu_pos t ht)).ne')
    have hFv : ContDiffAt ℝ 1 (fun x : ℝ ↦ c / (x * Real.sinh x ^ 2)) (u t) :=
      contDiffAt_const.div (contDiffAt_id.mul (Real.contDiff_sinh.contDiffAt.pow 2)) hden
    exact hFv.comp t (hu_c1 t ht)
  let H : ℝ → ℝ := fun t ↦ q t ^ 2 + c ^ 2 / (u t ^ 2 * Real.sinh (u t) ^ 2)
  have hH_deriv : ∀ t ∈ I, HasDerivAt H 0 t := fun t ht ↦ by
    have hu_t : 0 < u t := hu_pos t ht
    have hsh_t : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr hu_t).ne'
    have hden_ne : u t ^ 2 * Real.sinh (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hu_t.ne') (pow_ne_zero 2 hsh_t)
    have hd_q2 := (hq_has t ht).fun_pow 2
    have hd_u2 := (hu_has t ht).fun_pow 2
    have hd_sh : HasDerivAt (fun s ↦ Real.sinh (u s)) (Real.cosh (u t) * q t) t :=
      (Real.hasDerivAt_sinh (u t)).comp t (hu_has t ht)
    have hd_term := (hasDerivAt_const t (c ^ 2)).fun_div (hd_u2.fun_mul (hd_sh.fun_pow 2)) hden_ne
    refine (hd_q2.fun_add hd_term).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Real.coth_def]
    field_simp [hu_t.ne', hsh_t]
    ring
  have hH_eq_one : ∀ t ∈ I, H t = 1 := fun t ht ↦ by
    have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, hε_pos⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected
      (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hH_deriv s hs).deriv) ht h0_mem
    rw [hconst]
    dsimp only [H]
    rw [hu0, hq0, hq₀_sq]
    dsimp only [c]
    field_simp [hsh1.ne']
    ring
  have hunit : ∀ t ∈ I, hypSpeed (fun s ↦ hypPsi (u s) (v s)) t = 1 := fun t ht ↦ by
    rw [hypSpeed_hypPsi (hu_has t ht).differentiableAt (hv_has t ht).differentiableAt,
      hdu_eq t ht, hdv_eq t ht]
    have hsh_t : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr (hu_pos t ht)).ne'
    have hsq : q t ^ 2 + Real.sinh (u t) ^ 2 * (c / (u t * Real.sinh (u t) ^ 2)) ^ 2 = 1 := by
      have hH := hH_eq_one t ht
      dsimp only [H] at hH
      calc q t ^ 2 + Real.sinh (u t) ^ 2 * (c / (u t * Real.sinh (u t) ^ 2)) ^ 2
          = q t ^ 2 + c ^ 2 / (u t ^ 2 * Real.sinh (u t) ^ 2) := by
            field_simp [(hu_pos t ht).ne', hsh_t]
        _ = 1 := hH
    rw [hsq, Real.sqrt_one]
  have hd2v_eq : ∀ t ∈ I, deriv (deriv v) t =
      -c * q t * (Real.sinh (u t) + 2 * u t * Real.cosh (u t)) /
        (u t ^ 2 * Real.sinh (u t) ^ 3) := fun t ht ↦ by
    have hu_t : 0 < u t := hu_pos t ht
    have hsh_t : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr hu_t).ne'
    have hev_dv : deriv v =ᶠ[𝓝 t] fun s ↦ c / (u s * Real.sinh (u s) ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hdv_eq
    rw [hev_dv.deriv_eq]
    have hd_sh : HasDerivAt (fun s ↦ Real.sinh (u s)) (Real.cosh (u t) * q t) t :=
      (Real.hasDerivAt_sinh (u t)).comp t (hu_has t ht)
    have hden_ne : u t * Real.sinh (u t) ^ 2 ≠ 0 := mul_ne_zero hu_t.ne' (pow_ne_zero 2 hsh_t)
    have hdv2 := (hasDerivAt_const t c).fun_div ((hu_has t ht).fun_mul (hd_sh.fun_pow 2)) hden_ne
    rw [hdv2.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hu_t.ne', hsh_t]
    ring
  have hcurv_eq : ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      -c / (u t ^ 2 * Real.sinh (u t)) := fun t ht ↦ by
    have hu_t : 0 < u t := hu_pos t ht
    have hsh_t : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr hu_t).ne'
    rw [hypCurvature_eq_coord_of_contDiffAt (hu_c2 t ht) (hv_c2 t ht), hunit t ht,
      hdu_eq t ht, hdv_eq t ht, hd2u_eq t ht, hd2v_eq t ht, Real.coth_def]
    have hH : q t ^ 2 = 1 - c ^ 2 / (u t ^ 2 * Real.sinh (u t) ^ 2) := by
      have h1 := hH_eq_one t ht; dsimp only [H] at h1; linarith
    have hnum : (c / (u t * Real.sinh (u t) ^ 2) * Real.cosh (u t) *
        (2 * q t ^ 2 + (c / (u t * Real.sinh (u t) ^ 2)) ^ 2 * Real.sinh (u t) ^ 2) +
        Real.sinh (u t) * (q t * (-c * q t * (Real.sinh (u t) + 2 * u t * Real.cosh (u t)) /
          (u t ^ 2 * Real.sinh (u t) ^ 3)) -
          c ^ 2 / (u t ^ 3 * Real.sinh (u t) ^ 2) *
            (1 + u t * (Real.cosh (u t) / Real.sinh (u t))) *
            (c / (u t * Real.sinh (u t) ^ 2)))) = -c / (u t ^ 2 * Real.sinh (u t)) := by
      have hq_sq : q t * (-c * q t * (Real.sinh (u t) + 2 * u t * Real.cosh (u t)) /
          (u t ^ 2 * Real.sinh (u t) ^ 3)) =
          -c * q t ^ 2 * (Real.sinh (u t) + 2 * u t * Real.cosh (u t)) /
            (u t ^ 2 * Real.sinh (u t) ^ 3) := by ring
      rw [hq_sq, hH]
      field_simp [hu_t.ne', hsh_t]
      ring
    rw [hnum, one_pow, div_one]
  have hγ_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) t :=
    fun t ht ↦ ((contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      ((hu_c2 t ht).prodMk (hv_c2 t ht))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ val_hypPsi (u s) (v s))
  have hstat : IsHyperbolicStationary 1 (fun s ↦ hypPsi (u s) (v s)) I := by
    rw [isHyperbolicStationary_iff_curvature (convex_Ioo (-ε) ε) (a₀ := -ε / 2) (b₀ := ε / 2)
      (by linarith) (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun t ht ↦ hypPsi_eq_northPole_iff.not.mpr (hu_pos t ht).ne') hγ_c2
      (fun t ht ↦ by rw [hunit t ht]; exact zero_lt_one)]
    intro t ht
    rw [hypCurvature_eq_stationary_iff_coord (hu_pos t ht) (hu_has t ht).differentiableAt
      (hv_has t ht).differentiableAt, hcurv_eq t ht, hdv_eq t ht, hunit t ht]
    field_simp [(hu_pos t ht).ne', (Real.sinh_pos_iff.mpr (hu_pos t ht)).ne']
  have hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t = κ₀ := by
    rintro ⟨κ₀, hκ⟩
    have hu_mono : StrictMonoOn u I :=
      strictMonoOn_of_deriv_pos (convex_Ioo (-ε) ε)
        (fun t ht ↦ (hu_has t ht).continuousAt.continuousWithinAt)
        fun t ht ↦ by rw [hdu_eq t (interior_subset ht)]; exact hq_pos t (interior_subset ht)
    have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, hε_pos⟩
    have hhalf_mem : ε / 2 ∈ I := ⟨by linarith, half_lt_self hε_pos⟩
    have hu_lt : u 0 < u (ε / 2) := hu_mono h0_mem hhalf_mem (half_pos hε_pos)
    have hden_lt : u 0 ^ 2 * Real.sinh (u 0) < u (ε / 2) ^ 2 * Real.sinh (u (ε / 2)) := by
      have hsq_lt : u 0 ^ 2 < u (ε / 2) ^ 2 :=
        sq_lt_sq' (by linarith [hu_pos 0 h0_mem, hu_pos (ε / 2) hhalf_mem]) hu_lt
      have hsh_lt : Real.sinh (u 0) < Real.sinh (u (ε / 2)) := Real.sinh_strictMono hu_lt
      exact mul_lt_mul'' hsq_lt hsh_lt (sq_nonneg _) (Real.sinh_pos_iff.mpr (hu_pos 0 h0_mem)).le
    have hcurv_lt : hypCurvature (fun s ↦ hypPsi (u s) (v s)) 0 <
        hypCurvature (fun s ↦ hypPsi (u s) (v s)) (ε / 2) := by
      rw [hcurv_eq 0 h0_mem, hcurv_eq (ε / 2) hhalf_mem, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hc_pos
        (mul_pos (sq_pos_of_pos (hu_pos 0 h0_mem)) (Real.sinh_pos_iff.mpr (hu_pos 0 h0_mem)))
        hden_lt
    linarith [hκ 0 h0_mem, hκ (ε / 2) hhalf_mem]
  exact ⟨ε, u, v, hε_pos, hu_c2, hv_c2, hu_pos, hunit, hstat, hnc,
    fun t ht ↦ by rw [hdu_eq t ht]; exact (hq_pos t ht).ne'⟩

/-! #### 2.2 Non-constant-curvature spherical stationary curve witness -/

private noncomputable def sphWitnessField (c : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1.2, c ^ 2 / (p.1.1 ^ 3 * Real.sin p.1.1 ^ 2) *
      (1 + p.1.1 * (Real.cos p.1.1 / Real.sin p.1.1))),
    c / (p.1.1 * Real.sin p.1.1 ^ 2))

private lemma contDiffAt_sphWitnessField (c : ℝ) {p : (ℝ × ℝ) × ℝ}
    (hu : p.1.1 ∈ Set.Ioo 0 Real.pi) : ContDiffAt ℝ 1 (sphWitnessField c) p := by
  have h1 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ x.1.1) p :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ x.1.2) p :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have hsin : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ Real.sin x.1.1) p :=
    (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hcos : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ Real.cos x.1.1) p :=
    (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hsin_ne : Real.sin p.1.1 ≠ 0 := (Real.sin_pos_of_mem_Ioo hu).ne'
  have hden1_ne : p.1.1 ^ 3 * Real.sin p.1.1 ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hu.1.ne') (pow_ne_zero 2 hsin_ne)
  have hden2_ne : p.1.1 * Real.sin p.1.1 ^ 2 ≠ 0 :=
    mul_ne_zero hu.1.ne' (pow_ne_zero 2 hsin_ne)
  have hq : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦
      c ^ 2 / (x.1.1 ^ 3 * Real.sin x.1.1 ^ 2) *
        (1 + x.1.1 * (Real.cos x.1.1 / Real.sin x.1.1))) p :=
    (contDiffAt_const.div ((h1.pow 3).mul (hsin.pow 2)) hden1_ne).mul
      (contDiffAt_const.add (h1.mul (hcos.div hsin hsin_ne)))
  have hv : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × ℝ ↦ c / (x.1.1 * Real.sin x.1.1 ^ 2)) p :=
    contDiffAt_const.div (h1.mul (hsin.pow 2)) hden2_ne
  exact (h2.prodMk hq).prodMk hv

/-- Non-vacuity witness for `sph_stationary_param_integrals` and `sph_stationary_param_inverse`:
for `α = 1`, there exist `ε > 0` and `C^2` functions `u, v : ℝ → ℝ` on `I = (-ε, ε)` yielding a
unit-speed `1`-stationary curve `t ↦ sphPsi (u t) (v t)` in `Sphere2` with `u ∈ (0, π)`, `u' ≠ 0`
everywhere on `I`, and non-constant geodesic curvature on `I`. -/
theorem exists_nonConstCurv_sphStationary_witness :
    ∃ (ε : ℝ) (u v : ℝ → ℝ), 0 < ε ∧
      let I : Set ℝ := Set.Ioo (-ε) ε
      (∀ t ∈ I, ContDiffAt ℝ 2 u t) ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 v t) ∧
      (∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi) ∧
      (∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1) ∧
      IsSphericalStationary 1 (fun s ↦ sphPsi (u s) (v s)) I ∧
      (¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀) ∧
      (∀ t ∈ I, deriv u t ≠ 0) := by
  let c : ℝ := Real.pi / 4
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let q₀ : ℝ := Real.sqrt (3 / 4)
  have hq₀_pos : 0 < q₀ := Real.sqrt_pos.mpr (by norm_num)
  have hq₀_sq : q₀ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  let x₀ : (ℝ × ℝ) × ℝ := ((Real.pi / 2, q₀), 0)
  have hx₀_mem : x₀.1.1 ∈ Set.Ioo 0 Real.pi := by
    dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  have hF_c1 : ContDiffAt ℝ 1 (sphWitnessField c) x₀ :=
    contDiffAt_sphWitnessField c hx₀_mem
  obtain ⟨δ, hδ, a, r, L, K, hr_pos, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF_c1
  obtain ⟨X, hX0, hX_ode⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr_pos.le)
  have hX_deriv_Ioo : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt X (sphWitnessField c (X t)) t := by
    intro t ht
    have hsub : Set.Ioo (-δ) δ ⊆ Set.Icc (0 - δ) (0 + δ) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : Set.Icc (0 - δ) (0 + δ) ∈ 𝓝 t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub
    exact (hX_ode t (hsub ht)).hasDerivAt hmem
  let u : ℝ → ℝ := fun t ↦ (X t).1.1
  let q : ℝ → ℝ := fun t ↦ (X t).1.2
  let v : ℝ → ℝ := fun t ↦ (X t).2
  have hX_cont0 : ContinuousAt X 0 := (hX_deriv_Ioo 0 ⟨by linarith, hδ⟩).continuousAt
  have hu_cont0 : ContinuousAt u 0 :=
    (continuous_fst.comp continuous_fst).continuousAt.comp hX_cont0
  have hq_cont0 : ContinuousAt q 0 :=
    (continuous_snd.comp continuous_fst).continuousAt.comp hX_cont0
  have hu0 : u 0 = Real.pi / 2 := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) hX0
  have hq0 : q 0 = q₀ := congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) hX0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∧ q₀ / 2 < q t :=
    (hu_cont0.eventually (Ioo_mem_nhds (by rw [hu0]; linarith) (by rw [hu0]; linarith))).and
      (hq_cont0.eventually (Ioi_mem_nhds (by rw [hq0]; linarith)))
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp hev
  let ε : ℝ := min δ ρ
  have hε_pos : 0 < ε := lt_min hδ hρ_pos
  let I : Set ℝ := Set.Ioo (-ε) ε
  have hI_sub_δ : I ⊆ Set.Ioo (-δ) δ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left δ ρ], by linarith [ht.2, min_le_left δ ρ]⟩
  have hI_sub_ρ : ∀ t ∈ I, t ∈ Metric.ball (0 : ℝ) ρ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right δ ρ], by linarith [ht.2, min_le_right δ ρ]⟩
  have hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi := fun t ht ↦ by
    have h := (hρ_ball (hI_sub_ρ t ht)).1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hq_pos : ∀ t ∈ I, 0 < q t := fun t ht ↦
    lt_trans (half_pos hq₀_pos) (hρ_ball (hI_sub_ρ t ht)).2
  have hu_has : ∀ t ∈ I, HasDerivAt u (q t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hX_deriv_Ioo t (hI_sub_δ ht))
  have hq_has : ∀ t ∈ I, HasDerivAt q
      (c ^ 2 / (u t ^ 3 * Real.sin (u t) ^ 2) *
        (1 + u t * (Real.cos (u t) / Real.sin (u t)))) t := fun t ht ↦ by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hX_deriv_Ioo t (hI_sub_δ ht))
    exact h.congr_deriv rfl
  have hv_has : ∀ t ∈ I, HasDerivAt v (c / (u t * Real.sin (u t) ^ 2)) t := fun t ht ↦ by
    have h := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t
      (hX_deriv_Ioo t (hI_sub_δ ht))
    exact h.congr_deriv rfl
  have hdu_eq : ∀ t ∈ I, deriv u t = q t := fun t ht ↦ (hu_has t ht).deriv
  have hdv_eq : ∀ t ∈ I, deriv v t = c / (u t * Real.sin (u t) ^ 2) := fun t ht ↦
    (hv_has t ht).deriv
  have hd2u_eq : ∀ t ∈ I, deriv (deriv u) t =
      c ^ 2 / (u t ^ 3 * Real.sin (u t) ^ 2) *
        (1 + u t * (Real.cos (u t) / Real.sin (u t))) := fun t ht ↦ by
    have hev_du : deriv u =ᶠ[𝓝 t] q :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hdu_eq
    rw [hev_du.deriv_eq, (hq_has t ht).deriv]
  have hu_c1 : ∀ t ∈ I, ContDiffAt ℝ 1 u t :=
    contDiffAt_one_of_hasDerivAt_Ioo hu_has fun t ht ↦ (hq_has t ht).continuousAt
  have hq_c1 : ∀ t ∈ I, ContDiffAt ℝ 1 q t := by
    refine contDiffAt_one_of_hasDerivAt_Ioo hq_has fun t ht ↦ ?_
    have hsin_ne : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    have hden_ne : u t ^ 3 * Real.sin (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (hu_mem t ht).1.ne') (pow_ne_zero 2 hsin_ne)
    have hF2 : ContinuousAt (fun x : ℝ ↦
        c ^ 2 / (x ^ 3 * Real.sin x ^ 2) * (1 + x * (Real.cos x / Real.sin x))) (u t) :=
      (continuousAt_const.div ((continuousAt_id.pow 3).mul
        (Real.continuous_sin.continuousAt.pow 2)) hden_ne).mul
        (continuousAt_const.add (continuousAt_id.mul
          (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin_ne)))
    exact hF2.comp (hu_has t ht).continuousAt
  have hu_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 u t := contDiffAt_two_of_hasDerivAt_Ioo hu_has hq_c1
  have hv_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 v t := by
    refine contDiffAt_two_of_hasDerivAt_Ioo hv_has fun t ht ↦ ?_
    have hsin_ne : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    have hden_ne : u t * Real.sin (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (hu_mem t ht).1.ne' (pow_ne_zero 2 hsin_ne)
    have hFv : ContDiffAt ℝ 1 (fun x : ℝ ↦ c / (x * Real.sin x ^ 2)) (u t) :=
      contDiffAt_const.div (contDiffAt_id.mul (Real.contDiff_sin.contDiffAt.pow 2)) hden_ne
    exact hFv.comp t (hu_c1 t ht)
  let H : ℝ → ℝ := fun t ↦ q t ^ 2 + c ^ 2 / (u t ^ 2 * Real.sin (u t) ^ 2)
  have hH_deriv : ∀ t ∈ I, HasDerivAt H 0 t := fun t ht ↦ by
    have hu_t : 0 < u t := (hu_mem t ht).1
    have hsn_t : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    have hden_ne : u t ^ 2 * Real.sin (u t) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hu_t.ne') (pow_ne_zero 2 hsn_t)
    have hd_q2 := (hq_has t ht).fun_pow 2
    have hd_u2 := (hu_has t ht).fun_pow 2
    have hd_sn : HasDerivAt (fun s ↦ Real.sin (u s)) (Real.cos (u t) * q t) t :=
      (Real.hasDerivAt_sin (u t)).comp t (hu_has t ht)
    have hd_term := (hasDerivAt_const t (c ^ 2)).fun_div (hd_u2.fun_mul (hd_sn.fun_pow 2)) hden_ne
    refine (hd_q2.fun_add hd_term).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hu_t.ne', hsn_t]
    ring
  have hH_eq_one : ∀ t ∈ I, H t = 1 := fun t ht ↦ by
    have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, hε_pos⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected
      (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hH_deriv s hs).deriv) ht h0_mem
    rw [hconst]
    dsimp only [H]
    rw [hu0, hq0, hq₀_sq, Real.sin_pi_div_two]
    dsimp only [c]
    field_simp [hpi.ne']
    ring
  have hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1 := fun t ht ↦ by
    rw [sphSpeed_sphPsi (fun _ ↦ rfl) (hu_has t ht).differentiableAt
      (hv_has t ht).differentiableAt, hdu_eq t ht, hdv_eq t ht]
    have hsn_t : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    have hsq : q t ^ 2 + Real.sin (u t) ^ 2 * (c / (u t * Real.sin (u t) ^ 2)) ^ 2 = 1 := by
      have hH := hH_eq_one t ht
      dsimp only [H] at hH
      calc q t ^ 2 + Real.sin (u t) ^ 2 * (c / (u t * Real.sin (u t) ^ 2)) ^ 2
          = q t ^ 2 + c ^ 2 / (u t ^ 2 * Real.sin (u t) ^ 2) := by
            field_simp [(hu_mem t ht).1.ne', hsn_t]
        _ = 1 := hH
    rw [hsq, Real.sqrt_one]
  have hd2v_eq : ∀ t ∈ I, deriv (deriv v) t =
      -c * q t * (Real.sin (u t) + 2 * u t * Real.cos (u t)) /
        (u t ^ 2 * Real.sin (u t) ^ 3) := fun t ht ↦ by
    have hu_t : 0 < u t := (hu_mem t ht).1
    have hsn_t : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    have hev_dv : deriv v =ᶠ[𝓝 t] fun s ↦ c / (u s * Real.sin (u s) ^ 2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hdv_eq
    rw [hev_dv.deriv_eq]
    have hd_sn : HasDerivAt (fun s ↦ Real.sin (u s)) (Real.cos (u t) * q t) t :=
      (Real.hasDerivAt_sin (u t)).comp t (hu_has t ht)
    have hden_ne : u t * Real.sin (u t) ^ 2 ≠ 0 := mul_ne_zero hu_t.ne' (pow_ne_zero 2 hsn_t)
    have hdv2 := (hasDerivAt_const t c).fun_div ((hu_has t ht).fun_mul (hd_sn.fun_pow 2)) hden_ne
    rw [hdv2.deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hu_t.ne', hsn_t]
    ring
  have hcurv_eq : ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t =
      c / (u t ^ 2 * Real.sin (u t)) := fun t ht ↦ by
    have hu_t : 0 < u t := (hu_mem t ht).1
    have hsn_t : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    rw [sphCurvature_sphPsi_contDiff (fun _ ↦ rfl) (hu_c2 t ht) (hv_c2 t ht), hunit t ht,
      hdu_eq t ht, hdv_eq t ht, hd2u_eq t ht, hd2v_eq t ht]
    have hH : q t ^ 2 = 1 - c ^ 2 / (u t ^ 2 * Real.sin (u t) ^ 2) := by
      have h1 := hH_eq_one t ht; dsimp only [H] at h1; linarith
    have hnum : -(c / (u t * Real.sin (u t) ^ 2) * Real.cos (u t) *
        (2 * q t ^ 2 + (c / (u t * Real.sin (u t) ^ 2)) ^ 2 * Real.sin (u t) ^ 2) +
        Real.sin (u t) * (q t * (-c * q t * (Real.sin (u t) + 2 * u t * Real.cos (u t)) /
          (u t ^ 2 * Real.sin (u t) ^ 3)) -
          c ^ 2 / (u t ^ 3 * Real.sin (u t) ^ 2) * (1 + u t * (Real.cos (u t) / Real.sin (u t))) *
            (c / (u t * Real.sin (u t) ^ 2)))) = c / (u t ^ 2 * Real.sin (u t)) := by
      have hq_sq : q t * (-c * q t * (Real.sin (u t) + 2 * u t * Real.cos (u t)) /
          (u t ^ 2 * Real.sin (u t) ^ 3)) =
          -c * q t ^ 2 * (Real.sin (u t) + 2 * u t * Real.cos (u t)) /
            (u t ^ 2 * Real.sin (u t) ^ 3) := by ring
      rw [hq_sq, hH]
      field_simp [hu_t.ne', hsn_t]
      ring
    rw [hnum, one_pow, div_one]
  have hstat : IsSphericalStationary 1 (fun s ↦ sphPsi (u s) (v s)) I := by
    rw [isSphericalStationary_iff_curvature 1 _ (convex_Ioo (-ε) ε)
      ⟨-ε / 2, ⟨by linarith, by linarith⟩, ε / 2, ⟨by linarith, by linarith⟩, by linarith⟩]
    refine ⟨fun t ht ↦ sphPsi_ne_poles_of_mem_Ioo (hu_mem t ht) (v t),
      fun t ht ↦ contDiffAt_sphPsi (hu_c2 t ht) (hv_c2 t ht),
      fun t ht ↦ by rw [hunit t ht]; exact zero_lt_one, fun t ht ↦ ?_⟩
    rw [inner_sphNormal_sphRayTangent_sphPsi (fun _ ↦ rfl) (hu_mem t ht)
        (hu_has t ht).differentiableAt (hv_has t ht).differentiableAt,
      dist_sphPsi_northPole (hu_mem t ht).1.le (hu_mem t ht).2.le,
      hcurv_eq t ht, hdv_eq t ht, hunit t ht]
    field_simp [(hu_mem t ht).1.ne', (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne']
  have hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀ := by
    rintro ⟨κ₀, hκ⟩
    have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, hε_pos⟩
    have hev_eq : (fun s ↦ c / (u s ^ 2 * Real.sin (u s))) =ᶠ[𝓝 0] fun _ ↦ κ₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun s hs ↦
        (hcurv_eq s hs).symm.trans (hκ s hs)
    have hderiv0 : deriv (fun s ↦ c / (u s ^ 2 * Real.sin (u s))) 0 = 0 := by
      rw [hev_eq.deriv_eq, deriv_const]
    have hd_u2 := (hu_has 0 h0_mem).fun_pow 2
    have hd_sn : HasDerivAt (fun s ↦ Real.sin (u s)) (Real.cos (u 0) * q 0) 0 :=
      (Real.hasDerivAt_sin (u 0)).comp 0 (hu_has 0 h0_mem)
    have hden0 : u 0 ^ 2 * Real.sin (u 0) ≠ 0 := by
      rw [hu0, Real.sin_pi_div_two, mul_one]; exact pow_ne_zero 2 (by positivity)
    have hd_curv := (hasDerivAt_const (0 : ℝ) c).fun_div (hd_u2.fun_mul hd_sn) hden0
    have hval : deriv (fun s ↦ c / (u s ^ 2 * Real.sin (u s))) 0 =
        -c * (Real.pi * q₀) / (Real.pi / 2) ^ 4 := by
      rw [hd_curv.deriv, hu0, hq0, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hpi.ne']
      ring
    rw [hval] at hderiv0
    have hne : -c * (Real.pi * q₀) / (Real.pi / 2) ^ 4 ≠ 0 :=
      div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc_pos.ne') (mul_ne_zero hpi.ne' hq₀_pos.ne'))
        (pow_ne_zero 4 (by positivity))
    exact hne hderiv0
  exact ⟨ε, u, v, hε_pos, hu_c2, hv_c2, hu_mem, hunit, hstat, hnc,
    fun t ht ↦ by rw [hdu_eq t ht]; exact (hq_pos t ht).ne'⟩

/-! #### 2.3 Closed-curve and maximum-principle non-vacuity witnesses -/

/-- Non-vacuity witness for `hyperbolic_closed_stationary_eq_circle`: the centered circle
`t ↦ hypPsi 1 t` with `α = -coth 1` and period `2 * π > 0` satisfies all hypotheses of the
closed-curve classification theorem in `HypPlane`. -/
theorem exists_closed_hypStationary_witness :
    ∃ (α L : ℝ) (γ : ℝ → HypPlane), 0 < L ∧ Function.Periodic γ L ∧
      IsHyperbolicStationary α γ Set.univ := by
  refine ⟨-1 * Real.coth 1, 2 * Real.pi, fun t ↦ hypPsi 1 t, Real.two_pi_pos, ?_, ?_⟩
  · intro t
    apply TauCeti.HyperboloidSpace.ext
    rw [val_hypPsi, val_hypPsi]
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [hypPsiVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · exact (hypCircle_centered_northPole_stationary_iff (-1 * Real.coth 1) zero_lt_one).2.2.mpr rfl

/-- Non-vacuity witness for `spherical_closed_stationary_upperHemisphere_alpha_neg` and the
spherical lower-bound theorems (`spherical_stationary_alpha_gt_neg_one_of_periodic`,
`_of_isClosed_image`, and `_of_isClosed_in_punctured`): the centered parallel circle
`t ↦ sphPsi (π / 4) t` in `upperHemisphere` with `α = -(π / 4) * cot (π / 4) = -π / 4` satisfies
all hypotheses of those theorems. -/
theorem exists_closed_sphStationary_upper_witness :
    ∃ (α L : ℝ) (γ : ℝ → Sphere2), 0 < L ∧ Function.Periodic γ L ∧
      IsSphericalStationary α γ Set.univ ∧
      (∀ t : ℝ, γ t ∈ upperHemisphere) ∧
      IsClosed (γ '' Set.univ) ∧
      IsClosed
        ((Subtype.val : {p : Sphere2 // p ≠ sphNorthPole ∧ p ≠ -sphNorthPole} → Sphere2) ⁻¹'
          (γ '' Set.univ)) ∧
      sphNorthPole ∉ closure (γ '' Set.univ) ∧
      (γ '' Set.univ ∩ upperHemisphere).Nonempty := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  let γ : ℝ → Sphere2 := fun t ↦ sphPsi (Real.pi / 4) t
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    ext i; fin_cases i <;>
      simp [γ, sphPsiVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hstat : IsSphericalStationary (-(Real.pi / 4) * Real.cot (Real.pi / 4)) γ Set.univ :=
    (sphCircle_centered_northPole_stationary_iff _ hr).mpr rfl
  have hupper : ∀ t : ℝ, γ t ∈ upperHemisphere := fun t ↦ by
    rw [mem_upperHemisphere_iff_dist, dist_sphPsi_northPole hr.1.le hr.2.le]
    linarith
  have hγ_cont : Continuous γ := by
    have hval : Continuous (fun t : ℝ ↦ (γ t).val.1) :=
      (contDiff_sphPsiVec.comp
        ((contDiff_const (c := Real.pi / 4)).prodMk contDiff_id)).continuous
    have hsub : Continuous (fun t : ℝ ↦ (γ t).val) := hval.subtype_mk _
    have hcomp := (SpaceForm.SphereSpace.toSphereHomeomorph 2 1).symm.continuous.comp hsub
    simpa [Function.comp_def, SpaceForm.SphereSpace.toSphereHomeomorph_symm_apply] using hcomp
  have himg_eq : γ '' Set.univ = γ '' Set.Icc 0 (2 * Real.pi) := by
    ext p; constructor
    · rintro ⟨t, -, rfl⟩
      obtain ⟨y, hy, hγy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨y, Set.Ico_subset_Icc_self hy, hγy.symm⟩
    · rintro ⟨t, -, rfl⟩; exact ⟨t, Set.mem_univ t, rfl⟩
  have hclosed : IsClosed (γ '' Set.univ) := by
    rw [himg_eq]
    exact (isCompact_Icc.image hγ_cont).isClosed
  have hclosed_punc : IsClosed
      ((Subtype.val : {p : Sphere2 // p ≠ sphNorthPole ∧ p ≠ -sphNorthPole} → Sphere2) ⁻¹'
        (γ '' Set.univ)) :=
    hclosed.preimage continuous_subtype_val
  have hN_not : sphNorthPole ∉ closure (γ '' Set.univ) := by
    rw [hclosed.closure_eq]
    rintro ⟨t, -, ht⟩
    have hd := congrArg (fun p : Sphere2 ↦ dist p sphNorthPole) ht
    rw [dist_sphPsi_northPole hr.1.le hr.2.le, dist_self] at hd
    linarith
  exact ⟨-(Real.pi / 4) * Real.cot (Real.pi / 4), 2 * Real.pi, γ, Real.two_pi_pos, hper, hstat,
    hupper, hclosed, hclosed_punc, hN_not, ⟨γ 0, ⟨0, Set.mem_univ 0, rfl⟩, hupper 0⟩⟩

/-- Non-vacuity witness for `hyperbolic_stationary_unbounded_of_proper`: for `α = 0 ≥ -1`, the
non-radial geodesic `γ` on `I = Set.univ` is `0`-stationary and proper into `HypPlane`, and its
image is unbounded. -/
theorem exists_hypStationary_unbounded_of_proper_witness :
    ∃ (α : ℝ) (γ : ℝ → HypPlane), -1 ≤ α ∧ IsHyperbolicStationary α γ Set.univ ∧
      IsProperMap (fun t : (Set.univ : Set ℝ) ↦ γ t.1) ∧
      ¬ Bornology.IsBounded (γ '' Set.univ) := by
  let a : LorentzSpace := (1, !₂[Real.sqrt 2, 0])
  let p₀ : HypPlane := hypPsi (Real.arsinh 1) 0; let wVec : LorentzSpace := (0, !₂[0, 1])
  have hw_mem : wVec ∈ TauCeti.Hyperboloid.tangent p₀.toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, val_hypPsi, PiLp.inner_apply, Fin.sum_univ_two]
    simp [wVec, hypPsiVec_snd_zero, hypPsiVec_snd_one]
  have hw_unit : TauCeti.lorentzForm wVec wVec = 1 := by
    rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [wVec]
  let γ : ℝ → HypPlane := TauCeti.HyperboloidSpace.geodesicLine p₀ ⟨wVec, hw_mem⟩ hw_unit
  have hγ_val : ∀ s : ℝ, (γ s).toHyperboloid.1 =
      (Real.cosh s * Real.sqrt 2, !₂[Real.cosh s, Real.sinh s]) := fun s ↦ by
    rw [TauCeti.HyperboloidSpace.val_geodesicLine, val_hypPsi]
    refine Prod.ext (by simp [wVec, hypPsiVec_fst, Real.cosh_arsinh]; norm_num) ?_
    ext i; fin_cases i <;> simp [wVec, hypPsiVec_snd_zero, hypPsiVec_snd_one]
  let e₀ : LorentzSpace := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  let e₁ : LorentzSpace := (0, !₂[1, 0]); let e₂ : LorentzSpace := (0, !₂[0, 1])
  have hγ_decomp : (fun s ↦ (γ s).toHyperboloid.1) = fun s ↦
      (Real.cosh s * Real.sqrt 2) • e₀ + Real.cosh s • e₁ + Real.sinh s • e₂ := funext fun s ↦ by
    rw [hγ_val s]
    refine Prod.ext (by simp [e₀, e₁, e₂]) ?_
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hγ_c2 : ContDiff ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) := by rw [hγ_decomp]; fun_prop
  have hγ_deriv : ∀ t : ℝ, deriv (fun s ↦ (γ s).toHyperboloid.1) t =
      (Real.sinh t * Real.sqrt 2, !₂[Real.sinh t, Real.cosh t]) := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ (Real.cosh s * Real.sqrt 2) • e₀ + Real.cosh s • e₁ +
        Real.sinh s • e₂) ((Real.sinh t * Real.sqrt 2) • e₀ + Real.sinh t • e₁ +
        Real.cosh t • e₂) t :=
      ((((Real.hasDerivAt_cosh t).mul_const (Real.sqrt 2)).smul_const e₀).add
        ((Real.hasDerivAt_cosh t).smul_const e₁)).add ((Real.hasDerivAt_sinh t).smul_const e₂)
    rw [hγ_decomp, hd.deriv]
    refine Prod.ext (by simp [e₀, e₁, e₂]) ?_
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hγ_second : ∀ t : ℝ, deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t =
      (γ t).toHyperboloid.1 := fun t ↦ by
    have hfn : deriv (fun s ↦ (γ s).toHyperboloid.1) = fun s ↦
        (Real.sinh s * Real.sqrt 2) • e₀ + Real.sinh s • e₁ + Real.cosh s • e₂ := funext fun s ↦ by
      rw [hγ_deriv s]
      refine Prod.ext (by simp [e₀, e₁, e₂]) ?_
      ext i; fin_cases i <;> simp [e₀, e₁, e₂]
    have hd : HasDerivAt (fun s ↦ (Real.sinh s * Real.sqrt 2) • e₀ + Real.sinh s • e₁ +
        Real.cosh s • e₂) ((Real.cosh t * Real.sqrt 2) • e₀ + Real.cosh t • e₁ +
        Real.sinh t • e₂) t :=
      ((((Real.hasDerivAt_sinh t).mul_const (Real.sqrt 2)).smul_const e₀).add
        ((Real.hasDerivAt_sinh t).smul_const e₁)).add ((Real.hasDerivAt_cosh t).smul_const e₂)
    rw [hfn, hd.deriv, hγ_val t]
    refine Prod.ext (by simp [e₀, e₁, e₂]) ?_
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hsp1 : ∀ t : ℝ, hypSpeed γ t = 1 := fun t ↦ by
    rw [hypSpeed_def, hγ_deriv t, TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    refine (congrArg Real.sqrt ?_).trans Real.sqrt_one
    calc Real.sinh t * Real.sinh t + Real.cosh t * Real.cosh t -
          Real.sinh t * Real.sqrt 2 * (Real.sinh t * Real.sqrt 2)
        = Real.cosh t ^ 2 - Real.sinh t ^ 2 * (Real.sqrt 2 ^ 2 - 1) := by ring
      _ = Real.cosh t ^ 2 - Real.sinh t ^ 2 := by norm_num
      _ = 1 := hcs
  have hstat : IsHyperbolicStationary 0 γ Set.univ := by
    rw [isHyperbolicStationary_iff_curvature convex_univ (a₀ := 0) (b₀ := 1) zero_lt_one
      (subset_univ _)
      (fun t _ heq ↦ by
        have h1 := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.1) heq
        rw [hγ_val t, val_hypNorthPole] at h1
        have hle1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
        have hlt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        nlinarith)
      (fun t _ ↦ (hγ_c2.of_le (by decide)).contDiffAt)
      (fun t _ ↦ by rw [hsp1 t]; exact zero_lt_one)]
    intro t _
    rw [hypCurvature_def, hγ_second t, TauCeti.lorentzForm_comm, lorentzForm_hypInwardNormal_pos]
    simp
  have hproper : IsProperMap (fun t : (Set.univ : Set ℝ) ↦ γ t.1) := by
    have hcont : Continuous γ :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        rw [Metric.continuousAt_iff']; intro ε hε
        let g : ℝ → ℝ := fun y ↦ -TauCeti.lorentzForm (γ y).toHyperboloid.1 (γ t).toHyperboloid.1
        have hg_cont : ContinuousAt g t :=
          ((TauCeti.lorentzForm (E := EuclideanSpace ℝ (Fin 2))).continuous₂.continuousAt.comp
            ((hstat.2.1 t trivial).continuousAt.prodMk continuousAt_const)).neg
        have hg_ge : ∀ y, g y ∈ Set.Ici (1 : ℝ) := fun y ↦ by
          dsimp only [g]; rw [← TauCeti.HyperboloidSpace.cosh_dist (γ y) (γ t)]
          exact Real.one_le_cosh _
        have hg_t : g t = 1 := by
          dsimp only [g]; rw [(γ t).lorentzForm_self_eq_neg_one]; norm_num
        have htend : Tendsto (fun y ↦ Real.arcosh (g y)) (𝓝 t) (𝓝 0) := by
          have h1 : Tendsto g (𝓝 t) (𝓝[Set.Ici 1] 1) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g (hg_t ▸ hg_cont.tendsto)
              (Eventually.of_forall hg_ge)
          have h2 := (Real.continuousOn_arcosh 1 (le_rfl : (1 : ℝ) ∈ Set.Ici 1)).tendsto.comp h1
          rwa [Real.arcosh_zero] at h2
        refine (Metric.tendsto_nhds.mp htend ε hε).mono fun y hy ↦ ?_
        have hd : dist (γ y) (γ t) = Real.arcosh (g y) := by
          dsimp only [g]
          rw [← TauCeti.HyperboloidSpace.cosh_dist (γ y) (γ t), Real.arcosh_cosh dist_nonneg]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.arcosh_nonneg (hg_ge y))] at hy
        rwa [hd]
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont.comp continuous_subtype_val, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall hypNorthPole
    let M : ℝ := max R 0
    have hM : 0 ≤ M := le_max_right R 0
    have hsub : (fun t : (Set.univ : Set ℝ) ↦ γ t.1) ⁻¹' K ⊆
        Subtype.val ⁻¹' Set.Icc (-M) M := by
      intro x hx
      rcases x with ⟨t, _⟩
      have hdist : dist (γ t) hypNorthPole ≤ M :=
        (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
      have hcosh : Real.cosh |t| ≤ Real.cosh M := by
        calc Real.cosh |t| = Real.cosh t := Real.cosh_abs t
          _ ≤ Real.cosh t * Real.sqrt 2 :=
            le_mul_of_one_le_right (Real.cosh_pos t).le (Real.le_sqrt_of_sq_le (by norm_num))
          _ = (γ t).toHyperboloid.1.1 := (congrArg Prod.fst (hγ_val t)).symm
          _ = Real.cosh (dist (γ t) hypNorthPole) := by
            rw [hypNorthPole_def, TauCeti.HyperboloidSpace.cosh_dist_origin_right]
          _ ≤ Real.cosh M := Real.cosh_le_cosh.mpr (by
            rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hM]; exact hdist)
      have habs : |t| ≤ M := (Real.cosh_le_cosh.trans (by
        rw [abs_of_nonneg (abs_nonneg t), abs_of_nonneg hM])).mp hcosh
      exact abs_le.mp habs
    have hclosed : IsClosed ((fun t : (Set.univ : Set ℝ) ↦ γ t.1) ⁻¹' K) :=
      hK.isClosed.preimage (hcont.comp continuous_subtype_val)
    have hcomp_Icc : IsCompact (Subtype.val ⁻¹' Set.Icc (-M) M : Set (Set.univ : Set ℝ)) :=
      (Homeomorph.Set.univ ℝ).isCompact_preimage.mpr isCompact_Icc
    exact hcomp_Icc.of_isClosed_subset hclosed hsub
  exact ⟨0, γ, by norm_num, hstat, hproper,
    hyperbolic_stationary_unbounded_of_proper (by norm_num) isOpen_univ ⟨0, Set.mem_univ 0⟩
      convex_univ hstat hproper⟩

/-- Non-vacuity witness for `spherical_closed_stationary_lowerHemisphere_alpha_pos`: the centered
parallel circle `t ↦ sphPsi (3 * π / 4) t` in `lowerHemisphere` with
`α = -(3 * π / 4) * cot (3 * π / 4) = 3 * π / 4` satisfies all hypotheses of the lower-hemisphere
closed-curve theorem. -/
theorem exists_closed_sphStationary_lower_witness :
    ∃ (α L : ℝ) (γ : ℝ → Sphere2), 0 < L ∧ Function.Periodic γ L ∧
      (∀ t : ℝ, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
      (∀ t : ℝ, 0 < sphSpeed γ t) ∧
      (∀ a b : ℝ, a < b →
        (∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) →
        IsSphericalStationaryOn α γ a b) ∧
      (∀ t : ℝ, γ t ∈ lowerHemisphere) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : 3 * Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  let γ : ℝ → Sphere2 := fun t ↦ sphPsi (3 * Real.pi / 4) t
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    ext i; fin_cases i <;>
      simp [γ, sphPsiVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hstat :
      IsSphericalStationary (-(3 * Real.pi / 4) * Real.cot (3 * Real.pi / 4)) γ Set.univ :=
    (sphCircle_centered_northPole_stationary_iff _ hr).mpr rfl
  have hstat' := (isSphericalStationary_def _ γ Set.univ).mp hstat
  have hlower : ∀ t : ℝ, γ t ∈ lowerHemisphere := fun t ↦ by
    rw [mem_lowerHemisphere_iff_dist, dist_sphPsi_northPole hr.1.le hr.2.le]
    linarith
  exact ⟨-(3 * Real.pi / 4) * Real.cot (3 * Real.pi / 4), 2 * Real.pi, γ, Real.two_pi_pos, hper,
    fun t ↦ hstat'.2.1 t (Set.mem_univ t), fun t ↦ hstat'.2.2.1 t (Set.mem_univ t),
    fun a b hab _ ↦ hstat'.2.2.2 a b hab (Set.subset_univ _), hlower⟩

end Papers.arxiv_2510_00544
