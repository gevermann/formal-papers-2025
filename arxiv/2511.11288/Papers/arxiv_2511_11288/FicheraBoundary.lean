module

/-
Source paper attribution (adapted work):
Ruslan R. Boyko, "On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context
of Option Pricing in the Heston Model", arXiv:2511.11288 (v1), https://arxiv.org/abs/2511.11288.
Copyright (c) 2025 Ruslan R. Boyko, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see Section 5
of CC BY 4.0 for the disclaimer of warranties). This Lean 4 file is an AI-generated formalization
adapted from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.PDE.DegenerateParabolic.Fichera

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Heston Pricing Operators and Fichera Boundary Classification

This module formalizes the degenerate parabolic pricing operators and Fichera boundary-value
analysis for the Heston stochastic volatility model and the Heston–Loewenstein–Willard (HLW)
special case studied in Section 1, Subsection 1.1, and Section 2 of Ruslan R. Boyko,
*On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context of Option Pricing
in the Heston Model* (`arXiv:2511.11288v1`).

Working in space-time coordinates `x = (S, v, t)` on `EuclideanSpace ℝ (Fin 3)` via `hestonPoint`,
we connect the coordinate-form Heston pricing operator `hestonPricingOp` and its HLW specialization
`hlwPricingOp` to the general second-order non-divergence operator
`DegenerateParabolic.ellipticParabolicOp`, compute the divergence-corrected Fichera drift
`DegenerateParabolic.ficheraVector` and Fichera function `DegenerateParabolic.ficheraFunction`,
and classify all four finite faces of the Heston cylinder `(0, ∞) × (0, ∞) × (0, T)` into
`ficheraSigma0`, `ficheraSigma1`, `ficheraSigma2`, and `ficheraSigma3`. In particular, we establish
that a boundary condition on the zero-variance wall `v = 0` is omitted from the Fichera–Dirichlet
locus `ficheraSigma2 ∪ ficheraSigma3` if and only if the Feller condition `σ ^ 2 / 2 ≤ κ * θ`
holds, whereas in the HLW model (`σ > 0`) the Fichera function on `v = 0` equals `σ ^ 2 / 2 > 0`,
so only the terminal condition at `t = T` is prescribed.

## Main declarations

* `Papers.arxiv_2511_11288.hestonPoint`: coordinate embedding
  `(S, v, t) ↦ EuclideanSpace ℝ (Fin 3)` with projection lemmas `hestonPoint_apply_zero`,
  `hestonPoint_apply_one`, `hestonPoint_apply_two`.
* `Papers.arxiv_2511_11288.hestonPricingOp`, `Papers.arxiv_2511_11288.hlwPricingOp`:
  coordinate-form differential operators for the general Heston option pricing PDE and the
  Heston–Loewenstein–Willard special case, with algebraic and calculus linearity lemmas.
* `Papers.arxiv_2511_11288.hestonDiffusionMatrix`, `Papers.arxiv_2511_11288.hestonDriftVector`,
  `Papers.arxiv_2511_11288.hestonReaction`, `Papers.arxiv_2511_11288.hlwDiffusionMatrix`,
  `Papers.arxiv_2511_11288.hlwDriftVector`: non-divergence coefficient fields on
  `EuclideanSpace ℝ (Fin 3)`, together with symmetry `hestonDiffusionMatrix_isSymm`,
  completed-square quadratic form `hestonDiffusionMatrix_toQuadraticForm_eq`, positive
  semidefiniteness `hestonDiffusionMatrix_posSemidef`, and operator bridges
  `ellipticParabolicOp_heston_eq_hestonPricingOp` and `ellipticParabolicOp_hlw_eq_hlwPricingOp`.
* `Papers.arxiv_2511_11288.ficheraVector_heston`,
  `Papers.arxiv_2511_11288.ficheraFunction_heston`,
  `Papers.arxiv_2511_11288.ficheraVector_hlw`, `Papers.arxiv_2511_11288.ficheraFunction_hlw`:
  explicit Fichera drift vector and Fichera function formulas in `(S, v, t)` coordinates.
* `Papers.arxiv_2511_11288.hestonDomain`, `Papers.arxiv_2511_11288.hestonTerminalFace`,
  `Papers.arxiv_2511_11288.hestonInitialFace`, `Papers.arxiv_2511_11288.hestonSpotZeroFace`,
  `Papers.arxiv_2511_11288.hestonVolZeroFace`, `Papers.arxiv_2511_11288.hestonFiniteBoundary`,
  `Papers.arxiv_2511_11288.hestonBoundaryNormal`: finite boundary faces and unit inward normal
  field for `(0, ∞) × (0, ∞) × (0, T)`.
* `Papers.arxiv_2511_11288.hestonTerminalFace_subset_ficheraSigma2`,
  `Papers.arxiv_2511_11288.hestonInitialFace_subset_ficheraSigma1`,
  `Papers.arxiv_2511_11288.hestonSpotZeroFace_subset_ficheraSigma0`,
  `Papers.arxiv_2511_11288.ficheraFunction_heston_of_mem_volZeroFace`,
  `Papers.arxiv_2511_11288.hestonVolZeroFace_disjoint_ficheraDirichlet_iff`,
  `Papers.arxiv_2511_11288.hestonFicheraDirichlet_eq_terminalFace_of_le`,
  `Papers.arxiv_2511_11288.hestonFicheraDirichlet_eq_terminalFace_union_volZeroFace_of_lt`,
  `Papers.arxiv_2511_11288.hestonFicheraDirichlet_eq_terminalFace_iff`,
  `Papers.arxiv_2511_11288.hlw_fichera_boundary_classification`: complete Fichera boundary
  classification and sharp Feller characterization for the Heston and HLW pricing PDEs.

## Source correspondence

* `Boyko-Uniqueness_Heston.tex`:
  * Section 1 (`\eqref{eq:Heston_fund}`, `\eqref{eq:Heston_fund_cond}`) — `hestonPoint`,
    `hestonPricingOp`, `hestonDiffusionMatrix`, `hestonDriftVector`, `hestonReaction`,
    `ellipticParabolicOp_heston_eq_hestonPricingOp`.
  * Subsection 1.1 (`\eqref{eq:diff_oper}`, Fichera function display, `\eqref{Feller}`) —
    `hestonDiffusionMatrix_isSymm`, `hestonDiffusionMatrix_toQuadraticForm_eq`,
    `hestonDiffusionMatrix_posSemidef`, `ficheraVector_heston`, `ficheraFunction_heston`,
    `hestonTerminalFace_subset_ficheraSigma2`, `hestonInitialFace_subset_ficheraSigma1`,
    `hestonSpotZeroFace_subset_ficheraSigma0`, `ficheraFunction_heston_of_mem_volZeroFace`,
    `hestonVolZeroFace_subset_ficheraSigma1_of_lt`,
    `hestonVolZeroFace_subset_ficheraSigma0_of_eq`,
    `hestonVolZeroFace_subset_ficheraSigma2_of_lt`,
    `hestonVolZeroFace_disjoint_ficheraDirichlet_iff`,
    `hestonFicheraDirichlet_eq_terminalFace_of_le`,
    `hestonFicheraDirichlet_eq_terminalFace_union_volZeroFace_of_lt`,
    `hestonFicheraDirichlet_eq_terminalFace_iff`.
  * Section 2 (`\eqref{eq:H1}` and Fichera boundary analysis) — `hlwPricingOp`,
    `hlwPricingOp_eq_hestonPricingOp`, `hlwDiffusionMatrix`, `hlwDriftVector`,
    `ellipticParabolicOp_hlw_eq_hlwPricingOp`, `ficheraFunction_hlw`,
    `ficheraFunction_hlw_of_mem_volZeroFace`, `hestonVolZeroFace_subset_ficheraSigma1_hlw`,
    `hlwFicheraDirichlet_eq_terminalFace`, `hlw_fichera_boundary_classification`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Set PaperLib.DegenerateParabolic
open scoped Topology

namespace Papers.arxiv_2511_11288

/-! ### 1. Coordinate Embedding and Heston Differential Operators -/

section CoordinatesAndOperators

/-- Space-time coordinate embedding `(S, v, t) ↦ (S, v, t) ∈ EuclideanSpace ℝ (Fin 3)` placing the
spot price `S` at index `0`, variance `v` at index `1`, and time `t` at index `2`. -/
def hestonPoint (S v t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![S, v, t]

theorem hestonPoint_def (S v t : ℝ) :
    hestonPoint S v t = WithLp.toLp 2 ![S, v, t] := by
  rfl

@[simp, grind =]
theorem hestonPoint_apply_zero (S v t : ℝ) : hestonPoint S v t 0 = S := by
  rfl

@[simp, grind =]
theorem hestonPoint_apply_one (S v t : ℝ) : hestonPoint S v t 1 = v := by
  rfl

@[simp, grind =]
theorem hestonPoint_apply_two (S v t : ℝ) : hestonPoint S v t 2 = t := by
  rfl

@[simp]
theorem hestonPoint_eta (x : EuclideanSpace ℝ (Fin 3)) :
    hestonPoint (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- Decomposition of `hestonPoint S v t` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem hestonPoint_eq_sum_single (S v t : ℝ) :
    hestonPoint S v t =
      S • EuclideanSpace.single 0 1 +
        v • EuclideanSpace.single 1 1 +
        t • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

/-- General Heston option pricing differential operator in coordinates `(S, v, t)`:
`(v S² / 2) V_{SS} + ρ σ v S V_{Sv} + (v σ² / 2) V_{vv} + (r - q) S V_S`
`+ (κ (θ - v) - lam v) V_v - r V + V_t`. -/
def hestonPricingOp (r q κ θ σ ρ lam : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) : ℝ :=
  v * S ^ 2 / 2 * deriv (deriv (fun s ↦ V s v t)) S +
    ρ * σ * v * S * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S +
    v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ V S w t)) v +
    (r - q) * S * deriv (fun s ↦ V s v t) S +
    (κ * (θ - v) - lam * v) * deriv (fun w ↦ V S w t) v -
    r * V S v t +
    deriv (fun τ ↦ V S v τ) t

theorem hestonPricingOp_def (r q κ θ σ ρ lam : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hestonPricingOp r q κ θ σ ρ lam V S v t =
      v * S ^ 2 / 2 * deriv (deriv (fun s ↦ V s v t)) S +
        ρ * σ * v * S * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S +
        v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ V S w t)) v +
        (r - q) * S * deriv (fun s ↦ V s v t) S +
        (κ * (θ - v) - lam * v) * deriv (fun w ↦ V S w t) v -
        r * V S v t +
        deriv (fun τ ↦ V S v τ) t := by
  rfl

@[simp, grind =]
theorem hestonPricingOp_zero (r q κ θ σ ρ lam S v t : ℝ) :
    hestonPricingOp r q κ θ σ ρ lam 0 S v t = 0 := by
  have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
  simp [hestonPricingOp, h0]

@[simp]
theorem hestonPricingOp_const (r q κ θ σ ρ lam c S v t : ℝ) :
    hestonPricingOp r q κ θ σ ρ lam (fun _ _ _ ↦ c) S v t = -r * c := by
  have hc : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
  simp only [hestonPricingOp, hc, h0]
  ring

@[simp, grind =]
theorem hestonPricingOp_neg (r q κ θ σ ρ lam : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hestonPricingOp r q κ θ σ ρ lam (-V) S v t =
      -hestonPricingOp r q κ θ σ ρ lam V S v t := by
  have hS1 : deriv (fun s ↦ -V s v t) = fun s ↦ -deriv (fun s' ↦ V s' v t) s :=
    funext fun _ ↦ deriv.neg
  have hS2 : deriv (fun s ↦ -deriv (fun s' ↦ V s' v t) s) S =
      -deriv (deriv (fun s' ↦ V s' v t)) S := deriv.neg
  have hv1 : deriv (fun w ↦ -V S w t) = fun w ↦ -deriv (fun w' ↦ V S w' t) w :=
    funext fun _ ↦ deriv.neg
  have hv2 : deriv (fun w ↦ -deriv (fun w' ↦ V S w' t) w) v =
      -deriv (deriv (fun w' ↦ V S w' t)) v := deriv.neg
  have hSv1 : (fun s ↦ deriv (fun w ↦ -V s w t) v) =
      fun s ↦ -deriv (fun w ↦ V s w t) v := funext fun _ ↦ deriv.neg
  have hSv2 : deriv (fun s ↦ -deriv (fun w ↦ V s w t) v) S =
      -deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S := deriv.neg
  have ht : deriv (fun τ ↦ -V S v τ) t = -deriv (fun τ ↦ V S v τ) t := deriv.neg
  simp only [hestonPricingOp, Pi.neg_apply, hS1, hS2, hv1, hv2, hSv1, hSv2, ht]
  ring

@[simp, grind =]
theorem hestonPricingOp_smul (r q κ θ σ ρ lam c : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hestonPricingOp r q κ θ σ ρ lam (c • V) S v t =
      c * hestonPricingOp r q κ θ σ ρ lam V S v t := by
  have hS1 : deriv (fun s ↦ c * V s v t) = fun s ↦ c * deriv (fun s' ↦ V s' v t) s :=
    funext fun _ ↦ deriv_const_mul_field c
  have hS2 : deriv (fun s ↦ c * deriv (fun s' ↦ V s' v t) s) S =
      c * deriv (deriv (fun s' ↦ V s' v t)) S := deriv_const_mul_field c
  have hv1 : deriv (fun w ↦ c * V S w t) = fun w ↦ c * deriv (fun w' ↦ V S w' t) w :=
    funext fun _ ↦ deriv_const_mul_field c
  have hv2 : deriv (fun w ↦ c * deriv (fun w' ↦ V S w' t) w) v =
      c * deriv (deriv (fun w' ↦ V S w' t)) v := deriv_const_mul_field c
  have hSv1 : (fun s ↦ deriv (fun w ↦ c * V s w t) v) =
      fun s ↦ c * deriv (fun w ↦ V s w t) v := funext fun _ ↦ deriv_const_mul_field c
  have hSv2 : deriv (fun s ↦ c * deriv (fun w ↦ V s w t) v) S =
      c * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S := deriv_const_mul_field c
  have ht : deriv (fun τ ↦ c * V S v τ) t = c * deriv (fun τ ↦ V S v τ) t :=
    deriv_const_mul_field c
  simp only [hestonPricingOp, Pi.smul_apply, smul_eq_mul, hS1, hS2, hv1, hv2, hSv1, hSv2, ht]
  ring

private lemma deriv_deriv_add_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y ↦ f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have h_eq : deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y :=
    (hf_ev.and hg_ev).mono fun _ ⟨hfy, hgy⟩ ↦ (hfy.hasDerivAt.add hgy.hasDerivAt).deriv
  have hdf_ev : deriv f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y 1 :=
    hf_ev.mono fun y hfy ↦ (hfy.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
  have hdg_ev : deriv g =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y 1 :=
    hg_ev.mono fun y hgy ↦ (hgy.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    (hf.hasFDerivAt_fderiv_apply le_rfl 1).differentiableAt.congr_of_eventuallyEq hdf_ev
  have hdg : DifferentiableAt ℝ (deriv g) x :=
    (hg.hasFDerivAt_fderiv_apply le_rfl 1).differentiableAt.congr_of_eventuallyEq hdg_ev
  rw [h_eq.deriv_eq]
  exact (hdf.hasDerivAt.add hdg.hasDerivAt).deriv

private lemma deriv_snd_eq_fderiv_prod {F : ℝ × ℝ → ℝ} {s w : ℝ}
    (hF : DifferentiableAt ℝ F (s, w)) :
    deriv (fun w' ↦ F (s, w')) w = fderiv ℝ F (s, w) (0, 1) := by
  have hemb : HasDerivAt (fun w' : ℝ ↦ (s, w')) (0, 1) w :=
    (hasDerivAt_const w s).prodMk (hasDerivAt_id w)
  exact (hF.hasFDerivAt.comp_hasDerivAt w hemb).deriv

private lemma mixed_deriv_add_at {F G : ℝ × ℝ → ℝ} {S v : ℝ}
    (hF : ContDiffAt ℝ 2 F (S, v)) (hG : ContDiffAt ℝ 2 G (S, v)) :
    deriv (fun s ↦ deriv (fun w ↦ F (s, w) + G (s, w)) v) S =
      deriv (fun s ↦ deriv (fun w ↦ F (s, w)) v) S +
        deriv (fun s ↦ deriv (fun w ↦ G (s, w)) v) S := by
  have hcont : ContinuousAt (fun s : ℝ ↦ (s, v)) S :=
    continuousAt_id.prodMk continuousAt_const
  have hF_ev : ∀ᶠ s in 𝓝 S, DifferentiableAt ℝ F (s, v) :=
    hcont.eventually ((hF.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
  have hG_ev : ∀ᶠ s in 𝓝 S, DifferentiableAt ℝ G (s, v) :=
    hcont.eventually ((hG.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
  have hFG_eq : (fun s ↦ deriv (fun w ↦ F (s, w) + G (s, w)) v) =ᶠ[𝓝 S]
      fun s ↦ deriv (fun w ↦ F (s, w)) v + deriv (fun w ↦ G (s, w)) v :=
    (hF_ev.and hG_ev).mono fun s ⟨hFs, hGs⟩ ↦ by
      have hFw : DifferentiableAt ℝ (fun w ↦ F (s, w)) v :=
        DifferentiableAt.comp (g := F) v hFs
          ((differentiableAt_const s).prodMk differentiableAt_id)
      have hGw : DifferentiableAt ℝ (fun w ↦ G (s, w)) v :=
        DifferentiableAt.comp (g := G) v hGs
          ((differentiableAt_const s).prodMk differentiableAt_id)
      exact (hFw.hasDerivAt.add hGw.hasDerivAt).deriv
  have hF_fd_eq : (fun s ↦ deriv (fun w ↦ F (s, w)) v) =ᶠ[𝓝 S]
      fun s ↦ fderiv ℝ F (s, v) (0, 1) :=
    hF_ev.mono fun _ hFs ↦ deriv_snd_eq_fderiv_prod hFs
  have hG_fd_eq : (fun s ↦ deriv (fun w ↦ G (s, w)) v) =ᶠ[𝓝 S]
      fun s ↦ fderiv ℝ G (s, v) (0, 1) :=
    hG_ev.mono fun _ hGs ↦ deriv_snd_eq_fderiv_prod hGs
  have hhemb : DifferentiableAt ℝ (fun s : ℝ ↦ (s, v)) S :=
    differentiableAt_id.prodMk (differentiableAt_const v)
  have hdF : DifferentiableAt ℝ (fun s ↦ deriv (fun w ↦ F (s, w)) v) S := by
    let df1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
    have hdf : DifferentiableAt ℝ df1 (S, v) :=
      (hF.hasFDerivAt_fderiv_apply le_rfl (0, 1)).differentiableAt
    have hdf_comp : DifferentiableAt ℝ (fun s ↦ df1 (s, v)) S :=
      DifferentiableAt.comp (g := df1) S hdf hhemb
    exact hdf_comp.congr_of_eventuallyEq hF_fd_eq
  have hdG : DifferentiableAt ℝ (fun s ↦ deriv (fun w ↦ G (s, w)) v) S := by
    let dg1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G p (0, 1)
    have hdg : DifferentiableAt ℝ dg1 (S, v) :=
      (hG.hasFDerivAt_fderiv_apply le_rfl (0, 1)).differentiableAt
    have hdg_comp : DifferentiableAt ℝ (fun s ↦ dg1 (s, v)) S :=
      DifferentiableAt.comp (g := dg1) S hdg hhemb
    exact hdg_comp.congr_of_eventuallyEq hG_fd_eq
  rw [hFG_eq.deriv_eq]
  exact (hdF.hasDerivAt.add hdG.hasDerivAt).deriv

/-- Additive linearity of `hestonPricingOp` for functions that are `C²` in `(S, v)` at `(S, v)`
and differentiable in `t` at `t`. -/
theorem hestonPricingOp_add {r q κ θ σ ρ lam S v t : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ}
    (hV₁_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t) :
    hestonPricingOp r q κ θ σ ρ lam (V₁ + V₂) S v t =
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t +
        hestonPricingOp r q κ θ σ ρ lam V₂ S v t := by
  have hembS : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s, v)) S :=
    contDiffAt_id.prodMk contDiffAt_const
  have hembv : ContDiffAt ℝ 2 (fun w : ℝ ↦ (S, w)) v :=
    contDiffAt_const.prodMk contDiffAt_id
  have hV₁S : ContDiffAt ℝ 2 (fun s ↦ V₁ s v t) S :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) S hV₁_sv hembS
  have hV₂S : ContDiffAt ℝ 2 (fun s ↦ V₂ s v t) S :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) S hV₂_sv hembS
  have hV₁v : ContDiffAt ℝ 2 (fun w ↦ V₁ S w t) v :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) v hV₁_sv hembv
  have hV₂v : ContDiffAt ℝ 2 (fun w ↦ V₂ S w t) v :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) v hV₂_sv hembv
  have hdS1 : deriv (fun s ↦ V₁ s v t + V₂ s v t) S =
      deriv (fun s ↦ V₁ s v t) S + deriv (fun s ↦ V₂ s v t) S :=
    ((hV₁S.differentiableAt (by simp)).hasDerivAt.add
      (hV₂S.differentiableAt (by simp)).hasDerivAt).deriv
  have hdv1 : deriv (fun w ↦ V₁ S w t + V₂ S w t) v =
      deriv (fun w ↦ V₁ S w t) v + deriv (fun w ↦ V₂ S w t) v :=
    ((hV₁v.differentiableAt (by simp)).hasDerivAt.add
      (hV₂v.differentiableAt (by simp)).hasDerivAt).deriv
  have hdS2 := deriv_deriv_add_at hV₁S hV₂S
  have hdv2 := deriv_deriv_add_at hV₁v hV₂v
  have hdSv := mixed_deriv_add_at hV₁_sv hV₂_sv
  have hdt : deriv (fun τ ↦ V₁ S v τ + V₂ S v τ) t =
      deriv (fun τ ↦ V₁ S v τ) t + deriv (fun τ ↦ V₂ S v τ) t :=
    (hV₁_t.hasDerivAt.add hV₂_t.hasDerivAt).deriv
  simp only [hestonPricingOp, Pi.add_apply, hdS1, hdv1, hdS2, hdv2, hdSv, hdt]
  ring

/-- Subtraction linearity of `hestonPricingOp` for functions that are `C²` in `(S, v)` at `(S, v)`
and differentiable in `t` at `t`. -/
theorem hestonPricingOp_sub {r q κ θ σ ρ lam S v t : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ}
    (hV₁_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t) :
    hestonPricingOp r q κ θ σ ρ lam (V₁ - V₂) S v t =
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t -
        hestonPricingOp r q κ θ σ ρ lam V₂ S v t := by
  rw [sub_eq_add_neg, hestonPricingOp_add hV₁_sv hV₂_sv.neg hV₁_t hV₂_t.neg,
    hestonPricingOp_neg, sub_eq_add_neg]

/-- Heston–Loewenstein–Willard (HLW) special-case option pricing differential operator:
`(v S² / 2) V_{SS} + σ v S V_{Sv} + (v σ² / 2) V_{vv} + r S V_S + σ² V_v - r V + V_t`. -/
def hlwPricingOp (σ r : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) : ℝ :=
  v * S ^ 2 / 2 * deriv (deriv (fun s ↦ V s v t)) S +
    σ * v * S * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S +
    v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ V S w t)) v +
    r * S * deriv (fun s ↦ V s v t) S +
    σ ^ 2 * deriv (fun w ↦ V S w t) v -
    r * V S v t +
    deriv (fun τ ↦ V S v τ) t

theorem hlwPricingOp_def (σ r : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hlwPricingOp σ r V S v t =
      v * S ^ 2 / 2 * deriv (deriv (fun s ↦ V s v t)) S +
        σ * v * S * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S +
        v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ V S w t)) v +
        r * S * deriv (fun s ↦ V s v t) S +
        σ ^ 2 * deriv (fun w ↦ V S w t) v -
        r * V S v t +
        deriv (fun τ ↦ V S v τ) t := by
  rfl

/-- Parameter specialization realizing `hlwPricingOp σ r` as an instance of `hestonPricingOp`
with `q = 0`, `κ = 1`, `θ = σ ^ 2`, `ρ = 1`, and `lam = -1`. -/
theorem hlwPricingOp_eq_hestonPricingOp (σ r : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hlwPricingOp σ r V S v t = hestonPricingOp r 0 1 (σ ^ 2) σ 1 (-1) V S v t := by
  simp only [hlwPricingOp, hestonPricingOp]
  ring

@[simp, grind =]
theorem hlwPricingOp_zero (σ r S v t : ℝ) :
    hlwPricingOp σ r 0 S v t = 0 := by
  rw [hlwPricingOp_eq_hestonPricingOp, hestonPricingOp_zero]

@[simp]
theorem hlwPricingOp_const (σ r c S v t : ℝ) :
    hlwPricingOp σ r (fun _ _ _ ↦ c) S v t = -r * c := by
  rw [hlwPricingOp_eq_hestonPricingOp, hestonPricingOp_const]

@[simp, grind =]
theorem hlwPricingOp_neg (σ r : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hlwPricingOp σ r (-V) S v t = -hlwPricingOp σ r V S v t := by
  rw [hlwPricingOp_eq_hestonPricingOp, hestonPricingOp_neg, ← hlwPricingOp_eq_hestonPricingOp]

@[simp, grind =]
theorem hlwPricingOp_smul (σ r c : ℝ) (V : ℝ → ℝ → ℝ → ℝ) (S v t : ℝ) :
    hlwPricingOp σ r (c • V) S v t = c * hlwPricingOp σ r V S v t := by
  rw [hlwPricingOp_eq_hestonPricingOp, hestonPricingOp_smul, ← hlwPricingOp_eq_hestonPricingOp]

/-- Additive linearity of `hlwPricingOp` for functions that are `C²` in `(S, v)` at `(S, v)` and
differentiable in `t` at `t`. -/
theorem hlwPricingOp_add {σ r S v t : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ}
    (hV₁_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t) :
    hlwPricingOp σ r (V₁ + V₂) S v t =
      hlwPricingOp σ r V₁ S v t + hlwPricingOp σ r V₂ S v t := by
  simp only [hlwPricingOp_eq_hestonPricingOp]
  exact hestonPricingOp_add hV₁_sv hV₂_sv hV₁_t hV₂_t

/-- Subtraction linearity of `hlwPricingOp` for functions that are `C²` in `(S, v)` at `(S, v)` and
differentiable in `t` at `t`. -/
theorem hlwPricingOp_sub {σ r S v t : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ}
    (hV₁_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t) :
    hlwPricingOp σ r (V₁ - V₂) S v t =
      hlwPricingOp σ r V₁ S v t - hlwPricingOp σ r V₂ S v t := by
  simp only [hlwPricingOp_eq_hestonPricingOp]
  exact hestonPricingOp_sub hV₁_sv hV₂_sv hV₁_t hV₂_t

end CoordinatesAndOperators

/-! ### 2. Non-Divergence Coefficient Fields and Operator Bridges -/

section NonDivergenceRepresentation

/-- Symmetric `3 × 3` principal diffusion matrix of the Heston operator on
`EuclideanSpace ℝ (Fin 3)` (`x = (S, v, t)`), with `a₀₀ = v S² / 2`,
`a₀₁ = a₁₀ = ρ σ v S / 2`, `a₁₁ = v σ² / 2`, and `0` in the time row and column. -/
def hestonDiffusionMatrix (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then x 1 * x 0 ^ 2 / 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ρ * σ * x 1 * x 0 / 2
    else if i = 1 ∧ j = 1 then x 1 * σ ^ 2 / 2
    else 0

theorem hestonDiffusionMatrix_def (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    hestonDiffusionMatrix σ ρ x i j =
      if i = 0 ∧ j = 0 then x 1 * x 0 ^ 2 / 2
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ρ * σ * x 1 * x 0 / 2
      else if i = 1 ∧ j = 1 then x 1 * σ ^ 2 / 2
      else 0 := by
  rfl

@[simp, grind =]
theorem hestonDiffusionMatrix_zero_zero (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDiffusionMatrix σ ρ x 0 0 = x 1 * x 0 ^ 2 / 2 := by
  simp [hestonDiffusionMatrix]

@[simp, grind =]
theorem hestonDiffusionMatrix_zero_one (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDiffusionMatrix σ ρ x 0 1 = ρ * σ * x 1 * x 0 / 2 := by
  simp [hestonDiffusionMatrix]

@[simp, grind =]
theorem hestonDiffusionMatrix_one_zero (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDiffusionMatrix σ ρ x 1 0 = ρ * σ * x 1 * x 0 / 2 := by
  simp [hestonDiffusionMatrix]

@[simp, grind =]
theorem hestonDiffusionMatrix_one_one (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDiffusionMatrix σ ρ x 1 1 = x 1 * σ ^ 2 / 2 := by
  simp [hestonDiffusionMatrix]

@[simp, grind =]
theorem hestonDiffusionMatrix_two_left (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    hestonDiffusionMatrix σ ρ x 2 j = 0 := by
  fin_cases j <;> simp [hestonDiffusionMatrix]

@[simp, grind =]
theorem hestonDiffusionMatrix_two_right (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hestonDiffusionMatrix σ ρ x i 2 = 0 := by
  fin_cases i <;> simp [hestonDiffusionMatrix]

/-- First-order space-time drift field `((r - q) S, κ (θ - v) - lam v, 1)` of the Heston pricing
operator on `EuclideanSpace ℝ (Fin 3)`. -/
def hestonDriftVector (r q κ θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  hestonPoint ((r - q) * x 0) (κ * (θ - x 1) - lam * x 1) 1

theorem hestonDriftVector_def (r q κ θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDriftVector r q κ θ lam x =
      hestonPoint ((r - q) * x 0) (κ * (θ - x 1) - lam * x 1) 1 := by
  rfl

@[simp, grind =]
theorem hestonDriftVector_apply_zero (r q κ θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDriftVector r q κ θ lam x 0 = (r - q) * x 0 := by
  rfl

@[simp, grind =]
theorem hestonDriftVector_apply_one (r q κ θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDriftVector r q κ θ lam x 1 = κ * (θ - x 1) - lam * x 1 := by
  rfl

@[simp, grind =]
theorem hestonDriftVector_apply_two (r q κ θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonDriftVector r q κ θ lam x 2 = 1 := by
  rfl

/-- Constant zeroth-order discounting coefficient `x ↦ -r` of the Heston pricing operator. -/
def hestonReaction (r : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ ↦ -r

theorem hestonReaction_def (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonReaction r x = -r := by
  rfl

@[simp, grind =]
theorem hestonReaction_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonReaction r x = -r := by
  rfl

/-- Principal diffusion matrix of the HLW special case (`ρ = 1`) on `EuclideanSpace ℝ (Fin 3)`. -/
def hlwDiffusionMatrix (σ : ℝ) : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  hestonDiffusionMatrix σ 1

theorem hlwDiffusionMatrix_def (σ : ℝ) :
    hlwDiffusionMatrix σ = hestonDiffusionMatrix σ 1 := by
  rfl

@[simp, grind =]
theorem hlwDiffusionMatrix_zero_zero (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDiffusionMatrix σ x 0 0 = x 1 * x 0 ^ 2 / 2 := by
  simp [hlwDiffusionMatrix]

@[simp, grind =]
theorem hlwDiffusionMatrix_zero_one (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDiffusionMatrix σ x 0 1 = σ * x 1 * x 0 / 2 := by
  simp [hlwDiffusionMatrix]

@[simp, grind =]
theorem hlwDiffusionMatrix_one_zero (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDiffusionMatrix σ x 1 0 = σ * x 1 * x 0 / 2 := by
  simp [hlwDiffusionMatrix]

@[simp, grind =]
theorem hlwDiffusionMatrix_one_one (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDiffusionMatrix σ x 1 1 = x 1 * σ ^ 2 / 2 := by
  simp [hlwDiffusionMatrix]

@[simp, grind =]
theorem hlwDiffusionMatrix_two_left (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    hlwDiffusionMatrix σ x 2 j = 0 := by
  simp [hlwDiffusionMatrix]

@[simp, grind =]
theorem hlwDiffusionMatrix_two_right (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hlwDiffusionMatrix σ x i 2 = 0 := by
  simp [hlwDiffusionMatrix]

/-- First-order space-time drift field `(r S, σ², 1)` of the HLW pricing operator on
`EuclideanSpace ℝ (Fin 3)`. -/
def hlwDriftVector (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  hestonPoint (r * x 0) (σ ^ 2) 1

theorem hlwDriftVector_def (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDriftVector σ r x = hestonPoint (r * x 0) (σ ^ 2) 1 := by
  rfl

@[simp, grind =]
theorem hlwDriftVector_apply_zero (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDriftVector σ r x 0 = r * x 0 := by
  rfl

@[simp, grind =]
theorem hlwDriftVector_apply_one (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDriftVector σ r x 1 = σ ^ 2 := by
  rfl

@[simp, grind =]
theorem hlwDriftVector_apply_two (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hlwDriftVector σ r x 2 = 1 := by
  rfl

/-- Parameter specialization realizing `hlwDriftVector σ r` as an instance of `hestonDriftVector`
with `q = 0`, `κ = 1`, `θ = σ ^ 2`, and `lam = -1`. -/
theorem hlwDriftVector_eq_hestonDriftVector (σ r : ℝ) :
    hlwDriftVector σ r = hestonDriftVector r 0 1 (σ ^ 2) (-1) := by
  ext x i
  fin_cases i <;> simp

/-- `hestonDiffusionMatrix σ ρ x` is symmetric at every space-time point `x`. -/
theorem hestonDiffusionMatrix_isSymm (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (hestonDiffusionMatrix σ ρ x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `hlwDiffusionMatrix σ x` is symmetric at every space-time point `x`. -/
theorem hlwDiffusionMatrix_isSymm (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (hlwDiffusionMatrix σ x).IsSymm :=
  hestonDiffusionMatrix_isSymm σ 1 x

/-- Completed-square formula for the principal quadratic form of `hestonDiffusionMatrix σ ρ x`:
`⟨A(x) ξ, ξ⟩ = (v / 2) ((S ξ₀ + ρ σ ξ₁)² + (1 - ρ²) σ² ξ₁²)`. -/
theorem hestonDiffusionMatrix_toQuadraticForm_eq
    (σ ρ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 3)) :
    (hestonDiffusionMatrix σ ρ x).toQuadraticForm' ξ =
      x 1 / 2 * ((x 0 * ξ 0 + ρ * σ * ξ 1) ^ 2 + (1 - ρ ^ 2) * σ ^ 2 * ξ 1 ^ 2) := by
  simp only [toQuadraticForm'_apply, dotProduct, mulVec, Fin.sum_univ_three,
    hestonDiffusionMatrix_zero_zero, hestonDiffusionMatrix_zero_one,
    hestonDiffusionMatrix_one_zero, hestonDiffusionMatrix_one_one,
    hestonDiffusionMatrix_two_left, hestonDiffusionMatrix_two_right]
  ring

/-- Exact rank-one quadratic form of the HLW diffusion matrix (`ρ = 1`):
`⟨A_{\mathrm{HLW}}(x) ξ, ξ⟩ = (v / 2) (S ξ₀ + σ ξ₁)²`. -/
theorem hlwDiffusionMatrix_toQuadraticForm_eq
    (σ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 3)) :
    (hlwDiffusionMatrix σ x).toQuadraticForm' ξ =
      x 1 / 2 * (x 0 * ξ 0 + σ * ξ 1) ^ 2 := by
  rw [hlwDiffusionMatrix_def, hestonDiffusionMatrix_toQuadraticForm_eq]
  ring

/-- Nonnegativity of the Heston principal quadratic form when `0 ≤ x 1` (`v ≥ 0`) and `|ρ| ≤ 1`. -/
theorem hestonDiffusionMatrix_posSemidef
    {σ ρ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 ≤ x 1) (hρ : |ρ| ≤ 1) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (hestonDiffusionMatrix σ ρ x).toQuadraticForm' ξ := by
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    rcases abs_le.mp hρ with ⟨hlo, hhi⟩
    nlinarith
  rw [hestonDiffusionMatrix_toQuadraticForm_eq]
  positivity

/-- Matrix positive-semidefiniteness of `hestonDiffusionMatrix σ ρ x` when `0 ≤ x 1` and
`|ρ| ≤ 1`. -/
theorem posSemidef_hestonDiffusionMatrix
    {σ ρ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 ≤ x 1) (hρ : |ρ| ≤ 1) :
    (hestonDiffusionMatrix σ ρ x).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (hestonDiffusionMatrix_isSymm σ ρ x) fun ξ ↦ ?_
  simpa only [toQuadraticForm'_apply, star_trivial] using
    hestonDiffusionMatrix_posSemidef (σ := σ) hv hρ (WithLp.toLp 2 ξ)

/-- Nonnegativity of the HLW principal quadratic form when `0 ≤ x 1` (`v ≥ 0`). -/
theorem hlwDiffusionMatrix_posSemidef
    {σ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 ≤ x 1) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (hlwDiffusionMatrix σ x).toQuadraticForm' ξ := by
  rw [hlwDiffusionMatrix_def]
  exact hestonDiffusionMatrix_posSemidef hv (by norm_num) ξ

private lemma hasDerivAt_hestonPoint_zero (S v t : ℝ) :
    HasDerivAt (fun s ↦ hestonPoint s v t) (EuclideanSpace.single 0 1) S := by
  have heq : (fun s ↦ hestonPoint s v t) =
      fun s ↦ s • EuclideanSpace.single 0 1 +
        (v • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1) := by
    ext s i
    fin_cases i <;> simp
  rw [heq]
  exact (((hasDerivAt_id S).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).congr_deriv (one_smul _ _)).add_const
    (v • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1)

private lemma hasDerivAt_hestonPoint_one (S v t : ℝ) :
    HasDerivAt (fun w ↦ hestonPoint S w t) (EuclideanSpace.single 1 1) v := by
  have heq : (fun w ↦ hestonPoint S w t) =
      fun w ↦ w • EuclideanSpace.single 1 1 +
        (S • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 2 1) := by
    ext w i
    fin_cases i <;> simp
  rw [heq]
  exact (((hasDerivAt_id v).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).congr_deriv (one_smul _ _)).add_const
    (S • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 2 1)

private lemma hasDerivAt_hestonPoint_two (S v t : ℝ) :
    HasDerivAt (fun τ ↦ hestonPoint S v τ) (EuclideanSpace.single 2 1) t := by
  have heq : (fun τ ↦ hestonPoint S v τ) =
      fun τ ↦ τ • EuclideanSpace.single 2 1 +
        (S • EuclideanSpace.single 0 1 + v • EuclideanSpace.single 1 1) := by
    ext τ i
    fin_cases i <;> simp
  rw [heq]
  exact (((hasDerivAt_id t).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).congr_deriv (one_smul _ _)).add_const
    (S • EuclideanSpace.single 0 1 + v • EuclideanSpace.single 1 1)

/-- Bridge between the non-divergence operator `ellipticParabolicOp` with Heston coefficients on
`EuclideanSpace ℝ (Fin 3)` and the coordinate differential operator `hestonPricingOp` for any
function `u` that is `C²` at `hestonPoint S v t`. -/
theorem ellipticParabolicOp_heston_eq_hestonPricingOp
    (r q κ θ σ ρ lam : ℝ) {u : EuclideanSpace ℝ (Fin 3) → ℝ} {S v t : ℝ}
    (hu : ContDiffAt ℝ 2 u (hestonPoint S v t)) :
    ellipticParabolicOp (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonReaction r) u (hestonPoint S v t) =
      hestonPricingOp r q κ θ σ ρ lam (fun s w τ ↦ u (hestonPoint s w τ)) S v t := by
  set x₀ := hestonPoint S v t
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  have hu_diff : DifferentiableAt ℝ u x₀ := hu.differentiableAt (by simp)
  have hu_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hd0 : deriv (fun s ↦ u (hestonPoint s v t)) S =
      fderiv ℝ u x₀ (EuclideanSpace.single 0 1) :=
    (hu_diff.hasFDerivAt.comp_hasDerivAt S (hasDerivAt_hestonPoint_zero S v t)).deriv
  have hd1 : deriv (fun w ↦ u (hestonPoint S w t)) v =
      fderiv ℝ u x₀ (EuclideanSpace.single 1 1) :=
    (hu_diff.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_hestonPoint_one S v t)).deriv
  have hd2 : deriv (fun τ ↦ u (hestonPoint S v τ)) t =
      fderiv ℝ u x₀ (EuclideanSpace.single 2 1) :=
    (hu_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_hestonPoint_two S v t)).deriv
  have hS_ev : deriv (fun s ↦ u (hestonPoint s v t)) =ᶠ[𝓝 S]
      fun s ↦ fderiv ℝ u (hestonPoint s v t) (EuclideanSpace.single 0 1) :=
    ((hasDerivAt_hestonPoint_zero S v t).continuousAt.eventually hu_ev).mono fun s hus ↦
      (hus.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_hestonPoint_zero s v t)).deriv
  have hv_ev : deriv (fun w ↦ u (hestonPoint S w t)) =ᶠ[𝓝 v]
      fun w ↦ fderiv ℝ u (hestonPoint S w t) (EuclideanSpace.single 1 1) :=
    ((hasDerivAt_hestonPoint_one S v t).continuousAt.eventually hu_ev).mono fun w huw ↦
      (huw.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_hestonPoint_one S w t)).deriv
  have hSv_ev : (fun s ↦ deriv (fun w ↦ u (hestonPoint s w t)) v) =ᶠ[𝓝 S]
      fun s ↦ fderiv ℝ u (hestonPoint s v t) (EuclideanSpace.single 1 1) :=
    ((hasDerivAt_hestonPoint_zero S v t).continuousAt.eventually hu_ev).mono fun s hus ↦
      (hus.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_hestonPoint_one s v t)).deriv
  have hd00 : deriv (deriv (fun s ↦ u (hestonPoint s v t))) S =
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
    rw [hS_ev.deriv_eq]
    exact ((hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)).comp_hasDerivAt S
      (hasDerivAt_hestonPoint_zero S v t)).deriv
  have hd11 : deriv (deriv (fun w ↦ u (hestonPoint S w t))) v =
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [hv_ev.deriv_eq]
    exact ((hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).comp_hasDerivAt v
      (hasDerivAt_hestonPoint_one S v t)).deriv
  have hd01 : deriv (fun s ↦ deriv (fun w ↦ u (hestonPoint s w t)) v) S =
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [hSv_ev.deriv_eq]
    exact ((hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).comp_hasDerivAt S
      (hasDerivAt_hestonPoint_zero S v t)).deriv
  have hd10 : fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    hsymm (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  have hb : fderiv ℝ u x₀ (hestonDriftVector r q κ θ lam x₀) =
      (r - q) * S * fderiv ℝ u x₀ (EuclideanSpace.single 0 1) +
        (κ * (θ - v) - lam * v) * fderiv ℝ u x₀ (EuclideanSpace.single 1 1) +
        fderiv ℝ u x₀ (EuclideanSpace.single 2 1) := by
    rw [hestonDriftVector_def, hestonPoint_eq_sum_single]
    simp only [x₀, hestonPoint_apply_zero, hestonPoint_apply_one, map_add, map_smul, smul_eq_mul,
      one_mul]
  rw [ellipticParabolicOp_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, x₀, hestonDiffusionMatrix_zero_zero,
    hestonDiffusionMatrix_zero_one, hestonDiffusionMatrix_one_zero,
    hestonDiffusionMatrix_one_one, hestonDiffusionMatrix_two_left,
    hestonDiffusionMatrix_two_right, hestonPoint_apply_zero, hestonPoint_apply_one,
    hestonReaction_apply, hb, hd10]
  rw [hestonPricingOp_def, hd0, hd1, hd2, hd00, hd11, hd01]
  ring

/-- Bridge between `ellipticParabolicOp` with HLW coefficients on `EuclideanSpace ℝ (Fin 3)` and
`hlwPricingOp` for any function `u` that is `C²` at `hestonPoint S v t`. -/
theorem ellipticParabolicOp_hlw_eq_hlwPricingOp
    (σ r : ℝ) {u : EuclideanSpace ℝ (Fin 3) → ℝ} {S v t : ℝ}
    (hu : ContDiffAt ℝ 2 u (hestonPoint S v t)) :
    ellipticParabolicOp (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
        (hestonReaction r) u (hestonPoint S v t) =
      hlwPricingOp σ r (fun s w τ ↦ u (hestonPoint s w τ)) S v t := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector,
    ellipticParabolicOp_heston_eq_hestonPricingOp r 0 1 (σ ^ 2) σ 1 (-1) hu,
    ← hlwPricingOp_eq_hestonPricingOp]

end NonDivergenceRepresentation

/-! ### 3. Exact Fichera Function for the Heston and HLW Operators -/

section FicheraFormulas

private lemma hasFDerivAt_coord (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma fderiv_hestonDiffusionMatrix_zero_zero
    (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ hestonDiffusionMatrix σ ρ y 0 0) x (EuclideanSpace.single 0 1) =
      x 1 * x 0 := by
  have heq : (fun y ↦ hestonDiffusionMatrix σ ρ y 0 0) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (y 1 * (y 0 * y 0)) := by
    ext y
    simp [sq]
    ring
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hfd := ((hp1.fun_mul (hp0.fun_mul hp0)).const_mul (1 / 2 : ℝ)).fderiv
  rw [heq, hfd]
  simp [EuclideanSpace.proj]
  ring

private lemma fderiv_hestonDiffusionMatrix_zero_one
    (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ hestonDiffusionMatrix σ ρ y 0 1) x (EuclideanSpace.single 1 1) =
      ρ * σ * x 0 / 2 := by
  have heq : (fun y ↦ hestonDiffusionMatrix σ ρ y 0 1) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ * σ / 2) * (y 1 * y 0) := by
    ext y
    simp
    ring
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hfd := ((hp1.fun_mul hp0).const_mul (ρ * σ / 2)).fderiv
  rw [heq, hfd]
  simp [EuclideanSpace.proj]
  ring

private lemma fderiv_hestonDiffusionMatrix_one_zero
    (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ hestonDiffusionMatrix σ ρ y 1 0) x (EuclideanSpace.single 0 1) =
      ρ * σ * x 1 / 2 := by
  have heq : (fun y ↦ hestonDiffusionMatrix σ ρ y 1 0) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ * σ / 2) * (y 1 * y 0) := by
    ext y
    simp
    ring
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hfd := ((hp1.fun_mul hp0).const_mul (ρ * σ / 2)).fderiv
  rw [heq, hfd]
  simp [EuclideanSpace.proj]
  ring

private lemma fderiv_hestonDiffusionMatrix_one_one
    (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ hestonDiffusionMatrix σ ρ y 1 1) x (EuclideanSpace.single 1 1) =
      σ ^ 2 / 2 := by
  have heq : (fun y ↦ hestonDiffusionMatrix σ ρ y 1 1) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (σ ^ 2 / 2) * y 1 := by
    ext y
    simp
    ring
  have hp1 := hasFDerivAt_coord 1 x
  have hfd := (hp1.const_mul (σ ^ 2 / 2)).fderiv
  rw [heq, hfd]
  simp [EuclideanSpace.proj]

/-- Components of the divergence-corrected Fichera drift vector `ficheraVector` for the general
Heston operator at `x = (S, v, t)`. -/
theorem ficheraVector_heston (r q κ θ σ ρ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ficheraVector (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam) x 0 =
        (r - q) * x 0 - (x 1 * x 0 + ρ * σ * x 0 / 2) ∧
      ficheraVector (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam) x 1 =
        κ * (θ - x 1) - lam * x 1 - (ρ * σ * x 1 / 2 + σ ^ 2 / 2) ∧
      ficheraVector (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam) x 2 = 1 := by
  have h02 : (fun y ↦ hestonDiffusionMatrix σ ρ y 0 2) = fun _ ↦ 0 := by ext y; simp
  have h12 : (fun y ↦ hestonDiffusionMatrix σ ρ y 1 2) = fun _ ↦ 0 := by ext y; simp
  have h2j (j : Fin 3) : (fun y ↦ hestonDiffusionMatrix σ ρ y 2 j) = fun _ ↦ 0 := by ext y; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [ficheraVector_def, Fin.sum_univ_three, fderiv_hestonDiffusionMatrix_zero_zero,
      fderiv_hestonDiffusionMatrix_zero_one, h02]
    simp
  · rw [ficheraVector_def, Fin.sum_univ_three, fderiv_hestonDiffusionMatrix_one_zero,
      fderiv_hestonDiffusionMatrix_one_one, h12]
    simp
  · rw [ficheraVector_def, Fin.sum_univ_three, h2j 0, h2j 1, h2j 2]
    simp

/-- Exact coordinate formula for the Fichera function of the Heston pricing PDE at
`hestonPoint S v t` along normal direction `hestonPoint n₁ n₂ n₃`:
`H(S, v, t) = ((r - q) S - (v S + ρ σ S / 2)) n₁ + (κ (θ - v) - lam v - (ρ σ v / 2 + σ² / 2)) n₂`
`+ n₃`. -/
theorem ficheraFunction_heston (r q κ θ σ ρ lam S v t n₁ n₂ n₃ : ℝ) :
    ficheraFunction (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonPoint S v t) (hestonPoint n₁ n₂ n₃) =
      ((r - q) * S - (v * S + ρ * σ * S / 2)) * n₁ +
        (κ * (θ - v) - lam * v - (ρ * σ * v / 2 + σ ^ 2 / 2)) * n₂ + n₃ := by
  obtain ⟨hv0, hv1, hv2⟩ := ficheraVector_heston r q κ θ σ ρ lam (hestonPoint S v t)
  rw [ficheraFunction_def, Fin.sum_univ_three, hv0, hv1, hv2]
  simp only [hestonPoint_apply_zero, hestonPoint_apply_one, hestonPoint_apply_two]
  ring

/-- Components of the divergence-corrected Fichera drift vector for the HLW pricing operator at
`x = (S, v, t)`. -/
theorem ficheraVector_hlw (σ r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ficheraVector (hlwDiffusionMatrix σ) (hlwDriftVector σ r) x 0 =
        r * x 0 - (x 1 * x 0 + σ * x 0 / 2) ∧
      ficheraVector (hlwDiffusionMatrix σ) (hlwDriftVector σ r) x 1 =
        σ ^ 2 - (σ * x 1 / 2 + σ ^ 2 / 2) ∧
      ficheraVector (hlwDiffusionMatrix σ) (hlwDriftVector σ r) x 2 = 1 := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector]
  obtain ⟨h0, h1, h2⟩ := ficheraVector_heston r 0 1 (σ ^ 2) σ 1 (-1) x
  exact ⟨by linear_combination h0, by linear_combination h1, h2⟩

/-- Exact coordinate formula for the Fichera function of the HLW pricing PDE at
`hestonPoint S v t` along normal direction `hestonPoint n₁ n₂ n₃`. -/
theorem ficheraFunction_hlw (σ r S v t n₁ n₂ n₃ : ℝ) :
    ficheraFunction (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
        (hestonPoint S v t) (hestonPoint n₁ n₂ n₃) =
      (r * S - (v * S + σ * S / 2)) * n₁ +
        (σ ^ 2 - (σ * v / 2 + σ ^ 2 / 2)) * n₂ + n₃ := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector,
    ficheraFunction_heston]
  ring

end FicheraFormulas

/-! ### 4. Finite Boundary Faces and Fichera Classification for Heston and HLW -/

section BoundaryClassification

/-- Open space-time domain `(0, ∞) × (0, ∞) × (0, T)` of the Heston pricing PDE in
`EuclideanSpace ℝ (Fin 3)`. -/
def hestonDomain (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T}

/-- Terminal boundary face `{S > 0, v > 0, t = T}` of the Heston cylinder. -/
def hestonTerminalFace (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = T}

/-- Initial boundary face `{S > 0, v > 0, t = 0}` of the Heston cylinder. -/
def hestonInitialFace : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = 0}

/-- Zero-spot lateral boundary face `{S = 0, v > 0, 0 < t < T}` of the Heston cylinder. -/
def hestonSpotZeroFace (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T}

/-- Zero-variance lateral boundary face `{S > 0, v = 0, 0 < t < T}` of the Heston cylinder. -/
def hestonVolZeroFace (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 0 ∧ x 1 = 0 ∧ x 2 ∈ Ioo 0 T}

/-- Union of the four smooth finite boundary faces of `(0, ∞) × (0, ∞) × (0, T)`. -/
def hestonFiniteBoundary (T : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  hestonTerminalFace T ∪ hestonInitialFace ∪ hestonSpotZeroFace T ∪ hestonVolZeroFace T

/-- Unit inward normal vector field on `hestonFiniteBoundary T`: `-e₂` on the terminal face
`t = T`, `+e₂` on the initial face `t = 0`, `+e₀` on the zero-spot face `S = 0`, and `+e₁` on the
zero-variance face `v = 0`. -/
def hestonBoundaryNormal (T : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x 2 = T then -EuclideanSpace.single 2 1
  else if x 2 = 0 then EuclideanSpace.single 2 1
  else if x 0 = 0 then EuclideanSpace.single 0 1
  else EuclideanSpace.single 1 1

theorem hestonDomain_def (T : ℝ) :
    hestonDomain T = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T} := by
  rfl

theorem hestonTerminalFace_def (T : ℝ) :
    hestonTerminalFace T = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = T} := by
  rfl

theorem hestonInitialFace_def :
    hestonInitialFace = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 = 0} := by
  rfl

theorem hestonSpotZeroFace_def (T : ℝ) :
    hestonSpotZeroFace T = {x | x 0 = 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T} := by
  rfl

theorem hestonVolZeroFace_def (T : ℝ) :
    hestonVolZeroFace T = {x | 0 < x 0 ∧ x 1 = 0 ∧ x 2 ∈ Ioo 0 T} := by
  rfl

theorem hestonFiniteBoundary_def (T : ℝ) :
    hestonFiniteBoundary T =
      hestonTerminalFace T ∪ hestonInitialFace ∪ hestonSpotZeroFace T ∪ hestonVolZeroFace T := by
  rfl

theorem hestonBoundaryNormal_def (T : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hestonBoundaryNormal T x =
      if x 2 = T then -EuclideanSpace.single 2 1
      else if x 2 = 0 then EuclideanSpace.single 2 1
      else if x 0 = 0 then EuclideanSpace.single 0 1
      else EuclideanSpace.single 1 1 := by
  rfl

@[simp, grind =]
theorem mem_hestonDomain_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonDomain T ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T := by
  rfl

@[simp, grind =]
theorem mem_hestonTerminalFace_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonTerminalFace T ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 2 = T := by
  rfl

@[simp, grind =]
theorem mem_hestonInitialFace_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonInitialFace ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 2 = 0 := by
  rfl

@[simp, grind =]
theorem mem_hestonSpotZeroFace_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonSpotZeroFace T ↔ x 0 = 0 ∧ 0 < x 1 ∧ x 2 ∈ Ioo 0 T := by
  rfl

@[simp, grind =]
theorem mem_hestonVolZeroFace_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonVolZeroFace T ↔ 0 < x 0 ∧ x 1 = 0 ∧ x 2 ∈ Ioo 0 T := by
  rfl

@[simp, grind =]
theorem mem_hestonFiniteBoundary_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hestonFiniteBoundary T ↔
      x ∈ hestonTerminalFace T ∨ x ∈ hestonInitialFace ∨
        x ∈ hestonSpotZeroFace T ∨ x ∈ hestonVolZeroFace T := by
  simp only [hestonFiniteBoundary, mem_union, or_assoc]

/-- On `hestonTerminalFace T`, `hestonBoundaryNormal T` equals `-e₂`. -/
theorem hestonBoundaryNormal_of_mem_terminalFace
    {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonTerminalFace T) :
    hestonBoundaryNormal T x = -EuclideanSpace.single 2 1 := by
  simp [hestonBoundaryNormal, hx.2.2]

/-- On `hestonInitialFace` (for `T ≠ 0`), `hestonBoundaryNormal T` equals `+e₂`. -/
theorem hestonBoundaryNormal_of_mem_initialFace
    {T : ℝ} (hT : T ≠ 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonInitialFace) :
    hestonBoundaryNormal T x = EuclideanSpace.single 2 1 := by
  simp [hestonBoundaryNormal, hx.2.2, hT.symm]

/-- On `hestonSpotZeroFace T`, `hestonBoundaryNormal T` equals `+e₀`. -/
theorem hestonBoundaryNormal_of_mem_spotZeroFace
    {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonSpotZeroFace T) :
    hestonBoundaryNormal T x = EuclideanSpace.single 0 1 := by
  have hx2T : x 2 ≠ T := ne_of_lt hx.2.2.2
  have hx20 : x 2 ≠ 0 := ne_of_gt hx.2.2.1
  simp [hestonBoundaryNormal, hx2T, hx20, hx.1]

/-- On `hestonVolZeroFace T`, `hestonBoundaryNormal T` equals `+e₁`. -/
theorem hestonBoundaryNormal_of_mem_volZeroFace
    {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonVolZeroFace T) :
    hestonBoundaryNormal T x = EuclideanSpace.single 1 1 := by
  have hx2T : x 2 ≠ T := ne_of_lt hx.2.2.2
  have hx20 : x 2 ≠ 0 := ne_of_gt hx.2.2.1
  have hx00 : x 0 ≠ 0 := ne_of_gt hx.1
  simp [hestonBoundaryNormal, hx2T, hx20, hx00]

/-- `hestonBoundaryNormal T x` has unit Euclidean norm at every point `x`. -/
@[simp]
theorem norm_hestonBoundaryNormal_eq_one (T : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖hestonBoundaryNormal T x‖ = 1 := by
  rw [hestonBoundaryNormal_def]
  split_ifs <;> simp

private lemma single_zero_eq_hestonPoint :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = hestonPoint 1 0 0 := by
  ext i
  fin_cases i <;> simp

private lemma single_one_eq_hestonPoint :
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) = hestonPoint 0 1 0 := by
  ext i
  fin_cases i <;> simp

private lemma single_two_eq_hestonPoint :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = hestonPoint 0 0 1 := by
  ext i
  fin_cases i <;> simp

private lemma neg_single_two_eq_single_neg_one :
    (-EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (-1) := by
  ext i
  fin_cases i <;> simp

/-- Every point of `hestonTerminalFace T` belongs to `ficheraSigma2`: the terminal face `t = T`
is characteristic with inward Fichera value `-1 < 0`, so terminal data must always be prescribed. -/
theorem hestonTerminalFace_subset_ficheraSigma2 (r q κ θ σ ρ lam T : ℝ) :
    hestonTerminalFace T ⊆
      ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hxB : x ∈ hestonFiniteBoundary T := mem_hestonFiniteBoundary_iff.mpr (Or.inl hx)
  have hn : hestonBoundaryNormal T x = -EuclideanSpace.single 2 1 :=
    hestonBoundaryNormal_of_mem_terminalFace hx
  have hdeg : x ∈ ficheraDegenerateSet (hestonDiffusionMatrix σ ρ)
      (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
    rw [mem_ficheraDegenerateSet_iff_diag_eq_zero_of_eq_single
      (hn.trans neg_single_two_eq_single_neg_one) (by norm_num)]
    exact ⟨hxB, hestonDiffusionMatrix_two_left σ ρ x 2⟩
  rw [mem_ficheraSigma2_iff]
  refine ⟨hxB, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [hn, ficheraFunction_neg_right, single_two_eq_hestonPoint, ← hestonPoint_eta x,
    ficheraFunction_heston]
  norm_num

/-- For `T ≠ 0`, every point of `hestonInitialFace` (`t = 0`) belongs to `ficheraSigma1`
(inward Fichera value `+1 > 0`), so no initial condition is prescribed for the backward Heston
equation. -/
theorem hestonInitialFace_subset_ficheraSigma1
    (r q κ θ σ ρ lam : ℝ) {T : ℝ} (hT : T ≠ 0) :
    hestonInitialFace ⊆
      ficheraSigma1 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hxB : x ∈ hestonFiniteBoundary T := mem_hestonFiniteBoundary_iff.mpr (Or.inr (Or.inl hx))
  have hn : hestonBoundaryNormal T x = EuclideanSpace.single 2 1 :=
    hestonBoundaryNormal_of_mem_initialFace hT hx
  have hdeg : x ∈ ficheraDegenerateSet (hestonDiffusionMatrix σ ρ)
      (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
    rw [mem_ficheraDegenerateSet_iff_diag_eq_zero_of_eq_single hn one_ne_zero]
    exact ⟨hxB, hestonDiffusionMatrix_two_left σ ρ x 2⟩
  rw [mem_ficheraSigma1_iff]
  refine ⟨hxB, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [hn, single_two_eq_hestonPoint, ← hestonPoint_eta x, ficheraFunction_heston]
  norm_num

/-- Every point of `hestonSpotZeroFace T` (`S = 0`) belongs to `ficheraSigma0`: both the normal
diffusion `a₀₀` and the Fichera function vanish on `S = 0`, so no boundary condition is required. -/
theorem hestonSpotZeroFace_subset_ficheraSigma0 (r q κ θ σ ρ lam T : ℝ) :
    hestonSpotZeroFace T ⊆
      ficheraSigma0 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hxB : x ∈ hestonFiniteBoundary T :=
    mem_hestonFiniteBoundary_iff.mpr (Or.inr (Or.inr (Or.inl hx)))
  have hn : hestonBoundaryNormal T x = EuclideanSpace.single 0 1 :=
    hestonBoundaryNormal_of_mem_spotZeroFace hx
  have hdeg : x ∈ ficheraDegenerateSet (hestonDiffusionMatrix σ ρ)
      (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
    rw [mem_ficheraDegenerateSet_iff_diag_eq_zero_of_eq_single hn one_ne_zero]
    refine ⟨hxB, ?_⟩
    simp [hx.1]
  rw [mem_ficheraSigma0_iff]
  refine ⟨hxB, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [hn, single_zero_eq_hestonPoint, ← hestonPoint_eta x, ficheraFunction_heston, hx.1]
  ring

private lemma mem_ficheraDegenerateSet_of_mem_volZeroFace
    (σ ρ : ℝ) {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonVolZeroFace T) :
    x ∈ ficheraDegenerateSet (hestonDiffusionMatrix σ ρ)
      (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  have hxB : x ∈ hestonFiniteBoundary T :=
    mem_hestonFiniteBoundary_iff.mpr (Or.inr (Or.inr (Or.inr hx)))
  have hn : hestonBoundaryNormal T x = EuclideanSpace.single 1 1 :=
    hestonBoundaryNormal_of_mem_volZeroFace hx
  rw [mem_ficheraDegenerateSet_iff_diag_eq_zero_of_eq_single hn one_ne_zero]
  refine ⟨hxB, ?_⟩
  simp [hx.2.1]

/-- On the zero-variance boundary face `hestonVolZeroFace T` (`v = 0`), the Fichera function of the
general Heston operator evaluates identically to the Feller quantity `κ * θ - σ ^ 2 / 2`. -/
theorem ficheraFunction_heston_of_mem_volZeroFace
    (r q κ θ σ ρ lam : ℝ) {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ hestonVolZeroFace T) :
    ficheraFunction (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        x (hestonBoundaryNormal T x) =
      κ * θ - σ ^ 2 / 2 := by
  rw [hestonBoundaryNormal_of_mem_volZeroFace hx, single_one_eq_hestonPoint,
    ← hestonPoint_eta x, ficheraFunction_heston, hx.2.1]
  ring

/-- Under the strict Feller inequality `σ ^ 2 / 2 < κ * θ`, the zero-variance wall
`hestonVolZeroFace T` lies in `ficheraSigma1` (no boundary condition prescribed at `v = 0`). -/
theorem hestonVolZeroFace_subset_ficheraSigma1_of_lt
    (r q : ℝ) {κ θ σ : ℝ} (ρ lam T : ℝ) (hfeller : σ ^ 2 / 2 < κ * θ) :
    hestonVolZeroFace T ⊆
      ficheraSigma1 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hdeg := mem_ficheraDegenerateSet_of_mem_volZeroFace σ ρ hx
  rw [mem_ficheraSigma1_iff]
  refine ⟨(mem_ficheraDegenerateSet_iff.mp hdeg).1, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [ficheraFunction_heston_of_mem_volZeroFace r q κ θ σ ρ lam hx]
  linarith

/-- At the critical Feller threshold `κ * θ = σ ^ 2 / 2`, the zero-variance wall
`hestonVolZeroFace T` lies in `ficheraSigma0` (no boundary condition prescribed at `v = 0`). -/
theorem hestonVolZeroFace_subset_ficheraSigma0_of_eq
    (r q : ℝ) {κ θ σ : ℝ} (ρ lam T : ℝ) (hfeller : κ * θ = σ ^ 2 / 2) :
    hestonVolZeroFace T ⊆
      ficheraSigma0 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hdeg := mem_ficheraDegenerateSet_of_mem_volZeroFace σ ρ hx
  rw [mem_ficheraSigma0_iff]
  refine ⟨(mem_ficheraDegenerateSet_iff.mp hdeg).1, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [ficheraFunction_heston_of_mem_volZeroFace r q κ θ σ ρ lam hx, hfeller, sub_self]

/-- When the Feller condition fails (`κ * θ < σ ^ 2 / 2`), the zero-variance wall
`hestonVolZeroFace T` lies in `ficheraSigma2`, so a boundary condition must be imposed on
`v = 0`. -/
theorem hestonVolZeroFace_subset_ficheraSigma2_of_lt
    (r q : ℝ) {κ θ σ : ℝ} (ρ lam T : ℝ) (hfeller : κ * θ < σ ^ 2 / 2) :
    hestonVolZeroFace T ⊆
      ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  intro x hx
  have hdeg := mem_ficheraDegenerateSet_of_mem_volZeroFace σ ρ hx
  rw [mem_ficheraSigma2_iff]
  refine ⟨(mem_ficheraDegenerateSet_iff.mp hdeg).1, (mem_ficheraDegenerateSet_iff.mp hdeg).2, ?_⟩
  rw [ficheraFunction_heston_of_mem_volZeroFace r q κ θ σ ρ lam hx]
  linarith

/-- For `T ≠ 0`, all four finite faces of `hestonFiniteBoundary T` are characteristic with respect
to `hestonDiffusionMatrix σ ρ`, so the non-characteristic set `ficheraSigma3` is empty. -/
theorem ficheraSigma3_hestonFiniteBoundary_eq_empty
    (σ ρ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    ficheraSigma3 (hestonDiffusionMatrix σ ρ)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx3
  rw [mem_ficheraSigma3_iff] at hx3
  rcases mem_hestonFiniteBoundary_iff.mp hx3.1 with hterm | hinit | hspot | hvol
  · exact hx3.2 (mem_ficheraSigma2_iff.mp
      (hestonTerminalFace_subset_ficheraSigma2 0 0 0 0 σ ρ 0 T hterm)).2.1
  · exact hx3.2 (mem_ficheraSigma1_iff.mp
      (hestonInitialFace_subset_ficheraSigma1 0 0 0 0 σ ρ 0 hT hinit)).2.1
  · exact hx3.2 (mem_ficheraSigma0_iff.mp
      (hestonSpotZeroFace_subset_ficheraSigma0 0 0 0 0 σ ρ 0 T hspot)).2.1
  · exact hx3.2 (mem_ficheraDegenerateSet_iff.mp
      (mem_ficheraDegenerateSet_of_mem_volZeroFace σ ρ hvol)).2

/-- Sharp Feller characterization on `(0, T)` (`0 < T`): the zero-variance wall
`hestonVolZeroFace T` is disjoint from the Fichera–Dirichlet boundary locus
`ficheraSigma2 ∪ ficheraSigma3` if and only if the Feller condition `σ ^ 2 / 2 ≤ κ * θ` holds. -/
theorem hestonVolZeroFace_disjoint_ficheraDirichlet_iff
    {r q κ θ σ ρ lam T : ℝ} (hT : 0 < T) :
    Disjoint (hestonVolZeroFace T)
        (ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
         ficheraSigma3 (hestonDiffusionMatrix σ ρ)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T)) ↔
      σ ^ 2 / 2 ≤ κ * θ := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    let x₀ : EuclideanSpace ℝ (Fin 3) := hestonPoint 1 0 (T / 2)
    have hx₀ : x₀ ∈ hestonVolZeroFace T := by
      simp only [mem_hestonVolZeroFace_iff, x₀, hestonPoint_apply_zero, hestonPoint_apply_one,
        hestonPoint_apply_two, mem_Ioo]
      exact ⟨zero_lt_one, trivial, by linarith, by linarith⟩
    have hx₀_dir : x₀ ∈
        ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
        ficheraSigma3 (hestonDiffusionMatrix σ ρ)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) :=
      Or.inl (hestonVolZeroFace_subset_ficheraSigma2_of_lt r q ρ lam T hlt hx₀)
    exact Set.disjoint_left.mp hdisj hx₀ hx₀_dir
  · intro hfeller
    rw [Set.disjoint_left]
    intro x hx hdir
    rw [mem_ficheraSigma2_union_ficheraSigma3_iff] at hdir
    have hQ : (hestonDiffusionMatrix σ ρ x).toQuadraticForm' (hestonBoundaryNormal T x) = 0 :=
      (mem_ficheraDegenerateSet_iff.mp
        (mem_ficheraDegenerateSet_of_mem_volZeroFace σ ρ hx)).2
    have hH : ficheraFunction (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        x (hestonBoundaryNormal T x) = κ * θ - σ ^ 2 / 2 :=
      ficheraFunction_heston_of_mem_volZeroFace r q κ θ σ ρ lam hx
    rcases hdir.2 with hQne | hHneg
    · exact hQne hQ
    · linarith

/-- Under the Feller condition `σ ^ 2 / 2 ≤ κ * θ` (with `0 < T`), the Fichera–Dirichlet locus
`ficheraSigma2 ∪ ficheraSigma3` on `hestonFiniteBoundary T` consists solely of the terminal face
`hestonTerminalFace T`. -/
theorem hestonFicheraDirichlet_eq_terminalFace_of_le
    (r q : ℝ) {κ θ σ : ℝ} (ρ lam : ℝ) {T : ℝ}
    (hT : 0 < T) (hfeller : σ ^ 2 / 2 ≤ κ * θ) :
    ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
      ficheraSigma3 (hestonDiffusionMatrix σ ρ)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) =
      hestonTerminalFace T := by
  apply Subset.antisymm
  · intro x hx
    have hxB : x ∈ hestonFiniteBoundary T :=
      (mem_ficheraSigma2_union_ficheraSigma3_iff.mp hx).1
    rcases mem_hestonFiniteBoundary_iff.mp hxB with hterm | hinit | hspot | hvol
    · exact hterm
    · exfalso
      have h1 := hestonInitialFace_subset_ficheraSigma1 r q κ θ σ ρ lam hT.ne' hinit
      rcases hx with hx2 | hx3
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma1_ficheraSigma2 _ _ _ _) h1 hx2
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma1_ficheraSigma3 _ _ _ _) h1 hx3
    · exfalso
      have h0 := hestonSpotZeroFace_subset_ficheraSigma0 r q κ θ σ ρ lam T hspot
      rcases hx with hx2 | hx3
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma0_ficheraSigma2 _ _ _ _) h0 hx2
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma0_ficheraSigma3 _ _ _ _) h0 hx3
    · exfalso
      have hdisj := (hestonVolZeroFace_disjoint_ficheraDirichlet_iff
        (r := r) (q := q) (ρ := ρ) (lam := lam) hT).mpr hfeller
      exact Set.disjoint_left.mp hdisj hvol hx
  · exact (hestonTerminalFace_subset_ficheraSigma2 r q κ θ σ ρ lam T).trans subset_union_left

/-- When the Feller condition fails (`κ * θ < σ ^ 2 / 2`, with `0 < T`), the Fichera–Dirichlet
locus `ficheraSigma2 ∪ ficheraSigma3` on `hestonFiniteBoundary T` equals the union of the terminal
face `hestonTerminalFace T` and the zero-variance wall `hestonVolZeroFace T`. -/
theorem hestonFicheraDirichlet_eq_terminalFace_union_volZeroFace_of_lt
    (r q : ℝ) {κ θ σ : ℝ} (ρ lam : ℝ) {T : ℝ}
    (hT : 0 < T) (hfeller : κ * θ < σ ^ 2 / 2) :
    ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
      ficheraSigma3 (hestonDiffusionMatrix σ ρ)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) =
      hestonTerminalFace T ∪ hestonVolZeroFace T := by
  apply Subset.antisymm
  · intro x hx
    have hxB : x ∈ hestonFiniteBoundary T :=
      (mem_ficheraSigma2_union_ficheraSigma3_iff.mp hx).1
    rcases mem_hestonFiniteBoundary_iff.mp hxB with hterm | hinit | hspot | hvol
    · exact Or.inl hterm
    · exfalso
      have h1 := hestonInitialFace_subset_ficheraSigma1 r q κ θ σ ρ lam hT.ne' hinit
      rcases hx with hx2 | hx3
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma1_ficheraSigma2 _ _ _ _) h1 hx2
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma1_ficheraSigma3 _ _ _ _) h1 hx3
    · exfalso
      have h0 := hestonSpotZeroFace_subset_ficheraSigma0 r q κ θ σ ρ lam T hspot
      rcases hx with hx2 | hx3
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma0_ficheraSigma2 _ _ _ _) h0 hx2
      · exact Set.disjoint_left.mp (disjoint_ficheraSigma0_ficheraSigma3 _ _ _ _) h0 hx3
    · exact Or.inr hvol
  · refine union_subset ?_ ?_
    · exact (hestonTerminalFace_subset_ficheraSigma2 r q κ θ σ ρ lam T).trans subset_union_left
    · exact (hestonVolZeroFace_subset_ficheraSigma2_of_lt r q ρ lam T hfeller).trans
        subset_union_left

/-- For `0 < T`, the Fichera–Dirichlet boundary locus `ficheraSigma2 ∪ ficheraSigma3` on
`hestonFiniteBoundary T` reduces to `hestonTerminalFace T` alone if and only if the Feller
condition `σ ^ 2 / 2 ≤ κ * θ` holds. -/
theorem hestonFicheraDirichlet_eq_terminalFace_iff
    {r q κ θ σ ρ lam T : ℝ} (hT : 0 < T) :
    ficheraSigma2 (hestonDiffusionMatrix σ ρ) (hestonDriftVector r q κ θ lam)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
      ficheraSigma3 (hestonDiffusionMatrix σ ρ)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) =
      hestonTerminalFace T ↔ σ ^ 2 / 2 ≤ κ * θ := by
  constructor
  · intro heq
    rw [← hestonVolZeroFace_disjoint_ficheraDirichlet_iff (r := r) (q := q)
      (ρ := ρ) (lam := lam) hT, heq, Set.disjoint_left]
    intro x hvol hterm
    exact (ne_of_lt hvol.2.2.2) hterm.2.2
  · exact hestonFicheraDirichlet_eq_terminalFace_of_le r q ρ lam hT

/-- On `hestonVolZeroFace T` (`v = 0`), the Fichera function of the HLW pricing operator equals
`σ ^ 2 - σ ^ 2 / 2 = σ ^ 2 / 2`. -/
theorem ficheraFunction_hlw_of_mem_volZeroFace
    (σ r : ℝ) {T : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ hestonVolZeroFace T) :
    ficheraFunction (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
        x (hestonBoundaryNormal T x) =
      σ ^ 2 / 2 := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector,
    ficheraFunction_heston_of_mem_volZeroFace r 0 1 (σ ^ 2) σ 1 (-1) hx]
  ring

/-- For `0 < σ`, the zero-variance wall `hestonVolZeroFace T` for the HLW pricing operator lies in
`ficheraSigma1` (positive inward Fichera value `σ ^ 2 / 2 > 0`). -/
theorem hestonVolZeroFace_subset_ficheraSigma1_hlw
    {σ : ℝ} (r T : ℝ) (hσ : 0 < σ) :
    hestonVolZeroFace T ⊆
      ficheraSigma1 (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector]
  apply hestonVolZeroFace_subset_ficheraSigma1_of_lt r 0 1 (-1) T
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  linarith

/-- For `0 < T`, the Fichera–Dirichlet boundary locus `ficheraSigma2 ∪ ficheraSigma3` of the HLW
pricing operator on `hestonFiniteBoundary T` equals `hestonTerminalFace T`. -/
theorem hlwFicheraDirichlet_eq_terminalFace
    (σ r : ℝ) {T : ℝ} (hT : 0 < T) :
    ficheraSigma2 (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
      ficheraSigma3 (hlwDiffusionMatrix σ)
        (hestonFiniteBoundary T) (hestonBoundaryNormal T) =
      hestonTerminalFace T := by
  rw [hlwDiffusionMatrix_def, hlwDriftVector_eq_hestonDriftVector]
  apply hestonFicheraDirichlet_eq_terminalFace_of_le r 0 1 (-1) hT
  have hsq : 0 ≤ σ ^ 2 := sq_nonneg σ
  linarith

/-- Complete Fichera boundary classification for the HLW pricing PDE (`0 < σ`, `0 < T`): on the
zero-variance wall `v = 0` the Fichera function equals `σ ^ 2 - σ ^ 2 / 2 = σ ^ 2 / 2 > 0`, placing
`hestonVolZeroFace T` inside `ficheraSigma1`, while the Fichera–Dirichlet locus
`ficheraSigma2 ∪ ficheraSigma3` on `hestonFiniteBoundary T` equals `hestonTerminalFace T`. -/
theorem hlw_fichera_boundary_classification
    {σ : ℝ} (r : ℝ) {T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    (∀ x ∈ hestonVolZeroFace T,
      ficheraFunction (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
          x (hestonBoundaryNormal T x) = σ ^ 2 / 2 ∧
        0 < ficheraFunction (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
          x (hestonBoundaryNormal T x)) ∧
      hestonVolZeroFace T ⊆
        ficheraSigma1 (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∧
      ficheraSigma2 (hlwDiffusionMatrix σ) (hlwDriftVector σ r)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) ∪
        ficheraSigma3 (hlwDiffusionMatrix σ)
          (hestonFiniteBoundary T) (hestonBoundaryNormal T) =
        hestonTerminalFace T := by
  refine ⟨fun x hx ↦ ?_, hestonVolZeroFace_subset_ficheraSigma1_hlw r T hσ,
    hlwFicheraDirichlet_eq_terminalFace σ r hT⟩
  have hval := ficheraFunction_hlw_of_mem_volZeroFace σ r hx
  exact ⟨hval, by rw [hval]; positivity⟩

end BoundaryClassification

end Papers.arxiv_2511_11288
