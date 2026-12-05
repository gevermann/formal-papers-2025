module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v1),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2509_04766.DiffusiveStabilization
public import Papers.arxiv_2509_04766.Model
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Oscillations, Monochromatic Traveling Wave Trains, and Exponential Attractivity

Formalizes Section 4 and Theorem `ojdfc30-t7ujsbdnfcvb` of Dipierro and
Valdinoci (`arXiv:2509.04766v1`):
1. **Traveling-wave ansatz & ODE bridge** (`\eqref{odjfcvfobi0efg-ortnghoP}`,
   `\eqref{sq-dpcjvrtwpho-ytDj}`): `C² × C¹ × C²` solutions `(F, V, W)` of
   `IsTravelingWaveODESolution p (‖k‖ ^ 2) σ` yield linearized PDE solutions for all `ρ : ℝ`,
   specializing to `2π`-periodic, planar, nontrivial monochromatic waves `monoProfile Z₀`.
2. **Critical wavenumber crossing** (`\eqref{0jdocwg-21rtghb:003}`): for `Υ < 0`, `p.hurwitzPoly`
   has a root `μ_⋆ > 0` where `A(μ_⋆)` has simple eigenvalues `± i σ_⋆` and `-a₂(μ_⋆) < 0`.
3. **Complex linearized PDE, ODE uniqueness, & attractivity** (`IsComplexLinearizedPDESolution`,
   `\eqref{0ojd4390iy0AScdni}`): monochromatic solutions `Y(x, t) = θ(t) e^{i k·x}` of
   `∂_t Y = M Y + Λ Δ Y` satisfy `θ̇ = A(‖k‖²) θ`, hence `θ(t) = exp(t A(‖k‖²)) θ(0)`, and
   converge exponentially fast in `ℂ^3` to pure traveling trains.
-/

@[expose] public section

open Filter Matrix Polynomial Topology
open scoped InnerProductSpace Laplacian

namespace Papers.arxiv_2509_04766

/-! ### 1. Traveling-Wave Ansatz, Profile ODE Bridge, and Monochromatic Profiles -/

/-- Traveling-wave ansatz around `E₁ = (f_⋆, v_⋆, w_⋆)` (`\eqref{odjfcvfobi0efg-ortnghoP}`). -/
noncomputable def travelingWaveAnsatz {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (F V W : ℝ → ℝ) (ρ : ℝ) :
    (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) ×
    (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :=
  (fun x t ↦ p.fStar + ρ * F (⟪k, x⟫_ℝ + σ * t),
   fun x t ↦ p.vStar + ρ * V (⟪k, x⟫_ℝ + σ * t),
   fun x t ↦ p.wStar + ρ * W (⟪k, x⟫_ℝ + σ * t))

/-- Traveling-wave profile ODE system (`\eqref{sq-dpcjvrtwpho-ytDj}`) at squared wavenumber `μ`
and wave speed `σ`, with `F, W ∈ C²(ℝ)` and `V` differentiable on `ℝ`. -/
def IsTravelingWaveODESolution (p : ModelParams) (μ σ : ℝ) (F V W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ Differentiable ℝ V ∧ ContDiff ℝ 2 W ∧
    ∀ y : ℝ,
      σ * deriv F y = p.fStar * (p.α * V y - p.β * W y) + p.c * μ * deriv (deriv F) y ∧
      σ * deriv V y = p.vStar * (p.ζ * W y - p.η * F y) ∧
      σ * deriv W y =
        -p.δ * p.vStar * W y - p.δ * p.wStar * V y - p.ε * W y + p.d * μ * deriv (deriv W) y

private lemma hasDerivAt_travelingWave_comp {n : ℕ} (k x : EuclideanSpace ℝ (Fin n))
    (u₀ ρ σ t : ℝ) {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (⟪k, x⟫_ℝ + σ * t)) :
    HasDerivAt (fun s ↦ u₀ + ρ * G (⟪k, x⟫_ℝ + σ * s))
      (ρ * (σ * deriv G (⟪k, x⟫_ℝ + σ * t))) t := by
  have hphase : HasDerivAt (fun s ↦ ⟪k, x⟫_ℝ + σ * s) σ t := by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add ⟪k, x⟫_ℝ
  refine (((hG.hasDerivAt.comp t hphase).const_mul ρ).const_add u₀).congr_deriv ?_; ring

private lemma laplacian_travelingWave_comp {n : ℕ} (k x : EuclideanSpace ℝ (Fin n))
    (u₀ ρ θ : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u₀ + ρ * G (⟪k, y⟫_ℝ + θ)) x =
      ρ * (‖k‖ ^ 2 * deriv (deriv G) (⟪k, x⟫_ℝ + θ)) := by
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) := (innerSL ℝ k).contDiff
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪k, y⟫_ℝ + θ
  have hq : ContDiff ℝ 2 q := hlin.add contDiff_const
  have hq_grad : ‖gradient q x‖ ^ 2 = ‖k‖ ^ 2 := by
    have hg : gradient q x = gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪k, y⟫_ℝ) x := by
      simp [gradient, q, fderiv_add_const]
    rw [hg, norm_gradient_inner_sq]
  have hq_lap : Δ q x = 0 := by
    rw [show q = (fun y ↦ ⟪k, y⟫_ℝ) + fun _ ↦ θ from rfl,
      hlin.contDiffAt.laplacian_add (contDiff_const (c := θ)).contDiffAt,
      laplacian_inner_eq_zero, InnerProductSpace.laplacian_const]; exact add_zero 0
  have hGq : ContDiffAt ℝ 2 (G ∘ q) x := hG.contDiffAt.comp x hq.contDiffAt
  have hsmul : Δ (fun y ↦ ρ • (G ∘ q) y) x = ρ • Δ (G ∘ q) x :=
    InnerProductSpace.laplacian_smul ρ hGq
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ u₀ + ρ * G (⟪k, y⟫_ℝ + θ)) =
      (fun _ ↦ u₀) + fun y ↦ ρ • (G ∘ q) y from rfl,
    (contDiffAt_const (c := u₀) (x := x)).laplacian_add (hGq.const_smul ρ),
    InnerProductSpace.laplacian_const, Pi.zero_apply, hsmul,
    ContDiffAt.laplacian_comp hG.contDiffAt hq.contDiffAt, hq_grad, hq_lap]
  dsimp [q]; ring

/-- **Traveling-wave ODE-to-PDE bridge (`\eqref{sq-dpcjvrtwpho-ytDj}`)**: if `(F, V, W)` solves
`IsTravelingWaveODESolution p (‖k‖ ^ 2) σ F V W`, then for every amplitude `ρ : ℝ`,
`travelingWaveAnsatz p k σ F V W ρ` solves `IsLinearizedPDESolution p`. -/
theorem isLinearizedPDESolution_travelingWaveAnsatz {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {F V W : ℝ → ℝ}
    (hODE : IsTravelingWaveODESolution p (‖k‖ ^ 2) σ F V W) (ρ : ℝ) :
    let wv := travelingWaveAnsatz p k σ F V W ρ
    IsLinearizedPDESolution p wv.1 wv.2.1 wv.2.2 := by
  rcases hODE with ⟨hF, hV, hW, hEq⟩
  have hFd := hF.differentiable (by norm_num); have hWd := hW.differentiable (by norm_num)
  intro wv x t; dsimp only [wv, travelingWaveAnsatz]
  obtain ⟨hEq0, hEq1, hEq2⟩ := hEq (⟪k, x⟫_ℝ + σ * t)
  have hcd {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (u₀ : ℝ) :
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ u₀ + ρ * G (⟪k, y⟫_ℝ + σ * t)) x :=
    (contDiff_const.add (contDiff_const.mul
      (hG.comp ((innerSL ℝ k).contDiff.add contDiff_const)))).contDiffAt
  refine ⟨?_, hcd hF p.fStar, ?_, ?_, hcd hW p.wStar⟩
  · convert hasDerivAt_travelingWave_comp k x p.fStar ρ σ t (hFd _) using 1
    rw [laplacian_travelingWave_comp k x p.fStar ρ (σ * t) hF]
    simp only [add_sub_cancel_left]; linear_combination -ρ * hEq0
  · convert hasDerivAt_travelingWave_comp k x p.vStar ρ σ t (hV _) using 1
    simp only [add_sub_cancel_left]; linear_combination -ρ * hEq1
  · convert hasDerivAt_travelingWave_comp k x p.wStar ρ σ t (hWd _) using 1
    rw [laplacian_travelingWave_comp k x p.wStar ρ (σ * t) hW]
    simp only [add_sub_cancel_left]; linear_combination -ρ * hEq2

/-- Monochromatic wave profile `y ↦ Re(Z₀ e^{i y})` (Section 4). -/
noncomputable def monoProfile (Z₀ : ℂ) (y : ℝ) : ℝ :=
  (Z₀ * Complex.exp (Complex.I * (y : ℂ))).re

/-- Definitional unfolding of `monoProfile`. -/
theorem monoProfile_def (Z₀ : ℂ) (y : ℝ) :
    monoProfile Z₀ y = (Z₀ * Complex.exp (Complex.I * (y : ℂ))).re := rfl

/-- Trigonometric expansion `Re(Z₀ e^{i y}) = Re(Z₀) cos y - Im(Z₀) sin y` (Section 4). -/
theorem monoProfile_eq (Z₀ : ℂ) (y : ℝ) :
    monoProfile Z₀ y = Z₀.re * Real.cos y - Z₀.im * Real.sin y := by
  rw [monoProfile_def, mul_comm Complex.I (y : ℂ), Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- `2π`-periodicity of `monoProfile Z₀`. -/
theorem monoProfile_periodic (Z₀ : ℂ) (y : ℝ) :
    monoProfile Z₀ (y + 2 * Real.pi) = monoProfile Z₀ y := by
  simp [monoProfile_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- First derivative of `monoProfile Z₀`. -/
theorem hasDerivAt_monoProfile (Z₀ : ℂ) (y : ℝ) :
    HasDerivAt (monoProfile Z₀) (-Z₀.re * Real.sin y - Z₀.im * Real.cos y) y := by
  rw [show monoProfile Z₀ = fun s ↦ Z₀.re * Real.cos s - Z₀.im * Real.sin s from
    funext (monoProfile_eq Z₀)]
  convert ((Real.hasDerivAt_cos y).const_mul Z₀.re).sub
    ((Real.hasDerivAt_sin y).const_mul Z₀.im) using 1; ring

/-- `deriv` of `monoProfile Z₀`. -/
theorem deriv_monoProfile (Z₀ : ℂ) (y : ℝ) :
    deriv (monoProfile Z₀) y = -Z₀.re * Real.sin y - Z₀.im * Real.cos y :=
  (hasDerivAt_monoProfile Z₀ y).deriv

/-- Second derivative of `monoProfile Z₀` equals `-monoProfile Z₀`. -/
theorem hasDerivAt_deriv_monoProfile (Z₀ : ℂ) (y : ℝ) :
    HasDerivAt (deriv (monoProfile Z₀)) (-monoProfile Z₀ y) y := by
  rw [show deriv (monoProfile Z₀) = fun s ↦ -Z₀.re * Real.sin s - Z₀.im * Real.cos s from
    funext (deriv_monoProfile Z₀)]
  convert ((Real.hasDerivAt_sin y).const_mul (-Z₀.re)).sub
    ((Real.hasDerivAt_cos y).const_mul Z₀.im) using 1; rw [monoProfile_eq]; ring

/-- `ContDiff ℝ 2` smoothness of `monoProfile Z₀`. -/
theorem contDiff_monoProfile (Z₀ : ℂ) : ContDiff ℝ 2 (monoProfile Z₀) := by
  rw [show monoProfile Z₀ = fun s ↦ Z₀.re * Real.cos s - Z₀.im * Real.sin s from
    funext (monoProfile_eq Z₀)]
  exact (contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin)

/-- Non-triviality of monochromatic wave profiles: if `X₀ ≠ 0`, then
`(monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y) ≠ 0` for some `y : ℝ`. -/
theorem exists_monoProfile_ne_zero {X₀ : Fin 3 → ℂ} (hX : X₀ ≠ 0) :
    ∃ y : ℝ, ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hX
  by_cases hre : (X₀ i).re ≠ 0
  · refine ⟨0, fun h0 ↦ hre ?_⟩
    have hc := congrFun h0 i; fin_cases i <;> simpa [monoProfile_eq] using hc
  · push Not at hre; refine ⟨-Real.pi / 2, fun h0 ↦ hi (Complex.ext hre ?_)⟩
    have hc := congrFun h0 i
    fin_cases i <;>
      simpa [monoProfile_eq, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two] using hc

/-- Planar span property (Section 4, lines 702–703): for every `y : ℝ`, the monochromatic wave
profile vector lies in the real subspace spanned by `Re X₀` and `Im X₀`. -/
theorem monoProfile_mem_span (X₀ : Fin 3 → ℂ) (y : ℝ) :
    ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ∈
      Submodule.span ℝ ({fun i : Fin 3 ↦ (X₀ i).re, fun i : Fin 3 ↦ (X₀ i).im} :
        Set (Fin 3 → ℝ)) := by
  rw [show ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] =
      Real.cos y • (fun i ↦ (X₀ i).re) - Real.sin y • (fun i ↦ (X₀ i).im) from
    funext fun i ↦ by fin_cases i <;> simp [monoProfile_eq, sub_eq_add_neg, mul_comm]]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma re_im_eq_of_row_eq (a₀ a₁ a₂ b : ℝ) (z₀ z₁ z₂ w : ℂ)
    (h : (a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁ + (a₂ : ℂ) * z₂ = ((b : ℂ) * Complex.I) * w) :
    (a₀ * z₀.re + a₁ * z₁.re + a₂ * z₂.re = -b * w.im) ∧
    (a₀ * z₀.im + a₁ * z₁.im + a₂ * z₂.im = b * w.re) := by
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  exact ⟨by linarith, by linarith⟩

/-- Monochromatic eigenvectors of `A(μ)` with eigenvalue `i σ` yield solutions of
`IsTravelingWaveODESolution` (`\eqref{sq-dpcjvrtwpho-ytDj.EQ}`, `\eqref{a0dcjorgh0typj}`). -/
theorem isTravelingWaveODESolution_monoProfile (p : ModelParams) (μ σ : ℝ)
    {X₀ : Fin 3 → ℂ}
    (heig : (p.modeMatrix μ).map (algebraMap ℝ ℂ) *ᵥ X₀ = ((σ : ℂ) * Complex.I) • X₀) :
    IsTravelingWaveODESolution p μ σ
      (monoProfile (X₀ 0)) (monoProfile (X₀ 1)) (monoProfile (X₀ 2)) := by
  have halg (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl
  have he0 := congrFun heig 0; have he1 := congrFun heig 1; have he2 := congrFun heig 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    ModelParams.modeMatrix_def, Matrix.of_apply, halg, Pi.smul_apply, smul_eq_mul] at he0 he1 he2
  obtain ⟨hre0, him0⟩ := re_im_eq_of_row_eq (-p.c * μ) (p.α * p.fStar) (-p.β * p.fStar) σ
    (X₀ 0) (X₀ 1) (X₀ 2) (X₀ 0) he0
  obtain ⟨hre1, him1⟩ := re_im_eq_of_row_eq (-p.η * p.vStar) 0 (p.ζ * p.vStar) σ
    (X₀ 0) (X₀ 1) (X₀ 2) (X₀ 1) he1
  obtain ⟨hre2, him2⟩ := re_im_eq_of_row_eq 0 (-p.δ * p.wStar)
    (-p.δ * p.vStar - p.ε - p.d * μ) σ (X₀ 0) (X₀ 1) (X₀ 2) (X₀ 2) he2
  refine ⟨contDiff_monoProfile (X₀ 0), (contDiff_monoProfile (X₀ 1)).differentiable (by norm_num),
    contDiff_monoProfile (X₀ 2), fun y ↦ ?_⟩
  rw [deriv_monoProfile, deriv_monoProfile, deriv_monoProfile,
    (hasDerivAt_deriv_monoProfile (X₀ 0) y).deriv, (hasDerivAt_deriv_monoProfile (X₀ 2) y).deriv,
    monoProfile_eq, monoProfile_eq, monoProfile_eq]
  exact ⟨by linear_combination -(Real.cos y * hre0) + Real.sin y * him0,
    by linear_combination -(Real.cos y * hre1) + Real.sin y * him1,
    by linear_combination -(Real.cos y * hre2) + Real.sin y * him2⟩

/-- **Monochromatic traveling-wave PDE theorem** (`\eqref{sq-dpcjvrtwpho-ytDj}`,
`\eqref{sq-dpcjvrtwpho-ytDj.EQ}`, `\eqref{a0dcjorgh0typj}`): if `X₀ : Fin 3 → ℂ` is an eigenvector
of `A(‖k‖^2)` with eigenvalue `i σ`, then for every `ρ : ℝ` the monochromatic traveling wave
solves `IsLinearizedPDESolution` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLinearizedPDESolution_monoTravelingWave {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) {X₀ : Fin 3 → ℂ}
    (heig : (p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ X₀ =
      ((σ : ℂ) * Complex.I) • X₀) (ρ : ℝ) :
    let wv :=
      travelingWaveAnsatz p k σ (monoProfile (X₀ 0)) (monoProfile (X₀ 1)) (monoProfile (X₀ 2)) ρ
    IsLinearizedPDESolution p wv.1 wv.2.1 wv.2.2 :=
  isLinearizedPDESolution_travelingWaveAnsatz p k σ
    (isTravelingWaveODESolution_monoProfile p (‖k‖ ^ 2) σ heig) ρ

/-! ### 2. Wave Operator Decomposition, Critical Wavenumber, and Complex Linearized PDE -/

namespace ModelParams

/-- Reaction Jacobian matrix `M = J(E₁)` in `\partial_t Y = M Y + Λ Δ Y` (Section 4). -/
noncomputable def reactionMatrixM (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ := p.jacobian_E₁

/-- Diagonal diffusion matrix `Λ = diag(c, 0, d)` in `\partial_t Y = M Y + Λ Δ Y` (Section 4). -/
def diffusionMatrixΛ (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![p.c, 0, p.d]

/-- Operator identity `M - μ Λ = A(μ)` (Section 4, line 714). -/
theorem reactionMatrixM_sub_diffusionMatrixΛ (p : ModelParams) (μ : ℝ) :
    p.reactionMatrixM - μ • p.diffusionMatrixΛ = p.modeMatrix μ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reactionMatrixM, diffusionMatrixΛ, modeMatrix_def, jacobian_E₁_eq] <;> ring

/-- At `μ = 0`, `Φ(0) = δ ζ v_⋆ w_⋆ Υ < 0` whenever `Υ < 0` (line 686). -/
theorem hurwitzPoly_zero_neg (p : ModelParams) (hups : p.upsilon < 0) : p.hurwitzPoly 0 < 0 := by
  rw [p.hurwitzPoly_zero]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos p.hδ p.hζ) p.vStar_pos) p.wStar_pos) hups

/-- Existence of a critical wavenumber `μ_⋆ > 0` where `Φ(μ_⋆) = 0` (`\eqref{0jdocwg-21rtghb:003}`)
whenever `Υ < 0` (lines 685–691). -/
theorem exists_critical_wavenumber (p : ModelParams) (hups : p.upsilon < 0) :
    ∃ μStar : ℝ, 0 < μStar ∧ p.hurwitzPoly μStar = 0 := by
  have hcont : Continuous p.hurwitzPoly :=
    (show Continuous fun μ ↦ p.hurwitzB₃ * μ ^ 3 + p.hurwitzB₂ * μ ^ 2 +
      p.hurwitzB₁ * μ + p.hurwitzB₀ by fun_prop).congr fun μ ↦ (p.hurwitzPoly_def μ).symm
  have h0 : p.hurwitzPoly 0 < 0 := p.hurwitzPoly_zero_neg hups
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp (p.tendsto_hurwitzPoly_atTop.eventually_gt_atTop 0)
  obtain ⟨μStar, hμ_mem, hμ_eq⟩ := intermediate_value_Icc
    (le_trans zero_le_one (le_max_left 1 M)) hcont.continuousOn
    ⟨h0.le, (hM (max 1 M) (le_max_right 1 M)).le⟩
  exact ⟨μStar, lt_of_le_of_ne hμ_mem.1 (fun h ↦ by rw [← h] at hμ_eq; linarith), hμ_eq⟩

end ModelParams

/-- Classical solution predicate for the complex linearized reaction-diffusion PDE
`∂_t Y = M Y + Λ Δ Y` around `E₁` (Section 4, lines 707–713). -/
def IsComplexLinearizedPDESolution {n : ℕ} (p : ModelParams)
    (Y : EuclideanSpace ℝ (Fin n) → ℝ → Fin 3 → ℂ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    HasDerivAt (Y x)
      (p.reactionMatrixM.map (algebraMap ℝ ℂ) *ᵥ Y x t +
        p.diffusionMatrixΛ.map (algebraMap ℝ ℂ) *ᵥ (Δ (fun y ↦ Y y t) x)) t ∧
    ContDiffAt ℝ 2 (fun y ↦ Y y t) x

private lemma cexp_inner_smul_eq {n : ℕ} (k y : EuclideanSpace ℝ (Fin n)) (v : Fin 3 → ℂ) :
    Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v =
      Real.cos ⟪k, y⟫_ℝ • v + Real.sin ⟪k, y⟫_ℝ • (Complex.I • v) := by
  rw [mul_comm Complex.I (⟪k, y⟫_ℝ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]

private lemma contDiffAt_cexp_inner_smul {n : ℕ} (k x : EuclideanSpace ℝ (Fin n))
    (v : Fin 3 → ℂ) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v) =
      (fun y ↦ Real.cos ⟪k, y⟫_ℝ • v) + (fun y ↦ Real.sin ⟪k, y⟫_ℝ • (Complex.I • v)) from
    funext fun y ↦ cexp_inner_smul_eq k y v]
  exact ((Real.contDiff_cos.comp (innerSL ℝ k).contDiff).smul contDiff_const |>.add
    ((Real.contDiff_sin.comp (innerSL ℝ k).contDiff).smul contDiff_const)).contDiffAt

/-- Spatial Laplacian of the complex plane wave `y ↦ exp(i k·y) • v` on `EuclideanSpace ℝ (Fin n)`:
`Δ (fun y ↦ exp(i k·y) • v) x = -‖k‖² (exp(i k·x) • v)`. -/
theorem laplacian_cexp_inner_smul {n : ℕ} (k x : EuclideanSpace ℝ (Fin n)) (v : Fin 3 → ℂ) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v) x =
      (-(‖k‖ ^ 2 : ℝ) : ℂ) • (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • v) := by
  have hcos_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos ⟪k, y⟫_ℝ) :=
    Real.contDiff_cos.comp (innerSL ℝ k).contDiff
  have hsin_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪k, y⟫_ℝ) :=
    Real.contDiff_sin.comp (innerSL ℝ k).contDiff
  have hsmul_lap (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiff ℝ 2 g) (w : Fin 3 → ℂ) :
      Δ (g • fun _ : EuclideanSpace ℝ (Fin n) ↦ w) x = Δ g x • w := by
    change Δ (fun y ↦ g y • w) x = Δ g x • w
    rw [ContDiffAt.laplacian_fun_smul hg.contDiffAt contDiff_const.contDiffAt,
      InnerProductSpace.laplacian_const, Pi.zero_apply, fderiv_const_apply,
      zero_apply, smul_zero, smul_zero, zero_add, zero_add]
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • v) =
      ((fun y ↦ Real.cos ⟪k, y⟫_ℝ) • fun _ ↦ v) +
        ((fun y ↦ Real.sin ⟪k, y⟫_ℝ) • fun _ ↦ Complex.I • v) from
    funext fun y ↦ cexp_inner_smul_eq k y v,
    (hcos_cd.smul contDiff_const).contDiffAt.laplacian_add
      (hsin_cd.smul contDiff_const).contDiffAt,
    hsmul_lap _ hcos_cd v, hsmul_lap _ hsin_cd (Complex.I • v),
    laplacian_cos_inner, laplacian_sin_inner, cexp_inner_smul_eq]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]; ring

private lemma modeMatrix_mulVec_eq {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (w : Fin 3 → ℂ) :
    p.reactionMatrixM.map (algebraMap ℝ ℂ) *ᵥ w +
        p.diffusionMatrixΛ.map (algebraMap ℝ ℂ) *ᵥ ((-(‖k‖ ^ 2 : ℝ) : ℂ) • w) =
      (p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ w := by
  have hsub : (p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) =
      p.reactionMatrixM.map (algebraMap ℝ ℂ) -
        ((‖k‖ ^ 2 : ℝ) : ℂ) • p.diffusionMatrixΛ.map (algebraMap ℝ ℂ) := by
    ext i j
    have h := congrFun (congrFun (p.reactionMatrixM_sub_diffusionMatrixΛ (‖k‖ ^ 2)) i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [← h, map_sub, map_mul]; rfl
  rw [hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [neg_smul, sub_eq_add_neg]

/-- **Complex monochromatic PDE-to-ODE equivalence (`\eqref{0ojd4390iy0AScdni}`)**:
`Y(x, t) = exp(i k·x) • θ(t)` solves `∂_t Y = M Y + Λ Δ Y` if and only if
`θ̇(t) = A(‖k‖²) θ(t)` for all `t : ℝ`. -/
theorem isComplexLinearizedPDESolution_monochromatic_iff {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (θ : ℝ → Fin 3 → ℂ) :
    let Y : EuclideanSpace ℝ (Fin n) → ℝ → Fin 3 → ℂ :=
      fun x t ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • θ t
    IsComplexLinearizedPDESolution p Y ↔
      ∀ t : ℝ, HasDerivAt θ ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ θ t) t := by
  dsimp only
  refine ⟨fun hpde t ↦ ?_, fun hθ x t ↦ ?_⟩
  · have hY0 (s : ℝ) :
        Complex.exp (Complex.I * (⟪k, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℂ)) • θ s = θ s := by
      simp
    have hd := (hpde 0 t).1; dsimp only at hd; rw [funext hY0] at hd
    refine hd.congr_deriv ?_
    rw [laplacian_cexp_inner_smul k 0 (θ t), hY0 t, modeMatrix_mulVec_eq p k (θ t)]
  · refine ⟨?_, contDiffAt_cexp_inner_smul k x (θ t)⟩
    have hc : Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) •
        ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ θ t) =
        p.reactionMatrixM.map (algebraMap ℝ ℂ) *ᵥ
          (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • θ t) +
        p.diffusionMatrixΛ.map (algebraMap ℝ ℂ) *ᵥ
          (Δ (fun y ↦ Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) • θ t) x) := by
      rw [← Matrix.mulVec_smul, laplacian_cexp_inner_smul k x (θ t), modeMatrix_mulVec_eq]
    exact ((hθ t).const_smul (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))).congr_deriv hc

/-! ### 3. Matrix Exponential Evolution, ODE Uniqueness, and Theorem `ojdfc30-t7ujsbdnfcvb` -/

/-- Matrix exponential evolution `θ(t) = exp(t A) θ₀` of a complex amplitude `θ₀ : Fin 3 → ℂ`
under `A : Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def modeAmplitudeEvolution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (θ₀ : Fin 3 → ℂ) (t : ℝ) : Fin 3 → ℂ :=
  NormedSpace.exp (t • LinearMap.toContinuousLinearMap A.mulVecLin) θ₀

/-- Initial value `modeAmplitudeEvolution A θ₀ 0 = θ₀`. -/
@[simp]
theorem modeAmplitudeEvolution_zero (A : Matrix (Fin 3) (Fin 3) ℂ) (θ₀ : Fin 3 → ℂ) :
    modeAmplitudeEvolution A θ₀ 0 = θ₀ := by
  rw [modeAmplitudeEvolution, zero_smul, NormedSpace.exp_zero]; rfl

private lemma hasDerivAt_exp_real_smul (L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • L)).restrictScalars ℝ)
      ((NormedSpace.exp (t • L) * L).restrictScalars ℝ) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℝ ℝ
  exact R.hasFDerivAt.comp_hasDerivAt t (by
    simpa [Function.comp_def, Complex.coe_smul] using
      (hasDerivAt_exp_smul_const L (t : ℂ)).scomp t Complex.ofRealCLM.hasFDerivAt.hasDerivAt)

/-- `modeAmplitudeEvolution A θ₀` solves the linear ODE `θ̇(t) = A θ(t)`
(`\eqref{0ojd4390iy0AScdni}`). -/
theorem hasDerivAt_modeAmplitudeEvolution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (θ₀ : Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt (modeAmplitudeEvolution A θ₀) (A *ᵥ modeAmplitudeEvolution A θ₀ t) t := by
  let L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap A.mulVecLin
  have hcomm : Commute L (NormedSpace.exp (t • L)) := ((Commute.refl L).smul_right t).exp_right
  refine ((hasDerivAt_exp_real_smul L t).clm_apply (hasDerivAt_const t θ₀)).congr_deriv ?_
  change (NormedSpace.exp (t • L) * L) θ₀ + NormedSpace.exp (t • L) (0 : Fin 3 → ℂ) =
    A *ᵥ NormedSpace.exp (t • L) θ₀
  rw [map_zero, add_zero, ← hcomm.eq]; rfl

/-- **Uniqueness of linear matrix ODE solutions**: any trajectory `θ : ℝ → Fin 3 → ℂ` solving
`∀ t, HasDerivAt θ (A *ᵥ θ t) t` equals `modeAmplitudeEvolution A (θ 0)` everywhere. -/
theorem eq_modeAmplitudeEvolution_of_hasDerivAt (A : Matrix (Fin 3) (Fin 3) ℂ)
    {θ : ℝ → Fin 3 → ℂ} (hθ : ∀ t : ℝ, HasDerivAt θ (A *ᵥ θ t) t) (t : ℝ) :
    θ t = modeAmplitudeEvolution A (θ 0) t := by
  let L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let g : ℝ → Fin 3 → ℂ := fun u ↦ NormedSpace.exp ((-u) • L) (θ u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    refine (((hasDerivAt_exp_real_smul L (-u)).scomp u
      (hasDerivAt_id u).neg).clm_apply (hθ u)).congr_deriv ?_
    rw [neg_one_smul]
    change -(NormedSpace.exp ((-u) • L) * L) (θ u) + NormedSpace.exp ((-u) • L) (A *ᵥ θ u) = 0
    exact neg_add_cancel _
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hg_deriv u).differentiableAt) (fun u ↦ (hg_deriv u).deriv) t 0
  have hg0 : g 0 = θ 0 := by
    change NormedSpace.exp ((-0 : ℝ) • L) (θ 0) = θ 0
    rw [neg_zero, zero_smul, NormedSpace.exp_zero]; rfl
  have hinv : NormedSpace.exp (t • L) (g t) = θ t := by
    dsimp only [g]
    have hrad : (NormedSpace.expSeries ℂ ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))).radius = ⊤ :=
      NormedSpace.expSeries_radius_eq_top ℂ _
    change (NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L)) (θ t) = θ t
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        (((Commute.refl L).smul_left t).smul_right (-t))
        (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]; rfl
  rw [← hinv, hg_const, hg0]; rfl

private lemma exp_smul_mulVecLin_eigenvector (A : Matrix (Fin 3) (Fin 3) ℂ)
    {lam : ℂ} {v : Fin 3 → ℂ} (hv : A *ᵥ v = lam • v) (t : ℝ) :
    NormedSpace.exp (t • LinearMap.toContinuousLinearMap A.mulVecLin) v =
      Complex.exp (lam * (t : ℂ)) • v := by
  set T : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := t • LinearMap.toContinuousLinearMap A.mulVecLin
  have hact_v : T v = (lam * (t : ℂ)) • v := by
    ext i; have hi := congrFun hv i
    simp only [T, FunLike.coe_smul, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hi ⊢
    rw [hi]; ring
  have hpow (m : ℕ) : (T ^ m) v = (lam * (t : ℂ)) ^ m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']; change T ((T ^ m) v) = _; rw [ih, map_smul T, hact_v, smul_smul, pow_succ]
  have hsum1 :
      HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℂ) • ((lam * (t : ℂ)) ^ m • v))
        (NormedSpace.exp T v) :=
    ((ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) v).hasSum
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T)).congr_fun fun m ↦ by
        simp [NormedSpace.expSeries_apply_eq, hpow m]
  have hsum2 :
      HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℂ) • ((lam * (t : ℂ)) ^ m • v))
        (Complex.exp (lam * (t : ℂ)) • v) := by
    rw [← (congrFun Complex.exp_eq_exp_ℂ (lam * (t : ℂ))).symm]
    exact ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).hasSum
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (lam * (t : ℂ)))).congr_fun fun m ↦ by
        simp only [NormedSpace.expSeries_apply_eq, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, smul_eq_mul, smul_smul]
  exact hsum1.unique hsum2

/-- Monochromatic wave solution `Y(x, t) = θ(t) e^{i k·x}` (`\eqref{0ojd4390iy0AScdni}`). -/
noncomputable def monochromaticWaveEvolution {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    (k : EuclideanSpace ℝ (Fin n)) (θ₀ : Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin 3 → ℂ :=
  Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • modeAmplitudeEvolution A θ₀ t

/-- Every monochromatic exponential wave `monochromaticWaveEvolution` solves
`IsComplexLinearizedPDESolution p` (existence / non-vacuity of monochromatic solutions). -/
theorem isComplexLinearizedPDESolution_monochromaticWaveEvolution {n : ℕ}
    (p : ModelParams) (k : EuclideanSpace ℝ (Fin n)) (θ₀ : Fin 3 → ℂ) :
    IsComplexLinearizedPDESolution p
      (monochromaticWaveEvolution ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ)) k θ₀) :=
  (isComplexLinearizedPDESolution_monochromatic_iff p k
    (modeAmplitudeEvolution ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ)) θ₀)).mpr
    (hasDerivAt_modeAmplitudeEvolution ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ)) θ₀)

private lemma exists_complex_eigenvector_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℝ} (lam : ℂ)
    (hroot : aeval lam M.charpoly = 0) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
  have heval : (M.map (algebraMap ℝ ℂ)).charpoly.eval lam = 0 := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map] at hroot; exact hroot
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at heval
  obtain ⟨v, hv, hmv⟩ := heval
  refine ⟨v, hv, funext fun i ↦ ?_⟩
  have hi : (Matrix.diagonal (fun _ : Fin 3 ↦ lam) *ᵥ v -
      (M.map (algebraMap ℝ ℂ)) *ᵥ v) i = 0 := by
    simpa only [Matrix.scalar_apply, Matrix.sub_mulVec, Pi.zero_apply] using congrFun hmv i
  exact (sub_eq_zero.mp (by simpa [Pi.sub_apply, Matrix.mulVec_diagonal] using hi)).symm

private lemma conj_eigenvector_of_real_matrix {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℂ}
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v) :
    (fun i ↦ star (v i)) ≠ 0 ∧
      (M.map (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ star (v i)) = (star lam) • (fun i ↦ star (v i)) := by
  refine ⟨fun h0 ↦ hv (funext fun i ↦ star_eq_zero.mp (congrFun h0 i)), funext fun i ↦ ?_⟩
  have hconj_alg (r : ℝ) : star ((algebraMap ℝ ℂ) r) = (algebraMap ℝ ℂ) r := Complex.conj_ofReal r
  have hi := congrArg star (congrFun hmv i)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul, star_add, star_mul, hconj_alg] at hi ⊢
  linear_combination hi

private lemma eig_elim_coef (A : Matrix (Fin 3) (Fin 3) ℂ)
    {la lb lc : ℂ} (hab : la ≠ lb) (hac : la ≠ lc) {va vb vc : Fin 3 → ℂ} (hva : va ≠ 0)
    (ha : A *ᵥ va = la • va) (hb : A *ᵥ vb = lb • vb) (hc : A *ᵥ vc = lc • vc)
    {ca cb cc : ℂ} (hsum : ca • va + cb • vb + cc • vc = 0) : ca = 0 := by
  have hact (w : Fin 3 → ℂ) (mu nu : ℂ) (hw : A *ᵥ w = mu • w) :
      (A - nu • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ w = (mu - nu) • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw, sub_smul]
  have hstep := congrArg
    (fun w ↦ (A - lb • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
      ((A - lc • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ w)) hsum
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hstep
  rw [hact va la lc ha, hact vb lb lc hb, hact vc lc lc hc, sub_self, zero_smul,
    Matrix.mulVec_zero, smul_zero, add_zero, Matrix.mulVec_smul, hact va la lb ha,
    Matrix.mulVec_smul, hact vb lb lb hb, sub_self, zero_smul, smul_zero, smul_zero, add_zero,
    smul_smul, smul_smul, smul_eq_zero] at hstep
  rcases hstep with hcoef | hvec
  · simp only [mul_assoc, mul_eq_zero] at hcoef
    rcases hcoef with h0 | h1 | h2
    · exact h0
    · exact absurd h1 (sub_ne_zero.mpr hac)
    · exact absurd h2 (sub_ne_zero.mpr hab)
  · exact absurd hvec hva

private lemma linearIndependent_three_eigenvectors (A : Matrix (Fin 3) (Fin 3) ℂ)
    {lam0 lam1 lam2 : ℂ} (h01 : lam0 ≠ lam1) (h02 : lam0 ≠ lam2) (h12 : lam1 ≠ lam2)
    {v0 v1 v2 : Fin 3 → ℂ} (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0)
    (he0 : A *ᵥ v0 = lam0 • v0) (he1 : A *ᵥ v1 = lam1 • v1) (he2 : A *ᵥ v2 = lam2 • v2) :
    LinearIndependent ℂ ![v0, v1, v2] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hc
  have hc0 : c 0 = 0 := eig_elim_coef A h01 h02 hv0 he0 he1 he2 hc
  have hc1 : c 1 = 0 := eig_elim_coef A h01.symm h12 hv1 he1 he0 he2 (by rw [← hc]; abel)
  have hc2 : c 2 = 0 := by
    rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at hc
    exact hc.resolve_right hv2
  intro i; fin_cases i <;> assumption

private lemma exists_critical_eigendata {n : ℕ} [NeZero n] (p : ModelParams)
    (hups : p.upsilon < 0) :
    ∃ (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (X₀ ωStar : Fin 3 → ℂ),
      let conjX₀ : Fin 3 → ℂ := fun i ↦ star (X₀ i)
      (∀ i : Fin n, 0 < k i) ∧ 0 < σ ∧ X₀ ≠ 0 ∧
      ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ X₀ = ((σ : ℂ) * Complex.I) • X₀) ∧
      ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ conjX₀ =
        (-((σ : ℂ) * Complex.I)) • conjX₀) ∧
      ((p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ) *ᵥ ωStar =
        (-(p.modeCoeffA₂ (‖k‖ ^ 2) : ℂ)) • ωStar) ∧
      LinearIndependent ℂ ![X₀, conjX₀, ωStar] := by
  obtain ⟨μStar, hμ_pos, hμ_zero⟩ := p.exists_critical_wavenumber hups
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let k : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ Real.sqrt (μStar / (n : ℝ))
  have hk_norm_sq : ‖k‖ ^ 2 = μStar := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [k, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_pos hμ_pos hn_pos).le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ μStar hn_pos.ne'
  set a₂ := p.modeCoeffA₂ μStar; set a₁ := p.modeCoeffA₁ μStar; set a₀ := p.modeCoeffA₀ μStar
  have ha₂_pos : 0 < a₂ := p.modeCoeffA₂_pos hμ_pos.le
  have ha₁_pos : 0 < a₁ := p.modeCoeffA₁_pos hμ_pos.le
  set σ := Real.sqrt a₁; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr ha₁_pos
  have hchar_fac (z : ℂ) :
      aeval z (p.modeMatrix μStar).charpoly =
        (z - (σ : ℂ) * Complex.I) * (z + (σ : ℂ) * Complex.I) * (z + (a₂ : ℂ)) := by
    rw [p.charpoly_modeMatrix μStar]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    have ha₀_eq : (a₀ : ℂ) = (a₁ : ℂ) * (a₂ : ℂ) := by
      exact_mod_cast (sub_eq_zero.mp (by rw [p.hurwitzPoly_eq μStar, hμ_zero])).symm
    have hσC : ((σ : ℂ)) ^ 2 = (a₁ : ℂ) := by exact_mod_cast (Real.sq_sqrt ha₁_pos.le)
    change z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = _; rw [ha₀_eq, ← hσC]
    have hI : ((σ : ℂ) * Complex.I) ^ 2 = -((σ : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    calc z ^ 3 + (a₂ : ℂ) * z ^ 2 + (σ : ℂ) ^ 2 * z + (σ : ℂ) ^ 2 * (a₂ : ℂ)
        = (z ^ 2 - ((σ : ℂ) * Complex.I) ^ 2) * (z + (a₂ : ℂ)) := by rw [hI]; ring
      _ = (z - (σ : ℂ) * Complex.I) * (z + (σ : ℂ) * Complex.I) * (z + (a₂ : ℂ)) := by ring
  obtain ⟨X₀, hX₀_ne, hX₀_eig⟩ :=
    exists_complex_eigenvector_of_charpoly ((σ : ℂ) * Complex.I) (by rw [hchar_fac]; simp)
  let conjX₀ : Fin 3 → ℂ := fun i ↦ star (X₀ i)
  obtain ⟨hconj_ne, hconj_eig⟩ := conj_eigenvector_of_real_matrix hX₀_ne hX₀_eig
  obtain ⟨ωStar, hω_ne, hω_eig⟩ :=
    exists_complex_eigenvector_of_charpoly (-(a₂ : ℂ)) (by rw [hchar_fac]; simp)
  have hconj_eig' :
      ((p.modeMatrix μStar).map (algebraMap ℝ ℂ)) *ᵥ conjX₀ =
        (-((σ : ℂ) * Complex.I)) • conjX₀ := by
    ext i; have hi := congrFun hconj_eig i; dsimp only [conjX₀]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I] at hi ⊢; linear_combination hi
  have h01 : (σ : ℂ) * Complex.I ≠ -((σ : ℂ) * Complex.I) := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have h02 : (σ : ℂ) * Complex.I ≠ -(a₂ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h12 : -((σ : ℂ) * Complex.I) ≠ -(a₂ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  refine ⟨k, σ, X₀, ωStar, fun _ ↦ Real.sqrt_pos.mpr (div_pos hμ_pos hn_pos),
    hσ_pos, hX₀_ne, hk_norm_sq ▸ hX₀_eig, hk_norm_sq ▸ hconj_eig', hk_norm_sq ▸ hω_eig,
    linearIndependent_three_eigenvectors _ h01 h02 h12 hX₀_ne hconj_ne hω_ne
      hX₀_eig hconj_eig' hω_eig⟩

private lemma monochromaticWaveEvolution_decay_of_basis {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    (k : EuclideanSpace ℝ (Fin n)) (σ decayRate : ℝ) {X₀ conjX₀ ωStar θ₀ : Fin 3 → ℂ}
    {θ₁ θ₂ θ₃ : ℂ} (hθ : θ₀ = θ₁ • X₀ + θ₂ • conjX₀ + θ₃ • ωStar)
    (he0 : A *ᵥ X₀ = ((σ : ℂ) * Complex.I) • X₀)
    (he1 : A *ᵥ conjX₀ = (-((σ : ℂ) * Complex.I)) • conjX₀)
    (he2 : A *ᵥ ωStar = (-(decayRate : ℂ)) • ωStar)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    monochromaticWaveEvolution A k θ₀ x t =
      (θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
      (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) • conjX₀ +
      (θ₃ * Complex.exp (-(decayRate : ℂ) * (t : ℂ) + Complex.I * (⟪k, x⟫_ℝ : ℂ))) • ωStar ∧
    ‖monochromaticWaveEvolution A k θ₀ x t -
        ((θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
         (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) • conjX₀)‖ =
      ‖θ₃ • ωStar‖ * Real.exp (-decayRate * t) := by
  have hmul (a b c : ℂ) : Complex.exp a * (b * Complex.exp c) = b * Complex.exp (a + c) := by
    rw [mul_left_comm, ← Complex.exp_add]
  have hdecomp :
      monochromaticWaveEvolution A k θ₀ x t =
        (θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
        (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) • conjX₀ +
        (θ₃ * Complex.exp (-(decayRate : ℂ) * (t : ℂ) + Complex.I * (⟪k, x⟫_ℝ : ℂ))) • ωStar := by
    rw [monochromaticWaveEvolution, modeAmplitudeEvolution, hθ, map_add, map_add, map_smul,
      map_smul, map_smul, exp_smul_mulVecLin_eigenvector A he0 t,
      exp_smul_mulVecLin_eigenvector A he1 t, exp_smul_mulVecLin_eigenvector A he2 t,
      smul_smul, smul_smul, smul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hmul, hmul, hmul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact congrArg (· • X₀) (congrArg (θ₁ * ·) (congrArg Complex.exp (by ring)))
    · exact congrArg (· • conjX₀) (congrArg (θ₂ * ·) (congrArg Complex.exp (by ring)))
    · exact congrArg (· • ωStar) (congrArg (θ₃ * ·) (congrArg Complex.exp (by ring)))
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp, add_sub_cancel_left, mul_comm (θ₃ : ℂ), ← smul_smul, norm_smul, Complex.norm_exp]
  simp [mul_comm]

/-- **Theorem `ojdfc30-t7ujsbdnfcvb` (Traveling wave trains and exponential attractivity)**:
Assume `Υ < 0` and `n ≥ 1`. Then there exist `k ∈ (0, +∞)^n`, `σ > 0`, and `X₀ ∈ ℂ^3 \ {0}`
such that:
1. For every `ρ > 0`, `E₁ + ρ (Re(X₀ 0 e^{i(k·x + σ t)}), Re(X₀ 1 e^{i(k·x + σ t)}),
   Re(X₀ 2 e^{i(k·x + σ t)}))` solves `IsLinearizedPDESolution`, is `2π`-periodic and nontrivial,
   and lies in the real plane spanned by `Re X₀` and `Im X₀`.
2. With `conjX₀ := fun i ↦ star (X₀ i)` and eigenvector `ω_⋆` for `-a₂(|k|^2) < 0`,
   `{X₀, conjX₀, ω_⋆}` is a `ℂ`-basis of `ℂ^3`, and every monochromatic solution
   `Y(x, t) = θ(t) e^{i k·x}` of `IsComplexLinearizedPDESolution` decomposes as
   `θ(0) = θ₁ X₀ + θ₂ conjX₀ + θ₃ ω_⋆` and converges exponentially fast as `t → +∞` to the
   superposition of pure traveling trains. -/
theorem theorem_traveling_wave_bifurcation {n : ℕ} [NeZero n] (p : ModelParams)
    (hups : p.upsilon < 0) :
    ∃ (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (X₀ ωStar : Fin 3 → ℂ),
      let conjX₀ : Fin 3 → ℂ := fun i ↦ star (X₀ i)
      (∀ i : Fin n, 0 < k i) ∧ 0 < σ ∧ X₀ ≠ 0 ∧
      (∀ ρ : ℝ, 0 < ρ →
        let wv := travelingWaveAnsatz p k σ
          (monoProfile (X₀ 0)) (monoProfile (X₀ 1)) (monoProfile (X₀ 2)) ρ
        IsLinearizedPDESolution p wv.1 wv.2.1 wv.2.2) ∧
      (∀ (j : Fin 3) (y : ℝ), monoProfile (X₀ j) (y + 2 * Real.pi) = monoProfile (X₀ j) y) ∧
      (∃ y : ℝ, ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ≠ 0) ∧
      (∀ y : ℝ, ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ∈
        Submodule.span ℝ ({fun i : Fin 3 ↦ (X₀ i).re, fun i : Fin 3 ↦ (X₀ i).im} :
          Set (Fin 3 → ℝ))) ∧
      LinearIndependent ℂ ![X₀, conjX₀, ωStar] ∧
      let decayRate := p.modeCoeffA₂ (‖k‖ ^ 2); 0 < decayRate ∧
      (∀ θ : ℝ → Fin 3 → ℂ,
        let Y : EuclideanSpace ℝ (Fin n) → ℝ → Fin 3 → ℂ :=
          fun x t ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • θ t
        IsComplexLinearizedPDESolution p Y →
          ∃ θ₁ θ₂ θ₃ : ℂ, θ 0 = θ₁ • X₀ + θ₂ • conjX₀ + θ₃ • ωStar ∧
            ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
              Y x t =
                (θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
                (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) • conjX₀ +
                (θ₃ * Complex.exp (-(decayRate : ℂ) * (t : ℂ) + Complex.I * (⟪k, x⟫_ℝ : ℂ))) •
                  ωStar ∧
              ‖Y x t -
                  ((θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
                   (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) •
                     conjX₀)‖ =
                ‖θ₃ • ωStar‖ * Real.exp (-decayRate * t)) := by
  obtain ⟨k, σ, X₀, ωStar, hk_pos, hσ_pos, hX₀_ne, he0, he1, he2, hlin⟩ :=
    exists_critical_eigendata (n := n) p hups
  let conjX₀ : Fin 3 → ℂ := fun i ↦ star (X₀ i)
  have hspan : Submodule.span ℂ (Set.range ![X₀, conjX₀, ωStar]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun])
  refine ⟨k, σ, X₀, ωStar, hk_pos, hσ_pos, hX₀_ne,
    fun ρ _ ↦ isLinearizedPDESolution_monoTravelingWave p k σ he0 ρ,
    fun j y ↦ monoProfile_periodic (X₀ j) y,
    exists_monoProfile_ne_zero hX₀_ne, monoProfile_mem_span X₀, hlin,
    p.modeCoeffA₂_pos (sq_nonneg ‖k‖), fun θ hY ↦ ?_⟩
  set Aℂ := (p.modeMatrix (‖k‖ ^ 2)).map (algebraMap ℝ ℂ)
  have hθ_eq : ∀ t : ℝ, θ t = modeAmplitudeEvolution Aℂ (θ 0) t :=
    eq_modeAmplitudeEvolution_of_hasDerivAt Aℂ
      ((isComplexLinearizedPDESolution_monochromatic_iff p k θ).mp hY)
  have hmem : θ 0 ∈ Submodule.span ℂ (Set.range ![X₀, conjX₀, ωStar]) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  rw [Finsupp.sum_fintype c (fun i a ↦ a • ![X₀, conjX₀, ωStar] i) (fun _ ↦ zero_smul _ _),
    Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hc
  refine ⟨c 0, c 1, c 2, hc.symm, fun x t ↦ ?_⟩
  dsimp only
  rw [show Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • θ t =
      monochromaticWaveEvolution Aℂ k (θ 0) x t from by rw [monochromaticWaveEvolution, hθ_eq t]]
  exact monochromaticWaveEvolution_decay_of_basis Aℂ k σ (p.modeCoeffA₂ (‖k‖ ^ 2))
    hc.symm he0 he1 he2 x t

/-- Non-vacuity witness on `unstableSampleParams` (`Υ < 0`) for
`theorem_traveling_wave_bifurcation`. -/
theorem exists_traveling_wave_unstableSampleParams {n : ℕ} [NeZero n] :
    unstableSampleParams.upsilon < 0 ∧
      ∃ (k : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (X₀ ωStar : Fin 3 → ℂ),
        let conjX₀ : Fin 3 → ℂ := fun i ↦ star (X₀ i)
        (∀ i : Fin n, 0 < k i) ∧ 0 < σ ∧ X₀ ≠ 0 ∧
        (∀ ρ : ℝ, 0 < ρ →
          let wv := travelingWaveAnsatz unstableSampleParams k σ
            (monoProfile (X₀ 0)) (monoProfile (X₀ 1)) (monoProfile (X₀ 2)) ρ
          IsLinearizedPDESolution unstableSampleParams wv.1 wv.2.1 wv.2.2) ∧
        (∀ (j : Fin 3) (y : ℝ), monoProfile (X₀ j) (y + 2 * Real.pi) = monoProfile (X₀ j) y) ∧
        (∃ y : ℝ, ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ≠ 0) ∧
        (∀ y : ℝ, ![monoProfile (X₀ 0) y, monoProfile (X₀ 1) y, monoProfile (X₀ 2) y] ∈
          Submodule.span ℝ ({fun i : Fin 3 ↦ (X₀ i).re, fun i : Fin 3 ↦ (X₀ i).im} :
            Set (Fin 3 → ℝ))) ∧
        LinearIndependent ℂ ![X₀, conjX₀, ωStar] ∧
        let decayRate := unstableSampleParams.modeCoeffA₂ (‖k‖ ^ 2); 0 < decayRate ∧
        (∀ θ : ℝ → Fin 3 → ℂ,
          let Y : EuclideanSpace ℝ (Fin n) → ℝ → Fin 3 → ℂ :=
            fun x t ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) • θ t
          IsComplexLinearizedPDESolution unstableSampleParams Y →
            ∃ θ₁ θ₂ θ₃ : ℂ, θ 0 = θ₁ • X₀ + θ₂ • conjX₀ + θ₃ • ωStar ∧
              ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
                Y x t =
                  (θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
                  (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) •
                    conjX₀ +
                  (θ₃ * Complex.exp (-(decayRate : ℂ) * (t : ℂ) + Complex.I * (⟪k, x⟫_ℝ : ℂ))) •
                    ωStar ∧
                ‖Y x t -
                    ((θ₁ * Complex.exp (Complex.I * ((σ : ℂ) * (t : ℂ) + (⟪k, x⟫_ℝ : ℂ)))) • X₀ +
                     (θ₂ * Complex.exp (-Complex.I * ((σ : ℂ) * (t : ℂ) - (⟪k, x⟫_ℝ : ℂ)))) •
                       conjX₀)‖ =
                  ‖θ₃ • ωStar‖ * Real.exp (-decayRate * t)) :=
  ⟨ModelParams.upsilon_unstableSampleParams_neg,
    theorem_traveling_wave_bifurcation (n := n) unstableSampleParams
      ModelParams.upsilon_unstableSampleParams_neg⟩

end Papers.arxiv_2509_04766
