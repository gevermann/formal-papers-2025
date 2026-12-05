module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Firmly Nonexpansive Denoiser and Reflected Jacobian Characterizations

This module formalizes the reflected denoiser nonexpansiveness and Fréchet derivative
characterizations from Section 3 (`\label{sec:pnpsplitp}`, `PoissPnP.tex`, lines 340–347) of
Alessandro Benfenati, *Plug and Play Splitting Techniques for Poisson Image Restoration*
(`arXiv:2507.19378v2`):

- `isFirmlyNonexpansive_denoiser_iff_nonexpansive_reflected` (line 340): $D$ is firmly
  nonexpansive iff $Q = 2D - \mathrm{Id}$ is nonexpansive (`LipschitzWith 1`).
- `isFirmlyNonexpansive_of_norm_fderiv_reflected_le_one`,
  `norm_fderiv_reflected_le_one_of_isFirmlyNonexpansive`,
  `isFirmlyNonexpansive_iff_norm_fderiv_reflected_le_one` (lines 344–347): equivalence with the
  operator-norm bound $\|\nabla Q(x)\| \le 1$ when $Q$ is everywhere Fréchet differentiable.

## Main declarations

- `isFirmlyNonexpansive_denoiser_iff_nonexpansive_reflected`,
  `isFirmlyNonexpansive_of_norm_fderiv_reflected_le_one`,
  `norm_fderiv_reflected_le_one_of_isFirmlyNonexpansive`,
  `isFirmlyNonexpansive_iff_norm_fderiv_reflected_le_one`.
-/

public section

open Filter Set

namespace Papers.arxiv_2507_19378

/-- **Reflected denoiser nonexpansiveness (`PoissPnP.tex`, line 340)**:
a denoiser $D : E \to E$ on a real inner product space is firmly nonexpansive if and only if
the reflected operator $Q = 2 D - \mathrm{Id}$ is nonexpansive (`LipschitzWith 1`). -/
theorem isFirmlyNonexpansive_denoiser_iff_nonexpansive_reflected
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : E → E) :
    IsFirmlyNonexpansive D ↔ LipschitzWith 1 (fun x ↦ (2 : ℝ) • D x - x) :=
  isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id

/-- **Sufficient Fréchet derivative condition for firm nonexpansiveness (`PoissPnP.tex`,
lines 344–347)**: if the reflected denoiser $Q(x) = 2 D(x) - x$ is everywhere Fréchet
differentiable with $\|\nabla Q(x)\| \le 1$ for all $x$, then $D$ is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_of_norm_fderiv_reflected_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E} {Q' : E → E →L[ℝ] E}
    (hQ : ∀ x : E, HasFDerivAt (fun z ↦ (2 : ℝ) • D z - z) (Q' x) x)
    (hbound : ∀ x : E, ‖Q' x‖ ≤ 1) :
    IsFirmlyNonexpansive D := by
  rw [isFirmlyNonexpansive_denoiser_iff_nonexpansive_reflected]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, dist_eq_norm, dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hQ z).differentiableAt)
    (fun z _ ↦ by rw [(hQ z).fderiv]; exact hbound z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- **Necessary Fréchet derivative bound for firmly nonexpansive denoisers (`PoissPnP.tex`,
lines 344–347)**: if $D$ is firmly nonexpansive and $Q(z) = 2 D(z) - z$ has Fréchet derivative
$Q'$ at $x$, then $\|Q'\| \le 1$. -/
theorem norm_fderiv_reflected_le_one_of_isFirmlyNonexpansive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E} (hD : IsFirmlyNonexpansive D)
    {Q' : E →L[ℝ] E} {x : E}
    (hQ : HasFDerivAt (fun z ↦ (2 : ℝ) • D z - z) Q' x) :
    ‖Q'‖ ≤ 1 := by
  have hlip : LipschitzWith 1 (fun z : E ↦ (2 : ℝ) • D z - z) :=
    (isFirmlyNonexpansive_denoiser_iff_nonexpansive_reflected D).mp hD
  have hnorm := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hlip
  rwa [NNReal.coe_one, hQ.fderiv] at hnorm

/-- **Fréchet derivative characterization of reflected denoiser nonexpansiveness (`PoissPnP.tex`,
lines 344–347)**: when $Q(z) = 2 D(z) - z$ has Fréchet derivative $Q'(x)$ everywhere, $D$ is
firmly nonexpansive if and only if $\|Q'(x)\| \le 1$ for all $x$. -/
theorem isFirmlyNonexpansive_iff_norm_fderiv_reflected_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E → E} {Q' : E → E →L[ℝ] E}
    (hQ : ∀ x : E, HasFDerivAt (fun z ↦ (2 : ℝ) • D z - z) (Q' x) x) :
    IsFirmlyNonexpansive D ↔ ∀ x : E, ‖Q' x‖ ≤ 1 :=
  ⟨fun hD x ↦ norm_fderiv_reflected_le_one_of_isFirmlyNonexpansive hD (hQ x),
   fun hbound ↦ isFirmlyNonexpansive_of_norm_fderiv_reflected_le_one hQ hbound⟩

end Papers.arxiv_2507_19378
