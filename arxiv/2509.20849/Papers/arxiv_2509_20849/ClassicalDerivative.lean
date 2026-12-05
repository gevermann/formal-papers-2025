module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2509_20849.BaireLimit
public import Papers.arxiv_2509_20849.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Connections of Lipschitz Derivatives to Classical Derivatives

This module formalizes Section 3 ("Connections of Lipschitz derivatives to classical notion of a
derivative") of Maslyuchenko and Wójcicki, *Classification of Lipschitz derivatives in terms of
semicontinuity and the Baire limit functions* (`arXiv:2509.20849v1`).

We relate the little, big, and local Lipschitz derivatives
(`Papers.arxiv_2509_20849.littleLipschitzDeriv`, `TauCeti.localLipschitzConstant`,
`TauCeti.localLipschitzDeriv`) on real normed spaces to Fréchet, one-dimensional, and Gâteaux
derivatives, including $C^1$ regularity and local Lipschitzness consequences.

## Main declarations

- `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_of_hasFDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_of_hasFDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_fderiv`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_fderiv`: at a Fréchet-differentiable
  point of a map between real normed spaces, both the little and big Lipschitz derivatives equal
  the operator enorm `‖A‖ₑ` of the Fréchet derivative.
- `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_of_hasDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_of_hasDerivAt`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_deriv`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_deriv`,
  `Papers.arxiv_2509_20849.not_littleLipschitzDeriv_eq_abs_apply_const_one`: one-dimensional
  derivative formulas and a counterexample to the misprinted `|f(x)|` formula in the source text.
- `Papers.arxiv_2509_20849.localLipschitzDerivRadius_eq_iSup_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_of_isOpen`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_upperBaire_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_limsup_enorm_of_hasGateauxDerivAt`,
`Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_upperBaire_enorm_of_hasGateauxDerivAt`
  (ball-radius and $\limsup$ / upper Baire limit characterizations of the local Lipschitz derivative
  for Gâteaux-differentiable maps on an open subset of a real normed space).
- `Papers.arxiv_2509_20849.localLipschitzDeriv_lt_top_of_hasGateauxDerivAt_of_isLocallyBoundedOn`,
`Papers.arxiv_2509_20849.locallyLipschitz_domRestrict_of_hasGateauxDerivAt_of_isLocallyBoundedOn`,
`Papers.arxiv_2509_20849.exists_hasGateauxDerivAt_locallyBounded_localLipschitzDeriv_ne_enorm`
  (local Lipschitzness on an open set when the Gâteaux derivative is locally bounded, together with
  a counterexample showing that $\mathbb{L}\mathrm{ip}\, f(x) = \|f'(x)\|$ fails in general).
-
`Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt_norm`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_fderiv_of_contDiffOn`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_enorm_fderiv_of_contDiffOn`,
  `Papers.arxiv_2509_20849.locallyLipschitz_domRestrict_of_contDiffOn` (coincidence of the local
  Lipschitz derivative with the operator enorm of the derivative at continuity points of `‖f' ·‖`
  or `f'` and for $C^1$ maps on open sets).
- `Papers.arxiv_2509_20849.lipschitzDerivs_sq_three`: concrete verification on `x ↦ x ^ 2` at
  `x = 3`.

## Source correspondence

- Paper: `arXiv:2509.20849v1`, Section 3 ("Connections of Lipschitz derivatives to classical
  notion of a derivative", lines 507--592).
- One-dimensional remark (lines 512--513):
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_of_hasDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_of_hasDerivAt`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_deriv`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_deriv`,
  `Papers.arxiv_2509_20849.not_littleLipschitzDeriv_eq_abs_apply_const_one`.
- `\label{thm:local_Lip_Frechet}` (lines 516--522):
  `Papers.arxiv_2509_20849.localLipschitzDerivRadius_eq_iSup_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_upperBaire_enorm_of_hasGateauxDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_limsup_enorm_of_hasGateauxDerivAt`,
`Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_upperBaire_enorm_of_hasGateauxDerivAt`
  and
`Papers.arxiv_2509_20849.localLipschitzDeriv_lt_top_of_hasGateauxDerivAt_of_isLocallyBoundedOn`,
`Papers.arxiv_2509_20849.locallyLipschitz_domRestrict_of_hasGateauxDerivAt_of_isLocallyBoundedOn`,
`Papers.arxiv_2509_20849.exists_hasGateauxDerivAt_locallyBounded_localLipschitzDeriv_ne_enorm`,
`Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt_norm`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_eq_enorm_fderiv_of_contDiffOn`,
  `Papers.arxiv_2509_20849.localLipschitzDeriv_domRestrict_eq_enorm_fderiv_of_contDiffOn`,
  `Papers.arxiv_2509_20849.locallyLipschitz_domRestrict_of_contDiffOn`.
- `\label{thm:big_Lip_Frechet}` (lines 527--591):
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_of_hasFDerivAt`,
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_fderiv`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_of_hasFDerivAt`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_fderiv`.

## Formalization Notes

- In `arXiv:2509.20849v1`, Section 3, line 513 prints $\mathrm{lip}\, f(x) = \mathrm{Lip}\, f(x) =
  |f(x)|$ for a differentiable function $f : \mathbb{R} \to \mathbb{R}$, omitting the prime on
  $|f'(x)|$ (disproved as printed by
  `Papers.arxiv_2509_20849.not_littleLipschitzDeriv_eq_abs_apply_const_one`, and formalized with
  $|f'(x)|$ in `Papers.arxiv_2509_20849.littleLipschitzDeriv_eq_enorm_deriv` and
  `Papers.arxiv_2509_20849.localLipschitzConstant_eq_enorm_deriv`).
- In `arXiv:2509.20849v1`, Section 3, lines 519 and 521 print
  $\limsup_{u \to x} \|f'(x)\|$ and $x \in X$ for a map $f : G \to Y$ on an open set $G \subseteq X$
  where $\limsup_{u \to x} \|f'(u)\|$ and $x \in G$ are intended (disproved as printed by
  `Papers.arxiv_2509_20849.exists_hasGateauxDerivAt_locallyBounded_localLipschitzDeriv_ne_enorm`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_20849

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

/-! ### Fréchet derivatives and little/big Lipschitz derivatives -/

section FrechetDerivative

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma localLipschitzConstant_le_enorm_of_hasFDerivAt
    {f : X → Y} {A : X →L[ℝ] Y} {x₀ : X} (hf : HasFDerivAt f A x₀) :
    localLipschitzConstant f x₀ ≤ ‖A‖ₑ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hbound : ∀ᶠ x in 𝓝 x₀, dist (f x) (f x₀) ≤ (‖A‖ + ε) * dist x x₀ := by
    filter_upwards [hf.isLittleO.bound hε'] with x hx
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖f x - f x₀‖ = ‖A (x - x₀) + (f x - f x₀ - A (x - x₀))‖ := by abel_nf
      _ ≤ ‖A (x - x₀)‖ + ‖f x - f x₀ - A (x - x₀)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖x - x₀‖ + ε * ‖x - x₀‖ := add_le_add (A.le_opNorm _) hx
      _ = (‖A‖ + ε) * ‖x - x₀‖ := by ring
  have hle := localLipschitzConstant_le_of_eventually_dist_le (by positivity) hbound
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg A) hε'.le, ofReal_norm, ENNReal.ofReal_coe_nnreal]

private lemma enorm_le_littleLipschitzDeriv_of_hasFDerivAt
    {f : X → Y} {A : X →L[ℝ] Y} {x₀ : X} (hf : HasFDerivAt f A x₀) :
    ‖A‖ₑ ≤ littleLipschitzDeriv f x₀ := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  lift b to ℝ≥0 using ne_top_of_lt (hb.trans eNorm_lt_top)
  have hb_lt : b < ‖A‖₊ := by simpa [eNorm_eq_nnNorm] using hb
  obtain ⟨e, he_nnnorm, hAe⟩ := A.exists_nnNorm_eq_one_lt_apply_of_lt_opNNNorm hb_lt
  have he_norm : ‖e‖ = 1 := congrArg NNReal.toReal he_nnnorm
  have hAe_real : (b : ℝ) < ‖A e‖ := hAe
  have hAe_pos : 0 < ‖A e‖ := lt_of_le_of_lt b.coe_nonneg hAe_real
  let θ : ℝ := (1 + (b : ℝ) / ‖A e‖) / 2
  have hdiv_lt : (b : ℝ) / ‖A e‖ < 1 := (div_lt_one hAe_pos).2 hAe_real
  have hdiv_nonneg : 0 ≤ (b : ℝ) / ‖A e‖ := div_nonneg b.coe_nonneg hAe_pos.le
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt_one : θ < 1 := by dsimp only [θ]; linarith
  have hb_lt_θAe : (b : ℝ) < θ * ‖A e‖ := by
    have h1 : (b : ℝ) / ‖A e‖ < θ := by dsimp only [θ]; linarith
    exact (div_lt_iff₀ hAe_pos).1 h1
  let ε : ℝ := (θ * ‖A e‖ - (b : ℝ)) / θ
  have hε_pos : 0 < ε := div_pos (sub_pos.2 hb_lt_θAe) hθ_pos
  have hε_eq : θ * ‖A e‖ - ε * θ = (b : ℝ) := by
    dsimp only [ε]
    field_simp [hθ_pos.ne']
    ring
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound hε_pos)
  rw [littleLipschitzDeriv_def]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr_pos, hr_lt⟩
  let u : X := x₀ + (θ * r) • e
  have hθr_pos : 0 < θ * r := mul_pos hθ_pos hr_pos
  have hdist_u : dist u x₀ = θ * r := by
    rw [dist_eq_norm, show u - x₀ = (θ * r) • e by simp [u], norm_smul,
      Real.norm_of_nonneg hθr_pos.le, he_norm, mul_one]
  have hu_ball : u ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, hdist_u]
    exact mul_lt_of_lt_one_left hr_pos hθ_lt_one
  have hu_r₀ : u ∈ Metric.ball x₀ r₀ := Metric.ball_subset_ball hr_lt.le hu_ball
  have hrem := hr₀ hu_r₀
  have hu_sub : u - x₀ = (θ * r) • e := by simp [u]
  have hnorm_ge : r * (b : ℝ) ≤ ‖f u - f x₀‖ := by
    have htri : ‖A (u - x₀)‖ - ‖f u - f x₀ - A (u - x₀)‖ ≤ ‖f u - f x₀‖ := by
      have hsub := norm_sub_norm_le (A (u - x₀)) (A (u - x₀) - (f u - f x₀))
      rw [sub_sub_cancel, norm_sub_rev (A (u - x₀))] at hsub
      exact hsub
    have hAu : ‖A (u - x₀)‖ = θ * r * ‖A e‖ := by
      rw [hu_sub, map_smul, norm_smul, Real.norm_of_nonneg hθr_pos.le]
    have hux : ‖u - x₀‖ = θ * r := by
      rw [← dist_eq_norm, hdist_u]
    calc
      r * (b : ℝ) = r * (θ * ‖A e‖ - ε * θ) := by rw [hε_eq]
      _ = θ * r * ‖A e‖ - ε * (θ * r) := by ring
      _ = ‖A (u - x₀)‖ - ε * ‖u - x₀‖ := by rw [hAu, hux]
      _ ≤ ‖A (u - x₀)‖ - ‖f u - f x₀ - A (u - x₀)‖ := sub_le_sub_left hrem _
      _ ≤ ‖f u - f x₀‖ := htri
  rw [bigLipRadius_def]
  refine le_iSup₂_of_le u hu_ball ?_
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
  refine (ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, mul_comm,
    ← ENNReal.ofReal_mul hr_pos.le]
  exact ENNReal.ofReal_le_ofReal hnorm_ge

/-- At a point `x₀` where `f : X → Y` between real normed spaces has Fréchet derivative
`A : X →L[ℝ] Y`, the little Lipschitz derivative
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x₀` equals the operator enorm `‖A‖ₑ`. -/
theorem littleLipschitzDeriv_eq_enorm_of_hasFDerivAt
    {f : X → Y} {A : X →L[ℝ] Y} {x₀ : X} (hf : HasFDerivAt f A x₀) :
    littleLipschitzDeriv f x₀ = ‖A‖ₑ :=
  le_antisymm
    ((littleLipschitzDeriv_le_localLipschitzConstant f x₀).trans
      (localLipschitzConstant_le_enorm_of_hasFDerivAt hf))
    (enorm_le_littleLipschitzDeriv_of_hasFDerivAt hf)

/-- At a point `x₀` where `f : X → Y` between real normed spaces has Fréchet derivative
`A : X →L[ℝ] Y`, the big Lipschitz derivative `TauCeti.localLipschitzConstant f x₀` equals the
operator enorm `‖A‖ₑ`. -/
theorem localLipschitzConstant_eq_enorm_of_hasFDerivAt
    {f : X → Y} {A : X →L[ℝ] Y} {x₀ : X} (hf : HasFDerivAt f A x₀) :
    localLipschitzConstant f x₀ = ‖A‖ₑ :=
  le_antisymm
    (localLipschitzConstant_le_enorm_of_hasFDerivAt hf)
    ((enorm_le_littleLipschitzDeriv_of_hasFDerivAt hf).trans
      (littleLipschitzDeriv_le_localLipschitzConstant f x₀))

/-- If `f : X → Y` between real normed spaces is Fréchet differentiable at `x₀`, then its big
Lipschitz derivative at `x₀` equals `‖fderiv ℝ f x₀‖ₑ`. -/
theorem localLipschitzConstant_eq_enorm_fderiv
    {f : X → Y} {x₀ : X} (hf : DifferentiableAt ℝ f x₀) :
    localLipschitzConstant f x₀ = ‖fderiv ℝ f x₀‖ₑ :=
  localLipschitzConstant_eq_enorm_of_hasFDerivAt hf.hasFDerivAt

/-- If `f : X → Y` between real normed spaces is Fréchet differentiable at `x₀`, then its little
Lipschitz derivative at `x₀` equals `‖fderiv ℝ f x₀‖ₑ`. -/
theorem littleLipschitzDeriv_eq_enorm_fderiv
    {f : X → Y} {x₀ : X} (hf : DifferentiableAt ℝ f x₀) :
    littleLipschitzDeriv f x₀ = ‖fderiv ℝ f x₀‖ₑ :=
  littleLipschitzDeriv_eq_enorm_of_hasFDerivAt hf.hasFDerivAt

end FrechetDerivative

/-! ### One-dimensional derivatives and constant-map counterexample -/

section OneDimensionalDerivative

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `f : ℝ → Y` into a real normed space has derivative `f'` at `x₀`, then its little Lipschitz
derivative at `x₀` equals `‖f'‖ₑ`. -/
theorem littleLipschitzDeriv_eq_enorm_of_hasDerivAt
    {f : ℝ → Y} {f' : Y} {x₀ : ℝ} (hf : HasDerivAt f f' x₀) :
    littleLipschitzDeriv f x₀ = ‖f'‖ₑ := by
  simpa only [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_toSpanSingleton] using
    littleLipschitzDeriv_eq_enorm_of_hasFDerivAt hf.hasFDerivAt

/-- If `f : ℝ → Y` into a real normed space has derivative `f'` at `x₀`, then its big Lipschitz
derivative at `x₀` equals `‖f'‖ₑ`. -/
theorem localLipschitzConstant_eq_enorm_of_hasDerivAt
    {f : ℝ → Y} {f' : Y} {x₀ : ℝ} (hf : HasDerivAt f f' x₀) :
    localLipschitzConstant f x₀ = ‖f'‖ₑ := by
  simpa only [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_toSpanSingleton] using
    localLipschitzConstant_eq_enorm_of_hasFDerivAt hf.hasFDerivAt

/-- For a real function `f : ℝ → ℝ` differentiable at `x`, its little Lipschitz derivative at `x`
equals `ENNReal.ofReal |deriv f x|`. -/
theorem littleLipschitzDeriv_eq_enorm_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    littleLipschitzDeriv f x = ENNReal.ofReal |deriv f x| := by
  rw [littleLipschitzDeriv_eq_enorm_of_hasDerivAt hf.hasDerivAt, Real.eNorm_eq_ofReal_abs]

/-- For a real function `f : ℝ → ℝ` differentiable at `x`, its big Lipschitz derivative at `x`
equals `ENNReal.ofReal |deriv f x|`. -/
theorem localLipschitzConstant_eq_enorm_deriv
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    localLipschitzConstant f x = ENNReal.ofReal |deriv f x| := by
  rw [localLipschitzConstant_eq_enorm_of_hasDerivAt hf.hasDerivAt, Real.eNorm_eq_ofReal_abs]

/-- Counterexample to the misprinted formula $\mathrm{lip}\, f(x) = |f(x)|$: the constant
differentiable map `f = fun _ : ℝ ↦ (1 : ℝ)` has
`Papers.arxiv_2509_20849.littleLipschitzDeriv f 0 = 0`, whereas `ENNReal.ofReal |f 0| = 1`. -/
theorem not_littleLipschitzDeriv_eq_abs_apply_const_one :
    littleLipschitzDeriv (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠
      ENNReal.ofReal |(fun _ : ℝ ↦ (1 : ℝ)) 0| := by
  rw [littleLipschitzDeriv_const]
  simp

end OneDimensionalDerivative

/-! ### Open-subset restriction and Gâteaux-derivative characterization -/

section OpenRestriction

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- Restricting a map `f : X → Y` to an open subset `G ⊆ X` preserves `TauCeti.localLipschitzDeriv`
at every point of `G`. -/
theorem localLipschitzDeriv_domRestrict_eq_of_isOpen
    {G : Set X} (hG : IsOpen G) (f : X → Y) (x : G) :
    localLipschitzDeriv (G.domRestrict f) x = localLipschitzDeriv f x.1 := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hG x.1 x.2
  rw [localLipschitzDeriv_eq_iInf_localLipschitzDerivRadius,
    localLipschitzDeriv_eq_iInf_localLipschitzDerivRadius]
  refine le_antisymm (le_iInf₂ fun r hr ↦ ?_) (le_iInf₂ fun r hr ↦ ?_)
  · refine (iInf₂_le (min r r₀) (lt_min hr hr₀_pos)).trans ?_
    rw [localLipschitzDerivRadius_def, localLipschitzDerivRadius_def]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hu' : u.1 ∈ Metric.ball x.1 r :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 hu).trans_le (min_le_left _ _))
    have hv' : v.1 ∈ Metric.ball x.1 r :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 hv).trans_le (min_le_left _ _))
    exact le_iSup₂_of_le u.1 hu'
      (le_iSup₂_of_le v.1 hv' (le_iSup_of_le (fun h ↦ huv (Subtype.ext h)) le_rfl))
  · refine (iInf₂_le (min r r₀) (lt_min hr hr₀_pos)).trans ?_
    rw [localLipschitzDerivRadius_def, localLipschitzDerivRadius_def]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hu_G : u ∈ G := hr₀_sub (Metric.ball_subset_ball (min_le_right _ _) hu)
    have hv_G : v ∈ G := hr₀_sub (Metric.ball_subset_ball (min_le_right _ _) hv)
    have hu' : (⟨u, hu_G⟩ : G) ∈ Metric.ball x r :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 hu).trans_le (min_le_left _ _))
    have hv' : (⟨v, hv_G⟩ : G) ∈ Metric.ball x r :=
      Metric.mem_ball.2 ((Metric.mem_ball.1 hv).trans_le (min_le_left _ _))
    have huv' : (⟨u, hu_G⟩ : G) ≠ ⟨v, hv_G⟩ := fun h ↦ huv (congrArg Subtype.val h)
    exact le_iSup₂_of_le ⟨u, hu_G⟩ hu' (le_iSup₂_of_le ⟨v, hv_G⟩ hv' (le_iSup_of_le huv' le_rfl))

end OpenRestriction

section GateauxDerivative

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On an open ball `Metric.ball x r ⊆ G` inside the Gâteaux-differentiability domain of `f`, the
local Lipschitz radius functional `Papers.arxiv_2509_20849.localLipschitzDerivRadius f r x` equals
the supremum of the operator enorms `‖f' u‖ₑ` over `u ∈ Metric.ball x r`. -/
theorem localLipschitzDerivRadius_eq_iSup_enorm_of_hasGateauxDerivAt
    {G : Set X} {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) {x : X} {r : ℝ}
    (hsub : Metric.ball x r ⊆ G) :
    localLipschitzDerivRadius f r x = ⨆ u ∈ Metric.ball x r, ‖f' u‖ₑ := by
  refine le_antisymm ?_ ?_
  · set M : ℝ≥0∞ := ⨆ u ∈ Metric.ball x r, ‖f' u‖ₑ
    by_cases hM : M = ⊤
    · rw [hM]; exact le_top
    rw [localLipschitzDerivRadius_def]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun _ ↦ ?_
    have hseg : segment ℝ u v ⊆ Metric.ball x r := (convex_ball x r).segment_subset hu hv
    have hbound : ∀ z ∈ segment ℝ u v, ‖f' z‖ ≤ M.toReal := fun z hz ↦ by
      have hle : ‖f' z‖ₑ ≤ M := le_iSup₂_of_le z (hseg hz) le_rfl
      rw [← ofReal_norm] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hM).1 hle
    have hmv : ‖f v - f u‖ ≤ M.toReal * ‖v - u‖ :=
      (convex_ball x r).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le hu hv
        (fun z hz ↦ (hf z (hsub (hseg hz))).hasGateauxDerivWithinAt (Metric.ball x r))
        hbound
    refine ENNReal.div_le_of_le_mul ?_
    rw [edist_comm (f u), edist_comm u, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hmv
  · by_cases htop : localLipschitzDerivRadius f r x = ⊤
    · rw [htop]; exact le_top
    let K : ℝ≥0 := (localLipschitzDerivRadius f r x).toNNReal
    have hK_eq : (K : ℝ≥0∞) = localLipschitzDerivRadius f r x := ENNReal.coe_toNNReal htop
    have hlip_rest : LipschitzWith K ((Metric.ball x r).domRestrict f) := by
      rw [← lipschitzConst_le_iff, ← localLipschitzDerivRadius_eq_lipschitzConst_restrict, hK_eq]
    have hlip_on : LipschitzOnWith K f (Metric.ball x r) := fun u hu v hv ↦
      hlip_rest ⟨u, hu⟩ ⟨v, hv⟩
    refine iSup₂_le fun u hu ↦ ?_
    have hop : ‖f' u‖ ≤ K :=
      (hf u (hsub hu)).opNorm_le_of_lipschitzOn (Metric.isOpen_ball.mem_nhds hu) hlip_on
    rw [← hK_eq, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hop

/-- If `f : X → Y` between real normed spaces has Gâteaux derivative `f' u` at every `u` in an open
set `G`, then for every `x ∈ G`, `TauCeti.localLipschitzDeriv f x` equals
`limsup (fun u ↦ ‖f' u‖ₑ) (𝓝 x)`. -/
theorem localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) {x : X} (hx : x ∈ G) :
    localLipschitzDeriv f x = limsup (fun u ↦ ‖f' u‖ₑ) (𝓝 x) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hG x hx
  rw [localLipschitzDeriv_eq_iInf_localLipschitzDerivRadius,
    Metric.nhds_basis_ball.limsup_eq_iInf_iSup]
  refine le_antisymm (le_iInf₂ fun r hr ↦ ?_) (le_iInf₂ fun r hr ↦ ?_)
  · refine (iInf₂_le (min r r₀) (lt_min hr hr₀_pos)).trans ?_
    rw [localLipschitzDerivRadius_eq_iSup_enorm_of_hasGateauxDerivAt hf
      ((Metric.ball_subset_ball (min_le_right _ _)).trans hr₀_sub)]
    exact biSup_mono (Metric.ball_subset_ball (min_le_left _ _))
  · refine (iInf₂_le (min r r₀) (lt_min hr hr₀_pos)).trans ?_
    rw [← localLipschitzDerivRadius_eq_iSup_enorm_of_hasGateauxDerivAt hf
      ((Metric.ball_subset_ball (min_le_right _ _)).trans hr₀_sub),
      localLipschitzDerivRadius_def, localLipschitzDerivRadius_def]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    exact le_iSup₂_of_le u (Metric.ball_subset_ball (min_le_left _ _) hu)
      (le_iSup₂_of_le v (Metric.ball_subset_ball (min_le_left _ _) hv)
        (le_iSup_of_le huv le_rfl))

/-- Upper Baire limit formulation: if `f : X → Y` between real normed spaces has Gâteaux derivative
`f' u` on an open set `G`, then for every `x ∈ G`, `TauCeti.localLipschitzDeriv f x` equals
`Papers.arxiv_2509_20849.upperBaire (fun u ↦ ‖f' u‖ₑ) x`. -/
theorem localLipschitzDeriv_eq_upperBaire_enorm_of_hasGateauxDerivAt
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) {x : X} (hx : x ∈ G) :
    localLipschitzDeriv f x = upperBaire (fun u ↦ ‖f' u‖ₑ) x := by
  rw [localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt hG hf hx,
    upperBaire_eq_limsup_nhds]

/-- Subtype formulation on an open set `G`: if `f : X → Y` has Gâteaux derivative `f' u` for all
`u ∈ G`, then for every `x : G`, `TauCeti.localLipschitzDeriv (G.domRestrict f) x` equals
`limsup (fun u : G ↦ ‖f' u‖ₑ) (𝓝 x)`. -/
theorem localLipschitzDeriv_domRestrict_eq_limsup_enorm_of_hasGateauxDerivAt
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) (x : G) :
    localLipschitzDeriv (G.domRestrict f) x = limsup (fun u : G ↦ ‖f' u‖ₑ) (𝓝 x) := by
  rw [localLipschitzDeriv_domRestrict_eq_of_isOpen hG f x,
    localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt hG hf x.2]
  have hmap : Filter.map (Subtype.val : G → X) (𝓝 x) = 𝓝 x.1 := by
    rw [map_nhds_subtype_val, hG.nhdsWithin_eq x.2]
  rw [← hmap, ← Filter.limsup_comp]
  rfl

/-- Subtype upper Baire limit formulation on an open set `G`: if `f : X → Y` has Gâteaux derivative
`f' u` for all `u ∈ G`, then for every `x : G`, `TauCeti.localLipschitzDeriv (G.domRestrict f) x`
equals `Papers.arxiv_2509_20849.upperBaire (fun u : G ↦ ‖f' u‖ₑ) x`. -/
theorem localLipschitzDeriv_domRestrict_eq_upperBaire_enorm_of_hasGateauxDerivAt
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) (x : G) :
    localLipschitzDeriv (G.domRestrict f) x = upperBaire (fun u : G ↦ ‖f' u‖ₑ) x := by
  rw [localLipschitzDeriv_domRestrict_eq_limsup_enorm_of_hasGateauxDerivAt hG hf x,
    upperBaire_eq_limsup_nhds]

/-- If `f : X → Y` has a locally bounded Gâteaux derivative `f'` on an open set `G`, then
`TauCeti.localLipschitzDeriv f x < ⊤` at every `x ∈ G`. -/
theorem localLipschitzDeriv_lt_top_of_hasGateauxDerivAt_of_isLocallyBoundedOn
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) (hbdd : _root_.IsLocallyBoundedOn f' G)
    {x : X} (hx : x ∈ G) :
    localLipschitzDeriv f x < ⊤ := by
  rw [localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt hG hf hx]
  obtain ⟨U, hU, M, hM⟩ := _root_.isLocallyBoundedOn_iff.1 hbdd x hx
  have hle : limsup (fun u ↦ ‖f' u‖ₑ) (𝓝 x) ≤ ENNReal.ofReal M := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [Filter.inter_mem hU (hG.mem_nhds hx)] with u hu
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM u hu)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- If `f : X → Y` has a locally bounded Gâteaux derivative `f'` on an open set `G`, then the
restriction `G.domRestrict f` is `LocallyLipschitz`. -/
theorem locallyLipschitz_domRestrict_of_hasGateauxDerivAt_of_isLocallyBoundedOn
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) (hbdd : _root_.IsLocallyBoundedOn f' G) :
    LocallyLipschitz (G.domRestrict f) := by
  rw [locallyLipschitz_iff_forall_localLipschitzDeriv_lt_top]
  intro x
  rw [localLipschitzDeriv_domRestrict_eq_of_isOpen hG f x]
  exact localLipschitzDeriv_lt_top_of_hasGateauxDerivAt_of_isLocallyBoundedOn hG hf hbdd x.2

/-- Counterexample to the misprinted formula $\mathbb{L}\mathrm{ip}\, f(x) =
\limsup_{u \to x} \|f'(x)\|$: on `G = Set.univ` in `ℝ`, the differentiable function
`f x = x ^ 2 * Real.sin x⁻¹` has locally bounded derivative `f'` with `f' 0 = 0`, whereas
`1 ≤ TauCeti.localLipschitzDeriv f 0` and therefore
`TauCeti.localLipschitzDeriv f 0 ≠ ‖f' 0‖ₑ`. -/
theorem exists_hasGateauxDerivAt_locallyBounded_localLipschitzDeriv_ne_enorm :
    ∃ (f : ℝ → ℝ) (f' : ℝ → ℝ →L[ℝ] ℝ),
      (∀ u, HasGateauxDerivAt f (f' u) u) ∧
      _root_.IsLocallyBoundedOn f' Set.univ ∧
      f' 0 = 0 ∧
      1 ≤ localLipschitzDeriv f 0 ∧
      localLipschitzDeriv f 0 ≠ ‖f' 0‖ₑ := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sin x⁻¹
  let d : ℝ → ℝ := fun u ↦ if u = 0 then 0 else 2 * u * Real.sin u⁻¹ - Real.cos u⁻¹
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (d u)
  have hf_zero : f 0 = 0 := by simp [f]
  have hd_zero : d 0 = 0 := by simp [d]
  have hf'_zero : f' 0 = 0 := by simp [f', hd_zero]
  have hderiv : ∀ u, HasDerivAt f (d u) u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [hd_zero, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      by_cases ht : t = 0
      · simp [ht]
      · have hslope : t⁻¹ • (f (0 + t) - f 0) = t * Real.sin t⁻¹ := by
          simp only [f, hf_zero, zero_add, sub_zero, smul_eq_mul]
          field_simp [ht]
        rw [hslope, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one t⁻¹)
    · have hdu : d u = 2 * u * Real.sin u⁻¹ - Real.cos u⁻¹ :=
        ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu h0)
      rw [hdu]
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin x⁻¹) (Real.cos u⁻¹ * -(u ^ 2)⁻¹) u :=
        (Real.hasDerivAt_sin u⁻¹).comp u (hasDerivAt_inv hu)
      refine (h1.mul hsin).congr_deriv ?_
      field_simp [hu]
      ring
  have hgateaux : ∀ u, HasGateauxDerivAt f (f' u) u := fun u ↦
    (hderiv u).hasFDerivAt.hasGateauxDerivAt
  have hbdd : _root_.IsLocallyBoundedOn f' Set.univ := by
    rw [_root_.isLocallyBoundedOn_iff]
    intro x _
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, 2 * (|x| + 1) + 1, ?_⟩
    intro u hu
    rw [show ‖f' u‖ = |d u| by simp [f', Real.norm_eq_abs]]
    by_cases hu0 : u = 0
    · simp only [hu0, hd_zero, abs_zero]
      have hx_nonneg : 0 ≤ |x| := abs_nonneg x
      linarith
    · have hu_ball : |u - x| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hu.1
      have hu_abs : |u| ≤ |x| + 1 := by
        have htri : |u| ≤ |x| + |u - x| := by
          have := abs_add_le x (u - x)
          simpa [add_sub_cancel] using this
        linarith
      have hdu : d u = 2 * u * Real.sin u⁻¹ - Real.cos u⁻¹ :=
        ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu0 h0)
      rw [hdu]
      calc
        |2 * u * Real.sin u⁻¹ - Real.cos u⁻¹|
          ≤ |2 * u * Real.sin u⁻¹| + |Real.cos u⁻¹| := abs_sub _ _
        _ = 2 * |u| * |Real.sin u⁻¹| + |Real.cos u⁻¹| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |u| * 1 + 1 :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u⁻¹) (by positivity))
              (Real.abs_cos_le_one u⁻¹)
        _ ≤ 2 * (|x| + 1) + 1 := by linarith
  have hlim : 1 ≤ localLipschitzDeriv f 0 := by
    rw [localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt isOpen_univ
      (fun u _ ↦ hgateaux u) (mem_univ 0)]
    let u : ℕ → ℝ := fun n ↦ (Real.pi * (n + 1 : ℝ))⁻¹
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
      intro n
      have hpos : 0 < Real.pi * (n + 1 : ℝ) := mul_pos Real.pi_pos (by positivity)
      exact inv_ne_zero hpos.ne'
    have hu_enorm : ∀ n : ℕ, ‖f' (u n)‖ₑ = 1 := by
      intro n
      have hinv : (u n)⁻¹ = ((n + 1 : ℕ) : ℝ) * Real.pi := by
        simp only [u, inv_inv, Nat.cast_add, Nat.cast_one]
        ring
      have hdu : d (u n) = 2 * u n * Real.sin (u n)⁻¹ - Real.cos (u n)⁻¹ :=
        ite_eq_right_iff.mpr fun h0 ↦ False.elim (hu_ne n h0)
      have hsin0 : Real.sin (u n)⁻¹ = 0 := by
        rw [hinv]
        exact Real.sin_nat_mul_pi (n + 1)
      have hcos1 : |Real.cos (u n)⁻¹| = 1 := by
        rw [hinv, Real.cos_nat_mul_pi, abs_neg_one_pow]
      have hd_abs : |d (u n)| = 1 := by
        rw [hdu, hsin0, mul_zero, zero_sub, abs_neg, hcos1]
      have hnorm_eq : ‖f' (u n)‖ = |d (u n)| := by simp [f', Real.norm_eq_abs]
      rw [← ofReal_norm, hnorm_eq, hd_abs, ENNReal.ofReal_one]
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      refine Filter.Tendsto.const_mul_atTop Real.pi_pos ?_
      exact Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    refine le_limsup_of_frequently_le (Filter.frequently_iff.2 fun {U} hU ↦ ?_)
    obtain ⟨n, hn⟩ := (hu_tendsto.eventually hU).exists
    exact ⟨u n, hn, (hu_enorm n).ge⟩
  have hne : localLipschitzDeriv f 0 ≠ ‖f' 0‖ₑ := by
    rw [hf'_zero, eNorm_zero]
    exact ne_of_gt (zero_lt_one.trans_le hlim)
  exact ⟨f, f', hgateaux, hbdd, hf'_zero, hlim, hne⟩

/-- If `f : X → Y` has Gâteaux derivative `f' u` on an open set `G` and `u ↦ ‖f' u‖` is continuous
at `x ∈ G`, then `TauCeti.localLipschitzDeriv f x = ‖f' x‖ₑ`. -/
theorem localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt_norm
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) {x : X} (hx : x ∈ G)
    (hcont : ContinuousAt (fun u ↦ ‖f' u‖) x) :
    localLipschitzDeriv f x = ‖f' x‖ₑ := by
  rw [localLipschitzDeriv_eq_limsup_enorm_of_hasGateauxDerivAt hG hf hx]
  have heq : (fun u ↦ ‖f' u‖ₑ) = fun u ↦ ENNReal.ofReal ‖f' u‖ :=
    funext fun u ↦ (ofReal_norm (f' u)).symm
  rw [heq, ← ofReal_norm]
  exact (ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.limsup_eq

/-- If `f : X → Y` has Gâteaux derivative `f' u` on an open set `G` and `f'` is continuous at
`x ∈ G`, then `TauCeti.localLipschitzDeriv f x = ‖f' x‖ₑ`. -/
theorem localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt
    {G : Set X} (hG : IsOpen G) {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ u ∈ G, HasGateauxDerivAt f (f' u) u) {x : X} (hx : x ∈ G)
    (hcont : ContinuousAt f' x) :
    localLipschitzDeriv f x = ‖f' x‖ₑ :=
  localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt_norm hG hf hx hcont.norm

/-- If `f : X → Y` is $C^1$ on an open set `G`, then at every `x ∈ G`,
`TauCeti.localLipschitzDeriv f x = ‖fderiv ℝ f x‖ₑ`. -/
theorem localLipschitzDeriv_eq_enorm_fderiv_of_contDiffOn
    {G : Set X} {f : X → Y} (hf : ContDiffOn ℝ 1 f G) (hG : IsOpen G) {x : X} (hx : x ∈ G) :
    localLipschitzDeriv f x = ‖fderiv ℝ f x‖ₑ := by
  have hgateaux : ∀ u ∈ G, HasGateauxDerivAt f (fderiv ℝ f u) u := fun u hu ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (hG.mem_nhds hu)).hasFDerivAt.hasGateauxDerivAt
  have hcont : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hG le_rfl).continuousAt (hG.mem_nhds hx)
  exact localLipschitzDeriv_eq_enorm_of_hasGateauxDerivAt_of_continuousAt hG hgateaux hx hcont

/-- Subtype $C^1$ formula: if `f : X → Y` is $C^1$ on an open set `G`, then for every `x ∈ G`,
`TauCeti.localLipschitzDeriv (G.domRestrict f) ⟨x, hx⟩ = ‖fderiv ℝ f x‖ₑ`. -/
theorem localLipschitzDeriv_domRestrict_eq_enorm_fderiv_of_contDiffOn
    {G : Set X} {f : X → Y} (hf : ContDiffOn ℝ 1 f G) (hG : IsOpen G) {x : X} (hx : x ∈ G) :
    localLipschitzDeriv (G.domRestrict f) ⟨x, hx⟩ = ‖fderiv ℝ f x‖ₑ := by
  rw [localLipschitzDeriv_domRestrict_eq_of_isOpen hG f ⟨x, hx⟩,
    localLipschitzDeriv_eq_enorm_fderiv_of_contDiffOn hf hG hx]

/-- Every $C^1$ map on an open subset `G` of a real normed space has `LocallyLipschitz` restriction
`G.domRestrict f`. -/
theorem locallyLipschitz_domRestrict_of_contDiffOn
    {G : Set X} {f : X → Y} (hf : ContDiffOn ℝ 1 f G) (hG : IsOpen G) :
    LocallyLipschitz (G.domRestrict f) := by
  rw [locallyLipschitz_iff_forall_localLipschitzDeriv_lt_top]
  intro x
  rw [localLipschitzDeriv_domRestrict_eq_enorm_fderiv_of_contDiffOn hf hG x.2]
  exact eNorm_lt_top

end GateauxDerivative

/-! ### Concrete witness -/

section Witness

/-- Concrete witness on `fun x : ℝ ↦ x ^ 2` at `x = 3`: the local, big, and little Lipschitz
derivatives all equal `6`. -/
theorem lipschitzDerivs_sq_three :
    localLipschitzDeriv (fun x : ℝ ↦ x ^ 2) 3 = 6 ∧
      localLipschitzConstant (fun x : ℝ ↦ x ^ 2) 3 = 6 ∧
      littleLipschitzDeriv (fun x : ℝ ↦ x ^ 2) 3 = 6 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) 6 3 :=
    (hasDerivAt_pow 2 (3 : ℝ)).congr_deriv (by norm_num)
  have hc1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2) univ :=
    (contDiff_id.pow 2).contDiffOn
  have h6 : ‖(6 : ℝ)‖ₑ = 6 := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    norm_num
  have hloc : localLipschitzDeriv (fun x : ℝ ↦ x ^ 2) 3 = 6 := by
    rw [localLipschitzDeriv_eq_enorm_fderiv_of_contDiffOn hc1 isOpen_univ (mem_univ 3),
      hd.hasFDerivAt.fderiv, eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_toSpanSingleton,
      ← eNorm_eq_nnNorm, h6]
  have hbig : localLipschitzConstant (fun x : ℝ ↦ x ^ 2) 3 = 6 := by
    rw [localLipschitzConstant_eq_enorm_of_hasDerivAt hd, h6]
  have hlit : littleLipschitzDeriv (fun x : ℝ ↦ x ^ 2) 3 = 6 := by
    rw [littleLipschitzDeriv_eq_enorm_of_hasDerivAt hd, h6]
  exact ⟨hloc, hbig, hlit⟩

end Witness

end Papers.arxiv_2509_20849
