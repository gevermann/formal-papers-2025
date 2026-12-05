module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_00672.BurgersProfile
public import Papers.arxiv_2511_00672.SpectralStructure
public import Papers.arxiv_2511_00672.ShockFrameExpansion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Similarity Solution, Transverse Correction, Residual Bounds, and Scale Invariance

Formalization of the universal self-similar shock-formation solution, exact $O(\tau)$ transverse
correction, left-eigenvector residual annihilation, $O(1)$ nonlinear PDE residual bound, spatial
derivative blowup at the shock center, and exact scaling invariance of Eshima, Deike, and Stone
(`arXiv:2511.00672`, Section 3 and Section 4.3).

## Main declarations

* `similaritySolution`, `similaritySolution_apply`, `similaritySolution_eq_expansionAnsatz`,
  `similaritySolution_eq_shockCentered_expansion`.
* `firstOrderCorrectionPreimage`, `firstOrderCorrectionShockFrame`, `firstOrderCorrection`,
  `firstOrderCorrectionShockFrame_apply`, `firstOrderCorrection_apply`,
  `substitutedExpansion_exact_with_correction`.
* `similaritySolution_leftEigVec_residual_affine_eq_zero`,
  `similaritySolution_corrected_pde_residual_bound`, `similaritySolution_spatial_deriv_blowup`.
* `similarityConstant_smul_right`, `cubicProfile_scale`, `similaritySolution_scale_invariant`.

## Source correspondence

* `main.tex`, Section 3 (`subsec:main`, `eq:sol_intro`).
* `main.tex`, Section 4.3 (`subsec:matching`, `eq:soln`, `eq:c`,
  line 256).

## Formalization Notes

None in the declarations formalized here.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2511_00672

private lemma hasDerivAt_comp₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {f' : (ℝ × ℝ) →L[ℝ] E} {dx dy a : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hf : HasFDerivAt f f'
      (γ₁ a, γ₂ a)) (h1 : HasDerivAt γ₁ dx a) (h2 : HasDerivAt γ₂ dy a) :
    HasDerivAt (fun t ↦ f (γ₁ t, γ₂ t)) (f' (dx, dy)) a := hf.comp_hasDerivAt a (h1.prodMk h2)

section MainSimilarityAndCorrection

/-- Universal self-similar shock-formation solution for first-order strictly hyperbolic systems. -/
def similaritySolution {N : ℕ} (fStar e : Fin N → ℝ) (lam c K xStar tStar x t : ℝ) : Fin N → ℝ :=
  fStar + ((tStar - t) ^ (1 / 2 : ℝ) * cubicProfile K
    ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ)))) • e

/-- Evaluation formula for `similaritySolution`. -/
@[simp, grind =] theorem similaritySolution_apply {N : ℕ} (fStar e : Fin N → ℝ)
    (lam c K xStar tStar x t : ℝ) : similaritySolution fStar e lam c K xStar tStar x t = fStar +
      ((tStar - t) ^ (1 / 2 : ℝ) * cubicProfile K
        ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ)))) • e := rfl

/-- Linking `similaritySolution` to `fStar + expansionAnsatz (scaledBurgersG 0 c K) 0 0 e (3/2)`. -/
theorem similaritySolution_eq_expansionAnsatz {N : ℕ} (fStar e : Fin N → ℝ)
    (lam c K xStar tStar x t : ℝ) (ht : t ≤ tStar) :
    similaritySolution fStar e lam c K xStar tStar x t = fStar + expansionAnsatz
      (scaledBurgersG 0 c K) 0 0 e (3 / 2) (x - xStar - lam * (tStar - t)) (tStar - t) := by
  rw [similaritySolution_apply, expansionAnsatz_apply, scaledBurgersG_apply]
  simp only [Pi.zero_apply, smul_zero, add_zero, mul_zero]; congr 3
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (sub_nonneg.mpr ht)]; ring_nf

/-- Linking `similaritySolution` back via `shockFrameChange` and `shockCenteredFun`. -/
theorem similaritySolution_eq_shockCentered_expansion {N : ℕ} (fStar e : Fin N → ℝ)
    (lam c K xStar tStar xbar τ : ℝ) (hτ : 0 ≤ τ) : shockFrameChange lam (shockCenteredFun
      (fun p ↦ similaritySolution fStar e lam c K xStar tStar p.1 p.2) xStar tStar fStar)
      (xbar, τ) = expansionAnsatz (scaledBurgersG 0 c K) 0 0 e (3 / 2) xbar τ := by
  simp only [shockFrameChange_apply, shockCenteredFun_apply, similaritySolution_eq_expansionAnsatz
    fStar e lam c K xStar tStar (xStar + (xbar + lam * τ)) (tStar - τ) (by linarith)]
  simp [add_sub_cancel_left]

/-- Spectral-preimage vector `v` solving `(M(f_*) - d i₀ • 1) *ᵥ v = -(c • e + Q(f_*; e, e))`. -/
def firstOrderCorrectionPreimage {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (i₀ : Fin N)
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar e : Fin N → ℝ) : Fin N → ℝ :=
  spectralPreimage u d i₀
    (-(similarityConstant M fStar e (leftEigVec u i₀) • e + quadraticFluxVector M fStar e e))

/-- Canonical $O(\tau)$ shock-frame correction `((1 / 2) * g ^ 2) • v`. -/
def firstOrderCorrectionShockFrame {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (i₀ : Fin N)
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar e : Fin N → ℝ) (K : ℝ) (p : ℝ × ℝ) :
    Fin N → ℝ := ((1 / 2 : ℝ) *
      scaledBurgersG 0 (similarityConstant M fStar e (leftEigVec u i₀)) K p ^ 2) •
    firstOrderCorrectionPreimage u d i₀ M fStar e

/-- Canonical $O(\tau)$ first-order correction to `similaritySolution` in `(x, t)` coordinates. -/
def firstOrderCorrection {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (i₀ : Fin N)
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar e : Fin N → ℝ) (K xStar tStar x t : ℝ) :
    Fin N → ℝ :=
  firstOrderCorrectionShockFrame u d i₀ M fStar e K (x - xStar - d i₀ * (tStar - t), tStar - t)

/-- Evaluation formula for `firstOrderCorrectionShockFrame`. -/
@[simp, grind =] theorem firstOrderCorrectionShockFrame_apply {N : ℕ} (u : GL (Fin N) ℝ)
    (d : Fin N → ℝ) (i₀ : Fin N) (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e : Fin N → ℝ) (K : ℝ) (p : ℝ × ℝ) :
    firstOrderCorrectionShockFrame u d i₀ M fStar e K p = ((1 / 2 : ℝ) *
      scaledBurgersG 0 (similarityConstant M fStar e (leftEigVec u i₀)) K p ^ 2) •
        firstOrderCorrectionPreimage u d i₀ M fStar e := rfl

/-- Evaluation formula for `firstOrderCorrection`. -/
@[simp, grind =] theorem firstOrderCorrection_apply {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ)
    (i₀ : Fin N) (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar e : Fin N → ℝ)
    (K xStar tStar x t : ℝ) : firstOrderCorrection u d i₀ M fStar e K xStar tStar x t =
      firstOrderCorrectionShockFrame u d i₀ M fStar e K
        (x - xStar - d i₀ * (tStar - t), tStar - t) := rfl

private lemma leftEigVec_dotProduct_correction_rhs {N : ℕ}
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (fStar e eL : Fin N → ℝ) (heL : eL ⬝ᵥ e ≠ 0) :
    eL ⬝ᵥ (-(similarityConstant M fStar e eL • e + quadraticFluxVector M fStar e e)) = 0 := by
  rw [dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
    show similarityConstant M fStar e eL * (eL ⬝ᵥ e) = -(∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      matDerivEntry M fStar i j k * eL i * e j * e k) by
      rw [similarityConstant_def]; exact div_mul_cancel₀ _ heL,
    show eL ⬝ᵥ quadraticFluxVector M fStar e e = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      matDerivEntry M fStar i j k * eL i * e j * e k by
      simp only [dotProduct, quadraticFluxVector_apply, Finset.mul_sum]; exact Finset.sum_congr
        rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma mulVec_sub_smul_firstOrderCorrectionPreimage {N : ℕ} {u : GL (Fin N) ℝ}
    {d : Fin N → ℝ} {i₀ : Fin N} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar e : Fin N → ℝ} (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * M fStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d) (hd : Function.Injective d)
    (heL : leftEigVec u i₀ ⬝ᵥ e ≠ 0) :
    (M fStar - d i₀ • 1) *ᵥ firstOrderCorrectionPreimage u d i₀ M fStar e =
      -(similarityConstant M fStar e (leftEigVec u i₀) • e + quadraticFluxVector M fStar e e) :=
  mulVec_sub_smul_spectralPreimage hu hd
    (leftEigVec_dotProduct_correction_rhs M fStar e (leftEigVec u i₀) heL)

private lemma leftEigVec_dotProduct_eigenvector_ne_zero {N : ℕ} {u : GL (Fin N) ℝ}
    {d : Fin N → ℝ} {i₀ : Fin N} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar e : Fin N → ℝ} (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * M fStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d) (hd : Function.Injective d)
    (he0 : e ≠ 0) (he : M fStar *ᵥ e = d i₀ • e) : leftEigVec u i₀ ⬝ᵥ e ≠ 0 := by
  obtain ⟨j₀, hj₀, α, hα, rfl⟩ :=
    exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic hu hd he0 he
  obtain rfl : j₀ = i₀ := hd hj₀
  rw [dotProduct_smul, leftEigVec_dotProduct_rightEigVec,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]; exact hα

/-- With `firstOrderCorrectionShockFrame`, `(scaledBurgersG 0 c K, q = 0, h_corr)` solves
`IsSubstitutedExpansion` identically (`= 0`) on `{p | 0 < p.2}`. -/
theorem substitutedExpansion_exact_with_correction {N : ℕ} {u : GL (Fin N) ℝ} {d : Fin N → ℝ}
    {i₀ : Fin N} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar e : Fin N → ℝ} {K : ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * M fStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (he0 : e ≠ 0) (he : M fStar *ᵥ e = d i₀ • e)
    (hK : 0 < K) (hc : similarityConstant M fStar e (leftEigVec u i₀) ≠ 0) :
    IsSubstitutedExpansion M fStar (d i₀) e 0 (3 / 2) {p : ℝ × ℝ | 0 < p.2}
      (scaledBurgersG 0 (similarityConstant M fStar e (leftEigVec u i₀)) K)
      (firstOrderCorrectionShockFrame u d i₀ M fStar e K) := by
  let c := similarityConstant M fStar e (leftEigVec u i₀); let g := scaledBurgersG 0 c K
  let v := firstOrderCorrectionPreimage u d i₀ M fStar e
  have hv := mulVec_sub_smul_firstOrderCorrectionPreimage hu hd
    (leftEigVec_dotProduct_eigenvector_ne_zero hu hd he0 he); intro p hp
  obtain ⟨hgx, hgt, hb_eq⟩ := scaledBurgersG_solves_beforeScalingBurgers (c₁ := 0) hK hc p hp
  have hhx : HasDerivAt (fun y ↦ firstOrderCorrectionShockFrame u d i₀ M fStar e K (y, p.2))
      ((g p * deriv (fun y ↦ g (y, p.2)) p.1) • v) p.1 :=
    (show (fun y ↦ firstOrderCorrectionShockFrame u d i₀ M fStar e K (y, p.2)) = fun y ↦
      ((1 / 2 : ℝ) * g (y, p.2) ^ 2) • v from rfl) ▸
      (((hgx.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).smul_const v
  refine ⟨hgx, by simpa only [smul_zero, add_zero] using hgt.smul_const e, hhx.differentiableAt, ?_⟩
  have hdt : HasDerivAt (fun s ↦ g (p.1, s) • e + s ^ ((3 / 2 : ℝ) - 1) • (0 : Fin N → ℝ))
      (deriv (fun s ↦ g (p.1, s)) p.2 • e) p.2 := by
    simpa only [smul_zero, add_zero] using hgt.hasDerivAt.smul_const e
  rw [hdt.deriv, hhx.deriv, show deriv (fun s ↦ g (p.1, s)) p.2 = c * g p *
    deriv (fun y ↦ g (y, p.2)) p.1 by linarith [hb_eq], Matrix.mulVec_smul]
  simp only [smul_zero, add_zero]; dsimp [v, c, g] at hv ⊢
  rw [hv, quadraticFluxVector_smul_left, quadraticFluxVector_smul_right]; ext i; simp; ring

private lemma scaledBurgers_xt_derivs {c K lam xStar tStar x t : ℝ} (hK : 0 < K) (hc : c ≠ 0)
    (ht : t < tStar) : let τ := tStar - t; let xbar := x - xStar - lam * τ
    let ξ := xbar / (c * τ ^ (3 / 2 : ℝ)); let gx := c⁻¹ * τ ^ (-1 : ℝ) * deriv (cubicProfile K) ξ
    HasDerivAt (fun y ↦ scaledBurgersG 0 c K (y - xStar - lam * τ, τ)) gx x ∧
      HasDerivAt (fun s ↦ scaledBurgersG 0 c K (x - xStar - lam * (tStar - s), tStar - s))
        (lam * gx - c * scaledBurgersG 0 c K (xbar, τ) * gx) t ∧
      scaledBurgersG 0 c K (xbar, τ) = τ ^ (1 / 2 : ℝ) * cubicProfile K ξ := by
  intro τ xbar ξ gx; have hτ : 0 < τ := sub_pos.mpr ht
  have hf := (((contDiffOn_scaledBurgersG (c₁ := 0) (c₂ := c) hK).contDiffAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (xbar, τ) ∈ {p : ℝ × ℝ | 0 < p.2} from hτ))).differentiableAt (by simp)).hasFDerivAt
  have hgx_has := hasDerivAt_comp₂ hf (hasDerivAt_id' xbar) (hasDerivAt_const xbar τ)
  have hgτ_has := hasDerivAt_comp₂ hf (hasDerivAt_const τ xbar) (hasDerivAt_id' τ)
  have hξ_eq : c⁻¹ * xbar * τ ^ (-3 / 2 : ℝ) = ξ := by
    dsimp [ξ]; rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hτ.le]; ring_nf
  have hgx_val : fderiv ℝ (scaledBurgersG 0 c K) (xbar, τ) (1, 0) = gx := by
    have hcd := ((contDiff_cubicProfile hK).differentiable (by simp)).differentiableAt (x := ξ)
    have harg : HasDerivAt (fun y : ℝ ↦ c⁻¹ * y * τ ^ (-3 / 2 : ℝ))
        (c⁻¹ * τ ^ (-3 / 2 : ℝ)) xbar := by
      simpa using ((hasDerivAt_id' xbar).const_mul c⁻¹).mul_const (τ ^ (-3 / 2 : ℝ))
    have hcd' : HasDerivAt (cubicProfile K) (deriv (cubicProfile K) ξ)
        (c⁻¹ * xbar * τ ^ (-3 / 2 : ℝ)) := by rw [hξ_eq]; exact hcd.hasDerivAt
    have hd_slice : HasDerivAt (fun y ↦ scaledBurgersG 0 c K (y, τ))
        (τ ^ (1 / 2 : ℝ) * (deriv (cubicProfile K) ξ * (c⁻¹ * τ ^ (-3 / 2 : ℝ)))) xbar :=
      (show (fun y ↦ scaledBurgersG 0 c K (y, τ)) = fun y ↦ τ ^ (1 / 2 : ℝ) *
        cubicProfile K (c⁻¹ * y * τ ^ (-3 / 2 : ℝ)) from funext fun y ↦ by simp) ▸
        (hcd'.comp xbar harg).const_mul (τ ^ (1 / 2 : ℝ))
    rw [← hgx_has.deriv, hd_slice.deriv]; dsimp [gx]
    rw [← show τ ^ (1 / 2 : ℝ) * τ ^ (-3 / 2 : ℝ) = τ ^ (-1 : ℝ) by
      rw [← Real.rpow_add hτ]; norm_num]; ring
  have hgτ_val : fderiv ℝ (scaledBurgersG 0 c K) (xbar, τ) (0, 1) =
      c * scaledBurgersG 0 c K (xbar, τ) * gx := by
    rw [← hgτ_has.deriv, ← hgx_val, ← hgx_has.deriv]
    linarith [(scaledBurgersG_solves_beforeScalingBurgers (c₁ := 0) hK hc (xbar, τ) hτ).2.2]
  have ht_s := ((hasDerivAt_const t tStar).fun_sub (hasDerivAt_id' t)).congr_deriv
    (by norm_num : (0 : ℝ) - 1 = -1)
  have h1 := ((hasDerivAt_const t (x - xStar)).fun_sub (ht_s.const_mul lam)).congr_deriv (by ring)
  have hlin : fderiv ℝ (scaledBurgersG 0 c K) (xbar, τ) (lam, -1) =
      lam * gx - c * scaledBurgersG 0 c K (xbar, τ) * gx := by
    rw [show ((lam : ℝ), (-1 : ℝ)) = lam • ((1 : ℝ), 0) + (-1 : ℝ) • (0, (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hgx_val, hgτ_val]; ring
  have hgx_xt := hasDerivAt_comp₂ hf (((hasDerivAt_id' x).sub_const xStar).sub_const (lam * τ))
    (hasDerivAt_const x τ)
  refine ⟨by simpa [hgx_val] using hgx_xt,
    by simpa [hlin] using hasDerivAt_comp₂ hf h1 ht_s, by simp [scaledBurgersG_apply, hξ_eq]⟩

/-- For an affine matrix family `M`, the left-eigenvector projection of the full nonlinear PDE
residual of `similaritySolution` vanishes identically on `{t < tStar}`. -/
theorem similaritySolution_leftEigVec_residual_affine_eq_zero {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar e eL : Fin N → ℝ}
    {lam K xStar tStar x t : ℝ} (ht : t < tStar) (hK : 0 < K) (he : M fStar *ᵥ e = lam • e)
    (heL_dot : eL ⬝ᵥ e ≠ 0) (hc : similarityConstant M fStar e eL ≠ 0)
    (hM_aff : ∀ v w : Fin N → ℝ, (M (fStar + v) - M fStar) *ᵥ w = quadraticFluxVector M fStar v w) :
    let c := similarityConstant M fStar e eL
    let f_sim : ℝ × ℝ → Fin N → ℝ := fun p ↦ similaritySolution fStar e lam c K xStar tStar p.1 p.2
    eL ⬝ᵥ (deriv (fun s ↦ f_sim (x, s)) t - M (f_sim (x, t)) *ᵥ deriv (fun y ↦ f_sim (y, t)) x) =
      0 := by
  intro c f_sim; let τ := tStar - t; let xbar := x - xStar - lam * τ
  let gx := c⁻¹ * τ ^ (-1 : ℝ) * deriv (cubicProfile K) (xbar / (c * τ ^ (3 / 2 : ℝ)))
  obtain ⟨hgx, hgt, _⟩ := scaledBurgers_xt_derivs (lam := lam) (xStar := xStar) (x := x) hK hc ht
  have hf_eq : ∀ q : ℝ × ℝ, q.2 < tStar → f_sim q =
      fStar + scaledBurgersG 0 c K (q.1 - xStar - lam * (tStar - q.2), tStar - q.2) • e :=
    fun q hq ↦ by simpa [f_sim, expansionAnsatz_apply] using
      similaritySolution_eq_expansionAnsatz fStar e lam c K xStar tStar q.1 q.2 hq.le
  have hfx := (show (fun y ↦ f_sim (y, t)) = fun y ↦ fStar + scaledBurgersG 0 c K
    (y - xStar - lam * τ, τ) • e from funext fun y ↦ hf_eq (y, t) ht) ▸
      (hgx.smul_const e).const_add _
  have hft := HasDerivAt.congr_of_eventuallyEq ((hgt.smul_const e).const_add fStar)
    (Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s hs ↦ hf_eq (x, s) hs)
  rw [hft.deriv, hfx.deriv, hf_eq (x, t) ht]; let g0 := scaledBurgersG 0 c K (xbar, τ)
  rw [show M (fStar + g0 • e) *ᵥ (gx • e) = (lam * gx) • e +
      (g0 * gx) • quadraticFluxVector M fStar e e by
    rw [show M (fStar + g0 • e) *ᵥ (gx • e) = M fStar *ᵥ (gx • e) + (M (fStar + g0 • e) - M fStar)
      *ᵥ (gx • e) by rw [Matrix.sub_mulVec]; abel, Matrix.mulVec_smul, he, smul_smul,
      hM_aff (g0 • e) (gx • e), quadraticFluxVector_smul_left, quadraticFluxVector_smul_right,
      smul_smul, mul_comm gx lam], dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hc_rel := leftEigVec_dotProduct_correction_rhs M fStar e eL heL_dot
  rw [dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_eq_zero] at hc_rel
  dsimp only [gx, g0, c, τ, xbar] at *; linear_combination -(g0 * gx) * hc_rel

private lemma abs_cubicProfile_le_abs {K : ℝ} (hK : 0 < K) (ξ : ℝ) : |cubicProfile K ξ| ≤ |ξ| := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · have hneg : cubicProfile K ξ ≤ 0 := by
      by_contra hlt; push Not at hlt; linarith [(cubicProfile_pos_iff hK).mp hlt]
    rw [abs_of_nonpos hneg, abs_of_nonneg hξ]; linarith [mul_nonneg hK.le
      (pow_nonneg (neg_nonneg.mpr hneg) 3), cubicProfile_add_mul_cube hK ξ,
      show (-cubicProfile K ξ) ^ 3 = -(cubicProfile K ξ) ^ 3 by ring]
  · have hpos := (cubicProfile_pos_iff hK).mpr hξ; rw [abs_of_pos hpos, abs_of_neg hξ]
    linarith [mul_nonneg hK.le (pow_nonneg hpos.le 3), cubicProfile_add_mul_cube hK ξ]

private lemma abs_deriv_cubicProfile_le_one {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    |deriv (cubicProfile K) ξ| ≤ 1 := by
  rw [deriv_cubicProfile hK, abs_neg, abs_inv,
    abs_of_pos (by linarith [show 0 ≤ 3 * K * (cubicProfile K ξ) ^ 2 by positivity])]
  exact inv_le_one_of_one_le₀ (by linarith [show 0 ≤ 3 * K * (cubicProfile K ξ) ^ 2 by positivity])

private lemma f_corr_xt_derivs {N : ℕ} {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {i₀ : Fin N}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar e : Fin N → ℝ}
    {K xStar tStar x t : ℝ} (ht : t < tStar) (hK : 0 < K)
    (hc : similarityConstant M fStar e (leftEigVec u i₀) ≠ 0) :
    let c := similarityConstant M fStar e (leftEigVec u i₀); let τ := tStar - t
    let xbar := x - xStar - d i₀ * τ; let g0 := scaledBurgersG 0 c K (xbar, τ)
    let gx := c⁻¹ * τ ^ (-1 : ℝ) * deriv (cubicProfile K) (xbar / (c * τ ^ (3 / 2 : ℝ)))
    let v := firstOrderCorrectionPreimage u d i₀ M fStar e
    let f_corr : ℝ × ℝ → Fin N → ℝ := fun p ↦ similaritySolution fStar e (d i₀) c K xStar tStar
      p.1 p.2 + firstOrderCorrection u d i₀ M fStar e K xStar tStar p.1 p.2
    HasDerivAt (fun y ↦ f_corr (y, t)) (gx • e + (g0 * gx) • v) x ∧
      HasDerivAt (fun s ↦ f_corr (x, s))
        ((d i₀ * gx - c * g0 * gx) • e + (g0 * (d i₀ * gx - c * g0 * gx)) • v) t ∧
      f_corr (x, t) = fStar + (g0 • e + ((1 / 2 : ℝ) * g0 ^ 2) • v) := by
  intro c τ xbar g0 gx v f_corr
  obtain ⟨hgx, hgt, _⟩ := scaledBurgers_xt_derivs (lam := d i₀) (xStar := xStar) (x := x) hK hc ht
  have hf_eq : ∀ q : ℝ × ℝ, q.2 < tStar → f_corr q = fStar +
      (scaledBurgersG 0 c K (q.1 - xStar - d i₀ * (tStar - q.2), tStar - q.2) • e + ((1 / 2 : ℝ) *
        scaledBurgersG 0 c K (q.1 - xStar - d i₀ * (tStar - q.2), tStar - q.2) ^ 2) • v) :=
    fun q hq ↦ by
      dsimp only [f_corr]; rw [similaritySolution_eq_expansionAnsatz fStar e (d i₀) c K xStar tStar
        q.1 q.2 hq.le, expansionAnsatz_apply, firstOrderCorrection_apply,
        firstOrderCorrectionShockFrame_apply]; simp only [Pi.zero_apply, smul_zero, add_zero]
      rw [add_assoc]
  have hx_sq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * scaledBurgersG 0 c K
      (y - xStar - d i₀ * τ, τ) ^ 2) (g0 * gx) x :=
    ((hgx.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [g0]; simp; ring)
  have ht_sq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * scaledBurgersG 0 c K (x - xStar - d i₀ *
      (tStar - s), tStar - s) ^ 2) (g0 * (d i₀ * gx - c * g0 * gx)) t :=
    ((hgt.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [g0]; simp; ring)
  refine ⟨(show (fun y ↦ f_corr (y, t)) = fun y ↦ fStar + (scaledBurgersG 0 c K
      (y - xStar - d i₀ * τ, τ) • e + ((1 / 2 : ℝ) * scaledBurgersG 0 c K
        (y - xStar - d i₀ * τ, τ) ^ 2) • v) from funext fun y ↦ hf_eq (y, t) ht) ▸
      ((hgx.smul_const e).add (hx_sq.smul_const v)).const_add fStar,
    HasDerivAt.congr_of_eventuallyEq
      (((hgt.smul_const e).add (ht_sq.smul_const v)).const_add fStar)
      (Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s hs ↦ hf_eq (x, s) hs), hf_eq (x, t) ht⟩

private lemma corrected_residual_algebra {N : ℕ} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {fStar e v : Fin N → ℝ} {lam c g0 gx : ℝ} (he : M fStar *ᵥ e = lam • e)
    (hv_eq : (M fStar - lam • 1) *ᵥ v = -(c • e + quadraticFluxVector M fStar e e)) :
    let w := g0 • e + ((1 / 2 : ℝ) * g0 ^ 2) • v; let dx := gx • e + (g0 * gx) • v
    let rem := (M (fStar + w) - M fStar) *ᵥ dx - quadraticFluxVector M fStar w dx
    ((lam * gx - c * g0 * gx) • e + (g0 * (lam * gx - c * g0 * gx)) • v) - M (fStar + w) *ᵥ dx =
      -((c * g0 ^ 2 * gx) • v + (g0 ^ 2 * gx) • quadraticFluxVector M fStar e v +
        ((1 / 2 : ℝ) * g0 ^ 2 * gx) • quadraticFluxVector M fStar v e +
        ((1 / 2 : ℝ) * g0 ^ 3 * gx) • quadraticFluxVector M fStar v v + rem) := by
  intro w dx rem
  rw [show M (fStar + w) *ᵥ dx = M fStar *ᵥ dx + quadraticFluxVector M fStar w dx + rem by
      dsimp [rem]; rw [Matrix.sub_mulVec]; abel,
    show M fStar *ᵥ dx = (lam * gx) • e + (g0 * gx) • (M fStar *ᵥ v) by
      dsimp [dx]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he, smul_smul,
        mul_comm gx],
    show M fStar *ᵥ v = lam • v - (c • e + quadraticFluxVector M fStar e e) by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_eq
      exact (sub_eq_iff_eq_add'.mp hv_eq).trans (by abel),
    show quadraticFluxVector M fStar w dx = (g0 * gx) • quadraticFluxVector M fStar e e +
        (g0 ^ 2 * gx) • quadraticFluxVector M fStar e v + ((1 / 2 : ℝ) * g0 ^ 2 * gx) •
        quadraticFluxVector M fStar v e + ((1 / 2 : ℝ) * g0 ^ 3 * gx) •
        quadraticFluxVector M fStar v v by
      dsimp [w, dx]; rw [quadraticFluxVector_add_left, quadraticFluxVector_add_right,
        quadraticFluxVector_add_right, quadraticFluxVector_smul_left,
        quadraticFluxVector_smul_right, quadraticFluxVector_smul_left,
        quadraticFluxVector_smul_right, quadraticFluxVector_smul_left,
        quadraticFluxVector_smul_right, quadraticFluxVector_smul_left,
        quadraticFluxVector_smul_right]; ext i; simp; ring]
  ext i; simp; ring

/-- Uniform $O(1)$ nonlinear PDE residual bound on compact similarity bands `|ξ| ≤ R` for the
$O(\tau)$-corrected similarity solution `f_corr = f_sim + h_corr`. -/
theorem similaritySolution_corrected_pde_residual_bound {N : ℕ} {u : GL (Fin N) ℝ} {d : Fin N → ℝ}
    {i₀ : Fin N} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar e : Fin N → ℝ}
    {K xStar tStar R : ℝ} (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * M fStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (he0 : e ≠ 0) (he : M fStar *ᵥ e = d i₀ • e)
    (hK : 0 < K) (hc : similarityConstant M fStar e (leftEigVec u i₀) ≠ 0)
    (hM : ∀ i j : Fin N, ContDiffAt ℝ 2 (fun v ↦ M v i j) fStar) :
    let c := similarityConstant M fStar e (leftEigVec u i₀)
    let f_corr : ℝ × ℝ → Fin N → ℝ := fun p ↦
      similaritySolution fStar e (d i₀) c K xStar tStar p.1 p.2 +
        firstOrderCorrection u d i₀ M fStar e K xStar tStar p.1 p.2
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 ≤ C ∧ ∀ x t : ℝ, 0 < tStar - t → tStar - t ≤ τ₀ →
      |x - xStar - d i₀ * (tStar - t)| ≤ R * |c| * (tStar - t) ^ (3 / 2 : ℝ) →
      ‖deriv (fun s ↦ f_corr (x, s)) t - M (f_corr (x, t)) *ᵥ deriv (fun y ↦ f_corr (y, t)) x‖ ≤
        C := by
  intro c f_corr
  obtain ⟨r, C_M, hr_pos, hC_M, hTaylor⟩ := exists_quadratic_taylor_remainder_bound hM
  let v := firstOrderCorrectionPreimage u d i₀ M fStar e
  have hv_eq := mulVec_sub_smul_firstOrderCorrectionPreimage hu hd
    (leftEigVec_dotProduct_eigenvector_ne_zero hu hd he0 he)
  let R' := max R 0; let C_w := R' * ‖e‖ + (1 / 2 : ℝ) * R' ^ 2 * ‖v‖
  let C_dx := |c|⁻¹ * ‖e‖ + R' * |c|⁻¹ * ‖v‖; let τ₀ := min 1 ((r / (C_w + 1)) ^ 2)
  let C := (R' ^ 2 * |c|⁻¹) * (|c| * ‖v‖ + ‖quadraticFluxVector M fStar e v‖ +
      (1 / 2 : ℝ) * ‖quadraticFluxVector M fStar v e‖) +
    (R' ^ 3 * |c|⁻¹) * ((1 / 2 : ℝ) * ‖quadraticFluxVector M fStar v v‖) + C_M * C_w ^ 2 * C_dx
  refine ⟨τ₀, C, lt_min zero_lt_one (sq_pos_of_pos (div_pos hr_pos (by positivity))),
    by positivity, fun x t hτ ht_le hband ↦ ?_⟩
  have hR'_eq : R' = R := max_eq_left (nonneg_of_mul_nonneg_left
    (by rw [← mul_assoc]; exact (abs_nonneg _).trans hband)
    (mul_pos (abs_pos.mpr hc) (Real.rpow_pos_of_pos hτ _)))
  let τ := tStar - t; let xbar := x - xStar - d i₀ * τ; let ξ := xbar / (c * τ ^ (3 / 2 : ℝ))
  let g0 := scaledBurgersG 0 c K (xbar, τ); let gx := c⁻¹ * τ ^ (-1 : ℝ) * deriv (cubicProfile K) ξ
  have hτ_le1 : τ ≤ 1 := ht_le.trans (min_le_left _ _)
  obtain ⟨_, _, hg0_eq⟩ := scaledBurgers_xt_derivs (lam := d i₀) (xStar := xStar) (x := x)
    hK hc (sub_pos.mp hτ)
  obtain ⟨hfx_deriv, hft_deriv, hf_val⟩ := f_corr_xt_derivs (u := u) (d := d) (i₀ := i₀)
    (M := M) (fStar := fStar) (e := e) (K := K) (xStar := xStar) (x := x) (sub_pos.mp hτ) hK hc
  let w := g0 • e + ((1 / 2 : ℝ) * g0 ^ 2) • v; let dx := gx • e + (g0 * gx) • v
  let rem := (M (fStar + w) - M fStar) *ᵥ dx - quadraticFluxVector M fStar w dx
  have hres_eq : deriv (fun s ↦ f_corr (x, s)) t - M (f_corr (x, t)) *ᵥ
      deriv (fun y ↦ f_corr (y, t)) x = -((c * g0 ^ 2 * gx) • v + (g0 ^ 2 * gx) •
        quadraticFluxVector M fStar e v + ((1 / 2 : ℝ) * g0 ^ 2 * gx) •
        quadraticFluxVector M fStar v e + ((1 / 2 : ℝ) * g0 ^ 3 * gx) •
        quadraticFluxVector M fStar v v + rem) := by
    rw [hft_deriv.deriv, hfx_deriv.deriv, show f_corr (x, t) = fStar + w from hf_val]
    exact corrected_residual_algebra he hv_eq
  have hξ_bd : |ξ| ≤ R := by
    dsimp [ξ]; rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _),
      div_le_iff₀ (mul_pos (abs_pos.mpr hc) (Real.rpow_pos_of_pos hτ (3 / 2 : ℝ)))]
    simpa [mul_assoc] using hband
  have hg0_bd : |g0| ≤ R' * τ ^ (1 / 2 : ℝ) := by
    change |scaledBurgersG 0 c K (xbar, τ)| ≤ R' * τ ^ (1 / 2 : ℝ)
    rw [hg0_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hτ.le _), hR'_eq, mul_comm (τ ^ _)]
    exact mul_le_mul_of_nonneg_right ((abs_cubicProfile_le_abs hK ξ).trans hξ_bd)
      (Real.rpow_nonneg hτ.le _)
  have hgx_bd : |gx| ≤ |c|⁻¹ * τ⁻¹ := by
    dsimp only [gx]; rw [abs_mul, abs_mul, abs_inv, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hτ)]
    simpa using mul_le_mul_of_nonneg_left (abs_deriv_cubicProfile_le_one hK ξ)
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (inv_nonneg.mpr hτ.le))
  have hg0_sq : |g0| ^ 2 ≤ R' ^ 2 * τ := (pow_le_pow_left₀ (abs_nonneg _) hg0_bd 2).trans_eq
    (by dsimp [τ]; rw [mul_pow, ← Real.rpow_natCast ((tStar - t) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hτ.le]; norm_num)
  have hg2gx_bd : |g0 ^ 2 * gx| ≤ R' ^ 2 * |c|⁻¹ := by
    rw [abs_mul, abs_pow]; exact (mul_le_mul hg0_sq hgx_bd (abs_nonneg _) (by positivity)).trans_eq
      (by rw [mul_assoc, mul_left_comm τ, mul_inv_cancel₀ hτ.ne', mul_one])
  have hτ12 := Real.rpow_le_one hτ.le hτ_le1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hg3gx_bd : |g0 ^ 3 * gx| ≤ R' ^ 3 * |c|⁻¹ := by
    rw [show g0 ^ 3 * gx = g0 * (g0 ^ 2 * gx) by ring, abs_mul]
    exact (mul_le_mul (hg0_bd.trans (mul_le_mul_of_nonneg_left hτ12 (le_max_right _ _)))
      hg2gx_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hw_bd : ‖w‖ ≤ C_w * τ ^ (1 / 2 : ℝ) := by
    have hτ_sqrt : τ ≤ τ ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one τ]
      exact Real.rpow_le_rpow_of_exponent_ge hτ hτ_le1 (by norm_num)
    have hstep : |g0| * ‖e‖ + (1 / 2 : ℝ) * |g0| ^ 2 * ‖v‖ ≤
        (R' * τ ^ (1 / 2 : ℝ)) * ‖e‖ + (1 / 2 : ℝ) * (R' ^ 2 * τ ^ (1 / 2 : ℝ)) * ‖v‖ := by
      gcongr; exact hg0_sq.trans (mul_le_mul_of_nonneg_left hτ_sqrt (sq_nonneg R'))
    exact ((norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow])).trans
      (hstep.trans_eq (by dsimp [C_w]; ring))
  have hw_lt_r : ‖w‖ < r :=
    (hw_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_eq_rpow τ ▸ Real.sqrt_le_iff.mpr
      ⟨(div_pos hr_pos (by positivity)).le, ht_le.trans (min_le_right _ _)⟩)
      (by positivity))).trans_lt ((mul_lt_mul_of_pos_right (by linarith)
      (div_pos hr_pos (by positivity))).trans_eq (mul_div_cancel₀ r (by positivity)))
  have hdx_bd : ‖dx‖ ≤ C_dx * τ⁻¹ := by
    have hstep : |gx| * ‖e‖ + |g0| * |gx| * ‖v‖ ≤
        (|c|⁻¹ * τ⁻¹) * ‖e‖ + (R' * 1) * (|c|⁻¹ * τ⁻¹) * ‖v‖ := by
      gcongr; exact hg0_bd.trans (mul_le_mul_of_nonneg_left hτ12 (le_max_right _ _))
    exact ((norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs, abs_mul])).trans
      (hstep.trans_eq (by dsimp [C_dx]; ring))
  have hrem_bd : ‖rem‖ ≤ C_M * C_w ^ 2 * C_dx := by
    have hτsq : (τ ^ (1 / 2 : ℝ)) ^ 2 * τ⁻¹ = 1 := by
      rw [← Real.rpow_natCast (τ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ.le]; norm_num
      exact mul_inv_cancel₀ hτ.ne'
    calc ‖rem‖ ≤ C_M * ‖w‖ ^ 2 * ‖dx‖ := hTaylor w dx hw_lt_r
      _ ≤ C_M * (C_w * τ ^ (1 / 2 : ℝ)) ^ 2 * (C_dx * τ⁻¹) := by gcongr
      _ = C_M * C_w ^ 2 * C_dx * ((τ ^ (1 / 2 : ℝ)) ^ 2 * τ⁻¹) := by ring
      _ = C_M * C_w ^ 2 * C_dx := by rw [hτsq, mul_one]
  rw [hres_eq, norm_neg]
  have hnorm5 : ‖(c * g0 ^ 2 * gx) • v + (g0 ^ 2 * gx) • quadraticFluxVector M fStar e v +
      ((1 / 2 : ℝ) * g0 ^ 2 * gx) • quadraticFluxVector M fStar v e +
      ((1 / 2 : ℝ) * g0 ^ 3 * gx) • quadraticFluxVector M fStar v v + rem‖ ≤
      |c| * |g0 ^ 2 * gx| * ‖v‖ + |g0 ^ 2 * gx| * ‖quadraticFluxVector M fStar e v‖ +
      (1 / 2 : ℝ) * |g0 ^ 2 * gx| * ‖quadraticFluxVector M fStar v e‖ +
      (1 / 2 : ℝ) * |g0 ^ 3 * gx| * ‖quadraticFluxVector M fStar v v‖ + ‖rem‖ :=
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _)
      |>.trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans_eq (by simp only
      [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring)
  calc _ ≤ |c| * (R' ^ 2 * |c|⁻¹) * ‖v‖ + (R' ^ 2 * |c|⁻¹) * ‖quadraticFluxVector M fStar e v‖ +
        (1 / 2 : ℝ) * (R' ^ 2 * |c|⁻¹) * ‖quadraticFluxVector M fStar v e‖ +
        (1 / 2 : ℝ) * (R' ^ 3 * |c|⁻¹) * ‖quadraticFluxVector M fStar v v‖ +
        C_M * C_w ^ 2 * C_dx := hnorm5.trans (by gcongr)
    _ = C := by dsimp [C]; ring

/-- Spatial derivative blowup at `x = xStar + d i₀ * (tStar - t)`:
`‖∂_x f_corr(x, t)‖ = |c|⁻¹ * (tStar - t)⁻¹ * ‖e‖` for `t < tStar`. -/
theorem similaritySolution_spatial_deriv_blowup {N : ℕ} {u : GL (Fin N) ℝ} {d : Fin N → ℝ}
    {i₀ : Fin N} {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar e : Fin N → ℝ}
    {K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K)
    (hc : similarityConstant M fStar e (leftEigVec u i₀) ≠ 0) :
    let c := similarityConstant M fStar e (leftEigVec u i₀)
    let f_corr : ℝ × ℝ → Fin N → ℝ := fun p ↦ similaritySolution fStar e (d i₀) c K xStar tStar
      p.1 p.2 + firstOrderCorrection u d i₀ M fStar e K xStar tStar p.1 p.2
    let x := xStar + d i₀ * (tStar - t)
    ‖deriv (fun y ↦ f_corr (y, t)) x‖ = |c|⁻¹ * (tStar - t)⁻¹ * ‖e‖ := by
  intro c f_corr x; let τ := tStar - t; have hτ : 0 < τ := sub_pos.mpr ht
  obtain ⟨hfx, _, _⟩ := f_corr_xt_derivs (u := u) (d := d) (i₀ := i₀) (M := M) (fStar := fStar)
    (e := e) (K := K) (xStar := xStar) (x := x) ht hK hc
  obtain ⟨_, _, hg0⟩ := scaledBurgers_xt_derivs (c := c) (K := K) (lam := d i₀) (xStar := xStar)
    (x := x) hK hc ht
  have hx0 : (x - xStar - d i₀ * τ) / (c * τ ^ (3 / 2 : ℝ)) = 0 := by dsimp [x, τ]; ring
  rw [hfx.deriv, hg0, hx0, cubicProfile_zero hK, mul_zero, zero_mul, zero_smul, add_zero,
    deriv_cubicProfile hK 0, cubicProfile_zero hK, Real.rpow_neg_one]; dsimp only [c, τ]
  norm_num [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr ht)]

/-- Scaling homogeneity of `similarityConstant`: for `μ ≠ 0`, `e ↦ μ • e` scales `c` by `μ`. -/
theorem similarityConstant_smul_right {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL : Fin N → ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    similarityConstant M fStar (μ • e) eL = μ * similarityConstant M fStar e eL := by
  rw [similarityConstant_def, similarityConstant_def, dotProduct_smul, smul_eq_mul,
    show (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k * eL i * (μ • e) j *
      (μ • e) k) = μ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, matDerivEntry M fStar i j k *
      eL i * e j * e k by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring]
  by_cases he : eL ⬝ᵥ e = 0
  · simp [he]
  · field_simp [hμ, he]

/-- Scaling law for `cubicProfile`: `cubicProfile (μ^2 * K) (μ⁻¹ * ξ) = μ⁻¹ * cubicProfile K ξ`. -/
theorem cubicProfile_scale {K μ : ℝ} (hK : 0 < K) (hμ : μ ≠ 0) (ξ : ℝ) :
    cubicProfile (μ ^ 2 * K) (μ⁻¹ * ξ) = μ⁻¹ * cubicProfile K ξ := by
  rw [cubicProfile_eq_iff (mul_pos (sq_pos_of_ne_zero hμ) hK), show -(μ⁻¹ * cubicProfile K ξ +
    μ ^ 2 * K * (μ⁻¹ * cubicProfile K ξ) ^ 3) = μ⁻¹ * -(cubicProfile K ξ +
      K * (cubicProfile K ξ) ^ 3) by field_simp [hμ], cubicProfile_spec hK ξ]

/-- Exact scaling invariance of `similaritySolution` under
`(e, c, ξ, F, K) ↦ (μ • e, μ * c, μ⁻¹ * ξ, μ⁻¹ * F, μ ^ 2 * K)` for `0 < K` and `μ ≠ 0`. -/
theorem similaritySolution_scale_invariant {N : ℕ} (fStar e : Fin N → ℝ)
    (lam c K xStar tStar x t μ : ℝ) (hK : 0 < K) (hμ : μ ≠ 0) :
    similaritySolution fStar (μ • e) lam (μ * c) (μ ^ 2 * K) xStar tStar x t =
      similaritySolution fStar e lam c K xStar tStar x t := by
  have harg : (x - xStar - lam * (tStar - t)) / (μ * c * (tStar - t) ^ (3 / 2 : ℝ)) =
      μ⁻¹ * ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
  rw [similaritySolution_apply, similaritySolution_apply, harg, cubicProfile_scale hK hμ,
    smul_smul]; congr 2; field_simp [hμ]

end MainSimilarityAndCorrection

end Papers.arxiv_2511_00672

end

end
