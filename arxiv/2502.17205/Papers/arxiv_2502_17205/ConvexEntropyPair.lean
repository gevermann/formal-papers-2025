module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.EntropyPairs
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex Entropy Pair Verification and First Derivative

Section 4.2 (Theorem 4.4) verification that $(\bar E, \bar Q^*)$ specializes the $C^1$
entropy/entropy-flux family, satisfies `IsEntropyPair`, and has Fréchet derivative
`gradConvexEntropy` on $\mathcal{U}$ (`arXiv:2502.17205v2`, `main.tex:1113–1128`).

## Main results

* `convexEntropy_eq_family`: specialization of `(familyEntropy, familyEntropyFlux)` on
  $\mathcal{U}$.
* `convexEntropy_isEntropyPair`: compatibility (`IsEntropyPair convexEntropy convexEntropyFlux`).
* `hasFDerivAt_convexEntropy`: exact Fréchet derivative of $\bar E$ on $\mathcal{U}$.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

private abbrev proj4 (i : Fin 4) : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private lemma rpow_three_halves_ce {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx zero_le_one
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_five_halves_ce {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num)
    (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Specialization of `(familyEntropy, familyEntropyFlux)` for $\rho(u) = u^{-1}$,
$\psi(u) = -\frac{3}{2}\ln u$, $\mu(\xi) = \xi^{-1}$, $\nu(\tau) = \tau^{-1}$. -/
theorem convexEntropy_eq_family {U : State} (hU : InStateSpace U) :
    convexEntropy U =
      familyEntropy (fun u ↦ u⁻¹) (fun xi ↦ xi⁻¹) (fun tau ↦ tau⁻¹) U ∧
    convexEntropyFlux U = familyEntropyFlux (fun u ↦ -(3 / 2 : ℝ) * Real.log u)
      (fun xi ↦ xi⁻¹) (fun tau ↦ tau⁻¹) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hu : 0 < U 0 * U 1 := mul_pos hf hb; have hs : 0 < U 0 * U 1 + U 2 * U 3 := by positivity
  rw [convexEntropy_def, convexEntropyFlux_def, familyEntropy_def, familyEntropyFlux_def,
    rpow_three_halves_ce hf.le, rpow_three_halves_ce hg.le, rpow_three_halves_ce hu.le,
    rpow_five_halves_ce hf.le, Real.sqrt_mul hf.le, Real.sqrt_mul hg.le,
    Real.log_mul hu.ne' hs.ne']
  refine ⟨?_, ?_⟩ <;>
  · field_simp [hf.ne', hb.ne', hg.ne', hq.ne', hs.ne', (Real.sqrt_pos.mpr hb).ne',
      (Real.sqrt_pos.mpr hq).ne']
    ring_nf; simp only [Real.sq_sqrt hb.le, Real.sq_sqrt hq.le]; ring

/-- **Theorem 4.4 (compatibility)**: $(\bar E, \bar Q^*)$ is an entropy pair on $\mathcal{U}$. -/
theorem convexEntropy_isEntropyPair : IsEntropyPair convexEntropy convexEntropyFlux := by
  have hfam := familyEntropy_isEntropyPair (rho := fun u ↦ u⁻¹)
    (psi := fun u ↦ -(3 / 2 : ℝ) * Real.log u) (mu := fun xi ↦ xi⁻¹) (nu := fun tau ↦ tau⁻¹)
    (fun _ hx ↦ (hasDerivAt_inv hx.ne').differentiableAt)
    (fun x hx ↦ by rw [(hasDerivAt_inv hx.ne').deriv]; convert
      (Real.hasDerivAt_log hx.ne').const_mul (-(3 / 2 : ℝ)) using 1; field_simp [hx.ne'])
    (fun _ hx ↦ (hasDerivAt_inv hx.ne').differentiableAt)
    (fun _ hx ↦ (hasDerivAt_inv hx.ne').differentiableAt)
  rw [isEntropyPair_iff] at hfam ⊢; intro U hU; obtain ⟨dE, dQ, hE, hQ, hc⟩ := hfam U hU
  refine ⟨dE, dQ, hE.congr_of_eventuallyEq ?_, hQ.congr_of_eventuallyEq ?_, hc⟩ <;>
    filter_upwards [isOpen_inStateSpace.mem_nhds hU] with V hV <;>
    first | exact (convexEntropy_eq_family hV).1 | exact (convexEntropy_eq_family hV).2

/-- Fréchet differentiability of $\bar E$ on $\mathcal{U}$ with derivative `gradConvexEntropy`. -/
theorem hasFDerivAt_convexEntropy {U : State} (hU : InStateSpace U) :
    HasFDerivAt convexEntropy (dotCLM (gradConvexEntropy U)) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hc := fun k ↦ (proj4 k).hasFDerivAt (x := U)
  have hdu := (hc 0).mul (hc 1); have hdv := (hc 2).mul (hc 3)
  have hterm := fun (i j : Fin 4) (hi : 0 < U i) (hj : 0 < U j) ↦
    ((hc i).mul ((Real.hasDerivAt_sqrt hi.ne').comp_hasFDerivAt U (hc i))).mul
      ((hasDerivAt_inv (Real.sqrt_pos.mpr hj).ne').comp_hasFDerivAt U
        ((Real.hasDerivAt_sqrt hj.ne').comp_hasFDerivAt U (hc j)))
  refine (((((hasDerivAt_inv (mul_pos hf hb).ne').comp_hasFDerivAt U hdu).add
    (hterm 0 1 hf hb)).add ((hasDerivAt_inv hs).comp_hasFDerivAt U (hdu.add hdv))).add
    (hterm 2 3 hg hq)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_inStateSpace.mem_nhds hU] with V hV
      rcases (inStateSpace_iff _).mp hV with ⟨hVf, _, hVg, _, _⟩
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, ContinuousLinearMap.proj_apply]
      rw [convexEntropy_def, rpow_three_halves_ce hVf.le, rpow_three_halves_ce hVg.le,
        one_div, one_div, div_eq_mul_inv, div_eq_mul_inv]) |>.congr_fderiv ?_
  ext w; simp only [gradConvexEntropy_apply, dotCLM_apply, dotProduct, Fin.sum_univ_four,
    mkState_zero, mkState_one, mkState_two, mkState_three, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hf.ne', hb.ne', hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hb).ne',
    (Real.sqrt_pos.mpr hq).ne']; ring_nf
  simp_rw [Real.sq_sqrt hf.le, Real.sq_sqrt hb.le, Real.sq_sqrt hg.le, Real.sq_sqrt hq.le]; ring

end Papers.arxiv_2502_17205
