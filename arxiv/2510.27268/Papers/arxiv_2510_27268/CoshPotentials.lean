module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.InfinitesimalTUR
public import Papers.arxiv_2510_27268.ReactionNetworkDefs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cosh-Type Dissipation Potentials, Explicit Legendre Duality, and Ray Monotonicity

This module develops the analytic, Legendre-dual, and Riemannian information-geometric theory of
`cosh`-type dual dissipation potentials `coshDualPot ω` and their explicit `arsinh`-type primal
conjugates `coshPrimalPot ω` on finite-dimensional edge spaces `EuclideanSpace ℝ E` for positive
activity weights `ω : E → ℝ` (`∀ r, 0 < ω r`) from `arXiv:2510.27268v2` under standard Lean axioms:

- **Smoothness, first-order calculus, and dissipation-potential structure**: smoothness
  (`ContDiff`), joint parametric smoothness and continuity, exact gradient `2 ω_r sinh(f_r / 2)`
  (`fluxMap`), quadratic Onsager lower bound, strict convexity, 1-coercivity, and
  `IsDissipationPotential`.
- **Explicit Legendre conjugation**: closed-form inverse force map `2 arsinh(j_r / (2 ω_r))`,
  exact identification `legendreDual (coshDualPot ω) = coshPrimalPot ω`, biconjugation, and $C^∞$
  smoothness of `coshPrimalPot ω` and `legendreDual (coshDualPot ω)`.
- **Explicit diagonal Fisher-Riemannian metrics and Loewner ray monotonicity**: closed-form
  diagonal Hessian formulas for `forceMetricForm`, `fluxMetricOp`, `fluxMetricForm`,
  `fluxMetricNormSq`, and `relativePrecision`, together with Loewner and scalar ray monotonicity
  along `τ • j` for `|τ| ≤ 1` (and `τ ∈ [0, 1]`).
- **Unconditional thermodynamic uncertainty relations and speed limits**: specialization of the
  flux TUR, unsplit and Riemannian-split velocity/cycle TURs, and thermodynamic speed limits to
  arbitrary `cosh`-type perturbed hypergraph gradient flow systems without external
  ray-monotonicity or primal-$C^2$ assumptions.

## Main declarations

- `Papers.«arxiv-2510.27268».contDiff_coshDualPot`,
  `Papers.«arxiv-2510.27268».hasGradientAt_coshDualPot`,
  `Papers.«arxiv-2510.27268».fluxMap_coshDualPot`,
  `Papers.«arxiv-2510.27268».isDissipationPotential_coshDualPot`
- `Papers.«arxiv-2510.27268».forceMap_coshDualPot`,
  `Papers.«arxiv-2510.27268».legendreDual_coshDualPot`,
  `Papers.«arxiv-2510.27268».contDiff_coshPrimalPot`
- `Papers.«arxiv-2510.27268».hasFDerivAt_forceMap_coshDualPot`,
  `Papers.«arxiv-2510.27268».fluxMetricOp_coshDualPot_apply`,
  `Papers.«arxiv-2510.27268».fluxMetricForm_coshDualPot`,
  `Papers.«arxiv-2510.27268».fluxMetricNormSq_coshDualPot`
- `Papers.«arxiv-2510.27268».fluxMetricNormSq_coshDualPot_ray_mono`,
  `Papers.«arxiv-2510.27268».fluxMetricNorm_coshDualPot_ray_mono`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.relativePrecision_le_dissipationRate_cosh`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.velocityPrecision_le_rgExcessRate_cosh`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 2.3 (Example 2.1), Section 3.2 (Example 3.1),
  and Section 4.2.1 (Example 4.1, `cosh`-type gradient flow systems and ray monotonicity).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Smoothness, First-Order Calculus, and `IsDissipationPotential` for `coshDualPot` -/

private abbrev eProj {E : Type*} (r : E) : EuclideanSpace ℝ E →L[ℝ] ℝ :=
  EuclideanSpace.proj r

section DualPotential

private theorem strictConvexOn_cosh_half_sub_one :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.cosh (t / 2) - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.cosh (t / 2) - 1
  have hg_cont : Continuous g :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).sub continuous_const
  have hg_deriv : ∀ t : ℝ, deriv g t = Real.sinh (t / 2) * (1 / 2) := fun t ↦ by
    have hd : HasDerivAt g (Real.sinh (t / 2) * (1 / 2)) t := by
      convert (((hasDerivAt_id' t).div_const (2 : ℝ)).cosh).sub_const (1 : ℝ) using 1
    exact hd.deriv
  have hg_mono : StrictMono (deriv g) := fun a b hab ↦ by
    rw [hg_deriv a, hg_deriv b]
    exact mul_lt_mul_of_pos_right
      (Real.sinh_lt_sinh.mpr (div_lt_div_of_pos_right hab two_pos)) (by norm_num)
  exact hg_mono.strictConvexOn_univ_of_deriv hg_cont

private theorem sq_div_two_le_cosh_sub_one (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  let q : ℝ → ℝ := fun t ↦ Real.cosh t - 1 - t ^ 2 / 2
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (Real.sinh t - t) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
      push_cast; ring
    exact ((Real.hasDerivAt_cosh t).sub_const 1).sub hsq
  have hq_diff : Differentiable ℝ q := fun t ↦ (hq_deriv t).differentiableAt
  have hq_mono : MonotoneOn q (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hq_diff.continuous.continuousOn
      hq_diff.differentiableOn fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hq_deriv t).deriv, sub_nonneg, Real.self_le_sinh_iff]
        exact ht.le
  have h0 : q 0 ≤ q |u| := hq_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (abs_nonneg u) (abs_nonneg u)
  have hq0 : q 0 = 0 := by simp [q]
  have hq_abs : q |u| = Real.cosh u - 1 - u ^ 2 / 2 := by simp only [q, Real.cosh_abs, sq_abs]
  linarith

variable {E : Type*} [Fintype E]

/-- Normalization `coshDualPot ω 0 = 0` at zero force. -/
theorem coshDualPot_zero (ω : E → ℝ) : coshDualPot ω 0 = 0 := by
  simp [coshDualPot_apply]

/-- Even symmetry `coshDualPot ω (-f) = coshDualPot ω f`. -/
theorem coshDualPot_neg (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    coshDualPot ω (-f) = coshDualPot ω f := by
  simp only [coshDualPot_apply, PiLp.neg_apply, neg_div, Real.cosh_neg]

/-- Sharp Onsager quadratic lower bound `(1 / 2) * ∑ r, ω r * (f r) ^ 2 ≤ coshDualPot ω f` for
nonnegative activity weights `ω`. -/
theorem half_sum_sq_le_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 ≤ ω r)
    (f : EuclideanSpace ℝ E) :
    (1 / 2 : ℝ) * ∑ r : E, ω r * f r ^ 2 ≤ coshDualPot ω f := by
  rw [coshDualPot_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hmul := mul_le_mul_of_nonneg_left (sq_div_two_le_cosh_sub_one (f r / 2))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hω r))
  linarith

/-- Smoothness (`ContDiff ℝ n` for all `n : WithTop ℕ∞`, including `⊤`) of `coshDualPot ω`. -/
theorem contDiff_coshDualPot {n : WithTop ℕ∞} (ω : E → ℝ) :
    ContDiff ℝ n (coshDualPot ω) := by
  have heq : coshDualPot ω = fun f : EuclideanSpace ℝ E ↦
      4 * ∑ r : E, ω r * (Real.cosh (eProj r f / 2) - 1) := by
    ext f; simp [coshDualPot_apply]
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun r _ ↦ contDiff_const.mul ?_)
  exact (Real.contDiff_cosh.comp (((eProj r).contDiff).div_const 2)).sub contDiff_const

/-- Joint smoothness of `(ω, f) ↦ coshDualPot ω f` on `(E → ℝ) × EuclideanSpace ℝ E`. -/
theorem contDiff_coshDualPot_uncurry {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : (E → ℝ) × EuclideanSpace ℝ E ↦ coshDualPot p.1 p.2) := by
  have heq : (fun p : (E → ℝ) × EuclideanSpace ℝ E ↦ coshDualPot p.1 p.2) = fun p ↦
      4 * ∑ r : E,
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) r).comp
          (ContinuousLinearMap.fst ℝ (E → ℝ) (EuclideanSpace ℝ E)) p) *
        (Real.cosh (((eProj r).comp
          (ContinuousLinearMap.snd ℝ (E → ℝ) (EuclideanSpace ℝ E)) p) / 2) - 1) := by
    ext p; simp [coshDualPot_apply]
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun r _ ↦ ?_)
  refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) r).comp
    (ContinuousLinearMap.fst ℝ (E → ℝ) (EuclideanSpace ℝ E))).contDiff).mul ?_
  exact (Real.contDiff_cosh.comp
    ((((eProj r).comp
      (ContinuousLinearMap.snd ℝ (E → ℝ) (EuclideanSpace ℝ E))).contDiff).div_const 2)).sub
    contDiff_const

/-- Parametric continuity of `y ↦ coshDualPot (ω y) (f y)`. -/
theorem continuous_coshDualPot_param {Y : Type*} [TopologicalSpace Y] {ω : Y → E → ℝ}
    {f : Y → EuclideanSpace ℝ E} (hω : ∀ r : E, Continuous (fun y ↦ ω y r))
    (hf : Continuous f) :
    Continuous (fun y ↦ coshDualPot (ω y) (f y)) :=
  (contDiff_coshDualPot_uncurry (n := ⊤)).continuous.comp ((continuous_pi hω).prodMk hf)

/-- Exact Fréchet derivative of `coshDualPot ω` at `f`. -/
theorem hasFDerivAt_coshDualPot (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    HasFDerivAt (coshDualPot ω)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ E)
        (WithLp.toLp 2 fun r ↦ 2 * ω r * Real.sinh (f r / 2))) f := by
  have hterm : ∀ r ∈ (Finset.univ : Finset E),
      HasFDerivAt (fun y : EuclideanSpace ℝ E ↦ ω r * (Real.cosh (y r / 2) - 1))
        ((ω r * (Real.sinh (f r / 2) * (1 / 2))) • eProj r) f := fun r _ ↦ by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ E ↦ y r / 2)
        ((1 / 2 : ℝ) • eProj r) f := by
      convert ((1 / 2 : ℝ) • eProj r).hasFDerivAt (x := f) using 1
      ext y; simp [div_eq_inv_mul]
    have hmul := (hlin.cosh.sub_const 1).const_mul (ω r)
    rwa [smul_smul, smul_smul, mul_assoc] at hmul
  have hsum := (HasFDerivAt.sum hterm).const_mul (4 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ E ↦
      4 * (∑ r ∈ Finset.univ, fun z : EuclideanSpace ℝ E ↦
        ω r * (Real.cosh (z r / 2) - 1)) y) = coshDualPot ω := by
    ext y; simp [coshDualPot_apply, Finset.sum_apply]
  rw [hfun] at hsum
  convert hsum using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, smul_apply, sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact gradient `∇(coshDualPot ω)(f)_r = 2 ω_r sinh(f_r / 2)` on `EuclideanSpace ℝ E`. -/
theorem hasGradientAt_coshDualPot (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    HasGradientAt (coshDualPot ω) (WithLp.toLp 2 fun r ↦ 2 * ω r * Real.sinh (f r / 2)) f :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_coshDualPot ω f)

/-- Closed-form constitutive force-to-flux map `fluxMap (coshDualPot ω) f`. -/
theorem fluxMap_coshDualPot (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    fluxMap (coshDualPot ω) f = WithLp.toLp 2 fun r ↦ 2 * ω r * Real.sinh (f r / 2) := by
  rw [fluxMap_apply]; exact (hasGradientAt_coshDualPot ω f).gradient

/-- Coordinate evaluation of `fluxMap (coshDualPot ω) f`. -/
@[simp, grind =]
theorem fluxMap_coshDualPot_apply (ω : E → ℝ) (f : EuclideanSpace ℝ E) (r : E) :
    fluxMap (coshDualPot ω) f r = 2 * ω r * Real.sinh (f r / 2) := by
  rw [fluxMap_coshDualPot]

/-- Joint smoothness of `(ω, f) ↦ fluxMap (coshDualPot ω) f` on `(E → ℝ) × EuclideanSpace ℝ E`. -/
theorem contDiff_fluxMap_coshDualPot_uncurry {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : (E → ℝ) × EuclideanSpace ℝ E ↦ fluxMap (coshDualPot p.1) p.2) := by
  have heq : (fun p : (E → ℝ) × EuclideanSpace ℝ E ↦ fluxMap (coshDualPot p.1) p.2) = fun p ↦
      (EuclideanSpace.equiv E ℝ).symm (fun r ↦
        2 * ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) r).comp
          (ContinuousLinearMap.fst ℝ (E → ℝ) (EuclideanSpace ℝ E)) p) *
        Real.sinh (((eProj r).comp
          (ContinuousLinearMap.snd ℝ (E → ℝ) (EuclideanSpace ℝ E)) p) / 2)) :=
    funext fun p ↦ fluxMap_coshDualPot p.1 p.2
  rw [heq]
  refine (EuclideanSpace.equiv E ℝ).symm.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
  refine (contDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) r).comp
    (ContinuousLinearMap.fst ℝ (E → ℝ) (EuclideanSpace ℝ E))).contDiff)).mul ?_
  exact Real.contDiff_sinh.comp
    ((((eProj r).comp
      (ContinuousLinearMap.snd ℝ (E → ℝ) (EuclideanSpace ℝ E))).contDiff).div_const 2)

/-- Parametric continuity of `y ↦ fluxMap (coshDualPot (ω y)) (f y)`. -/
theorem continuous_fluxMap_coshDualPot_param {Y : Type*} [TopologicalSpace Y] {ω : Y → E → ℝ}
    {f : Y → EuclideanSpace ℝ E} (hω : ∀ r : E, Continuous (fun y ↦ ω y r))
    (hf : Continuous f) :
    Continuous (fun y ↦ fluxMap (coshDualPot (ω y)) (f y)) :=
  (contDiff_fluxMap_coshDualPot_uncurry (n := ⊤)).continuous.comp ((continuous_pi hω).prodMk hf)

/-- Strict convexity of `coshDualPot ω` on `EuclideanSpace ℝ E` for positive weights `ω r > 0`. -/
theorem strictConvexOn_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    StrictConvexOn ℝ Set.univ (coshDualPot ω) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ r₀ : E, f₁ r₀ ≠ f₂ r₀ := by
    by_contra hall; push Not at hall; exact hne (by ext r; exact hall r)
  obtain ⟨r₀, hr₀⟩ := hex
  let g : ℝ → ℝ := fun t ↦ Real.cosh (t / 2) - 1
  have hg_sconv : StrictConvexOn ℝ Set.univ g := strictConvexOn_cosh_half_sub_one
  have hle : ∀ r ∈ (Finset.univ : Finset E),
      ω r * g ((a • f₁ + b • f₂) r) ≤ a * (ω r * g (f₁ r)) + b * (ω r * g (f₂ r)) := fun r _ ↦ by
    have hc := hg_sconv.convexOn.2 (mem_univ (f₁ r)) (mem_univ (f₂ r)) ha.le hb.le hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc ⊢
    linarith [mul_le_mul_of_nonneg_left hc (hω r).le]
  have hlt₀ : ω r₀ * g ((a • f₁ + b • f₂) r₀) <
      a * (ω r₀ * g (f₁ r₀)) + b * (ω r₀ * g (f₂ r₀)) := by
    have hsc := hg_sconv.2 (mem_univ (f₁ r₀)) (mem_univ (f₂ r₀)) hr₀ ha hb hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsc ⊢
    linarith [mul_lt_mul_of_pos_left hsc (hω r₀)]
  have hsum_lt := Finset.sum_lt_sum hle ⟨r₀, Finset.mem_univ r₀, hlt₀⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lt
  simp only [coshDualPot_apply, smul_eq_mul]; linarith

/-- Superlinear 1-coercivity of `coshDualPot ω` for positive activity weights `ω r > 0`. -/
theorem isOneCoercive_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    IsOneCoercive (coshDualPot ω) := by
  rw [isOneCoercive_iff]
  intro c
  rcases isEmpty_or_nonempty E with _ | _
  · refine ⟨1, fun y hy ↦ ?_⟩
    have hy0 : ‖y‖ = 0 := by rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]; simp
    linarith
  · set m := Finset.univ.inf' Finset.univ_nonempty ω
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hω r
    have hm_le : ∀ r : E, m ≤ ω r := fun r ↦ Finset.inf'_le ω (Finset.mem_univ r)
    refine ⟨max (2 * |c| / m) 1, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hy)
    have hquad : (m / 2) * ‖y‖ ^ 2 ≤ coshDualPot ω y := by
      calc (m / 2) * ‖y‖ ^ 2
          = (1 / 2 : ℝ) * ∑ r : E, m * y r ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq,
              show (m / 2) * ∑ r : E, y r ^ 2 = (1 / 2 : ℝ) * (m * ∑ r : E, y r ^ 2) by ring,
              Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * ∑ r : E, ω r * y r ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hm_le r) (sq_nonneg _))
              (by positivity)
        _ ≤ coshDualPot ω y := half_sum_sq_le_coshDualPot (fun r ↦ (hω r).le) y
    have h1 : 2 * |c| ≤ m * ‖y‖ := by
      have hm_hy := mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hy) hm_pos.le
      linarith [mul_div_cancel₀ (2 * |c|) hm_pos.ne']
    have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
    nlinarith [le_abs_self c]

/-- For positive activity weights `ω r > 0`, `coshDualPot ω` satisfies all fiberwise dissipation
potential axioms (`IsDissipationPotential`). -/
theorem isDissipationPotential_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    IsDissipationPotential (coshDualPot ω) :=
  { strictConvex := strictConvexOn_coshDualPot hω
    oneCoercive := isOneCoercive_coshDualPot hω
    even := coshDualPot_neg ω
    map_zero := coshDualPot_zero ω
    contDiff_one := contDiff_coshDualPot ω }

end DualPotential

/-! ### 2. Explicit Legendre Conjugate (`coshPrimalPot`) and Force Map -/

section PrimalPotentialAndDuality

private theorem sqrt_one_add_div_two_mul_sq {w t : ℝ} (hw : 0 < w) :
    Real.sqrt (1 + (t / (2 * w)) ^ 2) = Real.sqrt (4 * w ^ 2 + t ^ 2) / (2 * w) := by
  have h2w : 0 < 2 * w := by positivity
  have hfrac : 1 + (t / (2 * w)) ^ 2 = (4 * w ^ 2 + t ^ 2) / (2 * w) ^ 2 := by
    field_simp [hw.ne']; ring
  rw [hfrac, Real.sqrt_div (by positivity), Real.sqrt_sq h2w.le]

variable {E : Type*} [Fintype E]

/-- Evaluation of `fluxMap (coshDualPot ω)` on `2 * arsinh(j_r / (2 * ω_r))` recovers `j`. -/
theorem fluxMap_coshDualPot_arsinh {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) :
    fluxMap (coshDualPot ω) (WithLp.toLp 2 fun r ↦ 2 * Real.arsinh (j r / (2 * ω r))) = j := by
  ext r
  rw [fluxMap_coshDualPot_apply]
  have hhalf : (2 * Real.arsinh (j r / (2 * ω r))) / 2 = Real.arsinh (j r / (2 * ω r)) := by ring
  change 2 * ω r * Real.sinh ((2 * Real.arsinh (j r / (2 * ω r))) / 2) = j r
  rw [hhalf, Real.sinh_arsinh]; field_simp [(hω r).ne']

/-- Closed-form flux-to-force Legendre map `forceMap (coshDualPot ω) j` with components
`2 * arsinh(j_r / (2 * ω_r))`. -/
theorem forceMap_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (j : EuclideanSpace ℝ E) :
    forceMap (coshDualPot ω) j = WithLp.toLp 2 fun r ↦ 2 * Real.arsinh (j r / (2 * ω r)) := by
  have h := (isDissipationPotential_coshDualPot hω).forceMap_fluxMap
    (WithLp.toLp 2 fun r ↦ 2 * Real.arsinh (j r / (2 * ω r)))
  rwa [fluxMap_coshDualPot_arsinh hω j] at h

/-- Coordinate evaluation of `forceMap (coshDualPot ω) j`. -/
@[simp, grind =]
theorem forceMap_coshDualPot_apply {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) (r : E) :
    forceMap (coshDualPot ω) j r = 2 * Real.arsinh (j r / (2 * ω r)) := by
  rw [forceMap_coshDualPot hω]

/-- Exact pointwise Legendre conjugate identity `legendreDual (coshDualPot ω) j = coshPrimalPot ω j`
for positive activity weights `ω r > 0`. -/
theorem legendreDual_coshDualPot_apply {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) :
    legendreDual (coshDualPot ω) j = coshPrimalPot ω j := by
  rw [(isDissipationPotential_coshDualPot hω).legendreDual_eq_inner_sub j, coshDualPot_apply,
    coshPrimalPot_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, forceMap_coshDualPot_apply hω]
  have hhalf : 2 * Real.arsinh (j r / (2 * ω r)) / 2 = Real.arsinh (j r / (2 * ω r)) := by ring
  rw [hhalf, Real.cosh_arsinh, sqrt_one_add_div_two_mul_sq (hω r)]
  have hw_ne : ω r ≠ 0 := (hω r).ne'
  field_simp [hw_ne]; ring

/-- Functional equality `legendreDual (coshDualPot ω) = coshPrimalPot ω` for `∀ r, 0 < ω r`. -/
theorem legendreDual_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    legendreDual (coshDualPot ω) = coshPrimalPot ω :=
  funext (legendreDual_coshDualPot_apply hω)

/-- Biconjugation `legendreDual (coshPrimalPot ω) = coshDualPot ω` for `∀ r, 0 < ω r`. -/
theorem legendreDual_coshPrimalPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    legendreDual (coshPrimalPot ω) = coshDualPot ω := by
  rw [← legendreDual_coshDualPot hω,
    (isDissipationPotential_coshDualPot hω).legendreDual_legendreDual]

/-- `coshPrimalPot ω` satisfies all fiberwise dissipation-potential axioms for `∀ r, 0 < ω r`. -/
theorem isDissipationPotential_coshPrimalPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    IsDissipationPotential (coshPrimalPot ω) := by
  rw [← legendreDual_coshDualPot hω]
  exact (isDissipationPotential_coshDualPot hω).legendreDual_isDissipationPotential

/-- Smoothness (`ContDiff ℝ n` for all `n : WithTop ℕ∞`, including `⊤`) of `coshPrimalPot ω` for
positive activity weights `ω r > 0`. -/
theorem contDiff_coshPrimalPot {n : WithTop ℕ∞} {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    ContDiff ℝ n (coshPrimalPot ω) := by
  have heq : coshPrimalPot ω = fun j : EuclideanSpace ℝ E ↦
      ∑ r : E, (2 * eProj r j * Real.arsinh (eProj r j / (2 * ω r)) -
        2 * Real.sqrt (4 * ω r ^ 2 + (eProj r j) ^ 2) + 4 * ω r) := by
    ext j; simp [coshPrimalPot_apply]
  rw [heq]
  refine ContDiff.sum fun r _ ↦ ?_
  have hproj : ContDiff ℝ n (eProj r) := (eProj r).contDiff
  have harsinh : ContDiff ℝ n (fun j : EuclideanSpace ℝ E ↦
      Real.arsinh (eProj r j / (2 * ω r))) :=
    Real.contDiff_arsinh.comp (hproj.div_const (2 * ω r))
  have hsqrt : ContDiff ℝ n (fun j : EuclideanSpace ℝ E ↦
      Real.sqrt (4 * ω r ^ 2 + (eProj r j) ^ 2)) :=
    (contDiff_const.add (hproj.pow 2)).sqrt fun j ↦
      (by have := hω r; positivity : 0 < 4 * ω r ^ 2 + (eProj r j) ^ 2).ne'
  exact (((contDiff_const.mul hproj).mul harsinh).sub (contDiff_const.mul hsqrt)).add contDiff_const

/-- Smoothness (`ContDiff ℝ n`, including `n = 2`, `3`, `⊤`) of `legendreDual (coshDualPot ω)` for
positive activity weights `ω r > 0`. -/
theorem contDiff_legendreDual_coshDualPot {n : WithTop ℕ∞} {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) :
    ContDiff ℝ n (legendreDual (coshDualPot ω)) := by
  rw [legendreDual_coshDualPot hω]; exact contDiff_coshPrimalPot hω

end PrimalPotentialAndDuality

/-! ### 3. Explicit Diagonal Fisher-Riemannian Metrics and Loewner Ray Monotonicity -/

section DiagonalMetricAndRayMonotonicity

variable {E : Type*} [Fintype E]

/-- Explicit Fréchet derivative of `fluxMap (coshDualPot ω)` at `f`, with diagonal entries
`ω_r cosh(f_r / 2)`. -/
theorem hasFDerivAt_fluxMap_coshDualPot (ω : E → ℝ) (f : EuclideanSpace ℝ E) :
    HasFDerivAt (fluxMap (coshDualPot ω))
      ((EuclideanSpace.equiv E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦
          (ω r * Real.cosh (f r / 2)) • EuclideanSpace.proj (𝕜 := ℝ) r)) f := by
  have heq : fluxMap (coshDualPot ω) = fun y : EuclideanSpace ℝ E ↦
      (EuclideanSpace.equiv E ℝ).symm (fun r ↦ 2 * ω r * Real.sinh (y r / 2)) :=
    funext fun y ↦ fluxMap_coshDualPot ω y
  rw [heq]
  refine (EuclideanSpace.equiv E ℝ).symm.hasFDerivAt.comp f (hasFDerivAt_pi.mpr fun r ↦ ?_)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ E ↦ y r / 2)
      ((1 / 2 : ℝ) • eProj r) f := by
    convert ((1 / 2 : ℝ) • eProj r).hasFDerivAt (x := f) using 1
    ext y; simp [div_eq_inv_mul]
  convert (hlin.sinh).const_mul (2 * ω r) using 1
  ext u
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring

/-- Explicit diagonal formula for the force-space Fisher-Riemannian metric:
`forceMetricForm (coshDualPot ω) f u v = ∑_r ω_r cosh(f_r / 2) u_r v_r`. -/
theorem forceMetricForm_coshDualPot (ω : E → ℝ) (f u v : EuclideanSpace ℝ E) :
    forceMetricForm (coshDualPot ω) f u v =
      ∑ r : E, ω r * Real.cosh (f r / 2) * u r * v r := by
  rw [IsDissipationPotential.forceMetricForm_eq_inner (hasFDerivAt_fluxMap_coshDualPot ω f) u v,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change v r * (ω r * Real.cosh (f r / 2) * u r) = ω r * Real.cosh (f r / 2) * u r * v r
  ring

/-- Explicit Fréchet derivative of `forceMap (coshDualPot ω)` at `j` for positive weights `ω r > 0`,
with diagonal entries `2 / √(j_r² + 4 ω_r²)`. -/
theorem hasFDerivAt_forceMap_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) :
    HasFDerivAt (forceMap (coshDualPot ω))
      ((EuclideanSpace.equiv E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦
          (2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) r)) j := by
  have heq : forceMap (coshDualPot ω) = fun y : EuclideanSpace ℝ E ↦
      (EuclideanSpace.equiv E ℝ).symm (fun r ↦ 2 * Real.arsinh (y r / (2 * ω r))) :=
    funext fun y ↦ forceMap_coshDualPot hω y
  rw [heq]
  refine (EuclideanSpace.equiv E ℝ).symm.hasFDerivAt.comp j (hasFDerivAt_pi.mpr fun r ↦ ?_)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ E ↦ y r / (2 * ω r))
      ((2 * ω r)⁻¹ • eProj r) j := by
    convert ((2 * ω r)⁻¹ • eProj r).hasFDerivAt (x := j) using 1
    ext y; simp [div_eq_inv_mul]
  convert (hlin.arsinh).const_mul (2 : ℝ) using 1
  ext u
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hsq : 4 * ω r ^ 2 + j r ^ 2 = j r ^ 2 + 4 * ω r ^ 2 := add_comm _ _
  rw [sqrt_one_add_div_two_mul_sq (hω r), hsq]
  have hw_ne : ω r ≠ 0 := (hω r).ne'
  have hrad_ne : Real.sqrt (j r ^ 2 + 4 * ω r ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by have := hω r; positivity)).ne'
  field_simp [hw_ne, hrad_ne]

/-- Explicit diagonal action of `fluxMetricOp (coshDualPot ω) j`. -/
@[simp, grind =]
theorem fluxMetricOp_coshDualPot_apply {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) (r : E) :
    fluxMetricOp (coshDualPot ω) j u r =
      (2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2)) * u r := by
  rw [fluxMetricOp_def, (hasFDerivAt_forceMap_coshDualPot hω j).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rfl

/-- Explicit diagonal formula for `fluxMetricForm (coshDualPot ω) j u v`. -/
theorem fluxMetricForm_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u v : EuclideanSpace ℝ E) :
    fluxMetricForm (coshDualPot ω) j u v =
      ∑ r : E, (2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2)) * u r * v r := by
  rw [fluxMetricForm_eq_inner_fluxMetricOp (contDiff_legendreDual_coshDualPot hω),
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, fluxMetricOp_coshDualPot_apply hω]; ring

/-- Explicit diagonal formula for `fluxMetricNormSq (coshDualPot ω) j u`. -/
theorem fluxMetricNormSq_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) :
    fluxMetricNormSq (coshDualPot ω) j u =
      ∑ r : E, 2 * u r ^ 2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2) := by
  rw [fluxMetricNormSq_def, fluxMetricForm_coshDualPot hω]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Explicit diagonal formula for `fluxMetricNorm (coshDualPot ω) j u`. -/
theorem fluxMetricNorm_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) :
    fluxMetricNorm (coshDualPot ω) j u =
      Real.sqrt (∑ r : E, 2 * u r ^ 2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2)) := by
  rw [fluxMetricNorm_def, fluxMetricNormSq_coshDualPot hω]

/-- Explicit diagonal formula for `relativePrecision (coshDualPot ω) j`. -/
theorem relativePrecision_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) :
    relativePrecision (coshDualPot ω) j =
      ∑ r : E, 2 * j r ^ 2 / Real.sqrt (j r ^ 2 + 4 * ω r ^ 2) := by
  rw [relativePrecision_apply, fluxMetricNormSq_coshDualPot hω]

/-- Symmetric positive-definiteness (`IsMetricOperator`) of `fluxMetricOp (coshDualPot ω) j`. -/
theorem isMetricOperator_fluxMetricOp_coshDualPot {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j : EuclideanSpace ℝ E) :
    IsMetricOperator (fluxMetricOp (coshDualPot ω) j) :=
  (isDissipationPotential_coshDualPot hω).isMetricOperator_fluxMetricOp
    (contDiff_coshDualPot ω) (contDiff_legendreDual_coshDualPot hω) j

/-- Parametric `ContinuousOn` of `y ↦ fluxMetricNormSq (coshDualPot (ω y)) (j y) (u y)` when
`ω y r > 0` on `s`. -/
theorem continuousOn_fluxMetricNormSq_coshDualPot_param {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} {ω : Y → E → ℝ} {j u : Y → EuclideanSpace ℝ E}
    (hω_cont : ∀ r : E, ContinuousOn (fun y ↦ ω y r) s)
    (hω_pos : ∀ y ∈ s, ∀ r : E, 0 < ω y r)
    (hj : ContinuousOn j s) (hu : ContinuousOn u s) :
    ContinuousOn (fun y ↦ fluxMetricNormSq (coshDualPot (ω y)) (j y) (u y)) s := by
  have heq : Set.EqOn (fun y ↦ fluxMetricNormSq (coshDualPot (ω y)) (j y) (u y))
      (fun y ↦ ∑ r : E, 2 * (u y r) ^ 2 / Real.sqrt ((j y r) ^ 2 + 4 * (ω y r) ^ 2)) s :=
    fun y hy ↦ fluxMetricNormSq_coshDualPot (hω_pos y hy) (j y) (u y)
  have hterm : ∀ r : E, ContinuousOn
      (fun y ↦ 2 * (u y r) ^ 2 / Real.sqrt ((j y r) ^ 2 + 4 * (ω y r) ^ 2)) s := fun r ↦ by
    have hjr : ContinuousOn (fun y ↦ j y r) s := (eProj r).continuous.comp_continuousOn hj
    have hur : ContinuousOn (fun y ↦ u y r) s := (eProj r).continuous.comp_continuousOn hu
    have hsqrt : ContinuousOn (fun y ↦ Real.sqrt ((j y r) ^ 2 + 4 * (ω y r) ^ 2)) s :=
      Real.continuous_sqrt.comp_continuousOn
        ((hjr.pow 2).add (continuousOn_const.mul ((hω_cont r).pow 2)))
    refine (continuousOn_const.mul (hur.pow 2)).div hsqrt fun y hy ↦ ?_
    exact (Real.sqrt_pos.mpr (by have := hω_pos y hy r; positivity)).ne'
  have hsum : ∀ F : Finset E, ContinuousOn
      (fun y ↦ ∑ r ∈ F, 2 * (u y r) ^ 2 / Real.sqrt ((j y r) ^ 2 + 4 * (ω y r) ^ 2)) s := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert r F hr ih =>
      have hins : (fun y ↦ ∑ x ∈ insert r F,
          2 * (u y x) ^ 2 / Real.sqrt ((j y x) ^ 2 + 4 * (ω y x) ^ 2)) =
          fun y ↦ 2 * (u y r) ^ 2 / Real.sqrt ((j y r) ^ 2 + 4 * (ω y r) ^ 2) +
            ∑ x ∈ F, 2 * (u y x) ^ 2 / Real.sqrt ((j y x) ^ 2 + 4 * (ω y x) ^ 2) :=
        funext fun _ ↦ Finset.sum_insert hr
      rw [hins]
      exact (hterm r).add ih
  exact (hsum Finset.univ).congr heq

/-- **Loewner quadratic-form ray monotonicity** for `coshDualPot ω`: for `∀ r, 0 < ω r`, every
`j u : EuclideanSpace ℝ E`, and every `τ : ℝ` with `|τ| ≤ 1`,
`fluxMetricNormSq (coshDualPot ω) j u ≤ fluxMetricNormSq (coshDualPot ω) (τ • j) u`. -/
theorem fluxMetricNormSq_coshDualPot_ray_mono {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : |τ| ≤ 1) :
    fluxMetricNormSq (coshDualPot ω) j u ≤ fluxMetricNormSq (coshDualPot ω) (τ • j) u := by
  rw [fluxMetricNormSq_coshDualPot hω, fluxMetricNormSq_coshDualPot hω]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hτ]
  have hrad_le : (τ • j) r ^ 2 + 4 * ω r ^ 2 ≤ j r ^ 2 + 4 * ω r ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    nlinarith [sq_nonneg (j r)]
  have hrad_pos : 0 < Real.sqrt ((τ • j) r ^ 2 + 4 * ω r ^ 2) :=
    Real.sqrt_pos.mpr (by have := hω r; positivity)
  exact div_le_div_of_nonneg_left (by positivity) hrad_pos (Real.sqrt_le_sqrt hrad_le)

/-- **Loewner operator ray monotonicity** `⟪G_j u, u⟫ ≤ ⟪G_{τ • j} u, u⟫` for `|τ| ≤ 1`. -/
theorem inner_fluxMetricOp_coshDualPot_ray_mono {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ⟪fluxMetricOp (coshDualPot ω) j u, u⟫_ℝ ≤
      ⟪fluxMetricOp (coshDualPot ω) (τ • j) u, u⟫_ℝ := by
  rw [← fluxMetricNormSq_eq_inner_fluxMetricOp (contDiff_legendreDual_coshDualPot hω),
    ← fluxMetricNormSq_eq_inner_fluxMetricOp (contDiff_legendreDual_coshDualPot hω)]
  exact fluxMetricNormSq_coshDualPot_ray_mono hω j u hτ

/-- **Scalar Fisher-Riemannian norm ray monotonicity** for `coshDualPot ω` when `|τ| ≤ 1`. -/
theorem fluxMetricNorm_coshDualPot_ray_mono {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : |τ| ≤ 1) :
    fluxMetricNorm (coshDualPot ω) j u ≤ fluxMetricNorm (coshDualPot ω) (τ • j) u := by
  rw [fluxMetricNorm_def, fluxMetricNorm_def]
  exact Real.sqrt_le_sqrt (fluxMetricNormSq_coshDualPot_ray_mono hω j u hτ)

/-- Squared-norm ray monotonicity along `τ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem fluxMetricNormSq_coshDualPot_ray_mono_Icc {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    fluxMetricNormSq (coshDualPot ω) j u ≤ fluxMetricNormSq (coshDualPot ω) (τ • j) u :=
  fluxMetricNormSq_coshDualPot_ray_mono hω j u (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)

/-- Loewner operator ray monotonicity along `τ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem inner_fluxMetricOp_coshDualPot_ray_mono_Icc {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ⟪fluxMetricOp (coshDualPot ω) j u, u⟫_ℝ ≤
      ⟪fluxMetricOp (coshDualPot ω) (τ • j) u, u⟫_ℝ :=
  inner_fluxMetricOp_coshDualPot_ray_mono hω j u (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)

/-- Scalar Fisher-Riemannian norm ray monotonicity along `τ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem fluxMetricNorm_coshDualPot_ray_mono_Icc {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r)
    (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    fluxMetricNorm (coshDualPot ω) j u ≤ fluxMetricNorm (coshDualPot ω) (τ • j) u :=
  fluxMetricNorm_coshDualPot_ray_mono hω j u (abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩)

end DiagonalMetricAndRayMonotonicity

/-! ### 4. Unconditional TURs and Speed Limits for `cosh`-Type Gradient Flow Systems -/

section CoshSystemCorollaries

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem velocityPrecision_congr_op (H : OrientedHypergraph V E)
    {φ : EuclideanSpace ℝ E → ℝ} {v j : EuclideanSpace ℝ E} (hv : v = j)
    (hvG : IsMetricOperator (fluxMetricOp φ v)) (hjG : IsMetricOperator (fluxMetricOp φ j)) :
    velocityPrecision H (fluxMetricOp φ v) hvG j =
      velocityPrecision H (fluxMetricOp φ j) hjG j := by
  subst hv; rfl

/-- **Unconditional Excess / Velocity Split TUR** on `coshDualPot ω` for any finite oriented
hypergraph `H`, positive weights `ω r > 0`, and edge flux `j`. -/
theorem velocityPrecision_le_rgExcessRate_coshDualPot (H : OrientedHypergraph V E)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (j : EuclideanSpace ℝ E) :
    velocityPrecision H (fluxMetricOp (coshDualPot ω) j)
      (isMetricOperator_fluxMetricOp_coshDualPot hω j) j ≤
      rgExcessRate H (fun τ ↦ fluxMetricOp (coshDualPot ω) (τ • j))
        (fun τ ↦ isMetricOperator_fluxMetricOp_coshDualPot hω (τ • j)) j := by
  let G : ℝ → EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
    fun τ ↦ fluxMetricOp (coshDualPot ω) (τ • j)
  let hG : ∀ τ, IsMetricOperator (G τ) :=
    fun τ ↦ isMetricOperator_fluxMetricOp_coshDualPot hω (τ • j)
  have hcont : ContinuousOn G (Set.Icc 0 1) :=
    ((continuous_fluxMetricOp (contDiff_legendreDual_coshDualPot hω)).comp
      (continuous_id.smul continuous_const)).continuousOn
  have hLoewner : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u, ⟪G 1 u, u⟫_ℝ ≤ ⟪G τ u, u⟫_ℝ := fun τ hτ u ↦ by
    simp only [G, one_smul]
    exact inner_fluxMetricOp_coshDualPot_ray_mono_Icc hω j u hτ
  have hle := velocityPrecision_le_rgExcessRate H hG hcont hLoewner j
  rwa [velocityPrecision_congr_op H (one_smul ℝ j) (hG 1)
    (isMetricOperator_fluxMetricOp_coshDualPot hω j)] at hle

/-- Metric-operator property of `fluxMetricOp (P.dualPot x) j` whenever `x ∈ P.stateSet` and
`P.dualPot x = coshDualPot ω` with `∀ r, 0 < ω r`. -/
theorem PerturbedHypergraphSystem.isMetricOperator_fluxMetricOp_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    (j : EuclideanSpace ℝ E) :
    IsMetricOperator (fluxMetricOp (P.dualPot x) j) :=
  (P.isDissipation x hx).isMetricOperator_fluxMetricOp
    (hpot ▸ contDiff_coshDualPot ω) (hpot ▸ contDiff_legendreDual_coshDualPot hω) j

/-- **Unconditional Thermodynamic Uncertainty Relation for `cosh`-Type Gradient Flow Systems**:
whenever `P.dualPot x = coshDualPot ω` with positive activity weights `ω r > 0` and
`j = P.constitutiveFlux x`, `relativePrecision (P.dualPot x) j ≤ P.dissipationRate x j`. -/
theorem PerturbedHypergraphSystem.relativePrecision_le_dissipationRate_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    relativePrecision (P.dualPot x) j ≤ P.dissipationRate x j := by
  refine P.relativePrecision_le_dissipationRate hx
    (hpot ▸ contDiff_legendreDual_coshDualPot hω) hj fun τ hτ ↦ ?_
  rw [hpot]; exact fluxMetricNorm_coshDualPot_ray_mono_Icc hω j j hτ

/-- **Unconditional Unsplit Velocity TUR for `cosh`-Type Gradient Flow Systems**:
`velocityPrecision ... ≤ P.dissipationRate x j` at `j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.velocityPrecision_le_dissipationRate_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    velocityPrecision P.hypergraph (fluxMetricOp (P.dualPot x) j)
      (P.isMetricOperator_fluxMetricOp_cosh hx hω hpot j) j ≤
      P.dissipationRate x j := by
  refine P.velocityPrecision_le_dissipationRate hx
    (hpot ▸ contDiff_legendreDual_coshDualPot hω) hj
    (P.isMetricOperator_fluxMetricOp_cosh hx hω hpot j)
    (fluxMetricForm_eq_inner_fluxMetricOp (hpot ▸ contDiff_legendreDual_coshDualPot hω) j)
    fun τ hτ ↦ ?_
  rw [hpot]; exact fluxMetricNorm_coshDualPot_ray_mono_Icc hω j j hτ

/-- **Unconditional Unsplit Cycle TUR for `cosh`-Type Gradient Flow Systems**:
`cyclePrecision ... ≤ P.dissipationRate x j` at `j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.cyclePrecision_le_dissipationRate_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    cyclePrecision P.hypergraph (fluxMetricOp (P.dualPot x) j)
      (P.isMetricOperator_fluxMetricOp_cosh hx hω hpot j) j ≤
      P.dissipationRate x j := by
  refine P.cyclePrecision_le_dissipationRate hx
    (hpot ▸ contDiff_legendreDual_coshDualPot hω) hj
    (P.isMetricOperator_fluxMetricOp_cosh hx hω hpot j)
    (fluxMetricForm_eq_inner_fluxMetricOp (hpot ▸ contDiff_legendreDual_coshDualPot hω) j)
    fun τ hτ ↦ ?_
  rw [hpot]; exact fluxMetricNorm_coshDualPot_ray_mono_Icc hω j j hτ

/-- Ray-varying Riemannian dissipation decomposition `σ = σ^{hk}_{RG} + σ^{ex}_{RG}` for any
`cosh`-type perturbed hypergraph system at `j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_rg_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    P.dissipationRate x j =
      rgHousekeepingRate P.hypergraph (fun τ ↦ fluxMetricOp (P.dualPot x) (τ • j))
        (fun τ ↦ P.isMetricOperator_fluxMetricOp_cosh hx hω hpot (τ • j)) j +
      rgExcessRate P.hypergraph (fun τ ↦ fluxMetricOp (P.dualPot x) (τ • j))
        (fun τ ↦ P.isMetricOperator_fluxMetricOp_cosh hx hω hpot (τ • j)) j :=
  P.dissipationRate_eq_rg_fluxMetricOp hx (hpot ▸ contDiff_coshDualPot ω)
    (hpot ▸ contDiff_legendreDual_coshDualPot hω) hj

/-- **Unconditional Sharp Excess / Velocity Split TUR for `cosh`-Type Gradient Flow Systems**:
for any `P : PerturbedHypergraphSystem V E`, `x ∈ P.stateSet`, and `P.dualPot x = coshDualPot ω`
with `∀ r, 0 < ω r`, `velocityPrecision ... ≤ rgExcessRate ...` holds unconditionally at
`j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.velocityPrecision_le_rgExcessRate_cosh
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {ω : E → ℝ} (hω : ∀ r : E, 0 < ω r) (hpot : P.dualPot x = coshDualPot ω)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    velocityPrecision P.hypergraph (fluxMetricOp (P.dualPot x) j)
      (P.isMetricOperator_fluxMetricOp_cosh hx hω hpot j) j ≤
      rgExcessRate P.hypergraph (fun τ ↦ fluxMetricOp (P.dualPot x) (τ • j))
        (fun τ ↦ P.isMetricOperator_fluxMetricOp_cosh hx hω hpot (τ • j)) j := by
  rw [hj]
  have h := velocityPrecision_le_rgExcessRate_coshDualPot P.hypergraph hω (P.constitutiveFlux x)
  convert h using 2 <;> simp [hpot]

/-- **Unconditional Thermodynamic Speed Limit for `cosh`-Type Gradient Flow Systems**. -/
theorem PerturbedHypergraphSystem.thermodynamicArea_sq_le_mul_totalDissipation_cosh
    (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T) {x₀ xT : EuclideanSpace ℝ V}
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hadm : IsAdmissibleCurve P T x₀ xT x j)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = P.constitutiveFlux (x t))
    {ω : ℝ → E → ℝ} (hω : ∀ t ∈ Set.Icc 0 T, ∀ r : E, 0 < ω t r)
    (hpot : ∀ t ∈ Set.Icc 0 T, P.dualPot (x t) = coshDualPot (ω t)) :
    thermodynamicArea P T x₀ xT ^ 2 ≤ T * P.totalDissipation x j T :=
  P.thermodynamicArea_sq_le_mul_totalDissipation hT hadm hj fun t ht ↦
    hpot t ht ▸ contDiff_legendreDual_coshDualPot (hω t ht)

end CoshSystemCorollaries

end Papers.arxiv_2510_27268
