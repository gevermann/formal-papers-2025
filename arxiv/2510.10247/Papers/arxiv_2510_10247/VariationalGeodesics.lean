module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10247.MovingFrames
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Arc Length, Straight Lines, and Variational Characterization of Geodesics

This module formalizes arc length, normalized speed, Euclidean curvature vectors, straight-line
characterizations, fixed-endpoint variations, the first variation of arc length, the bidirectional
variational characterization of geodesics on embedded $C^2$ submanifolds, reparametrization
invariance, and constant-speed geodesic characterizations for Constant Pinteaux and Gijs M.
Tuynman, *The rolling tangent space, a forgotten vision on parallel transport and geodesics*
(`arXiv:2510.10247v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.curveArcLength`,
  `Papers.arxiv_2510_10247.norm_sub_le_curveArcLength`:
  arc length $L_{[a,b]}(\gamma) = \int_a^b \|\gamma'(t)\|\, dt$ and the Euclidean chord bound.
- `Papers.arxiv_2510_10247.normalizedSpeed`, `Papers.arxiv_2510_10247.euclideanCurvatureVec`,
  `Papers.arxiv_2510_10247.IsStraightLineCurve`,
  `Papers.arxiv_2510_10247.isStraightLineCurve_iff_normalizedSpeed_const`,
  `Papers.arxiv_2510_10247.isStraightLineCurve_iff_curveArcLength_eq_norm_sub`,
  `Papers.arxiv_2510_10247.isStraightLineCurve_iff_derivWithin_normalizedSpeed_eq_zero`,
  `Papers.arxiv_2510_10247.isStraightLineCurve_iff_euclideanCurvatureVec_eq_zero`.
- `Papers.arxiv_2510_10247.IsGeodesicAlong`,
  `Papers.arxiv_2510_10247.IsFixedEndpointVariation`,
  `Papers.arxiv_2510_10247.hasDerivAt_curveArcLength_variation_integrand`,
  `Papers.arxiv_2510_10247.hasDerivAt_curveArcLength_inner_normalizedSpeed`,
  `Papers.arxiv_2510_10247.integral_deriv_norm_derivWithin_eq_neg_integral_inner`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_Icc_iff_stationary_length`.
- `Papers.arxiv_2510_10247.isGeodesicAlong_comp_of_derivWithin_ne_zero`,
  `Papers.arxiv_2510_10247.covariantDerivAlong_deriv_eq_zero_imp_norm_const`,
  `Papers.arxiv_2510_10247.covariantDerivAlong_deriv_eq_zero_iff`.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 1996–2007 (Section 5 arc length, normalized speed, and
  Euclidean curvature): `curveArcLength`, `norm_sub_le_curveArcLength`, `normalizedSpeed`,
  `euclideanCurvatureVec`, `IsStraightLineCurve`, and the four straight-line equivalence theorems.
- `RollingTanSpace260520_arXiv.tex` lines 2152–2173: `IsGeodesicAlong`,
  `IsFixedEndpointVariation`, the first-variation identities, and
  `isGeodesicAlong_Icc_iff_stationary_length`.
- `RollingTanSpace260520_arXiv.tex` lines 2193–2196:
  `isGeodesicAlong_comp_of_derivWithin_ne_zero`,
  `covariantDerivAlong_deriv_eq_zero_imp_norm_const`, `covariantDerivAlong_deriv_eq_zero_iff`.
-/

public section

open scoped ContDiff InnerProductSpace Interval Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2510_10247

/-! ### Private calculus helpers -/

private theorem eq_of_derivWithin_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → E} (hf : DifferentiableOn ℝ f I)
    (hzero : ∀ t ∈ I, derivWithin f I t = 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s :=
  (Set.OrdConnected.convex hI).is_const_of_fderivWithin_eq_zero hf
    (fun τ hτ ↦ by ext1; simp [fderivWithin_derivWithin, hzero τ hτ]) ht hs

private theorem hasDerivAt_norm_of_ne_zero {ν : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin ν)}
    {g' : EuclideanSpace ℝ (Fin ν)} {x : ℝ} (hg : HasDerivAt g g' x) (hgx : g x ≠ 0) :
    HasDerivAt (fun s ↦ ‖g s‖) ⟪g', (‖g x‖)⁻¹ • g x⟫_ℝ x := by
  have hnx : ‖g x‖ ≠ 0 := norm_ne_zero_iff.mpr hgx
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (‖g s‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖g x‖ ^ 2))) * (2 * ⟪g x, g'⟫_ℝ)) x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)).comp x hg.norm_sq
  have heq : (fun s ↦ Real.sqrt (‖g s‖ ^ 2)) = fun s ↦ ‖g s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg (g s))
  have hval : (1 / (2 * Real.sqrt (‖g x‖ ^ 2))) * (2 * ⟪g x, g'⟫_ℝ) =
      ⟪g', (‖g x‖)⁻¹ • g x⟫_ℝ := by
    rw [Real.sqrt_sq (norm_nonneg (g x)), inner_smul_right, real_inner_comm]
    field_simp
  rwa [heq, hval] at hsqrt

private theorem integral_inner_derivWithin_eq {ν : ℕ} {I : Set ℝ} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (u : EuclideanSpace ℝ (Fin ν)) :
    (∫ t in a..b, ⟪derivWithin γ I t, u⟫_ℝ) = ⟪γ b - γ a, u⟫_ℝ := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hsub : Set.Icc a b ⊆ I := hI.out ha hb
  have hd_cont : ContinuousOn (derivWithin γ I) (Set.Icc a b) :=
    ((hγ.derivWithin hu (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn).mono hsub
  have hg_cont : ContinuousOn (fun t ↦ ⟪γ t, u⟫_ℝ) (Set.Icc a b) :=
    (hγ.continuousOn.mono hsub).inner continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun τ ↦ ⟪γ τ, u⟫_ℝ) ⟪derivWithin γ I t, u⟫_ℝ t := by
    intro t ht
    have hdγ : HasDerivAt γ (derivWithin γ I t) t :=
      (((hγ.differentiableOn one_ne_zero t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt
        ).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa using hdγ.inner ℝ (hasDerivAt_const t u)
  have hg'_int : IntervalIntegrable (fun t ↦ ⟪derivWithin γ I t, u⟫_ℝ) MeasureTheory.volume a b :=
    (hd_cont.inner continuousOn_const).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg_cont hg_deriv hg'_int,
    inner_sub_left]

/-! ### Arc length, normalized speed, curvature vector, and straight lines -/

section ArcLengthAndStraightLines

variable {ν : ℕ}

/-- The Euclidean arc length $\int_a^b \|\gamma'(t)\|\, dt$ of a curve
$\gamma : \mathbb{R} \to \mathbb{R}^\nu$ relative to a parameter domain $I \subset \mathbb{R}$. -/
noncomputable def curveArcLength (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖derivWithin γ I t‖

/-- Definitional unfolding of `curveArcLength`. -/
theorem curveArcLength_def (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (a b : ℝ) :
    curveArcLength I γ a b = ∫ t in a..b, ‖derivWithin γ I t‖ := by
  rfl

/-- On an open parameter domain $I \subset \mathbb{R}$ containing the closed interval between $a$
and $b$, `curveArcLength` integrates the norm of the ordinary derivative `deriv γ t`. -/
theorem curveArcLength_of_isOpen {I : Set ℝ} (hIo : IsOpen I)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) {a b : ℝ} (hsub : [[a, b]] ⊆ I) :
    curveArcLength I γ a b = ∫ t in a..b, ‖deriv γ t‖ := by
  rw [curveArcLength_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [derivWithin_of_isOpen hIo (hsub ht)]

/-- Euclidean chord-length bound: for any $C^1$ curve $\gamma$ on a nondegenerate interval
$I \subset \mathbb{R}$ and any $a, b \in I$ with $a \le b$, the Euclidean distance between the
endpoints is bounded above by the arc length along $\gamma$. -/
theorem norm_sub_le_curveArcLength {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ‖γ b - γ a‖ ≤ curveArcLength I γ a b := by
  by_cases hneq : γ b = γ a
  · rw [hneq, sub_self, norm_zero, curveArcLength_def]
    exact intervalIntegral.integral_nonneg hab fun t _ ↦ norm_nonneg _
  · have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hd_cont : ContinuousOn (derivWithin γ I) (Set.Icc a b) :=
      ((hγ.derivWithin hu (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn).mono hsub
    have hndiff : ‖γ b - γ a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hneq)
    let u : EuclideanSpace ℝ (Fin ν) := (‖γ b - γ a‖)⁻¹ • (γ b - γ a)
    have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hndiff]
    have hftc : (∫ t in a..b, ⟪derivWithin γ I t, u⟫_ℝ) = ‖γ b - γ a‖ := by
      rw [integral_inner_derivWithin_eq hI hIn hγ ha hb hab u, inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
    rw [← hftc, curveArcLength_def]
    refine intervalIntegral.integral_mono_on hab
      ((hd_cont.inner continuousOn_const).intervalIntegrable_of_Icc hab)
      (hd_cont.norm.intervalIntegrable_of_Icc hab) fun t _ ↦ ?_
    calc
      ⟪derivWithin γ I t, u⟫_ℝ ≤ ‖derivWithin γ I t‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖derivWithin γ I t‖ := by rw [hu_norm, mul_one]

/-- The normalized speed vector $\gamma'(t)/\|\gamma'(t)\|$ of a curve $\gamma$ relative to a
parameter domain $I \subset \mathbb{R}$. -/
noncomputable def normalizedSpeed (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    EuclideanSpace ℝ (Fin ν) :=
  (‖derivWithin γ I t‖)⁻¹ • derivWithin γ I t

/-- Definitional unfolding of `normalizedSpeed` as a function. -/
theorem normalizedSpeed_def (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) :
    normalizedSpeed I γ = fun t ↦ (‖derivWithin γ I t‖)⁻¹ • derivWithin γ I t := by
  rfl

/-- Pointwise evaluation of `normalizedSpeed`. -/
@[simp]
theorem normalizedSpeed_apply (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    normalizedSpeed I γ t = (‖derivWithin γ I t‖)⁻¹ • derivWithin γ I t := by
  rfl

/-- At any regular parameter $t$ where $\gamma'(t) \ne 0$, the normalized speed has unit norm. -/
theorem norm_normalizedSpeed {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hd : derivWithin γ I t ≠ 0) :
    ‖normalizedSpeed I γ t‖ = 1 := by
  rw [normalizedSpeed_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]

/-- If $\gamma$ maps $I$ into $M$ and is differentiable within $I$ at $t$, then its normalized
speed vector at $t$ lies in the tangent subspace $T_{\gamma(t)} M$. -/
theorem normalizedSpeed_mem_tangentSubspace {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγM : Set.MapsTo γ I M) {t : ℝ}
    (hdiff : DifferentiableWithinAt ℝ γ I t) :
    normalizedSpeed I γ t ∈ tangentSubspace M (γ t) :=
  Submodule.smul_mem _ _ (derivWithin_mem_tangentSubspace hγM hdiff)

/-- For a regular $C^2$ curve $\gamma$ on a nondegenerate interval $I$, `normalizedSpeed I γ` is
of class $C^1$ on $I$. -/
theorem contDiffOn_normalizedSpeed {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I)
    (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) :
    ContDiffOn ℝ 1 (normalizedSpeed I γ) I := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hd : ContDiffOn ℝ 1 (derivWithin γ I) I :=
    hγ.derivWithin hu (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  exact ((hd.norm ℝ hreg).inv fun t ht ↦ norm_ne_zero_iff.mpr (hreg t ht)).smul hd

/-- The Euclidean curvature vector
$k_\gamma(t) = \|\gamma'(t)\|^{-1} (\gamma'/\|\gamma'\|)'(t)$ of a curve $\gamma$ on $I$. -/
noncomputable def euclideanCurvatureVec (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    EuclideanSpace ℝ (Fin ν) :=
  (‖derivWithin γ I t‖)⁻¹ • derivWithin (normalizedSpeed I γ) I t

/-- Definitional unfolding of `euclideanCurvatureVec` as a function. -/
theorem euclideanCurvatureVec_def (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) :
    euclideanCurvatureVec I γ =
      fun t ↦ (‖derivWithin γ I t‖)⁻¹ • derivWithin (normalizedSpeed I γ) I t := by
  rfl

/-- Pointwise evaluation of `euclideanCurvatureVec`. -/
@[simp]
theorem euclideanCurvatureVec_apply (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    euclideanCurvatureVec I γ t =
      (‖derivWithin γ I t‖)⁻¹ • derivWithin (normalizedSpeed I γ) I t := by
  rfl

/-- At a regular parameter $t$ with $\gamma'(t) \ne 0$, the Euclidean curvature vector vanishes
if and only if the derivative of the normalized speed vanishes. -/
theorem euclideanCurvatureVec_eq_zero_iff {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hd : derivWithin γ I t ≠ 0) :
    euclideanCurvatureVec I γ t = 0 ↔ derivWithin (normalizedSpeed I γ) I t = 0 :=
  smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hd))

/-- A curve $c : \mathbb{R} \to \mathbb{R}^\nu$ on $I$ is an oriented straight-line curve if there
exist a basepoint $p_0 \in \mathbb{R}^\nu$, a unit direction vector $u_0 \in \mathbb{R}^\nu$, and
a strictly increasing $C^1$ scalar parameter $\sigma$ on $I$ with $\sigma'(t) > 0$ such that
$c(t) = p_0 + \sigma(t) u_0$ for all $t \in I$. -/
def IsStraightLineCurve (I : Set ℝ) (c : ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  ∃ (p₀ u₀ : EuclideanSpace ℝ (Fin ν)) (σ : ℝ → ℝ),
    ‖u₀‖ = 1 ∧ ContDiffOn ℝ 1 σ I ∧ (∀ t ∈ I, 0 < derivWithin σ I t) ∧
      ∀ t ∈ I, c t = p₀ + σ t • u₀

/-- Definitional unfolding of `IsStraightLineCurve`. -/
theorem isStraightLineCurve_def (I : Set ℝ) (c : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsStraightLineCurve I c ↔
      ∃ (p₀ u₀ : EuclideanSpace ℝ (Fin ν)) (σ : ℝ → ℝ),
        ‖u₀‖ = 1 ∧ ContDiffOn ℝ 1 σ I ∧ (∀ t ∈ I, 0 < derivWithin σ I t) ∧
          ∀ t ∈ I, c t = p₀ + σ t • u₀ := by
  rfl

/-- A regular $C^1$ curve $c$ on a nondegenerate interval $I$ is an oriented straight-line curve
if and only if its normalized speed vector is constant on $I$. -/
theorem isStraightLineCurve_iff_normalizedSpeed_const {I : Set ℝ} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin ν)} (hc : ContDiffOn ℝ 1 c I)
    (hreg : ∀ t ∈ I, derivWithin c I t ≠ 0) :
    IsStraightLineCurve I c ↔
      ∃ u₀ : EuclideanSpace ℝ (Fin ν), ∀ t ∈ I, normalizedSpeed I c t = u₀ := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  constructor
  · rintro ⟨p₀, u₀, σ, hu₀, hσ, hσ_pos, hc_eq⟩
    refine ⟨u₀, fun t ht ↦ ?_⟩
    have hdσ : HasDerivWithinAt σ (derivWithin σ I t) I t :=
      (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdc : HasDerivWithinAt c (derivWithin σ I t • u₀) I t :=
      (by simpa using (hdσ.smul_const u₀).const_add p₀ :
        HasDerivWithinAt (fun τ ↦ p₀ + σ τ • u₀) _ I t).congr
        (fun τ hτ ↦ hc_eq τ hτ) (hc_eq t ht)
    have hderiv_eq : derivWithin c I t = derivWithin σ I t • u₀ := hdc.derivWithin (hu t ht)
    have hpos : 0 < derivWithin σ I t := hσ_pos t ht
    have hnorm : ‖derivWithin c I t‖ = derivWithin σ I t := by
      rw [hderiv_eq, norm_smul, Real.norm_of_nonneg hpos.le, hu₀, mul_one]
    rw [normalizedSpeed_apply, hnorm, hderiv_eq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  · rintro ⟨u₀, hu₀_eq⟩
    obtain ⟨t₀, ht₀⟩ := hIn.nonempty
    have hu₀_norm : ‖u₀‖ = 1 := hu₀_eq t₀ ht₀ ▸ norm_normalizedSpeed (hreg t₀ ht₀)
    let σ : ℝ → ℝ := fun t ↦ ⟪c t - c t₀, u₀⟫_ℝ
    have hσ_cd : ContDiffOn ℝ 1 σ I := (hc.sub contDiffOn_const).inner ℝ contDiffOn_const
    have hdc_dir : ∀ t ∈ I, derivWithin c I t = ‖derivWithin c I t‖ • u₀ := by
      intro t ht
      rw [← hu₀_eq t ht, normalizedSpeed_apply, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hreg t ht)), one_smul]
    have hdσ_eq : ∀ t ∈ I, derivWithin σ I t = ‖derivWithin c I t‖ := by
      intro t ht
      have hdc : HasDerivWithinAt c (derivWithin c I t) I t :=
        (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hdσ : HasDerivWithinAt σ ⟪derivWithin c I t, u₀⟫_ℝ I t := by
        simpa [σ] using (hdc.sub_const (c t₀)).inner ℝ (hasDerivWithinAt_const t I u₀)
      have hin_val : ⟪derivWithin c I t, u₀⟫_ℝ = ‖derivWithin c I t‖ := by
        nth_rw 1 [hdc_dir t ht]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
          mul_one]
      exact (hdσ.derivWithin (hu t ht)).trans hin_val
    refine ⟨c t₀, u₀, σ, hu₀_norm, hσ_cd,
      fun t ht ↦ hdσ_eq t ht ▸ norm_pos_iff.mpr (hreg t ht), ?_⟩
    let r : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦ c t - (c t₀ + σ t • u₀)
    have hdr : ∀ t ∈ I, HasDerivWithinAt r 0 I t := by
      intro t ht
      have hdc := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hdσ := (hσ_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hdlin : HasDerivWithinAt (fun τ ↦ c t₀ + σ τ • u₀) (derivWithin σ I t • u₀) I t := by
        simpa using (hdσ.smul_const u₀).const_add (c t₀)
      have hsub := hdc.sub hdlin
      rwa [hdσ_eq t ht, ← hdc_dir t ht, sub_self] at hsub
    intro t ht
    have hrt : r t = r t₀ :=
      eq_of_derivWithin_eq_zero hI (fun τ hτ ↦ (hdr τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ (hdr τ hτ).derivWithin (hu τ hτ)) ht₀ ht
    exact sub_eq_zero.mp (hrt.trans (by simp [r, σ]))

/-- A regular $C^1$ curve $c$ on a nondegenerate interval $I$ is an oriented straight-line curve
if and only if its arc length equals the Euclidean chord length on every subinterval
$[a, b] \subset I$. -/
theorem isStraightLineCurve_iff_curveArcLength_eq_norm_sub {I : Set ℝ} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin ν)} (hc : ContDiffOn ℝ 1 c I)
    (hreg : ∀ t ∈ I, derivWithin c I t ≠ 0) :
    IsStraightLineCurve I c ↔
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b → curveArcLength I c a b = ‖c b - c a‖ := by
  rw [isStraightLineCurve_iff_normalizedSpeed_const hI hIn hc hreg]
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hd_cont : ContinuousOn (derivWithin c I) I :=
    (hc.derivWithin hu (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn
  constructor
  · rintro ⟨u₀, hu₀_eq⟩ a ha b hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hu₀_norm : ‖u₀‖ = 1 := hu₀_eq a ha ▸ norm_normalizedSpeed (hreg a ha)
    have hdc_dir : ∀ t ∈ I, derivWithin c I t = ‖derivWithin c I t‖ • u₀ := by
      intro t ht
      rw [← hu₀_eq t ht, normalizedSpeed_apply, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hreg t ht)), one_smul]
    have hc_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt c (derivWithin c I t) t := fun t ht ↦
      (((hc.differentiableOn one_ne_zero t
        (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt).mono hsub).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hftc : ∫ t in a..b, derivWithin c I t = c b - c a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.continuousOn.mono hsub)
        hc_deriv ((hd_cont.mono hsub).intervalIntegrable_of_Icc hab)
    have hsmul : ∫ t in a..b, derivWithin c I t = curveArcLength I c a b • u₀ := by
      calc
        ∫ t in a..b, derivWithin c I t = ∫ t in a..b, ‖derivWithin c I t‖ • u₀ :=
          intervalIntegral.integral_congr fun t ht ↦
            hdc_dir t (hsub ((Set.uIcc_of_le hab).symm ▸ ht))
        _ = curveArcLength I c a b • u₀ := intervalIntegral.integral_smul_const _ u₀
    have hnn : 0 ≤ curveArcLength I c a b :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ norm_nonneg _
    rw [← hftc, hsmul, norm_smul, Real.norm_of_nonneg hnn, hu₀_norm, mul_one]
  · intro heq
    have hpair : ∀ a ∈ I, ∀ b ∈ I, a < b → normalizedSpeed I c a = normalizedSpeed I c b := by
      intro a ha b hb hab
      have hsub : Set.Icc a b ⊆ I := hI.out ha hb
      have hlen_pos : 0 < curveArcLength I c a b :=
        intervalIntegral.integral_pos hab (hd_cont.norm.mono hsub) (fun _ _ ↦ norm_nonneg _)
          ⟨a, Set.left_mem_Icc.mpr hab.le, norm_pos_iff.mpr (hreg a ha)⟩
      have hnorm_pos : 0 < ‖c b - c a‖ := heq a ha b hb hab.le ▸ hlen_pos
      let u : EuclideanSpace ℝ (Fin ν) := (‖c b - c a‖)⁻¹ • (c b - c a)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      let g' : ℝ → ℝ := fun t ↦ ⟪derivWithin c I t, u⟫_ℝ
      have hftc : ∫ t in a..b, g' t = ‖c b - c a‖ := by
        have hne : ‖c b - c a‖ ≠ 0 := hnorm_pos.ne'
        rw [integral_inner_derivWithin_eq hI hIn hc ha hb hab.le u, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      let φ : ℝ → ℝ := fun t ↦ ‖derivWithin c I t‖ - g' t
      have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
        (hd_cont.norm.mono hsub).sub ((hd_cont.mono hsub).inner continuousOn_const)
      have hφ_nn : ∀ t ∈ Set.Icc a b, 0 ≤ φ t := fun t _ ↦ by
        have hle : g' t ≤ ‖derivWithin c I t‖ := by
          simpa [hu_norm] using real_inner_le_norm (derivWithin c I t) u
        linarith
      have hφ_int : ∫ t in a..b, φ t = 0 := by
        rw [intervalIntegral.integral_sub
          ((hd_cont.norm.mono hsub).intervalIntegrable_of_Icc hab.le)
          (((hd_cont.mono hsub).inner continuousOn_const).intervalIntegrable_of_Icc hab.le),
          ← curveArcLength_def, heq a ha b hb hab.le, hftc, sub_self]
      have hφ_zero : ∀ t ∈ Set.Icc a b, φ t = 0 := fun t ht ↦ by
        by_contra hne
        have hint_pos := intervalIntegral.integral_pos hab hφ_cont
          (fun τ hτ ↦ hφ_nn τ (Set.Ioc_subset_Icc_self hτ))
          ⟨t, ht, lt_of_le_of_ne (hφ_nn t ht) (Ne.symm hne)⟩
        linarith
      have hns_eq_u : ∀ t ∈ Set.Icc a b, normalizedSpeed I c t = u := by
        intro t ht
        have hne : ‖derivWithin c I t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t (hsub ht))
        have hg't : g' t = ‖derivWithin c I t‖ := (sub_eq_zero.mp (hφ_zero t ht)).symm
        have hinner_eq : ⟪normalizedSpeed I c t, u⟫_ℝ = 1 := by
          rw [normalizedSpeed_apply, inner_smul_left, RCLike.conj_to_real]
          change (‖derivWithin c I t‖)⁻¹ * g' t = 1
          rw [hg't, inv_mul_cancel₀ hne]
        have hns_norm : ‖normalizedSpeed I c t‖ = 1 := norm_normalizedSpeed (hreg t (hsub ht))
        have hsq_zero : ‖normalizedSpeed I c t - u‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_comm (normalizedSpeed I c t) u, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hns_norm, hu_norm, hinner_eq]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
      rw [hns_eq_u a (Set.left_mem_Icc.mpr hab.le), hns_eq_u b (Set.right_mem_Icc.mpr hab.le)]
    obtain ⟨t₀, ht₀⟩ := hIn.nonempty
    refine ⟨normalizedSpeed I c t₀, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact hpair t ht t₀ ht₀ hlt
    · rfl
    · exact (hpair t₀ ht₀ t ht hgt).symm

/-- A regular $C^2$ curve $c$ on a nondegenerate interval $I$ is an oriented straight-line curve
if and only if the derivative of its normalized speed vanishes identically on $I$. -/
theorem isStraightLineCurve_iff_derivWithin_normalizedSpeed_eq_zero {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hc : ContDiffOn ℝ 2 c I) (hreg : ∀ t ∈ I, derivWithin c I t ≠ 0) :
    IsStraightLineCurve I c ↔ ∀ t ∈ I, derivWithin (normalizedSpeed I c) I t = 0 := by
  rw [isStraightLineCurve_iff_normalizedSpeed_const hI hIn (hc.of_le one_le_two) hreg]
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hns_diff : DifferentiableOn ℝ (normalizedSpeed I c) I :=
    (contDiffOn_normalizedSpeed hI hIn hc hreg).differentiableOn one_ne_zero
  constructor
  · rintro ⟨u₀, hu₀⟩ t ht
    exact ((hasDerivWithinAt_const t I u₀).congr
      (fun τ hτ ↦ hu₀ τ hτ) (hu₀ t ht)).derivWithin (hu t ht)
  · intro hzero
    obtain ⟨t₀, ht₀⟩ := hIn.nonempty
    exact ⟨normalizedSpeed I c t₀, fun t ht ↦ eq_of_derivWithin_eq_zero hI hns_diff hzero ht₀ ht⟩

/-- A regular $C^2$ curve $c$ on a nondegenerate interval $I$ is an oriented straight-line curve
if and only if its Euclidean curvature vector vanishes identically on $I$. -/
theorem isStraightLineCurve_iff_euclideanCurvatureVec_eq_zero {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) {c : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hc : ContDiffOn ℝ 2 c I) (hreg : ∀ t ∈ I, derivWithin c I t ≠ 0) :
    IsStraightLineCurve I c ↔ ∀ t ∈ I, euclideanCurvatureVec I c t = 0 := by
  rw [isStraightLineCurve_iff_derivWithin_normalizedSpeed_eq_zero hI hIn hc hreg]
  exact forall₂_congr fun t ht ↦ (euclideanCurvatureVec_eq_zero_iff (hreg t ht)).symm

end ArcLengthAndStraightLines

/-! ### First variation of arc length and variational geodesic characterization -/

section VariationalGeodesics

/-- A curve $\gamma$ on $I$ is a geodesic along $M$ if its normalized speed vector field is
parallel along $\gamma$ in the covariant-derivative sense. -/
def IsGeodesicAlong {ν : ℕ} (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  IsCovariantParallelAlong M I γ (normalizedSpeed I γ)

/-- Definitional unfolding of `IsGeodesicAlong`. -/
theorem isGeodesicAlong_def {ν : ℕ} (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsGeodesicAlong M I γ ↔ IsCovariantParallelAlong M I γ (normalizedSpeed I γ) := by
  rfl

/-- For a regular $C^2$ curve $\gamma$ mapping a nondegenerate interval $I$ into $M$, being a
geodesic along $M$ is equivalent to vanishing of the covariant derivative of `normalizedSpeed I γ`
at every point of $I$. -/
theorem isGeodesicAlong_iff_covariantDerivAlong_eq_zero {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I) (hγM : Set.MapsTo γ I M)
    (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) :
    IsGeodesicAlong M I γ ↔
      ∀ t ∈ I, covariantDerivAlong M I γ (normalizedSpeed I γ) t = 0 := by
  rw [isGeodesicAlong_def, isCovariantParallelAlong_def]
  have hdiff : DifferentiableOn ℝ (normalizedSpeed I γ) I :=
    (contDiffOn_normalizedSpeed hI hIn hγ hreg).differentiableOn one_ne_zero
  have htan : IsTangentFieldAlong M I γ (normalizedSpeed I γ) :=
    isTangentFieldAlong_iff.mpr fun t ht ↦
      normalizedSpeed_mem_tangentSubspace hγM
        ((hγ.of_le one_le_two).differentiableOn one_ne_zero t ht)
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hdiff, htan, h⟩⟩

/-- A $C^2$ fixed-endpoint variation of $\gamma$ on $[a, b]$ in $M$ with parameter radius
$\delta > 0$ is a map $\Gamma : \mathbb{R} \to \mathbb{R} \to \mathbb{R}^\nu$ whose uncurried map
is $C^2$ on $(-\delta, \delta) \times [a, b]$, takes values in $M$, fixes the endpoints
$\gamma(a)$ and $\gamma(b)$, and agrees with $\gamma$ at $\varepsilon = 0$. -/
def IsFixedEndpointVariation {ν : ℕ} (M : Set (EuclideanSpace ℝ (Fin ν))) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (δ : ℝ)
    (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  0 < δ ∧
    ContDiffOn ℝ 2 (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
    (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, Γ ε t ∈ M) ∧
    (∀ ε ∈ Set.Ioo (-δ) δ, Γ ε a = γ a ∧ Γ ε b = γ b) ∧
    ∀ t ∈ Set.Icc a b, Γ 0 t = γ t

/-- Definitional unfolding of `IsFixedEndpointVariation`. -/
theorem isFixedEndpointVariation_def {ν : ℕ} (M : Set (EuclideanSpace ℝ (Fin ν))) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (δ : ℝ)
    (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsFixedEndpointVariation M a b γ δ Γ ↔
      0 < δ ∧
        ContDiffOn ℝ 2 (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
        (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, Γ ε t ∈ M) ∧
        (∀ ε ∈ Set.Ioo (-δ) δ, Γ ε a = γ a ∧ Γ ε b = γ b) ∧
        ∀ t ∈ Set.Icc a b, Γ 0 t = γ t := by
  rfl

private theorem derivWithin_time_eq_fderivWithin {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)}
    (hΓ : IsFixedEndpointVariation M a b γ δ Γ) {ε t : ℝ}
    (hε : ε ∈ Set.Ioo (-δ) δ) (ht : t ∈ Set.Icc a b) :
    derivWithin (Γ ε) (Set.Icc a b) t =
      fderivWithin ℝ (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) (ε, t) (0, 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Icc a b
  have hG_diff := (hΓ.2.1 (ε, t) ⟨hε, ht⟩).differentiableWithinAt two_ne_zero
  have hin : HasDerivWithinAt (fun τ : ℝ ↦ (ε, τ)) (0, 1) (Set.Icc a b) t :=
    (hasDerivWithinAt_const t (Set.Icc a b) ε).prodMk (hasDerivWithinAt_id t (Set.Icc a b))
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (ε, τ)) (Set.Icc a b) S := fun _ hτ ↦ ⟨hε, hτ⟩
  exact (hG_diff.hasFDerivWithinAt.comp_hasDerivWithinAt t hin hmaps).derivWithin
    (uniqueDiffOn_Icc hab t ht)

private theorem deriv_param_zero_eq_fderivWithin {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)}
    (hΓ : IsFixedEndpointVariation M a b γ δ Γ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    deriv (fun ε ↦ Γ ε t) 0 =
      fderivWithin ℝ (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) (0, t) (1, 0) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Icc a b
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
  have hG_diff := (hΓ.2.1 (0, t) ⟨h0, ht⟩).differentiableWithinAt two_ne_zero
  have hin : HasDerivWithinAt (fun ε : ℝ ↦ (ε, t)) (1, 0) (Set.Ioo (-δ) δ) 0 :=
    (hasDerivWithinAt_id 0 (Set.Ioo (-δ) δ)).prodMk
      (hasDerivWithinAt_const 0 (Set.Ioo (-δ) δ) t)
  have hmaps : Set.MapsTo (fun ε : ℝ ↦ (ε, t)) (Set.Ioo (-δ) δ) S := fun _ hε ↦ ⟨hε, ht⟩
  exact ((hG_diff.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hin hmaps).hasDerivAt
    (isOpen_Ioo.mem_nhds h0)).deriv

private theorem contDiffOn_variationField {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)}
    (hΓ : IsFixedEndpointVariation M a b γ δ Γ) :
    ContDiffOn ℝ 1 (fun t ↦ deriv (fun ε ↦ Γ ε t) 0) (Set.Icc a b) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Icc a b
  have hS_ud : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
  have hfderiv : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry Γ) S) S :=
    hΓ.2.1.fderivWithin hS_ud (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  let ev10 : ((ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (1, 0)
  have hin : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc a b) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hmaps : Set.MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc a b) S := fun _ ht ↦ ⟨h0, ht⟩
  exact ((ev10.contDiff.comp_contDiffOn hfderiv).comp hin hmaps).congr
    fun _ ht ↦ deriv_param_zero_eq_fderivWithin hΓ ht

/-- Differentiation of arc length under the integral sign for a $C^2$ fixed-endpoint variation
of a regular curve $\gamma$ on $[a, b]$. -/
theorem hasDerivAt_curveArcLength_variation_integrand {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)} (hΓ : IsFixedEndpointVariation M a b γ δ Γ) :
    HasDerivAt (fun ε ↦ curveArcLength (Set.Icc a b) (Γ ε) a b)
      (∫ t in a..b, deriv (fun ε ↦ ‖derivWithin (Γ ε) (Set.Icc a b) t‖) 0) 0 := by
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Icc a b
  have hS_ud : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
  let ev01 : ((ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (0, 1)
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin ν) :=
    fun p ↦ ev01 (fderivWithin ℝ (Function.uncurry Γ) S p)
  have hW_cd_S : ContDiffOn ℝ 1 W S :=
    ev01.contDiff.comp_contDiffOn
      (hΓ.2.1.fderivWithin hS_ud (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2))
  have hnhds : {p : ℝ × ℝ | W p ≠ 0} ∈ 𝓝ˢ[S] ({(0 : ℝ)} ×ˢ Set.Icc a b) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨ε, t⟩ ⟨hε0, ht⟩
    rw [Set.mem_singleton_iff] at hε0
    subst hε0
    have hW0 : W (0, t) ≠ 0 := by
      change fderivWithin ℝ (Function.uncurry Γ) S (0, t) (0, 1) ≠ 0
      rw [← derivWithin_time_eq_fderivWithin hab hΓ h0 ht,
        derivWithin_congr hΓ.2.2.2.2 (hΓ.2.2.2.2 t ht)]
      exact hreg t ht
    exact (hW_cd_S.continuousOn (0, t) ⟨h0, ht⟩).preimage_mem_nhdsWithin
      (isOpen_compl_singleton.mem_nhds hW0)
  obtain ⟨u, hu_mem, hu_sub⟩ :=
    generalized_tube_lemma_left isCompact_singleton isCompact_Icc hnhds
  rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0)] at hu_mem
  obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhds_iff.mp hu_mem
  let δ₁ : ℝ := min (δ / 2) η
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hΓ.1) hη_pos
  let U₁ : Set ℝ := Set.Ioo (-δ₁) δ₁
  let S₁ : Set (ℝ × ℝ) := U₁ ×ˢ Set.Icc a b
  have hS₁_sub : S₁ ⊆ S := Set.prod_mono_left fun ε hε ↦
    ⟨by linarith [hε.1, min_le_left (δ / 2) η], by linarith [hε.2, min_le_left (δ / 2) η]⟩
  have hW_ne : ∀ p ∈ S₁, W p ≠ 0 := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    refine hu_sub ⟨hball ?_, ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hε.1, min_le_right (δ / 2) η],
      by linarith [hε.2, min_le_right (δ / 2) η]⟩
  let f : ℝ → ℝ → ℝ := fun ε t ↦ ‖derivWithin (Γ ε) (Set.Icc a b) t‖
  have hf_cd_S₁ : ContDiffOn ℝ 1 f.uncurry S₁ :=
    ((hW_cd_S.mono hS₁_sub).norm ℝ hW_ne).congr fun ⟨ε, t⟩ hp ↦
      congrArg norm (derivWithin_time_eq_fderivWithin hab hΓ (hS₁_sub hp).1 hp.2)
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (U₁ ×ˢ [[a, b]]) := by rwa [Set.uIcc_of_le hab.le]
  have h0U₁ : (0 : ℝ) ∈ U₁ := ⟨by linarith, hδ₁_pos⟩
  have hfd_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (isOpen_Ioo.mem_nhds h0U₁) hf_cd
  have hS₁_ud : UniqueDiffOn ℝ S₁ := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have hfd_slice : ∀ t ∈ Set.Icc a b,
      fderiv ℝ (fun ε ↦ f ε t) 0 =
        (fderivWithin ℝ f.uncurry S₁ (0, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro t ht
    have hdiff := (hf_cd_S₁ (0, t) ⟨h0U₁, ht⟩).differentiableWithinAt one_ne_zero
    have hin : HasFDerivWithinAt (fun ε : ℝ ↦ (ε, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) U₁ 0 :=
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivWithinAt.add_const (0, t)).congr
        (fun _ _ ↦ by simp) (by simp)
    have hmaps : Set.MapsTo (fun ε : ℝ ↦ (ε, t)) U₁ S₁ := fun _ hε ↦ ⟨hε, ht⟩
    exact ((hdiff.hasFDerivWithinAt.comp 0 hin hmaps).hasFDerivAt
      (isOpen_Ioo.mem_nhds h0U₁)).fderiv
  have hfd_cont : ContinuousOn (fun t ↦ fderiv ℝ (fun ε ↦ f ε t) 0) (Set.Icc a b) := by
    have h1 : ContinuousOn (fderivWithin ℝ f.uncurry S₁) S₁ :=
      (hf_cd_S₁.fderivWithin hS₁_ud (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn
    let compInl : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
    have hin : ContinuousOn (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc a b) :=
      continuousOn_const.prodMk continuousOn_id
    have hmaps : Set.MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc a b) S₁ := fun _ ht ↦ ⟨h0U₁, ht⟩
    exact (compInl.continuous.comp_continuousOn (h1.comp hin hmaps)).congr hfd_slice
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hd := hfd_int.hasDerivAt
  have heval : (∫ t in a..b, fderiv ℝ (fun ε ↦ f ε t) 0) 1 =
      ∫ t in a..b, deriv (fun ε ↦ f ε t) 0 := by
    change ev1 (∫ t in a..b, fderiv ℝ (fun ε ↦ f ε t) 0) = _
    rw [← ev1.intervalIntegral_comp_comm (hfd_cont.intervalIntegrable_of_Icc hab.le)]
    rfl
  rwa [heval] at hd

/-- Pointwise variation of speed: for a $C^2$ fixed-endpoint variation $\Gamma$ of a regular curve
$\gamma$ on $[a, b]$, the $\varepsilon$-derivative of $\|\Gamma_\varepsilon'(t)\|$ at
$\varepsilon = 0$ equals the inner product of the $t$-derivative of the variation vector field
with the normalized speed of $\gamma$. -/
theorem deriv_norm_derivWithin_variation_zero {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)} (hΓ : IsFixedEndpointVariation M a b γ δ Γ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    deriv (fun ε ↦ ‖derivWithin (Γ ε) (Set.Icc a b) t‖) 0 =
      ⟪derivWithin (fun τ ↦ deriv (fun ε ↦ Γ ε τ) 0) (Set.Icc a b) t,
        normalizedSpeed (Set.Icc a b) γ t⟫_ℝ := by
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.Icc a b
  have hS_ud : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
  have hfderiv : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry Γ) S) S :=
    hΓ.2.1.fderivWithin hS_ud (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  have hfd_diff := (hfderiv (0, t) ⟨h0, ht⟩).differentiableWithinAt one_ne_zero
  let ev01 : ((ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (0, 1)
  have hin_ε : HasDerivWithinAt (fun ε : ℝ ↦ (ε, t)) (1, 0) (Set.Ioo (-δ) δ) 0 :=
    (hasDerivWithinAt_id 0 (Set.Ioo (-δ) δ)).prodMk
      (hasDerivWithinAt_const 0 (Set.Ioo (-δ) δ) t)
  have hmaps_ε : Set.MapsTo (fun ε : ℝ ↦ (ε, t)) (Set.Ioo (-δ) δ) S := fun _ hε ↦ ⟨hε, ht⟩
  have hd_fd_ε := (hfd_diff.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hin_ε hmaps_ε).hasDerivAt
    (isOpen_Ioo.mem_nhds h0)
  have hd_W_ε : HasDerivAt (fun ε ↦ derivWithin (Γ ε) (Set.Icc a b) t)
      (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry Γ) S) S (0, t) (1, 0) (0, 1)) 0 := by
    refine (ev01.hasFDerivAt.comp_hasDerivAt 0 hd_fd_ε).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0] with ε hε
    exact derivWithin_time_eq_fderivWithin hab hΓ hε ht
  let ev10 : ((ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (1, 0)
  have hin_τ : HasDerivWithinAt (fun τ : ℝ ↦ ((0 : ℝ), τ)) (0, 1) (Set.Icc a b) t :=
    (hasDerivWithinAt_const t (Set.Icc a b) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Set.Icc a b))
  have hmaps_τ : Set.MapsTo (fun τ : ℝ ↦ ((0 : ℝ), τ)) (Set.Icc a b) S := fun _ hτ ↦ ⟨h0, hτ⟩
  have hd_fd_τ := hfd_diff.hasFDerivWithinAt.comp_hasDerivWithinAt t hin_τ hmaps_τ
  have hd_V_τ : derivWithin (fun τ ↦ deriv (fun ε ↦ Γ ε τ) 0) (Set.Icc a b) t =
      fderivWithin ℝ (fderivWithin ℝ (Function.uncurry Γ) S) S (0, t) (0, 1) (1, 0) :=
    ((ev10.hasFDerivAt.comp_hasDerivWithinAt t hd_fd_τ).congr
      (fun _ hτ ↦ deriv_param_zero_eq_fderivWithin hΓ hτ)
      (deriv_param_zero_eq_fderivWithin hΓ ht)).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hmem_cl : ((0 : ℝ), t) ∈ closure (interior S) := by
    rw [interior_prod_eq, isOpen_Ioo.interior_eq, interior_Icc, closure_prod_eq,
      closure_Ioo (by linarith [hΓ.1] : -δ ≠ δ), closure_Ioo hab.ne]
    exact ⟨Set.Ioo_subset_Icc_self h0, ht⟩
  have hsymm : IsSymmSndFDerivWithinAt ℝ (Function.uncurry Γ) S (0, t) :=
    (hΓ.2.1 (0, t) ⟨h0, ht⟩).isSymmSndFDerivWithinAt (by simp) hS_ud hmem_cl ⟨h0, ht⟩
  have hmixed : fderivWithin ℝ (fderivWithin ℝ (Function.uncurry Γ) S) S (0, t) (1, 0) (0, 1) =
      derivWithin (fun τ ↦ deriv (fun ε ↦ Γ ε τ) 0) (Set.Icc a b) t :=
    (hsymm.eq (1, 0) (0, 1)).trans hd_V_τ.symm
  rw [hmixed] at hd_W_ε
  have hbase_eq : derivWithin (Γ 0) (Set.Icc a b) t = derivWithin γ (Set.Icc a b) t :=
    derivWithin_congr hΓ.2.2.2.2 (hΓ.2.2.2.2 t ht)
  have hnorm_deriv := hasDerivAt_norm_of_ne_zero hd_W_ε (hbase_eq.symm ▸ hreg t ht)
  rw [hbase_eq, ← normalizedSpeed_apply] at hnorm_deriv
  exact hnorm_deriv.deriv

/-- First variation of arc length in velocity-inner-product form for a $C^2$ fixed-endpoint
variation $\Gamma$ of a regular curve $\gamma$ on $[a, b]$. -/
theorem hasDerivAt_curveArcLength_inner_normalizedSpeed {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)} (hΓ : IsFixedEndpointVariation M a b γ δ Γ) :
    HasDerivAt (fun ε ↦ curveArcLength (Set.Icc a b) (Γ ε) a b)
      (∫ t in a..b,
        ⟪derivWithin (fun τ ↦ deriv (fun ε ↦ Γ ε τ) 0) (Set.Icc a b) t,
          normalizedSpeed (Set.Icc a b) γ t⟫_ℝ) 0 := by
  have hd := hasDerivAt_curveArcLength_variation_integrand hab hreg hΓ
  rwa [intervalIntegral.integral_congr fun t ht ↦
    deriv_norm_derivWithin_variation_zero hab hreg hΓ ((Set.uIcc_of_le hab.le).symm ▸ ht)] at hd

/-- Integration-by-parts identity for the first variation of arc length under a $C^2$
fixed-endpoint variation $\Gamma$ of a regular curve $\gamma$ on $[a, b]$. -/
theorem integral_deriv_norm_derivWithin_eq_neg_integral_inner {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)} (hΓ : IsFixedEndpointVariation M a b γ δ Γ) :
    (∫ t in a..b, deriv (fun ε ↦ ‖derivWithin (Γ ε) (Set.Icc a b) t‖) 0) =
      -∫ t in a..b,
        ⟪deriv (fun ε ↦ Γ ε t) 0,
          derivWithin (normalizedSpeed (Set.Icc a b) γ) (Set.Icc a b) t⟫_ℝ := by
  have hIcc_nt : (Set.Icc a b).Nontrivial :=
    ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab.ne⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
  have hγ : ContDiffOn ℝ 2 γ (Set.Icc a b) :=
    (hΓ.2.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (show Set.MapsTo (fun t ↦ ((0 : ℝ), t)) (Set.Icc a b) _ from fun _ ht ↦ ⟨h0, ht⟩)).congr
      fun t ht ↦ (hΓ.2.2.2.2 t ht).symm
  let V : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦ deriv (fun ε ↦ Γ ε t) 0
  let N : ℝ → EuclideanSpace ℝ (Fin ν) := normalizedSpeed (Set.Icc a b) γ
  have hV_cd : ContDiffOn ℝ 1 V (Set.Icc a b) := contDiffOn_variationField hab hΓ
  have hN_cd : ContDiffOn ℝ 1 N (Set.Icc a b) :=
    contDiffOn_normalizedSpeed Set.ordConnected_Icc hIcc_nt hγ hreg
  have hVa : V a = 0 := ((hasDerivAt_const 0 (γ a)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun ε hε ↦ (hΓ.2.2.2.1 ε hε).1)).deriv
  have hVb : V b = 0 := ((hasDerivAt_const 0 (γ b)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun ε hε ↦ (hΓ.2.2.2.1 ε hε).2)).deriv
  let f₁ : ℝ → ℝ := fun t ↦ ⟪V t, derivWithin N (Set.Icc a b) t⟫_ℝ
  let f₂ : ℝ → ℝ := fun t ↦ ⟪derivWithin V (Set.Icc a b) t, N t⟫_ℝ
  have hf₁_int : IntervalIntegrable f₁ MeasureTheory.volume a b :=
    (hV_cd.continuousOn.inner ((hN_cd.derivWithin (uniqueDiffOn_Icc hab)
      (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn)).intervalIntegrable_of_Icc hab.le
  have hf₂_int : IntervalIntegrable f₂ MeasureTheory.volume a b :=
    (((hV_cd.derivWithin (uniqueDiffOn_Icc hab)
      (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn).inner
      hN_cd.continuousOn).intervalIntegrable_of_Icc hab.le
  have hφ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun τ ↦ ⟪V τ, N τ⟫_ℝ) (f₁ t + f₂ t) t := by
    intro t ht
    have htIcc := Set.Ioo_subset_Icc_self ht
    exact (((hV_cd.differentiableOn one_ne_zero t htIcc).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).inner ℝ
      (((hN_cd.differentiableOn one_ne_zero t htIcc).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
  have hsum_zero : ∫ t in a..b, (f₁ t + f₂ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hV_cd.continuousOn.inner hN_cd.continuousOn) hφ_deriv (hf₁_int.add hf₂_int)]
    simp [hVa, hVb]
  rw [intervalIntegral.integral_add hf₁_int hf₂_int] at hsum_zero
  rw [intervalIntegral.integral_congr fun t ht ↦
    deriv_norm_derivWithin_variation_zero hab hreg hΓ ((Set.uIcc_of_le hab.le).symm ▸ ht)]
  linarith

/-- First variation of arc length after integration by parts for a $C^2$ fixed-endpoint variation
$\Gamma$ of a regular curve $\gamma$ on $[a, b]$. -/
theorem hasDerivAt_curveArcLength_neg_integral_inner {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {a b δ : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0)
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)} (hΓ : IsFixedEndpointVariation M a b γ δ Γ) :
    HasDerivAt (fun ε ↦ curveArcLength (Set.Icc a b) (Γ ε) a b)
      (-∫ t in a..b,
        ⟪deriv (fun ε ↦ Γ ε t) 0,
          derivWithin (normalizedSpeed (Set.Icc a b) γ) (Set.Icc a b) t⟫_ℝ) 0 := by
  have hd := hasDerivAt_curveArcLength_variation_integrand hab hreg hΓ
  rwa [integral_deriv_norm_derivWithin_eq_neg_integral_inner hab hreg hΓ] at hd

/-- Along a $C^1$ curve $\gamma$ mapping a nondegenerate interval $I$ into an embedded $C^2$
submanifold $M \subset \mathbb{R}^\nu$, projecting any continuous ambient vector field $f$ onto
$T_{\gamma(t)} M$ yields a continuous vector field on $I$. -/
theorem continuousOn_tangentProj_apply {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I) (hγM : Set.MapsTo γ I M)
    {f : ℝ → EuclideanSpace ℝ (Fin ν)} (hf : ContinuousOn f I) :
    ContinuousOn (fun t ↦ tangentProj M γ t (f t)) I := by
  intro s hs
  obtain ⟨a₁, b₁, e, ha₁, hb₁, -, -, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM hs
  obtain ⟨he_cd, he_frame⟩ := (isMovingFrame_def _ _ _ _ _).mp he
  let J : Set ℝ := I ∩ Set.Ioo a₁ b₁
  have hproj_eq : ∀ t ∈ J,
      tangentProj M γ t (f t) =
        ∑ i : Fin n, (∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, f t⟫_ℝ) • e i t := by
    intro t ht
    obtain ⟨he_mem, hli, hspan⟩ := he_frame t ht
    let w : EuclideanSpace ℝ (Fin ν) :=
      ∑ i : Fin n, (∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, f t⟫_ℝ) • e i t
    have hw_mem : w ∈ tangentSubspace M (γ t) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he_mem i)
    have horth : f t - w ∈ (tangentSubspace M (γ t))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← hspan] at hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        have hvec : (frameMetric e t *ᵥ (invFrameMetric e t *ᵥ fun j ↦ ⟪e j t, f t⟫_ℝ)) k =
            ⟪e k t, f t⟫_ℝ := by
          rw [Matrix.mulVec_mulVec, frameMetric_mul_invFrameMetric hli, Matrix.one_mulVec]
        have hk : ⟪e k t, w⟫_ℝ = ⟪e k t, f t⟫_ℝ := by
          simp only [w, inner_sum, inner_smul_right]
          rw [← hvec]
          simp only [Matrix.mulVec, dotProduct, frameMetric_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [inner_sub_right, hk, sub_self]
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
    have hzero : tangentProj M γ t (f t - w) = 0 := tangentProj_eq_zero_iff.mpr horth
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.trans (tangentProj_of_mem hw_mem)
  have hinv := continuousOn_matrix_iff.mp (contDiffOn_invFrameMetric he).continuousOn
  have hfJ : ContinuousOn f J := hf.mono Set.inter_subset_left
  have hcont_rhs : ContDiffOn ℝ 0
      (fun t ↦ ∑ i : Fin n, (∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, f t⟫_ℝ) • e i t) J :=
    ContDiffOn.sum fun i _ ↦
      (ContDiffOn.sum fun j _ ↦
        (contDiffOn_zero.mpr (hinv i j)).mul
          (contDiffOn_zero.mpr (((he_cd j).continuousOn).inner hfJ))).smul
      (contDiffOn_zero.mpr (he_cd i).continuousOn)
  exact (((contDiffOn_zero.mp hcont_rhs).congr hproj_eq) s ⟨hs, ha₁, hb₁⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioo_mem_nhds ha₁ hb₁)))

/-- Bidirectional variational characterization of geodesics on an embedded $C^2$ submanifold
$M \subset \mathbb{R}^\nu$: a regular $C^2$ curve $\gamma : [a, b] \to M$ is a geodesic along $M$
if and only if its arc length is stationary at $\varepsilon = 0$ along every $C^2$ fixed-endpoint
variation of $\gamma$ in $M$. -/
theorem isGeodesicAlong_Icc_iff_stationary_length {ν n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {a b : ℝ} (hab : a < b) {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hγ : ContDiffOn ℝ 2 γ (Set.Icc a b)) (hγM : Set.MapsTo γ (Set.Icc a b) M)
    (hreg : ∀ t ∈ Set.Icc a b, derivWithin γ (Set.Icc a b) t ≠ 0) :
    IsGeodesicAlong M (Set.Icc a b) γ ↔
      ∀ (δ : ℝ) (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν)),
        IsFixedEndpointVariation M a b γ δ Γ →
          HasDerivAt (fun ε ↦ curveArcLength (Set.Icc a b) (Γ ε) a b) 0 0 := by
  have hIcc_nt : (Set.Icc a b).Nontrivial :=
    ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab.ne⟩
  let N : ℝ → EuclideanSpace ℝ (Fin ν) := normalizedSpeed (Set.Icc a b) γ
  constructor
  · intro hgeo δ Γ hΓ
    have hd := hasDerivAt_curveArcLength_neg_integral_inner hab hreg hΓ
    have horth := (isCovariantParallelAlong_iff_derivWithin_orthogonal.mp hgeo).2.2
    have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hΓ.1], hΓ.1⟩
    have hcongr :
        (∫ t in a..b, ⟪deriv (fun ε ↦ Γ ε t) 0, derivWithin N (Set.Icc a b) t⟫_ℝ) =
          ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc a b := (Set.uIcc_of_le hab.le).symm ▸ ht
      have hmaps : Set.MapsTo (fun ε : ℝ ↦ (ε, t)) (Set.Ioo (-δ) δ)
          (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) := fun _ hε ↦ ⟨hε, htIcc⟩
      have hslice_diff : DifferentiableWithinAt ℝ (fun ε ↦ Γ ε t) (Set.Ioo (-δ) δ) 0 :=
        (hΓ.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps).differentiableOn
          two_ne_zero 0 h0
      have hV_tan : deriv (fun ε ↦ Γ ε t) 0 ∈ tangentSubspace M (γ t) := by
        have hmem :=
          derivWithin_mem_tangentSubspace (fun ε hε ↦ hΓ.2.2.1 ε hε t htIcc) hslice_diff
        rwa [derivWithin_of_isOpen isOpen_Ioo h0, hΓ.2.2.2.2 t htIcc] at hmem
      rw [real_inner_comm]
      exact horth t htIcc _ hV_tan
    rwa [hcongr, intervalIntegral.integral_zero, neg_zero] at hd
  · intro hstat
    rw [isGeodesicAlong_iff_covariantDerivAlong_eq_zero Set.ordConnected_Icc hIcc_nt hγ hγM hreg]
    by_contra hnot
    obtain ⟨s₀, hs₀, hDs₀⟩ :
        ∃ s₀ ∈ Set.Icc a b, covariantDerivAlong M (Set.Icc a b) γ N s₀ ≠ 0 := by
      simpa only [not_forall, exists_prop] using hnot
    have hN_cd : ContDiffOn ℝ 1 N (Set.Icc a b) :=
      contDiffOn_normalizedSpeed Set.ordConnected_Icc hIcc_nt hγ hreg
    have hdN_cont : ContinuousOn (derivWithin N (Set.Icc a b)) (Set.Icc a b) :=
      (hN_cd.derivWithin (uniqueDiffOn_Icc hab)
        (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn
    let D : ℝ → EuclideanSpace ℝ (Fin ν) := covariantDerivAlong M (Set.Icc a b) γ N
    have hD_cont : ContinuousOn D (Set.Icc a b) :=
      (continuousOn_tangentProj_apply hM Set.ordConnected_Icc hIcc_nt (hγ.of_le one_le_two) hγM
        hdN_cont).congr fun t _ ↦ covariantDerivAlong_def M (Set.Icc a b) γ N t
    obtain ⟨t₀, ht₀, hDt₀⟩ : ∃ t₀ ∈ Set.Ioo a b, D t₀ ≠ 0 := by
      by_contra hall
      have hzero_Ioo : ∀ t ∈ Set.Ioo a b, D t = 0 := by simpa using hall
      have hs₀_cl : s₀ ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
      have hne_bot := mem_closure_iff_nhdsWithin_neBot.mp hs₀_cl
      have htend1 : Filter.Tendsto D (𝓝[Set.Ioo a b] s₀) (𝓝 (D s₀)) :=
        ((hD_cont s₀ hs₀).mono Set.Ioo_subset_Icc_self).tendsto
      have htend0 : Filter.Tendsto D (𝓝[Set.Ioo a b] s₀) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
          fun t ht ↦ (hzero_Ioo t ht).symm)
      exact hDs₀ (tendsto_nhds_unique htend1 htend0)
    have ht₀_Icc : t₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht₀
    obtain ⟨U, W, ψ, coords, hU_open, hW_open, hγt₀W, hψ_cd, hcoords_cd, hMW, hU_inv, hframe⟩ :=
      exists_localParametrization_of_isEmbeddedSubmanifold hM (hγM ht₀_Icc)
    have hu₀U : coords (γ t₀) ∈ U := (hMW (γ t₀) ⟨hγM ht₀_Icc, hγt₀W⟩).1
    have hDt₀_span : D t₀ ∈ Submodule.span ℝ
        (Set.range fun i : Fin n ↦ fderiv ℝ ψ (coords (γ t₀)) (Pi.single i 1)) := by
      rw [(hframe (coords (γ t₀)) hu₀U).2, (hMW (γ t₀) ⟨hγM ht₀_Icc, hγt₀W⟩).2]
      exact covariantDerivAlong_mem M (Set.Icc a b) γ N t₀
    obtain ⟨c, hc_eq⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hDt₀_span
    let w₀ : Fin n → ℝ := ∑ i : Fin n, c i • Pi.single i (1 : ℝ)
    have hpos_t₀ : 0 < ⟪fderiv ℝ ψ (coords (γ t₀)) w₀, derivWithin N (Set.Icc a b) t₀⟫_ℝ := by
      have hψw₀ : fderiv ℝ ψ (coords (γ t₀)) w₀ = D t₀ := by
        simpa only [w₀, map_sum, map_smul] using hc_eq
      rw [hψw₀, ← inner_tangentProj_right (covariantDerivAlong_mem M (Set.Icc a b) γ N t₀),
        ← covariantDerivAlong_def, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hDt₀)
    -- Single neighborhood extraction around t₀ inside (a, b) where γ(t) ∈ W and ⟪Y(t), N'(t)⟫ > 0
    let Y : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦ fderiv ℝ ψ (coords (γ t)) w₀
    let g_in : ℝ → ℝ := fun t ↦ ⟪Y t, derivWithin N (Set.Icc a b) t⟫_ℝ
    have hY_ca : ContinuousAt Y t₀ := by
      have hfderiv_ψ := hψ_cd.fderivWithin hU_open.uniqueDiffOn
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
      let evw₀ : ((Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin ν)) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
        ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) w₀
      have hvec_ca : ContinuousAt (fun u ↦ fderiv ℝ ψ u w₀) (coords (γ t₀)) :=
        ((evw₀.continuous.comp_continuousOn hfderiv_ψ.continuousOn).congr fun u hu ↦ by
          simp [evw₀, fderivWithin_of_isOpen hU_open hu]).continuousAt (hU_open.mem_nhds hu₀U)
      have hγ_ca : ContinuousAt γ t₀ :=
        (hγ.continuousOn t₀ ht₀_Icc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      have hc_ca : ContinuousAt (fun t ↦ coords (γ t)) t₀ :=
        ContinuousAt.comp (hcoords_cd.continuousOn.continuousAt (hW_open.mem_nhds hγt₀W)) hγ_ca
      exact ContinuousAt.comp (f := fun t ↦ coords (γ t)) hvec_ca hc_ca
    have hg_ca : ContinuousAt g_in t₀ :=
      hY_ca.inner ((hdN_cont t₀ ht₀_Icc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
    have hgood_nhds : {t : ℝ | t ∈ Set.Ioo a b ∧ γ t ∈ W ∧ 0 < g_in t} ∈ 𝓝 t₀ := by
      have hγ_ca : ContinuousAt γ t₀ :=
        (hγ.continuousOn t₀ ht₀_Icc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      exact Filter.inter_mem (Ioo_mem_nhds ht₀.1 ht₀.2)
        (Filter.inter_mem (hγ_ca.preimage_mem_nhds (hW_open.mem_nhds hγt₀W))
          (hg_ca.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos_t₀)))
    obtain ⟨ρ, hρ_pos, hρ_good⟩ := Metric.mem_nhds_iff.mp hgood_nhds
    let r : ℝ := ρ / 2
    have hr_pos : 0 < r := half_pos hρ_pos
    have hgood_Icc : ∀ t ∈ Set.Icc (t₀ - r) (t₀ + r),
        t ∈ Set.Ioo a b ∧ γ t ∈ W ∧ 0 < g_in t := by
      intro t ht
      apply hρ_good
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [r] at ht; linarith [ht.1], by dsimp [r] at ht; linarith [ht.2]⟩
    have ha_t₁ : a < t₀ - r := (hgood_Icc (t₀ - r) ⟨le_rfl, by linarith⟩).1.1
    have ht₂_b : t₀ + r < b := (hgood_Icc (t₀ + r) ⟨by linarith, le_rfl⟩).1.2
    have hsub_Icc : Set.Icc (t₀ - r) (t₀ + r) ⊆ Set.Icc a b :=
      fun t ht ↦ Set.Ioo_subset_Icc_self (hgood_Icc t ht).1
    let χ : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have hχ_t₀ : χ t₀ = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [χ]; linarith))
    let Φ : ℝ × ℝ → (Fin n → ℝ) := fun p ↦ coords (γ p.2) + (p.1 * χ p.2) • w₀
    have hΦ_cd_Ioo : ContDiffOn ℝ 2 Φ (Set.univ ×ˢ Set.Ioo (t₀ - r) (t₀ + r)) := by
      have hmaps1 : Set.MapsTo Prod.snd ((Set.univ : Set ℝ) ×ˢ Set.Ioo (t₀ - r) (t₀ + r))
          (Set.Icc a b) := fun _ hp ↦ hsub_Icc (Set.Ioo_subset_Icc_self hp.2)
      have hmaps2 : Set.MapsTo (fun p : ℝ × ℝ ↦ γ p.2)
          (Set.univ ×ˢ Set.Ioo (t₀ - r) (t₀ + r)) W :=
        fun _ hp ↦ (hgood_Icc _ (Set.Ioo_subset_Icc_self hp.2)).2.1
      exact (hcoords_cd.comp (hγ.comp contDiffOn_snd hmaps1) hmaps2).add
        ((contDiff_fst.mul (χ.contDiff.comp contDiff_snd)).smul contDiff_const).contDiffOn
    have hΦ_cont : ContinuousOn Φ (Set.univ ×ˢ Set.Icc (t₀ - r) (t₀ + r)) := by
      have hmaps1 : Set.MapsTo Prod.snd ((Set.univ : Set ℝ) ×ˢ Set.Icc (t₀ - r) (t₀ + r))
          (Set.Icc (t₀ - r) (t₀ + r)) := fun _ hp ↦ hp.2
      have hmaps2 : Set.MapsTo (fun p : ℝ × ℝ ↦ γ p.2)
          (Set.univ ×ˢ Set.Icc (t₀ - r) (t₀ + r)) W := fun _ hp ↦ (hgood_Icc _ hp.2).2.1
      have hc_p := hcoords_cd.continuousOn.comp
        ((hγ.continuousOn.mono hsub_Icc).comp continuousOn_snd hmaps1) hmaps2
      exact hc_p.add ((continuous_fst.mul
        (χ.continuous.comp continuous_snd)).smul continuous_const).continuousOn
    have hΦ_nhds : Φ ⁻¹' U ∈
        𝓝ˢ[Set.univ ×ˢ Set.Icc (t₀ - r) (t₀ + r)] ({(0 : ℝ)} ×ˢ Set.Icc (t₀ - r) (t₀ + r)) := by
      rw [mem_nhdsSetWithin_iff_forall]
      rintro ⟨ε, t⟩ ⟨hε0, ht⟩
      rw [Set.mem_singleton_iff] at hε0
      subst hε0
      have hΦ0 : Φ (0, t) ∈ U := by
        simpa [Φ] using (hMW (γ t) ⟨hγM (hsub_Icc ht), (hgood_Icc t ht).2.1⟩).1
      exact (hΦ_cont (0, t) ⟨Set.mem_univ 0, ht⟩).preimage_mem_nhdsWithin (hU_open.mem_nhds hΦ0)
    obtain ⟨u_δ, hu_δ_mem, hu_δ_sub⟩ :=
      generalized_tube_lemma_left isCompact_singleton isCompact_Icc hΦ_nhds
    rw [nhdsSetWithin_singleton, nhdsWithin_univ] at hu_δ_mem
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hu_δ_mem
    have hΦ_U : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc (t₀ - r) (t₀ + r), Φ (ε, t) ∈ U := by
      intro ε hε t ht
      refine hu_δ_sub ⟨hδ_ball ?_, ht⟩
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    let I_in : Set ℝ := Set.Ioo (t₀ - r) (t₀ + r)
    let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin ν) :=
      fun ε t ↦ if t ∈ I_in then ψ (Φ (ε, t)) else γ t
    have hΓ_var : IsFixedEndpointVariation M a b γ δ Γ := by
      refine ⟨hδ_pos, ?_, ?_, ?_, ?_⟩
      · intro ⟨ε₀, τ₀⟩ hp₀
        by_cases hτ₀_in : τ₀ ∈ I_in
        · let O₁ : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ I_in
          have hO₁_open : IsOpen O₁ := isOpen_Ioo.prod isOpen_Ioo
          have hmaps_O₁ : Set.MapsTo Φ O₁ U :=
            fun p hp ↦ hΦ_U p.1 hp.1 p.2 (Set.Ioo_subset_Icc_self hp.2)
          have hca : ContDiffAt ℝ 2 (fun p ↦ ψ (Φ p)) (ε₀, τ₀) :=
            (hψ_cd.comp (hΦ_cd_Ioo.mono (Set.prod_mono_left (Set.subset_univ _)))
              hmaps_O₁).contDiffAt (hO₁_open.mem_nhds ⟨hp₀.1, hτ₀_in⟩)
          have hev : Function.uncurry Γ =ᶠ[𝓝 (ε₀, τ₀)] fun p ↦ ψ (Φ p) := by
            filter_upwards [hO₁_open.mem_nhds ⟨hp₀.1, hτ₀_in⟩] with ⟨ε, t⟩ hp
            change (if t ∈ I_in then ψ (Φ (ε, t)) else γ t) = ψ (Φ (ε, t))
            simp only [hp.2, ↓reduceIte]
          exact (hca.congr_of_eventuallyEq hev).contDiffWithinAt
        · let V_out : Set ℝ := Set.Iio (t₀ - r / 2) ∪ Set.Ioi (t₀ + r / 2)
          have hτ₀_out : τ₀ ∈ V_out := by
            have hnot_in : ¬(t₀ - r < τ₀ ∧ τ₀ < t₀ + r) := hτ₀_in
            rcases not_and_or.mp hnot_in with hle | hge
            · exact Or.inl (show τ₀ < t₀ - r / 2 by linarith [not_lt.mp hle])
            · exact Or.inr (show t₀ + r / 2 < τ₀ by linarith [not_lt.mp hge])
          have hγ_snd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ γ p.2)
              (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
            hγ.comp contDiffOn_snd
              (show Set.MapsTo Prod.snd (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) (Set.Icc a b) from
                fun _ hp ↦ hp.2)
          have hev : Function.uncurry Γ =ᶠ[𝓝[Set.Ioo (-δ) δ ×ˢ Set.Icc a b] (ε₀, τ₀)]
              fun p ↦ γ p.2 := by
            have hmem : (Set.univ ×ˢ V_out) ∈ 𝓝 (ε₀, τ₀) :=
              (isOpen_univ.prod (isOpen_Iio.union isOpen_Ioi)).mem_nhds
                ⟨Set.mem_univ ε₀, hτ₀_out⟩
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with ⟨ε, t⟩ hpS hpV
            change (if t ∈ I_in then ψ (Φ (ε, t)) else γ t) = γ t
            split_ifs with ht_in
            · have hdist : r / 2 ≤ dist t t₀ := by
                rw [Real.dist_eq]
                rcases hpV.2 with hlt | hgt
                · have hlt' : t < t₀ - r / 2 := hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have hgt' : t₀ + r / 2 < t := hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hχ0 : χ t = 0 := χ.zero_of_le_dist hdist
              have hΦ_eq : Φ (ε, t) = coords (γ t) := by simp [Φ, hχ0]
              rw [hΦ_eq]
              exact (hMW (γ t) ⟨hγM hpS.2, (hgood_Icc t (Set.Ioo_subset_Icc_self ht_in)).2.1⟩).2
            · rfl
          have hpt : Function.uncurry Γ (ε₀, τ₀) = γ τ₀ := by
            change (if τ₀ ∈ I_in then ψ (Φ (ε₀, τ₀)) else γ τ₀) = γ τ₀
            simp only [hτ₀_in, ↓reduceIte]
          exact (hγ_snd (ε₀, τ₀) hp₀).congr_of_eventuallyEq hev hpt
      · intro ε hε t ht
        dsimp only [Γ]
        split_ifs with ht_in
        · exact (hU_inv (Φ (ε, t)) (hΦ_U ε hε t (Set.Ioo_subset_Icc_self ht_in))).1.1
        · exact hγM ht
      · intro ε _
        have ha_not : a ∉ I_in := fun h ↦ lt_irrefl a (ha_t₁.trans h.1)
        have hb_not : b ∉ I_in := fun h ↦ lt_irrefl b (h.2.trans ht₂_b)
        exact ⟨by simp only [Γ, ha_not, ↓reduceIte], by simp only [Γ, hb_not, ↓reduceIte]⟩
      · intro t ht
        dsimp only [Γ]
        split_ifs with ht_in
        · have hΦ0 : Φ (0, t) = coords (γ t) := by simp [Φ]
          rw [hΦ0]
          exact (hMW (γ t) ⟨hγM ht, (hgood_Icc t (Set.Ioo_subset_Icc_self ht_in)).2.1⟩).2
        · rfl
    let V : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦ deriv (fun ε ↦ Γ ε t) 0
    have hV_eq : ∀ t ∈ Set.Icc a b, V t = if t ∈ I_in then χ t • Y t else 0 := by
      intro t ht
      dsimp only [V]
      split_ifs with ht_in
      · have h0_δ : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
        have hu_t : coords (γ t) ∈ U :=
          (hMW (γ t) ⟨hγM ht, (hgood_Icc t (Set.Ioo_subset_Icc_self ht_in)).2.1⟩).1
        have hΦ0 : Φ (0, t) = coords (γ t) := by simp [Φ]
        have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (coords (γ t))) (Φ (0, t)) := by
          rw [hΦ0]
          exact ((hψ_cd.contDiffAt (hU_open.mem_nhds hu_t)).differentiableAt
            (by decide)).hasFDerivAt
        have hΦ_deriv : HasDerivAt (fun ε ↦ Φ (ε, t)) (χ t • w₀) 0 := by
          simpa [Φ] using
            (((hasDerivAt_id (0 : ℝ)).mul_const (χ t)).smul_const w₀).const_add (coords (γ t))
        have hev : (fun ε ↦ Γ ε t) =ᶠ[𝓝 0] fun ε ↦ ψ (Φ (ε, t)) := by
          filter_upwards [isOpen_Ioo.mem_nhds h0_δ] with ε _
          simp only [Γ, ht_in, ↓reduceIte]
        rw [((hψ_fd.comp_hasDerivAt 0 hΦ_deriv).congr_of_eventuallyEq hev).deriv, map_smul]
      · have hcst : (fun ε ↦ Γ ε t) = fun _ ↦ γ t :=
          funext fun _ ↦ by simp only [Γ, ht_in, ↓reduceIte]
        rw [hcst, deriv_const]
    let F : ℝ → ℝ := fun t ↦ ⟪V t, derivWithin N (Set.Icc a b) t⟫_ℝ
    have hF_cont : ContinuousOn F (Set.Icc a b) :=
      (contDiffOn_variationField hab hΓ_var).continuousOn.inner hdN_cont
    have hF_nn : ∀ t ∈ Set.Icc a b, 0 ≤ F t := by
      intro t ht
      dsimp only [F]
      rw [hV_eq t ht]
      split_ifs with ht_in
      · rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_nonneg (χ.nonneg' t) (hgood_Icc t (Set.Ioo_subset_Icc_self ht_in)).2.2.le
      · simp
    have ht₀_in : t₀ ∈ I_in := ⟨by linarith, by linarith⟩
    have hFt₀_pos : 0 < F t₀ := by
      dsimp only [F]
      rw [hV_eq t₀ ht₀_Icc]
      simp only [ht₀_in, ↓reduceIte, hχ_t₀, one_smul]
      exact hpos_t₀
    have hint_pos : 0 < ∫ t in a..b, F t :=
      intervalIntegral.integral_pos hab hF_cont
        (fun t ht ↦ hF_nn t (Set.Ioc_subset_Icc_self ht)) ⟨t₀, ht₀_Icc, hFt₀_pos⟩
    have heq_zero : -(∫ t in a..b, F t) = 0 :=
      (hasDerivAt_curveArcLength_neg_integral_inner hab hreg hΓ_var).unique (hstat δ Γ hΓ_var)
    linarith

end VariationalGeodesics

/-! ### Reparametrization invariance and constant-speed geodesics -/

section ReparametrizationAndConstantSpeed

/-- Geodesics are invariant under arbitrary regular $C^2$ reparametrizations (both
orientation-preserving and orientation-reversing) between nondegenerate intervals. -/
theorem isGeodesicAlong_comp_of_derivWithin_ne_zero {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I J : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ J) (hφI : Set.MapsTo φ J I)
    (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0)
    (hφ' : ∀ τ ∈ J, derivWithin φ J τ ≠ 0)
    (hgeo : IsGeodesicAlong M I γ) :
    IsGeodesicAlong M J (γ ∘ φ) := by
  have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have hdφ_cont : ContinuousOn (derivWithin φ J) J :=
    (hφ.derivWithin huJ (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 2)).continuousOn
  obtain ⟨sgn, hsgn⟩ :
      ∃ sgn : ℝ, ∀ τ ∈ J, (|derivWithin φ J τ|)⁻¹ * derivWithin φ J τ = sgn := by
    obtain ⟨τ₀, hτ₀⟩ := hJn.nonempty
    have hpre : IsPreconnected J := (Set.OrdConnected.convex hJ).isPreconnected
    rcases lt_or_gt_of_ne (hφ' τ₀ hτ₀) with hneg₀ | hpos₀
    · refine ⟨-1, fun τ hτ ↦ ?_⟩
      have hneg : derivWithin φ J τ < 0 := by
        by_contra hge
        obtain ⟨c, hcJ, hc0⟩ := hpre.intermediate_value₂ hτ₀ hτ hdφ_cont continuousOn_const
          hneg₀.le (lt_of_le_of_ne (not_lt.mp hge) (hφ' τ hτ).symm).le
        exact hφ' c hcJ hc0
      rw [abs_of_neg hneg]
      have hne : derivWithin φ J τ ≠ 0 := hneg.ne
      field_simp
    · refine ⟨1, fun τ hτ ↦ ?_⟩
      have hpos : 0 < derivWithin φ J τ := by
        by_contra hle
        obtain ⟨c, hcJ, hc0⟩ := hpre.intermediate_value₂ hτ hτ₀ hdφ_cont continuousOn_const
          (lt_of_le_of_ne (not_lt.mp hle) (hφ' τ hτ)).le hpos₀.le
        exact hφ' c hcJ hc0
      rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hns_eq : ∀ τ ∈ J, normalizedSpeed J (γ ∘ φ) τ = sgn • normalizedSpeed I γ (φ τ) := by
    intro τ hτ
    have hdγ :=
      ((hγ.of_le one_le_two).differentiableOn one_ne_zero (φ τ) (hφI hτ)).hasDerivWithinAt
    have hdφ := ((hφ.of_le one_le_two).differentiableOn one_ne_zero τ hτ).hasDerivWithinAt
    have hd_comp : derivWithin (γ ∘ φ) J τ = derivWithin φ J τ • derivWithin γ I (φ τ) :=
      (hdγ.scomp τ hdφ hφI).derivWithin (huJ τ hτ)
    rw [normalizedSpeed_apply, hd_comp, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul,
      mul_assoc, mul_comm (‖derivWithin γ I (φ τ)‖)⁻¹, ← mul_assoc, hsgn τ hτ, ← smul_smul,
      ← normalizedSpeed_apply]
  have hN_diff : DifferentiableOn ℝ (normalizedSpeed I γ) I :=
    (contDiffOn_normalizedSpeed hI hIn hγ hreg).differentiableOn one_ne_zero
  obtain ⟨-, hN_tan, hN_orth⟩ := isCovariantParallelAlong_iff_derivWithin_orthogonal.mp hgeo
  rw [isGeodesicAlong_def, isCovariantParallelAlong_iff_derivWithin_orthogonal]
  have hd_ns : ∀ τ ∈ J,
      HasDerivWithinAt (normalizedSpeed J (γ ∘ φ))
        ((sgn * derivWithin φ J τ) • derivWithin (normalizedSpeed I γ) I (φ τ)) J τ := by
    intro τ hτ
    have hdN := (hN_diff (φ τ) (hφI hτ)).hasDerivWithinAt
    have hdφ := ((hφ.of_le one_le_two).differentiableOn one_ne_zero τ hτ).hasDerivWithinAt
    have hsc := (hdN.scomp τ hdφ hφI).const_smul sgn
    rw [smul_smul] at hsc
    exact hsc.congr (fun s hs ↦ hns_eq s hs) (hns_eq τ hτ)
  refine ⟨fun τ hτ ↦ (hd_ns τ hτ).differentiableWithinAt, fun τ hτ ↦ ?_, fun τ hτ w hw ↦ ?_⟩
  · rw [hns_eq τ hτ]
    exact Submodule.smul_mem _ _ (hN_tan (φ τ) (hφI hτ))
  · rw [(hd_ns τ hτ).derivWithin (huJ τ hτ), inner_smul_left, RCLike.conj_to_real,
      hN_orth (φ τ) (hφI hτ) w hw, mul_zero]

/-- If a $C^2$ curve $\gamma$ mapping a nondegenerate interval $I$ into $M$ has vanishing
covariant acceleration $\frac{D\gamma'}{dt}(t) = 0$ everywhere on $I$, then $\gamma$ has constant
Euclidean speed on $I$. -/
theorem covariantDerivAlong_deriv_eq_zero_imp_norm_const {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M)
    (hcov : ∀ t ∈ I, covariantDerivAlong M I γ (derivWithin γ I) t = 0) :
    ∀ s ∈ I, ∀ t ∈ I, ‖derivWithin γ I t‖ = ‖derivWithin γ I s‖ := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  let v : ℝ → EuclideanSpace ℝ (Fin ν) := derivWithin γ I
  have hv_diff : DifferentiableOn ℝ v I :=
    (hγ.derivWithin hu (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero
  have hdf : ∀ τ ∈ I, HasDerivWithinAt (fun r ↦ ‖v r‖ ^ 2) 0 I τ := by
    intro τ hτ
    have hv_tan : v τ ∈ tangentSubspace M (γ τ) :=
      derivWithin_mem_tangentSubspace hγM
        ((hγ.of_le one_le_two).differentiableOn one_ne_zero τ hτ)
    have horth : ⟪v τ, derivWithin v I τ⟫_ℝ = 0 := by
      rw [← inner_tangentProj_right hv_tan, ← covariantDerivAlong_def, hcov τ hτ,
        inner_zero_right]
    simpa [horth] using (hv_diff τ hτ).hasDerivWithinAt.norm_sq
  intro s hs t ht
  exact (sq_eq_sq₀ (norm_nonneg (v t)) (norm_nonneg (v s))).mp
    (eq_of_derivWithin_eq_zero hI (fun τ hτ ↦ (hdf τ hτ).differentiableWithinAt)
      (fun τ hτ ↦ (hdf τ hτ).derivWithin (hu τ hτ)) hs ht)

/-- For a regular $C^2$ curve $\gamma$ mapping a nondegenerate interval $I$ into $M$, the
covariant acceleration $\frac{D\gamma'}{dt}$ vanishes everywhere on $I$ if and only if $\gamma$ is
a geodesic along $M$ with constant Euclidean speed on $I$. -/
theorem covariantDerivAlong_deriv_eq_zero_iff {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) :
    (∀ t ∈ I, covariantDerivAlong M I γ (derivWithin γ I) t = 0) ↔
      IsGeodesicAlong M I γ ∧
        ∀ s ∈ I, ∀ t ∈ I, ‖derivWithin γ I t‖ = ‖derivWithin γ I s‖ := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hv_diff : DifferentiableOn ℝ (derivWithin γ I) I :=
    (hγ.derivWithin hu (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero
  rw [isGeodesicAlong_iff_covariantDerivAlong_eq_zero hI hIn hγ hγM hreg]
  obtain ⟨s₀, hs₀⟩ := hIn.nonempty
  constructor
  · intro hcov
    have hconst := covariantDerivAlong_deriv_eq_zero_imp_norm_const hI hIn hγ hγM hcov
    refine ⟨fun t ht ↦ ?_, hconst⟩
    have hcongr_ns : ∀ τ ∈ I,
        normalizedSpeed I γ τ = (‖derivWithin γ I s₀‖)⁻¹ • derivWithin γ I τ :=
      fun τ hτ ↦ by rw [normalizedSpeed_apply, hconst s₀ hs₀ τ hτ]
    have hd := (((hv_diff t ht).hasDerivWithinAt.const_smul (‖derivWithin γ I s₀‖)⁻¹).congr
      hcongr_ns (hcongr_ns t ht)).derivWithin (hu t ht)
    rw [covariantDerivAlong_def, hd, map_smul, ← covariantDerivAlong_def, hcov t ht, smul_zero]
  · rintro ⟨hgeo_cov, hconst⟩ t ht
    have hns_diff : DifferentiableOn ℝ (normalizedSpeed I γ) I :=
      (contDiffOn_normalizedSpeed hI hIn hγ hreg).differentiableOn one_ne_zero
    have hcongr_v : ∀ τ ∈ I,
        derivWithin γ I τ = ‖derivWithin γ I s₀‖ • normalizedSpeed I γ τ := by
      intro τ hτ
      rw [normalizedSpeed_apply, smul_smul, hconst s₀ hs₀ τ hτ,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hreg s₀ hs₀)), one_smul]
    have hd := (((hns_diff t ht).hasDerivWithinAt.const_smul ‖derivWithin γ I s₀‖).congr
      hcongr_v (hcongr_v t ht)).derivWithin (hu t ht)
    rw [covariantDerivAlong_def, hd, map_smul, ← covariantDerivAlong_def, hgeo_cov t ht,
      smul_zero]

end ReparametrizationAndConstantSpeed

end Papers.arxiv_2510_10247
