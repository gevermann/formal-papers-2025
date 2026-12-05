module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.FluxAndEntropy
public import Papers.arxiv_2508_21427.RadialStateSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial Ansatz, PDE Reduction, and Weak Contour Balance

Formalization of the radial ansatz (`lines 693–708`), quasi-1D PDE reduction
(`\eqref{radsys}`, `lines 785–807`), and weak contour balance law (`\eqref{weak_contour}` on
axis-aligned coordinate rectangles `[t₁, t₂] × [x₁, x₂]`, `lines 842–850`) of Ferdinand Thein and
Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler
Equations with Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Radial ansatz, PDE reduction, and weak contour balance**: `radialVelField`,
  `radialConsMap`, `radialConsMap_radTheta_eq_primToCons`,
  `radialConsMap_mem_consAdmissibleSet_iff`, `consPressure_radialConsMap`,
  `consVelocity_radialConsMap`, `radial_pde_reduction`, `IsWeakRadialBalanceOnRect`,
  `isWeakRadialBalanceOnRect_of_classical`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`:
  - Section 4 (`lines 693–708`): `radialVelField`, `radialConsMap`,
    `radialConsMap_radTheta_eq_primToCons`.
  - Section 4.2 (`lines 785–807`, `\eqref{radsys}`): `radial_pde_reduction`.
  - Section 4.2 (`lines 842–850`, `\eqref{weak_contour}`): `IsWeakRadialBalanceOnRect`,
    `isWeakRadialBalanceOnRect_of_classical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Topology Interval

/-! ### 2. Radial Ansatz, PDE Reduction, and Weak Contour Balance -/

section RadialAnsatzAndPDE

/-- Radially symmetric dimensionless velocity field `(v / √(1 - v²)) • (‖x‖⁻¹ • x)`. -/
noncomputable def radialVelField {d : ℕ} (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := radUFromV v • (‖x‖⁻¹ • x)
theorem radialVelField_def {d : ℕ} :
    (radialVelField (d := d)) = fun v x ↦ radUFromV v • (‖x‖⁻¹ • x) := rfl
@[simp, grind =] theorem radialVelField_apply {d : ℕ} (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialVelField v x = radUFromV v • (‖x‖⁻¹ • x) := rfl

/-- At the origin `x = 0`, `radialVelField v 0 = 0` (`line 708`). -/
theorem radialVelField_zero {d : ℕ} (v : ℝ) :
    radialVelField v (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [radialVelField_apply]

/-- Radial velocity norm `‖radialVelField v x‖ = |radUFromV v|` for `x ≠ 0`. -/
theorem norm_radialVelField {d : ℕ} (v : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialVelField v x‖ = |radUFromV v| := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialVelField_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx, mul_one]

/-- Map lifting a 1D radial conserved state `(a, b)` to a `d`-dimensional conserved state
`((b / ‖x‖) x, a)`. -/
noncomputable def radialConsMap {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → ℝ := Fin.lastCases w.1 (fun j ↦ w.2 * (‖x‖⁻¹ * x j))
theorem radialConsMap_def {d : ℕ} :
    (radialConsMap (d := d)) = fun w x ↦ Fin.lastCases w.1 (fun j ↦ w.2 * (‖x‖⁻¹ * x j)) := rfl
theorem radialConsMap_apply {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    radialConsMap w x i = Fin.lastCases w.1 (fun j ↦ w.2 * (‖x‖⁻¹ * x j)) i := rfl

/-- Energy component of `radialConsMap w x`. -/
theorem radialConsMap_last {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialConsMap w x (Fin.last d) = w.1 := by simp [radialConsMap_apply]

/-- Spatial momentum component `j` of `radialConsMap w x`. -/
theorem radialConsMap_castSucc {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    radialConsMap w x j.castSucc = w.2 * (‖x‖⁻¹ * x j) := by simp [radialConsMap_apply]

/-- Spatial momentum vector of `radialConsMap w x`. -/
theorem momentumVec_radialConsMap {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    momentumVec (radialConsMap w x) = w.2 • (‖x‖⁻¹ • x) := by
  ext j; simp only [momentumVec_apply, radialConsMap_castSucc, PiLp.smul_apply, smul_eq_mul]

/-- Energy component of `radialConsMap w x`. -/
theorem energyComp_radialConsMap {d : ℕ} (w : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    energyComp (radialConsMap w x) = w.1 := by simp only [energyComp_apply, radialConsMap_last]

/-- Exact consistency between 1D `radTheta (p, u)` and multi-D `primToCons` for `x ≠ 0`. -/
theorem radialConsMap_radTheta_eq_primToCons {d : ℕ} (p u : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    radialConsMap (radTheta (p, u)) x = primToCons p (u • (‖x‖⁻¹ • x)) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hunit : ‖u • (‖x‖⁻¹ • x)‖ ^ 2 = u ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx, mul_one, sq_abs]
  have hΓ : lorentzFactor (u • (‖x‖⁻¹ • x)) = Real.sqrt (1 + u ^ 2) := by
    rw [lorentzFactor_apply, hunit]
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [radialConsMap_last, radTheta_fst, primToCons_last, hunit]
  · rw [radialConsMap_castSucc, radTheta_snd, primToCons_castSucc, hΓ, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Compatibility of `radialConsMap`, `radTheta`, and `primToCons` with `radialVelField`. -/
theorem radialConsMap_radTheta_eq_primToCons_radialVelField {d : ℕ} (p v : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    radialConsMap (radTheta (p, radUFromV v)) x = primToCons p (radialVelField v x) := by
  simpa [radialVelField_apply] using radialConsMap_radTheta_eq_primToCons p (radUFromV v) hx

/-- Admissibility equivalence `radialConsMap w x ∈ consAdmissibleSet d ↔ w ∈ radConsSet`
at any nonzero point `x ≠ 0`. -/
theorem radialConsMap_mem_consAdmissibleSet_iff {d : ℕ} (w : ℝ × ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    radialConsMap w x ∈ consAdmissibleSet d ↔ w ∈ radConsSet := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ‖momentumVec (radialConsMap w x)‖ = |w.2| := by
    rw [momentumVec_radialConsMap, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx, mul_one]
  rw [mem_consAdmissibleSet, mem_radConsSet, hnorm, energyComp_radialConsMap]

/-- Recovered multi-D pressure of `radialConsMap w x` equals `(radThetaInv w).1` for `x ≠ 0`. -/
theorem consPressure_radialConsMap {d : ℕ} {w : ℝ × ℝ} (hw : w ∈ radConsSet)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    consPressure (radialConsMap w x) = (radThetaInv w).1 := by
  nth_rw 1 [← radTheta_radThetaInv hw, radialConsMap_radTheta_eq_primToCons _ _ hx]
  exact consPressure_primToCons (radThetaInv_fst_pos_of_mem hw) _

/-- Recovered multi-D velocity of `radialConsMap w x` equals `(radThetaInv w).2 • (‖x‖⁻¹ • x)`. -/
theorem consVelocity_radialConsMap {d : ℕ} {w : ℝ × ℝ} (hw : w ∈ radConsSet)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    consVelocity (radialConsMap w x) = (radThetaInv w).2 • (‖x‖⁻¹ • x) := by
  nth_rw 1 [← radTheta_radThetaInv hw, radialConsMap_radTheta_eq_primToCons _ _ hx]
  exact consVelocity_primToCons (radThetaInv_fst_pos_of_mem hw) _

private lemma hasDerivAt_norm_shift {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (k : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single k (1 : ℝ)‖) (x k / ‖x‖) 0 := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • ek) ek 0 := by
    simpa [one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ek)
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖x + s • ek‖ ^ 2) (2 * @inner ℝ _ _ x ek) 0 := by
    simpa using hline.norm_sq
  have hinner : @inner ℝ _ _ x ek = x k := by
    rw [real_inner_comm]; simp [ek, EuclideanSpace.inner_single_left]
  have hpos' : ‖x + (0 : ℝ) • ek‖ ^ 2 ≠ 0 := by
    simpa using (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  refine ((hsq.sqrt hpos').congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (Real.sqrt_sq (norm_nonneg (x + s • ek))).symm)).congr_deriv ?_
  rw [hinner, show ‖x + (0 : ℝ) • ek‖ ^ 2 = ‖x‖ ^ 2 by simp, Real.sqrt_sq (norm_nonneg x)]
  field_simp [(norm_pos_iff.mpr hx).ne']

private lemma hasDerivAt_unitRadial_coord {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (j k : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • EuclideanSpace.single k (1 : ℝ)‖⁻¹ *
        (x + s • EuclideanSpace.single k (1 : ℝ)) j)
      (((if j = k then (1 : ℝ) else 0) - (x j / ‖x‖) * (x k / ‖x‖)) / ‖x‖) 0 := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx' : ‖x + (0 : ℝ) • ek‖ ≠ 0 := by simpa using hnx
  have hinv : HasDerivAt (fun s : ℝ ↦ ‖x + s • ek‖⁻¹) (-(x k / ‖x‖) / ‖x‖ ^ 2) 0 :=
    ((hasDerivAt_inv hnx').comp (0 : ℝ) (hasDerivAt_norm_shift hx k)).congr_deriv
      (by simp [ek, div_eq_mul_inv]; ring)
  have hcoord : HasDerivAt (fun s : ℝ ↦ (x + s • ek) j) (if j = k then 1 else 0) 0 := by
    have hfun : (fun s : ℝ ↦ (x + s • ek) j) =
        fun s ↦ x j + s * (if j = k then (1 : ℝ) else 0) := by
      ext s; simp [ek, PiLp.single_apply]
    rw [hfun]; simpa using (hasDerivAt_const (0 : ℝ) (x j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (if j = k then (1 : ℝ) else 0))
  refine (hinv.fun_mul hcoord).congr_deriv ?_
  simp only [zero_smul, add_zero]; field_simp [hnx]; ring

private lemma differentiableAt_radial_slices {f : ℝ → ℝ → ℝ} {t r : ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (ht : 0 < t) (hr : 0 < r) :
    DifferentiableAt ℝ (fun τ ↦ f τ r) t ∧ DifferentiableAt ℝ (fun ρ ↦ f t ρ) r := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hf_at : DifferentiableAt ℝ (Function.uncurry f) (t, r) :=
    ((hf (t, r) ⟨ht, hr⟩).contDiffAt (hopen.mem_nhds ⟨ht, hr⟩)).differentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · exact (hf_at.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
      (hasDerivAt_const t r))).differentiableAt
  · exact (hf_at.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk
      (hasDerivAt_id r))).differentiableAt

private lemma hasDerivAt_radial_comp {d : ℕ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (ht : 0 < t) (hx : x ≠ 0) (k : Fin d) :
    HasDerivAt (fun s : ℝ ↦ f t ‖x + s • EuclideanSpace.single k (1 : ℝ)‖)
      (deriv (fun ρ ↦ f t ρ) ‖x‖ * (x k / ‖x‖)) 0 := by
  have hdiff' : HasDerivAt (fun ρ ↦ f t ρ) (deriv (fun ρ ↦ f t ρ) ‖x‖)
      ‖x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)‖ := by
    simpa using (differentiableAt_radial_slices hf ht (norm_pos_iff.mpr hx)).2.hasDerivAt
  exact hdiff'.comp (0 : ℝ) (hasDerivAt_norm_shift hx k)

private lemma contDiffOn_radial_abc {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).1)
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).2)
        (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ p τ ρ * (1 + 4 * u τ ρ ^ 2))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have ha : ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ p τ ρ * (3 + 4 * u τ ρ ^ 2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := hp.mul (contDiffOn_const.add (contDiffOn_const.mul (hu.pow 2)))
  have hc : ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ p τ ρ * (1 + 4 * u τ ρ ^ 2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := hp.mul (contDiffOn_const.add (contDiffOn_const.mul (hu.pow 2)))
  have hb : ContDiffOn ℝ 1
      (Function.uncurry fun τ ρ ↦ 4 * p τ ρ * u τ ρ * Real.sqrt (1 + u τ ρ ^ 2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := ((contDiffOn_const.mul hp).mul hu).mul
    ((contDiffOn_const.add (hu.pow 2)).sqrt fun z _ ↦ by positivity)
  refine ⟨?_, ?_, hc⟩ <;> simpa [Function.uncurry, radTheta_fst, radTheta_snd] using ‹_›

private lemma deriv_rpow_mul_add {d : ℕ} (hd : 1 ≤ d) {f g : ℝ → ℝ → ℝ} {t r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ r) t) (hg : DifferentiableAt ℝ (fun ρ ↦ g t ρ) r) :
    deriv (fun τ ↦ r ^ (d - 1) * f τ r) t + deriv (fun ρ ↦ ρ ^ (d - 1) * g t ρ) r =
      r ^ (d - 1) * (deriv (fun τ ↦ f τ r) t + deriv (fun ρ ↦ g t ρ) r +
        ((d : ℝ) - 1) / r * g t r) := by
  rw [(hf.hasDerivAt.const_mul _).deriv, ((hasDerivAt_pow (d - 1) r).fun_mul hg.hasDerivAt).deriv]
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have hpow : r ^ (d - 1) = r * r ^ (d - 1 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [Nat.cast_sub hd, Nat.cast_one, hpow]; field_simp [hr.ne']; ring

private lemma deriv_radial_energy_flux {d : ℕ} {p u : ℝ → ℝ → ℝ}
    (hb_cd : ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (k : Fin d) :
    let b : ℝ → ℝ → ℝ := fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).2
    deriv (fun s : ℝ ↦
      primFlux k (p t ‖x + s • EuclideanSpace.single k (1 : ℝ)‖)
        (u t ‖x + s • EuclideanSpace.single k (1 : ℝ)‖ •
          (‖x + s • EuclideanSpace.single k (1 : ℝ)‖⁻¹ •
            (x + s • EuclideanSpace.single k (1 : ℝ)))) (Fin.last d)) 0 =
      deriv (fun ρ ↦ b t ρ) ‖x‖ * (x k / ‖x‖) ^ 2 + b t ‖x‖ * ((1 - (x k / ‖x‖) ^ 2) / ‖x‖) := by
  intro b; let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hnhds : ∀ᶠ s : ℝ in 𝓝 0, x + s • ek ≠ 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
      (by simpa using hx)
  have heq : (fun s : ℝ ↦ primFlux k (p t ‖x + s • ek‖)
      (u t ‖x + s • ek‖ • (‖x + s • ek‖⁻¹ • (x + s • ek))) (Fin.last d)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ b t ‖x + s • ek‖ * (‖x + s • ek‖⁻¹ * (x + s • ek) k)) := by
    filter_upwards [hnhds] with s hs
    have hns : ‖x + s • ek‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    have hys : ‖u t ‖x + s • ek‖ • (‖x + s • ek‖⁻¹ • (x + s • ek))‖ ^ 2 = u t ‖x + s • ek‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hns, mul_one, sq_abs]
    rw [primFlux_last, lorentzFactor_apply, hys]; dsimp [b]; ring
  have hb_comp : HasDerivAt (fun s : ℝ ↦ b t ‖x + s • ek‖)
      (deriv (fun ρ ↦ b t ρ) ‖x‖ * (x k / ‖x‖)) 0 := by
    simpa [ek, b] using hasDerivAt_radial_comp hb_cd ht hx k
  have hd_prod : HasDerivAt (fun s : ℝ ↦ b t ‖x + s • ek‖ * (‖x + s • ek‖⁻¹ * (x + s • ek) k))
      (deriv (fun ρ ↦ b t ρ) ‖x‖ * (x k / ‖x‖) * (‖x‖⁻¹ * x k) +
        b t ‖x‖ * ((1 - x k / ‖x‖ * (x k / ‖x‖)) / ‖x‖)) 0 := by
    simpa [ek, zero_smul, add_zero] using hb_comp.fun_mul (hasDerivAt_unitRadial_coord hx k k)
  rw [heq.deriv_eq, hd_prod.deriv]; ring

private lemma deriv_radial_mom_flux {d : ℕ} {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hcp : ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ p τ ρ * (1 + 4 * u τ ρ ^ 2) - p τ ρ)
      (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (j k : Fin d) :
    let c : ℝ → ℝ → ℝ := fun τ ρ ↦ p τ ρ * (1 + 4 * u τ ρ ^ 2)
    deriv (fun s : ℝ ↦
      primFlux k (p t ‖x + s • EuclideanSpace.single k (1 : ℝ)‖)
        (u t ‖x + s • EuclideanSpace.single k (1 : ℝ)‖ •
          (‖x + s • EuclideanSpace.single k (1 : ℝ)‖⁻¹ •
            (x + s • EuclideanSpace.single k (1 : ℝ)))) j.castSucc) 0 =
      (if j = k then deriv (fun ρ ↦ p t ρ) ‖x‖ * (x k / ‖x‖) else 0) +
        deriv (fun ρ ↦ c t ρ - p t ρ) ‖x‖ * (x k / ‖x‖) ^ 2 * (x j / ‖x‖) +
        (c t ‖x‖ - p t ‖x‖) * (((if j = k then (1 : ℝ) else 0) -
          (x j / ‖x‖) * (x k / ‖x‖)) / ‖x‖ * (x k / ‖x‖)) +
        (c t ‖x‖ - p t ‖x‖) * ((x j / ‖x‖) * ((1 - (x k / ‖x‖) ^ 2) / ‖x‖)) := by
  intro c; let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hnhds : ∀ᶠ s : ℝ in 𝓝 0, x + s • ek ≠ 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
      (by simpa using hx)
  have heq : (fun s : ℝ ↦ primFlux k (p t ‖x + s • ek‖)
      (u t ‖x + s • ek‖ • (‖x + s • ek‖⁻¹ • (x + s • ek))) j.castSucc) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ (if j = k then p t ‖x + s • ek‖ else 0) +
        (c t ‖x + s • ek‖ - p t ‖x + s • ek‖) *
          (‖x + s • ek‖⁻¹ * (x + s • ek) j) * (‖x + s • ek‖⁻¹ * (x + s • ek) k)) := by
    filter_upwards [hnhds] with s _; rw [primFlux_castSucc]; dsimp [c]; ring
  have hd_p : HasDerivAt (fun s : ℝ ↦ if j = k then p t ‖x + s • ek‖ else 0)
      (if j = k then deriv (fun ρ ↦ p t ρ) ‖x‖ * (x k / ‖x‖) else 0) 0 := by
    by_cases hjk : j = k <;> simp only [hjk, ↓reduceIte]
    · exact hasDerivAt_radial_comp hp ht hx k
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd_all : HasDerivAt
      (fun s : ℝ ↦ (if j = k then p t ‖x + s • ek‖ else 0) +
        (c t ‖x + s • ek‖ - p t ‖x + s • ek‖) *
          (‖x + s • ek‖⁻¹ * (x + s • ek) j) * (‖x + s • ek‖⁻¹ * (x + s • ek) k))
      ((if j = k then deriv (fun ρ ↦ p t ρ) ‖x‖ * (x k / ‖x‖) else 0) +
        ((deriv (fun ρ ↦ c t ρ - p t ρ) ‖x‖ * (x k / ‖x‖) * (‖x‖⁻¹ * x j) +
            (c t ‖x‖ - p t ‖x‖) *
              (((if j = k then (1 : ℝ) else 0) - x j / ‖x‖ * (x k / ‖x‖)) / ‖x‖)) * (‖x‖⁻¹ * x k) +
          (c t ‖x‖ - p t ‖x‖) * (‖x‖⁻¹ * x j) * ((1 - x k / ‖x‖ * (x k / ‖x‖)) / ‖x‖))) 0 := by
    simpa [ek, zero_smul, add_zero] using hd_p.fun_add
      (((hasDerivAt_radial_comp hcp ht hx k).fun_mul (hasDerivAt_unitRadial_coord hx j k)).fun_mul
        (hasDerivAt_unitRadial_coord hx k k))
  rw [heq.deriv_eq, hd_all.deriv]; ring

/-- **Radial PDE reduction (`\eqref{energy_general}`–`\eqref{momentum_general}` to
`\eqref{radsys}`)**: for `C¹` radial fields `p(t, r), u(t, r)` on `{t > 0} × {r > 0}`, `1 ≤ d`,
`0 < t`, and `x ≠ 0`, the multi-dimensional conservation laws hold for `p̃(t, x) = p t ‖x‖` and
`ũ(t, x) = u t ‖x‖ • (‖x‖⁻¹ • x)` iff `(a, b, c) = (p(3 + 4u²), 4pu√(1 + u²), p(1 + 4u²))`
satisfies `\eqref{radsys}` at `(t, ‖x‖)`. -/
theorem radial_pde_reduction {d : ℕ} (hd : 1 ≤ d) {p u : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    let pTilde : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ p z.1 ‖z.2‖
    let uTilde : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ u z.1 ‖z.2‖ • (‖z.2‖⁻¹ • z.2)
    let a : ℝ → ℝ → ℝ := fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).1
    let b : ℝ → ℝ → ℝ := fun τ ρ ↦ (radTheta (p τ ρ, u τ ρ)).2
    let c : ℝ → ℝ → ℝ := fun τ ρ ↦ p τ ρ * (1 + 4 * u τ ρ ^ 2)
    ((deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) (Fin.last d)) t +
        ∑ k : Fin d, deriv (fun s : ℝ ↦
          primFlux k (pTilde (t, x + s • EuclideanSpace.single k (1 : ℝ)))
            (uTilde (t, x + s • EuclideanSpace.single k (1 : ℝ))) (Fin.last d)) 0 = 0) ∧
      (∀ j : Fin d,
        deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) j.castSucc) t +
          ∑ k : Fin d, deriv (fun s : ℝ ↦
            primFlux k (pTilde (t, x + s • EuclideanSpace.single k (1 : ℝ)))
              (uTilde (t, x + s • EuclideanSpace.single k (1 : ℝ))) j.castSucc) 0 = 0)) ↔
      (deriv (fun τ ↦ ‖x‖ ^ (d - 1) * a τ ‖x‖) t +
          deriv (fun ρ ↦ ρ ^ (d - 1) * b t ρ) ‖x‖ = 0) ∧
        (deriv (fun τ ↦ ‖x‖ ^ (d - 1) * b τ ‖x‖) t +
          deriv (fun ρ ↦ ρ ^ (d - 1) * c t ρ) ‖x‖ =
            ((d : ℝ) - 1) / 2 * ‖x‖ ^ ((d : ℤ) - 2) * (a t ‖x‖ - c t ‖x‖)) := by
  intro pTilde uTilde a b c; set r := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx
  have hrne : r ≠ 0 := hr.ne'; obtain ⟨ha_cd, hb_cd, hc_cd⟩ := contDiffOn_radial_abc hp hu
  have hp_sl := differentiableAt_radial_slices hp ht hr
  have ha_sl := differentiableAt_radial_slices ha_cd ht hr
  have hb_sl := differentiableAt_radial_slices hb_cd ht hr
  have hc_sl := differentiableAt_radial_slices hc_cd ht hr
  have hsum_sq : ∑ k : Fin d, (x k / r) ^ 2 = 1 := by
    have hnorm : ∑ k : Fin d, x k ^ 2 = r ^ 2 := by
      simpa [r] using (EuclideanSpace.real_norm_sq_eq x).symm
    rw [show (∑ k : Fin d, (x k / r) ^ 2) = (∑ k : Fin d, x k ^ 2) / r ^ 2 by
      simp [div_pow, Finset.sum_div], hnorm, div_self (sq_pos_of_pos hr).ne']
  have hsum_div : (∑ k : Fin d, (1 - (x k / r) ^ 2) / r) = ((d : ℝ) - 1) / r := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_sq]
  have htime_e : deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) (Fin.last d)) t =
      deriv (fun τ ↦ a τ r) t := by
    have hfn : (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) (Fin.last d)) =
        fun τ ↦ a τ r := by
      ext τ
      have hcon' := congrFun (radialConsMap_radTheta_eq_primToCons (p τ r) (u τ r) hx) (Fin.last d)
      rw [radialConsMap_last] at hcon'; exact hcon'.symm
    rw [hfn]
  have henergy_eq :
      deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) (Fin.last d)) t +
        ∑ k : Fin d, deriv (fun s : ℝ ↦
          primFlux k (pTilde (t, x + s • EuclideanSpace.single k (1 : ℝ)))
            (uTilde (t, x + s • EuclideanSpace.single k (1 : ℝ))) (Fin.last d)) 0 =
        deriv (fun τ ↦ a τ r) t + deriv (fun ρ ↦ b t ρ) r + ((d : ℝ) - 1) / r * b t r := by
    have hspace_e := fun k ↦ deriv_radial_energy_flux hb_cd ht hx k
    dsimp [pTilde, uTilde] at hspace_e ⊢
    rw [htime_e]; simp_rw [hspace_e, Finset.sum_add_distrib, ← Finset.mul_sum]
    change deriv (fun τ ↦ a τ r) t + (deriv (fun ρ ↦ b t ρ) r * ∑ k : Fin d, (x k / r) ^ 2 +
      b t r * ∑ k : Fin d, (1 - (x k / r) ^ 2) / r) = _
    rw [hsum_sq, mul_one, hsum_div]; ring
  have htime_m : ∀ j : Fin d,
      deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) j.castSucc) t =
        deriv (fun τ ↦ b τ r) t * (x j / r) := fun j ↦ by
    have hfn : (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) j.castSucc) =
        fun τ ↦ b τ r * (r⁻¹ * x j) := by
      ext τ
      have hcon' := congrFun (radialConsMap_radTheta_eq_primToCons (p τ r) (u τ r) hx) j.castSucc
      rw [radialConsMap_castSucc] at hcon'; exact hcon'.symm
    rw [hfn, (hb_sl.1.hasDerivAt.mul_const (r⁻¹ * x j)).deriv]; ring
  have hcp_cd : ContDiffOn ℝ 1 (Function.uncurry fun τ ρ ↦ c τ ρ - p τ ρ)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := hc_cd.sub hp
  have hmom_eq : ∀ j : Fin d,
      deriv (fun τ ↦ primToCons (pTilde (τ, x)) (uTilde (τ, x)) j.castSucc) t +
        ∑ k : Fin d, deriv (fun s : ℝ ↦
          primFlux k (pTilde (t, x + s • EuclideanSpace.single k (1 : ℝ)))
            (uTilde (t, x + s • EuclideanSpace.single k (1 : ℝ))) j.castSucc) 0 =
        (deriv (fun τ ↦ b τ r) t + deriv (fun ρ ↦ c t ρ) r +
          ((d : ℝ) - 1) / r * (c t r - (a t r - c t r) / 2)) * (x j / r) := fun j ↦ by
    have hspace_m := fun k ↦ deriv_radial_mom_flux hp hcp_cd ht hx j k
    dsimp [pTilde, uTilde] at hspace_m ⊢; rw [htime_m j]; simp_rw [hspace_m, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin d, if j = k then deriv (fun ρ ↦ p t ρ) r * (x k / r) else 0) =
        deriv (fun ρ ↦ p t ρ) r * (x j / r) := by simp
    have hs2 : (∑ k : Fin d, deriv (fun ρ ↦ c t ρ - p t ρ) r * (x k / r) ^ 2 * (x j / r)) =
        deriv (fun ρ ↦ c t ρ - p t ρ) r * (x j / r) := by
      rw [show (∑ k : Fin d, deriv (fun ρ ↦ c t ρ - p t ρ) r * (x k / r) ^ 2 * (x j / r)) =
          deriv (fun ρ ↦ c t ρ - p t ρ) r * (x j / r) * ∑ k : Fin d, (x k / r) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_sq, mul_one]
    have hs3 : (∑ k : Fin d, (c t r - p t r) * (((if j = k then (1 : ℝ) else 0) -
        (x j / r) * (x k / r)) / r * (x k / r))) = 0 := by
      have hsplit : ∀ k : Fin d, (((if j = k then (1 : ℝ) else 0) - (x j / r) * (x k / r)) / r *
          (x k / r)) = (if j = k then x k / r else 0) / r -
            (x j / r) * (x k / r) ^ 2 / r := fun k ↦ by split_ifs <;> ring
      rw [← Finset.mul_sum]
      simp [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_sq]
    have hs4 : (∑ k : Fin d, (c t r - p t r) * ((x j / r) * ((1 - (x k / r) ^ 2) / r))) =
        (c t r - p t r) * (x j / r) * (((d : ℝ) - 1) / r) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_div, mul_assoc]
    have hder_sub : deriv (fun ρ ↦ p t ρ) r + deriv (fun ρ ↦ c t ρ - p t ρ) r =
        deriv (fun ρ ↦ c t ρ) r := by
      rw [(hc_sl.2.hasDerivAt.fun_sub hp_sl.2.hasDerivAt).deriv]; ring
    have hp_ac : p t r = (a t r - c t r) / 2 := by dsimp [a, c]; ring
    rw [hs1, hs2, hs3, hs4, add_zero, ← hder_sub, hp_ac]; ring
  have hrad_e := deriv_rpow_mul_add (f := a) (g := b) hd hr ha_sl.1 hb_sl.2
  have hrad_m : deriv (fun τ ↦ r ^ (d - 1) * b τ r) t + deriv (fun ρ ↦ ρ ^ (d - 1) * c t ρ) r -
      ((d : ℝ) - 1) / 2 * r ^ ((d : ℤ) - 2) * (a t r - c t r) = r ^ (d - 1) *
        (deriv (fun τ ↦ b τ r) t + deriv (fun ρ ↦ c t ρ) r +
          ((d : ℝ) - 1) / r * (c t r - (a t r - c t r) / 2)) := by
    rw [deriv_rpow_mul_add (f := b) (g := c) hd hr hb_sl.1 hc_sl.2]
    have hexp : ((d : ℤ) - 2) = ((d - 1 : ℕ) : ℤ) + (-1 : ℤ) := by rw [Int.ofNat_sub hd]; omega
    rw [hexp, zpow_add₀ hrne, zpow_natCast, zpow_neg_one]; ring
  have hrpow : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hrne
  have hne_j : ∃ j : Fin d, x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
  rw [henergy_eq]; simp_rw [hmom_eq]; constructor
  · rintro ⟨he, hm⟩; refine ⟨by rw [hrad_e, he, mul_zero], ?_⟩
    obtain ⟨j₀, hj₀⟩ := hne_j
    rw [← sub_eq_zero, hrad_m, (mul_eq_zero.mp (hm j₀)).resolve_right (div_ne_zero hj₀ hrne),
      mul_zero]
  · rintro ⟨he, hm⟩
    have hm0 : deriv (fun τ ↦ b τ r) t + deriv (fun ρ ↦ c t ρ) r +
        ((d : ℝ) - 1) / r * (c t r - (a t r - c t r) / 2) = 0 :=
      (mul_eq_zero.mp (by rw [← hrad_m, sub_eq_zero]; exact hm)).resolve_left hrpow
    exact ⟨(mul_eq_zero.mp (hrad_e ▸ he)).resolve_left hrpow, fun j ↦ by rw [hm0, zero_mul]⟩

/-- Weak contour balance law formulation `\eqref{weak_contour}` on `[t₁, t₂] × [x₁, x₂]`. -/
def IsWeakRadialBalanceOnRect (d : ℕ) (a b c : ℝ → ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) : Prop :=
  ((∫ x in x₁..x₂, x ^ (d - 1) * a t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * a t₁ x) +
      (∫ t in t₁..t₂, x₂ ^ (d - 1) * b t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * b t x₁) = 0) ∧
    ((∫ x in x₁..x₂, x ^ (d - 1) * b t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * b t₁ x) +
        (∫ t in t₁..t₂, x₂ ^ (d - 1) * c t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * c t x₁) =
      ((d : ℝ) - 1) / 2 *
        ∫ z in Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, z.2 ^ ((d : ℤ) - 2) * (a z.1 z.2 - c z.1 z.2))
theorem isWeakRadialBalanceOnRect_def (d : ℕ) (a b c : ℝ → ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) :
    IsWeakRadialBalanceOnRect d a b c t₁ t₂ x₁ x₂ =
      (((∫ x in x₁..x₂, x ^ (d - 1) * a t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * a t₁ x) +
          (∫ t in t₁..t₂, x₂ ^ (d - 1) * b t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * b t x₁) = 0) ∧
        ((∫ x in x₁..x₂, x ^ (d - 1) * b t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * b t₁ x) +
            (∫ t in t₁..t₂, x₂ ^ (d - 1) * c t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * c t x₁) =
          ((d : ℝ) - 1) / 2 * ∫ z in Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
            z.2 ^ ((d : ℤ) - 2) * (a z.1 z.2 - c z.1 z.2))) := rfl
@[simp, grind =] theorem isWeakRadialBalanceOnRect_iff (d : ℕ) (a b c : ℝ → ℝ → ℝ)
    (t₁ t₂ x₁ x₂ : ℝ) : IsWeakRadialBalanceOnRect d a b c t₁ t₂ x₁ x₂ ↔
      ((∫ x in x₁..x₂, x ^ (d - 1) * a t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * a t₁ x) +
          (∫ t in t₁..t₂, x₂ ^ (d - 1) * b t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * b t x₁) = 0) ∧
        ((∫ x in x₁..x₂, x ^ (d - 1) * b t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * b t₁ x) +
            (∫ t in t₁..t₂, x₂ ^ (d - 1) * c t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * c t x₁) =
          ((d : ℝ) - 1) / 2 * ∫ z in Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
            z.2 ^ ((d : ℤ) - 2) * (a z.1 z.2 - c z.1 z.2)) := Iff.rfl

private lemma integrableOn_partial_deriv {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) {t₁ t₂ x₁ x₂ : ℝ}
    (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    MeasureTheory.IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun τ ↦ F (τ, z.2)) z.1)
        (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
      MeasureTheory.IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun ρ ↦ F (z.1, ρ)) z.2)
        (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hcomp := isCompact_Icc.prod isCompact_Icc (s := Set.Icc t₁ t₂) (t := Set.Icc x₁ x₂)
  refine ⟨ContinuousOn.integrableOn_compact hcomp ?_, ContinuousOn.integrableOn_compact hcomp ?_⟩
  · refine (((hF.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).mono hsub).congr fun z hz ↦ ?_
    have hd := ((hF z (hsub hz)).contDiffAt (hopen.mem_nhds (hsub hz))).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  · refine (((hF.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).mono hsub).congr fun z hz ↦ ?_
    have hd := ((hF z (hsub hz)).contDiffAt (hopen.mem_nhds (hsub hz))).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

private lemma rect_contour_eq_double_integral (d : ℕ) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {t₁ t₂ x₁ x₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    (∫ x in x₁..x₂, x ^ (d - 1) * f t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * f t₁ x) +
        (∫ t in t₁..t₂, x₂ ^ (d - 1) * g t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * g t x₁) =
      ∫ z in Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
        deriv (fun τ ↦ z.2 ^ (d - 1) * f τ z.2) z.1 +
          deriv (fun ρ ↦ ρ ^ (d - 1) * g z.1 ρ) z.2 := by
  have hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rintro ⟨t, x⟩ ⟨⟨ht1, _⟩, ⟨hx1, _⟩⟩; exact ⟨lt_of_lt_of_le ht₁ ht1, lt_of_lt_of_le hx₁ hx1⟩
  have hF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.2 ^ (d - 1) * f z.1 z.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := (contDiffOn_snd.pow (d - 1)).mul hf
  have hG : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.2 ^ (d - 1) * g z.1 z.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := (contDiffOn_snd.pow (d - 1)).mul hg
  have hF_int := (integrableOn_partial_deriv hF hsub).1
  have hG_int := (integrableOn_partial_deriv hG hsub).2
  have hIoc_sub : Set.uIoc t₁ t₂ ×ˢ Set.uIoc x₁ x₂ ⊆ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ := by
    rw [Set.uIoc_of_le ht, Set.uIoc_of_le hx]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hswap_F := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun t x ↦ deriv (fun τ ↦ x ^ (d - 1) * f τ x) t) (hF_int.mono_set hIoc_sub)
  have hftc_F : ∀ x ∈ Set.Icc x₁ x₂, (∫ t in t₁..t₂, deriv (fun τ ↦ x ^ (d - 1) * f τ x) t) =
      x ^ (d - 1) * f t₂ x - x ^ (d - 1) * f t₁ x := fun x hxm ↦
    intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun τ hτ ↦ hsub ⟨hτ, hxm⟩) ht
  have hftc_G : ∀ t ∈ Set.Icc t₁ t₂, (∫ x in x₁..x₂, deriv (fun ρ ↦ ρ ^ (d - 1) * g t ρ) x) =
      x₂ ^ (d - 1) * g t x₂ - x₁ ^ (d - 1) * g t x₁ := fun t htm ↦
    intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun ρ hρ ↦ hsub ⟨htm, hρ⟩) hx
  have hF_lhs : (∫ x in x₁..x₂, x ^ (d - 1) * f t₂ x) - (∫ x in x₁..x₂, x ^ (d - 1) * f t₁ x) =
      ∫ t in t₁..t₂, ∫ x in x₁..x₂, deriv (fun τ ↦ x ^ (d - 1) * f τ x) t := by
    have hc : ∀ t₀ ∈ Set.Icc t₁ t₂, ContinuousOn (fun x ↦ x ^ (d - 1) * f t₀ x) (Set.Icc x₁ x₂) :=
      fun t₀ ht₀ ↦ hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx' ↦
        hsub ⟨ht₀, hx'⟩
    rw [hswap_F, intervalIntegral.integral_congr
        (fun x hx' ↦ hftc_F x (by simpa [Set.uIcc_of_le hx] using hx')),
      intervalIntegral.integral_sub ((hc t₂ ⟨ht, le_rfl⟩).intervalIntegrable_of_Icc hx)
        ((hc t₁ ⟨le_rfl, ht⟩).intervalIntegrable_of_Icc hx)]
  have hG_lhs : (∫ t in t₁..t₂, x₂ ^ (d - 1) * g t x₂) - (∫ t in t₁..t₂, x₁ ^ (d - 1) * g t x₁) =
      ∫ t in t₁..t₂, ∫ x in x₁..x₂, deriv (fun ρ ↦ ρ ^ (d - 1) * g t ρ) x := by
    have hc : ∀ x₀ ∈ Set.Icc x₁ x₂, ContinuousOn (fun t ↦ x₀ ^ (d - 1) * g t x₀) (Set.Icc t₁ t₂) :=
      fun x₀ hx₀ ↦ hG.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun t ht' ↦
        hsub ⟨ht', hx₀⟩
    rw [intervalIntegral.integral_congr
        (fun t ht' ↦ hftc_G t (by simpa [Set.uIcc_of_le ht] using ht')),
      intervalIntegral.integral_sub ((hc x₂ ⟨hx, le_rfl⟩).intervalIntegrable_of_Icc ht)
        ((hc x₁ ⟨le_rfl, hx⟩).intervalIntegrable_of_Icc ht)]
  have hprod_eq : ∀ φ : ℝ × ℝ → ℝ,
      MeasureTheory.IntegrableOn φ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) →
        (∫ z in Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, φ z) = ∫ t in t₁..t₂, ∫ x in x₁..x₂, φ (t, x) := by
    intro φ hφ
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod φ hφ,
      ← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hx]
  rw [MeasureTheory.integral_add hF_int hG_int, hprod_eq _ hF_int, hprod_eq _ hG_int,
    ← hF_lhs, ← hG_lhs]; ring

/-- Classical `C¹` solutions to `\eqref{radsys}` satisfy `\eqref{weak_contour}` on every
rectangle `[t₁, t₂] × [x₁, x₂] ⊂ {0 < t} × {0 < x}`. -/
theorem isWeakRadialBalanceOnRect_of_classical {d : ℕ} {a b c : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hb : ContDiffOn ℝ 1 (Function.uncurry b) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hc : ContDiffOn ℝ 1 (Function.uncurry c) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    {t₁ t₂ x₁ x₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂)
    (hbal1 : ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Icc x₁ x₂,
      deriv (fun τ ↦ x ^ (d - 1) * a τ x) t + deriv (fun ρ ↦ ρ ^ (d - 1) * b t ρ) x = 0)
    (hbal2 : ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Icc x₁ x₂,
      deriv (fun τ ↦ x ^ (d - 1) * b τ x) t + deriv (fun ρ ↦ ρ ^ (d - 1) * c t ρ) x =
        ((d : ℝ) - 1) / 2 * x ^ ((d : ℤ) - 2) * (a t x - c t x)) :
    IsWeakRadialBalanceOnRect d a b c t₁ t₂ x₁ x₂ := by
  rw [isWeakRadialBalanceOnRect_iff]; refine ⟨?_, ?_⟩
  · rw [rect_contour_eq_double_integral d ha hb ht₁ ht hx₁ hx,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
    rintro ⟨t, x⟩ ⟨ht_m, hx_m⟩; exact hbal1 t ht_m x hx_m
  · rw [rect_contour_eq_double_integral d hb hc ht₁ ht hx₁ hx, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
    rintro ⟨t, x⟩ ⟨ht_m, hx_m⟩; simpa [mul_assoc] using hbal2 t ht_m x hx_m

end RadialAnsatzAndPDE

end Papers.arxiv_2508_21427
