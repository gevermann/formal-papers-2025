module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2512_18179.EnergySpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Elliptic Boundary Value Problem (Proposition 4, `eq:56`–`eq:68`)

Continuous coercive triple bilinear form `tripleBilin`, Lax–Milgram continuous linear solution map
`auxBVPL : ℝ × ℝ →L[ℝ] BeamH2Zero hσ`, explicit a priori energy and `L²` bounds (`eq:58`–`eq:59`),
repaired `Q_{σ,q,0}(0, 1)` flux regularity and boundary laws (`eq:60`, `eq:65`–`eq:68`), and a
Case-1 disproof showing that literal `Q_{σ,0}(0, 1)` regularity fails under weak degeneracy `(WD)`
with positive axial force `q > 0`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* Proposition 4 (`\label{p4}`, `eq:56`, `eq:60a`–`eq:60b`, lines 869–919):
  `tripleBilin`, `isCoercive_tripleBilin`, `prop4_norm_equivalence`.
* Proposition 4 (`eq:57`, `eq:61`–`eq:63`, lines 879–882, 930–938):
  `auxBVPRHS`, `auxBVPRHSL`, `auxBVPL`, `auxBVP`, `tripleInner_auxBVP_eq`, `auxBVP_unique`,
  `auxBVP_existsUnique`.
* Proposition 4 (`eq:58`–`eq:59`, `eq:63a`–`eq:64`, lines 883–889, 940–967):
  `tripleNormSq_auxBVP_eq`, `tripleNormSq_auxBVP_le_bound`, `norm_valueL_auxBVP_sq_le`,
  `boundary_energy_auxBVP_le`.
* Proposition 4 (`eq:60`, `eq:65`–`eq:68`, lines 890–899, 970–1025):
  `auxBVP_inQSigmaQZero`, `auxBVP_exists_moment_h2_subinterval`, `prop4_literal_qsigma_disproof`.

## Formalization Notes

* In Proposition 4 (`a2.tex:890, 984, 1024`), the claim `y ∈ Q_{σ,0}(0, 1)` (`σ y'' ∈ H^2(0, 1)`)
  fails under weak degeneracy `(WD)` with positive axial tension `q > 0`. For `σ(x) = 4 x^{1/2}`,
  `q(x) = 1`, `κ_b = κ_r = 0`, `(λ, μ) = (0, 1)`, the unique variational solution satisfies
  `y ∈ Q_{σ,q,0}(0, 1)` with `(σ y'')' = y'` and `(σ y'')(0) ≠ 0`, forcing `y'' ~ c / (4 x^{1/2})`
  near `x = 0` so `(σ y'')'' = y'' ∉ L^2(0, 1)` (`prop4_literal_qsigma_disproof`). The repaired
  regularity `y ∈ Q_{σ,q,0}(0, 1)` with `σ y'' ∈ H^2(a, 1)` for every `0 < a < 1` holds in full
  generality (`auxBVP_inQSigmaQZero`, `auxBVP_exists_moment_h2_subinterval`).
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoABVP : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01ABVP :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Triple Bilinear Form and Norm Equivalence (`eq:56`, `eq:60a`–`eq:60b`) -/

section TripleBilin

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private lemma abs_inner_clm_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : V →L[ℝ] W) (u v : V) :
    |⟪T u, T v⟫_ℝ| ≤ ‖T‖ ^ 2 * ‖u‖ * ‖v‖ := by
  calc
    |⟪T u, T v⟫_ℝ| ≤ ‖T u‖ * ‖T v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖u‖) * (‖T‖ * ‖v‖) :=
        mul_le_mul (T.le_opNorm u) (T.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = ‖T‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma abs_mul_clm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (T : V →L[ℝ] ℝ) (u v : V) :
    |c * (T u * T v)| ≤ (|c| * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by
  rw [abs_mul, abs_mul]
  have hu : |T u| ≤ ‖T‖ * ‖u‖ := by simpa only [Real.norm_eq_abs] using T.le_opNorm u
  have hv : |T v| ≤ ‖T‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using T.le_opNorm v
  have h : |T u| * |T v| ≤ ‖T‖ ^ 2 * ‖u‖ * ‖v‖ :=
    (mul_le_mul hu hv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (by ring)

/-- Continuous symmetric bilinear form `χ(y, φ) = ∫ σ y'' φ'' + ∫ q y' φ' + κ_b y(1) φ(1) +
κ_r y'(1) φ'(1)` on `H_{\sigma,0}^2(0, 1)` (`eq:56`, `eq:63`). -/
def tripleBilin (q : W1Inf) {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (κ_b κ_r : ℝ) : BeamH2Zero hσ →L[ℝ] BeamH2Zero hσ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun φ ↦ tripleInner q hq κ_b κ_r u φ
          map_add' := fun φ₁ φ₂ ↦ tripleInner_add_right q hq κ_b κ_r u φ₁ φ₂
          map_smul' := fun c φ ↦ by
            simpa only [smul_eq_mul, RingHom.id_apply] using
              tripleInner_smul_right q hq κ_b κ_r c u φ }
      map_add' := fun u₁ u₂ ↦ by ext φ; exact tripleInner_add_left q hq κ_b κ_r u₁ u₂ φ
      map_smul' := fun c u ↦ by
        ext φ
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply] using tripleInner_smul_left q hq κ_b κ_r c u φ }
    (‖(DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ))‖ ^ 2 +
      ‖(mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))‖ ^ 2 +
      |κ_b| * ‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ ^ 2 +
      |κ_r| * ‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ ^ 2)
    fun u φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [tripleInner_eq_inner, Real.norm_eq_abs]
      have h1 := abs_inner_clm_le (DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ)) u φ
      have h2 := abs_inner_clm_le
        ((mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))) u φ
      have h3 := abs_mul_clm_le κ_b (DegenerateH2Clamped.evalOneL (hσ := hσ)) u φ
      have h4 := abs_mul_clm_le κ_r (DegenerateH2Clamped.derivOneL (hσ := hσ)) u φ
      have htri :
          |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ +
              ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ +
              κ_b * (u.evalOneL * φ.evalOneL) + κ_r * (u.derivOneL * φ.derivOneL)| ≤
            |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ| +
              |⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ| +
              |κ_b * (u.evalOneL * φ.evalOneL)| + |κ_r * (u.derivOneL * φ.derivOneL)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simp only [ContinuousLinearMap.comp_apply] at h2
      linarith

/-- Evaluation formula `tripleBilin q hq κ_b κ_r y φ = tripleInner q hq κ_b κ_r y φ`. -/
@[simp, grind =] theorem tripleBilin_apply (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (y φ : BeamH2Zero hσ) :
    tripleBilin q hq κ_b κ_r y φ = tripleInner q hq κ_b κ_r y φ := by rfl

/-- Diagonal evaluation `tripleBilin q hq κ_b κ_r y y = tripleNormSq q hq κ_b κ_r y`. -/
theorem tripleBilin_self (q : W1Inf) {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (κ_b κ_r : ℝ) (y : BeamH2Zero hσ) :
    tripleBilin q hq κ_b κ_r y y = tripleNormSq q hq κ_b κ_r y :=
  (tripleNormSq_eq_tripleInner q hq κ_b κ_r y).symm

/-- Coercivity of `tripleBilin` for nonnegative boundary stiffnesses `κ_b, κ_r ≥ 0` with explicit
coercivity constant `(max 1 (3 / (2 * q₀)))⁻¹`. -/
theorem isCoercive_tripleBilin (q : W1Inf) {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) :
    IsCoercive (tripleBilin (hσ := hσ) q hq κ_b κ_r) := by
  have hM : 0 < max (1 : ℝ) (3 / (2 * q₀)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨(max (1 : ℝ) (3 / (2 * q₀)))⁻¹, inv_pos.mpr hM, fun y ↦ ?_⟩
  rw [tripleBilin_self, mul_assoc, ← sq, inv_mul_le_iff₀ hM]
  exact norm_sq_le_tripleNormSq q hq hκb hκr y

/-- Two-sided equivalence between `||| · |||` and `‖ · ‖_{2,σ}` on `H_{\sigma,0}^2(0, 1)`
(Proposition 4, `eq:60a`–`eq:60b` with sharp `q₁`-corrected upper constant). -/
theorem prop4_norm_equivalence (q : W1Inf) {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (y : BeamH2Zero hσ) :
    (max (1 : ℝ) (3 / (2 * q₀)))⁻¹ * ‖y‖ ^ 2 ≤ tripleNormSq q hq κ_b κ_r y ∧
      tripleNormSq q hq κ_b κ_r y ≤
        max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀))
          (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) * ‖y‖ ^ 2 := by
  have hM : 0 < max (1 : ℝ) (3 / (2 * q₀)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact ⟨(inv_mul_le_iff₀ hM).mpr (norm_sq_le_tripleNormSq q hq hκb hκr y),
    tripleNormSq_le_norm_sq q hq hκb hκr y⟩

end TripleBilin

/-! ### 2. Variational RHS and Continuous Linear Lax–Milgram Solver (`eq:57`, `eq:61`–`eq:63`) -/

section AuxBVPSolver

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Continuous linear boundary functional `Ψ(φ) = λ φ(1) + μ φ'(1)` on `H_{\sigma,0}^2(0, 1)`
(`eq:62`). -/
def auxBVPRHS (hσ : IsDegenerateWeight σ) (lam mu : ℝ) : StrongDual ℝ (BeamH2Zero hσ) :=
  lam • DegenerateH2Clamped.evalOneL (hσ := hσ) + mu • DegenerateH2Clamped.derivOneL (hσ := hσ)

/-- Definitional formula for `auxBVPRHS`. -/
theorem auxBVPRHS_def (hσ : IsDegenerateWeight σ) :
    auxBVPRHS hσ = fun lam mu ↦
      lam • DegenerateH2Clamped.evalOneL (hσ := hσ) +
        mu • DegenerateH2Clamped.derivOneL (hσ := hσ) := by rfl

/-- Evaluation formula `auxBVPRHS hσ lam mu φ = lam * φ.evalOneL + mu * φ.derivOneL`. -/
@[simp, grind =] theorem auxBVPRHS_apply (hσ : IsDegenerateWeight σ) (lam mu : ℝ)
    (φ : BeamH2Zero hσ) : auxBVPRHS hσ lam mu φ = lam * φ.evalOneL + mu * φ.derivOneL := by
  simp [auxBVPRHS]

/-- Continuous linear map `(λ, μ) ↦ (φ ↦ λ φ(1) + μ φ'(1))` into `StrongDual ℝ (BeamH2Zero hσ)`.
-/
def auxBVPRHSL (hσ : IsDegenerateWeight σ) : ℝ × ℝ →L[ℝ] StrongDual ℝ (BeamH2Zero hσ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (DegenerateH2Clamped.evalOneL (hσ := hσ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (DegenerateH2Clamped.derivOneL (hσ := hσ))

/-- Evaluation formula for `auxBVPRHSL`. -/
@[simp, grind =] theorem auxBVPRHSL_apply (hσ : IsDegenerateWeight σ) (p : ℝ × ℝ)
    (φ : BeamH2Zero hσ) : auxBVPRHSL hσ p φ = p.1 * φ.evalOneL + p.2 * φ.derivOneL := by
  simp [auxBVPRHSL]

/-- Compatibility between `auxBVPRHSL` and `auxBVPRHS`. -/
@[simp] theorem auxBVPRHSL_eq_auxBVPRHS (hσ : IsDegenerateWeight σ) (lam mu : ℝ) :
    auxBVPRHSL hσ (lam, mu) = auxBVPRHS hσ lam mu := by
  ext φ; simp

/-- Continuous linear Lax–Milgram solution operator `(λ, μ) ↦ y ∈ H_{\sigma,0}^2(0, 1)` solving
the auxiliary elliptic variational problem (`eq:57`, `eq:61`). -/
def auxBVPL {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) : ℝ × ℝ →L[ℝ] BeamH2Zero hσ :=
  (isCoercive_tripleBilin (hσ := hσ) q hq hκb hκr).solutionOfFunctional.comp (auxBVPRHSL hσ)

/-- Unique variational solution `y ∈ H_{\sigma,0}^2(0, 1)` of the auxiliary BVP with right-endpoint
data `(λ, μ)` (`eq:57`, `eq:61`). -/
def auxBVP {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (lam mu : ℝ) : BeamH2Zero hσ :=
  auxBVPL hq hκb hκr (lam, mu)

/-- Definitional formula for `auxBVP`. -/
theorem auxBVP_def {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) :
    auxBVP (hσ := hσ) hq hκb hκr = fun lam mu ↦ auxBVPL hq hκb hκr (lam, mu) := by rfl

/-- Evaluation formula linking `auxBVP` to `auxBVPL`. -/
@[simp, grind =] theorem auxBVP_eq_auxBVPL {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) : auxBVP (hσ := hσ) hq hκb hκr lam mu = auxBVPL hq hκb hκr (lam, mu) := by rfl

/-- Zero boundary data yield the zero auxiliary solution. -/
theorem auxBVP_zero {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) :
    auxBVP (hσ := hσ) hq hκb hκr 0 0 = 0 := by
  change auxBVPL hq hκb hκr (0 : ℝ × ℝ) = 0
  exact map_zero _

/-- Additivity of `auxBVP` in the boundary data `(λ, μ)`. -/
theorem auxBVP_add {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (lam₁ mu₁ lam₂ mu₂ : ℝ) :
    auxBVP (hσ := hσ) hq hκb hκr (lam₁ + lam₂) (mu₁ + mu₂) =
      auxBVP hq hκb hκr lam₁ mu₁ + auxBVP hq hκb hκr lam₂ mu₂ := by
  change auxBVPL hq hκb hκr ((lam₁, mu₁) + (lam₂, mu₂)) = _
  exact map_add _ _ _

/-- Homogeneity of `auxBVP` in the boundary data `(λ, μ)`. -/
theorem auxBVP_smul {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (c lam mu : ℝ) :
    auxBVP (hσ := hσ) hq hκb hκr (c * lam) (c * mu) = c • auxBVP hq hκb hκr lam mu := by
  change auxBVPL hq hκb hκr (c • (lam, mu)) = _
  exact map_smul _ c (lam, mu)

/-- Variational identity (`eq:57`, `eq:61`) satisfied by `auxBVP hq hκb hκr lam mu`. -/
theorem tripleInner_auxBVP_eq {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) (φ : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r (auxBVP hq hκb hκr lam mu) φ =
      lam * φ.evalOneL + mu * φ.derivOneL := by
  have h := (isCoercive_tripleBilin (hσ := hσ) q hq hκb hκr).apply_solutionOfFunctional_eq
    (auxBVPRHSL hσ (lam, mu)) φ
  simpa only [auxBVP, auxBVPL, ContinuousLinearMap.comp_apply, tripleBilin_apply,
    auxBVPRHSL_apply] using h

/-- Uniqueness of the variational solution to `eq:57`. -/
theorem auxBVP_unique {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) {lam mu : ℝ} {y : BeamH2Zero hσ}
    (hy : ∀ φ : BeamH2Zero hσ, tripleInner q hq κ_b κ_r y φ = lam * φ.evalOneL + mu * φ.derivOneL) :
    y = auxBVP hq hκb hκr lam mu := by
  have hy' : ∀ φ : BeamH2Zero hσ,
      tripleBilin q hq κ_b κ_r y φ = auxBVPRHSL hσ (lam, mu) φ := fun φ ↦ by
    simpa only [tripleBilin_apply, auxBVPRHSL_apply] using hy φ
  have h := (isCoercive_tripleBilin (hσ := hσ) q hq hκb hκr).eq_solutionOfFunctional hy'
  simpa only [auxBVP, auxBVPL, ContinuousLinearMap.comp_apply] using h

/-- Existence and uniqueness for the auxiliary variational problem (`eq:57`, `eq:61`). -/
theorem auxBVP_existsUnique {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (lam mu : ℝ) :
    ∃! y : BeamH2Zero hσ, ∀ φ : BeamH2Zero hσ,
      tripleInner q hq κ_b κ_r y φ = lam * φ.evalOneL + mu * φ.derivOneL :=
  ⟨auxBVP hq hκb hκr lam mu, tripleInner_auxBVP_eq hq hκb hκr lam mu,
    fun _ hy ↦ auxBVP_unique hq hκb hκr hy⟩

end AuxBVPSolver

/-! ### 3. A Priori Energy, `L²`, and Boundary Bounds (`eq:58`–`eq:59`, `eq:63a`–`eq:64`) -/

section APrioriBounds

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private lemma norm_mulSqrtAxialL_sq_le_tripleNormSq {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (y : BeamH2Zero hσ) :
    ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 ≤ tripleNormSq q hq κ_b κ_r y := by
  rw [tripleNormSq_eq]
  nlinarith [sq_nonneg ‖y.weightedSecondDerivL‖, sq_nonneg y.evalOneL, sq_nonneg y.derivOneL]

/-- Diagonal energy identity `||| y |||² = λ y(1) + μ y'(1)` (`eq:63a`). -/
theorem tripleNormSq_auxBVP_eq {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) :
    tripleNormSq q hq κ_b κ_r (auxBVP (hσ := hσ) hq hκb hκr lam mu) =
      lam * (auxBVP (hσ := hσ) hq hκb hκr lam mu).evalOneL +
        mu * (auxBVP (hσ := hσ) hq hκb hκr lam mu).derivOneL :=
  (tripleNormSq_eq_tripleInner q hq κ_b κ_r _).trans
    (tripleInner_auxBVP_eq hq hκb hκr lam mu (auxBVP hq hκb hκr lam mu))

/-- Trace bound `|y(1)| ≤ √(1 / q₀) * ||| y |||` on `H_{\sigma,0}^2(0, 1)`. -/
theorem abs_evalOneL_le_sqrt_tripleNormSq {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (y : BeamH2Zero hσ) :
    |y.evalOneL| ≤ Real.sqrt (1 / q₀) * Real.sqrt (tripleNormSq q hq κ_b κ_r y) := by
  have hq0_nn : 0 ≤ 1 / q₀ := (one_div_pos.mpr hq.q₀_pos).le
  have hsq : y.evalOneL ^ 2 ≤
      (Real.sqrt (1 / q₀) * Real.sqrt (tripleNormSq q hq κ_b κ_r y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0_nn, Real.sq_sqrt (tripleNormSq_nonneg q hq hκb hκr y)]
    exact (BeamH2Zero.evalOneL_sq_le_div_q0 y hq).trans
      (mul_le_mul_of_nonneg_left (norm_mulSqrtAxialL_sq_le_tripleNormSq hq hκb hκr y) hq0_nn)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Slope trace bound `|y'(1)| ≤ C₁ * ||| y |||` on `H_{\sigma,0}^2(0, 1)`. -/
theorem abs_derivOneL_le_auxTraceConstC1_mul_sqrt_tripleNormSq {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (y : BeamH2Zero hσ) :
    |y.derivOneL| ≤ auxTraceConstC1 σ q₀ * Real.sqrt (tripleNormSq q hq κ_b κ_r y) := by
  set M := max (1 / q₀) (1 / (σ 1 * (2 - degeneracyConst σ)))
  have hM_nn : 0 ≤ M := (one_div_pos.mpr hq.q₀_pos).le.trans (le_max_left _ _)
  have hsum_le : ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 + ‖y.weightedSecondDerivL‖ ^ 2 ≤
      tripleNormSq q hq κ_b κ_r y := by
    rw [tripleNormSq_eq]; nlinarith [sq_nonneg y.evalOneL, sq_nonneg y.derivOneL]
  have hsq : y.derivOneL ^ 2 ≤
      (auxTraceConstC1 σ q₀ * Real.sqrt (tripleNormSq q hq κ_b κ_r y)) ^ 2 := by
    rw [mul_pow, auxTraceConstC1_sq hσ q₀, Real.sq_sqrt (tripleNormSq_nonneg q hq hκb hκr y)]
    have h1 := BeamH2Zero.derivOneL_sq_le_weighted y hq
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (1 / q₀)
      (1 / (σ 1 * (2 - degeneracyConst σ)))) (sq_nonneg ‖mulSqrtAxialL q hq y.derivL‖)
    have h3 : ‖y.weightedSecondDerivL‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ)) ≤
        M * ‖y.weightedSecondDerivL‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg zero_le_two hM_nn)
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (auxTraceConstC1_nonneg σ q₀) (Real.sqrt_nonneg _)))

/-- A priori triple-norm bound `||| y |||² ≤ C_{λ,μ}²` (`eq:58`, `eq:64`). -/
theorem tripleNormSq_auxBVP_le_bound {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) :
    tripleNormSq q hq κ_b κ_r (auxBVP (hσ := hσ) hq hκb hκr lam mu) ≤
      (auxBoundConst σ q₀ lam mu) ^ 2 := by
  let y := auxBVP (hσ := hσ) hq hκb hκr lam mu
  set r := Real.sqrt (tripleNormSq q hq κ_b κ_r y)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = tripleNormSq q hq κ_b κ_r y :=
    Real.sq_sqrt (tripleNormSq_nonneg q hq hκb hκr y)
  have h1 : lam * y.evalOneL ≤ |lam| * |y.evalOneL| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h2 : mu * y.derivOneL ≤ |mu| * |y.derivOneL| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h3 := mul_le_mul_of_nonneg_left (abs_evalOneL_le_sqrt_tripleNormSq hq hκb hκr y)
    (abs_nonneg lam)
  have h4 := mul_le_mul_of_nonneg_left
    (abs_derivOneL_le_auxTraceConstC1_mul_sqrt_tripleNormSq hq hκb hκr y) (abs_nonneg mu)
  have hquad : r ^ 2 ≤ auxBoundConst σ q₀ lam mu * r := by
    rw [hr_sq, tripleNormSq_auxBVP_eq, auxBoundConst_apply]; linarith
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rw [← hr_sq, ← hr0, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [← hr_sq]
    exact pow_le_pow_left₀ hr_nn (le_of_mul_le_mul_right (by linarith) hr_pos) 2

/-- A priori `L²(0, 1)` bound `‖y‖_{L²}² ≤ q₀⁻¹ C_{λ,μ}²` (`eq:58`). -/
theorem norm_valueL_auxBVP_sq_le {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) :
    ‖(auxBVP (hσ := hσ) hq hκb hκr lam mu).valueL‖ ^ 2 ≤
      (1 / q₀) * (auxBoundConst σ q₀ lam mu) ^ 2 := by
  let y := auxBVP (hσ := hσ) hq hκb hκr lam mu
  have hpoinc := BeamH2Zero.norm_valueL_sq_le_div_q0 y hq
  have hq0_nn : 0 ≤ 1 / q₀ := (one_div_pos.mpr hq.q₀_pos).le
  exact (hpoinc.1.trans hpoinc.2).trans <|
    (mul_le_mul_of_nonneg_left (norm_mulSqrtAxialL_sq_le_tripleNormSq hq hκb hκr y) hq0_nn).trans <|
      mul_le_mul_of_nonneg_left (tripleNormSq_auxBVP_le_bound hq hκb hκr lam mu) hq0_nn

/-- Boundary-energy bound `κ_b y(1)² + κ_r y'(1)² ≤ C_{λ,μ}²` for `y = auxBVP hq hκb hκr lam mu`.
-/
theorem boundary_energy_auxBVP_le {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) :
    κ_b * (auxBVP (hσ := hσ) hq hκb hκr lam mu).evalOneL ^ 2 +
        κ_r * (auxBVP (hσ := hσ) hq hκb hκr lam mu).derivOneL ^ 2 ≤
      (auxBoundConst σ q₀ lam mu) ^ 2 := by
  have hbd := tripleNormSq_auxBVP_le_bound (hσ := hσ) hq hκb hκr lam mu
  rw [tripleNormSq_eq] at hbd
  nlinarith [sq_nonneg ‖(auxBVP (hσ := hσ) hq hκb hκr lam mu).weightedSecondDerivL‖,
    sq_nonneg ‖mulSqrtAxialL q hq (auxBVP (hσ := hσ) hq hκb hκr lam mu).derivL‖]

end APrioriBounds

/-! ### 4. Repaired Strong Regularity and Boundary Laws (`eq:60`, `eq:65`–`eq:68`) -/

section StrongRegularity

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private lemma w1h1_value_add_abvp (x y : W1H1) :
    TauCeti.W1p.value (x + y) = TauCeti.W1p.value x + TauCeti.W1p.value y := by
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_add_abvp (x y : W1H1) :
    TauCeti.W1p.gradient (x + y) = TauCeti.W1p.gradient x + TauCeti.W1p.gradient y := by
  rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Repaired strong regularity and boundary conditions for the auxiliary elliptic BVP (`eq:60`,
`eq:65`–`eq:68`): the unique variational solution `y = auxBVP hq hκb hκr lam mu` lies in
`Q_{σ,q,0}(0, 1)` with zero flux gradient `((σ y'')' - q y')' = 0`, right-endpoint boundary laws
`q(1) y'(1) - (σ y'')'(1) + κ_b y(1) = λ` and `σ(1) y''(1) + κ_r y'(1) = μ`, left moment trace
`(σ y'')(0) = 0` under `(SD)`, and left slope `y'(0) = 0` under `(WD)`. -/
theorem auxBVP_inQSigmaQZero {q : W1Inf} {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (lam mu : ℝ) :
    let y := auxBVP (hσ := hσ) hq hκb hκr lam mu
    ∃ hy : InQSigmaQZero q y,
      TauCeti.W1p.gradient hy.flux = 0 ∧
      -wRep1 hy.flux + κ_b * y.evalOneL = lam ∧
      wRep1 hy.moment + κ_r * y.derivOneL = mu ∧
      (IsStronglyDegenerate σ → wRep0 hy.moment = 0) ∧
      (∀ hwd : IsWeaklyDegenerate σ, y.toDegenerateH2L.derivZeroWL hwd = 0) := by
  dsimp only
  let y := auxBVP (hσ := hσ) hq hκb hκr lam mu
  have hvar : ∀ φ : BeamH2Zero hσ,
      tripleInner q hq κ_b κ_r y φ = lam * φ.evalOneL + mu * φ.derivOneL :=
    tripleInner_auxBVP_eq hq hκb hκr lam mu
  obtain ⟨P, hP⟩ := exists_w1h1_gradient_eq (mulAxialL q y.derivL)
  have hdist : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1,
          (y.weightedCurvatureL - TauCeti.W1p.value P) x *
            deriv (deriv (φ : ℝ → ℝ)) x = 0 := by
    intro φ
    let φ₀ := DegenerateH2Clamped.ofTestFunction hσ φ
    have hv := hvar φ₀
    rw [tripleInner_def] at hv
    simp only [φ₀, DegenerateH2Clamped.evalOneL_ofTestFunction,
      DegenerateH2Clamped.derivOneL_ofTestFunction, mul_zero, add_zero] at hv
    have hi_curv :
        ∫ x in Ioo (0 : ℝ) 1, y.weightedSecondDerivL x * φ₀.weightedSecondDerivL x =
          ∫ x in Ioo (0 : ℝ) 1, y.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.weightedSecondDerivL_ofTestFunction_ae hσ φ,
        DegenerateH2.weightedCurvatureL_ae_eq y.toDegenerateH2L] with x hx1 hx2
      rw [DegenerateH2Clamped.weightedCurvatureL_eq y, hx2,
        ← DegenerateH2Clamped.weightedSecondDerivL_eq y, hx1]; ring
    have hi_q :
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (y.derivL x * φ₀.derivL x) =
          -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x := by
      rw [integral_w1h1_value_mul_deriv_deriv_testFunction P φ, neg_neg, hP]
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.derivL_ofTestFunction_ae hσ φ,
        coeFn_mulAxialL q y.derivL] with x hφ hq'
      rw [hφ, hq']; ring
    have hd2_mem : MemLp (deriv (deriv (φ : ℝ → ℝ))) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (((contDiff_infty_iff_deriv.mp (φ.contDiff.deriv')).2).continuous).continuousOn
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hcomb :
        ∫ x in Ioo (0 : ℝ) 1,
            (y.weightedCurvatureL - TauCeti.W1p.value P) x * deriv (deriv (φ : ℝ → ℝ)) x =
          (∫ x in Ioo (0 : ℝ) 1, y.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x) -
            ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x := by
      have hi1 : Integrable (fun x ↦ y.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (Lp.memLp y.weightedCurvatureL).integrable_mul hd2_mem
      have hi2 : Integrable (fun x ↦ TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x)
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (Lp.memLp (TauCeti.W1p.value P)).integrable_mul hd2_mem
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub y.weightedCurvatureL (TauCeti.W1p.value P)] with x hx
      rw [hx, Pi.sub_apply, sub_mul]
    linarith [hv, hcomb, hi_curv, hi_q]
  have hloc : LocallyIntegrableOn
      ((y.weightedCurvatureL - TauCeti.W1p.value P :
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.Lp.locallyIntegrableOn _ one_le_two
  obtain ⟨c₀, c₁, haff⟩ := exists_ae_eq_affine_Ioo_of_integral_deriv_deriv_mul_eq_zero hloc hdist
  let M : W1H1 := P + w1h1Affine c₀ c₁
  let flx : W1H1 := w1h1Affine c₁ 0
  have hM_val : TauCeti.W1p.value M = y.weightedCurvatureL := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value P) (TauCeti.W1p.value (w1h1Affine c₀ c₁)),
      value_w1h1Affine_ae c₀ c₁, haff,
      Lp.coeFn_sub y.weightedCurvatureL (TauCeti.W1p.value P)] with x ha hw hlin hsub
    rw [w1h1_value_add_abvp, ha, Pi.add_apply, hw]
    rw [hsub, Pi.sub_apply] at hlin; linarith
  have hflx_val : TauCeti.W1p.value flx = TauCeti.W1p.gradient M - mulAxialL q y.derivL := by
    apply Lp.ext
    filter_upwards [value_w1h1Affine_ae c₁ 0,
      Lp.coeFn_sub (TauCeti.W1p.gradient M) (mulAxialL q y.derivL),
      Lp.coeFn_add (TauCeti.W1p.gradient P) (TauCeti.W1p.gradient (w1h1Affine c₀ c₁)),
      gradient_w1h1Affine_ae c₀ c₁] with x hw hs hg hga
    rw [hw, hs, Pi.sub_apply, show M = P + w1h1Affine c₀ c₁ from rfl, w1h1_gradient_add_abvp,
      hg, Pi.add_apply, hga, hP]; ring
  have hy_mem : InQSigmaQZero q y := InQSigmaQZero.intro M flx hM_val hflx_val
  have hM_eq : hy_mem.moment = M := hy_mem.moment_eq hM_val
  have hflx_eq : hy_mem.flux = flx := hy_mem.flux_eq (by rw [hM_eq]; exact hflx_val)
  have hflx_grad : TauCeti.W1p.gradient hy_mem.flux = 0 := by
    rw [hflx_eq, show flx = w1h1Affine c₁ 0 from rfl, gradient_w1h1Affine]
    exact Lp.ext ((Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ)).trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm)
  have hbc : ∀ φ : BeamH2Zero hσ,
      (-wRep1 hy_mem.flux + κ_b * y.evalOneL - lam) * φ.evalOneL +
        (wRep1 hy_mem.moment + κ_r * y.derivOneL - mu) * φ.derivOneL = 0 := by
    intro φ
    have h1 := hvar φ
    rw [tripleInner_def] at h1
    have hibp := hy_mem.integral_gradient_flux_mul_valueL φ
    have hzero_int : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hy_mem.flux x * φ.valueL x = 0 := by
      rw [hflx_grad]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    have hcomm :
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * y.derivL x * φ.derivL x =
          ∫ x in Ioo (0 : ℝ) 1,
            qRep q (projIcc 0 1 zero_le_one x) * (y.derivL x * φ.derivL x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
    rw [hzero_int, hcomm] at hibp
    linarith [h1, hibp]
  let φVal : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightVal (contDiff_hermiteRightVal.of_le (by simp))
      hermiteRightVal_zero deriv_hermiteRightVal_zero
  let φSlope : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightSlope
      (contDiff_hermiteRightSlope.of_le (by simp))
      hermiteRightSlope_zero deriv_hermiteRightSlope_zero
  have hbc_val := hbc φVal
  have hbc_slope := hbc φSlope
  simp only [φVal, φSlope, DegenerateH2Clamped.evalOneL_eq, DegenerateH2Clamped.derivOneL_eq,
    DegenerateH2Clamped.toDegenerateH2L_ofContDiff, DegenerateH2.evalOneL_ofContDiff,
    DegenerateH2.derivOneL_ofContDiff] at hbc_val hbc_slope
  obtain ⟨hf_eq, hm_eq⟩ := eq_zero_of_hermiteRight_boundary_eq_zero hbc_val hbc_slope
  rw [← DegenerateH2Clamped.evalOneL_eq y] at hf_eq
  rw [← DegenerateH2Clamped.derivOneL_eq y] at hm_eq
  exact ⟨hy_mem, hflx_grad, sub_eq_zero.mp hf_eq, sub_eq_zero.mp hm_eq,
    fun hsd ↦ hy_mem.wRep0_moment_eq_zero_of_isStronglyDegenerate hsd,
    fun hwd ↦ DegenerateH2Clamped.derivZero_eq_zero_of_isWeaklyDegenerate hwd y⟩

/-- Interior second-order bending-moment regularity for the auxiliary BVP away from `x = 0`:
for every `0 < a < 1`, `σ y'' ∈ H^2(a, 1)`. -/
theorem auxBVP_exists_moment_h2_subinterval {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (lam mu : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let y := auxBVP (hσ := hσ) hq hκb hκr lam mu
    ∃ M_a dM_a : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value M_a =ᵐ[volume.restrict (Ioo a 1)]
        (DegenerateH2Clamped.weightedCurvatureL y : ℝ → ℝ) ∧
      TauCeti.W1p.value dM_a =ᵐ[volume.restrict (Ioo a 1)] TauCeti.W1p.gradient M_a := by
  dsimp only
  obtain ⟨hy, _⟩ := auxBVP_inQSigmaQZero (hσ := hσ) hq hκb hκr lam mu
  exact hy.exists_moment_h2_subinterval ha0 ha1

end StrongRegularity

/-! ### 5. Case-1 Disproof of Literal `Q_{σ,0}` Regularity in Proposition 4 -/

section LiteralProp4Disproof

private lemma lp_integrable_sq_abvp (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun x ↦ (f x) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (Lp.memLp f).norm.integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma w1h1_eq_zero_of_gradient_eq_zero_wRep1_eq_zero {w : W1H1}
    (hgrad : TauCeti.W1p.gradient w = 0) (hw1 : wRep1 w = 0) : w = 0 := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  rw [map_zero, ContinuousMap.zero_apply]
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w t
    ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hint0 : ∫ r in t.1..(1 : ℝ), TauCeti.W1p.gradient w r = 0 := by
    rw [intervalIntegral.integral_of_le t.2.2, integral_Ioc_eq_integral_Ioo, hgrad]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left t.2.1)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))
  rw [hint0, ← wRep1_apply, hw1, zero_sub] at hftc
  linarith

private lemma mulAxialL_axialForceConst_one (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    mulAxialL (axialForceConst 1) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_mulAxialL (axialForceConst 1) f] with x hx
  rw [hx, qRep_axialForceConst_apply, one_mul]

/-- **Case-1 Disproof of the literal `Q_{σ,0}(0, 1)` regularity claim in Proposition 4**
(`a2.tex:890, 984, 1024`): for `σ(x) = 4 x^{1/2}` (weakly degenerate), `q(x) = 1`, `κ_b = κ_r = 0`,
and `(λ, μ) = (0, 1)`, the unique auxiliary variational solution `y = auxBVP hq hκb hκr 0 1`
satisfies `y ∈ Q_{σ,q,0}(0, 1)` with `(σ y'')' = y'` and `(σ y'')(0) ≠ 0`, so `σ y'' ∉ H^2(0, 1)`
and hence `y ∉ Q_{σ,0}(0, 1)`. -/
theorem prop4_literal_qsigma_disproof :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
        (lam mu : ℝ),
        InQSigmaZero (BeamH2Zero.toBeamH2L (auxBVP (hσ := hσ) hq hκb hκr lam mu))) := by
  intro hall
  let σ : ℝ → ℝ := degPowerWeight 4 (1 / 2)
  have hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hσ : IsDegenerateWeight σ := hwd.isDegenerateWeight
  let q : W1Inf := axialForceConst 1
  have hq : IsAdmissibleAxialForce q 1 1 0 := isAdmissibleAxialForce_axialForceConst zero_lt_one
  let y : BeamH2Zero hσ := auxBVP (hσ := hσ) hq le_rfl le_rfl 0 1
  have hyQ : InQSigmaZero (BeamH2Zero.toBeamH2L y) := hall hσ hq le_rfl le_rfl 0 1
  obtain ⟨hy, hgrad_flx, hbc_flx, hbc_mom, _, hdy0⟩ := auxBVP_inQSigmaQZero (hσ := hσ) hq
    (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) 0 1
  have hflx0 : hy.flux = 0 :=
    w1h1_eq_zero_of_gradient_eq_zero_wRep1_eq_zero hgrad_flx (by linarith)
  have hgrad_mom : TauCeti.W1p.gradient hy.moment = y.derivL := by
    have hvf := hy.value_flux
    rw [hflx0, ← TauCeti.W1p.valueL_apply, map_zero, mulAxialL_axialForceConst_one] at hvf
    exact sub_eq_zero.mp hvf.symm
  let mRep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one hy.moment (projIcc 0 1 zero_le_one x)
  have hmRep_cont : Continuous mRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one hy.moment).continuous.comp continuous_projIcc
  have hmRep_sub : ∀ t : Icc (0 : ℝ) 1, mRep t.1 - mRep 0 = y.repL t := by
    intro t
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one hy.moment
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ t
    have hrep_y := DegenerateH2.repL_eq_integral_derivRep_of_evalZero_eq_zero y.toDegenerateH2L
      y.evalZero_eq_zero t
    have hint_eq : ∫ r in (0 : ℝ)..t.1, TauCeti.W1p.gradient hy.moment r =
        ∫ r in (0 : ℝ)..t.1, y.toDegenerateH2L.derivRep r := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hgrad_mom,
        DegenerateH2Clamped.derivL_eq]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        (DegenerateH2.derivL_ae_eq_derivRep y.toDegenerateH2L))
    dsimp only [mRep]
    rw [projIcc_of_mem zero_le_one t.2, projIcc_left zero_le_one, DegenerateH2Clamped.repL_eq,
      hrep_y, ← hint_eq, hftc]
  have hmRep1 : mRep 1 = 1 := by
    dsimp only [mRep]; rw [projIcc_right zero_le_one, ← wRep1_apply]; linarith
  have hcurv_div_ae : (fun x ↦ y.toDegenerateH2L.weightedSecondDerivL x / Real.sqrt (σ x))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ mRep x / σ x := by
    have hval_m : (TauCeti.W1p.value hy.moment : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (y.toDegenerateH2L.weightedCurvatureL : ℝ → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ))
        (hy.value_moment.trans (DegenerateH2Clamped.weightedCurvatureL_eq y)))
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one hy.moment,
      hval_m, DegenerateH2.weightedCurvatureL_ae_eq y.toDegenerateH2L,
      ae_restrict_mem measurableSet_Ioo] with x hmr hvm hwc hx
    have hσ_pos : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)
    have hsq_pos : 0 < Real.sqrt (σ x) := Real.sqrt_pos.mpr hσ_pos
    have hm_eq : mRep x = Real.sqrt (σ x) * y.toDegenerateH2L.weightedSecondDerivL x := by
      dsimp only [mRep]; rw [← hmr, hvm, hwc]
    calc
      y.toDegenerateH2L.weightedSecondDerivL x / Real.sqrt (σ x)
        = (Real.sqrt (σ x) * y.toDegenerateH2L.weightedSecondDerivL x) /
            (Real.sqrt (σ x) * Real.sqrt (σ x)) := by
          rw [mul_div_mul_left _ _ hsq_pos.ne']
      _ = mRep x / σ x := by rw [hm_eq, Real.mul_self_sqrt hσ_pos.le]
  have hm0_ne : mRep 0 ≠ 0 := by
    intro hm0
    have hm_eq_y : ∀ t : Icc (0 : ℝ) 1, mRep t.1 = y.repL t := fun t ↦ by linarith [hmRep_sub t]
    set M : ℝ := ‖y.repL‖
    have hdy_bd : ∀ x ∈ Icc (0 : ℝ) 1, |y.toDegenerateH2L.derivRep x| ≤ M / 2 := by
      intro x hx
      have hac : AbsolutelyContinuousOnInterval y.toDegenerateH2L.derivRep 0 x :=
        (DegenerateH2.absolutelyContinuousOnInterval_derivRep_of_isWeaklyDegenerate hwd
          y.toDegenerateH2L).mono (by
            rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
      have hder : ∀ᵐ t, t ∈ uIoc (0 : ℝ) x →
          HasDerivAt y.toDegenerateH2L.derivRep
            (y.toDegenerateH2L.weightedSecondDerivL t / Real.sqrt (σ t)) t := by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (DegenerateH2.ae_hasDerivAt_derivRep y.toDegenerateH2L),
          show ∀ᵐ t : ℝ, t ≠ x by rw [ae_iff]; simp] with t ht htx hm
        rw [uIoc_of_le hx.1] at hm
        exact ht ⟨hm.1, lt_of_lt_of_le (lt_of_le_of_ne hm.2 htx) hx.2⟩
      have hftc := hac.integral_eq_sub_of_ae_hasDerivAt hder
      rw [← DegenerateH2.derivZeroWL_apply hwd, hdy0 hwd, sub_zero] at hftc
      have hint_lhs : ∫ t in (0 : ℝ)..x,
          y.toDegenerateH2L.weightedSecondDerivL t / Real.sqrt (σ t) =
          ∫ t in Ioo (0 : ℝ) x, mRep t / σ t := by
        rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hcurv_div_ae)
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ (M / 4) * t ^ (-(1 / 2 : ℝ)))
          (Ioo (0 : ℝ) x) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (M / 4))
      have hm_div_int : IntegrableOn (fun t ↦ mRep t / σ t) (Ioo (0 : ℝ) x) volume :=
        ((DegenerateH2.integrableOn_weightedSecondDeriv_div_sqrt_of_isWeaklyDegenerate hwd
          y.toDegenerateH2L).mono_set (Ioo_subset_Ioo_right hx.2)).congr
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) hcurv_div_ae)
      have hpt_bd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) x),
          ‖mRep t / σ t‖ ≤ (M / 4) * t ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : 0 < t := ht.1
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2.le.trans hx.2⟩
        have hm_le : |mRep t| ≤ M := by
          rw [hm_eq_y ⟨t, ht_mem⟩]
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm y.repL ⟨t, ht_mem⟩
        have hσt : σ t = 4 * t ^ (1 / 2 : ℝ) := degPowerWeight_of_nonneg 4 (1 / 2) ht0.le
        rw [Real.norm_eq_abs, abs_div, hσt,
          abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht0 _)),
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg ht0.le]
        exact (mul_le_mul_of_nonneg_right hm_le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _))).trans_eq (by ring)
      have hrpow_eval : ∫ t in Ioo (0 : ℝ) x, (M / 4) * t ^ (-(1 / 2 : ℝ)) =
          (M / 2) * x ^ (1 / 2 : ℝ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1,
          intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
        norm_num [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; ring
      have hpow_le_one : x ^ (1 / 2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow hx.1 hx.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc
        |y.toDegenerateH2L.derivRep x|
          = ‖∫ t in Ioo (0 : ℝ) x, mRep t / σ t‖ := by rw [← hftc, hint_lhs, Real.norm_eq_abs]
        _ ≤ ∫ t in Ioo (0 : ℝ) x, ‖mRep t / σ t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo (0 : ℝ) x, (M / 4) * t ^ (-(1 / 2 : ℝ)) :=
            integral_mono_ae hm_div_int.norm hrpow_int hpt_bd
        _ = (M / 2) * x ^ (1 / 2 : ℝ) := hrpow_eval
        _ ≤ (M / 2) * 1 := mul_le_mul_of_nonneg_left hpow_le_one (by positivity)
        _ = M / 2 := mul_one _
    have hM_le : M ≤ M / 2 := by
      refine (ContinuousMap.norm_le y.repL (by positivity)).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs, DegenerateH2Clamped.repL_eq,
        DegenerateH2.repL_eq_integral_derivRep_of_evalZero_eq_zero y.toDegenerateH2L
          y.evalZero_eq_zero t]
      have hint_d : IntegrableOn y.toDegenerateH2L.derivRep (Ioo (0 : ℝ) t.1) volume :=
        (DegenerateH2.integrableOn_derivRep y.toDegenerateH2L).mono_set (Ioo_subset_Ioo_right t.2.2)
      have hpt : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t.1),
          ‖y.toDegenerateH2L.derivRep s‖ ≤ M / 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs]; exact hdy_bd s ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      calc
        |∫ s in (0 : ℝ)..t.1, y.toDegenerateH2L.derivRep s|
          = ‖∫ s in Ioo (0 : ℝ) t.1, y.toDegenerateH2L.derivRep s‖ := by
            rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo,
              Real.norm_eq_abs]
        _ ≤ ∫ s in Ioo (0 : ℝ) t.1, ‖y.toDegenerateH2L.derivRep s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo (0 : ℝ) t.1, (M / 2) := integral_mono_ae hint_d.norm (integrable_const _) hpt
        _ = t.1 * (M / 2) := by
            rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real,
              Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal t.2.1]
        _ ≤ 1 * (M / 2) := mul_le_mul_of_nonneg_right t.2.2 (by positivity)
        _ = M / 2 := one_mul _
    have hM0 : M = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have hrep1 : |y.repL ⟨1, right_mem_Icc.mpr zero_le_one⟩| ≤ 0 := by
      have hle := ContinuousMap.norm_coe_le_norm y.repL ⟨1, right_mem_Icc.mpr zero_le_one⟩
      rw [Real.norm_eq_abs] at hle
      exact hle.trans_eq hM0
    have hm1_zero : mRep 1 = 0 :=
      (hm_eq_y ⟨1, right_mem_Icc.mpr zero_le_one⟩).trans
        (abs_eq_zero.mp (le_antisymm hrep1 (abs_nonneg _)))
    linarith [hmRep1, hm1_zero]
  obtain ⟨M₁, M₁', hM₁, hM₁'⟩ :=
    (inQSigma_iff _).mp ((inQSigmaZero_iff_of_isWeaklyDegenerate hwd _).mp hyQ).1
  have hM₁_eq : M₁ = hy.moment := (hy.moment_eq (by
    simpa only [BeamH2Zero.toDegenerateH2L_toBeamH2L,
      ← DegenerateH2Clamped.weightedCurvatureL_eq] using hM₁)).symm
  rw [hM₁_eq, hgrad_mom] at hM₁'
  let gRep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁' (projIcc 0 1 zero_le_one x)
  have hgd_eqOn : Set.EqOn gRep y.toDegenerateH2L.derivRep (Ioo (0 : ℝ) 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      ((TauCeti.W1p.intervalRepresentativeL zero_lt_one M₁').continuous.comp
        continuous_projIcc).continuousOn
      ((DegenerateH2.continuousOn_derivRep_Icc_of_isWeaklyDegenerate hwd y.toDegenerateH2L).mono
        Ioo_subset_Icc_self)
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one M₁',
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hM₁'),
      DegenerateH2.derivL_ae_eq_derivRep y.toDegenerateH2L] with x hmr hv hd
    dsimp only [gRep]; rw [← hmr, hv, DegenerateH2Clamped.derivL_eq, hd]
  have hgradM'_ae : (TauCeti.W1p.gradient M₁' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ mRep x / σ x := by
    refine (Filter.EventuallyEq.trans ?_ hcurv_div_ae)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one M₁',
      (ae_restrict_iff' measurableSet_Ioo).mp
        (DegenerateH2.ae_hasDerivAt_derivRep y.toDegenerateH2L)] with x hd1 hd2 hx
    have h1 := hd1 (by rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self hx)
    exact h1.unique ((hd2 hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦ hgd_eqOn ht))
  set c : ℝ := mRep 0
  have hc_pos : 0 < |c| / 2 := half_pos (abs_pos.mpr hm0_ne)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp (hmRep_cont.continuousAt (x := 0)) (|c| / 2) hc_pos
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hdom_int : Integrable (fun x : ℝ ↦ (64 / c ^ 2) * (TauCeti.W1p.gradient M₁' x) ^ 2 + δ⁻¹)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((lp_integrable_sq_abvp (TauCeti.W1p.gradient M₁')).const_mul (64 / c ^ 2)).add
      (integrable_const δ⁻¹)
  have hinv_cont : ContinuousOn (fun x : ℝ ↦ (degPowerWeight 1 1 x)⁻¹) (Ioo (0 : ℝ) 1) :=
    (continuousOn_id.inv₀ fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').congr fun x hx ↦ by
      rw [degPowerWeight_of_nonneg 1 1 hx.1.le, Real.rpow_one, one_mul]; rfl
  have hint_inv : IntegrableOn (fun x ↦ (degPowerWeight 1 1 x)⁻¹) (Ioo (0 : ℝ) 1) volume := by
    refine hdom_int.mono' (hinv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [hgradM'_ae, ae_restrict_mem measurableSet_Ioo] with x hg hx
    have hx0 : 0 < x := hx.1
    rw [degPowerWeight_of_nonneg 1 1 hx0.le, Real.rpow_one, one_mul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
    rcases lt_or_ge x δ with hxδ | hδx
    · have hclose := hδ₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxδ.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hclose
      have hm_lb : |c| / 2 ≤ |mRep x| := by
        have htri := abs_sub_abs_le_abs_sub c (mRep x); rw [abs_sub_comm] at htri; linarith
      have hmsq_lb : c ^ 2 / 4 ≤ (mRep x) ^ 2 := by
        have h1 := pow_le_pow_left₀ hc_pos.le hm_lb 2
        rw [div_pow, sq_abs, sq_abs] at h1; linarith
      have hgsq : (TauCeti.W1p.gradient M₁' x) ^ 2 = (mRep x) ^ 2 / (16 * x) := by
        rw [hg, div_pow]
        dsimp only [σ]
        rw [degPowerWeight_of_nonneg 4 (1 / 2) hx0.le, mul_pow,
          ← Real.sqrt_eq_rpow, Real.sq_sqrt hx0.le]
        ring
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hm0_ne
      have h1 : (64 / c ^ 2) * (c ^ 2 / 4 / (16 * x)) ≤
          (64 / c ^ 2) * ((mRep x) ^ 2 / (16 * x)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmsq_lb (by positivity)) (by positivity)
      have h2 : (64 / c ^ 2) * (c ^ 2 / 4 / (16 * x)) = x⁻¹ := by
        field_simp [hc2_pos.ne', hx0.ne']; norm_num
      rw [hgsq]; linarith [inv_pos.mpr hδ_pos]
    · have hinv_le : x⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hδx
      have hnn : 0 ≤ (64 / c ^ 2) * (TauCeti.W1p.gradient M₁' x) ^ 2 := by positivity
      linarith
  exact not_integrableOn_inv_degPowerWeight_one one_pos hint_inv

end LiteralProp4Disproof

end Papers.arxiv_2512_18179
end
