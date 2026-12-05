module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12360.AT1Existence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# $\xi$-Adaptive Three-Field `AT1` Fracture Energy, Gateaux Variations, and Parameter Calibration

This module formalizes under standard Lean axioms the three-field $\xi$-adaptive `AT1` fracture
energy functional, its Euler–Lagrange first Gateaux variations, closed-form global and pointwise
optimal length-scale formulas, two-sided adaptive length-scale bounds, and asymptotic mesh
parameter calibration on planar domains $\Omega \subseteq \mathbb{R}^2$.

## Main declarations

* `Papers.«arxiv-2506.12360».adaptiveEnergyFieldXi`, `adaptiveEnergyConstXi`,
  `admissibleLengthScaleSet`: three-field $\xi$-adaptive `AT1` energy functionals and box-bounded
  length-scale fields.
* `Papers.«arxiv-2506.12360».varU`, `varVFieldXi`, `varVConstXi`, `varXiConst`, `varXiPointwise`,
  `optimalConstXi`, `optimalFieldXiPointwise`, `optimalFieldXi`: first Euler–Lagrange variations
  and closed-form global/pointwise optimal length scales.
* `Papers.«arxiv-2506.12360».hasDerivAt_adaptiveEnergyFieldXi_u`,
  `hasDerivAt_adaptiveEnergyFieldXi_v`, `hasDerivAt_adaptiveEnergyFieldXi_xi`,
  `optimalConstXi_minimizes_adaptiveEnergyConstXi`,
  `optimalFieldXi_minimizes_adaptiveEnergyFieldXi`,
  `adaptiveEnergyFieldXi_optimalFieldXi_le_optimalConstXi`: exact Gateaux derivatives and global
  optimality.
* `Papers.«arxiv-2506.12360».calibratedZeta`, `calibratedAlpha`,
  `intact_optimalXi_eq_ten_mul_iff_calibratedZeta`,
  `crackTip_optimalXi_eq_two_mul_iff_calibratedAlpha`, `calibratedZeta_at_calibratedAlpha`,
  `calibratedAlpha_half_mesh`, `table1_alpha_quadrupling`: asymptotic parameter calibration.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`):
* Subsection 2.2, lines 322–375 (`Eq. (17)` and `Eqs. (20a)–(20d)`, `(21a)–(21d)`,
  `\label{eq:Eu_const_xi}`–`\label{eq:xi_field_xi}`).
* Subsection 4.1, lines 447–473 (`Eqs. (25)–(26)`, `\label{eq:eta_calib}`, `\label{eq:alpha_calib}`,
  `\label{tab:param_calib}`).

## Formalization notes

Substituting `Eq. (26)` into `Eq. (25)` yields $\zeta = 25 / 8 = 3.125$
(`calibratedZeta_at_calibratedAlpha`), whereas Table 1 (`lines 468–470`) prints $\zeta = 9.36$;
see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Proposed Three-Field $\xi$-Adaptive `AT1` Energy -/

/-- Proposed three-field $\xi$-adaptive `AT1` fracture energy functional on $\Omega \subseteq
\mathbb{R}^2$ with spatially varying penalty $\alpha(x)$ and length scale $\xi(x)$. -/
def adaptiveEnergyFieldXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : TauCeti.W1p volume Ω 2)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (μ / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
    (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ((1 - TauCeti.W1p.value v x + ζ) / ξ x + ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α x * ξ x ∂volume

/-- Definitional unfolding of `adaptiveEnergyFieldXi`. -/
theorem adaptiveEnergyFieldXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (u v : TauCeti.W1p volume Ω 2)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v ξ =
      (μ / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
        (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((1 - TauCeti.W1p.value v x + ζ) / ξ x +
            ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α x * ξ x ∂volume := by rfl

/-- Proposed three-field $\xi$-adaptive `AT1` fracture energy functional with spatially constant
penalty parameter $\alpha \in \mathbb{R}$ and length scale $\xi \in \mathbb{R}$. -/
def adaptiveEnergyConstXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ζ α : ℝ)
    (u v : TauCeti.W1p volume Ω 2) (ξ : ℝ) : ℝ :=
  (μ / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
    (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ((1 - TauCeti.W1p.value v x + ζ) / ξ + ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
    ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α * ξ ∂volume

/-- Definitional unfolding of `adaptiveEnergyConstXi`. -/
theorem adaptiveEnergyConstXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ζ α : ℝ)
    (u v : TauCeti.W1p volume Ω 2) (ξ : ℝ) :
    adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ =
      (μ / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) +
        (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((1 - TauCeti.W1p.value v x + ζ) / ξ + ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α * ξ ∂volume := by rfl

/-- Specialization of `adaptiveEnergyFieldXi` to constant $\alpha$ and $\xi$. -/
@[simp]
theorem adaptiveEnergyFieldXi_const (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (μ Gc cv η ζ α : ℝ) (u v : TauCeti.W1p volume Ω 2) (ξ : ℝ) :
    adaptiveEnergyFieldXi Ω μ Gc cv η ζ (fun _ ↦ α) u v (fun _ ↦ ξ) =
      adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ := by rfl

/-- At $(\mu, \zeta, \alpha) = (2, 0, 0)$, `adaptiveEnergyConstXi` equals `at1RegEnergy`. -/
@[simp, grind =]
theorem adaptiveEnergyConstXi_two_zero_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Gc cv η : ℝ) (u v : TauCeti.W1p volume Ω 2) (ξ : ℝ) :
    adaptiveEnergyConstXi Ω 2 Gc cv η 0 0 u v ξ = at1RegEnergy Ω Gc cv η ξ u v := by
  rw [adaptiveEnergyConstXi_def, at1RegEnergy_def]; simp

/-- Nonnegativity of `adaptiveEnergyFieldXi` on admissible states. -/
theorem adaptiveEnergyFieldXi_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {μ Gc cv η ζ : ℝ} {α ξ : EuclideanSpace ℝ (Fin 2) → ℝ} {u v : TauCeti.W1p volume Ω 2}
    (hμ : 0 ≤ μ) (hGc : 0 ≤ Gc) (hcv : 0 ≤ cv) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ : 0 ≤ ζ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ α x)
    (hξ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < ξ x)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1) :
    0 ≤ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v ξ := by
  rw [adaptiveEnergyFieldXi_def]
  have h1 : 0 ≤ ∫ x in (Ω : Set _), degradationWeight η (TauCeti.W1p.value v x) *
      ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦
      mul_nonneg (hη0.trans (le_degradationWeight hη1 _)) (sq_nonneg _))
  have h2 : 0 ≤ ∫ x in (Ω : Set _), ((1 - TauCeti.W1p.value v x + ζ) / ξ x +
      ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume := by
    refine integral_nonneg_of_ae ?_; filter_upwards [hv, hξ] with x hxv hxξ
    exact add_nonneg (div_nonneg (by linarith) hxξ.le) (mul_nonneg hxξ.le (sq_nonneg _))
  have h3 : 0 ≤ ∫ x in (Ω : Set _), α x * ξ x ∂volume := by
    refine integral_nonneg_of_ae ?_; filter_upwards [hα, hξ] with x hxα hxξ
    exact mul_nonneg hxα hxξ.le
  exact add_nonneg
    (add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (div_nonneg hGc hcv) h2)) h3

/-- Nonnegativity of `adaptiveEnergyConstXi` on admissible states. -/
theorem adaptiveEnergyConstXi_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {μ Gc cv η ζ α ξ : ℝ} {u v : TauCeti.W1p volume Ω 2}
    (hμ : 0 ≤ μ) (hGc : 0 ≤ Gc) (hcv : 0 ≤ cv) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hζ : 0 ≤ ζ) (hα : 0 ≤ α) (hξ : 0 < ξ)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1) :
    0 ≤ adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ := by
  rw [← adaptiveEnergyFieldXi_const]
  exact adaptiveEnergyFieldXi_nonneg hμ hGc hcv hη0 hη1 hζ
    (Eventually.of_forall fun _ ↦ hα) (Eventually.of_forall fun _ ↦ hξ) hv

/-! ### Admissible Length-Scale Box Set and First Gateaux Variations -/

/-- Admissible box-constrained length-scale field set on $\Omega$. -/
def admissibleLengthScaleSet (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (ξMin ξMax : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {ξ | AEStronglyMeasurable ξ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), ξMin ≤ ξ x ∧ ξ x ≤ ξMax}

/-- Definitional unfolding of `admissibleLengthScaleSet`. -/
theorem admissibleLengthScaleSet_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (ξMin ξMax : ℝ) :
    admissibleLengthScaleSet Ω ξMin ξMax =
      {ξ | AEStronglyMeasurable ξ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ξMin ≤ ξ x ∧ ξ x ≤ ξMax} := by rfl

/-- Membership characterization for `admissibleLengthScaleSet`. -/
@[simp, grind =]
theorem mem_admissibleLengthScaleSet_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ξMin ξMax : ℝ) (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax ↔
      AEStronglyMeasurable ξ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ξMin ≤ ξ x ∧ ξ x ≤ ξMax := by rfl

/-- Constant functions in $[\xi_{\min}, \xi_{\max}]$ belong to `admissibleLengthScaleSet`. -/
theorem const_mem_admissibleLengthScaleSet (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {ξMin ξMax c : ℝ} (hMin : ξMin ≤ c) (hMax : c ≤ ξMax) :
    (fun _ ↦ c) ∈ admissibleLengthScaleSet Ω ξMin ξMax :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ ⟨hMin, hMax⟩⟩

/-- Convexity of `admissibleLengthScaleSet`. -/
theorem convex_admissibleLengthScaleSet (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (ξMin ξMax : ℝ) :
    Convex ℝ (admissibleLengthScaleSet Ω ξMin ξMax) := fun _ h₁ _ h₂ a b ha hb hab ↦
  ⟨(h₁.1.const_smul a).add (h₂.1.const_smul b), by
    filter_upwards [h₁.2, h₂.2] with x hx₁ hx₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨(by linear_combination -ξMin * hab : ξMin = a * ξMin + b * ξMin).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha) (mul_le_mul_of_nonneg_left hx₂.1 hb)),
      (add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha)
        (mul_le_mul_of_nonneg_left hx₂.2 hb)).trans_eq (by linear_combination ξMax * hab)⟩⟩

/-- First Euler–Lagrange variation $E_u$ with respect to displacement $u$ in direction
$\varphi$. -/
def varU (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (u v φ : TauCeti.W1p volume Ω 2) : ℝ :=
  μ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    degradationWeight η (TauCeti.W1p.value v x) *
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume

/-- Definitional unfolding of `varU`. -/
theorem varU_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ η : ℝ)
    (u v φ : TauCeti.W1p volume Ω 2) :
    varU Ω μ η u v φ = μ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      degradationWeight η (TauCeti.W1p.value v x) *
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume := by rfl

/-- First Euler–Lagrange variation $E_v$ of `adaptiveEnergyFieldXi` with respect to $v$ in
direction $\varphi$. -/
def varVFieldXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x ∂volume) -
    (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value φ x / ξ x ∂volume) +
    (2 * Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume

/-- Definitional unfolding of `varVFieldXi`. -/
theorem varVFieldXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2) :
    varVFieldXi Ω μ Gc cv η ξ u v φ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x ∂volume) -
        (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value φ x / ξ x ∂volume) +
        (2 * Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume := by rfl

/-- First Euler–Lagrange variation $E_v$ of `adaptiveEnergyConstXi` with respect to $v$ in
direction $\varphi$. -/
def varVConstXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ξ : ℝ)
    (u v φ : TauCeti.W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x ∂volume) -
    (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value φ x / ξ ∂volume) +
    (2 * Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ξ * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume

/-- Definitional unfolding of `varVConstXi`. -/
theorem varVConstXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ξ : ℝ)
    (u v φ : TauCeti.W1p volume Ω 2) :
    varVConstXi Ω μ Gc cv η ξ u v φ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x ∂volume) -
        (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value φ x / ξ ∂volume) +
        (2 * Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ξ * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume := by rfl

/-- Specialization of `varVFieldXi` to spatially constant $\xi$. -/
@[simp]
theorem varVFieldXi_const (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ξ : ℝ)
    (u v φ : TauCeti.W1p volume Ω 2) :
    varVFieldXi Ω μ Gc cv η (fun _ ↦ ξ) u v φ = varVConstXi Ω μ Gc cv η ξ u v φ := by rfl

/-- First variation $E_\xi$ of `adaptiveEnergyConstXi` with respect to constant $\xi$. -/
def varXiConst (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ α : ℝ)
    (v : TauCeti.W1p volume Ω 2) (ξ : ℝ) : ℝ :=
  (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (-(1 - TauCeti.W1p.value v x + ζ) / ξ ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
    ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α ∂volume

/-- Definitional unfolding of `varXiConst`. -/
theorem varXiConst_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ α : ℝ)
    (v : TauCeti.W1p volume Ω 2) (ξ : ℝ) :
    varXiConst Ω Gc cv ζ α v ξ =
      (Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (-(1 - TauCeti.W1p.value v x + ζ) / ξ ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) +
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α ∂volume := by rfl

/-- Closed-form globally optimal constant length scale determined by $E_\xi = 0$. -/
def optimalConstXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ α : ℝ)
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  Real.sqrt
    (((Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (1 - TauCeti.W1p.value v x + ζ) ∂volume) /
      ((Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) +
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α ∂volume))

/-- Definitional unfolding of `optimalConstXi`. -/
theorem optimalConstXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ α : ℝ)
    (v : TauCeti.W1p volume Ω 2) :
    optimalConstXi Ω Gc cv ζ α v =
      Real.sqrt
        (((Gc / cv) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            (1 - TauCeti.W1p.value v x + ζ) ∂volume) /
          ((Gc / cv) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) +
            ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), α ∂volume)) := by rfl

/-- Pointwise algebraic variation $E_\xi$ of `adaptiveEnergyFieldXi`. -/
def varXiPointwise (Gc cv ζ α gradNormSq vVal ξVal : ℝ) : ℝ :=
  (Gc / cv) * (-(1 - vVal + ζ) / ξVal ^ 2 + gradNormSq) + α

/-- Definitional unfolding of `varXiPointwise`. -/
theorem varXiPointwise_def (Gc cv ζ α gradNormSq vVal ξVal : ℝ) :
    varXiPointwise Gc cv ζ α gradNormSq vVal ξVal =
      (Gc / cv) * (-(1 - vVal + ζ) / ξVal ^ 2 + gradNormSq) + α := by rfl

/-- Pointwise closed-form optimal length-scale formula. -/
def optimalFieldXiPointwise (Gc cv ζ α gradNormSq vVal : ℝ) : ℝ :=
  Real.sqrt (((Gc / cv) * (1 - vVal + ζ)) / ((Gc / cv) * gradNormSq + α))

/-- Definitional unfolding of `optimalFieldXiPointwise`. -/
theorem optimalFieldXiPointwise_def (Gc cv ζ α gradNormSq vVal : ℝ) :
    optimalFieldXiPointwise Gc cv ζ α gradNormSq vVal =
      Real.sqrt (((Gc / cv) * (1 - vVal + ζ)) / ((Gc / cv) * gradNormSq + α)) := by rfl

/-- Spatially varying closed-form optimal length-scale field $\xi^*(x)$ on $\Omega$. -/
def optimalFieldXi (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (v : TauCeti.W1p volume Ω 2)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  optimalFieldXiPointwise Gc cv ζ (α x) (‖TauCeti.W1p.gradient v x‖ ^ 2)
    (TauCeti.W1p.value v x)

/-- Definitional unfolding of `optimalFieldXi`. -/
theorem optimalFieldXi_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (v : TauCeti.W1p volume Ω 2) :
    optimalFieldXi Ω Gc cv ζ α v =
      fun x ↦ optimalFieldXiPointwise Gc cv ζ (α x) (‖TauCeti.W1p.gradient v x‖ ^ 2)
        (TauCeti.W1p.value v x) := by rfl

/-- Pointwise evaluation of `optimalFieldXi`. -/
@[simp, grind =]
theorem optimalFieldXi_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Gc cv ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (v : TauCeti.W1p volume Ω 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    optimalFieldXi Ω Gc cv ζ α v x =
      optimalFieldXiPointwise Gc cv ζ (α x) (‖TauCeti.W1p.gradient v x‖ ^ 2)
        (TauCeti.W1p.value v x) := by rfl

/-! ### Exact Gateaux Derivatives of `adaptiveEnergyFieldXi` and `adaptiveEnergyConstXi` -/

private theorem hasDerivAt_quad_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b + t ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * b) (1 * b) 0 := (hasDerivAt_id (0 : ℝ)).mul_const b
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  convert ((hasDerivAt_const (0 : ℝ) a).add h1).add h2 using 1
  ring

private theorem hasDerivAt_integral_quad {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → α → ℝ} {f₀ f₁ f₂ : α → ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (hF : ∀ t, ∀ᵐ x ∂μ, F t x = f₀ x + t * f₁ x + t ^ 2 * f₂ x) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, F t x ∂μ) (∫ x, f₁ x ∂μ) 0 := by
  have hq : ∀ t : ℝ, (∫ x, F t x ∂μ) =
      (∫ x, f₀ x ∂μ) + t * (∫ x, f₁ x ∂μ) + t ^ 2 * (∫ x, f₂ x ∂μ) := by
    intro t
    have h12 : Integrable (fun x ↦ t * f₁ x + t ^ 2 * f₂ x) μ :=
      (h₁.const_mul t).add (h₂.const_mul (t ^ 2))
    rw [integral_congr_ae (hF t),
      show (fun x ↦ f₀ x + t * f₁ x + t ^ 2 * f₂ x) =
        fun x ↦ f₀ x + (t * f₁ x + t ^ 2 * f₂ x) by ext x; ring,
      integral_add h₀ h12, integral_add (h₁.const_mul t) (h₂.const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul]
    ring
  simp_rw [hq]
  exact hasDerivAt_quad_zero _ _ _

private theorem w1p_gradient_add_smul_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u φ : TauCeti.W1p volume Ω 2) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient (u + t • φ) x =
        TauCeti.W1p.gradient u x + t • TauCeti.W1p.gradient φ x := by
  have hlin : TauCeti.W1p.gradient (u + t • φ) =
      TauCeti.W1p.gradient u + t • TauCeti.W1p.gradient φ := by
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  rw [hlin]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (t • TauCeti.W1p.gradient φ),
    Lp.coeFn_smul t (TauCeti.W1p.gradient φ)] with x hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]

private theorem integrable_mul_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a g : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) (hg : Integrable g μ)
    {C : ℝ} (ha_bdd : ∀ᵐ x ∂μ, |a x| ≤ C) :
    Integrable (fun x ↦ a x * g x) μ := by
  refine (hg.norm.const_mul C).mono' (ha_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ha_bdd] with x hx
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg (g x))

private theorem integrable_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {C : ℝ} (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_meas (hf_bdd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private theorem degradationWeight_ae_abs_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (η : ℝ) {v : TauCeti.W1p volume Ω 2} {Bv : ℝ} (hBv0 : 0 ≤ Bv)
    (hv_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ Bv) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |degradationWeight η (TauCeti.W1p.value v x)| ≤ |1 - η| * Bv ^ 2 + |η| := by
  filter_upwards [hv_le] with x hx
  rw [degradationWeight_def]
  have hsq : (TauCeti.W1p.value v x) ^ 2 ≤ Bv ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hBv0])
  have hmul : |(1 - η) * (TauCeti.W1p.value v x) ^ 2| ≤ |1 - η| * Bv ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value v x))]
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add hmul le_rfl)

private theorem admissible_xi_bounds {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin) {ξ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hξ : ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax) :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |ξ x| ≤ ξMax) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |(ξ x)⁻¹| ≤ ξMin⁻¹) :=
  ⟨hξ.2.mono fun _ h ↦ by rw [abs_of_pos (hξMin.trans_le h.1)]; exact h.2,
    hξ.2.mono fun _ h ↦ by
      rw [abs_of_pos (inv_pos.mpr (hξMin.trans_le h.1))]; exact inv_anti₀ hξMin h.1⟩

private theorem integrable_num_div_xi {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (ζ : ℝ) {ξMin ξMax Bv : ℝ} (hξMin : 0 < ξMin) (hBv0 : 0 ≤ Bv)
    {v : TauCeti.W1p volume Ω 2}
    (hv_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ Bv)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax) :
    Integrable (fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / ξ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hv_meas := Lp.aestronglyMeasurable (TauCeti.W1p.value v)
  refine integrable_of_ae_abs_le
    (((aestronglyMeasurable_const.sub hv_meas).add aestronglyMeasurable_const).mul hξ.1.inv₀)
    (C := (1 + Bv + |ζ|) * ξMin⁻¹) ?_
  filter_upwards [hv_le, (admissible_xi_bounds hξMin hξ).2] with x hxv hxi
  rw [div_eq_mul_inv, abs_mul]
  have h1 : |1 - TauCeti.W1p.value v x + ζ| ≤ 1 + Bv + |ζ| :=
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by rw [abs_one]; linarith)) le_rfl)
  exact mul_le_mul h1 hxi (abs_nonneg _) (by positivity)

/-- **First Gateaux derivative of `adaptiveEnergyFieldXi` with respect to displacement $u$.** -/
theorem hasDerivAt_adaptiveEnergyFieldXi_u
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (μ Gc cv η ζ : ℝ)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (u v φ : TauCeti.W1p volume Ω 2)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ M)
    (ξ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α (u + t • φ) v ξ)
      (varU Ω μ η u v φ) 0 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨M, hM⟩ := hv_bdd
  have hw_bdd := degradationWeight_ae_abs_le η (le_max_right M 0)
    (hM.mono fun _ h ↦ h.trans (le_max_left M 0))
  have hw_meas : AEStronglyMeasurable
      (fun x ↦ degradationWeight η (TauCeti.W1p.value v x)) μΩ :=
    (continuous_degradationWeight η).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value v))
  have hint_sq (w : TauCeti.W1p volume Ω 2) :=
    integrable_mul_of_ae_abs_le hw_meas
      ((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq) hw_bdd
  have hint_uφ := integrable_mul_of_ae_abs_le hw_meas
    (L2.integrable_inner (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient φ)) hw_bdd
  have hdE := hasDerivAt_integral_quad (hint_sq u) (hint_uφ.const_mul 2) (hint_sq φ)
    (F := fun t x ↦ degradationWeight η (TauCeti.W1p.value v x) *
      ‖TauCeti.W1p.gradient (u + t • φ) x‖ ^ 2) fun t ↦ by
      filter_upwards [w1p_gradient_add_smul_ae u φ t] with x hx
      rw [hx, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  let S := (Gc / cv) * (∫ x in (Ω : Set _), ((1 - TauCeti.W1p.value v x + ζ) / ξ x +
      ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) + ∫ x in (Ω : Set _), α x * ξ x ∂volume
  have hfun : (fun t : ℝ ↦ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α (u + t • φ) v ξ) =
      fun t ↦ (μ / 2) * (∫ x, degradationWeight η (TauCeti.W1p.value v x) *
        ‖TauCeti.W1p.gradient (u + t • φ) x‖ ^ 2 ∂μΩ) + S := by
    ext t; rw [adaptiveEnergyFieldXi_def, add_assoc]
  rw [hfun]
  convert (hdE.const_mul (μ / 2)).add (hasDerivAt_const (0 : ℝ) S) using 1
  rw [integral_const_mul, varU_def]; ring

/-- **First Gateaux derivative of `adaptiveEnergyConstXi` with respect to displacement $u$.** -/
theorem hasDerivAt_adaptiveEnergyConstXi_u (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (μ Gc cv η ζ α : ℝ) (u v φ : TauCeti.W1p volume Ω 2)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ M)
    (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ adaptiveEnergyConstXi Ω μ Gc cv η ζ α (u + t • φ) v ξ)
      (varU Ω μ η u v φ) 0 := by
  simpa only [adaptiveEnergyFieldXi_const] using
    hasDerivAt_adaptiveEnergyFieldXi_u Ω μ Gc cv η ζ (fun _ ↦ α) u v φ hv_bdd (fun _ ↦ ξ)

/-- **First Gateaux derivative of `adaptiveEnergyFieldXi` with respect to phase field $v$.** -/
theorem hasDerivAt_adaptiveEnergyFieldXi_v (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ Gc cv η ζ : ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ) {ξMin ξMax : ℝ} (hξMin : 0 < ξMin)
    (u v φ : TauCeti.W1p volume Ω 2)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ M)
    (hφ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value φ x| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax) :
    HasDerivAt (fun t : ℝ ↦ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u (v + t • φ) ξ)
      (varVFieldXi Ω μ Gc cv η ξ u v φ) 0 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨Mv, hMv⟩ := hv_bdd; obtain ⟨Mφ, hMφ⟩ := hφ_bdd
  let Bv := max Mv 0; let Bφ := max Mφ 0
  have hBv0 : 0 ≤ Bv := le_max_right Mv 0; have hBφ0 : 0 ≤ Bφ := le_max_right Mφ 0
  have hv_le : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value v x| ≤ Bv :=
    hMv.mono fun _ h ↦ h.trans (le_max_left Mv 0)
  have hφ_le : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value φ x| ≤ Bφ :=
    hMφ.mono fun _ h ↦ h.trans (le_max_left Mφ 0)
  obtain ⟨hξ_abs, hξ_inv_abs⟩ := admissible_xi_bounds hξMin hξ
  have hgu_int := (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have hv_meas := Lp.aestronglyMeasurable (TauCeti.W1p.value v)
  have hφ_meas := Lp.aestronglyMeasurable (TauCeti.W1p.value φ)
  have hint_E0 := integrable_mul_of_ae_abs_le
    ((continuous_degradationWeight η).comp_aestronglyMeasurable hv_meas)
    hgu_int (degradationWeight_ae_abs_le η hBv0 hv_le)
  have hint_E1 : Integrable (fun x ↦ 2 * (1 - η) * TauCeti.W1p.value v x *
      TauCeti.W1p.value φ x * ‖TauCeti.W1p.gradient u x‖ ^ 2) μΩ := by
    refine integrable_mul_of_ae_abs_le ((aestronglyMeasurable_const.mul hv_meas).mul hφ_meas)
      hgu_int (C := 2 * |1 - η| * Bv * Bφ) ?_
    filter_upwards [hv_le, hφ_le] with x hxv hxφ
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [mul_le_mul hxv hxφ (abs_nonneg _) hBv0, abs_nonneg (1 - η)]
  have hint_E2 : Integrable (fun x ↦ (1 - η) * (TauCeti.W1p.value φ x) ^ 2 *
      ‖TauCeti.W1p.gradient u x‖ ^ 2) μΩ := by
    refine integrable_mul_of_ae_abs_le (aestronglyMeasurable_const.mul (hφ_meas.pow 2))
      hgu_int (C := |1 - η| * Bφ ^ 2) ?_
    filter_upwards [hφ_le] with x hxφ
    rw [abs_mul, abs_of_nonneg (sq_nonneg (TauCeti.W1p.value φ x))]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hBφ0])) (abs_nonneg _)
  have hint_S0 : Integrable (fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / ξ x +
      ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2) μΩ :=
    (integrable_num_div_xi ζ hξMin hBv0 hv_le hξ).add
      (integrable_mul_of_ae_abs_le hξ.1
        ((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq) hξ_abs)
  have hint_φ_div_ξ : Integrable (fun x ↦ TauCeti.W1p.value φ x / ξ x) μΩ := by
    refine integrable_of_ae_abs_le (hφ_meas.mul hξ.1.inv₀) (C := Bφ * ξMin⁻¹) ?_
    filter_upwards [hφ_le, hξ_inv_abs] with x hxφ hxi
    rw [div_eq_mul_inv, abs_mul]; exact mul_le_mul hxφ hxi (abs_nonneg _) hBφ0
  have hint_ξ_inner := integrable_mul_of_ae_abs_le hξ.1
    (L2.integrable_inner (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient φ)) hξ_abs
  have hint_S1 : Integrable (fun x ↦
      2 * (ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) -
        TauCeti.W1p.value φ x / ξ x) μΩ := (hint_ξ_inner.const_mul 2).sub hint_φ_div_ξ
  have hint_S2 := integrable_mul_of_ae_abs_le hξ.1
    ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq) hξ_abs
  have hval_ae (t : ℝ) : ∀ᵐ x ∂μΩ, TauCeti.W1p.value (v + t • φ) x =
      TauCeti.W1p.value v x + t * TauCeti.W1p.value φ x := by
    filter_upwards [TauCeti.W1p.value_add_ae v (t • φ),
      TauCeti.W1p.value_smul_ae t φ] with x hadd hsm
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  have hdE := hasDerivAt_integral_quad hint_E0 hint_E1 hint_E2
    (F := fun t x ↦ degradationWeight η (TauCeti.W1p.value (v + t • φ) x) *
      ‖TauCeti.W1p.gradient u x‖ ^ 2) fun t ↦ by
      filter_upwards [hval_ae t] with x hx
      rw [hx, degradationWeight_def, degradationWeight_def]; ring
  have hdS := hasDerivAt_integral_quad hint_S0 hint_S1 hint_S2
    (F := fun t x ↦ (1 - TauCeti.W1p.value (v + t • φ) x + ζ) / ξ x +
      ξ x * ‖TauCeti.W1p.gradient (v + t • φ) x‖ ^ 2) fun t ↦ by
      filter_upwards [hval_ae t, w1p_gradient_add_smul_ae v φ t] with x hxv hxg
      rw [hxv, hxg, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
  let P := ∫ x in (Ω : Set _), α x * ξ x ∂volume
  have hfun : (fun t : ℝ ↦ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u (v + t • φ) ξ) =
      fun t ↦ (μ / 2) * (∫ x, degradationWeight η (TauCeti.W1p.value (v + t • φ) x) *
          ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂μΩ) +
        (Gc / cv) * (∫ x, ((1 - TauCeti.W1p.value (v + t • φ) x + ζ) / ξ x +
          ξ x * ‖TauCeti.W1p.gradient (v + t • φ) x‖ ^ 2) ∂μΩ) + P := by
    ext t; rw [adaptiveEnergyFieldXi_def]
  rw [hfun]
  have hE₁_eq : (μ / 2) * (∫ x, 2 * (1 - η) * TauCeti.W1p.value v x * TauCeti.W1p.value φ x *
      ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂μΩ) = ∫ x, μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
      TauCeti.W1p.value v x * TauCeti.W1p.value φ x ∂μΩ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  convert ((hdE.const_mul (μ / 2)).add (hdS.const_mul (Gc / cv))).add
    (hasDerivAt_const (0 : ℝ) P) using 1
  rw [integral_sub (hint_ξ_inner.const_mul 2) hint_φ_div_ξ, integral_const_mul, varVFieldXi_def,
    ← hE₁_eq]
  ring

/-- **First Gateaux derivative of `adaptiveEnergyConstXi` with respect to phase field $v$.** -/
theorem hasDerivAt_adaptiveEnergyConstXi_v
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ Gc cv η ζ α : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (u v φ : TauCeti.W1p volume Ω 2)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ M)
    (hφ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value φ x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ adaptiveEnergyConstXi Ω μ Gc cv η ζ α u (v + t • φ) ξ)
      (varVConstXi Ω μ Gc cv η ξ u v φ) 0 := by
  simpa only [adaptiveEnergyFieldXi_const, varVFieldXi_const] using
    hasDerivAt_adaptiveEnergyFieldXi_v Ω μ Gc cv η ζ (fun _ ↦ α) hξ u v φ hv_bdd hφ_bdd
      (const_mem_admissibleLengthScaleSet Ω le_rfl le_rfl)

/-- **First Gateaux derivative of `adaptiveEnergyFieldXi` with respect to $\xi(x)$.** -/
theorem hasDerivAt_adaptiveEnergyFieldXi_xi
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ Gc cv η ζ : ℝ) {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα_int : Integrable α (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {ξMin ξMax : ℝ} (hξMin : 0 < ξMin) (u v : TauCeti.W1p volume Ω 2)
    (hv_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |TauCeti.W1p.value v x| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hψ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), |ψ x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v (fun x ↦ ξ x + t * ψ x))
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        varXiPointwise Gc cv ζ (α x) (‖TauCeti.W1p.gradient v x‖ ^ 2)
          (TauCeti.W1p.value v x) (ξ x) * ψ x ∂volume) 0 := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨Mv, hMv⟩ := hv_bdd; obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  let Bv := max Mv 0; let Bψ := max Mψ 0 + 1
  have hBψ_pos : 0 < Bψ := by positivity
  have hv_le : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value v x| ≤ Bv :=
    hMv.mono fun _ h ↦ h.trans (le_max_left Mv 0)
  have hψ_le : ∀ᵐ x ∂μΩ, |ψ x| ≤ Bψ :=
    hMψ.mono fun _ h ↦ h.trans ((le_max_left Mψ 0).trans (by linarith))
  let δ : ℝ := ξMin / (2 * Bψ)
  have hδ_pos : 0 < δ := div_pos hξMin (by positivity)
  have hξ_pert_lower : ∀ᵐ x ∂μΩ, ∀ t ∈ ball (0 : ℝ) δ, ξMin / 2 ≤ ξ x + t * ψ x := by
    filter_upwards [hξ.2, hψ_le] with x hx hψx t ht
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hmul : |t * ψ x| ≤ ξMin / 2 := by
      rw [abs_mul]
      calc |t| * |ψ x| ≤ δ * Bψ := mul_le_mul ht.le hψx (abs_nonneg _) hδ_pos.le
        _ = ξMin / 2 := by dsimp only [δ]; field_simp [hBψ_pos.ne']
    linarith [neg_abs_le (t * ψ x), hx.1]
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    (1 - TauCeti.W1p.value v x + ζ) / (ξ x + t * ψ x) +
      (ξ x + t * ψ x) * ‖TauCeti.W1p.gradient v x‖ ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    (-(1 - TauCeti.W1p.value v x + ζ) / (ξ x + t * ψ x) ^ 2 +
      ‖TauCeti.W1p.gradient v x‖ ^ 2) * ψ x
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ((1 + Bv + |ζ|) * (2 / ξMin) ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2) * Bψ
  have hv_meas := Lp.aestronglyMeasurable (TauCeti.W1p.value v)
  have hgv_meas := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).norm.pow 2
  have hnum_meas : AEStronglyMeasurable (fun x ↦ 1 - TauCeti.W1p.value v x + ζ) μΩ :=
    (aestronglyMeasurable_const.sub hv_meas).add aestronglyMeasurable_const
  have hnum_le : ∀ᵐ x ∂μΩ, |1 - TauCeti.W1p.value v x + ζ| ≤ 1 + Bv + |ζ| :=
    hv_le.mono fun _ _ ↦ (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (by rw [abs_one]; linarith)) le_rfl)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μΩ := by
    refine Eventually.of_forall fun t ↦ ?_
    have hden : AEStronglyMeasurable (fun x ↦ ξ x + t * ψ x) μΩ :=
      hξ.1.add (hψ_meas.const_mul t)
    have hFeq : F t = fun x ↦ (1 - TauCeti.W1p.value v x + ζ) * (ξ x + t * ψ x)⁻¹ +
        (ξ x + t * ψ x) * ‖TauCeti.W1p.gradient v x‖ ^ 2 := by ext x; simp [F, div_eq_mul_inv]
    rw [hFeq]; exact (hnum_meas.mul hden.inv₀).add (hden.mul hgv_meas)
  have hξ_abs := (admissible_xi_bounds hξMin hξ).1
  have hF0_int : Integrable (F 0) μΩ := by
    have hF0_eq : F 0 = fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / ξ x +
        ξ x * ‖TauCeti.W1p.gradient v x‖ ^ 2 := by ext x; simp [F]
    rw [hF0_eq]
    exact (integrable_num_div_xi ζ hξMin (le_max_right Mv 0) hv_le hξ).add
      (integrable_mul_of_ae_abs_le hξ.1
        ((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq) hξ_abs)
  have hF'0_meas : AEStronglyMeasurable (F' 0) μΩ := by
    have hF'0_eq : F' 0 = fun x ↦ (-(1 - TauCeti.W1p.value v x + ζ) * ((ξ x) ^ 2)⁻¹ +
        ‖TauCeti.W1p.gradient v x‖ ^ 2) * ψ x := by ext x; simp [F', div_eq_mul_inv]
    rw [hF'0_eq]; exact ((hnum_meas.neg.mul (hξ.1.pow 2).inv₀).add hgv_meas).mul hψ_meas
  have hbound_int : Integrable bound μΩ :=
    ((integrable_const ((1 + Bv + |ζ|) * (2 / ξMin) ^ 2)).add
      ((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq)).mul_const Bψ
  have hF'_bound : ∀ᵐ x ∂μΩ, ∀ t ∈ ball (0 : ℝ) δ, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hnum_le, hψ_le, hξ_pert_lower] with x hxn hxψ hxt t ht
    dsimp only [F', bound]; rw [Real.norm_eq_abs, abs_mul]
    have hden_ge := hxt t ht
    have hden_pos : 0 < ξ x + t * ψ x := (half_pos hξMin).trans_le hden_ge
    have hinv_sq : ((ξ x + t * ψ x) ^ 2)⁻¹ ≤ (2 / ξMin) ^ 2 := by
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le)
        (inv_anti₀ (half_pos hξMin) hden_ge) 2
      rwa [inv_pow, inv_div] at h2
    have hsum : |-(1 - TauCeti.W1p.value v x + ζ) / (ξ x + t * ψ x) ^ 2 +
        ‖TauCeti.W1p.gradient v x‖ ^ 2| ≤
        (1 + Bv + |ζ|) * (2 / ξMin) ^ 2 + ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg (sq_nonneg _)]))
      rw [neg_div, abs_neg, div_eq_mul_inv, abs_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hden_pos 2))]
      exact mul_le_mul hxn hinv_sq (by positivity) (by positivity)
    exact mul_le_mul hsum hxψ (abs_nonneg _) (by positivity)
  have hF_diff : ∀ᵐ x ∂μΩ, ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [hξ_pert_lower] with x hxt t ht
    have hden_pos : 0 < ξ x + t * ψ x := (half_pos hξMin).trans_le (hxt t ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ ξ x + s * ψ x) (ψ x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * ψ x) (1 * ψ x) t :=
        (hasDerivAt_id t).mul_const (ψ x)
      convert (hasDerivAt_const t (ξ x)).add h1 using 1; ring
    have hquot : HasDerivAt (fun s : ℝ ↦ (1 - TauCeti.W1p.value v x + ζ) / (ξ x + s * ψ x))
        (-(1 - TauCeti.W1p.value v x + ζ) * ψ x / (ξ x + t * ψ x) ^ 2) t := by
      convert (hlin.inv hden_pos.ne').const_mul (1 - TauCeti.W1p.value v x + ζ) using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    convert hquot.add (hlin.mul_const (‖TauCeti.W1p.gradient v x‖ ^ 2)) using 1
    dsimp only [F']; ring
  obtain ⟨hF'0_int, hint_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF0_int hF'0_meas hF'_bound hbound_int hF_diff
  have hαξ_int : Integrable (fun x ↦ α x * ξ x) μΩ := by
    rw [show (fun x ↦ α x * ξ x) = fun x ↦ ξ x * α x by ext x; ring]
    exact integrable_mul_of_ae_abs_le hξ.1 hα_int hξ_abs
  have hαψ_int : Integrable (fun x ↦ α x * ψ x) μΩ := by
    rw [show (fun x ↦ α x * ψ x) = fun x ↦ ψ x * α x by ext x; ring]
    exact integrable_mul_of_ae_abs_le hψ_meas hα_int hψ_le
  have hpen_eq : ∀ t : ℝ, (∫ x in (Ω : Set _), α x * (ξ x + t * ψ x) ∂volume) =
      (∫ x, α x * ξ x ∂μΩ) + t * ∫ x, α x * ψ x ∂μΩ := fun t ↦ by
    rw [show (fun x ↦ α x * (ξ x + t * ψ x)) = fun x ↦ α x * ξ x + t * (α x * ψ x) by ext x; ring,
      integral_add hαξ_int (hαψ_int.const_mul t), integral_const_mul]
  let E_elast := (μ / 2) * ∫ x in (Ω : Set _),
    degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume
  have hfun_eq : (fun t : ℝ ↦
      adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v (fun x ↦ ξ x + t * ψ x)) =
      fun t : ℝ ↦ E_elast + (Gc / cv) * (∫ x, F t x ∂μΩ) +
        ((∫ x, α x * ξ x ∂μΩ) + t * ∫ x, α x * ψ x ∂μΩ) := by
    ext t; rw [adaptiveEnergyFieldXi_def, hpen_eq t]
  rw [hfun_eq]
  have hd_pen : HasDerivAt (fun t : ℝ ↦ (∫ x, α x * ξ x ∂μΩ) + t * ∫ x, α x * ψ x ∂μΩ)
      (0 + 1 * ∫ x, α x * ψ x ∂μΩ) 0 :=
    (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
  convert ((hasDerivAt_const (0 : ℝ) E_elast).add (hint_deriv.const_mul (Gc / cv))).add
    hd_pen using 1
  rw [zero_add, zero_add, one_mul, ← integral_const_mul,
    ← integral_add (hF'0_int.const_mul (Gc / cv)) hαψ_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [F']; rw [varXiPointwise_def, zero_mul, add_zero]; ring

private theorem constXi_integrable_num {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (ζ : ℝ) (v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ 1 - TauCeti.W1p.value v x + ζ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((integrable_const (1 : ℝ)).sub
    ((Lp.memLp (TauCeti.W1p.value v)).integrable (by norm_num))).add (integrable_const ζ)

private theorem constXi_split (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ Gc cv η ζ α ξ : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    let SΩ : Set (EuclideanSpace ℝ (Fin 2)) := Ω
    let C := (Gc / cv) * ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume
    let D := (Gc / cv) * (∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) +
      ∫ _ in SΩ, α ∂volume
    adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ =
      (μ / 2) * (∫ x in SΩ, degradationWeight η (TauCeti.W1p.value v x) *
          ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume) + (C / ξ + D * ξ) ∧
      varXiConst Ω Gc cv ζ α v ξ = D - C / ξ ^ 2 := by
  intro SΩ C D
  let μΩ := volume.restrict SΩ
  have hv_int := constXi_integrable_num ζ v
  have hgv_int := (Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq
  refine ⟨?_, ?_⟩
  · rw [adaptiveEnergyConstXi_def]
    have h1 : (∫ x in SΩ, ((1 - TauCeti.W1p.value v x + ζ) / ξ +
        ξ * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) =
        (∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume) / ξ +
          ξ * ∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume := by
      rw [integral_add (hv_int.div_const ξ) (hgv_int.const_mul ξ), integral_div,
        integral_const_mul]
    have h2 : (∫ _ in SΩ, α * ξ ∂volume) = ξ * ∫ _ in SΩ, α ∂volume := by
      rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ α * ξ) = fun _ ↦ ξ * α by ext _; ring,
        integral_const_mul]
    rw [h1, h2]; dsimp only [C, D]; ring
  · rw [varXiConst_def]
    have hsub : (fun x ↦ -(1 - TauCeti.W1p.value v x + ζ) / ξ ^ 2 +
        ‖TauCeti.W1p.gradient v x‖ ^ 2) = fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2 -
          (1 - TauCeti.W1p.value v x + ζ) / ξ ^ 2 := by ext x; ring
    have h_int : (∫ x in SΩ, (-(1 - TauCeti.W1p.value v x + ζ) / ξ ^ 2 +
        ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) =
        (∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) -
          (∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume) / ξ ^ 2 := by
      change (∫ x, _ ∂μΩ) = _
      rw [hsub, integral_sub hgv_int (hv_int.div_const (ξ ^ 2)), integral_div]
    rw [h_int]; dsimp only [C, D]; ring

/-- **First derivative of `adaptiveEnergyConstXi` with respect to constant $\xi > 0$.** -/
theorem hasDerivAt_adaptiveEnergyConstXi_xi (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ Gc cv η ζ α : ℝ) (u v : TauCeti.W1p volume Ω 2) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun ξ' : ℝ ↦ adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ')
      (varXiConst Ω Gc cv ζ α v ξ) ξ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin 2)) := Ω
  let E₀ := (μ / 2) * ∫ x in SΩ,
    degradationWeight η (TauCeti.W1p.value v x) * ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume
  let C := (Gc / cv) * ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume
  let D := (Gc / cv) * (∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) + ∫ _ in SΩ, α ∂volume
  simp_rw [fun ξ' ↦ (constXi_split Ω μ Gc cv η ζ α ξ' u v).1]
  have hd_inv : HasDerivAt (fun ξ' : ℝ ↦ C / ξ') (-(C / ξ ^ 2)) ξ := by
    simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hξ.ne').const_mul C
  have hd_lin : HasDerivAt (fun ξ' : ℝ ↦ D * ξ') (D * 1) ξ := (hasDerivAt_id ξ).const_mul D
  convert (hasDerivAt_const ξ E₀).add (hd_inv.add hd_lin) using 1
  rw [(constXi_split Ω μ Gc cv η ζ α ξ u v).2]; ring

/-! ### Stationarity, Global Minimization, and Two-Sided Adaptive Length-Scale Bounds -/

private theorem volume_real_open_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Measure.real_def]
  have hlt : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
    rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ univ
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ).ne' hlt.ne

private theorem constXi_CD_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Gc cv ζ α : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1) :
    let SΩ : Set (EuclideanSpace ℝ (Fin 2)) := Ω
    0 < (Gc / cv) * ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume ∧
      0 < (Gc / cv) * (∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume) +
        ∫ _ in SΩ, α ∂volume := by
  intro SΩ
  have hvol := volume_real_open_pos hΩ
  have hge : (∫ _ in SΩ, ζ ∂volume) ≤ ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume :=
    integral_mono_ae (integrable_const ζ) (constXi_integrable_num ζ v)
      (hv.mono fun _ _ ↦ by linarith)
  rw [setIntegral_const, smul_eq_mul] at hge
  have hB : 0 ≤ ∫ x in SΩ, ‖TauCeti.W1p.gradient v x‖ ^ 2 ∂volume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hCα : 0 < ∫ _ in SΩ, α ∂volume := by rw [setIntegral_const, smul_eq_mul]; positivity
  exact ⟨mul_pos (div_pos hGc hcv) ((mul_pos hvol hζ).trans_le hge),
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcv.le) hB) hCα⟩

/-- **Pointwise stationarity characterization $E_\xi = 0$ for `varXiPointwise`.** -/
theorem varXiPointwise_eq_zero_iff {Gc cv ζ α gradNormSq vVal ξVal : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hnum : 0 ≤ 1 - vVal + ζ)
    (hden : 0 < (Gc / cv) * gradNormSq + α) (hξ : 0 < ξVal) :
    varXiPointwise Gc cv ζ α gradNormSq vVal ξVal = 0 ↔
      ξVal = optimalFieldXiPointwise Gc cv ζ α gradNormSq vVal := by
  let C := (Gc / cv) * (1 - vVal + ζ); let D := (Gc / cv) * gradNormSq + α
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hGc.le hcv.le) hnum
  have hrew : varXiPointwise Gc cv ζ α gradNormSq vVal ξVal = D - C / ξVal ^ 2 := by
    rw [varXiPointwise_def]; ring
  rw [hrew, optimalFieldXiPointwise_def, sub_eq_zero, eq_comm, div_eq_iff (pow_pos hξ 2).ne',
    show D * ξVal ^ 2 = ξVal ^ 2 * D by ring, ← div_eq_iff hden.ne',
    ← Real.sqrt_eq_iff_eq_sq (div_nonneg hC hden.le) hξ.le, eq_comm]

/-- **Scalar AM–GM optimality and exact quadratic gap for $C / \xi + D \xi$.** -/
theorem scalar_threeField_xi_optimality {C D ξ : ℝ} (hC : 0 < C) (hD : 0 < D) (hξ : 0 < ξ) :
    let ξStar := Real.sqrt (C / D)
    C / ξ + D * ξ - (C / ξStar + D * ξStar) = (D / ξ) * (ξ - ξStar) ^ 2 ∧
      C / ξStar + D * ξStar = 2 * Real.sqrt (C * D) ∧
      (C / ξStar + D * ξStar ≤ C / ξ + D * ξ) ∧
      (C / ξ + D * ξ = C / ξStar + D * ξStar ↔ ξ = ξStar) := by
  intro ξStar
  have hξStar : 0 < ξStar := Real.sqrt_pos.mpr (div_pos hC hD)
  have hC_eq : C = D * ξStar ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hC.le hD.le), mul_div_cancel₀ _ hD.ne']
  have hgap : C / ξ + D * ξ - (C / ξStar + D * ξStar) = (D / ξ) * (ξ - ξStar) ^ 2 := by
    rw [hC_eq]; field_simp [hξ.ne', hξStar.ne']; ring
  have hmin : C / ξStar + D * ξStar = 2 * Real.sqrt (C * D) := by
    have hCD : Real.sqrt (C * D) = D * ξStar := by
      rw [hC_eq, show D * ξStar ^ 2 * D = (D * ξStar) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hD.le hξStar.le)]
    rw [hCD, hC_eq]; field_simp [hξStar.ne']; ring
  refine ⟨hgap, hmin,
    by linarith [hgap, mul_nonneg (div_nonneg hD.le hξ.le) (sq_nonneg (ξ - ξStar))],
    ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  rcases mul_eq_zero.mp (by linarith [hgap] : (D / ξ) * (ξ - ξStar) ^ 2 = 0) with h0 | h0
  · exact ((div_pos hD hξ).ne' h0).elim
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **Global constant-$\xi$ stationarity characterization $E_\xi = 0$ for `varXiConst`.** -/
theorem varXiConst_eq_zero_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Gc cv ζ α ξ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α) (hξ : 0 < ξ)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1) :
    varXiConst Ω Gc cv ζ α v ξ = 0 ↔ ξ = optimalConstXi Ω Gc cv ζ α v := by
  obtain ⟨hC, hD⟩ := constXi_CD_pos hΩ hGc hcv hζ hα hv
  rw [(constXi_split Ω 0 Gc cv 0 ζ α ξ 0 v).2, optimalConstXi_def, sub_eq_zero, eq_comm,
    div_eq_iff (pow_pos hξ 2).ne', mul_comm _ (ξ ^ 2), ← div_eq_iff hD.ne',
    ← Real.sqrt_eq_iff_eq_sq (div_nonneg hC.le hD.le) hξ.le, eq_comm]

/-- **Unique global minimization of `adaptiveEnergyConstXi` by `optimalConstXi`.** -/
theorem optimalConstXi_minimizes_adaptiveEnergyConstXi (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (μ η : ℝ) {Gc cv ζ α : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α)
    (u v : TauCeti.W1p volume Ω 2)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1) :
    let ξStar := optimalConstXi Ω Gc cv ζ α v
    0 < ξStar ∧
      HasDerivAt (fun ξ : ℝ ↦ adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ) 0 ξStar ∧
      (∀ ξ : ℝ, 0 < ξ → adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξStar ≤
        adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ) ∧
      (∀ ξ : ℝ, 0 < ξ → (adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ =
        adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξStar ↔ ξ = ξStar)) := by
  intro ξStar
  obtain ⟨hC, hD⟩ := constXi_CD_pos hΩ hGc hcv hζ hα hv
  have hξStar : 0 < ξStar := by
    dsimp only [ξStar]; rw [optimalConstXi_def]; exact Real.sqrt_pos.mpr (div_pos hC hD)
  have hderiv : HasDerivAt (fun ξ : ℝ ↦ adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v ξ) 0 ξStar := by
    have hd := hasDerivAt_adaptiveEnergyConstXi_xi Ω μ Gc cv η ζ α u v hξStar
    rwa [(varXiConst_eq_zero_iff hΩ hGc hcv hζ hα hξStar hv).mpr rfl] at hd
  refine ⟨hξStar, hderiv, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [(constXi_split Ω μ Gc cv η ζ α ξStar u v).1, (constXi_split Ω μ Gc cv η ζ α ξ u v).1]
    exact add_le_add le_rfl (scalar_threeField_xi_optimality hC hD hξ).2.2.1
  · rw [(constXi_split Ω μ Gc cv η ζ α ξ u v).1, (constXi_split Ω μ Gc cv η ζ α ξStar u v).1]
    exact ⟨fun h ↦ (scalar_threeField_xi_optimality hC hD hξ).2.2.2.mp (add_left_cancel h),
      fun h ↦ h ▸ rfl⟩

/-- **Pointwise a.e. upper bound on `optimalFieldXi`.** -/
theorem optimalFieldXi_upper_bound_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {Gc cv ζ αMin : ℝ} (hGc : 0 ≤ Gc) (hcv : 0 < cv) (hζ : 0 ≤ ζ) (hαMin : 0 < αMin)
    {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), αMin ≤ α x)
    {v : TauCeti.W1p volume Ω 2}
    (hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value v x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      optimalFieldXi Ω Gc cv ζ α v x ≤ Real.sqrt (((Gc / cv) * (1 + ζ)) / αMin) := by
  have hGcv : 0 ≤ Gc / cv := div_nonneg hGc hcv.le
  filter_upwards [hα, hv0] with x hxα hxv
  rw [optimalFieldXi_apply, optimalFieldXiPointwise_def]
  exact Real.sqrt_le_sqrt (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hGcv) hαMin
    (by linarith [mul_nonneg hGcv (sq_nonneg ‖TauCeti.W1p.gradient v x‖)]))

/-- **Pointwise a.e. positive lower bound on `optimalFieldXi`** when $\|\nabla v(x)\| \le M$. -/
theorem optimalFieldXi_lower_bound_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {Gc cv ζ αMax M : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hαMax : 0 < αMax)
    {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < α x ∧ α x ≤ αMax)
    {v : TauCeti.W1p volume Ω 2}
    (hv1 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value v x ≤ 1)
    (hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖TauCeti.W1p.gradient v x‖ ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 < Real.sqrt (((Gc / cv) * ζ) / ((Gc / cv) * M ^ 2 + αMax)) ∧
        Real.sqrt (((Gc / cv) * ζ) / ((Gc / cv) * M ^ 2 + αMax)) ≤
          optimalFieldXi Ω Gc cv ζ α v x := by
  have hGcv : 0 < Gc / cv := div_pos hGc hcv
  have hpos : 0 < Real.sqrt (((Gc / cv) * ζ) / ((Gc / cv) * M ^ 2 + αMax)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hGcv hζ) (by positivity))
  filter_upwards [hα, hv1, hgrad] with x hxα hxv hxg
  refine ⟨hpos, ?_⟩
  rw [optimalFieldXi_apply, optimalFieldXiPointwise_def]
  have hsq : ‖TauCeti.W1p.gradient v x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxg 2
  exact Real.sqrt_le_sqrt (div_le_div₀ (mul_nonneg hGcv.le (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hGcv.le)
    (add_pos_of_nonneg_of_pos (mul_nonneg hGcv.le (sq_nonneg _)) hxα.1)
    (add_le_add (mul_le_mul_of_nonneg_left hsq hGcv.le) hxα.2))

/-- **Two-sided positive bounds on `optimalConstXi`** in terms of `‖TauCeti.W1p.gradient v‖ ^ 2`
and `volume.real Ω`, requiring no $L^\infty$ gradient bound on $v$. -/
theorem optimalConstXi_bounds {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Gc cv ζ α : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α)
    {v : TauCeti.W1p volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1) :
    let VΩ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    let ξLow := Real.sqrt
      (((Gc / cv) * ζ * VΩ) / ((Gc / cv) * ‖TauCeti.W1p.gradient v‖ ^ 2 + α * VΩ))
    let ξHigh := Real.sqrt (((Gc / cv) * (1 + ζ)) / α)
    0 < ξLow ∧ ξLow ≤ optimalConstXi Ω Gc cv ζ α v ∧ optimalConstXi Ω Gc cv ζ α v ≤ ξHigh := by
  intro VΩ ξLow ξHigh
  let SΩ : Set (EuclideanSpace ℝ (Fin 2)) := Ω
  have hVΩ : 0 < VΩ := volume_real_open_pos hΩ
  have hGcv : 0 < Gc / cv := div_pos hGc hcv
  have hv_int := constXi_integrable_num ζ v
  have hA_low : ζ * VΩ ≤ ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume := by
    have h1 := integral_mono_ae (integrable_const ζ) hv_int (hv.mono fun _ _ ↦ by linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hA_high : (∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume) ≤ (1 + ζ) * VΩ := by
    have h1 := integral_mono_ae hv_int (integrable_const (1 + ζ)) (hv.mono fun _ _ ↦ by linarith)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hB_eq := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v
  have hCα_eq : (∫ _ in SΩ, α ∂volume) = α * VΩ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hden_pos : 0 < (Gc / cv) * ‖TauCeti.W1p.gradient v‖ ^ 2 + α * VΩ := by positivity
  refine ⟨Real.sqrt_pos.mpr (div_pos (by positivity) hden_pos), ?_, ?_⟩
  · rw [optimalConstXi_def, hB_eq, hCα_eq]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hden_pos.le)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA_low hGcv.le
  · rw [optimalConstXi_def, hB_eq, hCα_eq]
    have h1 : ((Gc / cv) * ∫ x in SΩ, (1 - TauCeti.W1p.value v x + ζ) ∂volume) /
        ((Gc / cv) * ‖TauCeti.W1p.gradient v‖ ^ 2 + α * VΩ) ≤
        ((Gc / cv) * ((1 + ζ) * VΩ)) / (α * VΩ) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hA_high hGcv.le) (by positivity)
        (by linarith [mul_nonneg hGcv.le (sq_nonneg ‖TauCeti.W1p.gradient v‖)])
    exact Real.sqrt_le_sqrt (h1.trans_eq (by field_simp [hVΩ.ne', hα.ne']))

/-- **Global minimization of `adaptiveEnergyFieldXi` by `optimalFieldXi` over all admissible
box-bounded length-scale fields.** -/
theorem optimalFieldXi_minimizes_adaptiveEnergyFieldXi
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (μ η : ℝ) {Gc cv ζ αMin αMax ξMin ξMax : ℝ}
    (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hαMin : 0 < αMin) (hξMin : 0 < ξMin)
    {α : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hα_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      αMin ≤ α x ∧ α x ≤ αMax)
    (u v : TauCeti.W1p volume Ω 2)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ admissibleLengthScaleSet Ω ξMin ξMax) :
    adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v (optimalFieldXi Ω Gc cv ζ α v) ≤
      adaptiveEnergyFieldXi Ω μ Gc cv η ζ α u v ξ := by
  let SΩ : Set (EuclideanSpace ℝ (Fin 2)) := Ω
  let μΩ := volume.restrict SΩ
  have hGcv : 0 < Gc / cv := div_pos hGc hcv
  let ξStar := optimalFieldXi Ω Gc cv ζ α v
  let C : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (Gc / cv) * (1 - TauCeti.W1p.value v x + ζ)
  let D : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (Gc / cv) * ‖TauCeti.W1p.gradient v x‖ ^ 2 + α x
  have hv_meas := Lp.aestronglyMeasurable (TauCeti.W1p.value v)
  have hgv_meas := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).norm.pow 2
  have hnum_meas : AEStronglyMeasurable (fun x ↦ 1 - TauCeti.W1p.value v x + ζ) μΩ :=
    (aestronglyMeasurable_const.sub hv_meas).add aestronglyMeasurable_const
  have hC_meas : AEStronglyMeasurable C μΩ := aestronglyMeasurable_const.mul hnum_meas
  have hD_meas : AEStronglyMeasurable D μΩ :=
    (aestronglyMeasurable_const.mul hgv_meas).add hα_meas
  have hξStar_meas : AEStronglyMeasurable ξStar μΩ := by
    have heq : ξStar = fun x ↦ Real.sqrt (C x * (D x)⁻¹) := by
      ext x; dsimp only [ξStar]; rw [optimalFieldXi_apply, optimalFieldXiPointwise_def,
        div_eq_mul_inv]
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable (hC_meas.mul hD_meas.inv₀)
  have hα_int : Integrable α μΩ := integrable_of_ae_abs_le hα_meas
    (hα_bdd.mono fun _ h ↦ by rw [abs_of_pos (hαMin.trans_le h.1)]; exact h.2)
  have hC_int : Integrable C μΩ := integrable_of_ae_abs_le hC_meas (C := (Gc / cv) * (1 + ζ))
    (hv.mono fun x hxv ↦ by
      dsimp only [C]; rw [abs_mul, abs_of_pos hGcv, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hGcv.le)
  have hD_int : Integrable D μΩ :=
    (((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq).const_mul (Gc / cv)).add hα_int
  have hξStar_pos : ∀ᵐ x ∂μΩ, 0 < ξStar x := by
    filter_upwards [hv, hα_bdd] with x hxv hxα
    dsimp only [ξStar]; rw [optimalFieldXi_apply, optimalFieldXiPointwise_def]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hGcv (by linarith))
      (add_pos_of_nonneg_of_pos (mul_nonneg hGcv.le (sq_nonneg _)) (hαMin.trans_le hxα.1)))
  have hξStar_abs : ∀ᵐ x ∂μΩ, |ξStar x| ≤ Real.sqrt (((Gc / cv) * (1 + ζ)) / αMin) := by
    filter_upwards [hξStar_pos, optimalFieldXi_upper_bound_ae hGc.le hcv hζ.le hαMin
      (hα_bdd.mono fun _ h ↦ h.1) (hv.mono fun _ h ↦ h.1)] with x hpos hup
    rw [abs_of_pos hpos]; exact hup
  have hStar_div_int : Integrable (fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / ξStar x) μΩ := by
    refine ((hC_int.add hD_int).const_mul (cv / Gc)).mono' (hnum_meas.mul hξStar_meas.inv₀) ?_
    filter_upwards [hv, hα_bdd, hξStar_pos] with x hxv hxα hs_pos
    have hCx : 0 < C x := mul_pos hGcv (by linarith)
    have hDx : 0 < D x :=
      add_pos_of_nonneg_of_pos (mul_nonneg hGcv.le (sq_nonneg _)) (hαMin.trans_le hxα.1)
    have hmin_eq := (scalar_threeField_xi_optimality hCx hDx hs_pos).2.1
    have hs_eq : ξStar x = Real.sqrt (C x / D x) := rfl
    rw [← hs_eq] at hmin_eq
    have h1 : Real.sqrt (C x * D x) ≤ (C x + D x) / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (C x - D x)]⟩
    have hle_CD : C x / ξStar x ≤ C x + D x := by
      linarith [mul_nonneg hDx.le hs_pos.le, hmin_eq, h1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hs_pos.le),
      show (1 - TauCeti.W1p.value v x + ζ) / ξStar x = (cv / Gc) * (C x / ξStar x) by
        dsimp only [C]; field_simp [hGc.ne', hcv.ne', hs_pos.ne']]
    exact mul_le_mul_of_nonneg_left hle_CD (div_nonneg hcv.le hGc.le)
  have hξ_div_int := integrable_num_div_xi ζ hξMin zero_le_one
    (hv.mono fun _ h ↦ abs_le.mpr ⟨by linarith, h.2⟩) hξ
  have hcombine (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw_meas : AEStronglyMeasurable w μΩ)
      {B : ℝ} (hw_abs : ∀ᵐ x ∂μΩ, |w x| ≤ B)
      (hw1 : Integrable (fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / w x) μΩ) :
      (Gc / cv) * (∫ x in SΩ, ((1 - TauCeti.W1p.value v x + ζ) / w x +
          w x * ‖TauCeti.W1p.gradient v x‖ ^ 2) ∂volume) + (∫ x in SΩ, α x * w x ∂volume) =
        ∫ x, (C x / w x + D x * w x) ∂μΩ ∧ Integrable (fun x ↦ C x / w x + D x * w x) μΩ := by
    have hw2 := integrable_mul_of_ae_abs_le hw_meas
      ((Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq) hw_abs
    have hw3 : Integrable (fun x ↦ α x * w x) μΩ := by
      rw [show (fun x ↦ α x * w x) = fun x ↦ w x * α x by ext x; ring]
      exact integrable_mul_of_ae_abs_le hw_meas hα_int hw_abs
    have hw12 : Integrable (fun x ↦ (1 - TauCeti.W1p.value v x + ζ) / w x +
        w x * ‖TauCeti.W1p.gradient v x‖ ^ 2) μΩ := hw1.add hw2
    have hpt : (fun x ↦ (Gc / cv) * ((1 - TauCeti.W1p.value v x + ζ) / w x +
        w x * ‖TauCeti.W1p.gradient v x‖ ^ 2) + α x * w x) =
        fun x ↦ C x / w x + D x * w x := by ext x; dsimp only [C, D]; ring
    refine ⟨?_, hpt ▸ (hw12.const_mul (Gc / cv)).add hw3⟩
    change (Gc / cv) * (∫ x, _ ∂μΩ) + (∫ x, α x * w x ∂μΩ) = _
    rw [← integral_const_mul, ← integral_add (hw12.const_mul (Gc / cv)) hw3, hpt]
  obtain ⟨hStar_eq, hStar_int⟩ := hcombine ξStar hξStar_meas hξStar_abs hStar_div_int
  obtain ⟨hξ_eq, hξ_int⟩ := hcombine ξ hξ.1 (admissible_xi_bounds hξMin hξ).1 hξ_div_int
  rw [adaptiveEnergyFieldXi_def, adaptiveEnergyFieldXi_def, add_assoc, add_assoc, hStar_eq, hξ_eq]
  refine add_le_add le_rfl (integral_mono_ae hStar_int hξ_int ?_)
  filter_upwards [hv, hα_bdd, hξ.2] with x hxv hxα hxx
  exact (scalar_threeField_xi_optimality (mul_pos hGcv (by linarith))
    (add_pos_of_nonneg_of_pos (mul_nonneg hGcv.le (sq_nonneg _)) (hαMin.trans_le hxα.1))
    (hξMin.trans_le hxx.1)).2.2.1

/-- **Energy advantage of spatially varying `optimalFieldXi` over constant `optimalConstXi`.** -/
theorem adaptiveEnergyFieldXi_optimalFieldXi_le_optimalConstXi
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (μ η : ℝ) {Gc cv ζ α : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hζ : 0 < ζ) (hα : 0 < α)
    (u v : TauCeti.W1p volume Ω 2)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1) :
    adaptiveEnergyFieldXi Ω μ Gc cv η ζ (fun _ ↦ α) u v
        (optimalFieldXi Ω Gc cv ζ (fun _ ↦ α) v) ≤
      adaptiveEnergyConstXi Ω μ Gc cv η ζ α u v (optimalConstXi Ω Gc cv ζ α v) := by
  have hξConst_pos : 0 < optimalConstXi Ω Gc cv ζ α v :=
    (optimalConstXi_minimizes_adaptiveEnergyConstXi Ω hΩ μ η hGc hcv hζ hα u v
      (hv.mono fun _ h ↦ h.2)).1
  rw [← adaptiveEnergyFieldXi_const]
  exact optimalFieldXi_minimizes_adaptiveEnergyFieldXi Ω μ η hGc hcv hζ hα hξConst_pos
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) u v hv
    (const_mem_admissibleLengthScaleSet Ω le_rfl le_rfl)

/-! ### Subsection 4.1 Asymptotic Parameter Calibration -/

/-- Calibrated bulk-coarsening parameter $\zeta = 100 h^2 c_v \alpha / G_c$. -/
def calibratedZeta (h cv α Gc : ℝ) : ℝ :=
  100 * h ^ 2 * cv * α / Gc

/-- Definitional unfolding of `calibratedZeta`. -/
theorem calibratedZeta_def (h cv α Gc : ℝ) :
    calibratedZeta h cv α Gc = 100 * h ^ 2 * cv * α / Gc := by rfl

/-- Calibrated crack-tip penalty parameter $\alpha = 3 G_c / (96 c_v h^2)$. -/
def calibratedAlpha (Gc cv h : ℝ) : ℝ :=
  3 * Gc / (96 * cv * h ^ 2)

/-- Definitional unfolding of `calibratedAlpha`. -/
theorem calibratedAlpha_def (Gc cv h : ℝ) :
    calibratedAlpha Gc cv h = 3 * Gc / (96 * cv * h ^ 2) := by rfl

/-- **Intact-region calibration equivalence.** On undamaged material ($v = 1$,
$\|\nabla v\|^2 = 0$), `optimalFieldXiPointwise` equals $10 h$ iff
$\zeta = \mathrm{calibratedZeta}\ h\ c_v\ \alpha\ G_c$. -/
theorem intact_optimalXi_eq_ten_mul_iff_calibratedZeta
    {Gc cv α h ζ : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hα : 0 < α) (hh : 0 < h) (hζ : 0 ≤ ζ) :
    optimalFieldXiPointwise Gc cv ζ α 0 1 = 10 * h ↔ ζ = calibratedZeta h cv α Gc := by
  rw [optimalFieldXiPointwise_def, calibratedZeta_def,
    show (1 : ℝ) - 1 + ζ = ζ by ring, show (Gc / cv) * 0 + α = α by ring,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  constructor <;> intro h_eq
  · field_simp [hGc.ne', hcv.ne', hα.ne'] at h_eq ⊢; linarith
  · rw [h_eq]; field_simp [hGc.ne', hcv.ne', hα.ne']; ring

/-- **Crack-tip calibration equivalence.** At a damaged crack tip ($v = 0$,
$\|\nabla v\|^2 = (1 / h)^2$) with $\zeta = \mathrm{calibratedZeta}\ h\ c_v\ \alpha\ G_c$,
`optimalFieldXiPointwise` equals $2 h$ iff $\alpha = \mathrm{calibratedAlpha}\ G_c\ c_v\ h$. -/
theorem crackTip_optimalXi_eq_two_mul_iff_calibratedAlpha
    {Gc cv h α : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hh : 0 < h) (hα : 0 < α) :
    optimalFieldXiPointwise Gc cv (calibratedZeta h cv α Gc) α ((1 / h) ^ 2) 0 = 2 * h ↔
      α = calibratedAlpha Gc cv h := by
  rw [optimalFieldXiPointwise_def, calibratedZeta_def, calibratedAlpha_def]
  have hden_pos : 0 < (Gc / cv) * (1 / h) ^ 2 + α := by positivity
  rw [sub_zero, Real.sqrt_eq_iff_eq_sq (div_nonneg (by positivity) hden_pos.le) (by positivity),
    div_eq_iff hden_pos.ne']
  have hnum_simp : (Gc / cv) * (1 + 100 * h ^ 2 * cv * α / Gc) = Gc / cv + 100 * h ^ 2 * α := by
    field_simp [hGc.ne', hcv.ne']
  have hrhs_simp : (2 * h) ^ 2 * ((Gc / cv) * (1 / h) ^ 2 + α) =
      4 * (Gc / cv) + 4 * h ^ 2 * α := by field_simp [hcv.ne', hh.ne']; ring
  rw [hnum_simp, hrhs_simp]
  constructor <;> intro h_eq
  · rw [eq_div_iff (by positivity : (96 : ℝ) * cv * h ^ 2 ≠ 0)]
    have hlin : 96 * h ^ 2 * α = 3 * (Gc / cv) := by linarith
    calc α * (96 * cv * h ^ 2) = cv * (96 * h ^ 2 * α) := by ring
      _ = cv * (3 * (Gc / cv)) := by rw [hlin]
      _ = 3 * Gc := by field_simp [hcv.ne']
  · rw [h_eq]; field_simp [hcv.ne', hh.ne']; ring

/-- **Mesh-size invariance of jointly calibrated $\zeta$ (`25 / 8 = 3.125`).** -/
theorem calibratedZeta_at_calibratedAlpha
    {Gc cv h : ℝ} (hGc : 0 < Gc) (hcv : 0 < cv) (hh : h ≠ 0) :
    calibratedZeta h cv (calibratedAlpha Gc cv h) Gc = 25 / 8 := by
  rw [calibratedZeta_def, calibratedAlpha_def]; field_simp [hGc.ne', hcv.ne', hh]; norm_num

/-- **Dyadic mesh-halving quadrupling law for `calibratedAlpha`.** -/
theorem calibratedAlpha_half_mesh (Gc cv h : ℝ) :
    calibratedAlpha Gc cv (h / 2) = 4 * calibratedAlpha Gc cv h := by
  rw [calibratedAlpha_def, calibratedAlpha_def]
  by_cases hh : h = 0
  · subst hh; simp
  · by_cases hcv : cv = 0
    · subst hcv; simp
    · field_simp [hh, hcv]; ring

/-- **Dyadic mesh-refinement scaling across $h \in \{0.008, 0.004, 0.002\}$.** -/
theorem table1_alpha_quadrupling (Gc cv : ℝ) :
    calibratedAlpha Gc cv 0.004 = 4 * calibratedAlpha Gc cv 0.008 ∧
      calibratedAlpha Gc cv 0.002 = 4 * calibratedAlpha Gc cv 0.004 ∧
      (493.75 : ℝ) * 4 = 1975 ∧ (1975 : ℝ) * 4 = 7900 :=
  ⟨by simpa only [show (0.008 : ℝ) / 2 = 0.004 by norm_num] using
      calibratedAlpha_half_mesh Gc cv 0.008,
    by simpa only [show (0.004 : ℝ) / 2 = 0.002 by norm_num] using
      calibratedAlpha_half_mesh Gc cv 0.004,
    by norm_num, by norm_num⟩

end Papers.arxiv_2506_12360
end
end
