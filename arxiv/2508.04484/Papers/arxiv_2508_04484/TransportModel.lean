module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pia Stammer, Niklas Wahl, Jonas Kusch,
   and Danny Lathouwers, "A high-order deterministic dynamical low-rank method for proton
   transport in heterogeneous media", arXiv:2508.04484 (2025-08-06),
   https://arxiv.org/abs/2508.04484. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, models, discretizations, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous CSDA Proton Transport Model, Collision Operators, and Material Models

Formalizes the continuous proton-transport model and physical parameterizations from
Section 2.1 and Section 2.1.1 of Stammer, Wahl, Kusch, and Lathouwers (`arXiv:2508.04484v1`):

1. **Phase space & tissue elements**: `SpaceVec := EuclideanSpace ℝ (Fin 3)`,
   `UnitSphere := Metric.sphere (0 : SpaceVec) 1`, surface measure
   `sphereMeasure := (volume : Measure SpaceVec).toSphere`, and the 12-element biological
   tissue set `TissueElement` (`H`, `C`, `N`, `O`, `Na`, `Mg`, `P`, `S`, `Cl`, `Ar`, `K`, `Ca`)
   with exact atomic numbers `atomicNumber` and mass numbers `massNumber`.
2. **Boltzmann & Fokker–Planck collision operators**: total scattering cross section
   `boltzmannTotalXS`, linear Boltzmann operator `boltzmannCollision`, exact spherical-shell
   evaluation `integral_toSphere_comp_inner_eq_boltzmannTotalXS`, 0th-moment conservation
   `integral_boltzmannCollision_eq_zero`, $L^2(\mathbb{S}^2)$ dissipativity
   `integral_mul_boltzmannCollision_nonpos`, first transport coefficient `fpTransportCoeff`
   (with nonnegativity `fpTransportCoeff_nonneg`), coordinate spherical Laplace–Beltrami
   operator `sphericalLaplaceBeltrami`, and `fokkerPlanckCollision`.
3. **Bragg additivity mixture**: `mixtureXS`, `mixtureTotalXS`, `mixtureTransportCoeff`, and
   exact mixture decompositions `boltzmannTotalXS_mixture`, `boltzmannCollision_mixture`,
   `fpTransportCoeff_mixture`, and `fokkerPlanckCollision_mixture`.
4. **CSDA transport PDE & stopping-power transform**: directional streaming derivative
   `spatialDirectionalDeriv`, original CSDA solution predicate `IsContinuousCSDABoltzmannSol`,
   flux rescaling `rescaledFlux`, repaired transformed PDE `IsTransformedCSDABoltzmannSol`,
   printed transformed PDE `IsPrintedTransformedCSDABoltzmannSol`, exact equivalence
   `isContinuousCSDABoltzmannSol_iff_transformed`, and the statement discrepancy witness
   `exists_printedTransformedCSDA_ne_continuous`.
5. **Williams straggling & Molière scattering**: `williamsStraggling` with positivity and the
   uniform upper bound `williamsStraggling_le`; `moliereScreeningParam`, `comToLabFactor`,
   `moliereElementXS`, `moliereScatteringXS`, the mass-ratio discrepancy witness
   `comToLabFactor_paperMassRatio_singularity_and_negativity`, and repaired positivity,
   continuity, and interval integrability.
6. **Joint intended-domain non-vacuity**: explicit water-carbon mixture satisfying positivity of
   stopping power, straggling, and Molière cross sections together with both
   `IsContinuousCSDABoltzmannSol` and `IsTransformedCSDABoltzmannSol`.

## Main declarations

* `Papers.«arxiv-2508.04484».SpaceVec`,
  `Papers.«arxiv-2508.04484».UnitSphere`,
  `Papers.«arxiv-2508.04484».sphereMeasure`,
  `Papers.«arxiv-2508.04484».TissueElement`,
  `Papers.«arxiv-2508.04484».tissueElementEquivFin12`,
  `Papers.«arxiv-2508.04484».atomicNumber`,
  `Papers.«arxiv-2508.04484».massNumber`.
* `Papers.«arxiv-2508.04484».boltzmannTotalXS`,
  `Papers.«arxiv-2508.04484».boltzmannCollision`,
  `Papers.«arxiv-2508.04484».integral_toSphere_comp_inner_eq_boltzmannTotalXS`,
  `Papers.«arxiv-2508.04484».integral_boltzmannCollision_eq_zero`,
  `Papers.«arxiv-2508.04484».integral_mul_boltzmannCollision_nonpos`,
  `Papers.«arxiv-2508.04484».fpTransportCoeff`,
  `Papers.«arxiv-2508.04484».sphericalLaplaceBeltrami`,
  `Papers.«arxiv-2508.04484».fokkerPlanckCollision`,
  `Papers.«arxiv-2508.04484».fpTransportCoeff_nonneg`.
* `Papers.«arxiv-2508.04484».mixtureXS`,
  `Papers.«arxiv-2508.04484».mixtureTotalXS`,
  `Papers.«arxiv-2508.04484».mixtureTransportCoeff`,
  `Papers.«arxiv-2508.04484».boltzmannTotalXS_mixture`,
  `Papers.«arxiv-2508.04484».boltzmannCollision_mixture`,
  `Papers.«arxiv-2508.04484».fpTransportCoeff_mixture`,
  `Papers.«arxiv-2508.04484».fokkerPlanckCollision_mixture`.
* `Papers.«arxiv-2508.04484».spatialDirectionalDeriv`,
  `Papers.«arxiv-2508.04484».rescaledFlux`,
  `Papers.«arxiv-2508.04484».IsContinuousCSDABoltzmannSol`,
  `Papers.«arxiv-2508.04484».IsTransformedCSDABoltzmannSol`,
  `Papers.«arxiv-2508.04484».IsPrintedTransformedCSDABoltzmannSol`,
  `Papers.«arxiv-2508.04484».isContinuousCSDABoltzmannSol_iff_transformed`,
  `Papers.«arxiv-2508.04484».exists_printedTransformedCSDA_ne_continuous`.
* `Papers.«arxiv-2508.04484».williamsStraggling`,
  `Papers.«arxiv-2508.04484».williamsStraggling_pos`,
  `Papers.«arxiv-2508.04484».williamsStraggling_le`,
  `Papers.«arxiv-2508.04484».moliereScreeningParam`,
  `Papers.«arxiv-2508.04484».comToLabFactor`,
  `Papers.«arxiv-2508.04484».moliereElementXS`,
  `Papers.«arxiv-2508.04484».moliereScatteringXS`,
  `Papers.«arxiv-2508.04484».comToLabFactor_paperMassRatio_singularity_and_negativity`,
  `Papers.«arxiv-2508.04484».comToLabFactor_repaired_pos_and_continuousOn`,
  `Papers.«arxiv-2508.04484».intervalIntegrable_moliereElementXS`,
  `Papers.«arxiv-2508.04484».waterCarbon_joint_nonvacuity`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2508.04484v1`):
  * Section 2.1 (`\label{sec:2}`, lines 322–363): continuous CSDA transport equation,
    Boltzmann and Fokker–Planck collision operators, stopping-power flux rescaling, and
    Bragg additivity mixture over $\mathbb{A}$.
  * Section 2.1.1 (`\label{sec:multiple_materials}`, lines 365–385): Williams modified
    straggling formula, Molière screened differential cross section `\eqref{eq:elasticXS}`,
    and center-of-mass to laboratory frame conversion factor.

## Formalization notes

1. **Stopping-power placement in the transformed straggling term** (Section 2.1, Eq. (7),
   `eq:finalContinuous`, `main_arXiv.tex:356`): the printed equation places $\mathcal{S}(E,
   \mathbf{r})$
   outside $\partial^2 / \partial E^2$ (and writes $\mathcal{S}(t, \mathbf{r})$ in the
   streaming denominator), yielding $\frac{1}{2 \mathcal{S}} \partial_E^2 (T \widetilde{\psi})$
   instead of $\frac{1}{2} \partial_E^2 (T \widetilde{\psi} / \mathcal{S})$; disproved by
   `exists_printedTransformedCSDA_ne_continuous` and repaired in
   `IsTransformedCSDABoltzmannSol`.
2. **Center-of-mass to laboratory mass ratio** (Section 2.1.1, line 382): the source writes
   $m_p / m_i = A_i$ instead of $m_p / m_i \approx A_i^{-1}$, producing an unphysical
   pole at $\mu_0 = -1/A_i \in (-1, 1)$ and negative values on $(-1, -1/A_i)$ for every
   element $i \neq \mathrm{H}$; disproved by
   `comToLabFactor_paperMassRatio_singularity_and_negativity` and repaired using
   `massRatio = (massNumber i : ℝ)⁻¹`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real RealInnerProductSpace Topology

namespace Papers.arxiv_2508_04484

/-! ### Section 1: Phase space and tissue element inventory -/

/-- Three-dimensional Euclidean spatial position space $\mathbb{R}^3$. -/
abbrev SpaceVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Unit direction sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev UnitSphere : Type := Metric.sphere (0 : SpaceVec) 1

/-- Canonical surface measure on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
noncomputable abbrev sphereMeasure : Measure UnitSphere :=
  (volume : Measure SpaceVec).toSphere

private lemma isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure :=
  ⟨by rw [MvPolynomial.toSphere_volume_fin_three_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma inner_unitSphere_mem_Icc (Ω' Ω : UnitSphere) :
    ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (Ω' : SpaceVec) (Ω : SpaceVec)
  rw [norm_eq_of_mem_sphere Ω', norm_eq_of_mem_sphere Ω, mul_one] at h
  exact abs_le.mp h

/-- The 12 chemical elements constituting biological tissue in the proton mixture model. -/
inductive TissueElement : Type
  | H | C | N | O | Na | Mg | P | S | Cl | Ar | K | Ca
  deriving DecidableEq, Repr

/-- Equivalence between `TissueElement` and `Fin 12`. -/
def tissueElementEquivFin12 : TissueElement ≃ Fin 12 where
  toFun
    | .H => 0 | .C => 1 | .N => 2 | .O => 3 | .Na => 4 | .Mg => 5
    | .P => 6 | .S => 7 | .Cl => 8 | .Ar => 9 | .K => 10 | .Ca => 11
  invFun i := match i.1, i.2 with
    | 0, _ => .H | 1, _ => .C | 2, _ => .N | 3, _ => .O
    | 4, _ => .Na | 5, _ => .Mg | 6, _ => .P | 7, _ => .S
    | 8, _ => .Cl | 9, _ => .Ar | 10, _ => .K | 11, _ => .Ca
    | _ + 12, h => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of the 12 tissue elements. -/
instance : Fintype TissueElement := Fintype.ofEquiv (Fin 12) tissueElementEquivFin12.symm

/-- Total number of base tissue elements is 12. -/
theorem card_tissueElement : Fintype.card TissueElement = 12 := by
  rw [Fintype.card_congr tissueElementEquivFin12, Fintype.card_fin]

/-- Atomic number $Z_i$ of each tissue element. -/
def atomicNumber : TissueElement → ℕ
  | .H => 1 | .C => 6 | .N => 7 | .O => 8 | .Na => 11 | .Mg => 12
  | .P => 15 | .S => 16 | .Cl => 17 | .Ar => 18 | .K => 19 | .Ca => 20

@[simp, grind =] lemma atomicNumber_H : atomicNumber .H = 1 := rfl
@[simp, grind =] lemma atomicNumber_C : atomicNumber .C = 6 := rfl
@[simp, grind =] lemma atomicNumber_N : atomicNumber .N = 7 := rfl
@[simp, grind =] lemma atomicNumber_O : atomicNumber .O = 8 := rfl
@[simp, grind =] lemma atomicNumber_Na : atomicNumber .Na = 11 := rfl
@[simp, grind =] lemma atomicNumber_Mg : atomicNumber .Mg = 12 := rfl
@[simp, grind =] lemma atomicNumber_P : atomicNumber .P = 15 := rfl
@[simp, grind =] lemma atomicNumber_S : atomicNumber .S = 16 := rfl
@[simp, grind =] lemma atomicNumber_Cl : atomicNumber .Cl = 17 := rfl
@[simp, grind =] lemma atomicNumber_Ar : atomicNumber .Ar = 18 := rfl
@[simp, grind =] lemma atomicNumber_K : atomicNumber .K = 19 := rfl
@[simp, grind =] lemma atomicNumber_Ca : atomicNumber .Ca = 20 := rfl

/-- Strict positivity of the atomic number $Z_i$ for every tissue element. -/
theorem atomicNumber_pos (i : TissueElement) : 0 < atomicNumber i := by
  cases i <;> decide

/-- Atomic mass number $A_i$ of each tissue element. -/
def massNumber : TissueElement → ℕ
  | .H => 1 | .C => 12 | .N => 14 | .O => 16 | .Na => 23 | .Mg => 24
  | .P => 31 | .S => 32 | .Cl => 35 | .Ar => 40 | .K => 39 | .Ca => 40

@[simp, grind =] lemma massNumber_H : massNumber .H = 1 := rfl
@[simp, grind =] lemma massNumber_C : massNumber .C = 12 := rfl
@[simp, grind =] lemma massNumber_N : massNumber .N = 14 := rfl
@[simp, grind =] lemma massNumber_O : massNumber .O = 16 := rfl
@[simp, grind =] lemma massNumber_Na : massNumber .Na = 23 := rfl
@[simp, grind =] lemma massNumber_Mg : massNumber .Mg = 24 := rfl
@[simp, grind =] lemma massNumber_P : massNumber .P = 31 := rfl
@[simp, grind =] lemma massNumber_S : massNumber .S = 32 := rfl
@[simp, grind =] lemma massNumber_Cl : massNumber .Cl = 35 := rfl
@[simp, grind =] lemma massNumber_Ar : massNumber .Ar = 40 := rfl
@[simp, grind =] lemma massNumber_K : massNumber .K = 39 := rfl
@[simp, grind =] lemma massNumber_Ca : massNumber .Ca = 40 := rfl

/-- Strict positivity of the atomic mass number $A_i$ for every tissue element. -/
theorem massNumber_pos (i : TissueElement) : 0 < massNumber i := by
  cases i <;> decide

/-- Every non-hydrogen tissue element has atomic mass number at least $2$ (in fact $\ge 12$). -/
theorem two_le_massNumber_of_ne_H {i : TissueElement} (hi : i ≠ .H) : 2 ≤ massNumber i := by
  cases i with
  | H => exact absurd rfl hi
  | C | N | O | Na | Mg | P | S | Cl | Ar | K | Ca => decide

/-! ### Section 2: Boltzmann and Fokker–Planck collision operators -/

/-- Total scattering cross section $\Sigma_t = 2\pi \int_{-1}^1 \Sigma_s(\mu_0)\,d\mu_0$. -/
def boltzmannTotalXS (σs : ℝ → ℝ) : ℝ :=
  2 * π * ∫ μ₀ in (-1 : ℝ)..1, σs μ₀

lemma boltzmannTotalXS_def (σs : ℝ → ℝ) :
    boltzmannTotalXS σs = 2 * π * ∫ μ₀ in (-1 : ℝ)..1, σs μ₀ := rfl

@[simp, grind =] theorem boltzmannTotalXS_zero : boltzmannTotalXS (fun _ ↦ 0) = 0 := by
  simp [boltzmannTotalXS_def]

/-- Nonnegativity of `boltzmannTotalXS` for differential cross sections nonnegative on $[-1, 1]$. -/
theorem boltzmannTotalXS_nonneg {σs : ℝ → ℝ} (hσs : ∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ σs μ₀) :
    0 ≤ boltzmannTotalXS σs := by
  rw [boltzmannTotalXS_def]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) hσs)

/-- Scaling of `boltzmannTotalXS`. -/
theorem boltzmannTotalXS_const_mul (c : ℝ) (σs : ℝ → ℝ) :
    boltzmannTotalXS (fun μ₀ ↦ c * σs μ₀) = c * boltzmannTotalXS σs := by
  rw [boltzmannTotalXS_def, boltzmannTotalXS_def, intervalIntegral.integral_const_mul]; ring

/-- Additivity of `boltzmannTotalXS` on interval-integrable profiles. -/
theorem boltzmannTotalXS_add {σ₁ σ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable σ₁ volume (-1) 1) (h₂ : IntervalIntegrable σ₂ volume (-1) 1) :
    boltzmannTotalXS (fun μ₀ ↦ σ₁ μ₀ + σ₂ μ₀) =
      boltzmannTotalXS σ₁ + boltzmannTotalXS σ₂ := by
  rw [boltzmannTotalXS_def, boltzmannTotalXS_def, boltzmannTotalXS_def,
    intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Linear Boltzmann collision operator on $\mathbb{S}^2$:
$(\Gamma f)(\Omega) = \int_{\mathbb{S}^2} \sigma_s(\Omega' \cdot \Omega)\,f(\Omega')\,d\Omega'
  - \Sigma_t\,f(\Omega)$. -/
def boltzmannCollision (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) : ℝ :=
  (∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure) -
    boltzmannTotalXS σs * f Ω

lemma boltzmannCollision_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    boltzmannCollision σs f Ω =
      (∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure) -
        boltzmannTotalXS σs * f Ω := rfl

@[simp, grind =] theorem boltzmannCollision_zero_fun (σs : ℝ → ℝ) (Ω : UnitSphere) :
    boltzmannCollision σs (fun _ ↦ 0) Ω = 0 := by
  simp [boltzmannCollision_def]

/-- Exact spherical-shell integral of a zonal kernel profile equals `boltzmannTotalXS`. -/
theorem integral_toSphere_comp_inner_eq_boltzmannTotalXS {σs : ℝ → ℝ}
    (hσs : IntervalIntegrable σs volume (-1) 1) (Ω : UnitSphere) :
    ∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ ∂sphereMeasure =
      boltzmannTotalXS σs := by
  have hcomm : (fun Ω' : UnitSphere ↦ σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫) =
      fun Ω' : UnitSphere ↦ σs ⟪(Ω : SpaceVec), (Ω' : SpaceVec)⟫ :=
    funext fun Ω' ↦ by rw [real_inner_comm (Ω' : SpaceVec) (Ω : SpaceVec)]
  rw [hcomm]
  exact MvPolynomial.integral_toSphere_comp_inner_fin_three Ω hσs

/-- An isotropic angular density lies in the kernel of `boltzmannCollision`. -/
theorem boltzmannCollision_const {σs : ℝ → ℝ}
    (hσs : IntervalIntegrable σs volume (-1) 1) (c : ℝ) (Ω : UnitSphere) :
    boltzmannCollision σs (fun _ ↦ c) Ω = 0 := by
  rw [boltzmannCollision_def, integral_mul_const,
    integral_toSphere_comp_inner_eq_boltzmannTotalXS hσs Ω, sub_self]

private lemma integrable_zonal_uncurry {σs : ℝ → ℝ} {f g : UnitSphere → ℝ}
    (hσs : ContinuousOn σs (Set.Icc (-1) 1)) (hf : Continuous f) (hg : Continuous g) :
    Integrable (Function.uncurry fun Ω Ω' : UnitSphere ↦
      σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' * g Ω)
      (sphereMeasure.prod sphereMeasure) := by
  have hfin : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  have hinner : Continuous (fun p : UnitSphere × UnitSphere ↦
      ⟪(p.2 : SpaceVec), (p.1 : SpaceVec)⟫) := by fun_prop
  have hcomp : Continuous (fun p : UnitSphere × UnitSphere ↦
      σs ⟪(p.2 : SpaceVec), (p.1 : SpaceVec)⟫) :=
    hσs.comp_continuous hinner fun p ↦ inner_unitSphere_mem_Icc p.2 p.1
  have hprod : Continuous (Function.uncurry fun Ω Ω' : UnitSphere ↦
      σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' * g Ω) :=
    (hcomp.mul (hf.comp continuous_snd)).mul (hg.comp continuous_fst)
  exact hprod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma intervalIntegrable_of_continuousOn_Icc {σs : ℝ → ℝ}
    (hσs : ContinuousOn σs (Set.Icc (-1) 1)) : IntervalIntegrable σs volume (-1) 1 :=
  hσs.intervalIntegrable_of_Icc (by norm_num)

/-- **0th-moment conservation** for the Boltzmann collision operator on $\mathbb{S}^2$ with a
cross section continuous on $[-1, 1]$. -/
theorem integral_boltzmannCollision_eq_zero_of_continuousOn {σs : ℝ → ℝ} {f : UnitSphere → ℝ}
    (hσs : ContinuousOn σs (Set.Icc (-1) 1)) (hf : Continuous f) :
    ∫ Ω : UnitSphere, boltzmannCollision σs f Ω ∂sphereMeasure = 0 := by
  have hfin : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  have hprod : Integrable (Function.uncurry fun Ω Ω' : UnitSphere ↦
      σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω') (sphereMeasure.prod sphereMeasure) := by
    simpa only [mul_one] using integrable_zonal_uncurry hσs hf
      (continuous_const : Continuous fun _ : UnitSphere ↦ (1 : ℝ))
  have hint1 : Integrable (fun Ω : UnitSphere ↦
      ∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure)
      sphereMeasure := hprod.integral_prod_left
  have hint2 : Integrable (fun Ω : UnitSphere ↦ boltzmannTotalXS σs * f Ω) sphereMeasure :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hswap : ∫ Ω : UnitSphere,
      (∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure)
        ∂sphereMeasure =
      boltzmannTotalXS σs * ∫ Ω' : UnitSphere, f Ω' ∂sphereMeasure := by
    rw [integral_integral_swap hprod]
    have hinner (Ω' : UnitSphere) :
        ∫ Ω : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure =
          boltzmannTotalXS σs * f Ω' := by
      rw [integral_mul_const, MvPolynomial.integral_toSphere_comp_inner_fin_three Ω'
        (intervalIntegrable_of_continuousOn_Icc hσs), ← boltzmannTotalXS_def]
    simp_rw [hinner, integral_const_mul]
  simp only [boltzmannCollision_def]
  rw [integral_sub hint1 hint2, hswap, integral_const_mul, sub_self]

/-- **0th-moment conservation** for the Boltzmann collision operator:
$\int_{\mathbb{S}^2} (\Gamma f)(\Omega)\,d\Omega = 0$ for continuous $\sigma_s$ and $f$. -/
theorem integral_boltzmannCollision_eq_zero {σs : ℝ → ℝ} {f : UnitSphere → ℝ}
    (hσs : Continuous σs) (hf : Continuous f) :
    ∫ Ω : UnitSphere, boltzmannCollision σs f Ω ∂sphereMeasure = 0 :=
  integral_boltzmannCollision_eq_zero_of_continuousOn hσs.continuousOn hf

/-- Exact quadratic symmetrization identity for the $L^2(\mathbb{S}^2)$ pairing with the
Boltzmann collision operator. -/
theorem integral_mul_boltzmannCollision_eq {σs : ℝ → ℝ} {f : UnitSphere → ℝ}
    (hσs : ContinuousOn σs (Set.Icc (-1) 1)) (hf : Continuous f) :
    ∫ Ω : UnitSphere, f Ω * boltzmannCollision σs f Ω ∂sphereMeasure =
      -(1 / 2 : ℝ) * ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
        σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * (f Ω' - f Ω) ^ 2
          ∂sphereMeasure ∂sphereMeasure := by
  have hfin : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  have hσs_int := intervalIntegrable_of_continuousOn_Icc hσs
  have hf2_int : Integrable (fun Ω : UnitSphere ↦ f Ω ^ 2) sphereMeasure :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp_fg := integrable_zonal_uncurry hσs hf hf
  have h1 : Integrable (fun Ω : UnitSphere ↦
      f Ω * ∫ Ω' : UnitSphere, σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ∂sphereMeasure)
      sphereMeasure := by
    refine hp_fg.integral_prod_left.congr (ae_of_all _ fun Ω ↦ ?_)
    dsimp only [Function.uncurry]
    rw [integral_mul_const, mul_comm (f Ω)]
  have h2 : Integrable (fun Ω : UnitSphere ↦ f Ω * (boltzmannTotalXS σs * f Ω)) sphereMeasure := by
    simpa only [show ∀ Ω, f Ω * (boltzmannTotalXS σs * f Ω) =
      boltzmannTotalXS σs * f Ω ^ 2 from fun Ω ↦ by ring] using hf2_int.const_mul _
  have hlhs : ∫ Ω : UnitSphere, f Ω * boltzmannCollision σs f Ω ∂sphereMeasure =
      (∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
        σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' * f Ω ∂sphereMeasure ∂sphereMeasure) -
      boltzmannTotalXS σs * ∫ Ω : UnitSphere, f Ω ^ 2 ∂sphereMeasure := by
    simp only [boltzmannCollision_def, mul_sub]
    rw [integral_sub h1 h2]
    congr 1
    · refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      dsimp only
      rw [integral_mul_const, mul_comm (f Ω)]
    · rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun Ω ↦ by ring)
  let F1 : UnitSphere → UnitSphere → ℝ := fun Ω Ω' ↦
    σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' ^ 2
  let F2 : UnitSphere → UnitSphere → ℝ := fun Ω Ω' ↦
    2 * (σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' * f Ω)
  let F3 : UnitSphere → UnitSphere → ℝ := fun Ω Ω' ↦
    σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω ^ 2
  have hp_ff : Integrable (Function.uncurry F1) (sphereMeasure.prod sphereMeasure) := by
    refine (integrable_zonal_uncurry hσs (hf.pow 2)
      (continuous_const : Continuous fun _ : UnitSphere ↦ (1 : ℝ))).congr
      (ae_of_all _ fun ⟨Ω, Ω'⟩ ↦ ?_)
    simp [F1]
  have hp_2fg : Integrable (Function.uncurry F2) (sphereMeasure.prod sphereMeasure) := by
    refine (hp_fg.const_mul 2).congr (ae_of_all _ fun ⟨Ω, Ω'⟩ ↦ rfl)
  have hp_gg : Integrable (Function.uncurry F3) (sphereMeasure.prod sphereMeasure) := by
    refine (integrable_zonal_uncurry hσs
      (continuous_const : Continuous fun _ : UnitSphere ↦ (1 : ℝ)) (hf.pow 2)).congr
      (ae_of_all _ fun ⟨Ω, Ω'⟩ ↦ ?_)
    simp [F3]
  have hterm1 : ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere, F1 Ω Ω' ∂sphereMeasure ∂sphereMeasure =
      boltzmannTotalXS σs * ∫ Ω' : UnitSphere, f Ω' ^ 2 ∂sphereMeasure := by
    rw [integral_integral_swap hp_ff]
    have hinner (Ω' : UnitSphere) : ∫ Ω : UnitSphere, F1 Ω Ω' ∂sphereMeasure =
        boltzmannTotalXS σs * f Ω' ^ 2 := by
      dsimp only [F1]
      rw [integral_mul_const, MvPolynomial.integral_toSphere_comp_inner_fin_three Ω' hσs_int,
        ← boltzmannTotalXS_def]
    simp_rw [hinner, integral_const_mul]
  have hterm3 : ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere, F3 Ω Ω' ∂sphereMeasure ∂sphereMeasure =
      boltzmannTotalXS σs * ∫ Ω : UnitSphere, f Ω ^ 2 ∂sphereMeasure := by
    have hinner (Ω : UnitSphere) : ∫ Ω' : UnitSphere, F3 Ω Ω' ∂sphereMeasure =
        boltzmannTotalXS σs * f Ω ^ 2 := by
      dsimp only [F3]
      rw [integral_mul_const, integral_toSphere_comp_inner_eq_boltzmannTotalXS hσs_int Ω]
    simp_rw [hinner, integral_const_mul]
  have hquad : ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
      σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * (f Ω' - f Ω) ^ 2 ∂sphereMeasure ∂sphereMeasure =
      ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
        (Function.uncurry F1 - Function.uncurry F2) (Ω, Ω') + Function.uncurry F3 (Ω, Ω')
          ∂sphereMeasure ∂sphereMeasure := by
    refine integral_congr_ae (ae_of_all _ fun Ω ↦ integral_congr_ae (ae_of_all _ fun Ω' ↦ ?_))
    simp only [Function.uncurry, Pi.sub_apply, F1, F2, F3]; ring
  rw [hquad, integral_integral_add (hp_ff.sub hp_2fg) hp_gg, integral_integral_sub' hp_ff hp_2fg]
  dsimp only [Function.uncurry]
  rw [hterm1, hterm3, hlhs]
  have hterm2 : ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere, F2 Ω Ω' ∂sphereMeasure ∂sphereMeasure =
      2 * ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
        σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω' * f Ω ∂sphereMeasure ∂sphereMeasure := by
    simp only [F2, integral_const_mul]
  rw [hterm2]; ring

/-- **$L^2(\mathbb{S}^2)$ dissipativity** of the Boltzmann collision operator when $\sigma_s \ge 0$
on $[-1, 1]$ (version for profiles continuous on $[-1, 1]$). -/
theorem integral_mul_boltzmannCollision_nonpos_of_continuousOn {σs : ℝ → ℝ}
    {f : UnitSphere → ℝ} (hσs : ContinuousOn σs (Set.Icc (-1) 1))
    (hnn : ∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ σs μ₀) (hf : Continuous f) :
    ∫ Ω : UnitSphere, f Ω * boltzmannCollision σs f Ω ∂sphereMeasure ≤ 0 := by
  rw [integral_mul_boltzmannCollision_eq hσs hf]
  have hquad : 0 ≤ ∫ Ω : UnitSphere, ∫ Ω' : UnitSphere,
      σs ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * (f Ω' - f Ω) ^ 2 ∂sphereMeasure ∂sphereMeasure :=
    integral_nonneg fun Ω ↦ integral_nonneg fun Ω' ↦
      mul_nonneg (hnn _ (inner_unitSphere_mem_Icc Ω' Ω)) (sq_nonneg _)
  linarith

/-- **$L^2(\mathbb{S}^2)$ dissipativity** of the Boltzmann collision operator:
$\int_{\mathbb{S}^2} f(\Omega)\,(\Gamma f)(\Omega)\,d\Omega \le 0$ for continuous $f$ and
nonnegative continuous $\sigma_s$. -/
theorem integral_mul_boltzmannCollision_nonpos {σs : ℝ → ℝ} {f : UnitSphere → ℝ}
    (hσs : Continuous σs) (hnn : ∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ σs μ₀) (hf : Continuous f) :
    ∫ Ω : UnitSphere, f Ω * boltzmannCollision σs f Ω ∂sphereMeasure ≤ 0 :=
  integral_mul_boltzmannCollision_nonpos_of_continuousOn hσs.continuousOn hnn hf

/-- First transport coefficient $\xi_1 = 2\pi \int_{-1}^1 (1 - \mu_0)\,\sigma_s(\mu_0)\,d\mu_0$
for the Fokker–Planck approximation. -/
def fpTransportCoeff (σs : ℝ → ℝ) : ℝ :=
  2 * π * ∫ μ₀ in (-1 : ℝ)..1, (1 - μ₀) * σs μ₀

lemma fpTransportCoeff_def (σs : ℝ → ℝ) :
    fpTransportCoeff σs = 2 * π * ∫ μ₀ in (-1 : ℝ)..1, (1 - μ₀) * σs μ₀ := rfl

@[simp, grind =] theorem fpTransportCoeff_zero : fpTransportCoeff (fun _ ↦ 0) = 0 := by
  simp [fpTransportCoeff_def]

/-- Nonnegativity of `fpTransportCoeff` when the differential cross section is nonnegative on
$[-1, 1]$. -/
theorem fpTransportCoeff_nonneg {σs : ℝ → ℝ} (hσs : ∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ σs μ₀) :
    0 ≤ fpTransportCoeff σs := by
  rw [fpTransportCoeff_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun μ₀ hμ₀ ↦ ?_)
  exact mul_nonneg (sub_nonneg.mpr hμ₀.2) (hσs μ₀ hμ₀)

/-- Spherical Laplace–Beltrami operator in $(\mu, \Phi)$ coordinates ($\mu = \cos\theta \in
(-1, 1)$, azimuth $\Phi$):
$$L u(\mu, \Phi) = \frac{\partial}{\partial \mu}\left((1 - \mu^2)\frac{\partial u}{\partial \mu}
\right) + \frac{1}{1 - \mu^2}\frac{\partial^2 u}{\partial \Phi^2}.$$ -/
def sphericalLaplaceBeltrami (u : ℝ → ℝ → ℝ) (μ Φ : ℝ) : ℝ :=
  deriv (fun m ↦ (1 - m ^ 2) * deriv (fun m' ↦ u m' Φ) m) μ +
    (1 / (1 - μ ^ 2)) * iteratedDeriv 2 (fun p ↦ u μ p) Φ

lemma sphericalLaplaceBeltrami_def (u : ℝ → ℝ → ℝ) (μ Φ : ℝ) :
    sphericalLaplaceBeltrami u μ Φ =
      deriv (fun m ↦ (1 - m ^ 2) * deriv (fun m' ↦ u m' Φ) m) μ +
        (1 / (1 - μ ^ 2)) * iteratedDeriv 2 (fun p ↦ u μ p) Φ := rfl

/-- Cartesian point on $\mathbb{S}^2$ parameterized by polar cosine $\mu \in [-1, 1]$ and
azimuthal angle $\Phi$. -/
def unitSphereOfMuPhi (μ Φ : ℝ) : SpaceVec :=
  WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos Φ, Real.sqrt (1 - μ ^ 2) * Real.sin Φ, μ]

lemma unitSphereOfMuPhi_def (μ Φ : ℝ) :
    unitSphereOfMuPhi μ Φ =
      WithLp.toLp 2 ![Real.sqrt (1 - μ ^ 2) * Real.cos Φ,
        Real.sqrt (1 - μ ^ 2) * Real.sin Φ, μ] := rfl

private lemma norm_unitSphereOfMuPhi {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (Φ : ℝ) :
    ‖unitSphereOfMuPhi μ Φ‖ = 1 := by
  have hnonneg : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have h0 : unitSphereOfMuPhi μ Φ 0 = Real.sqrt (1 - μ ^ 2) * Real.cos Φ := rfl
  have h1 : unitSphereOfMuPhi μ Φ 1 = Real.sqrt (1 - μ ^ 2) * Real.sin Φ := rfl
  have h2 : unitSphereOfMuPhi μ Φ 2 = μ := rfl
  have hsq : ‖unitSphereOfMuPhi μ Φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
    calc
      (Real.sqrt (1 - μ ^ 2) * Real.cos Φ) ^ 2 +
          (Real.sqrt (1 - μ ^ 2) * Real.sin Φ) ^ 2 + μ ^ 2
        = (Real.sqrt (1 - μ ^ 2)) ^ 2 * (Real.cos Φ ^ 2 + Real.sin Φ ^ 2) + μ ^ 2 := by ring
      _ = (1 - μ ^ 2) * 1 + μ ^ 2 := by rw [Real.sq_sqrt hnonneg, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Totalized sphere map extending `unitSphereOfMuPhi` from $\mu \in [-1, 1]$ to $\mathbb{R} \times
\mathbb{R}$ by clamping outside $[-1, 1]$ to the poles. -/
def sphereMuPhiTarget (μ Φ : ℝ) : UnitSphere :=
  if h : μ ∈ Set.Icc (-1 : ℝ) 1 then
    ⟨unitSphereOfMuPhi μ Φ, by simp [norm_unitSphereOfMuPhi h Φ]⟩
  else
    ⟨WithLp.toLp 2 ![0, 0, if 0 ≤ μ then 1 else -1], by
      have hsq : ‖WithLp.toLp 2 (![0, 0, if 0 ≤ μ then (1 : ℝ) else -1] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        split_ifs <;> norm_num
      have hn : ‖WithLp.toLp 2 (![0, 0, if 0 ≤ μ then (1 : ℝ) else -1] : Fin 3 → ℝ)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
      simp [hn]⟩

/-- Polar cosine coordinate $\mu = \Omega_2$ of $\Omega \in \mathbb{S}^2$. -/
def sphereCoordMu (Ω : UnitSphere) : ℝ := (Ω : SpaceVec) 2

/-- Azimuthal angle coordinate $\Phi \in (-\pi, \pi]$ of $\Omega \in \mathbb{S}^2$. -/
def sphereCoordPhi (Ω : UnitSphere) : ℝ :=
  Complex.arg (((Ω : SpaceVec) 0 : ℂ) + ((Ω : SpaceVec) 1 : ℂ) * Complex.I)

/-- Fokker–Planck collision operator $\Gamma_{\mathrm{FP}} f = \frac{\xi_1}{2} L f$ on
$\mathbb{S}^2$. -/
def fokkerPlanckCollision (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) : ℝ :=
  (fpTransportCoeff σs / 2) *
    sphericalLaplaceBeltrami (fun μ Φ ↦ f (sphereMuPhiTarget μ Φ))
      (sphereCoordMu Ω) (sphereCoordPhi Ω)

lemma fokkerPlanckCollision_def (σs : ℝ → ℝ) (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    fokkerPlanckCollision σs f Ω =
      (fpTransportCoeff σs / 2) *
        sphericalLaplaceBeltrami (fun μ Φ ↦ f (sphereMuPhiTarget μ Φ))
          (sphereCoordMu Ω) (sphereCoordPhi Ω) := rfl

@[simp, grind =] theorem fokkerPlanckCollision_zero_fun (σs : ℝ → ℝ) (Ω : UnitSphere) :
    fokkerPlanckCollision σs (fun _ ↦ 0) Ω = 0 := by
  simp [fokkerPlanckCollision_def, sphericalLaplaceBeltrami_def]

/-- An isotropic angular density lies in the kernel of `fokkerPlanckCollision`. -/
theorem fokkerPlanckCollision_const (σs : ℝ → ℝ) (c : ℝ) (Ω : UnitSphere) :
    fokkerPlanckCollision σs (fun _ ↦ c) Ω = 0 := by
  simp [fokkerPlanckCollision_def, sphericalLaplaceBeltrami_def, iteratedDeriv_const]

/-- Degree-1 zonal eigenfunction identity $L(\mu) = -2\mu$ for `sphericalLaplaceBeltrami`. -/
theorem sphericalLaplaceBeltrami_mu (μ Φ : ℝ) :
    sphericalLaplaceBeltrami (fun m _ ↦ m) μ Φ = -2 * μ := by
  rw [sphericalLaplaceBeltrami_def]
  have h1 : (fun m : ℝ ↦ (1 - m ^ 2) * deriv (fun m' : ℝ ↦ m') m) = fun m ↦ 1 - m ^ 2 := by
    ext m; simp
  have h2 : iteratedDeriv 2 (fun _ : ℝ ↦ μ) Φ = 0 := by
    rw [iteratedDeriv_const]; simp
  rw [h1, h2, mul_zero, add_zero]
  have hd : HasDerivAt (fun m : ℝ ↦ 1 - m ^ 2) (-2 * μ) μ :=
    ((hasDerivAt_const μ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 μ)).congr_deriv (by ring)
  exact hd.deriv

/-- Degree-1 azimuthal dipole eigenfunction identity
$L(\sqrt{1-\mu^2}\cos\Phi) = -2\sqrt{1-\mu^2}\cos\Phi$ for $\mu \in (-1, 1)$. -/
theorem sphericalLaplaceBeltrami_azimuthal_dipole {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) (Φ : ℝ) :
    sphericalLaplaceBeltrami (fun m p ↦ Real.sqrt (1 - m ^ 2) * Real.cos p) μ Φ =
      -2 * (Real.sqrt (1 - μ ^ 2) * Real.cos Φ) := by
  rw [sphericalLaplaceBeltrami_def]
  have hpos_of : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1 - m ^ 2 := fun m hm ↦ by nlinarith [hm.1, hm.2]
  have hpos : 0 < 1 - μ ^ 2 := hpos_of μ hμ
  have hsq_deriv : ∀ m ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - m ^ 2) * deriv (fun m' ↦ Real.sqrt (1 - m' ^ 2) * Real.cos Φ) m =
        -m * Real.sqrt (1 - m ^ 2) * Real.cos Φ := by
    intro m hm
    have hm_pos : 0 < 1 - m ^ 2 := hpos_of m hm
    have hd_sub : HasDerivAt (fun m' : ℝ ↦ 1 - m' ^ 2) (-2 * m) m :=
      ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_pow 2 m)).congr_deriv (by ring)
    have hd_mul : HasDerivAt (fun m' : ℝ ↦ Real.sqrt (1 - m' ^ 2) * Real.cos Φ)
        (((-2 * m) / (2 * Real.sqrt (1 - m ^ 2))) * Real.cos Φ) m :=
      (hd_sub.sqrt hm_pos.ne').mul_const _
    rw [hd_mul.deriv]
    have hs_ne : Real.sqrt (1 - m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt hm_pos.le
    field_simp [hs_ne]; rw [hsq]
  have hev : (fun m ↦ (1 - m ^ 2) * deriv (fun m' ↦ Real.sqrt (1 - m' ^ 2) * Real.cos Φ) m) =ᶠ[𝓝 μ]
      (fun m ↦ -m * Real.sqrt (1 - m ^ 2) * Real.cos Φ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hμ] with m hm using hsq_deriv m hm
  have hd_sub0 : HasDerivAt (fun m : ℝ ↦ 1 - m ^ 2) (-2 * μ) μ :=
    ((hasDerivAt_const μ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 μ)).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun m : ℝ ↦ -m * Real.sqrt (1 - m ^ 2) * Real.cos Φ)
      (((-1) * Real.sqrt (1 - μ ^ 2) + (-μ) * ((-2 * μ) / (2 * Real.sqrt (1 - μ ^ 2)))) *
        Real.cos Φ) μ :=
    ((hasDerivAt_id μ).fun_neg.fun_mul (hd_sub0.sqrt hpos.ne')).mul_const (Real.cos Φ)
  have hfirst : deriv (fun m ↦ (1 - m ^ 2) * deriv (fun m' ↦ Real.sqrt (1 - m' ^ 2) * Real.cos Φ) m)
      μ = ((-1) * Real.sqrt (1 - μ ^ 2) + (-μ) * ((-2 * μ) / (2 * Real.sqrt (1 - μ ^ 2)))) *
        Real.cos Φ :=
    hev.deriv_eq.trans hd_prod.deriv
  have hphi1 : deriv (fun p ↦ Real.sqrt (1 - μ ^ 2) * Real.cos p) =
      fun p ↦ -(Real.sqrt (1 - μ ^ 2) * Real.sin p) := by
    ext p
    have hdp : HasDerivAt (fun q ↦ Real.sqrt (1 - μ ^ 2) * Real.cos q)
        (-(Real.sqrt (1 - μ ^ 2) * Real.sin p)) p := by
      simpa [mul_neg] using (Real.hasDerivAt_cos p).const_mul (Real.sqrt (1 - μ ^ 2))
    exact hdp.deriv
  have hphi2 : iteratedDeriv 2 (fun p ↦ Real.sqrt (1 - μ ^ 2) * Real.cos p) Φ =
      -(Real.sqrt (1 - μ ^ 2) * Real.cos Φ) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hphi1]
    have hdp2 : HasDerivAt (fun q ↦ -(Real.sqrt (1 - μ ^ 2) * Real.sin q))
        (-(Real.sqrt (1 - μ ^ 2) * Real.cos Φ)) Φ :=
      ((Real.hasDerivAt_sin Φ).const_mul (Real.sqrt (1 - μ ^ 2))).fun_neg
    exact hdp2.deriv
  rw [hfirst, hphi2]
  have hs_ne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq1 : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hs_ne, hpos.ne']; rw [hsq1]; ring

/-! ### Section 3: Bragg additivity mixture -/

/-- Bragg additivity mixture differential scattering cross section
$\Sigma_s(\mu_0) = \sum_{i \in \mathbb{A}} w_i\,\Sigma_{s; i}(\mu_0)$. -/
def mixtureXS (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) (μ₀ : ℝ) : ℝ :=
  ∑ i : TissueElement, w i * σs i μ₀

lemma mixtureXS_def (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) (μ₀ : ℝ) :
    mixtureXS w σs μ₀ = ∑ i : TissueElement, w i * σs i μ₀ := rfl

/-- Mixture total scattering cross section
$\Sigma_t = \sum_{i \in \mathbb{A}} w_i\,\Sigma_{t; i}$. -/
def mixtureTotalXS (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) : ℝ :=
  ∑ i : TissueElement, w i * boltzmannTotalXS (σs i)

lemma mixtureTotalXS_def (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) :
    mixtureTotalXS w σs = ∑ i : TissueElement, w i * boltzmannTotalXS (σs i) := rfl

/-- Mixture first transport coefficient
$\xi_1 = \sum_{i \in \mathbb{A}} w_i\,\xi_{1; i}$. -/
def mixtureTransportCoeff (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) : ℝ :=
  ∑ i : TissueElement, w i * fpTransportCoeff (σs i)

lemma mixtureTransportCoeff_def (w : TissueElement → ℝ) (σs : TissueElement → ℝ → ℝ) :
    mixtureTransportCoeff w σs = ∑ i : TissueElement, w i * fpTransportCoeff (σs i) := rfl

/-- Total scattering cross section of a Bragg-additivity mixture equals `mixtureTotalXS`. -/
theorem boltzmannTotalXS_mixture {w : TissueElement → ℝ} {σs : TissueElement → ℝ → ℝ}
    (hσs : ∀ i, IntervalIntegrable (σs i) volume (-1) 1) :
    boltzmannTotalXS (mixtureXS w σs) = mixtureTotalXS w σs := by
  rw [boltzmannTotalXS_def, mixtureTotalXS_def]
  simp_rw [mixtureXS_def]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hσs i).const_mul (w i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, boltzmannTotalXS_def]; ring

private lemma integrable_comp_inner_mul_continuous {σ : ℝ → ℝ} {f : UnitSphere → ℝ}
    (hσ : IntervalIntegrable σ volume (-1) 1) (hf : Continuous f) (Ω : UnitSphere) :
    Integrable (fun Ω' : UnitSphere ↦ σ ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ * f Ω')
      sphereMeasure := by
  have hσ_sph : Integrable (fun Ω' : UnitSphere ↦ σ ⟪(Ω : SpaceVec), (Ω' : SpaceVec)⟫)
      sphereMeasure := MvPolynomial.integrable_toSphere_comp_inner_fin_three Ω hσ
  have hσ_comm : Integrable (fun Ω' : UnitSphere ↦ σ ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫)
      sphereMeasure := by
    have heq : (fun Ω' : UnitSphere ↦ σ ⟪(Ω : SpaceVec), (Ω' : SpaceVec)⟫) =
        fun Ω' : UnitSphere ↦ σ ⟪(Ω' : SpaceVec), (Ω : SpaceVec)⟫ :=
      funext fun Ω' ↦ by rw [real_inner_comm (Ω : SpaceVec) (Ω' : SpaceVec)]
    rwa [heq] at hσ_sph
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hσ_comm.norm.mul_const C).mono'
    (hσ_comm.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun Ω' ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC Ω' (mem_univ Ω')) (norm_nonneg _)

/-- Boltzmann collision operator of a Bragg-additivity mixture decomposes linearly over
`TissueElement`. -/
theorem boltzmannCollision_mixture {w : TissueElement → ℝ} {σs : TissueElement → ℝ → ℝ}
    {f : UnitSphere → ℝ} (hσs : ∀ i, IntervalIntegrable (σs i) volume (-1) 1)
    (hf : Continuous f) (Ω : UnitSphere) :
    boltzmannCollision (mixtureXS w σs) f Ω =
      ∑ i : TissueElement, w i * boltzmannCollision (σs i) f Ω := by
  simp only [boltzmannCollision_def, mixtureXS_def, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦
      (integrable_comp_inner_mul_continuous (hσs i) hf Ω).const_mul (w i),
    boltzmannTotalXS_mixture hσs, mixtureTotalXS_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]; ring

/-- First transport coefficient of a Bragg-additivity mixture equals `mixtureTransportCoeff`. -/
theorem fpTransportCoeff_mixture {w : TissueElement → ℝ} {σs : TissueElement → ℝ → ℝ}
    (hσs : ∀ i, IntervalIntegrable (σs i) volume (-1) 1) :
    fpTransportCoeff (mixtureXS w σs) = mixtureTransportCoeff w σs := by
  have hint (i : TissueElement) :
      IntervalIntegrable (fun μ₀ ↦ (1 - μ₀) * σs i μ₀) volume (-1) 1 :=
    (hσs i).continuousOn_mul (by fun_prop : Continuous fun μ₀ : ℝ ↦ 1 - μ₀).continuousOn
  rw [fpTransportCoeff_def, mixtureTransportCoeff_def]
  simp_rw [mixtureXS_def, Finset.mul_sum,
    show ∀ i μ₀, (1 - μ₀) * (w i * σs i μ₀) = w i * ((1 - μ₀) * σs i μ₀) from
      fun _ _ ↦ by ring]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hint i).const_mul (w i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, fpTransportCoeff_def]; ring

/-- Fokker–Planck collision operator of a Bragg-additivity mixture decomposes linearly over
`TissueElement`. -/
theorem fokkerPlanckCollision_mixture {w : TissueElement → ℝ} {σs : TissueElement → ℝ → ℝ}
    (hσs : ∀ i, IntervalIntegrable (σs i) volume (-1) 1)
    (f : UnitSphere → ℝ) (Ω : UnitSphere) :
    fokkerPlanckCollision (mixtureXS w σs) f Ω =
      ∑ i : TissueElement, w i * fokkerPlanckCollision (σs i) f Ω := by
  simp only [fokkerPlanckCollision_def, fpTransportCoeff_mixture hσs, mixtureTransportCoeff_def,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Section 4: CSDA transport PDE, stopping-power transformation, and Erratum 1 -/

/-- Spatial streaming directional derivative $\Omega \cdot \nabla_{\mathbf{r}} \psi(E, \mathbf{r},
\Omega)$ computed via the Fréchet derivative in $\mathbf{r} \in \mathbb{R}^3$. -/
def spatialDirectionalDeriv (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (E : ℝ) (r : SpaceVec) (Ω : UnitSphere) : ℝ :=
  fderiv ℝ (fun x ↦ ψ E x Ω) r (Ω : SpaceVec)

lemma spatialDirectionalDeriv_def (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (E : ℝ) (r : SpaceVec) (Ω : UnitSphere) :
    spatialDirectionalDeriv ψ E r Ω = fderiv ℝ (fun x ↦ ψ E x Ω) r (Ω : SpaceVec) := rfl

/-- Rescaled flux $\widetilde{\psi}(E, \mathbf{r}, \Omega) = \mathcal{S}(E, \mathbf{r})\,
\psi(E, \mathbf{r}, \Omega)$. -/
def rescaledFlux (S : ℝ → SpaceVec → ℝ) (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (E : ℝ) (r : SpaceVec) (Ω : UnitSphere) : ℝ :=
  S E r * ψ E r Ω

lemma rescaledFlux_def (S : ℝ → SpaceVec → ℝ) (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (E : ℝ) (r : SpaceVec) (Ω : UnitSphere) :
    rescaledFlux S ψ E r Ω = S E r * ψ E r Ω := rfl

/-- Continuous CSDA transport PDE solution predicate on $E \in [E_{\min}, E_{\max}]$:
$$\Omega \cdot \nabla_{\mathbf{r}} \psi - \frac{\partial(\mathcal{S}\psi)}{\partial E}
  - \frac{1}{2}\frac{\partial^2(T\psi)}{\partial E^2} = \Gamma \psi.$$ -/
def IsContinuousCSDABoltzmannSol (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
    (Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψ : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψ e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψ E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      spatialDirectionalDeriv ψ E r Ω - deriv (fun e ↦ S e r * ψ e r Ω) E -
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e r * ψ e r Ω) E = Γ E r (ψ E r) Ω

/-- Repaired transformed CSDA transport PDE for $\widetilde{\psi} = \mathcal{S}\psi$:
$$-\frac{\partial\widetilde{\psi}}{\partial E} = -\Omega \cdot \nabla_{\mathbf{r}}
\frac{\widetilde{\psi}}{\mathcal{S}} + \frac{1}{2}\frac{\partial^2}{\partial E^2}\left(
T\frac{\widetilde{\psi}}{\mathcal{S}}\right) + \Gamma\left(\frac{\widetilde{\psi}}{\mathcal{S}}
\right).$$ -/
def IsTransformedCSDABoltzmannSol (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
    (Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψTilde : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψTilde e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψTilde E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      -deriv (fun e ↦ ψTilde e r Ω) E =
        -spatialDirectionalDeriv (fun e x ω ↦ ψTilde e x ω / S e x) E r Ω +
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e r * (ψTilde e r Ω / S e r)) E +
          Γ E r (fun ω ↦ ψTilde E r ω / S E r) Ω

/-- Printed transformed CSDA transport PDE with $\mathcal{S}(E, \mathbf{r})$ outside the second
energy derivative in the straggling term:
$\frac{1}{2\mathcal{S}(E, \mathbf{r})}\frac{\partial^2(T\widetilde{\psi})}{\partial E^2}$. -/
def IsPrintedTransformedCSDABoltzmannSol (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
    (Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψTilde : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun e ↦ ψTilde e r Ω) E) ∧
    (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψTilde E x Ω) r) ∧
    ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      -deriv (fun e ↦ ψTilde e r Ω) E =
        -spatialDirectionalDeriv (fun e x ω ↦ ψTilde e x ω / S e x) E r Ω +
          (1 / (2 * S E r)) * iteratedDeriv 2 (fun e ↦ T e r * ψTilde e r Ω) E +
          Γ E r (fun ω ↦ ψTilde E r ω / S E r) Ω

private lemma eventually_div_mul_eq_in_E {Emin Emax : ℝ} {S : ℝ → SpaceVec → ℝ}
    (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (hSpos : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r)
    (hSE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ S e r) E)
    {E : ℝ} (hE : E ∈ Set.Icc Emin Emax) (r : SpaceVec) (Ω : UnitSphere) :
    (fun e ↦ rescaledFlux S ψ e r Ω / S e r) =ᶠ[𝓝 E] (fun e ↦ ψ e r Ω) := by
  have hcont : ContinuousAt (fun e ↦ S e r) E := (hSE E hE r).continuousAt
  filter_upwards [hcont.eventually_ne (hSpos E hE r).ne'] with e he
  simp [rescaledFlux_def, he]

private lemma eventually_div_mul_eq_in_r {Emin Emax : ℝ} {S : ℝ → SpaceVec → ℝ}
    (ψ : ℝ → SpaceVec → UnitSphere → ℝ)
    (hSpos : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r)
    (hSr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, DifferentiableAt ℝ (fun x ↦ S E x) r)
    {E : ℝ} (hE : E ∈ Set.Icc Emin Emax) (r : SpaceVec) (Ω : UnitSphere) :
    (fun x ↦ rescaledFlux S ψ E x Ω / S E x) =ᶠ[𝓝 r] (fun x ↦ ψ E x Ω) := by
  have hcont : ContinuousAt (fun x ↦ S E x) r := (hSr E hE r).continuousAt
  filter_upwards [hcont.eventually_ne (hSpos E hE r).ne'] with x hx
  simp [rescaledFlux_def, hx]

private lemma transformed_terms_congr {Emin Emax : ℝ} {S T : ℝ → SpaceVec → ℝ}
    {Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ}
    {ψ : ℝ → SpaceVec → UnitSphere → ℝ}
    (hSpos : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < S E r)
    (hSE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ S e r) E)
    (hSr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, DifferentiableAt ℝ (fun x ↦ S E x) r)
    {E : ℝ} (hE : E ∈ Set.Icc Emin Emax) (r : SpaceVec) (Ω : UnitSphere) :
    iteratedDeriv 2 (fun e ↦ T e r * (rescaledFlux S ψ e r Ω / S e r)) E =
      iteratedDeriv 2 (fun e ↦ T e r * ψ e r Ω) E ∧
    spatialDirectionalDeriv (fun e x ω ↦ rescaledFlux S ψ e x ω / S e x) E r Ω =
      spatialDirectionalDeriv ψ E r Ω ∧
    Γ E r (fun ω ↦ rescaledFlux S ψ E r ω / S E r) Ω = Γ E r (ψ E r) Ω := by
  have hev_E := eventually_div_mul_eq_in_E ψ hSpos hSE hE r Ω
  have hev_T : (fun e ↦ T e r * (rescaledFlux S ψ e r Ω / S e r)) =ᶠ[𝓝 E]
      (fun e ↦ T e r * ψ e r Ω) := hev_E.mono fun e he ↦ by dsimp only at he ⊢; rw [he]
  have hev_r := eventually_div_mul_eq_in_r ψ hSpos hSr hE r Ω
  have hfun : (fun ω ↦ rescaledFlux S ψ E r ω / S E r) = ψ E r := funext fun ω ↦ by
    rw [rescaledFlux_def, mul_div_cancel_left₀ _ (hSpos E hE r).ne']
  exact ⟨hev_T.iteratedDeriv_eq 2,
    by rw [spatialDirectionalDeriv_def, spatialDirectionalDeriv_def, hev_r.fderiv_eq],
    by rw [hfun]⟩

/-- Exact equivalence between the original continuous CSDA transport equation and the repaired
transformed equation for `rescaledFlux S ψ`, under positivity and regularity of `S`. -/
theorem isContinuousCSDABoltzmannSol_iff_transformed {Emin Emax : ℝ}
    {S T : ℝ → SpaceVec → ℝ} {Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ}
    {ψ : ℝ → SpaceVec → UnitSphere → ℝ}
    (hSE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ContDiffAt ℝ 2 (fun e ↦ S e r) E)
    (hSr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, DifferentiableAt ℝ (fun x ↦ S E x) r) :
    IsContinuousCSDABoltzmannSol Emin Emax S T Γ ψ ↔
      IsTransformedCSDABoltzmannSol Emin Emax S T Γ (rescaledFlux S ψ) := by
  constructor
  · rintro ⟨hlt, hSpos, hψE, hψr, hpde⟩
    refine ⟨hlt, hSpos, fun E hE r Ω ↦ (hSE E hE r).mul (hψE E hE r Ω),
      fun E hE r Ω ↦ (hSr E hE r).mul (hψr E hE r Ω), fun E hE r Ω ↦ ?_⟩
    obtain ⟨hstr, hspat, hgam⟩ := transformed_terms_congr (T := T) (Γ := Γ) hSpos hSE hSr hE r Ω
    rw [hstr, hspat, hgam]
    have hE' := hpde E hE r Ω
    simp_rw [rescaledFlux_def]; linarith
  · rintro ⟨hlt, hSpos, hψTE, hψTr, hpde⟩
    have hψE : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
        ContDiffAt ℝ 2 (fun e ↦ ψ e r Ω) E := fun E hE r Ω ↦ by
      have hev := eventually_div_mul_eq_in_E ψ hSpos hSE hE r Ω
      exact ((hψTE E hE r Ω).fun_div (hSE E hE r) (hSpos E hE r).ne').congr_of_eventuallyEq
        hev.symm
    have hψr : ∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, ∀ Ω : UnitSphere,
        DifferentiableAt ℝ (fun x ↦ ψ E x Ω) r := fun E hE r Ω ↦ by
      have hev : (fun x ↦ rescaledFlux S ψ E x Ω * (S E x)⁻¹) =ᶠ[𝓝 r] (fun x ↦ ψ E x Ω) := by
        simpa only [div_eq_mul_inv] using eventually_div_mul_eq_in_r ψ hSpos hSr hE r Ω
      have hdiv : DifferentiableAt ℝ (fun x ↦ rescaledFlux S ψ E x Ω * (S E x)⁻¹) r :=
        (hψTr E hE r Ω).fun_mul ((hSr E hE r).fun_inv (hSpos E hE r).ne')
      exact hdiv.congr_of_eventuallyEq hev.symm
    refine ⟨hlt, hSpos, hψE, hψr, fun E hE r Ω ↦ ?_⟩
    obtain ⟨hstr, hspat, hgam⟩ := transformed_terms_congr (T := T) (Γ := Γ) hSpos hSE hSr hE r Ω
    have hE' := hpde E hE r Ω
    rw [hstr, hspat, hgam] at hE'
    simp_rw [rescaledFlux_def] at hE'; linarith

/-- Leibniz expansion of the CSDA straggling derivative $\partial_E^2 (T \psi)$ under $C^2$
regularity of both $T$ and $\psi$. -/
theorem csdaBoltzmann_straggling_expand {T : ℝ → SpaceVec → ℝ}
    {ψ : ℝ → SpaceVec → UnitSphere → ℝ} {E : ℝ} {r : SpaceVec} {Ω : UnitSphere}
    (hT : ContDiffAt ℝ 2 (fun e ↦ T e r) E)
    (hψ : ContDiffAt ℝ 2 (fun e ↦ ψ e r Ω) E) :
    iteratedDeriv 2 (fun e ↦ T e r * ψ e r Ω) E =
      iteratedDeriv 2 (fun e ↦ T e r) E * ψ E r Ω +
        2 * deriv (fun e ↦ T e r) E * deriv (fun e ↦ ψ e r Ω) E +
        T E r * iteratedDeriv 2 (fun e ↦ ψ e r Ω) E := by
  change iteratedDeriv 2 ((fun e ↦ T e r) * (fun e ↦ ψ e r Ω)) E = _
  rw [iteratedDeriv_mul hT hψ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
    Nat.choose_one_right, Nat.cast_ofNat, iteratedDeriv_one, Nat.reduceSub, Nat.choose_self,
    Nat.sub_self]
  ring

private lemma iteratedDeriv_two_sub_sq (c E : ℝ) :
    iteratedDeriv 2 (fun e : ℝ ↦ c - e ^ 2) E = -2 := by
  have hd_first : deriv (fun e : ℝ ↦ c - e ^ 2) = fun e ↦ -2 * e := by
    ext e
    exact (((hasDerivAt_const e c).fun_sub (hasDerivAt_pow 2 e)).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd_first]
  have hd2 : HasDerivAt (fun e : ℝ ↦ -2 * e) (-2) E :=
    ((hasDerivAt_const E (-2 : ℝ)).fun_mul (hasDerivAt_id' E)).congr_deriv (by ring)
  exact hd2.deriv

/-- **Erratum 1 counterexample**: the printed transformed equation fails for the rescaled flux of
a smooth continuous CSDA solution (`S(E, r) = E`, `T(E, r) = 10 - E^2`, `Γ = 0`, `ψ = 1` on
`[1, 2]`). -/
theorem exists_printedTransformedCSDA_ne_continuous :
    ∃ (Emin Emax : ℝ) (S T : ℝ → SpaceVec → ℝ)
      (Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
      (ψ : ℝ → SpaceVec → UnitSphere → ℝ),
      (∀ E ∈ Set.Icc Emin Emax, ∀ r : SpaceVec, 0 < T E r) ∧
      IsContinuousCSDABoltzmannSol Emin Emax S T Γ ψ ∧
      IsTransformedCSDABoltzmannSol Emin Emax S T Γ (rescaledFlux S ψ) ∧
      ¬ IsPrintedTransformedCSDABoltzmannSol Emin Emax S T Γ (rescaledFlux S ψ) := by
  let S : ℝ → SpaceVec → ℝ := fun E _ ↦ E
  let T : ℝ → SpaceVec → ℝ := fun E _ ↦ 10 - E ^ 2
  let Γ : ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ := fun _ _ _ _ ↦ 0
  let ψ : ℝ → SpaceVec → UnitSphere → ℝ := fun _ _ _ ↦ 1
  have hcont : IsContinuousCSDABoltzmannSol 1 2 S T Γ ψ := by
    refine ⟨by norm_num, fun E hE _ ↦ by dsimp only [S]; linarith [hE.1],
      fun _ _ _ _ ↦ contDiffAt_const, fun _ _ _ _ ↦ differentiableAt_const _,
      fun E _ r Ω ↦ ?_⟩
    have hspat : spatialDirectionalDeriv ψ E r Ω = 0 := by
      simp [spatialDirectionalDeriv_def, ψ]
    have hd1 : deriv (fun e : ℝ ↦ S e r * ψ e r Ω) E = 1 := by
      simp [S, ψ]
    have hd2 : iteratedDeriv 2 (fun e : ℝ ↦ T e r * ψ e r Ω) E = -2 := by
      rw [show (fun e : ℝ ↦ T e r * ψ e r Ω) = fun e ↦ 10 - e ^ 2 from funext fun e ↦ by
        simp [T, ψ], iteratedDeriv_two_sub_sq]
    rw [hspat, hd1, hd2]; simp only [Γ]; ring
  refine ⟨1, 2, S, T, Γ, ψ, fun E hE _ ↦ by dsimp only [T]; nlinarith [hE.1, hE.2], hcont,
    (isContinuousCSDABoltzmannSol_iff_transformed
      (fun _ _ _ ↦ contDiffAt_id) (fun _ _ _ ↦ differentiableAt_const _)).mp hcont, ?_⟩
  rintro ⟨_, _, _, _, hpde⟩
  let Ω₀ : UnitSphere := ⟨WithLp.toLp 2 ![0, 0, 1], by
    have hsq : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; norm_num
    have hn : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    simp [hn]⟩
  have hpt := hpde 1 ⟨le_rfl, by norm_num⟩ 0 Ω₀
  have hspat : spatialDirectionalDeriv (fun e x ω ↦ rescaledFlux S ψ e x ω / S e x) 1 0 Ω₀ = 0 := by
    have hconst : (fun x : SpaceVec ↦ rescaledFlux S ψ 1 x Ω₀ / S 1 x) = fun _ ↦ 1 := by
      ext x; simp [rescaledFlux_def, S, ψ]
    rw [spatialDirectionalDeriv_def, hconst]; simp
  have hlhs : deriv (fun e : ℝ ↦ rescaledFlux S ψ e 0 Ω₀) 1 = 1 := by
    have hid : (fun e : ℝ ↦ rescaledFlux S ψ e 0 Ω₀) = id := by
      ext e; simp [rescaledFlux_def, S, ψ]
    rw [hid]; simp
  have hrhs : iteratedDeriv 2 (fun e : ℝ ↦ T e 0 * rescaledFlux S ψ e 0 Ω₀) 1 = -6 := by
    have hfn : (fun e : ℝ ↦ T e 0 * rescaledFlux S ψ e 0 Ω₀) = fun e ↦ 10 * e - e ^ 3 := by
      ext e; simp [T, rescaledFlux_def, S, ψ]; ring
    have hd_first : deriv (fun e : ℝ ↦ 10 * e - e ^ 3) = fun e ↦ 10 - 3 * e ^ 2 := by
      ext e
      exact ((((hasDerivAt_id e).const_mul (10 : ℝ)).fun_sub (hasDerivAt_pow 3 e)).congr_deriv
        (by ring)).deriv
    rw [hfn, iteratedDeriv_succ', iteratedDeriv_one, hd_first]
    have hd2 : HasDerivAt (fun e : ℝ ↦ 10 - 3 * e ^ 2) (-6) 1 :=
      ((hasDerivAt_const (1 : ℝ) (10 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (3 : ℝ))).congr_deriv (by ring)
    exact hd2.deriv
  rw [hspat, hlhs, hrhs] at hpt
  simp only [S, Γ, neg_zero, zero_add, add_zero] at hpt
  norm_num at hpt

/-! ### Section 5: Williams straggling, Molière scattering, and Erratum 2 -/

/-- Single-element contribution to Williams' modified energy straggling coefficient. -/
def williamsElementStraggling (eps0 eCharge me Ii Zi Ni vp : ℝ) : ℝ :=
  (1 / (4 * π * eps0) ^ 2) * Ni * (4 * π * eCharge ^ 4 * Zi) *
    ((4 * Ii / (3 * me * vp ^ 2)) * Real.log (2 * me * vp ^ 2 / Ii))

lemma williamsElementStraggling_def (eps0 eCharge me Ii Zi Ni vp : ℝ) :
    williamsElementStraggling eps0 eCharge me Ii Zi Ni vp =
      (1 / (4 * π * eps0) ^ 2) * Ni * (4 * π * eCharge ^ 4 * Zi) *
        ((4 * Ii / (3 * me * vp ^ 2)) * Real.log (2 * me * vp ^ 2 / Ii)) := rfl

/-- Williams' modified straggling coefficient $T(\mathbf{r}, E)$ summed over the 12 tissue
elements. -/
def williamsStraggling (eps0 eCharge me : ℝ) (N : TissueElement → SpaceVec → ℝ)
    (I : TissueElement → ℝ) (vp : ℝ → ℝ) (E : ℝ) (r : SpaceVec) : ℝ :=
  ∑ i : TissueElement,
    williamsElementStraggling eps0 eCharge me (I i) (atomicNumber i) (N i r) (vp E)

lemma williamsStraggling_def (eps0 eCharge me : ℝ) (N : TissueElement → SpaceVec → ℝ)
    (I : TissueElement → ℝ) (vp : ℝ → ℝ) (E : ℝ) (r : SpaceVec) :
    williamsStraggling eps0 eCharge me N I vp E r =
      ∑ i : TissueElement,
        williamsElementStraggling eps0 eCharge me (I i) (atomicNumber i) (N i r) (vp E) := rfl

/-- Strict positivity of an element's Williams straggling term above the ionization threshold
$I_i < 2 m_e v_p^2$. -/
theorem williamsElementStraggling_pos {eps0 eCharge me Ii Zi Ni vp : ℝ}
    (heps : 0 < eps0) (he : eCharge ≠ 0) (hme : 0 < me) (hIi : 0 < Ii)
    (hZi : 0 < Zi) (hNi : 0 < Ni) (hthr : Ii < 2 * me * vp ^ 2) :
    0 < williamsElementStraggling eps0 eCharge me Ii Zi Ni vp := by
  rw [williamsElementStraggling_def]
  have hvp_sq : 0 < vp ^ 2 := by nlinarith
  have hlog : 0 < Real.log (2 * me * vp ^ 2 / Ii) := Real.log_pos ((one_lt_div hIi).mpr hthr)
  have he4 : 0 < eCharge ^ 4 := by positivity
  positivity

/-- Nonnegativity of an element's Williams straggling term when $I_i \le 2 m_e v_p^2$ and
$N_i \ge 0$. -/
theorem williamsElementStraggling_nonneg {eps0 eCharge me Ii Zi Ni vp : ℝ}
    (hme : 0 ≤ me) (hIi : 0 < Ii) (hZi : 0 ≤ Zi) (hNi : 0 ≤ Ni)
    (hthr : Ii ≤ 2 * me * vp ^ 2) :
    0 ≤ williamsElementStraggling eps0 eCharge me Ii Zi Ni vp := by
  rw [williamsElementStraggling_def]
  have hlog : 0 ≤ Real.log (2 * me * vp ^ 2 / Ii) := Real.log_nonneg ((one_le_div hIi).mpr hthr)
  have he4 : 0 ≤ eCharge ^ 4 := by positivity
  positivity

/-- Strict positivity of `williamsStraggling` when densities are nonnegative with at least one
strictly positive element and $I_i < 2 m_e v_p(E)^2$. -/
theorem williamsStraggling_pos {eps0 eCharge me : ℝ} {N : TissueElement → SpaceVec → ℝ}
    {I : TissueElement → ℝ} {vp : ℝ → ℝ} {E : ℝ} {r : SpaceVec}
    (heps : 0 < eps0) (he : eCharge ≠ 0) (hme : 0 < me)
    (hNnn : ∀ i, 0 ≤ N i r) (hNpos : ∃ i, 0 < N i r)
    (hIpos : ∀ i, 0 < I i) (hthr : ∀ i, I i < 2 * me * vp E ^ 2) :
    0 < williamsStraggling eps0 eCharge me N I vp E r := by
  rw [williamsStraggling_def]
  obtain ⟨i₀, hi₀⟩ := hNpos
  exact Finset.sum_pos' (fun i _ ↦ williamsElementStraggling_nonneg hme.le (hIpos i)
      (Nat.cast_nonneg _) (hNnn i) (hthr i).le)
    ⟨i₀, Finset.mem_univ i₀, williamsElementStraggling_pos heps he hme (hIpos i₀)
      (Nat.cast_pos.mpr (atomicNumber_pos i₀)) hi₀ (hthr i₀)⟩

private lemma williams_bracket_le {me Ii vp : ℝ}
    (hme : 0 < me) (hIi : 0 < Ii) (hvp : vp ≠ 0) :
    (4 * Ii / (3 * me * vp ^ 2)) * Real.log (2 * me * vp ^ 2 / Ii) ≤ 8 / (3 * Real.exp 1) := by
  set u : ℝ := 2 * me * vp ^ 2 / Ii
  have hu : 0 < u := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hlog_u : Real.log u ≤ u / Real.exp 1 := by linarith
  have hfac : 4 * Ii / (3 * me * vp ^ 2) = 8 / (3 * u) := by
    dsimp only [u]; field_simp [hme.ne', hIi.ne', hvp]; ring
  rw [hfac]
  calc
    (8 / (3 * u)) * Real.log u ≤ (8 / (3 * u)) * (u / Real.exp 1) :=
      mul_le_mul_of_nonneg_left hlog_u (by positivity)
    _ = 8 / (3 * Real.exp 1) := by field_simp [hu.ne', (Real.exp_pos 1).ne']

/-- Uniform upper bound on `williamsStraggling` independent of energy $E$ and ionization energies
$I_i$, using $\frac{\ln u}{u} \le e^{-1}$. -/
theorem williamsStraggling_le {eps0 eCharge me : ℝ} {N : TissueElement → SpaceVec → ℝ}
    {I : TissueElement → ℝ} {vp : ℝ → ℝ} {E : ℝ} {r : SpaceVec}
    (hme : 0 < me) (hNnn : ∀ i, 0 ≤ N i r) (hIpos : ∀ i, 0 < I i) (hvp : vp E ≠ 0) :
    williamsStraggling eps0 eCharge me N I vp E r ≤
      ∑ i : TissueElement,
        (1 / (4 * π * eps0) ^ 2) * N i r * (4 * π * eCharge ^ 4 * (atomicNumber i : ℝ)) *
          (8 / (3 * Real.exp 1)) := by
  rw [williamsStraggling_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [williamsElementStraggling_def]
  refine mul_le_mul_of_nonneg_left (williams_bracket_le hme (hIpos i) hvp) ?_
  have he4 : 0 ≤ eCharge ^ 4 := by positivity
  have hZi : (0 : ℝ) ≤ (atomicNumber i : ℝ) := Nat.cast_nonneg _
  have hNi : 0 ≤ N i r := hNnn i
  positivity

/-- Molière corrected screening parameter
$\chi_{\alpha; i} = \chi_{0; i}^2 (1.13 + 3.76 a_i^2)$. -/
def moliereScreeningParam (alpha me c p vp Z : ℝ) : ℝ :=
  ((1.13 : ℝ) * alpha * Z ^ (1 / 3 : ℝ) * me * c / p) ^ 2 *
    (1.13 + 3.76 * (Z * alpha / (vp / c)) ^ 2)

lemma moliereScreeningParam_def (alpha me c p vp Z : ℝ) :
    moliereScreeningParam alpha me c p vp Z =
      ((1.13 : ℝ) * alpha * Z ^ (1 / 3 : ℝ) * me * c / p) ^ 2 *
        (1.13 + 3.76 * (Z * alpha / (vp / c)) ^ 2) := rfl

/-- Strict positivity of `moliereScreeningParam` for positive physical parameters. -/
theorem moliereScreeningParam_pos {alpha me c p vp Z : ℝ}
    (ha : 0 < alpha) (hme : 0 < me) (hc : 0 < c) (hp : 0 < p) (hvp : 0 < vp) (hZ : 0 < Z) :
    0 < moliereScreeningParam alpha me c p vp Z := by
  rw [moliereScreeningParam_def]
  have hz : 0 < Z ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hZ _
  have hchi0 : 0 < ((1.13 : ℝ) * alpha * Z ^ (1 / 3 : ℝ) * me * c / p) ^ 2 := by positivity
  have hborn : 0 < Z * alpha / (vp / c) := div_pos (mul_pos hZ ha) (div_pos hvp hc)
  have hfac : 0 < 1.13 + 3.76 * (Z * alpha / (vp / c)) ^ 2 := by positivity
  exact mul_pos hchi0 hfac

/-- Center-of-mass to laboratory frame conversion factor
$\tau_{\mathrm{lab}}(r, \mu_0) = \frac{(1 + 2\mu_0 r + r^2)^{3/2}}{1 + \mu_0 r}$
where $r = m_p / m_i$. -/
def comToLabFactor (massRatio μ₀ : ℝ) : ℝ :=
  ((1 + 2 * μ₀ * massRatio + massRatio ^ 2) ^ (3 / 2 : ℝ)) / (1 + μ₀ * massRatio)

lemma comToLabFactor_def (massRatio μ₀ : ℝ) :
    comToLabFactor massRatio μ₀ =
      ((1 + 2 * μ₀ * massRatio + massRatio ^ 2) ^ (3 / 2 : ℝ)) / (1 + μ₀ * massRatio) := rfl

/-- Single-element Molière differential elastic scattering cross section. -/
def moliereElementXS (massRatio Ni alpha k chiAlpha μ₀ : ℝ) : ℝ :=
  comToLabFactor massRatio μ₀ * (4 * Ni * alpha ^ 2 / (k ^ 2 * (1 - μ₀ + chiAlpha)))

lemma moliereElementXS_def (massRatio Ni alpha k chiAlpha μ₀ : ℝ) :
    moliereElementXS massRatio Ni alpha k chiAlpha μ₀ =
      comToLabFactor massRatio μ₀ * (4 * Ni * alpha ^ 2 / (k ^ 2 * (1 - μ₀ + chiAlpha))) := rfl

/-- Macroscopic Molière differential elastic scattering cross section summed over `TissueElement`
using the repaired mass ratio $m_p / m_i = A_i^{-1}$. -/
def moliereScatteringXS (alpha me c hbar : ℝ) (N : TissueElement → SpaceVec → ℝ)
    (p vp : ℝ → ℝ) (E : ℝ) (r : SpaceVec) (μ₀ : ℝ) : ℝ :=
  ∑ i : TissueElement,
    moliereElementXS ((massNumber i : ℝ)⁻¹) (N i r) alpha (p E / hbar)
      (moliereScreeningParam alpha me c (p E) (vp E) (atomicNumber i)) μ₀

lemma moliereScatteringXS_def (alpha me c hbar : ℝ) (N : TissueElement → SpaceVec → ℝ)
    (p vp : ℝ → ℝ) (E : ℝ) (r : SpaceVec) (μ₀ : ℝ) :
    moliereScatteringXS alpha me c hbar N p vp E r μ₀ =
      ∑ i : TissueElement,
        moliereElementXS ((massNumber i : ℝ)⁻¹) (N i r) alpha (p E / hbar)
          (moliereScreeningParam alpha me c (p E) (vp E) (atomicNumber i)) μ₀ := rfl

/-- **Erratum 2 counterexample**: setting the mass ratio to $A_i$ (`massNumber i`) rather than
$A_i^{-1}$ causes the denominator $1 + \mu_0 A_i$ to vanish inside $(-1, 1)$ and makes
`comToLabFactor (massNumber i) μ₀` strictly negative on $(-1, -1/A_i)$ for every element
$i \neq \mathrm{H}$. -/
theorem comToLabFactor_paperMassRatio_singularity_and_negativity {i : TissueElement}
    (hi : i ≠ .H) :
    (-1 / (massNumber i : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (1 + (-1 / (massNumber i : ℝ)) * (massNumber i : ℝ) = 0) ∧
    (∀ μ₀ ∈ Set.Ioo (-1 : ℝ) (-1 / (massNumber i : ℝ)),
      comToLabFactor (massNumber i : ℝ) μ₀ < 0) := by
  have hA2 : (2 : ℝ) ≤ (massNumber i : ℝ) := by exact_mod_cast two_le_massNumber_of_ne_H hi
  have hApos : (0 : ℝ) < (massNumber i : ℝ) := by linarith
  have hmem : -1 / (massNumber i : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [neg_div, neg_lt_neg_iff, div_lt_one hApos]; linarith
    · rw [neg_div]; linarith [div_pos one_pos hApos]
  refine ⟨hmem, by field_simp [hApos.ne']; ring, fun μ₀ hμ₀ ↦ ?_⟩
  rw [comToLabFactor_def]
  have hden : 1 + μ₀ * (massNumber i : ℝ) < 0 := by
    have hlt : μ₀ * (massNumber i : ℝ) < (-1 / (massNumber i : ℝ)) * (massNumber i : ℝ) :=
      mul_lt_mul_of_pos_right hμ₀.2 hApos
    have hcancel : (-1 / (massNumber i : ℝ)) * (massNumber i : ℝ) = -1 := by
      field_simp [hApos.ne']
    linarith
  have hnum_base : 0 < 1 + 2 * μ₀ * (massNumber i : ℝ) + (massNumber i : ℝ) ^ 2 := by
    have h1 : 0 < 1 - μ₀ ^ 2 := by nlinarith [hμ₀.1, hmem.2, hμ₀.2]
    nlinarith [sq_nonneg ((massNumber i : ℝ) + μ₀)]
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hnum_base _) hden

/-- Concrete Carbon-12 witness for Erratum 2: at $\mu_0 = -1/2$, the printed mass ratio $A_C = 12$
yields a strictly negative COM-to-Lab factor. -/
theorem comToLabFactor_paperMassRatio_C_neg_at_neg_half :
    comToLabFactor (massNumber .C : ℝ) (-1 / 2) < 0 :=
  (comToLabFactor_paperMassRatio_singularity_and_negativity (i := .C) (by decide)).2.2
    (-1 / 2) ⟨by norm_num, by norm_num [massNumber_C]⟩

private lemma comToLab_den_pos_of_lt_one {massRatio : ℝ} (hr0 : 0 ≤ massRatio)
    (hr1 : massRatio < 1) {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + μ₀ * massRatio := by nlinarith [hμ.1, hμ.2]

private lemma comToLab_num_pos_of_lt_one {massRatio : ℝ} (hr0 : 0 ≤ massRatio)
    (hr1 : massRatio < 1) {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + 2 * μ₀ * massRatio + massRatio ^ 2 := by
  nlinarith [hμ.1, hμ.2, sq_nonneg (1 - massRatio)]

/-- Strict positivity of `comToLabFactor` on $[-1, 1]$ whenever $0 \le \text{massRatio} < 1$. -/
theorem comToLabFactor_pos_of_lt_one {massRatio : ℝ} (hr0 : 0 ≤ massRatio) (hr1 : massRatio < 1)
    {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) : 0 < comToLabFactor massRatio μ₀ := by
  rw [comToLabFactor_def]
  exact div_pos (Real.rpow_pos_of_pos (comToLab_num_pos_of_lt_one hr0 hr1 hμ) _)
    (comToLab_den_pos_of_lt_one hr0 hr1 hμ)

/-- Continuity of `comToLabFactor` on $[-1, 1]$ whenever $0 \le \text{massRatio} < 1$. -/
theorem continuousOn_comToLabFactor_of_lt_one {massRatio : ℝ}
    (hr0 : 0 ≤ massRatio) (hr1 : massRatio < 1) :
    ContinuousOn (comToLabFactor massRatio) (Set.Icc (-1) 1) := by
  rw [show comToLabFactor massRatio = fun μ₀ ↦
      ((1 + 2 * μ₀ * massRatio + massRatio ^ 2) ^ (3 / 2 : ℝ)) / (1 + μ₀ * massRatio) from
    funext (comToLabFactor_def massRatio)]
  refine ContinuousOn.div ?_ (by fun_prop) fun μ₀ hμ ↦
    (comToLab_den_pos_of_lt_one hr0 hr1 hμ).ne'
  refine ContinuousOn.rpow_const (by fun_prop) fun μ₀ hμ ↦
    Or.inl (comToLab_num_pos_of_lt_one hr0 hr1 hμ).ne'

/-- Repaired COM-to-Lab mass ratio $A_i^{-1}$ gives strict positivity and continuity on $[-1, 1]$
for every non-hydrogen element $i \neq \mathrm{H}$. -/
theorem comToLabFactor_repaired_pos_and_continuousOn {i : TissueElement} (hi : i ≠ .H) :
    (∀ μ₀ ∈ Set.Icc (-1 : ℝ) 1, 0 < comToLabFactor ((massNumber i : ℝ)⁻¹) μ₀) ∧
    ContinuousOn (comToLabFactor ((massNumber i : ℝ)⁻¹)) (Set.Icc (-1) 1) := by
  have hA2 : (2 : ℝ) ≤ (massNumber i : ℝ) := by exact_mod_cast two_le_massNumber_of_ne_H hi
  have hr0 : 0 ≤ (massNumber i : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : (massNumber i : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨fun μ₀ hμ ↦ comToLabFactor_pos_of_lt_one hr0 hr1 hμ,
    continuousOn_comToLabFactor_of_lt_one hr0 hr1⟩

/-- Strict positivity of `comToLabFactor 1` (hydrogen target) on $(-1, 1]$. -/
theorem comToLabFactor_one_pos {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Ioc (-1 : ℝ) 1) :
    0 < comToLabFactor 1 μ₀ := by
  rw [comToLabFactor_def]
  have h1 : 0 < 1 + μ₀ := by linarith [hμ.1]
  have hnum : 0 < 1 + 2 * μ₀ * 1 + 1 ^ 2 := by linarith
  exact div_pos (Real.rpow_pos_of_pos hnum _) (by linarith)

/-- Strict positivity of `moliereElementXS` on $[-1, 1]$ when $0 \le \text{massRatio} < 1$ and
parameters are positive. -/
theorem moliereElementXS_pos_of_lt_one {massRatio Ni alpha k chiAlpha : ℝ}
    (hr0 : 0 ≤ massRatio) (hr1 : massRatio < 1) (hNi : 0 < Ni) (ha : alpha ≠ 0) (hk : k ≠ 0)
    (hchi : 0 < chiAlpha) {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < moliereElementXS massRatio Ni alpha k chiAlpha μ₀ := by
  rw [moliereElementXS_def]
  have hden : 0 < k ^ 2 * (1 - μ₀ + chiAlpha) :=
    mul_pos (sq_pos_of_ne_zero hk) (by linarith [hμ.2, hchi])
  exact mul_pos (comToLabFactor_pos_of_lt_one hr0 hr1 hμ) (div_pos (by positivity) hden)

/-- Strict positivity of the hydrogen (`massRatio = 1`) Molière element cross section on
$(-1, 1]$. -/
theorem moliereElementXS_H_pos {Ni alpha k chiAlpha : ℝ}
    (hNi : 0 < Ni) (ha : alpha ≠ 0) (hk : k ≠ 0) (hchi : 0 < chiAlpha)
    {μ₀ : ℝ} (hμ : μ₀ ∈ Set.Ioc (-1 : ℝ) 1) :
    0 < moliereElementXS 1 Ni alpha k chiAlpha μ₀ := by
  rw [moliereElementXS_def]
  have hden : 0 < k ^ 2 * (1 - μ₀ + chiAlpha) :=
    mul_pos (sq_pos_of_ne_zero hk) (by linarith [hμ.2, hchi])
  exact mul_pos (comToLabFactor_one_pos hμ) (div_pos (by positivity) hden)

/-- Continuity of `moliereElementXS` on $[-1, 1]$ for $0 \le \text{massRatio} < 1$, $k \ne 0$, and
$\chi_\alpha > 0$. -/
theorem continuousOn_moliereElementXS_of_lt_one {massRatio Ni alpha k chiAlpha : ℝ}
    (hr0 : 0 ≤ massRatio) (hr1 : massRatio < 1) (hk : k ≠ 0) (hchi : 0 < chiAlpha) :
    ContinuousOn (moliereElementXS massRatio Ni alpha k chiAlpha) (Set.Icc (-1) 1) := by
  rw [show moliereElementXS massRatio Ni alpha k chiAlpha = fun μ₀ ↦
      comToLabFactor massRatio μ₀ * (4 * Ni * alpha ^ 2 / (k ^ 2 * (1 - μ₀ + chiAlpha))) from
    funext (moliereElementXS_def massRatio Ni alpha k chiAlpha)]
  refine (continuousOn_comToLabFactor_of_lt_one hr0 hr1).mul ?_
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun μ₀ hμ ↦ ?_
  exact (mul_pos (sq_pos_of_ne_zero hk) (by linarith [hμ.2, hchi])).ne'

/-- Interval integrability of `moliereElementXS` on $[-1, 1]$ for $0 < \text{massRatio} < 1$. -/
theorem intervalIntegrable_moliereElementXS {massRatio Ni alpha k chiAlpha : ℝ}
    (hr0 : 0 < massRatio) (hr1 : massRatio < 1) (hk : k ≠ 0) (hchi : 0 < chiAlpha) :
    IntervalIntegrable (moliereElementXS massRatio Ni alpha k chiAlpha) volume (-1) 1 :=
  (continuousOn_moliereElementXS_of_lt_one hr0.le hr1 hk hchi).intervalIntegrable_of_Icc
    (by norm_num)

/-- Interval integrability of the hydrogen (`massRatio = 1`) Molière cross section on $[-1, 1]$. -/
theorem intervalIntegrable_moliereElementXS_one {Ni alpha k chiAlpha : ℝ}
    (hk : k ≠ 0) (hchi : 0 < chiAlpha) :
    IntervalIntegrable (moliereElementXS 1 Ni alpha k chiAlpha) volume (-1) 1 := by
  let g : ℝ → ℝ := fun μ₀ ↦
    2 * Real.sqrt 2 * Real.sqrt (1 + μ₀) * (4 * Ni * alpha ^ 2 / (k ^ 2 * (1 - μ₀ + chiAlpha)))
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) := by
    dsimp only [g]
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun μ₀ hμ ↦
      (mul_pos (sq_pos_of_ne_zero hk) (by linarith [hμ.2, hchi])).ne'
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hg_int ⊢
  refine hg_int.congr_fun (fun μ₀ hμ₀ ↦ ?_) measurableSet_Ioc
  have hx : 0 < 1 + μ₀ := by linarith [hμ₀.1]
  have hcom : comToLabFactor 1 μ₀ = 2 * Real.sqrt 2 * Real.sqrt (1 + μ₀) := by
    rw [comToLabFactor_def]
    have hnum : 1 + 2 * μ₀ * 1 + 1 ^ 2 = 2 * (1 + μ₀) := by ring
    have hden : 1 + μ₀ * 1 = 1 + μ₀ := by ring
    rw [hnum, hden, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hx.ne']
  dsimp only [g]; rw [moliereElementXS_def, hcom]

/-- Interval integrability of the full 12-element `moliereScatteringXS` on $[-1, 1]$. -/
theorem intervalIntegrable_moliereScatteringXS {alpha me c hbar : ℝ}
    {N : TissueElement → SpaceVec → ℝ} {p vp : ℝ → ℝ} {E : ℝ} {r : SpaceVec}
    (ha : 0 < alpha) (hme : 0 < me) (hc : 0 < c) (hhbar : hbar ≠ 0)
    (hp : 0 < p E) (hvp : 0 < vp E) :
    IntervalIntegrable (moliereScatteringXS alpha me c hbar N p vp E r) volume (-1) 1 := by
  have hsum : moliereScatteringXS alpha me c hbar N p vp E r =
      ∑ i : TissueElement, fun μ₀ ↦ moliereElementXS ((massNumber i : ℝ)⁻¹) (N i r) alpha
        (p E / hbar) (moliereScreeningParam alpha me c (p E) (vp E) (atomicNumber i)) μ₀ := by
    ext μ₀; simp [moliereScatteringXS_def]
  rw [hsum]
  refine IntervalIntegrable.sum (Finset.univ : Finset TissueElement) fun i _ ↦ ?_
  have hchi : 0 < moliereScreeningParam alpha me c (p E) (vp E) (atomicNumber i) :=
    moliereScreeningParam_pos ha hme hc hp hvp (Nat.cast_pos.mpr (atomicNumber_pos i))
  have hk : p E / hbar ≠ 0 := div_ne_zero hp.ne' hhbar
  by_cases hi : i = .H
  · subst hi; simp only [massNumber_H, Nat.cast_one, inv_one]
    exact intervalIntegrable_moliereElementXS_one hk hchi
  · have hA2 : (2 : ℝ) ≤ (massNumber i : ℝ) := by exact_mod_cast two_le_massNumber_of_ne_H hi
    exact intervalIntegrable_moliereElementXS (inv_pos.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ (by linarith)) hk hchi

/-! ### Section 6: Joint intended-domain non-vacuity witness -/

/-- Explicit water-carbon tissue composition weights ($1/2$ H, $1/4$ C, $1/4$ O). -/
def waterCarbonWeight : TissueElement → ℝ
  | .H => 1 / 2 | .C => 1 / 4 | .O => 1 / 4 | _ => 0

lemma waterCarbonWeight_nonneg (i : TissueElement) : 0 ≤ waterCarbonWeight i := by
  cases i <;> norm_num [waterCarbonWeight]

lemma sum_waterCarbonWeight : ∑ i : TissueElement, waterCarbonWeight i = 1 := by
  have huniv : (Finset.univ : Finset TissueElement) =
      {.H, .C, .N, .O, .Na, .Mg, .P, .S, .Cl, .Ar, .K, .Ca} := by
    ext x; cases x <;> simp
  rw [huniv]; simp [waterCarbonWeight]; norm_num

/-- Multi-element Molière scattering cross section for the water-carbon tissue witness. -/
def waterCarbonXS (E : ℝ) (r : SpaceVec) (μ₀ : ℝ) : ℝ :=
  moliereScatteringXS 1 1 2 1 (fun i _ ↦ waterCarbonWeight i) id id E r μ₀

/-- **Joint intended-domain non-vacuity witness**: on $[1, 2]$ with the multi-element
water-carbon tissue mixture (`H`, `C`, `O`), stopping power $S(E, r) = E^2$, Williams
straggling $T_{\mathrm{W}}$, PDE straggling $T(E, r) = E(10 - E^2)$, and Molière differential
cross section $\Sigma_s = \text{waterCarbonXS}$ are all strictly positive, $\Sigma_s$ is
interval-integrable with positive total cross section and transport coefficient, and
$\psi(E, r, \Omega) = E^{-1}$ satisfies both `IsContinuousCSDABoltzmannSol` and
`IsTransformedCSDABoltzmannSol`. -/
theorem waterCarbon_joint_nonvacuity :
    ∃ (S T : ℝ → SpaceVec → ℝ) (ψ : ℝ → SpaceVec → UnitSphere → ℝ),
      (∀ E ∈ Set.Icc (1 : ℝ) 2, ∀ r : SpaceVec, 0 < S E r ∧ 0 < T E r) ∧
      (∀ E ∈ Set.Icc (1 : ℝ) 2, ∀ r : SpaceVec,
        0 < williamsStraggling 1 1 1 (fun i _ ↦ waterCarbonWeight i) (fun _ ↦ 1 / 2) id E r) ∧
      (∀ E ∈ Set.Icc (1 : ℝ) 2, ∀ r : SpaceVec,
        (∀ μ₀ ∈ Set.Ioc (-1 : ℝ) 1, 0 < waterCarbonXS E r μ₀) ∧
        0 < boltzmannTotalXS (waterCarbonXS E r) ∧
        0 < fpTransportCoeff (waterCarbonXS E r)) ∧
      IsContinuousCSDABoltzmannSol 1 2 S T (fun E r ↦ boltzmannCollision (waterCarbonXS E r)) ψ ∧
      IsTransformedCSDABoltzmannSol 1 2 S T (fun E r ↦ boltzmannCollision (waterCarbonXS E r))
        (rescaledFlux S ψ) := by
  let S : ℝ → SpaceVec → ℝ := fun E _ ↦ E ^ 2
  let T : ℝ → SpaceVec → ℝ := fun E _ ↦ E * (10 - E ^ 2)
  let ψ : ℝ → SpaceVec → UnitSphere → ℝ := fun E _ _ ↦ E⁻¹
  have hcont_sol : IsContinuousCSDABoltzmannSol 1 2 S T
      (fun E r ↦ boltzmannCollision (waterCarbonXS E r)) ψ := by
    refine ⟨by norm_num, fun E hE _ ↦ pow_pos (by linarith [hE.1]) 2,
      fun E hE _ _ ↦ (contDiffAt_id.inv (by linarith [hE.1] : E ≠ 0)),
      fun _ _ _ _ ↦ differentiableAt_const _, fun E hE r Ω ↦ ?_⟩
    have hEpos : 0 < E := by linarith [hE.1]
    have hev_S : (fun e : ℝ ↦ S e r * ψ e r Ω) =ᶠ[𝓝 E] id := by
      filter_upwards [eventually_gt_nhds hEpos] with e he
      dsimp only [S, ψ, id]; field_simp [he.ne']
    have hev_T : (fun e : ℝ ↦ T e r * ψ e r Ω) =ᶠ[𝓝 E] (fun e : ℝ ↦ 10 - e ^ 2) := by
      filter_upwards [eventually_gt_nhds hEpos] with e he
      dsimp only [T, ψ]; field_simp [he.ne']
    have hspat : spatialDirectionalDeriv ψ E r Ω = 0 := by
      simp [spatialDirectionalDeriv_def, ψ]
    have hd1 : deriv (fun e : ℝ ↦ S e r * ψ e r Ω) E = 1 := by
      rw [hev_S.deriv_eq]; simp
    have hd2 : iteratedDeriv 2 (fun e : ℝ ↦ T e r * ψ e r Ω) E = -2 := by
      rw [hev_T.iteratedDeriv_eq 2, iteratedDeriv_two_sub_sq]
    have hint : IntervalIntegrable (waterCarbonXS E r) volume (-1) 1 :=
      intervalIntegrable_moliereScatteringXS one_pos one_pos (by norm_num) one_ne_zero hEpos hEpos
    have hcoll : boltzmannCollision (waterCarbonXS E r) (ψ E r) Ω = 0 :=
      boltzmannCollision_const hint E⁻¹ Ω
    change spatialDirectionalDeriv ψ E r Ω - deriv (fun e ↦ S e r * ψ e r Ω) E -
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun e ↦ T e r * ψ e r Ω) E =
      boltzmannCollision (waterCarbonXS E r) (ψ E r) Ω
    rw [hspat, hd1, hd2, hcoll]; ring
  refine ⟨S, T, ψ, ?_, ?_, ?_, hcont_sol,
    (isContinuousCSDABoltzmannSol_iff_transformed
      (fun _ _ _ ↦ (contDiffAt_id.pow 2)) (fun _ _ _ ↦ differentiableAt_const _)).mp hcont_sol⟩
  · intro E hE _
    have hEpos : 0 < E := by linarith [hE.1]
    exact ⟨pow_pos hEpos 2, mul_pos hEpos (by nlinarith [hE.1, hE.2])⟩
  · intro E hE r
    refine williamsStraggling_pos one_pos one_ne_zero one_pos waterCarbonWeight_nonneg
      ⟨.H, by norm_num [waterCarbonWeight]⟩ (fun _ ↦ by norm_num) fun _ ↦ ?_
    dsimp only [id]; nlinarith [hE.1]
  · intro E hE r
    have hEpos : 0 < E := by linarith [hE.1]
    have hint : IntervalIntegrable (waterCarbonXS E r) volume (-1) 1 :=
      intervalIntegrable_moliereScatteringXS one_pos one_pos (by norm_num) one_ne_zero hEpos hEpos
    have hpos_on : ∀ μ₀ ∈ Set.Ioc (-1 : ℝ) 1, 0 < waterCarbonXS E r μ₀ := by
      intro μ₀ hμ₀
      rw [waterCarbonXS, moliereScatteringXS_def]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨TissueElement.H, Finset.mem_univ TissueElement.H, ?_⟩
      · have hchi : 0 < moliereScreeningParam 1 1 2 (id E) (id E) (atomicNumber i) :=
          moliereScreeningParam_pos one_pos one_pos (by norm_num) hEpos hEpos
            (Nat.cast_pos.mpr (atomicNumber_pos i))
        by_cases hi : i = .H
        · subst hi; simp only [massNumber_H, Nat.cast_one, inv_one]
          exact (moliereElementXS_H_pos (by norm_num [waterCarbonWeight]) one_ne_zero
            (by simpa using hEpos.ne') hchi hμ₀).le
        · have hA2 : (2 : ℝ) ≤ (massNumber i : ℝ) := by
            exact_mod_cast two_le_massNumber_of_ne_H hi
          have hden : 0 < (id E / 1) ^ 2 * (1 - μ₀ + moliereScreeningParam 1 1 2 (id E) (id E)
              (atomicNumber i)) := mul_pos (sq_pos_of_ne_zero (by simpa using hEpos.ne'))
            (by linarith [hμ₀.2, hchi])
          rw [moliereElementXS_def]
          exact mul_nonneg (comToLabFactor_pos_of_lt_one (inv_nonneg.mpr (by linarith))
            (inv_lt_one_of_one_lt₀ (by linarith)) ⟨hμ₀.1.le, hμ₀.2⟩).le
            (div_nonneg (by have := waterCarbonWeight_nonneg i; positivity) hden.le)
      · have hchi : 0 < moliereScreeningParam 1 1 2 (id E) (id E) (atomicNumber .H) :=
          moliereScreeningParam_pos one_pos one_pos (by norm_num) hEpos hEpos
            (Nat.cast_pos.mpr (atomicNumber_pos .H))
        simp only [massNumber_H, Nat.cast_one, inv_one]
        exact moliereElementXS_H_pos (by norm_num [waterCarbonWeight]) one_ne_zero
          (by simpa using hEpos.ne') hchi hμ₀
    have htot : 0 < boltzmannTotalXS (waterCarbonXS E r) := by
      rw [boltzmannTotalXS_def]
      exact mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on hint
        (fun μ₀ hμ₀ ↦ hpos_on μ₀ ⟨hμ₀.1, hμ₀.2.le⟩) (by norm_num))
    have hfp : 0 < fpTransportCoeff (waterCarbonXS E r) := by
      rw [fpTransportCoeff_def]
      have hint_fp : IntervalIntegrable (fun μ₀ ↦ (1 - μ₀) * waterCarbonXS E r μ₀) volume (-1) 1 :=
        hint.continuousOn_mul (by fun_prop : Continuous fun μ₀ : ℝ ↦ 1 - μ₀).continuousOn
      exact mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on hint_fp
        (fun μ₀ hμ₀ ↦ mul_pos (sub_pos.mpr hμ₀.2) (hpos_on μ₀ ⟨hμ₀.1, hμ₀.2.le⟩)) (by norm_num))
    exact ⟨hpos_on, htot, hfp⟩

end Papers.arxiv_2508_04484
