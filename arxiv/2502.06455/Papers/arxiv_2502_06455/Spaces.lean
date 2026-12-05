module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer F. AlSohaim, Ricardo Ruiz-Baier,
   Segundo Villa-Fuentes, "Analysis of a finite element method for the
   Stokes--Poisson--Boltzmann equations", arXiv:2502.06455v2, https://arxiv.org/abs/2502.06455,
   DOI: https://doi.org/10.21914/anziamproc.v66.19580. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Function Spaces, Potential Box Constraint, and Electrolyte Charge Law

This module defines the canonical Sobolev and Lebesgue function spaces, the potential box
constraint `Φ = {φ ∈ Φ₀ : α ≤ φ ≤ β}`, the Sobolev `H¹(Ω) ↪ L⁴(Ω)` embedding predicate, the
boundedness predicate for the applied electric field `E ∈ L^∞(Ω; ℝ^n)`, and the nonlinear
electrolyte charge density law `κ(ψ) = k₀ sinh(k₁ ψ)` of the stationary
Stokes--Poisson--Boltzmann equations on a bounded open domain `Ω ⊆ ℝ^n`.

## Main declarations

- `Papers.arxiv_2502_06455.domainMeasure`, `Papers.arxiv_2502_06455.SobolevL2`,
  `Papers.arxiv_2502_06455.SobolevL2Vec`, `Papers.arxiv_2502_06455.SobolevH1`,
  `Papers.arxiv_2502_06455.potentialBoxSet`.
- `Papers.arxiv_2502_06455.HasSobolevL4Embedding`,
  `Papers.arxiv_2502_06455.IsBoundedElectricField`.
- `Papers.arxiv_2502_06455.ElectrolyteChargeLaw`,
  `Papers.arxiv_2502_06455.clampedSinhChargeLaw`,
  `Papers.arxiv_2502_06455.not_stronglyMonotone_of_unsigned_lipschitz`.

## Source correspondence

- `arv_forANZIAM_REVISED.tex` (`arXiv:2502.06455v2`):
  - Section 1 (eq. `(1.1)`): electrolyte charge function `ElectrolyteChargeLaw`,
    `clampedSinhChargeLaw`, electric field bound `IsBoundedElectricField`.
  - Section 2: spaces `SobolevL2`, `SobolevL2Vec`, `SobolevH1`, `potentialBoxSet`, and
    Sobolev `H¹(Ω) ↪ L⁴(Ω)` embedding `HasSobolevL4Embedding`.
  - Signed strong monotonicity `(κ(s₁) - κ(s₂)) * (s₁ - s₂) ≥ K̲ * (s₁ - s₂)^2` (used in
    eq. `(2.8)`) is required in `ElectrolyteChargeLaw.stronglyMonotone`, whereas Section 1
    writes the unsigned lower Lipschitz bound `|κ(s₁) - κ(s₂)| ≥ K̲ |s₁ - s₂|` (see
    `not_stronglyMonotone_of_unsigned_lipschitz`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2502_06455

/-! ### 1. Canonical Function Spaces and Potential Box Constraint -/

section Spaces

variable {n : ℕ}

/-- Restricted Lebesgue measure `volume.restrict Ω` on an open domain `Ω ⊆ ℝ^n`. -/
abbrev domainMeasure (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))

/-- Scalar Lebesgue space `Q = L²(Ω)` for pressure and potential source data. -/
abbrev SobolevL2 (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  Lp ℝ 2 (domainMeasure Ω)

/-- Vector-valued Lebesgue space `L²(Ω; ℝ^n)` with Euclidean `ℓ²`-product norm. -/
abbrev SobolevL2Vec (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  PiLp 2 (fun _ : Fin n ↦ SobolevL2 Ω)

/-- Scalar first-order Sobolev Hilbert space `H¹(Ω) = W^{1,2}(Ω)`. -/
abbrev SobolevH1 (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  TauCeti.W1p volume Ω 2

/-- The box-constrained electrostatic potential set
`Φ = {φ ∈ Φ₀ : α ≤ φ ≤ β a.e. in Ω}` inside a closed Dirichlet subspace `Φ₀ ≤ H¹(Ω)`. -/
@[expose] def potentialBoxSet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) (α β : ℝ) : Set Φ₀ :=
  {φ : Φ₀ | ∀ᵐ x ∂domainMeasure Ω,
    α ≤ TauCeti.W1p.value (φ : SobolevH1 Ω) x ∧ TauCeti.W1p.value (φ : SobolevH1 Ω) x ≤ β}

lemma potentialBoxSet_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) (α β : ℝ) :
    potentialBoxSet Φ₀ α β =
      {φ : Φ₀ | ∀ᵐ x ∂domainMeasure Ω,
        α ≤ TauCeti.W1p.value (φ : SobolevH1 Ω) x ∧ TauCeti.W1p.value (φ : SobolevH1 Ω) x ≤ β} :=
  rfl

@[simp, grind =]
lemma mem_potentialBoxSet_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} {α β : ℝ} {φ : Φ₀} :
    φ ∈ potentialBoxSet Φ₀ α β ↔
      ∀ᵐ x ∂domainMeasure Ω,
        α ≤ TauCeti.W1p.value (φ : SobolevH1 Ω) x ∧ TauCeti.W1p.value (φ : SobolevH1 Ω) x ≤ β :=
  Iff.rfl

/-- When `α ≤ 0 ≤ β`, the zero potential lies in `potentialBoxSet Φ₀ α β`. -/
theorem zero_mem_potentialBoxSet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    (0 : Φ₀) ∈ potentialBoxSet Φ₀ α β := by
  rw [mem_potentialBoxSet_iff]
  have hval0 : TauCeti.W1p.value (0 : SobolevH1 Ω) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hx
  rw [show (0 : Φ₀).1 = (0 : SobolevH1 Ω) from rfl, hval0, hx, Pi.zero_apply]
  exact ⟨hα, hβ⟩

/-- `potentialBoxSet Φ₀ α β` is nonempty whenever `α ≤ 0 ≤ β`. -/
theorem nonempty_potentialBoxSet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    (potentialBoxSet Φ₀ α β).Nonempty :=
  ⟨0, zero_mem_potentialBoxSet Φ₀ hα hβ⟩

/-- `potentialBoxSet Φ₀ α β` is convex in `Φ₀`. -/
theorem convex_potentialBoxSet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ₀ : Submodule ℝ (SobolevH1 Ω)) (α β : ℝ) :
    Convex ℝ (potentialBoxSet Φ₀ α β) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [mem_potentialBoxSet_iff] at hφ₁ hφ₂ ⊢
  have hadd := TauCeti.W1p.value_add_ae (a • (φ₁ : SobolevH1 Ω)) (b • (φ₂ : SobolevH1 Ω))
  have hsmul₁ := TauCeti.W1p.value_smul_ae a (φ₁ : SobolevH1 Ω)
  have hsmul₂ := TauCeti.W1p.value_smul_ae b (φ₂ : SobolevH1 Ω)
  filter_upwards [hφ₁, hφ₂, hadd, hsmul₁, hsmul₂] with x ⟨h₁l, h₁u⟩ ⟨h₂l, h₂u⟩ ha_eq hs₁ hs₂
  change α ≤ TauCeti.W1p.value (a • (φ₁ : SobolevH1 Ω) + b • (φ₂ : SobolevH1 Ω)) x ∧
    TauCeti.W1p.value (a • (φ₁ : SobolevH1 Ω) + b • (φ₂ : SobolevH1 Ω)) x ≤ β
  rw [ha_eq, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc α = (a + b) * α := by rw [hab, one_mul]
      _ = a * α + b * α := add_mul a b α
      _ ≤ a * TauCeti.W1p.value (φ₁ : SobolevH1 Ω) x +
            b * TauCeti.W1p.value (φ₂ : SobolevH1 Ω) x :=
          add_le_add (mul_le_mul_of_nonneg_left h₁l ha) (mul_le_mul_of_nonneg_left h₂l hb)
  · calc a * TauCeti.W1p.value (φ₁ : SobolevH1 Ω) x +
            b * TauCeti.W1p.value (φ₂ : SobolevH1 Ω) x ≤ a * β + b * β :=
          add_le_add (mul_le_mul_of_nonneg_left h₁u ha) (mul_le_mul_of_nonneg_left h₂u hb)
      _ = (a + b) * β := (add_mul a b β).symm
      _ = β := by rw [hab, one_mul]

/-- Sobolev `H¹(Ω) ↪ L⁴(Ω)` embedding predicate `‖φ‖_{L⁴(Ω)} ≤ C_Sob ‖φ‖_{1,Ω}` for all
`φ ∈ H¹(Ω)`. -/
@[expose] def HasSobolevL4Embedding (Ω : Opens (EuclideanSpace ℝ (Fin n))) (C_Sob : ℝ) : Prop :=
  0 < C_Sob ∧ ∀ φ : SobolevH1 Ω,
    MemLp (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω) ∧
    (eLpNorm (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω)).toReal ≤
      C_Sob * ‖φ‖

lemma hasSobolevL4Embedding_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (C_Sob : ℝ) :
    HasSobolevL4Embedding Ω C_Sob =
      (0 < C_Sob ∧ ∀ φ : SobolevH1 Ω,
        MemLp (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω) ∧
        (eLpNorm (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω)).toReal ≤
          C_Sob * ‖φ‖) :=
  rfl

@[simp, grind =]
lemma hasSobolevL4Embedding_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} {C_Sob : ℝ} :
    HasSobolevL4Embedding Ω C_Sob ↔
      0 < C_Sob ∧ ∀ φ : SobolevH1 Ω,
        MemLp (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω) ∧
        (eLpNorm (TauCeti.W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) 4 (domainMeasure Ω)).toReal ≤
          C_Sob * ‖φ‖ :=
  Iff.rfl

/-- Boundedness predicate for the externally applied electric field `E ∈ L^∞(Ω; ℝ^n)`. -/
@[expose] def IsBoundedElectricField (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (E_bar : ℝ) : Prop :=
  0 < E_bar ∧ AEStronglyMeasurable E (domainMeasure Ω) ∧
    ∀ᵐ x ∂domainMeasure Ω, ‖E x‖ ≤ E_bar

end Spaces

/-! ### 2. Electrolyte Charge Nonlinearity -/

section ChargeLaw

/-- Nonlinear electrolyte charge density law `κ : ℝ → ℝ` satisfying `κ(0) = 0`, global
Lipschitz continuity with constant `upperConst > 0`, and global strong monotonicity with constant
`lowerConst > 0`. -/
structure ElectrolyteChargeLaw where
  /-- Charge density function `κ(ψ)`. -/
  toFun : ℝ → ℝ
  /-- Zero charge at zero electrostatic potential (`κ(0) = 0`). -/
  map_zero' : toFun 0 = 0
  /-- Upper Lipschitz constant `K̄ > 0`. -/
  upperConst : ℝ
  /-- Lower strong-monotonicity constant `K̲ > 0`. -/
  lowerConst : ℝ
  /-- Positivity of the Lipschitz constant `K̄`. -/
  upperConst_pos : 0 < upperConst
  /-- Positivity of the monotonicity constant `K̲`. -/
  lowerConst_pos : 0 < lowerConst
  /-- Lipschitz continuity `|κ(s₁) - κ(s₂)| ≤ K̄ |s₁ - s₂|`. -/
  lipschitz : ∀ s₁ s₂ : ℝ, |toFun s₁ - toFun s₂| ≤ upperConst * |s₁ - s₂|
  /-- Strong monotonicity `(κ(s₁) - κ(s₂)) * (s₁ - s₂) ≥ K̲ * (s₁ - s₂)^2`. -/
  stronglyMonotone : ∀ s₁ s₂ : ℝ,
    lowerConst * (s₁ - s₂) ^ 2 ≤ (toFun s₁ - toFun s₂) * (s₁ - s₂)

instance : CoeFun ElectrolyteChargeLaw (fun _ ↦ ℝ → ℝ) where
  coe κ := κ.toFun

@[simp]
lemma ElectrolyteChargeLaw.map_zero (κ : ElectrolyteChargeLaw) : κ 0 = 0 :=
  κ.map_zero'

lemma ElectrolyteChargeLaw.abs_apply_le (κ : ElectrolyteChargeLaw) (s : ℝ) :
    |κ s| ≤ κ.upperConst * |s| := by
  simpa using κ.lipschitz s 0

lemma ElectrolyteChargeLaw.abs_sub_ge (κ : ElectrolyteChargeLaw) (s₁ s₂ : ℝ) :
    κ.lowerConst * |s₁ - s₂| ≤ |κ s₁ - κ s₂| := by
  by_cases h : s₁ = s₂
  · subst h; simp
  · have hpos : 0 < |s₁ - s₂| := abs_pos.mpr (sub_ne_zero.mpr h)
    have h1 : κ.lowerConst * |s₁ - s₂| ^ 2 ≤ |κ s₁ - κ s₂| * |s₁ - s₂| := by
      calc κ.lowerConst * |s₁ - s₂| ^ 2 = κ.lowerConst * (s₁ - s₂) ^ 2 := by rw [sq_abs]
        _ ≤ (κ s₁ - κ s₂) * (s₁ - s₂) := κ.stronglyMonotone s₁ s₂
        _ ≤ |(κ s₁ - κ s₂) * (s₁ - s₂)| := le_abs_self _
        _ = |κ s₁ - κ s₂| * |s₁ - s₂| := abs_mul _ _
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hpos

private def clampInterval (α β s : ℝ) : ℝ :=
  max α (min β s)

private lemma clampInterval_zero {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    clampInterval α β 0 = 0 := by
  simp [clampInterval, min_eq_right hβ, max_eq_right hα]

private lemma clampInterval_mem {α β : ℝ} (hαβ : α ≤ β) (s : ℝ) :
    clampInterval α β s ∈ Set.Icc α β :=
  ⟨le_max_left α _, max_le hαβ (min_le_left β s)⟩

private lemma clampInterval_eq_of_mem {α β s : ℝ} (hs : s ∈ Set.Icc α β) :
    clampInterval α β s = s := by
  simp [clampInterval, min_eq_right hs.2, max_eq_right hs.1]

private lemma abs_min_sub_min_le (β s₁ s₂ : ℝ) :
    |min β s₁ - min β s₂| ≤ |s₁ - s₂| := by
  rcases le_total s₁ β with h₁ | h₁ <;> rcases le_total s₂ β with h₂ | h₂
  · simp [min_eq_right h₁, min_eq_right h₂]
  · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_left h₁, min_eq_left h₂]

private lemma abs_max_sub_max_le (α x₁ x₂ : ℝ) :
    |max α x₁ - max α x₂| ≤ |x₁ - x₂| := by
  rcases le_total α x₁ with h₁ | h₁ <;> rcases le_total α x₂ with h₂ | h₂
  · simp [max_eq_right h₁, max_eq_right h₂]
  · rw [max_eq_right h₁, max_eq_left h₂, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h₁, max_eq_right h₂, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left h₁, max_eq_left h₂]

private lemma clampInterval_lipschitz (α β s₁ s₂ : ℝ) :
    |clampInterval α β s₁ - clampInterval α β s₂| ≤ |s₁ - s₂| :=
  (abs_max_sub_max_le α (min β s₁) (min β s₂)).trans (abs_min_sub_min_le β s₁ s₂)

private lemma clampInterval_monotone (α β : ℝ) :
    Monotone (clampInterval α β) :=
  fun _ _ hs ↦ max_le_max_left α (min_le_min_left β hs)

private lemma monotone_sinh_sub_linear {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) :
    Monotone (fun c : ℝ ↦ k₀ * Real.sinh (k₁ * c) - k₀ * k₁ * c) := by
  refine monotone_of_deriv_nonneg (by fun_prop) fun c ↦ ?_
  have hderiv : deriv (fun x : ℝ ↦ k₀ * Real.sinh (k₁ * x) - k₀ * k₁ * x) c =
      k₀ * k₁ * (Real.cosh (k₁ * c) - 1) := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ k₁ * x) k₁ c := by
      simpa using (hasDerivAt_id c).const_mul k₁
    have hd2 : HasDerivAt (fun x : ℝ ↦ k₀ * Real.sinh (k₁ * x))
        (k₀ * (Real.cosh (k₁ * c) * k₁)) c :=
      ((Real.hasDerivAt_sinh (k₁ * c)).comp c hd1).const_mul k₀
    have hd3 : HasDerivAt (fun x : ℝ ↦ k₀ * k₁ * x) (k₀ * k₁) c := by
      simpa using (hasDerivAt_id c).const_mul (k₀ * k₁)
    exact (HasDerivAt.deriv (hd2.sub hd3)).trans (by ring)
  rw [hderiv]
  have hcosh : 1 ≤ Real.cosh (k₁ * c) := Real.one_le_cosh _
  exact mul_nonneg (mul_nonneg hk₀.le hk₁.le) (sub_nonneg.mpr hcosh)

/-- Physical electrolyte charge density law `κ(s) = k₀ * sinh(k₁ * clamp_{[α, β]}(s))` extended
linearly with slope `k₀ * k₁` outside `[α, β]` so that it matches `k₀ * sinh(k₁ * s)` on `[α, β]`
and satisfies global Lipschitz continuity and global strong monotonicity for `k₀, k₁ > 0`. -/
def clampedSinhChargeLaw {k₀ k₁ α β : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hα : α ≤ 0) (hβ : 0 ≤ β) : ElectrolyteChargeLaw where
  toFun s := k₀ * Real.sinh (k₁ * clampInterval α β s) + k₀ * k₁ * (s - clampInterval α β s)
  map_zero' := by simp [clampInterval_zero hα hβ]
  upperConst := k₀ * k₁ * Real.cosh (k₁ * max |α| |β|) + k₀ * k₁
  lowerConst := k₀ * k₁
  upperConst_pos := by
    have : 0 < Real.cosh (k₁ * max |α| |β|) := Real.cosh_pos _
    positivity
  lowerConst_pos := mul_pos hk₀ hk₁
  lipschitz s₁ s₂ := by
    set c₁ := clampInterval α β s₁
    set c₂ := clampInterval α β s₂
    have hαβ : α ≤ β := hα.trans hβ
    have hc₁ : |k₁ * c₁| ≤ k₁ * max |α| |β| := by
      rw [abs_mul, abs_of_pos hk₁]
      refine mul_le_mul_of_nonneg_left ?_ hk₁.le
      obtain ⟨hlo, hhi⟩ := clampInterval_mem hαβ s₁
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le α]),
        le_trans hhi (le_trans (le_abs_self β) (le_max_right _ _))⟩
    have hc₂ : |k₁ * c₂| ≤ k₁ * max |α| |β| := by
      rw [abs_mul, abs_of_pos hk₁]
      refine mul_le_mul_of_nonneg_left ?_ hk₁.le
      obtain ⟨hlo, hhi⟩ := clampInterval_mem hαβ s₂
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le α]),
        le_trans hhi (le_trans (le_abs_self β) (le_max_right _ _))⟩
    have hsinh : |Real.sinh (k₁ * c₁) - Real.sinh (k₁ * c₂)| ≤
        Real.cosh (k₁ * max |α| |β|) * |k₁ * c₁ - k₁ * c₂| := by
      have hderiv : ∀ t ∈ Set.Icc (-(k₁ * max |α| |β|)) (k₁ * max |α| |β|),
          ‖deriv Real.sinh t‖ ≤ Real.cosh (k₁ * max |α| |β|) := by
        intro t ht
        rw [Real.deriv_sinh, Real.norm_of_nonneg (Real.cosh_pos t).le, Real.cosh_le_cosh]
        have hnonneg : 0 ≤ k₁ * max |α| |β| := by positivity
        exact abs_le.mpr ⟨by linarith [ht.1, abs_of_nonneg hnonneg],
          by linarith [ht.2, abs_of_nonneg hnonneg]⟩
      have hconv : Convex ℝ (Set.Icc (-(k₁ * max |α| |β|)) (k₁ * max |α| |β|)) := convex_Icc _ _
      have hmv := hconv.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ Real.differentiable_sinh.differentiableAt) hderiv
        (abs_le.mp hc₂) (abs_le.mp hc₁)
      simpa only [Real.norm_eq_abs] using hmv
    have hclip : |c₁ - c₂| ≤ |s₁ - s₂| := clampInterval_lipschitz α β s₁ s₂
    have hrem : |(s₁ - c₁) - (s₂ - c₂)| ≤ |s₁ - s₂| := by
      have hmono := clampInterval_monotone α β
      rcases le_total s₁ s₂ with hle | hle
      · have hcle : c₁ ≤ c₂ := hmono hle
        have hdiff : c₂ - c₁ ≤ s₂ - s₁ := by
          have := abs_sub_le_iff.mp hclip
          linarith [abs_of_nonpos (sub_nonpos.mpr hle)]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · have hcle : c₂ ≤ c₁ := hmono hle
        have hdiff : c₁ - c₂ ≤ s₁ - s₂ := by
          have := abs_sub_le_iff.mp hclip
          linarith [abs_of_nonneg (sub_nonneg.mpr hle)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
    have hsplit : (k₀ * Real.sinh (k₁ * c₁) + k₀ * k₁ * (s₁ - c₁)) -
        (k₀ * Real.sinh (k₁ * c₂) + k₀ * k₁ * (s₂ - c₂)) =
        k₀ * (Real.sinh (k₁ * c₁) - Real.sinh (k₁ * c₂)) + k₀ * k₁ * ((s₁ - c₁) - (s₂ - c₂)) := by
      ring
    rw [hsplit]
    calc |k₀ * (Real.sinh (k₁ * c₁) - Real.sinh (k₁ * c₂)) +
            k₀ * k₁ * ((s₁ - c₁) - (s₂ - c₂))|
        ≤ |k₀ * (Real.sinh (k₁ * c₁) - Real.sinh (k₁ * c₂))| +
            |k₀ * k₁ * ((s₁ - c₁) - (s₂ - c₂))| := abs_add_le _ _
      _ = k₀ * |Real.sinh (k₁ * c₁) - Real.sinh (k₁ * c₂)| +
            k₀ * k₁ * |(s₁ - c₁) - (s₂ - c₂)| := by
          rw [abs_mul, abs_of_pos hk₀, abs_mul, abs_of_pos (mul_pos hk₀ hk₁)]
      _ ≤ k₀ * (Real.cosh (k₁ * max |α| |β|) * |k₁ * c₁ - k₁ * c₂|) +
            k₀ * k₁ * |s₁ - s₂| := by gcongr
      _ = k₀ * Real.cosh (k₁ * max |α| |β|) * (k₁ * |c₁ - c₂|) + k₀ * k₁ * |s₁ - s₂| := by
          rw [← mul_sub, abs_mul, abs_of_pos hk₁]; ring
      _ ≤ k₀ * Real.cosh (k₁ * max |α| |β|) * (k₁ * |s₁ - s₂|) + k₀ * k₁ * |s₁ - s₂| := by
          gcongr
      _ = (k₀ * k₁ * Real.cosh (k₁ * max |α| |β|) + k₀ * k₁) * |s₁ - s₂| := by ring
  stronglyMonotone s₁ s₂ := by
    let f : ℝ → ℝ := fun c ↦ k₀ * Real.sinh (k₁ * c) - k₀ * k₁ * c
    have hf : Monotone (f ∘ clampInterval α β) :=
      (monotone_sinh_sub_linear hk₀ hk₁).comp (clampInterval_monotone α β)
    have hmon_prod : 0 ≤ (f (clampInterval α β s₁) - f (clampInterval α β s₂)) * (s₁ - s₂) := by
      rcases le_total s₁ s₂ with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hle)) (sub_nonpos.mpr hle)
      · exact mul_nonneg (sub_nonneg.mpr (hf hle)) (sub_nonneg.mpr hle)
    have hsplit :
        ((k₀ * Real.sinh (k₁ * clampInterval α β s₁) + k₀ * k₁ * (s₁ - clampInterval α β s₁)) -
          (k₀ * Real.sinh (k₁ * clampInterval α β s₂) + k₀ * k₁ * (s₂ - clampInterval α β s₂))) *
          (s₁ - s₂) =
        (f (clampInterval α β s₁) - f (clampInterval α β s₂)) * (s₁ - s₂) +
          k₀ * k₁ * (s₁ - s₂) ^ 2 := by
      dsimp [f]
      ring
    rw [hsplit]
    linarith

/-- On `[α, β]`, `clampedSinhChargeLaw` agrees identically with `s ↦ k₀ * Real.sinh (k₁ * s)`. -/
theorem clampedSinhChargeLaw_apply_of_mem {k₀ k₁ α β s : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hα : α ≤ 0) (hβ : 0 ≤ β) (hs : s ∈ Set.Icc α β) :
    clampedSinhChargeLaw hk₀ hk₁ hα hβ s = k₀ * Real.sinh (k₁ * s) := by
  change k₀ * Real.sinh (k₁ * clampInterval α β s) + k₀ * k₁ * (s - clampInterval α β s) =
    k₀ * Real.sinh (k₁ * s)
  rw [clampInterval_eq_of_mem hs]
  ring

/-- Counterexample for Section 1 (`arXiv:2502.06455v2`): the unsigned lower Lipschitz condition
`|κ(s₁) - κ(s₂)| ≥ K̲ |s₁ - s₂|` alone does not imply signed monotonicity
`(κ(s₁) - κ(s₂)) * (s₁ - s₂) ≥ K̲ * (s₁ - s₂)^2`, as witnessed by `κ(s) = -s`. -/
theorem not_stronglyMonotone_of_unsigned_lipschitz :
    ∃ (κ : ℝ → ℝ) (K_low : ℝ), 0 < K_low ∧ κ 0 = 0 ∧
      (∀ s₁ s₂ : ℝ, K_low * |s₁ - s₂| ≤ |κ s₁ - κ s₂|) ∧
      ¬ (∀ s₁ s₂ : ℝ, K_low * (s₁ - s₂) ^ 2 ≤ (κ s₁ - κ s₂) * (s₁ - s₂)) := by
  refine ⟨fun s ↦ -s, 1, zero_lt_one, by norm_num, ?_, ?_⟩
  · intro s₁ s₂
    have heq : -s₁ - -s₂ = -(s₁ - s₂) := by ring
    rw [heq, abs_neg, one_mul]
  · intro hmon
    have h1 := hmon 1 0
    norm_num at h1

end ChargeLaw

end Papers.arxiv_2502_06455
