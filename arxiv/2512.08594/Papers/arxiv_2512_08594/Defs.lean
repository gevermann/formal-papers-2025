module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Verhulst, "A conceptual model for
   growth by Capital-Education investments", arXiv:2512.08594v1 (2025-12-09),
   https://arxiv.org/abs/2512.08594v1. Original paper copyright (c) 2025 Ferdinand Verhulst,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the Capital–Education Growth Model (`arXiv:2512.08594v1`)

Foundational definitions and structural APIs for Ferdinand Verhulst,
*A conceptual model for growth by Capital-Education investments* (`arXiv:2512.08594v1`,
`Econmodel.tex`, 2025-12-09), formalized under standard Lean axioms.

## Main declarations

1. **Cobb–Douglas National Product and income accounting**:
   - `Papers.arxiv_2512_08594.cobbDouglasOutput`,
     `Papers.arxiv_2512_08594.capitalInvestment`,
     `Papers.arxiv_2512_08594.educationInvestment`,
     `Papers.arxiv_2512_08594.residualConsumption`,
     `Papers.arxiv_2512_08594.nationalIncome_accounting`.
2. **Basic planar Capital–Education ODE system**:
   - State space `ℝ × ℝ` in `(K, E)` coordinates (`p.1 = K`, `p.2 = E`) so that the Fréchet
     derivative of `Papers.arxiv_2512_08594.basicField` matches the linearized matrix
     `Papers.arxiv_2512_08594.basicJacobianMatrix` entry-for-entry.
   - `Papers.arxiv_2512_08594.posQuadrant`, `Papers.arxiv_2512_08594.isOpen_posQuadrant`,
     `Papers.arxiv_2512_08594.IsBasicEquilibrium`,
     `Papers.arxiv_2512_08594.equilEducation`, `Papers.arxiv_2512_08594.equilCapital`,
     `Papers.arxiv_2512_08594.equilPoint`, `Papers.arxiv_2512_08594.equilOutput`,
     `Papers.arxiv_2512_08594.basicJacobianMatrix`.
3. **Chaotic fluctuations and NE9 system**:
   - `Papers.arxiv_2512_08594.modulatedBasicField`,
     `Papers.arxiv_2512_08594.ne9FieldWithParam`, `Papers.arxiv_2512_08594.ne9Field`,
     `Papers.arxiv_2512_08594.ne9Init`, `Papers.arxiv_2512_08594.timeAverage`.
4. **Controlled consumption 3D system**:
   - State space `Fin 3 → ℝ` in `(K, E, s_r)` coordinates (`u 0 = K`, `u 1 = E`, `u 2 = s_r`).
   - `Papers.arxiv_2512_08594.posStateDomain`,
     `Papers.arxiv_2512_08594.isOpen_posStateDomain`,
     `Papers.arxiv_2512_08594.consumptionControlRate`,
     `Papers.arxiv_2512_08594.controlledField`,
     `Papers.arxiv_2512_08594.IsControlledEquilibrium`,
     `Papers.arxiv_2512_08594.controlledEquilSR`,
     `Papers.arxiv_2512_08594.controlledEquilState`,
     `Papers.arxiv_2512_08594.controlledEquilOutput`,
     `Papers.arxiv_2512_08594.controlledEquilConsumption`,
     `Papers.arxiv_2512_08594.controlledJacobianMatrix`.
5. **Benchmark numerical parameters**:
   - `Papers.arxiv_2512_08594.benchmarkAlpha`, `Papers.arxiv_2512_08594.benchmarkBeta`,
     `Papers.arxiv_2512_08594.benchmarkSK`, `Papers.arxiv_2512_08594.benchmarkDeltaK`,
     `Papers.arxiv_2512_08594.benchmarkSR`, `Papers.arxiv_2512_08594.benchmarkDeltaR`,
     `Papers.arxiv_2512_08594.benchmarkInitPoint`.

## Source correspondence

Corresponds to `arXiv:2512.08594v1` (`Econmodel.tex`, 2025-12-09):
* Eq. `(1)` and `\label{invest}`, `\label{CB}` (lines 180–198): `cobbDouglasOutput`,
  `capitalInvestment`, `educationInvestment`, `residualConsumption`, `nationalIncome_accounting`.
* `\label{sys1}`, `\label{lincrit}` (lines 238–287):
  `posQuadrant`, `basicField`, `IsBasicEquilibrium`, `equilEducation`, `equilCapital`,
  `equilPoint`, `equilOutput`, `basicJacobianMatrix`.
* `\label{sys1chaos}`, `\label{average}` (lines 391–407): `modulatedBasicField`,
  `ne9FieldWithParam`, `ne9Field`, `ne9Init`, `timeAverage`.
* `\label{control}`, `\label{pcrit}` (lines 460–499):
  `posStateDomain`, `consumptionControlRate`, `controlledField`, `IsControlledEquilibrium`,
  `controlledEquilSR`, `controlledEquilState`, `controlledEquilOutput`,
  `controlledEquilConsumption`, `controlledJacobianMatrix`.
* Benchmark parameter values (lines 202–203, 211, 329, 426–427): `benchmarkAlpha`, `benchmarkBeta`,
  `benchmarkSK`, `benchmarkDeltaK`, `benchmarkSR`, `benchmarkDeltaR`, `benchmarkInitPoint`.

## Formalization Notes

None in the model definitions; see `README.md#formalization-notes` for two numerical benchmark notes
in downstream
modules (`EducationEffectiveness` and `ConsumptionControl`).
-/

public section

namespace Papers.arxiv_2512_08594

/-! ### 1. Cobb–Douglas National Product and income accounting -/

/-- Generalized Cobb–Douglas production function `Y = E ^ α * K ^ β` expressing National
Product in terms of education/research `E` and physical capital `K` with elasticities `α, β`. -/
noncomputable def cobbDouglasOutput (α β E K : ℝ) : ℝ := E ^ α * K ^ β

theorem cobbDouglasOutput_def (α β E K : ℝ) :
    cobbDouglasOutput α β E K = E ^ α * K ^ β := by rfl

@[simp, grind =]
theorem cobbDouglasOutput_zero_left {α β K : ℝ} (hα : 0 < α) :
    cobbDouglasOutput α β 0 K = 0 := by
  rw [cobbDouglasOutput_def, Real.zero_rpow hα.ne', zero_mul]

@[simp, grind =]
theorem cobbDouglasOutput_zero_right {α β E : ℝ} (hβ : 0 < β) :
    cobbDouglasOutput α β E 0 = 0 := by
  rw [cobbDouglasOutput_def, Real.zero_rpow hβ.ne', mul_zero]

@[simp, grind =]
theorem cobbDouglasOutput_one_one (α β : ℝ) :
    cobbDouglasOutput α β 1 1 = 1 := by
  rw [cobbDouglasOutput_def, Real.one_rpow, Real.one_rpow, mul_one]

/-- The Cobb–Douglas output is strictly positive whenever both `E` and `K` are strictly
positive. -/
theorem cobbDouglasOutput_pos {α β E K : ℝ} (hE : 0 < E) (hK : 0 < K) :
    0 < cobbDouglasOutput α β E K := by
  rw [cobbDouglasOutput_def]
  exact mul_pos (Real.rpow_pos_of_pos hE α) (Real.rpow_pos_of_pos hK β)

/-- The Cobb–Douglas output is nonnegative whenever both `E` and `K` are nonnegative. -/
theorem cobbDouglasOutput_nonneg {α β E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) :
    0 ≤ cobbDouglasOutput α β E K := by
  rw [cobbDouglasOutput_def]
  exact mul_nonneg (Real.rpow_nonneg hE α) (Real.rpow_nonneg hK β)

/-- Scaling both inputs by `c ≥ 0` scales the Cobb–Douglas output by `c ^ (α + β)` whenever
`α + β ≠ 0` (guarding `0 ^ 0` against `0 ^ α * 0 ^ β`). -/
theorem cobbDouglasOutput_smul {α β c E K : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hαβ : α + β ≠ 0) :
    cobbDouglasOutput α β (c * E) (c * K) =
      c ^ (α + β) * cobbDouglasOutput α β E K := by
  rw [cobbDouglasOutput_def, cobbDouglasOutput_def, Real.mul_rpow hc hE,
    Real.mul_rpow hc hK, Real.rpow_add' hc hαβ]
  ring

/-- Scaling both inputs by `c > 0` scales the Cobb–Douglas output by `c ^ (α + β)`. -/
theorem cobbDouglasOutput_smul_of_pos {α β c E K : ℝ} (hc : 0 < c) (hE : 0 ≤ E) (hK : 0 ≤ K) :
    cobbDouglasOutput α β (c * E) (c * K) =
      c ^ (α + β) * cobbDouglasOutput α β E K := by
  rw [cobbDouglasOutput_def, cobbDouglasOutput_def, Real.mul_rpow hc.le hE,
    Real.mul_rpow hc.le hK, Real.rpow_add hc]
  ring

/-- Capital investment `I_k = s_k * Y` as a fraction `s_k` of National Product `Y`. -/
noncomputable def capitalInvestment (sK Y : ℝ) : ℝ := sK * Y

theorem capitalInvestment_def (sK Y : ℝ) : capitalInvestment sK Y = sK * Y := by rfl

@[simp, grind =]
theorem capitalInvestment_zero_left (Y : ℝ) : capitalInvestment 0 Y = 0 := by
  rw [capitalInvestment_def, zero_mul]

@[simp, grind =]
theorem capitalInvestment_zero_right (sK : ℝ) : capitalInvestment sK 0 = 0 := by
  rw [capitalInvestment_def, mul_zero]

/-- Education and research investment `I_r = s_r * Y` as a fraction `s_r` of National Product
`Y`. -/
noncomputable def educationInvestment (sR Y : ℝ) : ℝ := sR * Y

theorem educationInvestment_def (sR Y : ℝ) : educationInvestment sR Y = sR * Y := by rfl

@[simp, grind =]
theorem educationInvestment_zero_left (Y : ℝ) : educationInvestment 0 Y = 0 := by
  rw [educationInvestment_def, zero_mul]

@[simp, grind =]
theorem educationInvestment_zero_right (sR : ℝ) : educationInvestment sR 0 = 0 := by
  rw [educationInvestment_def, mul_zero]

/-- Residual consumption `C = (1 - s_k - s_r) * Y` satisfying the National Income accounting
identity `Y = C + I_k + I_r`. -/
noncomputable def residualConsumption (sK sR Y : ℝ) : ℝ := (1 - sK - sR) * Y

theorem residualConsumption_def (sK sR Y : ℝ) :
    residualConsumption sK sR Y = (1 - sK - sR) * Y := by rfl

@[simp, grind =]
theorem residualConsumption_zero_right (sK sR : ℝ) : residualConsumption sK sR 0 = 0 := by
  rw [residualConsumption_def, mul_zero]

/-- National Income conservation law `C + I_k + I_r = Y`. -/
theorem nationalIncome_accounting (sK sR Y : ℝ) :
    residualConsumption sK sR Y + capitalInvestment sK Y + educationInvestment sR Y = Y := by
  rw [residualConsumption_def, capitalInvestment_def, educationInvestment_def]
  ring

/-! ### 2. Basic planar Capital–Education ODE system -/

/-- Open positive quadrant `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}` in `(K, E)` coordinates. -/
def posQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

theorem posQuadrant_def : posQuadrant = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by rfl

@[simp, grind =]
theorem mem_posQuadrant_iff {p : ℝ × ℝ} : p ∈ posQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by rfl

/-- The positive quadrant `posQuadrant` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_posQuadrant : IsOpen posQuadrant := by
  rw [posQuadrant_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

/-- Vector field of the basic planar Capital–Education ODE system in `(K, E)` coordinates
(`p.1 = K`, `p.2 = E`):
`dK/dt = s_k * E ^ α * K ^ β - δ_k * K`, `dE/dt = s_r * E ^ α * K ^ β - δ_r * E`. -/
noncomputable def basicField (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sK * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
   sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2)

theorem basicField_def (α β sK δK sR δR : ℝ) :
    basicField α β sK δK sR δR = fun p : ℝ × ℝ ↦
      (sK * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
       sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2) := by rfl

theorem basicField_apply (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) :
    basicField α β sK δK sR δR p =
      (sK * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
       sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2) := by rfl

@[simp, grind =]
theorem basicField_fst (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) :
    (basicField α β sK δK sR δR p).1 = sK * cobbDouglasOutput α β p.2 p.1 - δK * p.1 := by rfl

@[simp, grind =]
theorem basicField_snd (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) :
    (basicField α β sK δK sR δR p).2 = sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2 := by rfl

/-- The origin `0` is an equilibrium of `basicField` whenever `0 < α` and `0 < β`. -/
theorem basicField_zero {α β sK δK sR δR : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    basicField α β sK δK sR δR 0 = 0 := by
  ext
  · rw [basicField_fst, Prod.fst_zero, Prod.snd_zero, cobbDouglasOutput_zero_left hα]
    ring
  · rw [basicField_snd, Prod.fst_zero, Prod.snd_zero, cobbDouglasOutput_zero_right hβ]
    ring

/-- Predicate asserting that `p = (K, E)` is an equilibrium point of `basicField`. -/
def IsBasicEquilibrium (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) : Prop :=
  basicField α β sK δK sR δR p = 0

theorem isBasicEquilibrium_def (α β sK δK sR δR : ℝ) (p : ℝ × ℝ) :
    IsBasicEquilibrium α β sK δK sR δR p ↔ basicField α β sK δK sR δR p = 0 := by rfl

@[simp, grind =]
theorem isBasicEquilibrium_iff {α β sK δK sR δR : ℝ} {p : ℝ × ℝ} :
    IsBasicEquilibrium α β sK δK sR δR p ↔
      sK * cobbDouglasOutput α β p.2 p.1 - δK * p.1 = 0 ∧
        sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2 = 0 := by
  rw [isBasicEquilibrium_def, Prod.ext_iff]
  simp

/-- Closed-form interior equilibrium education level
`E₀ = ((s_r / δ_r) ^ (1 - β) * (s_k / δ_k) ^ β) ^ ((1 - α - β)⁻¹)`. -/
noncomputable def equilEducation (α β sK δK sR δR : ℝ) : ℝ :=
  ((sR / δR) ^ (1 - β) * (sK / δK) ^ β) ^ ((1 - α - β)⁻¹)

theorem equilEducation_def (α β sK δK sR δR : ℝ) :
    equilEducation α β sK δK sR δR =
      ((sR / δR) ^ (1 - β) * (sK / δK) ^ β) ^ ((1 - α - β)⁻¹) := by rfl

/-- Closed-form interior equilibrium capital level
`K₀ = ((s_r / δ_r) ^ α * (s_k / δ_k) ^ (1 - α)) ^ ((1 - α - β)⁻¹)`. -/
noncomputable def equilCapital (α β sK δK sR δR : ℝ) : ℝ :=
  ((sR / δR) ^ α * (sK / δK) ^ (1 - α)) ^ ((1 - α - β)⁻¹)

theorem equilCapital_def (α β sK δK sR δR : ℝ) :
    equilCapital α β sK δK sR δR =
      ((sR / δR) ^ α * (sK / δK) ^ (1 - α)) ^ ((1 - α - β)⁻¹) := by rfl

/-- Interior equilibrium point `(K₀, E₀)` of the basic planar system in `(K, E)` coordinates. -/
noncomputable def equilPoint (α β sK δK sR δR : ℝ) : ℝ × ℝ :=
  (equilCapital α β sK δK sR δR, equilEducation α β sK δK sR δR)

theorem equilPoint_def (α β sK δK sR δR : ℝ) :
    equilPoint α β sK δK sR δR =
      (equilCapital α β sK δK sR δR, equilEducation α β sK δK sR δR) := by rfl

@[simp, grind =]
theorem equilPoint_fst (α β sK δK sR δR : ℝ) :
    (equilPoint α β sK δK sR δR).1 = equilCapital α β sK δK sR δR := by rfl

@[simp, grind =]
theorem equilPoint_snd (α β sK δK sR δR : ℝ) :
    (equilPoint α β sK δK sR δR).2 = equilEducation α β sK δK sR δR := by rfl

/-- Interior equilibrium National Product `Y₀ = E₀ ^ α * K₀ ^ β`. -/
noncomputable def equilOutput (α β sK δK sR δR : ℝ) : ℝ :=
  cobbDouglasOutput α β (equilEducation α β sK δK sR δR) (equilCapital α β sK δK sR δR)

theorem equilOutput_def (α β sK δK sR δR : ℝ) :
    equilOutput α β sK δK sR δR =
      cobbDouglasOutput α β (equilEducation α β sK δK sR δR)
        (equilCapital α β sK δK sR δR) := by rfl

/-- Positivity of `equilCapital` for positive parameters `s_k, δ_k, s_r, δ_r`. -/
theorem equilCapital_pos {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    0 < equilCapital α β sK δK sR δR := by
  rw [equilCapital_def]
  exact Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (div_pos hsR hδR) α)
      (Real.rpow_pos_of_pos (div_pos hsK hδK) (1 - α))) _

/-- Positivity of `equilEducation` for positive parameters `s_k, δ_k, s_r, δ_r`. -/
theorem equilEducation_pos {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    0 < equilEducation α β sK δK sR δR := by
  rw [equilEducation_def]
  exact Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (div_pos hsR hδR) (1 - β))
      (Real.rpow_pos_of_pos (div_pos hsK hδK) β)) _

/-- The interior equilibrium point `equilPoint` lies in `posQuadrant` whenever `s_k, δ_k, s_r,
δ_r` are positive. -/
theorem equilPoint_mem_posQuadrant {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    equilPoint α β sK δK sR δR ∈ posQuadrant := by
  rw [mem_posQuadrant_iff, equilPoint_fst, equilPoint_snd]
  exact ⟨equilCapital_pos hsK hδK hsR hδR, equilEducation_pos hsK hδK hsR hδR⟩

/-- Positivity of `equilOutput` for positive parameters `s_k, δ_k, s_r, δ_r`. -/
theorem equilOutput_pos {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    0 < equilOutput α β sK δK sR δR := by
  rw [equilOutput_def]
  exact cobbDouglasOutput_pos
    (equilEducation_pos hsK hδK hsR hδR) (equilCapital_pos hsK hδK hsR hδR)

/-- Linearized Jacobian matrix of `basicField` at the interior equilibrium `(K₀, E₀)` in
`(K, E)` coordinates:
row 0 is `[(β - 1) * δ_k, α * (s_k / s_r) * δ_r]`,
row 1 is `[β * (s_r / s_k) * δ_k, (α - 1) * δ_r]`. -/
noncomputable def basicJacobianMatrix (α β sK δK sR δR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (β - 1) * δK else α * (sK / sR) * δR)
    else (if j = 0 then β * (sR / sK) * δK else (α - 1) * δR)

theorem basicJacobianMatrix_def (α β sK δK sR δR : ℝ) :
    basicJacobianMatrix α β sK δK sR δR =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (β - 1) * δK else α * (sK / sR) * δR)
        else (if j = 0 then β * (sR / sK) * δK else (α - 1) * δR) := by rfl

@[simp, grind =]
theorem basicJacobianMatrix_apply_zero_zero (α β sK δK sR δR : ℝ) :
    basicJacobianMatrix α β sK δK sR δR 0 0 = (β - 1) * δK := by rfl

@[simp, grind =]
theorem basicJacobianMatrix_apply_zero_one (α β sK δK sR δR : ℝ) :
    basicJacobianMatrix α β sK δK sR δR 0 1 = α * (sK / sR) * δR := by rfl

@[simp, grind =]
theorem basicJacobianMatrix_apply_one_zero (α β sK δK sR δR : ℝ) :
    basicJacobianMatrix α β sK δK sR δR 1 0 = β * (sR / sK) * δK := by rfl

@[simp, grind =]
theorem basicJacobianMatrix_apply_one_one (α β sK δK sR δR : ℝ) :
    basicJacobianMatrix α β sK δK sR δR 1 1 = (α - 1) * δR := by rfl

/-! ### 3. Chaotic fluctuations and NE9 system -/

/-- Time-dependent Capital–Education vector field modulated by `c * x t` on the capital
investment rate in `(K, E)` coordinates (`p.1 = K`, `p.2 = E`). -/
noncomputable def modulatedBasicField (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) (t : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  ((sK + c * x t) * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
   sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2)

theorem modulatedBasicField_def (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) :
    modulatedBasicField α β sK δK sR δR c x = fun t (p : ℝ × ℝ) ↦
      ((sK + c * x t) * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
       sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2) := by rfl

theorem modulatedBasicField_apply (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    modulatedBasicField α β sK δK sR δR c x t p =
      ((sK + c * x t) * cobbDouglasOutput α β p.2 p.1 - δK * p.1,
       sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2) := by rfl

@[simp, grind =]
theorem modulatedBasicField_fst (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (modulatedBasicField α β sK δK sR δR c x t p).1 =
      (sK + c * x t) * cobbDouglasOutput α β p.2 p.1 - δK * p.1 := by rfl

@[simp, grind =]
theorem modulatedBasicField_snd (α β sK δK sR δR c : ℝ) (x : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (modulatedBasicField α β sK δK sR δR c x t p).2 =
      sR * cobbDouglasOutput α β p.2 p.1 - δR * p.2 := by rfl

@[simp, grind =]
theorem modulatedBasicField_zero_coupling (α β sK δK sR δR : ℝ) (x : ℝ → ℝ) (t : ℝ)
    (p : ℝ × ℝ) :
    modulatedBasicField α β sK δK sR δR 0 x t p = basicField α β sK δK sR δR p := by
  ext <;> simp

/-- Three-dimensional vector field of the parametric NE9 system
`dx/dt = y`, `dy/dt = -x - y * z`, `dz/dt = -x * z + 7 * x ^ 2 - a`. -/
noncomputable def ne9FieldWithParam (a : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | 0 => u 1
  | 1 => -u 0 - u 1 * u 2
  | 2 => -u 0 * u 2 + 7 * u 0 ^ 2 - a

theorem ne9FieldWithParam_def (a : ℝ) :
    ne9FieldWithParam a = fun (u : Fin 3 → ℝ) i ↦ match i with
      | 0 => u 1
      | 1 => -u 0 - u 1 * u 2
      | 2 => -u 0 * u 2 + 7 * u 0 ^ 2 - a := by rfl

@[simp, grind =]
theorem ne9FieldWithParam_apply_zero (a : ℝ) (u : Fin 3 → ℝ) :
    ne9FieldWithParam a u 0 = u 1 := by rfl

@[simp, grind =]
theorem ne9FieldWithParam_apply_one (a : ℝ) (u : Fin 3 → ℝ) :
    ne9FieldWithParam a u 1 = -u 0 - u 1 * u 2 := by rfl

@[simp, grind =]
theorem ne9FieldWithParam_apply_two (a : ℝ) (u : Fin 3 → ℝ) :
    ne9FieldWithParam a u 2 = -u 0 * u 2 + 7 * u 0 ^ 2 - a := by rfl

/-- Vector field of the chaotic NE9 system at parameter `a = 55 / 100`. -/
noncomputable def ne9Field : (Fin 3 → ℝ) → (Fin 3 → ℝ) := ne9FieldWithParam (55 / 100)

theorem ne9Field_def : ne9Field = ne9FieldWithParam (55 / 100) := by rfl

@[simp, grind =]
theorem ne9Field_apply_zero (u : Fin 3 → ℝ) : ne9Field u 0 = u 1 := by rfl

@[simp, grind =]
theorem ne9Field_apply_one (u : Fin 3 → ℝ) : ne9Field u 1 = -u 0 - u 1 * u 2 := by rfl

@[simp, grind =]
theorem ne9Field_apply_two (u : Fin 3 → ℝ) :
    ne9Field u 2 = -u 0 * u 2 + 7 * u 0 ^ 2 - 55 / 100 := by rfl

/-- Initial state `(1 / 2, 0, 0)` for the NE9 trajectory. -/
noncomputable def ne9Init : Fin 3 → ℝ := ![1 / 2, 0, 0]

theorem ne9Init_def : ne9Init = ![1 / 2, 0, 0] := by rfl

@[simp, grind =]
theorem ne9Init_apply_zero : ne9Init 0 = 1 / 2 := by rfl

@[simp, grind =]
theorem ne9Init_apply_one : ne9Init 1 = 0 := by rfl

@[simp, grind =]
theorem ne9Init_apply_two : ne9Init 2 = 0 := by rfl

/-- Generalized time average `A(t) = t⁻¹ * ∫ s in 0..t, x s`. -/
noncomputable def timeAverage (x : ℝ → ℝ) (t : ℝ) : ℝ := t⁻¹ * ∫ s in (0 : ℝ)..t, x s

theorem timeAverage_def (x : ℝ → ℝ) (t : ℝ) :
    timeAverage x t = t⁻¹ * ∫ s in (0 : ℝ)..t, x s := by rfl

/-! ### 4. Controlled consumption 3D system -/

/-- Open positive-capital and positive-education state domain `{u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < u 1}`
for the 3D controlled system in `(K, E, s_r)` coordinates. -/
def posStateDomain : Set (Fin 3 → ℝ) := {u | 0 < u 0 ∧ 0 < u 1}

theorem posStateDomain_def : posStateDomain = {u : Fin 3 → ℝ | 0 < u 0 ∧ 0 < u 1} := by rfl

@[simp, grind =]
theorem mem_posStateDomain_iff {u : Fin 3 → ℝ} : u ∈ posStateDomain ↔ 0 < u 0 ∧ 0 < u 1 := by rfl

/-- The domain `posStateDomain` is an open subset of `Fin 3 → ℝ`. -/
theorem isOpen_posStateDomain : IsOpen posStateDomain := by
  rw [posStateDomain_def]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Feedback control rate `ds_r/dt = C - p * Y` targeting consumption fraction `p`. -/
noncomputable def consumptionControlRate (sK sR p Y : ℝ) : ℝ :=
  residualConsumption sK sR Y - p * Y

theorem consumptionControlRate_def (sK sR p Y : ℝ) :
    consumptionControlRate sK sR p Y = residualConsumption sK sR Y - p * Y := by rfl

/-- Simplified polynomial form `(1 - s_k - s_r - p) * Y` of `consumptionControlRate`. -/
theorem consumptionControlRate_eq (sK sR p Y : ℝ) :
    consumptionControlRate sK sR p Y = (1 - sK - sR - p) * Y := by
  rw [consumptionControlRate_def, residualConsumption_def]
  ring

/-- Vector field of the 3D consumption-controlled Capital–Education system in `(K, E, s_r)`
coordinates (`u 0 = K`, `u 1 = E`, `u 2 = s_r`). -/
noncomputable def controlledField (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | 0 => sK * cobbDouglasOutput α β (u 1) (u 0) - δK * u 0
  | 1 => u 2 * cobbDouglasOutput α β (u 1) (u 0) - δR * u 1
  | 2 => (1 - sK - u 2 - p) * cobbDouglasOutput α β (u 1) (u 0)

theorem controlledField_def (α β sK δK δR p : ℝ) :
    controlledField α β sK δK δR p = fun (u : Fin 3 → ℝ) i ↦ match i with
      | 0 => sK * cobbDouglasOutput α β (u 1) (u 0) - δK * u 0
      | 1 => u 2 * cobbDouglasOutput α β (u 1) (u 0) - δR * u 1
      | 2 => (1 - sK - u 2 - p) * cobbDouglasOutput α β (u 1) (u 0) := by rfl

@[simp, grind =]
theorem controlledField_apply_zero (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) :
    controlledField α β sK δK δR p u 0 =
      sK * cobbDouglasOutput α β (u 1) (u 0) - δK * u 0 := by rfl

@[simp, grind =]
theorem controlledField_apply_one (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) :
    controlledField α β sK δK δR p u 1 =
      u 2 * cobbDouglasOutput α β (u 1) (u 0) - δR * u 1 := by rfl

@[simp, grind =]
theorem controlledField_apply_two (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) :
    controlledField α β sK δK δR p u 2 =
      (1 - sK - u 2 - p) * cobbDouglasOutput α β (u 1) (u 0) := by rfl

/-- The third coordinate of `controlledField` equals `consumptionControlRate` evaluated at
`s_r = u 2` and National Product `Y = cobbDouglasOutput α β (u 1) (u 0)`. -/
theorem controlledField_apply_two_eq_consumptionControlRate (α β sK δK δR p : ℝ)
    (u : Fin 3 → ℝ) :
    controlledField α β sK δK δR p u 2 =
      consumptionControlRate sK (u 2) p (cobbDouglasOutput α β (u 1) (u 0)) := by
  rw [controlledField_apply_two, consumptionControlRate_eq]

/-- Predicate asserting that `u = (K, E, s_r)` is an equilibrium point of `controlledField`. -/
def IsControlledEquilibrium (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) : Prop :=
  controlledField α β sK δK δR p u = 0

theorem isControlledEquilibrium_def (α β sK δK δR p : ℝ) (u : Fin 3 → ℝ) :
    IsControlledEquilibrium α β sK δK δR p u ↔ controlledField α β sK δK δR p u = 0 := by rfl

@[simp, grind =]
theorem isControlledEquilibrium_iff {α β sK δK δR p : ℝ} {u : Fin 3 → ℝ} :
    IsControlledEquilibrium α β sK δK δR p u ↔
      sK * cobbDouglasOutput α β (u 1) (u 0) - δK * u 0 = 0 ∧
        u 2 * cobbDouglasOutput α β (u 1) (u 0) - δR * u 1 = 0 ∧
        (1 - sK - u 2 - p) * cobbDouglasOutput α β (u 1) (u 0) = 0 := by
  rw [isControlledEquilibrium_def, funext_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Equilibrium education investment ratio `s_r = 1 - s_k - p` under consumption target `p`. -/
noncomputable def controlledEquilSR (sK p : ℝ) : ℝ := 1 - sK - p

theorem controlledEquilSR_def (sK p : ℝ) : controlledEquilSR sK p = 1 - sK - p := by rfl

/-- Controlled interior equilibrium state `(K₀, E₀, 1 - s_k - p)` in `Fin 3 → ℝ`. -/
noncomputable def controlledEquilState (α β sK δK δR p : ℝ) : Fin 3 → ℝ :=
  ![equilCapital α β sK δK (controlledEquilSR sK p) δR,
    equilEducation α β sK δK (controlledEquilSR sK p) δR,
    controlledEquilSR sK p]

theorem controlledEquilState_def (α β sK δK δR p : ℝ) :
    controlledEquilState α β sK δK δR p =
      ![equilCapital α β sK δK (controlledEquilSR sK p) δR,
        equilEducation α β sK δK (controlledEquilSR sK p) δR,
        controlledEquilSR sK p] := by rfl

@[simp, grind =]
theorem controlledEquilState_apply_zero (α β sK δK δR p : ℝ) :
    controlledEquilState α β sK δK δR p 0 =
      equilCapital α β sK δK (controlledEquilSR sK p) δR := by rfl

@[simp, grind =]
theorem controlledEquilState_apply_one (α β sK δK δR p : ℝ) :
    controlledEquilState α β sK δK δR p 1 =
      equilEducation α β sK δK (controlledEquilSR sK p) δR := by rfl

@[simp, grind =]
theorem controlledEquilState_apply_two (α β sK δK δR p : ℝ) :
    controlledEquilState α β sK δK δR p 2 = controlledEquilSR sK p := by rfl

/-- Equilibrium National Product `Y₀` of the consumption-controlled 3D model. -/
noncomputable def controlledEquilOutput (α β sK δK δR p : ℝ) : ℝ :=
  equilOutput α β sK δK (controlledEquilSR sK p) δR

theorem controlledEquilOutput_def (α β sK δK δR p : ℝ) :
    controlledEquilOutput α β sK δK δR p =
      equilOutput α β sK δK (controlledEquilSR sK p) δR := by rfl

/-- Equilibrium consumption `C₀ = p * Y₀` of the consumption-controlled 3D model. -/
noncomputable def controlledEquilConsumption (α β sK δK δR p : ℝ) : ℝ :=
  p * controlledEquilOutput α β sK δK δR p

theorem controlledEquilConsumption_def (α β sK δK δR p : ℝ) :
    controlledEquilConsumption α β sK δK δR p =
      p * controlledEquilOutput α β sK δK δR p := by rfl

/-- The controlled equilibrium state lies in `posStateDomain` whenever `s_k, δ_k, δ_r` and
`controlledEquilSR s_k p` are positive. -/
theorem controlledEquilState_mem_posStateDomain {α β sK δK δR p : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < controlledEquilSR sK p) (hδR : 0 < δR) :
    controlledEquilState α β sK δK δR p ∈ posStateDomain := by
  rw [mem_posStateDomain_iff, controlledEquilState_apply_zero, controlledEquilState_apply_one]
  exact ⟨equilCapital_pos hsK hδK hsR hδR, equilEducation_pos hsK hδK hsR hδR⟩

/-- Positivity of `controlledEquilOutput` when `s_k, δ_k, δ_r` and `controlledEquilSR s_k p` are
positive. -/
theorem controlledEquilOutput_pos {α β sK δK δR p : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < controlledEquilSR sK p) (hδR : 0 < δR) :
    0 < controlledEquilOutput α β sK δK δR p := by
  rw [controlledEquilOutput_def]
  exact equilOutput_pos hsK hδK hsR hδR

/-- Positivity of `controlledEquilConsumption` when `p, s_k, δ_k, δ_r` and
`controlledEquilSR s_k p` are positive. -/
theorem controlledEquilConsumption_pos {α β sK δK δR p : ℝ}
    (hp : 0 < p) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < controlledEquilSR sK p)
    (hδR : 0 < δR) :
    0 < controlledEquilConsumption α β sK δK δR p := by
  rw [controlledEquilConsumption_def]
  exact mul_pos hp (controlledEquilOutput_pos hsK hδK hsR hδR)

/-- Linearized Jacobian matrix of `controlledField` at the controlled equilibrium `(K₀, E₀, s_r)`
in `(K, E, s_r)` coordinates. -/
noncomputable def controlledJacobianMatrix (α β sK δK sR δR Y₀ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then (β - 1) * δK else if j = 1 then α * (sK / sR) * δR else 0)
    else if i = 1 then
      (if j = 0 then β * (sR / sK) * δK else if j = 1 then (α - 1) * δR else Y₀)
    else
      (if j = 2 then -Y₀ else 0)

theorem controlledJacobianMatrix_def (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (β - 1) * δK else if j = 1 then α * (sK / sR) * δR else 0)
        else if i = 1 then
          (if j = 0 then β * (sR / sK) * δK else if j = 1 then (α - 1) * δR else Y₀)
        else
          (if j = 2 then -Y₀ else 0) := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_zero_zero (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 0 0 = (β - 1) * δK := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_zero_one (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 0 1 = α * (sK / sR) * δR := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_zero_two (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 0 2 = 0 := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_one_zero (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 1 0 = β * (sR / sK) * δK := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_one_one (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 1 1 = (α - 1) * δR := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_one_two (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 1 2 = Y₀ := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_two_zero (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 2 0 = 0 := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_two_one (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 2 1 = 0 := by rfl

@[simp, grind =]
theorem controlledJacobianMatrix_apply_two_two (α β sK δK sR δR Y₀ : ℝ) :
    controlledJacobianMatrix α β sK δK sR δR Y₀ 2 2 = -Y₀ := by rfl

/-! ### 5. Benchmark numerical parameters -/

/-- Benchmark education elasticity `α = 0.20 = 1 / 5`. -/
noncomputable def benchmarkAlpha : ℝ := 1 / 5

theorem benchmarkAlpha_def : benchmarkAlpha = 1 / 5 := by rfl

/-- Benchmark capital elasticity `β = 0.35 = 7 / 20`. -/
noncomputable def benchmarkBeta : ℝ := 7 / 20

theorem benchmarkBeta_def : benchmarkBeta = 7 / 20 := by rfl

/-- Benchmark capital investment fraction `s_k = 0.4 = 2 / 5`. -/
noncomputable def benchmarkSK : ℝ := 2 / 5

theorem benchmarkSK_def : benchmarkSK = 2 / 5 := by rfl

/-- Benchmark capital decay rate `δ_k = 0.15 = 3 / 20`. -/
noncomputable def benchmarkDeltaK : ℝ := 3 / 20

theorem benchmarkDeltaK_def : benchmarkDeltaK = 3 / 20 := by rfl

/-- Benchmark education investment fraction `s_r = 0.1 = 1 / 10`. -/
noncomputable def benchmarkSR : ℝ := 1 / 10

theorem benchmarkSR_def : benchmarkSR = 1 / 10 := by rfl

/-- Benchmark education obsolescence/decay rate `δ_r = 0.25 = 1 / 4`. -/
noncomputable def benchmarkDeltaR : ℝ := 1 / 4

theorem benchmarkDeltaR_def : benchmarkDeltaR = 1 / 4 := by rfl

/-- Benchmark initial state `(K(0), E(0)) = (4, 1)` in `(K, E)` coordinates. -/
noncomputable def benchmarkInitPoint : ℝ × ℝ := (4, 1)

theorem benchmarkInitPoint_def : benchmarkInitPoint = (4, 1) := by rfl

@[simp, grind =]
theorem benchmarkInitPoint_fst : benchmarkInitPoint.1 = 4 := by rfl

@[simp, grind =]
theorem benchmarkInitPoint_snd : benchmarkInitPoint.2 = 1 := by rfl

end Papers.arxiv_2512_08594
