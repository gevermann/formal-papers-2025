module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita L. Ziegler, Marc-Daniel Stumm, Tim
   Prömper, Thomas Steimann, Jørgen Magnus, Alexander Mitsos, "Simultaneous Design of Microbe
   and Bioreactor", arXiv:2507.10128, https://arxiv.org/abs/2507.10128. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_10128.BioreactorParams
public import Papers.arxiv_2507_10128.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bioreactor Physics, Cost Functions, and pH Control for `SimulKnockReactor`

Formalization of the CSTR bioreactor physics, economic cost objective, cardinal pH growth
inhibition model, strong-ion pH balance, and subsystem equation predicates from
`main.tex` (Sections 2.2 and 2.4, Tables A.1–A.2). Physical
parameter validity predicates and sample/large-capacity parameter regimes live in
`Papers.arxiv_2507_10128.BioreactorParams`; physical conservation laws, economies-of-scale
power-law scaling, and the constructive joint physical witness live in
`Papers.arxiv_2507_10128.BioreactorScaling`; and detailed errata comparisons live in
`Papers.arxiv_2507_10128.Errata`.

## Main declarations

- **Cardinal pH Model (CPM)**: `Papers.arxiv_2507_10128.cpmDenom`,
  `Papers.arxiv_2507_10128.cpmFactor`, `Papers.arxiv_2507_10128.cpmMaxGrowth`,
  `Papers.arxiv_2507_10128.cpmDenom_eq_affine`,
  `Papers.arxiv_2507_10128.cpmDenom_neg_of_mem_Ioo`,
  `Papers.arxiv_2507_10128.cpmFactor_pos_of_mem_Ioo`,
  `Papers.arxiv_2507_10128.cpmFactor_le_one_of_mem_Ioo`,
  `Papers.arxiv_2507_10128.cpmFactor_eq_one_iff`,
  `Papers.arxiv_2507_10128.cpmFactor_eq_zero_of_eq_pHMin`,
  `Papers.arxiv_2507_10128.cpmFactor_eq_zero_of_eq_pHMax`,
  `Papers.arxiv_2507_10128.cpmFactor_quad_reform_iff`,
  `Papers.arxiv_2507_10128.cpmFactor_expanded_quad_reform_iff`.
- **Strong-ion pH balance**: `Papers.arxiv_2507_10128.strongIonBalance`,
  `Papers.arxiv_2507_10128.coherentCHPlusBalance`,
  `Papers.arxiv_2507_10128.literalStrongIonCHPlus`,
  `Papers.arxiv_2507_10128.pHDefEq`, `Papers.arxiv_2507_10128.pHDefEq_iff_rpow`.
- **Cost functions, comparison literals, and bioreactor subsystem predicates**:
  `Papers.arxiv_2507_10128.hourlyCost`, `Papers.arxiv_2507_10128.specificCost`,
  `Papers.arxiv_2507_10128.compressorPowerFromMoleFlow`,
  `Papers.arxiv_2507_10128.compressorPowerFromVolFlow`,
  `Papers.arxiv_2507_10128.literalCoolingHeat`,
  `Papers.arxiv_2507_10128.literalReactorHourlyFloor`,
  `Papers.arxiv_2507_10128.IsCapexEquations`,
  `Papers.arxiv_2507_10128.IsReactorSizingEquations`,
  `Papers.arxiv_2507_10128.IsPHControlEquations`,
  `Papers.arxiv_2507_10128.IsAerationEquations`,
  `Papers.arxiv_2507_10128.IsCoolingEquations`.

## Source correspondence

`main.tex`:
- Section 2.2: Eqs. (7)–(35), `\label{eq:cost}`–`\label{eq:power_cooling}` (ll. 472–692),
  including numbering-up (`\label{eq:numbering_up}`, l. 520), large-capacity numbering-up
  bounds ($10^6\,\mathrm{kg/a}$ with $n_R^{\mathrm{upper}} = 100$,
  $V_R^{\mathrm{upper}} = 100\,\mathrm{m}^3$, l. 524), reference-volume capital floor
  (ll. 494–495), and cardinal pH boundary zeros (l. 566).
- Section 2.4: quadratic reformulation of the CPM constraint (l. 771).
- Appendix Tables A.1 and A.2 (`\label{tab:fermentation_parameter_values}`, ll. 1267–1347).

## Formalization Notes

All bioreactor equations are formalized in SI-coherent process units matching Table A.2
(`g/mol`, `bar`, `m³`, `m³/h`, `kW`, `s⁻¹`, `m/s`, `J/(kg·K)`):
1. `\label{eq:heat_transfer_cooling_fluid}` (Eq. (34), l. 685) writes
   `T_{cooling}^{in} - T_{cooling}^{out}` (`-10 K` under Table A.2) and omits the `3600000`
   `J/h -> kW` factor; `IsCoolingEquations` uses `(bp.tCoolingOut - bp.tCoolingIn) / 3600000`
   (`literalCoolingHeat` preserves the literal source difference for comparison).
2. `\label{eq:strong_ion_balance}` (Eq. (17), l. 547) adds the strong-ion flux ratio in
   `mmol/L` directly to `cAcid - cBase` in `mol/L`; `coherentCHPlusBalance` scales the
   strong-ion flux contribution by `1 / 1000` (`literalStrongIonCHPlus` omits the factor).
3. Sentence l. 495 sets the hourly reactor cost below `V_{R,ref}` equal to the capital cost
   `C_{R,ref}` rather than flooring the reactor investment `C_R` at `C_{R,ref}` via
   `max vars.vReactor bp.vRRef` before amortizing by `tAnnual * tAmortization`
   (`literalReactorHourlyFloor` records the literal sentence for comparison).
4. `\label{eq:cost}` (Eq. (7), l. 473) omits the `numReactors` multiplier on per-reactor
   investment, cooling, and power terms when `\label{eq:numbering_up}` (Eq. (15), l. 520) is
   active; `hourlyCost` includes `(vars.numReactors : ℝ)` on those per-reactor terms.
   Unit-conversion factors (`1000`, `3600`, `100000 / 3600000`, `3600000`) implied by Table A.2
   and Nomenclature units (`g/mol`, `kW`, `s⁻¹`, `m/s`, `bar`) are made explicit in Eqs. (21),
   (24)–(26), (28), (30), (33), and (35).
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

/-! ### Cardinal pH Model (CPM) -/

section CardinalPHModel

/-- Denominator `(pH - pHMin) * (pH - pHMax) - (pH - pHOpt) ^ 2` in the cardinal pH growth
inhibition factor. -/
def cpmDenom (pHMin pHMax pHOpt pH : ℝ) : ℝ := (pH - pHMin) * (pH - pHMax) - (pH - pHOpt) ^ 2

lemma cpmDenom_def (pHMin pHMax pHOpt pH : ℝ) :
    cpmDenom pHMin pHMax pHOpt pH = (pH - pHMin) * (pH - pHMax) - (pH - pHOpt) ^ 2 := rfl
@[simp, grind =] lemma cpmDenom_apply (pHMin pHMax pHOpt pH : ℝ) :
    cpmDenom pHMin pHMax pHOpt pH = (pH - pHMin) * (pH - pHMax) - (pH - pHOpt) ^ 2 := rfl

/-- The quadratic `pH^2` terms cancel in `cpmDenom`, leaving an affine function of `pH`. -/
theorem cpmDenom_eq_affine (pHMin pHMax pHOpt pH : ℝ) :
    cpmDenom pHMin pHMax pHOpt pH =
      (2 * pHOpt - pHMin - pHMax) * pH + (pHMin * pHMax - pHOpt ^ 2) := by
  rw [cpmDenom_apply]; ring

/-- For `pH` strictly between `pHMin` and `pHMax`, `cpmDenom` is strictly negative. -/
theorem cpmDenom_neg_of_mem_Ioo {pHMin pHMax pHOpt pH : ℝ} (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    cpmDenom pHMin pHMax pHOpt pH < 0 := by
  rw [cpmDenom_apply]
  have hNum : (pH - pHMin) * (pH - pHMax) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hpH.1) (sub_neg.mpr hpH.2)
  have hSq : 0 ≤ (pH - pHOpt) ^ 2 := sq_nonneg (pH - pHOpt)
  linarith

/-- For `pH` strictly between `pHMin` and `pHMax`, `cpmDenom` is nonzero. -/
theorem cpmDenom_ne_zero_of_mem_Ioo {pHMin pHMax pHOpt pH : ℝ} (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    cpmDenom pHMin pHMax pHOpt pH ≠ 0 := (cpmDenom_neg_of_mem_Ioo hpH).ne

/-- Cardinal pH growth inhibition factor `γ` on `(pHMin, pHMax)`. -/
noncomputable def cpmFactor (pHMin pHMax pHOpt pH : ℝ) : ℝ :=
  (pH - pHMin) * (pH - pHMax) / cpmDenom pHMin pHMax pHOpt pH

lemma cpmFactor_def (pHMin pHMax pHOpt pH : ℝ) :
    cpmFactor pHMin pHMax pHOpt pH =
      (pH - pHMin) * (pH - pHMax) / cpmDenom pHMin pHMax pHOpt pH := rfl
@[simp, grind =] lemma cpmFactor_apply (pHMin pHMax pHOpt pH : ℝ) :
    cpmFactor pHMin pHMax pHOpt pH =
      (pH - pHMin) * (pH - pHMax) / cpmDenom pHMin pHMax pHOpt pH := rfl

/-- On `(pHMin, pHMax)`, the cardinal pH inhibition factor is strictly positive. -/
theorem cpmFactor_pos_of_mem_Ioo {pHMin pHMax pHOpt pH : ℝ} (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    0 < cpmFactor pHMin pHMax pHOpt pH := by
  rw [cpmFactor_apply]
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hpH.1) (sub_neg.mpr hpH.2))
    (cpmDenom_neg_of_mem_Ioo hpH)

/-- On `(pHMin, pHMax)`, the cardinal pH inhibition factor is at most `1`. -/
theorem cpmFactor_le_one_of_mem_Ioo {pHMin pHMax pHOpt pH : ℝ} (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    cpmFactor pHMin pHMax pHOpt pH ≤ 1 := by
  rw [cpmFactor_apply, (div_le_one_of_neg (cpmDenom_neg_of_mem_Ioo hpH)), cpmDenom_apply]
  linarith [sq_nonneg (pH - pHOpt)]

/-- On `(pHMin, pHMax)`, the cardinal pH inhibition factor equals `1` if and only if
`pH = pHOpt`. -/
theorem cpmFactor_eq_one_iff {pHMin pHMax pHOpt pH : ℝ} (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    cpmFactor pHMin pHMax pHOpt pH = 1 ↔ pH = pHOpt := by
  rw [cpmFactor_apply, div_eq_one_iff_eq (cpmDenom_ne_zero_of_mem_Ioo hpH), cpmDenom_apply]
  refine ⟨fun hEq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun hOpt ↦ ?_⟩
  subst hOpt; ring

/-- At the lower cardinal boundary `pH = pHMin` (with `pHMin ≠ pHOpt`), the cardinal pH growth
inhibition factor vanishes (`main.tex:566`). -/
theorem cpmFactor_eq_zero_of_eq_pHMin {pHMin pHMax pHOpt pH : ℝ} (hNe : pHMin ≠ pHOpt)
    (hpH : pH = pHMin) : cpmFactor pHMin pHMax pHOpt pH = 0 := by
  rw [hpH]
  have hDen : cpmDenom pHMin pHMax pHOpt pHMin ≠ 0 := by
    rw [cpmDenom_apply, sub_self, zero_mul, zero_sub, neg_ne_zero]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hNe)
  symm
  rw [cpmFactor_apply, eq_div_iff hDen, zero_mul, sub_self, zero_mul]

/-- At the upper cardinal boundary `pH = pHMax` (with `pHMax ≠ pHOpt`), the cardinal pH growth
inhibition factor vanishes (`main.tex:566`). -/
theorem cpmFactor_eq_zero_of_eq_pHMax {pHMin pHMax pHOpt pH : ℝ} (hNe : pHMax ≠ pHOpt)
    (hpH : pH = pHMax) : cpmFactor pHMin pHMax pHOpt pH = 0 := by
  rw [hpH]
  have hDen : cpmDenom pHMin pHMax pHOpt pHMax ≠ 0 := by
    rw [cpmDenom_apply, sub_self, mul_zero, zero_sub, neg_ne_zero]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hNe)
  symm
  rw [cpmFactor_apply, eq_div_iff hDen, zero_mul, sub_self, mul_zero]

/-- Cleared-denominator quadratic reformulation of the cardinal pH model on `(pHMin, pHMax)`. -/
theorem cpmFactor_quad_reform_iff {pHMin pHMax pHOpt pH gamma : ℝ}
    (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    gamma = cpmFactor pHMin pHMax pHOpt pH ↔
      gamma * cpmDenom pHMin pHMax pHOpt pH = (pH - pHMin) * (pH - pHMax) := by
  rw [cpmFactor_apply, eq_div_iff (cpmDenom_ne_zero_of_mem_Ioo hpH)]

/-- Expanded bilinear-quadratic reformulation of the cardinal pH model on `(pHMin, pHMax)`. -/
theorem cpmFactor_expanded_quad_reform_iff {pHMin pHMax pHOpt pH gamma : ℝ}
    (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    gamma = cpmFactor pHMin pHMax pHOpt pH ↔
      gamma * ((2 * pHOpt - pHMin - pHMax) * pH + (pHMin * pHMax - pHOpt ^ 2)) =
        (pH - pHMin) * (pH - pHMax) := by
  rw [cpmFactor_quad_reform_iff hpH, cpmDenom_eq_affine]

/-- pH-inhibited maximum specific growth rate `vBioOpt * cpmFactor pHMin pHMax pHOpt pH`. -/
noncomputable def cpmMaxGrowth (vBioOpt pHMin pHMax pHOpt pH : ℝ) : ℝ :=
  vBioOpt * cpmFactor pHMin pHMax pHOpt pH

lemma cpmMaxGrowth_def (vBioOpt pHMin pHMax pHOpt pH : ℝ) :
    cpmMaxGrowth vBioOpt pHMin pHMax pHOpt pH = vBioOpt * cpmFactor pHMin pHMax pHOpt pH := rfl
@[simp, grind =] lemma cpmMaxGrowth_apply (vBioOpt pHMin pHMax pHOpt pH : ℝ) :
    cpmMaxGrowth vBioOpt pHMin pHMax pHOpt pH = vBioOpt * cpmFactor pHMin pHMax pHOpt pH := rfl

/-- When `0 < vBioOpt` and `pH ∈ (pHMin, pHMax)`, `cpmMaxGrowth` is positive. -/
theorem cpmMaxGrowth_pos_of_mem_Ioo {vBioOpt pHMin pHMax pHOpt pH : ℝ} (hv : 0 < vBioOpt)
    (hpH : pH ∈ Set.Ioo pHMin pHMax) : 0 < cpmMaxGrowth vBioOpt pHMin pHMax pHOpt pH :=
  mul_pos hv (cpmFactor_pos_of_mem_Ioo hpH)

/-- When `0 ≤ vBioOpt` and `pH ∈ (pHMin, pHMax)`, `cpmMaxGrowth` is at most `vBioOpt`. -/
theorem cpmMaxGrowth_le_vBioOpt_of_mem_Ioo {vBioOpt pHMin pHMax pHOpt pH : ℝ} (hv : 0 ≤ vBioOpt)
    (hpH : pH ∈ Set.Ioo pHMin pHMax) : cpmMaxGrowth vBioOpt pHMin pHMax pHOpt pH ≤ vBioOpt :=
  mul_le_of_le_one_right hv (cpmFactor_le_one_of_mem_Ioo hpH)

/-- When `vBioOpt ≠ 0` and `pH ∈ (pHMin, pHMax)`, `cpmMaxGrowth` attains `vBioOpt` iff
`pH = pHOpt`. -/
theorem cpmMaxGrowth_eq_vBioOpt_iff {vBioOpt pHMin pHMax pHOpt pH : ℝ} (hv : vBioOpt ≠ 0)
    (hpH : pH ∈ Set.Ioo pHMin pHMax) :
    cpmMaxGrowth vBioOpt pHMin pHMax pHOpt pH = vBioOpt ↔ pH = pHOpt := by
  rw [cpmMaxGrowth_apply, mul_eq_left₀ hv, cpmFactor_eq_one_iff hpH]

end CardinalPHModel

/-! ### Strong-ion pH balance and logarithmic pH definition -/

section PHBalance

variable {M R KO : Type*}

/-- Strong-ion extracellular flux contribution `(cBio / vBio) * (∑ strongAcids - ∑ strongBases)`
in `mmol / L` when `cBio` is in `g_CDW / L`, `vBio` is in `h⁻¹`, and fluxes `v` are in
`mmol / (g_CDW · h)`. -/
noncomputable def strongIonBalance (net : MetabolicNetwork M R KO) (vBio cBio : ℝ) (v : R →
    ℝ) : ℝ :=
  (cBio / vBio) * ((∑ i ∈ net.strongAcids, v i) - (∑ i ∈ net.strongBases, v i))

lemma strongIonBalance_def (net : MetabolicNetwork M R KO) (vBio cBio : ℝ) (v : R → ℝ) :
    strongIonBalance net vBio cBio v =
      (cBio / vBio) * ((∑ i ∈ net.strongAcids, v i) - (∑ i ∈ net.strongBases, v i)) := rfl
@[simp, grind =] lemma strongIonBalance_apply (net : MetabolicNetwork M R KO) (vBio cBio : ℝ)
    (v : R → ℝ) : strongIonBalance net vBio cBio v =
      (cBio / vBio) * ((∑ i ∈ net.strongAcids, v i) - (∑ i ∈ net.strongBases, v i)) := rfl

/-- A network with empty `strongAcids` and `strongBases` has zero strong-ion contribution. -/
theorem strongIonBalance_of_empty (net : MetabolicNetwork M R KO) (vBio cBio : ℝ) (v : R → ℝ)
    (hAcids : net.strongAcids = ∅) (hBases : net.strongBases = ∅) :
    strongIonBalance net vBio cBio v = 0 := by simp [strongIonBalance_apply, hAcids, hBases]

/-- Unit-coherent proton concentration balance in `mol / L`, scaling the `mmol / L` strong-ion
flux contribution by `1 / 1000` before adding `cAcid - cBase`. -/
noncomputable def coherentCHPlusBalance (net : MetabolicNetwork M R KO) (vBio cBio cAcid cBase : ℝ)
    (v : R → ℝ) : ℝ := strongIonBalance net vBio cBio v / 1000 + cAcid - cBase

lemma coherentCHPlusBalance_def (net : MetabolicNetwork M R KO) (vBio cBio cAcid cBase : ℝ)
    (v : R → ℝ) : coherentCHPlusBalance net vBio cBio cAcid cBase v =
      strongIonBalance net vBio cBio v / 1000 + cAcid - cBase := rfl
@[simp, grind =] lemma coherentCHPlusBalance_apply (net : MetabolicNetwork M R KO)
    (vBio cBio cAcid cBase : ℝ) (v : R → ℝ) : coherentCHPlusBalance net vBio cBio cAcid cBase v =
      strongIonBalance net vBio cBio v / 1000 + cAcid - cBase := rfl

/-- Literal strong-ion proton balance omitting the `1 / 1000` `mmol / L` to `mol / L` conversion
factor, exposed for discrepancy comparison. -/
noncomputable def literalStrongIonCHPlus (net : MetabolicNetwork M R KO)
    (vBio cBio cAcid cBase : ℝ) (v : R → ℝ) : ℝ :=
  strongIonBalance net vBio cBio v + cAcid - cBase

lemma literalStrongIonCHPlus_def (net : MetabolicNetwork M R KO) (vBio cBio cAcid cBase : ℝ)
    (v : R → ℝ) : literalStrongIonCHPlus net vBio cBio cAcid cBase v =
      strongIonBalance net vBio cBio v + cAcid - cBase := rfl
@[simp, grind =] lemma literalStrongIonCHPlus_apply (net : MetabolicNetwork M R KO)
    (vBio cBio cAcid cBase : ℝ) (v : R → ℝ) : literalStrongIonCHPlus net vBio cBio cAcid cBase v =
      strongIonBalance net vBio cBio v + cAcid - cBase := rfl

/-- Exact discrepancy between the unscaled strong-ion proton balance and the coherent `mol / L`
balance. -/
theorem literalStrongIonCHPlus_sub_coherentCHPlusBalance (net : MetabolicNetwork M R KO)
    (vBio cBio cAcid cBase : ℝ) (v : R → ℝ) :
    literalStrongIonCHPlus net vBio cBio cAcid cBase v -
        coherentCHPlusBalance net vBio cBio cAcid cBase v =
      (999 / 1000 : ℝ) * strongIonBalance net vBio cBio v := by
  rw [literalStrongIonCHPlus_apply, coherentCHPlusBalance_apply]; ring

/-- Guarded logarithmic definition of pH: `0 < cHPlus` and `pH = -Real.logb 10 cHPlus`. -/
def pHDefEq (cHPlus pH : ℝ) : Prop := 0 < cHPlus ∧ pH = -Real.logb 10 cHPlus

lemma pHDefEq_def (cHPlus pH : ℝ) : pHDefEq cHPlus pH = (0 < cHPlus ∧ pH = -Real.logb 10 cHPlus) :=
  rfl
@[simp, grind =] lemma pHDefEq_iff (cHPlus pH : ℝ) :
    pHDefEq cHPlus pH ↔ 0 < cHPlus ∧ pH = -Real.logb 10 cHPlus := Iff.rfl
lemma pHDefEq.cHPlus_pos {cHPlus pH : ℝ} (h : pHDefEq cHPlus pH) : 0 < cHPlus := h.1
lemma pHDefEq.pH_eq {cHPlus pH : ℝ} (h : pHDefEq cHPlus pH) : pH = -Real.logb 10 cHPlus := h.2

/-- Exact equivalence between the guarded logarithmic pH definition and `cHPlus = (10 : ℝ) ^ (-pH)`.
-/
theorem pHDefEq_iff_rpow (cHPlus pH : ℝ) : pHDefEq cHPlus pH ↔ cHPlus = (10 : ℝ) ^ (-pH) := by
  have h10Pos : (0 : ℝ) < 10 := by norm_num
  have h10Ne : (10 : ℝ) ≠ 1 := by norm_num
  rw [pHDefEq_iff]
  refine ⟨fun ⟨hPos, hpH⟩ ↦ ?_, fun hc ↦ ?_⟩
  · have hNeg : -pH = Real.logb 10 cHPlus := by linarith
    rw [hNeg, Real.rpow_logb h10Pos h10Ne hPos]
  · refine ⟨hc ▸ Real.rpow_pos_of_pos h10Pos (-pH), ?_⟩
    rw [hc, Real.logb_rpow h10Pos h10Ne, neg_neg]

end PHBalance

/-! ### Cost functions, compressor formulas, and errata comparison literals -/

section CostAndLiterals

variable {R KO : Type*}

/-- Total hourly production cost in `USD / h`, scaling per-reactor investment, cooling agent, and
electrical power terms by `vars.numReactors` while multiplying plant outflow `vars.vFlowOut` by
substrate and pH-agent concentrations. -/
noncomputable def hourlyCost (bp : BioreactorParams) (vars : BioreactorVars R KO) : ℝ :=
  (vars.numReactors : ℝ) *
      ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
        (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
        bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) +
    vars.vFlowOut *
      (bp.costS * vars.cSFeed +
        bp.costAcid * bp.molarMassAcid * vars.cAcid +
        bp.costBase * bp.molarMassBase * vars.cBase)

lemma hourlyCost_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    hourlyCost bp vars =
      (vars.numReactors : ℝ) *
          ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
            (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
            bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) +
        vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase) := rfl
@[simp, grind =] lemma hourlyCost_apply (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    hourlyCost bp vars =
      (vars.numReactors : ℝ) *
          ((vars.costReactor + vars.costCompress) / (bp.tAnnual * bp.tAmortization) +
            (vars.mDotCooling / bp.rhoCooling) * bp.costCooling +
            bp.costPower * (vars.pCompress + vars.pAgitation + vars.pCooling)) +
        vars.vFlowOut *
          (bp.costS * vars.cSFeed + bp.costAcid * bp.molarMassAcid * vars.cAcid +
            bp.costBase * bp.molarMassBase * vars.cBase) := rfl

/-- Specific production cost in `USD / kg`: hourly cost divided by `bp.annualProdCapacity /
bp.tAnnual`. -/
noncomputable def specificCost (bp : BioreactorParams) (vars : BioreactorVars R KO) : ℝ :=
  hourlyCost bp vars * bp.tAnnual / bp.annualProdCapacity

lemma specificCost_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    specificCost bp vars = hourlyCost bp vars * bp.tAnnual / bp.annualProdCapacity := rfl
@[simp, grind =] lemma specificCost_apply (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    specificCost bp vars = hourlyCost bp vars * bp.tAnnual / bp.annualProdCapacity := rfl

/-- Adiabatic, isentropic air compressor power in `kW` expressed via molar air flow `nDotAir`
(`mol / h`) and inlet temperature `T` (`K`). -/
noncomputable def compressorPowerFromMoleFlow (bp : BioreactorParams) (nDotAir T : ℝ) : ℝ :=
  nDotAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) * bp.idealGasConst * T *
      ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000

lemma compressorPowerFromMoleFlow_def (bp : BioreactorParams) (nDotAir T : ℝ) :
    compressorPowerFromMoleFlow bp nDotAir T =
      nDotAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) * bp.idealGasConst * T *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000 := rfl
@[simp, grind =] lemma compressorPowerFromMoleFlow_apply (bp : BioreactorParams)
    (nDotAir T : ℝ) : compressorPowerFromMoleFlow bp nDotAir T =
      nDotAir * (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) * bp.idealGasConst * T *
        ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) / 3600000 := rfl

/-- Adiabatic, isentropic air compressor power in `kW` expressed via volumetric air flow
`vFlowAir` (`m³ / h`) and ambient pressure `bp.p0` (`bar`). -/
noncomputable def compressorPowerFromVolFlow (bp : BioreactorParams) (vFlowAir : ℝ) : ℝ :=
  (100000 / 3600000 : ℝ) * bp.p0 * vFlowAir * (1 / bp.etaCompress) *
    (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1)

lemma compressorPowerFromVolFlow_def (bp : BioreactorParams) (vFlowAir : ℝ) :
    compressorPowerFromVolFlow bp vFlowAir =
      (100000 / 3600000 : ℝ) * bp.p0 * vFlowAir * (1 / bp.etaCompress) *
        (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := rfl
@[simp, grind =] lemma compressorPowerFromVolFlow_apply (bp : BioreactorParams) (vFlowAir : ℝ) :
    compressorPowerFromVolFlow bp vFlowAir =
      (100000 / 3600000 : ℝ) * bp.p0 * vFlowAir * (1 / bp.etaCompress) *
        (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := rfl

/-- Literal cooling-water heat transfer formula using `bp.tCoolingIn - bp.tCoolingOut` without the
`3600000` `J / h` to `kW` conversion, exposed for erratum comparison. -/
def literalCoolingHeat (bp : BioreactorParams) (vars : BioreactorVars R KO) : ℝ :=
  vars.mDotCooling * bp.cPHeat * (bp.tCoolingIn - bp.tCoolingOut)

lemma literalCoolingHeat_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    literalCoolingHeat bp vars = vars.mDotCooling * bp.cPHeat * (bp.tCoolingIn - bp.tCoolingOut) :=
  rfl
@[simp, grind =] lemma literalCoolingHeat_apply (bp : BioreactorParams)
    (vars : BioreactorVars R KO) :
    literalCoolingHeat bp vars = vars.mDotCooling * bp.cPHeat * (bp.tCoolingIn - bp.tCoolingOut) :=
  rfl

/-- Literal hourly reactor investment floor setting the hourly cost below `bp.vRRef` equal to
`bp.costReactorRef` instead of amortizing `bp.costReactorRef` by `bp.tAnnual * bp.tAmortization`,
exposed for erratum comparison. -/
noncomputable def literalReactorHourlyFloor (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : ℝ :=
  if vars.vReactor < bp.vRRef then bp.costReactorRef
  else bp.costReactorRef * (vars.vReactor / bp.vRRef) ^ (3 / 5 : ℝ) /
    (bp.tAnnual * bp.tAmortization)

lemma literalReactorHourlyFloor_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    literalReactorHourlyFloor bp vars =
      if vars.vReactor < bp.vRRef then bp.costReactorRef
      else bp.costReactorRef * (vars.vReactor / bp.vRRef) ^ (3 / 5 : ℝ) /
        (bp.tAnnual * bp.tAmortization) := rfl
@[simp, grind =] lemma literalReactorHourlyFloor_apply (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : literalReactorHourlyFloor bp vars =
      if vars.vReactor < bp.vRRef then bp.costReactorRef
      else bp.costReactorRef * (vars.vReactor / bp.vRRef) ^ (3 / 5 : ℝ) /
        (bp.tAnnual * bp.tAmortization) := rfl

end CostAndLiterals

/-! ### Bioreactor equation predicates -/

section EquationsAndParams

variable {M R KO : Type*}

/-- Capital investment correlations for the bioreactor vessel (with reference-volume floor
`max vars.vReactor bp.vRRef`) and the air compressor. -/
def IsCapexEquations (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  vars.costReactor = bp.costReactorRef * (max vars.vReactor bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ) ∧
    vars.costCompress = 5840 * vars.pCompress ^ (41 / 50 : ℝ)

lemma isCapexEquations_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsCapexEquations bp vars =
      (vars.costReactor =
          bp.costReactorRef * (max vars.vReactor bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ) ∧
        vars.costCompress = 5840 * vars.pCompress ^ (41 / 50 : ℝ)) := rfl
@[simp, grind =] lemma isCapexEquations_iff (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsCapexEquations bp vars ↔
      vars.costReactor =
          bp.costReactorRef * (max vars.vReactor bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ) ∧
        vars.costCompress = 5840 * vars.pCompress ^ (41 / 50 : ℝ) := Iff.rfl
namespace IsCapexEquations
variable {bp : BioreactorParams} {vars : BioreactorVars R KO}
lemma costReactor_eq (h : IsCapexEquations bp vars) :
    vars.costReactor = bp.costReactorRef * (max vars.vReactor bp.vRRef / bp.vRRef) ^ (3 / 5 : ℝ) :=
  h.1
lemma costCompress_eq (h : IsCapexEquations bp vars) :
    vars.costCompress = 5840 * vars.pCompress ^ (41 / 50 : ℝ) := h.2

/-- Below `bp.vRRef`, the floored capital equation evaluates to `bp.costReactorRef`. -/
theorem costReactor_eq_ref_of_le (h : IsCapexEquations bp vars) (hvR : 0 < bp.vRRef)
    (hle : vars.vReactor ≤ bp.vRRef) : vars.costReactor = bp.costReactorRef := by
  rw [h.costReactor_eq, max_eq_right hle, div_self hvR.ne', Real.one_rpow, mul_one]

/-- Reactor capital cost is nonnegative when `0 ≤ bp.costReactorRef` and `0 < bp.vRRef`. -/
theorem costReactor_nonneg (h : IsCapexEquations bp vars) (hc : 0 ≤ bp.costReactorRef)
    (hvR : 0 < bp.vRRef) : 0 ≤ vars.costReactor := by
  rw [h.costReactor_eq]
  exact mul_nonneg hc (Real.rpow_nonneg (div_nonneg (le_trans hvR.le (le_max_right _ _)) hvR.le) _)

/-- Compressor capital cost is nonnegative when compressor power is nonnegative. -/
theorem costCompress_nonneg (h : IsCapexEquations bp vars) (hp : 0 ≤ vars.pCompress) :
    0 ≤ vars.costCompress := by
  rw [h.costCompress_eq]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg hp _)
end IsCapexEquations

/-- Reactor sizing and geometry equations linking vessel volume, numbering-up parallel reactor
count, production capacity outflow, cylindrical culture volume/height, and cylindrical gas
headspace volume/height. -/
def IsReactorSizingEquations (net : MetabolicNetwork M R KO) (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : Prop :=
  vars.vReactor = bp.beta * (vars.vCulture + vars.vGas) ∧
    vars.vCulture * (vars.numReactors : ℝ) = vars.vFlowOut / vars.flux net.bioIdx ∧
    vars.vFlowOut = bp.annualProdCapacity / (bp.tAnnual * vars.cP) ∧
    vars.vCulture = Real.pi / 4 * vars.diameter ^ 2 * vars.heightCulture ∧
    vars.heightCulture = bp.aspectRatio * vars.diameter ∧
    vars.vGas = Real.pi / 4 * vars.diameter ^ 2 * vars.heightGas

lemma isReactorSizingEquations_def (net : MetabolicNetwork M R KO) (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : IsReactorSizingEquations net bp vars =
      (vars.vReactor = bp.beta * (vars.vCulture + vars.vGas) ∧
        vars.vCulture * (vars.numReactors : ℝ) = vars.vFlowOut / vars.flux net.bioIdx ∧
        vars.vFlowOut = bp.annualProdCapacity / (bp.tAnnual * vars.cP) ∧
        vars.vCulture = Real.pi / 4 * vars.diameter ^ 2 * vars.heightCulture ∧
        vars.heightCulture = bp.aspectRatio * vars.diameter ∧
        vars.vGas = Real.pi / 4 * vars.diameter ^ 2 * vars.heightGas) := rfl
@[simp, grind =] lemma isReactorSizingEquations_iff (net : MetabolicNetwork M R KO)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsReactorSizingEquations net bp vars ↔
      vars.vReactor = bp.beta * (vars.vCulture + vars.vGas) ∧
        vars.vCulture * (vars.numReactors : ℝ) = vars.vFlowOut / vars.flux net.bioIdx ∧
        vars.vFlowOut = bp.annualProdCapacity / (bp.tAnnual * vars.cP) ∧
        vars.vCulture = Real.pi / 4 * vars.diameter ^ 2 * vars.heightCulture ∧
        vars.heightCulture = bp.aspectRatio * vars.diameter ∧
        vars.vGas = Real.pi / 4 * vars.diameter ^ 2 * vars.heightGas := Iff.rfl
namespace IsReactorSizingEquations
variable {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
lemma vReactor_eq (h : IsReactorSizingEquations net bp vars) :
    vars.vReactor = bp.beta * (vars.vCulture + vars.vGas) := h.1
lemma vCulture_mul_numReactors_eq (h : IsReactorSizingEquations net bp vars) :
    vars.vCulture * (vars.numReactors : ℝ) = vars.vFlowOut / vars.flux net.bioIdx := h.2.1
lemma vFlowOut_eq (h : IsReactorSizingEquations net bp vars) :
    vars.vFlowOut = bp.annualProdCapacity / (bp.tAnnual * vars.cP) := h.2.2.1
lemma vCulture_eq (h : IsReactorSizingEquations net bp vars) :
    vars.vCulture = Real.pi / 4 * vars.diameter ^ 2 * vars.heightCulture := h.2.2.2.1
lemma heightCulture_eq (h : IsReactorSizingEquations net bp vars) :
    vars.heightCulture = bp.aspectRatio * vars.diameter := h.2.2.2.2.1
lemma vGas_eq (h : IsReactorSizingEquations net bp vars) :
    vars.vGas = Real.pi / 4 * vars.diameter ^ 2 * vars.heightGas := h.2.2.2.2.2
end IsReactorSizingEquations

/-- pH balance, cardinal pH growth inhibition, and vital-zone pH bounds. -/
def IsPHControlEquations (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  pHDefEq vars.cHPlus vars.pH ∧
    vars.cHPlus =
      coherentCHPlusBalance net (vars.flux net.bioIdx) vars.cBio vars.cAcid vars.cBase vars.flux ∧
    vars.vBioMax = sp.vBioOpt * vars.gamma ∧
    vars.gamma = cpmFactor bp.pHMin bp.pHMax bp.pHOpt vars.pH ∧
    bp.pHLower ≤ vars.pH ∧ vars.pH ≤ bp.pHUpper

lemma isPHControlEquations_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsPHControlEquations net sp bp vars =
      (pHDefEq vars.cHPlus vars.pH ∧ vars.cHPlus = coherentCHPlusBalance net
          (vars.flux net.bioIdx) vars.cBio vars.cAcid vars.cBase vars.flux ∧
        vars.vBioMax = sp.vBioOpt * vars.gamma ∧
        vars.gamma = cpmFactor bp.pHMin bp.pHMax bp.pHOpt vars.pH ∧
        bp.pHLower ≤ vars.pH ∧ vars.pH ≤ bp.pHUpper) := rfl
@[simp, grind =] lemma isPHControlEquations_iff (net : MetabolicNetwork M R KO)
    (sp : StrainParams) (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsPHControlEquations net sp bp vars ↔
      pHDefEq vars.cHPlus vars.pH ∧ vars.cHPlus = coherentCHPlusBalance net
          (vars.flux net.bioIdx) vars.cBio vars.cAcid vars.cBase vars.flux ∧
        vars.vBioMax = sp.vBioOpt * vars.gamma ∧
        vars.gamma = cpmFactor bp.pHMin bp.pHMax bp.pHOpt vars.pH ∧
        bp.pHLower ≤ vars.pH ∧ vars.pH ≤ bp.pHUpper := Iff.rfl
namespace IsPHControlEquations
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars : BioreactorVars R KO}
lemma pHDefEq (h : IsPHControlEquations net sp bp vars) : pHDefEq vars.cHPlus vars.pH := h.1
lemma cHPlus_eq (h : IsPHControlEquations net sp bp vars) :
    vars.cHPlus = coherentCHPlusBalance net (vars.flux net.bioIdx)
      vars.cBio vars.cAcid vars.cBase vars.flux := h.2.1
lemma vBioMax_eq (h : IsPHControlEquations net sp bp vars) : vars.vBioMax =
    sp.vBioOpt * vars.gamma :=
  h.2.2.1
lemma gamma_eq (h : IsPHControlEquations net sp bp vars) :
    vars.gamma = cpmFactor bp.pHMin bp.pHMax bp.pHOpt vars.pH := h.2.2.2.1
lemma pHLower_le_pH (h : IsPHControlEquations net sp bp vars) : bp.pHLower ≤ vars.pH := h.2.2.2.2.1
lemma pH_le_pHUpper (h : IsPHControlEquations net sp bp vars) : vars.pH ≤ bp.pHUpper := h.2.2.2.2.2
end IsPHControlEquations

/-- Oxygen balance, aeration flow, van't Riet `kLa` mass transfer, superficial gas velocity,
gas holdup, and adiabatic compressor power equations in SI-coherent process units (`g/mol`, `m³`,
`m³/h`, `kW`, `s⁻¹`, `m/s`, `bar`). -/
def IsAerationEquations (net : MetabolicNetwork M R KO) (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : Prop :=
  vars.otr = vars.our ∧ vars.our = vars.flux net.oxygenIdx * bp.molarMassO2 * vars.cBio / 1000 ∧
    vars.vFlowO2 = vars.our * vars.vCulture / bp.rhoO2 ∧
    vars.vFlowAir = vars.vFlowO2 / (21 / 100 : ℝ) ∧
    vars.otr = 3600 * vars.kLa * (1 - bp.phi) * bp.cO2Equil ∧
    vars.kLa = (1 / 500 : ℝ) * (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
      vars.superficialVel ^ (1 / 5 : ℝ) ∧
    vars.superficialVel = vars.vFlowAir / (3600 * vars.crossArea) ∧
    vars.crossArea = Real.pi / 4 * vars.diameter ^ 2 ∧
    vars.epsGas = (28 / 25 : ℝ) *
      (1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
      vars.superficialVel ^ (3 / 5 : ℝ) ∧
    vars.epsGas = vars.vGas / (vars.vGas + vars.vCulture) ∧
    vars.pCompress = (100000 / 3600000 : ℝ) * bp.p0 * vars.vFlowAir *
      (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
      ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1)

lemma isAerationEquations_def (net : MetabolicNetwork M R KO) (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : IsAerationEquations net bp vars =
      (vars.otr = vars.our ∧
        vars.our = vars.flux net.oxygenIdx * bp.molarMassO2 * vars.cBio / 1000 ∧
        vars.vFlowO2 = vars.our * vars.vCulture / bp.rhoO2 ∧
        vars.vFlowAir = vars.vFlowO2 / (21 / 100 : ℝ) ∧
        vars.otr = 3600 * vars.kLa * (1 - bp.phi) * bp.cO2Equil ∧
        vars.kLa = (1 / 500 : ℝ) * (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
          vars.superficialVel ^ (1 / 5 : ℝ) ∧
        vars.superficialVel = vars.vFlowAir / (3600 * vars.crossArea) ∧
        vars.crossArea = Real.pi / 4 * vars.diameter ^ 2 ∧
        vars.epsGas = (28 / 25 : ℝ) *
          (1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
          vars.superficialVel ^ (3 / 5 : ℝ) ∧
        vars.epsGas = vars.vGas / (vars.vGas + vars.vCulture) ∧
        vars.pCompress = (100000 / 3600000 : ℝ) * bp.p0 * vars.vFlowAir * (1 / bp.etaCompress) *
          (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1)) :=
  rfl
@[simp, grind =] lemma isAerationEquations_iff (net : MetabolicNetwork M R KO)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : IsAerationEquations net bp vars ↔
      vars.otr = vars.our ∧ vars.our = vars.flux net.oxygenIdx * bp.molarMassO2 * vars.cBio / 1000 ∧
        vars.vFlowO2 = vars.our * vars.vCulture / bp.rhoO2 ∧
        vars.vFlowAir = vars.vFlowO2 / (21 / 100 : ℝ) ∧
        vars.otr = 3600 * vars.kLa * (1 - bp.phi) * bp.cO2Equil ∧
        vars.kLa = (1 / 500 : ℝ) * (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
          vars.superficialVel ^ (1 / 5 : ℝ) ∧
        vars.superficialVel = vars.vFlowAir / (3600 * vars.crossArea) ∧
        vars.crossArea = Real.pi / 4 * vars.diameter ^ 2 ∧
        vars.epsGas = (28 / 25 : ℝ) *
          (1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
          vars.superficialVel ^ (3 / 5 : ℝ) ∧
        vars.epsGas = vars.vGas / (vars.vGas + vars.vCulture) ∧
        vars.pCompress = (100000 / 3600000 : ℝ) * bp.p0 * vars.vFlowAir * (1 / bp.etaCompress) *
          (bp.alpha / (bp.alpha - 1)) * ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) :=
  Iff.rfl
namespace IsAerationEquations
variable {net : MetabolicNetwork M R KO} {bp : BioreactorParams} {vars : BioreactorVars R KO}
lemma otr_eq_our (h : IsAerationEquations net bp vars) : vars.otr = vars.our := h.1
lemma our_eq (h : IsAerationEquations net bp vars) :
    vars.our = vars.flux net.oxygenIdx * bp.molarMassO2 * vars.cBio / 1000 := h.2.1
lemma vFlowO2_eq (h : IsAerationEquations net bp vars) :
    vars.vFlowO2 = vars.our * vars.vCulture / bp.rhoO2 := h.2.2.1
lemma vFlowAir_eq (h : IsAerationEquations net bp vars) :
    vars.vFlowAir = vars.vFlowO2 / (21 / 100 : ℝ) := h.2.2.2.1
lemma otr_eq_kLa (h : IsAerationEquations net bp vars) :
    vars.otr = 3600 * vars.kLa * (1 - bp.phi) * bp.cO2Equil := h.2.2.2.2.1
lemma kLa_eq (h : IsAerationEquations net bp vars) :
    vars.kLa = (1 / 500 : ℝ) * (1000 * vars.pAgitation / vars.vCulture) ^ (7 / 10 : ℝ) *
      vars.superficialVel ^ (1 / 5 : ℝ) := h.2.2.2.2.2.1
lemma superficialVel_eq (h : IsAerationEquations net bp vars) :
    vars.superficialVel = vars.vFlowAir / (3600 * vars.crossArea) := h.2.2.2.2.2.2.1
lemma crossArea_eq (h : IsAerationEquations net bp vars) :
    vars.crossArea = Real.pi / 4 * vars.diameter ^ 2 := h.2.2.2.2.2.2.2.1
lemma epsGas_corr_eq (h : IsAerationEquations net bp vars) :
    vars.epsGas = (28 / 25 : ℝ) *
      (1000 * vars.pAgitation / (vars.vCulture * bp.rhoCulture)) ^ (29 / 100 : ℝ) *
      vars.superficialVel ^ (3 / 5 : ℝ) := h.2.2.2.2.2.2.2.2.1
lemma epsGas_vol_eq (h : IsAerationEquations net bp vars) :
    vars.epsGas = vars.vGas / (vars.vGas + vars.vCulture) := h.2.2.2.2.2.2.2.2.2.1
lemma pCompress_eq (h : IsAerationEquations net bp vars) :
    vars.pCompress = (100000 / 3600000 : ℝ) * bp.p0 * vars.vFlowAir *
      (1 / bp.etaCompress) * (bp.alpha / (bp.alpha - 1)) *
      ((bp.pAir / bp.p0) ^ ((bp.alpha - 1) / bp.alpha) - 1) := h.2.2.2.2.2.2.2.2.2.2
lemma pCompress_eq_fromVolFlow (h : IsAerationEquations net bp vars) :
    vars.pCompress = compressorPowerFromVolFlow bp vars.vFlowAir := h.pCompress_eq
end IsAerationEquations

/-- Energy balance, metabolic heat correlation, repaired cooling-water heat transfer (using
`bp.tCoolingOut - bp.tCoolingIn` and `3600000`), and cooling-water pumping power in `kW`. -/
def IsCoolingEquations (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  vars.qTotal = vars.qAgitation + vars.qMet ∧ vars.qAgitation = vars.pAgitation ∧
    vars.qMet = 1000 * bp.delta * (vars.our * vars.vCulture / bp.molarMassO2) ∧
    vars.qTotal = vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000 ∧
    vars.pCooling = vars.mDotCooling * bp.gravity * (vars.heightCulture + vars.heightGas) /
      (3600000 * bp.etaPump)

lemma isCoolingEquations_def (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsCoolingEquations bp vars =
      (vars.qTotal = vars.qAgitation + vars.qMet ∧ vars.qAgitation = vars.pAgitation ∧
        vars.qMet = 1000 * bp.delta * (vars.our * vars.vCulture / bp.molarMassO2) ∧
        vars.qTotal = vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000 ∧
        vars.pCooling = vars.mDotCooling * bp.gravity * (vars.heightCulture + vars.heightGas) /
          (3600000 * bp.etaPump)) := rfl
@[simp, grind =] lemma isCoolingEquations_iff (bp : BioreactorParams)
    (vars : BioreactorVars R KO) : IsCoolingEquations bp vars ↔
      vars.qTotal = vars.qAgitation + vars.qMet ∧ vars.qAgitation = vars.pAgitation ∧
        vars.qMet = 1000 * bp.delta * (vars.our * vars.vCulture / bp.molarMassO2) ∧
        vars.qTotal = vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000 ∧
        vars.pCooling = vars.mDotCooling * bp.gravity * (vars.heightCulture + vars.heightGas) /
          (3600000 * bp.etaPump) := Iff.rfl
namespace IsCoolingEquations
variable {bp : BioreactorParams} {vars : BioreactorVars R KO}
lemma qTotal_eq (h : IsCoolingEquations bp vars) : vars.qTotal = vars.qAgitation + vars.qMet := h.1
lemma qAgitation_eq (h : IsCoolingEquations bp vars) : vars.qAgitation = vars.pAgitation := h.2.1
lemma qMet_eq (h : IsCoolingEquations bp vars) :
    vars.qMet = 1000 * bp.delta * (vars.our * vars.vCulture / bp.molarMassO2) := h.2.2.1
lemma qTotal_cooling_eq (h : IsCoolingEquations bp vars) :
    vars.qTotal = vars.mDotCooling * bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000 :=
  h.2.2.2.1
lemma pCooling_eq (h : IsCoolingEquations bp vars) :
    vars.pCooling = vars.mDotCooling * bp.gravity * (vars.heightCulture + vars.heightGas) /
      (3600000 * bp.etaPump) := h.2.2.2.2
end IsCoolingEquations

end EquationsAndParams

end Papers.arxiv_2507_10128
