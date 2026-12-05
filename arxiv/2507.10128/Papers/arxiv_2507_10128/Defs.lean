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

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bioprocess and Metabolic Network Nomenclature for `SimulKnockReactor`

Core mathematical structures and elementary knockout-count / flux-bound APIs for the simultaneous
bioreactor and microbial strain design optimization problem `SimulKnockReactor` and its antecedent
`SimulKnock` (`main.tex`, Sections 2.1–2.4, Table 1, and
Appendix Tables A.1–A.2).

## Main declarations

- `Papers.arxiv_2507_10128.MetabolicNetwork`: stoichiometric matrix $\boldsymbol{S}$,
  reaction-splitting mapping matrix $\boldsymbol{B}$, flux bounds $\boldsymbol{v}^{\mathrm{lower}}$,
  $\boldsymbol{v}^{\mathrm{upper}}$, distinguished reactions (biomass growth, substrate uptake,
  product excretion, oxygen uptake, strong-acid/base exchange reactions), and wild-type biomass
  reference flux $v_{\mathrm{bio,WT}}$.
- `Papers.arxiv_2507_10128.StrainParams`, `Papers.arxiv_2507_10128.BioreactorParams`: strain
  kinetics, molar mass, economic, operating, thermal, and pH parameters matching Tables A.1 and A.2.
- `Papers.arxiv_2507_10128.SimulKnockVars`, `Papers.arxiv_2507_10128.BioreactorVars`,
  `Papers.arxiv_2507_10128.FBADuals`: optimization variable records for `SimulKnock`,
  `SimulKnockReactor` (Table 1), and the single-level strong-duality FBA reformulation.
- `Papers.arxiv_2507_10128.knockoutCount`, `Papers.arxiv_2507_10128.lowerFluxBound`,
  `Papers.arxiv_2507_10128.upperFluxBound`, together with `_def`, `@[simp, grind =]` APIs and
  explicit non-degenerate `Fin 2`/`Fin 3` inhabitants (`sampleNetwork`, `sampleStrainParams`,
  `sampleBioreactorParams`, `sampleSimulKnockVars`, `sampleBioreactorVars`, `sampleFBADuals`).

## Source correspondence

`main.tex`:
- Nomenclature (ll. 1146–1252) and Section 2.1 (`\label{eq:max_STY}`–`\label{eq:lower_level_FBA}`,
  ll. 386–413).
- Section 2.2 (bioreactor design, ll. 472–692) and Section 2.3 (Table 1, ll. 720–765).
- Appendix Tables A.1 and A.2 (`\label{tab:fermentation_parameter_values}`, ll. 1267–1347).

## Formalization Notes

None in the structural nomenclature; see `README.md` (`## Formalization Notes`),
`Papers.arxiv_2507_10128.Errata`, and `Papers.arxiv_2507_10128.ErrataCostAndTableA2` for
compiled-source discrepancies in Section 2.2 equations and Table A.2 values.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### Core structures for metabolic networks, parameters, and optimization variables -/

/-- Genome-scale or core metabolic network with split irreversible reactions `R`, intracellular
metabolites `M`, and knockable reaction indices `KO`. -/
@[ext]
structure MetabolicNetwork (M R KO : Type*) where
  /-- Stoichiometric coefficient matrix $\boldsymbol{S}$ with metabolites as rows and split
  irreversible reactions as columns. -/
  stoich : Matrix M R ℝ
  /-- Incidence/mapping matrix $\boldsymbol{B}$ linking original reactions `KO` to split
  irreversible reactions `R`. -/
  knockoutMap : Matrix R KO ℝ
  /-- Baseline lower flux bounds $\boldsymbol{v}^{\mathrm{lower}}$. -/
  vLower : R → ℝ
  /-- Baseline upper flux bounds $\boldsymbol{v}^{\mathrm{upper}}$. -/
  vUpper : R → ℝ
  /-- Biomass (growth) reaction index. -/
  bioIdx : R
  /-- Substrate uptake reaction index. -/
  substrateIdx : R
  /-- Target product secretion reaction index. -/
  productIdx : R
  /-- Oxygen uptake reaction index. -/
  oxygenIdx : R
  /-- Set of strong-acid exchange reaction indices contributing positively to proton balance. -/
  strongAcids : Finset R
  /-- Set of strong-base exchange reaction indices contributing negatively to proton balance. -/
  strongBases : Finset R
  /-- Wild-type reference biomass growth rate $v_{\mathrm{bio,WT}}$. -/
  vBioWT : ℝ

/-- Strain and fermentation kinetic parameters for `SimulKnock` and `SimulKnockReactor`. -/
@[ext]
structure StrainParams where
  /-- Maximum allowable number of reaction knockouts $\kappa$. -/
  maxKnockouts : ℕ
  /-- Minimum fraction $f \in [0, 1]$ of wild-type biomass flux enforced in FBA. -/
  biomassFraction : ℝ
  /-- Monod half-saturation constant $K_S$. -/
  monodConstant : ℝ
  /-- Substrate molar mass $M_S$. -/
  molarMassSubstrate : ℝ
  /-- Product molar mass $M_P$. -/
  molarMassProduct : ℝ
  /-- Optimal (uninhibited) maximum growth rate $v_{\mathrm{bio}}^{\mathrm{opt}}$. -/
  vBioOpt : ℝ
  /-- Number of carbon atoms per substrate molecule (for carbon molar yield). -/
  carbonSubstrate : ℝ
  /-- Number of carbon atoms per product molecule (for carbon molar yield). -/
  carbonProduct : ℝ

/-- Bioreactor sizing, cost, pH, aeration, and cooling parameters (Table A.2). -/
@[ext]
structure BioreactorParams where
  /-- Polytropic exponent $\alpha$ for air compression. -/
  alpha : ℝ
  /-- Headspace volume multiplier $\beta$
  ($V_R = \beta (V_{\mathrm{culture}} + V_{\mathrm{gas}})$). -/
  beta : ℝ
  /-- Correlation parameter $\delta$ relating metabolic heat to oxygen uptake. -/
  delta : ℝ
  /-- Isentropic compressor efficiency $\eta_{\mathrm{compress}}$. -/
  etaCompress : ℝ
  /-- Cooling-water pump efficiency $\eta_{\mathrm{pump}}$. -/
  etaPump : ℝ
  /-- Density of the cooling medium $\rho_{\mathrm{cooling}}$. -/
  rhoCooling : ℝ
  /-- Density of the fermentation broth $\rho_{\mathrm{culture}}$. -/
  rhoCulture : ℝ
  /-- Oxygen gas density $\rho_{O_2}$ at culture temperature. -/
  rhoO2 : ℝ
  /-- Dissolved oxygen fraction $\varphi$ ($c_{O_2} = \varphi \, c_{O_2,\mathrm{equil}}$). -/
  phi : ℝ
  /-- Equilibrium oxygen solubility $c_{O_2,\mathrm{equil}}$ at culture temperature. -/
  cO2Equil : ℝ
  /-- Specific heat capacity of cooling water $c_{p,\mathrm{heat}}$. -/
  cPHeat : ℝ
  /-- Specific cost of acidic pH control agent $C_{\mathrm{acid}}$. -/
  costAcid : ℝ
  /-- Specific cost of basic pH control agent $C_{\mathrm{base}}$. -/
  costBase : ℝ
  /-- Specific cost of cooling water $C_{\mathrm{cooling}}$. -/
  costCooling : ℝ
  /-- Specific electrical power cost $C_{\mathrm{Power}}$. -/
  costPower : ℝ
  /-- Reference bioreactor investment cost $C_{R,\mathrm{ref}}$. -/
  costReactorRef : ℝ
  /-- Specific substrate cost $C_S$. -/
  costS : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ
  /-- Molar mass of acidic pH control agent $M_{\mathrm{acid}}$. -/
  molarMassAcid : ℝ
  /-- Molar mass of basic pH control agent $M_{\mathrm{base}}$. -/
  molarMassBase : ℝ
  /-- Molar mass of molecular oxygen $M_{O_2}$. -/
  molarMassO2 : ℝ
  /-- Upper bound $n_R^{\mathrm{upper}}$ on parallel reactors. -/
  nRUpper : ℕ
  /-- Ambient atmospheric pressure $p^0$. -/
  p0 : ℝ
  /-- Compressed air discharge pressure $p_{\mathrm{air}}$. -/
  pAir : ℝ
  /-- Lower operational vital-zone bound $\mathrm{pH}^{\mathrm{lower}}$. -/
  pHLower : ℝ
  /-- Cardinal pH model upper zero-growth bound $\mathrm{pH}^{\max}$. -/
  pHMax : ℝ
  /-- Cardinal pH model lower zero-growth bound $\mathrm{pH}^{\min}$. -/
  pHMin : ℝ
  /-- Cardinal pH model optimal growth $\mathrm{pH}^{\mathrm{opt}}$. -/
  pHOpt : ℝ
  /-- Upper operational vital-zone bound $\mathrm{pH}^{\mathrm{upper}}$. -/
  pHUpper : ℝ
  /-- Aspect ratio $q = H_{\mathrm{culture}} / D$ of fermentation culture height to diameter. -/
  aspectRatio : ℝ
  /-- Capital amortization horizon $t_{\mathrm{amortization}}$. -/
  tAmortization : ℝ
  /-- Annual operating hours $t_{\mathrm{annual}}$. -/
  tAnnual : ℝ
  /-- Fermentation culture temperature $T_{\mathrm{culture}}$. -/
  tCulture : ℝ
  /-- Cooling water inlet temperature $T_{\mathrm{cooling}}^{\mathrm{in}}$. -/
  tCoolingIn : ℝ
  /-- Cooling water outlet temperature $T_{\mathrm{cooling}}^{\mathrm{out}}$. -/
  tCoolingOut : ℝ
  /-- Tabulated cooling water mean temperature $T_{\mathrm{mean}}$. -/
  tMean : ℝ
  /-- Ideal gas constant $R$. -/
  idealGasConst : ℝ
  /-- Reference bioreactor volume $V_{R,\mathrm{ref}}$. -/
  vRRef : ℝ
  /-- Upper bound $V_R^{\mathrm{upper}}$ on individual reactor volume. -/
  vRUpper : ℝ
  /-- Target annual product capacity $m_{P,\mathrm{annual}}$. -/
  annualProdCapacity : ℝ

/-- Upper- and lower-level optimization variables for the antecedent formulation `SimulKnock`. -/
@[ext]
structure SimulKnockVars (R KO : Type*) where
  /-- Binary reaction knockout vector $\boldsymbol{y}$ ($y_i = 0$ removes reaction $i$). -/
  knockouts : KO → ℝ
  /-- Substrate feed concentration $c_{S,\mathrm{Feed}}$. -/
  cSFeed : ℝ
  /-- Effluent target product concentration $c_P$. -/
  cP : ℝ
  /-- Biomass concentration $c_{\mathrm{bio}}$ in the CSTR. -/
  cBio : ℝ
  /-- Metabolic flux vector $\boldsymbol{v}$ across split reactions. -/
  flux : R → ℝ

/-- Complete optimization variable vector for the combined formulation `SimulKnockReactor`
(Table 1). -/
@[ext]
structure BioreactorVars (R KO : Type*) where
  /-- Binary reaction knockout vector $\boldsymbol{y}$. -/
  knockouts : KO → ℝ
  /-- Substrate feed concentration $c_{S,\mathrm{Feed}}$. -/
  cSFeed : ℝ
  /-- Effluent target product concentration $c_P$. -/
  cP : ℝ
  /-- Biomass concentration $c_{\mathrm{bio}}$ in the CSTR. -/
  cBio : ℝ
  /-- Metabolic flux vector $\boldsymbol{v}$ across split reactions. -/
  flux : R → ℝ
  /-- Added acidic pH control agent molar concentration $c_{\mathrm{acid}}$. -/
  cAcid : ℝ
  /-- Added basic pH control agent molar concentration $c_{\mathrm{base}}$. -/
  cBase : ℝ
  /-- Equilibrium hydrogen ion concentration $c_{H^+}$. -/
  cHPlus : ℝ
  /-- Broth pH value. -/
  pH : ℝ
  /-- Cardinal pH growth inhibition factor $\gamma \in (0, 1]$. -/
  gamma : ℝ
  /-- pH-inhibited maximum growth rate $v_{\mathrm{bio}}^{\max}$. -/
  vBioMax : ℝ
  /-- Volumetric hourly reactor outflow rate $\dot{V}$. -/
  vFlowOut : ℝ
  /-- Fermentation culture liquid volume $V_{\mathrm{culture}}$ per reactor. -/
  vCulture : ℝ
  /-- Dispersed gas holdup volume $V_{\mathrm{gas}}$ per reactor. -/
  vGas : ℝ
  /-- Total vessel volume $V_R$ per reactor. -/
  vReactor : ℝ
  /-- Reactor cylindrical diameter $D$. -/
  diameter : ℝ
  /-- Fermentation culture liquid height $H_{\mathrm{culture}}$. -/
  heightCulture : ℝ
  /-- Gas headspace/holdup cylindrical height $H_{\mathrm{gas}}$. -/
  heightGas : ℝ
  /-- Number of identical parallel reactors $n_R$ ($n_R = 1$ without numbering-up). -/
  numReactors : ℕ
  /-- Oxygen uptake rate $\mathrm{OUR}$. -/
  our : ℝ
  /-- Oxygen transfer rate $\mathrm{OTR}$. -/
  otr : ℝ
  /-- Required volumetric oxygen gas flow rate $\dot{V}_{O_2}$ per reactor. -/
  vFlowO2 : ℝ
  /-- Required volumetric air flow rate $\dot{V}_{\mathrm{air}}$ per reactor. -/
  vFlowAir : ℝ
  /-- Volumetric oxygen mass transfer coefficient $k_L a$. -/
  kLa : ℝ
  /-- Superficial gas velocity $u_s$. -/
  superficialVel : ℝ
  /-- Reactor cross-sectional area $A_{\mathrm{cross}}$. -/
  crossArea : ℝ
  /-- Fractional gas holdup $\epsilon_{\mathrm{gas}}$. -/
  epsGas : ℝ
  /-- Agitation power input $P_{\mathrm{agitation}}$ per reactor. -/
  pAgitation : ℝ
  /-- Compressor power input $P_{\mathrm{compress}}$ per reactor. -/
  pCompress : ℝ
  /-- Total heat generation rate $\dot{Q}$ per reactor. -/
  qTotal : ℝ
  /-- Heat generated by mechanical agitation $\dot{Q}_{\mathrm{agitation}}$. -/
  qAgitation : ℝ
  /-- Metabolic heat generation rate $\dot{Q}_{\mathrm{met}}$. -/
  qMet : ℝ
  /-- Cooling water mass flow rate $\dot{m}_{\mathrm{cooling}}$. -/
  mDotCooling : ℝ
  /-- Cooling water pumping power $P_{\mathrm{cooling}}$. -/
  pCooling : ℝ
  /-- Bioreactor vessel capital investment cost $C_R$. -/
  costReactor : ℝ
  /-- Compressor capital investment cost $C_{\mathrm{compress}}$. -/
  costCompress : ℝ

/-- Dual multipliers for the single-level strong-duality reformulation of the lower-level
FBA linear program. -/
@[ext]
structure FBADuals (M R : Type*) where
  /-- Dual multipliers $\boldsymbol{\mu}$ for stoichiometric balance
  $\boldsymbol{S}\boldsymbol{v} = \boldsymbol{0}$. -/
  muStoich : M → ℝ
  /-- Nonnegative dual multiplier $\lambda_{\mathrm{bio}}$ for biomass threshold
  $v_{\mathrm{bio}} \ge f v_{\mathrm{bio,WT}}$. -/
  lambdaBio : ℝ
  /-- Nonnegative dual multipliers $\boldsymbol{\alpha}^L$ for lower flux bounds. -/
  alphaLower : R → ℝ
  /-- Nonnegative dual multipliers $\boldsymbol{\alpha}^U$ for upper flux bounds. -/
  alphaUpper : R → ℝ

/-! ### Elementary knockout-count and flux-bound operations -/

section FluxOperations

variable {M R KO : Type*}

/-- Total number of reaction knockouts $\sum_{i=1}^r (1 - y_i)$. -/
def knockoutCount [Fintype KO] (y : KO → ℝ) : ℝ :=
  ∑ i : KO, (1 - y i)

lemma knockoutCount_def [Fintype KO] (y : KO → ℝ) :
    knockoutCount y = ∑ i : KO, (1 - y i) := rfl

@[simp, grind =] lemma knockoutCount_apply [Fintype KO] (y : KO → ℝ) :
    knockoutCount y = ∑ i : KO, (1 - y i) := rfl

/-- Evaluating `knockoutCount` at the all-active vector `fun _ ↦ 1` yields zero. -/
theorem knockoutCount_ones [Fintype KO] :
    knockoutCount (fun _ : KO ↦ (1 : ℝ)) = 0 := by
  simp [knockoutCount_apply]

/-- A binary knockout vector whose knockout count is at most `0` keeps every reaction active. -/
theorem eq_one_of_isBinaryVec_of_knockoutCount_le_zero [Fintype KO] {y : KO → ℝ}
    (hy : Optimization.IsBinaryVec y) (hcount : knockoutCount y ≤ 0) (i : KO) :
    y i = 1 := by
  have hnonneg : ∀ k : KO, 0 ≤ 1 - y k := fun k ↦
    sub_nonneg.mpr (hy.isUnitIntervalVec k).2
  have hzero : 1 - y i = 0 := by
    have hsum : ∑ k : KO, (1 - y k) = 0 :=
      le_antisymm hcount (Finset.sum_nonneg fun k _ ↦ hnonneg k)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hsum i
      (Finset.mem_univ i)
  linarith

/-- Lower flux bound $v_j^{\mathrm{lower}} (\boldsymbol{B}\boldsymbol{y})_j$ after applying
reaction knockouts $\boldsymbol{y}$. -/
def lowerFluxBound [Fintype KO] (net : MetabolicNetwork M R KO) (y : KO → ℝ) (j : R) : ℝ :=
  net.vLower j * (net.knockoutMap *ᵥ y) j

lemma lowerFluxBound_def [Fintype KO] (net : MetabolicNetwork M R KO) (y : KO → ℝ) (j : R) :
    lowerFluxBound net y j = net.vLower j * (net.knockoutMap *ᵥ y) j := rfl

@[simp, grind =] lemma lowerFluxBound_apply [Fintype KO] (net : MetabolicNetwork M R KO)
    (y : KO → ℝ) (j : R) :
    lowerFluxBound net y j = net.vLower j * (net.knockoutMap *ᵥ y) j := rfl

/-- Upper flux bound $v_j^{\mathrm{upper}} (\boldsymbol{B}\boldsymbol{y})_j$ after applying
reaction knockouts $\boldsymbol{y}$. -/
def upperFluxBound [Fintype KO] (net : MetabolicNetwork M R KO) (y : KO → ℝ) (j : R) : ℝ :=
  net.vUpper j * (net.knockoutMap *ᵥ y) j

lemma upperFluxBound_def [Fintype KO] (net : MetabolicNetwork M R KO) (y : KO → ℝ) (j : R) :
    upperFluxBound net y j = net.vUpper j * (net.knockoutMap *ᵥ y) j := rfl

@[simp, grind =] lemma upperFluxBound_apply [Fintype KO] (net : MetabolicNetwork M R KO)
    (y : KO → ℝ) (j : R) :
    upperFluxBound net y j = net.vUpper j * (net.knockoutMap *ᵥ y) j := rfl

/-- Whenever `0 ≤ (net.knockoutMap *ᵥ y) j` and `net.vLower j ≤ net.vUpper j`, the knocked-out
lower flux bound does not exceed the upper flux bound at reaction `j`. -/
theorem lowerFluxBound_le_upperFluxBound_of_vLower_le_vUpper [Fintype KO]
    {net : MetabolicNetwork M R KO} {y : KO → ℝ} {j : R}
    (hmap : 0 ≤ (net.knockoutMap *ᵥ y) j) (hle : net.vLower j ≤ net.vUpper j) :
    lowerFluxBound net y j ≤ upperFluxBound net y j :=
  mul_le_mul_of_nonneg_right hle hmap

end FluxOperations

/-! ### Non-degenerate `Fin 2` / `Fin 3` baseline instances -/

section SampleInstances

/-- Minimal non-degenerate 2-metabolite, 3-reaction metabolic network with one substrate uptake
(`0`), one biomass reaction (`1`), and one knockable product secretion reaction (`2`). -/
def sampleNetwork : MetabolicNetwork (Fin 2) (Fin 3) (Fin 2) where
  stoich := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -1
    | 0, 2 => -1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => -1
  knockoutMap := Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 0
    | 2, 1 => 1
  vLower := fun _ ↦ 0
  vUpper := fun j ↦ match j with | 0 => 10 | 1 => 1 | 2 => 10
  bioIdx := 1
  substrateIdx := 0
  productIdx := 2
  oxygenIdx := 0
  strongAcids := ∅
  strongBases := ∅
  vBioWT := 1

/-- Baseline `StrainParams` matching Table A.1 kinetic defaults for glucose/formate. -/
noncomputable def sampleStrainParams : StrainParams where
  maxKnockouts := 1
  biomassFraction := 1 / 10
  monodConstant := 11 / 250
  molarMassSubstrate := 9 / 50
  molarMassProduct := 23 / 500
  vBioOpt := 73 / 100
  carbonSubstrate := 6
  carbonProduct := 1

/-- Unfolding equality for `sampleStrainParams`. -/
lemma sampleStrainParams_def :
    sampleStrainParams =
      { maxKnockouts := 1, biomassFraction := 1 / 10, monodConstant := 11 / 250,
        molarMassSubstrate := 9 / 50, molarMassProduct := 23 / 500, vBioOpt := 73 / 100,
        carbonSubstrate := 6, carbonProduct := 1 } := rfl

/-- Baseline `BioreactorParams` matching Table A.2 defaults in SI-coherent units. -/
noncomputable def sampleBioreactorParams : BioreactorParams where
  alpha := 7 / 5
  beta := 6 / 5
  delta := 13 / 100
  etaCompress := 7 / 10
  etaPump := 7 / 10
  rhoCooling := 1000
  rhoCulture := 1000
  rhoO2 := 127 / 100
  phi := 3 / 10
  cO2Equil := 17 / 2500
  cPHeat := 4184
  costAcid := 8 / 125
  costBase := 29 / 100
  costCooling := 17 / 100
  costPower := 3 / 50
  costReactorRef := 40000
  costS := 79 / 100
  gravity := 981 / 100
  molarMassAcid := 981 / 10
  molarMassBase := 40
  molarMassO2 := 32
  nRUpper := 10
  p0 := 1
  pAir := 5 / 2
  pHLower := 9 / 2
  pHMax := 9
  pHMin := 4
  pHOpt := 7
  pHUpper := 15 / 2
  aspectRatio := 5 / 2
  tAmortization := 15
  tAnnual := 8400
  tCulture := 30315 / 100
  tCoolingIn := 28815 / 100
  tCoolingOut := 29815 / 100
  tMean := 29315 / 100
  idealGasConst := 83145 / 10000
  vRRef := 1 / 2
  vRUpper := 10
  annualProdCapacity := 1000

/-- Unfolding equality for `sampleBioreactorParams`. -/
lemma sampleBioreactorParams_def :
    sampleBioreactorParams =
      { alpha := 7 / 5, beta := 6 / 5, delta := 13 / 100, etaCompress := 7 / 10,
        etaPump := 7 / 10, rhoCooling := 1000, rhoCulture := 1000, rhoO2 := 127 / 100,
        phi := 3 / 10, cO2Equil := 17 / 2500, cPHeat := 4184, costAcid := 8 / 125,
        costBase := 29 / 100, costCooling := 17 / 100, costPower := 3 / 50,
        costReactorRef := 40000, costS := 79 / 100, gravity := 981 / 100,
        molarMassAcid := 981 / 10, molarMassBase := 40, molarMassO2 := 32,
        nRUpper := 10, p0 := 1, pAir := 5 / 2, pHLower := 9 / 2, pHMax := 9,
        pHMin := 4, pHOpt := 7, pHUpper := 15 / 2, aspectRatio := 5 / 2,
        tAmortization := 15, tAnnual := 8400, tCulture := 30315 / 100,
        tCoolingIn := 28815 / 100, tCoolingOut := 29815 / 100, tMean := 29315 / 100,
        idealGasConst := 83145 / 10000, vRRef := 1 / 2, vRUpper := 10,
        annualProdCapacity := 1000 } := rfl

/-- Concrete `SimulKnockVars` inhabitant on `Fin 3` reactions and `Fin 2` knockouts. -/
def sampleSimulKnockVars : SimulKnockVars (Fin 3) (Fin 2) where
  knockouts := fun _ ↦ 1
  cSFeed := 1
  cP := 1
  cBio := 1
  flux := fun _ ↦ 1

/-- Concrete `BioreactorVars` inhabitant at unit operating point on `Fin 3` reactions. -/
noncomputable def sampleBioreactorVars : BioreactorVars (Fin 3) (Fin 2) where
  knockouts := fun _ ↦ 1
  cSFeed := 1
  cP := 1
  cBio := 1
  flux := fun _ ↦ 1
  cAcid := 0
  cBase := 0
  cHPlus := 1 / 10 ^ 7
  pH := 7
  gamma := 1
  vBioMax := 73 / 100
  vFlowOut := 1
  vCulture := 1
  vGas := 1 / 5
  vReactor := 36 / 25
  diameter := 1
  heightCulture := 5 / 2
  heightGas := 1 / 2
  numReactors := 1
  our := 1
  otr := 1
  vFlowO2 := 1
  vFlowAir := 5
  kLa := 1
  superficialVel := 1
  crossArea := 1
  epsGas := 1 / 6
  pAgitation := 1
  pCompress := 1
  qTotal := 1
  qAgitation := 1 / 2
  qMet := 1 / 2
  mDotCooling := 1
  pCooling := 1
  costReactor := 40000
  costCompress := 5840

/-- Concrete `FBADuals` inhabitant on `Fin 2` metabolites and `Fin 3` reactions. -/
def sampleFBADuals : FBADuals (Fin 2) (Fin 3) where
  muStoich := fun _ ↦ 0
  lambdaBio := 0
  alphaLower := fun _ ↦ 0
  alphaUpper := fun _ ↦ 0

/-- Confirm that the baseline `Fin 3 → ℝ` flux space is nontrivial. -/
theorem nontrivial_sample_flux_space : Nontrivial (Fin 3 → ℝ) := inferInstance

end SampleInstances

end Papers.arxiv_2507_10128
