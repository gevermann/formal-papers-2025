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

public import Papers.arxiv_2507_10128.BioreactorPhysics
public import Papers.arxiv_2507_10128.BioreactorScaling
public import Papers.arxiv_2507_10128.SimulKnock

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `SimulKnockReactor`: Combined Bilevel Bioreactor and Microbial Strain Design

Formalization of the combined bilevel optimization formulation `SimulKnockReactor`, its single-level
strong-duality reformulation, objective equivalence, physical positivity consequences, bridges to
`OptKnock` and `SimulKnock`, and Table 1 degree-of-freedom uniqueness
(`main.tex`, Sections 2.3–2.4). Economies-of-scale power-law scaling
theorems live in `Papers.arxiv_2507_10128.BioreactorScaling`, structural properties (knockout
budgets, core-to-GEM embeddings, residence time) live in
`Papers.arxiv_2507_10128.SimulKnockReactorProperties`, and constructive non-vacuity witnesses live
in `Papers.arxiv_2507_10128.SimulKnockReactorWitnesses`.

## Main declarations

- **Combined `SimulKnockReactor` formulation**:
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorSingleLevelFeasible`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorOptimal`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorSingleLevelOptimal`, with `_def`,
  `@[simp, grind =] _iff`, and dot-notation projection lemmas.
- **Strong-duality & objective equivalence**:
  `Papers.arxiv_2507_10128.isSimulKnockReactorFeasible_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.isSimulKnockReactorOptimal_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.isMin_hourlyCost_iff_isMin_specificCost`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorOptimal.le_specificCost`.
- **Positivity & bridges**:
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.vFlowOut_pos`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.vCulture_pos`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.qTotal_pos`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.mDotCooling_pos`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.pCooling_nonneg`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.pCompress_nonneg`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.hourlyCost_nonneg`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.specificCost_nonneg`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.isOptKnockFeasible`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.toSimulKnockVars`,
  `Papers.arxiv_2507_10128.IsSimulKnockReactorFeasible.isSimulKnockFeasible_of_pH_eq_pHOpt`.
- **Table 1 degree-of-freedom uniqueness**:
  `Papers.arxiv_2507_10128.eq_of_isSimulKnockReactorFeasible`,
  `Papers.arxiv_2507_10128.eq_of_isSimulKnockReactorFeasible_of_cSFeed`.

## Source correspondence

`main.tex`:
- Section 2.3 (ll. 693–765, Table 1 `\label{tab:comparison_SimulKnock_Extension}`): combined
  bilevel formulation `SimulKnockReactor` and degree-of-freedom structure.
- Section 2.4 (ll. 767–774): strong-duality single-level reformulation.

## Formalization Notes

None beyond the Section 2.2 unit-coherence and sign discrepancies already documented in
`Papers.arxiv_2507_10128.BioreactorPhysics` and `Papers.arxiv_2507_10128.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

/-! ### Combined `SimulKnockReactor` bilevel and single-level formulations -/

section CombinedFormulation

section Bilevel
variable {M R KO : Type*} [Fintype R] [Fintype KO]

/-- Feasibility of `vars` in the combined bilevel `SimulKnockReactor` formulation: binary knockout
vector within `sp.maxKnockouts`, domain/positivity/bounds guards, Monod substrate and product mass
balances using pH-inhibited `vars.vBioMax`, all five bioreactor subsystem equation bundles, and
lower-level FBA primal optimality. -/
def IsSimulKnockReactorFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧
    0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧ 0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧
    0 < vars.flux net.bioIdx ∧ vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
    0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
    vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) = 0 ∧
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 ∧
    IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
    IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
    IsCoolingEquations bp vars ∧ IsFBAPrimalOptimal net sp vars.knockouts vars.flux

lemma isSimulKnockReactorFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsSimulKnockReactorFeasible net sp bp vars =
      (Optimization.IsBinaryVec vars.knockouts ∧
        knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧
        0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧ 0 < vars.flux net.bioIdx ∧
        vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
        0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
        -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
          (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax
            (vars.flux net.bioIdx)) = 0 ∧
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
        IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
        IsCoolingEquations bp vars ∧ IsFBAPrimalOptimal net sp vars.knockouts vars.flux) := rfl

variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars vars' : BioreactorVars R KO}

@[simp, grind =] lemma isSimulKnockReactorFeasible_iff :
    IsSimulKnockReactorFeasible net sp bp vars ↔
      Optimization.IsBinaryVec vars.knockouts ∧
        knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧
        0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧ 0 < vars.flux net.bioIdx ∧
        vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
        0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
        -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
          (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax
            (vars.flux net.bioIdx)) = 0 ∧
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
        IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
        IsCoolingEquations bp vars ∧ IsFBAPrimalOptimal net sp vars.knockouts vars.flux := Iff.rfl

namespace IsSimulKnockReactorFeasible
lemma isBinaryVec (h : IsSimulKnockReactorFeasible net sp bp vars) :
    Optimization.IsBinaryVec vars.knockouts := h.1
lemma knockoutCount_le (h : IsSimulKnockReactorFeasible net sp bp vars) :
    knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) := h.2.1
lemma cSFeed_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) : 0 ≤ vars.cSFeed := h.2.2.1
lemma cP_pos (h : IsSimulKnockReactorFeasible net sp bp vars) : 0 < vars.cP := h.2.2.2.1
lemma cBio_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) : 0 ≤ vars.cBio := h.2.2.2.2.1
lemma cAcid_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 ≤ vars.cAcid := h.2.2.2.2.2.1
lemma cBase_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 ≤ vars.cBase := h.2.2.2.2.2.2.1
lemma bio_pos (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 < vars.flux net.bioIdx := h.2.2.2.2.2.2.2.1
lemma bio_lt_vBioMax (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.flux net.bioIdx < vars.vBioMax := h.2.2.2.2.2.2.2.2.1
lemma pAgitation_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 ≤ vars.pAgitation := h.2.2.2.2.2.2.2.2.2.1
lemma diameter_pos (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 < vars.diameter := h.2.2.2.2.2.2.2.2.2.2.1
lemma vGas_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars) :
    0 ≤ vars.vGas := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma epsGas_lt_one (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.epsGas < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma one_le_numReactors (h : IsSimulKnockReactorFeasible net sp bp vars) :
    1 ≤ vars.numReactors := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma numReactors_le (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.numReactors ≤ bp.nRUpper := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma vReactor_le (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.vReactor ≤ bp.vRUpper := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma substrate_mass_balance (h : IsSimulKnockReactorFeasible net sp bp vars) :
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma product_mass_balance (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isCapexEquations (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsCapexEquations bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isReactorSizingEquations (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsReactorSizingEquations net bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isPHControlEquations (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsPHControlEquations net sp bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isAerationEquations (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsAerationEquations net bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isCoolingEquations (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsCoolingEquations bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isFBAPrimalOptimal (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsFBAPrimalOptimal net sp vars.knockouts vars.flux :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end IsSimulKnockReactorFeasible

/-- Optimality in the bilevel `SimulKnockReactor` problem: `vars` is feasible and minimizes
`hourlyCost bp` over all feasible bioreactor and strain assignments. -/
def IsSimulKnockReactorOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) : Prop :=
  IsSimulKnockReactorFeasible net sp bp vars ∧
    ∀ vars' : BioreactorVars R KO,
      IsSimulKnockReactorFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars'

lemma isSimulKnockReactorOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) :
    IsSimulKnockReactorOptimal net sp bp vars =
      (IsSimulKnockReactorFeasible net sp bp vars ∧ ∀ vars' : BioreactorVars R KO,
        IsSimulKnockReactorFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars') :=
  rfl

@[simp, grind =] lemma isSimulKnockReactorOptimal_iff :
    IsSimulKnockReactorOptimal net sp bp vars ↔
      IsSimulKnockReactorFeasible net sp bp vars ∧ ∀ vars' : BioreactorVars R KO,
        IsSimulKnockReactorFeasible net sp bp vars' → hourlyCost bp vars ≤ hourlyCost bp vars' :=
  Iff.rfl

/-- An optimal `SimulKnockReactor` solution is feasible. -/
theorem IsSimulKnockReactorOptimal.isSimulKnockReactorFeasible
    (h : IsSimulKnockReactorOptimal net sp bp vars) :
    IsSimulKnockReactorFeasible net sp bp vars := h.1

/-- An optimal `SimulKnockReactor` solution attains hourly cost at most that of any feasible point.
-/
theorem IsSimulKnockReactorOptimal.le_hourlyCost
    (h : IsSimulKnockReactorOptimal net sp bp vars)
    (h' : IsSimulKnockReactorFeasible net sp bp vars') :
    hourlyCost bp vars ≤ hourlyCost bp vars' := h.2 vars' h'

end Bilevel

section SingleLevel
variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]

/-- Single-level strong-duality feasibility for `SimulKnockReactor`: all upper-level constraints
and bioreactor subsystem equations together with `IsFBASingleLevelOptimal`. -/
def IsSimulKnockReactorSingleLevelFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) (d : FBADuals M R) : Prop :=
  Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧
    0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧ 0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧
    0 < vars.flux net.bioIdx ∧ vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
    0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
    vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) = 0 ∧
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 ∧
    IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
    IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
    IsCoolingEquations bp vars ∧ IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d

lemma isSimulKnockReactorSingleLevelFeasible_def (net : MetabolicNetwork M R KO)
    (sp : StrainParams) (bp : BioreactorParams) (vars : BioreactorVars R KO) (d : FBADuals M R) :
    IsSimulKnockReactorSingleLevelFeasible net sp bp vars d =
      (Optimization.IsBinaryVec vars.knockouts ∧
        knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧
        0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧ 0 < vars.flux net.bioIdx ∧
        vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
        0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
        -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
          (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax
            (vars.flux net.bioIdx)) = 0 ∧
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
        IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
        IsCoolingEquations bp vars ∧
        IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d) := rfl

variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars vars' : BioreactorVars R KO} {d d' : FBADuals M R}

@[simp, grind =] lemma isSimulKnockReactorSingleLevelFeasible_iff :
    IsSimulKnockReactorSingleLevelFeasible net sp bp vars d ↔
      Optimization.IsBinaryVec vars.knockouts ∧
        knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 < vars.cP ∧
        0 ≤ vars.cBio ∧ 0 ≤ vars.cAcid ∧ 0 ≤ vars.cBase ∧ 0 < vars.flux net.bioIdx ∧
        vars.flux net.bioIdx < vars.vBioMax ∧ 0 ≤ vars.pAgitation ∧
        0 < vars.diameter ∧ 0 ≤ vars.vGas ∧ vars.epsGas < 1 ∧ 1 ≤ vars.numReactors ∧
        vars.numReactors ≤ bp.nRUpper ∧ vars.vReactor ≤ bp.vRUpper ∧
        -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
          (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax
            (vars.flux net.bioIdx)) = 0 ∧
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsCapexEquations bp vars ∧ IsReactorSizingEquations net bp vars ∧
        IsPHControlEquations net sp bp vars ∧ IsAerationEquations net bp vars ∧
        IsCoolingEquations bp vars ∧
        IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d := Iff.rfl

namespace IsSimulKnockReactorSingleLevelFeasible
lemma isBinaryVec (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    Optimization.IsBinaryVec vars.knockouts := h.1
lemma knockoutCount_le (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) := h.2.1
lemma cSFeed_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.cSFeed := h.2.2.1
lemma cP_pos (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 < vars.cP := h.2.2.2.1
lemma cBio_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.cBio := h.2.2.2.2.1
lemma cAcid_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.cAcid := h.2.2.2.2.2.1
lemma cBase_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.cBase := h.2.2.2.2.2.2.1
lemma bio_pos (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 < vars.flux net.bioIdx := h.2.2.2.2.2.2.2.1
lemma bio_lt_vBioMax (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    vars.flux net.bioIdx < vars.vBioMax := h.2.2.2.2.2.2.2.2.1
lemma pAgitation_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.pAgitation := h.2.2.2.2.2.2.2.2.2.1
lemma diameter_pos (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 < vars.diameter := h.2.2.2.2.2.2.2.2.2.2.1
lemma vGas_nonneg (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    0 ≤ vars.vGas := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma epsGas_lt_one (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    vars.epsGas < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma one_le_numReactors (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    1 ≤ vars.numReactors := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma numReactors_le (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    vars.numReactors ≤ bp.nRUpper := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma vReactor_le (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    vars.vReactor ≤ bp.vRUpper := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma substrate_mass_balance (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant vars.vBioMax (vars.flux net.bioIdx)) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma product_mass_balance (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isCapexEquations (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsCapexEquations bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isReactorSizingEquations (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsReactorSizingEquations net bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isPHControlEquations (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsPHControlEquations net sp bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isAerationEquations (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsAerationEquations net bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isCoolingEquations (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsCoolingEquations bp vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma isFBASingleLevelOptimal (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Any single-level feasible `(vars, d)` yields bilevel `SimulKnockReactor` feasibility of `vars`.
-/
theorem isSimulKnockReactorFeasible (h : IsSimulKnockReactorSingleLevelFeasible net sp bp vars d) :
    IsSimulKnockReactorFeasible net sp bp vars :=
  ⟨h.isBinaryVec, h.knockoutCount_le, h.cSFeed_nonneg, h.cP_pos, h.cBio_nonneg, h.cAcid_nonneg,
    h.cBase_nonneg, h.bio_pos, h.bio_lt_vBioMax, h.pAgitation_nonneg, h.diameter_pos,
    h.vGas_nonneg, h.epsGas_lt_one, h.one_le_numReactors, h.numReactors_le, h.vReactor_le,
    h.substrate_mass_balance, h.product_mass_balance, h.isCapexEquations,
    h.isReactorSizingEquations, h.isPHControlEquations, h.isAerationEquations, h.isCoolingEquations,
    h.isFBASingleLevelOptimal.isFBAPrimalOptimal⟩
end IsSimulKnockReactorSingleLevelFeasible

/-- **Bilevel-to-single-level feasibility equivalence for `SimulKnockReactor`**: `vars` is bilevel
feasible if and only if there exist dual FBA multipliers `d` making `(vars, d)` single-level
feasible. -/
theorem isSimulKnockReactorFeasible_iff_exists_singleLevel :
    IsSimulKnockReactorFeasible net sp bp vars ↔
      ∃ d : FBADuals M R, IsSimulKnockReactorSingleLevelFeasible net sp bp vars d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isSimulKnockReactorFeasible⟩
  obtain ⟨d, hd⟩ := isFBAPrimalOptimal_iff_exists_isFBASingleLevelOptimal.mp h.isFBAPrimalOptimal
  exact ⟨d, h.isBinaryVec, h.knockoutCount_le, h.cSFeed_nonneg, h.cP_pos, h.cBio_nonneg,
    h.cAcid_nonneg, h.cBase_nonneg, h.bio_pos, h.bio_lt_vBioMax, h.pAgitation_nonneg,
    h.diameter_pos, h.vGas_nonneg, h.epsGas_lt_one, h.one_le_numReactors, h.numReactors_le,
    h.vReactor_le, h.substrate_mass_balance, h.product_mass_balance, h.isCapexEquations,
    h.isReactorSizingEquations, h.isPHControlEquations, h.isAerationEquations, h.isCoolingEquations,
    hd⟩

/-- Single-level strong-duality optimality for `SimulKnockReactor`: `(vars, d)` is single-level
feasible and minimizes `hourlyCost bp` across all single-level feasible pairs. -/
def IsSimulKnockReactorSingleLevelOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) (d : FBADuals M R) : Prop :=
  IsSimulKnockReactorSingleLevelFeasible net sp bp vars d ∧
    ∀ (vars' : BioreactorVars R KO) (d' : FBADuals M R),
      IsSimulKnockReactorSingleLevelFeasible net sp bp vars' d' →
        hourlyCost bp vars ≤ hourlyCost bp vars'

lemma isSimulKnockReactorSingleLevelOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (bp : BioreactorParams) (vars : BioreactorVars R KO) (d : FBADuals M R) :
    IsSimulKnockReactorSingleLevelOptimal net sp bp vars d =
      (IsSimulKnockReactorSingleLevelFeasible net sp bp vars d ∧
        ∀ (vars' : BioreactorVars R KO) (d' : FBADuals M R),
          IsSimulKnockReactorSingleLevelFeasible net sp bp vars' d' →
            hourlyCost bp vars ≤ hourlyCost bp vars') := rfl

@[simp, grind =] lemma isSimulKnockReactorSingleLevelOptimal_iff :
    IsSimulKnockReactorSingleLevelOptimal net sp bp vars d ↔
      IsSimulKnockReactorSingleLevelFeasible net sp bp vars d ∧
        ∀ (vars' : BioreactorVars R KO) (d' : FBADuals M R),
          IsSimulKnockReactorSingleLevelFeasible net sp bp vars' d' →
            hourlyCost bp vars ≤ hourlyCost bp vars' := Iff.rfl

/-- A single-level optimal `SimulKnockReactor` pair is single-level feasible. -/
theorem IsSimulKnockReactorSingleLevelOptimal.isSimulKnockReactorSingleLevelFeasible
    (h : IsSimulKnockReactorSingleLevelOptimal net sp bp vars d) :
    IsSimulKnockReactorSingleLevelFeasible net sp bp vars d := h.1

/-- A single-level optimal `SimulKnockReactor` pair attains hourly cost at most that of any
single-level feasible pair. -/
theorem IsSimulKnockReactorSingleLevelOptimal.le_hourlyCost
    (h : IsSimulKnockReactorSingleLevelOptimal net sp bp vars d)
    (h' : IsSimulKnockReactorSingleLevelFeasible net sp bp vars' d') :
    hourlyCost bp vars ≤ hourlyCost bp vars' := h.2 vars' d' h'

/-- Any single-level optimal `SimulKnockReactor` pair `(vars, d)` certifies bilevel optimality. -/
theorem IsSimulKnockReactorSingleLevelOptimal.isSimulKnockReactorOptimal
    (h : IsSimulKnockReactorSingleLevelOptimal net sp bp vars d) :
    IsSimulKnockReactorOptimal net sp bp vars := by
  refine ⟨h.isSimulKnockReactorSingleLevelFeasible.isSimulKnockReactorFeasible, fun vars' h' ↦ ?_⟩
  obtain ⟨d', hd'⟩ := isSimulKnockReactorFeasible_iff_exists_singleLevel.mp h'
  exact h.le_hourlyCost hd'

/-- **Bilevel-to-single-level optimality equivalence for `SimulKnockReactor`**: `vars` is bilevel
optimal if and only if there exist dual FBA multipliers `d` making `(vars, d)` single-level optimal.
-/
theorem isSimulKnockReactorOptimal_iff_exists_singleLevel :
    IsSimulKnockReactorOptimal net sp bp vars ↔
      ∃ d : FBADuals M R, IsSimulKnockReactorSingleLevelOptimal net sp bp vars d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isSimulKnockReactorOptimal⟩
  obtain ⟨d, hd⟩ := isSimulKnockReactorFeasible_iff_exists_singleLevel.mp
    h.isSimulKnockReactorFeasible
  exact ⟨d, hd, fun _ _ h' ↦ h.le_hourlyCost h'.isSimulKnockReactorFeasible⟩

end SingleLevel
end CombinedFormulation

/-! ### Objective equivalence, physical positivity consequences, and bridges -/

section ConsequencesAndBridges

section ObjectiveEquiv
variable {R KO : Type*}

/-- Under positive annual operating hours and positive annual production capacity, minimizing
`hourlyCost` is order-equivalent to minimizing `specificCost`. -/
theorem isMin_hourlyCost_iff_isMin_specificCost {bp : BioreactorParams}
    {vars₁ vars₂ : BioreactorVars R KO}
    (htA : 0 < bp.tAnnual) (hCap : 0 < bp.annualProdCapacity) :
    hourlyCost bp vars₁ ≤ hourlyCost bp vars₂ ↔ specificCost bp vars₁ ≤ specificCost bp vars₂ := by
  rw [specificCost_apply, specificCost_apply, div_le_div_iff_of_pos_right hCap,
    mul_le_mul_iff_left₀ htA]

/-- Projection of a `BioreactorVars` record onto the five `SimulKnockVars` fermentation fields. -/
def IsSimulKnockReactorFeasible.toSimulKnockVars (vars : BioreactorVars R KO) :
    SimulKnockVars R KO :=
  ⟨vars.knockouts, vars.cSFeed, vars.cP, vars.cBio, vars.flux⟩

lemma IsSimulKnockReactorFeasible.toSimulKnockVars_def (vars : BioreactorVars R KO) :
    IsSimulKnockReactorFeasible.toSimulKnockVars vars =
      ⟨vars.knockouts, vars.cSFeed, vars.cP, vars.cBio, vars.flux⟩ := rfl

@[simp, grind =] lemma IsSimulKnockReactorFeasible.toSimulKnockVars_apply
    (vars : BioreactorVars R KO) :
    IsSimulKnockReactorFeasible.toSimulKnockVars vars =
      ⟨vars.knockouts, vars.cSFeed, vars.cP, vars.cBio, vars.flux⟩ := rfl

end ObjectiveEquiv

section PositivityAndBridges
variable {M R KO : Type*} [Fintype R] [Fintype KO]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars vars' : BioreactorVars R KO}

/-- Under positive `tAnnual` and `annualProdCapacity`, an optimal `SimulKnockReactor` solution also
minimizes `specificCost bp` across all feasible points. -/
theorem IsSimulKnockReactorOptimal.le_specificCost
    (h : IsSimulKnockReactorOptimal net sp bp vars)
    (h' : IsSimulKnockReactorFeasible net sp bp vars')
    (htA : 0 < bp.tAnnual) (hCap : 0 < bp.annualProdCapacity) :
    specificCost bp vars ≤ specificCost bp vars' :=
  (isMin_hourlyCost_iff_isMin_specificCost htA hCap).mp (h.le_hourlyCost h')

namespace IsSimulKnockReactorFeasible

/-- Under physical bioreactor parameters, every feasible point has strictly positive volumetric
outflow rate `vars.vFlowOut`. -/
theorem vFlowOut_pos (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) : 0 < vars.vFlowOut := by
  rw [h.isReactorSizingEquations.vFlowOut_eq]
  exact div_pos hbp.annualProdCapacity_pos (mul_pos hbp.tAnnual_pos h.cP_pos)

/-- Under physical bioreactor parameters, every feasible point has strictly positive per-reactor
culture volume `vars.vCulture`. -/
theorem vCulture_pos (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) : 0 < vars.vCulture := by
  have hNumPos : (0 : ℝ) < (vars.numReactors : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h.one_le_numReactors)
  have hProd : 0 < vars.vCulture * (vars.numReactors : ℝ) := by
    rw [h.isReactorSizingEquations.vCulture_mul_numReactors_eq]
    exact div_pos (h.vFlowOut_pos hbp) h.bio_pos
  exact pos_of_mul_pos_left hProd hNumPos.le

/-- Under physical bioreactor parameters and positive `vars.our`, total heat generation is strictly
positive. -/
theorem qTotal_pos (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 < vars.our) : 0 < vars.qTotal :=
  qTotal_pos_of_isCoolingEquations h.isCoolingEquations hbp h.pAgitation_nonneg hOur
    (h.vCulture_pos hbp)

/-- Under physical bioreactor parameters and positive `vars.our`, the cooling-water mass flow rate
is strictly positive. -/
theorem mDotCooling_pos (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 < vars.our) : 0 < vars.mDotCooling :=
  mDotCooling_pos_of_isCoolingEquations h.isCoolingEquations hbp h.pAgitation_nonneg hOur
    (h.vCulture_pos hbp)

/-- Under physical bioreactor parameters and positive `vars.our`, cooling-water pumping power is
nonnegative. -/
theorem pCooling_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 < vars.our) : 0 ≤ vars.pCooling :=
  pCooling_nonneg_of_isReactorSizingEquations h.isReactorSizingEquations h.isCoolingEquations hbp
    h.diameter_pos h.vGas_nonneg h.pAgitation_nonneg hOur (h.vCulture_pos hbp)

/-- Under physical bioreactor parameters and nonnegative `vars.our`, adiabatic compression power is
nonnegative. -/
theorem pCompress_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 ≤ vars.our) : 0 ≤ vars.pCompress := by
  have hAer := h.isAerationEquations
  have hvO2 : 0 ≤ vars.vFlowO2 := by
    rw [hAer.vFlowO2_eq]
    exact div_nonneg (mul_nonneg hOur (h.vCulture_pos hbp).le) hbp.rhoO2_pos.le
  have hvAir : 0 ≤ vars.vFlowAir := by rw [hAer.vFlowAir_eq]; exact div_nonneg hvO2 (by norm_num)
  rw [hAer.pCompress_eq_fromVolFlow]; exact compressorPowerFromVolFlow_nonneg hbp hvAir

/-- Under physical bioreactor parameters and positive `vars.our`, total hourly production cost is
nonnegative. -/
theorem hourlyCost_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 < vars.our) : 0 ≤ hourlyCost bp vars :=
  Papers.arxiv_2507_10128.hourlyCost_nonneg hbp
    (h.isCapexEquations.costReactor_nonneg hbp.costReactorRef_pos.le hbp.vRRef_pos)
    (h.isCapexEquations.costCompress_nonneg (h.pCompress_nonneg hbp hOur.le))
    (h.mDotCooling_pos hbp hOur).le (h.pCompress_nonneg hbp hOur.le) h.pAgitation_nonneg
    (h.pCooling_nonneg hbp hOur) (h.vFlowOut_pos hbp).le h.cSFeed_nonneg h.cAcid_nonneg
    h.cBase_nonneg

/-- Under physical bioreactor parameters and positive `vars.our`, specific production cost per
kilogram of product is nonnegative. -/
theorem specificCost_nonneg (h : IsSimulKnockReactorFeasible net sp bp vars)
    (hbp : IsPhysicalBioreactorParams bp) (hOur : 0 < vars.our) : 0 ≤ specificCost bp vars := by
  rw [specificCost_apply]
  exact div_nonneg (mul_nonneg (h.hourlyCost_nonneg hbp hOur) hbp.tAnnual_pos.le)
    hbp.annualProdCapacity_pos.le

/-- Every `SimulKnockReactor`-feasible design restricts to an `OptKnock`-feasible pair
`(vars.knockouts, vars.flux)`. -/
theorem isOptKnockFeasible (h : IsSimulKnockReactorFeasible net sp bp vars) :
    IsOptKnockFeasible net sp vars.knockouts vars.flux :=
  ⟨h.isBinaryVec, h.knockoutCount_le, h.isFBAPrimalOptimal⟩

/-- At optimal pH `vars.pH = bp.pHOpt` under physical parameters, `vars.vBioMax = sp.vBioOpt`, so
any `SimulKnockReactor`-feasible assignment restricts directly to a `SimulKnock`-feasible point. -/
theorem isSimulKnockFeasible_of_pH_eq_pHOpt
    (h : IsSimulKnockReactorFeasible net sp bp vars) (hbp : IsPhysicalBioreactorParams bp)
    (hpH : vars.pH = bp.pHOpt) :
    IsSimulKnockFeasible net sp (toSimulKnockVars vars) := by
  have hPH := h.isPHControlEquations
  have hGamma : vars.gamma = 1 := by
    rw [hPH.gamma_eq, cpmFactor_eq_one_iff (hPH.pH_mem_Ioo hbp)]; exact hpH
  have hvBioMax : vars.vBioMax = sp.vBioOpt := by rw [hPH.vBioMax_eq, hGamma, mul_one]
  refine ⟨h.isBinaryVec, h.knockoutCount_le, h.cSFeed_nonneg, h.cP_pos.le, h.cBio_nonneg,
    h.bio_pos.le, ?_, ?_, h.product_mass_balance, h.isFBAPrimalOptimal⟩
  · simpa [toSimulKnockVars_apply, hvBioMax] using h.bio_lt_vBioMax
  · simpa [toSimulKnockVars_apply, hvBioMax] using h.substrate_mass_balance

end IsSimulKnockReactorFeasible
end PositivityAndBridges
end ConsequencesAndBridges

/-! ### Table 1 degree-of-freedom uniqueness theorem -/

section DegreeOfFreedomUniqueness
variable {M R KO : Type*} [Fintype R] [Fintype KO]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars₁ vars₂ : BioreactorVars R KO}

private lemma diameter_eq_of_vCulture_eq (h₁ : IsSimulKnockReactorFeasible net sp bp vars₁)
    (h₂ : IsSimulKnockReactorFeasible net sp bp vars₂) (hbp : IsPhysicalBioreactorParams bp)
    (hvC : vars₁.vCulture = vars₂.vCulture) : vars₁.diameter = vars₂.diameter := by
  have hS₁ := h₁.isReactorSizingEquations; have hS₂ := h₂.isReactorSizingEquations
  have hCoeffPos : 0 < Real.pi / 4 * bp.aspectRatio :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) hbp.aspectRatio_pos
  have h1 : vars₁.vCulture = (Real.pi / 4 * bp.aspectRatio) * vars₁.diameter ^ 3 := by
    rw [hS₁.vCulture_eq, hS₁.heightCulture_eq]; ring
  have h2 : vars₂.vCulture = (Real.pi / 4 * bp.aspectRatio) * vars₂.diameter ^ 3 := by
    rw [hS₂.vCulture_eq, hS₂.heightCulture_eq]; ring
  exact (pow_left_inj₀ h₁.diameter_pos.le h₂.diameter_pos.le (by norm_num : 3 ≠ 0)).mp
    (mul_left_cancel₀ hCoeffPos.ne' (by linarith))

private lemma pAgitation_eq_of_kLa_eq (h₁ : IsSimulKnockReactorFeasible net sp bp vars₁)
    (h₂ : IsSimulKnockReactorFeasible net sp bp vars₂) (hbp : IsPhysicalBioreactorParams bp)
    (hvC : vars₁.vCulture = vars₂.vCulture) (huS : vars₁.superficialVel = vars₂.superficialVel)
    (hkLa : vars₁.kLa = vars₂.kLa) (huSPos : 0 < vars₁.superficialVel) :
    vars₁.pAgitation = vars₂.pAgitation := by
  have hVC1Pos := h₁.vCulture_pos hbp
  have hFactorPos : 0 < (1 / 500 : ℝ) * vars₁.superficialVel ^ (1 / 5 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos huSPos _)
  have hk1 := h₁.isAerationEquations.kLa_eq; have hk2 := h₂.isAerationEquations.kLa_eq
  rw [← hvC, ← huS] at hk2
  have hPowEq : (1000 * vars₁.pAgitation / vars₁.vCulture) ^ (7 / 10 : ℝ) =
      (1000 * vars₂.pAgitation / vars₁.vCulture) ^ (7 / 10 : ℝ) := by
    apply mul_left_cancel₀ hFactorPos.ne'
    linarith [show (1 / 500 : ℝ) * vars₁.superficialVel ^ (1 / 5 : ℝ) *
        (1000 * vars₁.pAgitation / vars₁.vCulture) ^ (7 / 10 : ℝ) = vars₁.kLa by linarith,
      show (1 / 500 : ℝ) * vars₁.superficialVel ^ (1 / 5 : ℝ) *
        (1000 * vars₂.pAgitation / vars₁.vCulture) ^ (7 / 10 : ℝ) = vars₂.kLa by linarith]
  have hRatioEq := (Real.rpow_left_inj
    (div_nonneg (mul_nonneg (by norm_num) h₁.pAgitation_nonneg) hVC1Pos.le)
    (div_nonneg (mul_nonneg (by norm_num) h₂.pAgitation_nonneg) hVC1Pos.le)
    (by norm_num : (7 / 10 : ℝ) ≠ 0)).mp hPowEq
  have hEq := congrArg (· * vars₁.vCulture) hRatioEq
  rw [div_mul_cancel₀ _ hVC1Pos.ne', div_mul_cancel₀ _ hVC1Pos.ne'] at hEq; linarith

private lemma vGas_eq_of_epsGas_eq (h₁ : IsSimulKnockReactorFeasible net sp bp vars₁)
    (h₂ : IsSimulKnockReactorFeasible net sp bp vars₂) (hbp : IsPhysicalBioreactorParams bp)
    (hvC : vars₁.vCulture = vars₂.vCulture) (hEps : vars₁.epsGas = vars₂.epsGas) :
    vars₁.vGas = vars₂.vGas := by
  have hVC1Pos := h₁.vCulture_pos hbp
  have he1 := h₁.isAerationEquations.epsGas_vol_eq; have he2 := h₂.isAerationEquations.epsGas_vol_eq
  rw [← hvC, ← hEps] at he2
  rw [eq_div_iff (add_pos_of_nonneg_of_pos h₁.vGas_nonneg hVC1Pos).ne'] at he1
  rw [eq_div_iff (add_pos_of_nonneg_of_pos h₂.vGas_nonneg hVC1Pos).ne'] at he2
  have hProd : (1 - vars₁.epsGas) * (vars₁.vGas - vars₂.vGas) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_pos.mpr h₁.epsGas_lt_one).ne')

/-- **Table 1 degree-of-freedom uniqueness theorem (`cBio` parameterization)**: under physical
bioreactor parameters, once two `SimulKnockReactor`-feasible operating points share `(flux, cBio,
numReactors, cAcid, cBase)` (and `0 < vars₁.our`), `pH` and every derived fermentation, sizing,
aeration, agitation, holdup, cooling, and CAPEX variable — as well as `hourlyCost` and
`specificCost` — is uniquely determined and equal across both solutions. -/
theorem eq_of_isSimulKnockReactorFeasible
    (h₁ : IsSimulKnockReactorFeasible net sp bp vars₁)
    (h₂ : IsSimulKnockReactorFeasible net sp bp vars₂)
    (hbp : IsPhysicalBioreactorParams bp) (hOurPos : 0 < vars₁.our)
    (hFlux : vars₁.flux = vars₂.flux) (hCBio : vars₁.cBio = vars₂.cBio)
    (hNum : vars₁.numReactors = vars₂.numReactors)
    (hAcid : vars₁.cAcid = vars₂.cAcid) (hBase : vars₁.cBase = vars₂.cBase) :
    vars₁.pH = vars₂.pH ∧ vars₁.gamma = vars₂.gamma ∧ vars₁.vBioMax = vars₂.vBioMax ∧
      vars₁.cP = vars₂.cP ∧ vars₁.cSFeed = vars₂.cSFeed ∧ vars₁.cHPlus = vars₂.cHPlus ∧
      vars₁.vFlowOut = vars₂.vFlowOut ∧ vars₁.vCulture = vars₂.vCulture ∧
      vars₁.diameter = vars₂.diameter ∧ vars₁.heightCulture = vars₂.heightCulture ∧
      vars₁.crossArea = vars₂.crossArea ∧ vars₁.our = vars₂.our ∧ vars₁.otr = vars₂.otr ∧
      vars₁.vFlowO2 = vars₂.vFlowO2 ∧ vars₁.vFlowAir = vars₂.vFlowAir ∧
      vars₁.superficialVel = vars₂.superficialVel ∧ vars₁.kLa = vars₂.kLa ∧
      vars₁.pAgitation = vars₂.pAgitation ∧ vars₁.pCompress = vars₂.pCompress ∧
      vars₁.epsGas = vars₂.epsGas ∧ vars₁.vGas = vars₂.vGas ∧
      vars₁.heightGas = vars₂.heightGas ∧ vars₁.vReactor = vars₂.vReactor ∧
      vars₁.qAgitation = vars₂.qAgitation ∧ vars₁.qMet = vars₂.qMet ∧
      vars₁.qTotal = vars₂.qTotal ∧ vars₁.mDotCooling = vars₂.mDotCooling ∧
      vars₁.pCooling = vars₂.pCooling ∧ vars₁.costReactor = vars₂.costReactor ∧
      vars₁.costCompress = vars₂.costCompress ∧
      hourlyCost bp vars₁ = hourlyCost bp vars₂ ∧
      specificCost bp vars₁ = specificCost bp vars₂ := by
  have ph₁ := h₁.isPHControlEquations; have ph₂ := h₂.isPHControlEquations
  have rs₁ := h₁.isReactorSizingEquations; have rs₂ := h₂.isReactorSizingEquations
  have ae₁ := h₁.isAerationEquations; have ae₂ := h₂.isAerationEquations
  have cl₁ := h₁.isCoolingEquations; have cl₂ := h₂.isCoolingEquations
  have cp₁ := h₁.isCapexEquations; have cp₂ := h₂.isCapexEquations
  have hcHPlus : vars₁.cHPlus = vars₂.cHPlus := by
    rw [ph₁.cHPlus_eq, ph₂.cHPlus_eq, hFlux, hCBio, hAcid, hBase]
  have hPH : vars₁.pH = vars₂.pH := by rw [ph₁.pHDefEq.pH_eq, ph₂.pHDefEq.pH_eq, hcHPlus]
  have hGamma : vars₁.gamma = vars₂.gamma := by rw [ph₁.gamma_eq, ph₂.gamma_eq, hPH]
  have hvBioMax : vars₁.vBioMax = vars₂.vBioMax := by rw [ph₁.vBioMax_eq, ph₂.vBioMax_eq, hGamma]
  have hcP : vars₁.cP = vars₂.cP := by
    have hb1 := h₁.product_mass_balance; have hb2 := h₂.product_mass_balance
    rw [← hFlux, ← hCBio] at hb2; exact mul_right_cancel₀ h₁.bio_pos.ne' (by linarith)
  have hcSFeed : vars₁.cSFeed = vars₂.cSFeed := by
    have hb1 := h₁.substrate_mass_balance; have hb2 := h₂.substrate_mass_balance
    rw [← hFlux, ← hCBio, ← hvBioMax] at hb2; exact mul_left_cancel₀ h₁.bio_pos.ne' (by linarith)
  have hvFlowOut : vars₁.vFlowOut = vars₂.vFlowOut := by rw [rs₁.vFlowOut_eq, rs₂.vFlowOut_eq, hcP]
  have hvCulture : vars₁.vCulture = vars₂.vCulture := by
    have hnPos : (0 : ℝ) < (vars₁.numReactors : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h₁.one_le_numReactors)
    have h1 := rs₁.vCulture_mul_numReactors_eq; have h2 := rs₂.vCulture_mul_numReactors_eq
    rw [← hNum, ← hvFlowOut, ← hFlux] at h2; exact mul_right_cancel₀ hnPos.ne' (h1.trans h2.symm)
  have hDiam := diameter_eq_of_vCulture_eq h₁ h₂ hbp hvCulture
  have hHC : vars₁.heightCulture = vars₂.heightCulture := by
    rw [rs₁.heightCulture_eq, rs₂.heightCulture_eq, hDiam]
  have hArea : vars₁.crossArea = vars₂.crossArea := by
    rw [ae₁.crossArea_eq, ae₂.crossArea_eq, hDiam]
  have hOur : vars₁.our = vars₂.our := by rw [ae₁.our_eq, ae₂.our_eq, hFlux, hCBio]
  have hOtr : vars₁.otr = vars₂.otr := by rw [ae₁.otr_eq_our, ae₂.otr_eq_our, hOur]
  have hvO2 : vars₁.vFlowO2 = vars₂.vFlowO2 := by
    rw [ae₁.vFlowO2_eq, ae₂.vFlowO2_eq, hOur, hvCulture]
  have hvAir : vars₁.vFlowAir = vars₂.vFlowAir := by rw [ae₁.vFlowAir_eq, ae₂.vFlowAir_eq, hvO2]
  have huS : vars₁.superficialVel = vars₂.superficialVel := by
    rw [ae₁.superficialVel_eq, ae₂.superficialVel_eq, hvAir, hArea]
  have hkLa : vars₁.kLa = vars₂.kLa := by
    have hKPos : 0 < 3600 * (1 - bp.phi) * bp.cO2Equil :=
      mul_pos (mul_pos (by norm_num) hbp.one_sub_phi_pos) hbp.cO2Equil_pos
    have h1 := ae₁.otr_eq_kLa; have h2 := ae₂.otr_eq_kLa
    exact mul_left_cancel₀ hKPos.ne' (by linarith)
  have huSPos : 0 < vars₁.superficialVel := by
    rw [ae₁.superficialVel_eq, ae₁.vFlowAir_eq, ae₁.vFlowO2_eq, ae₁.crossArea_eq]
    exact div_pos (div_pos (div_pos (mul_pos hOurPos (h₁.vCulture_pos hbp)) hbp.rhoO2_pos)
      (by norm_num)) (mul_pos (by norm_num) (mul_pos (div_pos Real.pi_pos (by norm_num))
        (sq_pos_of_pos h₁.diameter_pos)))
  have hpAg := pAgitation_eq_of_kLa_eq h₁ h₂ hbp hvCulture huS hkLa huSPos
  have hpComp : vars₁.pCompress = vars₂.pCompress := by
    rw [ae₁.pCompress_eq, ae₂.pCompress_eq, hvAir]
  have hEps : vars₁.epsGas = vars₂.epsGas := by
    rw [ae₁.epsGas_corr_eq, ae₂.epsGas_corr_eq, hpAg, hvCulture, huS]
  have hvGas := vGas_eq_of_epsGas_eq h₁ h₂ hbp hvCulture hEps
  have hHG : vars₁.heightGas = vars₂.heightGas := by
    have hAreaPos : 0 < Real.pi / 4 * vars₁.diameter ^ 2 :=
      mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos h₁.diameter_pos)
    have h1 := rs₁.vGas_eq; have h2 := rs₂.vGas_eq
    rw [← hvGas, ← hDiam] at h2; exact mul_left_cancel₀ hAreaPos.ne' (h1.symm.trans h2)
  have hvReact : vars₁.vReactor = vars₂.vReactor := by
    rw [rs₁.vReactor_eq, rs₂.vReactor_eq, hvCulture, hvGas]
  have hQAg : vars₁.qAgitation = vars₂.qAgitation := by
    rw [cl₁.qAgitation_eq, cl₂.qAgitation_eq, hpAg]
  have hQMet : vars₁.qMet = vars₂.qMet := by rw [cl₁.qMet_eq, cl₂.qMet_eq, hOur, hvCulture]
  have hQTotal : vars₁.qTotal = vars₂.qTotal := by rw [cl₁.qTotal_eq, cl₂.qTotal_eq, hQAg, hQMet]
  have hmDot : vars₁.mDotCooling = vars₂.mDotCooling := by
    have hDenPos : 0 < bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000 :=
      div_pos (mul_pos hbp.cPHeat_pos hbp.tCoolingOut_sub_tCoolingIn_pos) (by norm_num)
    have h1 := cl₁.qTotal_cooling_eq; have h2 := cl₂.qTotal_cooling_eq
    exact mul_right_cancel₀ hDenPos.ne' (by linarith [show vars₁.mDotCooling *
      (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000) = vars₁.qTotal by linarith,
      show vars₂.mDotCooling *
      (bp.cPHeat * (bp.tCoolingOut - bp.tCoolingIn) / 3600000) = vars₂.qTotal by linarith])
  have hpCool : vars₁.pCooling = vars₂.pCooling := by
    rw [cl₁.pCooling_eq, cl₂.pCooling_eq, hmDot, hHC, hHG]
  have hcReact : vars₁.costReactor = vars₂.costReactor := by
    rw [cp₁.costReactor_eq, cp₂.costReactor_eq, hvReact]
  have hcComp : vars₁.costCompress = vars₂.costCompress := by
    rw [cp₁.costCompress_eq, cp₂.costCompress_eq, hpComp]
  have hCost : hourlyCost bp vars₁ = hourlyCost bp vars₂ := by
    rw [hourlyCost_apply, hourlyCost_apply, hNum, hcReact, hcComp, hmDot, hpComp, hpAg, hpCool,
      hvFlowOut, hcSFeed, hAcid, hBase]
  exact ⟨hPH, hGamma, hvBioMax, hcP, hcSFeed, hcHPlus, hvFlowOut, hvCulture, hDiam, hHC, hArea,
    hOur, hOtr, hvO2, hvAir, huS, hkLa, hpAg, hpComp, hEps, hvGas, hHG, hvReact, hQAg, hQMet,
    hQTotal, hmDot, hpCool, hcReact, hcComp, hCost,
    by rw [specificCost_apply, specificCost_apply, hCost]⟩

/-- **Table 1 degree-of-freedom uniqueness theorem (`cSFeed` parameterization)**: matching Table 1
(`main.tex:740-746`), under physical bioreactor parameters,
`0 < vars₁.our`, nonzero substrate uptake `vars₁.flux net.substrateIdx * sp.molarMassSubstrate ≠ 0`,
and balanced strong-ion exchange fluxes (`∑ strongAcids = ∑ strongBases`), once two
`SimulKnockReactor`-feasible operating points share `(flux, cSFeed, numReactors, cAcid, cBase)`,
`cBio`, `pH`, and every derived variable — as well as `hourlyCost` and `specificCost` — are
uniquely determined and equal across both solutions. -/
theorem eq_of_isSimulKnockReactorFeasible_of_cSFeed
    (h₁ : IsSimulKnockReactorFeasible net sp bp vars₁)
    (h₂ : IsSimulKnockReactorFeasible net sp bp vars₂)
    (hbp : IsPhysicalBioreactorParams bp) (hOurPos : 0 < vars₁.our)
    (hsub : vars₁.flux net.substrateIdx * sp.molarMassSubstrate ≠ 0)
    (hIon : ∑ i ∈ net.strongAcids, vars₁.flux i = ∑ i ∈ net.strongBases, vars₁.flux i)
    (hFlux : vars₁.flux = vars₂.flux) (hcSFeed : vars₁.cSFeed = vars₂.cSFeed)
    (hNum : vars₁.numReactors = vars₂.numReactors)
    (hAcid : vars₁.cAcid = vars₂.cAcid) (hBase : vars₁.cBase = vars₂.cBase) :
    vars₁.cBio = vars₂.cBio ∧ vars₁.pH = vars₂.pH ∧ vars₁.gamma = vars₂.gamma ∧
      vars₁.vBioMax = vars₂.vBioMax ∧ vars₁.cP = vars₂.cP ∧
      vars₁.cHPlus = vars₂.cHPlus ∧ vars₁.vFlowOut = vars₂.vFlowOut ∧
      vars₁.vCulture = vars₂.vCulture ∧ vars₁.diameter = vars₂.diameter ∧
      vars₁.heightCulture = vars₂.heightCulture ∧ vars₁.crossArea = vars₂.crossArea ∧
      vars₁.our = vars₂.our ∧ vars₁.otr = vars₂.otr ∧ vars₁.vFlowO2 = vars₂.vFlowO2 ∧
      vars₁.vFlowAir = vars₂.vFlowAir ∧ vars₁.superficialVel = vars₂.superficialVel ∧
      vars₁.kLa = vars₂.kLa ∧ vars₁.pAgitation = vars₂.pAgitation ∧
      vars₁.pCompress = vars₂.pCompress ∧ vars₁.epsGas = vars₂.epsGas ∧
      vars₁.vGas = vars₂.vGas ∧ vars₁.heightGas = vars₂.heightGas ∧
      vars₁.vReactor = vars₂.vReactor ∧ vars₁.qAgitation = vars₂.qAgitation ∧
      vars₁.qMet = vars₂.qMet ∧ vars₁.qTotal = vars₂.qTotal ∧
      vars₁.mDotCooling = vars₂.mDotCooling ∧ vars₁.pCooling = vars₂.pCooling ∧
      vars₁.costReactor = vars₂.costReactor ∧ vars₁.costCompress = vars₂.costCompress ∧
      hourlyCost bp vars₁ = hourlyCost bp vars₂ ∧
      specificCost bp vars₁ = specificCost bp vars₂ := by
  have ph₁ := h₁.isPHControlEquations; have ph₂ := h₂.isPHControlEquations
  have hcHPlus : vars₁.cHPlus = vars₂.cHPlus := by
    have hZero : (∑ i ∈ net.strongAcids, vars₁.flux i) -
        (∑ i ∈ net.strongBases, vars₁.flux i) = 0 := sub_eq_zero.mpr hIon
    rw [ph₁.cHPlus_eq, ph₂.cHPlus_eq, coherentCHPlusBalance_apply, coherentCHPlusBalance_apply,
      strongIonBalance_apply, strongIonBalance_apply, ← hFlux]
    simp only [hZero, mul_zero, zero_div, hAcid, hBase]
  have hPH : vars₁.pH = vars₂.pH := by rw [ph₁.pHDefEq.pH_eq, ph₂.pHDefEq.pH_eq, hcHPlus]
  have hGamma : vars₁.gamma = vars₂.gamma := by rw [ph₁.gamma_eq, ph₂.gamma_eq, hPH]
  have hvBioMax : vars₁.vBioMax = vars₂.vBioMax := by rw [ph₁.vBioMax_eq, ph₂.vBioMax_eq, hGamma]
  have hcBio : vars₁.cBio = vars₂.cBio := by
    have hb1 := h₁.substrate_mass_balance; have hb2 := h₂.substrate_mass_balance
    rw [← hFlux, ← hcSFeed, ← hvBioMax] at hb2
    exact mul_left_cancel₀ hsub (by linarith)
  obtain ⟨_, hGamma, hvBioMax, hcP, _, hcHPlus, hRest⟩ :=
    eq_of_isSimulKnockReactorFeasible h₁ h₂ hbp hOurPos hFlux hcBio hNum hAcid hBase
  exact ⟨hcBio, hPH, hGamma, hvBioMax, hcP, hcHPlus, hRest⟩

end DegreeOfFreedomUniqueness

end Papers.arxiv_2507_10128
