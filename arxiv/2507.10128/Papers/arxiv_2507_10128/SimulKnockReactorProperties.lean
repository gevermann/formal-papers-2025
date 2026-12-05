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

public import Papers.arxiv_2507_10128.SimulKnockReactor

import Mathlib.Tactic.Linarith

/-!
# Structural Properties of `SimulKnockReactor`

Formalization of structural properties for `SimulKnockReactor` from
`main.tex` (Sections 3.1, 3.4, and 4):
- Knockout-budget monotonicity, zero-knockout activity, and finite-budget cost plateaus.
- Core-to-GEM network embeddings (`IsCoreToGEMEmbedding`), concrete matrix-extension construction
  (`IsCoreToGEMEmbedding.ofMatrixExtension`), feasibility lifting, and subnetwork cost domination.
- Continuous hydraulic residence time and space-time productivity identities at feasible operating
  points.

## Main declarations

- `Papers.arxiv_2507_10128.isSimulKnockReactorFeasible_zero_knockouts_eq_one`
- `Papers.arxiv_2507_10128.isSimulKnockReactorFeasible_mono_maxKnockouts`
- `Papers.arxiv_2507_10128.hourlyCost_antitone_maxKnockouts`
- `Papers.arxiv_2507_10128.specificCost_antitone_maxKnockouts`
- `Papers.arxiv_2507_10128.knockoutCount_le_card_of_isBinaryVec`
- `Papers.arxiv_2507_10128.isSimulKnockReactorOptimal_plateau_of_count_le`
- `Papers.arxiv_2507_10128.isSimulKnockReactorOptimal_plateau_of_card_le`
- `Papers.arxiv_2507_10128.IsCoreToGEMEmbedding`
- `Papers.arxiv_2507_10128.IsCoreToGEMEmbedding.liftVars`
- `Papers.arxiv_2507_10128.IsCoreToGEMEmbedding.hourlyCost_liftVars`
- `Papers.arxiv_2507_10128.IsCoreToGEMEmbedding.isSimulKnockReactorFeasible_liftVars`
- `Papers.arxiv_2507_10128.subnetwork_optimal_cost_le`
- `Papers.arxiv_2507_10128.IsCoreToGEMEmbedding.ofMatrixExtension`
- `Papers.arxiv_2507_10128.residenceTime_eq_inv_growthRate_of_feasible`
- `Papers.arxiv_2507_10128.spaceTimeProductivity_of_feasible`

## Source correspondence

`main.tex`:
- Section 3.1 (`\label{sec:cost_over_knockouts}`, ll. 783–784, 816, 822–825): monotone cost
  reduction in `maxKnockouts`, plateau behavior, and core-to-GEM cost domination.
- Section 3.4 (l. 1060): continuous residence time equals inverse growth rate and space-time
  productivity identity.
- Section 4 (ll. 1108–1109): zero-knockout specialization forcing all reactions active.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

section StructuralProperties

/-! ### Knockout-budget monotonicity and finite-budget cost plateaus -/

section KnockoutBudget
variable {M R KO : Type*} [Fintype R] [Fintype KO]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars vars' : BioreactorVars R KO}

/-- Under zero allowable knockouts (`sp.maxKnockouts = 0`), every `SimulKnockReactor`-feasible
solution keeps all reactions active (`vars.knockouts = fun _ ↦ 1`). -/
theorem isSimulKnockReactorFeasible_zero_knockouts_eq_one
    (hmax : sp.maxKnockouts = 0) (h : IsSimulKnockReactorFeasible net sp bp vars) :
    vars.knockouts = fun _ ↦ 1 := by
  funext i; have hc := h.knockoutCount_le; rw [hmax, Nat.cast_zero] at hc
  exact eq_one_of_isBinaryVec_of_knockoutCount_le_zero h.isBinaryVec hc i

/-- Relaxing the maximum allowable knockout budget `κ₁ ≤ κ₂` preserves `SimulKnockReactor`
feasibility. -/
theorem isSimulKnockReactorFeasible_mono_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h : IsSimulKnockReactorFeasible net { sp with maxKnockouts := κ₁ } bp vars) :
    IsSimulKnockReactorFeasible net { sp with maxKnockouts := κ₂ } bp vars :=
  ⟨h.isBinaryVec, h.knockoutCount_le.trans (Nat.cast_le.mpr hκ), h.cSFeed_nonneg, h.cP_pos,
    h.cBio_nonneg, h.cAcid_nonneg, h.cBase_nonneg, h.bio_pos, h.bio_lt_vBioMax, h.pAgitation_nonneg,
    h.diameter_pos, h.vGas_nonneg, h.epsGas_lt_one, h.one_le_numReactors,
    h.numReactors_le, h.vReactor_le, h.substrate_mass_balance, h.product_mass_balance,
    h.isCapexEquations, h.isReactorSizingEquations, h.isPHControlEquations, h.isAerationEquations,
    h.isCoolingEquations, h.isFBAPrimalOptimal⟩

/-- Optimal `SimulKnockReactor` hourly cost is antitone (nonincreasing) as `maxKnockouts`
increases. -/
theorem hourlyCost_antitone_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h₁ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₁ } bp vars)
    (h₂ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₂ } bp vars') :
    hourlyCost bp vars' ≤ hourlyCost bp vars :=
  h₂.le_hourlyCost (isSimulKnockReactorFeasible_mono_maxKnockouts hκ h₁.isSimulKnockReactorFeasible)

/-- Under positive `tAnnual` and `annualProdCapacity`, optimal `SimulKnockReactor` specific cost is
antitone (nonincreasing) in `maxKnockouts`. -/
theorem specificCost_antitone_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (htA : 0 < bp.tAnnual) (hCap : 0 < bp.annualProdCapacity)
    (h₁ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₁ } bp vars)
    (h₂ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₂ } bp vars') :
    specificCost bp vars' ≤ specificCost bp vars :=
  (isMin_hourlyCost_iff_isMin_specificCost htA hCap).mp
    (hourlyCost_antitone_maxKnockouts hκ h₁ h₂)

/-- Every binary knockout vector on `KO` deletes at most `Fintype.card KO` reactions. -/
theorem knockoutCount_le_card_of_isBinaryVec {y : KO → ℝ} (hy : Optimization.IsBinaryVec y) :
    knockoutCount y ≤ (Fintype.card KO : ℝ) := by
  rw [knockoutCount_apply]
  calc ∑ i : KO, (1 - y i) ≤ ∑ _i : KO, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [(hy.isUnitIntervalVec i).1]
    _ = (Fintype.card KO : ℝ) := by simp

/-- Cost plateau theorem: once an optimal solution `vars` at budget `κ` uses at most `κ₀ ≤ κ`
knockouts, it remains optimal at budget `κ₀`. -/
theorem isSimulKnockReactorOptimal_plateau_of_count_le {κ₀ κ : ℕ} (hκ : κ₀ ≤ κ)
    (hopt : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ } bp vars)
    (hcount : knockoutCount vars.knockouts ≤ (κ₀ : ℝ)) :
    IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₀ } bp vars := by
  have hf := hopt.isSimulKnockReactorFeasible
  refine ⟨⟨hf.isBinaryVec, hcount, hf.cSFeed_nonneg, hf.cP_pos, hf.cBio_nonneg, hf.cAcid_nonneg,
    hf.cBase_nonneg, hf.bio_pos, hf.bio_lt_vBioMax, hf.pAgitation_nonneg,
    hf.diameter_pos, hf.vGas_nonneg, hf.epsGas_lt_one, hf.one_le_numReactors, hf.numReactors_le,
    hf.vReactor_le, hf.substrate_mass_balance, hf.product_mass_balance, hf.isCapexEquations,
    hf.isReactorSizingEquations, hf.isPHControlEquations, hf.isAerationEquations,
    hf.isCoolingEquations, hf.isFBAPrimalOptimal⟩,
    fun vars' h' ↦ hopt.le_hourlyCost (isSimulKnockReactorFeasible_mono_maxKnockouts hκ h')⟩

/-- Global plateau beyond `Fintype.card KO`: any two optimal solutions at budgets
`κ₁, κ₂ ≥ Fintype.card KO` attain identical optimal hourly cost. -/
theorem isSimulKnockReactorOptimal_plateau_of_card_le {κ₁ κ₂ : ℕ}
    (hκ₁ : Fintype.card KO ≤ κ₁) (hκ₂ : Fintype.card KO ≤ κ₂)
    (h₁ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₁ } bp vars)
    (h₂ : IsSimulKnockReactorOptimal net { sp with maxKnockouts := κ₂ } bp vars') :
    hourlyCost bp vars = hourlyCost bp vars' := by
  have h1AtCard := isSimulKnockReactorOptimal_plateau_of_count_le hκ₁ h₁
    (knockoutCount_le_card_of_isBinaryVec h₁.isSimulKnockReactorFeasible.isBinaryVec)
  have h2AtCard := isSimulKnockReactorOptimal_plateau_of_count_le hκ₂ h₂
    (knockoutCount_le_card_of_isBinaryVec h₂.isSimulKnockReactorFeasible.isBinaryVec)
  exact le_antisymm
    (h1AtCard.le_hourlyCost h2AtCard.isSimulKnockReactorFeasible)
    (h2AtCard.le_hourlyCost h1AtCard.isSimulKnockReactorFeasible)

end KnockoutBudget

/-! ### Core-to-GEM network embeddings and subnetwork cost domination -/

section CoreToGEM
variable {M₁ R₁ KO₁ M₂ R₂ KO₂ : Type*} [Fintype R₁] [Fintype KO₁] [Fintype R₂] [Fintype KO₂]

/-- Embedding of a core metabolic network `core` into a genome-scale metabolic network `gem`
preserving distinguished reaction indices, strong-ion balances, knockout budgets, and lower-level
FBA primal optimality. -/
structure IsCoreToGEMEmbedding (core : MetabolicNetwork M₁ R₁ KO₁)
    (gem : MetabolicNetwork M₂ R₂ KO₂) (sp : StrainParams) where
  /-- Injection from core reactions into GEM reactions. -/
  mapR : R₁ → R₂
  /-- Map lifting core knockout vectors into GEM knockout vectors. -/
  liftKO : (KO₁ → ℝ) → (KO₂ → ℝ)
  /-- Map lifting core flux vectors into GEM flux vectors. -/
  liftFlux : (R₁ → ℝ) → (R₂ → ℝ)
  /-- Biomass reaction index preservation. -/
  mapR_bioIdx : mapR core.bioIdx = gem.bioIdx
  /-- Substrate uptake reaction index preservation. -/
  mapR_substrateIdx : mapR core.substrateIdx = gem.substrateIdx
  /-- Product secretion reaction index preservation. -/
  mapR_productIdx : mapR core.productIdx = gem.productIdx
  /-- Oxygen uptake reaction index preservation. -/
  mapR_oxygenIdx : mapR core.oxygenIdx = gem.oxygenIdx
  /-- Lifted fluxes agree with core fluxes on all embedded core reactions. -/
  liftFlux_apply : ∀ v : R₁ → ℝ, ∀ j : R₁, liftFlux v (mapR j) = v j
  /-- Lifting preserves the strong-ion exchange flux balance. -/
  strongIonBalance_lift : ∀ (v : R₁ → ℝ) (vBio cBio : ℝ),
    strongIonBalance gem vBio cBio (liftFlux v) = strongIonBalance core vBio cBio v
  /-- Lifting preserves binary knockout vectors. -/
  liftKO_isBinaryVec : ∀ y : KO₁ → ℝ, Optimization.IsBinaryVec y →
    Optimization.IsBinaryVec (liftKO y)
  /-- Lifting does not increase the knockout count. -/
  knockoutCount_liftKO_le : ∀ y : KO₁ → ℝ, Optimization.IsBinaryVec y →
    knockoutCount (liftKO y) ≤ knockoutCount y
  /-- Lifting preserves lower-level FBA primal optimality. -/
  lift_isFBAPrimalOptimal : ∀ (y : KO₁ → ℝ) (v : R₁ → ℝ), Optimization.IsBinaryVec y →
    IsFBAPrimalOptimal core sp y v → IsFBAPrimalOptimal gem sp (liftKO y) (liftFlux v)

/-- Lift a `BioreactorVars` operating point along a core-to-GEM embedding without changing any
bioreactor physical or economic variable. -/
def IsCoreToGEMEmbedding.liftVars {core : MetabolicNetwork M₁ R₁ KO₁}
    {gem : MetabolicNetwork M₂ R₂ KO₂} {sp : StrainParams}
    (emb : IsCoreToGEMEmbedding core gem sp) (vars : BioreactorVars R₁ KO₁) :
    BioreactorVars R₂ KO₂ :=
  { knockouts := emb.liftKO vars.knockouts, cSFeed := vars.cSFeed, cP := vars.cP,
    cBio := vars.cBio, flux := emb.liftFlux vars.flux, cAcid := vars.cAcid, cBase := vars.cBase,
    cHPlus := vars.cHPlus, pH := vars.pH, gamma := vars.gamma, vBioMax := vars.vBioMax,
    vFlowOut := vars.vFlowOut, vCulture := vars.vCulture, vGas := vars.vGas,
    vReactor := vars.vReactor, diameter := vars.diameter, heightCulture := vars.heightCulture,
    heightGas := vars.heightGas, numReactors := vars.numReactors, our := vars.our, otr := vars.otr,
    vFlowO2 := vars.vFlowO2, vFlowAir := vars.vFlowAir, kLa := vars.kLa,
    superficialVel := vars.superficialVel, crossArea := vars.crossArea, epsGas := vars.epsGas,
    pAgitation := vars.pAgitation, pCompress := vars.pCompress, qTotal := vars.qTotal,
    qAgitation := vars.qAgitation, qMet := vars.qMet, mDotCooling := vars.mDotCooling,
    pCooling := vars.pCooling, costReactor := vars.costReactor, costCompress := vars.costCompress }

/-- Lifting a bioreactor design along a core-to-GEM embedding leaves `hourlyCost` invariant. -/
theorem IsCoreToGEMEmbedding.hourlyCost_liftVars {core : MetabolicNetwork M₁ R₁ KO₁}
    {gem : MetabolicNetwork M₂ R₂ KO₂} {sp : StrainParams}
    (emb : IsCoreToGEMEmbedding core gem sp) (bp : BioreactorParams)
    (vars : BioreactorVars R₁ KO₁) : hourlyCost bp (emb.liftVars vars) = hourlyCost bp vars := rfl

/-- Lifting a core-feasible `SimulKnockReactor` operating point along `emb` produces a
GEM-feasible operating point. -/
theorem IsCoreToGEMEmbedding.isSimulKnockReactorFeasible_liftVars
    {core : MetabolicNetwork M₁ R₁ KO₁} {gem : MetabolicNetwork M₂ R₂ KO₂}
    {sp : StrainParams} {bp : BioreactorParams} {vars : BioreactorVars R₁ KO₁}
    (emb : IsCoreToGEMEmbedding core gem sp) (h : IsSimulKnockReactorFeasible core sp bp vars) :
    IsSimulKnockReactorFeasible gem sp bp (emb.liftVars vars) := by
  have hBio : emb.liftFlux vars.flux gem.bioIdx = vars.flux core.bioIdx := by
    rw [← emb.mapR_bioIdx, emb.liftFlux_apply]
  have hSub : emb.liftFlux vars.flux gem.substrateIdx = vars.flux core.substrateIdx := by
    rw [← emb.mapR_substrateIdx, emb.liftFlux_apply]
  have hProd : emb.liftFlux vars.flux gem.productIdx = vars.flux core.productIdx := by
    rw [← emb.mapR_productIdx, emb.liftFlux_apply]
  have hO2 : emb.liftFlux vars.flux gem.oxygenIdx = vars.flux core.oxygenIdx := by
    rw [← emb.mapR_oxygenIdx, emb.liftFlux_apply]
  have hSize := h.isReactorSizingEquations; have hPH := h.isPHControlEquations
  have hAer := h.isAerationEquations
  refine ⟨emb.liftKO_isBinaryVec _ h.isBinaryVec,
    (emb.knockoutCount_liftKO_le _ h.isBinaryVec).trans h.knockoutCount_le,
    h.cSFeed_nonneg, h.cP_pos, h.cBio_nonneg, h.cAcid_nonneg, h.cBase_nonneg,
    by simpa [IsCoreToGEMEmbedding.liftVars, hBio] using h.bio_pos,
    by simpa [IsCoreToGEMEmbedding.liftVars, hBio] using h.bio_lt_vBioMax,
    h.pAgitation_nonneg, h.diameter_pos, h.vGas_nonneg, h.epsGas_lt_one,
    h.one_le_numReactors, h.numReactors_le, h.vReactor_le, ?_, ?_, h.isCapexEquations,
    ?_, ?_, ?_, h.isCoolingEquations,
    emb.lift_isFBAPrimalOptimal _ _ h.isBinaryVec h.isFBAPrimalOptimal⟩
  · simpa [IsCoreToGEMEmbedding.liftVars, hBio, hSub] using h.substrate_mass_balance
  · simpa [IsCoreToGEMEmbedding.liftVars, hBio, hProd] using h.product_mass_balance
  · refine ⟨hSize.vReactor_eq, ?_, hSize.vFlowOut_eq, hSize.vCulture_eq, hSize.heightCulture_eq,
      hSize.vGas_eq⟩
    simpa [IsCoreToGEMEmbedding.liftVars, hBio] using hSize.vCulture_mul_numReactors_eq
  · refine ⟨hPH.pHDefEq, ?_, hPH.vBioMax_eq, hPH.gamma_eq, hPH.pHLower_le_pH, hPH.pH_le_pHUpper⟩
    change vars.cHPlus = coherentCHPlusBalance gem (emb.liftFlux vars.flux gem.bioIdx) vars.cBio
      vars.cAcid vars.cBase (emb.liftFlux vars.flux)
    rw [coherentCHPlusBalance_apply, hBio, emb.strongIonBalance_lift]; exact hPH.cHPlus_eq
  · refine ⟨hAer.otr_eq_our, ?_, hAer.vFlowO2_eq, hAer.vFlowAir_eq, hAer.otr_eq_kLa, hAer.kLa_eq,
      hAer.superficialVel_eq, hAer.crossArea_eq, hAer.epsGas_corr_eq, hAer.epsGas_vol_eq,
      hAer.pCompress_eq⟩
    simpa [IsCoreToGEMEmbedding.liftVars, hO2] using hAer.our_eq

/-- **Core-to-GEM cost domination**: whenever a core network embeds into a genome-scale network via
`emb`, any optimal `SimulKnockReactor` solution on `gem` achieves hourly cost at most that of any
feasible `SimulKnockReactor` solution on `core`. -/
theorem subnetwork_optimal_cost_le {core : MetabolicNetwork M₁ R₁ KO₁}
    {gem : MetabolicNetwork M₂ R₂ KO₂} {sp : StrainParams} {bp : BioreactorParams}
    {varsCore : BioreactorVars R₁ KO₁} {varsGEM : BioreactorVars R₂ KO₂}
    (emb : IsCoreToGEMEmbedding core gem sp)
    (hCore : IsSimulKnockReactorFeasible core sp bp varsCore)
    (hGEM : IsSimulKnockReactorOptimal gem sp bp varsGEM) :
    hourlyCost bp varsGEM ≤ hourlyCost bp varsCore :=
  (hGEM.le_hourlyCost (emb.isSimulKnockReactorFeasible_liftVars hCore)).trans_eq
    (emb.hourlyCost_liftVars bp varsCore)

end CoreToGEM

section MatrixExtension
variable {M₁ R₁ KO₁ M₂ R₂ KO₂ : Type*}

/-- Canonical zero-padded extension of a core flux vector `v : R₁ → ℝ` along `mapR : R₁ → R₂`. -/
noncomputable def liftFluxByZero (mapR : R₁ → R₂) (v : R₁ → ℝ) (r₂ : R₂) : ℝ :=
  @dite ℝ (∃ r₁, mapR r₁ = r₂) (Classical.propDecidable _)
    (fun h ↦ v h.choose) (fun _ ↦ 0)

/-- Canonical active-padded (`1`) extension of a core knockout vector `y : KO₁ → ℝ` along
`mapKO : KO₁ → KO₂`. -/
noncomputable def liftKOByOne (mapKO : KO₁ → KO₂) (y : KO₁ → ℝ) (k₂ : KO₂) : ℝ :=
  @dite ℝ (∃ k₁, mapKO k₁ = k₂) (Classical.propDecidable _)
    (fun h ↦ y h.choose) (fun _ ↦ 1)

/-- Evaluating `liftFluxByZero` on an embedded reaction `mapR r₁` recovers `v r₁`. -/
@[simp] theorem liftFluxByZero_apply {mapR : R₁ → R₂} (hInj : Function.Injective mapR)
    (v : R₁ → ℝ) (r₁ : R₁) :
    liftFluxByZero mapR v (mapR r₁) = v r₁ := by
  dsimp [liftFluxByZero]
  split_ifs with hEx
  · exact congrArg v (hInj hEx.choose_spec)
  · exact False.elim (hEx ⟨r₁, rfl⟩)

/-- Evaluating `liftFluxByZero` outside `Set.range mapR` returns `0`. -/
theorem liftFluxByZero_eq_zero_of_notMem_range {mapR : R₁ → R₂} (v : R₁ → ℝ) {r₂ : R₂}
    (hr : r₂ ∉ Set.range mapR) :
    liftFluxByZero mapR v r₂ = 0 := by
  dsimp [liftFluxByZero]
  split_ifs with hEx
  · exact False.elim (hr hEx)
  · rfl

/-- Evaluating `liftKOByOne` on an embedded knockout index `mapKO k₁` recovers `y k₁`. -/
@[simp] theorem liftKOByOne_apply {mapKO : KO₁ → KO₂} (hInj : Function.Injective mapKO)
    (y : KO₁ → ℝ) (k₁ : KO₁) :
    liftKOByOne mapKO y (mapKO k₁) = y k₁ := by
  dsimp [liftKOByOne]
  split_ifs with hEx
  · exact congrArg y (hInj hEx.choose_spec)
  · exact False.elim (hEx ⟨k₁, rfl⟩)

/-- Evaluating `liftKOByOne` outside `Set.range mapKO` returns `1` (reaction kept active). -/
theorem liftKOByOne_eq_one_of_notMem_range {mapKO : KO₁ → KO₂} (y : KO₁ → ℝ) {k₂ : KO₂}
    (hk : k₂ ∉ Set.range mapKO) :
    liftKOByOne mapKO y k₂ = 1 := by
  dsimp [liftKOByOne]
  split_ifs with hEx
  · exact False.elim (hk hEx)
  · rfl

/-- Padding a binary knockout vector by `1` outside `Set.range mapKO` preserves binarity. -/
theorem isBinaryVec_liftKOByOne {mapKO : KO₁ → KO₂} {y : KO₁ → ℝ}
    (hy : Optimization.IsBinaryVec y) :
    Optimization.IsBinaryVec (liftKOByOne mapKO y) := by
  rw [Optimization.isBinaryVec_iff]
  intro k₂
  dsimp [liftKOByOne]
  split_ifs with hk
  · exact hy hk.choose
  · exact Optimization.isBinary_one

private lemma sum_comp_of_eq_zero_outside {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (g : β → ℝ)
    (hg : ∀ b ∉ Set.range f, g b = 0) :
    ∑ b : β, g b = ∑ a : α, g (f a) := by
  classical
  have hImg : ∑ b ∈ Finset.univ.image f, g b = ∑ a : α, g (f a) :=
    Finset.sum_image (fun x _ y _ h ↦ hf h)
  rw [← hImg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ hg b ?_
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_image_of_mem f (Finset.mem_univ a))

/-- Active-padding `liftKOByOne` leaves `knockoutCount` invariant. -/
theorem knockoutCount_liftKOByOne_eq [Fintype KO₁] [Fintype KO₂]
    {mapKO : KO₁ → KO₂} (hInj : Function.Injective mapKO) (y : KO₁ → ℝ) :
    knockoutCount (liftKOByOne mapKO y) = knockoutCount y := by
  rw [knockoutCount_apply, knockoutCount_apply]
  have hSum := sum_comp_of_eq_zero_outside mapKO hInj
    (fun k₂ ↦ 1 - liftKOByOne mapKO y k₂) fun k₂ hk ↦ by
      rw [liftKOByOne_eq_one_of_notMem_range y hk, sub_self]
  simpa [liftKOByOne_apply hInj] using hSum

private lemma sum_subset_image_of_eq_zero_outside {α β : Type*}
    (s₁ : Finset α) (s₂ : Finset β) (f : α → β) (hf : Function.Injective f)
    (hMem : ∀ a, f a ∈ s₂ ↔ a ∈ s₁) (g : β → ℝ) (hg : ∀ b ∉ Set.range f, g b = 0) :
    ∑ b ∈ s₂, g b = ∑ a ∈ s₁, g (f a) := by
  classical
  have hImg : ∑ b ∈ s₁.image f, g b = ∑ a ∈ s₁, g (f a) :=
    Finset.sum_image (fun x _ y _ h ↦ hf h)
  rw [← hImg]
  symm
  refine Finset.sum_subset ?_ fun b hbS₂ hbImg ↦ ?_
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact (hMem a).mpr ha
  · by_cases hRng : b ∈ Set.range f
    · rcases hRng with ⟨a, rfl⟩
      exact False.elim (hbImg (Finset.mem_image_of_mem f ((hMem a).mp hbS₂)))
    · exact hg b hRng

/-- Zero-padded flux extension preserves `strongIonBalance` when `strongAcids` and `strongBases`
restrict to `core` on `Set.range mapR`. -/
theorem strongIonBalance_liftFluxByZero {core : MetabolicNetwork M₁ R₁ KO₁}
    {gem : MetabolicNetwork M₂ R₂ KO₂} {mapR : R₁ → R₂} (hInj : Function.Injective mapR)
    (hAcids : ∀ r₁, mapR r₁ ∈ gem.strongAcids ↔ r₁ ∈ core.strongAcids)
    (hBases : ∀ r₁, mapR r₁ ∈ gem.strongBases ↔ r₁ ∈ core.strongBases)
    (v : R₁ → ℝ) (vBio cBio : ℝ) :
    strongIonBalance gem vBio cBio (liftFluxByZero mapR v) = strongIonBalance core vBio cBio v := by
  rw [strongIonBalance_apply, strongIonBalance_apply]
  have hAcidSum :
      ∑ r₂ ∈ gem.strongAcids, liftFluxByZero mapR v r₂ = ∑ r₁ ∈ core.strongAcids, v r₁ := by
    have h := sum_subset_image_of_eq_zero_outside core.strongAcids gem.strongAcids mapR hInj
      hAcids (liftFluxByZero mapR v) fun r₂ hr ↦ liftFluxByZero_eq_zero_of_notMem_range v hr
    simpa [liftFluxByZero_apply hInj] using h
  have hBaseSum :
      ∑ r₂ ∈ gem.strongBases, liftFluxByZero mapR v r₂ = ∑ r₁ ∈ core.strongBases, v r₁ := by
    have h := sum_subset_image_of_eq_zero_outside core.strongBases gem.strongBases mapR hInj
      hBases (liftFluxByZero mapR v) fun r₂ hr ↦ liftFluxByZero_eq_zero_of_notMem_range v hr
    simpa [liftFluxByZero_apply hInj] using h
  rw [hAcidSum, hBaseSum]

private lemma knockoutMap_mulVec_liftKOByOne [Fintype KO₁] [Fintype KO₂]
    {core : MetabolicNetwork M₁ R₁ KO₁}
    {gem : MetabolicNetwork M₂ R₂ KO₂} {mapR : R₁ → R₂} {mapKO : KO₁ → KO₂}
    (hInjKO : Function.Injective mapKO)
    (hKOCore : ∀ r₁ k₁, gem.knockoutMap (mapR r₁) (mapKO k₁) = core.knockoutMap r₁ k₁)
    (hKONew : ∀ r₁ k₂, k₂ ∉ Set.range mapKO → gem.knockoutMap (mapR r₁) k₂ = 0)
    (y : KO₁ → ℝ) (r₁ : R₁) :
    (gem.knockoutMap *ᵥ liftKOByOne mapKO y) (mapR r₁) = (core.knockoutMap *ᵥ y) r₁ := by
  simp only [Matrix.mulVec, dotProduct]
  have h := sum_comp_of_eq_zero_outside mapKO hInjKO
    (fun k₂ ↦ gem.knockoutMap (mapR r₁) k₂ * liftKOByOne mapKO y k₂) fun k₂ hk ↦ by
      rw [hKONew r₁ k₂ hk, zero_mul]
  simpa [hKOCore, liftKOByOne_apply hInjKO] using h

/-- Construct an `IsCoreToGEMEmbedding` from explicit maps `mapM`, `mapR`, `mapKO` (with `mapR`
and `mapKO` injective) embedding a core stoichiometric/knockout network `core` into a larger
network `gem`. -/
noncomputable def IsCoreToGEMEmbedding.ofMatrixExtension
    [Fintype R₁] [Fintype KO₁] [Fintype R₂] [Fintype KO₂]
    {core : MetabolicNetwork M₁ R₁ KO₁} {gem : MetabolicNetwork M₂ R₂ KO₂} {sp : StrainParams}
    (mapM : M₁ → M₂) (mapR : R₁ → R₂) (mapKO : KO₁ → KO₂)
    (hInjR : Function.Injective mapR) (hInjKO : Function.Injective mapKO)
    (hBioIdx : mapR core.bioIdx = gem.bioIdx)
    (hSubIdx : mapR core.substrateIdx = gem.substrateIdx)
    (hProdIdx : mapR core.productIdx = gem.productIdx)
    (hO2Idx : mapR core.oxygenIdx = gem.oxygenIdx)
    (hvBioWT : gem.vBioWT = core.vBioWT)
    (hStoichCore : ∀ m₁ r₁, gem.stoich (mapM m₁) (mapR r₁) = core.stoich m₁ r₁)
    (hStoichNewMet : ∀ m₂ r₁, m₂ ∉ Set.range mapM → gem.stoich m₂ (mapR r₁) = 0)
    (hStoichNewRxn : ∀ m₁ r₂, r₂ ∉ Set.range mapR → gem.stoich (mapM m₁) r₂ = 0)
    (hKOCore : ∀ r₁ k₁, gem.knockoutMap (mapR r₁) (mapKO k₁) = core.knockoutMap r₁ k₁)
    (hKONew : ∀ r₁ k₂, k₂ ∉ Set.range mapKO → gem.knockoutMap (mapR r₁) k₂ = 0)
    (hvLoCore : ∀ r₁, gem.vLower (mapR r₁) = core.vLower r₁)
    (hvUpCore : ∀ r₁, gem.vUpper (mapR r₁) = core.vUpper r₁)
    (hNewRxnZeroFeas : ∀ y : KO₁ → ℝ, Optimization.IsBinaryVec y → ∀ r₂ ∉ Set.range mapR,
      lowerFluxBound gem (liftKOByOne mapKO y) r₂ ≤ 0 ∧
        0 ≤ upperFluxBound gem (liftKOByOne mapKO y) r₂)
    (hAcids : ∀ r₁, mapR r₁ ∈ gem.strongAcids ↔ r₁ ∈ core.strongAcids)
    (hBases : ∀ r₁, mapR r₁ ∈ gem.strongBases ↔ r₁ ∈ core.strongBases) :
    IsCoreToGEMEmbedding core gem sp where
  mapR := mapR
  liftKO := liftKOByOne mapKO
  liftFlux := liftFluxByZero mapR
  mapR_bioIdx := hBioIdx
  mapR_substrateIdx := hSubIdx
  mapR_productIdx := hProdIdx
  mapR_oxygenIdx := hO2Idx
  liftFlux_apply := liftFluxByZero_apply hInjR
  strongIonBalance_lift := strongIonBalance_liftFluxByZero hInjR hAcids hBases
  liftKO_isBinaryVec := fun _ hy ↦ isBinaryVec_liftKOByOne hy
  knockoutCount_liftKO_le := fun y _ ↦ (knockoutCount_liftKOByOne_eq hInjKO y).le
  lift_isFBAPrimalOptimal := by
    intro y v hy hvOpt
    have hKM : ∀ r₁,
        (gem.knockoutMap *ᵥ liftKOByOne mapKO y) (mapR r₁) = (core.knockoutMap *ᵥ y) r₁ :=
      knockoutMap_mulVec_liftKOByOne hInjKO hKOCore hKONew y
    have hvFeas := hvOpt.isFBAPrimalFeasible
    have hLiftFeas : IsFBAPrimalFeasible gem sp (liftKOByOne mapKO y) (liftFluxByZero mapR v) := by
      rw [isFBAPrimalFeasible_iff]
      refine ⟨funext fun m₂ ↦ ?_, ?_, fun r₂ ↦ ?_⟩
      · rw [Pi.zero_apply]
        by_cases hm : m₂ ∈ Set.range mapM
        · rcases hm with ⟨m₁, rfl⟩
          simp only [Matrix.mulVec, dotProduct]
          have hSum := sum_comp_of_eq_zero_outside mapR hInjR
            (fun r₂ ↦ gem.stoich (mapM m₁) r₂ * liftFluxByZero mapR v r₂) fun r₂ hr ↦ by
              rw [liftFluxByZero_eq_zero_of_notMem_range v hr, mul_zero]
          have hCoreRow := congrFun hvFeas.stoich_eq m₁
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hCoreRow
          rw [hSum]
          simpa [hStoichCore, liftFluxByZero_apply hInjR] using hCoreRow
        · simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          by_cases hr : r₂ ∈ Set.range mapR
          · rcases hr with ⟨r₁, rfl⟩
            rw [hStoichNewMet m₂ r₁ hm, zero_mul]
          · rw [liftFluxByZero_eq_zero_of_notMem_range v hr, mul_zero]
      · rw [← hBioIdx, liftFluxByZero_apply hInjR, hvBioWT]
        exact hvFeas.bio_ge
      · by_cases hr : r₂ ∈ Set.range mapR
        · rcases hr with ⟨r₁, rfl⟩
          rw [lowerFluxBound_apply, upperFluxBound_apply, hvLoCore, hvUpCore, hKM r₁,
            liftFluxByZero_apply hInjR]
          exact ⟨hvFeas.lower_le r₁, hvFeas.le_upper r₁⟩
        · rw [liftFluxByZero_eq_zero_of_notMem_range v hr]
          exact hNewRxnZeroFeas y hy r₂ hr
    refine ⟨hLiftFeas, fun v' hv' ↦ ?_⟩
    let vCore : R₁ → ℝ := fun r₁ ↦ v' (mapR r₁)
    have hvCoreFeas : IsFBAPrimalFeasible core sp y vCore := by
      rw [isFBAPrimalFeasible_iff]
      refine ⟨funext fun m₁ ↦ ?_, ?_, fun r₁ ↦ ?_⟩
      · rw [Pi.zero_apply]
        have hGemRow := congrFun hv'.stoich_eq (mapM m₁)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hGemRow
        have hSum := sum_comp_of_eq_zero_outside mapR hInjR
          (fun r₂ ↦ gem.stoich (mapM m₁) r₂ * v' r₂) fun r₂ hr ↦ by
            rw [hStoichNewRxn m₁ r₂ hr, zero_mul]
        simpa [Matrix.mulVec, dotProduct, vCore, hStoichCore] using hSum.symm.trans hGemRow
      · dsimp [vCore]; rw [hBioIdx, ← hvBioWT]; exact hv'.bio_ge
      · dsimp [vCore]
        have hb := hv'.2.2 (mapR r₁)
        rw [lowerFluxBound_apply, upperFluxBound_apply, hvLoCore, hvUpCore, hKM r₁] at hb
        exact hb
    have hOpt := hvOpt.le_fbaPrimalObj hvCoreFeas
    rw [fbaPrimalObj_apply, fbaPrimalObj_apply, ← hBioIdx, liftFluxByZero_apply hInjR]
    exact hOpt

end MatrixExtension

/-! ### Hydraulic residence time and space-time productivity identities -/

section ResidenceTime
variable {M R KO : Type*} [Fintype R] [Fintype KO]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {bp : BioreactorParams}
  {vars : BioreactorVars R KO}

/-- At any `SimulKnockReactor`-feasible operating point under physical parameters, total hydraulic
residence time `(numReactors * vCulture) / vFlowOut` equals `1 / v_bio`. -/
theorem residenceTime_eq_inv_growthRate_of_feasible
    (h : IsSimulKnockReactorFeasible net sp bp vars) (hbp : IsPhysicalBioreactorParams bp) :
    (vars.numReactors : ℝ) * vars.vCulture / vars.vFlowOut = 1 / vars.flux net.bioIdx :=
  residenceTime_eq_inv_growthRate h.isReactorSizingEquations (h.vFlowOut_pos hbp).ne' h.bio_pos.ne'

/-- At any `SimulKnockReactor`-feasible operating point under physical parameters, volumetric
space-time productivity `(annualProdCapacity / tAnnual) / (numReactors * vCulture)` equals
`cP * v_bio`. -/
theorem spaceTimeProductivity_of_feasible
    (h : IsSimulKnockReactorFeasible net sp bp vars) (hbp : IsPhysicalBioreactorParams bp) :
    (bp.annualProdCapacity / bp.tAnnual) / ((vars.numReactors : ℝ) * vars.vCulture) =
      vars.cP * vars.flux net.bioIdx :=
  spaceTimeProductivity_eq_cP_mul_vBio h.isReactorSizingEquations hbp.tAnnual_pos.ne'
    hbp.annualProdCapacity_pos.ne' h.cP_pos.ne' h.bio_pos.ne'

end ResidenceTime

end StructuralProperties

end Papers.arxiv_2507_10128
