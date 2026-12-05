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

public import Papers.arxiv_2507_10128.FBADuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SimulKnock Bilevel Strain Design, Monod Kinetics, and OptKnock Subproblem

Formalization of the bilevel continuous-fermentation strain-design formulation `SimulKnock`, Monod
kinetics and its polynomial auxiliary reformulation, the `OptKnock` strain-design subproblem, and
carbon molar yield (`main.tex`, Sections 1, 2.1, 2.4, 3.3, 3.4, and
4). Concrete small-network non-vacuity and counterexample witnesses for these definitions are
formalized in the companion module `Papers.arxiv_2507_10128.SimulKnockWitnesses`.

## Main declarations

- **Monod kinetics & reformulation**: `Papers.arxiv_2507_10128.monodSubstrateConc`,
  `Papers.arxiv_2507_10128.monodGrowthRate`,
  `Papers.arxiv_2507_10128.monodSubstrateConc_nonneg`,
  `Papers.arxiv_2507_10128.monodGrowthRate_lt`,
  `Papers.arxiv_2507_10128.monodGrowthRate_eq_iff_monodSubstrateConc`,
  `Papers.arxiv_2507_10128.monodSubstrateConc_strictMonoOn`,
  `Papers.arxiv_2507_10128.monod_mass_balance_quad_reform_iff`,
  `Papers.arxiv_2507_10128.monod_mass_balance_aux_iff`,
  `Papers.arxiv_2507_10128.monod_substrate_mass_balance_eq_effluent`,
  `Papers.arxiv_2507_10128.substrate_mass_balance_of_effluent_eq_zero`.
- **`SimulKnock`**: `Papers.arxiv_2507_10128.spaceTimeYield`,
  `Papers.arxiv_2507_10128.IsSimulKnockFeasible`, `Papers.arxiv_2507_10128.IsSimulKnockOptimal`,
  `Papers.arxiv_2507_10128.IsSimulKnockSingleLevelFeasible`,
  `Papers.arxiv_2507_10128.IsSimulKnockSingleLevelOptimal`,
  `Papers.arxiv_2507_10128.isSimulKnockFeasible_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.isSimulKnockOptimal_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.eq_of_isSimulKnockFeasible`,
  `Papers.arxiv_2507_10128.eq_of_isSimulKnockFeasible_of_cSFeed`,
  `Papers.arxiv_2507_10128.spaceTimeYield_mono_maxKnockouts`,
  `Papers.arxiv_2507_10128.exists_simulKnockFeasible_lt_spaceTimeYield_of_pos`.
- **`OptKnock` & carbon yield**: `Papers.arxiv_2507_10128.optKnockObj`,
  `Papers.arxiv_2507_10128.IsOptKnockFeasible`, `Papers.arxiv_2507_10128.IsOptKnockOptimal`,
  `Papers.arxiv_2507_10128.IsOptKnockSingleLevelFeasible`,
  `Papers.arxiv_2507_10128.IsOptKnockSingleLevelOptimal`,
  `Papers.arxiv_2507_10128.isOptKnockFeasible_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.isOptKnockOptimal_iff_exists_singleLevel`,
  `Papers.arxiv_2507_10128.optKnockObj_mono_maxKnockouts`,
  `Papers.arxiv_2507_10128.exists_isSimulKnockFeasible_of_isOptKnockFeasible`,
  `Papers.arxiv_2507_10128.carbonMolarYield`, `Papers.arxiv_2507_10128.carbonMolarYield_le_one`,
  `Papers.arxiv_2507_10128.carbonMolarYield_eq_of_glucose_formate`,
  `Papers.arxiv_2507_10128.carbonMolarYield_eq_macroscopic`.

## Source correspondence

`main.tex`:
- Section 1 (`ll. 283–302`), Section 3.3 (`ll. 923–999`): `OptKnock` (`\citep{Burgard.2003}`).
- Section 2.1, Eqs. (1)–(6) (`\label{eq:max_STY}`–`\label{eq:lower_level_FBA}`, ll. 386–423).
- Section 2.4 (`l. 771`): auxiliary polynomial reformulation of the Monod substrate mass balance.
- Section 3.4 (`ll. 1043–1047`): effluent substrate relation and carbon molar yield.
- Section 4 (`l. 1111`): zero-substrate-concentration approximation in the reactor mass balance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### Monod kinetics and auxiliary quadratic reformulation -/

section MonodKinetics

/-- Inverse Monod substrate concentration $K_S v_{\mathrm{bio}} / (v_{\mathrm{bio}}^{\max} -
v_{\mathrm{bio}})$ sustaining growth rate $v_{\mathrm{bio}} < v_{\mathrm{bio}}^{\max}$. -/
noncomputable def monodSubstrateConc (ks vBioMax vBio : ℝ) : ℝ := ks * vBio / (vBioMax - vBio)
lemma monodSubstrateConc_def (ks vBioMax vBio : ℝ) :
    monodSubstrateConc ks vBioMax vBio = ks * vBio / (vBioMax - vBio) := rfl
@[simp, grind =] lemma monodSubstrateConc_apply (ks vBioMax vBio : ℝ) :
    monodSubstrateConc ks vBioMax vBio = ks * vBio / (vBioMax - vBio) := rfl

/-- Monod specific growth rate $v_{\mathrm{bio}}^{\max} c_S / (K_S + c_S)$ at substrate
concentration $c_S$, maximum growth rate $v_{\mathrm{bio}}^{\max}$, and Monod constant $K_S$. -/
noncomputable def monodGrowthRate (ks vBioMax cS : ℝ) : ℝ := vBioMax * cS / (ks + cS)
lemma monodGrowthRate_def (ks vBioMax cS : ℝ) :
    monodGrowthRate ks vBioMax cS = vBioMax * cS / (ks + cS) := rfl
@[simp, grind =] lemma monodGrowthRate_apply (ks vBioMax cS : ℝ) :
    monodGrowthRate ks vBioMax cS = vBioMax * cS / (ks + cS) := rfl

/-- On `0 ≤ ks`, `0 ≤ vBio`, and `vBio < vBioMax`, `monodSubstrateConc` is nonnegative. -/
theorem monodSubstrateConc_nonneg {ks vBioMax vBio : ℝ}
    (hks : 0 ≤ ks) (hv0 : 0 ≤ vBio) (hv : vBio < vBioMax) :
    0 ≤ monodSubstrateConc ks vBioMax vBio := by
  rw [monodSubstrateConc_apply]; exact div_nonneg (mul_nonneg hks hv0) (sub_pos.mpr hv).le

/-- On `0 < ks`, `0 < vBioMax`, and `0 ≤ cS`, `monodGrowthRate` stays strictly below `vBioMax`. -/
theorem monodGrowthRate_lt {ks vBioMax cS : ℝ}
    (hks : 0 < ks) (hvMax : 0 < vBioMax) (hcS : 0 ≤ cS) :
    monodGrowthRate ks vBioMax cS < vBioMax := by
  rw [monodGrowthRate_apply, div_lt_iff₀ (add_pos_of_pos_of_nonneg hks hcS)]; nlinarith

/-- Equivalence between Monod growth-rate evaluation and the inverted substrate concentration for
`0 < ks`, `0 ≤ cS`, and `vBio < vBioMax`. -/
theorem monodGrowthRate_eq_iff_monodSubstrateConc {ks vBioMax cS vBio : ℝ}
    (hks : 0 < ks) (hcS : 0 ≤ cS) (hv : vBio < vBioMax) :
    monodGrowthRate ks vBioMax cS = vBio ↔ cS = monodSubstrateConc ks vBioMax vBio := by
  have hden1 : ks + cS ≠ 0 := (add_pos_of_pos_of_nonneg hks hcS).ne'
  have hden2 : vBioMax - vBio ≠ 0 := (sub_pos.mpr hv).ne'
  rw [monodGrowthRate_apply, monodSubstrateConc_apply, div_eq_iff hden1, eq_div_iff hden2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under `0 < ks` and `0 < vBioMax`, `monodSubstrateConc ks vBioMax` is strictly increasing on
`Set.Ico 0 vBioMax`. -/
theorem monodSubstrateConc_strictMonoOn {ks vBioMax : ℝ} (hks : 0 < ks) (hvMax : 0 < vBioMax) :
    StrictMonoOn (monodSubstrateConc ks vBioMax) (Set.Ico 0 vBioMax) := by
  intro x hx y hy hxy
  have hxpos : 0 < vBioMax - x := sub_pos.mpr hx.2
  have hypos : 0 < vBioMax - y := sub_pos.mpr hy.2
  rw [monodSubstrateConc_apply, monodSubstrateConc_apply, ← sub_pos]
  have hdiff : ks * y / (vBioMax - y) - ks * x / (vBioMax - x) =
      ks * vBioMax * (y - x) / ((vBioMax - y) * (vBioMax - x)) := by
    field_simp [hxpos.ne', hypos.ne']; ring
  rw [hdiff]; exact div_pos (mul_pos (mul_pos hks hvMax) (sub_pos.mpr hxy)) (mul_pos hypos hxpos)

/-- Polynomial quadratic reformulation of the Monod substrate mass balance obtained by clearing
the nonzero denominator `vBioMax - vBio`. -/
theorem monod_mass_balance_quad_reform_iff {ks vBioMax vBio vS mS cBio cSFeed : ℝ}
    (hv : vBio < vBioMax) :
    -vS * mS * cBio + vBio * (cSFeed - monodSubstrateConc ks vBioMax vBio) = 0 ↔
      (vBioMax - vBio) * (vBio * cSFeed - vS * mS * cBio) = ks * vBio ^ 2 := by
  have hden : vBioMax - vBio ≠ 0 := (sub_pos.mpr hv).ne'
  rw [monodSubstrateConc_apply]
  have hmul :
      (vBioMax - vBio) * (-vS * mS * cBio + vBio * (cSFeed - ks * vBio / (vBioMax - vBio))) =
        (vBioMax - vBio) * (vBio * cSFeed - vS * mS * cBio) - ks * vBio ^ 2 := by
    field_simp [hden]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ (mul_eq_zero.mp (by rw [hmul, h, sub_self])).resolve_left hden⟩
  linarith [show (vBioMax - vBio) * (vBio * cSFeed - vS * mS * cBio) - ks * vBio ^ 2 = 0 by
    rw [← hmul, h, mul_zero]]

/-- Auxiliary-variable bilinear reformulation of the Monod substrate mass balance introducing the
effluent substrate concentration `cS` as an explicit auxiliary variable. -/
theorem monod_mass_balance_aux_iff {ks vBioMax vBio vS mS cBio cSFeed : ℝ}
    (hv : vBio < vBioMax) :
    -vS * mS * cBio + vBio * (cSFeed - monodSubstrateConc ks vBioMax vBio) = 0 ↔
      ∃ cS : ℝ, (vBioMax - vBio) * cS = ks * vBio ∧
        -vS * mS * cBio + vBio * (cSFeed - cS) = 0 := by
  have hden : vBioMax - vBio ≠ 0 := (sub_pos.mpr hv).ne'
  refine ⟨fun h ↦ ⟨monodSubstrateConc ks vBioMax vBio, ?_, h⟩, fun ⟨cS, hcS, hbal⟩ ↦ ?_⟩
  · rw [monodSubstrateConc_apply, mul_div_cancel₀ _ hden]
  · have hcSeq : cS = monodSubstrateConc ks vBioMax vBio := by
      rw [monodSubstrateConc_apply, eq_div_iff hden]; linarith
    rwa [← hcSeq]

/-- At strictly positive growth rate `0 < vBio`, the Monod substrate mass balance equates
`cSFeed - monodSubstrateConc ks vBioMax vBio` to `vS * mS * cBio / vBio`. -/
theorem monod_substrate_mass_balance_eq_effluent {ks vBioMax vBio vS mS cBio cSFeed : ℝ}
    (hv0 : 0 < vBio)
    (hbal : -vS * mS * cBio + vBio * (cSFeed - monodSubstrateConc ks vBioMax vBio) = 0) :
    cSFeed - monodSubstrateConc ks vBioMax vBio = vS * mS * cBio / vBio := by
  rw [eq_div_iff hv0.ne']; linarith

/-- Zero-substrate-concentration approximation of the reactor substrate mass balance (Section 4):
setting the effluent substrate concentration `cS` to zero reduces Eq. (3) to
`-vS * mS * cBio + vBio * cSFeed = 0`. -/
theorem substrate_mass_balance_of_effluent_eq_zero {vBio vS mS cBio cSFeed cS : ℝ}
    (hcS : cS = 0) (hbal : -vS * mS * cBio + vBio * (cSFeed - cS) = 0) :
    -vS * mS * cBio + vBio * cSFeed = 0 := by
  rw [hcS, sub_zero] at hbal; exact hbal

end MonodKinetics

/-! ### `SimulKnock` bilevel and single-level formulation -/

section SimulKnock

section Objective
variable {M R KO : Type*}

/-- Space-time yield $c_P \cdot v_{\mathrm{bio}}$ maximized in the upper level of `SimulKnock`. -/
def spaceTimeYield (net : MetabolicNetwork M R KO) (vars : SimulKnockVars R KO) : ℝ :=
  vars.cP * vars.flux net.bioIdx
lemma spaceTimeYield_def (net : MetabolicNetwork M R KO) (vars : SimulKnockVars R KO) :
    spaceTimeYield net vars = vars.cP * vars.flux net.bioIdx := rfl
@[simp, grind =] lemma spaceTimeYield_apply (net : MetabolicNetwork M R KO)
    (vars : SimulKnockVars R KO) : spaceTimeYield net vars = vars.cP * vars.flux net.bioIdx := rfl

end Objective

section BilevelFeasibility
variable {M R KO : Type*} [Fintype R] [Fintype KO]

/-- Feasibility of `vars` in the bilevel `SimulKnock` formulation: binary knockout vector with
at most `sp.maxKnockouts` deletions, nonnegative concentrations, biomass growth rate in `[0,
sp.vBioOpt)`, substrate and product mass balances, and lower-level FBA primal optimality. -/
def IsSimulKnockFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) : Prop :=
  Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧
    0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧ 0 ≤ vars.cBio ∧
    0 ≤ vars.flux net.bioIdx ∧ vars.flux net.bioIdx < sp.vBioOpt ∧
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) = 0 ∧
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio - vars.cP * vars.flux net.bioIdx =
      0 ∧ IsFBAPrimalOptimal net sp vars.knockouts vars.flux
lemma isSimulKnockFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) : IsSimulKnockFeasible net sp vars =
      (Optimization.IsBinaryVec vars.knockouts ∧
        knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧
        0 ≤ vars.cBio ∧ 0 ≤ vars.flux net.bioIdx ∧ vars.flux net.bioIdx < sp.vBioOpt ∧
        -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
          (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) =
          0 ∧ vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsFBAPrimalOptimal net sp vars.knockouts vars.flux) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {vars vars' : SimulKnockVars R KO}
@[simp, grind =] lemma isSimulKnockFeasible_iff : IsSimulKnockFeasible net sp vars ↔
    Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧
      0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧ 0 ≤ vars.cBio ∧ 0 ≤ vars.flux net.bioIdx ∧
      vars.flux net.bioIdx < sp.vBioOpt ∧ -vars.flux net.substrateIdx * sp.molarMassSubstrate *
        vars.cBio + vars.flux net.bioIdx * (vars.cSFeed - monodSubstrateConc sp.monodConstant
        sp.vBioOpt (vars.flux net.bioIdx)) = 0 ∧ vars.flux net.productIdx * sp.molarMassProduct *
        vars.cBio - vars.cP * vars.flux net.bioIdx = 0 ∧
      IsFBAPrimalOptimal net sp vars.knockouts vars.flux := .rfl

/-- A `SimulKnock`-feasible point has a binary knockout vector. -/
theorem IsSimulKnockFeasible.isBinaryVec (h : IsSimulKnockFeasible net sp vars) :
    Optimization.IsBinaryVec vars.knockouts := h.1
/-- A `SimulKnock`-feasible point satisfies the knockout-count budget. -/
theorem IsSimulKnockFeasible.knockoutCount_le (h : IsSimulKnockFeasible net sp vars) :
    knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) := h.2.1
/-- A `SimulKnock`-feasible point has nonnegative substrate feed concentration. -/
theorem IsSimulKnockFeasible.cSFeed_nonneg (h : IsSimulKnockFeasible net sp vars) :
    0 ≤ vars.cSFeed := h.2.2.1
/-- A `SimulKnock`-feasible point has nonnegative product concentration. -/
theorem IsSimulKnockFeasible.cP_nonneg (h : IsSimulKnockFeasible net sp vars) :
    0 ≤ vars.cP := h.2.2.2.1
/-- A `SimulKnock`-feasible point has nonnegative biomass concentration. -/
theorem IsSimulKnockFeasible.cBio_nonneg (h : IsSimulKnockFeasible net sp vars) :
    0 ≤ vars.cBio := h.2.2.2.2.1
/-- A `SimulKnock`-feasible point has nonnegative biomass growth flux. -/
theorem IsSimulKnockFeasible.bio_nonneg (h : IsSimulKnockFeasible net sp vars) :
    0 ≤ vars.flux net.bioIdx := h.2.2.2.2.2.1
/-- A `SimulKnock`-feasible point lies strictly below `sp.vBioOpt`. -/
theorem IsSimulKnockFeasible.bio_lt_vBioOpt (h : IsSimulKnockFeasible net sp vars) :
    vars.flux net.bioIdx < sp.vBioOpt := h.2.2.2.2.2.2.1
/-- A `SimulKnock`-feasible point satisfies the Monod substrate mass balance. -/
theorem IsSimulKnockFeasible.substrate_mass_balance (h : IsSimulKnockFeasible net sp vars) :
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) = 0 :=
  h.2.2.2.2.2.2.2.1
/-- A `SimulKnock`-feasible point satisfies the product mass balance. -/
theorem IsSimulKnockFeasible.product_mass_balance (h : IsSimulKnockFeasible net sp vars) :
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := h.2.2.2.2.2.2.2.2.1
/-- A `SimulKnock`-feasible point attains lower-level FBA primal optimality. -/
theorem IsSimulKnockFeasible.isFBAPrimalOptimal (h : IsSimulKnockFeasible net sp vars) :
    IsFBAPrimalOptimal net sp vars.knockouts vars.flux := h.2.2.2.2.2.2.2.2.2

/-- At any `SimulKnock`-feasible point, `spaceTimeYield net vars` equals `v_P * M_P * c_bio`. -/
theorem spaceTimeYield_eq_productFlux_mul (h : IsSimulKnockFeasible net sp vars) :
    spaceTimeYield net vars = vars.flux net.productIdx * sp.molarMassProduct * vars.cBio := by
  rw [spaceTimeYield_apply]; linarith [h.product_mass_balance]

/-- **Degree-of-freedom uniqueness theorem for `SimulKnock` (`(flux, cBio)` parameterization)**:
once two `SimulKnock`-feasible operating points share `(flux, cBio)` with `0 < vars₁.flux
net.bioIdx`, the product concentration `cP`, substrate feed concentration `cSFeed`, and
`spaceTimeYield` are uniquely determined and equal across both solutions. -/
theorem eq_of_isSimulKnockFeasible {vars₁ vars₂ : SimulKnockVars R KO}
    (h₁ : IsSimulKnockFeasible net sp vars₁) (h₂ : IsSimulKnockFeasible net sp vars₂)
    (hbio : 0 < vars₁.flux net.bioIdx) (hflux : vars₁.flux = vars₂.flux)
    (hcBio : vars₁.cBio = vars₂.cBio) :
    vars₁.cP = vars₂.cP ∧ vars₁.cSFeed = vars₂.cSFeed ∧
      spaceTimeYield net vars₁ = spaceTimeYield net vars₂ := by
  have hcP : vars₁.cP = vars₂.cP := by
    have hb1 := h₁.product_mass_balance; have hb2 := h₂.product_mass_balance
    rw [← hflux, ← hcBio] at hb2
    exact mul_right_cancel₀ hbio.ne' (by linarith)
  have hcSFeed : vars₁.cSFeed = vars₂.cSFeed := by
    have hb1 := h₁.substrate_mass_balance; have hb2 := h₂.substrate_mass_balance
    rw [← hflux, ← hcBio] at hb2
    exact mul_left_cancel₀ hbio.ne' (by linarith)
  refine ⟨hcP, hcSFeed, ?_⟩
  rw [spaceTimeYield_apply, spaceTimeYield_apply, hcP, hflux]

/-- **Degree-of-freedom uniqueness theorem for `SimulKnock` (`(flux, cSFeed)` parameterization)**:
matching `main.tex:419` (where `(y, c_{S,Feed})` and the lower-level flux vector `v` are the
degrees of freedom), once two `SimulKnock`-feasible operating points with `0 < vars₁.flux
net.bioIdx` and `vars₁.flux net.substrateIdx * sp.molarMassSubstrate ≠ 0` share `(flux, cSFeed)`,
the biomass concentration `cBio`, product concentration `cP`, and `spaceTimeYield` are uniquely
determined and equal across both solutions. -/
theorem eq_of_isSimulKnockFeasible_of_cSFeed {vars₁ vars₂ : SimulKnockVars R KO}
    (h₁ : IsSimulKnockFeasible net sp vars₁) (h₂ : IsSimulKnockFeasible net sp vars₂)
    (hbio : 0 < vars₁.flux net.bioIdx)
    (hsub : vars₁.flux net.substrateIdx * sp.molarMassSubstrate ≠ 0)
    (hflux : vars₁.flux = vars₂.flux) (hcSFeed : vars₁.cSFeed = vars₂.cSFeed) :
    vars₁.cBio = vars₂.cBio ∧ vars₁.cP = vars₂.cP ∧
      spaceTimeYield net vars₁ = spaceTimeYield net vars₂ := by
  have hcBio : vars₁.cBio = vars₂.cBio := by
    have hb1 := h₁.substrate_mass_balance; have hb2 := h₂.substrate_mass_balance
    rw [← hflux, ← hcSFeed] at hb2
    exact mul_left_cancel₀ hsub (by linarith)
  obtain ⟨hcP, _, hsty⟩ := eq_of_isSimulKnockFeasible h₁ h₂ hbio hflux hcBio
  exact ⟨hcBio, hcP, hsty⟩

/-- A `SimulKnock`-feasible point under `sp.maxKnockouts = 0` keeps every reaction active. -/
theorem isSimulKnockFeasible_zero_knockouts_eq_one
    (hmax : sp.maxKnockouts = 0) (h : IsSimulKnockFeasible net sp vars) :
    vars.knockouts = fun _ ↦ 1 := by
  funext i; have hc := h.knockoutCount_le; rw [hmax, Nat.cast_zero] at hc
  exact eq_one_of_isBinaryVec_of_knockoutCount_le_zero h.isBinaryVec hc i

/-- Relaxing the maximum allowable knockout budget preserves `SimulKnock` feasibility. -/
theorem isSimulKnockFeasible_mono_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h : IsSimulKnockFeasible net { sp with maxKnockouts := κ₁ } vars) :
    IsSimulKnockFeasible net { sp with maxKnockouts := κ₂ } vars :=
  ⟨h.isBinaryVec, h.knockoutCount_le.trans (Nat.cast_le.mpr hκ), h.cSFeed_nonneg, h.cP_nonneg,
    h.cBio_nonneg, h.bio_nonneg, h.bio_lt_vBioOpt, h.substrate_mass_balance,
    h.product_mass_balance, h.isFBAPrimalOptimal⟩

/-- Optimality in the bilevel `SimulKnock` problem: `vars` is feasible and maximizes
`spaceTimeYield` over all `SimulKnock`-feasible variable assignments. -/
def IsSimulKnockOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) : Prop :=
  IsSimulKnockFeasible net sp vars ∧ ∀ vars' : SimulKnockVars R KO,
    IsSimulKnockFeasible net sp vars' → spaceTimeYield net vars' ≤ spaceTimeYield net vars

lemma isSimulKnockOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) : IsSimulKnockOptimal net sp vars =
      (IsSimulKnockFeasible net sp vars ∧ ∀ vars' : SimulKnockVars R KO,
        IsSimulKnockFeasible net sp vars' → spaceTimeYield net vars' ≤ spaceTimeYield net vars) :=
  rfl
@[simp, grind =] lemma isSimulKnockOptimal_iff : IsSimulKnockOptimal net sp vars ↔
    IsSimulKnockFeasible net sp vars ∧ ∀ vars' : SimulKnockVars R KO,
      IsSimulKnockFeasible net sp vars' → spaceTimeYield net vars' ≤ spaceTimeYield net vars := .rfl

/-- An optimal `SimulKnock` solution is `SimulKnock`-feasible. -/
theorem IsSimulKnockOptimal.isSimulKnockFeasible (h : IsSimulKnockOptimal net sp vars) :
    IsSimulKnockFeasible net sp vars := h.1
/-- An optimal `SimulKnock` solution attains at least the space-time yield of any feasible point. -/
theorem IsSimulKnockOptimal.le_spaceTimeYield (h : IsSimulKnockOptimal net sp vars)
    (h' : IsSimulKnockFeasible net sp vars') : spaceTimeYield net vars' ≤ spaceTimeYield net vars :=
  h.2 vars' h'

/-- Optimal `SimulKnock` space-time yield is monotone nondecreasing in `maxKnockouts`. -/
theorem spaceTimeYield_mono_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h₁ : IsSimulKnockOptimal net { sp with maxKnockouts := κ₁ } vars)
    (h₂ : IsSimulKnockOptimal net { sp with maxKnockouts := κ₂ } vars') :
    spaceTimeYield net vars ≤ spaceTimeYield net vars' :=
  h₂.le_spaceTimeYield (isSimulKnockFeasible_mono_maxKnockouts hκ h₁.isSimulKnockFeasible)

/-- Without an upper bound on `cSFeed` or `cBio`, any `SimulKnock`-feasible point with positive
growth, positive `v_P * M_P`, and `0 ≤ v_S * M_S` scales to strictly higher space-time yield. -/
theorem exists_simulKnockFeasible_lt_spaceTimeYield_of_pos
    (h : IsSimulKnockFeasible net sp vars) (hbio : 0 < vars.flux net.bioIdx)
    (hprod : 0 < vars.flux net.productIdx * sp.molarMassProduct)
    (hsub : 0 ≤ vars.flux net.substrateIdx * sp.molarMassSubstrate) :
    ∃ vars' : SimulKnockVars R KO,
      IsSimulKnockFeasible net sp vars' ∧ spaceTimeYield net vars < spaceTimeYield net vars' := by
  let vBio := vars.flux net.bioIdx
  let vars' : SimulKnockVars R KO :=
    { knockouts := vars.knockouts, cBio := vars.cBio + 1, flux := vars.flux
      cSFeed := vars.cSFeed + vars.flux net.substrateIdx * sp.molarMassSubstrate / vBio
      cP := vars.cP + vars.flux net.productIdx * sp.molarMassProduct / vBio }
  have hbalS : -vars'.flux net.substrateIdx * sp.molarMassSubstrate * vars'.cBio +
      vars'.flux net.bioIdx * (vars'.cSFeed -
        monodSubstrateConc sp.monodConstant sp.vBioOpt (vars'.flux net.bioIdx)) = 0 := by
    have h0 := h.substrate_mass_balance; dsimp only [vars']
    change -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio +
      vBio * (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt vBio) = 0 at h0
    linarith [mul_div_cancel₀ (vars.flux net.substrateIdx * sp.molarMassSubstrate) hbio.ne']
  have hbalP : vars'.flux net.productIdx * sp.molarMassProduct * vars'.cBio -
      vars'.cP * vars'.flux net.bioIdx = 0 := by
    have h0 := h.product_mass_balance; dsimp only [vars']
    change vars.flux net.productIdx * sp.molarMassProduct * vars.cBio - vars.cP * vBio = 0 at h0
    linarith [div_mul_cancel₀ (vars.flux net.productIdx * sp.molarMassProduct) hbio.ne']
  have hfeas' : IsSimulKnockFeasible net sp vars' :=
    ⟨h.isBinaryVec, h.knockoutCount_le, add_nonneg h.cSFeed_nonneg (div_nonneg hsub hbio.le),
      add_nonneg h.cP_nonneg (div_nonneg hprod.le hbio.le), by linarith [h.cBio_nonneg],
      h.bio_nonneg, h.bio_lt_vBioOpt, hbalS, hbalP, h.isFBAPrimalOptimal⟩
  refine ⟨vars', hfeas', ?_⟩
  rw [spaceTimeYield_eq_productFlux_mul h, spaceTimeYield_eq_productFlux_mul hfeas']
  dsimp only [vars']; linarith

end BilevelFeasibility

section SingleLevelReformulation
variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]

/-- Single-level strong-duality feasibility for `SimulKnock`: upper-level constraints together
with `IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d`. -/
def IsSimulKnockSingleLevelFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) (d : FBADuals M R) : Prop :=
  Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧
    0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧ 0 ≤ vars.cBio ∧
    0 ≤ vars.flux net.bioIdx ∧ vars.flux net.bioIdx < sp.vBioOpt ∧
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) = 0 ∧
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio - vars.cP * vars.flux net.bioIdx =
      0 ∧ IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d
lemma isSimulKnockSingleLevelFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) (d : FBADuals M R) :
    IsSimulKnockSingleLevelFeasible net sp vars d =
      (Optimization.IsBinaryVec vars.knockouts ∧ knockoutCount vars.knockouts ≤
        (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧ 0 ≤ vars.cBio ∧
        0 ≤ vars.flux net.bioIdx ∧ vars.flux net.bioIdx < sp.vBioOpt ∧ -vars.flux net.substrateIdx *
          sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx * (vars.cSFeed -
          monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) = 0 ∧
        vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
          vars.cP * vars.flux net.bioIdx = 0 ∧
        IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams}
  {vars vars' : SimulKnockVars R KO} {d d' : FBADuals M R}
@[simp, grind =] lemma isSimulKnockSingleLevelFeasible_iff :
    IsSimulKnockSingleLevelFeasible net sp vars d ↔ Optimization.IsBinaryVec vars.knockouts ∧
      knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) ∧ 0 ≤ vars.cSFeed ∧ 0 ≤ vars.cP ∧
      0 ≤ vars.cBio ∧ 0 ≤ vars.flux net.bioIdx ∧ vars.flux net.bioIdx < sp.vBioOpt ∧
      -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
        (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) =
        0 ∧ vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
        vars.cP * vars.flux net.bioIdx = 0 ∧
      IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d := .rfl

/-- A single-level `SimulKnock`-feasible point has a binary knockout vector. -/
theorem IsSimulKnockSingleLevelFeasible.isBinaryVec
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) :
    Optimization.IsBinaryVec vars.knockouts := h.1
/-- A single-level `SimulKnock`-feasible point satisfies the knockout-count budget. -/
theorem IsSimulKnockSingleLevelFeasible.knockoutCount_le
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) :
    knockoutCount vars.knockouts ≤ (sp.maxKnockouts : ℝ) := h.2.1
/-- A single-level `SimulKnock`-feasible point has nonnegative substrate feed concentration. -/
theorem IsSimulKnockSingleLevelFeasible.cSFeed_nonneg
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : 0 ≤ vars.cSFeed := h.2.2.1
/-- A single-level `SimulKnock`-feasible point has nonnegative product concentration. -/
theorem IsSimulKnockSingleLevelFeasible.cP_nonneg
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : 0 ≤ vars.cP := h.2.2.2.1
/-- A single-level `SimulKnock`-feasible point has nonnegative biomass concentration. -/
theorem IsSimulKnockSingleLevelFeasible.cBio_nonneg
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : 0 ≤ vars.cBio := h.2.2.2.2.1
/-- A single-level `SimulKnock`-feasible point has nonnegative biomass growth flux. -/
theorem IsSimulKnockSingleLevelFeasible.bio_nonneg
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : 0 ≤ vars.flux net.bioIdx :=
  h.2.2.2.2.2.1
/-- A single-level `SimulKnock`-feasible point satisfies `v_bio < sp.vBioOpt`. -/
theorem IsSimulKnockSingleLevelFeasible.bio_lt_vBioOpt
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : vars.flux net.bioIdx < sp.vBioOpt :=
  h.2.2.2.2.2.2.1
/-- A single-level `SimulKnock`-feasible point satisfies the Monod substrate mass balance. -/
theorem IsSimulKnockSingleLevelFeasible.substrate_mass_balance
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) :
    -vars.flux net.substrateIdx * sp.molarMassSubstrate * vars.cBio + vars.flux net.bioIdx *
      (vars.cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt (vars.flux net.bioIdx)) = 0 :=
  h.2.2.2.2.2.2.2.1
/-- A single-level `SimulKnock`-feasible point satisfies the product mass balance. -/
theorem IsSimulKnockSingleLevelFeasible.product_mass_balance
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) :
    vars.flux net.productIdx * sp.molarMassProduct * vars.cBio -
      vars.cP * vars.flux net.bioIdx = 0 := h.2.2.2.2.2.2.2.2.1
/-- A single-level `SimulKnock`-feasible point satisfies `IsFBASingleLevelOptimal`. -/
theorem IsSimulKnockSingleLevelFeasible.isFBASingleLevelOptimal
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) :
    IsFBASingleLevelOptimal net sp vars.knockouts vars.flux d := h.2.2.2.2.2.2.2.2.2

/-- Any single-level `SimulKnock`-feasible `(vars, d)` yields bilevel feasibility of `vars`. -/
theorem IsSimulKnockSingleLevelFeasible.isSimulKnockFeasible
    (h : IsSimulKnockSingleLevelFeasible net sp vars d) : IsSimulKnockFeasible net sp vars :=
  ⟨h.isBinaryVec, h.knockoutCount_le, h.cSFeed_nonneg, h.cP_nonneg, h.cBio_nonneg,
    h.bio_nonneg, h.bio_lt_vBioOpt, h.substrate_mass_balance, h.product_mass_balance,
    h.isFBASingleLevelOptimal.isFBAPrimalOptimal⟩

/-- **Bilevel-to-single-level feasibility equivalence for `SimulKnock`**: `vars` is bilevel
feasible if and only if there exist dual FBA multipliers `d` making `(vars, d)` single-level
feasible. -/
theorem isSimulKnockFeasible_iff_exists_singleLevel :
    IsSimulKnockFeasible net sp vars ↔
      ∃ d : FBADuals M R, IsSimulKnockSingleLevelFeasible net sp vars d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isSimulKnockFeasible⟩
  obtain ⟨d, hd⟩ := isFBAPrimalOptimal_iff_exists_isFBASingleLevelOptimal.mp h.isFBAPrimalOptimal
  exact ⟨d, h.isBinaryVec, h.knockoutCount_le, h.cSFeed_nonneg, h.cP_nonneg, h.cBio_nonneg,
    h.bio_nonneg, h.bio_lt_vBioOpt, h.substrate_mass_balance, h.product_mass_balance, hd⟩

/-- Single-level strong-duality optimality for `SimulKnock`. -/
def IsSimulKnockSingleLevelOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) (d : FBADuals M R) : Prop :=
  IsSimulKnockSingleLevelFeasible net sp vars d ∧ ∀ (vars' : SimulKnockVars R KO)
    (d' : FBADuals M R), IsSimulKnockSingleLevelFeasible net sp vars' d' →
      spaceTimeYield net vars' ≤ spaceTimeYield net vars

lemma isSimulKnockSingleLevelOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (vars : SimulKnockVars R KO) (d : FBADuals M R) :
    IsSimulKnockSingleLevelOptimal net sp vars d =
      (IsSimulKnockSingleLevelFeasible net sp vars d ∧ ∀ (vars' : SimulKnockVars R KO)
        (d' : FBADuals M R), IsSimulKnockSingleLevelFeasible net sp vars' d' →
          spaceTimeYield net vars' ≤ spaceTimeYield net vars) := rfl
@[simp, grind =] lemma isSimulKnockSingleLevelOptimal_iff :
    IsSimulKnockSingleLevelOptimal net sp vars d ↔
      IsSimulKnockSingleLevelFeasible net sp vars d ∧ ∀ (vars' : SimulKnockVars R KO)
        (d' : FBADuals M R), IsSimulKnockSingleLevelFeasible net sp vars' d' →
          spaceTimeYield net vars' ≤ spaceTimeYield net vars := .rfl

/-- A single-level `SimulKnock`-optimal pair is single-level feasible. -/
theorem IsSimulKnockSingleLevelOptimal.isSimulKnockSingleLevelFeasible
    (h : IsSimulKnockSingleLevelOptimal net sp vars d) :
    IsSimulKnockSingleLevelFeasible net sp vars d := h.1
/-- A single-level `SimulKnock`-optimal pair attains at least the space-time yield of any
single-level feasible pair. -/
theorem IsSimulKnockSingleLevelOptimal.le_spaceTimeYield
    (h : IsSimulKnockSingleLevelOptimal net sp vars d)
    (h' : IsSimulKnockSingleLevelFeasible net sp vars' d') :
    spaceTimeYield net vars' ≤ spaceTimeYield net vars := h.2 vars' d' h'
/-- Any single-level `SimulKnock`-optimal pair `(vars, d)` certifies bilevel optimality. -/
theorem IsSimulKnockSingleLevelOptimal.isSimulKnockOptimal
    (h : IsSimulKnockSingleLevelOptimal net sp vars d) : IsSimulKnockOptimal net sp vars := by
  refine ⟨h.isSimulKnockSingleLevelFeasible.isSimulKnockFeasible, fun vars' h' ↦ ?_⟩
  obtain ⟨d', hd'⟩ := isSimulKnockFeasible_iff_exists_singleLevel.mp h'
  exact h.le_spaceTimeYield hd'

/-- **Bilevel-to-single-level optimality equivalence for `SimulKnock`**. -/
theorem isSimulKnockOptimal_iff_exists_singleLevel :
    IsSimulKnockOptimal net sp vars ↔
      ∃ d : FBADuals M R, IsSimulKnockSingleLevelOptimal net sp vars d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isSimulKnockOptimal⟩
  obtain ⟨d, hd⟩ := isSimulKnockFeasible_iff_exists_singleLevel.mp h.isSimulKnockFeasible
  exact ⟨d, hd, fun vars' _ h' ↦ h.le_spaceTimeYield h'.isSimulKnockFeasible⟩

end SingleLevelReformulation
end SimulKnock

/-! ### `OptKnock` strain-design subproblem (Stage 1) -/

section OptKnock

section Objective
variable {M R KO : Type*}

/-- Objective $v_P$ maximized in the upper level of `OptKnock`. -/
def optKnockObj (net : MetabolicNetwork M R KO) (v : R → ℝ) : ℝ := v net.productIdx
lemma optKnockObj_def (net : MetabolicNetwork M R KO) (v : R → ℝ) :
    optKnockObj net v = v net.productIdx := rfl
@[simp, grind =] lemma optKnockObj_apply (net : MetabolicNetwork M R KO) (v : R → ℝ) :
    optKnockObj net v = v net.productIdx := rfl

end Objective

section OptKnockBilevel
variable {M R KO : Type*} [Fintype R] [Fintype KO]
/-- Feasibility of `(y, v)` in `OptKnock`: binary knockout vector `y`, deletion budget
`knockoutCount y ≤ sp.maxKnockouts`, and lower-level FBA primal optimality. -/
def IsOptKnockFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) : Prop :=
  Optimization.IsBinaryVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧
    IsFBAPrimalOptimal net sp y v
lemma isOptKnockFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) : IsOptKnockFeasible net sp y v = (Optimization.IsBinaryVec y ∧
      knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧ IsFBAPrimalOptimal net sp y v) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {y y' : KO → ℝ} {v v' : R → ℝ}
@[simp, grind =] lemma isOptKnockFeasible_iff : IsOptKnockFeasible net sp y v ↔
    Optimization.IsBinaryVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧
      IsFBAPrimalOptimal net sp y v := .rfl

/-- An `OptKnock`-feasible pair has a binary knockout vector. -/
theorem IsOptKnockFeasible.isBinaryVec (h : IsOptKnockFeasible net sp y v) :
    Optimization.IsBinaryVec y := h.1
/-- An `OptKnock`-feasible pair satisfies the knockout-count budget. -/
theorem IsOptKnockFeasible.knockoutCount_le (h : IsOptKnockFeasible net sp y v) :
    knockoutCount y ≤ (sp.maxKnockouts : ℝ) := h.2.1
/-- An `OptKnock`-feasible pair attains lower-level FBA primal optimality. -/
theorem IsOptKnockFeasible.isFBAPrimalOptimal (h : IsOptKnockFeasible net sp y v) :
    IsFBAPrimalOptimal net sp y v := h.2.2

/-- Every `SimulKnock`-feasible assignment restricts to an `OptKnock`-feasible pair. -/
theorem IsSimulKnockFeasible.isOptKnockFeasible {vars : SimulKnockVars R KO}
    (h : IsSimulKnockFeasible net sp vars) : IsOptKnockFeasible net sp vars.knockouts vars.flux :=
  ⟨h.isBinaryVec, h.knockoutCount_le, h.isFBAPrimalOptimal⟩

/-- Any `OptKnock`-feasible `(y, v)` with Monod-domain growth `0 < v_bio < vBioOpt`, nonnegative
fluxes and kinetic/molar parameters, and any `0 ≤ cBio` extends to a `SimulKnock`-feasible
assignment. -/
theorem exists_isSimulKnockFeasible_of_isOptKnockFeasible (h : IsOptKnockFeasible net sp y v)
    (hks : 0 ≤ sp.monodConstant) (hmS : 0 ≤ sp.molarMassSubstrate)
    (hmP : 0 ≤ sp.molarMassProduct) (hbio : 0 < v net.bioIdx) (hvMax : v net.bioIdx < sp.vBioOpt)
    (hvS : 0 ≤ v net.substrateIdx) (hvP : 0 ≤ v net.productIdx) {cBio : ℝ} (hcBio : 0 ≤ cBio) :
    ∃ vars : SimulKnockVars R KO, vars.knockouts = y ∧ vars.flux = v ∧ vars.cBio = cBio ∧
      IsSimulKnockFeasible net sp vars := by
  let vBio := v net.bioIdx
  let cSFeed := monodSubstrateConc sp.monodConstant sp.vBioOpt vBio +
    v net.substrateIdx * sp.molarMassSubstrate * cBio / vBio
  let cP := v net.productIdx * sp.molarMassProduct * cBio / vBio
  have hbalS : -v net.substrateIdx * sp.molarMassSubstrate * cBio +
      vBio * (cSFeed - monodSubstrateConc sp.monodConstant sp.vBioOpt vBio) = 0 := by
    dsimp only [cSFeed]
    linarith [mul_div_cancel₀ (v net.substrateIdx * sp.molarMassSubstrate * cBio) hbio.ne']
  have hbalP : v net.productIdx * sp.molarMassProduct * cBio - cP * vBio = 0 := by
    dsimp only [cP]
    linarith [div_mul_cancel₀ (v net.productIdx * sp.molarMassProduct * cBio) hbio.ne']
  exact ⟨⟨y, cSFeed, cP, cBio, v⟩, rfl, rfl, rfl, h.isBinaryVec, h.knockoutCount_le,
    add_nonneg (monodSubstrateConc_nonneg hks hbio.le hvMax)
      (div_nonneg (mul_nonneg (mul_nonneg hvS hmS) hcBio) hbio.le),
    div_nonneg (mul_nonneg (mul_nonneg hvP hmP) hcBio) hbio.le, hcBio,
    hbio.le, hvMax, hbalS, hbalP, h.isFBAPrimalOptimal⟩

/-- An `OptKnock`-feasible pair under `sp.maxKnockouts = 0` keeps every reaction active. -/
theorem isOptKnockFeasible_zero_knockouts_eq_one
    (hmax : sp.maxKnockouts = 0) (h : IsOptKnockFeasible net sp y v) : y = fun _ ↦ 1 := by
  funext i; have hc := h.knockoutCount_le; rw [hmax, Nat.cast_zero] at hc
  exact eq_one_of_isBinaryVec_of_knockoutCount_le_zero h.isBinaryVec hc i

/-- Relaxing `sp.maxKnockouts` preserves `OptKnock` feasibility. -/
theorem isOptKnockFeasible_mono_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h : IsOptKnockFeasible net { sp with maxKnockouts := κ₁ } y v) :
    IsOptKnockFeasible net { sp with maxKnockouts := κ₂ } y v :=
  ⟨h.isBinaryVec, h.knockoutCount_le.trans (Nat.cast_le.mpr hκ), h.isFBAPrimalOptimal⟩

/-- Optimality in `OptKnock`: `(y, v)` is feasible and maximizes `optKnockObj net v`. -/
def IsOptKnockOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) : Prop :=
  IsOptKnockFeasible net sp y v ∧ ∀ (y' : KO → ℝ) (v' : R → ℝ),
    IsOptKnockFeasible net sp y' v' → optKnockObj net v' ≤ optKnockObj net v
lemma isOptKnockOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) : IsOptKnockOptimal net sp y v = (IsOptKnockFeasible net sp y v ∧
      ∀ (y' : KO → ℝ) (v' : R → ℝ),
        IsOptKnockFeasible net sp y' v' → optKnockObj net v' ≤ optKnockObj net v) := rfl
@[simp, grind =] lemma isOptKnockOptimal_iff : IsOptKnockOptimal net sp y v ↔
    IsOptKnockFeasible net sp y v ∧ ∀ (y' : KO → ℝ) (v' : R → ℝ),
      IsOptKnockFeasible net sp y' v' → optKnockObj net v' ≤ optKnockObj net v := .rfl

/-- An optimal `OptKnock` pair is `OptKnock`-feasible. -/
theorem IsOptKnockOptimal.isOptKnockFeasible (h : IsOptKnockOptimal net sp y v) :
    IsOptKnockFeasible net sp y v := h.1
/-- An optimal `OptKnock` pair attains at least the product flux of any feasible pair. -/
theorem IsOptKnockOptimal.le_optKnockObj (h : IsOptKnockOptimal net sp y v)
    (h' : IsOptKnockFeasible net sp y' v') : optKnockObj net v' ≤ optKnockObj net v := h.2 y' v' h'

/-- Optimal `OptKnock` product flux is monotone nondecreasing in `maxKnockouts`. -/
theorem optKnockObj_mono_maxKnockouts {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (h₁ : IsOptKnockOptimal net { sp with maxKnockouts := κ₁ } y v)
    (h₂ : IsOptKnockOptimal net { sp with maxKnockouts := κ₂ } y' v') :
    optKnockObj net v ≤ optKnockObj net v' :=
  h₂.le_optKnockObj (isOptKnockFeasible_mono_maxKnockouts hκ h₁.isOptKnockFeasible)
end OptKnockBilevel

section OptKnockSingleLevel
variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
/-- Single-level strong-duality feasibility for `OptKnock`. -/
def IsOptKnockSingleLevelFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) (d : FBADuals M R) : Prop :=
  Optimization.IsBinaryVec y ∧ knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧
    IsFBASingleLevelOptimal net sp y v d
lemma isOptKnockSingleLevelFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) (d : FBADuals M R) :
    IsOptKnockSingleLevelFeasible net sp y v d = (Optimization.IsBinaryVec y ∧
      knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧ IsFBASingleLevelOptimal net sp y v d) := rfl
variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {y y' : KO → ℝ} {v v' : R → ℝ}
  {d d' : FBADuals M R}
@[simp, grind =] lemma isOptKnockSingleLevelFeasible_iff :
    IsOptKnockSingleLevelFeasible net sp y v d ↔ Optimization.IsBinaryVec y ∧
      knockoutCount y ≤ (sp.maxKnockouts : ℝ) ∧ IsFBASingleLevelOptimal net sp y v d := .rfl

/-- A single-level `OptKnock`-feasible triple has a binary knockout vector. -/
theorem IsOptKnockSingleLevelFeasible.isBinaryVec
    (h : IsOptKnockSingleLevelFeasible net sp y v d) : Optimization.IsBinaryVec y := h.1
/-- A single-level `OptKnock`-feasible triple satisfies the knockout-count budget. -/
theorem IsOptKnockSingleLevelFeasible.knockoutCount_le
    (h : IsOptKnockSingleLevelFeasible net sp y v d) :
    knockoutCount y ≤ (sp.maxKnockouts : ℝ) := h.2.1
/-- A single-level `OptKnock`-feasible triple satisfies `IsFBASingleLevelOptimal`. -/
theorem IsOptKnockSingleLevelFeasible.isFBASingleLevelOptimal
    (h : IsOptKnockSingleLevelFeasible net sp y v d) : IsFBASingleLevelOptimal net sp y v d := h.2.2
/-- Any single-level `OptKnock`-feasible triple yields bilevel `OptKnock` feasibility. -/
theorem IsOptKnockSingleLevelFeasible.isOptKnockFeasible
    (h : IsOptKnockSingleLevelFeasible net sp y v d) : IsOptKnockFeasible net sp y v :=
  ⟨h.isBinaryVec, h.knockoutCount_le, h.isFBASingleLevelOptimal.isFBAPrimalOptimal⟩

/-- **Bilevel-to-single-level feasibility equivalence for `OptKnock`**. -/
theorem isOptKnockFeasible_iff_exists_singleLevel :
    IsOptKnockFeasible net sp y v ↔
      ∃ d : FBADuals M R, IsOptKnockSingleLevelFeasible net sp y v d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isOptKnockFeasible⟩
  obtain ⟨d, hd⟩ := isFBAPrimalOptimal_iff_exists_isFBASingleLevelOptimal.mp h.isFBAPrimalOptimal
  exact ⟨d, h.isBinaryVec, h.knockoutCount_le, hd⟩

/-- Single-level strong-duality optimality for `OptKnock`. -/
def IsOptKnockSingleLevelOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) (d : FBADuals M R) : Prop :=
  IsOptKnockSingleLevelFeasible net sp y v d ∧ ∀ (y' : KO → ℝ) (v' : R → ℝ)
    (d' : FBADuals M R), IsOptKnockSingleLevelFeasible net sp y' v' d' →
      optKnockObj net v' ≤ optKnockObj net v

lemma isOptKnockSingleLevelOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) (d : FBADuals M R) :
    IsOptKnockSingleLevelOptimal net sp y v d =
      (IsOptKnockSingleLevelFeasible net sp y v d ∧ ∀ (y' : KO → ℝ) (v' : R → ℝ)
        (d' : FBADuals M R), IsOptKnockSingleLevelFeasible net sp y' v' d' →
          optKnockObj net v' ≤ optKnockObj net v) := rfl
@[simp, grind =] lemma isOptKnockSingleLevelOptimal_iff :
    IsOptKnockSingleLevelOptimal net sp y v d ↔
      IsOptKnockSingleLevelFeasible net sp y v d ∧ ∀ (y' : KO → ℝ) (v' : R → ℝ)
        (d' : FBADuals M R), IsOptKnockSingleLevelFeasible net sp y' v' d' →
          optKnockObj net v' ≤ optKnockObj net v := .rfl

/-- A single-level `OptKnock`-optimal triple is single-level feasible. -/
theorem IsOptKnockSingleLevelOptimal.isOptKnockSingleLevelFeasible
    (h : IsOptKnockSingleLevelOptimal net sp y v d) :
    IsOptKnockSingleLevelFeasible net sp y v d := h.1
/-- A single-level `OptKnock`-optimal triple attains at least the product flux of any
single-level feasible triple. -/
theorem IsOptKnockSingleLevelOptimal.le_optKnockObj
    (h : IsOptKnockSingleLevelOptimal net sp y v d)
    (h' : IsOptKnockSingleLevelFeasible net sp y' v' d') :
    optKnockObj net v' ≤ optKnockObj net v := h.2 y' v' d' h'
/-- Any single-level `OptKnock`-optimal triple `(y, v, d)` certifies bilevel `OptKnock`
optimality. -/
theorem IsOptKnockSingleLevelOptimal.isOptKnockOptimal
    (h : IsOptKnockSingleLevelOptimal net sp y v d) : IsOptKnockOptimal net sp y v := by
  refine ⟨h.isOptKnockSingleLevelFeasible.isOptKnockFeasible, fun y' v' h' ↦ ?_⟩
  obtain ⟨d', hd'⟩ := isOptKnockFeasible_iff_exists_singleLevel.mp h'
  exact h.le_optKnockObj hd'

/-- **Bilevel-to-single-level optimality equivalence for `OptKnock`**. -/
theorem isOptKnockOptimal_iff_exists_singleLevel :
    IsOptKnockOptimal net sp y v ↔
      ∃ d : FBADuals M R, IsOptKnockSingleLevelOptimal net sp y v d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isOptKnockOptimal⟩
  obtain ⟨d, hd⟩ := isOptKnockFeasible_iff_exists_singleLevel.mp h.isOptKnockFeasible
  exact ⟨d, hd, fun y' v' _ h' ↦ h.le_optKnockObj h'.isOptKnockFeasible⟩

end OptKnockSingleLevel
end OptKnock

/-! ### Carbon molar yield -/

section CarbonMolarYield
variable {M R KO : Type*}

/-- Carbon molar yield `(C_P * v_P) / (C_S * v_S)` measuring the fraction of substrate carbon atoms
converted into the target product. -/
noncomputable def carbonMolarYield (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (v : R → ℝ) : ℝ :=
  (sp.carbonProduct * v net.productIdx) / (sp.carbonSubstrate * v net.substrateIdx)
lemma carbonMolarYield_def (net : MetabolicNetwork M R KO) (sp : StrainParams) (v : R → ℝ) :
    carbonMolarYield net sp v =
      (sp.carbonProduct * v net.productIdx) / (sp.carbonSubstrate * v net.substrateIdx) := rfl
@[simp, grind =] lemma carbonMolarYield_apply (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (v : R → ℝ) : carbonMolarYield net sp v =
      (sp.carbonProduct * v net.productIdx) / (sp.carbonSubstrate * v net.substrateIdx) := rfl

/-- Under nonnegative product carbon count and product flux and strictly positive substrate carbon
uptake, the carbon molar yield is nonnegative. -/
theorem carbonMolarYield_nonneg {net : MetabolicNetwork M R KO} {sp : StrainParams} {v : R → ℝ}
    (hcp : 0 ≤ sp.carbonProduct) (hp : 0 ≤ v net.productIdx)
    (hcs : 0 < sp.carbonSubstrate) (hs : 0 < v net.substrateIdx) :
    0 ≤ carbonMolarYield net sp v := by
  rw [carbonMolarYield_apply]; exact div_nonneg (mul_nonneg hcp hp) (mul_pos hcs hs).le

/-- When total product carbon flux does not exceed total substrate carbon uptake (with positive
substrate carbon uptake), the carbon molar yield is at most `1`. -/
theorem carbonMolarYield_le_one {net : MetabolicNetwork M R KO} {sp : StrainParams} {v : R → ℝ}
    (hcs : 0 < sp.carbonSubstrate) (hs : 0 < v net.substrateIdx)
    (hle : sp.carbonProduct * v net.productIdx ≤ sp.carbonSubstrate * v net.substrateIdx) :
    carbonMolarYield net sp v ≤ 1 := by
  rw [carbonMolarYield_apply]; exact (div_le_one (mul_pos hcs hs)).mpr hle

/-- Monotonicity of carbon molar yield: increasing product secretion flux and decreasing positive
substrate uptake flux increases `carbonMolarYield`. -/
theorem carbonMolarYield_le_of_le {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {v₁ v₂ : R → ℝ} (hcp : 0 ≤ sp.carbonProduct) (hv1p : 0 ≤ v₁ net.productIdx)
    (hvp : v₁ net.productIdx ≤ v₂ net.productIdx) (hcs : 0 < sp.carbonSubstrate)
    (hv2s : 0 < v₂ net.substrateIdx) (hvs : v₂ net.substrateIdx ≤ v₁ net.substrateIdx) :
    carbonMolarYield net sp v₁ ≤ carbonMolarYield net sp v₂ := by
  rw [carbonMolarYield_apply, carbonMolarYield_apply]
  calc (sp.carbonProduct * v₁ net.productIdx) / (sp.carbonSubstrate * v₁ net.substrateIdx)
      ≤ (sp.carbonProduct * v₁ net.productIdx) / (sp.carbonSubstrate * v₂ net.substrateIdx) :=
        div_le_div_of_nonneg_left (mul_nonneg hcp hv1p) (mul_pos hcs hv2s)
          (mul_le_mul_of_nonneg_left hvs hcs.le)
    _ ≤ (sp.carbonProduct * v₂ net.productIdx) / (sp.carbonSubstrate * v₂ net.substrateIdx) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvp hcp) (mul_pos hcs hv2s).le

/-- Specialization of carbon molar yield to glucose (`carbonSubstrate = 6`) as substrate and
formate (`carbonProduct = 1`) as target product. -/
theorem carbonMolarYield_eq_of_glucose_formate {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {v : R → ℝ} (hcs : sp.carbonSubstrate = 6) (hcp : sp.carbonProduct = 1) :
    carbonMolarYield net sp v = v net.productIdx / (6 * v net.substrateIdx) := by
  rw [carbonMolarYield_apply, hcs, hcp, one_mul]

/-- Equivalence between cellular-flux carbon molar yield and macroscopic CSTR molar concentration
yield `(C_P * (c_P / M_P)) / (C_S * ((c_{S,Feed} - c_S) / M_S))` under the steady-state CSTR
substrate and product mass balances Eqs. (3)–(4). -/
theorem carbonMolarYield_eq_macroscopic {net : MetabolicNetwork M R KO} {sp : StrainParams}
    {v : R → ℝ} {cBio cP cSFeed cS : ℝ}
    (hbio : v net.bioIdx ≠ 0) (hcBio : cBio ≠ 0)
    (hmS : sp.molarMassSubstrate ≠ 0) (hmP : sp.molarMassProduct ≠ 0)
    (hbalS : -v net.substrateIdx * sp.molarMassSubstrate * cBio + v net.bioIdx * (cSFeed - cS) = 0)
    (hbalP : v net.productIdx * sp.molarMassProduct * cBio - cP * v net.bioIdx = 0) :
    carbonMolarYield net sp v =
      (sp.carbonProduct * (cP / sp.molarMassProduct)) /
        (sp.carbonSubstrate * ((cSFeed - cS) / sp.molarMassSubstrate)) := by
  have hcP : cP / sp.molarMassProduct = v net.productIdx * (cBio / v net.bioIdx) := by
    rw [← mul_div_assoc, div_eq_div_iff hmP hbio]; linarith
  have hcS : (cSFeed - cS) / sp.molarMassSubstrate =
    v net.substrateIdx * (cBio / v net.bioIdx) := by
    rw [← mul_div_assoc, div_eq_div_iff hmS hbio]; linarith
  rw [carbonMolarYield_apply, hcP, hcS, ← mul_assoc, ← mul_assoc,
    mul_div_mul_right _ _ (div_ne_zero hcBio hbio)]

end CarbonMolarYield

end Papers.arxiv_2507_10128
