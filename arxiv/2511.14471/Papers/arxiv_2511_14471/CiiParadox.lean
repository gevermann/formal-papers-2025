module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supply-Based vs. Demand-Based CII and the Single-Ship CII Paradox (`arxiv-2511.14471`)

Formalization under standard Lean axioms of the Carbon Intensity Indicator (CII) comparison,
denominator inequality chain, CII threshold regimes (Figure 1), single-ship Supply-based CII
paradox, boundary counterexamples, universal refutations of literal Proposition 1, and sharp
repaired compliance characterization from Hanyu Cheng, Liangqi Cheng, and Xiwen Bai, *Dynamic
Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market*
(`arXiv:2511.14471v1`, `Arxiv_Draft.tex`). Low-carbon technology
mitigation and CII standard sensitivity (Appendix B.2) are formalized in
`Papers.arxiv_2511_14471.LowCarbonMitigation`.

## Main declarations

- **Supply-based and Demand-based CII**: `Papers.arxiv_2511_14471.supplyCii`,
  `Papers.arxiv_2511_14471.demandDenominator`, `Papers.arxiv_2511_14471.demandCii`,
  `Papers.arxiv_2511_14471.demandDenominator_le_maxLoad_mul_sum_laden`,
  `Papers.arxiv_2511_14471.maxLoad_mul_sum_laden_le_capacity_mul_sum_laden`,
  `Papers.arxiv_2511_14471.capacity_mul_sum_laden_le_supplyDenominator`,
  `Papers.arxiv_2511_14471.cii_denominator_chain`,
  `Papers.arxiv_2511_14471.supplyCii_le_demandCii`,
  `Papers.arxiv_2511_14471.supplyCii_le_of_demandCii_le`,
  `Papers.arxiv_2511_14471.supplyCii_lt_demandCii_of_ballast_pos`,
  `Papers.arxiv_2511_14471.demandCii_lt_after_ballast`,
  `Papers.arxiv_2511_14471.supplyCii_after_ballast_lt_iff`,
  `Papers.arxiv_2511_14471.cii_standards_three_regimes`.
- **Single-ship annual emission and distance specification**:
  `Papers.arxiv_2511_14471.VesselEmissionSpec`, `Papers.arxiv_2511_14471.AnnualShipBaseline`,
  `Papers.arxiv_2511_14471.baselineEmission`, `Papers.arxiv_2511_14471.baselineDist`,
  `Papers.arxiv_2511_14471.baselineSupplyCii`, `Papers.arxiv_2511_14471.substitutedEmission`,
  `Papers.arxiv_2511_14471.substitutedDist`, `Papers.arxiv_2511_14471.remainingPortTime`,
  `Papers.arxiv_2511_14471.substitutedSupplyCii`,
  `Papers.arxiv_2511_14471.VesselEmissionSpec.HasOrderedRates`,
  `Papers.arxiv_2511_14471.VesselEmissionSpec.HasBallastAbovePortIntensity`,
  `Papers.arxiv_2511_14471.VesselEmissionSpec.IsFeasibleTarget`,
  `Papers.arxiv_2511_14471.table6BulkCarrierSpec`,
  `Papers.arxiv_2511_14471.table6BulkCarrierBaseline`.
- **Boundary counterexamples, literal refutations, and repaired CII paradox**:
  `Papers.arxiv_2511_14471.no_valid_port_substitution_of_insufficient_portTime`,
  `Papers.arxiv_2511_14471.not_proposition1_literal_port_budget`,
  `Papers.arxiv_2511_14471.zero_substitution_compliant_of_strict_initial_slack`,
  `Papers.arxiv_2511_14471.not_proposition1_literal_strict_emission_increase`,
  `Papers.arxiv_2511_14471.no_unbounded_compliance_at_zero_portRate_boundary`,
  `Papers.arxiv_2511_14471.not_proposition1_literal_unbounded_port`,
  `Papers.arxiv_2511_14471.complianceBallastDelta`,
  `Papers.arxiv_2511_14471.complianceBallastDelta_eq_paper_formula`,
  `Papers.arxiv_2511_14471.strict_denom_of_feasibleTarget`,
  `Papers.arxiv_2511_14471.supply_cii_paradox_exact`,
  `Papers.arxiv_2511_14471.supply_cii_paradox_with_port_budget`,
  `Papers.arxiv_2511_14471.table6BulkCarrier_supply_cii_paradox_witness`.

## Source correspondence

Anchored to `Arxiv_Draft.tex` (`arXiv:2511.14471v1`):

- Section 3.3, Equations (1)–(2): `supplyCii`,
  `supplyCii_def`, `supplyCii_apply`, `demandDenominator`, `demandDenominator_def`,
  `demandDenominator_apply`, `demandCii`, `demandCii_def`, `demandCii_apply`,
  `supplyCii_le_demandCii`, `supplyCii_le_of_demandCii_le`,
  `supplyCii_lt_demandCii_of_ballast_pos`, `demandCii_lt_after_ballast`,
  `supplyCii_after_ballast_lt_iff`.
- Section 3.3, Equation (3):
  `demandDenominator_le_maxLoad_mul_sum_laden`, `maxLoad_mul_sum_laden_le_capacity_mul_sum_laden`,
  `capacity_mul_sum_laden_le_supplyDenominator`, `cii_denominator_chain`.
- Section 3.3, Figure 1 (`\label{fig:cii_change}`, `Figure/CII_standards.png`):
  `cii_standards_three_regimes`.
- Section 6.1, Table 7: `table6BulkCarrierSpec`,
  `table6BulkCarrierBaseline`, `table6BulkCarrierSpec_pos_and_assumptions`,
  `table6BulkCarrierBaseline_pos_and_cii`, `table6BulkCarrier_supply_cii_paradox_witness`.
- `\label{appendix:supply_cii}`, `\label{appendix:supply_cii_theory}` (Appendix B.1,
  Proposition 1): `VesselEmissionSpec`, `AnnualShipBaseline`, `baselineEmission`, `baselineDist`,
  `baselineSupplyCii`, `substitutedEmission`, `substitutedDist`, `remainingPortTime`,
  `substitutedSupplyCii`, `substitutedEmission_sub_baselineEmission`,
  `VesselEmissionSpec.HasOrderedRates`, `VesselEmissionSpec.HasBallastAbovePortIntensity`,
  `VesselEmissionSpec.IsFeasibleTarget`, `no_valid_port_substitution_of_insufficient_portTime`,
  `not_proposition1_literal_port_budget`,
  `zero_substitution_compliant_of_strict_initial_slack`,
  `not_proposition1_literal_strict_emission_increase`,
  `no_unbounded_compliance_at_zero_portRate_boundary`,
  `not_proposition1_literal_unbounded_port`, `complianceBallastDelta`,
  `complianceBallastDelta_eq_paper_formula`, `strict_denom_of_feasibleTarget`,
  `complianceBallastDelta_pos_of_lt`, `substitutedSupplyCii_complianceBallastDelta`,
  `complianceBallastDelta_le_of_substitutedSupplyCii_le`, `supply_cii_paradox_exact`,
  `supply_cii_paradox_with_port_budget`.

## Formalization notes

In `arXiv:2511.14471v1`, Appendix B.1 (`\label{appendix:supply_cii_theory}`, lines 1049–1081)
states that under Assumptions (A1)–(A4), any ship initially compliant with $\mathrm{CII}_0$ can
achieve compliance with $(1 - p)\mathrm{CII}_0$ for $p \in (0, 1)$ by substituting port time for
additional ballast sailing, and that this substitution increases annual emissions. Three boundary
regimes under the stated assumptions fail (`not_proposition1_literal_port_budget`,
`not_proposition1_literal_strict_emission_increase`, `not_proposition1_literal_unbounded_port`):

1. **Finite annual port-time budget** (`no_valid_port_substitution_of_insufficient_portTime`,
   `not_proposition1_literal_port_budget`): substituting $\Delta / e$ hours of port stay requires
   $\Delta / e \le T_{\text{port},0}$. When available port stay is smaller than the required
   threshold time, no physically valid port-time substitution reaches $(1 - p)\mathrm{CII}_0$.
2. **Strict initial compliance slack** (`zero_substitution_compliant_of_strict_initial_slack`,
   `not_proposition1_literal_strict_emission_increase`): the statement assumes
   $\mathrm{CII}_{\text{initial}} \le \mathrm{CII}_0$ whereas the proof sets
   $\mathrm{CII}_0 = M_0 / (C \cdot D_0)$. When $\mathrm{CII}_{\text{initial}} \le
   (1 - p)\mathrm{CII}_0$, $\Delta = 0$ is already compliant with zero emission increase.
3. **Boundary equality $\epsilon_{\text{port}} = 0$ and $C \cdot \mathrm{CII}_{\text{target}} =
   \epsilon_{\text{ballast}}$** (`no_unbounded_compliance_at_zero_portRate_boundary`,
   `not_proposition1_literal_unbounded_port`): (A1) allows $\epsilon_{\text{port}} = 0$ and (A4)
   allows $C \cdot \mathrm{CII}_{\text{target}} = \epsilon_{\text{ballast}}$, at which the
   denominator of the threshold formula vanishes and $\mathrm{CII}(\Delta) > (1 - p)\mathrm{CII}_0$
   for every $\Delta \ge 0$ (additionally, line 1074 drops the factor $C$ when writing
   $(1 - p) M_0 / D_0^T \ge \epsilon_{\text{ballast}}$).

Making binding initial compliance $\mathrm{CII}_0 = M_0 / (C \cdot D_0)$, strict denominator
positivity ($\epsilon_{\text{port}} > 0 \lor \epsilon_{\text{ballast}} < C (1 - p)\mathrm{CII}_0$),
and port-budget sufficiency ($\Delta / e \le T_{\text{port},0}$) explicit yields the sharp theorems
`supply_cii_paradox_exact` and `supply_cii_paradox_with_port_budget`.
-/

public section

namespace Papers.arxiv_2511_14471

/-! ### 1. Supply-based and Demand-based Carbon Intensity Indicators -/

section CiiComparison

/-- Supply-based Carbon Intensity Indicator $M / (C \cdot D^T)$ (Section 3.3, Equation (1)) for
annual carbon emissions $M$, vessel deadweight capacity $C$, and total annual
sailing distance $D^T$. -/
noncomputable def supplyCii (M C dTotal : ℝ) : ℝ :=
  M / (C * dTotal)

theorem supplyCii_def (M C dTotal : ℝ) :
    supplyCii M C dTotal = M / (C * dTotal) := by rfl

@[simp, grind =]
theorem supplyCii_apply (M C dTotal : ℝ) :
    supplyCii M C dTotal = M / (C * dTotal) := by rfl

/-- Transport-work denominator $\sum_{i \in I} Q_i \cdot D^L_i$ of the Demand-based CII across a
finite index set $I$ of laden voyages with cargo loads $Q$ and laden distances $d_{\mathrm{laden}}$.
-/
noncomputable def demandDenominator {ι : Type*} (I : Finset ι) (Q dLaden : ι → ℝ) : ℝ :=
  ∑ i ∈ I, Q i * dLaden i

theorem demandDenominator_def {ι : Type*} (I : Finset ι) (Q dLaden : ι → ℝ) :
    demandDenominator I Q dLaden = ∑ i ∈ I, Q i * dLaden i := by rfl

@[simp, grind =]
theorem demandDenominator_apply {ι : Type*} (I : Finset ι) (Q dLaden : ι → ℝ) :
    demandDenominator I Q dLaden = ∑ i ∈ I, Q i * dLaden i := by rfl

/-- Demand-based Carbon Intensity Indicator $M / \sum_{i \in I} Q_i \cdot D^L_i$ (Section 3.3,
Equation (2)) for annual carbon emissions $M$ and laden voyages indexed by $I$. -/
noncomputable def demandCii {ι : Type*} (I : Finset ι) (M : ℝ) (Q dLaden : ι → ℝ) : ℝ :=
  M / demandDenominator I Q dLaden

theorem demandCii_def {ι : Type*} (I : Finset ι) (M : ℝ) (Q dLaden : ι → ℝ) :
    demandCii I M Q dLaden = M / demandDenominator I Q dLaden := by rfl

@[simp, grind =]
theorem demandCii_apply {ι : Type*} (I : Finset ι) (M : ℝ) (Q dLaden : ι → ℝ) :
    demandCii I M Q dLaden = M / demandDenominator I Q dLaden := by rfl

/-- First step of the CII denominator inequality chain: when every laden voyage has nonnegative
distance, total cargo-ton-miles is bounded above by the maximum voyage load times total laden
distance. -/
theorem demandDenominator_le_maxLoad_mul_sum_laden {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {Q dLaden : ι → ℝ} (hd : ∀ i ∈ I, 0 ≤ dLaden i) :
    demandDenominator I Q dLaden ≤ I.sup' hI Q * ∑ i ∈ I, dLaden i := by
  rw [demandDenominator_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' Q hi) (hd i hi)

/-- Second step of the CII denominator inequality chain: when no voyage load exceeds vessel
capacity $C$ and laden distances are nonnegative, maximum load times total laden distance is at
most $C$ times total laden distance. -/
theorem maxLoad_mul_sum_laden_le_capacity_mul_sum_laden {ι : Type*} {I : Finset ι}
    (hI : I.Nonempty) {Q dLaden : ι → ℝ} {C : ℝ} (hQ : ∀ i ∈ I, Q i ≤ C)
    (hd : ∀ i ∈ I, 0 ≤ dLaden i) :
    I.sup' hI Q * ∑ i ∈ I, dLaden i ≤ C * ∑ i ∈ I, dLaden i :=
  mul_le_mul_of_nonneg_right (Finset.sup'_le hI Q hQ) (Finset.sum_nonneg hd)

/-- Third step of the CII denominator inequality chain: for nonnegative capacity $C$, when total
laden distance does not exceed total annual distance $d_{\mathrm{total}}$, capacity times laden
distance is at most $C \cdot d_{\mathrm{total}}$. -/
theorem capacity_mul_sum_laden_le_supplyDenominator {ι : Type*} {I : Finset ι} {dLaden : ι → ℝ}
    {C dTotal : ℝ} (hC : 0 ≤ C) (hdTotal : ∑ i ∈ I, dLaden i ≤ dTotal) :
    C * ∑ i ∈ I, dLaden i ≤ C * dTotal :=
  mul_le_mul_of_nonneg_left hdTotal hC

/-- Combined three-step inequality chain (Section 3.3, Equation (3))
bounding the Demand-based CII denominator by the Supply-based CII denominator
$C \cdot d_{\mathrm{total}}$. -/
theorem cii_denominator_chain {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {Q dLaden : ι → ℝ}
    {C dTotal : ℝ} (hC : 0 ≤ C) (hQ : ∀ i ∈ I, Q i ≤ C) (hd : ∀ i ∈ I, 0 ≤ dLaden i)
    (hdTotal : ∑ i ∈ I, dLaden i ≤ dTotal) :
    demandDenominator I Q dLaden ≤ I.sup' hI Q * ∑ i ∈ I, dLaden i ∧
      I.sup' hI Q * ∑ i ∈ I, dLaden i ≤ C * ∑ i ∈ I, dLaden i ∧
      C * ∑ i ∈ I, dLaden i ≤ C * dTotal :=
  ⟨demandDenominator_le_maxLoad_mul_sum_laden hI hd,
    maxLoad_mul_sum_laden_le_capacity_mul_sum_laden hI hQ hd,
    capacity_mul_sum_laden_le_supplyDenominator hC hdTotal⟩

private lemma nonempty_and_capacity_pos_of_demandDenominator_pos {ι : Type*} {I : Finset ι}
    {Q dLaden : ι → ℝ} {C : ℝ} (hDem : 0 < demandDenominator I Q dLaden)
    (hd : ∀ i ∈ I, 0 ≤ dLaden i) (hQ : ∀ i ∈ I, Q i ≤ C) :
    I.Nonempty ∧ 0 < C := by
  have hI : I.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    simp only [demandDenominator_apply, Finset.sum_empty, lt_self_iff_false] at hDem
  have hC : 0 < C := by
    by_contra! hC_nonpos
    have hSumNonpos : demandDenominator I Q dLaden ≤ 0 := by
      rw [demandDenominator_def]
      exact Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg ((hQ i hi).trans hC_nonpos) (hd i hi)
    linarith
  exact ⟨hI, hC⟩

/-- Supply-based CII never exceeds Demand-based CII for the same nonnegative annual emissions $M$
whenever total transport work is positive, laden distances are nonnegative, voyage loads are at
most capacity $C$, and total laden distance is at most total distance. -/
theorem supplyCii_le_demandCii {ι : Type*} {I : Finset ι} {M C dTotal : ℝ} {Q dLaden : ι → ℝ}
    (hM : 0 ≤ M) (hDem : 0 < demandDenominator I Q dLaden) (hd : ∀ i ∈ I, 0 ≤ dLaden i)
    (hQ : ∀ i ∈ I, Q i ≤ C) (hdTotal : ∑ i ∈ I, dLaden i ≤ dTotal) :
    supplyCii M C dTotal ≤ demandCii I M Q dLaden := by
  obtain ⟨hI, hC⟩ := nonempty_and_capacity_pos_of_demandDenominator_pos hDem hd hQ
  obtain ⟨h1, h2, h3⟩ := cii_denominator_chain hI hC.le hQ hd hdTotal
  exact div_le_div_of_nonneg_left hM hDem ((h1.trans h2).trans h3)

/-- Compliance under Demand-based CII at threshold $\tau$ implies compliance under Supply-based CII
at the same numerical threshold $\tau$. -/
theorem supplyCii_le_of_demandCii_le {ι : Type*} {I : Finset ι} {M C dTotal τ : ℝ}
    {Q dLaden : ι → ℝ} (hM : 0 ≤ M) (hDem : 0 < demandDenominator I Q dLaden)
    (hd : ∀ i ∈ I, 0 ≤ dLaden i) (hQ : ∀ i ∈ I, Q i ≤ C)
    (hdTotal : ∑ i ∈ I, dLaden i ≤ dTotal) (hτ : demandCii I M Q dLaden ≤ τ) :
    supplyCii M C dTotal ≤ τ :=
  (supplyCii_le_demandCii hM hDem hd hQ hdTotal).trans hτ

/-- Strict CII gap under positive ballast distance: when annual emissions $M$ and transport work
are strictly positive and total annual distance strictly exceeds total laden distance, Supply-based
CII is strictly smaller than Demand-based CII. -/
theorem supplyCii_lt_demandCii_of_ballast_pos {ι : Type*} {I : Finset ι} {M C dTotal : ℝ}
    {Q dLaden : ι → ℝ} (hM : 0 < M) (hDem : 0 < demandDenominator I Q dLaden)
    (hd : ∀ i ∈ I, 0 ≤ dLaden i) (hQ : ∀ i ∈ I, Q i ≤ C)
    (hdBallast : ∑ i ∈ I, dLaden i < dTotal) :
    supplyCii M C dTotal < demandCii I M Q dLaden := by
  obtain ⟨hI, hC⟩ := nonempty_and_capacity_pos_of_demandDenominator_pos hDem hd hQ
  have h12 : demandDenominator I Q dLaden ≤ C * ∑ i ∈ I, dLaden i :=
    (demandDenominator_le_maxLoad_mul_sum_laden hI hd).trans
      (maxLoad_mul_sum_laden_le_capacity_mul_sum_laden hI hQ hd)
  have hStrict : C * ∑ i ∈ I, dLaden i < C * dTotal := mul_lt_mul_of_pos_left hdBallast hC
  exact div_lt_div_of_pos_left hM hDem (h12.trans_lt hStrict)

/-- Adding a ballast leg of distance $\Delta > 0$ at emission rate $\varepsilon_{\mathrm{ballast}}
> 0$ leaves the Demand-based CII denominator unchanged and strictly worsens (increases) the
Demand-based CII. -/
theorem demandCii_lt_after_ballast {ι : Type*} {I : Finset ι} {M εBallast Δ : ℝ}
    {Q dLaden : ι → ℝ} (hε : 0 < εBallast) (hΔ : 0 < Δ)
    (hDem : 0 < demandDenominator I Q dLaden) :
    demandCii I M Q dLaden < demandCii I (M + εBallast * Δ) Q dLaden := by
  rw [demandCii_def, demandCii_def]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right M (mul_pos hε hΔ)) hDem

/-- Adding a ballast leg of distance $\Delta > 0$ strictly lowers (dilutes) the Supply-based CII if
and only if the ballast emission rate per nautical mile lies strictly below capacity times the
initial Supply-based CII. -/
theorem supplyCii_after_ballast_lt_iff {M C dTotal εBallast Δ : ℝ} (hC : 0 < C)
    (hdTotal : 0 < dTotal) (hΔ : 0 < Δ) :
    supplyCii (M + εBallast * Δ) C (dTotal + Δ) < supplyCii M C dTotal ↔
      εBallast < C * supplyCii M C dTotal := by
  have hCD : 0 < C * dTotal := mul_pos hC hdTotal
  have hCDΔ : 0 < C * (dTotal + Δ) := mul_pos hC (add_pos hdTotal hΔ)
  rw [supplyCii_def, supplyCii_def, div_lt_div_iff₀ hCDΔ hCD]
  have hCancel : C * (M / (C * dTotal)) = M / dTotal := by
    field_simp [hC.ne', hdTotal.ne']
  rw [hCancel, lt_div_iff₀ hdTotal]
  constructor <;> intro h
  · nlinarith [mul_pos hC hΔ]
  · nlinarith [mul_pos hC hΔ]

/-- Three threshold regimes of Figure 1 (`\label{fig:cii_change}`, `Figure/CII_standards.png`) as
the CII standard $\tau$ tightens relative to the Demand-based CII violation threshold
$\mathrm{demandCii}$ and the asymptotic Supply-based CII violation threshold
$\varepsilon_{\mathrm{ballast}} / C$:
(a) when $\mathrm{demandCii} \le \tau$, both Demand-based and Supply-based CII hold at $\Delta = 0$;
(b) when $\varepsilon_{\mathrm{ballast}} / C < \tau < \mathrm{demandCii}$, every $\Delta \ge 0$
violates Demand-based CII, whereas some ballast addition $\Delta > 0$ achieves Supply-based CII
$\le \tau$;
(c) when $\tau < \varepsilon_{\mathrm{ballast}} / C$, every $\Delta \ge 0$ violates both
Demand-based and Supply-based CII. -/
theorem cii_standards_three_regimes {ι : Type*} {I : Finset ι}
    {M C dTotal εBallast τ : ℝ} {Q dLaden : ι → ℝ}
    (hM : 0 < M) (hDem : 0 < demandDenominator I Q dLaden) (hC : 0 < C)
    (hdTotal : 0 < dTotal) (hd : ∀ i ∈ I, 0 ≤ dLaden i) (hQ : ∀ i ∈ I, Q i ≤ C)
    (hdBallast : ∑ i ∈ I, dLaden i < dTotal) (hε : 0 < εBallast)
    (hDilute : εBallast < C * supplyCii M C dTotal) :
    (demandCii I M Q dLaden ≤ τ →
      demandCii I (M + εBallast * 0) Q dLaden ≤ τ ∧
        supplyCii (M + εBallast * 0) C (dTotal + 0) ≤ τ) ∧
    (εBallast / C < τ ∧ τ < demandCii I M Q dLaden →
      (∀ Δ : ℝ, 0 ≤ Δ → τ < demandCii I (M + εBallast * Δ) Q dLaden) ∧
        ∃ Δ : ℝ, 0 < Δ ∧ supplyCii (M + εBallast * Δ) C (dTotal + Δ) ≤ τ) ∧
    (τ < εBallast / C →
      ∀ Δ : ℝ, 0 ≤ Δ →
        τ < demandCii I (M + εBallast * Δ) Q dLaden ∧
          τ < supplyCii (M + εBallast * Δ) C (dTotal + Δ)) := by
  have hSupLtDem : supplyCii M C dTotal < demandCii I M Q dLaden :=
    supplyCii_lt_demandCii_of_ballast_pos hM hDem hd hQ hdBallast
  have hDemMono : ∀ Δ : ℝ, 0 ≤ Δ →
      demandCii I M Q dLaden ≤ demandCii I (M + εBallast * Δ) Q dLaden := by
    intro Δ hΔ
    rw [demandCii_def, demandCii_def]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hε.le hΔ)) hDem.le
  refine ⟨?_, ?_, ?_⟩
  · intro hτ
    simp only [mul_zero, add_zero]
    exact ⟨hτ, hSupLtDem.le.trans hτ⟩
  · rintro ⟨hLow, hHigh⟩
    refine ⟨fun Δ hΔ ↦ hHigh.trans_le (hDemMono Δ hΔ), ?_⟩
    have hDenPos : 0 < C * τ - εBallast := by
      rw [div_lt_iff₀ hC] at hLow
      linarith
    set Δ := max 1 ((M - C * dTotal * τ) / (C * τ - εBallast))
    have hΔPos : 0 < Δ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨Δ, hΔPos, ?_⟩
    have hNewDenPos : 0 < C * (dTotal + Δ) := mul_pos hC (add_pos hdTotal hΔPos)
    have hFracLe : (M - C * dTotal * τ) / (C * τ - εBallast) ≤ Δ := le_max_right _ _
    have hMulLe : M - C * dTotal * τ ≤ Δ * (C * τ - εBallast) :=
      (div_le_iff₀ hDenPos).mp hFracLe
    have hSub : M - C * dTotal * τ ≤ Δ * C * τ - εBallast * Δ := by
      calc
        M - C * dTotal * τ ≤ Δ * (C * τ - εBallast) := hMulLe
        _ = Δ * C * τ - εBallast * Δ := by ring
    have hRing : τ * (C * (dTotal + Δ)) = C * dTotal * τ + Δ * C * τ := by ring
    rw [supplyCii_def, div_le_iff₀ hNewDenPos]
    linarith
  · intro hτ Δ hΔ
    have hEpsDivLtSup : εBallast / C < supplyCii M C dTotal := by
      rw [div_lt_iff₀ hC]
      linarith
    have hDemGt : τ < demandCii I (M + εBallast * Δ) Q dLaden :=
      (hτ.trans (hEpsDivLtSup.trans hSupLtDem)).trans_le (hDemMono Δ hΔ)
    have hCτ : C * τ < εBallast := by
      rw [lt_div_iff₀ hC] at hτ
      linarith
    have hEpsDist : εBallast * dTotal < M := by
      rw [supplyCii_def] at hDilute
      have hCancel : C * (M / (C * dTotal)) = M / dTotal := by
        field_simp [hC.ne', hdTotal.ne']
      rw [hCancel, lt_div_iff₀ hdTotal] at hDilute
      exact hDilute
    have hNewDenPos : 0 < C * (dTotal + Δ) :=
      mul_pos hC (add_pos_of_pos_of_nonneg hdTotal hΔ)
    have hTerm1 : C * τ * dTotal < εBallast * dTotal := mul_lt_mul_of_pos_right hCτ hdTotal
    have hTerm2 : C * τ * Δ ≤ εBallast * Δ := mul_le_mul_of_nonneg_right hCτ.le hΔ
    have hAlg : τ * (C * (dTotal + Δ)) < M + εBallast * Δ := by
      calc
        τ * (C * (dTotal + Δ)) = C * τ * dTotal + C * τ * Δ := by ring
        _ < εBallast * dTotal + εBallast * Δ := add_lt_add_of_lt_of_le hTerm1 hTerm2
        _ < M + εBallast * Δ := add_lt_add_of_lt_of_le hEpsDist le_rfl
    rw [supplyCii_def, lt_div_iff₀ hNewDenPos]
    exact ⟨hDemGt, hAlg⟩

end CiiComparison

/-! ### 2. Single-ship annual emission specification and bulk-carrier instantiation -/

section SingleShipParadox

/-- Technical and operational emission-rate parameters of a single vessel for annual Supply-based
CII analysis. -/
@[ext]
structure VesselEmissionSpec where
  /-- Deadweight capacity $C$ (tonnes). -/
  capacity : ℝ
  /-- Sailing speed $e$ during ballast substitution (nautical miles per hour). -/
  speed : ℝ
  /-- Carbon emission rate $\varepsilon_{\mathrm{laden}}$ when laden (grams per nautical mile). -/
  ladenRate : ℝ
  /-- Carbon emission rate $\varepsilon_{\mathrm{ballast}}$ in ballast (grams per nautical mile). -/
  ballastRate : ℝ
  /-- Carbon emission rate $\varepsilon_{\mathrm{port}}$ at port (grams per hour). -/
  portRate : ℝ

/-- Pre-tightening annual activity and laden emission baseline of a single vessel. -/
@[ext]
structure AnnualShipBaseline where
  /-- Fixed annual laden distance $D^T_{\mathrm{laden}}$ (nautical miles). -/
  ladenDist : ℝ
  /-- Fixed annual carbon emissions on laden voyages $M_{\mathrm{laden}}$ (grams). -/
  ladenEmission : ℝ
  /-- Baseline annual ballast sailing distance $D^T_{\mathrm{ballast},0}$ (nautical miles). -/
  ballastDist0 : ℝ
  /-- Baseline annual time spent at port $T_{\mathrm{port},0}$ (hours). -/
  portTime0 : ℝ

/-- Baseline annual carbon emissions $M_0 = M_{\mathrm{laden}} + \varepsilon_{\mathrm{ballast}}
D^T_{\mathrm{ballast},0} + \varepsilon_{\mathrm{port}} T_{\mathrm{port},0}$. -/
def baselineEmission (spec : VesselEmissionSpec) (base : AnnualShipBaseline) : ℝ :=
  base.ladenEmission + spec.ballastRate * base.ballastDist0 + spec.portRate * base.portTime0

theorem baselineEmission_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline) :
    baselineEmission spec base =
      base.ladenEmission + spec.ballastRate * base.ballastDist0 +
        spec.portRate * base.portTime0 := by rfl

@[simp, grind =]
theorem baselineEmission_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline) :
    baselineEmission spec base =
      base.ladenEmission + spec.ballastRate * base.ballastDist0 +
        spec.portRate * base.portTime0 := by rfl

/-- Baseline annual sailing distance $D_0 = D^T_{\mathrm{laden}} + D^T_{\mathrm{ballast},0}$ (since
distance traveled while at port is zero). -/
def baselineDist (base : AnnualShipBaseline) : ℝ :=
  base.ladenDist + base.ballastDist0

theorem baselineDist_def (base : AnnualShipBaseline) :
    baselineDist base = base.ladenDist + base.ballastDist0 := by rfl

@[simp, grind =]
theorem baselineDist_apply (base : AnnualShipBaseline) :
    baselineDist base = base.ladenDist + base.ballastDist0 := by rfl

/-- Baseline annual Supply-based CII $M_0 / (C \cdot D_0)$. -/
noncomputable def baselineSupplyCii (spec : VesselEmissionSpec) (base : AnnualShipBaseline) : ℝ :=
  supplyCii (baselineEmission spec base) spec.capacity (baselineDist base)

theorem baselineSupplyCii_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline) :
    baselineSupplyCii spec base =
      supplyCii (baselineEmission spec base) spec.capacity (baselineDist base) := by rfl

@[simp, grind =]
theorem baselineSupplyCii_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline) :
    baselineSupplyCii spec base =
      supplyCii (baselineEmission spec base) spec.capacity (baselineDist base) := by rfl

/-- Annual carbon emissions $M_{\mathrm{new}}(\Delta) = M_0 + \varepsilon_{\mathrm{ballast}} \Delta
- (\varepsilon_{\mathrm{port}} / e) \Delta$ after substituting $\Delta / e$ hours of port stay for
$\Delta$ nautical miles of ballast sailing. -/
noncomputable def substitutedEmission (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (Δ : ℝ) : ℝ :=
  baselineEmission spec base + spec.ballastRate * Δ - (spec.portRate / spec.speed) * Δ

theorem substitutedEmission_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (Δ : ℝ) :
    substitutedEmission spec base Δ =
      baselineEmission spec base + spec.ballastRate * Δ -
        (spec.portRate / spec.speed) * Δ := by rfl

@[simp, grind =]
theorem substitutedEmission_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (Δ : ℝ) :
    substitutedEmission spec base Δ =
      baselineEmission spec base + spec.ballastRate * Δ -
        (spec.portRate / spec.speed) * Δ := by rfl

/-- Annual sailing distance $D^T_{\mathrm{new}}(\Delta) = D_0 + \Delta$ after adding $\Delta$
nautical miles of ballast sailing. -/
def substitutedDist (base : AnnualShipBaseline) (Δ : ℝ) : ℝ :=
  baselineDist base + Δ

theorem substitutedDist_def (base : AnnualShipBaseline) (Δ : ℝ) :
    substitutedDist base Δ = baselineDist base + Δ := by rfl

@[simp, grind =]
theorem substitutedDist_apply (base : AnnualShipBaseline) (Δ : ℝ) :
    substitutedDist base Δ = baselineDist base + Δ := by rfl

/-- Remaining annual port stay $T_{\mathrm{port},0} - \Delta / e$ after converting $\Delta / e$
hours of port stay into ballast sailing at speed $e$. -/
noncomputable def remainingPortTime (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (Δ : ℝ) : ℝ :=
  base.portTime0 - Δ / spec.speed

theorem remainingPortTime_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (Δ : ℝ) :
    remainingPortTime spec base Δ = base.portTime0 - Δ / spec.speed := by rfl

@[simp, grind =]
theorem remainingPortTime_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (Δ : ℝ) :
    remainingPortTime spec base Δ = base.portTime0 - Δ / spec.speed := by rfl

/-- Annual Supply-based CII $M_{\mathrm{new}}(\Delta) / (C \cdot D^T_{\mathrm{new}}(\Delta))$ after
substituting $\Delta / e$ hours of port stay for $\Delta$ nautical miles of ballast sailing. -/
noncomputable def substitutedSupplyCii (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (Δ : ℝ) : ℝ :=
  supplyCii (substitutedEmission spec base Δ) spec.capacity (substitutedDist base Δ)

theorem substitutedSupplyCii_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (Δ : ℝ) :
    substitutedSupplyCii spec base Δ =
      supplyCii (substitutedEmission spec base Δ) spec.capacity (substitutedDist base Δ) := by rfl

@[simp, grind =]
theorem substitutedSupplyCii_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (Δ : ℝ) :
    substitutedSupplyCii spec base Δ =
      supplyCii (substitutedEmission spec base Δ) spec.capacity (substitutedDist base Δ) := by rfl

/-- Net change in annual carbon emissions from substituting $\Delta / e$ hours of port stay for
$\Delta$ nautical miles of ballast sailing equals $(\varepsilon_{\mathrm{ballast}} -
\varepsilon_{\mathrm{port}} / e) \Delta$. -/
theorem substitutedEmission_sub_baselineEmission (spec : VesselEmissionSpec)
    (base : AnnualShipBaseline) (Δ : ℝ) :
    substitutedEmission spec base Δ - baselineEmission spec base =
      (spec.ballastRate - spec.portRate / spec.speed) * Δ := by
  simp only [substitutedEmission_apply]
  ring

/-- Ordering of operational emission rates: positive ballast emission rate per nautical mile,
strictly higher laden emission rate per nautical mile, and nonnegative port emission rate per hour.
-/
def VesselEmissionSpec.HasOrderedRates (spec : VesselEmissionSpec) : Prop :=
  0 < spec.ballastRate ∧ spec.ballastRate < spec.ladenRate ∧ 0 ≤ spec.portRate

theorem VesselEmissionSpec.hasOrderedRates_def (spec : VesselEmissionSpec) :
    spec.HasOrderedRates ↔
      0 < spec.ballastRate ∧ spec.ballastRate < spec.ladenRate ∧ 0 ≤ spec.portRate := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.hasOrderedRates_iff (spec : VesselEmissionSpec) :
    spec.HasOrderedRates ↔
      0 < spec.ballastRate ∧ spec.ballastRate < spec.ladenRate ∧ 0 ≤ spec.portRate := by rfl

/-- Strict dominance of ballast emission intensity over port emission intensity per unit of
distance-equivalent activity: $\varepsilon_{\mathrm{port}} / e < \varepsilon_{\mathrm{ballast}}$.
-/
def VesselEmissionSpec.HasBallastAbovePortIntensity (spec : VesselEmissionSpec) : Prop :=
  spec.portRate / spec.speed < spec.ballastRate

theorem VesselEmissionSpec.hasBallastAbovePortIntensity_def (spec : VesselEmissionSpec) :
    spec.HasBallastAbovePortIntensity ↔ spec.portRate / spec.speed < spec.ballastRate := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.hasBallastAbovePortIntensity_iff (spec : VesselEmissionSpec) :
    spec.HasBallastAbovePortIntensity ↔ spec.portRate / spec.speed < spec.ballastRate := by rfl

/-- Feasibility of a target Supply-based CII standard relative to continuous ballast sailing:
$\varepsilon_{\mathrm{ballast}} \le C \cdot \mathrm{CII}_{\mathrm{target}}$. -/
def VesselEmissionSpec.IsFeasibleTarget (spec : VesselEmissionSpec) (targetCii : ℝ) : Prop :=
  spec.ballastRate ≤ spec.capacity * targetCii

theorem VesselEmissionSpec.isFeasibleTarget_def (spec : VesselEmissionSpec) (targetCii : ℝ) :
    spec.IsFeasibleTarget targetCii ↔ spec.ballastRate ≤ spec.capacity * targetCii := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.isFeasibleTarget_iff (spec : VesselEmissionSpec) (targetCii : ℝ) :
    spec.IsFeasibleTarget targetCii ↔ spec.ballastRate ≤ spec.capacity * targetCii := by rfl

/-- Concrete bulk-carrier vessel specification (calibrated to Section 6.1, Table 7) with
30,000-tonne capacity, 12-knot ballast speed (288 nautical
miles/day), laden emission rate 500,000 g/nmile, ballast emission rate 250,000 g/nmile (72M g/day),
and port emission rate 300,000 g/hour (7.2M g/day). -/
def table6BulkCarrierSpec : VesselEmissionSpec where
  capacity := 30000
  speed := 12
  ladenRate := 500000
  ballastRate := 250000
  portRate := 300000

theorem table6BulkCarrierSpec_def :
    table6BulkCarrierSpec =
      { capacity := 30000
        speed := 12
        ladenRate := 500000
        ballastRate := 250000
        portRate := 300000 } := by rfl

@[simp, grind =] theorem table6BulkCarrierSpec_capacity : table6BulkCarrierSpec.capacity = 30000 :=
  by rfl
@[simp, grind =] theorem table6BulkCarrierSpec_speed : table6BulkCarrierSpec.speed = 12 := by rfl
@[simp, grind =] theorem table6BulkCarrierSpec_ladenRate :
    table6BulkCarrierSpec.ladenRate = 500000 := by rfl
@[simp, grind =] theorem table6BulkCarrierSpec_ballastRate :
    table6BulkCarrierSpec.ballastRate = 250000 := by rfl
@[simp, grind =] theorem table6BulkCarrierSpec_portRate :
    table6BulkCarrierSpec.portRate = 300000 := by rfl

/-- Concrete annual ship baseline (paired with `table6BulkCarrierSpec`, Section 6.1, Table 7)
with 20,000 nautical miles of laden sailing ($10^{10}$ g laden
emissions), 10,000 nautical miles of ballast sailing, and 2,000 hours of port stay. -/
def table6BulkCarrierBaseline : AnnualShipBaseline where
  ladenDist := 20000
  ladenEmission := 10000000000
  ballastDist0 := 10000
  portTime0 := 2000

theorem table6BulkCarrierBaseline_def :
    table6BulkCarrierBaseline =
      { ladenDist := 20000
        ladenEmission := 10000000000
        ballastDist0 := 10000
        portTime0 := 2000 } := by rfl

@[simp, grind =] theorem table6BulkCarrierBaseline_ladenDist :
    table6BulkCarrierBaseline.ladenDist = 20000 := by rfl
@[simp, grind =] theorem table6BulkCarrierBaseline_ladenEmission :
    table6BulkCarrierBaseline.ladenEmission = 10000000000 := by rfl
@[simp, grind =] theorem table6BulkCarrierBaseline_ballastDist0 :
    table6BulkCarrierBaseline.ballastDist0 = 10000 := by rfl
@[simp, grind =] theorem table6BulkCarrierBaseline_portTime0 :
    table6BulkCarrierBaseline.portTime0 = 2000 := by rfl

/-- Positivity and emission-rate ordering properties of `table6BulkCarrierSpec`, including target
feasibility for both the stricter (`8.6`) and lenient (`11.8`) Supply-based CII benchmarks. -/
theorem table6BulkCarrierSpec_pos_and_assumptions :
    0 < table6BulkCarrierSpec.capacity ∧
      0 < table6BulkCarrierSpec.speed ∧
      table6BulkCarrierSpec.HasOrderedRates ∧
      table6BulkCarrierSpec.HasBallastAbovePortIntensity ∧
      table6BulkCarrierSpec.IsFeasibleTarget (86 / 10) ∧
      table6BulkCarrierSpec.IsFeasibleTarget (118 / 10) := by
  simp only [table6BulkCarrierSpec_capacity, table6BulkCarrierSpec_speed,
    VesselEmissionSpec.hasOrderedRates_iff, table6BulkCarrierSpec_ballastRate,
    table6BulkCarrierSpec_ladenRate, table6BulkCarrierSpec_portRate,
    VesselEmissionSpec.hasBallastAbovePortIntensity_iff, VesselEmissionSpec.isFeasibleTarget_iff]
  norm_num

/-- Positivity and exact baseline Supply-based CII (`131 / 9`) of `table6BulkCarrierBaseline`
paired with `table6BulkCarrierSpec`. -/
theorem table6BulkCarrierBaseline_pos_and_cii :
    0 < table6BulkCarrierBaseline.ladenDist ∧
      0 ≤ table6BulkCarrierBaseline.ballastDist0 ∧
      0 ≤ table6BulkCarrierBaseline.portTime0 ∧
      0 < baselineDist table6BulkCarrierBaseline ∧
      0 < baselineEmission table6BulkCarrierSpec table6BulkCarrierBaseline ∧
      baselineSupplyCii table6BulkCarrierSpec table6BulkCarrierBaseline = 131 / 9 := by
  simp only [table6BulkCarrierBaseline_ladenDist, table6BulkCarrierBaseline_ballastDist0,
    table6BulkCarrierBaseline_portTime0, baselineDist_apply, baselineEmission_apply,
    table6BulkCarrierBaseline_ladenEmission, table6BulkCarrierSpec_ballastRate,
    table6BulkCarrierSpec_portRate, baselineSupplyCii_apply, supplyCii_apply,
    table6BulkCarrierSpec_capacity]
  norm_num

/-! ### 3. Statement-discrepancy counterexamples and sharp repaired CII paradox -/

/-- Counterexample with finite annual port stay: on `table6BulkCarrierSpec` with 100 hours of
initial port stay and tightening fraction $p = 3 / 10$, all emission-rate and target-feasibility
assumptions hold, yet every physically valid port-time substitution ($\Delta \ge 0$ with
nonnegative remaining port stay) leaves the Supply-based CII strictly above $(1 - p)\mathrm{CII}_0$.
-/
theorem no_valid_port_substitution_of_insufficient_portTime :
    let spec := table6BulkCarrierSpec
    let base : AnnualShipBaseline := { table6BulkCarrierBaseline with portTime0 := 100 }
    let cii0 := baselineSupplyCii spec base
    let p : ℝ := 3 / 10
    0 < spec.capacity ∧ 0 < spec.speed ∧ 0 < spec.portRate ∧
      0 < base.ladenDist ∧ 0 ≤ base.ballastDist0 ∧ 0 ≤ base.portTime0 ∧
      0 < baselineEmission spec base ∧
      spec.HasOrderedRates ∧ spec.HasBallastAbovePortIntensity ∧
      baselineSupplyCii spec base ≤ cii0 ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
      spec.IsFeasibleTarget ((1 - p) * cii0) ∧
      ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ remainingPortTime spec base Δ →
        (1 - p) * cii0 < substitutedSupplyCii spec base Δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · simp only [table6BulkCarrierSpec_capacity]; norm_num
  · simp only [table6BulkCarrierSpec_speed]; norm_num
  · simp only [table6BulkCarrierSpec_portRate]; norm_num
  · simp only [table6BulkCarrierBaseline_def]; norm_num
  · simp only [table6BulkCarrierBaseline_def]; norm_num
  · norm_num
  · simp only [baselineEmission_apply, table6BulkCarrierBaseline_def,
      table6BulkCarrierSpec_ballastRate, table6BulkCarrierSpec_portRate]; norm_num
  · simp only [VesselEmissionSpec.hasOrderedRates_iff, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_ladenRate, table6BulkCarrierSpec_portRate]; norm_num
  · simp only [VesselEmissionSpec.hasBallastAbovePortIntensity_iff,
      table6BulkCarrierSpec_portRate, table6BulkCarrierSpec_speed,
      table6BulkCarrierSpec_ballastRate]; norm_num
  · constructor <;> norm_num
  · simp only [VesselEmissionSpec.isFeasibleTarget_iff, baselineSupplyCii_apply, supplyCii_apply,
      baselineEmission_apply, baselineDist_apply, table6BulkCarrierBaseline_def,
      table6BulkCarrierSpec_capacity, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_portRate]; norm_num
  · intro Δ hΔ hRem
    simp only [remainingPortTime_apply, table6BulkCarrierSpec_speed, substitutedSupplyCii_apply,
      supplyCii_apply, substitutedEmission_apply, baselineEmission_apply,
      table6BulkCarrierBaseline_def, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_portRate, table6BulkCarrierSpec_capacity, substitutedDist_apply,
      baselineDist_apply, baselineSupplyCii_apply] at hRem ⊢
    have hΔ_upper : Δ ≤ 1200 := by linarith
    have hDenomPos : 0 < (30000 : ℝ) * (20000 + 10000 + Δ) := by positivity
    rw [lt_div_iff₀ hDenomPos]
    linarith

/-- Universal refutation of literal Proposition 1 (`Arxiv_Draft.tex:1049-1081`) under finite annual
port stay: without assuming $\Delta^* / e \le T_{\mathrm{port},0}$, no physically valid port-time
substitution need exist. -/
theorem not_proposition1_literal_port_budget :
    ¬ (∀ (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (cii0 p : ℝ),
      0 < spec.capacity → 0 < spec.speed → 0 < spec.portRate →
      0 < base.ladenDist → 0 ≤ base.ballastDist0 → 0 ≤ base.portTime0 →
      0 < baselineEmission spec base →
      spec.HasOrderedRates → spec.HasBallastAbovePortIntensity →
      baselineSupplyCii spec base ≤ cii0 → p ∈ Set.Ioo (0 : ℝ) 1 →
      spec.IsFeasibleTarget ((1 - p) * cii0) →
      ∃ Δ : ℝ, 0 ≤ Δ ∧ 0 ≤ remainingPortTime spec base Δ ∧
        substitutedSupplyCii spec base Δ ≤ (1 - p) * cii0 ∧
        baselineEmission spec base < substitutedEmission spec base Δ) := by
  intro hProp
  obtain ⟨hC, hSpeed, hPort, hLaden, hBal, hTime, hM0, hA1, hA2, hInit, hp, hFeas, hNoComp⟩ :=
    no_valid_port_substitution_of_insufficient_portTime
  obtain ⟨Δ, hΔ, hRem, hComp, _⟩ :=
    hProp _ _ _ _ hC hSpeed hPort hLaden hBal hTime hM0 hA1 hA2 hInit hp hFeas
  exact absurd hComp (not_le.mpr (hNoComp Δ hΔ hRem))

/-- Counterexample with strict initial compliance slack: when the vessel starts strictly below the
initial benchmark ($\mathrm{CII}_{\mathrm{initial}} = 131 / 9 \le 18 = (1 - 1/10) \cdot 20$), all
emission-rate, feasibility, and initial-compliance assumptions hold, yet $\Delta = 0$ already meets
the tightened standard $(1 - p)\mathrm{CII}_0$ with zero increase in annual carbon emissions. -/
theorem zero_substitution_compliant_of_strict_initial_slack :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let cii0 : ℝ := 20
    let p : ℝ := 1 / 10
    0 < spec.capacity ∧ 0 < spec.speed ∧
      0 < base.ladenDist ∧ 0 ≤ base.ballastDist0 ∧ 0 ≤ base.portTime0 ∧
      0 < baselineEmission spec base ∧
      spec.HasOrderedRates ∧ spec.HasBallastAbovePortIntensity ∧
      baselineSupplyCii spec base ≤ cii0 ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
      spec.IsFeasibleTarget ((1 - p) * cii0) ∧
      0 ≤ remainingPortTime spec base 0 ∧
      substitutedSupplyCii spec base 0 ≤ (1 - p) * cii0 ∧
      substitutedEmission spec base 0 = baselineEmission spec base := by
  have hSpec := table6BulkCarrierSpec_pos_and_assumptions
  have hBase := table6BulkCarrierBaseline_pos_and_cii
  refine ⟨hSpec.1, hSpec.2.1, hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.2.1, hSpec.2.2.1,
    hSpec.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBase.2.2.2.2.2]; norm_num
  · constructor <;> norm_num
  · simp only [VesselEmissionSpec.isFeasibleTarget_iff, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_capacity]; norm_num
  · simp only [remainingPortTime_apply, table6BulkCarrierBaseline_portTime0,
      table6BulkCarrierSpec_speed]; norm_num
  · simp only [substitutedSupplyCii_apply, supplyCii_apply, substitutedEmission_apply,
      baselineEmission_apply, substitutedDist_apply, baselineDist_apply,
      table6BulkCarrierBaseline_def, table6BulkCarrierSpec_def]; norm_num
  · simp only [substitutedEmission_apply, mul_zero, add_zero, sub_zero]

/-- Universal refutation of strict emission increase across all compliant substitutions under
literal Proposition 1 (`Arxiv_Draft.tex:1049-1081`): when initial compliance slack is strict
($\mathrm{CII}_{\mathrm{initial}} \le (1 - p)\mathrm{CII}_0$), $\Delta = 0$ is already compliant
with zero increase in annual carbon emissions. -/
theorem not_proposition1_literal_strict_emission_increase :
    ¬ (∀ (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (cii0 p : ℝ),
      0 < spec.capacity → 0 < spec.speed →
      0 < base.ladenDist → 0 ≤ base.ballastDist0 → 0 ≤ base.portTime0 →
      0 < baselineEmission spec base →
      spec.HasOrderedRates → spec.HasBallastAbovePortIntensity →
      baselineSupplyCii spec base ≤ cii0 → p ∈ Set.Ioo (0 : ℝ) 1 →
      spec.IsFeasibleTarget ((1 - p) * cii0) →
      ∀ Δ : ℝ, 0 ≤ Δ → 0 ≤ remainingPortTime spec base Δ →
        substitutedSupplyCii spec base Δ ≤ (1 - p) * cii0 →
        baselineEmission spec base < substitutedEmission spec base Δ) := by
  intro hProp
  obtain ⟨hC, hSpeed, hLaden, hBal, hTime, hM0, hA1, hA2, hInit, hp, hFeas, hRem0, hComp0, hEq0⟩ :=
    zero_substitution_compliant_of_strict_initial_slack
  have hLt :=
    hProp _ _ _ _ hC hSpeed hLaden hBal hTime hM0 hA1 hA2 hInit hp hFeas 0 le_rfl hRem0 hComp0
  linarith

/-- Counterexample at the zero-port-rate and binding-feasibility boundary: when
$\varepsilon_{\mathrm{port}} = 0$ and $C \cdot (1 - p)\mathrm{CII}_0 =
\varepsilon_{\mathrm{ballast}}$, all ordering, intensity, and feasibility assumptions hold, yet for
every $\Delta \ge 0$ (even without any port-time cap) the Supply-based CII stays strictly above
$(1 - p)\mathrm{CII}_0$. -/
theorem no_unbounded_compliance_at_zero_portRate_boundary :
    let spec : VesselEmissionSpec :=
      { capacity := 30000, speed := 12, ladenRate := 625000, ballastRate := 250000, portRate := 0 }
    let base : AnnualShipBaseline :=
      { ladenDist := 20000
        ladenEmission := 12500000000
        ballastDist0 := 10000
        portTime0 := 2000 }
    let cii0 := baselineSupplyCii spec base
    let p : ℝ := 1 / 2
    0 < spec.capacity ∧ 0 < spec.speed ∧
      0 < base.ladenDist ∧ 0 < base.ballastDist0 ∧ 0 < base.portTime0 ∧
      0 < baselineEmission spec base ∧
      spec.HasOrderedRates ∧ spec.HasBallastAbovePortIntensity ∧
      baselineSupplyCii spec base ≤ cii0 ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧
      spec.IsFeasibleTarget ((1 - p) * cii0) ∧
      ∀ Δ : ℝ, 0 ≤ Δ → (1 - p) * cii0 < substitutedSupplyCii spec base Δ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, le_rfl,
    ?_, ?_, ?_⟩
  · simp only [baselineEmission_apply]; norm_num
  · simp only [VesselEmissionSpec.hasOrderedRates_iff]; norm_num
  · simp only [VesselEmissionSpec.hasBallastAbovePortIntensity_iff]; norm_num
  · constructor <;> norm_num
  · simp only [VesselEmissionSpec.isFeasibleTarget_iff, baselineSupplyCii_apply, supplyCii_apply,
      baselineEmission_apply, baselineDist_apply]; norm_num
  · intro Δ hΔ
    simp only [baselineSupplyCii_apply, substitutedSupplyCii_apply, supplyCii_apply,
      substitutedEmission_apply, baselineEmission_apply, substitutedDist_apply, baselineDist_apply]
    have hDenomPos : 0 < (30000 : ℝ) * (20000 + 10000 + Δ) := by positivity
    rw [lt_div_iff₀ hDenomPos]
    linarith

/-- Universal refutation of literal Proposition 1 (`Arxiv_Draft.tex:1049-1081`) at the
zero-port-emission and binding-feasibility boundary: without strict denominator positivity
($\varepsilon_{\mathrm{port}} > 0 \lor \varepsilon_{\mathrm{ballast}} < C (1 - p)\mathrm{CII}_0$),
no nonnegative ballast addition $\Delta \ge 0$ achieves compliance even without a port-time cap. -/
theorem not_proposition1_literal_unbounded_port :
    ¬ (∀ (spec : VesselEmissionSpec) (base : AnnualShipBaseline) (cii0 p : ℝ),
      0 < spec.capacity → 0 < spec.speed →
      0 < base.ladenDist → 0 < base.ballastDist0 → 0 < base.portTime0 →
      0 < baselineEmission spec base →
      spec.HasOrderedRates → spec.HasBallastAbovePortIntensity →
      baselineSupplyCii spec base ≤ cii0 → p ∈ Set.Ioo (0 : ℝ) 1 →
      spec.IsFeasibleTarget ((1 - p) * cii0) →
      ∃ Δ : ℝ, 0 ≤ Δ ∧ substitutedSupplyCii spec base Δ ≤ (1 - p) * cii0) := by
  intro hProp
  obtain ⟨hC, hSpeed, hLaden, hBal, hTime, hM0, hA1, hA2, hInit, hp, hFeas, hNoComp⟩ :=
    no_unbounded_compliance_at_zero_portRate_boundary
  obtain ⟨Δ, hΔ, hComp⟩ :=
    hProp _ _ _ _ hC hSpeed hLaden hBal hTime hM0 hA1 hA2 hInit hp hFeas
  exact absurd hComp (not_le.mpr (hNoComp Δ hΔ))

/-- Closed-form threshold ballast distance required to bring `substitutedSupplyCii` to `targetCii`:
$(M_0 - C \cdot D_0 \cdot \mathrm{CII}_{\mathrm{target}}) / (C \cdot \mathrm{CII}_{\mathrm{target}}
- (\varepsilon_{\mathrm{ballast}} - \varepsilon_{\mathrm{port}} / e))$. -/
noncomputable def complianceBallastDelta (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (targetCii : ℝ) : ℝ :=
  (baselineEmission spec base - spec.capacity * baselineDist base * targetCii) /
    (spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed))

theorem complianceBallastDelta_def (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (targetCii : ℝ) :
    complianceBallastDelta spec base targetCii =
      (baselineEmission spec base - spec.capacity * baselineDist base * targetCii) /
        (spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed)) := by rfl

@[simp, grind =]
theorem complianceBallastDelta_apply (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (targetCii : ℝ) :
    complianceBallastDelta spec base targetCii =
      (baselineEmission spec base - spec.capacity * baselineDist base * targetCii) /
        (spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed)) := by rfl

/-- When `cii0` equals the ship's baseline Supply-based CII $M_0 / (C \cdot D_0)$, the threshold
ballast distance for target $(1 - p)\mathrm{CII}_0$ simplifies to $p M_0 / ((1 - p)(M_0 / D_0) -
(\varepsilon_{\mathrm{ballast}} - \varepsilon_{\mathrm{port}} / e))$. -/
theorem complianceBallastDelta_eq_paper_formula {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {cii0 : ℝ} (p : ℝ) (hC : 0 < spec.capacity)
    (hD0 : 0 < baselineDist base) (hCii0 : cii0 = baselineSupplyCii spec base) :
    complianceBallastDelta spec base ((1 - p) * cii0) =
      (p * baselineEmission spec base) /
        ((1 - p) * (baselineEmission spec base / baselineDist base) -
          (spec.ballastRate - spec.portRate / spec.speed)) := by
  subst hCii0
  rw [complianceBallastDelta_def, baselineSupplyCii_def, supplyCii_def]
  have hC_ne : spec.capacity ≠ 0 := hC.ne'
  have hD_ne : baselineDist base ≠ 0 := hD0.ne'
  have hNum :
      baselineEmission spec base -
          spec.capacity * baselineDist base *
            ((1 - p) * (baselineEmission spec base / (spec.capacity * baselineDist base))) =
        p * baselineEmission spec base := by
    field_simp
    ring
  have hDen :
      spec.capacity *
          ((1 - p) * (baselineEmission spec base / (spec.capacity * baselineDist base))) =
        (1 - p) * (baselineEmission spec base / baselineDist base) := by
    field_simp
  rw [hNum, hDen]

/-- Under nonnegative port emission rate, positive sailing speed, and feasible target CII
($\varepsilon_{\mathrm{ballast}} \le C \cdot \mathrm{CII}_{\mathrm{target}}$), the threshold
denominator $C \cdot \mathrm{CII}_{\mathrm{target}} - (\varepsilon_{\mathrm{ballast}} -
\varepsilon_{\mathrm{port}} / e)$ is strictly positive if and only if either port emissions are
strictly positive or the target standard is strictly looser than pure ballast intensity. -/
theorem strict_denom_of_feasibleTarget {spec : VesselEmissionSpec} {targetCii : ℝ}
    (hSpeed : 0 < spec.speed) (hPort : 0 ≤ spec.portRate)
    (hFeas : spec.IsFeasibleTarget targetCii) :
    spec.ballastRate - spec.portRate / spec.speed < spec.capacity * targetCii ↔
      0 < spec.portRate ∨ spec.ballastRate < spec.capacity * targetCii := by
  rw [VesselEmissionSpec.isFeasibleTarget_iff] at hFeas
  constructor
  · intro hLt
    by_cases hP : 0 < spec.portRate
    · exact Or.inl hP
    · have hP0 : spec.portRate = 0 := le_antisymm (not_lt.mp hP) hPort
      rw [hP0, zero_div, sub_zero] at hLt
      exact Or.inr hLt
  · rintro (hP | hStrictFeas)
    · have hDivPos : 0 < spec.portRate / spec.speed := div_pos hP hSpeed
      linarith
    · have hDivNonneg : 0 ≤ spec.portRate / spec.speed := div_nonneg hPort hSpeed.le
      linarith

/-- Whenever `targetCii` lies strictly below `baselineSupplyCii spec base` and the strict
denominator condition holds, `complianceBallastDelta spec base targetCii` is strictly positive. -/
theorem complianceBallastDelta_pos_of_lt {spec : VesselEmissionSpec} {base : AnnualShipBaseline}
    {targetCii : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed)
    (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate)
    (hFeas : spec.IsFeasibleTarget targetCii)
    (hStrict : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * targetCii)
    (hActive : targetCii < baselineSupplyCii spec base) :
    0 < complianceBallastDelta spec base targetCii := by
  have hDenLt : spec.ballastRate - spec.portRate / spec.speed < spec.capacity * targetCii :=
    (strict_denom_of_feasibleTarget hSpeed hPort hFeas).2 hStrict
  have hCD : 0 < spec.capacity * baselineDist base := mul_pos hC hD0
  rw [baselineSupplyCii_def, supplyCii_def, lt_div_iff₀ hCD] at hActive
  rw [complianceBallastDelta_def]
  exact div_pos (by linarith) (by linarith)

/-- Whenever `targetCii` is at most `baselineSupplyCii spec base` and the strict denominator
condition holds, evaluating `substitutedSupplyCii` at `complianceBallastDelta` achieves exact
equality with `targetCii`. -/
theorem substitutedSupplyCii_complianceBallastDelta {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed)
    (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate)
    (hFeas : spec.IsFeasibleTarget targetCii)
    (hStrict : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * targetCii)
    (hActive : targetCii ≤ baselineSupplyCii spec base) :
    substitutedSupplyCii spec base (complianceBallastDelta spec base targetCii) = targetCii := by
  have hDenLt : spec.ballastRate - spec.portRate / spec.speed < spec.capacity * targetCii :=
    (strict_denom_of_feasibleTarget hSpeed hPort hFeas).2 hStrict
  have hDenPos : 0 < spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed) :=
    sub_pos.mpr hDenLt
  have hCD : 0 < spec.capacity * baselineDist base := mul_pos hC hD0
  rw [baselineSupplyCii_def, supplyCii_def, le_div_iff₀ hCD] at hActive
  set Δ := complianceBallastDelta spec base targetCii
  have hΔ_nonneg : 0 ≤ Δ := div_nonneg (by linarith) hDenPos.le
  have hNewDistPos : 0 < substitutedDist base Δ := by
    rw [substitutedDist_def]
    linarith
  have hNewDenomNe : (spec.capacity * substitutedDist base Δ) ≠ 0 := (mul_pos hC hNewDistPos).ne'
  have hDenNe : spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed) ≠ 0 :=
    hDenPos.ne'
  rw [substitutedSupplyCii_def, supplyCii_def, div_eq_iff hNewDenomNe]
  have hΔ_mul :
      (spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed)) * Δ =
        baselineEmission spec base - spec.capacity * baselineDist base * targetCii :=
    mul_div_cancel₀ _ hDenNe
  rw [substitutedEmission_def, substitutedDist_def]
  linarith

/-- Any nonnegative ballast addition $\Delta \ge 0$ that brings `substitutedSupplyCii` at or below
`targetCii` must be at least `complianceBallastDelta spec base targetCii`. -/
theorem complianceBallastDelta_le_of_substitutedSupplyCii_le {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii Δ : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate)
    (hFeas : spec.IsFeasibleTarget targetCii)
    (hStrict : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * targetCii) (hΔ : 0 ≤ Δ)
    (hComp : substitutedSupplyCii spec base Δ ≤ targetCii) :
    complianceBallastDelta spec base targetCii ≤ Δ := by
  have hDenLt : spec.ballastRate - spec.portRate / spec.speed < spec.capacity * targetCii :=
    (strict_denom_of_feasibleTarget hSpeed hPort hFeas).2 hStrict
  have hDenPos : 0 < spec.capacity * targetCii - (spec.ballastRate - spec.portRate / spec.speed) :=
    sub_pos.mpr hDenLt
  have hNewDenPos : 0 < spec.capacity * substitutedDist base Δ := by
    rw [substitutedDist_def]
    exact mul_pos hC (by linarith)
  rw [substitutedSupplyCii_def, supplyCii_def, div_le_iff₀ hNewDenPos] at hComp
  rw [substitutedEmission_def, substitutedDist_def] at hComp
  rw [complianceBallastDelta_def, div_le_iff₀ hDenPos]
  linarith

/-- Sharp single-ship Supply-based CII paradox (unconstrained port-time horizon): under binding
initial compliance $\mathrm{CII}_0 = M_0 / (C \cdot D_0)$, $p \in (0, 1)$, ordered emission rates,
ballast intensity strictly above port intensity, target feasibility, and strict denominator
positivity, the threshold ballast distance $\Delta^* = \mathrm{complianceBallastDelta}$ is strictly
positive, achieves exact compliance $(1 - p)\mathrm{CII}_0$, strictly increases annual emissions by
$(\varepsilon_{\mathrm{ballast}} - \varepsilon_{\mathrm{port}} / e)\Delta^*$, and lower-bounds
every compliant $\Delta \ge 0$ (so every compliant substitution strictly increases total annual
carbon emissions). -/
theorem supply_cii_paradox_exact {spec : VesselEmissionSpec} {base : AnnualShipBaseline}
    {cii0 p : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base)
    (hM0 : 0 < baselineEmission spec base) (hA1 : spec.HasOrderedRates)
    (hA2 : spec.HasBallastAbovePortIntensity) (hCii0 : cii0 = baselineSupplyCii spec base)
    (hp : p ∈ Set.Ioo 0 1) (hA4 : spec.IsFeasibleTarget ((1 - p) * cii0))
    (hStrict : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * ((1 - p) * cii0)) :
    let target := (1 - p) * cii0
    let ΔStar := complianceBallastDelta spec base target
    0 < ΔStar ∧
      substitutedSupplyCii spec base ΔStar = target ∧
      substitutedEmission spec base ΔStar - baselineEmission spec base =
        (spec.ballastRate - spec.portRate / spec.speed) * ΔStar ∧
      baselineEmission spec base < substitutedEmission spec base ΔStar ∧
      ∀ Δ : ℝ, 0 ≤ Δ → substitutedSupplyCii spec base Δ ≤ target →
        ΔStar ≤ Δ ∧ baselineEmission spec base < substitutedEmission spec base Δ := by
  intro target ΔStar
  have hPort : 0 ≤ spec.portRate := hA1.2.2
  have hCii0Pos : 0 < cii0 := by
    rw [hCii0, baselineSupplyCii_def, supplyCii_def]
    exact div_pos hM0 (mul_pos hC hD0)
  have hTargetLt : target < baselineSupplyCii spec base := by
    rw [← hCii0]
    nlinarith [hp.1, hp.2]
  have hΔPos : 0 < ΔStar :=
    complianceBallastDelta_pos_of_lt hC hSpeed hD0 hPort hA4 hStrict hTargetLt
  have hExact : substitutedSupplyCii spec base ΔStar = target :=
    substitutedSupplyCii_complianceBallastDelta hC hSpeed hD0 hPort hA4 hStrict hTargetLt.le
  have hDiff :
      substitutedEmission spec base ΔStar - baselineEmission spec base =
        (spec.ballastRate - spec.portRate / spec.speed) * ΔStar :=
    substitutedEmission_sub_baselineEmission spec base ΔStar
  have hRateDiffPos : 0 < spec.ballastRate - spec.portRate / spec.speed :=
    sub_pos.mpr hA2
  have hEmissLt : baselineEmission spec base < substitutedEmission spec base ΔStar := by
    have hProdPos : 0 < (spec.ballastRate - spec.portRate / spec.speed) * ΔStar :=
      mul_pos hRateDiffPos hΔPos
    linarith
  refine ⟨hΔPos, hExact, hDiff, hEmissLt, ?_⟩
  intro Δ hΔ hComp
  have hLe : ΔStar ≤ Δ :=
    complianceBallastDelta_le_of_substitutedSupplyCii_le hC hSpeed hD0 hPort hA4 hStrict hΔ hComp
  have hDiffΔ := substitutedEmission_sub_baselineEmission spec base Δ
  have hProdΔPos : 0 < (spec.ballastRate - spec.portRate / spec.speed) * Δ :=
    mul_pos hRateDiffPos (hΔPos.trans_le hLe)
  exact ⟨hLe, by linarith⟩

/-- Sharp single-ship Supply-based CII paradox with annual port-time budget: when the threshold
ballast sailing time $\Delta^* / e$ is at most the available annual port stay $T_{\mathrm{port},0}$,
$\Delta^*$ is a valid port-to-ballast substitution (`0 ≤ remainingPortTime`) achieving exact
compliance $(1 - p)\mathrm{CII}_0$ while strictly increasing annual carbon emissions, and every
compliant substitution $\Delta \ge 0$ strictly increases annual carbon emissions. -/
theorem supply_cii_paradox_with_port_budget {spec : VesselEmissionSpec} {base : AnnualShipBaseline}
    {cii0 p : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base)
    (hM0 : 0 < baselineEmission spec base) (hA1 : spec.HasOrderedRates)
    (hA2 : spec.HasBallastAbovePortIntensity) (hCii0 : cii0 = baselineSupplyCii spec base)
    (hp : p ∈ Set.Ioo 0 1) (hA4 : spec.IsFeasibleTarget ((1 - p) * cii0))
    (hStrict : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * ((1 - p) * cii0))
    (hBudget : complianceBallastDelta spec base ((1 - p) * cii0) / spec.speed ≤ base.portTime0) :
    let target := (1 - p) * cii0
    let ΔStar := complianceBallastDelta spec base target
    0 < ΔStar ∧
      0 ≤ remainingPortTime spec base ΔStar ∧
      substitutedSupplyCii spec base ΔStar = target ∧
      baselineEmission spec base < substitutedEmission spec base ΔStar ∧
      ∀ Δ : ℝ, 0 ≤ Δ → substitutedSupplyCii spec base Δ ≤ target →
        ΔStar ≤ Δ ∧ baselineEmission spec base < substitutedEmission spec base Δ := by
  obtain ⟨hΔPos, hExact, _, hEmissLt, hUniv⟩ :=
    supply_cii_paradox_exact hC hSpeed hD0 hM0 hA1 hA2 hCii0 hp hA4 hStrict
  refine ⟨hΔPos, ?_, hExact, hEmissLt, hUniv⟩
  rw [remainingPortTime_def]
  linarith

/-- Concrete non-vacuity instantiation of `supply_cii_paradox_with_port_budget` on the bulk-carrier
specification `table6BulkCarrierSpec` and `table6BulkCarrierBaseline` under a 10% tightening
($p = 1 / 10$). -/
theorem table6BulkCarrier_supply_cii_paradox_witness :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let cii0 := baselineSupplyCii spec base
    let p : ℝ := 1 / 10
    let target := (1 - p) * cii0
    let ΔStar := complianceBallastDelta spec base target
    0 < ΔStar ∧
      0 ≤ remainingPortTime spec base ΔStar ∧
      substitutedSupplyCii spec base ΔStar = target ∧
      baselineEmission spec base < substitutedEmission spec base ΔStar ∧
      ∀ Δ : ℝ, 0 ≤ Δ → substitutedSupplyCii spec base Δ ≤ target →
        ΔStar ≤ Δ ∧ baselineEmission spec base < substitutedEmission spec base Δ := by
  have hSpec := table6BulkCarrierSpec_pos_and_assumptions
  have hBase := table6BulkCarrierBaseline_pos_and_cii
  apply supply_cii_paradox_with_port_budget hSpec.1 hSpec.2.1 hBase.2.2.2.1 hBase.2.2.2.2.1
    hSpec.2.2.1 hSpec.2.2.2.1 rfl
  · constructor <;> norm_num
  · simp only [VesselEmissionSpec.isFeasibleTarget_iff, hBase.2.2.2.2.2,
      table6BulkCarrierSpec_ballastRate, table6BulkCarrierSpec_capacity]; norm_num
  · left; simp only [table6BulkCarrierSpec_portRate]; norm_num
  · simp only [complianceBallastDelta_apply, baselineEmission_apply, baselineDist_apply,
      table6BulkCarrierSpec_def, table6BulkCarrierBaseline_def]; norm_num

end SingleShipParadox

end Papers.arxiv_2511_14471
