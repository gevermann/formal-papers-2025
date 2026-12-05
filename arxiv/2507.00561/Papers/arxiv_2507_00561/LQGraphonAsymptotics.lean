module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.LQGraphon

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Asymptotic Budgets for LQ Graphon Interventions

Formalizes Proposition 4.14 (`prop:convergence-graphon`) and simple graphon interventions
(Definition 4.15) from Section 4.2 of Neuman and Tuschmann,
*Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), under standard Lean axioms
without `sorry`. Quantitative convergence rates (Proposition 4.16, `prop:convergence-rate-graphon`),
the counterexample to the literal upper-eigenvalue spectral condition, and concrete non-vacuity
witnesses are formalized in `Papers.«arxiv-2507.00561».LQGraphonRates`.

## Main definitions

- `simpleGraphonIntervention`: canonical simple intervention $c^\pm e_{\lambda, 1}$
  (Definition 4.15).
- `IsOptimalGraphonSolutionAt`: bundled optimality, uniqueness, multiplier, and pointwise-profile
  relation at budget $C_B$.
- `LargeBudgetGraphonAlignment`: large-budget alignment conclusion predicate for
  Proposition 4.14 (ii).

## Main results

- `eq_simpleGraphonIntervention_of_isSimple`: uniqueness of a simple graphon intervention.
- `prop_convergence_graphon_small_budget`: small-budget limit $C_B \to 0^+$
  (Proposition 4.14 (i), `prop:convergence-graphon`).
- `prop_convergence_graphon_large_budget_complements` /
  `prop_convergence_graphon_large_budget_substitutes`: large-budget alignment
  $|\rho(\bar\theta, e_{\lambda^*, 1})| \to 1$ as $C_B \to \infty$ (Proposition 4.14 (ii),
  `prop:convergence-graphon`).
- `counterexample_prop_convergence_graphon_large_budget_neg_w`: counterexample showing that
  Proposition 4.14 (ii) fails when $\tilde w < -1/2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace unitInterval

private abbrev L2I := Lp ℝ 2 (volume : Measure unitInterval)
private abbrev L2H (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure unitInterval)
private abbrev TotalEigenIdx (W : GraphonSpace) : Type := Σ lam : ℝ, GraphonEigenIndex W lam
private abbrev specW (W : GraphonSpace) : Set ℝ := spectrum ℝ (graphonOp W.toSymmKernel)

private def totalEigenFun (W : GraphonSpace) (p : TotalEigenIdx W) : L2I :=
  (graphonEigenBasis W p.1 p.2 : L2I)

/-! ### 1. Local spectral, summability, and multiplicity helpers -/

private theorem orthonormal_totalEigenFun (W : GraphonSpace) :
    Orthonormal ℝ (totalEigenFun W) := by
  refine ⟨fun p ↦ (orthonormal_graphonEigenBasis W p.1).1 p.2, fun p q hpq ↦ ?_⟩
  by_cases hlam : p.1 = q.1
  · rcases p with ⟨lam, j⟩; rcases q with ⟨lam', k⟩; dsimp only at hlam; subst hlam
    exact (orthonormal_graphonEigenBasis W lam).2 (fun hjk ↦ hpq (congrArg (Sigma.mk lam) hjk))
  · exact inner_graphonEigenBasis_eq_zero_of_ne hlam p.2 q.2

private theorem countable_totalEigenIdx (W : GraphonSpace) : Countable (TotalEigenIdx W) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact (orthonormal_totalEigenFun W).countable_of_separableSpace

private theorem norm_lp_const_one : ‖Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real]

private theorem nontrivial_lp_unitInterval : Nontrivial L2I :=
  ⟨⟨0, Lp.const 2 (volume : Measure unitInterval) (1 : ℝ), fun h ↦ by
    have h1 := norm_lp_const_one; rw [← h, norm_zero] at h1; norm_num at h1⟩⟩

private theorem mem_spectrum_of_eigenvector {W : GraphonSpace} {lam : ℝ} {v : L2I}
    (hv : v ≠ 0) (heig : graphonOp W.toSymmKernel v = lam • v) : lam ∈ specW W := by
  rw [spectrum.mem_iff]; rintro ⟨U, hU⟩; let L := L2I →L[ℝ] L2I
  have hzero : (algebraMap ℝ L lam - graphonOp W.toSymmKernel) v = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, heig]
  have hinv := congrArg (fun A : L ↦ A v) (Units.inv_mul U)
  change ((U⁻¹ : Lˣ) : L) ((U : L) v) = v at hinv
  rw [hU, hzero, map_zero] at hinv; exact hv hinv.symm

private theorem mem_spectrum_of_totalEigenIdx (W : GraphonSpace) (p : TotalEigenIdx W) :
    p.1 ∈ specW W :=
  mem_spectrum_of_eigenvector (fun h0 ↦ by
    have h := (orthonormal_graphonEigenBasis W p.1).1 p.2
    dsimp only at h; rw [h0, norm_zero] at h; norm_num at h)
    (graphonOp_graphonEigenBasis W p.1 p.2)

private theorem graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : GraphonSpace) (θ : L2H H) {lam : ℝ}
    (hlam : lam ∉ specW W) : graphonEigenspaceEnergy W θ lam = 0 := by
  have : IsEmpty (GraphonEigenIndex W lam) :=
    ⟨fun j ↦ hlam (mem_spectrum_of_totalEigenIdx W ⟨lam, j⟩)⟩
  rw [graphonEigenspaceEnergy_def]; exact tsum_empty

private theorem summable_graphonEigenspaceEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : GraphonSpace) (a : L2H H) :
    Summable fun lam : ℝ ↦ graphonEigenspaceEnergy W a lam := by
  by_cases ha : a = 0
  · subst ha
    have h0 : (fun lam : ℝ ↦ graphonEigenspaceEnergy W (0 : L2H H) lam) = fun _ ↦ 0 :=
      funext fun lam ↦ (graphonEigenspaceEnergy_def _ _ _).trans <|
        (tsum_congr fun j ↦ by
          have hz : graphonModeCoeff (0 : L2H H) (graphonEigenBasis W lam j : L2I) = 0 := by
            simpa only [zero_smul] using
              graphonModeCoeff_smul_left (0 : ℝ) (0 : L2H H) (graphonEigenBasis W lam j : L2I)
          rw [hz, norm_zero, sq, zero_mul]).trans tsum_zero
    rw [h0]; exact summable_zero
  · by_contra hns
    have hts := tsum_graphonEigenspaceEnergy_eq_norm_sq W a
    rw [tsum_eq_zero_of_not_summable hns] at hts
    exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hts.symm))

private theorem nonempty_totalEigenIdx (W : GraphonSpace) : Nonempty (TotalEigenIdx W) := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  set u : L2I := Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
  have hzero : (fun lam : ℝ ↦ graphonEigenspaceEnergy W u lam) = fun _ ↦ 0 := funext fun lam ↦ by
    have : IsEmpty (GraphonEigenIndex W lam) := ⟨fun j ↦ hempty.false ⟨lam, j⟩⟩
    rw [graphonEigenspaceEnergy_def]; exact tsum_empty
  have hts := tsum_graphonEigenspaceEnergy_real_eq_norm_sq W u
  rw [hzero, tsum_zero, norm_lp_const_one, one_pow] at hts; norm_num at hts

private theorem isCompact_spectrum_graphon (W : GraphonSpace) : IsCompact (specW W) := by
  have : Nontrivial L2I := nontrivial_lp_unitInterval
  have : NormOneClass (L2I →L[ℝ] L2I) := ⟨ContinuousLinearMap.norm_id⟩
  refine Metric.isCompact_of_isClosed_isBounded (spectrum.isClosed _)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun _ hlam ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (spectrum.norm_le_norm_of_mem hlam).trans (norm_kernelIntegralCLM_graphon_le_one W)

private theorem one_sub_mul_pos_of_spec {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam : ℝ} (hlam : lam ∈ specW W) :
    0 < 1 - β * lam :=
  sub_pos.mpr ((assumptionSpectralRadiusGraphon_iff β W).mp hSpec lam hlam)

private theorem graphonAmplification_pos {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam : ℝ} (hlam : lam ∈ specW W) :
    0 < graphonAmplification β lam := by
  rw [graphonAmplification_def]
  exact sq_pos_of_pos (inv_pos.mpr (one_sub_mul_pos_of_spec hSpec hlam))

private theorem graphonAmplification_lt_of_mul_lt {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam₁ lam₂ : ℝ}
    (h1 : lam₁ ∈ specW W) (h2 : lam₂ ∈ specW W) (hlt : β * lam₁ < β * lam₂) :
    graphonAmplification β lam₁ < graphonAmplification β lam₂ := by
  rw [graphonAmplification_def, graphonAmplification_def]
  exact pow_lt_pow_left₀ (inv_strictAnti₀ (one_sub_mul_pos_of_spec hSpec h2) (by linarith))
    (inv_nonneg.mpr (one_sub_mul_pos_of_spec hSpec h1).le) two_ne_zero

private theorem continuousOn_mul_amp {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ContinuousOn (fun lam : ℝ ↦ w * graphonAmplification β lam) (specW W) := by
  rw [show (fun lam ↦ w * graphonAmplification β lam) =
      fun lam ↦ w * ((1 - β * lam)⁻¹) ^ 2 from funext fun _ ↦ by rw [graphonAmplification_def]]
  exact continuousOn_const.mul
    (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
      fun _ hlam ↦ (one_sub_mul_pos_of_spec hSpec hlam).ne').pow 2)

private theorem exists_bound_mul_graphonAmplification {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam ∈ specW W, |w * graphonAmplification β lam| ≤ M :=
  let ⟨p⟩ := nonempty_totalEigenIdx W
  let ⟨lamM, _, hlamM⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
    ⟨p.1, mem_spectrum_of_totalEigenIdx W p⟩ (continuousOn_mul_amp w hSpec).abs
  ⟨|w * graphonAmplification β lamM|, abs_nonneg _, fun _ hlam ↦ hlamM hlam⟩

private theorem exists_max_weighted_amp {β : ℝ} (w : ℝ) {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) :
    ∃ lamMax ∈ specW W, ∀ lam ∈ specW W,
      w * graphonAmplification β lam ≤ w * graphonAmplification β lamMax :=
  let ⟨p⟩ := nonempty_totalEigenIdx W
  let ⟨lamMax, hmem, hmax⟩ := (isCompact_spectrum_graphon W).exists_isMaxOn
    ⟨p.1, mem_spectrum_of_totalEigenIdx W p⟩ (continuousOn_mul_amp w hSpec)
  ⟨lamMax, hmem, fun _ hlam ↦ hmax hlam⟩

private theorem eigenspace_ne_bot_of_multiplicity_one {W : GraphonSpace} {lam : ℝ}
    (hmult : graphonMultiplicity W lam = 1) : graphonEigenspace W lam ≠ ⊥ := fun hbot ↦ by
  rw [graphonMultiplicity_def, hbot, finrank_bot] at hmult; norm_num at hmult

private theorem nonempty_graphonEigenIndex_of_multiplicity_one {W : GraphonSpace} {lam : ℝ}
    (hmult : graphonMultiplicity W lam = 1) : Nonempty (GraphonEigenIndex W lam) := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  exact eigenspace_ne_bot_of_multiplicity_one hmult <|
    (Submodule.eq_bot_iff _).mpr fun f hf ↦ congrArg Subtype.val
      (((show (fun j : GraphonEigenIndex W lam ↦ ((graphonEigenBasis W lam).repr ⟨f, hf⟩ j) •
        graphonEigenBasis W lam j) = fun _ ↦ 0 from funext fun j ↦ False.elim (hempty.false j)) ▸
        (graphonEigenBasis W lam).hasSum_repr ⟨f, hf⟩).unique hasSum_zero)

private theorem mem_spectrum_of_multiplicity_one {W : GraphonSpace} {lam : ℝ}
    (hmult : graphonMultiplicity W lam = 1) : lam ∈ specW W :=
  let ⟨j⟩ := nonempty_graphonEigenIndex_of_multiplicity_one hmult
  mem_spectrum_of_totalEigenIdx W ⟨lam, j⟩

private theorem subsingleton_graphonEigenIndex_of_multiplicity_one {W : GraphonSpace} {lam : ℝ}
    (hmult : graphonMultiplicity W lam = 1) : Subsingleton (GraphonEigenIndex W lam) := by
  have : FiniteDimensional ℝ (graphonEigenspace W lam) :=
    FiniteDimensional.of_finrank_pos (by rw [← graphonMultiplicity_def, hmult]; exact zero_lt_one)
  refine ⟨fun j₁ j₂ ↦ by_contra fun hne ↦ ?_⟩
  have hinj : Function.Injective ![j₁, j₂] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hne hab).elim | exact (hne hab.symm).elim
  have hle := ((graphonEigenBasis W lam).orthonormal.linearIndependent.comp
    ![j₁, j₂] hinj).fintype_card_le_finrank
  rw [Fintype.card_fin, ← graphonMultiplicity_def, hmult] at hle; omega

private theorem graphonEigenspaceEnergy_eq_single_of_multiplicity_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : GraphonSpace}
    (θ : L2H H) {lam : ℝ} (hmult : graphonMultiplicity W lam = 1)
    (j : GraphonEigenIndex W lam) :
    graphonEigenspaceEnergy W θ lam =
      ‖graphonModeCoeff θ (graphonEigenBasis W lam j : L2I)‖ ^ 2 := by
  have : Subsingleton (GraphonEigenIndex W lam) :=
    subsingleton_graphonEigenIndex_of_multiplicity_one hmult
  rw [graphonEigenspaceEnergy_def]
  exact tsum_eq_single j fun k hkj ↦ (hkj (Subsingleton.elim k j)).elim

private theorem graphonModeCoeff_ne_zero_of_assumption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W : GraphonSpace}
    {θ : ActionProfileSpace ℱ P T} (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    ∀ (lam : ℝ) (j : GraphonEigenIndex W lam),
      graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) ≠ 0 := fun lam j h0 ↦
  hpos.ne' (by simpa [ae_iff] using (show ∀ᵐ _ ∂progDomainMeasure ℱ P T, False by
    filter_upwards [h0 ▸ Lp.coeFn_zero ℝ 2 (progDomainMeasure ℱ P T),
      ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸ hNonzero) lam
        (mem_spectrum_of_totalEigenIdx W ⟨lam, j⟩) j] with _ hp0 hpne
    exact hpne hp0))

private theorem norm_sq_pos_of_nonzeroProj {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W : GraphonSpace}
    {θ : ActionProfileSpace ℱ P T} (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) : 0 < ‖θ‖ ^ 2 := by
  obtain ⟨p⟩ := nonempty_totalEigenIdx W
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hθ0 ↦
    graphonModeCoeff_ne_zero_of_assumption hpos hNonzero p.1 p.2 ?_)
  rw [hθ0]
  simpa only [zero_smul] using
    graphonModeCoeff_smul_left (0 : ℝ) (0 : ActionProfileSpace ℱ P T)
      (graphonEigenBasis W p.1 p.2 : L2I)

private theorem summable_lqGraphonBudgetFn_terms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β w : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (θ : L2H H) {μ : ℝ}
    (hμ : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ) :
    Summable fun lam : ℝ ↦
      (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) ^ 2 *
        graphonEigenspaceEnergy W θ lam := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
  obtain ⟨lamMax, hlamMax_mem, hlamMax⟩ := exists_max_weighted_amp w hSpec
  set d := μ - w * graphonAmplification β lamMax
  have hd : 0 < d := sub_pos.mpr (hμ lamMax hlamMax_mem)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
    (graphonEigenspaceEnergy_nonneg W θ _)) (fun lam ↦ ?_)
    ((summable_graphonEigenspaceEnergy W θ).mul_left ((M / d) ^ 2))
  by_cases hlam : lam ∈ specW W
  · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
    have hden : d ≤ μ - w * graphonAmplification β lam := by linarith [hlamMax lam hlam]
    rw [← sq_abs (w * graphonAmplification β lam / _), abs_div,
      abs_of_pos (lt_of_lt_of_le hd hden)]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (lt_of_lt_of_le hd hden).le)
      ((div_le_div_of_nonneg_right (hM lam hlam) (lt_of_lt_of_le hd hden).le).trans
        (div_le_div_of_nonneg_left hM_nn hd hden)) 2
  · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero]

private theorem evalGraphonAction_lqGraphonOptimalIntervention_ae {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β w : ℝ} {W : GraphonSpace} (hSpec : AssumptionSpectralRadiusGraphon β W)
    (θ : ActionProfileSpace ℱ P T) {μ : ℝ}
    (hμ_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ) :
    ∀ᵐ p ∂progDomainMeasure ℱ P T,
      lqGraphonOptimalIntervention β w W (evalGraphonAction W θ p) μ =
        evalGraphonAction W (lqGraphonOptimalIntervention β w W θ μ) p := by
  have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  set θBar := lqGraphonOptimalIntervention β w W θ μ
  have hsmul_ae : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ k : TotalEigenIdx W,
      (graphonModeCoeff θBar (totalEigenFun W k) : ActionSpace ℱ P T) p =
        (w * graphonAmplification β k.1 / (μ - w * graphonAmplification β k.1)) *
          (graphonModeCoeff θ (totalEigenFun W k) : ActionSpace ℱ P T) p :=
    ae_all_iff.mpr fun k ↦ by
      change (⇑(graphonModeCoeff θBar (graphonEigenBasis W k.1 k.2 : L2I)) :
        ProgDomain Ω ℱ T → ℝ) =ᵐ[progDomainMeasure ℱ P T] _
      rw [graphonModeCoeff_lqGraphonOptimalIntervention hSpec θ hμ_gt k.1 k.2]
      exact (Lp.coeFn_smul (w * graphonAmplification β k.1 / (μ - w * graphonAmplification β k.1))
        (graphonModeCoeff θ (graphonEigenBasis W k.1 k.2 : L2I))).mono fun _ hp ↦ by
        exact hp.trans rfl
  filter_upwards [inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θ,
    inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θBar, hsmul_ae]
    with p hpθ hpθBar hpsmul
  set f := lqGraphonOptimalIntervention β w W (evalGraphonAction W θ p) μ
  set g := evalGraphonAction W θBar p
  have hnorm := tsum_graphonEigenspaceEnergy_real_eq_norm_sq W (f - g)
  have hzero : (fun lam : ℝ ↦ graphonEigenspaceEnergy W (f - g) lam) = fun _ ↦ 0 :=
    funext fun lam ↦ (graphonEigenspaceEnergy_def _ _ _).trans <|
      (tsum_congr fun j ↦ by
        rw [graphonModeCoeff_real_eq_inner, inner_sub_right]
        have hf : ⟪(graphonEigenBasis W lam j : L2I), f⟫_ℝ =
            (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) *
              ⟪(graphonEigenBasis W lam j : L2I), evalGraphonAction W θ p⟫_ℝ := by
          rw [← graphonModeCoeff_real_eq_inner, ← graphonModeCoeff_real_eq_inner]
          exact graphonModeCoeff_lqGraphonOptimalIntervention hSpec (evalGraphonAction W θ p)
            hμ_gt lam j
        have hg : ⟪(graphonEigenBasis W lam j : L2I), g⟫_ℝ =
            (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) *
              ⟪(graphonEigenBasis W lam j : L2I), evalGraphonAction W θ p⟫_ℝ := by
          rw [real_inner_comm, hpθBar lam j, real_inner_comm (evalGraphonAction W θ p),
            hpθ lam j]
          exact hpsmul ⟨lam, j⟩
        rw [hf, hg, sub_self, norm_zero, sq, zero_mul]).trans tsum_zero
  rw [hzero, tsum_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm.symm))

/-! ### 2. Canonical simple intervention and bundled optimality predicates -/

section SimpleAndSolutionDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Canonical simple continuum intervention $\theta_{\mathrm{sim}}^x = c^\pm e_{\lambda, 1}(x)$
associated with budget `C_B`, eigenvalue `lam`, and eigenmode `j` (`L836–848`). -/
def simpleGraphonIntervention {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T)
    (lam : ℝ) (j : GraphonEigenIndex W lam) : ActionProfileSpace ℱ P T :=
  scalarProfileFromProcess (simpleInterventionScaleProcess C_B W θ lam j)
    (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))

/-- Definitional formula for `simpleGraphonIntervention`. -/
theorem simpleGraphonIntervention_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T)
    (lam : ℝ) (j : GraphonEigenIndex W lam) :
    simpleGraphonIntervention C_B W θ lam j =
      scalarProfileFromProcess (simpleInterventionScaleProcess C_B W θ lam j)
        (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) := by
  rfl

/-- `simpleGraphonIntervention` satisfies `IsSimpleGraphonIntervention` when `0 < β` and `lam` is
a simple top eigenvalue of `W`. -/
theorem isSimpleGraphonIntervention_simpleGraphonIntervention_of_max
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β C_B : ℝ} (hβ : 0 < β) {W : GraphonSpace} (θ : ActionProfileSpace ℱ P T)
    {lam : ℝ} (hmult : graphonMultiplicity W lam = 1)
    (hmax : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ lam)
    (j : GraphonEigenIndex W lam) :
    IsSimpleGraphonIntervention β C_B W θ (simpleGraphonIntervention C_B W θ lam j) := by
  rw [isSimpleGraphonIntervention_def]
  exact ⟨lam, j, hmult, Or.inl ⟨hβ, hmax⟩, by rw [simpleGraphonIntervention_def]⟩

/-- `simpleGraphonIntervention` satisfies `IsSimpleGraphonIntervention` when `β < 0` and `lam` is
a simple bottom eigenvalue of `W`. -/
theorem isSimpleGraphonIntervention_simpleGraphonIntervention_of_min
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β C_B : ℝ} (hβ : β < 0) {W : GraphonSpace} (θ : ActionProfileSpace ℱ P T)
    {lam : ℝ} (hmult : graphonMultiplicity W lam = 1)
    (hmin : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam ≤ mu)
    (j : GraphonEigenIndex W lam) :
    IsSimpleGraphonIntervention β C_B W θ (simpleGraphonIntervention C_B W θ lam j) := by
  rw [isSimpleGraphonIntervention_def]
  exact ⟨lam, j, hmult, Or.inr ⟨hβ, hmin⟩, by rw [simpleGraphonIntervention_def]⟩

/-- Uniqueness of a simple graphon intervention: if `lam` is a simple top (for `β > 0`) or bottom
(for `β < 0`) eigenvalue of `W` and `j : GraphonEigenIndex W lam`, then every `θHat` satisfying
`IsSimpleGraphonIntervention β C_B W θ θHat` equals `simpleGraphonIntervention C_B W θ lam j`. -/
theorem eq_simpleGraphonIntervention_of_isSimple
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {β C_B : ℝ} {W : GraphonSpace} {θ θHat : ActionProfileSpace ℱ P T}
    {lam : ℝ} (hsim : IsSimpleGraphonIntervention β C_B W θ θHat)
    (hlam_mem : lam ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hmult : graphonMultiplicity W lam = 1)
    (hdir : (0 < β ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ lam) ∨
            (β < 0 ∧ ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam ≤ mu))
    (j : GraphonEigenIndex W lam) :
    θHat = simpleGraphonIntervention C_B W θ lam j := by
  rcases (isSimpleGraphonIntervention_def _ _ _ _ _).mp hsim with ⟨lam', j', _, hdir', hEq⟩
  have hlam'_mem : lam' ∈ specW W := mem_spectrum_of_totalEigenIdx W ⟨lam', j'⟩
  have hlam_eq : lam' = lam := by
    rcases hdir with ⟨hβ, hmax⟩ | ⟨hβ, hmin⟩
    · rcases hdir' with ⟨_, hmax'⟩ | ⟨hβ', _⟩
      · exact le_antisymm (hmax lam' hlam'_mem) (hmax' lam hlam_mem)
      · linarith
    · rcases hdir' with ⟨hβ', _⟩ | ⟨_, hmin'⟩
      · linarith
      · exact le_antisymm (hmin' lam hlam_mem) (hmin lam' hlam'_mem)
  subst hlam_eq
  have : Subsingleton (GraphonEigenIndex W lam') :=
    subsingleton_graphonEigenIndex_of_multiplicity_one hmult
  have hj : j' = j := Subsingleton.elim j' j
  subst hj
  rw [hEq, simpleGraphonIntervention_def]

/-- Squared $L^2$-norm of `simpleGraphonIntervention` equals `C_B` when `0 ≤ C_B` and the
corresponding status-quo mode coefficient is nonzero. -/
theorem norm_sq_simpleGraphonIntervention {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {C_B : ℝ} (hCB : 0 ≤ C_B) {W : GraphonSpace} (θ : ActionProfileSpace ℱ P T)
    {lam : ℝ} (j : GraphonEigenIndex W lam)
    (hne : graphonModeCoeff θ
      (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) ≠ 0) :
    ‖simpleGraphonIntervention C_B W θ lam j‖ ^ 2 = C_B := by
  rw [simpleGraphonIntervention_def, norm_sq_scalarProfileFromProcess,
    norm_simpleInterventionScaleProcess C_B W θ lam j hne, Real.sq_sqrt hCB,
    (orthonormal_graphonEigenBasis W lam).norm_eq_one j, one_pow, mul_one]

/-- `simpleGraphonIntervention` is invariant under replacing `e_{lam, j}` by `-e_{lam, j}` in both
the mode projection and the spatial factor. -/
theorem simpleGraphonIntervention_sign_invariant {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (C_B : ℝ) (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T)
    (lam : ℝ) (j : GraphonEigenIndex W lam) :
    let e : Lp ℝ 2 (volume : Measure unitInterval) := graphonEigenBasis W lam j
    let modeNeg := graphonModeCoeff θ (-e)
    scalarProfileFromProcess ((Real.sqrt C_B / ‖modeNeg‖) • modeNeg) (-e) =
      simpleGraphonIntervention C_B W θ lam j := by
  intro e modeNeg
  have hmodeNeg : modeNeg = -graphonModeCoeff θ e := by
    dsimp only [modeNeg]
    rw [← neg_one_smul ℝ e, graphonModeCoeff_smul_right, neg_one_smul]
  rw [simpleGraphonIntervention_def, simpleInterventionScaleProcess_def, hmodeNeg, norm_neg]
  refine Lp.ext ?_
  filter_upwards [coeFn_scalarProfileFromProcess _ (-e), coeFn_scalarProfileFromProcess _ e,
    Lp.coeFn_neg e] with x hx1 hx2 hneg
  rw [hx1, hx2, hneg, Pi.neg_apply, smul_neg, smul_neg, neg_smul, neg_neg]

/-- Bundled optimality, uniqueness, Lagrange multiplier, and pointwise-profile relation at
budget `C_B`. -/
def IsOptimalGraphonSolutionAt {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde C_B : ℝ)
    (θBar : ActionProfileSpace ℱ P T) (μ : ℝ)
    (θBarPt : ProgDomain Ω ℱ T → Lp ℝ 2 (volume : Measure unitInterval)) : Prop :=
  IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel C_B θBar ∧
  (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
    C_B θ' → θ' = θBar) ∧
  (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
    (w_tilde + 1 / 2) * graphonAmplification β lam < μ) ∧
  lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B ∧
  (∀ᵐ p ∂progDomainMeasure ℱ P T, θBarPt p = evalGraphonAction W θBar p)

/-- Definitional formula for `IsOptimalGraphonSolutionAt`. -/
theorem isOptimalGraphonSolutionAt_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde C_B : ℝ)
    (θBar : ActionProfileSpace ℱ P T) (μ : ℝ)
    (θBarPt : ProgDomain Ω ℱ T → Lp ℝ 2 (volume : Measure unitInterval)) :
    IsOptimalGraphonSolutionAt β Pext W θ w_tilde C_B θBar μ θBarPt =
      (IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        (w_tilde + 1 / 2) * graphonAmplification β lam < μ) ∧
      lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T, θBarPt p = evalGraphonAction W θBar p)) := by
  rfl

end SimpleAndSolutionDefs

/-! ### 3. Proposition 4.14 (`prop:convergence-graphon`) -/

section PropConvergenceGraphon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem graphonEigenspaceEnergy_pos_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W : GraphonSpace} {θ : L2H H} {lam : ℝ}
    {j : GraphonEigenIndex W lam}
    (hne : graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) ≠ 0) :
    0 < graphonEigenspaceEnergy W θ lam := by
  have hsumm : Summable fun k : GraphonEigenIndex W lam ↦
      ‖graphonModeCoeff θ (graphonEigenBasis W lam k : L2I)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖θ‖ ^ 2) fun s ↦ by
      set v := fun k : GraphonEigenIndex W lam ↦
        modeProfile (graphonModeCoeff θ (graphonEigenBasis W lam k : L2I))
          (graphonEigenBasis W lam k : L2I)
      have hS_norm : ‖∑ k ∈ s, v k‖ ^ 2 =
          ∑ k ∈ s, ‖graphonModeCoeff θ (graphonEigenBasis W lam k : L2I)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i (fun k _ hki ↦ by
            simp only [v, inner_modeProfile, (orthonormal_graphonEigenBasis W lam).2 hki.symm,
              zero_mul]) (fun h ↦ (h hi).elim),
          real_inner_self_eq_norm_sq, norm_sq_modeProfile,
          (orthonormal_graphonEigenBasis W lam).1 i, one_pow, mul_one]
      have hS_inner : ⟪θ, ∑ k ∈ s, v k⟫_ℝ =
          ∑ k ∈ s, ‖graphonModeCoeff θ (graphonEigenBasis W lam k : L2I)‖ ^ 2 := by
        rw [real_inner_comm, sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [v, inner_modeProfile_right, real_inner_self_eq_norm_sq]
      have hsub : 0 ≤ ‖θ - ∑ k ∈ s, v k‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, hS_inner, hS_norm] at hsub; linarith
  rw [graphonEigenspaceEnergy_def]
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
    (hsumm.le_tsum j fun _ _ ↦ sq_nonneg _)

/-- Proposition 4.14 (i) (`prop:convergence-graphon`): as $C_B \to 0^+$, the Lagrange multiplier
diverges ($\mu(C_B) \to +\infty$) and, $\mathbb{P} \otimes dt$-a.e., the ratio of similarity ratios
$\bar r_\lambda / \bar r_{\lambda'}$ converges to $\alpha_\lambda / \alpha_{\lambda'}$ both along
the canonical jointly-defined spatial profile $\theta_{\mathrm{pt}}(C_B, p)$ as $C_B \to 0^+$ and
directly on `evalGraphonAction W (θBar (C_seq n)) p` for every sequence $C_n \to 0^+$. -/
theorem prop_convergence_graphon_small_budget (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hP : AssumptionExternalityGraphonEq β Pext W w_tilde)
    (hw_ne : w_tilde + 1 / 2 ≠ 0)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    ∃ (θBar : ℝ → ActionProfileSpace ℱ P T) (μ : ℝ → ℝ)
      (θBarPt : ℝ → ProgDomain Ω ℱ T → Lp ℝ 2 (volume : Measure unitInterval)),
      (∀ᶠ C_B in 𝓝[>] (0 : ℝ),
        AssumptionExternalityGraphon β Pext W θ C_B w_tilde ∧
        IsOptimalGraphonSolutionAt β Pext W θ w_tilde C_B (θBar C_B) (μ C_B) (θBarPt C_B)) ∧
      Filter.Tendsto μ (𝓝[>] (0 : ℝ)) Filter.atTop ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam' ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ (j : GraphonEigenIndex W lam) (j' : GraphonEigenIndex W lam'),
          Filter.Tendsto
            (fun C_B ↦
              similarityRatio (θBarPt C_B p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) /
              similarityRatio (θBarPt C_B p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam' j' : Lp ℝ 2 (volume : Measure unitInterval)))
            (𝓝[>] (0 : ℝ))
            (𝓝 (graphonAmplification β lam / graphonAmplification β lam'))) ∧
      (∀ (C_seq : ℕ → ℝ), (∀ n, 0 < C_seq n) →
        Filter.Tendsto C_seq Filter.atTop (𝓝 (0 : ℝ)) →
        ∀ᵐ p ∂progDomainMeasure ℱ P T,
          ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel),
          ∀ lam' ∈ spectrum ℝ (graphonOp W.toSymmKernel),
          ∀ (j : GraphonEigenIndex W lam) (j' : GraphonEigenIndex W lam'),
            Filter.Tendsto
              (fun n ↦
                similarityRatio (evalGraphonAction W (θBar (C_seq n)) p)
                  (evalGraphonAction W θ p)
                  (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) /
                similarityRatio (evalGraphonAction W (θBar (C_seq n)) p)
                  (evalGraphonAction W θ p)
                  (graphonEigenBasis W lam' j' : Lp ℝ 2 (volume : Measure unitInterval)))
              Filter.atTop
              (𝓝 (graphonAmplification β lam / graphonAmplification β lam'))) := by
  set w := w_tilde + 1 / 2; have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  have hθ_ne := graphonModeCoeff_ne_zero_of_assumption hpos hNonzero
  have hnorm_pos : 0 < ‖θ‖ ^ 2 := norm_sq_pos_of_nonzeroProj hpos hNonzero
  obtain ⟨lamMax, _, hlamMax⟩ := exists_max_weighted_amp w hSpec
  set μ₀ := w * graphonAmplification β lamMax + 1
  have hμ₀_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ₀ :=
    fun lam hlam ↦ lt_of_le_of_lt (hlamMax lam hlam) (by simp only [μ₀]; linarith)
  have hbud₀_pos : 0 < lqGraphonBudgetFn β w W θ μ₀ := by
    obtain ⟨p₀⟩ := nonempty_totalEigenIdx W
    have hp₀_mem : p₀.1 ∈ specW W := mem_spectrum_of_totalEigenIdx W p₀
    have hterm_pos : 0 < (w * graphonAmplification β p₀.1 /
        (μ₀ - w * graphonAmplification β p₀.1)) ^ 2 * graphonEigenspaceEnergy W θ p₀.1 :=
      mul_pos (sq_pos_of_ne_zero (div_ne_zero
        (mul_ne_zero hw_ne (graphonAmplification_pos hSpec hp₀_mem).ne')
        (sub_pos.mpr (hμ₀_gt p₀.1 hp₀_mem)).ne'))
        (graphonEigenspaceEnergy_pos_of_ne_zero (hθ_ne p₀.1 p₀.2))
    rw [lqGraphonBudgetFn_apply]
    exact lt_of_lt_of_le hterm_pos ((summable_lqGraphonBudgetFn_terms hSpec θ hμ₀_gt).le_tsum p₀.1
      fun _ _ ↦ mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _))
  set C₀ := min (‖θ‖ ^ 2) (lqGraphonBudgetFn β w W θ μ₀)
  have hC₀_pos : 0 < C₀ := lt_min hnorm_pos hbud₀_pos
  have hExt_of : ∀ C_B : ℝ, C_B < ‖θ‖ ^ 2 →
      AssumptionExternalityGraphon β Pext W θ C_B w_tilde := fun C_B hlt ↦
    (assumptionExternalityGraphon_def _ _ _ _ _ _).mpr ⟨hP,
      (lt_or_gt_of_ne hw_ne).elim (fun h ↦ Or.inl ⟨by dsimp only [w] at h; linarith,
        hlt⟩) (fun h ↦ Or.inr (by dsimp only [w] at h; linarith))⟩
  have hex_μ : ∀ C_B : ℝ, 0 < C_B → C_B < C₀ →
      ∃ μ : ℝ, (∀ lam ∈ specW W, w * graphonAmplification β lam < μ) ∧
        lqGraphonBudgetFn β w W θ μ = C_B := fun C_B hCB hlt ↦
    let ⟨μ, hμ, _⟩ := existsUnique_lqGraphonMultiplier_of_le_budget β w W θ C_B μ₀ hCB hw_ne
      hSpec hθ_ne hμ₀_gt (le_trans hlt.le (min_le_right _ _))
    ⟨μ, hμ⟩
  classical
  let μ : ℝ → ℝ := fun C_B ↦
    if h : 0 < C_B ∧ C_B < C₀ then (hex_μ C_B h.1 h.2).choose else 0
  let θBar : ℝ → ActionProfileSpace ℱ P T := fun C_B ↦ lqGraphonOptimalIntervention β w W θ (μ C_B)
  let θBarPt : ℝ → ProgDomain Ω ℱ T → L2I :=
    fun C_B p ↦ lqGraphonOptimalIntervention β w W (evalGraphonAction W θ p) (μ C_B)
  have hμ_spec : ∀ C_B : ℝ, 0 < C_B → C_B < C₀ →
      (∀ lam ∈ specW W, w * graphonAmplification β lam < μ C_B) ∧
      lqGraphonBudgetFn β w W θ (μ C_B) = C_B := fun C_B h1 h2 ↦ by
    simp only [μ, h1, h2, and_self, ↓reduceDIte]; exact (hex_μ C_B h1 h2).choose_spec
  have hIoo_mem : Set.Ioo (0 : ℝ) C₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hC₀_pos
  have hev_valid : ∀ᶠ C_B in 𝓝[>] (0 : ℝ),
      AssumptionExternalityGraphon β Pext W θ C_B w_tilde ∧
      IsOptimalGraphonSolutionAt β Pext W θ w_tilde C_B (θBar C_B) (μ C_B) (θBarPt C_B) :=
    Filter.mem_of_superset hIoo_mem fun C_B ⟨hCB_pos, hCB_lt⟩ ↦
      let ⟨hμ_gt, hμ_eq⟩ := hμ_spec C_B hCB_pos hCB_lt
      let hExtC := hExt_of C_B (lt_of_lt_of_le hCB_lt (min_le_left _ _))
      ⟨hExtC,
        isOptimalGraphonIntervention_lqGraphonOptimalIntervention β Pext W θ C_B w_tilde (μ C_B)
          hSpec hExtC hθ_ne hμ_gt hμ_eq,
        fun θ' hθ' ↦ eq_lqGraphonOptimalIntervention_of_isOptimal β Pext W θ θ' C_B w_tilde
          (μ C_B) hSpec hExtC hθ_ne hμ_gt hμ_eq hθ',
        hμ_gt, hμ_eq, evalGraphonAction_lqGraphonOptimalIntervention_ae hSpec θ hμ_gt⟩
  have hμ_atTop : Filter.Tendsto μ (𝓝[>] (0 : ℝ)) Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro B; obtain ⟨p₀⟩ := nonempty_totalEigenIdx W
    have hp₀_mem : p₀.1 ∈ specW W := mem_spectrum_of_totalEigenIdx W p₀
    have hE₀_pos : 0 < graphonEigenspaceEnergy W θ p₀.1 :=
      graphonEigenspaceEnergy_pos_of_ne_zero (hθ_ne p₀.1 p₀.2)
    set B' := max B (w * graphonAmplification β p₀.1 + 1)
    have hB'_gt : w * graphonAmplification β p₀.1 < B' :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    set c₀ := (w * graphonAmplification β p₀.1 / (B' - w * graphonAmplification β p₀.1)) ^ 2 *
      graphonEigenspaceEnergy W θ p₀.1
    have hc₀_pos : 0 < c₀ := mul_pos (sq_pos_of_ne_zero (div_ne_zero
      (mul_ne_zero hw_ne (graphonAmplification_pos hSpec hp₀_mem).ne')
      (sub_pos.mpr hB'_gt).ne')) hE₀_pos
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min hC₀_pos hc₀_pos)) fun C_B hCB ↦ ?_
    obtain ⟨hμ_gt, hμ_eq⟩ := hμ_spec C_B hCB.1 (lt_of_lt_of_le hCB.2 (min_le_left _ _))
    have hCB_lt_c₀ : C_B < c₀ := lt_of_lt_of_le hCB.2 (min_le_right _ _)
    by_contra hlt_B
    have hμ_le_B' : μ C_B ≤ B' := le_trans (le_of_not_ge hlt_B) (le_max_left _ _)
    have hterm_le : c₀ ≤ (w * graphonAmplification β p₀.1 /
        (μ C_B - w * graphonAmplification β p₀.1)) ^ 2 * graphonEigenspaceEnergy W θ p₀.1 := by
      refine mul_le_mul_of_nonneg_right ?_ hE₀_pos.le; rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos (sub_pos.mpr (hμ_gt p₀.1 hp₀_mem)))
        (by nlinarith [sub_pos.mpr (hμ_gt p₀.1 hp₀_mem)])
    have htsum_ge : (w * graphonAmplification β p₀.1 /
        (μ C_B - w * graphonAmplification β p₀.1)) ^ 2 * graphonEigenspaceEnergy W θ p₀.1 ≤
          C_B := by
      have hle := (summable_lqGraphonBudgetFn_terms hSpec θ hμ_gt).le_tsum p₀.1 fun _ _ ↦
        mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _)
      rwa [← lqGraphonBudgetFn_apply, hμ_eq] at hle
    linarith
  have hratio_pt : ∀ᵐ p ∂progDomainMeasure ℱ P T,
      ∀ lam ∈ specW W, ∀ lam' ∈ specW W,
      ∀ (j : GraphonEigenIndex W lam) (j' : GraphonEigenIndex W lam'),
        Filter.Tendsto
          (fun C_B ↦
            similarityRatio (θBarPt C_B p) (evalGraphonAction W θ p)
              (graphonEigenBasis W lam j : L2I) /
            similarityRatio (θBarPt C_B p) (evalGraphonAction W θ p)
              (graphonEigenBasis W lam' j' : L2I))
          (𝓝[>] (0 : ℝ))
          (𝓝 (graphonAmplification β lam / graphonAmplification β lam')) := by
    filter_upwards [inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θ,
      ae_all_iff.mpr fun k : TotalEigenIdx W ↦ ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸
        hNonzero) k.1 (mem_spectrum_of_totalEigenIdx W k) k.2] with p hpθ hpnz
      lam hlam lam' hlam' j j'
    have hlim : Filter.Tendsto
        (fun C_B ↦ (graphonAmplification β lam / graphonAmplification β lam') *
          ((μ C_B - w * graphonAmplification β lam') / (μ C_B - w * graphonAmplification β lam)))
        (𝓝[>] (0 : ℝ)) (𝓝 (graphonAmplification β lam / graphonAmplification β lam')) := by
      have hquot : Filter.Tendsto
          (fun C_B ↦ (μ C_B - w * graphonAmplification β lam') /
            (μ C_B - w * graphonAmplification β lam)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hinv : Filter.Tendsto (fun C_B ↦ (μ C_B)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hμ_atTop
        have hnum : Filter.Tendsto
            (fun C_B ↦ 1 - w * graphonAmplification β lam' * (μ C_B)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa only [mul_zero, sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := w * graphonAmplification β lam')).mul hinv)
        have hden : Filter.Tendsto
            (fun C_B ↦ 1 - w * graphonAmplification β lam * (μ C_B)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa only [mul_zero, sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := w * graphonAmplification β lam)).mul hinv)
        have hdiv : Filter.Tendsto
            (fun C_B ↦ (1 - w * graphonAmplification β lam' * (μ C_B)⁻¹) /
              (1 - w * graphonAmplification β lam * (μ C_B)⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa only [div_one, Pi.div_def] using hnum.div hden one_ne_zero
        refine hdiv.congr' ?_
        filter_upwards [hμ_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with C_B hμ_pos
        have hμ_ne : μ C_B ≠ 0 := hμ_pos.ne'; field_simp [hμ_ne]
      simpa only [mul_one] using tendsto_const_nhds.mul hquot
    refine hlim.congr' ?_
    filter_upwards [hIoo_mem] with C_B ⟨hCB_pos, hCB_lt⟩
    obtain ⟨hμ_gt, _⟩ := hμ_spec C_B hCB_pos hCB_lt
    have hθ_ne_p : evalGraphonAction W θ p ≠ 0 := fun h0 ↦
      hpnz ⟨lam, j⟩ (by have h := hpθ lam j; rw [h0, inner_zero_left] at h; exact h.symm)
    have hinner_pt : ∀ {l : ℝ} (k : GraphonEigenIndex W l),
        ⟪θBarPt C_B p, (graphonEigenBasis W l k : L2I)⟫_ℝ =
          (w * graphonAmplification β l / (μ C_B - w * graphonAmplification β l)) *
            ⟪evalGraphonAction W θ p, (graphonEigenBasis W l k : L2I)⟫_ℝ := fun {l} k ↦ by
      rw [real_inner_comm, ← graphonModeCoeff_real_eq_inner,
        real_inner_comm (graphonEigenBasis W l k : L2I), ← graphonModeCoeff_real_eq_inner]
      exact graphonModeCoeff_lqGraphonOptimalIntervention hSpec (evalGraphonAction W θ p) hμ_gt l k
    have hBar_ne_p : θBarPt C_B p ≠ 0 := fun h0 ↦ by
      have h1 := hinner_pt j; rw [h0, inner_zero_left, hpθ lam j] at h1
      exact mul_ne_zero (div_ne_zero (mul_ne_zero hw_ne (graphonAmplification_pos hSpec hlam).ne')
        (sub_pos.mpr (hμ_gt lam hlam)).ne') (hpnz ⟨lam, j⟩) h1.symm
    have hsr : ∀ {l : ℝ} (k : GraphonEigenIndex W l),
        similarityRatio (θBarPt C_B p) (evalGraphonAction W θ p)
            (graphonEigenBasis W l k : L2I) =
          (‖evalGraphonAction W θ p‖ / ‖θBarPt C_B p‖) *
            (w * graphonAmplification β l / (μ C_B - w * graphonAmplification β l)) := fun k ↦ by
      have hcos_eq := InnerProductSpace.cosineSimilarity_ratio_of_inner_eq_mul
        ((orthonormal_graphonEigenBasis W _).norm_eq_one k) hθ_ne_p hBar_ne_p (hinner_pt k)
      have hcos_ne : InnerProductSpace.cosineSimilarity (evalGraphonAction W θ p)
          (graphonEigenBasis W _ k : L2I) ≠ 0 := by
        rw [InnerProductSpace.cosineSimilarity_def]
        exact div_ne_zero (by rw [hpθ _ k]; exact hpnz ⟨_, k⟩)
          (mul_ne_zero (norm_pos_iff.mpr hθ_ne_p).ne'
            (by rw [(orthonormal_graphonEigenBasis W _).norm_eq_one k]; norm_num))
      rw [similarityRatio_def]
      change InnerProductSpace.cosineSimilarity _ _ / InnerProductSpace.cosineSimilarity _ _ = _
      rw [hcos_eq, mul_right_comm, mul_div_cancel_right₀ _ hcos_ne]
    rw [hsr j, hsr j', mul_div_mul_left _ _
      (div_ne_zero (norm_pos_iff.mpr hθ_ne_p).ne' (norm_pos_iff.mpr hBar_ne_p).ne')]
    have ha'_ne : graphonAmplification β lam' ≠ 0 := (graphonAmplification_pos hSpec hlam').ne'
    have hd_ne : μ C_B - w * graphonAmplification β lam ≠ 0 := (sub_pos.mpr (hμ_gt lam hlam)).ne'
    have hd'_ne : μ C_B - w * graphonAmplification β lam' ≠ 0 :=
      (sub_pos.mpr (hμ_gt lam' hlam')).ne'
    field_simp [hw_ne, ha'_ne, hd_ne, hd'_ne]
  refine ⟨θBar, μ, θBarPt, hev_valid, hμ_atTop, hratio_pt, fun C_seq hC_pos hC_lim ↦ ?_⟩
  have hC_nhds : Filter.Tendsto C_seq Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within C_seq hC_lim (.of_forall hC_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hC_lim.eventually (Iio_mem_nhds hC₀_pos))
  have hae_eq : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ n : ℕ, N₀ ≤ n →
      θBarPt (C_seq n) p = evalGraphonAction W (θBar (C_seq n)) p :=
    ae_all_iff.mpr fun n ↦
      if hn : N₀ ≤ n then
        (evalGraphonAction_lqGraphonOptimalIntervention_ae hSpec θ
          (hμ_spec (C_seq n) (hC_pos n) (hN₀ n hn)).1).mono fun _ hp _ ↦ hp
      else .of_forall fun _ hle ↦ (hn hle).elim
  filter_upwards [hratio_pt, hae_eq] with p hp heq lam hlam lam' hlam' j j'
  refine ((hp lam hlam lam' hlam' j j').comp hC_nhds).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  simp only [Function.comp_apply, heq n hn]

/-- Large-budget alignment conclusion predicate for Proposition 4.14 (ii). -/
def LargeBudgetGraphonAlignment {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde lamStar : ℝ) : Prop :=
  ∃ (θBar : ℝ → ActionProfileSpace ℱ P T) (μ : ℝ → ℝ)
    (θBarPt : ℝ → ProgDomain Ω ℱ T → Lp ℝ 2 (volume : Measure unitInterval)),
    (∀ C_B : ℝ, 0 < C_B →
      IsOptimalGraphonSolutionAt β Pext W θ w_tilde C_B (θBar C_B) (μ C_B) (θBarPt C_B)) ∧
    Filter.Tendsto μ Filter.atTop (𝓝 ((w_tilde + 1 / 2) * graphonAmplification β lamStar)) ∧
    (∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W lamStar,
      Filter.Tendsto
        (fun C_B ↦ |cosineSimilarity (θBarPt C_B p)
          (graphonEigenBasis W lamStar j : Lp ℝ 2 (volume : Measure unitInterval))|)
        Filter.atTop (𝓝 1)) ∧
    (∀ (C_seq : ℕ → ℝ), (∀ n, 0 < C_seq n) →
      Filter.Tendsto C_seq Filter.atTop Filter.atTop →
      ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W lamStar,
        Filter.Tendsto
          (fun n ↦ |cosineSimilarity (evalGraphonAction W (θBar (C_seq n)) p)
            (graphonEigenBasis W lamStar j : Lp ℝ 2 (volume : Measure unitInterval))|)
          Filter.atTop (𝓝 1))

/-- Definitional formula for `LargeBudgetGraphonAlignment`. -/
theorem largeBudgetGraphonAlignment_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde lamStar : ℝ) :
    LargeBudgetGraphonAlignment β Pext W θ w_tilde lamStar =
      (∃ (θBar : ℝ → ActionProfileSpace ℱ P T) (μ : ℝ → ℝ)
        (θBarPt : ℝ → ProgDomain Ω ℱ T → Lp ℝ 2 (volume : Measure unitInterval)),
        (∀ C_B : ℝ, 0 < C_B →
          IsOptimalGraphonSolutionAt β Pext W θ w_tilde C_B (θBar C_B) (μ C_B) (θBarPt C_B)) ∧
        Filter.Tendsto μ Filter.atTop (𝓝 ((w_tilde + 1 / 2) * graphonAmplification β lamStar)) ∧
        (∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W lamStar,
          Filter.Tendsto
            (fun C_B ↦ |cosineSimilarity (θBarPt C_B p)
              (graphonEigenBasis W lamStar j : Lp ℝ 2 (volume : Measure unitInterval))|)
            Filter.atTop (𝓝 1)) ∧
        (∀ (C_seq : ℕ → ℝ), (∀ n, 0 < C_seq n) →
          Filter.Tendsto C_seq Filter.atTop Filter.atTop →
          ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W lamStar,
            Filter.Tendsto
              (fun n ↦ |cosineSimilarity (evalGraphonAction W (θBar (C_seq n)) p)
                (graphonEigenBasis W lamStar j : Lp ℝ 2 (volume : Measure unitInterval))|)
              Filter.atTop (𝓝 1))) := by
  rfl

private theorem prop_convergence_graphon_large_budget_core
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde lamStar : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hP : AssumptionExternalityGraphonEq β Pext W w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam_mem : lamStar ∈ specW W) (hlam_mult : graphonMultiplicity W lamStar = 1)
    (hamp_strict : ∀ mu ∈ specW W, mu ≠ lamStar →
      graphonAmplification β mu < graphonAmplification β lamStar) :
    LargeBudgetGraphonAlignment β Pext W θ w_tilde lamStar := by
  set w := w_tilde + 1 / 2; have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  have hw_pos : 0 < w := by simp only [w]; linarith
  have hθ_ne := graphonModeCoeff_ne_zero_of_assumption hpos hNonzero
  have hamp_le : ∀ lam ∈ specW W,
      w * graphonAmplification β lam ≤ w * graphonAmplification β lamStar := fun lam hlam ↦
    if h : lam = lamStar then by rw [h]
    else mul_le_mul_of_nonneg_left (hamp_strict lam hlam h).le hw_pos.le
  have hAtt : HasAttainedMaxAmplification β w W :=
    (hasAttainedMaxAmplification_iff β w W).mpr
      ⟨lamStar, hlam_mem, hamp_le, fun _ ↦ eigenspace_ne_bot_of_multiplicity_one hlam_mult⟩
  have hExt : ∀ C_B : ℝ, AssumptionExternalityGraphon β Pext W θ C_B w_tilde := fun _ ↦
    (assumptionExternalityGraphon_def _ _ _ _ _ _).mpr ⟨hP, Or.inr hw⟩
  have hex_μ : ∀ C_B : ℝ, 0 < C_B →
      ∃ μ : ℝ, (∀ lam ∈ specW W, w * graphonAmplification β lam < μ) ∧
        lqGraphonBudgetFn β w W θ μ = C_B := fun C_B hCB ↦
    let ⟨μ, hμ, _⟩ := existsUnique_lqGraphonMultiplier β Pext W θ C_B w_tilde hCB hSpec
      (hExt C_B) hAtt hθ_ne
    ⟨μ, hμ⟩
  classical
  let μ : ℝ → ℝ := fun C_B ↦ if h : 0 < C_B then (hex_μ C_B h).choose else 0
  let θBar : ℝ → ActionProfileSpace ℱ P T := fun C_B ↦ lqGraphonOptimalIntervention β w W θ (μ C_B)
  let θBarPt : ℝ → ProgDomain Ω ℱ T → L2I :=
    fun C_B p ↦ lqGraphonOptimalIntervention β w W (evalGraphonAction W θ p) (μ C_B)
  have hμ_spec : ∀ C_B : ℝ, 0 < C_B →
      (∀ lam ∈ specW W, w * graphonAmplification β lam < μ C_B) ∧
      lqGraphonBudgetFn β w W θ (μ C_B) = C_B := fun C_B hCB ↦ by
    simp only [μ, hCB, ↓reduceDIte]; exact (hex_μ C_B hCB).choose_spec
  set aStar := w * graphonAmplification β lamStar
  have haStar_pos : 0 < aStar := mul_pos hw_pos (graphonAmplification_pos hSpec hlam_mem)
  have hμ_tendsto : Filter.Tendsto μ Filter.atTop (𝓝 aStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, _, hM⟩ := exists_bound_mul_graphonAmplification w hSpec
    refine ⟨M ^ 2 * ‖θ‖ ^ 2 / ε ^ 2 + 1, fun C_B hCB_ge ↦ ?_⟩
    have hCB_pos : 0 < C_B := lt_of_lt_of_le (by positivity) hCB_ge
    obtain ⟨hμ_gt, hμ_eq⟩ := hμ_spec C_B hCB_pos
    have hd_pos : 0 < μ C_B - aStar := sub_pos.mpr (hμ_gt lamStar hlam_mem)
    rw [Real.dist_eq, abs_of_pos hd_pos]; by_contra hge
    have hε_le : ε ≤ μ C_B - aStar := not_lt.mp hge
    have htsum_le : C_B ≤ M ^ 2 * ‖θ‖ ^ 2 / ε ^ 2 := by
      rw [← hμ_eq, lqGraphonBudgetFn_apply]
      have hle := (summable_lqGraphonBudgetFn_terms hSpec θ hμ_gt).tsum_le_tsum (fun lam ↦ ?_)
        ((summable_graphonEigenspaceEnergy W θ).mul_left (M ^ 2 / ε ^ 2))
      · rw [tsum_mul_left, tsum_graphonEigenspaceEnergy_eq_norm_sq W θ] at hle
        linarith [show M ^ 2 / ε ^ 2 * ‖θ‖ ^ 2 = M ^ 2 * ‖θ‖ ^ 2 / ε ^ 2 by ring]
      · by_cases hlam : lam ∈ specW W
        · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W θ lam)
          have hden : ε ≤ μ C_B - w * graphonAmplification β lam := by linarith [hamp_le lam hlam]
          rw [div_pow]
          have hnum : (w * graphonAmplification β lam) ^ 2 ≤ M ^ 2 :=
            sq_abs (w * graphonAmplification β lam) ▸
              pow_le_pow_left₀ (abs_nonneg _) (hM lam hlam) 2
          exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (sq_nonneg M) (sq_pos_of_pos hε) (by nlinarith))
        · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero, mul_zero]
    linarith
  have hcos_pt : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W lamStar,
      Filter.Tendsto
        (fun C_B ↦ |cosineSimilarity (θBarPt C_B p) (graphonEigenBasis W lamStar j : L2I)|)
        Filter.atTop (𝓝 1) := by
    filter_upwards [inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W θ,
      ae_all_iff.mpr fun k : TotalEigenIdx W ↦ ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸
        hNonzero) k.1 (mem_spectrum_of_totalEigenIdx W k) k.2] with p hpθ hpnz j
    set fp : L2I := evalGraphonAction W θ p
    set cStar : ℝ := ⟪fp, (graphonEigenBasis W lamStar j : L2I)⟫_ℝ
    have hcStar_ne : cStar ≠ 0 := by
      dsimp only [cStar]; rw [hpθ lamStar j]; exact hpnz ⟨lamStar, j⟩
    have hEp_star : graphonEigenspaceEnergy W fp lamStar = cStar ^ 2 := by
      rw [graphonEigenspaceEnergy_eq_single_of_multiplicity_one fp hlam_mult j,
        graphonModeCoeff_real_eq_inner, real_inner_comm, Real.norm_eq_abs, sq_abs]
    have hnum_pos : 0 < aStar ^ 2 * cStar ^ 2 :=
      mul_pos (sq_pos_of_pos haStar_pos) (sq_pos_of_ne_zero hcStar_ne)
    let term : ℝ → ℝ → ℝ := fun C_B lam ↦
      if lam = lamStar then aStar ^ 2 * graphonEigenspaceEnergy W fp lamStar
      else ((μ C_B - aStar) * (w * graphonAmplification β lam /
        (μ C_B - w * graphonAmplification β lam))) ^ 2 * graphonEigenspaceEnergy W fp lam
    let limTerm : ℝ → ℝ := fun lam ↦
      if lam = lamStar then aStar ^ 2 * graphonEigenspaceEnergy W fp lamStar else 0
    have htsum_tendsto : Filter.Tendsto (fun C_B ↦ ∑' lam : ℝ, term C_B lam)
        Filter.atTop (𝓝 (∑' lam : ℝ, limTerm lam)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_graphonEigenspaceEnergy W fp).mul_left (aStar ^ 2)) (fun lam ↦ ?_) ?_
      · by_cases hEq : lam = lamStar
        · simp only [term, limTerm, hEq, ↓reduceIte]; exact tendsto_const_nhds
        · simp only [term, limTerm, hEq, ↓reduceIte]
          by_cases hlam : lam ∈ specW W
          · have hgap : 0 < aStar - w * graphonAmplification β lam :=
              sub_pos.mpr (mul_lt_mul_of_pos_left (hamp_strict lam hlam hEq) hw_pos)
            have hnum_t : Filter.Tendsto (fun C_B ↦ μ C_B - aStar) Filter.atTop (𝓝 0) := by
              simpa only [sub_self] using hμ_tendsto.sub (tendsto_const_nhds (x := aStar))
            have hden_t : Filter.Tendsto
                (fun C_B ↦ μ C_B - w * graphonAmplification β lam)
                Filter.atTop (𝓝 (aStar - w * graphonAmplification β lam)) :=
              hμ_tendsto.sub (tendsto_const_nhds (x := w * graphonAmplification β lam))
            have hdiv_t : Filter.Tendsto
                (fun C_B ↦ w * graphonAmplification β lam /
                  (μ C_B - w * graphonAmplification β lam))
                Filter.atTop
                (𝓝 (w * graphonAmplification β lam / (aStar - w * graphonAmplification β lam))) :=
              (tendsto_const_nhds (x := w * graphonAmplification β lam)).div hden_t hgap.ne'
            have hfrac : Filter.Tendsto
                (fun C_B ↦ (μ C_B - aStar) * (w * graphonAmplification β lam /
                  (μ C_B - w * graphonAmplification β lam))) Filter.atTop (𝓝 0) := by
              simpa only [zero_mul] using hnum_t.mul hdiv_t
            simpa only [zero_pow two_ne_zero, zero_mul] using (hfrac.pow 2).mul tendsto_const_nhds
          · simp only [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W fp hlam, mul_zero]
            exact tendsto_const_nhds
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with C_B hCB_pos lam
        obtain ⟨hμ_gt, _⟩ := hμ_spec C_B hCB_pos
        by_cases hEq : lam = lamStar
        · simp only [term, hEq, ↓reduceIte, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W fp _)),
            le_refl]
        · simp only [term, hEq, ↓reduceIte]
          by_cases hlam : lam ∈ specW W
          · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
              (graphonEigenspaceEnergy_nonneg W fp lam))]
            refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W fp lam)
            have ha_pos : 0 < w * graphonAmplification β lam :=
              mul_pos hw_pos (graphonAmplification_pos hSpec hlam)
            have ha_lt : w * graphonAmplification β lam < aStar :=
              mul_lt_mul_of_pos_left (hamp_strict lam hlam hEq) hw_pos
            have hd1 : 0 < μ C_B - aStar := sub_pos.mpr (hμ_gt lamStar hlam_mem)
            have hd2 : 0 < μ C_B - w * graphonAmplification β lam := sub_pos.mpr (hμ_gt lam hlam)
            have hle1 : (μ C_B - aStar) * (w * graphonAmplification β lam /
                (μ C_B - w * graphonAmplification β lam)) ≤ aStar := by
              rw [mul_div_assoc', div_le_iff₀ hd2]; nlinarith
            exact pow_le_pow_left₀ (mul_nonneg hd1.le (div_nonneg ha_pos.le hd2.le)) hle1 2
          · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W fp hlam, mul_zero,
              mul_zero, norm_zero]
    have hlim_eq : ∑' lam : ℝ, limTerm lam = aStar ^ 2 * cStar ^ 2 := by
      rw [tsum_eq_single lamStar (fun lam hne ↦ by simp only [limTerm, hne, ↓reduceIte])]
      simp only [limTerm, ↓reduceIte, hEp_star]
    rw [hlim_eq] at htsum_tendsto
    have hsqrt_tendsto : Filter.Tendsto
        (fun C_B ↦ Real.sqrt ((aStar ^ 2 * cStar ^ 2) / (∑' lam : ℝ, term C_B lam)))
        Filter.atTop (𝓝 1) := by
      have hdiv_t : Filter.Tendsto
          (fun C_B ↦ (aStar ^ 2 * cStar ^ 2) / (∑' lam : ℝ, term C_B lam))
          Filter.atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := aStar ^ 2 * cStar ^ 2)).div htsum_tendsto hnum_pos.ne'
        rw [div_self hnum_pos.ne'] at h; exact h
      simpa only [Real.sqrt_one] using hdiv_t.sqrt
    refine hsqrt_tendsto.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with C_B hCB_pos
    obtain ⟨hμ_gt, _⟩ := hμ_spec C_B hCB_pos
    have hd_pos : 0 < μ C_B - aStar := sub_pos.mpr (hμ_gt lamStar hlam_mem)
    have hnorm_scaled : ∑' lam : ℝ, term C_B lam = (μ C_B - aStar) ^ 2 * ‖θBarPt C_B p‖ ^ 2 := by
      rw [norm_sq_lqGraphonOptimalIntervention hSpec fp hμ_gt, lqGraphonBudgetFn_apply,
        ← tsum_mul_left]
      refine tsum_congr fun lam ↦ ?_
      by_cases hEq : lam = lamStar
      · simp only [term, hEq, ↓reduceIte]; have hd_ne : μ C_B - aStar ≠ 0 := hd_pos.ne'
        change aStar ^ 2 * graphonEigenspaceEnergy W fp lamStar =
          (μ C_B - aStar) ^ 2 * ((aStar / (μ C_B - aStar)) ^ 2 *
            graphonEigenspaceEnergy W fp lamStar)
        field_simp [hd_ne]
      · simp only [term, hEq, ↓reduceIte]; ring
    have hinner_star : ⟪θBarPt C_B p, (graphonEigenBasis W lamStar j : L2I)⟫_ℝ =
        (aStar / (μ C_B - aStar)) * cStar := by
      have hm := graphonModeCoeff_lqGraphonOptimalIntervention hSpec fp hμ_gt lamStar j
      rw [graphonModeCoeff_real_eq_inner, graphonModeCoeff_real_eq_inner,
        real_inner_comm (lqGraphonOptimalIntervention β w W fp (μ C_B)),
        real_inner_comm fp] at hm
      simpa only [smul_eq_mul] using hm
    have hBar_pos : 0 < ‖θBarPt C_B p‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, inner_zero_left] at hinner_star
      exact mul_ne_zero (div_ne_zero haStar_pos.ne' hd_pos.ne') hcStar_ne hinner_star.symm
    have hcos_sq : (cosineSimilarity (θBarPt C_B p) (graphonEigenBasis W lamStar j : L2I)) ^ 2 =
        (aStar ^ 2 * cStar ^ 2) / (∑' lam : ℝ, term C_B lam) := by
      change (InnerProductSpace.cosineSimilarity (θBarPt C_B p)
        (graphonEigenBasis W lamStar j : L2I)) ^ 2 = _
      rw [InnerProductSpace.cosineSimilarity_def, hinner_star,
        (orthonormal_graphonEigenBasis W lamStar).norm_eq_one j, mul_one, hnorm_scaled]
      have hd_ne : μ C_B - aStar ≠ 0 := hd_pos.ne'; have hb_ne : ‖θBarPt C_B p‖ ≠ 0 := hBar_pos.ne'
      field_simp [hd_ne, hb_ne]
    rw [← hcos_sq, Real.sqrt_sq_eq_abs]
  refine ⟨θBar, μ, θBarPt, fun C_B hCB ↦ ?_, hμ_tendsto, hcos_pt, fun C_seq hC_pos hC_top ↦ ?_⟩
  · obtain ⟨hμ_gt, hμ_eq⟩ := hμ_spec C_B hCB
    exact ⟨isOptimalGraphonIntervention_lqGraphonOptimalIntervention β Pext W θ C_B w_tilde (μ C_B)
        hSpec (hExt C_B) hθ_ne hμ_gt hμ_eq,
      fun θ' hθ' ↦ eq_lqGraphonOptimalIntervention_of_isOptimal β Pext W θ θ' C_B w_tilde (μ C_B)
        hSpec (hExt C_B) hθ_ne hμ_gt hμ_eq hθ',
      hμ_gt, hμ_eq, evalGraphonAction_lqGraphonOptimalIntervention_ae hSpec θ hμ_gt⟩
  · have hae_eq : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ n : ℕ,
        θBarPt (C_seq n) p = evalGraphonAction W (θBar (C_seq n)) p :=
      ae_all_iff.mpr fun n ↦
        evalGraphonAction_lqGraphonOptimalIntervention_ae hSpec θ (hμ_spec (C_seq n) (hC_pos n)).1
    filter_upwards [hcos_pt, hae_eq] with p hp heq j
    exact ((hp j).comp hC_top).congr fun n ↦ by simp only [Function.comp_apply, heq n]

/-- Proposition 4.14 (ii) (`prop:convergence-graphon`, strategic complements $\beta > 0$): if
$\tilde w > -1/2$ and the largest eigenvalue $\lambda_1$ of $\boldsymbol{W}$ has multiplicity $1$,
then as $C_B \to \infty$, $\mu(C_B) \to w \alpha_{\lambda_1}$ and
$|\rho(\bar\theta, e_{\lambda_1, 1})| \to 1$, $\mathbb{P} \otimes dt$-a.e. -/
theorem prop_convergence_graphon_large_budget_complements
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde lam₁ : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hβ : 0 < β) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hP : AssumptionExternalityGraphonEq β Pext W w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam₁_mem : lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hlam₁_max : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ lam₁)
    (hlam₁_mult : graphonMultiplicity W lam₁ = 1) :
    LargeBudgetGraphonAlignment β Pext W θ w_tilde lam₁ :=
  prop_convergence_graphon_large_budget_core ℱ P T β Pext W θ w_tilde lam₁ hpos hw hSpec hP
    hNonzero hlam₁_mem hlam₁_mult fun mu hmu hne ↦
      graphonAmplification_lt_of_mul_lt hSpec hmu hlam₁_mem
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hlam₁_max mu hmu) hne) hβ)

/-- Proposition 4.14 (ii) (`prop:convergence-graphon`, strategic substitutes $\beta < 0$): if
$\tilde w > -1/2$ and the smallest eigenvalue $\lambda_s$ of $\boldsymbol{W}$ has multiplicity $1$,
then as $C_B \to \infty$, $\mu(C_B) \to w \alpha_{\lambda_s}$ and
$|\rho(\bar\theta, e_{\lambda_s, 1})| \to 1$, $\mathbb{P} \otimes dt$-a.e. -/
theorem prop_convergence_graphon_large_budget_substitutes
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (w_tilde lam_s : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hβ : β < 0) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hP : AssumptionExternalityGraphonEq β Pext W w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam_s_mem : lam_s ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hlam_s_min : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam_s ≤ mu)
    (hlam_s_mult : graphonMultiplicity W lam_s = 1) :
    LargeBudgetGraphonAlignment β Pext W θ w_tilde lam_s :=
  prop_convergence_graphon_large_budget_core ℱ P T β Pext W θ w_tilde lam_s hpos hw hSpec hP
    hNonzero hlam_s_mem hlam_s_mult fun mu hmu hne ↦
      graphonAmplification_lt_of_mul_lt hSpec hmu hlam_s_mem
        (mul_lt_mul_of_neg_left (lt_of_le_of_ne (hlam_s_min mu hmu) (Ne.symm hne)) hβ)

end PropConvergenceGraphon

/-! ### 4. Counterexample to Proposition 4.14 (ii) when $\tilde w < -1/2$ -/

section CounterexampleNegW

private theorem nonempty_graphonEigenIndex_of_ne_bot {W : GraphonSpace} {lam : ℝ}
    (hne : graphonEigenspace W lam ≠ ⊥) : Nonempty (GraphonEigenIndex W lam) := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  exact hne <| (Submodule.eq_bot_iff _).mpr fun f hf ↦ congrArg Subtype.val
    (((show (fun j : GraphonEigenIndex W lam ↦ ((graphonEigenBasis W lam).repr ⟨f, hf⟩ j) •
      graphonEigenBasis W lam j) = fun _ ↦ 0 from funext fun j ↦ False.elim (hempty.false j)) ▸
      (graphonEigenBasis W lam).hasSum_repr ⟨f, hf⟩).unique hasSum_zero)

private theorem abs_cosineSimilarity_lt_one_of_orth_nonzero {f e₁ e₀ : L2I}
    (he₁ : ‖e₁‖ = 1) (he₀ : ‖e₀‖ = 1) (horth : ⟪e₁, e₀⟫_ℝ = 0) (hf₀ : ⟪f, e₀⟫_ℝ ≠ 0) :
    |cosineSimilarity f e₁| < 1 := by
  set a := ⟪f, e₁⟫_ℝ; set b := ⟪f, e₀⟫_ℝ
  have hpyth : a ^ 2 + b ^ 2 ≤ ‖f‖ ^ 2 := by
    have hnn : 0 ≤ ‖f - (a • e₁ + b • e₀)‖ ^ 2 := sq_nonneg _
    have hnorm_ab : ‖a • e₁ + b • e₀‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁, he₀,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
      ring
    have hinner_ab : ⟪f, a • e₁ + b • e₀⟫_ℝ = a ^ 2 + b ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [norm_sub_sq_real, hnorm_ab, hinner_ab] at hnn; linarith
  have hb_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hf₀
  have hlt_sq : a ^ 2 < ‖f‖ ^ 2 := by linarith
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hlt_sq; linarith [sq_nonneg a]
  change |InnerProductSpace.cosineSimilarity f e₁| < 1
  rw [InnerProductSpace.cosineSimilarity_def, he₁, mul_one, abs_div, abs_of_pos hf_pos,
    div_lt_one hf_pos]
  nlinarith [sq_abs a, abs_nonneg a]

/-- Counterexample showing that Proposition 4.14 (ii) (`LargeBudgetGraphonAlignment`) fails when
$\tilde w < -1/2$: on `W = Graphon.const volume 1`, `β = 1 / 2`, `w_tilde = -1` (so
`w = -1 / 2 < 0`), and `Pext z t = -‖t + (1 / 2) • z‖ ^ 2`, every other hypothesis of
`prop_convergence_graphon_large_budget_complements` holds, yet for every $C_B \ge \|\theta\|^2$ the
externality budget assumption fails, $-\theta$ is the unique optimal intervention, its a.e.
alignment $|\rho(-\theta, e_{1, 1})|$ is constant and strictly less than $1$, and
`LargeBudgetGraphonAlignment` fails. -/
theorem counterexample_prop_convergence_graphon_large_budget_neg_w :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ :=
      fun z t ↦ -(‖t + (1 / 2 : ℝ) • z‖ ^ 2)
    ∃ θ : ActionProfileSpace ℱ P T,
      0 < progDomainMeasure ℱ P T Set.univ ∧ (0 : ℝ) < 1 / 2 ∧ (-1 : ℝ) < -(1 / 2 : ℝ) ∧
      AssumptionSpectralRadiusGraphon (1 / 2) W ∧
      AssumptionExternalityGraphonEq (1 / 2) Pext W (-1) ∧
      AssumptionGraphonNonzeroProj ℱ P T W θ ∧
      (1 : ℝ) ∈ spectrum ℝ (graphonOp W.toSymmKernel) ∧
      (∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≤ 1) ∧
      graphonMultiplicity W 1 = 1 ∧
      (∀ C_B : ℝ, ‖θ‖ ^ 2 ≤ C_B →
        ¬ AssumptionExternalityGraphon (1 / 2) Pext W θ C_B (-1) ∧
        IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) θ
          W.toSymmKernel C_B (-θ) ∧
        (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) θ
          W.toSymmKernel C_B θ' → θ' = -θ)) ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W 1,
        |cosineSimilarity (evalGraphonAction W (-θ) p)
          (graphonEigenBasis W 1 j : Lp ℝ 2 (volume : Measure unitInterval))| < 1) ∧
      ¬ LargeBudgetGraphonAlignment (1 / 2) Pext W θ (-1) 1 := by
  intro ℱ P T W Pext
  obtain ⟨θ, hpos, _, hSpec, _, _, hNonzero⟩ := witness_thm_lq_graphon
  have hP : AssumptionExternalityGraphonEq (1 / 2) Pext W (-1) := by
    rw [assumptionExternalityGraphonEq_iff]; intro θ' a hfix
    have hae : (fun x : unitInterval ↦ Pext (graphonActionOp W.toSymmKernel a x) (θ' x)) =ᵐ[volume]
        fun x : unitInterval ↦ -(‖a x‖ ^ 2) := by
      filter_upwards [Lp.ext_iff.mp hfix,
        Lp.coeFn_add θ' ((1 / 2 : ℝ) • graphonActionOp W.toSymmKernel a),
        Lp.coeFn_smul (1 / 2 : ℝ) (graphonActionOp W.toSymmKernel a)] with x hx hadd hsmul
      dsimp only [Pext]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply] at hx; rw [← hx]
    have hint_sq : Integrable (fun x : unitInterval ↦ ‖a x‖ ^ 2) volume :=
      ((Lp.memLp a).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
    refine ⟨hint_sq.neg.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_neg]
    have hsq : ∫ x : unitInterval, ‖a x‖ ^ 2 ∂volume = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (a x)).symm)
    rw [hsq]; ring
  have h1_mult : graphonMultiplicity W 1 = 1 := witness_graphonEigenspace_const_one.2.1
  have h1_mem : (1 : ℝ) ∈ specW W := mem_spectrum_of_multiplicity_one h1_mult
  have h1_max : ∀ mu ∈ specW W, mu ≤ 1 := fun mu hmu ↦ by
    have : Nontrivial L2I := nontrivial_lp_unitInterval
    have : NormOneClass (L2I →L[ℝ] L2I) := ⟨ContinuousLinearMap.norm_id⟩
    exact (le_abs_self mu).trans
      ((spectrum.norm_le_norm_of_mem hmu).trans (norm_kernelIntegralCLM_graphon_le_one W))
  have hwelfare_eq : ∀ (θHat a : ActionProfileSpace ℱ P T),
      IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) (θ + θHat)
        W.toSymmKernel a →
      graphonWelfare (lqUtility (1 / 2) Pext) W.toSymmKernel (θ + θHat) a =
        (-(1 / 2 : ℝ)) * ‖a‖ ^ 2 := fun θHat a ha ↦ by
    have hfix := (isGraphonNashEquilibrium_lqUtility_iff (1 / 2) Pext W (θ + θHat) a).mp ha
    have hae : (fun x : unitInterval ↦ lqUtility (1 / 2) Pext (a x)
        (graphonActionOp W.toSymmKernel a x) ((θ + θHat) x)) =ᵐ[volume]
        fun x : unitInterval ↦ (-(1 / 2 : ℝ)) * ‖a x‖ ^ 2 := by
      filter_upwards [Lp.ext_iff.mp hfix,
        Lp.coeFn_add (θ + θHat) ((1 / 2 : ℝ) • graphonActionOp W.toSymmKernel a),
        Lp.coeFn_smul (1 / 2 : ℝ) (graphonActionOp W.toSymmKernel a)] with x hx hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply] at hx
      rw [lqUtility_apply]; dsimp only [Pext]; rw [← hx, real_inner_self_eq_norm_sq]; ring
    have hsq : ∫ x : unitInterval, ‖a x‖ ^ 2 ∂volume = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (a x)).symm)
    rw [graphonWelfare_def, integral_congr_ae hae, integral_const_mul, hsq]
  have h0_eq : IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext)
      (θ + (-θ)) W.toSymmKernel (0 : ActionProfileSpace ℱ P T) := by
    rw [isGraphonNashEquilibrium_lqUtility_iff, add_neg_cancel, map_zero, smul_zero, add_zero]
  have hOpt : ∀ C_B : ℝ, ‖θ‖ ^ 2 ≤ C_B →
      ¬ AssumptionExternalityGraphon (1 / 2) Pext W θ C_B (-1) ∧
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) θ
        W.toSymmKernel C_B (-θ) ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) θ
        W.toSymmKernel C_B θ' → θ' = -θ) := fun C_B hCB ↦ by
    have hnotExt : ¬ AssumptionExternalityGraphon (1 / 2) Pext W θ C_B (-1) := fun h ↦ by
      rcases ((assumptionExternalityGraphon_def _ _ _ _ _ _).mp h).2 with ⟨_, hgt⟩ | hgt <;>
        linarith
    have hneg_opt : IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (1 / 2) Pext) θ
        W.toSymmKernel C_B (-θ) := by
      rw [isOptimalGraphonIntervention_iff]
      refine ⟨by rw [norm_neg]; exact hCB, 0, h0_eq, fun θHat _ aHat haHat ↦ ?_⟩
      rw [hwelfare_eq θHat aHat haHat, hwelfare_eq (-θ) 0 h0_eq, norm_zero, zero_pow two_ne_zero,
        mul_zero]
      nlinarith [sq_nonneg ‖aHat‖]
    refine ⟨hnotExt, hneg_opt, fun θ' hθ' ↦ ?_⟩
    rcases (isOptimalGraphonIntervention_iff _ _ _ _ _ _).mp hθ' with ⟨_, a', ha', hdom⟩
    have hge := hdom (-θ) (by rw [norm_neg]; exact hCB) 0 h0_eq
    rw [hwelfare_eq θ' a' ha', hwelfare_eq (-θ) 0 h0_eq, norm_zero, zero_pow two_ne_zero,
      mul_zero] at hge
    have ha'_zero : a' = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a'‖]))
    have hfix' := (isGraphonNashEquilibrium_lqUtility_iff (1 / 2) Pext W (θ + θ') a').mp ha'
    rw [ha'_zero, map_zero, smul_zero, add_zero] at hfix'
    exact eq_neg_of_add_eq_zero_right hfix'.symm
  have hk₀_nonempty : Nonempty (GraphonEigenIndex W 0) := by
    refine nonempty_graphonEigenIndex_of_ne_bot fun hbot ↦ ?_
    set v₀ : L2I := stepProfile ![(1 : ℝ), -1]
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖v₀‖ ^ 2 = 1 := by simp only [v₀, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
      rw [h0, norm_zero] at h1; norm_num at h1
    have hv₀_mem : v₀ ∈ graphonEigenspace W 0 := by
      rw [mem_graphonEigenspace_iff, graphonOp_const_one_apply, zero_smul]
      have hint : ∫ y : unitInterval, v₀ y ∂volume = 0 := by
        set u : L2I := Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
        have hinner : ⟪u, v₀⟫_ℝ = 0 := by
          have hu_step : u = stepProfile ![(1 : ℝ), 1] := Lp.ext <| by
            filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ),
              coeFn_stepProfile ![(1 : ℝ), 1]] with x hx1 hx2
            rw [hx1, hx2, Function.const_apply]
            generalize TauCeti.unitInterval.cellFin 2 x = i; fin_cases i <;> rfl
          rw [hu_step, inner_stepProfile, Fin.sum_univ_two]; norm_num
        rw [MeasureTheory.L2.inner_def] at hinner
        have hae : (fun y : unitInterval ↦ ⟪u y, v₀ y⟫_ℝ) =ᵐ[volume] fun y ↦ v₀ y :=
          (Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)).mono fun y hy ↦ by
            dsimp only; rw [hy, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
        rwa [integral_congr_ae hae] at hinner
      rw [hint]
      exact Lp.ext <| (Lp.coeFn_const 2 (volume : Measure unitInterval) (0 : ℝ)).trans
        (Lp.coeFn_zero ℝ 2 (volume : Measure unitInterval)).symm
    rw [hbot, Submodule.mem_bot] at hv₀_mem; exact hv₀_ne hv₀_mem
  obtain ⟨k₀⟩ := hk₀_nonempty
  have h0_mem : (0 : ℝ) ∈ specW W := mem_spectrum_of_totalEigenIdx W ⟨0, k₀⟩
  have hcos_lt : ∀ᵐ p ∂progDomainMeasure ℱ P T, ∀ j : GraphonEigenIndex W 1,
      |cosineSimilarity (evalGraphonAction W (-θ) p) (graphonEigenBasis W 1 j : L2I)| < 1 := by
    have hmode_neg : graphonModeCoeff (-θ) (graphonEigenBasis W 0 k₀ : L2I) =
        -graphonModeCoeff θ (graphonEigenBasis W 0 k₀ : L2I) := by
      rw [← neg_one_smul ℝ θ, graphonModeCoeff_smul_left, neg_one_smul]
    have hneg_ae : ∀ᵐ p ∂progDomainMeasure ℱ P T,
        (graphonModeCoeff (-θ) (graphonEigenBasis W 0 k₀ : L2I) : ActionSpace ℱ P T) p ≠ 0 := by
      filter_upwards
        [hmode_neg ▸ Lp.coeFn_neg (graphonModeCoeff θ (graphonEigenBasis W 0 k₀ : L2I)),
          ((assumptionGraphonNonzeroProj_def ℱ P T W θ) ▸ hNonzero) 0 h0_mem k₀] with p hp hne
      rw [hp, Pi.neg_apply]; exact neg_ne_zero.mpr hne
    filter_upwards [inner_evalGraphonAction_graphonEigenBasis_ae ℱ P T W (-θ), hneg_ae]
      with p hp hp0 j
    exact abs_cosineSimilarity_lt_one_of_orth_nonzero
      ((orthonormal_graphonEigenBasis W 1).norm_eq_one j)
      ((orthonormal_graphonEigenBasis W 0).norm_eq_one k₀)
      (inner_graphonEigenBasis_eq_zero_of_ne one_ne_zero j k₀)
      (by rw [hp 0 k₀]; exact hp0)
  have hNotAlign : ¬ LargeBudgetGraphonAlignment (1 / 2) Pext W θ (-1) 1 := by
    rintro ⟨θBar, μ, θBarPt, hsol, _, _, hseq⟩
    obtain ⟨j₁⟩ := nonempty_graphonEigenIndex_of_multiplicity_one h1_mult
    set C_seq : ℕ → ℝ := fun n ↦ ‖θ‖ ^ 2 + (n : ℝ) + 1
    have hC_pos : ∀ n : ℕ, 0 < C_seq n := fun n ↦ by positivity
    have hC_top : Filter.Tendsto C_seq Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp only [C_seq]; nlinarith [sq_nonneg ‖θ‖]
    have hbar_eq : ∀ n : ℕ, θBar (C_seq n) = -θ := fun n ↦
      (hOpt (C_seq n) (by dsimp only [C_seq]; linarith [Nat.cast_nonneg (α := ℝ) n])).2.2
        (θBar (C_seq n)) (hsol (C_seq n) (hC_pos n)).1
    have hcontra : ∀ᵐ _ ∂progDomainMeasure ℱ P T, False := by
      filter_upwards [hcos_lt, hseq C_seq hC_pos hC_top] with p hlt hlim
      have hconst : Filter.Tendsto
          (fun _ : ℕ ↦ |cosineSimilarity (evalGraphonAction W (-θ) p)
            (graphonEigenBasis W 1 j₁ : L2I)|) Filter.atTop (𝓝 1) :=
        (hlim j₁).congr fun n ↦ by rw [hbar_eq n]
      have heq1 : |cosineSimilarity (evalGraphonAction W (-θ) p)
          (graphonEigenBasis W 1 j₁ : L2I)| = 1 :=
        tendsto_nhds_unique tendsto_const_nhds hconst
      linarith [hlt j₁]
    exact hpos.ne' (by simpa [ae_iff] using hcontra)
  exact ⟨θ, hpos, by norm_num, by norm_num, hSpec, hP, hNonzero, h1_mem, h1_max, h1_mult, hOpt,
    hcos_lt, hNotAlign⟩

end CounterexampleNegW

end Papers.arxiv_2507_00561

end
