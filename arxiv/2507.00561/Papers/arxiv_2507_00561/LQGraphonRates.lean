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

public import Papers.arxiv_2507_00561.LQGraphonAsymptotics

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Convergence Rates, Counterexamples, and Witnesses for LQ Graphon Interventions

Formalizes Proposition 4.16 (`prop:convergence-rate-graphon`) from Section 4.2 of Neuman and
Tuschmann, *Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), together with the
counterexamples to the literal upper-eigenvalue spectral condition and the literal pointwise-norm
cosine similarity inequality, and concrete non-vacuity witnesses for both strategic complements
($\beta > 0$) and strategic substitutes ($\beta < 0$), under standard Lean axioms without `sorry`.

## Main definitions

- `pointwiseNormProfile`: pointwise Hilbert-space norm $x \mapsto \|f(x)\|_H \in L^2([0, 1];
  \mathbb{R})$.

## Main results

- `prop_convergence_rate_graphon_complements` / `prop_convergence_rate_graphon_substitutes`:
  quantitative welfare ratio $T_{\mathrm{opt}} / T_{\mathrm{sim}} < 1 + \delta$ and cosine
  similarity bound $\rho(\bar\theta, \theta_{\mathrm{sim}}) > \sqrt{1 - \delta}$
  (Proposition 4.16, `prop:convergence-rate-graphon`).
- `counterexample_literal_assum_spectral_radius_graphon`: counterexample showing that the literal
  upper-eigenvalue condition $\beta \lambda_1(\boldsymbol{W}) < 1$ fails when $\beta < 0$.
- `counterexample_literal_prop_convergence_rate_norm_cosine`: counterexample showing that the
  literal pointwise-norm cosine bound $\rho(\|\bar\theta\|_{\mathcal{A}}, c^- e_{\lambda_s, 1})
  > \sqrt{1 - \delta}$ in Proposition 4.16 fails while the repaired profile-space bound holds.
- `witness_prop_convergence_graphon_complements` / `witness_prop_convergence_graphon_substitutes`:
  concrete non-vacuity witnesses instantiating all hypotheses in both regimes.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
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

private theorem graphonAmplification_le_of_mul_le {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) {lam₁ lam₂ : ℝ}
    (h1 : lam₁ ∈ specW W) (h2 : lam₂ ∈ specW W) (hle : β * lam₁ ≤ β * lam₂) :
    graphonAmplification β lam₁ ≤ graphonAmplification β lam₂ :=
  (eq_or_lt_of_le hle).elim (fun h ↦ by simp only [graphonAmplification_def, h, le_refl])
    fun h ↦ (graphonAmplification_lt_of_mul_lt hSpec h1 h2 h).le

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

private theorem graphonModeCoeff_modeProfile_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) (e₁ e₂ : L2I) :
    graphonModeCoeff (modeProfile c e₁) e₂ = ⟪e₂, e₁⟫_ℝ • c :=
  ext_inner_left ℝ fun _ ↦ by
    rw [← inner_modeProfile_right, inner_modeProfile, real_inner_smul_right]

/-! ### 2. Proposition 4.16 (`prop:convergence-rate-graphon`) -/

section PropConvergenceRateGraphon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem norm_sq_lqGraphonEquilibrium_eq_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β : ℝ} {W : GraphonSpace}
    (hSpec : AssumptionSpectralRadiusGraphon β W) (u : L2H H) :
    ‖lqGraphonEquilibrium β W u‖ ^ 2 =
      ∑' lam : ℝ, graphonAmplification β lam * graphonEigenspaceEnergy W u lam := by
  rw [← tsum_graphonEigenspaceEnergy_eq_norm_sq W (lqGraphonEquilibrium β W u)]
  refine tsum_congr fun lam ↦ ?_
  rw [graphonEigenspaceEnergy_def, graphonEigenspaceEnergy_def, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by
    rw [graphonModeCoeff_lqGraphonEquilibrium hSpec u lam j, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, graphonAmplification_def]

private theorem prop_convergence_rate_graphon_cosine
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β w : ℝ) (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T)
    (C_B lamStar μ δ q : ℝ)
    (hCB : 0 < C_B) (hw_pos : 0 < w)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hlam_mem : lamStar ∈ specW W) (hlam_mult : graphonMultiplicity W lamStar = 1)
    (hμ_gt : ∀ lam ∈ specW W, w * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β w W θ μ = C_B)
    (j₁ : GraphonEigenIndex W lamStar)
    (hc₁_ne : graphonModeCoeff θ (graphonEigenBasis W lamStar j₁ : L2I) ≠ 0)
    (hr_lt_q : ∀ lam ∈ specW W, lam ≠ lamStar →
      w * graphonAmplification β lam / (μ - w * graphonAmplification β lam) < q)
    (h2q : 2 * ‖θ‖ ^ 2 * q ^ 2 < δ * C_B) :
    Real.sqrt (1 - δ) <
      cosineSimilarity (lqGraphonOptimalIntervention β w W θ μ)
        (simpleGraphonIntervention C_B W θ lamStar j₁) := by
  set θBar := lqGraphonOptimalIntervention β w W θ μ
  set θSim := simpleGraphonIntervention C_B W θ lamStar j₁
  set e₁ : L2I := (graphonEigenBasis W lamStar j₁ : L2I)
  set c₁ : ActionSpace ℱ P T := graphonModeCoeff θ e₁
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁_ne
  set E₁ : ℝ := graphonEigenspaceEnergy W θ lamStar
  have hE₁_eq : E₁ = ‖c₁‖ ^ 2 :=
    graphonEigenspaceEnergy_eq_single_of_multiplicity_one θ hlam_mult j₁
  set zs : ℝ := Real.sqrt C_B / ‖c₁‖
  set r : ℝ → ℝ := fun lam ↦ w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)
  have hr_pos : ∀ lam ∈ specW W, 0 < r lam := fun lam hlam ↦
    div_pos (mul_pos hw_pos (graphonAmplification_pos hSpec hlam)) (sub_pos.mpr (hμ_gt lam hlam))
  have hsim_mp : θSim = modeProfile (zs • c₁) e₁ := by
    rw [show θSim = simpleGraphonIntervention C_B W θ lamStar j₁ from rfl,
      simpleGraphonIntervention_def, simpleInterventionScaleProcess_def,
      scalarProfileFromProcess_def, modeProfile_def]
  have hcos_eq : cosineSimilarity θBar θSim = r lamStar * ‖c₁‖ / Real.sqrt C_B := by
    have hinner : ⟪θBar, θSim⟫_ℝ = Real.sqrt C_B * (r lamStar * ‖c₁‖) := by
      rw [real_inner_comm, hsim_mp, inner_modeProfile_right,
        graphonModeCoeff_lqGraphonOptimalIntervention hSpec θ hμ_gt lamStar j₁,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change zs * (r lamStar * ‖c₁‖ ^ 2) = Real.sqrt C_B * (r lamStar * ‖c₁‖)
      simp only [zs]; field_simp [hc₁_pos.ne']
    have hnorm_bar : ‖θBar‖ = Real.sqrt C_B := by
      rw [← Real.sqrt_sq (norm_nonneg θBar),
        norm_sq_lqGraphonOptimalIntervention hSpec θ hμ_gt, hμ_eq]
    have hnorm_sim : ‖θSim‖ = Real.sqrt C_B := by
      rw [← Real.sqrt_sq (norm_nonneg θSim),
        norm_sq_simpleGraphonIntervention hCB.le θ j₁ hc₁_ne]
    change InnerProductSpace.cosineSimilarity θBar θSim = _
    rw [InnerProductSpace.cosineSimilarity_def, hinner, hnorm_bar, hnorm_sim]
    have hsqC_ne : Real.sqrt C_B ≠ 0 := (Real.sqrt_pos.mpr hCB).ne'
    field_simp [hsqC_ne]
  have hcos_pos : 0 < cosineSimilarity θBar θSim := by
    rw [hcos_eq]; exact div_pos (mul_pos (hr_pos lamStar hlam_mem) hc₁_pos) (Real.sqrt_pos.mpr hCB)
  by_cases hδ1 : 1 ≤ δ
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; exact hcos_pos
  · have h1mδ : 0 < 1 - δ := sub_pos.mpr (not_le.mp hδ1)
    have hsq_gt : 1 - δ < (cosineSimilarity θBar θSim) ^ 2 := by
      rw [hcos_eq, div_pow, mul_pow, Real.sq_sqrt hCB.le, ← hE₁_eq, lt_div_iff₀ hCB]
      let tail : ℝ → ℝ := fun lam ↦
        if lam = lamStar then 0 else r lam ^ 2 * graphonEigenspaceEnergy W θ lam
      have hsumm_tail : Summable tail :=
        Summable.of_nonneg_of_le
          (fun lam ↦ by
            by_cases h : lam = lamStar
            · simp only [tail, h, ↓reduceIte, le_refl]
            · simp only [tail, h, ↓reduceIte]
              exact mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ lam))
          (fun lam ↦ by
            by_cases h : lam = lamStar
            · simp only [tail, h, ↓reduceIte]
              exact mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _)
            · simp only [tail, h, ↓reduceIte, r, le_refl])
          (summable_lqGraphonBudgetFn_terms hSpec θ hμ_gt)
      have hsplit : r lamStar ^ 2 * E₁ + ∑' lam : ℝ, tail lam = C_B := by
        rw [← hμ_eq, lqGraphonBudgetFn_apply]
        have hsingle : r lamStar ^ 2 * E₁ =
            ∑' lam : ℝ, if lam = lamStar then r lamStar ^ 2 * E₁ else 0 := by
          rw [tsum_eq_single lamStar (fun b hne ↦ by simp only [hne, ↓reduceIte])]
          simp only [↓reduceIte]
        have hsumm_single :
            Summable (fun lam : ℝ ↦ if lam = lamStar then r lamStar ^ 2 * E₁ else 0) :=
          summable_of_ne_finset_zero (s := {lamStar}) fun lam hlam ↦ by
            simp only [Finset.mem_singleton] at hlam; simp only [hlam, ↓reduceIte]
        rw [hsingle, ← hsumm_single.tsum_add hsumm_tail]
        refine tsum_congr fun lam ↦ ?_
        by_cases h : lam = lamStar
        · subst h; simp only [tail, ↓reduceIte, add_zero, E₁, r]
        · simp only [tail, h, ↓reduceIte, zero_add, r]
      have htail_le : ∑' lam : ℝ, tail lam ≤ q ^ 2 * ‖θ‖ ^ 2 := by
        have hle := hsumm_tail.tsum_le_tsum (fun lam ↦ ?_)
          ((summable_graphonEigenspaceEnergy W θ).mul_left (q ^ 2))
        · rw [tsum_mul_left, tsum_graphonEigenspaceEnergy_eq_norm_sq W θ] at hle; exact hle
        · by_cases h : lam = lamStar
          · simp only [tail, h, ↓reduceIte]
            exact mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _)
          · simp only [tail, h, ↓reduceIte]
            by_cases hlam : lam ∈ specW W
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hr_pos lam hlam).le (hr_lt_q lam hlam h).le 2)
                (graphonEigenspaceEnergy_nonneg W θ lam)
            · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam, mul_zero,
                mul_zero]
      nlinarith [sq_nonneg q, sq_nonneg ‖θ‖]
    rw [← Real.sqrt_sq hcos_pos.le]; exact Real.sqrt_lt_sqrt h1mδ.le hsq_gt

private theorem prop_convergence_rate_graphon_welfare
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T)
    (C_B w_tilde lamStar lamSecond μ δ : ℝ)
    (hCB : 0 < C_B) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hP : AssumptionExternalityGraphonEq β Pext W w_tilde)
    (hlam_mem : lamStar ∈ specW W) (hlam_mult : graphonMultiplicity W lamStar = 1)
    (hlam2_mem : lamSecond ∈ specW W)
    (hamp_lt : graphonAmplification β lamSecond < graphonAmplification β lamStar)
    (hamp_second : ∀ mu ∈ specW W, mu ≠ lamStar →
      graphonAmplification β mu ≤ graphonAmplification β lamSecond)
    (hδ : 0 < δ)
    (hμ_gt : ∀ lam ∈ specW W, (w_tilde + 1 / 2) * graphonAmplification β lam < μ)
    (hμ_eq : lqGraphonBudgetFn β (w_tilde + 1 / 2) W θ μ = C_B)
    (j₁ : GraphonEigenIndex W lamStar)
    (hc₁_ne : graphonModeCoeff θ (graphonEigenBasis W lamStar j₁ : L2I) ≠ 0)
    (hr_lt_q : ∀ lam ∈ specW W, lam ≠ lamStar →
      (w_tilde + 1 / 2) * graphonAmplification β lam /
        (μ - (w_tilde + 1 / 2) * graphonAmplification β lam) <
      graphonAmplification β lamSecond /
        (graphonAmplification β lamStar - graphonAmplification β lamSecond))
    (h2q : 2 * ‖θ‖ ^ 2 *
      (graphonAmplification β lamSecond /
        (graphonAmplification β lamStar - graphonAmplification β lamSecond)) ^ 2 < δ * C_B) :
    let w := w_tilde + 1 / 2
    let θBar := lqGraphonOptimalIntervention β w W θ μ
    let θSim := simpleGraphonIntervention C_B W θ lamStar j₁
    let T_opt := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θBar)
      (lqGraphonEquilibrium β W (θ + θBar))
    let T_sim := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θSim)
      (lqGraphonEquilibrium β W (θ + θSim))
    0 < T_sim ∧ T_opt / T_sim < 1 + δ := by
  intro w θBar θSim T_opt T_sim
  have hw_pos : 0 < w := by dsimp only [w]; linarith
  set α₁ := graphonAmplification β lamStar; set α₂ := graphonAmplification β lamSecond
  have hα₁_pos : 0 < α₁ := graphonAmplification_pos hSpec hlam_mem
  have hα₂_pos : 0 < α₂ := graphonAmplification_pos hSpec hlam2_mem
  have hgap_pos : 0 < α₁ - α₂ := sub_pos.mpr hamp_lt
  set q := α₂ / (α₁ - α₂)
  set r : ℝ → ℝ := fun lam ↦ w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)
  have hr_pos : ∀ lam ∈ specW W, 0 < r lam := fun lam hlam ↦
    div_pos (mul_pos hw_pos (graphonAmplification_pos hSpec hlam)) (sub_pos.mpr (hμ_gt lam hlam))
  set e₁ : L2I := (graphonEigenBasis W lamStar j₁ : L2I)
  set c₁ : ActionSpace ℱ P T := graphonModeCoeff θ e₁
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁_ne
  set E₁ : ℝ := graphonEigenspaceEnergy W θ lamStar
  have hE₁_eq : E₁ = ‖c₁‖ ^ 2 :=
    graphonEigenspaceEnergy_eq_single_of_multiplicity_one θ hlam_mult j₁
  have hE₁_pos : 0 < E₁ := hE₁_eq ▸ sq_pos_of_pos hc₁_pos
  set zs : ℝ := Real.sqrt C_B / ‖c₁‖
  have hzs_pos : 0 < zs := div_pos (Real.sqrt_pos.mpr hCB) hc₁_pos
  have hzs_sq : zs ^ 2 * E₁ = C_B := by
    rw [hE₁_eq]; simp only [zs, div_pow, Real.sq_sqrt hCB.le]
    exact div_mul_cancel₀ C_B (sq_pos_of_pos hc₁_pos).ne'
  have hr₁_le_zs : r lamStar ≤ zs := by
    have hr₁_sq_le : r lamStar ^ 2 * E₁ ≤ C_B := by
      rw [← hμ_eq, lqGraphonBudgetFn_apply]
      exact (summable_lqGraphonBudgetFn_terms hSpec θ hμ_gt).le_tsum lamStar fun _ _ ↦
        mul_nonneg (sq_nonneg _) (graphonEigenspaceEnergy_nonneg W θ _)
    by_contra hgt
    linarith [mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp hgt) hzs_pos.le two_ne_zero)
      hE₁_pos]
  have hE_opt : ∀ lam : ℝ, graphonEigenspaceEnergy W (θ + θBar) lam =
      (1 + r lam) ^ 2 * graphonEigenspaceEnergy W θ lam := fun lam ↦ by
    rw [graphonEigenspaceEnergy_def, graphonEigenspaceEnergy_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [graphonModeCoeff_add_left,
      graphonModeCoeff_lqGraphonOptimalIntervention hSpec θ hμ_gt lam j]
    have hadd : graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) +
        r lam • graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) =
        (1 + r lam) • graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) := by
      rw [add_smul, one_smul]
    rw [hadd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsim_mp : θSim = modeProfile (zs • c₁) e₁ := by
    rw [show θSim = simpleGraphonIntervention C_B W θ lamStar j₁ from rfl,
      simpleGraphonIntervention_def, simpleInterventionScaleProcess_def,
      scalarProfileFromProcess_def, modeProfile_def]
  have hE_sim : ∀ lam : ℝ, graphonEigenspaceEnergy W (θ + θSim) lam =
      (if lam = lamStar then (1 + zs) ^ 2 else 1) * graphonEigenspaceEnergy W θ lam := fun lam ↦ by
    rw [graphonEigenspaceEnergy_def, graphonEigenspaceEnergy_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [graphonModeCoeff_add_left, hsim_mp, graphonModeCoeff_modeProfile_local]
    by_cases hEq : lam = lamStar
    · subst hEq
      have : Subsingleton (GraphonEigenIndex W lam) :=
        subsingleton_graphonEigenIndex_of_multiplicity_one hlam_mult
      have hj : j = j₁ := Subsingleton.elim j j₁; subst hj
      simp only [↓reduceIte, e₁, real_inner_self_eq_norm_sq,
        (orthonormal_graphonEigenBasis W lam).1 j, one_pow, one_smul, c₁]
      have hadd : graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) +
          zs • graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) =
          (1 + zs) • graphonModeCoeff θ (graphonEigenBasis W lam j : L2I) := by
        rw [add_smul, one_smul]
      rw [hadd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · simp only [hEq, ↓reduceIte, e₁, inner_graphonEigenBasis_eq_zero_of_ne hEq j j₁, zero_smul,
        add_zero, one_mul]
  have hsumm_eq : ∀ u : ActionProfileSpace ℱ P T,
      Summable fun lam : ℝ ↦ graphonAmplification β lam * graphonEigenspaceEnergy W u lam := by
    intro u; obtain ⟨M, _, hM⟩ := exists_bound_mul_graphonAmplification (1 : ℝ) hSpec
    refine Summable.of_nonneg_of_le (fun lam ↦ ?_) (fun lam ↦ ?_)
      ((summable_graphonEigenspaceEnergy W u).mul_left M)
    · by_cases hlam : lam ∈ specW W
      · exact mul_nonneg (graphonAmplification_pos hSpec hlam).le
          (graphonEigenspaceEnergy_nonneg W u lam)
      · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W u hlam, mul_zero]
    · by_cases hlam : lam ∈ specW W
      · refine mul_le_mul_of_nonneg_right ?_ (graphonEigenspaceEnergy_nonneg W u lam)
        have hm := hM lam hlam; rwa [one_mul,
          abs_of_pos (graphonAmplification_pos hSpec hlam)] at hm
      · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W u hlam, mul_zero, mul_zero]
  have hT_opt_eq : T_opt = w * ∑' lam : ℝ,
      graphonAmplification β lam * graphonEigenspaceEnergy W (θ + θBar) lam := by
    dsimp only [T_opt]
    rw [graphonWelfare_lq_eq_mul_normSq β Pext W hSpec θ w_tilde hP θBar,
      norm_sq_lqGraphonEquilibrium_eq_tsum hSpec]
  have hT_sim_eq : T_sim = w * ∑' lam : ℝ,
      graphonAmplification β lam * graphonEigenspaceEnergy W (θ + θSim) lam := by
    dsimp only [T_sim]
    rw [graphonWelfare_lq_eq_mul_normSq β Pext W hSpec θ w_tilde hP θSim,
      norm_sq_lqGraphonEquilibrium_eq_tsum hSpec]
  have hT_sim_gt : w * α₁ * C_B < T_sim := by
    rw [hT_sim_eq, mul_assoc]; refine mul_lt_mul_of_pos_left ?_ hw_pos
    have hle_sum : α₁ * (1 + zs) ^ 2 * E₁ ≤
        ∑' lam : ℝ, graphonAmplification β lam * graphonEigenspaceEnergy W (θ + θSim) lam := by
      have hterm : α₁ * (1 + zs) ^ 2 * E₁ =
          graphonAmplification β lamStar * graphonEigenspaceEnergy W (θ + θSim) lamStar := by
        rw [hE_sim lamStar]; simp only [↓reduceIte]; ring
      rw [hterm]
      exact (hsumm_eq (θ + θSim)).le_tsum lamStar fun lam _ ↦ by
        by_cases hlam : lam ∈ specW W
        · exact mul_nonneg (graphonAmplification_pos hSpec hlam).le
            (graphonEigenspaceEnergy_nonneg W (θ + θSim) lam)
        · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W (θ + θSim) hlam, mul_zero]
    have hlt_sq : zs ^ 2 < (1 + zs) ^ 2 := by nlinarith only [hzs_pos]
    have hlt_left : α₁ * C_B < α₁ * (1 + zs) ^ 2 * E₁ := by
      rw [← hzs_sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_sq hα₁_pos) hE₁_pos
    exact lt_of_lt_of_le hlt_left hle_sum
  have hT_sim_pos : 0 < T_sim := lt_trans (mul_pos (mul_pos hw_pos hα₁_pos) hCB) hT_sim_gt
  have hdiff_le : T_opt - T_sim ≤ w * (2 * α₁ * q ^ 2 * ‖θ‖ ^ 2) := by
    rw [hT_opt_eq, hT_sim_eq, ← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
    rw [← (hsumm_eq (θ + θBar)).tsum_sub (hsumm_eq (θ + θSim))]
    have hbound := ((hsumm_eq (θ + θBar)).sub (hsumm_eq (θ + θSim))).tsum_le_tsum (fun lam ↦ ?_)
      ((summable_graphonEigenspaceEnergy W θ).mul_left (2 * α₁ * q ^ 2))
    · rw [tsum_mul_left, tsum_graphonEigenspaceEnergy_eq_norm_sq W θ] at hbound; exact hbound
    · by_cases hlam : lam ∈ specW W
      · rw [hE_opt lam, hE_sim lam]
        by_cases hEq : lam = lamStar
        · subst hEq; simp only [↓reduceIte]
          have hsq : (1 + r lam) ^ 2 ≤ (1 + zs) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hr_pos lam hlam]) (by linarith only [hr₁_le_zs]) 2
          have hsub_le : α₁ * ((1 + r lam) ^ 2 * E₁) - α₁ * ((1 + zs) ^ 2 * E₁) ≤ 0 :=
            sub_nonpos.mpr
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hE₁_pos.le) hα₁_pos.le)
          exact hsub_le.trans
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα₁_pos.le) (sq_nonneg q))
              (graphonEigenspaceEnergy_nonneg W θ lam))
        · simp only [hEq, ↓reduceIte, one_mul]
          have hrl : r lam < q := hr_lt_q lam hlam hEq
          have hr_nn : 0 ≤ r lam := (hr_pos lam hlam).le
          have hα_le : graphonAmplification β lam ≤ α₂ := hamp_second lam hlam hEq
          have hfactor : graphonAmplification β lam * (r lam * (r lam + 2)) ≤ 2 * α₁ * q ^ 2 := by
            have h1 : graphonAmplification β lam * (r lam * (r lam + 2)) ≤ α₂ * (q * (q + 2)) :=
              mul_le_mul hα_le
                (mul_le_mul hrl.le (by linarith only [hrl]) (by linarith only [hr_nn])
                  (by linarith only [hr_nn, hrl]))
                (mul_nonneg hr_nn (by linarith only [hr_nn])) hα₂_pos.le
            have h2 : α₂ * (q * (q + 2)) = q ^ 2 * (2 * α₁ - α₂) := by
              simp only [q]; field_simp [hgap_pos.ne']; ring
            have h3 : q ^ 2 * (2 * α₁ - α₂) ≤ 2 * α₁ * q ^ 2 := by
              have hq2 : 0 ≤ q ^ 2 * α₂ := mul_nonneg (sq_nonneg q) hα₂_pos.le
              linarith only [hq2,
                show q ^ 2 * (2 * α₁ - α₂) = 2 * α₁ * q ^ 2 - q ^ 2 * α₂ by ring]
            exact h1.trans (h2.le.trans h3)
          have hrew : graphonAmplification β lam * ((1 + r lam) ^ 2 *
              graphonEigenspaceEnergy W θ lam) -
              graphonAmplification β lam * graphonEigenspaceEnergy W θ lam =
              (graphonAmplification β lam * (r lam * (r lam + 2))) *
                graphonEigenspaceEnergy W θ lam := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hfactor (graphonEigenspaceEnergy_nonneg W θ lam)
      · rw [graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W (θ + θBar) hlam,
          graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W (θ + θSim) hlam,
          graphonEigenspaceEnergy_eq_zero_of_notMem_spectrum W θ hlam]; simp
  refine ⟨hT_sim_pos, ?_⟩
  rw [div_lt_iff₀ hT_sim_pos]
  have hmul := mul_lt_mul_of_pos_left h2q (mul_pos hw_pos hα₁_pos)
  have h2 : w * (2 * α₁ * q ^ 2 * ‖θ‖ ^ 2) < δ * (w * α₁ * C_B) := by
    linarith only [hmul,
      show w * (2 * α₁ * q ^ 2 * ‖θ‖ ^ 2) = w * α₁ * (2 * ‖θ‖ ^ 2 * q ^ 2) by ring,
      show δ * (w * α₁ * C_B) = w * α₁ * (δ * C_B) by ring]
  have h3 := mul_lt_mul_of_pos_left hT_sim_gt hδ
  linarith only [hdiff_le, h2, h3]

private theorem prop_convergence_rate_graphon_core
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (C_B w_tilde lamStar lamSecond δ : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hCB : 0 < C_B) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam_mem : lamStar ∈ specW W) (hlam_mult : graphonMultiplicity W lamStar = 1)
    (hlam2_mem : lamSecond ∈ specW W)
    (hamp_lt : graphonAmplification β lamSecond < graphonAmplification β lamStar)
    (hamp_second : ∀ mu ∈ specW W, mu ≠ lamStar →
      graphonAmplification β mu ≤ graphonAmplification β lamSecond)
    (hδ : 0 < δ)
    (hCB_gt : (2 / δ) * ‖θ‖ ^ 2 *
      (graphonAmplification β lamSecond /
        (graphonAmplification β lamStar - graphonAmplification β lamSecond)) ^ 2 < C_B) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      Nonempty (GraphonEigenIndex W lamStar) ∧
      ∀ j₁ : GraphonEigenIndex W lamStar,
        let θSim := simpleGraphonIntervention C_B W θ lamStar j₁
        let T_opt := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θBar)
          (lqGraphonEquilibrium β W (θ + θBar))
        let T_sim := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θSim)
          (lqGraphonEquilibrium β W (θ + θSim))
        0 < T_sim ∧ T_opt / T_sim < 1 + δ ∧ Real.sqrt (1 - δ) < cosineSimilarity θBar θSim := by
  set w := w_tilde + 1 / 2; have hw_pos : 0 < w := by simp only [w]; linarith
  have hθ_ne := graphonModeCoeff_ne_zero_of_assumption hpos hNonzero
  have hP : AssumptionExternalityGraphonEq β Pext W w_tilde :=
    ((assumptionExternalityGraphon_def β Pext W θ C_B w_tilde).mp hExt).1
  have hAtt : HasAttainedMaxAmplification β w W :=
    (hasAttainedMaxAmplification_iff β w W).mpr
      ⟨lamStar, hlam_mem, fun lam hlam ↦ if h : lam = lamStar then by rw [h]
        else mul_le_mul_of_nonneg_left ((hamp_second lam hlam h).trans hamp_lt.le) hw_pos.le,
        fun _ ↦ eigenspace_ne_bot_of_multiplicity_one hlam_mult⟩
  obtain ⟨μ, ⟨hμ_gt, hμ_eq⟩, _⟩ :=
    existsUnique_lqGraphonMultiplier β Pext W θ C_B w_tilde hCB hSpec hExt hAtt hθ_ne
  set θBar := lqGraphonOptimalIntervention β w W θ μ
  set α₁ := graphonAmplification β lamStar; set α₂ := graphonAmplification β lamSecond
  have hgap_pos : 0 < α₁ - α₂ := sub_pos.mpr hamp_lt
  set q := α₂ / (α₁ - α₂)
  have hr_lt_q : ∀ lam ∈ specW W, lam ≠ lamStar →
      w * graphonAmplification β lam / (μ - w * graphonAmplification β lam) < q :=
    fun lam hlam hne ↦ by
      have hα_le : graphonAmplification β lam ≤ α₂ := hamp_second lam hlam hne
      have hα_pos : 0 < graphonAmplification β lam := graphonAmplification_pos hSpec hlam
      have h1 : w * graphonAmplification β lam / (μ - w * graphonAmplification β lam) <
          graphonAmplification β lam / (α₁ - graphonAmplification β lam) := by
        have hlt_den : w * α₁ - w * graphonAmplification β lam <
            μ - w * graphonAmplification β lam := by
          have h := hμ_gt lamStar hlam_mem; dsimp only [w, α₁]; linarith
        have hlt1 := div_lt_div_of_pos_left (mul_pos hw_pos hα_pos)
          (by rw [← mul_sub]; exact mul_pos hw_pos (by linarith)) hlt_den
        rwa [← mul_sub, mul_div_mul_left _ _ hw_pos.ne'] at hlt1
      have h2 : graphonAmplification β lam * (α₁ - α₂) ≤
          α₂ * (α₁ - graphonAmplification β lam) := by
        have hα₁_pos : 0 < α₁ := graphonAmplification_pos hSpec hlam_mem
        have := mul_le_mul_of_nonneg_right hα_le hα₁_pos.le
        linarith
      exact lt_of_lt_of_le h1 ((div_le_div_iff₀ (by linarith) hgap_pos).mpr h2)
  have h2q : 2 * ‖θ‖ ^ 2 * q ^ 2 < δ * C_B := by
    have h := (div_lt_iff₀ hδ).mp (by
      have hrew : (2 / δ) * ‖θ‖ ^ 2 * q ^ 2 = (2 * ‖θ‖ ^ 2 * q ^ 2) / δ := by ring
      rwa [← hrew])
    linarith
  refine ⟨θBar, isOptimalGraphonIntervention_lqGraphonOptimalIntervention β Pext W θ C_B w_tilde μ
    hSpec hExt hθ_ne hμ_gt hμ_eq,
    fun θ' hθ' ↦ eq_lqGraphonOptimalIntervention_of_isOptimal β Pext W θ θ' C_B w_tilde μ
      hSpec hExt hθ_ne hμ_gt hμ_eq hθ',
    nonempty_graphonEigenIndex_of_multiplicity_one hlam_mult, fun j₁ ↦ ?_⟩
  have ⟨hT_sim_pos, hwelfare_lt⟩ := prop_convergence_rate_graphon_welfare ℱ P T β Pext W θ C_B
    w_tilde lamStar lamSecond μ δ hCB hw hSpec hP hlam_mem hlam_mult hlam2_mem hamp_lt
    hamp_second hδ hμ_gt hμ_eq j₁ (hθ_ne lamStar j₁) hr_lt_q h2q
  have hcos_gt := prop_convergence_rate_graphon_cosine ℱ P T β w W θ C_B lamStar μ δ q
    hCB hw_pos hSpec hlam_mem hlam_mult hμ_gt hμ_eq j₁ (hθ_ne lamStar j₁) hr_lt_q h2q
  exact ⟨hT_sim_pos, hwelfare_lt, hcos_gt⟩

/-- Proposition 4.16 (`prop:convergence-rate-graphon`, strategic complements $\beta > 0$):
under Assumptions `assum:spectral-radius-graphon` and `assum:property-graphon` with
$\tilde w > -1/2$, if $\lambda_1$ has multiplicity $1$ and $\lambda_2$ is the second largest
spectral value, then for any $\delta > 0$ and budget
$C_B > \frac{2}{\delta} \|\theta\|_{\mathcal{A}^\infty}^2
(\frac{\alpha_{\lambda_2}}{\alpha_{\lambda_1} - \alpha_{\lambda_2}})^2$,
there exists a unique optimal intervention $\bar\theta$ and a simple intervention
$\theta_{\mathrm{sim}}$, and for every simple intervention $\theta_{\mathrm{sim}}$,
$T_{\mathrm{opt}} / T_{\mathrm{sim}} < 1 + \delta$ and
$\rho(\bar\theta, \theta_{\mathrm{sim}}) > \sqrt{1 - \delta}$. -/
theorem prop_convergence_rate_graphon_complements
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (C_B w_tilde lam₁ lam₂ δ : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hCB : 0 < C_B) (hβ : 0 < β) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam₁_mult : graphonMultiplicity W lam₁ = 1)
    (hlam₂_mem : lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hlam₂_lt : lam₂ < lam₁)
    (hlam₂_second : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≠ lam₁ → mu ≤ lam₂)
    (hδ : 0 < δ)
    (hCB_gt : (2 / δ) * ‖θ‖ ^ 2 *
      (graphonAmplification β lam₂ /
        (graphonAmplification β lam₁ - graphonAmplification β lam₂)) ^ 2 < C_B) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∃ θSim, IsSimpleGraphonIntervention β C_B W θ θSim) ∧
      ∀ θSim, IsSimpleGraphonIntervention β C_B W θ θSim →
        let T_opt := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θBar)
          (lqGraphonEquilibrium β W (θ + θBar))
        let T_sim := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θSim)
          (lqGraphonEquilibrium β W (θ + θSim))
        0 < T_sim ∧ T_opt / T_sim < 1 + δ ∧ Real.sqrt (1 - δ) < cosineSimilarity θBar θSim := by
  have hlam₁_mem : lam₁ ∈ specW W := mem_spectrum_of_multiplicity_one hlam₁_mult
  have hlam₁_max : ∀ mu ∈ specW W, mu ≤ lam₁ := fun mu hmu ↦
    if h : mu = lam₁ then h.le else (hlam₂_second mu hmu h).trans hlam₂_lt.le
  have hamp_lt := graphonAmplification_lt_of_mul_lt hSpec hlam₂_mem hlam₁_mem
    (mul_lt_mul_of_pos_left hlam₂_lt hβ)
  obtain ⟨θBar, hopt, huniq, ⟨j₁⟩, hres⟩ := prop_convergence_rate_graphon_core ℱ P T β Pext W θ C_B
    w_tilde lam₁ lam₂ δ hpos hCB hw hSpec hExt hNonzero hlam₁_mem hlam₁_mult hlam₂_mem
    hamp_lt (fun mu hmu hne ↦ graphonAmplification_le_of_mul_le hSpec hmu hlam₂_mem
      (mul_le_mul_of_nonneg_left (hlam₂_second mu hmu hne) hβ.le)) hδ hCB_gt
  refine ⟨θBar, hopt, huniq,
    ⟨simpleGraphonIntervention C_B W θ lam₁ j₁,
      isSimpleGraphonIntervention_simpleGraphonIntervention_of_max hβ θ hlam₁_mult hlam₁_max j₁⟩,
    fun θSim hsim ↦ ?_⟩
  rw [eq_simpleGraphonIntervention_of_isSimple hsim hlam₁_mem hlam₁_mult (Or.inl ⟨hβ,
    hlam₁_max⟩) j₁]
  exact hres j₁

/-- Proposition 4.16 (`prop:convergence-rate-graphon`, strategic substitutes $\beta < 0$):
under Assumptions `assum:spectral-radius-graphon` and `assum:property-graphon` with
$\tilde w > -1/2$, if $\lambda_s$ has multiplicity $1$ and $\lambda_{s-1}$ is the second smallest
spectral value, then for any $\delta > 0$ and budget
$C_B > \frac{2}{\delta} \|\theta\|_{\mathcal{A}^\infty}^2
(\frac{\alpha_{\lambda_{s-1}}}{\alpha_{\lambda_s} - \alpha_{\lambda_{s-1}}})^2$,
there exists a unique optimal intervention $\bar\theta$ and a simple intervention
$\theta_{\mathrm{sim}}$, and for every simple intervention $\theta_{\mathrm{sim}}$,
$T_{\mathrm{opt}} / T_{\mathrm{sim}} < 1 + \delta$ and
$\rho(\bar\theta, \theta_{\mathrm{sim}}) > \sqrt{1 - \delta}$. -/
theorem prop_convergence_rate_graphon_substitutes
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ)
    (W : GraphonSpace) (θ : ActionProfileSpace ℱ P T) (C_B w_tilde lam_s lam_s1 δ : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ)
    (hCB : 0 < C_B) (hβ : β < 0) (hw : -(1 / 2 : ℝ) < w_tilde)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ)
    (hlam_s_mult : graphonMultiplicity W lam_s = 1)
    (hlam_s1_mem : lam_s1 ∈ spectrum ℝ (graphonOp W.toSymmKernel))
    (hlam_s1_gt : lam_s < lam_s1)
    (hlam_s1_second : ∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≠ lam_s → lam_s1 ≤ mu)
    (hδ : 0 < δ)
    (hCB_gt : (2 / δ) * ‖θ‖ ^ 2 *
      (graphonAmplification β lam_s1 /
        (graphonAmplification β lam_s - graphonAmplification β lam_s1)) ^ 2 < C_B) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∃ θSim, IsSimpleGraphonIntervention β C_B W θ θSim) ∧
      ∀ θSim, IsSimpleGraphonIntervention β C_B W θ θSim →
        let T_opt := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θBar)
          (lqGraphonEquilibrium β W (θ + θBar))
        let T_sim := graphonWelfare (lqUtility β Pext) W.toSymmKernel (θ + θSim)
          (lqGraphonEquilibrium β W (θ + θSim))
        0 < T_sim ∧ T_opt / T_sim < 1 + δ ∧ Real.sqrt (1 - δ) < cosineSimilarity θBar θSim := by
  have hlam_s_mem : lam_s ∈ specW W := mem_spectrum_of_multiplicity_one hlam_s_mult
  have hlam_s_min : ∀ mu ∈ specW W, lam_s ≤ mu := fun mu hmu ↦
    if h : mu = lam_s then h.ge else hlam_s1_gt.le.trans (hlam_s1_second mu hmu h)
  have hamp_lt := graphonAmplification_lt_of_mul_lt hSpec hlam_s1_mem hlam_s_mem
    (mul_lt_mul_of_neg_left hlam_s1_gt hβ)
  obtain ⟨θBar, hopt, huniq, ⟨j₁⟩, hres⟩ := prop_convergence_rate_graphon_core ℱ P T β Pext W θ C_B
    w_tilde lam_s lam_s1 δ hpos hCB hw hSpec hExt hNonzero hlam_s_mem hlam_s_mult hlam_s1_mem
    hamp_lt (fun mu hmu hne ↦ graphonAmplification_le_of_mul_le hSpec hmu hlam_s1_mem
      (mul_le_mul_of_nonpos_left (hlam_s1_second mu hmu hne) hβ.le)) hδ hCB_gt
  refine ⟨θBar, hopt, huniq,
    ⟨simpleGraphonIntervention C_B W θ lam_s j₁,
      isSimpleGraphonIntervention_simpleGraphonIntervention_of_min hβ θ hlam_s_mult hlam_s_min j₁⟩,
    fun θSim hsim ↦ ?_⟩
  rw [eq_simpleGraphonIntervention_of_isSimple hsim hlam_s_mem hlam_s_mult
    (Or.inr ⟨hβ, hlam_s_min⟩) j₁]
  exact hres j₁

end PropConvergenceRateGraphon

/-! ### 3. Counterexample to literal spectral bound and concrete non-vacuity witnesses -/

section CounterexampleAndWitnesses

/-- Counterexample showing that the literal upper-eigenvalue condition
$\beta \lambda_1(\boldsymbol{W}) < 1$ fails when $\beta < 0$: for the step graphon of
$G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $\beta = -2$,
$\boldsymbol{I} - \beta \boldsymbol{W}$ annihilates `stepProfile ![1, -1]` and is non-invertible. -/
theorem counterexample_literal_assum_spectral_radius_graphon :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [G]
    let W : GraphonSpace := stepGraphon G hG h01
    let v : Lp ℝ 2 (volume : Measure unitInterval) := stepProfile ![(1 : ℝ), -1]
    (-2 : ℝ) * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
    v ≠ 0 ∧ (1 - (-2 : ℝ) • graphonOp W.toSymmKernel) v = 0 ∧
    ¬ IsUnit (1 - (-2 : ℝ) • graphonOp W.toSymmKernel) ∧
    ¬ AssumptionSpectralRadiusGraphon (-2) W := by
  intro G hG h01 W v
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm : ‖v‖ ^ 2 = 1 := by simp only [v, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hWv : graphonOp W.toSymmKernel v = (-(1 / 2 : ℝ)) • v := by
    have hnet : networkAggregate G ![(1 : ℝ), -1] = (-(1 / 2 : ℝ)) • ![(1 : ℝ), -1] := by
      ext i; fin_cases i <;> simp [G, networkAggregate_apply, Fin.sum_univ_two]
    have hveq : graphonOp W.toSymmKernel v =
        kernelVectorL2CLM ℝ (symmKernelOfSymmMatrix G hG) (stepProfile ![(1 : ℝ), -1]) :=
      Lp.ext <| by
        filter_upwards [coeFn_kernelIntegralCLM W.toSymmKernel v,
          coeFn_kernelVectorL2CLM (symmKernelOfSymmMatrix G hG) v] with x hx1 hx2
        rw [hx1, hx2]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [W, stepGraphon_def, smul_eq_mul])
    rw [hveq, kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile, hnet, stepProfile_smul]
  have hann : (1 - (-2 : ℝ) • graphonOp W.toSymmKernel) v = 0 := by
    change v - (-2 : ℝ) • graphonOp W.toSymmKernel v = 0; rw [hWv, smul_smul]; norm_num
  have hnot_u : ∀ {A : L2I →L[ℝ] L2I}, A v = 0 → ¬ IsUnit A := fun {A} hA ⟨U, hU⟩ ↦ by
    have hinv : ((U⁻¹ : (L2I →L[ℝ] L2I)ˣ) : L2I →L[ℝ] L2I) ((U : L2I →L[ℝ] L2I) v) = v :=
      congrArg (fun B : L2I →L[ℝ] L2I ↦ B v) (Units.inv_mul U)
    rw [hU, hA, map_zero] at hinv; exact hv_ne hinv.symm
  have hmem_neg : (-(1 / 2 : ℝ)) ∈ specW W := mem_spectrum_of_eigenvector hv_ne hWv
  refine ⟨by linarith [kernelLargestEigenvalue_graphon_nonneg W], hv_ne, hann, hnot_u hann,
    fun hSpec ↦ by linarith [(assumptionSpectralRadiusGraphon_iff (-2) W).mp hSpec _ hmem_neg]⟩

private theorem exists_nonzeroProj_profile (W : GraphonSpace) :
    ∃ θ : ActionProfileSpace boolConstFiltration boolUniformMeasure (1 : ℝ≥0),
      AssumptionGraphonNonzeroProj boolConstFiltration boolUniformMeasure (1 : ℝ≥0) W θ := by
  have : Countable (TotalEigenIdx W) := countable_totalEigenIdx W
  let enc := Encodable.ofCountable (TotalEigenIdx W)
  set c : ActionSpace boolConstFiltration boolUniformMeasure (1 : ℝ≥0) :=
    Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure (1 : ℝ≥0)) (1 : ℝ)
  set coeff : TotalEigenIdx W → ℝ := fun p ↦ (2 : ℝ)⁻¹ ^ (enc.encode p + 1)
  set v : TotalEigenIdx W →
      ActionProfileSpace boolConstFiltration boolUniformMeasure (1 : ℝ≥0) :=
    fun p ↦ modeProfile (coeff p • c) (totalEigenFun W p)
  have horth : Pairwise fun p q : TotalEigenIdx W ↦ ⟪v p, v q⟫_ℝ = 0 := fun p q hpq ↦ by
    simp only [v, inner_modeProfile, (orthonormal_totalEigenFun W).2 hpq, zero_mul]
  have hsq : Summable fun p : TotalEigenIdx W ↦ ‖v p‖ ^ 2 := by
    have hgeom : Summable (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine ((hgeom.comp_injective enc.encode_injective).mul_right (‖c‖ ^ 2)).congr fun p ↦ ?_
    simp only [v, coeff, norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _), mul_pow]
    congr 1; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  have hsumm : Summable v := by
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]; intro ε hε
    obtain ⟨s, hs⟩ := (cauchySeq_finset_iff_vanishing_norm.mp
      (summable_iff_cauchySeq_finset.mp hsq)) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hnorm : ‖∑ p ∈ t, ‖v p‖ ^ 2‖ < ε ^ 2 := hs t ht
    have hfin : ‖∑ p ∈ t, v p‖ ^ 2 = ∑ p ∈ t, ‖v p‖ ^ 2 := by
      classical
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth hji.symm)
        (fun h ↦ (h hi).elim), real_inner_self_eq_norm_sq]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hfin] at hnorm
    by_contra hge; linarith [pow_le_pow_left₀ hε.le (not_lt.mp hge) 2]
  set θ := ∑' p : TotalEigenIdx W, v p
  refine ⟨θ, ?_⟩
  rw [assumptionGraphonNonzeroProj_def]; intro lam _ j; set p : TotalEigenIdx W := ⟨lam, j⟩
  have hmap : HasSum (fun q : TotalEigenIdx W ↦ graphonModeCoeff (v q) (totalEigenFun W p))
      (graphonModeCoeff θ (totalEigenFun W p)) := by
    simpa only [Function.comp_def, graphonModeCoeffCLM_apply] using
      hsumm.hasSum.map (graphonModeCoeffCLM _ (totalEigenFun W p))
        (graphonModeCoeffCLM _ (totalEigenFun W p)).continuous
  have hself : graphonModeCoeff (v p) (totalEigenFun W p) = coeff p • c := by
    simp only [v, graphonModeCoeff_modeProfile_local, real_inner_self_eq_norm_sq,
      (orthonormal_totalEigenFun W).1 p, one_pow, one_smul]
  have hmode : graphonModeCoeff θ (totalEigenFun W p) = coeff p • c :=
    hmap.unique (hself ▸ hasSum_single p fun q hqp ↦ by
      simp only [v, graphonModeCoeff_modeProfile_local,
        (orthonormal_totalEigenFun W).2 hqp.symm, zero_smul])
  change ∀ᵐ x ∂progDomainMeasure boolConstFiltration boolUniformMeasure (1 : ℝ≥0),
    (graphonModeCoeff θ (totalEigenFun W p) :
      ActionSpace boolConstFiltration boolUniformMeasure (1 : ℝ≥0)) x ≠ 0
  rw [hmode]
  filter_upwards [Lp.coeFn_smul (coeff p) c,
    Lp.coeFn_const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure (1 : ℝ≥0)) (1 : ℝ)]
    with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, Function.const_apply, smul_eq_mul, mul_one]
  exact pow_ne_zero _ (by norm_num)

/-- Concrete non-vacuity witness instantiating every hypothesis of
`prop_convergence_graphon_small_budget`, `prop_convergence_graphon_large_budget_complements`,
and `prop_convergence_rate_graphon_complements` on `W = Graphon.const volume 1` with `β = 1 / 2`,
`w_tilde = 0`, `lam₁ = 1`, `lam₂ = 0`, and `δ = 1`. -/
theorem witness_prop_convergence_graphon_complements :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ := fun _ _ ↦ 0
    ∃ (θ : ActionProfileSpace ℱ P T) (C_B : ℝ),
      0 < progDomainMeasure ℱ P T Set.univ ∧ 0 < C_B ∧ (0 : ℝ) < 1 / 2 ∧ -(1 / 2 : ℝ) < 0 ∧
      AssumptionSpectralRadiusGraphon (1 / 2) W ∧
      AssumptionExternalityGraphon (1 / 2) Pext W θ C_B 0 ∧
      AssumptionGraphonNonzeroProj ℱ P T W θ ∧
      graphonMultiplicity W 1 = 1 ∧
      (0 : ℝ) ∈ spectrum ℝ (graphonOp W.toSymmKernel) ∧ (0 : ℝ) < 1 ∧
      (∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≠ 1 → mu ≤ 0) ∧ (0 : ℝ) < 1 ∧
      (2 / (1 : ℝ)) * ‖θ‖ ^ 2 *
        (graphonAmplification (1 / 2) 0 /
          (graphonAmplification (1 / 2) 1 - graphonAmplification (1 / 2) 0)) ^ 2 < C_B := by
  intro ℱ P T W Pext; obtain ⟨θ, hNonzero⟩ := exists_nonzeroProj_profile W
  set u : L2I := Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
  set v₀ : L2I := stepProfile ![(1 : ℝ), -1]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ ^ 2 = 1 := by simp only [v₀, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
    rw [h0, norm_zero] at h1; norm_num at h1
  have hv₀_eig : graphonOp W.toSymmKernel v₀ = (0 : ℝ) • v₀ := by
    rw [graphonOp_const_one_apply, zero_smul]
    have hint : ∫ y : unitInterval, v₀ y ∂volume = 0 := by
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
  have h0_mem : (0 : ℝ) ∈ specW W := mem_spectrum_of_eigenvector hv₀_ne hv₀_eig
  have hspec_sub : ∀ mu ∈ specW W, mu = 0 ∨ mu = 1 := fun mu hmu ↦ by
    by_cases h0 : mu = 0
    · exact Or.inl h0
    · right
      have heig : Module.End.HasEigenvalue (graphonOp W.toSymmKernel : Module.End ℝ L2I) mu := by
        simpa only [graphonOp_def] using
          ((isCompactOperator_kernelIntegralCLM W.toSymmKernel).hasEigenvalue_iff_mem_spectrum
            h0).mpr hmu
      obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
      have hf_const : mu • f = Lp.const 2 (volume : Measure unitInterval) (∫ y, f y ∂volume) :=
        hf.apply_eq_smul.symm.trans (graphonOp_const_one_apply f)
      have hint_eq : mu * ∫ y : unitInterval, f y ∂volume = ∫ y : unitInterval, f y ∂volume := by
        have h1 := integral_congr_ae (Lp.ext_iff.mp hf_const)
        have hL : ∫ y : unitInterval, (mu • f) y ∂volume = mu * ∫ y, f y ∂volume := by
          rw [integral_congr_ae ((Lp.coeFn_smul mu f).mono fun y hy ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using hy), integral_const_mul]
        have hR : ∫ y : unitInterval, (Lp.const 2 (volume : Measure unitInterval)
            (∫ z, f z ∂volume)) y ∂volume = ∫ z, f z ∂volume := by
          rw [integral_congr_ae (Lp.coeFn_const 2 (volume : Measure unitInterval) _)]
          simp only [Function.const_apply, integral_const, probReal_univ, one_smul]
        rwa [hL, hR] at h1
      have hint_ne : ∫ y : unitInterval, f y ∂volume ≠ 0 := fun hz ↦ by
        have hzero : Lp.const 2 (volume : Measure unitInterval) (0 : ℝ) = 0 :=
          Lp.ext <| (Lp.coeFn_const 2 (volume : Measure unitInterval) (0 : ℝ)).trans
            (Lp.coeFn_zero ℝ 2 (volume : Measure unitInterval)).symm
        rw [hz, hzero] at hf_const
        exact hf.2 ((smul_eq_zero.mp hf_const).resolve_left h0)
      exact mul_right_cancel₀ hint_ne (by linarith)
  have hSpec : AssumptionSpectralRadiusGraphon (1 / 2) W :=
    (assumptionSpectralRadiusGraphon_iff _ _).mpr fun mu hmu ↦ by
      rcases hspec_sub mu hmu with rfl | rfl <;> norm_num
  set C_B := (2 / (1 : ℝ)) * ‖θ‖ ^ 2 *
    (graphonAmplification (1 / 2) 0 /
      (graphonAmplification (1 / 2) 1 - graphonAmplification (1 / 2) 0)) ^ 2 + 1
  refine ⟨θ, C_B, progDomainMeasure_bool_univ_pos, by positivity, by norm_num, by norm_num, hSpec,
    (assumptionExternalityGraphon_iff _ _ _ _ _ _).mpr
      ⟨fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp [Pext]⟩, Or.inr (by norm_num)⟩,
    hNonzero, witness_graphonEigenspace_const_one.2.1, h0_mem, zero_lt_one,
    fun mu hmu hne ↦ by
      rcases hspec_sub mu hmu with rfl | rfl
      · exact le_rfl
      · exact (hne rfl).elim,
    zero_lt_one, lt_add_one _⟩

private theorem bipartite_stepGraphon_spectral :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [G]
    let W : GraphonSpace := stepGraphon G hG h01
    graphonEigenspace W (-(1 / 2 : ℝ)) = Submodule.span ℝ {stepProfile ![(1 : ℝ), -1]} ∧
    graphonMultiplicity W (-(1 / 2 : ℝ)) = 1 ∧
    (0 : ℝ) ∈ specW W ∧
    (∀ mu ∈ specW W, mu = 0 ∨ mu = 1 / 2 ∨ mu = -(1 / 2)) ∧
    AssumptionSpectralRadiusGraphon (-1) W := by
  intro G hG h01 W
  set u₁ : L2I := stepProfile ![(1 : ℝ), 1]; set u₂ : L2I := stepProfile ![(1 : ℝ), -1]
  have hu₁_norm : ‖u₁‖ ^ 2 = 1 := by simp only [u₁, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
  have hu₂_norm : ‖u₂‖ ^ 2 = 1 := by simp only [u₂, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₂_norm; norm_num at hu₂_norm
  have hu₁₂_orth : ⟪u₁, u₂⟫_ℝ = 0 := by
    simp only [u₁, u₂, inner_stepProfile, Fin.sum_univ_two]; norm_num
  have hOp_eq : ∀ f : L2I, graphonOp W.toSymmKernel f =
      ((1 / 2 : ℝ) * ⟪u₁, f⟫_ℝ) • u₁ + (-(1 / 2 : ℝ) * ⟪u₂, f⟫_ℝ) • u₂ := fun f ↦ by
    have hker : ∀ x y : unitInterval, W.toSymmKernel x y = (1 / 2 : ℝ) *
        ((![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 x)) *
            (![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 y)) -
          (![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 x)) *
            (![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 y))) := by
      intro x y
      rw [show W.toSymmKernel x y =
          G (TauCeti.unitInterval.cellFin 2 x) (TauCeti.unitInterval.cellFin 2 y) from by
        simp only [W, stepGraphon_def, toSymmKernel_graphonOfSymmMatrix,
          symmKernelOfSymmMatrix_apply]]
      generalize TauCeti.unitInterval.cellFin 2 x = ix
      generalize TauCeti.unitInterval.cellFin 2 y = iy
      fin_cases ix <;> fin_cases iy <;> simp [G] <;> norm_num
    have hI₁ : ⟪u₁, f⟫_ℝ =
        ∫ y : unitInterval, ![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 y) * f y ∂volume := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae ((coeFn_stepProfile ![(1 : ℝ), 1]).mono
        fun _ hy ↦ by dsimp only; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm])
    have hI₂ : ⟪u₂, f⟫_ℝ =
        ∫ y : unitInterval, ![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 y) * f y ∂volume := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae ((coeFn_stepProfile ![(1 : ℝ), -1]).mono
        fun _ hy ↦ by dsimp only; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm])
    have hint₁ : Integrable
        (fun y : unitInterval ↦ ![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 y) * f y) volume :=
      (((Lp.memLp u₁).smul (Lp.memLp f)).integrable le_rfl).congr
        ((coeFn_stepProfile ![(1 : ℝ), 1]).mono fun x hy ↦ by
          change (stepProfile ![(1 : ℝ), 1] x) * f x = _; rw [hy])
    have hint₂ : Integrable
        (fun y : unitInterval ↦ ![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 y) * f y) volume :=
      (((Lp.memLp u₂).smul (Lp.memLp f)).integrable le_rfl).congr
        ((coeFn_stepProfile ![(1 : ℝ), -1]).mono fun x hy ↦ by
          change (stepProfile ![(1 : ℝ), -1] x) * f x = _; rw [hy])
    refine Lp.ext ?_
    filter_upwards [coeFn_kernelIntegralCLM W.toSymmKernel f,
      Lp.coeFn_add (((1 / 2 : ℝ) * ⟪u₁, f⟫_ℝ) • u₁) ((-(1 / 2 : ℝ) * ⟪u₂, f⟫_ℝ) • u₂),
      Lp.coeFn_smul ((1 / 2 : ℝ) * ⟪u₁, f⟫_ℝ) u₁, Lp.coeFn_smul (-(1 / 2 : ℝ) * ⟪u₂, f⟫_ℝ) u₂,
      coeFn_stepProfile ![(1 : ℝ), 1], coeFn_stepProfile ![(1 : ℝ), -1]]
      with x hxOp hxAdd hxS1 hxS2 hxu1 hxu2
    rw [hxOp, hxAdd, Pi.add_apply, hxS1, hxS2, Pi.smul_apply, Pi.smul_apply, hxu1, hxu2,
      smul_eq_mul, smul_eq_mul, hI₁, hI₂]
    have hae : (fun y : unitInterval ↦ W.toSymmKernel x y * f y) = fun y : unitInterval ↦
        ((1 / 2 : ℝ) * ![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 x)) *
          (![(1 : ℝ), 1] (TauCeti.unitInterval.cellFin 2 y) * f y) -
        ((1 / 2 : ℝ) * ![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 x)) *
          (![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 y) * f y) :=
      funext fun y ↦ by rw [hker x y]; ring
    rw [hae, integral_sub (hint₁.const_mul _) (hint₂.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  have hu₂_eig : graphonOp W.toSymmKernel u₂ = (-(1 / 2 : ℝ)) • u₂ := by
    rw [hOp_eq u₂, hu₁₂_orth, real_inner_self_eq_norm_sq, hu₂_norm]; simp
  set v₀ : L2I := stepProfile ![(1 : ℝ), -1, 0, 0]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ ^ 2 = 1 / 2 := by
      simp only [v₀, norm_stepProfile_sq, Fin.sum_univ_four]; norm_num
    rw [h0, norm_zero] at h1; norm_num at h1
  have hv₀_eig : graphonOp W.toSymmKernel v₀ = (0 : ℝ) • v₀ := by
    have hrefine : ∀ (a b : ℝ), stepProfile ![a, b] = stepProfile ![a, a, b, b] := fun a b ↦
      Lp.ext <| by
        filter_upwards [coeFn_stepProfile ![a, b], coeFn_stepProfile ![a, a, b, b]] with x h1 h2
        rw [h1, h2]
        have hdiv : (TauCeti.unitInterval.cellFin 4 x : ℕ) / 2 =
            (TauCeti.unitInterval.cellFin 2 x : ℕ) := by
          rw [TauCeti.unitInterval.coe_cellFin, TauCeti.unitInterval.coe_cellFin]
          exact TauCeti.unitInterval.cellIdx_mul_div (m := 2) (n := 2) two_pos x
        generalize TauCeti.unitInterval.cellFin 4 x = i4 at hdiv ⊢
        generalize TauCeti.unitInterval.cellFin 2 x = i2 at hdiv ⊢
        fin_cases i4 <;> fin_cases i2 <;> simp_all
    have h10 : ⟪u₁, v₀⟫_ℝ = 0 := by
      rw [show u₁ = stepProfile ![(1 : ℝ), 1, 1, 1] from hrefine 1 1, inner_stepProfile,
        Fin.sum_univ_four]; norm_num
    have h20 : ⟪u₂, v₀⟫_ℝ = 0 := by
      rw [show u₂ = stepProfile ![(1 : ℝ), 1, -1, -1] from hrefine 1 (-1), inner_stepProfile,
        Fin.sum_univ_four]; norm_num
    rw [hOp_eq v₀, h10, h20]; simp
  have h0_mem : (0 : ℝ) ∈ specW W := mem_spectrum_of_eigenvector hv₀_ne hv₀_eig
  have hspec_sub : ∀ mu ∈ specW W, mu = 0 ∨ mu = 1 / 2 ∨ mu = -(1 / 2) := fun mu hmu ↦ by
    by_cases h0 : mu = 0
    · exact Or.inl h0
    · right
      have heig : Module.End.HasEigenvalue (graphonOp W.toSymmKernel : Module.End ℝ L2I) mu := by
        simpa only [graphonOp_def] using
          ((isCompactOperator_kernelIntegralCLM W.toSymmKernel).hasEigenvalue_iff_mem_spectrum
            h0).mpr hmu
      obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
      have hf_eq : graphonOp W.toSymmKernel f = mu • f := hf.apply_eq_smul
      rw [hOp_eq f] at hf_eq
      have h1 : (1 / 2 : ℝ) * ⟪u₁, f⟫_ℝ = mu * ⟪u₁, f⟫_ℝ := by
        have h := congrArg (fun g ↦ ⟪u₁, g⟫_ℝ) hf_eq
        simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu₁_norm, hu₁₂_orth, mul_one, mul_zero, add_zero] using h
      have h2 : (-(1 / 2 : ℝ)) * ⟪u₂, f⟫_ℝ = mu * ⟪u₂, f⟫_ℝ := by
        have h := congrArg (fun g ↦ ⟪u₂, g⟫_ℝ) hf_eq
        simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu₂_norm, real_inner_comm u₁ u₂, hu₁₂_orth, mul_one, mul_zero, zero_add] using h
      by_cases hi1 : ⟪u₁, f⟫_ℝ = 0
      · by_cases hi2 : ⟪u₂, f⟫_ℝ = 0
        · rw [hi1, hi2] at hf_eq; simp only [mul_zero, zero_smul, add_zero] at hf_eq
          exact (hf.2 ((smul_eq_zero.mp hf_eq.symm).resolve_left h0)).elim
        · exact Or.inr (mul_right_cancel₀ hi2 h2.symm)
      · exact Or.inl (mul_right_cancel₀ hi1 h1.symm)
  have hspan : graphonEigenspace W (-(1 / 2 : ℝ)) = Submodule.span ℝ {u₂} := by
    ext f; rw [mem_graphonEigenspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by rw [map_smul, hu₂_eig, smul_comm]⟩
    rw [hOp_eq f] at hf
    have h1 : (1 / 2 : ℝ) * ⟪u₁, f⟫_ℝ = (-(1 / 2 : ℝ)) * ⟪u₁, f⟫_ℝ := by
      have h := congrArg (fun g ↦ ⟪u₁, g⟫_ℝ) hf
      simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu₁_norm, hu₁₂_orth, mul_one, mul_zero, add_zero] using h
    have hi1 : ⟪u₁, f⟫_ℝ = 0 := by linarith
    rw [hi1, mul_zero, zero_smul, zero_add, ← smul_smul] at hf
    exact ⟨⟪u₂, f⟫_ℝ, smul_right_injective L2I (by norm_num : (-(1 / 2 : ℝ)) ≠ 0) hf⟩
  have hmult_neg : graphonMultiplicity W (-(1 / 2 : ℝ)) = 1 := by
    rw [graphonMultiplicity_def, hspan, finrank_span_singleton hu₂_ne]
  have hSpec : AssumptionSpectralRadiusGraphon (-1) W :=
    (assumptionSpectralRadiusGraphon_iff _ _).mpr fun mu hmu ↦ by
      rcases hspec_sub mu hmu with rfl | rfl | rfl <;> norm_num
  exact ⟨hspan, hmult_neg, h0_mem, hspec_sub, hSpec⟩

/-- Concrete non-vacuity witness instantiating every hypothesis of
`prop_convergence_graphon_large_budget_substitutes` and
`prop_convergence_rate_graphon_substitutes` on the 2-block step graphon
$W_{G}$ with $G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\beta = -1$, $\tilde w = 0$,
$\lambda_s = -1/2$, $\lambda_{s-1} = 0$, and $\delta = 1$. -/
theorem witness_prop_convergence_graphon_substitutes :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [G]
    let W : GraphonSpace := stepGraphon G hG h01
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ := fun _ _ ↦ 0
    ∃ (θ : ActionProfileSpace ℱ P T) (C_B : ℝ),
      0 < progDomainMeasure ℱ P T Set.univ ∧ 0 < C_B ∧ (-1 : ℝ) < 0 ∧ -(1 / 2 : ℝ) < 0 ∧
      AssumptionSpectralRadiusGraphon (-1) W ∧
      AssumptionExternalityGraphon (-1) Pext W θ C_B 0 ∧
      AssumptionGraphonNonzeroProj ℱ P T W θ ∧
      graphonMultiplicity W (-(1 / 2 : ℝ)) = 1 ∧
      (0 : ℝ) ∈ spectrum ℝ (graphonOp W.toSymmKernel) ∧ (-(1 / 2 : ℝ)) < 0 ∧
      (∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≠ -(1 / 2 : ℝ) → 0 ≤ mu) ∧ (0 : ℝ) < 1 ∧
      (2 / (1 : ℝ)) * ‖θ‖ ^ 2 *
        (graphonAmplification (-1) 0 /
          (graphonAmplification (-1) (-(1 / 2)) - graphonAmplification (-1) 0)) ^ 2 < C_B := by
  intro ℱ P T G hG h01 W Pext
  obtain ⟨_, hmult_neg, h0_mem, hspec_sub, hSpec⟩ := bipartite_stepGraphon_spectral
  obtain ⟨θ, hNonzero⟩ := exists_nonzeroProj_profile W
  set C_B := (2 / (1 : ℝ)) * ‖θ‖ ^ 2 *
    (graphonAmplification (-1) 0 /
      (graphonAmplification (-1) (-(1 / 2)) - graphonAmplification (-1) 0)) ^ 2 + 1
  refine ⟨θ, C_B, progDomainMeasure_bool_univ_pos, by positivity, by norm_num, by norm_num, hSpec,
    (assumptionExternalityGraphon_iff _ _ _ _ _ _).mpr
      ⟨fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp [Pext]⟩, Or.inr (by norm_num)⟩,
    hNonzero, hmult_neg, h0_mem, by norm_num,
    fun mu hmu hne ↦ by
      rcases hspec_sub mu hmu with rfl | rfl | rfl
      · exact le_rfl
      · norm_num
      · exact (hne rfl).elim,
    zero_lt_one, lt_add_one _⟩

/-- Pointwise Hilbert-space norm $x \mapsto \|f(x)\|_H \in L^2([0, 1]; \mathbb{R})$ of an
$H$-valued $L^2$ profile `f`. -/
def pointwiseNormProfile {H : Type*} [NormedAddCommGroup H]
    (f : Lp H 2 (volume : Measure unitInterval)) :
    Lp ℝ 2 (volume : Measure unitInterval) :=
  (Lp.memLp f).norm.toLp (fun x : unitInterval ↦ ‖f x‖)

/-- Definitional formula for `pointwiseNormProfile`. -/
theorem pointwiseNormProfile_def {H : Type*} [NormedAddCommGroup H]
    (f : Lp H 2 (volume : Measure unitInterval)) :
    pointwiseNormProfile f = (Lp.memLp f).norm.toLp (fun x : unitInterval ↦ ‖f x‖) := by
  rfl

private theorem coeFn_pointwiseNormProfile {H : Type*} [NormedAddCommGroup H] (f : L2H H) :
    pointwiseNormProfile f =ᵐ[volume] fun x : unitInterval ↦ ‖f x‖ :=
  (Lp.memLp f).norm.coeFn_toLp

private theorem norm_sq_eq_integral_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : L2H H) :
    ‖u‖ ^ 2 = ∫ x : unitInterval, ‖u x‖ ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (u x))

private theorem norm_pointwiseNormProfile {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : L2H H) :
    ‖pointwiseNormProfile f‖ = ‖f‖ := by
  have hsq : ‖pointwiseNormProfile f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq, norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ((coeFn_pointwiseNormProfile f).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, norm_norm]
  nlinarith [norm_nonneg (pointwiseNormProfile f), norm_nonneg f]

private theorem norm_sub_pointwiseNormProfile_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g : L2H H) :
    ‖pointwiseNormProfile f - pointwiseNormProfile g‖ ≤ ‖f - g‖ := by
  have hint1 : Integrable
      (fun x : unitInterval ↦ ‖(pointwiseNormProfile f - pointwiseNormProfile g) x‖ ^ 2) volume :=
    ((Lp.memLp (pointwiseNormProfile f - pointwiseNormProfile g)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
  have hint2 : Integrable (fun x : unitInterval ↦ ‖(f - g) x‖ ^ 2) volume :=
    ((Lp.memLp (f - g)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
  have hsq : ‖pointwiseNormProfile f - pointwiseNormProfile g‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq, norm_sq_eq_integral_norm_sq]
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [Lp.coeFn_sub (pointwiseNormProfile f) (pointwiseNormProfile g),
      Lp.coeFn_sub f g, coeFn_pointwiseNormProfile f, coeFn_pointwiseNormProfile g]
      with x hsub1 hsub2 hf hg
    rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hf, hg, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (f x) (g x)) 2
  nlinarith [norm_nonneg (pointwiseNormProfile f - pointwiseNormProfile g), norm_nonneg (f - g)]

/-- Counterexample showing that the literal pointwise-norm cosine similarity inequality
$\rho(\|\bar\theta\|_{\mathcal{A}}, c^- e_{\lambda_s, 1}) > \sqrt{1 - \delta}$ printed in
Proposition 4.16 (`prop:convergence-rate-graphon`) fails on the 2-block bipartite step graphon
$G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ with $\beta = -1$, $\tilde w = 0$,
$\lambda_s = -1/2$, $\lambda_{s-1} = 0$, and $\delta = 1/2$: all hypotheses of Proposition 4.16
hold and the repaired profile-space bound $\rho(\bar\theta, \theta_{\mathrm{sim}}) > \sqrt{1 -
\delta}$ holds, yet for every nonzero eigenfunction $e \in \ker(\boldsymbol{W} + \frac{1}{2}
\boldsymbol{I})$, $|\rho(\|\bar\theta\|_{\mathcal{A}}, e)| < \sqrt{1 - 1/2}$. -/
theorem counterexample_literal_prop_convergence_rate_norm_cosine :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [G]
    let W : GraphonSpace := stepGraphon G hG h01
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ := fun _ _ ↦ 0
    ∃ (θ θBar θSim : ActionProfileSpace ℱ P T) (C_B : ℝ),
      0 < progDomainMeasure ℱ P T Set.univ ∧ 0 < C_B ∧ (-1 : ℝ) < 0 ∧ -(1 / 2 : ℝ) < 0 ∧
      AssumptionSpectralRadiusGraphon (-1) W ∧
      AssumptionExternalityGraphon (-1) Pext W θ C_B 0 ∧
      AssumptionGraphonNonzeroProj ℱ P T W θ ∧
      graphonMultiplicity W (-(1 / 2 : ℝ)) = 1 ∧
      (0 : ℝ) ∈ spectrum ℝ (graphonOp W.toSymmKernel) ∧ (-(1 / 2 : ℝ)) < 0 ∧
      (∀ mu ∈ spectrum ℝ (graphonOp W.toSymmKernel), mu ≠ -(1 / 2 : ℝ) → 0 ≤ mu) ∧
      (0 : ℝ) < 1 / 2 ∧
      (2 / (1 / 2 : ℝ)) * ‖θ‖ ^ 2 *
        (graphonAmplification (-1) 0 /
          (graphonAmplification (-1) (-(1 / 2)) - graphonAmplification (-1) 0)) ^ 2 < C_B ∧
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (-1) Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (-1) Pext) θ
        W.toSymmKernel C_B θ' → θ' = θBar) ∧
      IsSimpleGraphonIntervention (-1) C_B W θ θSim ∧
      Real.sqrt (1 - 1 / 2) < cosineSimilarity θBar θSim ∧
      ∀ e : Lp ℝ 2 (volume : Measure unitInterval),
        e ∈ graphonEigenspace W (-(1 / 2 : ℝ)) → e ≠ 0 →
        |cosineSimilarity (pointwiseNormProfile θBar) e| < Real.sqrt (1 - 1 / 2) := by
  intro ℱ P T G hG h01 W Pext
  obtain ⟨hspan, hmult_neg, h0_mem, hspec_sub, hSpec⟩ := bipartite_stepGraphon_spectral
  obtain ⟨θ, hNonzero⟩ := exists_nonzeroProj_profile W
  set q := graphonAmplification (-1) 0 /
    (graphonAmplification (-1) (-(1 / 2)) - graphonAmplification (-1) 0)
  set C_B := (2 / (1 / 16 : ℝ)) * ‖θ‖ ^ 2 * q ^ 2 + 1
  have hCB_pos : 0 < C_B := by positivity
  have hExt : AssumptionExternalityGraphon (-1) Pext W θ C_B 0 :=
    (assumptionExternalityGraphon_iff _ _ _ _ _ _).mpr
      ⟨fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp [Pext]⟩, Or.inr (by norm_num)⟩
  have hsecond : ∀ mu ∈ specW W, mu ≠ -(1 / 2 : ℝ) → 0 ≤ mu := fun mu hmu hne ↦ by
    rcases hspec_sub mu hmu with rfl | rfl | rfl
    · exact le_rfl
    · norm_num
    · exact (hne rfl).elim
  have hCB_gt16 : (2 / (1 / 16 : ℝ)) * ‖θ‖ ^ 2 * q ^ 2 < C_B := lt_add_one _
  have hCB_gt2 : (2 / (1 / 2 : ℝ)) * ‖θ‖ ^ 2 * q ^ 2 < C_B := by
    have hnn : 0 ≤ ‖θ‖ ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  obtain ⟨θBar, hopt, huniq, ⟨θSim, hsim⟩, hrate⟩ :=
    prop_convergence_rate_graphon_substitutes ℱ P T (-1) Pext W θ C_B 0 (-(1 / 2)) 0 (1 / 16)
      progDomainMeasure_bool_univ_pos hCB_pos (by norm_num) (by norm_num) hSpec hExt hNonzero
      hmult_neg h0_mem (by norm_num) hsecond (by norm_num) hCB_gt16
  have hcos16 : Real.sqrt (1 - 1 / 16) < cosineSimilarity θBar θSim := (hrate θSim hsim).2.2
  have hcos2 : Real.sqrt (1 - 1 / 2) < cosineSimilarity θBar θSim :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt (by norm_num)) hcos16
  have hcos_gt78 : (7 / 8 : ℝ) < cosineSimilarity θBar θSim := by
    have h78 : (7 / 8 : ℝ) < Real.sqrt (1 - 1 / 16) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact lt_trans h78 hcos16
  have hθ_ne := graphonModeCoeff_ne_zero_of_assumption progDomainMeasure_bool_univ_pos hNonzero
  have hneg_mem : (-(1 / 2 : ℝ)) ∈ specW W := mem_spectrum_of_multiplicity_one hmult_neg
  have hneg_min : ∀ mu ∈ specW W, -(1 / 2 : ℝ) ≤ mu := fun mu hmu ↦ by
    rcases hspec_sub mu hmu with rfl | rfl | rfl <;> norm_num
  have hbar_norm_sq : ‖θBar‖ ^ 2 = C_B := by
    have hAtt : HasAttainedMaxAmplification (-1) (0 + 1 / 2) W :=
      (hasAttainedMaxAmplification_iff (-1) (0 + 1 / 2) W).mpr
        ⟨-(1 / 2), hneg_mem, fun lam hlam ↦ mul_le_mul_of_nonneg_left
          (graphonAmplification_le_of_mul_le hSpec hlam hneg_mem
            (mul_le_mul_of_nonpos_left (hneg_min lam hlam) (by norm_num))) (by norm_num),
          fun _ ↦ eigenspace_ne_bot_of_multiplicity_one hmult_neg⟩
    obtain ⟨μ, ⟨hμ_gt, hμ_eq⟩, _⟩ :=
      existsUnique_lqGraphonMultiplier (-1) Pext W θ C_B 0 hCB_pos hSpec hExt hAtt hθ_ne
    have hEq_opt : θBar = lqGraphonOptimalIntervention (-1) (0 + 1 / 2) W θ μ :=
      eq_lqGraphonOptimalIntervention_of_isOptimal (-1) Pext W θ θBar C_B 0 μ hSpec hExt hθ_ne
        hμ_gt hμ_eq hopt
    rw [hEq_opt, norm_sq_lqGraphonOptimalIntervention hSpec θ hμ_gt, hμ_eq]
  have hsim_norm_sq : ‖θSim‖ ^ 2 = C_B :=
    norm_sq_of_isSimpleGraphonIntervention hCB_pos.le hsim hθ_ne
  have hbar_norm : ‖θBar‖ = Real.sqrt C_B := by
    rw [← Real.sqrt_sq (norm_nonneg θBar), hbar_norm_sq]
  have hsim_norm : ‖θSim‖ = Real.sqrt C_B := by
    rw [← Real.sqrt_sq (norm_nonneg θSim), hsim_norm_sq]
  have hdiff_lt : ‖θBar - θSim‖ < (1 / 2 : ℝ) * Real.sqrt C_B := by
    have hinner : ⟪θBar, θSim⟫_ℝ = cosineSimilarity θBar θSim * C_B := by
      have hdef : InnerProductSpace.cosineSimilarity θBar θSim =
          ⟪θBar, θSim⟫_ℝ / (‖θBar‖ * ‖θSim‖) := by
        rw [InnerProductSpace.cosineSimilarity_def]
      rw [hbar_norm, hsim_norm, Real.mul_self_sqrt hCB_pos.le] at hdef
      exact ((eq_div_iff hCB_pos.ne').mp hdef).symm
    have hsq_lt : ‖θBar - θSim‖ ^ 2 < ((1 / 2 : ℝ) * Real.sqrt C_B) ^ 2 := by
      rw [norm_sub_sq_real, hbar_norm_sq, hsim_norm_sq, hinner, mul_pow, Real.sq_sqrt hCB_pos.le]
      nlinarith
    nlinarith [norm_nonneg (θBar - θSim), Real.sqrt_pos.mpr hCB_pos]
  set u₂ : L2I := stepProfile ![(1 : ℝ), -1]
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by simp only [u₂, norm_stepProfile_sq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg u₂]
  have hpn_sim : pointwiseNormProfile θSim =
      Lp.const 2 (volume : Measure unitInterval) (Real.sqrt C_B) := by
    obtain ⟨j₁⟩ := nonempty_graphonEigenIndex_of_multiplicity_one hmult_neg
    have hsim_eq : θSim = simpleGraphonIntervention C_B W θ (-(1 / 2 : ℝ)) j₁ :=
      eq_simpleGraphonIntervention_of_isSimple hsim hneg_mem hmult_neg
        (Or.inr ⟨by norm_num, hneg_min⟩) j₁
    set e₁ : L2I := (graphonEigenBasis W (-(1 / 2 : ℝ)) j₁ : L2I)
    have he₁_mem : e₁ ∈ Submodule.span ℝ {u₂} := hspan ▸ (graphonEigenBasis W (-(1 / 2 : ℝ)) j₁).2
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp he₁_mem
    have hs_abs : |s| = 1 := by
      have h1 : ‖e₁‖ = 1 := (orthonormal_graphonEigenBasis W (-(1 / 2 : ℝ))).norm_eq_one j₁
      rw [← hs, norm_smul, Real.norm_eq_abs, hu₂_norm, mul_one] at h1; exact h1
    set c : ActionSpace ℱ P T := simpleInterventionScaleProcess C_B W θ (-(1 / 2 : ℝ)) j₁
    have hsim_sc : θSim = scalarProfileFromProcess c e₁ := by
      simpa only [simpleGraphonIntervention_def] using hsim_eq
    have hc_norm : ‖c‖ = Real.sqrt C_B :=
      norm_simpleInterventionScaleProcess C_B W θ (-(1 / 2 : ℝ)) j₁ (hθ_ne _ j₁)
    refine Lp.ext ?_
    filter_upwards [coeFn_pointwiseNormProfile θSim,
      Lp.coeFn_const 2 (volume : Measure unitInterval) (Real.sqrt C_B),
      hsim_sc.symm ▸ coeFn_scalarProfileFromProcess c e₁,
      hs ▸ Lp.coeFn_smul s u₂, coeFn_stepProfile ![(1 : ℝ), -1]]
      with x hpn hconst hsc hsmul hu₂x
    rw [hpn, hconst, Function.const_apply, hsc, norm_smul, Real.norm_eq_abs, hc_norm, hsmul,
      Pi.smul_apply, smul_eq_mul, abs_mul, hs_abs, one_mul, hu₂x]
    have habs1 : |![(1 : ℝ), -1] (TauCeti.unitInterval.cellFin 2 x)| = 1 := by
      generalize TauCeti.unitInterval.cellFin 2 x = i; fin_cases i <;> norm_num
    rw [habs1, one_mul]
  have hconst_orth_u₂ :
      ⟪Lp.const 2 (volume : Measure unitInterval) (Real.sqrt C_B), u₂⟫_ℝ = 0 := by
    have hconst_step : Lp.const 2 (volume : Measure unitInterval) (Real.sqrt C_B) =
        stepProfile ![Real.sqrt C_B, Real.sqrt C_B] := Lp.ext <| by
      filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) (Real.sqrt C_B),
        coeFn_stepProfile ![Real.sqrt C_B, Real.sqrt C_B]] with x hx1 hx2
      rw [hx1, hx2, Function.const_apply]
      generalize TauCeti.unitInterval.cellFin 2 x = i; fin_cases i <;> rfl
    rw [hconst_step, inner_stepProfile, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  refine ⟨θ, θBar, θSim, C_B, progDomainMeasure_bool_univ_pos, hCB_pos, by norm_num, by norm_num,
    hSpec, hExt, hNonzero, hmult_neg, h0_mem, by norm_num, hsecond, by norm_num, hCB_gt2, hopt,
    huniq, hsim, hcos2, fun e he he_ne ↦ ?_⟩
  rw [hspan, Submodule.mem_span_singleton] at he
  obtain ⟨t, rfl⟩ := he
  have hnorm_e : 0 < ‖t • u₂‖ := norm_pos_iff.mpr he_ne
  have horth_e : ⟪pointwiseNormProfile θSim, t • u₂⟫_ℝ = 0 := by
    rw [hpn_sim, real_inner_smul_right, hconst_orth_u₂, mul_zero]
  have hinner_le : |⟪pointwiseNormProfile θBar, t • u₂⟫_ℝ| ≤ ‖θBar - θSim‖ * ‖t • u₂‖ := by
    have hsub : ⟪pointwiseNormProfile θBar, t • u₂⟫_ℝ =
        ⟪pointwiseNormProfile θBar - pointwiseNormProfile θSim, t • u₂⟫_ℝ := by
      rw [inner_sub_left, horth_e, sub_zero]
    rw [hsub]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_sub_pointwiseNormProfile_le θBar θSim) (norm_nonneg _))
  have hpn_bar_norm : ‖pointwiseNormProfile θBar‖ = Real.sqrt C_B := by
    rw [norm_pointwiseNormProfile, hbar_norm]
  have hsqC_pos : 0 < Real.sqrt C_B := Real.sqrt_pos.mpr hCB_pos
  have hcos_lt_half : |cosineSimilarity (pointwiseNormProfile θBar) (t • u₂)| < 1 / 2 := by
    change |InnerProductSpace.cosineSimilarity (pointwiseNormProfile θBar) (t • u₂)| < 1 / 2
    rw [InnerProductSpace.cosineSimilarity_def, hpn_bar_norm, abs_div,
      abs_of_pos (mul_pos hsqC_pos hnorm_e), div_lt_iff₀ (mul_pos hsqC_pos hnorm_e)]
    calc
      |⟪pointwiseNormProfile θBar, t • u₂⟫_ℝ| ≤ ‖θBar - θSim‖ * ‖t • u₂‖ := hinner_le
      _ < ((1 / 2 : ℝ) * Real.sqrt C_B) * ‖t • u₂‖ := mul_lt_mul_of_pos_right hdiff_lt hnorm_e
      _ = (1 / 2 : ℝ) * (Real.sqrt C_B * ‖t • u₂‖) := by ring
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt (1 - 1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact lt_trans hcos_lt_half hhalf_lt

end CounterexampleAndWitnesses

end Papers.arxiv_2507_00561

end
